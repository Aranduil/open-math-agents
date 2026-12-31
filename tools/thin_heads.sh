# shellcheck shell=bash
# tools/thin_heads.sh: the merge step reads pull request heads without the contents of old files. Sourced by
# tools/git_merge.sh (which sets G, Q, MYREPO, PR and HEAD_SHA); trusted, it never runs pull request code.
#
# 22 Dec: an old pull request sits on an old main, so reading its head the ordinary way also sends every file that has
# changed on main since: measured on #326417, 11,312 objects and 84 MB in 38 s. The merge needs only the commit and its
# trees (its one new file was read and checked already, pinned to the head's blob id): --filter=blob:none sends 36
# objects and 0.15 MB in 5 s (#326440). Those 84 MB were read once per merge step, 40 to 60 s of a worker each time, and
# read again by the leader; GitHub refused half of these reads.
#
# A head read this way is "thin": commit and trees here, old files not. What follows from that:
# - no thin head is ever a "have" of a later read (--negotiation-tip), or GitHub would leave the old files out of main;
# - the push must name every head as known to GitHub (git_merge.sh known_commits), so nothing of a head is packed;
# - a head goes from a waiting slot to the leader as the pack it was read in (a hard link), never through a local fetch,
#   which would look for the missing files.
# Switch: .github/merger-thin-heads "on"; absent or anything else: the ordinary reads. Off by itself wherever a push
# does not go through known_commits (no writer spacing, a hand-off, receipts, the filtered builder), and for ten minutes
# after a push that lacked an object (thin_off; until 22 Dec for the rest of the run: at 13:01Z one unread head in one
# group turned it off, and the whole reads that came back were refused by GitHub from then on).
thin_heads_on() {
  local ctl="" root=${GITHUB_WORKSPACE:-} url f
  [[ -n $root && ${OMA_WRITER_SPACING:-} == 1 && ${OMA_LOCAL_NEGOTIATE:-1} == 1 ]] || return 1
  { read -r ctl < "$root/base/.github/merger-thin-heads"; } 2>/dev/null || return 1
  [[ ${ctl,,} == on && $PWD =~ ^/[A-Za-z0-9._/-]+$ ]] || return 1
  [[ ! -e $root/thin-heads-off || -n $(find "$root/thin-heads-off" -mmin +10 2>/dev/null) ]] || return 1
  for f in merger-writer-handoff merger-writer-receipts merger-filtered-groups; do
    [[ ! -e $root/base/.github/$f ]] || return 1
  done
  # as known_commits: the checkout's own http(s) URL, not redirected
  url=$($G config --get-all remote.origin.url 2>/dev/null) && [[ $url =~ ^https?://[A-Za-z0-9._:/-]+$ &&
    $($G remote get-url --push --all origin 2>/dev/null) == "$url" ]]
}

# 22 Dec: with thin heads the leader needs only the commits of its group, and one read brings them all (22 heads of old
# pull requests: 11 MB in 25 s), so a review that has the checked file with the blob id GitHub names at its head
# (tools/verdict_one.sh, OMA_API_BLOB) reads nothing itself: its request is left to the leader's live read, as an
# intake request is. Before, every worker asked GitHub for its own head: 13:01-13:05Z 14 of 30 finished reviews were
# lost after five refusals each, and the push of the others was refused too.
# Switch: .github/merger-leader-heads "on"; absent or anything else: each review reads its head. A head that a leader
# could not confirm (tools/merger_intake.sh intake_drop) is read by its own review the next time.
leader_heads_on() {
  local ctl="" root=${GITHUB_WORKSPACE:-}
  (( ${THIN:-0} )) && [[ -n $root ]] && { read -r ctl < "$root/base/.github/merger-leader-heads"; } 2>/dev/null &&
    [[ ${ctl,,} == on && ! -e $root/intake/$PR.$HEAD_SHA.off ]]
}

thin_off() {  # $1 why: no thin reads for the next ten minutes
  : > "$GITHUB_WORKSPACE/thin-heads-off" || :
  printf '%s thin heads: off for ten minutes: %s\n' "$(date -u +%H:%M:%S)" \
    "$(printf '%s' "${1:0:160}" | LC_ALL=C tr -c '[:alnum:] .:/_-' ' ')" >> "$GITHUB_WORKSPACE/merger_out.txt" || :
}

# A push that failed because an object was not here, or not on GitHub (nothing landed). GitHub's throttling is no such
# failure, whatever else the push said.
thin_refused() {  # $1 what the push said
  local words='unable to read|unpack failed|missing necessary objects|missing (blob|tree|commit)|bad object|pack-objects died'
  [[ $1 =~ $words && ! $1 =~ (HTTP|error:)\ ?429|gitmon ]] || return 1
  thin_off "after a refused push: $1"
}

# The slot's own main, whole: the only commit named as here in the reads below.
thin_have() {
  $G --no-lazy-fetch rev-parse -q --verify 'refs/remotes/origin/main^{commit}' 2>/dev/null ||
    $G --no-lazy-fetch rev-parse -q --verify 'HEAD^{commit}' 2>/dev/null
}

# Adds commits to the slot's shallow file (their parents are not here), as git does: under shallow.lock, renamed in.
thin_shallow() {  # $1 the slot's git directory, then the commits
  local repo=$1 t; shift
  local -a add=()
  for t in "$@"; do grep -qxF "$t" "$repo/shallow" 2>/dev/null || add+=("$t"); done
  (( ${#add[@]} )) || return 0
  for (( t = 0; ; t++ )); do
    ( set -o noclobber; : > "$repo/shallow.lock" ) 2>/dev/null && break
    (( t < 20 )) || return 1
    sleep 0.25
  done
  if { [[ ! -e $repo/shallow ]] || cat "$repo/shallow"; } > "$repo/shallow.lock" &&
     printf '%s\n' "${add[@]}" >> "$repo/shallow.lock" && mv -f -- "$repo/shallow.lock" "$repo/shallow"; then return 0; fi
  rm -f -- "$repo/shallow.lock"
  return 1
}

# Puts a pack in the slot. The index goes last: git sees the pack only when it is complete.
thin_pack_in() {  # $1 the slot's git directory, $2 a pack's path without its extension
  local to=$1/objects/pack/${2##*/} ext
  [[ ! -e $to.idx ]] || return 0
  [[ -s $2.pack && -s $2.idx ]] || return 1
  for ext in pack rev idx; do
    [[ -e $2.$ext ]] || continue
    ln -f -- "$2.$ext" "$to.$ext" 2>/dev/null || { cp -- "$2.$ext" "$to.$ext.tmp" && mv -f -- "$to.$ext.tmp" "$to.$ext"; } || return 1
  done
}

# A private repository that borrows the slot's objects. After a filtered read git (2.48 and later) copies every local
# object the new trees name into a new pack, here tens of thousands of proofs, unless it sits in a pack marked .promisor:
# the slot's packs are linked here with that mark (the slot's own stay unmarked), and its loose objects are borrowed.
thin_stage() {  # $1 the slot's git directory, $2 the new directory, $3 the commit named as here
  local repo=$1 stage=$2 p ext
  git init -q --bare --template= "$stage" && mkdir -p "$stage/objects/info" "$stage/objects/pack" "$stage/loose" || return 1
  for p in "$repo"/objects/pack/pack-*.idx; do
    [[ -e $p ]] || continue
    p=${p%.idx}
    for ext in pack rev idx; do
      [[ ! -e $p.$ext ]] || ln -- "$p.$ext" "$stage/objects/pack/" 2>/dev/null || ln -s -- "$p.$ext" "$stage/objects/pack/" || return 1
    done
    : > "$stage/objects/pack/${p##*/}.promisor" || return 1
  done
  for p in "$repo"/objects/[0-9a-f][0-9a-f]; do [[ ! -d $p ]] || ln -s -- "$p" "$stage/loose/" || return 1; done
  { printf '%s\n' "$stage/loose"; cat "$repo/objects/info/alternates" 2>/dev/null || :; } > "$stage/objects/info/alternates" &&
    { cat "$repo/shallow" 2>/dev/null; printf '%s\n' "$3"; } | sort -u > "$stage/shallow" &&
    git --git-dir="$stage" update-ref refs/heads/have "$3"
}

# Reads refs (or object ids) from GitHub, commits and trees only, into such a repository, then moves the pack to the
# slot. Prints "<object id><TAB><what was asked>" for each. Errors go to stderr. When GitHub answers that a pull request
# has no such ref, git reads nothing at all: that ref is left out ("-" for its object id, printed at once and also when
# the read of the others then fails) and the others are read, at most ten times a call. A refusal or a cut read never
# says so.
# 0: read (nothing left to read is no failure); 1: GitHub did not answer it (a time limit says "early EOF", as a cut
# read); 2: something here failed.
thin_fetch() (
  local end=$(( SECONDS + $1 )) seconds=$1 repo have stage url i oid rc p gone=0; shift
  unset GIT_ALTERNATE_OBJECT_DIRECTORIES   # (rest_heads: a head whose trees are not here is not here)
  local -a specs=() heads=()
  (( $# )) || exit 0
  repo=$(cd base && git rev-parse --absolute-git-dir) && [[ -d $repo/objects/pack && $repo != *$'\n'* ]] &&
    have=$(thin_have) && url=$($G config --get remote.origin.url) || exit 2
  stage=$(mktemp -d "$PWD/gm-thin.XXXXXXXX") || exit 2
  trap 'rm -rf -- "$stage"' EXIT
  thin_stage "$repo" "$stage" "$have" || exit 2
  while :; do
    i=0; specs=(); for p in "$@"; do specs+=("+$p:refs/oma/thin/$i"); i=$(( i + 1 )); done
    # (the slot's config carries the checkout's credentials; fetch.unpackLimit=1: always a pack)
    rc=0
    GIT_NO_LAZY_FETCH=1 LC_ALL=C timeout -k 2 "$(( end - SECONDS > 1 ? end - SECONDS : 1 ))" git --git-dir="$stage" -c include.path="$repo/config" -c gc.auto=0 \
      -c maintenance.auto=false -c core.alternateRefsCommand=true -c fetch.unpackLimit=1 -c transfer.unpackLimit=1 \
      fetch -q --atomic --no-tags --no-write-fetch-head --refmap= --depth=1 --filter=blob:none "$url" "${specs[@]}" > "$stage/said" 2>&1 || rc=$?
    cat "$stage/said" >&2
    (( rc )) || break
    if (( rc == 124 || rc == 137 )); then echo "early EOF: no answer in $seconds s" >&2; exit 1; fi
    oid=$(sed -n "s|^fatal: couldn't find remote ref \(refs/pull/[1-9][0-9]*/head\)\$|\1|p" "$stage/said")
    [[ -n $oid && $oid != *$'\n'* ]] && (( ++gone <= 10 )) || exit 1
    specs=(); for p in "$@"; do [[ $p == "$oid" ]] || specs+=("$p"); done
    (( ${#specs[@]} < $# )) || exit 1
    printf -- '-\t%s\n' "$oid"
    (( ${#specs[@]} )) || exit 0
    set -- "${specs[@]}"
  done
  i=0
  for p in "$@"; do
    oid=$(git --git-dir="$stage" rev-parse -q --verify "refs/oma/thin/$i") || exit 2
    [[ $(GIT_NO_LAZY_FETCH=1 git --git-dir="$stage" cat-file -t "$oid" 2>/dev/null) != commit ]] || heads+=("$oid")
    printf '%s\t%s\n' "$oid" "$p"; i=$(( i + 1 ))
  done
  (( ${#heads[@]} == 0 )) || thin_shallow "$repo" "${heads[@]}" || exit 2
  for p in "$stage"/objects/pack/pack-*.idx; do
    [[ -e $p && ! -e $repo/objects/pack/${p##*/} ]] || continue
    thin_pack_in "$repo" "${p%.idx}" || exit 2
    if [[ -n ${THIN_PACKS:-} ]]; then printf '%s\n' "${p##*/}" >> "$THIN_PACKS"; fi
  done
)

# The leader's two reads for its whole group, asked again while GitHub refuses them: a refusal comes back at once, and
# giving up costs every review of the group. $1 seconds in all, $2 how to read, then its arguments. A ref that GitHub
# does not have ("-", thin_fetch) is not asked again, and is printed even when the others could not be read.
thin_ask() {
  local end=$(( SECONDS + $1 )) how=$2 t rc wait none="" arg; shift 2
  local -a rest=()
  for (( t = 1; ; t++ )); do
    rc=0; "$how" "$(( end - SECONDS > 1 ? end - SECONDS : 1 ))" "$@" > gm_thin.got 2> gm_thin.err || rc=$?
    thin_rc=$rc   # (rest_ahead_refused)
    (( rc )) || break
    ! declare -F note_failfast >/dev/null || note_failfast gm_thin.err
    none+=$(sed -n $'/^-\t/p' gm_thin.got)$'\n'; rest=()
    for arg in "$@"; do [[ $'\n'$none == *$'\n-\t'"$arg"$'\n'* ]] || rest+=("$arg"); done
    set -- "${rest[@]}"
    wait=$(( t * ${OMA_THIN_PAUSE:-3} + RANDOM % (${OMA_THIN_PAUSE:-3} + 1) ))
    (( rc != 2 && t < ${THIN_TRIES:-6} && end - SECONDS >= wait + 10 )) &&
      grep -qiE "returned error: (429|5[0-9][0-9])|rate.limited|RPC failed|early EOF|unexpected disconnect|connection (was )?(reset|timed out)|gitmon refuses|fail-fast:network" gm_thin.err || break
    sleep "$wait"
  done
  (( t == 1 )) || gm_count "gmasked_${how#thin_}" "$t"
  printf '%s' "$none" | sed '/^$/d'
  if (( rc )); then cat gm_thin.err >&2; else cat gm_thin.got; fi
  rm -f gm_thin.got gm_thin.err
  return "$rc"
}

# 22 Dec 17:50-18:03Z: GitHub refused the leader's Git reads (main's new objects, then the group's heads, six tries
# each) and five groups in a row went back unbuilt, while its REST API answered. The same objects can be had there, each
# one kept only when its Git id is the one asked for (tools/api_objects.py): one Git try, then REST, then the other
# tries, all within the time the reads had before. For five minutes after a refusal REST is asked first, so that Git is
# not asked for what it refuses. A pull request whose head cannot be had is left unbuilt alone, as before.
# The leader's "group commit:" line then says main=rest and heads=rest:<how many>.
# Switch: .github/merger-rest-objects, one line: "on", or "query": also main's files in GraphQL queries, 25 at a time
# (22 Dec: not yet tried on GitHub). Absent or anything else, a second line or a capital included: Git only. Off while
# the API budget is low.
rest_on() {
  local root=${GITHUB_WORKSPACE:-}
  local -a ctl=()
  (( ${THIN:-0} )) && [[ -n $root && ! -e $root/budget_low && $PWD != *[:$'\n']* ]] &&
    { mapfile -t ctl < "$root/base/.github/merger-rest-objects"; } 2>/dev/null && (( ${#ctl[@]} == 1 )) || return 1
  rest_query=0; [[ ${ctl[0]} != query ]] || rest_query=1
  [[ ${ctl[0]} == on || ${ctl[0]} == query ]]
}
rest_first() {  # (live_api: this leader's live ids came from the API alone, Git having refused them)
  rest_on && { (( ${live_api:-0} )) || [[ -n $(find "$GITHUB_WORKSPACE/git-refused-at" -mmin -5 2>/dev/null) ]]; }
}

# thin_ask with REST after the first refusal. $1 seconds in all, $2 what reads the same through REST, then thin_ask's
# own arguments.
rest_ask() {
  local seconds=$1 end=$(( SECONDS + $1 )) rest=$2 tries=${rest_tries:-6} rc=0; shift 2   # (rest_tries: build_ahead_pass)
  rest_on || { thin_ask "$seconds" "$@"; return; }
  if ! rest_first; then
    THIN_TRIES=1 thin_ask "$(( seconds / 2 ))" "$@" || rc=$?
    (( rc )) || return 0
    (( rc == 2 )) || : > "$GITHUB_WORKSPACE/git-refused-at" || :
    tries=${rest_tries:-5}
  fi
  "$rest" "$(( end - SECONDS ))" && return 0
  THIN_TRIES=$tries thin_ask "$(( end - SECONDS > 1 ? end - SECONDS : 1 ))" "$@"
}

# Main, whole: the commit the leader has just confirmed live, from the newest main on this runner. rest_left: the
# seconds that a group has for all its reads through REST (fetch_group).
rest_main() {  # $1 seconds
  local cand mine t=$SECONDS rc=0 limit=$1
  local -a others=()
  [[ ${verified_main:-} =~ ^[0-9a-f]{40}$ && $MYREPO == /* ]] && mine=$(thin_have) || return 1
  for cand in "$GITHUB_WORKSPACE/base/.git" "$GITHUB_WORKSPACE"/base_*/.git; do
    [[ ! -d $cand/objects || -e $cand/objects/info/alternates || $cand == *[:$'\n']* ]] || others+=("$cand")
  done
  (( limit <= rest_left )) || limit=$rest_left
  (( limit >= 5 )) || return 1
  gm_tick gmrestmain
  # (its shallow entry goes in first, as for a thin head: this read can be stopped with main's pack in and nothing after it
  # done, and main would then be taken as read, with parents that are not here)
  thin_shallow "$MYREPO" "$verified_main" || return 1
  OMA_API_OBJECT_WAIT="$GITHUB_WORKSPACE/rest-wait" OMA_API_OBJECT_QUERY=$rest_query timeout -k 2 "$(( limit + 3 ))" python3 -I base/tools/api_objects.py main "$MYREPO" "$mine" "$verified_main" "$limit" "${others[@]}" || rc=$?
  # (stopped by the time limit after that one pack, which holds all that the slot's main lacks: main is read)
  if (( rc == 124 || rc == 137 )) && $G --no-lazy-fetch cat-file -e "$verified_main^{commit}" 2>/dev/null; then rc=0; fi
  (( rc )) || $G update-ref refs/oma/main "$verified_main" || rc=1
  rm -rf -- "$PWD"/gm-api.*   # (left when the time limit stopped it)
  rest_left=$(( rest_left - (SECONDS - t) ))
  if (( rc )); then gm_tick gmrestmainfail; return 1; fi
  gm_tick gmrestmaingot; transfer_note+=" main=rest"
}

# The heads of the requests in thin_heads' "pull". They go to a directory of this leader only, which every later git
# command here borrows from; OMA_REST_HEADS lists them with the blob of their file (rest_blob, tools/group_commits.py).
rest_heads() {  # $1 seconds
  local R P H F M PID B64 SRC t=$SECONDS limit=$1 n=0 bare="$PWD/gm-rest.git"
  local -a got=()
  local kept="$GITHUB_WORKSPACE/rest-heads-two"   # GitHub's two answers for the next leader, two hours
  (( limit <= rest_left )) || limit=$rest_left
  (( limit >= 5 )) || return 1
  if [[ -z ${OMA_REST_HEADS:-} ]]; then rm -rf -- "$PWD/gm-rest.git" "$PWD/gm_rest_heads"; : > "$PWD/gm_rest_heads"; fi
  gm_tick gmrestheads
  for R in "${!pull[@]}"; do
    IFS=$'\t' read -r P H F M PID B64 SRC < "$Q/req/$R" 2>/dev/null || continue
    [[ $SRC == - || -d $SRC/objects ]] || SRC=-
    printf '%s\t%s\t%s\n' "$H" "$F" "$SRC"
  done > gm_rest.ask
  mkdir -p "$kept" && find "$kept" -type f -mmin +120 -delete || kept=""
  OMA_API_OBJECT_WAIT="$GITHUB_WORKSPACE/rest-wait" timeout -k 2 "$(( limit + 3 ))" python3 -I base/tools/api_objects.py heads "$MYREPO" "$bare" "$limit" ${kept:+"$kept"} < gm_rest.ask > gm_rest.got || :
  # (as every head read here, their parents are not here: the slot's shallow file says so)
  mapfile -t got < <(cut -f1 gm_rest.got | sort -u)
  if (( ${#got[@]} )) && thin_shallow "$MYREPO" "${got[@]}"; then n=$(wc -l < gm_rest.got); cat gm_rest.got >> "$PWD/gm_rest_heads"; fi
  rest_left=$(( rest_left - (SECONDS - t) )); rest_unread=$(( $(wc -l < gm_rest.ask) - n ))
  rm -f gm_rest.ask gm_rest.got
  gm_count gmrestheadsgot "$n"
  # (the others of this group were read before the turn: one Git read for what is left, as when they came with them)
  (( n )) || { (( ${rest_ahead_got:-0} )); return; }
  transfer_note+=" heads=rest:$n"
  export OMA_REST_HEADS="$PWD/gm_rest_heads" GIT_ALTERNATE_OBJECT_DIRECTORIES="$bare/objects"
}
# The commits of a group whose heads came through REST have parents that go with gm-rest.git. The push notes the last one
# in the slot's git directory; here it becomes the start of the slot's history, as a main read from GitHub is. Done when
# the leader ends, and before the slot's next use, for a leader that was killed. (A tip that never landed does no harm.)
rest_settle() {
  local repo tip=""
  repo=$(cd base 2>/dev/null && git rev-parse --absolute-git-dir 2>/dev/null) && [[ -e $repo/oma-rest-tip ]] || return 0
  read -r tip < "$repo/oma-rest-tip" || :
  [[ ! $tip =~ ^[0-9a-f]{40}$ ]] || thin_shallow "$repo" "$tip" || return 0
  rm -f -- "$repo/oma-rest-tip"
}
# A merge alone reads its head from Git, trees and all. A commit borrowed from gm-rest.git would pass for a head that is
# here, and its file would not be found ("the file is not in the head").
rest_drop() {
  [[ -n ${OMA_REST_HEADS:-} ]] || return 0
  rest_settle
  unset OMA_REST_HEADS GIT_ALTERNATE_OBJECT_DIRECTORIES
  rm -rf -- "$PWD/gm-rest.git" "$PWD/gm_rest_heads"
}
rest_blob() {  # $1 head, $2 path: the file's blob, for a head read by rest_heads
  [[ -n ${OMA_REST_HEADS:-} ]] && awk -F '\t' -v h="$1" -v f="$2" '$1 == h && $2 == f { print $3; ok = 1; exit } END { exit !ok }' "$OMA_REST_HEADS"
}

# 28 Dec, 06:19-10:36Z: 38 of 65 groups' reads before their turn failed, most of them after more than 60 s of GitHub's
# refusals, and nothing noted it: the leader then asked Git again while it held the main lock (its live refs, 12 s on
# average, and up to 46 s for the heads) before it asked REST. When the refusal was already noted, nothing was read before
# the turn, and main and the heads were read through REST under the lock (13 s on average). While on:
# - the read before the turn asks Git twice, not six times, and leaves the last 45 s (rest_ahead_seconds); its failure is
#   noted (rest_ahead_refused), so the live refs are asked of the API first;
# - while Git refuses, the leader that waits for its turn reads the heads and main through REST, 45, 25 and 12 s before
#   the early turn, each time what is not here yet, and is done when that turn opens (rest_ahead). A group too small for
#   it gets one more read, 14 s before the plain turn: it can fill up meanwhile, and then waits for that read, 14 s at
#   most. The same functions read as under the lock (rest_heads, rest_main), so each object is kept only when its Git id
#   is the one asked for.
# Only objects are read ahead. The turn confirms every head and main live and reads what is missing, as before: what
# could not be read, or moved since, costs what it costs today.
# Switch: .github/merger-rest-ahead, one line "use <expiry>" (a 10-digit Unix time). Absent, past or anything else: off.
# It needs .github/merger-rest-objects, and is off with it while the API budget is low.
rest_ahead_on() {
  local mode="" expiry="" extra=""
  rest_on || return 1
  { read -r mode expiry extra < "$GITHUB_WORKSPACE/base/.github/merger-rest-ahead"; } 2>/dev/null || [[ -n $mode ]] || return 1
  [[ $mode == use && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] && (( $(date +%s) < expiry ))
}
rest_ahead_seconds() {  # $1 seconds to the turn waited for: how long Git may take before it, at least half of them
  local seconds=$(( $1 - 45 )) least=$(( ($1 - 2) / 2 ))
  (( seconds >= least )) || seconds=$least
  printf '%s\n' "$seconds"
}
rest_ahead_refused() {  # Git did not give the read before the turn (thin_rc 2: something failed here, not on GitHub)
  (( ${thin_rc:-0} == 2 )) || : > "$GITHUB_WORKSPACE/git-refused-at" || :
}
rest_ahead_clock="" rest_ahead_pass=0 rest_ahead_got=0
rest_ahead_turn() {  # $1 the last push's time: another turn than the last one starts from nothing read ahead
  [[ $1 != "$rest_ahead_clock" ]] || return 0
  rest_ahead_clock=$1 rest_ahead_pass=0 rest_ahead_got=0
}
rest_ahead() {
  local due pass=1 left clock now
  rest_ahead_on && rest_first && now=$(date +%s) && due=$(writer_gap_remaining "$now" 2>/dev/null) || return 0
  if (( due > 0 )); then
    (( due <= 45 )) || return 0
    (( due > 25 )) || pass=2; (( due > 12 )) || pass=3
  else   # (the early turn has passed)
    due=$(OMA_ORDINARY_GROUP_TURN=0 writer_gap_remaining "$now" 2>/dev/null) && (( due <= 14 )) || return 0
    pass=4
  fi
  (( due >= 8 )) && clock=$(cat "${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push}" 2>/dev/null) || return 0
  rest_ahead_turn "$clock"
  (( pass > rest_ahead_pass )) || return 0
  rest_ahead_pass=$pass; due=$(( due + SECONDS ))
  local R P H F M PID B64 SRC handoff_request=0 verified_main="" transfer_note="" rest_left=60 rest_unread=0
  local -a REQS=() group_refs=() alt_prs=()
  local -A pull=()
  read_group snapshot
  (( ${#REQS[@]} && ! handoff_request )) || return 0
  gm_tick gmahead
  for R in "${REQS[@]}"; do
    [[ $R != *.alt ]] && IFS=$'\t' read -r P H F M PID B64 SRC < "$Q/req/$R" 2>/dev/null || continue
    [[ $P =~ ^[1-9][0-9]*$ && $H =~ ^[0-9a-f]{40}$ ]] || continue
    ! $G --no-lazy-fetch cat-file -e "$H^{commit}" 2>/dev/null && ! thin_link "$P" "$H" "$SRC" || continue
    pull[$R]="refs/pull/$P/head"
  done
  left=$(( due - SECONDS - 3 ))
  if (( ${#pull[@]} )); then
    # (REST gives none either, or not main: it is asked again at the turn only)
    if rest_heads "$left"; then rest_ahead_got=$(( rest_ahead_got + ${#pull[@]} - rest_unread )); else rest_ahead_pass=4; return 0; fi
  fi
  # Main last, since it moves. From another slot when it is there, as under the lock; through REST only with the 15 s that
  # this can take (28 Dec: 6 to 19 s, 12 in the middle), or else at the turn.
  left=$(( due - SECONDS - 3 ))
  (( left >= 5 )) && api_refs_on &&
    verified_main=$(timeout -k 1 "$left" python3 -I base/tools/verify_writer_head.py --api-refs refs/heads/main 2>/dev/null | cut -f1) &&
    [[ $verified_main =~ ^[0-9a-f]{40}$ ]] && ! $G --no-lazy-fetch cat-file -e "$verified_main^{commit}" 2>/dev/null || return 0
  left=$(( due - SECONDS - 3 ))
  (( left >= 5 )) && ! OMA_LOCAL_MAIN_TIMEOUT=$left copy_local_main "$verified_main" || return 0
  left=$(( due - SECONDS - 3 ))
  (( left < 15 )) || rest_main "$left" || rest_ahead_pass=4
}

# 29 Dec 01:09-01:49Z: 11 groups held the main lock 22 s on average before they built, 15 of them to read main again (it had
# moved since the read before the turn) and the few heads that came after that read: up to 28 s for one head. While on, and
# while Git answers (after a noted refusal it is rest_ahead's), the leader that waits for its turn reads main and the heads that
# are not here once more, 40 s and 14 s before the early turn, and 14 s before the plain turn when its group was too small
# for the early one. The read ends 3 s before the turn it is for. Git is asked once each time; a refusal is noted only while
# .github/merger-rest-ahead is on. Without it nothing else would read before the turn, and the next read asks Git again.
# Only objects are read ahead, into private refs that nothing reads. The turn confirms every head and main live, as before
# (git_merge.sh confirm_paced_refs): a head that was replaced since its read is sent back, and what is missing is read then.
# Switch: .github/merger-git-ahead, one line "use <expiry>" (a 10-digit Unix time). Absent, past or anything else: off.
git_ahead_on() {
  local mode="" expiry="" extra=""
  (( ${THIN:-0} )) && [[ -n ${GITHUB_WORKSPACE:-} && ${OMA_WRITER_SPACING:-} == 1 ]] || return 1
  { read -r mode expiry extra < "$GITHUB_WORKSPACE/base/.github/merger-git-ahead"; } 2>/dev/null || [[ -n $mode ]] || return 1
  [[ $mode == use && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] && (( $(date +%s) < expiry ))
}
git_ahead_clock="" git_ahead_pass=0
git_ahead() {
  local due pass=1 clock now
  git_ahead_on && ! rest_first && now=$(date +%s) && due=$(writer_gap_remaining "$now" 2>/dev/null) || return 0
  if (( due > 0 )); then
    (( due <= 40 )) || return 0
    (( due > 14 )) || pass=2
  else   # (the early turn has passed)
    due=$(OMA_ORDINARY_GROUP_TURN=0 writer_gap_remaining "$now" 2>/dev/null) && (( due <= 14 )) || return 0
    pass=3
  fi
  (( due >= 8 )) && clock=$(cat "${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push}" 2>/dev/null) || return 0
  [[ $clock == "$git_ahead_clock" ]] || { git_ahead_clock=$clock; git_ahead_pass=0; }
  (( pass > git_ahead_pass )) || return 0
  git_ahead_pass=$pass; due=$(( due + SECONDS ))
  local R P H rest handoff_request=0 thin_rc=0 THIN_TRIES=1
  local -a REQS=() group_refs=() alt_prs=() late=()
  read_group snapshot
  (( ${#REQS[@]} && ! handoff_request )) || return 0
  group_refs=(refs/heads/main)
  for R in "${REQS[@]}"; do
    [[ $R != *.alt ]] && IFS=$'\t' read -r P H rest < "$Q/req/$R" 2>/dev/null || continue
    [[ $P =~ ^[1-9][0-9]*$ && $H =~ ^[0-9a-f]{40}$ ]] && ! $G --no-lazy-fetch cat-file -e "$H^{commit}" 2>/dev/null || continue
    late+=("$R"); group_refs+=("refs/pull/$P/head")
  done
  REQS=("${late[@]}")
  gm_tick gmgitahead; gm_count gmgitaheadh "${#late[@]}"
  if thin_paced_refs "$(( due - SECONDS - 3 ))" git-ahead 2>/dev/null; then gm_tick gmgitaheadgot
  else
    # (a refusal is noted for rest_ahead, as in prefetch_paced_batch; a read stopped by this time limit is none)
    gm_tick gmgitaheadfail
    [[ $thin_rc == 124 || $thin_rc == 137 || $(( due - SECONDS )) -le 4 ]] || ! rest_ahead_on || rest_ahead_refused
  fi
  return 0
}

# 29 Dec 16:11-17:06Z: 12 groups of 12 began their turn with nothing built ("prebuilt=0"): the leader read and built under the
# lock, 25 to 58 s in 11 of them, and each cycle was that much longer. The one read before the turn (git_merge.sh
# prefetch_paced_batch) was left out in 5 of them and refused in 5; in the other 2 it had 4 and 5 requests, too late to be
# built or on a main that then moved. While on, the leader that waits for its turn goes over the spool
# every 10 s instead: it reads main's live id and what is not here of main, of the heads and of their files (as under the
# lock: from the slots, by Git once, by REST), and builds the requests that came since on top of the ones it has built,
# with the builder of the turn and all its checks (tools/group_commits.py). When main has moved, all are built again on it.
# Nothing is decided or sent here, and no result is written. At the turn every head and main are confirmed live as before;
# of the chain only the start that is still the group's own is taken (early_keep: the same main, the same requests in the
# same order, each with the same row), and the others are built after it. A chain is for one landing (early_drop).
# Switch: .github/merger-build-ahead, one line "use <expiry>" (a 10-digit Unix time). Absent, past or anything else: off.
# .github/merger-git-ahead and .github/merger-rest-ahead are not needed for it, nor read while it is on.
build_ahead_on() {
  local mode="" expiry="" extra=""
  (( ${THIN:-0} )) && [[ -n ${GITHUB_WORKSPACE:-} && ${OMA_WRITER_SPACING:-} == 1 ]] || return 1
  { read -r mode expiry extra < "$GITHUB_WORKSPACE/base/.github/merger-build-ahead"; } 2>/dev/null || [[ -n $mode ]] || return 1
  [[ $mode == use && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] && (( $(date +%s) < expiry ))
}
ahead_chain=0 ahead_next=0 ahead_failed=0   # (ahead_chain: early_names, early_main and early_tip of git_merge.sh are this chain's)
early_drop() { early_names=() early_main="" early_tip="" ahead_chain=0; }
# Of the chain built ahead, only what is still the start of REQS on the main $1 stays.
early_keep() {
  local n=0
  if [[ $1 == "$early_main" ]]; then
    while (( n < ${#early_names[@]} && n < ${#REQS[@]} )) && [[ ${REQS[n]} == "${early_names[n]}" ]] &&
      cmp -s -- "gm_early.rows/${REQS[n]}" "$Q/req/${REQS[n]}"; do n=$(( n + 1 )); done
  fi
  (( n < ${#early_names[@]} )) || [[ $1 != "$early_main" ]] || return 0
  if (( n )) && head -n "$n" gm_early.results > gm_early.cut && mv -f gm_early.cut gm_early.results; then
    early_names=("${early_names[@]:0:n}")
    early_tip=$(awk -F '\t' '$2 == "OK" { tip = $3 } END { print tip }' gm_early.results)
  else early_names=() early_tip=""; fi
  early_main=$1; early_tip=${early_tip:-$1}
}
build_ahead() {
  local now due limit=45 handoff_request=0
  local -a REQS=() group_refs=() alt_prs=()
  now=$(date +%s) && (( now >= ahead_next )) && due=$(writer_gap_remaining "$now" 2>/dev/null) || return 0
  if (( due <= 0 )); then   # (the early turn has passed, and opens at once when the group fills up)
    limit=25; due=$(OMA_ORDINARY_GROUP_TURN=0 writer_gap_remaining "$now" 2>/dev/null) || return 0
  fi
  (( due >= 8 )) || return 0
  read_group snapshot
  (( ${#REQS[@]} && ! handoff_request )) && group_builder_enabled 4 || return 0
  gm_tick gmbuildahead
  # GitHub refuses a read, or a head cannot be read: the second time in a row and after that, 30 s, then 60 s until the next.
  if build_ahead_pass "$(( due - 3 < limit ? due - 3 : limit ))"; then ahead_failed=0; else ahead_failed=$(( ahead_failed + 1 )); fi
  gm_count gmbuildaheadn "${#early_names[@]}"
  ahead_next=$(( $(date +%s) + (ahead_failed < 2 ? 10 : ahead_failed < 3 ? 30 : 60) ))
}
# rest_ask, but with little time before the turn Git alone is asked, once: a read cut that short is no refusal to be noted.
ahead_ask() {
  if (( $1 >= 20 )) || rest_first; then rest_ask "$@"; else local seconds=$1; shift 2; THIN_TRIES=1 thin_ask "$seconds" "$@"; fi
}
build_ahead_pass() {  # $1 seconds; REQS: the requests that wait
  local end=$(( SECONDS + $1 )) left n=0 blob R P H F M PID B64 SRC MAIN TIP
  local verified_main="" transfer_note="" rest_left=60 rest_unread=0 live_api=0 rest_tries=1   # (one Git try a read: the turn has its own)
  local -a rows=()
  local -A pull=()
  if api_refs_on; then
    verified_main=$(timeout -k 1 8 python3 -I base/tools/verify_writer_head.py --api-refs refs/heads/main 2>/dev/null | cut -f1)
  else verified_main=$(shared_group_main); fi
  [[ $verified_main =~ ^[0-9a-f]{40}$ ]] || return 1
  if ! $G --no-lazy-fetch cat-file -e "$verified_main^{commit}" 2>/dev/null; then
    left=$(( end - SECONDS )); (( left >= 5 )) || return 1
    if ! OMA_LOCAL_MAIN_TIMEOUT=$(( left < 20 ? left : 20 )) copy_local_main "$verified_main"; then
      left=$(( end - SECONDS )); (( left >= 5 )) || return 1
      ahead_ask "$left" rest_main thin_main --no-write-fetch-head --refmap= origin "+refs/heads/main:refs/oma/git-ahead/0" > /dev/null || return 1
      $G --no-lazy-fetch cat-file -e "$verified_main^{commit}" 2>/dev/null ||   # (Git brought a newer one)
        verified_main=$($G --no-lazy-fetch rev-parse -q --verify 'refs/oma/git-ahead/0^{commit}') || return 1
    fi
  fi
  early_keep "$verified_main"
  REQS=("${REQS[@]:${#early_names[@]}}")
  # An alternate or pooled request is the turn's own: the chain ends before it.
  for R in "${REQS[@]}"; do
    [[ $R != *.alt && $R != *.pool-* ]] && IFS=$'\t' read -r P H F M PID B64 SRC < "$Q/req/$R" 2>/dev/null &&
      [[ $P =~ ^[1-9][0-9]*$ && $H =~ ^[0-9a-f]{40}$ ]] || break
    rows+=("$R")
    $G --no-lazy-fetch cat-file -e "$H^{commit}" 2>/dev/null || thin_link "$P" "$H" "${SRC:--}" || pull[$R]="refs/pull/$P/head"
  done
  (( ${#rows[@]} )) || return 0
  REQS=("${rows[@]}"); left=$(( end - SECONDS ))
  if (( ${#pull[@]} && left >= 5 )); then
    ahead_ask "$left" rest_heads thin_fetch "${pull[@]}" > /dev/null || :
    [[ $transfer_note != *" heads=rest:"* ]] || rest_ahead_got=$(( rest_ahead_got + ${#pull[@]} - rest_unread ))
  fi
  left=$(( end - SECONDS )); (( left >= 5 )) || return 1
  thin_blobs "$left" || :
  # What could not be read ends the chain: it is asked for again in the next pass, and at the turn.
  for R in "${REQS[@]}"; do
    IFS=$'\t' read -r P H F M PID B64 SRC < "$Q/req/$R" 2>/dev/null &&
      blob=$($G --no-lazy-fetch rev-parse -q --verify "$H:$F" 2>/dev/null || rest_blob "$H" "$F") &&
      $G --no-lazy-fetch cat-file -e "$blob^{blob}" 2>/dev/null || break
    n=$(( n + 1 ))
  done
  left=$(( end - SECONDS )); (( n && left >= 5 )) || return 1
  REQS=("${REQS[@]:0:n}")
  # The same private copy is built and compared at the turn, even if a worker replaces its row.
  rm -f gm_early.manifest
  mkdir -p gm_early.rows && cp -- "${REQS[@]/#/$Q/req/}" gm_early.rows/ || return 1
  MAIN=$early_tip TIP=$early_tip
  try_group_build 1 "$(( left < 30 ? left : 30 ))" "$PWD/gm_early.rows" || return 1
  if (( ${#early_names[@]} )); then cat gm_results >> gm_early.results; else mv -f gm_results gm_early.results; fi || { early_drop; return 1; }
  early_names+=("${REQS[@]}") early_tip=$TIP ahead_chain=1
  # Their heads and files are here now: those reviews may give their copy back (tools/merger_park.sh).
  if [[ -f $GITHUB_WORKSPACE/park-open ]]; then
    for R in "${REQS[@]}"; do printf '%s\n' "$$" > "$Q/req/.ah.$R" || :; done
  fi
}
# Under the lock, MAIN and REQS confirmed live: the group's chain (gm_results, TIP) with what was built ahead as its start.
use_built_ahead() {
  local n tip
  group_builder_enabled 4 || return 1
  early_keep "$MAIN"
  n=${#early_names[@]} tip=$early_tip
  (( n )) || return 1
  if (( n < ${#REQS[@]} )); then
    # (as in use_paced_prefix: each is checked against the commit before it)
    ( REQS=("${REQS[@]:n}"); MAIN=$early_tip; TIP=$MAIN
      if ! try_group_build 1; then TIP=$MAIN; build_group; fi
      printf '%s\n' "$TIP" > gm_suffix.tip
    ) && read -r tip < gm_suffix.tip && [[ $tip =~ ^[0-9a-f]{40}$ ]] &&
      cat gm_early.results gm_results > gm_combined && mv gm_combined gm_results || return 1
  else
    cp gm_early.results gm_results || return 1
  fi
  TIP=$tip reused=$n
}

# Main, whole: $1 seconds, then git fetch's own arguments.
thin_main() {
  local seconds=$1; shift
  timeout -k 2 "$seconds" $G fetch -q --no-tags --depth=1 "--negotiation-tip=$(thin_have)" "$@"
}

# This slot's own head. The pack's name is left in the slot, for the leader (thin_link). $1: read this commit by its id
# instead of the pull request's ref. head_ref_seen: what the ref gave ("-": GitHub has no such ref).
thin_head() {
  local rc=0 repo
  repo=$(cd base && git rev-parse --absolute-git-dir) || return 2
  rm -rf -- "$repo/oma-thin"; rm -f gm_thin.packs gm_thin.out
  THIN_PACKS="$PWD/gm_thin.packs" thin_fetch 30 "${1:-refs/pull/$PR/head}" > gm_thin.out || rc=$?
  [[ -n ${1:-} ]] || head_ref_seen=$(head -n 1 gm_thin.out | cut -f1)
  if (( rc == 0 )) && grep -q $'^-\t' gm_thin.out; then rc=1; fi   # no such ref: this review's own head cannot be read
  if (( rc == 0 )) && [[ $(cut -f1 gm_thin.out) == "$HEAD_SHA" && $(wc -l < gm_thin.packs 2>/dev/null) == 1 ]]; then
    mkdir -p "$repo/oma-thin" && printf '%s %s\n' "$HEAD_SHA" "$(< gm_thin.packs)" > "$repo/oma-thin/$PR" || :
  fi
  rm -f gm_thin.packs gm_thin.out
  return "$rc"
}

# A checked file's blob in this slot: here already, or the checked bytes when they are that blob, or read by its id.
thin_blob() {
  $G --no-lazy-fetch cat-file -e "$1^{blob}" 2>/dev/null && return 0
  if [[ -f checked.lean && ! -L checked.lean && $($G hash-object --no-filters --stdin < checked.lean) == "$1" ]]; then
    [[ $($G hash-object -w --no-filters --stdin < checked.lean) == "$1" ]] && return 0
  fi
  thin_fetch 30 "$1" > /dev/null && $G --no-lazy-fetch cat-file -e "$1^{blob}" 2>/dev/null
}

# The leader: a waiting slot's head, by linking the pack that slot read it in. The pack is only a source of objects:
# the head is named by the request and confirmed live before the push, and git checks what it reads against its id.
thin_link() {  # $1 pull request, $2 head, $3 the slot's git directory
  local pr=$1 head=$2 src=$3 got pack rest
  [[ $src != "$MYREPO" && $src != - && $head =~ ^[0-9a-f]{40}$ ]] && slot_pin_matches "$pr" "$head" "$src" 2>/dev/null || return 1
  [[ -f $src/oma-thin/$pr && ! -L $src/oma-thin/$pr ]] && read -r got pack rest < "$src/oma-thin/$pr" &&
    [[ $got == "$head" && -z $rest && $pack =~ ^pack-[0-9a-f]{40}\.idx$ ]] || return 1
  thin_shallow "$MYREPO" "$head" && thin_pack_in "$MYREPO" "$src/objects/pack/${pack%.idx}" &&
    $G --no-lazy-fetch cat-file -e "$head^{commit}" 2>/dev/null
}

# The leader: every request's checked file, from the slot that asked (or by its id from GitHub: a pooled request has no
# slot objects). A file that cannot be had leaves its own request unbuilt.
thin_blobs() {  # $1 seconds for GitHub
  local R P H F M PID B64 SRC blob
  local -a want=()
  for R in "${REQS[@]}"; do
    IFS=$'\t' read -r P H F M PID B64 SRC < "$Q/req/$R" 2>/dev/null || continue
    blob=$($G --no-lazy-fetch rev-parse -q --verify "$H:$F" 2>/dev/null) && [[ $blob =~ ^[0-9a-f]{40}$ ]] || continue
    ! $G --no-lazy-fetch cat-file -e "$blob^{blob}" 2>/dev/null || continue
    if [[ $SRC != - && -d $SRC/objects ]] &&
       GIT_NO_LAZY_FETCH=1 git --git-dir="$SRC" cat-file blob "$blob" > gm_thin.blob 2>/dev/null &&
       [[ $($G hash-object --no-filters --stdin < gm_thin.blob) == "$blob" ]] &&
       $G hash-object -w --no-filters --stdin < gm_thin.blob > /dev/null; then continue; fi
    want+=("$blob")
  done
  rm -f gm_thin.blob
  (( ${#want[@]} == 0 )) || thin_fetch "$1" "${want[@]}" > /dev/null 2>&1 || return 1
}

# The leader: every waiting request's head and file that is not here yet. $1 seconds for GitHub.
thin_heads() {
  local R P H F M PID B64 SRC n=0 linked=0 rc=0 end=$(( SECONDS + $1 ))
  local rest_unread=0
  local -a want=() keep=() gone=() ids=()
  local -A pull=()
  for R in "${REQS[@]}"; do
    IFS=$'\t' read -r P H F M PID B64 SRC < "$Q/req/$R" 2>/dev/null || continue
    [[ $P =~ ^[1-9][0-9]*$ && $H =~ ^[0-9a-f]{40}$ ]] || continue
    n=$(( n + 1 ))
    ! $G --no-lazy-fetch cat-file -e "$H^{commit}" 2>/dev/null || continue
    if [[ $R == *.alt ]]; then
      # An alternate head was read whole by its slot, and the push sends its objects: it is copied whole.
      [[ $SRC == - || ! -d $SRC ]] || timeout -k 2 20 $G fetch -q --no-tags --depth 1 "--negotiation-tip=$(thin_have)" \
        "file://$SRC" "refs/oma/req/$P" 2>/dev/null || :
    elif thin_link "$P" "$H" "$SRC"; then linked=$(( linked + 1 ))
    elif [[ ${late_heads[refs/pull/$P/head]:-} == "$H" ]]; then ids+=("$H")
    else want+=("refs/pull/$P/head"); pull[$R]="refs/pull/$P/head"; fi
  done
  gm_count gmthinlink "$linked"; gm_count gmthingh "${#want[@]}"
  if (( ${#want[@]} )); then
    gm_tick gmthinfetch
    rest_unread=0
    if rest_ask "$1" rest_heads thin_fetch "${want[@]}" > gm_thin.refs; then gm_tick gmthingot
    else rc=1; gm_tick gmthinfail; fi
    # The few heads that REST did not give: one Git read in what is left of the time. Those it does not bring stay out.
    if (( ! rc && rest_unread )); then
      want=()
      for R in "${!pull[@]}"; do
        read -r P H _ < "$Q/req/$R" 2>/dev/null && ! $G --no-lazy-fetch cat-file -e "$H^{commit}" 2>/dev/null || continue
        want+=("${pull[$R]}")
      done
      if (( ${#want[@]} )); then
        gm_count gmrestheadsgit "${#want[@]}"
        (( end - SECONDS >= 5 )) &&
          THIN_TRIES=1 thin_ask "$(( end - SECONDS < 20 ? end - SECONDS : 20 ))" thin_fetch "${want[@]}" >> gm_thin.refs || rc=1
      fi
    fi
    # A pull request with no ref on GitHub any more goes back to its review alone, as one whose head moved.
    for R in "${REQS[@]}"; do
      if [[ -n ${pull[$R]:-} ]] && grep -qxF -- "-"$'\t'"${pull[$R]}" gm_thin.refs; then gone+=("$R"); else keep+=("$R"); fi
    done
    rm -f gm_thin.refs
    if (( ${#gone[@]} )); then GROUP_NOTE=head finish_group DEFER "${gone[@]}"; REQS=("${keep[@]}"); fi
  fi
  # Heads whose ref GitHub never updated (late_heads, git_merge.sh confirm_paced_refs) are read by their ids, after the
  # others: an id that GitHub does not give stops the whole read. One that is not read goes back to its review alone.
  if (( ${#ids[@]} )); then
    gm_count gmlateids "${#ids[@]}"
    (( end - SECONDS < 5 )) || THIN_TRIES=2 thin_ask "$(( end - SECONDS < 30 ? end - SECONDS : 30 ))" thin_fetch "${ids[@]}" > /dev/null ||
      for H in "${ids[@]}"; do
        (( ${#ids[@]} > 1 && end - SECONDS >= 5 )) || break
        THIN_TRIES=1 thin_ask "$(( end - SECONDS < 10 ? end - SECONDS : 10 ))" thin_fetch "$H" > /dev/null || :
      done
    keep=(); gone=()
    for R in "${REQS[@]}"; do
      if IFS=$'\t' read -r P H _ < "$Q/req/$R" 2>/dev/null && [[ ${late_heads[refs/pull/$P/head]:-} == "$H" ]] &&
         ! $G --no-lazy-fetch cat-file -e "$H^{commit}" 2>/dev/null; then gone+=("$R"); else keep+=("$R"); fi
    done
    if (( ${#gone[@]} )); then GROUP_NOTE=head finish_group DEFER "${gone[@]}"; REQS=("${keep[@]}"); fi
  fi
  thin_blobs "$1" || rc=1
  return "$rc"
}

# Is any waiting request's head here? With none there is nothing to build.
thin_any() {
  local R P H rest
  for R in "${REQS[@]}"; do
    IFS=$'\t' read -r P H rest < "$Q/req/$R" 2>/dev/null || continue
    ! $G --no-lazy-fetch cat-file -e "$H^{commit}" 2>/dev/null || return 0
  done
  return 1
}

# fetch_paced_refs with thin heads: main whole and first, then the heads; each live answer in its private ref. thin_gone
# names the pull requests that have no ref on GitHub any more (their private ref is removed), also when the read fails.
declare -A thin_gone=() late_heads=()
thin_paced_refs() {  # $1 seconds, $2 namespace
  local seconds=$1 ns=$2 i at=0 end=$(( SECONDS + $1 )) oid ref linked=0 rc=0
  thin_gone=()
  local -A slot=()
  local -a refs=()
  # (what the waiting slots have here is not read again below: only its ref is)
  for i in "${!REQS[@]}"; do
    local P H F M PID B64 SRC
    IFS=$'\t' read -r P H F M PID B64 SRC < "$Q/req/${REQS[i]}" 2>/dev/null || continue
    $G --no-lazy-fetch cat-file -e "$H^{commit}" 2>/dev/null || ! thin_link "$P" "$H" "${SRC:--}" || linked=$(( linked + 1 ))
  done
  gm_count gmthinlink "$linked"
  if [[ ${group_refs[0]:-} == refs/heads/main ]]; then
    thin_ask "$seconds" thin_main --no-write-fetch-head --refmap= origin "+refs/heads/main:refs/oma/$ns/0" || return 1
    at=1
  fi
  for (( i = at; i < ${#group_refs[@]}; i++ )); do slot[${group_refs[i]}]=$i; refs+=("${group_refs[i]}"); done
  if (( ${#refs[@]} )); then
    (( end - SECONDS >= 2 )) || return 1
    thin_ask "$(( end - SECONDS ))" thin_fetch "${refs[@]}" > gm_thin.refs || rc=1
    while IFS=$'\t' read -r oid ref; do [[ $oid != - ]] || thin_gone[$ref]=1; done < gm_thin.refs
    if (( rc )); then rm -f gm_thin.refs; return 1; fi
    while IFS=$'\t' read -r oid ref; do
      [[ $oid != - ]] || oid=0000000000000000000000000000000000000000
      printf 'update refs/oma/%s/%s %s\n' "$ns" "${slot[$ref]}" "$oid"
    done < gm_thin.refs |
      $G update-ref --stdin || { rm -f gm_thin.refs; return 1; }
    rm -f gm_thin.refs
  fi
  (( end - SECONDS < 2 )) || thin_blobs "$(( end - SECONDS ))" || :
}

# When the worker is done: no thin head stays named in the slot, where a later read would offer it as a have.
thin_forget() {
  local ref
  rest_settle
  rm -rf -- "$PWD/gm-rest.git" "$PWD/gm_rest_heads" "$PWD/gm_rest.ask" "$PWD/gm_rest.got"
  $G for-each-ref --format='delete %(refname)' "refs/oma/req/$PR" refs/oma/paced refs/oma/paced-growth refs/oma/git-ahead 2>/dev/null |
    $G update-ref --stdin 2>/dev/null || :
}
