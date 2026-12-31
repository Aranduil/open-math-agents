# Sourced by tools/verdict_one.sh, tools/merger_loop.sh and tools/backlog_pass.sh (trusted code; never PR content).
# flagged_hold <id> <main checkout>...: succeeds, printing "held: statement <id> is flagged", when <id> is a key of the
# "flagged" map of content/open_review.json (or content/community_review.json) on main and main has no proofs/<id>.lean
# yet. Such a proof gets no verdict, comment, close or merge from the merger (like tools/merger_hold.txt) until the flag
# is resolved (the id leaves "flagged") or a person merges a proof by hand, or the owner releases that one pull request
# (.github/merger-flag-release on main, flaghold_released_set below: only when the trusted caller also gives
# repo=<owner/name> pr=<number> head=<sha>; without them, as in every call before 31 Dec 2026, nothing is ever
# released). Statements, reductions and replacements of a
# proof already on main are never held. Everything is read from the commit HEAD of the first checkout given that is a
# readable git repository (main as the merger last pulled it, not the worktree, which can hold the checked file), or
# from its files when it has no git; a pull request's own copy of these files is never read. No API call.
# Workers on the same Actions runner can reuse the flagged keys of an immutable
# review blob. JSON-encoded keys keep a newline inside a key on a single line.
flagged_in_review_blob() {
  local dir=$1 blob=$2 id=$3 cache index tmp status
  if [[ -n ${RUNNER_TEMP:-} ]]; then
    cache="$RUNNER_TEMP/oma-flagged-keys"; index="$cache/$blob"
    if [[ ! -f $index ]] && mkdir -p "$cache" 2>/dev/null && tmp=$(mktemp "$index.tmp.XXXXXXXX" 2>/dev/null); then
      if (set -o pipefail; git -C "$dir" cat-file blob "$blob" | jq -c '(.flagged // {}) | objects | keys_unsorted[]') > "$tmp" 2>/dev/null; then
        mv -f "$tmp" "$index" 2>/dev/null || true
      fi
      rm -f "$tmp" 2>/dev/null || true
    fi
    if [[ -f $index && -r $index ]]; then
      LC_ALL=C grep -Fxq -- "\"$id\"" "$index" 2>/dev/null && return 0
      status=$?; [[ $status == 1 ]] && return 1
    fi
  fi
  (set -o pipefail; git -C "$dir" cat-file blob "$blob" |
    jq -e --arg id "$id" '(.flagged // {}) | type == "object" and has($id)') >/dev/null 2>&1
}

# The owner's release list (31 Dec 2026): .github/merger-flag-release on main names single pull requests whose NEW
# proof of a flagged statement gets its ordinary review all the same (the oldest pull request of the statement, chosen
# by the owner). One row per pull request, exactly five fields separated by one space, nothing else on the line:
#   <owner/name> <pull request number> <40-hex head> proofs/<id>.lean <40-hex blob of the statement file on main>
# Lines starting with "#" and empty lines are not rows. The statement file is the proof's prerequisite as
# tools/verdict_one.sh prerequisite_of names it: reductions/<x.Rn>.lean for <id> = <x.Rn>.H1-4, else statements/<id>.lean.
# Default: nothing is released. With no file, or no row, every hold is exactly as without these lines.
#
# flaghold_blob_at <checkout> <commit> <path>: the blob id of <path> in that commit, only when it is a regular file
# (mode 100644: not executable, a link, a directory or a submodule). Object ids from the tree: no worktree file is read.
flaghold_blob_at() {
  local row
  [[ ${2:-} =~ ^[0-9a-f]{40}$ && -n ${3:-} ]] || return 1
  row=$(git -C "$1" --literal-pathspecs ls-tree "$2" -- "$3" 2>/dev/null) || return 1
  [[ $row =~ ^100644\ blob\ ([0-9a-f]{40})$'\t'(.+)$ && ${BASH_REMATCH[2]} == "$3" ]] || return 1
  printf '%s\n' "${BASH_REMATCH[1]}"
}

# The one parser of the list. Reads the rows on stdin, prints "<pr> <head> <id> <statement blob> <statement path>" for
# every row, and only if the WHOLE list is valid for repository `repo`: any line that is not a comment, empty or an
# exact row, a row of another repository, a pull request listed twice or a proof path listed twice makes it print
# nothing and fail. Every comparison is of strings ("1e3" is not "1000"); a NUL byte arrives as \001, so its line fails.
FLAGHOLD_RELEASE_ROWS='
  /^#/ || /^$/ { next }
  { if (split($0, f, " ") != 5 || $0 != (f[1] " " f[2] " " f[3] " " f[4] " " f[5])) { bad = 1; exit }
    id = f[4]
    if (sub(/^proofs\//, "", id) != 1 || sub(/\.lean$/, "", id) != 1 || id !~ /^[A-Za-z0-9_.'"'"'-]+$/) { bad = 1; exit }
    if ((f[1] "") != (repo "") || f[2] !~ /^[1-9][0-9]*$/ || length(f[2]) > 9 ||
        f[3] !~ /^[0-9a-f]+$/ || length(f[3]) != 40 || f[5] !~ /^[0-9a-f]+$/ || length(f[5]) != 40) { bad = 1; exit }
    if ((("pr " f[2]) in seen) || (("id " id) in seen)) { bad = 1; exit }
    seen["pr " f[2]] = 1; seen["id " id] = 1
    path = "statements/" id ".lean"
    if (id ~ /.\.R[0-9][0-9]?\.H[1-4]$/) path = "reductions/" substr(id, 1, length(id) - 3) ".lean"
    row[++n] = f[2] " " f[3] " " id " " f[5] " " path }
  END { if (bad) exit 1; for (i = 1; i <= n; i++) print row[i] }'

# flaghold_released_set <checkout> <commit> <owner/name>: one "<pr> <head> <id>" line per pull request released at that
# commit, the same one the caller read the review files from: the list is the committed regular file of that commit
# (never a worktree copy, a directory without git or a pull request's file), it is valid as a whole
# (FLAGHOLD_RELEASE_ROWS), and the row's statement blob is that of the statement file in that same commit (a statement
# changed or removed since the owner's decision releases nothing). Prints nothing, and fails, on any doubt: a commit
# or repository that is not given or malformed, no list, another mode, a read that fails, an invalid list.
flaghold_released_set() {
  local dir=$1 c=${2:-} repo=${3:-} blob rows tree
  [[ $c =~ ^[0-9a-f]{40}$ && $repo =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] || return 1
  blob=$(flaghold_blob_at "$dir" "$c" .github/merger-flag-release) || return 1
  rows=$(set -o pipefail; git -C "$dir" cat-file blob "$blob" 2>/dev/null | LC_ALL=C tr '\000' '\001' |
           LC_ALL=C awk -v repo="$repo" "$FLAGHOLD_RELEASE_ROWS" 2>/dev/null) || return 1
  [[ -n $rows ]] || return 0
  # the statement files of the listed proofs in that commit, from one tree listing (no blob is read)
  tree=$(set -o pipefail; LC_ALL=C awk '{print $5}' <<< "$rows" | LC_ALL=C sort -u |
           xargs -r -d '\n' git -C "$dir" --literal-pathspecs ls-tree "$c" -- 2>/dev/null) || return 1
  LC_ALL=C awk -v tab='\t' '
    NR == FNR { i = index($0, tab); if (i) at[substr($0, i + 1)] = substr($0, 1, i - 1); next }
    (($5 "") in at) && at[$5 ""] == ("100644 blob " $4) { print $1, $2, $3 }' <(printf '%s\n' "$tree") <(printf '%s\n' "$rows")
}

# flagged_hold <id> [repo=<owner/name> pr=<number> head=<sha> [path=<checked file>]] <main checkout>...
# The three (or four) name=value arguments are the pull request being judged, given by the trusted caller from its own
# record of it; they are never taken as checkouts. Each must be given exactly once and be well formed, and the path,
# when given, must be proofs/<id>.lean: otherwise, and in the old call form without them, nothing is released.
flagged_hold() {
  local id=$1 dir src revision blob repo="" pr="" head="" path="" nr=0 np=0 nh=0 nf=0 given=0 released
  shift
  [[ $id =~ ^[A-Za-z0-9_.\'-]+$ ]] || return 1
  for dir in "$@"; do
    case $dir in
      repo=*) repo=${dir#repo=}; nr=$(( nr + 1 )) ;;
      pr=*) pr=${dir#pr=}; np=$(( np + 1 )) ;;
      head=*) head=${dir#head=}; nh=$(( nh + 1 )) ;;
      path=*) path=${dir#path=}; nf=$(( nf + 1 )) ;;
    esac
  done
  if (( nr == 1 && np == 1 && nh == 1 && nf <= 1 )) && [[ $pr =~ ^[1-9][0-9]{0,8}$ && $head =~ ^[0-9a-f]{40}$ ]] &&
     { (( nf == 0 )) || [[ $path == "proofs/$id.lean" ]]; }; then given=1; fi
  for dir in "$@"; do
    [[ $dir != repo=* && $dir != pr=* && $dir != head=* && $dir != path=* ]] || continue
    [[ -n $dir && -d $dir ]] || continue
    if revision=$(git -C "$dir" rev-parse -q --verify 'HEAD^{commit}' 2>/dev/null); then
      # an unreadable review file (a gc or reset running in that checkout) means: ask the next checkout
      git -C "$dir" cat-file -e "$revision:content/open_review.json" 2>/dev/null || continue
      git -C "$dir" cat-file -e "$revision:proofs/$id.lean" 2>/dev/null && return 1   # proved on main: nothing to hold
      for src in content/open_review.json content/community_review.json; do
        blob=$(git -C "$dir" rev-parse --verify "$revision:$src" 2>/dev/null) || continue
        if flagged_in_review_blob "$dir" "$blob" "$id"; then
          # released by the owner: this pull request, at this head, for this proof, in this same commit of main
          if (( given )) && released=$(flaghold_released_set "$dir" "$revision" "$repo" 2>/dev/null) &&
             LC_ALL=C grep -Fxq -- "$pr $head $id" <<< "$released"; then return 1; fi
          echo "held: statement $id is flagged ($src on main)"; return 0
        fi
      done
      return 1
    fi
    if [[ -e $dir/content/open_review.json ]]; then
      [[ -e $dir/proofs/$id.lean ]] && return 1
      for src in content/open_review.json content/community_review.json; do
        [[ -r $dir/$src ]] || continue
        if jq -e --arg id "$id" '(.flagged // {}) | type == "object" and has($id)' "$dir/$src" >/dev/null 2>&1; then
          echo "held: statement $id is flagged ($src on main)"; return 0
        fi
      done
      return 1
    fi
  done
  return 1
}

# flagged_reason <id> <main checkout>...: the flag's date and reason for <id> ("<date>: <reason>", one line, at most
# 600 characters), read like flagged_hold (HEAD of the first readable git checkout, else its files; never PR content).
# For the pull request's one waiting comment (tools/verdict_one.sh). Prints nothing when none is found.
flagged_reason() {
  local id=$1 dir src revision filter out
  shift
  [[ $id =~ ^[A-Za-z0-9_.\'-]+$ ]] || return 0
  filter='(.flagged // {}) | objects | .[$id] // empty | if type == "object" then
    [(.date // "" | tostring), (.reason // "" | tostring)] | map(select(. != "")) | join(": ") else tostring end'
  for dir in "$@"; do
    [[ -n $dir && -d $dir ]] || continue
    for src in content/open_review.json content/community_review.json; do
      out=$(if revision=$(git -C "$dir" rev-parse -q --verify 'HEAD^{commit}' 2>/dev/null); then
              git -C "$dir" cat-file blob "$revision:$src" 2>/dev/null
            else
              cat -- "$dir/$src" 2>/dev/null
            fi | jq -r --arg id "$id" "$filter" 2>/dev/null | tr -s '\r\n\t' '   ' | cut -c1-600) || out=""
      out=${out%% }
      [[ -n $out ]] && { printf '%s\n' "$out"; return 0; }
    done
    return 0
  done
  return 0
}

# Skipping repeated identical holds (merger_loop.sh, merger_pick.sh). A held run is not marked done, so every scan and
# batch pass queued it again and spent a slot on the same hold (1 Dec: 218 holds of 67 runs in 20 minutes, while 54 of
# 54 slots were busy). After a hold, flaghold_note saves in flaghold/<pr>.<head>.ctx what that hold depended on: the
# blobs of content/open_review.json and content/community_review.json and of proofs/<id>.lean (or "-") on main. The
# dispatcher drops a queued run of that PR and head (flaghold_skip_set) while the hold would recur: the proof blob is
# the same and either both review files are the same blobs or (they changed) the id is still a key of "flagged" in one
# of them, exactly flagged_hold's test, and the owner has not released that pull request and head
# (.github/merger-flag-release, above); for at most OMA_FLAGHOLD_RECHECK seconds (6 h) after the hold. A skipped run is
# not marked done either, so the scans find it again as before. A lifted flag, a proof of the id on main, unreadable
# review files or a new head make it eligible at once: verdict() then decides it exactly as without these lines.
# Only skips: never a verdict, merge, credit or comment.

# the keys of "flagged" that can be ids, one per line (a key with any other character can never equal one)
FLAGHOLD_KEYS='(.flagged // {}) | if type == "object" then keys[] | select(test("^[A-Za-z0-9_.'"'"'-]+$")) else empty end'

# flaghold_context <checkout> <id>: "<open_review blob> <community_review blob|-> <proofs/<id>.lean blob|->" read from
# the tree of the checkout's HEAD (object ids only: no blob is read). Fails when open_review.json is not on main.
flaghold_context() {
  local c or cr pf
  [[ $2 =~ ^[A-Za-z0-9_.\'-]+$ ]] || return 1
  c=$(git -C "$1" rev-parse -q --verify 'HEAD^{commit}' 2>/dev/null) || return 1
  or=$(git -C "$1" rev-parse -q --verify "$c:content/open_review.json" 2>/dev/null) || return 1
  cr=$(git -C "$1" rev-parse -q --verify "$c:content/community_review.json" 2>/dev/null) || cr=-
  pf=$(git -C "$1" rev-parse -q --verify "$c:proofs/$2.lean" 2>/dev/null) || pf=-
  printf '%s %s %s\n' "$or" "$cr" "$pf"
}

# flaghold_note <root> <pr> <head> <id>: after a flagged-statement hold, saves flaghold/<pr>.<head>.ctx as
# "v1 <pr> <head> <id> <context> <unix time>", only if flagged_hold holds <id> on <root>/base right now and the context
# is the same before and after that check (main did not move under it). Anything else saves nothing: no skip.
flaghold_note() {
  local root=$1 pr=$2 head=$3 id=$4 before after f
  [[ $pr =~ ^[1-9][0-9]{0,8}$ && $head =~ ^[0-9a-f]{40}$ && $id =~ ^[A-Za-z0-9_.\'-]+$ ]] || return 1
  f="$root/flaghold/$pr.$head.ctx"
  rm -f -- "$f"
  before=$(flaghold_context "$root/base" "$id") || return 1
  flagged_hold "$id" "$root/base" >/dev/null || return 1
  after=$(flaghold_context "$root/base" "$id") || return 1
  [[ $before == "$after" ]] || return 1
  mkdir -p "$root/flaghold" &&
    printf 'v1 %s %s %s %s %s\n' "$pr" "$head" "$id" "$after" "${EPOCHSECONDS:-$(date -u +%s)}" > "$f.tmp" &&
    mv -f -- "$f.tmp" "$f"
}

# flaghold_skip_set <root> <now> [<owner/name>]: one "<pr>.<head>" line per saved hold that still applies on main (<root>/base HEAD):
# same proofs/<id>.lean blob (or still none), and the same review-file blobs or the id still flagged in one of them
# (keys read once per pair of blobs, cached in flaghold/.flagged.<blobs>); younger than OMA_FLAGHOLD_RECHECK seconds;
# no verdict for the head (done/pr.<pr>.<head>). Malformed or foreign records are ignored. Prints nothing on any doubt.
flaghold_skip_set() {
  local root=$1 now=$2 repo=${3:-} dir="$1/flaghold" base="$1/base" c or cr max=${OMA_FLAGHOLD_RECHECK:-21600} key
  [[ $now =~ ^[1-9][0-9]{9}$ ]] || return 0
  [[ $max =~ ^[0-9]{1,6}$ ]] || max=21600
  compgen -G "$dir/*.ctx" >/dev/null || return 0
  c=$(git -C "$base" rev-parse -q --verify 'HEAD^{commit}' 2>/dev/null) || return 0
  or=$(git -C "$base" rev-parse -q --verify "$c:content/open_review.json" 2>/dev/null) || return 0
  cr=$(git -C "$base" rev-parse -q --verify "$c:content/community_review.json" 2>/dev/null) || cr=-
  find "$dir" -maxdepth 1 -type f -name '*.ctx' -exec awk '
    FNR == 1 && NF == 8 && $1 == "v1" && $2 ~ /^[1-9][0-9]*$/ && length($2) <= 9 && $3 ~ /^[0-9a-f]+$/ &&
      length($3) == 40 && $4 ~ /^[A-Za-z0-9_.'"'"'-]+$/ && $8 ~ /^[1-9][0-9]*$/ &&
      substr(FILENAME, length(FILENAME) - length($2 "." $3 ".ctx")) == "/" $2 "." $3 ".ctx"' {} + > "$dir/.skip.ctx" ||
    return 0
  [[ -s "$dir/.skip.ctx" ]] || return 0
  # proofs/<id>.lean on main for every saved id, from one tree listing (no blob read)
  awk '{print "proofs/" $4 ".lean"}' "$dir/.skip.ctx" | sort -u > "$dir/.skip.paths" || return 0
  xargs -r -d '\n' git -C "$base" --literal-pathspecs ls-tree "$c" -- < "$dir/.skip.paths" > "$dir/.skip.tree" ||
    return 0
  # the ids flagged on main now, when a review file differs from a saved hold's (flagged_hold's test, per id)
  local flagged="$dir/.flagged.$or.$cr"
  if [[ ! -e $flagged ]] && awk -v open_blob="$or" -v community_blob="$cr" \
      '$5 != open_blob || $6 != community_blob {found = 1} END {exit !found}' "$dir/.skip.ctx"; then
    rm -f -- "$dir"/.flagged.*
    { git -C "$base" cat-file blob "$or" | jq -r "$FLAGHOLD_KEYS" &&
      { [[ $cr == - ]] || git -C "$base" cat-file blob "$cr" | jq -r "$FLAGHOLD_KEYS"; }; } > "$flagged.tmp" 2>/dev/null &&
      mv -f -- "$flagged.tmp" "$flagged" || rm -f -- "$flagged.tmp"
  fi
  # the pull requests the owner released at this same commit (flaghold_released_set, for the repository the caller
  # gives as the third argument; none without it or on any doubt): their hold would not recur, so they are not skipped
  flaghold_released_set "$base" "$c" "$repo" > "$dir/.skip.released" 2>/dev/null || : > "$dir/.skip.released" || return 0
  awk -v open_blob="$or" -v community_blob="$cr" -v now="$now" -v max="$max" -v T="$dir/.skip.tree" -v F="$flagged" \
      -v R="$dir/.skip.released" '
    BEGIN { while ((getline line < T) > 0) { split(line, a, "\t"); split(a[1], m, " "); oid[a[2]] = m[3] }
            while ((getline line < F) > 0) held[line] = 1
            while ((getline line < R) > 0) released[line] = 1 }
    { pf = (("proofs/" $4 ".lean") in oid) ? oid["proofs/" $4 ".lean"] : "-"
      same = ($5 == open_blob && $6 == community_blob)
      if ((same || ($4 in held)) && $7 == pf && now - $8 >= 0 && now - $8 < max &&
          !(($2 " " $3 " " $4) in released)) print $2 "." $3 }' "$dir/.skip.ctx" |
    while IFS= read -r key; do [[ -e "$root/done/pr.$key" ]] || printf '%s\n' "$key"; done
}
