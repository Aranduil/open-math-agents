# shellcheck shell=bash
# tools/rest_merge.sh: the group leader merges its finished group with GitHub's REST merge, one pull request at a time,
# while GitHub refuses Git pushes. Sourced by tools/git_merge.sh; the requests are made by tools/rest_merge.py.
# Trusted, it never runs pull request code.
#
# 28 Dec: from 20:08Z every group push (34 requests) ended in "fatal error in commit_refs" with main unmoved, while REST merges of
# single pull requests went through.
# It acts only after a group push that GitHub refused (429) or left unanswered with main read again and unmoved, and for
# 15 minutes after one instead of the push. The group is the one built and checked for that push, on the live main.
# Only new files: a replacement of a proof, a physics problem's file (.pin) and a handed-off review keep the Git push.
# 29 Dec, 04:33-06:56Z: series of 9 to 27 requests merged 3.2 on average. The others could land by Git only: replacements,
# kept up to 13 minutes in their slot without being asked for, and pull requests that GitHub refuses here every time, back in
# a slot 2 minutes after each refusal. Both now give their place back at once, noted (rest-merge-git-only, rest-merge-refused),
# and the retry sweep can defer a saved turn for up to half an hour while its fallback is configured, including a brief REST pause.
# Each merged request gets its result at once, so its own worker credits it as after a push.
# Switch: .github/merger-rest-push, one line "on <expiry> [merges a minute]" (a 10-digit Unix time; 1 to 8, 1 if not
# given), read from the merger's own checkout before every merge. Absent, past or anything else: off, as today.
# At GitHub's first limit or unexpected refusal it stops until that line is changed (rest-merge-stopped holds the line).
# 29 Dec: the whole group in one update of main (tools/api_land.py), tried before the merges one by one. The commits built and
# checked here for the push are made again on GitHub through its REST Git calls, each with the same id, then main is moved to
# the last one, never by force: the commits that a push would have landed, replacements too, so everything after it is as after
# a push. Two calls a pull request and one more, all of them "content" to GitHub, which allows about 500 an hour: counted with
# the merges one by one, one call each, which may use what this route leaves (content-calls).
# Only in the 15 minutes after a refused or unanswered push, on a main read again and unmoved. In any doubt nothing has
# moved main, and the merges one by one or the next push follow. An update without an answer: main is read, as after a push.
# Switch: .github/merger-api-land, one line "on <expiry>" (a 10-digit Unix time). Absent, past or anything else: off.
# A limit of GitHub's, an unexpected refusal, two pull requests refused in a row or another id than ours stops it until that
# line is changed (api-land-stopped).
route_on() {  # what both routes need
  local root=${GITHUB_WORKSPACE:-}
  [[ -n $root && ! -e $root/budget_low && ${OMA_WRITER_SPACING:-} == 1 && ${GH_HOST:-github.com} == github.com &&
     -n ${GH_TOKEN_BASE:-} && -x ${GH_BIN:-} ]] && ! publisher_owns_main &&
    # (.github/merger-api-merge on: verdict_one.sh merges through the API itself, at its own pace. Never both)
    ! merger_api_merge_gap > /dev/null
}
api_land_on() {
  local root=${GITHUB_WORKSPACE:-} stopped=""
  local -a ctl=()
  route_on && [[ -r base/tools/api_land.py ]] && { mapfile -t ctl < "$root/base/.github/merger-api-land"; } 2>/dev/null &&
    (( ${#ctl[@]} == 1 )) && [[ ${ctl[0]} =~ ^on\ ([1-9][0-9]{9})$ ]] && (( $(date +%s) < BASH_REMATCH[1] )) || return 1
  if [[ -e $root/api-land-stopped ]]; then
    { read -r stopped < "$root/api-land-stopped"; } 2>/dev/null && [[ $stopped != "${ctl[0]}" ]] || return 1
  fi
  [[ -z $(find "$root/api-land-wait" -mmin -5 2>/dev/null) ]] || return 1
  API_LAND_LINE=${ctl[0]}
}
git_push_refused_recently() { [[ -n $(find "$GITHUB_WORKSPACE/git-push-refused-at" -mmin -15 2>/dev/null) ]]; }
api_land_first() { api_land_on && git_push_refused_recently; }
# GitHub has just refused this group's push, main read again and unmoved: the window goes back, and the group is read and built
# once more, for api_land_group.
api_land_after() {
  (( ! ${handoff_request:-0} && ! ${#alt_prs[@]} )) && api_land_on && api_land_time > /dev/null && writer_clock_restore &&
    : > "$GITHUB_WORKSPACE/git-push-refused-at"
}
api_land_time() {  # the seconds for one landing (this worker is stopped at 1200 s; a transport at merger_push_kill)
  local now left kill
  [[ ${OMA_VERDICT_T0:-} =~ ^[1-9][0-9]{9}$ ]] && now=$(date +%s) && kill=$(merger_push_kill) || return 1
  left=$(( 1080 - now + OMA_VERDICT_T0 )); (( left < kill - 10 )) || left=$(( kill - 10 ))
  (( left >= 50 )) && echo "$left"
}
# 0: TIP is on main. 1: it is not. 2: it is not, and main is another one. 3: not known. 4: it is not, one request went back,
# the others can be built again now. 5: it is not, and a push would do no better: what the merges one by one do not take keeps
# its turn.
api_land_group() {
  local said="" word commit left t=$SECONDS R S X P H rest rc=1 found="" was="" line="" before="${GITHUB_WORKSPACE:-}/api-land-refused"
  api_land_first && (( ! ${handoff_request:-0} && ! ${#alt_prs[@]} )) && [[ -n ${verified_main:-} && $verified_main == "$MAIN" ]] &&
    left=$(api_land_time) || return 1
  said=$(export OMA_CONTENT_CALLS="$GITHUB_WORKSPACE/content-calls" OMA_API_OBJECT_WAIT="$GITHUB_WORKSPACE/rest-wait"
         OMA_ORDINARY_GROUP_TURN=1 writer_transport python3 -I base/tools/api_land.py "$MYREPO" "$MAIN" "$TIP" "$left" \
           "$GITHUB_WORKSPACE/base/.github/merger-api-land") && rc=0 || { rc=$?; (( rc != 75 )) || return 1; }   # (75: not our turn)
  IFS=$'\t' read -r word commit <<< "$said" || :
  if [[ $word == landed && $rc == 0 ]]; then transfer_note+=" api-land"; push_clean=1
  elif [[ -z $word || $word == lost || $word == landed ]]; then   # (or cut short: main says it)
    word=lost
    # (the merges one by one take over for five minutes; without them this route is all there is)
    ! rest_merge_on || : > "$GITHUB_WORKSPACE/api-land-wait"
    if shared_push_landed; then transfer_note=" shared-refs-confirmed"; word=lost-landed rc=0
    elif (( main_passed )); then writer_clock_restore || :; rc=2
    elif [[ $last_observed_main != "$MAIN" ]]; then rc=3
    else writer_clock_restore || :; rc=5; fi   # (should it still arrive, it lands these very commits, or nothing)
  else
    rc=1; writer_clock_restore || :
    case $word in
      moved) rc=2 ;;
      limit) [[ $commit == hour ]] || { printf '%s\n' "$API_LAND_LINE" > "$GITHUB_WORKSPACE/api-land-stopped"; : > "$GITHUB_WORKSPACE/rest-merge-wait"; }
             : > "$GITHUB_WORKSPACE/api-land-wait" ;;
      stop) printf '%s\n' "$API_LAND_LINE" > "$GITHUB_WORKSPACE/api-land-stopped" ;;
      refused)   # its request alone goes back, for half an hour, and the others are built again for this route, once
        rc=5
        while IFS=$'\t' read -r R S X; do
          [[ $S == OK && $X == "$commit" ]] && IFS=$'\t' read -r P H rest 2>/dev/null < "$Q/req/$R" && { found=$R; break; }
        done < gm_results
        [[ -n $found ]] || P=0 H=$commit   # (its worker is gone)
        word+=" #$P"
        IFS=$'\t' read -r was line 2>/dev/null < "$before" || :
        if [[ -n $was && $line == "$API_LAND_LINE" && ${was%%.*} != "$P" ]]; then
          # Two pull requests in a row, nothing landed between them: it is not about them. Neither is kept out for it.
          printf '%s\n' "$API_LAND_LINE" > "$GITHUB_WORKSPACE/api-land-stopped"
          rm -f "$before" "$GITHUB_WORKSPACE/rest-merge-refused/$was"; word+=" after #${was%%.*}: stopped"
        else
          printf '%s\t%s\n' "$P.$H" "$API_LAND_LINE" > "$before"
          if [[ -n $found ]]; then
            mkdir -p "$GITHUB_WORKSPACE/rest-merge-refused" && echo api > "$GITHUB_WORKSPACE/rest-merge-refused/$P.$H" || :
            finish_group DEFER "$found"
          fi
          (( api_again || TRY >= 10 )) || { api_again=1; rc=4; }
        fi ;;
      *) : > "$GITHUB_WORKSPACE/api-land-wait" ;;
    esac
  fi
  (( rc )) || rm -f "$before"
  rest_merge_log "whole group: $word${commit:+ ${commit:0:12}} requests=${#REQS[@]} s=$(( SECONDS - t ))"
  return "$rc"
}
rest_merge_configured() {
  local root=${GITHUB_WORKSPACE:-} mode="" expiry="" rate="" extra="" stopped=""
  local -a ctl=()
  route_on && [[ -r base/tools/rest_merge.py ]] &&
    { mapfile -t ctl < "$root/base/.github/merger-rest-push"; } 2>/dev/null && (( ${#ctl[@]} == 1 )) || return 1
  read -r mode expiry rate extra <<< "${ctl[0]}"
  [[ $mode == on && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ && ${rate:=1} =~ ^[1-8]$ ]] &&
    (( $(date +%s) < expiry )) || return 1
  if [[ -e $root/rest-merge-stopped ]]; then
    { read -r stopped < "$root/rest-merge-stopped"; } 2>/dev/null || return 1
    [[ $stopped != "${ctl[0]}" ]] || return 1
  fi
  REST_MERGE_LINE=${ctl[0]} REST_MERGE_RATE=$rate
}
rest_merge_on() {
  rest_merge_configured && [[ -z $(find "$GITHUB_WORKSPACE/rest-merge-wait" -mmin -5 2>/dev/null) ]]
}
rest_merge_first() {  # a push was refused in the last 15 minutes: REST before the next one
  rest_merge_on && git_push_refused_recently
}
rest_merge_after() { rest_merge_on && : > "$GITHUB_WORKSPACE/git-push-refused-at"; }  # GitHub has just refused this group's push
rest_merge_room() {  # what one series can merge (240 s), and four more: some of the oldest may have to wait for Git
  if api_land_first; then echo 36; return; fi   # (73 calls: GitHub allows about 80 a minute that create content)
  rest_merge_first && printf '%s\n' "$(( REST_MERGE_RATE * 4 + 4 ))"
}
rest_merge_log() {
  echo "rest merge: $1" >&2
  [[ ! -f ${GITHUB_WORKSPACE:-}/merger_out.txt ]] ||
    printf '%s rest merge: %s\n' "$(date -u +%H:%M:%S)" "$1" >> "$GITHUB_WORKSPACE/merger_out.txt" || :
}
# The requests of the group without an answer (gone) keep their turn while their worker has the time for another try; then they
# are reviewed again. The caller's: gone, keep, back.
rest_merge_keep() {
  local R born age now; now=$(date +%s)
  for R in "${REQS[@]}"; do
    [[ -z ${gone[$R]:-} && -f $Q/req/$R ]] || continue
    born=${R#.}; born=${born:0:10}   # (a pinned or pooled request's name starts with a dot)
    [[ $born =~ ^[1-9][0-9]{9}$ ]] || { finish_group DEFER "$R"; back=$(( back + 1 )); continue; }
    age=$(( now - born + 90 ))
    if (( age < 780 )); then keep+=("$R"); else finish_group DEFER "$R"; back=$(( back + 1 )); fi
  done
}
api_land_keep() {
  local back=0; local -a keep=(); local -A gone=()
  rest_merge_keep
  rest_merge_log "not landed: kept=${#keep[@]} back=$back requests=${#REQS[@]}"
}
# 0: a series was made and every request of the group is answered or keeps its turn. 1: nothing was asked of GitHub.
rest_merge_group() {
  local R S X P H F M rest word="" merged=0 back=0 now t=$SECONDS left
  local -a keep=() noted=() only=()
  local -A gone=()
  (( ! ${handoff_request:-0} && ! ${#alt_prs[@]} )) && [[ -n ${verified_main:-} && $verified_main == "$MAIN" ]] || return 1
  # (this worker is stopped at 1200 s)
  [[ ${OMA_VERDICT_T0:-} =~ ^[1-9][0-9]{9}$ ]] && now=$(date +%s) && left=$(( 1100 - now + OMA_VERDICT_T0 )) || return 1
  (( left < 240 )) || left=240
  (( left >= 60 )) || return 1
  : > gm_rest_rows
  while IFS=$'\t' read -r R S X; do
    [[ $S == OK && $R =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] || continue
    IFS=$'\t' read -r P H F M rest 2>/dev/null < "$Q/req/$R" || continue
    [[ ${confirmed[$R]:-} == "$H" ]] || continue
    if [[ $M == replace ]]; then ! api_land_on || continue; only+=("$R"$'\t'"$P.$H"); continue; fi
    [[ $M == new ]] || continue
    [[ -z $(find "$GITHUB_WORKSPACE/rest-merge-refused/$P.$H" -mmin -30 2>/dev/null) ]] || { noted+=("$R"); continue; }
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$X" "$P" "$H" "$F" "$R" "$Q/req/$R" >> gm_rest_rows
  done < gm_results
  [[ -s gm_rest_rows ]] || (( ${#noted[@]} )) || return 1
  # A pull request that GitHub refused in the last half hour gives its place back: only a Git push can land it.
  for R in "${noted[@]}"; do finish_group DEFER "$R"; gone[$R]=1; back=$(( back + 1 )); done
  if (( ${#only[@]} )) && mkdir -p "$GITHUB_WORKSPACE/rest-merge-git-only"; then
    for X in "${only[@]}"; do
      R=${X%%$'\t'*}; : > "$GITHUB_WORKSPACE/rest-merge-git-only/${X#*$'\t'}" || continue
      finish_group DEFER "$R"; gone[$R]=1; back=$(( back + 1 ))
    done
  fi
  if [[ ! -s gm_rest_rows ]]; then word=refused; else
  while IFS=$'\t' read -r S R X; do
    case $S in
      OK) [[ $X =~ ^[0-9a-f]{40}$ ]] || { S=DEFER; X=-; }
          printf '%s\t%s\n' "$S" "$X" > "$Q/res/.$R"; mv "$Q/res/.$R" "$Q/res/$R"; rm -f "$Q/req/$R"
          gone[$R]=1; merged=$(( merged + 1 )) ;;
      DEFER) finish_group DEFER "$R"; gone[$R]=1; back=$(( back + 1 )) ;;
      END) word=$R ;;
    esac
  done < <(OMA_REST_MERGE_CLOCK="$GITHUB_WORKSPACE/rest-merge-last" OMA_REST_MERGE_REFUSED="$GITHUB_WORKSPACE/rest-merge-refused" \
             OMA_API_OBJECT_WAIT="$GITHUB_WORKSPACE/rest-wait" OMA_CONTENT_CALLS="$GITHUB_WORKSPACE/content-calls" timeout -k 5 "$(( left + 60 ))" \
             python3 -I base/tools/rest_merge.py "$MYREPO" "$MAIN" "$left" "$GITHUB_WORKSPACE/base/.github/merger-rest-push" < gm_rest_rows)
  fi
  case ${word:-none} in
    done|time|moved|refused) ;;
    stop) printf '%s\n' "$REST_MERGE_LINE" > "$GITHUB_WORKSPACE/rest-merge-stopped" ;;
    wait) (( merged )) || : > "$GITHUB_WORKSPACE/rest-merge-wait" ;;   # (GitHub merges: no pause, the next series is one more try)
    *) : > "$GITHUB_WORKSPACE/rest-merge-wait"
       if [[ -z $word ]]; then   # (ended by force: a merge may be on its way. Every request of the series is read again)
         while IFS=$'\t' read -r _ _ _ _ R _; do
           [[ -n ${gone[$R]:-} ]] || { finish_group DEFER "$R"; gone[$R]=1; back=$(( back + 1 )); }
         done < gm_rest_rows
       fi ;;
  esac
  # The refused push gives its window back: the next series is no push and waits for none.
  [[ ! -e ${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push}.before ]] || writer_clock_restore || :
  rest_merge_keep
  rest_merge_log "end=${word:-none} merged=$merged back=$back kept=${#keep[@]} requests=${#REQS[@]} s=$(( SECONDS - t ))"
  return 0
}
