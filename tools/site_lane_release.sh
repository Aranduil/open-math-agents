#!/usr/bin/env bash
# The claims a site lane still held when its job was cut (cancelled, killed, out of time), given back to the site's queue
# at once (batch-pr.yml, "Give the lane's claims back"; tools/site_lane.sh SITE_LANE_AHEAD=1 keeps the record). Without it
# their files wait for the leases to end, up to an hour. Env: BC (the lane's), REPO, the job's OIDC token.
# $BC.ov/held/<n>: "claim=<id>" and "receipts=<numbers>", there from just before the claim until every file of it is
# reported. First whatever still runs of the lane is stopped (its loop, then its claims), so nothing lands or renews
# behind the give-back. Then each claim goes back through the site lane split's own give-back (tools/site_split.sh
# split_release): it reads main first, so a file that landed is reported landed, never given back; a claim that holds
# nothing any more is left alone. No record: nothing to do. Never fails the job: what could not go back lapses as before.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
log() { echo "$(date -u +%H:%M:%S) site lane release: $*" >&2; }
ov="${BC:?}.ov"; wait_s=${SITE_LANE_RELEASE_WAIT:-10}; [[ $wait_s =~ ^[0-9]{1,3}$ ]] || wait_s=10
held=(); for f in "$ov/held"/*; do [[ -s $f && ${f##*/} =~ ^[0-9]+$ ]] && held+=("${f##*/}"); done
(( ${#held[@]} )) || { log "no claim left behind"; exit 0; }
# same <pid> <start time>: that very process still runs (a pid used again by another one is never touched)
same() {
  local s; [[ $1 =~ ^[1-9][0-9]*$ && -n $2 ]] || return 1
  s=$(cat "/proc/$1/stat" 2> /dev/null) && [[ -n $s ]] || return 1
  s=${s##*) }; set -- "$1" "$2" $s; [[ $3 != Z && ${22} == "$2" ]]
}
tree() { local c; echo "$1"; for c in $(ps -o pid= --ppid "$1" 2> /dev/null); do tree "$c"; done; }
pids=(); for f in "$ov/lane.pid" $(printf "$ov/%s.pid\n" "${held[@]}"); do
  p="" s=""; read -r p s 2> /dev/null < "$f" || :
  # (the lane's loop alone; a claim with all it runs, a push in flight included)
  same "$p" "$s" || continue
  if [[ $f == */lane.pid ]]; then all=$p; else all=$(tree "$p"); fi
  kill -TERM $all 2> /dev/null; pids+=("$p $s")
done
for (( t = 0; t < wait_s && ${#pids[@]}; t++ )); do
  left=(); for f in "${pids[@]}"; do same ${f% *} ${f#* } && left+=("$f"); done; pids=("${left[@]}")
  (( ${#pids[@]} )) && sleep 1
done
for f in "${pids[@]}"; do same ${f% *} ${f#* } && kill -KILL $(tree "${f% *}") 2> /dev/null; done
tmp=$(mktemp -d) || exit 0; trap 'rm -rf "$tmp"' EXIT
jobs=()
for n in "${held[@]}"; do
  c=$(sed -n 's/^claim=//p' "$ov/held/$n" | head -1)
  [[ $c =~ ^c[0-9]{15,24}$ ]] || { log "claim $n: its record is not readable: left to lapse"; continue; }
  # (no receipts named: those the site says the claim still holds, with their needsLocal marks. All at once, each in a directory of its own; 420 s, 300 of them kept for the report: two minutes to read main)
  ( mkdir -p "$tmp/$n/ws"
    if WS="$tmp/$n/ws" BC="$tmp/$n/bc" SITE_SPLIT=release SITE_SPLIT_CLAIM_ID="$c" SITE_SPLIT_RECEIPTS="" SITE_SPLIT_NEEDLOC="" \
         SITE_SPLIT_LANDED="" SITE_SPLIT_RELEASE_BUDGET="${SITE_SPLIT_RELEASE_BUDGET:-420}" bash "$ROOT/tools/site_batch.sh"; then
      log "claim $n ($c): done"; rm -f "$ov/held/$n"
    else log "claim $n ($c): not given back: it lapses within the hour"; fi ) &
  jobs+=("$!")
done
(( ${#jobs[@]} == 0 )) || wait "${jobs[@]}"
exit 0
