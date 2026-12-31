#!/usr/bin/env bash
# .github/merger-park (tools/merger_park.sh): a review whose request is in the leader's chain gives its copy of main back
# and only waits. The dispatcher's half with its production functions, then real workers behind a real leader against the
# local GitHub of tests/test_api_objects.sh: each lands once, and whatever goes wrong sends the review back.
set -euo pipefail
tests=$(cd "$(dirname "$0")" && pwd)
source <(sed '/^# GitHub answers Git: nothing is asked through REST/,$d' "$tests/test_api_objects.sh")
kids() { local k; for k in $(pgrep -P "$1"); do kids "$k"; echo "$k"; done; }   # (workers of a failed run would keep their file locks)
trap 'kill $(kids $$) 2>/dev/null || :; cleanup' EXIT
die() { echo "test_merger_park: $1" >&2; tail -n 25 "$fixture"/ws/merger_out.txt "$fixture"/*.log "$fixture"/*.err >&2 2>/dev/null || :; exit 1; }

# --- the switch and the dispatcher ---
(
  ROOT=$fixture/disp; mkdir -p "$ROOT/base/.github" "$ROOT/base/.git"; NOW=$(date +%s); END=$(( NOW + 9000 ))
  source "$here/tools/merger_workers.sh"; source "$here/tools/merger_park.sh"
  soon=$(( NOW + 3600 )); switch=$ROOT/base/.github/merger-park
  for what in "use 3 $soon=3" "use 28 $soon=28" "use 29 $soon=" "use 0 $soon=" "use 3 $(( NOW - 1 ))=" "use 3 $soon x=" "use 3=" "off=" "="; do
    printf '%s\n' "${what%=*}" > "$switch"
    [[ $(park_limit "$ROOT/base" "$NOW" || :) == "${what##*=}" ]] || die "switch '${what%=*}'"
  done
  declare -A SPID=() SYNCED=() SYNCED_AT=() SYNC_PIDS=() SYNC_RETRY=()
  SLOTS=2 TARGET_SLOTS=3 OMA_ORDER_MODE=use TRIAL_END=$soon ORDER_END=$soon TOOLS_REV=v SZ=10 HIGH_SLOT=6
  echo "$soon" > "$ROOT/extra_slots_until"; echo 3 > "$ROOT/slots_cap"
  review_disk_free() { echo 50000; }
  copy_review_checkout() { mkdir -p "$ROOT/base_$1/.git"; : > "$ROOT/base_$1/.git/HEAD"; }
  printf 'use 54 %s\n' "$soon" > "$ROOT/base/.github/merger-sparse-slots"
  for s in 1 2 3; do copy_review_checkout "$s"; echo "$s" > "$ROOT/base_$s/id"; SYNCED[$s]=v; SYNCED_AT[$s]=$NOW; mkdir "$ROOT/work_$s"; sleep 600 & SPID[$s]=$!; done
  trap 'kill ${SPID[@]} 2>/dev/null || :' EXIT
  pass() { park_admit "$NOW"; LIVE_SLOT_LIMIT=$(( TARGET_SLOTS + PARK_SLOTS )); park_moves; running_reviews; }
  # Off: a stray marker changes nothing, and no number past the target is used.
  rm -f "$switch"; touch "$ROOT/work_1/parked"; pass
  [[ $PARK_SLOTS$RUNNING_REVIEWS == 03 && -d $ROOT/base_1 && ! -e $ROOT/park-open && ! -e $ROOT/park-used ]] && ! can_admit_review_slot 4 || die "off"
  # On: 1's copy becomes 4's, a review can start there, and no copy is made for 5 (three copies stay three).
  printf 'use 3 %s\n' "$soon" > "$switch"; pass
  [[ $PARK_SLOTS$RUNNING_REVIEWS == 32 && ! -e $ROOT/base_1 && $(< "$ROOT/base_4/id") == 1 && ${SYNCED[4]} == v && -z ${SYNCED[1]:-} &&
     $(< "$ROOT/park-open") == "3 $NOW" ]] && can_admit_review_slot 4 && ready_review_slot 4 || die "moved"
  ! ready_review_slot 5 && [[ -z ${SYNC_PIDS[5]:-} && ! -e $ROOT/base_5 ]] || die "a fourth copy"
  mkdir "$ROOT/work_4"; sleep 600 & SPID[4]=$!; pass; ! can_admit_review_slot 5 || die "more reviews than the target"
  # The parked review ends: the number is free, and 4's copy comes home when its review ends too, also with the switch off.
  kill "${SPID[1]}"; wait "${SPID[1]}" 2>/dev/null || :; rm -f "$switch"; pass
  [[ $RUNNING_REVIEWS == 3 && -d $ROOT/base_4 && ! -e $ROOT/base_1 && ! -e $ROOT/park-open ]] && ! ready_review_slot 1 || die "off with a copy out"
  kill "${SPID[4]}"; wait "${SPID[4]}" 2>/dev/null || :; pass; pass
  [[ $(< "$ROOT/base_1/id") == 1 && ${SYNCED[1]} == v && ! -e $ROOT/base_4 && ! -e $ROOT/park-used ]] || die "not home"
  # Closed near the job's end, with a low budget, or where the last copies would not be sparse.
  printf 'use 3 %s\n' "$soon" > "$switch"; park_admit "$NOW"; (( PARK_SLOTS == 3 )) || die "open"
  END=$(( NOW + 800 )) park_admit "$NOW"; (( PARK_SLOTS == 0 )) || die "near the end"
  touch "$ROOT/budget_low"; park_admit "$NOW"; (( PARK_SLOTS == 0 )) || die "low budget"; rm "$ROOT/budget_low"
  # The decision store on, with no other writer asked for or at work: open. Closed on the next pass at any sign of one, or
  # while the store's undecided reviews are not known; open again after it.
  export OMA_DEDICATED_WRITER_STORE=1
  park_admit "$NOW"; [[ $PARK_SLOTS == 0 && ! -e $ROOT/park-open ]] || die "store: not read yet"
  : > "$ROOT/writer-pending.tsv"; park_admit "$NOW"; [[ $PARK_SLOTS == 3 && -e $ROOT/park-open ]] || die "store on, no other writer: closed"
  for f in writer-block-main writer-has-claims writer-publisher-ready writer-next-push writer-stop \
      base/.github/merger-{publisher,dedicated-writer,writer-handoff,writer-receipts}; do
    : > "$ROOT/$f"; park_admit "$NOW"; [[ $PARK_SLOTS == 0 && ! -e $ROOT/park-open ]] || die "store: open with $f"
    rm "$ROOT/$f"; park_admit "$NOW"; (( PARK_SLOTS == 3 )) || die "store: closed after $f"
  done
  printf '7.%040d\t1.1\n' 0 > "$ROOT/writer-pending.tsv"; park_admit "$NOW"; (( PARK_SLOTS == 0 )) || die "store: open with a stored review"
  : > "$ROOT/writer-pending.tsv"; OMA_PUBLISHER_MIRROR=1; park_admit "$NOW"; (( PARK_SLOTS == 0 )) || die "store: open with the mirror"
  unset OMA_PUBLISHER_MIRROR OMA_DEDICATED_WRITER_STORE; park_admit "$NOW"; (( PARK_SLOTS == 3 )) || die "store off"
  printf 'use 5 %s\n' "$soon" > "$ROOT/base/.github/merger-sparse-slots"; park_admit "$NOW"; [[ $PARK_SLOTS == 0 && ! -e $ROOT/park-open ]] || die "full copies"
)

# --- the worker ---
worker() {  # $1 slot, $2 pull request: a real review's merge step, in the background; its code in rc.<slot>
  [[ -d $ws/base_$1 ]] || cp -a "$ws/base_3" "$ws/base_$1"
  rm -rf "$ws/work_$1" "$fixture/rc.$1"; mkdir "$ws/work_$1"; ln -s "$ws/base_$1" "$ws/work_$1/base"
  seed show "pr$2:$(path "$2")" > "$ws/work_$1/checked.lean"; cp "$ws/work_$1/checked.lean" "$ws/base_$1/proofs/p$2.lean"
  ( cd "$ws/work_$1" && rc=0; env GITHUB_WORKSPACE="$ws" OMA_WRITER_SPACING=1 OMA_WRITER_CLOCK="$fixture/clock" MERGER_PUSH_KILL=60 PARK_IDLE="${idle:-120}" PARK_POLL=1 \
      OMA_GM_TICKS="$fixture/ticks.$1" REPO=o/r PR="$2" HEAD_SHA="$(seed rev-parse "pr$2")" FPATH="$(path "$2")" MODE=new TITLE="p$2" \
      OMA_API_BLOB="$(git -C "$ws/base_$1" hash-object -w --stdin < checked.lean)" OMA_THIN_PAUSE=0 MERGER_KEEP_PAUSE=0 \
      timeout 400 bash "$here/tools/git_merge.sh" > "$fixture/out.$1" 2> "$fixture/gm$1.err" || rc=$?; echo "$rc" > "$fixture/rc.$1" ) &
}
until_() { local n; for n in $(seq "$1"); do eval "$2" && return 0; sleep 0.1; done; die "never: $2"; }
req() { ls "$Q/req" | grep "^[0-9]*\.$1\." || :; }
open() {
  restart; cp "$here/tools/merger_park.sh" "$ws/base_3/tools/"; cp "$here"/tools/{thin_heads.sh,merger_spacing.sh,merger_park.sh} "$ws/base_2/tools/"
  mkdir -p "$ws/base/tools"; echo "use $(( $(date +%s) + 3600 ))" | tee "$ws/base/.github/merger-build-ahead" > "$ws/base_2/.github/merger-build-ahead"
  echo "${1:-28} $(date +%s)" > "$ws/park-open"
}
state() { git -C "$ws/base" for-each-ref; git -C "$ws/base" rev-parse HEAD; find "$ws/base/.git" -type f | sort; git -C "$ws/base" status --porcelain; }
before=""; behind() {  # a leader with four requests, and the reviews of #6 and #7 behind it
  before=$(state); rm -f "$fixture/lead.rc" "$fixture/ticks" "$fixture"/rc.*
  ( due=${due:-45} lead 1 "2 3 4 5" || echo "$?" > "$fixture/lead.rc" ) & group=$!
  until_ 100 '[[ -s $fixture/ticks ]]'; worker 4 6; worker 5 7
}

# Both park, their copies go to other numbers and are clean; both land once, in the group, with the file kept for the credit.
open; behind; until_ 400 '[[ -e $ws/work_4/parked && -e $ws/work_5/parked ]]'
[[ $(readlink "$ws/work_4/base") == "$ws/base" && -n $(req 6) && ! -e $ws/base_4/proofs/p6.lean ]] || die "parked: base, request or copy"
mv -T "$ws/base_4" "$ws/base_9"; rm -rf "$ws/base_5"
until_ 900 '[[ -s $fixture/rc.4 && -s $fixture/rc.5 ]]'; wait "$group"; [[ ! -e $fixture/lead.rc ]] || die "the group did not land"
landed "$three" 1 2 3 4 5 6 7; clean
[[ $(< "$fixture/rc.4")$(< "$fixture/rc.5") == 00 && $(< "$fixture/out.4") == "$(origin log --first-parent --format='%H %s' main | awk '$2 == "p6" { print $1 }')" ]] || die "results"
[[ $(git hash-object "$ws/work_4/parked.lean") == "$(< "$ws/work_4/parked.blob")" && $(< "$ws/work_4/parked.blob") == "$(seed rev-parse pr6:proofs/p6.lean)" ]] || die "kept file"
[[ $(state) == "$before" ]] || die "a parked review wrote to the dispatcher's checkout"
[[ -z $(find "$Q/req" -name '*.[67].*') ]] || die "left in the spool"

# One lease: one parks, the other keeps its copy. Both land.
open 1; behind; until_ 400 '[[ -e $ws/work_4/parked || -e $ws/work_5/parked ]]'; until_ 900 '[[ -s $fixture/rc.4 && -s $fixture/rc.5 ]]'; wait "$group"
landed "$three" 1 2 3 4 5 6 7; [[ $(ls -d "$ws"/work_[45]/parked | wc -l) == 1 && $(< "$fixture/rc.4")$(< "$fixture/rc.5") == 00 ]] || die "one lease"

# Closed, or not renewed by the dispatcher for a minute: nobody parks.
for how in closed old; do
  open; if [[ $how == closed ]]; then rm "$ws/park-open"; else echo "28 $(( $(date +%s) - 90 ))" > "$ws/park-open"; fi
  due=25 behind; until_ 900 '[[ -s $fixture/rc.4 && -s $fixture/rc.5 ]]'; wait "$group"
  landed "$three" 1 2 3 4 5 6 7; ! ls "$ws"/work_[45]/parked 2>/dev/null || die "$how: parked"
done

# Another writer takes main while two are parked: the leader hands every request back, nothing lands, the reviews are done
# again; and nobody parks while its flag is there.
open; behind; until_ 400 '[[ -e $ws/work_4/parked && -e $ws/work_5/parked ]]'; : > "$ws/writer-block-main"
until_ 900 '[[ -s $fixture/rc.4 && -s $fixture/rc.5 ]]'; kill $(kids "$group") 2>/dev/null || :; wait "$group" || :
[[ $(< "$fixture/rc.4")$(< "$fixture/rc.5") == 33 && $(origin rev-parse main) == "$three" && -z $(find "$Q/req" -name '*.[67].*') ]] || die "another writer: $(< "$fixture/rc.4")$(< "$fixture/rc.5")"
open; : > "$ws/writer-block-main"; exec 7>> "$Q/ordinary-leader.lock"; flock 7; echo 1000 > "$fixture/clock"; worker 4 6 7>&-; until_ 100 '[[ -n $(req 6) ]]'
echo "$waiter" > "$Q/req/.ah.$(req 6)"; sleep 8; [[ ! -e $ws/work_4/parked ]] || die "parked while another writer has main"
rm "$ws/writer-block-main"; echo "28 $(date +%s)" > "$ws/park-open"; until_ 200 '[[ -e $ws/work_4/parked ]]'
kill $(kids $$ | while read -r k; do [[ $(tr '\0' ' ' < "/proc/$k/cmdline") != "timeout 400 "* ]] || echo "$k"; done) || :; until_ 100 '[[ -s $fixture/rc.4 ]]'; flock -u 7

# Every answer but a landing sends the parked review back (3) for another one: a rule, a merge alone, a failure.
exec 7>> "$Q/ordinary-leader.lock"
alone() { open; exec 7>> "$Q/ordinary-leader.lock"; flock 7; echo 1000 > "$fixture/clock"; worker 4 6 7>&-; until_ 100 '[[ -n $(req 6) ]]'; r=$(req 6)
  echo "$waiter" > "$Q/req/.ah.$r"; until_ 200 '[[ -e $ws/work_4/parked ]]'; }
for answer in "RULE	already on main" "ALONE	-" "FAIL	x" "DEFER	head" "HOLD	-"; do
  alone; printf '%s\n' "$answer" > "$Q/res/.$r"; mv "$Q/res/.$r" "$Q/res/$r"; rm -f "$Q/req/$r"
  want=3; [[ $answer != HOLD* ]] || want=4
  until_ 100 '[[ -s $fixture/rc.4 ]]'; [[ $(< "$fixture/rc.4") == "$want" && $(origin rev-parse main) == "$three" && ! -e $Q/res/$r ]] || die "$answer: $(< "$fixture/rc.4")"
done
# Its request vanished without an answer: back.
alone; rm "$Q/req/$r"; until_ 100 '[[ -s $fixture/rc.4 ]]'; [[ $(< "$fixture/rc.4") == 3 ]] || die "gone: $(< "$fixture/rc.4")"
# The leader dies: a parked review never leads; it stays while a leader or a publisher holds a lock, then takes its request back.
idle=4 alone; sleep 7; [[ ! -s $fixture/rc.4 && -e $Q/req/$r ]] || die "left a live leader"
exec 8> /tmp/oma-git-merge-main.lock; flock 8; flock -u 7; sleep 7; [[ ! -s $fixture/rc.4 && -e $Q/req/$r ]] || die "left while main was locked"
exec 8>&-; until_ 200 '[[ -s $fixture/rc.4 ]]'
[[ $(< "$fixture/rc.4") == 3 && ! -e $Q/req/$r && $(origin rev-parse main) == "$three" ]] || die "no leader: $(< "$fixture/rc.4")"
# Killed while parked (the review's time limit): its request goes with it.
alone; kill -TERM $(kids $$ | while read -r k; do [[ $(tr '\0' ' ' < "/proc/$k/cmdline") != "timeout 400 "* ]] || echo "$k"; done) || die "no worker"; until_ 100 '[[ -s $fixture/rc.4 ]]'
[[ $(< "$fixture/rc.4") != 0 && ! -e $Q/req/$r ]] || die "killed: request left"
# A leader that is gone, or was never there, parks nobody.
open; exec 7>> "$Q/ordinary-leader.lock"; flock 7; echo 1000 > "$fixture/clock"; worker 4 6 7>&-; until_ 100 '[[ -n $(req 6) ]]'; ( exit 0 ) & dead=$!; wait "$dead"
echo "$dead" > "$Q/req/.ah.$(req 6)"; sleep 8; [[ ! -e $ws/work_4/parked ]] || die "parked for a dead leader"; flock -u 7
until_ 600 '[[ -s $fixture/rc.4 ]]'; [[ $(< "$fixture/rc.4") == 0 ]] || die "its own lead: $(< "$fixture/rc.4")"; landed "$three" 6
echo "test_merger_park: ok"
