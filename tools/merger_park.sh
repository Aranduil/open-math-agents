# Parking (switch .github/merger-park, one line "use <1-28> <expiry>"; absent, past or anything else: off, as before).
# A review whose request is already in the group leader's own chain (tools/thin_heads.sh build_ahead_pass) needs its copy
# of main no more: its worker gives the copy back, never leads, and only waits for its result. The dispatcher moves the
# copy to a free slot number, where a new review starts. The number of copies on the disk and of reviews at work stays
# TARGET_SLOTS. Sourced by merger_loop.sh (the dispatcher's half) and by git_merge.sh (the worker's half).

park_limit() {  # $1 a checkout of main, $2 now: how many may be parked
  local mode="" n="" expiry="" extra=""
  { read -r mode n expiry extra < "$1/.github/merger-park"; } 2>/dev/null || [[ -n $mode ]] || return 1
  [[ $mode == use && -z $extra && $n =~ ^[1-9][0-9]?$ && $expiry =~ ^[1-9][0-9]{9}$ ]] && (( n <= 28 && $2 < expiry )) || return 1
  printf '%s\n' "$n"
}

# --- the dispatcher ---
# PARK_SLOTS: slot numbers past TARGET_SLOTS in use for moved copies. $ROOT/park-open ("<n> <now>") lets workers park; it
# is written on every pass, so a restart, a drain or a dispatcher that stands still stops new parking within a minute.
# None in the job's last 15 minutes (the last workers must be able to lead), nor past slot 54, where other switches end.
# With the decision store on (every session while the branch merger-writer-owner is there) the ordinary group leader still
# lands everything unless another writer is asked for or at work: parking is open only while there is no sign of one.
park_store_idle() {
  local f
  [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 ]] || return 0
  # (the store's undecided reviews as last read, every 10 s: the file there, and empty)
  [[ ${OMA_PUBLISHER_MIRROR:-} != 1 && -f $ROOT/writer-pending.tsv && ! -s $ROOT/writer-pending.tsv ]] || return 1
  for f in writer-block-main writer-has-claims writer-publisher-ready writer-next-push writer-stop \
      base/.github/merger-{publisher,dedicated-writer,writer-handoff,writer-receipts}; do [[ ! -e $ROOT/$f ]] || return 1; done
}
park_admit() {  # $1 now
  local n=""
  PARK_SLOTS=0
  if [[ ${OMA_ORDER_MODE:-off} == use && ! -e $ROOT/budget_low ]] && park_store_idle &&
     (( $1 < ${END:-0} - 900 )) && n=$(park_limit "$ROOT/base" "$1"); then
    (( TARGET_SLOTS + n <= 54 )) || n=$(( 54 - TARGET_SLOTS ))
    # (a copy renewed at the highest number must be a sparse one too)
    if (( n > 0 )) && review_sparse_planned "$(( TARGET_SLOTS + n ))"; then PARK_SLOTS=$n; fi
  fi
  if (( PARK_SLOTS )); then printf '%s %s\n' "$PARK_SLOTS" "$1" > "$ROOT/park-open.new" && mv -f "$ROOT/park-open.new" "$ROOT/park-open"
  else rm -f "$ROOT/park-open"; fi
}
park_on() { (( ${PARK_SLOTS:-0} )) || [[ -e $ROOT/park-used ]]; }
park_live() { [[ -n ${SPID[$1]:-} ]] && kill -0 "${SPID[$1]}" 2>/dev/null; }
park_idle() { [[ -z ${SYNC_PIDS[$1]:-} ]] && ! park_live "$1"; }
park_move() {  # $1 from, $2 to: a slot number with neither a copy nor a worker
  : > "$ROOT/park-used" && mv -T -- "$ROOT/base_$1" "$ROOT/base_$2" || return 1
  unset "SYNCED[$2]" "SYNCED_AT[$2]" "REVIEW_PRIVATE_AT[$2]"
  if [[ -n ${SYNCED[$1]:-} ]]; then SYNCED[$2]=${SYNCED[$1]}; SYNCED_AT[$2]=${SYNCED_AT[$1]:-0}; fi
  unset "SYNCED[$1]" "SYNCED_AT[$1]" "REVIEW_PRIVATE_AT[$1]"
  echo "$(date -u +%H:%M:%S) merger: parking: copy $1 is now copy $2" >> "$ROOT/merger_out.txt"
}
# Each pass, before the running reviews are counted: a parked worker's copy goes to a free number, and an idle copy past
# TARGET_SLOTS goes back to a free number below it (all of them once parking is off).
park_moves() {
  park_on || return 0
  local i j left=0
  for i in "${!SPID[@]}"; do
    [[ -e $ROOT/work_$i/parked && -d $ROOT/base_$i && -z ${SYNC_PIDS[$i]:-} ]] && park_live "$i" || continue
    for (( j = 1; j <= TARGET_SLOTS + PARK_SLOTS; j++ )); do
      if park_idle "$j" && [[ ! -e $ROOT/base_$j ]]; then park_move "$i" "$j" || :; break; fi
    done
  done
  for (( j = 99; j > TARGET_SLOTS; j-- )); do
    [[ -d $ROOT/base_$j ]] || continue
    left=1; park_idle "$j" || continue
    for (( i = 1; i <= TARGET_SLOTS; i++ )); do
      if park_idle "$i" && [[ ! -e $ROOT/base_$i ]]; then park_move "$j" "$i" || :; break; fi
    done
  done
  (( left || PARK_SLOTS )) || rm -f "$ROOT/park-used"
}
# A slot number without a copy gets a first one only while there are fewer copies than TARGET_SLOTS (start_slot_copy).
park_copy_allowed() {  # $1 slot
  local d n=0 s
  park_on && [[ ! -d $ROOT/base_$1 ]] || return 0
  # (those on their way first: one that appears meanwhile counts twice, never not at all)
  for s in "${!SYNC_PIDS[@]}"; do [[ -d $ROOT/base_$s ]] || n=$(( n + 1 )); done
  for d in "$ROOT"/base_[0-9]*; do [[ ! -d $d ]] || n=$(( n + 1 )); done
  (( n < TARGET_SLOTS ))
}

# --- the worker (git_merge.sh, in work_<slot>; Q, RID, G, BLOB and THIN are its own) ---
# True once this review is parked: its request is in the chain of a leader that still runs, and one of the n leases (held
# until this process ends) is free. From then on base is the dispatcher's own checkout, read only for scripts.
park_worker() {
  local root=${GITHUB_WORKSPACE:-} n="" at="" leader="" i fd
  [[ -f $Q/req/$RID && ! -f $Q/res/$RID ]] && { read -r leader < "$Q/req/.ah.$RID"; } 2>/dev/null &&
    [[ $leader =~ ^[1-9][0-9]*$ && $leader != "$$" ]] && kill -0 "$leader" 2>/dev/null || return 1
  [[ ! -e $root/writer-block-main && ! -e $root/writer-has-claims ]] || return 1   # (before the dispatcher's next pass)
  { read -r n at < "$root/park-open"; } 2>/dev/null && [[ $n =~ ^[1-9][0-9]?$ && $at =~ ^[1-9][0-9]{9}$ ]] &&
    (( n <= 28 && $(date +%s) - at <= 60 )) || return 1
  [[ $PWD == "$root"/work_* && -L base && -d $root/base/tools ]] && mkdir -p "$root/park-leases" || return 1
  for (( i = 1; i <= n; i++ )); do
    exec {fd}>> "$root/park-leases/$i" || return 1
    if flock -n "$fd"; then break; fi
    exec {fd}>&-
  done
  (( i <= n )) || return 1
  # The copy is left as after any review (merger_loop.sh verdict()), and the checked file kept for the credit.
  if ! timeout -k 2 30 $G clean -fdq -- proofs reductions statements 2>/dev/null; then exec {fd}>&-; return 1; fi
  { GIT_NO_LAZY_FETCH=1 $G cat-file blob "$BLOB" > parked.lean && printf '%s\n' "$BLOB" > parked.blob; } 2>/dev/null || rm -f parked.lean parked.blob
  (( ! ${THIN:-0} )) || thin_forget
  if ! { ln -sfn "$root/base" base.shared && mv -T base.shared base; }; then exec {fd}>&-; return 1; fi
  THIN=0   # (nothing here may write to that checkout: the EXIT trap forgets nothing more)
  rm -f intake-evidence   # (nor tools/publisher_offer.sh, whose head fetch needs this file)
  : > parked || :
}
# Only waits. The result comes from the leader; with no leader and no publisher at all for PARK_IDLE seconds the request
# is taken back, under both locks (no leader can hold it then), and the review is done again.
park_wait() {
  local idle=$SECONDS next=0
  until [[ -f $Q/res/$RID ]]; do
    # (a leader writes the result before it removes the request)
    [[ -e $Q/req/$RID || -f $Q/res/$RID ]] || fail "parked request is gone without a result: reviewed again" 3
    if (( SECONDS >= next )); then
      next=$(( SECONDS + ${PARK_POLL:-10} ))
      # (one second: another parked review's own look here is no leader, and must not start this wait again)
      if ! flock -w 1 7; then idle=$SECONDS
      elif ! flock -w 1 8; then idle=$SECONDS; flock -u 7
      else
        if (( SECONDS - idle >= ${PARK_IDLE:-120} )) && [[ ! -f $Q/res/$RID ]]; then
          rm -f "$Q/req/$RID"; flock -u 8; flock -u 7
          fail "parked request has no leader: reviewed again" 3
        fi
        flock -u 8; flock -u 7
      fi
    fi
    sleep 1
  done
}
