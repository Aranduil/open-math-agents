# shellcheck shell=bash
# The merger's own check on hz1 (tools/merger_hz1.py says what each mode does), sourced by tools/merger_loop.sh.
# Repository variable MERGER_CHECK: unset or "off" (the default) -> nothing here runs and nothing changes; "shadow" ->
# hz1 checks the heads check-proof decided, the verdicts compared (lines "MERGER_SHADOW ..."), decisions from
# check-proof only; "hz1" -> hz1's verified accepts are queued as batch rows, check-proof decides everything else;
# "large" -> as "hz1", but only for the large files base/.github/merger-hz1-large.tsv lists (tools/merger_hz1.py).
# Secret LTS_MERGER_KEY (the gateway key lts-merger-1; the workflow passes no other key since 20 Dec: lanes' key for lanes only); neither
# -> the check is skipped (said once), the merger as with off. The key goes to a file only the merger's user reads
# ($ROOT/hz1/key) and leaves the environment, so no worker inherits it.
merger_hz1_mode() {
  case "${MERGER_CHECK:-}" in
    ''|off) echo off ;;
    shadow) echo shadow ;;
    hz1) echo hz1 ;;
    large) echo large ;;   # (only the heads base/.github/merger-hz1-large.tsv lists, one at a time on an idle hz1)
    *) echo invalid ;;
  esac
}
merger_hz1_say() { echo "$*"; echo "$(date -u +%H:%M:%S) $*" >> "$ROOT/merger_out.txt"; }
# Sets MERGER_CHECK_MODE (off, shadow, hz1 or large) and MERGER_HZ1_ON (1: the poller runs and check-proof's verdicts are noted)
merger_hz1_trim() { local v=$1; v=${v#"${v%%[![:space:]]*}"}; v=${v%"${v##*[![:space:]]}"}; printf '%s' "$v"; }
merger_hz1_setup() { merger_hz1_setup_usual; merger_second_setup; }
merger_hz1_setup_usual() {
  MERGER_HZ1_ON=0
  MERGER_CHECK_MODE=$(merger_hz1_mode)
  if [[ $MERGER_CHECK_MODE == invalid ]]; then
    merger_hz1_say "merger hz1: MERGER_CHECK is not off, shadow, hz1 or large: taken as off"
    MERGER_CHECK_MODE=off
  fi
  [[ $MERGER_CHECK_MODE != off ]] || return 0
  mkdir -p "$ROOT/hz1" || { MERGER_CHECK_MODE=off; return 0; }
  # The key: the secret LTS_MERGER_KEY (gateway key lts-merger-1) ONLY, for all merger traffic (hz1 operator, 20 Dec:
  # the site lanes' key stays the lanes'). The gateway's HMAC secret as its key file holds it (/root/lts-merger-1.key:
  # hex, read by tools/leanfast.py LEANFAST_SECRET_FILE), taken as-is: surrounding whitespace (a trailing newline) dropped.
  local kid="" key="" k1
  k1=$(merger_hz1_trim "${LTS_MERGER_KEY:-}")
  if [[ -n $k1 && ! $k1 =~ ^([0-9a-fA-F]{2})+$ ]]; then
    merger_hz1_say "merger hz1: the secret LTS_MERGER_KEY is not a hex secret (the gateway's key file): not used"
    k1=""
  fi
  if [[ -n $k1 ]]; then
    kid=lts-merger-1; key=$k1
  fi
  k1=""
  if [[ -n $key ]]; then
    ( umask 077 && printf '%s\n' "$key" > "$ROOT/hz1/key.tmp" && mv -f "$ROOT/hz1/key.tmp" "$ROOT/hz1/key" &&
        printf '%s\n' "$kid" > "$ROOT/hz1/key_id" ) || rm -f "$ROOT/hz1/key.tmp"
  fi
  key=""
  unset LTS_MERGER_KEY
  if [[ ! -s $ROOT/hz1/key || ! $(head -n 1 "$ROOT/hz1/key_id" 2>/dev/null) =~ ^[A-Za-z0-9_.:-]{1,64}$ ]]; then
    if [[ ! -e $ROOT/hz1/nokey.said ]]; then
      merger_hz1_say "merger hz1: MERGER_CHECK=$MERGER_CHECK_MODE but no key (secret LTS_MERGER_KEY empty): the hz1 check is skipped, check-proof decides as with off"
      touch "$ROOT/hz1/nokey.said"
    fi
    return 0
  fi
  MERGER_HZ1_ON=1
  merger_hz1_say "merger hz1: MERGER_CHECK=$MERGER_CHECK_MODE (gateway key $(head -n 1 "$ROOT/hz1/key_id"), batches of at most ${MERGER_HZ1_BATCH:-20} files, one in flight)"
}
# The same files on a second checking server, compared only (tools/merger_second.py says what it does; repository variable
# MERGER_SECOND_CHECK=shadow, off by default). It needs the usual check on (MERGER_CHECK=hz1 or shadow, whose files it
# takes) and the secrets MERGER_SECOND_URL, MERGER_SECOND_KEY_ID and MERGER_SECOND_KEY, a gateway key of that server's own.
# They leave the environment here, whatever the variable says, for files of this user alone ($ROOT/second/server: address
# and key id; second/key): never on a command line or in a log, and there for a merger restarted in place, whose environment has none
merger_second_setup() {
  local on=${MERGER_SECOND_CHECK:-} u=${MERGER_SECOND_URL:-} k=${MERGER_SECOND_KEY_ID:-} s why=""
  s=$(merger_hz1_trim "${MERGER_SECOND_KEY:-}")
  unset MERGER_SECOND_URL MERGER_SECOND_KEY_ID MERGER_SECOND_KEY
  MERGER_SECOND_ON=0 SECONDPID=""
  [[ -n $on && $on != off ]] || return 0
  if [[ -z $u$k$s && -r $ROOT/second/server && -r $ROOT/second/key ]]; then
    { read -r u; read -r k; } < "$ROOT/second/server"; read -r s < "$ROOT/second/key"
  fi
  if [[ $on != shadow ]]; then why="MERGER_SECOND_CHECK is not off or shadow"
  elif [[ ${MERGER_HZ1_ON:-0} != 1 || $MERGER_CHECK_MODE == large ]]; then why="the usual check is off, or on for the large files only"
  elif [[ ! $u =~ ^(https://[A-Za-z0-9][A-Za-z0-9.-]*(:[0-9]{1,5})?|http://127\.0\.0\.1:[0-9]{1,5})/?$ ]]; then why="secret MERGER_SECOND_URL is not https://<host>[:<port>]"
  elif [[ ${u%/} == "${MERGER_HZ1_URL%/}" ]]; then why="secret MERGER_SECOND_URL is the usual server's own"
  elif [[ ! $k =~ ^[A-Za-z0-9_.:-]{1,64}$ || ! $s =~ ^([0-9a-fA-F]{2}){16,}$ ]]; then why="secret MERGER_SECOND_KEY_ID or MERGER_SECOND_KEY is empty or malformed"
  elif [[ ! -r $ROOT/base/tools/merger_second.py ]]; then why="tools/merger_second.py is not there"
  elif ! mkdir -p "$ROOT/second" || ! ( umask 077 && printf '%s\n' "$s" > "$ROOT/second/key.tmp" && mv -f "$ROOT/second/key.tmp" "$ROOT/second/key" &&
      printf '%s\n' "${u%/}" "$k" > "$ROOT/second/server.tmp" && mv -f "$ROOT/second/server.tmp" "$ROOT/second/server" ); then why="its key file could not be written"
  fi
  u="" k="" s=""
  if [[ -n $why ]]; then merger_hz1_say "merger second: not compared: $why"; return 0; fi
  MERGER_SECOND_ON=1
  merger_hz1_say "merger second: MERGER_SECOND_CHECK=shadow: the merger's files go to the second checking server too, compared only"
}
merger_second_env() {
  printf '%s\0' "ROOT=$ROOT" MERGER_CHECK_MODE=shadow \
    "MERGER_HZ1_DEADLINE=$(( ${END:-0} > 0 ? END - 120 : 0 ))" \
    "MERGER_HZ1_RECEIPT_KEYS=$(merger_hz1_receipt_keys)"
}
merger_second_py() {
  local -a e; mapfile -d '' -t e < <(merger_second_env)
  env "${e[@]}" python3 -I "$ROOT/base/tools/merger_second.py" "$@"
}
merger_second_poll() {
  local child="" rc pause=0 backoff=60 line; local -a e
  trap '[[ -n $child ]] && kill -TERM "$child" 2>/dev/null; wait "$child" 2>/dev/null; exit 0' TERM INT
  while (( $(date -u +%s) < END - 120 )); do
    mapfile -d '' -t e < <(merger_second_env)
    env "${e[@]}" python3 -I "$ROOT/base/tools/merger_second.py" pass > /dev/null 2>> "$ROOT/second/log.txt" & child=$!
    wait "$child"; rc=$?; child=""
    merger_second_py report 2>> "$ROOT/second/log.txt" | while IFS= read -r line; do merger_hz1_say "$line"; done
    case $rc in
      0) pause=2; backoff=60 ;;
      3|4) pause=${MERGER_SECOND_IDLE:-30}; backoff=60 ;;
      *) pause=$backoff; backoff=$(( backoff * 2 > 600 ? 600 : backoff * 2 )) ;;
    esac
    sleep "$pause" & child=$!; wait "$child"; child=""
  done
}
# merger_hz1_end <pid>: a poller ends its pass (45 s at most, then killed)
merger_hz1_end() {
  [[ -n $1 ]] || return 0
  local i
  for (( i = 0; i < 45; i++ )); do kill -0 "$1" 2>/dev/null || break; sleep 1; done
  kill -KILL "$1" 2>/dev/null; wait "$1" 2>/dev/null
  return 0
}
# The receipt keys tools/merger_hz1.py pins: MERGER_HZ1_RECEIPT_KEYS when set, else the committed list of every checking
# box's public receipt key (tools/receipt_keys.json on the merger's main, base/: hz1's, and any box's added next to it);
# empty when neither can be read: tools/merger_hz1.py's own default, hz1's production key alone.
merger_hz1_receipt_keys() {
  if [[ -n ${MERGER_HZ1_RECEIPT_KEYS:-} ]]; then printf '%s' "$MERGER_HZ1_RECEIPT_KEYS"; return 0; fi
  jq -c 'select(type == "object")' "$ROOT/base/tools/receipt_keys.json" 2>/dev/null || :
}
# The environment of tools/merger_hz1.py: the gateway's settings (MERGER_HZ1_URL: the workflow's LEANFAST_MERGER_URL, else
# LEANFAST_URL; the key lts-merger-1 must be that box's own), the key read from its file, the pinned receipt keys
merger_hz1_env() {
  printf '%s\0' "ROOT=$ROOT" "MERGER_CHECK_MODE=$MERGER_CHECK_MODE" "LEANFAST_URL=${MERGER_HZ1_URL:-https://157-180-12-53.sslip.io}" \
    "LEANFAST_KEY_ID=$(head -n 1 "$ROOT/hz1/key_id" 2>/dev/null)" LEANFAST_SECRET= "LEANFAST_SECRET_FILE=$ROOT/hz1/key" \
    "MERGER_HZ1_DEADLINE=$(( ${END:-0} > 0 ? END - 120 : 0 ))" "MERGER_HZ1_RECEIPT_KEYS=$(merger_hz1_receipt_keys)"
}
merger_hz1_py() {  # $@ subcommand (exec'd by env: a signal to its pid reaches Python itself)
  local -a e; mapfile -d '' -t e < <(merger_hz1_env)
  env "${e[@]}" python3 -I "$ROOT/base/tools/merger_hz1.py" "$@"
}
# The poller (a background job of merger_loop.sh, stopped with the others): one pass at a time, each row to the spool
# as it comes (hz1 mode only: tools/merger_hz1.py prints none in shadow), the parity's new lines to the log after each pass.
merger_hz1_poll() {
  local child="" rc pause=0 backoff=60 line; local -a e
  trap '[[ -n $child ]] && kill -TERM "$child" 2>/dev/null; wait "$child" 2>/dev/null; exit 0' TERM INT
  while (( $(date -u +%s) < END - 120 )); do
    mapfile -d '' -t e < <(merger_hz1_env)
    # (each row spooled as it comes: an accept early in a long wave is not held for the rest of the batch)
    env "${e[@]}" python3 -I "$ROOT/base/tools/merger_hz1.py" pass 2>> "$ROOT/hz1/log.txt" \
      > >(while IFS= read -r line; do [[ $MERGER_CHECK_MODE == hz1 || $MERGER_CHECK_MODE == large ]] && printf '%s\n' "$line" | spool; done) & child=$!
    wait "$child"; rc=$?; child=""
    merger_hz1_py report 2>> "$ROOT/hz1/log.txt" | while IFS= read -r line; do merger_hz1_say "$line"; done
    case $rc in
      0) pause=2; backoff=60 ;;
      3) pause=${MERGER_HZ1_IDLE:-60}; backoff=60 ;;
      4) pause=${MERGER_HZ1_ROOM_SECONDS:-30}; backoff=60 ;;   # (no room on hz1: asked again, like the lanes)
      *) pause=$backoff; backoff=$(( backoff * 2 > 600 ? 600 : backoff * 2 )) ;;
    esac
    sleep "$pause" & child=$!; wait "$child"; child=""
  done
}
merger_hz1_start() {
  HZ1PID=""
  [[ ${MERGER_HZ1_ON:-0} == 1 ]] || return 0
  merger_hz1_poll & HZ1PID=$!
  if [[ ${MERGER_SECOND_ON:-0} == 1 ]]; then merger_second_poll & SECONDPID=$!; fi
}
merger_hz1_stop() {  # the poller ends its pass: its batch on hz1 is cancelled (45 s at most, then killed; a batch left
  # in flight is cancelled by the next pass, hz1/inflight, or ends with its lease)
  [[ -n ${HZ1PID:-} ]] || return 0
  kill -TERM "$HZ1PID" 2>/dev/null
  [[ -z ${SECONDPID:-} ]] || kill -TERM "$SECONDPID" 2>/dev/null   # (both at once: neither waits for the other)
  merger_hz1_end "$HZ1PID"; merger_hz1_end "${SECONDPID:-}"
  HZ1PID="" SECONDPID=""
  return 0
}
# verdict() (merger_loop.sh), after its worker: check-proof's own verdict for this head (the run's artifact, never the
# batch checker's or a requeued row) and the file its review read (decision.txt), for the shadow's comparison
merger_hz1_note_checkproof() {  # $1 pr, $2 head, $3 worker dir, $4 row mode
  [[ ${MERGER_HZ1_ON:-0} == 1 && ${MERGER_CHECK_MODE:-} != large && -z ${4:-} && $1 =~ ^[1-9][0-9]{0,8}$ && $2 =~ ^[0-9a-f]{40}$ ]] || return 0
  local v path fmode
  v=$(jq -r '.verdict // "fault" | strings' "$3/artifact/verdict.json" 2>/dev/null) || v=fault
  case $v in accepted|rejected|fault) ;; *) v=fault ;; esac
  path=$(sed -n 2p "$3/decision.txt" 2>/dev/null); fmode=$(sed -n 6p "$3/decision.txt" 2>/dev/null)
  [[ $path =~ ^(proofs|reductions|statements)/[A-Za-z0-9_.\'-]+\.lean$ ]] || path=""
  [[ $fmode == new || $fmode == replace ]] || fmode=""
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$(date -u +%s)" "$1" "$2" "$v" "$path" "$fmode" >> "$ROOT/hz1/checkproof.tsv"
  return 0
}
# What hz1 decided, for the next merger (switch .github/merger-hz1-state, "on"; tools/merger_hz1.py state-save and
# state-load say what is kept and for how long; never an accept). Off, or a failure: the checkpoint is as without it.
merger_hz1_state_on() {
  local w=""
  [[ ${MERGER_HZ1_ON:-0} == 1 ]] || return 1
  { read -r w _ < "$ROOT/base/.github/merger-hz1-state"; } 2>/dev/null || :
  [[ $w == on ]]
}
merger_hz1_state() {  # $1 save or load, $2 the file
  local f=$2 at
  merger_hz1_state_on || return 1
  if [[ $1 == save ]]; then   # (written at most every 4 minutes, never in the retry tick, which must not wait: else the last one)
    f="$ROOT/hz1/state.jsonl"; at=$(stat -c %Y "$f" 2>/dev/null) || at=0
    if [[ -n ${OMA_RETRY_DEADLINE:-} ]] || (( $(date -u +%s) - at < 240 )); then [[ -s $f ]] && cp "$f" "$2"; return; fi
  fi
  timeout -k 2 20 env "ROOT=$ROOT" "MERGER_CHECK_MODE=$MERGER_CHECK_MODE" python3 -I "$ROOT/base/tools/merger_hz1.py" "state-$1" "$f" 2>> "$ROOT/hz1/log.txt" || return 1
  [[ $1 != save ]] || cp "$f" "$2"
}
merger_hz1_summary() {  # the job's summary (and the log): the parity at the end of the run
  [[ ${MERGER_HZ1_ON:-0} == 1 ]] || return 0
  merger_hz1_py report 2>> "$ROOT/hz1/log.txt" | while IFS= read -r line; do merger_hz1_say "$line"; done
  local s; s=$(merger_hz1_py summary 2>> "$ROOT/hz1/log.txt") || return 0
  printf '%s\n' "$s" >> "$ROOT/merger_out.txt"
  grep '^MERGER_SHADOW summary' <<< "$s" || :
  if [[ -n ${GITHUB_STEP_SUMMARY:-} ]]; then printf '%s\n' "$s" >> "$GITHUB_STEP_SUMMARY"; fi
  [[ ${MERGER_SECOND_ON:-0} == 1 ]] || return 0
  merger_second_py report 2>> "$ROOT/second/log.txt" | while IFS= read -r line; do merger_hz1_say "$line"; done
  s=$(merger_second_py summary 2>> "$ROOT/second/log.txt") || return 0
  printf '%s\n' "$s" >> "$ROOT/merger_out.txt"
  grep '^MERGER_SECOND summary' <<< "$s" || :
  if [[ -n ${GITHUB_STEP_SUMMARY:-} ]]; then printf '%s\n' "$s" >> "$GITHUB_STEP_SUMMARY"; fi
  return 0
}
