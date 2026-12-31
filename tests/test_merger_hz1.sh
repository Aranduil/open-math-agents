#!/usr/bin/env bash
# The merger's own check on hz1 (tools/merger_hz1.sh, tools/merger_hz1.py; repository variable MERGER_CHECK) against a
# local origin (git file://: refs/pull/<n>/head and merge) and the mock checking server (tests/mock_leanfast.py: signed
# requests, per-key caps, Ed25519 receipts signed in pure Python, tests/ed25519_ref.py). Nothing here runs pull request
# code: the heads' files are read as bytes from Git and sent to the mock.
#   1 off (MERGER_CHECK unset, "off", or not a mode): no poller, nothing noted, no request, no file; merger_loop.sh calls
#     the hooks only through declare -F guards, each a no-op off
#   2 a mode but no key (LTS_MERGER_KEY empty): skipped, said once (two setups), no request; the merger as with off.
#     No fallback: the site lanes' key is never taken, even when present in the environment
#   3 shadow: check-proof's heads checked on hz1 (one POST, oma_commit = base's main, key lts-merger-1, the key out of
#     the environment), no queue row and no batch/ file; the parity: hz1-accept/check-proof-reject reported (and the
#     reverse), agreements not; once each; the summary (job summary file) lists it
#   4 hz1: one row only for the accept whose receipt verifies against the head's bytes (sha256, git blob), in
#     tools/batch_verdicts.sh's form (canonical identity, order.json = verdict.json + batch, checker remote, env_commit),
#     read by tools/verdict_one.sh's decision as accepted; a fault, a rejection, a forged receipt, a receipt for other
#     bytes, no receipt: no row, never an accept, recorded as unverified (its code) and not sent again; heads not one
#     new file, already decided, or closed: not sent
#   4b the receipt's env_commit: a main newer than base/'s (base/ shallow, not fetched there): fetched and verified, a
#     row; one unknown to main or one before base's: unverified, no row, recorded, not sent again; main read 1000 deep
#     by default; no path found: the log tells "not in the fetched window", "history cut by the fetched window" (too
#     shallow) and "both present, not descendant" apart (ids only)
#   5 batches of at most 20 files (MERGER_HZ1_BATCH=40 clamped; the key capped at 20 open in the mock), oldest first;
#     within /v1/capacity's room (no room, or a 429: nothing sent, exit 4: asked again later, never an error)
#   6 hz1 unreachable (no answer) and a batch hz1 lost (404): no row, no recorded verdict, exit 2 / tried again later
#   7 the land audit stop on main: hz1's accept recorded, no row
#   8 the poller: rows reach the spool, each as its verdict comes (not held for a straggler of its batch); stopped while a
#     batch runs: the batch cancelled (DELETE), no process left
#   9 hz1's slots (hz1 mode): of the heads with the same bytes or the same path only the oldest is sent (5 pull requests,
#     one file's bytes: one sent); a head whose path or bytes hz1 accepted for a pull request still open is not sent
#     again (that one closed: the next oldest is); a path on main and a file importing a merged module main does not
#     hold are not sent (one whose import is on main is; the prerequisite merged: it is); each left to check-proof,
#     counted in the summary, never a file's text in the log; the first missing import named (a module name only); an
#     import oma_stage.lean can never stage (A.B.C, a key no file name maps to): skip.tsv once, never held again
#  10 main's modules indexed by the rule of tools/oma_stage.lean, read from its own text (prefixes, hidden and non-.lean
#     files, direct children only, each non-ASCII-alphanumeric character as _, a shared key left out) on representative
#     file names; the header's import names mapped to the same keys
#  11 hz1/held.tsv rewritten at the start of a pass: its last hour (the hold, if longer), well-formed rows only
#  12 top-up (MERGER_HZ1_TOPUP, on by default): while a pass's first batch runs, the capacity asked at most every
#     MERGER_HZ1_TOPUP_SECONDS (a proxy in front of the mock sets queued_all and free_slots): free_slots > 0 or
#     queued_all < 2 -> a small batch of the next oldest vetted heads (at most 4; order after the first batch's; the
#     same claim, -p2, -p3, ...; receipts verified, rows, tries, results as for the first; a head decided meanwhile left
#     out); queued_all >= 2 and free_slots == 0 -> none; the merger's unanswered files never over 20 (the key's cap);
#     stopped: every batch in flight cancelled (a TERM: by the pass; a KILL: hz1/inflight lists them all, `cancel`,
#     and an earlier version's one-id file still read); MERGER_HZ1_TOPUP=0: one batch a pass, as before
#  13 a repeat-timeout fault from hz1 ("timeout (repeat: ..."): recorded as the code repeat_timeout (never hz1's text);
#     its bytes held for 6 h whatever the pull request (held.tsv, the log, the summary), then sent again
#  14 bytes hz1 rejected (a proof withdrawn from main: the one "new" file of every head branched before whose own file has
#     landed since): sent once, then held 6 h for every such head (rejected_bytes), past MERGER_HZ1_HOLD_SECONDS, never in
#     the way of the path's other bytes, no verdict recorded for the heads held; sent again when a statement the file
#     imports changed on main (other changes: not), after 6 h, and by a new merger (no state): once
#  16 large files (base/.github/merger-hz1-large.tsv): with hz1 idle (queued_all 0, a free slot) a pass sends only the
#     oldest listed head, alone, last in hz1's order, up to MERGER_HZ1_LARGE_BYTES (a file over MERGER_HZ1_MAX_BYTES
#     included), no top-up; hz1 with other work: the ordinary pass; another file waiting after the grace: the large
#     file's batch cancelled; no list: as before
#  17 MERGER_CHECK=large: only the listed heads, alone, on an idle hz1, accepts as rows (spooled as hz1's); hz1 busy
#     or no list: nothing sent (exit 4 / 3), never an ordinary pass; check-proof's verdicts not noted; another value
#     (bogus): off
#  18 the walk (.github/merger-hz1-walk "on"; GraphQL answered by a stand-in for gh): titles, drafts and labels read once;
#     drafts, holds (merger_hold.txt, flaghold/, needs-human-review) never sent; "[batch]" titles and titles whose file is
#     on main only when nothing else is left, then judged in Git; the oldest real candidates first in one pass behind any
#     number of dead ones; with "on short" a shorter proof of a file on main sent after them (compared here with
#     tools/prooflen.py), the oldest of several for one file first, a longer one never; no file, "off", or no answer from GitHub: as before; a pass that settles nothing: exit 3
#  19 the state (.github/merger-hz1-state "on") through merger_loop.sh's own state_save and state_load: a new merger sends
#     no head rejected or skipped before, reads no title again; an accept is neither saved nor loaded (its head is sent
#     again), a forged one in the file is ignored; one try always left; rows of closed or changed heads and old ones
#     dropped; the size bound; off: no file, the checkpoint as before
#  20 MERGER_SECOND_CHECK=shadow (tools/merger_second.py): the files the usual server was sent go to a second mock too, on
#     its idle slots only, no request to the origin, no row; the verdicts compared; off by default and with any bad setting
# Run: bash tests/test_merger_hz1.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
export MOCK_LF="$fx/lf" MOCK_LF_SECRET=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff
export MOCK_LF_RECEIPT_SEED=9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60
export MOCK_LF_RECEIPT_CBID=1   # (records carry the batch's client_batch_id, as hz1's do: the merger binds by claim)
MERGER_SECRET=a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf
export MOCK_LF_KEYS="{\"lts-merger-1\": \"$MERGER_SECRET\"}"
mkdir -p "$MOCK_LF"
MOCK_PORT_FILE="$fx/lf.port" python3 -I "$here/tests/mock_leanfast.py" 0 & MOCKLF=$!
trap 'kill $MOCKLF 2>/dev/null; rm -rf "$fx"' EXIT
for _ in $(seq 1 100); do [[ -s $fx/lf.port ]] && break; sleep 0.05; done
LPORT=$(cat "$fx/lf.port" 2>/dev/null); [[ $LPORT =~ ^[0-9]+$ ]] || { echo "FAIL: the mock did not start" >&2; exit 1; }
export NO_PROXY=127.0.0.1,localhost no_proxy=127.0.0.1,localhost
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
ok() { echo "ok: $*"; }
export MERGER_HZ1_RECEIPT_KEYS ACCEPT_LANE_ED25519=ref
MERGER_HZ1_RECEIPT_KEYS=$(python3 -I -c '
import base64, hashlib, importlib.util, json, sys
spec = importlib.util.spec_from_file_location("r", sys.argv[1]); r = importlib.util.module_from_spec(spec); spec.loader.exec_module(r)
p = r.public_key(bytes.fromhex(sys.argv[2]))
print(json.dumps({hashlib.sha256(p).hexdigest()[:16]: base64.b64encode(p).decode()}))' "$here/tests/ed25519_ref.py" "$MOCK_LF_RECEIPT_SEED")
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_TERMINAL_PROMPT=0
G() { git -c init.defaultBranch=main -c core.hooksPath=/dev/null "$@"; }

# the origin (one per case, fresh): main with a statement; each pull request a branch from main adding its files
O="$fx/origin.git"; W="$fx/work"
origin() {
  rm -rf "$O" "$W"
  G init -q --bare "$O"; G -C "$O" config uploadpack.allowAnySHA1InWant true; G -C "$O" config uploadpack.allowFilter true
  G init -q "$W"; mkdir -p "$W/statements"
  printf 'theorem a : True := trivial\n' > "$W/statements/a.lean"; printf 'readme\n' > "$W/README.md"
  G -C "$W" add -A; G -C "$W" commit -qm main; G -C "$W" push -q "$O" HEAD:refs/heads/main
  MAIN=$(G -C "$W" rev-parse HEAD)
}
# pr <n> <open:1/0> <path=content>...: refs/pull/<n>/head (and /merge when open); prints the head
pr() {
  local n=$1 open=$2 kv; shift 2
  G -C "$W" checkout -q --detach "$MAIN"
  for kv in "$@"; do mkdir -p "$W/$(dirname "${kv%%=*}")"; printf '%s\n' "${kv#*=}" > "$W/${kv%%=*}"; done
  G -C "$W" add -A; G -C "$W" commit -qm "pr $n"
  G -C "$W" push -q "$O" "HEAD:refs/pull/$n/head"
  (( open )) && G -C "$W" push -q "$O" "HEAD:refs/pull/$n/merge"
  G -C "$W" rev-parse HEAD
}
# a fresh merger directory: base/ = a clone of main with the tools of this checkout
fresh() {  # (the origin too; the pull requests after it)
  R="$fx/root.$1"; rm -rf "$R"; mkdir -p "$R/done"; origin
  G clone -q "$O" "$R/base"; mkdir -p "$R/base/tools"
  cp "$here/tools/merger_hz1.py" "$here/tools/merger_hz1.sh" "$here/tools/accept_lane.py" "$here/tools/leanfast.py" "$R/base/tools/"
  curl -s -o /dev/null -X POST "http://127.0.0.1:$LPORT/mock/reset"; rm -f "$MOCK_LF"/*
}
# the merger's side as merger_loop.sh has it: the functions sourced, setup run in this shell
load() {  # $1 MERGER_CHECK, $2 LTS_MERGER_KEY, [$3 LEANFAST_KEY_ID, $4 LEANFAST_SECRET: the site lanes' key, the fallback]
  unset -f merger_hz1_setup; source "$R/base/tools/merger_hz1.sh"
  ROOT=$R; MERGER_CHECK=$1; LTS_MERGER_KEY=$2; END=$(( $(date -u +%s) + 3600 ))
  MERGER_HZ1_FALLBACK_KEY_ID=${3:-}; MERGER_HZ1_FALLBACK_SECRET=${4:-}
  MERGER_HZ1_URL="http://127.0.0.1:$LPORT"; REPO=o/r; GITHUB_RUN_ID=777
  export REPO GITHUB_RUN_ID MERGER_HZ1_GIT_URL="file://$O" MERGER_HZ1_REFS_MAX_AGE=10
  merger_hz1_setup > "$fx/setup.out"
}
# note <pr> <head> <verdict> <path>: check-proof's verdict for a head, as verdict() notes it after its worker
note() {
  local w="$fx/w.$1"; rm -rf "$w"; mkdir -p "$w/artifact"
  printf '{"verdict":"%s","reason":""}\n' "$3" > "$w/artifact/verdict.json"
  printf '%s\n%s\n\nproof\n\nnew\n' "$3" "$4" > "$w/decision.txt"
  merger_hz1_note_checkproof "$1" "$2" "$w" ""
}
posts() { jq -s 'length' "$MOCK_LF/posts.log" 2>/dev/null || echo 0; }

# --- 1 -----------------------------------------------------------------------------------------------------------------
fresh 1; H1=$(pr 1 1 proofs/a.lean='theorem x : True := trivial')
for v in "" off; do
  load "$v" "$MERGER_SECRET"
  [[ $MERGER_CHECK_MODE == off && $MERGER_HZ1_ON == 0 ]] || fail "1: MERGER_CHECK='$v' is not off ($MERGER_CHECK_MODE/$MERGER_HZ1_ON)"
  merger_hz1_start; [[ -z $HZ1PID ]] || fail "1: a poller started off"
  note 1 "$H1" rejected proofs/a.lean; merger_hz1_summary; merger_hz1_stop
  [[ ! -e $R/hz1 && ! -e $R/merger_hz1_parity.jsonl && ! -s $fx/setup.out ]] || fail "1: files or words off ($v)"
  ( ROOT=$R MERGER_CHECK_MODE=off LEANFAST_URL="http://127.0.0.1:$LPORT" LEANFAST_KEY_ID=lts-merger-1 LEANFAST_SECRET=$MERGER_SECRET \
      python3 -I "$R/base/tools/merger_hz1.py" pass ) > "$fx/out" 2>&1 || fail "1: pass off failed"
done
load bogus "$MERGER_SECRET"
[[ $MERGER_CHECK_MODE == off && $MERGER_HZ1_ON == 0 ]] && grep -q 'not off, shadow, hz1 or large: taken as off' "$fx/setup.out" || fail "1: an unknown value is not off"
[[ ! -e $MOCK_LF/calls.log ]] || fail "1: a request was made off"
# merger_loop.sh: every hook through a declare -F guard (the functions above are no-ops off)
L="$here/tools/merger_loop.sh"
[[ $(grep -c 'merger_hz1' "$L") == 11 ]] || fail "1: merger_loop.sh's hz1 lines changed ($(grep -c merger_hz1 "$L"))"
while IFS= read -r line; do
  [[ $line =~ declare\ -F\ merger_hz1_|\&\&\ merger_hz1_state\ load|merger_hz1\.sh|merger_hz1_setup\;\ fi ]] || fail "1: an unguarded hook: $line"
done < <(grep 'merger_hz1_[a-z_]* ' "$L" | grep -v '^ *#')
ok "1 off: nothing runs, nothing is noted or sent"

# --- 2 -----------------------------------------------------------------------------------------------------------------
fresh 2; H2=$(pr 2 1 proofs/b.lean='theorem y : True := trivial')
load shadow ""; load shadow ""
[[ $MERGER_CHECK_MODE == shadow && $MERGER_HZ1_ON == 0 ]] || fail "2: on without a key"
[[ $(grep -c 'no key (secret LTS_MERGER_KEY empty)' "$R/merger_out.txt") == 1 ]] || fail "2: not said exactly once: $(cat "$R/merger_out.txt")"
merger_hz1_start; note 2 "$H2" rejected proofs/b.lean; merger_hz1_summary
[[ -z $HZ1PID && ! -e $R/hz1/checkproof.tsv && ! -e $MOCK_LF/calls.log ]] || fail "2: work without a key"
load shadow "" test-key ""
[[ $MERGER_HZ1_ON == 0 ]] || fail "2: on with a key id but no secret"
ok "2 empty key: skipped, said once"

fresh 2; H2=$(pr 2 1 proofs/b.lean='theorem y : True := trivial')
load shadow "" test-key "$MOCK_LF_SECRET"
[[ $MERGER_HZ1_ON == 0 && ! -e $R/hz1/key ]] || fail "2: the site lanes' key was taken"
note 2 "$H2" rejected proofs/b.lean
[[ ! -e $MOCK_LF/calls.log ]] || fail "2: a request without LTS_MERGER_KEY"
fresh 2; load shadow "$MERGER_SECRET"$'\n' test-key "$MOCK_LF_SECRET"
[[ $(cat "$R/hz1/key_id") == lts-merger-1 && $(cat "$R/hz1/key") == "$MERGER_SECRET" ]] || fail "2: LTS_MERGER_KEY (as its key file, a newline after) not taken"
fresh 2; load shadow "lts-merger-1:$MERGER_SECRET" test-key "$MOCK_LF_SECRET"
[[ $MERGER_HZ1_ON == 0 && ! -e $R/hz1/key ]] && grep -q 'LTS_MERGER_KEY is not a hex secret' "$fx/setup.out" &&
  ! grep -q "$MERGER_SECRET" "$fx/setup.out" "$R/merger_out.txt" || fail "2: a malformed LTS_MERGER_KEY"
ok "2 LTS_MERGER_KEY only: no fallback to the site lanes' key"

# --- 3 -----------------------------------------------------------------------------------------------------------------
fresh 3
H11=$(pr 11 1 proofs/p11.lean='theorem p11 : True := trivial')
H12=$(pr 12 1 proofs/p12.lean='theorem p12 : True := trivial')
H13=$(pr 13 1 proofs/p13.lean='theorem p13 : True := by rejectme')
H14=$(pr 14 1 proofs/p14.lean='theorem p14 : True := by rejectme')
load shadow "$MERGER_SECRET"
[[ $MERGER_HZ1_ON == 1 && -z ${LTS_MERGER_KEY+x} && $(stat -c %a "$R/hz1/key") == 600 ]] || fail "3: the key is not moved to its file"
[[ $(cat "$R/hz1/key") == "$MERGER_SECRET" ]] || fail "3: the key file"
note 11 "$H11" accepted proofs/p11.lean; note 12 "$H12" rejected proofs/p12.lean
note 13 "$H13" rejected proofs/p13.lean; note 14 "$H14" accepted proofs/p14.lean
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && ! -s $fx/rows && ! -e $R/batch ]] || fail "3: shadow wrote rows (rc $rc): $(cat "$fx/rows" "$fx/err")"
[[ $(posts) == 1 ]] || fail "3: posts $(posts)"
jq -e --arg m "$MAIN" '.oma_commit == $m and (.files | length) == 4 and .try_timeout_s == 1800 and .lease_s == 900 and
  (.client_batch_id | test("^mhz777x0001[0-9a-f]{6}-p1$")) and ([.files[].id] | sort) == ["s11","s12","s13","s14"]' \
  "$MOCK_LF/posts.log" > /dev/null || fail "3: the POST: $(cat "$MOCK_LF/posts.log")"
jq -se 'all(.[]; .key == "lts-merger-1" and .auth)' "$MOCK_LF/calls.log" > /dev/null || fail "3: a call with another key"
! grep -q "$MERGER_SECRET" "$fx/err" "$R/merger_out.txt" "$MOCK_LF/posts.log" || fail "3: the key in a log"
! grep -q 'theorem' "$fx/err" || fail "3: a file's text in the log"
merger_hz1_py report > "$fx/rep" 2>> "$fx/err"
grep -qx "MERGER_SHADOW hz1_accept_checkproof_reject pr=12 head=$H12 path=proofs/p12.lean env=$MAIN" "$fx/rep" || fail "3: pr 12 not reported: $(cat "$fx/rep")"
grep -q "MERGER_SHADOW hz1_reject_checkproof_accept pr=14 " "$fx/rep" || fail "3: pr 14 not reported"
[[ $(wc -l < "$fx/rep") == 2 && $(wc -l < "$R/merger_hz1_parity.jsonl") == 4 ]] || fail "3: report $(cat "$fx/rep")"
merger_hz1_py report > "$fx/rep2"; [[ ! -s $fx/rep2 ]] || fail "3: reported twice"
GITHUB_STEP_SUMMARY="$fx/summary.md" merger_hz1_summary > "$fx/sum.out"
grep -q 'hz1 accepts that check-proof rejected: 1' "$fx/summary.md" && grep -q '#12 `proofs/p12.lean`' "$fx/summary.md" &&
  grep -q 'MERGER_SHADOW summary heads=4 hz1_accept_checkproof_reject=1 hz1_reject_checkproof_accept=1' "$fx/sum.out" ||
  fail "3: summary: $(cat "$fx/summary.md" "$fx/sum.out")"
merger_hz1_py pass > /dev/null 2>&1; [[ $? == 3 && $(posts) == 1 ]] || fail "3: checked again"
ok "3 shadow: decisions untouched, hz1-accept/check-proof-reject reported"

# --- 4 -----------------------------------------------------------------------------------------------------------------
fresh 4
H21=$(pr 21 1 proofs/p21.lean='theorem p21 : True := trivial')
H22=$(pr 22 1 proofs/p22.lean='theorem p22 : True := by flaky')
H23=$(pr 23 1 proofs/p23.lean='theorem p23 : True := by forgereceipt')
H24=$(pr 24 1 proofs/p24.lean='theorem p24 : True := by otherbytesreceipt')
H25=$(pr 25 1 proofs/p25.lean='theorem p25 : True := by rejectme')
H26=$(pr 26 1 proofs/p26.lean='theorem p26 : True := trivial' proofs/p26b.lean='theorem q : True := trivial')
H27=$(pr 27 1 proofs/p27.lean='theorem p27 : True := trivial')
H28=$(pr 28 0 proofs/p28.lean='theorem p28 : True := trivial')
H29=$(pr 29 1 proofs/p29.lean='theorem p29 : True := by noreceipt')
H30=$(pr 30 1 statements/s30.lean='theorem s30 : True := sorry')
touch "$R/done/pr.27.$H27"
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 ]] || fail "4: rc $rc $(cat "$fx/err")"
jq -e '([.files[].id] | sort) == ["s21","s22","s23","s24","s25","s29","s30"]' "$MOCK_LF/posts.log" > /dev/null ||
  fail "4: sent $(jq -c '[.files[].id]' "$MOCK_LF/posts.log")"
[[ $(wc -l < "$fx/rows") == 2 ]] || fail "4: rows: $(cat "$fx/rows")"
row=$(grep -P '^b21-' "$fx/rows"); row30=$(grep -P '^b30-' "$fx/rows")
IFS=$'\t' read -r id sha att url upd conc title mode extra <<< "$row"
[[ $id =~ ^b21-${H21:0:12}-r[1-9][0-9]*$ && $sha == "$H21" && $att == 3 && $url == "https://github.com/o/r/actions/runs/777#pr-21-${H21:0:12}" &&
   $conc == success && $title == "batch #21" && $mode == batch && -z $extra ]] || fail "4: the row: $row"
( REPO=o/r; source "$here/tools/merger_pick.sh"; canonical_batch_identity "$id" "$sha" "$url" "$title" ) || fail "4: not a canonical batch row"
d="$R/batch/$id"
[[ $(cat "$d/pr.txt") == 21 ]] && jq -e --arg m "$MAIN" '. == {verdict:"accepted",reason:"",problem:"p21",kind:null,polarity:null,checker:"remote",env_commit:$m}' "$d/verdict.json" > /dev/null &&
  jq -e --slurpfile v "$d/verdict.json" --arg id "$id" --arg h "$H21" --arg w "$upd" \
    '.batch == {id:$id,pr:21,head:$h,checked_at:$w} and del(.batch) == $v[0]' "$d/order.json" > /dev/null || fail "4: the batch files: $(cat "$d"/*)"
# tools/verdict_one.sh's own decision on these files: accepted, the head's one new file
mkdir -p "$fx/v4/artifact" "$fx/v4/base/data"; cp "$d/verdict.json" "$fx/v4/artifact/"
printf '{"problems":[]}' > "$fx/v4/base/data/catalog.json"; printf '[{"filename":"proofs/p21.lean","status":"added"}]' > "$fx/v4/files.json"
sed -n "/^tick refs; REST_FILES=/,/^PY$/p" "$here/tools/verdict_one.sh" | sed '1d;$d' > "$fx/decide.py"
[[ $(cd "$fx/v4" && python3 -I "$fx/decide.py" | sed -n '1p;2p' | tr '\n' ' ') == "accepted proofs/p21.lean " ]] || fail "4: verdict_one.sh does not read it as accepted"
for p in 22 23 24 25 29; do ! grep -qP "^b$p-" "$fx/rows" || fail "4: a row for #$p"; done
jq -se 'map({(.pr|tostring): [.hz1, .receipt]}) | add == {"21":["accepted","ok"],"22":["fault","none"],"23":["unverified","bad_sig"],
  "24":["unverified","receipt_mismatch"],"25":["rejected","none"],"29":["unverified","unsigned"],"30":["accepted","ok"]}' "$R/hz1/results.jsonl" > /dev/null ||
  fail "4: results $(jq -sc 'map([.pr,.hz1,.receipt])' "$R/hz1/results.jsonl")"
[[ $(ls "$R/batch" | sort | cut -d- -f1 | tr '\n' ' ') == "b21 b30 " ]] || fail "4: batch files: $(ls "$R/batch")"
jq -se 'map(select(.hz1 == "unverified")) | all(.[]; (keys | sort) == ["batch_id","env_commit","head","hz1","mode","oma_commit","path","pr","receipt","sha256","t"])' \
  "$R/hz1/results.jsonl" > /dev/null || fail "4: an unverified line with more than codes"
! grep -qiE 'compiles|theorem' "$R/hz1/results.jsonl" || fail "4: hz1's text in results.jsonl"
grep -q '#23 proofs/p23.lean: accept with a receipt refused here (bad_sig)' "$fx/err" && grep -q '#24 proofs/p24.lean: accept with a receipt refused here (receipt_mismatch)' "$fx/err" &&
  grep -q '#29 proofs/p29.lean: accept with a receipt refused here (unsigned)' "$fx/err" || fail "4: refusals not logged: $(cat "$fx/err")"
grep -qP "^26\t$H26\tnot one new file" "$R/hz1/skip.tsv" || fail "4: #26 not skipped"
[[ -e $R/hz1/receipts/21.$H21.json ]] || fail "4: the receipt is not kept"
# again: nothing sent (the unverified accepts are recorded answers: hz1 would answer the same bytes the same way)
merger_hz1_py pass > "$fx/rows2" 2>/dev/null; rc=$?
[[ $rc == 3 && ! -s $fx/rows2 && $(posts) == 1 ]] || fail "4: second pass: rc $rc, $(posts) POSTs"
GITHUB_STEP_SUMMARY="$fx/summary4.md" merger_hz1_summary > /dev/null
grep -q 'did not verify here (no row): bad_sig 1, receipt_mismatch 1, unsigned 1' "$fx/summary4.md" || fail "4: summary: $(cat "$fx/summary4.md")"
ok "4 hz1: a row only for a verified receipt of the head's bytes"

# --- 4b: the receipt's main must be base's main or after it (hz1 review, 20 Dec, P2-1) -------------------------------
# base/ as a shallow clone (depth 1) of main; main moves on after it (hz1 checks at its newest main at or after oma)
shallow_base() { rm -rf "$R/base"; G clone -q --depth=1 "file://$O" "$R/base"; mkdir -p "$R/base/tools"
  cp "$here/tools/merger_hz1.py" "$here/tools/merger_hz1.sh" "$here/tools/accept_lane.py" "$here/tools/leanfast.py" "$R/base/tools/"; }
main_moves() {  # $1 commits on main after base/'s: prints the newest
  local i; G -C "$W" checkout -q --detach "$(G -C "$W" ls-remote "$O" refs/heads/main | cut -f1)"
  for i in $(seq 1 "$1"); do printf 'm%s\n' "$i" >> "$W/README.md"; G -C "$W" commit -qam "main $i"; done
  G -C "$W" push -q "$O" HEAD:refs/heads/main; G -C "$W" rev-parse HEAD; }
fresh 4b; H40=$(pr 40 1 proofs/p40.lean='theorem p40 : True := trivial'); shallow_base
NEW=$(main_moves 3); printf '%s' "$NEW" > "$MOCK_LF/env"
! G -C "$R/base" cat-file -e "$NEW" 2>/dev/null && [[ $(G -C "$R/base" rev-parse --is-shallow-repository) == true ]] || fail "4b: the setup"
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
row=$(grep -P '^b40-' "$fx/rows"); id=${row%%$'\t'*}
[[ $(wc -l < "$fx/rows") == 1 && -n $row ]] && jq -e --arg n "$NEW" '.checker == "remote" and .env_commit == $n' "$R/batch/$id/verdict.json" > /dev/null &&
  jq -e --arg n "$NEW" --arg m "$MAIN" '.hz1 == "accepted" and .receipt == "ok" and .env_commit == $n and .oma_commit == $m' "$R/hz1/results.jsonl" > /dev/null ||
  fail "4b: a newer main not fetched and verified: $(cat "$fx/err" "$fx/rows")"
! G -C "$R/base" cat-file -e "$NEW" 2>/dev/null && G -C "$R/hz1/env" merge-base --is-ancestor "$MAIN" "$NEW" || fail "4b: base/ changed, or main not read into hz1/env"
fresh 4b; H41=$(pr 41 1 proofs/p41.lean='theorem p41 : True := trivial')
printf 'e%.0s' $(seq 40) > "$MOCK_LF/env"
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
[[ ! -s $fx/rows && ! -e $R/batch ]] && grep -q '#41 proofs/p41.lean: accept with a receipt refused here (env_unknown)' "$fx/err" &&
  jq -e '.hz1 == "unverified" and .receipt == "env_unknown" and .env_commit == ("e" * 40)' "$R/hz1/results.jsonl" > /dev/null ||
  fail "4b: unknown env_commit: $(cat "$fx/err" "$fx/rows")"
grep -q "env_commit eeeeeeeeeeee not placed against oma ${MAIN:0:12}: env not in the fetched window (depth 1000, or not on main)" "$fx/err" ||
  fail "4b: the gap not told: $(cat "$fx/err")"
merger_hz1_py pass > /dev/null 2>&1; rc=$?
[[ $rc == 3 && $(posts) == 1 ]] || fail "4b: env_unknown sent again (rc $rc, $(posts) POSTs)"
fresh 4c; H42=$(pr 42 1 proofs/p42.lean='theorem p42 : True := trivial')
OLD=$MAIN; MAIN=$(main_moves 2); G -C "$R/base" pull -q --ff-only; printf '%s' "$OLD" > "$MOCK_LF/env"
H43=$(pr 43 1 proofs/p43.lean='theorem p43 : True := trivial')
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
[[ ! -s $fx/rows && ! -e $R/batch ]] && grep -q '#43 proofs/p43.lean: accept with a receipt refused here (env_before_base)' "$fx/err" &&
  jq -se --arg o "$OLD" 'map(select(.pr == 43)) | length == 1 and .[0].hz1 == "unverified" and .[0].receipt == "env_before_base" and .[0].env_commit == $o' "$R/hz1/results.jsonl" > /dev/null ||
  fail "4b: older env_commit: $(cat "$fx/err" "$fx/rows")"
# base/ shallow at the newest main, the receipt's main before it and not in base/: read from main, refused
fresh 4c; OLD=$MAIN; MAIN=$(main_moves 2); shallow_base; printf '%s' "$OLD" > "$MOCK_LF/env"
H44=$(pr 44 1 proofs/p44.lean='theorem p44 : True := trivial')
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
[[ ! -s $fx/rows && ! -e $R/batch ]] && jq -e '.hz1 == "unverified" and .receipt == "env_before_base"' "$R/hz1/results.jsonl" > /dev/null ||
  fail "4b: older env_commit, shallow base/: $(cat "$fx/err" "$fx/rows")"
# a main that is not after base's, both read whole: a real non-descendant, said so
fresh 4d; H45=$(pr 45 1 proofs/p45.lean='theorem p45 : True := trivial')
X=$(G -C "$W" commit-tree "$(G -C "$W" rev-parse "$MAIN^{tree}")" -m unrelated); G -C "$W" push -q "$O" "$X:refs/heads/side"
printf '%s' "$X" > "$MOCK_LF/env"
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
[[ ! -s $fx/rows ]] && jq -e '.hz1 == "unverified" and .receipt == "env_unknown"' "$R/hz1/results.jsonl" > /dev/null &&
  grep -q "env_commit ${X:0:12} not placed against oma ${MAIN:0:12}: both present, not descendant$" "$fx/err" ||
  fail "4b: unrelated env_commit: $(cat "$fx/err" "$fx/rows")"
# a newer main past the window (MERGER_HZ1_ENV_DEPTH 10, main 15 ahead of base's): too shallow, said so
fresh 4e; H46=$(pr 46 1 proofs/p46.lean='theorem p46 : True := trivial'); shallow_base
NEW=$(main_moves 15); printf '%s' "$NEW" > "$MOCK_LF/env"
load hz1 "$MERGER_SECRET"
MERGER_HZ1_ENV_DEPTH=10 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
[[ ! -s $fx/rows ]] && jq -e '.hz1 == "unverified" and .receipt == "env_unknown"' "$R/hz1/results.jsonl" > /dev/null &&
  grep -q "env_commit ${NEW:0:12} not placed against oma ${MAIN:0:12}: both present, history cut by the fetched window (too shallow: depth 10)" "$fx/err" ||
  fail "4b: too shallow: $(cat "$fx/err" "$fx/rows")"
! grep -qiE 'theorem|trivial' "$fx/err" || fail "4b: a file's text in the log"
grep -q '"MERGER_HZ1_ENV_DEPTH", 1000, 10, 5000' "$here/tools/merger_hz1.py" || fail "4b: the depth's default is not 1000"
rm -f "$MOCK_LF/env"
ok "4b a receipt from a newer main: fetched and verified; from a main before base's, or unknown: unverified, recorded, not sent again"

# --- 5 -----------------------------------------------------------------------------------------------------------------
fresh 5
declare -A HB=() HD=()
for n in $(seq 31 55); do HB[$n]=$(pr "$n" 1 "proofs/q$n.lean=theorem q$n : True := trivial"); done
echo '{"lts-merger-1": [20, 150]}' > "$MOCK_LF/keycaps"
load hz1 "$MERGER_SECRET"
MERGER_HZ1_BATCH=40 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
jq -se '.[0].files | length == 20 and ([.[].id] == [range(31;51) | "s\(.)"])' "$MOCK_LF/posts.log" > /dev/null || fail "5: first batch $(jq -sc '.[0].files|map(.id)' "$MOCK_LF/posts.log")"
[[ $(wc -l < "$fx/rows") == 20 && ! -e $MOCK_LF/refused.log ]] || fail "5: rows $(wc -l < "$fx/rows"), refused: $(cat "$MOCK_LF/refused.log" 2>/dev/null)"
[[ $(cut -f7 "$fx/rows" | tr '\n' ' ') == "$(for n in $(seq 31 50); do printf 'batch #%s ' "$n"; done)" ]] || fail "5: not oldest first"
# hz1's room (the shared queue cap, LTS_MAX_QUEUED_ALL 60; the key's own): none -> nothing sent, exit 4 (asked again
# later, never an error); some -> the batch fits it; a 429 all the same -> exit 4, no row, nothing counted against the PR
printf '0\n' > "$MOCK_LF/rooms"
MERGER_HZ1_BATCH=40 merger_hz1_py pass > "$fx/rows" 2>/dev/null; rc=$?
[[ $rc == 4 && ! -s $fx/rows && $(posts) == 1 ]] || fail "5: no room: rc $rc posts $(posts)"
printf '3\n' > "$MOCK_LF/rooms"
MERGER_HZ1_BATCH=40 merger_hz1_py pass > "$fx/rows" 2>/dev/null; rc=$?
jq -se '.[1].files | length == 3 and ([.[].id] == ["s51","s52","s53"])' "$MOCK_LF/posts.log" > /dev/null &&
  [[ $rc == 0 && $(wc -l < "$fx/rows") == 3 ]] || fail "5: room 3: rc $rc $(jq -sc '.[1].files|map(.id)' "$MOCK_LF/posts.log")"
echo 1 > "$MOCK_LF/full"
MERGER_HZ1_BATCH=40 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 4 && ! -s $fx/rows ]] && grep -q 'HTTP 429' "$fx/err" || fail "5: a 429: rc $rc $(cat "$fx/err")"
MERGER_HZ1_BATCH=40 merger_hz1_py pass > "$fx/rows" 2>/dev/null
jq -se '.[-1].files | length == 2 and ([.[].id] == ["s54","s55"])' "$MOCK_LF/posts.log" > /dev/null && [[ $(wc -l < "$fx/rows") == 2 ]] || fail "5: after the 429"
grep -q 'MERGER_HZ1_BATCH:-20' "$here/tools/merger_hz1.sh" && grep -q '^BATCH_CAP = 20 ' "$here/tools/merger_hz1.py" || fail "5: the default is not 20"
ok "5 batches of at most 20, oldest first, within hz1's room (none: wait, never an error)"

# --- 6 -----------------------------------------------------------------------------------------------------------------
fresh 6; H61=$(pr 61 1 proofs/p61.lean='theorem p61 : True := trivial')
load hz1 "$MERGER_SECRET"; MERGER_HZ1_URL=http://127.0.0.1:9
t0=$SECONDS; merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 2 && ! -s $fx/rows && ! -e $R/hz1/results.jsonl && ! -e $R/batch ]] || fail "6: unreachable: rc $rc $(cat "$fx/rows")"
grep -q 'the checking server took no batch (HTTP 0)' "$fx/err" || fail "6: not logged"
(( SECONDS - t0 < 60 )) || fail "6: unreachable took $(( SECONDS - t0 )) s"
MERGER_HZ1_URL="http://127.0.0.1:$LPORT"; touch "$MOCK_LF/gone"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && ! -s $fx/rows && ! -e $R/hz1/results.jsonl && $(grep -c "^61	$H61" "$R/hz1/tries.tsv") == 1 ]] || fail "6: lost batch: rc $rc"
grep -q '"method": "DELETE"' "$MOCK_LF/calls.log" || fail "6: the lost batch not cancelled"
rm -f "$MOCK_LF/gone"; merger_hz1_py pass > "$fx/rows" 2>/dev/null
[[ $(wc -l < "$fx/rows") == 1 ]] || fail "6: not asked again after hz1 came back"
ok "6 unreachable or lost: no row, asked again later"

# --- 7 -----------------------------------------------------------------------------------------------------------------
fresh 7; H71=$(pr 71 1 proofs/p71.lean='theorem p71 : True := trivial')
mkdir -p "$R/base/.github"; touch "$R/base/.github/land-audit-stop"
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
[[ ! -s $fx/rows && ! -e $R/batch ]] && jq -e '.hz1 == "accepted"' "$R/hz1/results.jsonl" > /dev/null || fail "7: a row under the land audit stop"
ok "7 the land audit stop: recorded, no row"

# --- 8 -----------------------------------------------------------------------------------------------------------------
fresh 8; H81=$(pr 81 1 proofs/p81.lean='theorem p81 : True := trivial')
load hz1 "$MERGER_SECRET"; SPOOL="$fx/spool8"; mkdir -p "$SPOOL"
spool() { cat >> "$SPOOL/rows"; }
MERGER_HZ1_IDLE=1 merger_hz1_start
for _ in $(seq 1 100); do [[ -s $SPOOL/rows ]] && break; sleep 0.2; done
[[ $(cut -f7 "$SPOOL/rows" 2>/dev/null) == "batch #81" ]] || fail "8: no row spooled"
echo 60 > "$MOCK_LF/delay"
H82=$(pr 82 1 proofs/p82.lean='theorem p82 : True := by straggler'); H83=$(pr 83 1 proofs/p83.lean='theorem p83 : True := trivial')
for _ in $(seq 1 150); do grep -q 'batch #83' "$SPOOL/rows" && break; sleep 0.2; done
# (the accept of #83 is spooled while #82 still runs: a row is not held for the rest of its batch)
grep -q 'batch #83' "$SPOOL/rows" && [[ -s $R/hz1/inflight ]] || fail "8: #83's row not spooled while its batch runs"
merger_hz1_stop
grep -q '"method": "DELETE"' "$MOCK_LF/calls.log" || fail "8: the batch in flight not cancelled at the stop"
! pgrep -f "$R/base/tools/merger_hz1.py" > /dev/null || fail "8: a pass still runs"
[[ -z $HZ1PID && ! -e $R/hz1/inflight ]] || fail "8: stop"
ok "8 the poller: rows spooled; stopped, its batch cancelled"

# --- 9 -----------------------------------------------------------------------------------------------------------------
fresh 9
S9='theorem s9 : True := sorry'
for n in 90 91 92 93 94; do HD[$n]=$(pr "$n" 1 "statements/s9.lean=$S9"); done   # (5 pull requests, the same bytes)
H95=$(pr 95 1 statements/s95.lean='theorem s95 : True := sorry')
H96=$(pr 96 1 statements/s95.lean='theorem s95b : True := sorry')   # (the same path, other bytes)
H97=$(pr 97 1 statements/a.lean='theorem a2 : True := trivial')     # (a path on main: statements/a.lean)
H99=$(pr 99 1 proofs/p99.lean=$'import OMAStatements.S_missing\n\ntheorem OMA.solution : True := trivial')
H100=$(pr 100 1 proofs/p100.lean=$'-- import OMAStatements.S_missing\n/- import OMAReductions.R_none -/\nimport OMAStatements.«S_a»\nimport Mathlib\n\ntheorem OMA.solution : True := trivial')
H101=$(pr 101 1 proofs/p101.lean=$'import Mathlib\nimport OMAReductions.R_missing_R1\n\ntheorem OMA.solution : True := trivial')
H102=$(pr 102 1 proofs/p102.lean=$'import OMAStatements.S_a.sub\n\ntheorem OMA.solution : True := trivial')   # (never stageable)
H103=$(pr 103 1 proofs/p103.lean=$'import OMAStatements.«S_a-b»\n\ntheorem OMA.solution : True := trivial')   # (no file maps to it)
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 1 ]] && jq -e '([.files[].id] | sort) == ["s100","s90","s95"]' "$MOCK_LF/posts.log" > /dev/null ||
  fail "9: sent $(jq -c '[.files[].id]' "$MOCK_LF/posts.log" 2>/dev/null) (rc $rc) $(cat "$fx/err")"
[[ $(wc -l < "$fx/rows") == 3 ]] || fail "9: rows $(cat "$fx/rows")"
[[ $(awk -F'\t' '{print $2 ":" $4}' "$R/hz1/held.tsv" | sort -n | tr '\n' ' ') == "91:duplicate 92:duplicate 93:duplicate 94:duplicate 96:duplicate 99:prerequisite 101:prerequisite " ]] ||
  fail "9: held $(cat "$R/hz1/held.tsv" 2>/dev/null)"
grep -qP "^97\t$H97\tpath on main$" "$R/hz1/skip.tsv" || fail "9: #97 (path on main) $(cat "$R/hz1/skip.tsv" 2>/dev/null)"
grep -q 'held back, left to check-proof: duplicate 5, prerequisite 2 (first missing import: OMAStatements.S_missing)$' "$fx/err" || fail "9: not logged: $(cat "$fx/err")"
grep -qP "^102\t$H102\timport not stageable$" "$R/hz1/skip.tsv" && grep -qP "^103\t$H103\timport not stageable$" "$R/hz1/skip.tsv" ||
  fail "9: not stageable: $(cat "$R/hz1/skip.tsv")"
! grep -qE 'theorem|sorry' "$fx/err" "$R/hz1/held.tsv" || fail "9: a file's text in the log"
# across passes (no hold: looked at at once): #90 and #95 accepted, still open: their bytes and paths are not sent again
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 3 && $(posts) == 1 && ! -s $fx/rows ]] || fail "9: sent again (rc $rc, $(posts) POSTs) $(cat "$fx/err")"
# within the hold (default 900 s): not even looked at
merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 3 && $(posts) == 1 ]] && ! grep -q 'held back' "$fx/err" || fail "9: the held heads looked at again within the hold"
# #90 closed (no merge ref): the next oldest of its bytes is sent, the others still held
G -C "$O" update-ref -d refs/pull/90/merge; rm -f "$R/hz1/refs.txt"
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 2 ]] && jq -se '.[1].files | map(.id) == ["s91"]' "$MOCK_LF/posts.log" > /dev/null ||
  fail "9: after #90 closed: $(jq -sc '.[1].files | map(.id)' "$MOCK_LF/posts.log" 2>/dev/null) (rc $rc)"
# the prerequisite merged on main (base/ = main): #99 sent; #101's still missing
G -C "$W" checkout -q --detach "$MAIN"; printf 'theorem m : True := sorry\n' > "$W/statements/missing.lean"
G -C "$W" add -A; G -C "$W" commit -qm missing; G -C "$W" push -q "$O" HEAD:refs/heads/main; G -C "$R/base" pull -q --ff-only
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 3 ]] && jq -se '.[2].files | map(.id) == ["s99"]' "$MOCK_LF/posts.log" > /dev/null ||
  fail "9: after the prerequisite merged: $(jq -sc '.[2].files | map(.id)' "$MOCK_LF/posts.log" 2>/dev/null) (rc $rc) $(cat "$fx/err")"
grep -q '(first missing import: OMAReductions.R_missing_R1)$' "$fx/err" || fail "9: the missing import: $(cat "$fx/err")"
[[ $(grep -c 'import not stageable' "$R/hz1/skip.tsv") == 2 ]] && ! grep -qP '^\d+\t10[23]\t' "$R/hz1/held.tsv" ||
  fail "9: a head not stageable looked at again: $(cat "$R/hz1/skip.tsv")"
GITHUB_STEP_SUMMARY="$fx/summary9.md" merger_hz1_summary > /dev/null
grep -q 'hz1 slots saved, heads left to check-proof: duplicate 5, prerequisite not on main 2, repeat timeout 0 (held in the last hour), path on main 1, import not stageable 2' "$fx/summary9.md" ||
  fail "9: summary: $(cat "$fx/summary9.md")"
ok "9 hz1's slots: duplicates (oldest only, across passes too), paths on main, prerequisites not on main: left to check-proof"

# --- 10: the prerequisite index against tools/oma_stage.lean's own rule ---------------------------------------------------
fresh 10
mkdir -p "$fx/m10/statements/sub" "$fx/m10/reductions"
for f in foo-bar a.b "x'y" $'\xc3\xa9t\xc3\xa9' 'with space' 9lives .hidden dup-a dup_a S_ sub/deep; do printf 'x\n' > "$fx/m10/statements/$f.lean"; done
mkdir -p "$fx/m10/statements/dir.lean"; printf 'x\n' > "$fx/m10/statements/dir.lean/inner.lean"; printf 'x\n' > "$fx/m10/statements/README.md"
for f in r-1 'R+2' 'Mixed.Case_3'; do printf 'x\n' > "$fx/m10/reductions/$f.lean"; done
G init -q "$fx/m10"; G -C "$fx/m10" add -A; G -C "$fx/m10" commit -qm fixture
ROOT="$fx/r10" python3 -I - "$here/tools/oma_stage.lean" "$R/base/tools/merger_hz1.py" "$fx/m10" > "$fx/out10" 2>&1 <<'PY' || fail "10: $(cat "$fx/out10")"
import importlib.util, os, re, subprocess, sys
lean = open(sys.argv[1], encoding="utf-8").read()
# oma_stage.lean's rule, from its own text: a change there fails here until merger_hz1.py follows it
need = [r'#\["ls-tree", "-z", "--name-only", "HEAD", "--", directory \+\+ "/"\]',
        r'if name\.startsWith "\." \|\| !name\.endsWith "\.lean" then\s+continue',
        r'let stem := \(name\.dropEnd 5\)\.toString',
        r"let key := modulePrefix \+\+ stem\.map \(fun c => if c\.isAlphanum then c else '_'\)",
        r'index := index\.insert key \(if index\.contains key then none else some \(FilePath\.mk path\)\)',
        r'let some \(some source\) := index\[key\]\?']
for n in need:
    assert re.search(n, lean), "oma_stage.lean's rule changed: " + n
libs = dict((m[0], (m[1], m[2])) for m in re.findall(
    r'\| \.str \(\.str \.anonymous "(\w+)"\) module => some \("\1", "(\w+)", "(\w+)", module\)', lean))
spec = importlib.util.spec_from_file_location("m", sys.argv[2]); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
assert libs == m.OMA_LIBS, (libs, m.OMA_LIBS)
# the same rule written out from Lean's definitions (Char.isAlphanum: ASCII letters and digits only), applied to the
# fixture's ls-tree as oma_stage.lean lists it (the directory's own entries, not recursive)
alnum = lambda c: "A" <= c <= "Z" or "a" <= c <= "z" or "0" <= c <= "9"
want = {}
for lib, (directory, prefix) in libs.items():
    ls = subprocess.run(["git", "-C", sys.argv[3], "ls-tree", "-z", "--name-only", "HEAD", "--", directory + "/"],
                        capture_output=True, check=True).stdout.decode().split("\0")
    index = {}
    for path in ls:
        name = path.rsplit("/", 1)[-1]
        if not path or name.startswith(".") or not name.endswith(".lean"):
            continue
        key = prefix + "".join(c if alnum(c) else "_" for c in name[:-5])
        index[key] = None if key in index else path
    want[lib] = {k for k, v in index.items() if v is not None}
cfg = m.Cfg(); cfg.base = sys.argv[3]
got = m.main_modules(cfg, "HEAD")
assert got == want, (got, want)
assert want["OMAStatements"] == {"S_foo_bar", "S_a_b", "S_x_y", "S__t_", "S_with_space", "S_9lives", "S_S_", "S_dir"}, want
assert want["OMAReductions"] == {"R_r_1", "R_R_2", "R_Mixed_Case_3"}, want
# the header's names: Lean's Name components (\u00ab\u00bb quoted), the key as staged; a name never staged: None
imp = m.oma_imports("import OMAStatements.S_foo_bar\nimport OMAStatements.\u00abS_a_b\u00bb\nimport OMAReductions.R_R_2\n"
                    "import OMAStatements.S_a.sub\nimport OMAStatements.\u00abS_foo-bar\u00bb\nimport OMAReductions.S_x_y\n"
                    "import OMAStatements\nimport Mathlib\n")
assert imp == [("OMAStatements", "S_foo_bar"), ("OMAStatements", "S_a_b"), ("OMAReductions", "R_R_2"),
               ("OMAStatements", None), ("OMAStatements", None), ("OMAReductions", None), ("OMAStatements", None)], imp
assert all(k in got[lib] for lib, k in imp[:3])
assert "S_dup_a" not in got["OMAStatements"]   # (two files, one key: oma_stage.lean has no unique source)
print("ok")
PY
[[ $(cat "$fx/out10") == ok ]] && ok "10 the prerequisite index follows tools/oma_stage.lean's rule (read from its text) on representative names"

# --- 11: held.tsv pruned ---------------------------------------------------------------------------------------------
fresh 11; load hz1 "$MERGER_SECRET"; mkdir -p "$R/hz1"; now=$(date -u +%s); hx=$(printf 'a%.0s' $(seq 40))
printf '%s\t7\t%s\tduplicate\tproofs/old.lean\n%s\t8\t%s\tprerequisite\tproofs/mid.lean\n%s\t9\t%s\tduplicate\tproofs/new.lean\njunk\n%s\t9\t%s\ttheorem x\tproofs/new.lean\n%s\t9\tzz\tduplicate\tproofs/new.lean\n' \
  $((now - 7300)) "$hx" $((now - 5000)) "$hx" $((now - 60)) "$hx" $((now - 60)) "$hx" $((now - 60)) > "$R/hz1/held.tsv"
merger_hz1_py pass > /dev/null 2>&1; rc=$?
[[ $rc == 3 && $(cut -f2 "$R/hz1/held.tsv" | tr '\n' ' ') == "9 " ]] && ! ls -a "$R/hz1" | grep -q '^\.tmp' ||
  fail "11: held.tsv not pruned to the hour (rc $rc): $(cat "$R/hz1/held.tsv")"
printf '%s\t8\t%s\tprerequisite\tproofs/mid.lean\n' $((now - 5000)) "$hx" >> "$R/hz1/held.tsv"
MERGER_HZ1_HOLD_SECONDS=7200 merger_hz1_py pass > /dev/null 2>&1
[[ $(cut -f2 "$R/hz1/held.tsv" | tr '\n' ' ') == "9 8 " ]] || fail "11: a hold longer than the hour cut short: $(cat "$R/hz1/held.tsv")"
ok "11 held.tsv: its last hour (or the hold), well-formed rows only, rewritten at a pass's start"

# --- 12: top-up ------------------------------------------------------------------------------------------------------
# a proxy in front of the mock: every request passed through as is (signed, so it must not change); GET /v1/capacity's
# answer merged with $MOCK_LF/capover (JSON) when it exists: the mock's own free_slots is always 10
cat > "$fx/capproxy.py" <<'PY'
import http.client, json, os, sys, urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
UP, D = int(sys.argv[1]), os.environ["MOCK_LF"]
class P(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass
    def go(self):
        n = int(self.headers.get("Content-Length") or 0)
        body = self.rfile.read(n) if n else None
        hd = {k: v for k, v in self.headers.items() if k.lower() not in ("host", "connection", "content-length")}
        c = http.client.HTTPConnection("127.0.0.1", UP, timeout=120)
        c.request(self.command, self.path, body=body, headers=hd)
        r = c.getresponse(); out = r.read(); st = r.status
        if self.command == "GET" and urllib.parse.urlparse(self.path).path == "/v1/capacity" and st == 200:
            try:
                over = json.load(open(os.path.join(D, "capover")))
                out = json.dumps(dict(json.loads(out), **over)).encode()
            except FileNotFoundError:
                pass
        self.send_response(st)
        for k in ("Retry-After", "Content-Type"):
            if r.getheader(k):
                self.send_header(k, r.getheader(k))
        self.send_header("Content-Length", str(len(out)))
        self.end_headers()
        try:
            self.wfile.write(out)
        except (BrokenPipeError, ConnectionResetError):   # (a pass killed mid-request)
            pass
    do_GET = do_POST = do_DELETE = go
srv = ThreadingHTTPServer(("127.0.0.1", 0), P)
open(sys.argv[2] + ".tmp", "w").write(str(srv.server_address[1])); os.replace(sys.argv[2] + ".tmp", sys.argv[2])
srv.serve_forever()
PY
python3 -I "$fx/capproxy.py" "$LPORT" "$fx/px.port" & CAPPX=$!
trap 'kill $MOCKLF $CAPPX 2>/dev/null; rm -rf "$fx"' EXIT
for _ in $(seq 1 100); do [[ -s $fx/px.port ]] && break; sleep 0.05; done
PPORT=$(cat "$fx/px.port" 2>/dev/null); [[ $PPORT =~ ^[0-9]+$ ]] || fail "12: the proxy did not start"
ids() { jq -sc --argjson i "$1" '.[$i].files | map(.id)' "$MOCK_LF/posts.log" 2>/dev/null; }
orders() { jq -sc --argjson i "$1" '.[$i].files | map(.order)' "$MOCK_LF/posts.log" 2>/dev/null; }
seqids() { local n o=""; for n in $(seq "$1" "$2"); do o+="\"s$n\","; done; printf '[%s]' "${o%,}"; }
caps() { jq -s 'map(select(.path | startswith("/v1/capacity"))) | length' "$MOCK_LF/calls.log"; }
deleted() { jq -sr 'map(select(.method == "DELETE") | .path | split("?")[0] | split("/")[-1]) | sort | join(" ")' "$MOCK_LF/calls.log"; }
# topup_case <case> <first pr> <last pr> <stragglers: the first n> <capover JSON> [<rooms>]: the origin, the merger
# pointed at the proxy (no key caps in the mock: its count of a key's open jobs spans cases, an earlier case's straggler
# would take this one's room; the 20 open are checked from the merger's own counts, 12d)
topup_case() {
  local n c
  fresh "$1"
  for n in $(seq "$2" "$3"); do c=trivial; (( n < $2 + $4 )) && c='by straggler'; pr "$n" 1 "proofs/t$n.lean=theorem t$n : True := $c" > /dev/null; done
  printf '%s' "$5" > "$MOCK_LF/capover"
  [[ -z ${6:-} ]] || printf '%s\n' "$6" > "$MOCK_LF/rooms"
  load hz1 "$MERGER_SECRET"; MERGER_HZ1_URL="http://127.0.0.1:$PPORT"
}
# 12a free_slots > 0 (queued_all 5): 26 heads, the first batch 20 (one straggler, 8 s), top-ups of 4 then 2 from the
# 6 vetted heads left, oldest first, each followed: every file answered, its receipt verified, a row, a try
topup_case 12a 120 145 1 '{"free_slots": 3, "queued_all": 5}'; echo 8 > "$MOCK_LF/delay"
MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
cb=$(jq -sr '.[0].client_batch_id' "$MOCK_LF/posts.log"); cb=${cb%-p1}
[[ $rc == 0 && $(posts) == 3 && $(ids 0) == "$(seqids 120 139)" && $(ids 1) == "$(seqids 140 143)" && $(ids 2) == "$(seqids 144 145)" ]] ||
  fail "12a: rc $rc, posts $(posts): $(ids 0) $(ids 1) $(ids 2) $(cat "$fx/err")"
[[ $(orders 1) == "[20,21,22,23]" && $(orders 2) == "[24,25]" ]] && jq -se --arg c "$cb" '[.[].client_batch_id] == [$c+"-p1", $c+"-p2", $c+"-p3"]' "$MOCK_LF/posts.log" > /dev/null &&
  jq -se --arg m "$MAIN" 'all(.[]; .oma_commit == $m)' "$MOCK_LF/posts.log" > /dev/null || fail "12a: orders, claim or main: $(jq -sc 'map([.client_batch_id, (.files|map(.order))])' "$MOCK_LF/posts.log")"
[[ $(wc -l < "$fx/rows") == 26 && $(wc -l < "$R/hz1/tries.tsv") == 26 && ! -e $R/hz1/inflight ]] ||
  fail "12a: rows $(wc -l < "$fx/rows"), tries $(wc -l < "$R/hz1/tries.tsv" 2>/dev/null)"
jq -se 'length == 26 and all(.[]; .hz1 == "accepted" and .receipt == "ok") and (map(.batch_id) | unique | length) == 3' "$R/hz1/results.jsonl" > /dev/null ||
  fail "12a: results $(jq -sc 'map([.pr, .hz1, .receipt, .batch_id])' "$R/hz1/results.jsonl" 2>/dev/null)"
[[ $(grep -c 'top-up: batch ' "$fx/err") == 2 ]] && grep -q 'and 2 top-up batches (6 files): accepted 26; 26 rows$' "$fx/err" &&
  ! grep -qE 'theorem|trivial' "$fx/err" || fail "12a: the log: $(cat "$fx/err")"
ok "12a top-up: free_slots > 0 -> the next oldest vetted heads sent in small batches, each verified as the first"
# 12b queued_all < 2 with no free slot: a top-up (the first batch one file: the room 1)
topup_case 12b 150 152 1 '{"free_slots": 0, "queued_all": 1}' 1; echo 6 > "$MOCK_LF/delay"
MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 2 && $(ids 0) == '["s150"]' && $(ids 1) == '["s151","s152"]' && $(wc -l < "$fx/rows") == 3 ]] ||
  fail "12b: rc $rc, posts $(posts): $(ids 0) $(ids 1) $(cat "$fx/err")"
# a spare head decided meanwhile (check-proof's done marker, made at the first POST): not in the top-up
topup_case 12b 150 152 1 '{"free_slots": 0, "queued_all": 1}' 1; echo 6 > "$MOCK_LF/delay"
printf 'touch %q' "$R/done/pr.151.$(G -C "$O" rev-parse refs/pull/151/head)" > "$MOCK_LF/onpost"
MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 2 && $(ids 1) == '["s152"]' && $(wc -l < "$fx/rows") == 2 ]] || fail "12b: a decided head in a top-up: $(ids 1) $(cat "$fx/err")"
ok "12b top-up: queued_all < 2 -> sent (a head decided meanwhile left out)"
# 12c queued_all >= 2 and free_slots == 0: the site lanes keep first claim, no top-up; the capacity not asked more
# often than every MERGER_HZ1_TOPUP_SECONDS
topup_case 12c 150 152 1 '{"free_slots": 0, "queued_all": 2}' 1; echo 7 > "$MOCK_LF/delay"
MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
nc=$(caps)
[[ $rc == 0 && $(posts) == 1 && $(wc -l < "$fx/rows") == 1 && $(wc -l < "$R/hz1/tries.tsv") == 1 ]] && (( nc >= 2 && nc <= 5 )) &&
  ! grep -q 'top-up' "$fx/err" || fail "12c: rc $rc, posts $(posts), capacity asked $nc times: $(cat "$fx/err")"
topup_case 12c 150 152 1 '{"free_slots": 0, "queued_all": 9}' 1; echo 4 > "$MOCK_LF/delay"
MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > /dev/null 2>&1
[[ $(posts) == 1 ]] || fail "12c: a top-up with queued_all 9 and no free slot"
ok "12c top-up: queued_all >= 2 and free_slots == 0 -> none (lanes first), the capacity asked sparingly"
# 12d the key's 20 open: 17 stragglers in the first batch -> top-ups of 3 at most (17 + 3 = 20); every top-up's files
# and the merger's unanswered ones before it within 20 (its log: counts only)
topup_case 12d 160 199 17 '{"free_slots": 3, "queued_all": 0}'; echo 9 > "$MOCK_LF/delay"
MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) -ge 3 && $(ids 0) == "$(seqids 160 179)" ]] &&
  jq -se '.[1:] | all(.[]; (.files | length) <= 3)' "$MOCK_LF/posts.log" > /dev/null &&
  [[ $(wc -l < "$fx/rows") == $(jq -s 'map(.files | length) | add' "$MOCK_LF/posts.log") ]] ||
  fail "12d: rc $rc, posts $(jq -sc 'map(.files | length)' "$MOCK_LF/posts.log")"
grep -oP 'top-up: batch \S+ \(\S+\): \K[0-9]+ files \(open before [0-9]+' "$fx/err" | sed -E 's/ files \(open before / /' > "$fx/opens"
[[ $(wc -l < "$fx/opens") == $(( $(posts) - 1 )) ]] || fail "12d: top-ups not logged: $(cat "$fx/err")"
while read -r n o; do (( n + o <= 20 && o >= 17 )) || fail "12d: a top-up of $n with $o open"; done < "$fx/opens"
ok "12d top-up: the merger's unanswered files never over the key's 20"
# 12e stopped while a batch and its top-up run: a TERM cancels both; a KILL leaves hz1/inflight naming both, and
# `cancel` (the next pass's start does the same) cancels both; an earlier version's one-id file still read
for how in TERM KILL; do
  topup_case "12e$how" 210 211 2 '{"free_slots": 3, "queued_all": 0}' 1; echo 30 > "$MOCK_LF/delay"
  ( MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err" ) & bg=$!
  for _ in $(seq 1 100); do [[ $(posts) == 2 ]] && break; sleep 0.2; done
  [[ $(posts) == 2 ]] || fail "12e: no top-up sent ($how): $(cat "$fx/err")"
  sleep 0.5; inf=(); mapfile -t inf < "$R/hz1/inflight" 2>/dev/null
  [[ ${#inf[@]} == 2 && ${inf[0]} != "${inf[1]}" ]] || fail "12e: hz1/inflight does not name both batches ($how): ${inf[*]:-}"
  pkill "-$how" -f "$R/base/tools/merger_hz1.py pass"; wait "$bg" 2>/dev/null
  if [[ $how == KILL ]]; then
    [[ -s $R/hz1/inflight && -z $(deleted) ]] || fail "12e: hz1/inflight gone, or a batch cancelled, after a KILL"
    merger_hz1_py cancel 2>> "$fx/err"
  fi
  want=$(printf '%s\n' "${inf[@]:-}" | sort | tr '\n' ' '); want=${want% }
  [[ -n ${inf[0]:-} && $(deleted) == "$want" && ! -e $R/hz1/inflight && ! -s $fx/rows ]] || fail "12e: cancelled '$(deleted)', in flight '$want' ($how)"
done
printf 'b_oldform' > "$R/hz1/inflight"; merger_hz1_py cancel 2> /dev/null
[[ " $(deleted) " == *" b_oldform "* && ! -e $R/hz1/inflight ]] || fail "12e: an earlier version's inflight: $(deleted)"
ok "12e stopped: every batch in flight cancelled (TERM by the pass; KILL by cancel from hz1/inflight)"
# 12f MERGER_HZ1_TOPUP=0: as before, one batch a pass, the capacity asked once
topup_case 12f 120 145 1 '{"free_slots": 3, "queued_all": 0}'; echo 5 > "$MOCK_LF/delay"
MERGER_HZ1_TOPUP=0 MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 1 && $(ids 0) == "$(seqids 120 139)" && $(caps) == 1 && $(wc -l < "$fx/rows") == 20 && $(wc -l < "$R/hz1/tries.tsv") == 20 ]] &&
  ! grep -q 'top-up' "$fx/err" || fail "12f: rc $rc, posts $(posts), capacity $(caps): $(cat "$fx/err")"
ok "12f MERGER_HZ1_TOPUP=0: one batch a pass, as before"

# --- 13: a repeat-timeout fault holds its bytes for 6 h, whatever the pull request -----------------------------------
fresh 13
H300=$(pr 300 1 proofs/r.lean='theorem r : True := repeatslow')
H301=$(pr 301 1 proofs/r2.lean='theorem r : True := repeatslow')
H302=$(pr 302 1 proofs/r3.lean='theorem r3 : True := trivial')
load hz1 "$MERGER_SECRET"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 1 ]] && jq -se '.[0].files | map(.id) == ["s300","s302"]' "$MOCK_LF/posts.log" > /dev/null ||
  fail "13: first pass: $(jq -sc '.[0].files | map(.id)' "$MOCK_LF/posts.log" 2>/dev/null) (rc $rc) $(cat "$fx/err")"
jq -se --arg h "$H300" 'map(select(.pr == 300)) | length == 1 and .[0].hz1 == "fault" and .[0].receipt == "repeat_timeout" and .[0].head == $h' \
  "$R/hz1/results.jsonl" > /dev/null || fail "13: #300 not recorded as repeat_timeout: $(cat "$R/hz1/results.jsonl")"
# the next pass: #301 (the same bytes, another pull request and path) is held, never sent; hz1's text in no file here
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 3 && $(posts) == 1 ]] && grep -qP "^\d+\t301\t$H301\trepeat_timeout\tproofs/r2.lean$" "$R/hz1/held.tsv" ||
  fail "13: #301 sent or not held (rc $rc, $(posts) POSTs): $(cat "$R/hz1/held.tsv" 2>/dev/null) $(cat "$fx/err")"
grep -q 'held back, left to check-proof: repeat_timeout 1$' "$fx/err" || fail "13: not logged: $(cat "$fx/err")"
! grep -rqs 'earlier timeouts' "$fx/err" "$R/hz1" || fail "13: hz1's text kept here"
GITHUB_STEP_SUMMARY="$fx/summary13.md" merger_hz1_summary > /dev/null
grep -q 'prerequisite not on main 0, repeat timeout 1 (held in the last hour)' "$fx/summary13.md" || fail "13: summary: $(cat "$fx/summary13.md")"
# 6 h later (the fault's row older than 6 h): #301 is sent
jq -c '.t -= 21700' "$R/hz1/results.jsonl" > "$fx/res13" && mv "$fx/res13" "$R/hz1/results.jsonl"
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 2 ]] && jq -se '.[1].files | map(.id) == ["s301"]' "$MOCK_LF/posts.log" > /dev/null ||
  fail "13: after 6 h: $(jq -sc '.[1].files | map(.id)' "$MOCK_LF/posts.log" 2>/dev/null) (rc $rc) $(cat "$fx/err")"
ok "13 a repeat-timeout fault: its bytes held for 6 h (any pull request), then sent again; hz1's text never kept"

# --- 14: bytes hz1 rejected are held for every head that carries them ---------------------------------------------------
fresh 14
WD=$'import OMAStatements.S_a\n\ntheorem OMA.solution : True := rejectme'
main_push() { G -C "$W" add -A; G -C "$W" commit -qm "$1"; G -C "$W" push -q "$O" HEAD:refs/heads/main; G -C "$R/base" pull -q --ff-only; }
G -C "$W" checkout -q --detach "$MAIN"; mkdir -p "$W/proofs"; printf '%s\n' "$WD" > "$W/proofs/wd.lean"; main_push "a proof lands"
MAIN=$(G -C "$W" rev-parse HEAD)
for n in 400 401 402 403; do HD[$n]=$(pr "$n" 1 "proofs/own$n.lean=theorem o$n : True := trivial"); done
H404=$(pr 404 1 'proofs/wd.lean=theorem other : True := trivial')   # (the same path, a proof of its own)
H405=$(pr 405 1 'proofs/own400.lean=theorem o400b : True := trivial')   # (as #400: opened later)
# main withdraws wd.lean and gets the pull requests' own files: wd.lean is now all that each head "adds"
G -C "$W" checkout -q --detach "$MAIN"; rm "$W/proofs/wd.lean"
for n in 400 401 402 403; do printf 'theorem landed : True := trivial\n' > "$W/proofs/own$n.lean"; done; main_push "withdrawn"
load hz1 "$MERGER_SECRET"
sent14() { jq -sc 'map(.files | map(.id))' "$MOCK_LF/posts.log"; }
G -C "$O" update-ref -d refs/pull/404/merge; G -C "$O" update-ref -d refs/pull/405/merge
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(sent14) == '[["s400"]]' && ! -s $fx/rows ]] || fail "14: first pass: $(sent14) (rc $rc) $(cat "$fx/err")"
jq -se 'length == 1 and .[0].hz1 == "rejected" and (.[0].imports | keys) == ["OMAStatements.S_a"]' "$R/hz1/results.jsonl" > /dev/null ||
  fail "14: recorded: $(cat "$R/hz1/results.jsonl")"
# the other heads, and one opened since: held, not sent (before: one a pass); #404's own bytes at that path are sent
G -C "$O" update-ref refs/pull/404/merge "$H404"; G -C "$O" update-ref refs/pull/405/merge "$H405"; rm -f "$R/hz1/refs.txt"
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(sent14) == '[["s400"],["s404"]]' ]] || fail "14: second pass: $(sent14) (rc $rc) $(cat "$fx/err")"
[[ $(grep -P "\trejected_bytes\tproofs/wd.lean$" "$R/hz1/held.tsv" | cut -f2 | tr '\n' ' ') == "401 402 403 405 " ]] || fail "14: held $(cat "$R/hz1/held.tsv")"
grep -q 'held back, left to check-proof: rejected_bytes 4$' "$fx/err" || fail "14: not logged: $(cat "$fx/err")"
[[ $(jq -s 'map(.pr) | sort == [400, 404]' "$R/hz1/results.jsonl") == true && ! -s $R/hz1/skip.tsv ]] || fail "14: a verdict or a skip for a held head"
GITHUB_STEP_SUMMARY="$fx/summary14.md" merger_hz1_summary > /dev/null
grep -q 'bytes already rejected 4 (last 6 h)$' "$fx/summary14.md" || fail "14: summary: $(cat "$fx/summary14.md")"
# past MERGER_HZ1_HOLD_SECONDS (and held.tsv's hour): the rows kept, the scan still moves past those heads
awk -F'\t' -v OFS='\t' '{ $1 -= 7200 } 1' "$R/hz1/held.tsv" | grep rejected_bytes > "$fx/held14"; cp "$fx/held14" "$R/hz1/held.tsv"
G -C "$O" update-ref -d refs/pull/404/merge; rm -f "$R/hz1/refs.txt"   # (#404 landed or closed)
merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 3 && $(posts) == 2 && ! -s $fx/err ]] && cmp -s "$fx/held14" "$R/hz1/held.tsv" || fail "14: looked at again within 6 h (rc $rc) $(cat "$fx/err")"
# main moves elsewhere: still held; the statement the file imports changes: sent again, once
printf 'x\n' > "$W/README.md"; printf 'theorem b : True := trivial\n' > "$W/statements/b.lean"; main_push elsewhere
merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 3 && $(posts) == 2 ]] || fail "14: sent again though its imports did not change (rc $rc) $(cat "$fx/err")"
printf 'theorem a : True := by trivial\n' > "$W/statements/a.lean"; main_push "the statement corrected"
merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(sent14) == '[["s400"],["s404"],["s401"]]' ]] || fail "14: the statement changed: $(sent14) (rc $rc) $(cat "$fx/err")"
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 3 && $(posts) == 3 ]] || fail "14: sent again after the second rejection (rc $rc) $(cat "$fx/err")"
# 6 h later: sent again
jq -c '.t -= 21700' "$R/hz1/results.jsonl" > "$fx/res14" && mv "$fx/res14" "$R/hz1/results.jsonl"
awk -F'\t' -v OFS='\t' '{ $1 -= 21700 } 1' "$R/hz1/held.tsv" > "$fx/held14"; mv "$fx/held14" "$R/hz1/held.tsv"
merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 4 && $(jq -sc '.[3].files | map(.id)' "$MOCK_LF/posts.log") == '["s402"]' ]] || fail "14: after 6 h: $(sent14) (rc $rc) $(cat "$fx/err")"
# a new merger (hz1/ is not kept): one send, the others held
rm -rf "$R/hz1"; load hz1 "$MERGER_SECRET"
for _ in 1 2 3; do MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > /dev/null 2> "$fx/err"; done
[[ $(posts) == 5 && $(jq -sc '.[4].files | map(.id)' "$MOCK_LF/posts.log") == '["s400"]' ]] || fail "14: a new merger: $(sent14) $(cat "$fx/err")"
ok "14 bytes hz1 rejected: one send for all the heads that carry them, again when an import changed or after 6 h"

# --- 15: two rejected files at one path, only one of which imports the statement that changes ---------------------------
fresh 15
MAIN=$(G -C "$O" rev-parse refs/heads/main)
WE='theorem OMA.solution : True := rejectme'
pr 500 1 "proofs/two.lean=$WD" > /dev/null; pr 501 1 "proofs/two.lean=$WD" > /dev/null; pr 502 1 "proofs/two.lean=$WE" > /dev/null
load hz1 "$MERGER_SECRET"
for _ in 1 2 3; do MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > /dev/null 2> "$fx/err"; done
[[ $(sent14) == '[["s500"],["s502"]]' ]] || fail "15: before: $(sent14) $(cat "$fx/err")"
awk -F'\t' -v OFS='\t' '{ $1 -= 7200 } 1' "$R/hz1/held.tsv" > "$fx/held15"; mv "$fx/held15" "$R/hz1/held.tsv"
G -C "$W" checkout -q --detach "$MAIN"; printf 'theorem a : True := by exact trivial\n' > "$W/statements/a.lean"; main_push "the statement corrected again"
merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(sent14) == '[["s500"],["s502"],["s501"]]' ]] || fail "15: the import changed: $(sent14) (rc $rc) $(cat "$fx/err")"
ok "15 other rejected bytes at the same path do not keep a head held once its own import changed"

# --- 16: large files, one at a time, only while hz1 is idle ------------------------------------------------------------
big=$(python3 -c 'print("theorem big : True := trivial\n" + "-- " + "x" * 300000)')
topup_case 16a 600 603 0 '{"free_slots": 3, "queued_all": 0}'
pr 604 1 "proofs/big604.lean=$big" > /dev/null
printf '602\t%s\n604\t%s\n' "$(G -C "$O" rev-parse refs/pull/602/head)" "$(G -C "$O" rev-parse refs/pull/604/head)" > "$(mkdir -p "$R/base/.github" && echo "$R/base/.github/merger-hz1-large.tsv")"
MERGER_HZ1_TOPUP_SECONDS=2 MERGER_HZ1_LARGE_TRY_TIMEOUT=3600 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 1 && $(ids 0) == '["s602"]' && $(wc -l < "$fx/rows") == 1 ]] && grep -q 'a large file, hz1 idle' "$fx/err" &&
  jq -se '.[0].files[0].order > 1000000000000 and .[0].try_timeout_s == 3600' "$MOCK_LF/posts.log" > /dev/null || fail "16a: rc $rc, posts $(posts): $(ids 0) $(orders 0) $(cat "$fx/err")"
MERGER_HZ1_TOPUP=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 2 && $(ids 1) == '["s600","s601","s603"]' ]] && grep -q "the ordinary pass's turn" "$fx/err" &&
  jq -se '.[1].try_timeout_s == 1800' "$MOCK_LF/posts.log" > /dev/null ||
  fail "16a: the pass after a large one: rc $rc, $(ids 1) $(cat "$fx/err")"
MERGER_HZ1_TOPUP_SECONDS=2 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 3 && $(ids 2) == '["s604"]' && $(wc -l < "$fx/rows") == 1 ]] || fail "16a: the file over MERGER_HZ1_MAX_BYTES: rc $rc, $(ids 2) $(cat "$fx/err")"
ok "16a large files: hz1 idle -> the oldest listed head alone, last in order, up to the lint's size, no top-up; then an ordinary pass without them"
# 16b hz1 with other work: the ordinary pass, without the listed head (never there: not skipped for its size either)
topup_case 16b 600 603 0 '{"free_slots": 0, "queued_all": 3}'
printf '602\t%s\n' "$(G -C "$O" rev-parse refs/pull/602/head)" > "$(mkdir -p "$R/base/.github" && echo "$R/base/.github/merger-hz1-large.tsv")"
MERGER_HZ1_TOPUP=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 1 && $(ids 0) == '["s600","s601","s603"]' ]] && grep -q 'hz1 has other work, the ordinary pass' "$fx/err" &&
  ! grep -q '^602' "$R/hz1/skip.tsv" 2>/dev/null || fail "16b: rc $rc, $(ids 0) $(cat "$fx/err")"
# every listed head held (its prerequisite not on main): the ordinary pass instead, not an idle exit
topup_case 16b2 620 621 0 '{"free_slots": 3, "queued_all": 0}'
pr 622 1 proofs/p622.lean=$'import OMAStatements.S_missing\n\ntheorem OMA.solution : True := trivial' > /dev/null
printf '622\t%s\n' "$(G -C "$O" rev-parse refs/pull/622/head)" > "$(mkdir -p "$R/base/.github" && echo "$R/base/.github/merger-hz1-large.tsv")"
MERGER_HZ1_TOPUP=0 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 1 && $(ids 0) == '["s620","s621"]' ]] || fail "16b: every listed head held: rc $rc, $(ids 0) $(cat "$fx/err")"
ok "16b large files: hz1 with other work, or every listed head held -> the ordinary pass, without the listed heads"
# 16c another file waits after the grace: the large file's batch cancelled, no row
topup_case 16c 610 610 1 '{"free_slots": 3, "queued_all": 0}'; echo 40 > "$MOCK_LF/delay"
printf '610\t%s\n' "$(G -C "$O" rev-parse refs/pull/610/head)" > "$(mkdir -p "$R/base/.github" && echo "$R/base/.github/merger-hz1-large.tsv")"
( MERGER_HZ1_TOPUP_SECONDS=2 MERGER_HZ1_LARGE_GRACE=10 merger_hz1_py pass > "$fx/rows" 2> "$fx/err" ) & bg=$!
for _ in $(seq 1 100); do [[ $(posts) == 1 ]] && break; sleep 0.2; done
sleep 2; printf '%s' '{"free_slots": 0, "queued_all": 1}' > "$MOCK_LF/capover"
wait "$bg"; rc=$?
[[ $rc == 0 && $(posts) == 1 && ! -s $fx/rows && -n $(deleted) ]] && grep -q 'another file waits on hz1 (queued_all 1): the large file cancelled' "$fx/err" ||
  fail "16c: rc $rc, deleted '$(deleted)': $(cat "$fx/err")"
ok "16c large files: another file waiting after the grace -> the large file cancelled"

# --- 17: MERGER_CHECK=large ---------------------------------------------------------------------------------------------
topup_case 17a 700 703 0 '{"free_slots": 3, "queued_all": 0}'
load large "$MERGER_SECRET"; MERGER_HZ1_URL="http://127.0.0.1:$PPORT"
[[ $MERGER_CHECK_MODE == large && $MERGER_HZ1_ON == 1 ]] || fail "17: MERGER_CHECK=large not taken ($MERGER_CHECK_MODE/$MERGER_HZ1_ON)"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 3 && ! -s $MOCK_LF/posts.log ]] || fail "17a: no list: rc $rc, posts $(posts) $(cat "$fx/err")"
printf '702\t%s\n' "$(G -C "$O" rev-parse refs/pull/702/head)" > "$(mkdir -p "$R/base/.github" && echo "$R/base/.github/merger-hz1-large.tsv")"
for _ in 1 2; do merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?; done
[[ $rc == 3 && $(posts) == 1 && $(ids 0) == '["s702"]' ]] && jq -se '.[0].files[0].order > 1000000000000' "$MOCK_LF/posts.log" > /dev/null &&
  jq -se 'length == 1 and .[0].mode == "large" and .[0].hz1 == "accepted"' "$R/hz1/results.jsonl" > /dev/null ||
  fail "17a: rc $rc, posts $(posts): $(ids 0) $(cat "$fx/err")"
note 701 "$(G -C "$O" rev-parse refs/pull/701/head)" rejected proofs/t701.lean
[[ ! -s $R/hz1/checkproof.tsv ]] || fail "17a: check-proof's verdict noted in large mode"
ok "17a MERGER_CHECK=large: the listed head alone on an idle hz1, an accept recorded; the others never sent"
topup_case 17b 710 711 0 '{"free_slots": 0, "queued_all": 2}'
load large "$MERGER_SECRET"; MERGER_HZ1_URL="http://127.0.0.1:$PPORT"
printf '710\t%s\n' "$(G -C "$O" rev-parse refs/pull/710/head)" > "$(mkdir -p "$R/base/.github" && echo "$R/base/.github/merger-hz1-large.tsv")"
merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 4 && ! -s $MOCK_LF/posts.log ]] && grep -q 'large files: hz1 has other work, nothing sent' "$fx/err" || fail "17b: rc $rc, posts $(posts) $(cat "$fx/err")"
load bogus "$MERGER_SECRET"
[[ $MERGER_CHECK_MODE == off && $MERGER_HZ1_ON == 0 ]] || fail "17b: MERGER_CHECK=bogus not off ($MERGER_CHECK_MODE)"
ok "17b MERGER_CHECK=large: hz1 busy -> nothing sent (never an ordinary pass); another value -> off"

# --- 18: the walk --------------------------------------------------------------------------------------------------------
# gh's stand-in: `gh api graphql -f query=...` answered from $GHM/<n> ("<draft> <labels,> <title>"); down: exit 1
export GHM="$fx/ghm" GH_BIN="$fx/ghbin"; mkdir -p "$GHM"
cat > "$GH_BIN" <<'PY'
#!/usr/bin/env python3
import json, os, re, subprocess, sys
d, q = os.environ["GHM"], sys.argv[-1]
open(d + "/calls", "a").write(" ".join(re.findall(r"number: ([0-9]+)", q)) + "\n")
if os.path.exists(d + "/down"):
    sys.exit(1)
repo = {}
for n in re.findall(r"number: ([0-9]+)", q):
    draft, labels, title = (open(f"{d}/{n}").read().rstrip("\n").split(" ", 2) if os.path.exists(f"{d}/{n}") else ("0", "-", f"t{n}"))
    h = subprocess.run(["git", "-C", os.environ["GHO"], "rev-parse", f"refs/pull/{n}/head"], capture_output=True, text=True).stdout.strip()
    repo["p" + n] = {"state": "OPEN", "isDraft": draft == "1", "headRefOid": h, "title": title,
                     "labels": {"nodes": [{"name": x} for x in labels.split(",") if x != "-"]}}
print(json.dumps({"data": {"rateLimit": {"remaining": int(os.environ.get("GHLEFT", "5000"))}, "repository": repo}}))
PY
chmod +x "$GH_BIN"; export GHO="$O"
meta() { printf '%s %s %s\n' "$2" "$3" "$4" > "$GHM/$1"; }   # <n> <draft> <labels or -> <title>
reads() { if [[ -e $GHM/calls ]]; then wc -l < "$GHM/calls"; else echo 0; fi; }
unsent() { [[ ! -s $MOCK_LF/posts.log ]]; }
walk_case() {  # 800-805 dead (a path on main), 806 batch, 807 draft, 808 labelled, 809 held, 810 flag-held, 811-813 real
  local n; fresh "$1"; rm -f "$GHM"/*
  mkdir -p "$W/proofs"; G -C "$W" checkout -q --detach "$MAIN"
  for n in 800 801 802 803 804 805; do printf 'theorem m : True := trivial\n' > "$W/proofs/mo-$n.lean"; done
  G -C "$W" add -A; G -C "$W" commit -qm "proofs land"; G -C "$W" push -q "$O" HEAD:refs/heads/main; G -C "$R/base" pull -q --ff-only
  NEWMAIN=$(G -C "$W" rev-parse HEAD)
  for n in 800 801 802 803 804 805; do pr "$n" 1 "proofs/mo-$n.lean=theorem d$n : True := trivial" > /dev/null; meta "$n" 0 - "mo-$n"; done
  for n in 806 807 808 809 810 811 812 813; do HD[$n]=$(pr "$n" 1 "proofs/mo-$n.lean=theorem r$n : True := trivial"); meta "$n" 0 - "Prove mo-$n"; done
  meta 806 0 - "[batch] 1 file: mo-806"; meta 807 1 - mo-807; meta 808 0 needs-human-review mo-808
  printf '809  # held for a person\n' > "$R/base/tools/merger_hold.txt"
  mkdir -p "$R/flaghold" "$R/base/.github"; echo mo-810 > "$R/flaghold/810.${HD[810]}"
  load hz1 "$MERGER_SECRET"
}
walk_case 18; rm -f "$GHM/calls"
MERGER_HZ1_SCAN=3 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
unsent && [[ $rc == 3 && ! -e $GHM/calls && ! -e $R/hz1/walk.tsv ]] || fail "18: off: rc $rc, reads $(reads)"
echo off > "$R/base/.github/merger-hz1-walk"
MERGER_HZ1_SCAN=3 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"
unsent && [[ ! -e $GHM/calls ]] || fail "18: \"off\" is on"
walk_case 18; echo on > "$R/base/.github/merger-hz1-walk"
MERGER_HZ1_SCAN=3 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == 1 && $(ids 0) == '["s811","s812","s813"]' && $(wc -l < "$fx/rows") == 3 && $(reads) == 1 ]] ||
  fail "18: rc $rc, posts $(posts) $(ids 0), reads $(reads): $(cat "$fx/err")"
[[ $(cut -f2,4 "$R/hz1/walk.tsv" | tr '\t\n' ': ') == "800:main 801:main 802:main 803:main 804:main 805:main 806:later 807:wait 808:wait 811:go 812:go 813:go " ]] ||
  fail "18: codes $(cut -f2,4 "$R/hz1/walk.tsv" | tr '\t\n' ': ')"
! grep -qE 'theorem|trivial|Prove' "$fx/err" "$R/hz1/walk.tsv" || fail "18: a text or a title kept"
for _ in 1 2 3; do MERGER_HZ1_SCAN=3 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?; done   # (nothing better: 800-802, 803-805, 806)
[[ $(posts) == 2 && $(ids 1) == '["s806"]' && $(grep -c 'path on main$' "$R/hz1/skip.tsv") == 6 && $(reads) == 1 ]] ||
  fail "18: the later ones: posts $(posts) $(ids 1), reads $(reads): $(cat "$R/hz1/skip.tsv" "$fx/err")"
MERGER_HZ1_SCAN=3 merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 3 && $(posts) == 2 && $(reads) == 1 ]] || fail "18: nothing left: rc $rc, posts $(posts), reads $(reads)"
# a title that names a file on main while the head adds another: later, not lost
walk_case 18b; echo on > "$R/base/.github/merger-hz1-walk"; meta 811 0 - mo-800
MERGER_HZ1_SCAN=60 merger_hz1_py pass > /dev/null 2>&1; MERGER_HZ1_SCAN=60 merger_hz1_py pass > /dev/null 2>&1
[[ $(ids 0) == '["s812","s813"]' && $(ids 1) == '["s806","s811"]' ]] || fail "18b: $(ids 0) $(ids 1)"
# GitHub does not answer, or the budget is low: the heads as they come, as before (the holds still left out)
for how in down budget; do
  walk_case 18c; echo on > "$R/base/.github/merger-hz1-walk"
  if [[ $how == down ]]; then touch "$GHM/down"; else touch "$R/budget_low"; fi
  MERGER_HZ1_SCAN=60 merger_hz1_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
  [[ $rc == 0 && $(ids 0) == '["s806","s807","s808","s811","s812","s813"]' && ! -e $R/hz1/walk.tsv ]] || fail "18c: $how: rc $rc $(ids 0) $(cat "$fx/err")"
done
# few points left: one read, its answer used, no other
walk_case 18d; echo on > "$R/base/.github/merger-hz1-walk"
GHLEFT=100 MERGER_HZ1_SCAN=60 merger_hz1_py pass > /dev/null 2>&1; [[ $(reads) == 1 && $(ids 0) == '["s811","s812","s813"]' ]] || fail "18d: reads $(reads) $(ids 0)"
# a head moved since the listing: not judged, nothing settled, exit 3 (never round and round)
walk_case 18e; echo on > "$R/base/.github/merger-hz1-walk"
for n in $(seq 800 813); do G -C "$O" update-ref "refs/pull/$n/head" "$NEWMAIN"; done
for n in $(seq 800 813); do printf '%s\trefs/pull/%s/head\n%s\trefs/pull/%s/merge\n' "$(printf 'b%.0s' $(seq 40))" "$n" "$MAIN" "$n"; done > "$R/hz1/refs.txt"
MERGER_HZ1_REFS_MAX_AGE=900 merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
unsent && [[ $rc == 3 && $(reads) == 1 && ! -e $R/hz1/walk.tsv ]] || fail "18e: rc $rc, reads $(reads) $(cat "$fx/err")"
# the holds: a duplicate and a prerequisite take at most a quarter of a scan once their hold is over
walk_case 18f; echo on > "$R/base/.github/merger-hz1-walk"
for n in 720 721 722 723 724 725; do pr "$n" 1 "proofs/mo-$n.lean=import OMAStatements.S_missing$n" > /dev/null; meta "$n" 0 - "mo-$n"; done
MERGER_HZ1_SCAN=6 merger_hz1_py pass > /dev/null 2>&1; rc=$?
unsent && [[ $rc == 0 && $(wc -l < "$R/hz1/held.tsv") == 6 ]] || fail "18f: first pass rc $rc, held $(cat "$R/hz1/held.tsv")"
awk -F'\t' -v OFS='\t' '{ $1 -= 1000 } 1' "$R/hz1/held.tsv" > "$fx/h18"; mv "$fx/h18" "$R/hz1/held.tsv"
MERGER_HZ1_SCAN=4 merger_hz1_py pass > /dev/null 2>&1
[[ $(ids 0) == '["s811","s812","s813"]' && $(wc -l < "$R/hz1/held.tsv") == 7 ]] || fail "18f: $(ids 0), held $(wc -l < "$R/hz1/held.tsv")"
# "on short": a title whose proof is on main comes after the others, and is sent when it is shorter (tools/prooflen.py)
cp "$here/tools/prooflen.py" "$fx/"
long=$'theorem OMA.solution : True := by\n  have h1 : True := trivial\n  have h2 : True := h1\n  have h3 : True := h2\n  have h4 : True := h3\n  exact h4'
mid=$'theorem OMA.solution : True := by\n  have h1 : True := trivial\n  exact h1'
tiny=$'theorem OMA.solution : True :=\n  trivial'
short_case() {  # main holds mo-830 to mo-832 (long); #830, #833 and #834 shorten mo-830; #831 is longer; #832 adds a file too
  walk_case "$1"; local n; cp "$fx/prooflen.py" "$R/base/tools/"; echo "$2" > "$R/base/.github/merger-hz1-walk"
  G -C "$W" checkout -q --detach "$NEWMAIN"
  for n in 830 831 832; do printf '%s\n-- %s\n' "$long" "$n" > "$W/proofs/mo-$n.lean"; done
  G -C "$W" add -A; G -C "$W" commit -qm long; G -C "$W" push -q "$O" HEAD:refs/heads/main; G -C "$R/base" pull -q --ff-only
  pr 830 1 "proofs/mo-830.lean=$mid" > /dev/null; meta 830 0 - mo-830
  pr 831 1 "proofs/mo-831.lean=$long"$'\n\ntheorem OMA.more : True := trivial\ntheorem OMA.solution2 : True := OMA.more' > /dev/null; meta 831 0 - "Prove mo-831"
  pr 832 1 "proofs/mo-832.lean=$tiny" "proofs/mo-832b.lean=$mid" > /dev/null; meta 832 0 - mo-832
  pr 833 1 "proofs/mo-830.lean=$tiny" > /dev/null; meta 833 0 - "mo-830 (shorter proof)"
}
short_case 18g on
for _ in 1 2 3; do merger_hz1_py pass > /dev/null 2> "$fx/err"; done
! jq -s 'map(.files[].id)' "$MOCK_LF/posts.log" | grep -q '"s83[013]"' || fail "18g: a replacement sent without \"short\""
short_case 18h "on short"
MERGER_HZ1_SCAN=3 merger_hz1_py pass > /dev/null 2> "$fx/err"; [[ $(ids 0) == '["s811","s812","s813"]' ]] || fail "18h: not after the others: $(ids 0)"
for _ in 1 2 3 4; do MERGER_HZ1_SCAN=5 merger_hz1_py pass > "$fx/rows$_" 2>> "$fx/err"; done
[[ $(jq -sc 'map(.files[].id)' "$MOCK_LF/posts.log") == '["s811","s812","s813","s830","s806"]' ]] || fail "18h: $(jq -sc 'map(.files|map(.id))' "$MOCK_LF/posts.log") $(cat "$fx/err")"
grep -qP '^831\t.*\tnot shorter$' "$R/hz1/skip.tsv" && [[ $(awk -F'\t' '$2 == 833 { print $4 }' "$R/hz1/held.tsv" | sort -u) == duplicate ]] &&
  jq -se 'any(.[]; .pr == 830 and .hz1 == "accepted" and .receipt == "ok")' "$R/hz1/results.jsonl" > /dev/null || fail "18h: $(cat "$R/hz1/skip.tsv" "$R/hz1/held.tsv" "$fx/err")"
# the oldest one landed: the next is compared with the proof main holds now
G -C "$W" checkout -q --detach "$(G -C "$O" rev-parse refs/heads/main)"; printf '%s\n' "$mid" > "$W/proofs/mo-830.lean"
G -C "$W" commit -qam "a shorter proof lands"; G -C "$W" push -q "$O" HEAD:refs/heads/main; G -C "$R/base" pull -q --ff-only
G -C "$O" update-ref -d refs/pull/830/merge; rm -f "$R/hz1/refs.txt"
MERGER_HZ1_HOLD_SECONDS=0 merger_hz1_py pass > /dev/null 2> "$fx/err"
jq -se '.[-1].files | map(.id) | index("s833") != null' "$MOCK_LF/posts.log" > /dev/null || fail "18h: the next one: $(jq -sc 'map(.files|map(.id))' "$MOCK_LF/posts.log") $(cat "$fx/err")"
# main's tool missing: not known, held, never sent nor dropped
short_case 18i "on short"; rm "$R/base/tools/prooflen.py"
for _ in 1 2 3; do merger_hz1_py pass > /dev/null 2>&1; done
grep -qP '^\d+\t830\t[0-9a-f]+\tnot_compared\t' "$R/hz1/held.tsv" && ! grep -qs '^830' "$R/hz1/skip.tsv" && ! jq -s 'map(.files[].id)' "$MOCK_LF/posts.log" | grep -q '"s830"' || fail "18i: $(cat "$R/hz1/held.tsv")"
ok "18 the walk: the scan spent on the heads hz1 can help, oldest first; the others later or never; off or no answer: as before"

# --- 19: the state across a hand-over, through merger_loop.sh's state_save and state_load --------------------------------
source <(sed -n '/^state_save() {/,/^LAST_STATE=0/p' "$here/tools/merger_loop.sh")
iso() { date -u -d "@$1" +%FT%TZ; }
restart_log() { echo "$*"; }
cp "$here/tools/merger_turn.py" "$here/tools/credit_retries.py" "$fx/"
state_dirs() { export ORDER_ROWS="$R/review-rows" CREDIT_RETRY_FILE="$R/credit_retry.txt"; mkdir -p "$R/remerge" "$R/done" "$ORDER_ROWS"
  cp "$fx/merger_turn.py" "$fx/credit_retries.py" "$R/base/tools/"; touch "$R/queue.tsv" "$R/vlog.txt" "$R/merger_out.txt" "$CREDIT_RETRY_FILE"; }
next_merger() {  # the same origin, a new directory: base/ = main, nothing else
  R="$fx/root.$1"; rm -rf "$R"; mkdir -p "$R/done"; G clone -q "$O" "$R/base"; mkdir -p "$R/base/tools" "$R/base/.github"
  cp "$here/tools/merger_hz1.py" "$here/tools/merger_hz1.sh" "$here/tools/accept_lane.py" "$here/tools/leanfast.py" "$R/base/tools/"
  printf '809  # held for a person\n' > "$R/base/tools/merger_hold.txt"; mkdir -p "$R/flaghold"; echo mo-810 > "$R/flaghold/810.${HD[810]}"
  echo on > "$R/base/.github/merger-hz1-walk"; [[ $2 != on ]] || echo on > "$R/base/.github/merger-hz1-state"
  load hz1 "$MERGER_SECRET"; state_dirs; }
saved_state() { G -C "$O" show "refs/heads/merger-state:hz1-state.jsonl" 2>/dev/null; }
walk_case 19a; echo on > "$R/base/.github/merger-hz1-walk"; state_dirs
HD[814]=$(pr 814 1 'proofs/mo-814.lean=theorem r814 : True := by rejectme'); meta 814 0 - mo-814
HD[815]=$(pr 815 1 'proofs/mo-815.lean=theorem r815 : True := by forgereceipt'); meta 815 0 - mo-815
pr 816 1 'proofs/mo-816.lean=theorem r816 : True := trivial' 'proofs/mo-816b.lean=theorem b : True := trivial' > /dev/null; meta 816 0 - mo-816
rm -f "$GHM/calls"; merger_hz1_py pass > /dev/null 2>&1
( state_save ) > /dev/null 2>&1; [[ -n $(G -C "$O" rev-parse -q --verify refs/heads/merger-state) && -z $(saved_state) ]] || fail "19: a state file with the switch off"
echo on > "$R/base/.github/merger-hz1-state"
for i in 1 2 3; do printf '900\t%s\n' "$(printf 'c%.0s' $(seq 40))" >> "$R/hz1/tries.tsv"; done   # (not open: dropped)
( state_save ) > "$fx/ss" 2>&1 || fail "19: state_save failed: $(cat "$fx/ss")"
saved_state > "$fx/st19"
jq -se '(map(select(.k == "r")) | map([.pr, .hz1]) | sort) == [[814,"rejected"],[815,"unverified"]] and (map(select(.k == "s")) | map(.pr)) == []
  and (map(select(.pr == 900)) | length) == 0 and .[0].k == "c" and .[0].answers.accepted == 3 and all(.[]; .hz1 != "accepted")' "$fx/st19" > /dev/null ||
  fail "19: saved: $(cat "$fx/st19")"
! grep -qE 'theorem|trivial|Prove' "$fx/st19" || fail "19: a text in the state"
printf 'Traceback: a line of its own\n07:00:00 merger hz1: batch b_1: accepted 2; 2 rows\n' >> "$R/hz1/log.txt"
merger_hz1_py state-save "$fx/log19" && [[ $(head -n 1 "$fx/log19" | jq -r '.log[-1]') == "07:00:00 merger hz1: batch b_1: accepted 2; 2 rows" ]] && ! grep -q Traceback "$fx/log19" || fail "19: the log's last lines"
n1=$(posts); r1=$(reads)
next_merger 19b on; state_load > "$fx/sl" 2>&1 || fail "19: state_load failed: $(cat "$fx/sl")"
merger_hz1_py pass > /dev/null 2> "$fx/err"; rc=$?
[[ $rc == 0 && $(posts) == $((n1 + 1)) && $(ids "$n1") == '["s811","s812","s813"]' && $(reads) == "$r1" ]] ||
  fail "19: the next merger: rc $rc, $(ids "$n1"), reads $(reads) after $r1: $(cat "$fx/sl" "$fx/err")"
# the switch off for the next merger: the file on the branch is not used
next_merger 19c off; state_load > /dev/null 2>&1; [[ ! -e $R/hz1/results.jsonl && ! -e $R/hz1/walk.tsv ]] || fail "19: loaded with the switch off"
# a file with a forged accept, an old row, a bad one, sends at the limit
next_merger 19d on; now=$(date -u +%s)
{ jq -nc --arg h "${HD[811]}" --argjson t "$now" '{k:"r",t:$t,pr:811,head:$h,path:"proofs/mo-811.lean",hz1:"accepted",receipt:"ok",sha256:"x"}'
  jq -nc --arg h "${HD[812]}" --argjson t "$((now - 90000))" '{k:"r",t:$t,pr:812,head:$h,path:"proofs/mo-812.lean",hz1:"rejected",receipt:"none"}'
  jq -nc --arg h "${HD[813]}" --argjson t "$now" '{k:"s",t:$t,pr:813,head:$h,why:"x\ty"}'
  jq -nc --arg h "${HD[813]}" --argjson t "$now" '{k:"t",t:$t,pr:813,head:$h,n:3}'; echo '{"k":"r"'; echo '[1]'
  jq -nc --arg h "${HD[814]}" --argjson t "$now" '{k:"t",t:$t,pr:814,head:$h,n:2}'; } > "$fx/forged"
merger_hz1_state load "$fx/forged" || fail "19: a forged file stopped the load"
[[ ! -e $R/hz1/results.jsonl && ! -e $R/hz1/skip.tsv && $(cut -f1 "$R/hz1/tries.tsv" | tr '\n' ' ') == "814 814 " ]] || fail "19: forged rows taken: $(cat "$R"/hz1/*.tsv "$R/hz1/results.jsonl" 2>/dev/null)"
printf '814\t%s\n' "${HD[814]}" >> "$R/hz1/tries.tsv"; merger_hz1_state save "$fx/out19" && jq -se 'map(select(.k == "t") | .n) == [2]' "$fx/out19" > /dev/null || fail "19: the last try is not left"
# the bound; saved again only after 4 minutes; the retry tick never writes, it takes the last one; a merger's own state is kept
for i in $(seq 1 400); do printf '%s\t%s\t%s\tgo\n' "$now" 811 "${HD[811]}"; printf '%s\t%s\tnot UTF-8\n' "$i" "$(printf 'd%.0s' $(seq 40))"; done | awk -F'\t' -v a="$R/hz1/walk.tsv" -v b="$R/hz1/skip.tsv" '{ print > (NF == 4 ? a : b) }'
rm -f "$R/hz1/state.jsonl" "$R/hz1/refs.txt"
MERGER_HZ1_STATE_BYTES=5000 merger_hz1_state save "$fx/out19"; [[ $(stat -c %s "$fx/out19") -le 5000 && $(wc -l < "$fx/out19") -gt 5 ]] || fail "19: the bound: $(stat -c %s "$fx/out19") bytes"
merger_hz1_state save "$fx/out19b" && cmp -s "$fx/out19" "$fx/out19b" || fail "19: written again at once"
touch -d '1 hour ago' "$R/hz1/state.jsonl"; OMA_RETRY_DEADLINE=1 merger_hz1_state save "$fx/out19b" && cmp -s "$fx/out19" "$fx/out19b" || fail "19: the retry tick did not take the last one"
cp "$R/hz1/tries.tsv" "$fx/tr"; merger_hz1_state load "$fx/st19"; cmp -s "$fx/tr" "$R/hz1/tries.tsv" && [[ ! -e $R/hz1/results.jsonl ]] || fail "19: loaded over a merger's own state"
# an accept whose main could not be placed (GitHub not read), and a file too large for an ordinary pass: the next merger
# sends the first again, and the second once base/.github/merger-hz1-large.tsv lists it; neither is taken from an older file
next_merger 19e on; printf 'e%.0s' $(seq 40) > "$MOCK_LF/env"; rm -f "$R/hz1/refs.txt"
HD[817]=$(pr 817 1 "proofs/mo-817.lean=theorem r817 : True := by trivial -- $(printf 'x%.0s' $(seq 1200))"); meta 817 0 - mo-817
MERGER_HZ1_MAX_BYTES=1024 merger_hz1_py pass > /dev/null 2> "$fx/err"; rm -f "$MOCK_LF/env"
[[ $(jq -r 'select(.receipt == "env_unknown") | .pr' "$R/hz1/results.jsonl" | sort -u | tr '\n' ' ') == "811 812 813 " && $(cut -f1,3 "$R/hz1/skip.tsv") == *$'817\tbytes not sendable'* ]] ||
  fail "19: the setup of the two kinds: $(cat "$fx/err" "$R/hz1/results.jsonl" "$R/hz1/skip.tsv")"
( state_save ) > "$fx/ss" 2>&1 || fail "19: state_save failed: $(cat "$fx/ss")"
saved_state > "$fx/st19e"
jq -se 'length > 1 and all(.[]; ((.receipt // "") | startswith("env_") | not) and .why != "bytes not sendable")
  and (map(select((.k == "r" or .k == "t") and .pr >= 811 and .pr <= 813)) | length) == 0' "$fx/st19e" > /dev/null || fail "19: kept: $(cat "$fx/st19e")"
{ cat "$fx/st19e"; jq -c '. + {k: "r"}' "$R/hz1/results.jsonl"; jq -nc --arg h "${HD[817]}" --argjson t "$(date -u +%s)" '{k:"s",t:$t,pr:817,head:$h,why:"bytes not sendable"}'; } > "$fx/older"
n1=$(posts); next_merger 19f on; printf '817\t%s\n' "${HD[817]}" > "$R/base/.github/merger-hz1-large.tsv"
merger_hz1_state load "$fx/older" || fail "19: an older file not loaded"
merger_hz1_py pass > /dev/null 2> "$fx/err"; merger_hz1_py pass > /dev/null 2>> "$fx/err"
[[ $(posts) == $((n1 + 2)) && $(jq -sc --argjson n "$n1" '[.[$n:][].files[].id] | sort' "$MOCK_LF/posts.log") == *'"s811","s812","s813"'*'"s817"'* ]] ||
  fail "19: not sent again: $(ids "$n1") $(ids $((n1 + 1))): $(cat "$fx/err")"
# what main says: a rejection whose imported statement changed since, a title or a "path on main" whose file is withdrawn, and
# a receipt whose key was not pinned are looked at again by the next merger; without a change, nothing is sent or read again
walk_case 19g; echo on > "$R/base/.github/merger-hz1-walk"; echo on > "$R/base/.github/merger-hz1-state"; state_dirs
for n in 806 807 808 809 810 812 813; do G -C "$O" update-ref -d "refs/pull/$n/merge"; done
HD[814]=$(pr 814 1 'proofs/mo-814.lean=theorem r814 : True := by rejectme'); meta 814 0 - mo-814
HD[818]=$(pr 818 1 $'proofs/mo-818.lean=import OMAStatements.S_a\n\ntheorem r818 : True := by rejectme'); meta 818 0 - mo-818
HD[819]=$(pr 819 1 $'proofs/mo-819.lean=import OMAStatements.S_a\n\ntheorem r819 : True := by rejectme'); meta 819 0 - mo-819
# (no list of keys: hz1's production key alone, which did not sign these)
rm -f "$GHM/calls"; for _ in 1 2 3; do MERGER_HZ1_RECEIPT_KEYS="" merger_hz1_py pass > /dev/null 2> "$fx/err"; done
[[ $(jq -r '"\(.pr):\(.hz1):\(.receipt)"' "$R/hz1/results.jsonl" | sort | tr '\n' ' ') == "811:unverified:unknown_key 814:rejected:none 818:rejected:none 819:rejected:none " &&
   $(grep -c 'path on main$' "$R/hz1/skip.tsv") == 6 && $(cut -f2,4 "$R/hz1/walk.tsv" | grep -c 'main$') == 6 ]] || fail "19g: the setup: $(cat "$R/hz1/results.jsonl" "$R/hz1/skip.tsv" "$R/hz1/walk.tsv" "$fx/err")"
printf '813\t%s\tnot shorter\n' "${HD[813]}" >> "$R/hz1/skip.tsv"
( state_save ) > "$fx/ss" 2>&1 || fail "19g: state_save failed: $(cat "$fx/ss")"
saved_state > "$fx/st19g"
jq -se '(map(select(.k == "r") | .pr) | sort) == [814, 818, 819] and (map(select(.k == "s")) | length) == 0 and (map(select(.k == "w" and .code == "main")) | length) == 6' "$fx/st19g" > /dev/null ||
  fail "19g: saved: $(cat "$fx/st19g")"
# (an older version's file: those rows are in it; a rejection without its imports, #819, is one it cannot be checked by)
{ jq -c 'if .pr == 819 then del(.imports) else . end' "$fx/st19g"; jq -c 'select(.pr == 811) + {k: "r"}' "$R/hz1/results.jsonl"
  for n in 800 801; do jq -nc --argjson n "$n" --arg h "$(G -C "$O" rev-parse "refs/pull/$n/head")" --argjson t "$(date -u +%s)" '{k: "s", t: $t, pr: $n, head: $h, why: (if $n == 800 then "path on main" else "not shorter" end)}'; done; } > "$fx/older"
next_merger 19h on; merger_hz1_state load "$fx/older" || fail "19g: not loaded"
[[ $(jq -s 'map(.pr) | sort == [814, 818]' "$R/hz1/results.jsonl") == true && ! -e $R/hz1/skip.tsv && $(grep -c $'\tmain\t' "$R/hz1/walk.tsv") == 6 ]] ||
  fail "19g: main as before: $(cat "$R/hz1/results.jsonl" "$R/hz1/walk.tsv"; cat "$R/hz1/skip.tsv" 2>/dev/null)"
G -C "$W" checkout -q --detach "$(G -C "$O" rev-parse refs/heads/main)"
printf 'changed\n' >> "$W/statements/a.lean"; rm "$W/proofs/mo-800.lean"
G -C "$W" commit -qam "a statement corrected, a proof withdrawn"; G -C "$W" push -q "$O" HEAD:refs/heads/main
pr 850 1 "proofs/mo-800.lean=theorem newer : True := trivial" > /dev/null; meta 850 0 - mo-800   # (a newer request for the withdrawn one)
n1=$(posts); r1=$(reads); next_merger 19i on; merger_hz1_state load "$fx/older" || fail "19g: not loaded after the change"
[[ $(jq -s 'map(.pr) == [814]' "$R/hz1/results.jsonl") == true && $(grep -c $'\tmain\t' "$R/hz1/walk.tsv") == 5 ]] && ! grep -q '^[0-9]*'$'\t800\t' "$R/hz1/walk.tsv" ||
  fail "19g: main changed: $(cat "$R/hz1/results.jsonl" "$R/hz1/walk.tsv")"
grep -q '; 3 dropped, main changed or not read$' "$R/hz1/log.txt" || fail "19g: the log: $(cat "$R/hz1/log.txt")"
merger_hz1_py pass > /dev/null 2> "$fx/err"
[[ $(ids "$n1") == '["s800","s811","s818","s819"]' && $(awk -F'\t' '$2 == 850 { print $4 }' "$R/hz1/held.tsv") == duplicate && $(reads) == $((r1 + 1)) ]] ||
  fail "19g: the next merger: $(ids "$n1") reads $(reads) after $r1: $(cat "$fx/err" "$R/hz1/held.tsv")"
# base/ not readable: nothing of main is taken for granted
next_merger 19j on; mv "$R/base/.git" "$R/base/.git.off"; merger_hz1_state load "$fx/older" || fail "19g: base/ not read: not loaded"; mv "$R/base/.git.off" "$R/base/.git"
[[ $(jq -s 'map(.pr) == [814]' "$R/hz1/results.jsonl") == true ]] && ! grep -q $'\tmain\t' "$R/hz1/walk.tsv" || fail "19g: base/ not read: $(cat "$R/hz1/results.jsonl" "$R/hz1/walk.tsv")"
ok "19 the state: rejections, skips and titles kept for the next merger, never an accept; bounded; off: as before; main changed: looked at again"

# --- 20: a second checking server, compared only (tools/merger_second.py) --------------------------------------------------
SECOND_SECRET=c0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedf; LF2="$fx/lf2"; mkdir -p "$LF2"
MOCK_LF="$LF2" MOCK_LF_KEYS="{\"merger-second\": \"$SECOND_SECRET\"}" MOCK_PORT_FILE="$fx/lf2.port" python3 -I "$here/tests/mock_leanfast.py" 0 & MOCKLF2=$!
MOCK_LF="$LF2" python3 -I -c 'import os,sys,time
while not os.path.exists(sys.argv[1]) or not open(sys.argv[1]).read().strip(): time.sleep(0.05)
os.execv(sys.executable, [sys.executable, "-I", sys.argv[2], open(sys.argv[1]).read().strip(), sys.argv[3]])' "$fx/lf2.port" "$fx/capproxy.py" "$fx/px2.port" & CAPPX2=$!
trap 'kill $MOCKLF $CAPPX $MOCKLF2 $CAPPX2 2>/dev/null; rm -rf "$fx"' EXIT
for _ in $(seq 1 100); do [[ -s $fx/px2.port ]] && break; sleep 0.05; done
L2="http://127.0.0.1:$(cat "$fx/px2.port")"
printf '%s' '{"free_slots": 2, "queued_all": 0}' > "$LF2/capover"
second() {  # $1 MERGER_CHECK, $2 MERGER_SECOND_CHECK, [$3 the address, $4 the key]: the setup with the second server's settings
  export MERGER_SECOND_CHECK=$2 MERGER_SECOND_URL=${3-$L2} MERGER_SECOND_KEY_ID=merger-second MERGER_SECOND_KEY=${4-$SECOND_SECRET}
  load "$1" "$MERGER_SECRET"
}
posts2() { if [[ -e $LF2/posts.log ]]; then jq -s 'length' "$LF2/posts.log"; else echo 0; fi; }
fresh 20; cp "$here/tools/merger_second.py" "$R/base/tools/"
for v in "hz1|" "hz1|off" "hz1|on" "off|shadow" "large|shadow" "hz1|shadow|http://second.example" "hz1|shadow|http://127.0.0.1:$LPORT" "hz1|shadow|$L2|nothex" "hz1|shadow|$L2|"; do
  IFS='|' read -r a b c d <<< "$v"; : > "$R/merger_out.txt"
  case $(tr -dc '|' <<< "$v" | wc -c) in 1) second "$a" "$b" ;; 2) second "$a" "$b" "$c" ;; *) second "$a" "$b" "$c" "$d" ;; esac
  [[ $MERGER_SECOND_ON == 0 && -z ${MERGER_SECOND_KEY+x}${MERGER_SECOND_URL+x}${MERGER_SECOND_KEY_ID+x} && ! -e $R/second ]] || fail "20: '$v' is on, or left something"
  w=1; [[ -n $b && $b != off ]] || w=0
  [[ $(grep -c 'merger second: not compared' "$R/merger_out.txt") == "$w" ]] || fail "20: '$v': $(cat "$R/merger_out.txt")"
  ! grep -qE "second\.example|$SECOND_SECRET|$L2" "$R/merger_out.txt" "$fx/setup.out" || fail "20: '$v': the address or the key in the log"
done
[[ ! -e $LF2/calls.log ]] || fail "20: a request with the second server off"
H81=$(pr 81 1 proofs/p81.lean='theorem p81 : True := trivial'); H82=$(pr 82 1 proofs/p82.lean='theorem p82 : True := by rejectme')
H83=$(pr 83 1 proofs/p83.lean='theorem p83 : True := trivial --'); H84=$(pr 84 1 proofs/p84.lean='theorem p84 : True := by rejectme')
H85=$(pr 85 1 proofs/p85.lean='theorem p85 : True := by flaky')
second hz1 shadow
[[ $MERGER_SECOND_ON == 1 && -z ${MERGER_SECOND_KEY+x}${MERGER_SECOND_URL+x} && $(stat -c %a "$R/second/server" "$R/second/key" | sort -u) == 600 ]] || fail "20: not on, or the key is not moved to its file: $(cat "$R/merger_out.txt")"
# (a merger restarted in place: no secrets in its environment, the settings are still there; none on a command line)
load hz1 "$MERGER_SECRET"
[[ $MERGER_SECOND_ON == 1 && $(cat "$R/second/server" "$R/second/key") == "$L2"$'\n'merger-second$'\n'"$SECOND_SECRET" ]] || fail "20: off after a restart in place: $(cat "$R/merger_out.txt")"
! merger_second_env | tr '\0' '\n' | grep -qE "$SECOND_SECRET|$L2|merger-second" || fail "20: the address, the key or its id on the command line"
! env | grep -qE "$SECOND_SECRET|$L2" || fail "20: the address or the key left in the environment"
merger_second_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 3 && ! -s $fx/rows && $(posts2) == 0 ]] || fail "20: sent before the usual server had a file: rc $rc $(cat "$fx/err")"
merger_hz1_py pass > "$fx/rows1" 2> "$fx/err1"; n1=$(posts)
mv "$O" "$O.away"   # (no origin from here on: nothing is asked of GitHub)
printf '%s' '{"free_slots": 0, "queued_all": 3}' > "$LF2/capover"
merger_second_py pass > /dev/null 2> "$fx/err"; rc=$?; [[ $rc == 4 && $(posts2) == 0 ]] || fail "20: a busy server was sent files: rc $rc $(cat "$fx/err")"
printf '%s' '{"free_slots": 2, "queued_all": 0}' > "$LF2/capover"
merger_second_py pass > "$fx/rows" 2> "$fx/err"; rc=$?
[[ $rc == 0 && ! -s $fx/rows && $(posts2) == 1 && $(posts) == "$n1" ]] || fail "20: rc $rc, rows $(cat "$fx/rows"), posts $(posts2): $(cat "$fx/err" "$fx/err1")"
jq -e --arg m "$MAIN" '.oma_commit == $m and [.files[].id] == ["s81","s82","s83","s84","s85"] and all(.files[]; .order > 1000000000000)' "$LF2/posts.log" > /dev/null ||
  fail "20: the POST: $(jq -c '[.oma_commit, (.files[] | [.id, .order])]' "$LF2/posts.log")"
jq -se 'all(.[]; .key == "merger-second" and .auth)' "$LF2/calls.log" > /dev/null || fail "20: a call with another key"
jq -se 'map({(.pr|tostring): .second}) | add == {"81":"accepted","82":"rejected","83":"accepted","84":"rejected"}' "$R/second/results.jsonl" > /dev/null || fail "20: results $(cat "$R/second/results.jsonl")"
! grep -qE "theorem|$SECOND_SECRET|$L2" "$fx/err" "$R/second/results.jsonl" || fail "20: a text, the key or the address in a log"
# (the merger's verdicts: check-proof's before the usual server's; a refused file on main by now counts apart)
note 83 "$H83" rejected proofs/p83.lean; note 84 "$H84" accepted proofs/p84.lean
merger_second_py report > "$fx/rep"
[[ $(sort "$fx/rep" | cut -d' ' -f1-3 | paste -sd,) == "MERGER_SECOND second_accepted_merger_rejected pr=83,MERGER_SECOND second_rejected_merger_accepted pr=84" ]] || fail "20: report $(cat "$fx/rep")"
[[ $(jq -r '[(.pr|tostring), .kind, .by] | join(" ")' "$R/merger_second_parity.jsonl" | paste -sd,) == "81 same_accepted server,82 same_rejected server,83 second_accepted_merger_rejected check-proof,84 second_rejected_merger_accepted check-proof" ]] ||
  fail "20: pairs $(cat "$R/merger_second_parity.jsonl")"
merger_second_py report > "$fx/rep"; [[ ! -s $fx/rep ]] || fail "20: reported twice"
mkdir -p "$R/base/proofs"; printf 'x\n' > "$R/base/proofs/p84.lean"; G -C "$R/base" add proofs; G -C "$R/base" commit -qm landed
GITHUB_STEP_SUMMARY="$fx/summary20.md" merger_hz1_summary > "$fx/sum.out"
grep -q '^| second_rejected_on_main_now | 1 |' "$fx/summary20.md" && grep -q 'MERGER_SECOND summary heads=4 second_accepted_merger_rejected=1 second_rejected_merger_accepted=0' "$fx/sum.out" ||
  fail "20: summary: $(cat "$fx/summary20.md" "$fx/sum.out")"
# (no verdict: sent again, MERGER_HZ1_TRIES times at most)
for _ in 1 2 3; do merger_second_py pass > /dev/null 2>&1; rc=$?; done
[[ $rc == 3 && $(posts2) == 3 ]] || fail "20: a file without a verdict: rc $rc, $(posts2) POSTs (want 3)"
mv "$O.away" "$O"
ok "20 a second server: the merger's files compared on idle slots, no row, nothing asked of GitHub, off by default"
fresh 20b; cp "$here/tools/merger_second.py" "$R/base/tools/"; H86=$(pr 86 1 proofs/p86.lean='theorem p86 : True := trivial')
second hz1 shadow; merger_hz1_py pass > /dev/null 2>&1
spool() { cat > /dev/null; }
MERGER_SECOND_IDLE=1; merger_hz1_start; [[ -n $SECONDPID ]] || fail "20b: no poller"
for _ in $(seq 1 100); do [[ -s $R/merger_second_parity.jsonl ]] && break; sleep 0.2; done
p=$SECONDPID; merger_hz1_stop
[[ $(jq -r .kind "$R/merger_second_parity.jsonl") == same_accepted && -z $SECONDPID ]] && ! kill -0 "$p" 2>/dev/null || fail "20b: the poller: $(cat "$R/second/log.txt" "$R/merger_second_parity.jsonl")"
unset MERGER_SECOND_CHECK MERGER_SECOND_IDLE
ok "20b the second server's poller starts and ends with the usual one"

if (( FAILS )); then echo "$FAILS failure(s)" >&2; exit 1; fi
echo "all merger hz1 cases passed"
