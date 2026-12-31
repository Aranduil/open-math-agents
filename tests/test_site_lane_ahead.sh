#!/usr/bin/env bash
# SITE_LANE_AHEAD=1: a site lane takes and sends its next claim while the one before is still checked. The lane's own
# scripts, whole (tools/site_lane.sh, site_batch.sh, site_batch_remote.sh, site_split.sh, site_lane_release.sh), against
# a local origin, a mock checking server (tests/mock_leanfast.py) and a queue of the test's own with real leases: a claim
# gets the oldest files nobody holds, a lease ends LEASE seconds after its last renewal, and every step is written to
# $fx/q.log. What must hold: the oldest files first and landed in that order; a claim that waits keeps its lease, and a cut
# job's claims go back at once; no file in two claims at once, none landed twice; no two claims checked here at once.
# Run: bash tests/test_site_lane_ahead.sh   (about four minutes: a lease is outlived)
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); fx=$(mktemp -d) || exit 1; PIDS=()
trap 'kill "${PIDS[@]}" 2>/dev/null; pkill -KILL -f -- "${fx:?}/repo/" 2>/dev/null; rm -rf "${fx:?}"' EXIT
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export MOCK_LF="$fx/lf" MOCK_LF_SECRET=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff Q="$fx/q"
mkdir -p "$MOCK_LF" "$Q" "$fx/bin" "$fx/repo/tools"
cat > "$fx/queue.py" <<'PY'
import json, os, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import threading
Q = os.environ["Q"]; L = threading.Lock(); LEASE = float(os.environ["LEASE"])
def log(o):
    with open(Q + ".log", "a") as f: f.write(json.dumps(dict(o, t=time.time())) + "\n")
def held(st, c): return sorted(int(s) for s, x in st.items() if x["state"] == "claimed" and x["claim"] == c and x["until"] > time.time())
class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def send(self, o, code=200):
        b = json.dumps(o).encode(); self.send_response(code); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
    def do_GET(self):
        if "pending" in self.path: return self.send({"asOf": "2099-01-01T00:00:00Z", "earliest": {}})
        self.send({"live": True, "counts": {"queued": 12000}})
    def do_POST(self):
        b = json.loads(self.rfile.read(int(self.headers["Content-Length"]))); a, c = b.get("action"), b.get("claim")
        with L:
            files = {str(x["seq"]): x for x in json.load(open(Q + "/files.json"))}
            try: st = json.load(open(Q + "/state.json"))
            except FileNotFoundError: st = {s: {"state": "queued", "claim": "", "until": 0, "claims": []} for s in files}
            out = {"ok": True}
            if a == "claim":
                took = []
                for s in sorted(st, key=int):
                    x = st[s]
                    if len(took) >= int(b["n"]) or x["state"] == "landed" or (x["state"] == "claimed" and x["until"] > time.time()): continue
                    if x["state"] == "claimed": log({"a": "lapsed", "seq": int(s), "claim": x["claim"]})
                    st[s] = {"state": "claimed", "claim": c, "until": time.time() + LEASE, "claims": x["claims"] + [c]}; took.append(int(s))
                log({"a": "claim", "claim": c, "seqs": took})
                out = {"live": True, "claim": c, "leaseSeconds": 3600, "files": [dict(files[str(s)], claims=st[str(s)]["claims"]) for s in took]}
            elif a == "renew":
                h = held(st, c)
                for s in h: st[str(s)]["until"] = time.time() + LEASE
                log({"a": "renew", "claim": c, "held": h}); out = {"ok": True, "held": h}
                if b.get("detail"): out["detail"] = [{"seq": s, "path": files[str(s)]["path"], "gitBlob": files[str(s)]["gitBlob"], "needsLocal": False, "claims": st[str(s)]["claims"]} for s in h]
            elif a == "report":
                h = held(st, c); res = []
                for r in b["results"]:
                    ok = r["seq"] in h; res.append({"seq": r["seq"], "ok": ok})
                    if ok: st[str(r["seq"])].update(state="landed" if r["outcome"] == "landed" else "queued", claim="", until=0)
                    log({"a": "report", "claim": c, "seq": r["seq"], "outcome": r["outcome"], "ok": ok, "reason": r.get("reason")})
                out = {"ok": True, "results": res}
            with open(Q + "/state.tmp", "w") as f: json.dump(st, f)
            os.replace(Q + "/state.tmp", Q + "/state.json")
        self.send(out)
s = ThreadingHTTPServer(("127.0.0.1", 0), H); open(Q + ".port", "w").write(str(s.server_port)); s.serve_forever()
PY
LEASE=75 python3 -I "$fx/queue.py" & PIDS+=("$!")
MOCK_PORT_FILE="$fx/lf.port" python3 -I "$here/tests/mock_leanfast.py" 0 & PIDS+=("$!")
for _ in $(seq 1 100); do [[ -s $fx/q.port && -s $fx/lf.port ]] && break; sleep 0.1; done
[[ -s $fx/q.port && -s $fx/lf.port ]] || { echo "FAIL: the mock servers did not start" >&2; exit 1; }
export OMA_SITE="http://127.0.0.1:$(cat "$fx/q.port")" LEANFAST_URL="http://127.0.0.1:$(cat "$fx/lf.port")" NO_PROXY=127.0.0.1 no_proxy=127.0.0.1
export REPO=o/r SITE_OIDC=test-oidc LEANFAST_KEY_ID=test-key LEANFAST_SECRET=$MOCK_LF_SECRET BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 SITE_LIST_RETRY_SECONDS=0
export SITE_REMOTE_WAVES=1 SITE_REMOTE_ACCEPT=land SITE_REMOTE_FAULT=defer SITE_CLAIM_REMOTE_MIN=0 SITE_REMOTE_SEND_MARGIN=0 SITE_RENEW_SECONDS=60
export SITE_BATCH_MAX=3 SITE_LANE_OVERLAP=1 SITE_LANE_OVERLAP_POLL=1 SITE_LAND_AFTER_POLL=1 SITE_LANE_IDLE_SECONDS=1 SITE_LANE_ERROR_SECONDS=1 SITE_LANE_AHEAD_AGAIN=1
export SITE_LANE_AHEAD_MAX=3   # (three claims at once: the harder case; two, the default, below and in tests/test_site_lane.sh)
export SITE_LANE_PURGE_MINUTES=0 BATCH_PUSH_GAP=0 SITE_SPLIT_MAIN_URL="file://$fx/origin.git" WS="$fx/ws" BC="$fx/bc" LANES=2
cat > "$fx/bin/gh" <<'GH'
#!/usr/bin/env bash
if [[ " $* " == *" search/issues "* ]]; then jq -r "${!#}" <<< '{"total_count": 0, "incomplete_results": false, "items": []}'; exit; fi
exit 1
GH
# (tools/batch_lib.sh _sob_clock_ok asks github.com for the time: no answer at once, so each run lists for itself; no network)
printf '#!/usr/bin/env bash\n[[ " $* " != *" https://github.com "* ]] || exit 7\nexec %s "$@"\n' "$(command -v curl)" > "$fx/bin/curl"
# the check with Lean here: when it began and ended ($fx/checks: "<file> <begin> <end>"), as long as $fx/long says for a
# file whose text is "longcheck"
cat > "$fx/check.sh" <<CH
#!/usr/bin/env bash
c=\$4; f=\$(git -C "\$WS" diff --name-only "\$c^" "\$c"); b=\$(date +%s); echo "\$f" >> "$fx/began"
git -C "\$WS" show "\$c:\$f" | grep -q longcheck && sleep "\$(cat "$fx/long")"
sleep 1; echo "\$f \$b \$(date +%s)" >> "$fx/checks"; echo '{"verdict":"accepted","reason":"official"}'
CH
chmod +x "$fx/bin/gh" "$fx/bin/curl" "$fx/check.sh"; export CHECK="$fx/check.sh" PATH="$fx/bin:$PATH"
cp "$here"/tools/{site_lane.sh,site_batch.sh,site_batch_remote.sh,site_split.sh,site_lane_release.sh,batch_lib.sh,leanfast.py} "$fx/repo/tools/"
# setup "<receipt> <name> <runner failures> <content>" lines: a new origin and queue (9 runner failures: checked here)
setup() {
  local seq n rf c b s out="" k=0
  curl -sf -o /dev/null -X POST "$LEANFAST_URL/mock/reset"
  rm -rf "${fx:?}/origin.git" "${fx:?}/seed" "${fx:?}/ws" "${fx:?}/bc" "${fx:?}"/bc.* "${fx:?}/lf" "${fx:?}/q" "${fx:?}/q.log"
  mkdir -p "$MOCK_LF" "$Q"; : > "$fx/checks"; : > "$fx/began"
  git init -q --bare -b main "$fx/origin.git"; git --git-dir="$fx/origin.git" config uploadpack.allowFilter true; git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/statements" "$fx/seed/data"; echo '{}' > "$fx/seed/data/catalog.json"; echo s > "$fx/seed/statements/s0.lean"
  git -C "$fx/seed" add -A; GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main; git -C "$fx/seed" push -q "file://$fx/origin.git" main
  git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2> /dev/null; git -C "$fx/ws" checkout -q main
  while read -r seq n rf c; do
    [[ -n $seq ]] || continue; k=$(( k + 1 )); b=$(printf '%s' "$c" | git hash-object --stdin); s=$(printf '%s' "$c" | sha256sum | cut -d' ' -f1)
    out+=$(jq -nc --argjson q "$seq" --arg p "statements/$n.lean" --arg c "$c" --arg b "$b" --arg s "$s" --argjson rf "$rf" --arg at "$(date -u -d "@$(( $(date +%s) - 3600 + k ))" +%Y-%m-%dT%H:%M:%S.000Z)" \
      '{seq: $q, path: $p, gitBlob: $b, sha256: $s, content: $c, handle: "alice", receivedAt: $at, submission: "s\($q)", group: [$q], agent: "a", model: "m", slow: 0, attempts: 1, runnerFaults: $rf}')$'\n'
  done
  jq -sc . <<< "$out" > "$Q/files.json"
}
claims() { jq -r 'select(.a == "claim" and (.seqs | length) > 0) | .seqs | map(tostring) | join(",")' "$Q.log" 2> /dev/null | tr '\n' ' '; }
landed() { git --git-dir="$fx/origin.git" log --reverse --format=%B main | awk '$1 == "Receipt:" { print $2 }' | tr '\n' ' '; }
state() { jq -r --arg s "$1" '[.[] | select(.state == $s)] | length' "$Q/state.json"; }
says() { grep -vE '^$' "$fx/err" | tail -12; }
until_() { local e=$(( SECONDS + $1 )); shift; until "$@"; do (( SECONDS < e )) || return 1; sleep 0.2; done; }
taken() { [[ $(claims | wc -w) -ge $1 ]]; }
began() { grep -q "$1" "$fx/began"; }
nine() { printf '%s\n' "11 n1 0 a1" "12 n2 9 longcheck" "13 n3 0 a3" "14 n4 9 b1" "15 n5 0 b2" "16 n6 0 b3" "17 n7 9 c1" "18 n8 0 c2" "19 n9 0 c3"; }

# 1. Nine files, three a claim, one of each claim checked here; the first claim's check takes 95 s, longer than the 75 s
# lease the others hold meanwhile
nine | setup; echo 95 > "$fx/long"; RC=0
SITE_LANE_AHEAD=1 SITE_LANE_SECONDS=112 bash "$fx/repo/tools/site_lane.sh" > "$fx/out" 2> "$fx/err" || RC=$?
(( RC == 0 )) || fail "the lane's exit $RC: $(says)"
[[ $(claims) == "11,12,13 14,15,16 17,18,19 " ]] || fail "order: not the oldest first, or a file claimed twice: $(claims)"
read -r _ b1 e1 < <(grep n2 "$fx/checks"); read -r _ b2 e2 < <(grep n4 "$fx/checks"); read -r _ b3 e3 < <(grep n7 "$fx/checks")
jq -se --argjson e "${e1:-0}" '[.[] | select(.a == "claim" and (.seqs | length) > 0) | .t] | length == 3 and all(. < $e - 60)' "$Q.log" > /dev/null || fail "ahead: the later claims were not taken while the first was checked"
[[ -n ${e1:-} && -n ${b2:-} && -n ${b3:-} ]] && (( b2 >= e1 && b3 >= e2 )) || fail "two claims checked here at once: $(tr '\n' ';' < "$fx/checks")"
[[ $(landed) =~ ^1[123]\ 1[123]\ 1[123]\ 1[456]\ 1[456]\ 1[456]\ 1[789]\ 1[789]\ 1[789]\ $ && $(landed | tr ' ' '\n' | sort -u | grep -c .) == 9 ]] || fail "landing: not in claim order, each once: $(landed)"
! grep -q '"a": "lapsed"' "$Q.log" || fail "leases: one ran out under a waiting claim: $(grep lapsed "$Q.log")"
for n in 2 3; do c=$(jq -r 'select(.a == "claim" and (.seqs | length) > 0) | .claim' "$Q.log" | sed -n "${n}p"); (( $(jq -c --arg c "$c" 'select(.a == "renew" and .claim == $c)' "$Q.log" | wc -l) >= 1 )) || fail "leases: claim $n never renewed"; done
! jq -e 'select(.a == "report" and .ok == false)' "$Q.log" > /dev/null || fail "a claim reported a file it did not hold: $(grep '"ok": false' "$Q.log")"
[[ -d $fx/bc.ov/held && -z $(ls "$fx/bc.ov/held") ]] || fail "records left after a lane that ended by itself: $(ls "$fx/bc.ov/held")"
n=$(wc -l < "$Q.log"); bash "$fx/repo/tools/site_lane_release.sh" 2> "$fx/rel"; [[ $(wc -l < "$Q.log") == "$n" ]] && grep -q "no claim left behind" "$fx/rel" || fail "the give-back did something after a lane that ended by itself: $(cat "$fx/rel")"

# 2. The job cut (the lane killed) while three claims are held, the first still checking here: the give-back stops what
# still runs, and every file is back in the queue at once. The next run lands each file once
nine | setup; echo 600 > "$fx/long"
SITE_LANE_AHEAD=1 SITE_LANE_SECONDS=300 bash "$fx/repo/tools/site_lane.sh" > "$fx/out" 2> "$fx/err" & lp=$!
until_ 60 taken 3 && until_ 60 began n2 || fail "cut: three claims were never held: $(claims) / $(says)"
kill -KILL "$lp"; wait "$lp" 2> /dev/null
h=$(state claimed); (( h >= 7 )) || fail "cut: only $h files held before the give-back"
t0=$SECONDS; SITE_LANE_RELEASE_WAIT=5 bash "$fx/repo/tools/site_lane_release.sh" 2> "$fx/rel"
(( $(state claimed) == 0 && SECONDS - t0 < 60 )) || fail "cut: $(state claimed) still held after $(( SECONDS - t0 )) s: $(tail -5 "$fx/rel")"
! pgrep -f -- "$fx/repo/tools/site_batch.sh" > /dev/null || fail "cut: a claim still runs after the give-back: $(pgrep -af -- "$fx/repo/tools/site_batch.sh")"
echo 0 > "$fx/long"
SITE_LANE_AHEAD=1 SITE_LANE_SECONDS=45 bash "$fx/repo/tools/site_lane.sh" > "$fx/out" 2> "$fx/err"
[[ $(landed | tr ' ' '\n' | sort | grep . | tr '\n' ' ') == "11 12 13 14 15 16 17 18 19 " ]] || fail "cut: the next run did not land each file once: $(landed) / $(says)"

# 2b. Cut after a file landed whose report was lost: it is reported landed, never given back
nine | setup; echo 0 > "$fx/long"
SITE_LANE_AHEAD=1 SITE_LANE_SECONDS=1 bash "$fx/repo/tools/site_lane.sh" > "$fx/out" 2> "$fx/err"
c=$(jq -r 'select(.a == "claim") | .claim' "$Q.log" | head -1); [[ $(landed) == *"11 "* ]] || fail "2b: 11 did not land: $(says)"
jq --arg c "$c" --argjson u "$(( $(date +%s) + 60 ))" '.["11"].state = "claimed" | .["11"].claim = $c | .["11"].until = $u' "$Q/state.json" > "$fx/s" && mv "$fx/s" "$Q/state.json"
mkdir -p "$fx/bc.ov/held"; printf 'claim=%s\nreceipts=11\n' "$c" > "$fx/bc.ov/held/1"; bash "$fx/repo/tools/site_lane_release.sh" 2> "$fx/rel"
[[ $(jq -r '.["11"].state' "$Q/state.json") == landed ]] || fail "2b: a landed file was given back: $(tail -4 "$fx/rel")"

# 3. No room on the checking server for a claim ahead: none is taken, not even one to be checked here
nine | setup; echo 8 > "$fx/long"; echo "echo 0 > '$MOCK_LF/room'" > "$MOCK_LF/onpost"
SITE_LANE_AHEAD=1 SITE_LANE_SECONDS=14 bash "$fx/repo/tools/site_lane.sh" > "$fx/out" 2> "$fx/err"
grep -q "no claim ahead: the checking server has no room" "$fx/err" || fail "no room: not said: $(says)"
read -r _ _ e1 < <(grep n2 "$fx/checks")
jq -se --argjson e "${e1:-0}" '[.[] | select(.a == "claim") | .t] | length >= 1 and (.[1:] | all(. >= $e))' "$Q.log" > /dev/null || fail "no room: a claim was taken all the same: $(claims)"

# 4. A receipt on the record of another running claim of the lane goes back unchecked (held_twice)
nine | setup; mkdir -p "$fx/ov/live" "$fx/ov/held"; : > "$fx/ov/live/1"; printf 'claim=c1\nreceipts=11 12\n' > "$fx/ov/held/1"; printf 'claim=c0\nreceipts=13\n' > "$fx/ov/held/0"
SITE_CLAIM_HELD_FILE="$fx/ov/held/2" bash "$fx/repo/tools/site_batch.sh" > "$fx/out" 2> "$fx/err"
[[ $(landed) == "13 " ]] || fail "held twice: landed $(landed): $(says)"   # (claim 0 runs no more: its files may be taken)
[[ $(jq -r 'select(.a == "report" and (.seq == 11 or .seq == 12)) | .outcome' "$Q.log" | tr '\n' ' ') == "defer defer " ]] || fail "held twice: not given back"

# 5. Off (SITE_LANE_AHEAD unset): the second claim only once the first one's checks are over, no record kept
nine | setup; echo 5 > "$fx/long"
SITE_LANE_SECONDS=14 bash "$fx/repo/tools/site_lane.sh" > "$fx/out" 2> "$fx/err"
read -r _ _ e1 < <(grep n2 "$fx/checks")
jq -se --argjson e "${e1:-0}" '[.[] | select(.a == "claim") | .t] | length >= 2 and (.[1:] | all(. >= $e))' "$Q.log" > /dev/null || fail "off: a claim was taken ahead: $(claims)"
[[ -z $(ls "$fx/bc.ov/held") && ! -e $fx/bc.ov/lane.pid ]] && ! grep -q "next claim may start: this one is sent" "$fx/err" || fail "off: records or marks of the switch"
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "site lane ahead: all checks passed"
