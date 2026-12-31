#!/usr/bin/env bash
# .github/lanes-api-land (tools/site_batch.sh api_land_*, .github/lane_api_land.py): after a push of main that timed out or met
# a server error, the lane's same commit lands through GitHub's REST Git calls. Against a local origin, a stub checker, a
# mock site (tests/mock_site.py) and a stub gh that answers the Git calls on that origin. No network. Each case has a new
# directory and a mock site of its own; nothing is deleted, the directories stay under TMPDIR.
# Run: bash tests/test_lanes_api_land.sh
set -uo pipefail
export BATCH_LIST_SHARE=0
unset CHECK_MEM_ALONE CHECK_MEM
here=$(cd "$(dirname "$0")/.." && pwd)
top=$(mktemp -d) || exit 1; MOCK=""; case_n=0; PORT0=$((20000 + RANDOM % 20000))
trap '[[ -z $MOCK ]] || kill "$MOCK" 2>/dev/null' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r SITE_OIDC=test-oidc BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 SITE_LIST_RETRY_SECONDS=0
real_git=$(command -v git); export real_git OMA_REST_MERGE_PAUSE=0.05 OMA_THIN_PAUSE=0 SHARD=site-5 GH_TOKEN=lane-token
mkdir -p "$top/bin"
# gh: the listing of pull requests, and GitHub's Git calls on the origin. $fx/fault: what goes wrong, one word a line, each
# used once. $fx/calls: the calls that change something, and their token.
cat > "$top/bin/gh" <<'P'
#!/usr/bin/env python3
import datetime, json, os, subprocess, sys
fx, a = os.environ["fx"], sys.argv[1:]
line = " ".join(a)
def jq(name): sys.exit(subprocess.run(["jq", "-r", a[-1], f"{fx}/{name}.json"]).returncode)
if "search/issues" in line: jq("search")
if "/pulls?" in line: jq("pulls")
def git(*x, data=None, ok=True, env=None):
    r = subprocess.run([os.environ["real_git"], "--git-dir", fx + "/origin.git", *x], input=data, capture_output=True, env={**os.environ, **(env or {})})
    if ok and r.returncode: raise ValueError(r.stderr)
    return r.stdout.decode().strip() if ok else r.returncode
def fault(word):
    try: rows = open(fx + "/fault").read().split()
    except OSError: return False
    if word not in rows: return False
    rows.remove(word); open(fx + "/fault", "w").write("\n".join(rows)); return True
def say(status, body, *head):
    print(f"HTTP/2.0 {status} x"); print("X-RateLimit-Remaining: 900"); [print(h) for h in head]; print(); print(json.dumps(body)); sys.exit(status >= 300)
def move():
    env = {"GIT_INDEX_FILE": fx + "/move.index"}
    git("read-tree", "main", env=env)
    git("update-index", "--add", "--cacheinfo", "100644," + git("hash-object", "-w", "--stdin", data=os.urandom(8)) + f",statements/other{os.getpid()}.lean", env=env)
    git("update-ref", "refs/heads/main", git("commit-tree", git("write-tree", env=env), "-p", "main", "-m", "another writer"))
def stamp(p): return f"{p['name']} <{p['email']}> {int(datetime.datetime.fromisoformat(p['date'].replace('Z', '+00:00')).timestamp())} +0000"
if a[:4] != ["api", "-i", "--hostname", "github.com"] or a[4] != "-X": print("unexpected gh " + line, file=sys.stderr); sys.exit(1)
method, path = a[5], a[6].removeprefix("repos/o/r/")
body = json.load(sys.stdin) if "--input" in a else None
if method == "GET":
    assert path == "git/ref/heads/main"
    say(200, {"ref": "refs/heads/main", "object": {"type": "commit", "sha": git("rev-parse", "main")}})
open(fx + "/calls", "a").write(f"{method} {path} {os.environ.get('GH_TOKEN')}\n")
if path == "git/trees":
    if fault("limit"): say(403, {"message": "You have exceeded a secondary rate limit."}, "Retry-After: 60")
    if fault("treelost"): say(502, {})
    if fault("refused"): say(422, {"message": "x"})
    env = {"GIT_INDEX_FILE": f"{fx}/tree.index"}
    git("read-tree", body["base_tree"], env=env)
    for e in body["tree"]:
        assert set(e) == {"path", "mode", "type", "content"}
        git("update-index", "--add", "--cacheinfo", f"{e['mode']},{git('hash-object', '-w', '--stdin', data=e['content'].encode())},{e['path']}", env=env)
    say(201, {"sha": git("write-tree", env=env)})
if path == "git/commits":
    text = "".join([f"tree {body['tree']}\n", *(f"parent {p}\n" for p in body["parents"]), f"author {stamp(body['author'])}\ncommitter {stamp(body['committer'])}\n\n",
                    body["message"], "\n" if fault("otherid") else ""])
    say(201, {"sha": git("hash-object", "-t", "commit", "-w", "--stdin", data=text.encode())})
assert (method, path, body["force"]) == ("PATCH", "git/refs/heads/main", False)
if fault("reflost"): say(502, {})
if fault("denied"): say(403, {"message": "Resource not accessible by integration"})
if fault("race"): move()
if git("merge-base", "--is-ancestor", "main", body["sha"], ok=False): say(422, {"message": "Update is not a fast forward"})
git("update-ref", "refs/heads/main", body["sha"], "main")
if fault("dark"): move(); say(502, {})   # (landed, another writer on top, no answer)
if fault("refhalf"): say(502, {})
say(200, {"object": {"sha": body["sha"]}})
P
# git: a push (of main, or the probe) goes as $fx/push says: real, 124 (a timeout), hung, late (it lands, no answer), declined
cat > "$top/bin/git" <<'P'
#!/usr/bin/env bash
if [[ " $* " == *" push -q origin "* ]]; then
  how=$(cat "$fx/push"); echo "$how ${*: -1}" >> "$fx/pushes"
  case $how in
    124) exit 124 ;;
    hung) echo "error: RPC failed; HTTP 500 curl 22 The requested URL returned error: 500" >&2; echo "fatal: the remote end hung up unexpectedly" >&2; exit 128 ;;
    late) "$real_git" "$@" > /dev/null 2>&1; exit 124 ;;
    declined) echo "remote: error: GH013: Repository rule violations found for refs/heads/main." >&2; echo " ! [remote rejected] main -> main (push declined due to repository rule violations)" >&2; exit 1 ;;
  esac
fi
exec "$real_git" "$@"
P
chmod +x "$top/bin/gh" "$top/bin/git"; export PATH="$top/bin:$PATH"; hash -r
# stub checker (as tests/test_batch_pr.sh): rejected if main has the file, if it says sorry, or a proof without statement
cat > "$top/check.sh" <<'EOF'
#!/usr/bin/env bash
echo 'check times: wall=0.50 cpu=0.40 maxrss_mb=12 lint=0.10 total=0.45' >&2
c=$4; f=$(git -C "$WS" diff --name-only "$c^" "$c")
if git -C "$WS" cat-file -e "HEAD:$f" 2>/dev/null; then echo '{"verdict":"rejected","reason":"already on main"}'; exit 0; fi
if git -C "$WS" show "$c:$f" | grep -q sorry; then echo '{"verdict":"rejected","reason":"uses sorry"}'; exit 0; fi
id=$(basename "$f" .lean); pre=""
case "$f" in proofs/*) pre=statements/$id.lean ;; esac
if [[ -n $pre ]] && ! git -C "$WS" cat-file -e "$c:$pre" 2>/dev/null; then echo '{"verdict":"rejected","reason":"no statement"}'; exit 0; fi
echo '{"verdict":"accepted","reason":""}'
EOF
chmod +x "$top/check.sh"; export CHECK="$top/check.sh"

ago() { date -u -d "@$(( $(date +%s) - $1 ))" +%Y-%m-%dT%H:%M:%S.000Z; }
eh() { printf 'receipt %s %s %s %s' "$@" | sha256sum | cut -d' ' -f1; }   # <seq> <handle> <path> <content>: a receipt's entry hash
claim() {   # "<seq>[/<submission>] <path> <handle> <content>" lines on stdin -> claim.json (received an hour ago; each
  local seq p h c out="" b s sub lines=()   # receipt its own submission "s<seq>" unless one is named; its group: every
  mapfile -t lines   # receipt of that submission named in any claim since setup; $PAST: the claims that held each
                     # receipt before, as the site lists them)
  for l in "${lines[@]}"; do read -r seq _ <<< "$l"; sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; echo "$sub ${seq%%/*}" >> "$fx/groups"; done
  for l in "${lines[@]}"; do
    read -r seq p h c <<< "$l"
    sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; seq=${seq%%/*}
    b=$(printf '%s' "$c" | git hash-object --stdin); s=$(printf '%s' "$c" | sha256sum | cut -d' ' -f1)
    out+=$(jq -nc --argjson q "$seq" --arg p "$p" --arg h "$h" --arg c "$c" --arg b "$b" --arg s "$s" --arg at "${AT:-$(ago 3600)}" \
      --arg sub "$sub" --argjson g "$(awk -v s="$sub" '$1 == s { print $2 }' "$fx/groups" | sort -nu | jq -sc '.')" --arg e "$(eh "$seq" "$h" "$p" "$c")" --arg past "${PAST:-}" \
      '{seq: $q, path: $p, gitBlob: $b, sha256: $s, content: $c, handle: $h, receivedAt: $at, submission: $sub, group: $g, agent: "test-agent", model: "test-model", entryHash: $e, claims: ($past | split(" ") | map(select(length > 0)))}')
    out+=$'\n'
  done
  jq -sc '.' <<< "$out" > "$MOCK_SITE/claim.json"
}
# (exit 6: no file of the claim reached a check, the loop claims again at once; a run as good as exit 0 here, kept in RC)
run() { RC=0; WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; return $(( RC == 6 ? 0 : RC )); }
bot() {   # git as the batch job's landing identity (author and committer)
  GIT_AUTHOR_NAME="github-actions[bot]" GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" \
  GIT_COMMITTER_NAME="github-actions[bot]" GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" git "$@"
}
reported() { jq -r --argjson s "$1" 'select(.seq == $s) | .outcome + " " + (.sha // .reason // "")' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }
sleep() { :; }; export -f sleep
g() { "$real_git" "$@"; }
o() { g --git-dir="$fx/origin.git" "$@"; }
publish() { g -C "$fx/seed" add -A; g -C "$fx/seed" commit -q --allow-empty -m switch; g -C "$fx/seed" push -q "file://$fx/origin.git" main; main1=$(o rev-parse main); }
far=$(( $(date +%s) + 7200 ))
start() {  # <the switch's line, - for no file> <how pushes go> [<faults>]: a new directory, a claim of four files of three authors
  local i; [[ -z $MOCK ]] || { kill "$MOCK"; wait "$MOCK" 2>/dev/null; }
  case_n=$(( case_n + 1 )); export fx="$top/$case_n" MOCK_SITE="$top/$case_n/site" OMA_SITE="http://127.0.0.1:$(( PORT0 + case_n ))" BATCH_PUSH_STAMP="$top/$case_n/stamp"
  mkdir -p "$MOCK_SITE" "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/data" "$fx/seed/.github" "$fx/repo/tools" "$fx/repo/.github"
  python3 -I "$here/tests/mock_site.py" "$(( PORT0 + case_n ))" 2>/dev/null & MOCK=$!
  for i in $(seq 1 50); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; command sleep 0.1; done
  echo true > "$MOCK_SITE/live"; echo "$2" > "$fx/push"; [[ -z ${3:-} ]] || printf '%s\n' $3 > "$fx/fault"
  echo '{"total_count": 0, "incomplete_results": false, "items": []}' > "$fx/search.json"
  g init -q --bare -b main "$fx/origin.git"; o config uploadpack.allowFilter true; g init -q -b main "$fx/seed"
  echo '{}' > "$fx/seed/data/catalog.json"; echo old > "$fx/seed/statements/old.lean"; echo s2 > "$fx/seed/statements/s2.lean"
  [[ $1 == - ]] || printf '%b' "$1" | tee "$fx/seed/.github/lanes-api-land" > "$fx/repo/.github/lanes-api-land"
  g -C "$fx/seed" add -A; GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" g -C "$fx/seed" commit -qm main; publish
  g clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null; g -C "$fx/ws" checkout -q main
  cp "$here"/tools/{site_batch.sh,batch_lib.sh,api_land.py,rest_merge.py,api_objects.py} "$fx/repo/tools/"; cp "$here/.github/lane_api_land.py" "$fx/repo/.github/"
  claim <<'C'
1 statements/n1.lean alice n1-é-statement
2/s1 proofs/n1.lean alice proof-of-n1
3 proofs/s2.lean bob proof-of-s2
4 statements/n3.lean carol n3
C
}
sent() { local n; n=$(grep -c "^$1 .* lane-token$" "$fx/calls" 2>/dev/null); echo "${n:-0}"; }
pushed() { local n; n=$(grep -c ':refs/heads/main$' "$fx/pushes" 2>/dev/null); echo "${n:-0}"; }
site() { o log --format=%s "$main1..main" | grep -c '^\[site\]'; }
all_landed() {
  local s c; for s in 1 2 3 4; do [[ $(reported $s) == landed* ]] || fail "$what: receipt $s: $(reported $s): $(tail -4 "$fx/err")"; done
  c=$(reported 1); c=${c#landed }
  [[ $(o log -1 --format='%an %cn' "$c") == "github-actions[bot] github-actions[bot]" && $(o show "$c:statements/n1.lean") == "n1-é-statement" ]] || fail "$what: not the lane's own commit"
  [[ $(o log -1 --format=%B "$c" | grep -c '^Receipt: ') == 4 ]] || fail "$what: receipts"
  [[ $(jq -s '[.[].receipt] | length > 0 and length == (unique | length)' "$MOCK_SITE/verdicts.log") == true ]] || fail "$what: not credited once"
}
none_landed() { local s; for s in 1 2 3 4; do [[ $(reported $s) == defer* ]] || fail "$what: receipt $s: $(reported $s)"; done; [[ $(site) == 0 ]] || fail "$what: something landed"; }
go() { run || fail "$what: exit $RC: $(tail -5 "$fx/err")"; }

for how in 124 hung; do
  what="a push cut ($how), then the API"; start "on $far site-5 site-6\n" $how; go; all_landed
  [[ $(pushed) == 1 && $(site) == 1 && $(sent POST) == 2 && $(sent PATCH) == 1 && $(wc -l < "$fx/stamp.api-calls") == 3 ]] || fail "$what: $(pushed) pushes, $(sent POST) $(sent PATCH) calls"
  ! grep -q 'probe\|outage' "$fx/err" || fail "$what: a probe"
done
what="the next claim: the API at once"; start "on $far all\n" 124; date +%s > "$fx/stamp.api-since"; go; all_landed; [[ $(pushed) == 0 && $(site) == 1 ]] || fail "$what: $(pushed)"
what="half an hour later: a push first"; start "on $far all\n" real; echo $(( $(date +%s) - 1801 )) > "$fx/stamp.api-since"; go; all_landed; [[ $(pushed) == 1 && $(sent POST) == 0 ]] || fail "$what: $(pushed)"
what="pushes work"; start "on $far site-5\n" real; go; all_landed; [[ $(pushed) == 1 && $(sent POST) == 0 ]] || fail "$what: the API used"
echo "ok 1 a push cut or failed by the server: the same commit lands through the API, with every receipt, credited once"

for line in - 'off\n' 'on\n' "on $far\n" "on 1000000000 site-5\n" "on $far site-6\n" "on $far site-5 x\n" "on $far site-5\nx\n" "on $far  all\n"; do
  what="switch [$line]"; start "$line" 124; go; none_landed; [[ $(sent POST) == 0 && $(pushed) == 3 ]] && grep -q 'an outage' "$fx/err" || fail "$what: used, or not as before: $(pushed)"
done
what="another lane"; start "on $far site-5\n" 124; SHARD=site-3 go; none_landed; [[ $(sent POST) == 0 ]] || fail "$what: used"
what="taken off since the job started"; start "on $far site-5\n" 124; echo off > "$fx/seed/.github/lanes-api-land"; publish
go; none_landed; [[ $(sent POST) == 0 ]] || fail "$what: used"
echo "ok 2 off without a valid line that names this lane, expired, or taken off meanwhile: as before"

what="a push GitHub declines"; start "on $far all\n" declined; go; [[ $(sent POST) == 0 && $(site) == 0 ]] || fail "$what: sent through the API"
what="the push landed late"; start "on $far all\n" late; go; all_landed; [[ $(site) == 1 ]] || fail "$what: $(site) landings"
echo "ok 3 never a push that GitHub declined; a push that landed late is found, not landed twice"

what="main moved before the update"; start "on $far all\n" 124 race; go; all_landed
[[ $(site) == 1 && $(sent PATCH) == 2 && $(o log --format=%s "$main1..main" | grep -c 'another writer') == 1 ]] || fail "$what: $(site) $(sent PATCH)"
what="the update's answer is lost, it landed"; start "on $far all\n" 124 refhalf; go; all_landed; [[ $(site) == 1 && $(sent PATCH) == 1 ]] || fail "$what: $(site) $(sent PATCH)"
what="lost, landed, another writer on top"; start "on $far all\n" 124 dark; go; all_landed; [[ $(site) == 1 ]] || fail "$what: $(site)"
what="the update was lost"; start "on $far all\n" 124 reflost; go; all_landed; [[ $(site) == 1 && $(sent PATCH) == 2 ]] || fail "$what: $(site)"
what="a tree without an answer"; start "on $far all\n" 124 treelost; go; all_landed; [[ $(sent POST) == 3 ]] || fail "$what"
echo "ok 4 main moved: built again on the new one, the other writer's file kept; an answer lost: landed once"

for word in limit otherid denied; do
  what="$word"; start "on $far all\n" 124 "$word"; go; none_landed
  [[ $(cat "$fx/stamp.api-stop") == "on $far all" && $(pushed) == 4 ]] || fail "$what: $(pushed) pushes"
done
what="stopped: the next claim too"; start "on $far all\n" 124; echo "on $far all" > "$fx/stamp.api-stop"; go; none_landed; [[ $(sent POST) == 0 ]] || fail "$what: used"
what="another line starts it again"; start "on $far all\n" 124; echo "on $(( far - 1 )) all" > "$fx/stamp.api-stop"; go; all_landed
what="GitHub refuses the tree each time"; start "on $far all\n" 124 "refused refused refused refused"; go; none_landed
[[ $(sent POST) == 3 && $(sent PATCH) == 0 && $(pushed) == 4 ]] || fail "$what: $(sent POST) $(pushed)"
what="the hour's calls"; start "on $far all\n" 124; yes "$(date +%s)" | head -n 22 > "$fx/stamp.api-calls"; go; none_landed; [[ $(sent POST) == 0 && ! -e $fx/stamp.api-stop ]] || fail "$what: used"
echo "ok 5 a limit, another id or a refusal stops the route until its line changes, within the hour's calls; then the pushes as before"

# the tool alone: only a lane's landing on that main
start - real; W="$fx/tool"; g clone -q "$fx/origin.git" "$W"; m=$(g -C "$W" rev-parse HEAD); : > "$fx/calls"
tool() { : > "$fx/calls"; GH_TOKEN_BASE=lane-token GH_BIN="$top/bin/gh" OMA_CONTENT_HOUR=24 OMA_API_OBJECT_FLOOR=50 python3 -I "$here/.github/lane_api_land.py" "$W/.git" "$m" "$1" 60 "${2:-$far}" 2> "$fx/tool.err"; }
put() { g -C "$W" update-index --add --cacheinfo "$1,$(g -C "$W" hash-object -w --stdin),$2"; }   # <mode> <path> < bytes
made() { g -C "$W" commit-tree "$(g -C "$W" write-tree)" -p "$m" -m "${1:-[site] 1 files (claim c1)}"; g -C "$W" read-tree "$m"; }
no() { [[ $(tool "$1" "${2:-}") == unsent && $(sent PATCH) == 0 && $(o rev-parse main) == "$m" ]] || fail "$what: sent"; }
what="a removed file"; g -C "$W" update-index --force-remove statements/old.lean; no "$(made)"; [[ ! -s $fx/calls ]] || fail "$what: asked"
what="a file elsewhere"; echo x | put 100644 tools/x.lean; no "$(made)"; [[ ! -s $fx/calls ]] || fail "$what: asked"
what="an executable"; echo x | put 100755 proofs/x.lean; no "$(made)"
what="not UTF-8"; printf '\xff\n' | put 100644 proofs/y.lean; no "$(made)"
what="another message"; echo x | put 100644 proofs/x.lean; no "$(made "Proof of x (#1)")"
what="expired meanwhile"; echo x | put 100644 proofs/x.lean; no "$(made)" 1000000000
what="two parents"; echo x | put 100644 proofs/x.lean; no "$(g -C "$W" commit-tree "$(g -C "$W" write-tree)" -p "$m" -p "$m^" -m "[site] 1 files (claim c1)")"; g -C "$W" read-tree "$m"
what="large files in several trees, one file replaced"
for n in 1 2 3; do head -c 1900000 /dev/zero | tr '\0' "$n" | put 100644 "proofs/big$n.lean"; done; echo shorter | put 100644 statements/old.lean
c=$(made); [[ $(tool "$c") == landed && $(sent POST) == 4 && $(o rev-parse main) == "$c" ]] || fail "$what: $(sent POST) $(cat "$fx/tool.err")"
what="landed already"; [[ $(tool "$c") == landed && ! -s $fx/calls ]] || fail "$what"
echo "ok 6 the tool sends nothing but a lane's landing: no removal, no other folder, mode, message or parent"

(( ! FAILS )) || { echo "test_lanes_api_land: $FAILS failed" >&2; exit 1; }
echo "test_lanes_api_land: ok"
