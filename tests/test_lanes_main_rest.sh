#!/usr/bin/env bash
# .github/lanes-main-rest (tools/site_batch.sh lmr_*, .github/lane_main_rest.py): while GitHub refuses the lane's Git reads of main,
# its landing looks at main through REST and lands on it. Against a local origin, a stub checker, a mock site
# (tests/mock_site.py) and tests/lane_api_stub.py as gh. No network. Each case has a new directory and a mock site of its
# own; nothing is deleted, the directories stay under TMPDIR.
# Run: bash tests/test_lanes_main_rest.sh
set -uo pipefail
export BATCH_LIST_SHARE=0
unset CHECK_MEM_ALONE CHECK_MEM GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES
here=$(cd "$(dirname "$0")/.." && pwd)
top=$(mktemp -d) || exit 1; MOCK=""; case_n=0
trap '[[ -z $MOCK ]] || kill "$MOCK" 2>/dev/null' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r SITE_OIDC=test-oidc BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 SITE_LIST_RETRY_SECONDS=0
real_git=$(command -v git); export real_git here LMR_HOLD_S=0 OMA_THIN_PAUSE=0 SHARD=site-5 GH_TOKEN=lane-token LANES_REST=0
mkdir -p "$top/bin"
cat > "$top/bin/gh" <<'P'
#!/usr/bin/env bash
unset GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES   # (GitHub has its own objects, not the landing's store)
case " $* " in
  *search/issues*) exec jq -r "${*: -1}" "$fx/search.json" ;;
  *"/pulls?"*) echo '[]'; exit 0 ;;
  *" -X POST "* | *" -X PATCH "*) exec python3 -I "$top/gh-land" "$@" ;;   # (.github/lanes-api-land's calls: tests/test_lanes_api_land.sh's GitHub)
esac
PATH=${PATH#*:} exec python3 -I "$here/tests/lane_api_stub.py" "$@"
P
# git: while $fx/refuse has a number over 0, a fetch of main is refused as GitHub does (one less each time); $fx/moves: what
# another writer does right before the read or the push of that number, once
cat > "$top/bin/git" <<'P'
#!/usr/bin/env bash
case " $* " in
  *" fetch "*"+refs/heads/main:"*)
    echo "alternates=${GIT_OBJECT_DIRECTORY:-none}" >> "$fx/fetches"
    n=$(cat "$fx/refuse" 2>/dev/null || echo 0)
    if (( n > 0 )); then
      echo $(( n - 1 )) > "$fx/refuse"
      [[ ! -x $fx/move.$n ]] || { "$fx/move.$n"; mv "$fx/move.$n" "$fx/moved.$n"; }
      [[ ! -e $fx/hangs ]] || exec sleep 30
      echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; echo "fatal: expected flush after ref listing" >&2; exit 128
    fi ;;
  *" push -q origin "*) echo "${*: -1}" >> "$fx/pushes"; [[ ! -e $fx/cut ]] || exit 124 ;;
esac
exec "$real_git" "$@"
P
sed -n "/^cat > .*\/bin\/gh\" <<'P'\$/,/^P\$/p" "$here/tests/test_lanes_api_land.sh" | sed '1d;$d' > "$top/gh-land"; export top
chmod +x "$top/bin/gh" "$top/bin/git"; export PATH="$top/bin:$PATH"; hash -r
# stub checker (as tests/test_batch_pr.sh): rejected if main has the file, if it says sorry, or a proof without statement
cat > "$top/check.sh" <<'EOF'
#!/usr/bin/env bash
[[ -e $fx/refuse || ! -e $fx/refuse.then ]] || mv "$fx/refuse.then" "$fx/refuse"   # (from the first check on, Git's reads of main are refused)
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
run() { RC=0; GIT_TRACE="$fx/trace" WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; return $(( RC == 6 ? 0 : RC )); }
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
start() {  # <the switch's line, - for no file> <how many reads of main are refused, from the checks on>
  local i; [[ -z $MOCK ]] || { kill "$MOCK"; wait "$MOCK" 2>/dev/null; }
  case_n=$(( case_n + 1 )); export fx="$top/$case_n" MOCK_SITE="$top/$case_n/site" BATCH_PUSH_STAMP="$top/$case_n/stamp"
  export STUB_ORIGIN="$fx/origin.git" STUB_LOG="$fx/calls" STUB_LIE=""
  mkdir -p "$MOCK_SITE" "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/data" "$fx/seed/.github" "$fx/repo/tools" "$fx/repo/.github"; : > "$fx/calls"
  MOCK_PORT_FILE="$fx/port" python3 -I "$here/tests/mock_site.py" 0 2>/dev/null & MOCK=$!   # (a free port)
  for i in $(seq 1 200); do [[ -s $fx/port ]] && break; command sleep 0.1; done
  export OMA_SITE="http://127.0.0.1:$(cat "$fx/port")"
  echo true > "$MOCK_SITE/live"; echo "$2" > "$fx/refuse.then"
  echo '{"total_count": 0, "incomplete_results": false, "items": []}' > "$fx/search.json"
  g init -q --bare -b main "$fx/origin.git"; o config uploadpack.allowFilter true; g init -q -b main "$fx/seed"
  echo '{}' > "$fx/seed/data/catalog.json"; echo old > "$fx/seed/statements/old.lean"; echo s2 > "$fx/seed/statements/s2.lean"
  echo 1 > "$fx/seed/.github/site-keep-plan"
  [[ -z ${RECHECK:-} ]] || echo on > "$fx/seed/.github/site-land-recheck"
  [[ -z ${API:-} ]] || echo "$API" | tee "$fx/seed/.github/lanes-api-land" > "$fx/repo/.github/lanes-api-land"
  [[ $1 == - ]] || printf '%b' "$1" | tee "$fx/seed/.github/lanes-main-rest" > "$fx/repo/.github/lanes-main-rest"
  g -C "$fx/seed" add -A; GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" g -C "$fx/seed" commit -qm main; publish
  g clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null; g -C "$fx/ws" checkout -q main
  cp "$here"/tools/{site_batch.sh,batch_lib.sh,api_commits.py,api_objects.py,api_land.py,rest_merge.py} "$fx/repo/tools/"; cp "$here"/.github/lane_{main_rest,api_land}.py "$fx/repo/.github/"
  [[ -z ${RECHECK:-} ]] || printf '%s\n' "$RECHECK" > "$fx/repo/tools/landing_recheck.py"
  claim <<'C'
1 statements/n1.lean alice n1
2/s1 proofs/n1.lean alice proof-of-n1
3 proofs/s2.lean bob proof-of-s2
4 statements/n3.lean carol n3
C
}
# before <n>: the script on stdin runs right before the refusal that leaves n - 1 to come. merged <n> <path> <text>: the merger's
# commit of a pull request of one file, made on main's first commit
before() { { echo '#!/usr/bin/env bash'; declare -f merged site_push; cat; } > "$fx/move.$1"; chmod +x "$fx/move.$1"; }
merged() {
  local G=("$real_git" --git-dir="$fx/origin.git") b t h i="$fx/m.index" at=${4:-$(date +%s)}
  b=$(printf '%s\n' "$3" | "${G[@]}" hash-object -w --stdin)
  put() { GIT_INDEX_FILE=$i "${G[@]}" read-tree "$1"; GIT_INDEX_FILE=$i "${G[@]}" update-index --add --cacheinfo "100644,$b,$2"; GIT_INDEX_FILE=$i "${G[@]}" write-tree; }
  h=$("${G[@]}" commit-tree "$(put "$("${G[@]}" rev-list --first-parent main | tail -1)" "$2")" -p "$("${G[@]}" rev-list --first-parent main | tail -1)" -m "head $1")
  t=$(put main "$2")
  "${G[@]}" update-ref refs/heads/main "$(GIT_COMMITTER_DATE="$at +0000" GIT_AUTHOR_DATE="$at +0000" "${G[@]}" commit-tree "$t" -p main -p "$h" -m "$2 (#$1)")"
}
site_push() { :; }
pushed() { local n; n=$(grep -c ':refs/heads/main$' "$fx/pushes" 2>/dev/null); echo "${n:-0}"; }
site() { o log --format=%s "$main1..main" | grep -c '^\[site\]'; }
paused() { grep -c 'GitHub refused the read of main' "$fx/err"; }
all_landed() {
  local s; for s in 1 2 3 4; do [[ $(reported $s) == landed* ]] || fail "$what: receipt $s: $(reported $s): $(tail -6 "$fx/err")"; done
  c=$(reported 1); c=${c#landed }
  [[ $(o log -1 --format=%B "$c" | grep -c '^Receipt: ') == 4 ]] || fail "$what: receipts"
  [[ $(jq -s '[.[].receipt] | length > 0 and length == (unique | length)' "$MOCK_SITE/verdicts.log") == true ]] || fail "$what: not credited once"
  GIT_NO_LAZY_FETCH=1 o log -m --name-only --format=%H main > /dev/null 2>&1 || fail "$what: main is not whole on GitHub"
  clean
}
clean() {  # the clone has only what Git gave, whole, and Git never saw the store in a read
  ! grep -q 'fetch origin .*--stdin' "$fx/trace" || fail "$what: Git asked GitHub for single objects: $(grep -c 'fetch origin .*--stdin' "$fx/trace")"
  ! grep -qv 'alternates=none' "$fx/fetches" || fail "$what: a Git read saw the store"
  g -C "$fx/ws" fetch -q origin "+refs/heads/main:refs/batch/main" && GIT_NO_LAZY_FETCH=1 g -C "$fx/ws" log -m --name-only --format=%H refs/batch/main > /dev/null || fail "$what: the clone is not whole"
}
go() { run || fail "$what: exit $RC: $(tail -5 "$fx/err")"; }
rest() { grep -c 'read through REST in' "$fx/err"; }

what="refused from the checks on, main as it was"; start "on $far site-5 site-6\n" 50; go; all_landed
[[ $(pushed) == 1 && $(site) == 1 && $(rest) -ge 1 ]] || fail "$what: $(pushed) pushes, $(rest) reads"
what="refused until it has landed"; start "on $far all\n" 3; go; all_landed; [[ $(pushed) == 1 && $(rest) == 2 && $(cat "$fx/refuse") == 0 ]] || fail "$what: $(pushed) pushes, $(rest) reads"
what="Git reads main again right before the push, the same one"; start "on $far all\n" 2; go; all_landed; [[ $(pushed) == 1 && $(site) == 1 && $(rest) == 1 ]] || fail "$what: $(pushed) pushes, $(rest) reads"
what="the same, main moved in between"; start "on $far all\n" 2; before 1 <<<'merged 71 proofs/a.lean pa 1790000000'; go; all_landed; [[ $(site) == 1 && $(o show main:proofs/a.lean) == pa ]] || fail "$what"
what="refused, and the merger lands two pull requests meanwhile"; start "on $far all\n" 50
before 50 <<<'merged 71 proofs/a.lean pa 1790000000; merged 72 statements/b.lean sb 1790000001'; go; all_landed
[[ $(site) == 1 && $(pushed) == 1 && $(o log --first-parent --format=%s -3 main | tr '\n' ' ') == *"statements/b.lean (#72) proofs/a.lean (#71) "* ]] || fail "$what: $(o log --first-parent --format=%s main)"
what="and again right before the push"; start "on $far all\n" 50
before 50 <<<'merged 71 proofs/a.lean pa 1790000000'; before 48 <<<'merged 72 statements/b.lean sb 1790000001'; go; all_landed
[[ $(site) == 1 && $(o show main:proofs/a.lean) == pa && $(o show main:statements/b.lean) == sb ]] || fail "$what"
what="Git hangs instead of refusing"; start "on $far all\n" 50; : > "$fx/hangs"; SITE_MAIN_FETCH_SECONDS=2 go; all_landed; [[ $(pushed) == 1 && $(rest) -ge 1 ]] || fail "$what: $(rest) reads"
what="Git hangs: cut sooner than its own limit"; start "on $far all\n" 50; : > "$fx/hangs"; SITE_MAIN_FETCH_SECONDS=25 LMR_CUT_S=2 LMR_HOLD_S=60 go; all_landed
[[ $(pushed) == 1 && $(rest) -ge 1 && $(grep -c 'SITE_MAIN_FETCH_SECONDS): that read is cut' "$fx/err") == 0 ]] || fail "$what: $(rest) reads: $(tail -5 "$fx/err")"
what="REST slower than its limit"; start "on $far all\n" 4; before 4 <<<'merged 71 proofs/a.lean pa 1790000000'; LMR_READ_S=5 go; all_landed   # (under 10 s: not tried)
[[ $(site) == 1 ]] || fail "$what: $(site)"
echo "ok 1 Git refused: planned on the main here, landed on main as REST gives it, once, every receipt credited once"

what="a new group of the merger's: its turn is kept"; start "on $far all\n" 8
before 8 <<<'merged 71 proofs/a.lean pa'; BATCH_PUSH_GAP=150 BATCH_STARVED_GAP=0 SITE_LAND_YIELD_CAP=0 go; all_landed
grep -q "the merger's turn" "$fx/err" || fail "$what: not waited for: $(grep -v '^ ' "$fx/err" | tail -12)"

what="another writer lands one of its files"; start "on $far all\n" 4
before 3 <<<'merged 71 statements/n3.lean other'; go
[[ $(o show main:statements/n3.lean) == other && $(reported 4) != landed* && $(reported 1) == landed* ]] || fail "$what: $(reported 4), $(reported 1)"; clean
what="the already-proved recheck needs a file that only Git has"
RECHECK='import json, os, sys
if "GIT_OBJECT_DIRECTORY" in os.environ: sys.exit("not here")
print(json.dumps([{"index": r["index"], "reason": None, "held_by": None} for r in json.load(open(sys.argv[3]))]))' start "on $far all\n" 8
SITE_LAND_RECHECK_FAILS=1 go; all_landed; grep -q 'nothing pushed until Git reads main' "$fx/err" || fail "$what: not met"
echo "ok 2 the merger's turn is seen; a path that main now has is planned again, and only once Git reads main"

for n in 2 3 50; do
  what="with .github/lanes-api-land: $n reads refused, pushes cut"; API="on $far site-5" start "on $far all\n" $n; : > "$fx/cut"
  before 2 <<<'merged 71 proofs/a.lean pa 1790000000'; OMA_REST_MERGE_PAUSE=0.05 go; all_landed
  [[ $(pushed) == 1 && $(site) == 1 && $(rest) -ge 1 && $(grep -c '^PATCH' "$fx/calls") == 1 ]] || fail "$what: $(pushed) pushes, $(rest) reads, $(tail -5 "$fx/err")"
done
echo "ok 2b both switches on: main read and the landing sent through REST, once"

for n in 1 50; do
  what="Git is left alone for a minute after a refusal ($n)"; start "on $far all\n" $n
  before $n <<<'merged 71 proofs/a.lean pa 1790000000'; LMR_HOLD_S=60 go; all_landed
  [[ $(cat "$fx/refuse") == $(( n - 1 )) && $(pushed) == 1 && $(rest) -ge 2 ]] || fail "$what: $(( n - $(cat "$fx/refuse") )) refused reads, $(rest) through REST"
  [[ $(jq -r 'select(.outcome == "landed") | .committedAt // "none"' "$MOCK_SITE/reports.log" | sort -u) == "$(date -u -d "@$(o log -1 --format=%ct "$c")" +%Y-%m-%dT%H:%M:%SZ)" ]] || fail "$what: the landing's time"
  ! grep -q owed "$fx/err" || fail "$what: credit owed: $(grep owed "$fx/err" | head -3)"
done
echo "ok 2c a minute without Git after a refusal; the report and the credit read the landing here, and ask GitHub for nothing"

what="files checked on the checking server, landed in a wave while Git is refused"
export MOCK_LF="$top/lf" MOCK_LF_SECRET=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff; mkdir -p "$MOCK_LF"
MOCK_PORT_FILE="$top/lf.port" python3 -I "$here/tests/mock_leanfast.py" 0 2> "$top/lf.err" & LFPID=$!
for _ in $(seq 1 100); do [[ -s $top/lf.port ]] && break; command sleep 0.1; done
start "on $far all\n" 50; cp "$here"/tools/{site_batch_remote.sh,leanfast.py} "$fx/repo/tools/"; echo 6 > "$MOCK_LF/delay"
claim <<'C'
1 statements/n1.lean alice n1
3 proofs/s2.lean bob proof-of-s2
4 statements/n3.lean carol straggler noparity
C
jq -c 'map(. + {slow: 0, attempts: 1, runnerFaults: 0})' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
(for _ in $(seq 1 300); do [[ -s $MOCK_LF/posts.log ]] && { mv "$fx/refuse.then" "$fx/refuse"; break; }; command sleep 0.1; done) & W=$!
LEANFAST_URL="http://127.0.0.1:$(cat "$top/lf.port")" LEANFAST_KEY_ID=test-key LEANFAST_SECRET=$MOCK_LF_SECRET SITE_REMOTE_WAVES=1 SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=2 BATCH_PUSH_GAP=0 go
wait $W; kill $LFPID; wait $LFPID 2>/dev/null
for s in 1 3 4; do [[ $(reported $s) == landed* ]] || fail "$what: receipt $s: $(reported $s): $(tail -6 "$fx/err")"; done
[[ $(site) == 2 && $(rest) -ge 2 && $(reported 1) != "$(reported 4)" ]] || fail "$what: $(site) landings, $(rest) reads: $(head -20 "$fx/err"; tail -3 "$top/lf.err")"; clean
echo "ok 2d a landing made while checks still run, then one here: the commit is not asked of GitHub"

for line in - 'off\n' 'on\n' "on $far\n" "on 1000000000 site-5\n" "on $far site-6\n" "on $far site-5 x\n" "on $far site-5\nx\n" \
  "on $far batch\n" "on $far site-6 batch\n" "on 1000000000 all batch\n" "on $far batch all\n" "on $far all site-5\n" "on $far all batch x\n" "on $far allbatch\n"; do   # (batch: the loop's alone, tests/test_batch_main_rest.sh)
  what="switch [$line]"; start "$line" 2; go; all_landed; [[ ! -s $fx/calls && $(rest) == 0 && ! -e $fx/bc/main-rest ]] || fail "$what: used"
done
what="another lane"; start "on $far site-5\n" 2; SHARD=site-3 go; all_landed; [[ $(rest) == 0 ]] || fail "$what: used"
for line in "all batch" "site-5 batch" "batch site-5" "site-6 batch site-5"; do   # (the loop named beside the lanes)
  what="switch [$line]"; start "on $far $line\n" 4; go; all_landed; [[ $(rest) -ge 1 ]] || fail "$what: not used"
done
echo "ok 3 off without a valid line that names this lane: as before"

for lie in files tree history side blob refuse low; do
  what="REST says something wrong ($lie)"; start "on $far all\n" 4
  before 4 <<<'merged 71 proofs/a.lean pa 1790000000; merged 72 statements/b.lean sb 1790000001'
  export STUB_LIE=$lie; [[ $lie != blob ]] || export STUB_NO_PATCH=1
  go; unset STUB_NO_PATCH; all_landed; [[ $lie == blob || $lie == side || $(rest) == 0 ]] || fail "$what: taken"
done
what="late"; start "on $far all\n" 4; before 4 <<<'merged 71 proofs/a.lean pa 1790000000; merged 72 statements/b.lean sb 1790000001'; STUB_LIE=late go; all_landed; [[ $(site) == 1 ]] || fail "$what: $(site)"
echo "ok 4 a wrong, cut, refused or late answer is no answer: the pause as before, and Git"

# the reader alone
start - 0; before x <<<'for n in $(seq 1 40); do merged $n proofs/p$n.lean t$n $(( 1790000000 + n )); done'; m=$(o rev-parse main); "$fx/move.x"; W="$fx/store"
g init -q --bare --template= "$W"; mkdir -p "$W/objects/info" "$fx/notes"; echo "$fx/ws/.git/objects" > "$W/objects/info/alternates"
read_() { OMA_LANE_NOTES="$fx/notes" python3 -I "$here/.github/lane_main_rest.py" "$W" "$1" 60 2> "$fx/tool.err"; }
what="forty merges, five files a list"; [[ $(STUB_FILES=5 read_ "$m") == "" ]] || fail "$what: a list that GitHub cut was taken"
what="forty merges"; t=$(read_ "$m"); [[ $t == "$(o rev-parse main)" ]] || fail "$what: $(cat "$fx/tool.err")"
[[ $(GIT_NO_LAZY_FETCH=1 g --git-dir="$W" rev-list --count "$t" "^$m") == 80 && $(GIT_NO_LAZY_FETCH=1 g --git-dir="$W" ls-tree -r "$t") == "$(o ls-tree -r main)" ]] || fail "$what: not main"
[[ $(GIT_NO_LAZY_FETCH=1 g --git-dir="$W" cat-file blob "$t:proofs/p7.lean") == t7 && -z $(g --git-dir="$W" for-each-ref) ]] || fail "$what: the new files, or a ref"
! GIT_NO_LAZY_FETCH=1 g -C "$fx/ws" cat-file -e "$t" 2>/dev/null || fail "$what: in the clone"
what="one more, from there"; : > "$fx/calls"; merged 90 proofs/q.lean q 1790001000; [[ $(read_ "$t") == "$(o rev-parse main)" && $(wc -l < "$fx/calls") == 2 ]] || fail "$what: $(cat "$fx/calls" "$fx/tool.err")"
what="nothing new"; : > "$fx/calls"; [[ $(read_ "$(o rev-parse main)") == "$(o rev-parse main)" && $(wc -l < "$fx/calls") == 1 ]] || fail "$what"
what="main rewound"; o update-ref refs/heads/main "$(o rev-parse main~3)"; n=$(o commit-tree "main^{tree}" -p main -m other); o update-ref refs/heads/main "$n"; [[ -z $(read_ "$t") ]] || fail "$what: taken"
echo "ok 5 the reader: main's tip whole, its history without folders, a few calls, nothing in the clone, no ref"

(( ! FAILS )) || { echo "test_lanes_main_rest: $FAILS failed" >&2; exit 1; }
echo "test_lanes_main_rest: ok"
