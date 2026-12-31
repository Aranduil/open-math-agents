#!/usr/bin/env bash
# .github/lanes-main-rest with the name "batch" (tools/batch_lib.sh gmr_*, tools/batch_pr.sh --land-group): while GitHub refuses
# the loop's Git reads of main, a group that is planned lands on main as REST gives it. Never on an old main, never twice,
# credited once, and the clone stays as Git left it. Against a local origin, a stub checker, a stub credit and
# tests/lane_api_stub.py as gh. No network. Run: bash tests/test_batch_main_rest.sh
set -uo pipefail
unset CHECK_MEM_ALONE CHECK_MEM GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES
here=$(cd "$(dirname "$0")/.." && pwd); export here
top=$(mktemp -d) || exit 1; trap 'rm -rf -- "$top"' EXIT; case_n=0
FAILS=0; fail() { echo "FAIL: $what: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 REPO=o/r OMA_SITE=http://127.0.0.1:9 BATCH_LIST_SHARE=0 BATCH_LIST_GAP=0 GH_TOKEN=job-token LANES_REST=0 OMA_THIN_PAUSE=0 GMR_HOLD_S=0
real_git=$(command -v git); export real_git; mkdir -p "$top/bin"
cat > "$top/bin/gh" <<'P'
#!/usr/bin/env bash
unset GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES   # (GitHub has its own objects)
case " $* " in
  *" -X POST "*"/comments "*) echo post >> "$fx/comments"; echo '{}'; exit 0 ;;
  *" -X PATCH "*) echo closed >> "$fx/closed"; echo '{}'; exit 0 ;;
  *"/comments"*) echo '[]'; exit 0 ;;
  *search/issues*) echo 7; exit 0 ;;
  *"/pulls/"[78]" "*) n=" $*"; n=${n#*/pulls/}; cat "$fx/pr${n%% *}.json"; exit 0 ;;
esac
PATH=${PATH#*:} exec python3 -I "$here/tests/lane_api_stub.py" "$@"
P
# git: the reads of main take their answers from $fx/reads, a word each ("ok", "429"; "hang": no answer; the last word stays); $fx/read.<n> and
# $fx/push.<n> run once right before that read or push. $fx/lost: the first push arrives, its answer does not
cat > "$top/bin/git" <<'P'
#!/usr/bin/env bash
case " $* " in
  *" fetch "*"+refs/heads/main:"*)
    echo "store=${GIT_OBJECT_DIRECTORY:-none}" >> "$fx/fetches"; n=$(wc -l < "$fx/fetches"); [[ ! -x $fx/read.$n ]] || "$fx/read.$n"
    read -ra w < "$fx/reads"; (( ${#w[@]} < 2 )) || echo "${w[*]:1}" > "$fx/reads"
    [[ ${w[0]} != hang ]] || exec "$(type -P sleep)" 9999
    [[ ${w[0]} == ok ]] || { echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 128; } ;;
  *" push -q origin "*:refs/heads/main*)
    echo "${*: -1}" >> "$fx/pushes"; n=$(wc -l < "$fx/pushes"); [[ ! -x $fx/push.$n ]] || "$fx/push.$n"
    if [[ -e $fx/lost ]]; then mv "$fx/lost" "$fx/lost.now"; "$real_git" "$@" > /dev/null 2>&1; exit 124; fi ;;
  *" ls-remote "*refs/heads/main*) [[ ! -e $fx/lost.now ]] || { rm "$fx/lost.now"; exit 128; } ;;
esac
exec "$real_git" "$@"
P
chmod +x "$top/bin/gh" "$top/bin/git"; export PATH="$top/bin:$PATH"; hash -r
printf '#!/usr/bin/env bash\necho %s >&2\necho %s\n' "'check times: wall=0.50 total=0.45'" "'{\"verdict\":\"accepted\",\"reason\":\"\"}'" > "$top/check.sh"; export CHECK="$top/check.sh"
echo '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}' > "$top/order.json"; echo '{"earliest": {}}' > "$top/receipts.json"
export BATCH_ORDER_FILE="$top/order.json" BATCH_RECEIPTS_FILE="$top/receipts.json"
sleep() { echo "$1" >> "$fx/sleeps"; }; export -f sleep
g() { "$real_git" "$@"; }
o() { g --git-dir="$fx/origin.git" "$@"; }
far=$(( $(date +%s) + 7200 ))
start() {  # <the switch's text, - for no file> <the answers to the group's reads of main>: main, #7 (two files) and #8 (one), both checked
  local n rc
  case_n=$(( case_n + 1 )); export fx="$top/$case_n" BATCH_PUSH_STAMP="$top/$case_n/stamp" STUB_ORIGIN="$top/$case_n/origin.git" STUB_LOG="$top/$case_n/calls" STUB_LIE=""
  mkdir -p "$fx/seed"/{tools,data,statements,proofs,reductions,.github} "$fx/repo"/{tools,.github}; : > "$fx/calls"; : > "$fx/comments"; echo ok > "$fx/reads"; : > "$fx/credits"
  g init -q --bare -b main "$fx/origin.git"; o config uploadpack.allowFilter true; g init -q -b main "$fx/seed"
  printf '#!/usr/bin/env bash\necho "$1 $(jq -r ".[0].filename" "$CREDIT_FILES") $MERGE_SHA" >> "%s"; echo %s\n' "$fx/credits" "'{\"ok\":true}'" > "$fx/seed/tools/credit.sh"
  echo '{}' > "$fx/seed/data/catalog.json"; echo s1 > "$fx/seed/statements/s1.lean"; echo s2 > "$fx/seed/statements/s2.lean"
  [[ $1 == - ]] || printf '%b' "$1" | tee "$fx/seed/.github/lanes-main-rest" > "$fx/repo/.github/lanes-main-rest"
  [[ -z ${RESERVE:-} ]] || echo "$RESERVE" | tee "$fx/seed/.github/path-reserve" > "$fx/repo/.github/path-reserve"
  g -C "$fx/seed" add -A; GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" g -C "$fx/seed" commit -qm main; g -C "$fx/seed" push -q "file://$fx/origin.git" main
  for n in 7 8; do
    g -C "$fx/seed" checkout -q -b "b$n" main; mkdir -p "$fx/seed/proofs"
    if (( n == 7 )); then echo p1 > "$fx/seed/proofs/s1.lean"; echo n7 > "$fx/seed/statements/n7.lean"; else echo p2 > "$fx/seed/proofs/s2.lean"; fi
    g -C "$fx/seed" add -A; g -C "$fx/seed" commit -qm "b$n"; g -C "$fx/seed" push -q "file://$fx/origin.git" "HEAD:refs/pull/$n/head"
    jq -n --arg h "$(g -C "$fx/seed" rev-parse HEAD)" --argjson n "$n" '{number: $n, state: "open", title: "[batch] files", user: {login: "Alice\($n)"}, base: {ref: "main"}, head: {sha: $h}, html_url: "https://github.com/o/r/pull/\($n)", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$fx/pr$n.json"
  done
  main0=$(o rev-parse main)
  g clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null; g -C "$fx/ws" sparse-checkout set tools data reductions statements; g -C "$fx/ws" checkout -q main
  cp "$here"/tools/{batch_pr.sh,batch_lib.sh,gh_get.sh,path_reserve.sh,api_commits.py,api_objects.py} "$fx/repo/tools/"; cp "$here/.github/lane_main_rest.py" "$fx/repo/.github/"
  for n in 7 8; do
    rc=0; WS="$fx/ws" BC="$fx/bc.$n" BATCH_DEFER=1 LANES=2 bash "$fx/repo/tools/batch_pr.sh" "$n" > "$fx/check.$n" 2>&1 || rc=$?
    [[ $rc == 10 ]] || fail "#$n not checked: $rc $(tail -3 "$fx/check.$n")"
  done
  : > "$fx/fetches"; : > "$fx/calls"; : > "$fx/pushes"; : > "$fx/sleeps"; echo "$2" > "$fx/reads"
}
land() { RC=0; GIT_TRACE="$fx/trace" WS="$fx/ws" BC="$fx/bc" LANES=2 timeout -k 5 300 bash "$fx/repo/tools/batch_pr.sh" --land-group 7 8 > "$fx/out" 2> "$fx/err" || RC=$?; (( RC == 0 )) || fail "exit $RC: $(tail -4 "$fx/err")"; }
hook() { { echo '#!/usr/bin/env bash'; echo 'unset GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES'; declare -f merged; cat; } > "$fx/$1"; chmod +x "$fx/$1"; }   # (read.<n> or push.<n>)
merged() {  # <pull request> <path> <text> [time]: the merger's commit of a pull request of one file, on main as it is
  local G=("$real_git" --git-dir="$fx/origin.git") b h t i="$fx/m.index" at=${4:-1790000000}
  b=$(printf '%s\n' "$3" | "${G[@]}" hash-object -w --stdin)
  put() { GIT_INDEX_FILE=$i "${G[@]}" read-tree "$1"; GIT_INDEX_FILE=$i "${G[@]}" update-index --add --cacheinfo "100644,$b,$2"; GIT_INDEX_FILE=$i "${G[@]}" write-tree; }
  h=$("${G[@]}" commit-tree "$(put "$("${G[@]}" rev-list --first-parent main | tail -1)" "$2")" -p "$("${G[@]}" rev-list --first-parent main | tail -1)" -m "head $1")
  t=$(put main "$2"); "${G[@]}" update-ref refs/heads/main "$(GIT_COMMITTER_DATE="$at +0000" GIT_AUTHOR_DATE="$at +0000" "${G[@]}" commit-tree "$t" -p main -p "$h" -m "$2 (#$1)")"
}
rest() { grep -c 'read through REST in' "$fx/err"; }
pushed() { wc -l < "$fx/pushes"; }
batches() { o log --first-parent --format=%s main | grep -c '^\[batch\]'; }
whole() {  # GitHub's main and the clone are whole, and no Git read, nor any read of single objects, saw the store
  GIT_NO_LAZY_FETCH=1 o log -m --name-only --format=%H main > /dev/null 2>&1 || fail "main is not whole on GitHub"
  ! grep -qv 'store=none' "$fx/fetches" || fail "a Git read saw the store"
  g -C "$fx/ws" fetch -q origin "+refs/heads/main:refs/batch/main" 2> "$fx/f.err" && GIT_NO_LAZY_FETCH=1 g -C "$fx/ws" log -m --name-only --format=%H --all > /dev/null 2>> "$fx/f.err" && [[ ! -s $fx/f.err ]] || fail "the clone is not whole: $(head -3 "$fx/f.err")"
}
landed() {  # [reports, 2]: both, once each, credited once each file at its own commit, reported once each
  [[ $(batches) == 2 ]] || fail "$(batches) batch commits: $(o log --first-parent --format=%s main | tr '\n' '|') $(grep -v '^ ' "$fx/err" | tail -6)"
  local c7 c8; c7=$(o log --format=%H --grep='(#7)$' main); c8=$(o log --format=%H --grep='(#8)$' main)
  [[ $(sort "$fx/credits") == "$(printf '%s\n' "7 proofs/s1.lean $c7" "7 statements/n7.lean $c7" "8 proofs/s2.lean $c8" | sort)" ]] || fail "credit: $(cat "$fx/credits")"
  [[ $(o show main:proofs/s1.lean main:statements/n7.lean main:proofs/s2.lean | tr '\n' ' ') == "p1 n7 p2 " && $(wc -l < "$fx/comments") == "${1:-2}" ]] || fail "files or reports"
  [[ $(o rev-parse "$c7^2" "$c8^2") == "$(jq -rs '.[].head.sha' "$fx/pr7.json" "$fx/pr8.json")" ]] || fail "second parents"
  whole
}
on="on $far site-4 batch\n"

what="Git reads main: REST is not asked"; start "$on" ok; land; landed; [[ $(rest) == 0 && ! -s $fx/calls && $(pushed) == 1 ]] || fail "used"
what="refused once planned"; start "$on" "ok 429 ok"; land; landed; [[ $(rest) == 1 && $(pushed) == 1 && ! -s $fx/sleeps ]] || fail "$(rest) reads, $(pushed) pushes, waits: $(tr '\n' ' ' < "$fx/sleeps")"
for line in "all batch" batch "batch site-4"; do
  what="switch [$line]"; start "on $far $line\n" "ok 429 ok"; land; landed; [[ $(rest) == 1 && $(pushed) == 1 && ! -s $fx/sleeps ]] || fail "$(rest) reads"
done
what="the same without the switch: a wait"; start "on $far site-4\n" "ok 429 ok"; land; landed; [[ $(rest) == 0 && $(head -1 "$fx/sleeps") -ge 60 ]] || fail "waits: $(tr '\n' ' ' < "$fx/sleeps")"
what="main moved meanwhile"; start "$on" "ok 429 ok"; hook read.2 <<<'merged 71 proofs/a.lean pa; merged 72 statements/b.lean sb'; land; landed
[[ $(rest) == 1 && $(pushed) == 1 && $(o log --first-parent --format=%s main | sed -n '3,4p' | tr '\n' ' ') == "statements/b.lean (#72) proofs/a.lean (#71) " ]] || fail "$(o log --first-parent --format=%s main)"
what="main moved between that read and the push"; start "$on" "ok 429 429 ok"; hook push.1 <<<'merged 71 proofs/a.lean pa'; land; landed
[[ $(rest) == 2 && $(pushed) == 2 && $(o show main:proofs/a.lean) == pa ]] || fail "$(rest) reads, $(pushed) pushes"
what="and Git reads main again after that push"; start "$on" "ok 429 ok"; hook read.2 <<<'merged 70 proofs/z.lean pz'; hook push.1 <<<'merged 71 proofs/a.lean pa'; land; landed; [[ $(rest) == 1 && $(pushed) == 2 && $(o show main:proofs/a.lean) == pa ]] && ! grep -q 'planned again' "$fx/err" || fail "$(rest) reads, $(pushed) pushes"
what="Git hangs"; start "$on" "ok hang ok"; GMR_FETCH_SECONDS=2 land; landed; [[ $(rest) == 1 && $(pushed) == 1 && ! -s $fx/sleeps ]] || fail "$(rest) reads"
what="Git asks for more time than the landing has"; start "$on" "ok 429 ok"; BATCH_LAND_DEADLINE=$(( $(date +%s) + 40 )) GMR_HOLD_S=60 land; landed; (( $(sort -n "$fx/sleeps" | tail -1) <= 40 )) || fail "waits: $(tr '\n' ' ' < "$fx/sleeps")"
what="Git is left alone after a refusal"; start "$on" "ok 429 ok"; hook push.1 <<<'merged 71 proofs/a.lean pa'; GMR_HOLD_S=60 land; landed; [[ $(rest) == 2 && $(wc -l < "$fx/fetches") -le 4 ]] || fail "$(rest) reads, $(wc -l < "$fx/fetches") fetches"
what="a push refused on a main read through REST, then Git reads main"; start "$on" "ok 429 ok"; hook push.1 <<<'merged 71 proofs/a.lean pa'; land; landed
[[ $(rest) == 1 && $(pushed) == 2 ]] && ! grep -q 'fetch.negotiationAlgorithm=noop' "$fx/trace" || fail "Git asked GitHub for a commit by its id: $(grep -c 'fetch.negotiationAlgorithm=noop' "$fx/trace")"
echo "ok 1 refused once planned: landed on main as REST gives it, once, credited once"

for reads in "ok 429 ok" "ok 429 429 429 ok"; do
  what="the push arrived, its answer did not [$reads]"; start "$on" "$reads"; : > "$fx/lost"; land; landed; [[ $(pushed) == 1 ]] || fail "$(pushed) pushes"
  what="the same, and main moved since [$reads]"; start "$on" "$reads"; : > "$fx/lost"; hook read.3 <<<'merged 71 proofs/a.lean pa'; land; landed; [[ $(pushed) == 1 ]] || fail "$(pushed) pushes"
done
what="the same, and REST gives main as it was before"; start "$on" "ok 429 429 429 ok"; : > "$fx/lost"; STUB_LIE=late land; landed
echo "ok 2 a push whose answer was lost is found, never made twice"

what="another writer lands one of its files"; start "$on" "ok 429 429 ok"; hook read.2 <<<'merged 71 proofs/s1.lean other'; land
[[ $(o show main:proofs/s1.lean) == other && $(batches) == 2 && $(grep -c 'proofs/s1.lean' "$fx/credits") == 0 && $(wc -l < "$fx/credits") == 2 ]] || fail "$(cat "$fx/credits") $(o log --first-parent --format=%s main)"; whole
grep -q 'planned again' "$fx/err" || fail "not planned again"
what="a member closed meanwhile"; start "$on" "ok 429 429 ok"; hook read.2 <<<'jq ".state = \"closed\"" "$fx/pr8.json" > "$fx/x"; mv "$fx/x" "$fx/pr8.json"'; land
[[ $(batches) == 1 && $(o log -1 --format=%s main) == *"(#7)" && $(grep -c '^8' "$fx/credits") == 0 ]] || fail "$(o log --first-parent --format=%s main)"; whole
echo "ok 3 planned again when main took one of its files or a member closed, and only once Git reads main"

what="refused before any plan"; start "$on" "429 429 ok"; land; landed; [[ $(rest) == 0 && ! -s $fx/calls ]] || fail "planned on it"
for line in - 'off\n' "on $far\n" "on 1000000000 batch\n" "on $far all\n" "on $far site-4\n" "on $far batch x\n" "on $far batches\n" "on 1000000000 all batch\n" "on $far batch all\n" "on $far all site-4 batch\n" "on $far all batch batch\n" "on $far allbatch\n" "on $far batch\nx\n"; do
  what="switch [$line]"; start "$line" "ok 429 ok"; land; landed; [[ $(rest) == 0 && ! -s $fx/calls && ! -e $fx/bc.main-rest ]] || fail "used"
done
what="the switch edited since the job started"; start "$on" "ok 429 ok"; hook read.1 <<<"merged 70 .github/lanes-main-rest 'on $far batch site-4'"; land; landed; [[ $(rest) == 0 ]] || fail "used"
for lie in files tree history refuse low; do
  what="REST says something wrong ($lie)"; start "$on" "ok 429 ok"; hook read.2 <<<'merged 71 proofs/a.lean pa; merged 72 statements/b.lean sb'
  STUB_LIE=$lie land; landed; [[ $(rest) == 0 ]] || fail "taken"
done
echo "ok 4 off, or no answer that proves itself: a pause and Git, as before"

what="the site's reservation is asked for"; echo '{"ok":false}' > "$top/none"; RESERVE=on start "$on" "ok 429 ok"; OMA_PATH_RESERVE_ANSWER="$top/none" OMA_PATH_RESERVE_LOG="$fx/reserve" land
[[ -s $fx/reserve && $(pushed) == 0 && $(o rev-parse main) == "$main0" ]] || fail "$(pushed) pushes without it"
what="its switch cannot be read here"; RESERVE=on start "$on" "ok 429 ok"; hook read.2 <<<"merged 70 .github/path-reserve 'on $far'"; OMA_PATH_RESERVE_ANSWER="$top/none" OMA_PATH_RESERVE_LOG="$fx/reserve" land
[[ $(rest) == 0 && $(pushed) == 0 ]] && grep -q 'not .github/path-reserve: left to Git' "$fx/err" || fail "$(rest) reads, $(pushed) pushes: $(tail -4 "$fx/err")"
echo "ok 5 nothing is pushed on it without the site's reservation"

what="Git does not come back after the landing"; start "$on" "ok 429"; land
[[ $(batches) == 2 && $(pushed) == 1 && ! -s $fx/credits ]] && ! grep -q MERGED= "$fx/bc.7/land.sh" 2>/dev/null && (( $(grep -c 'the credit sweep pays it' "$fx/err") == 2 )) || fail "$(tail -4 "$fx/err")"
echo ok > "$fx/reads"; WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/sweep" 2>&1; landed 0   # (as every sweep: no comment)
what="Git hangs after the landing"; start "$on" "ok 429 hang"; GMR_FETCH_SECONDS=1 GMR_BRING_S=6 land
[[ $(batches) == 2 && $(pushed) == 1 && ! -s $fx/credits ]] && (( $(grep -c 'the credit sweep pays it' "$fx/err") == 2 )) || fail "$(tail -4 "$fx/err")"
echo ok > "$fx/reads"; WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/batch_pr.sh" --sweep > "$fx/sweep" 2>&1; landed 0
echo "ok 6 landed, and Git never read it: the sweep credits it, once"

what="the merger's turn"; start "$on" "ok 429"; hook read.2 <<<'merged 71 proofs/a.lean pa "$(date +%s)"'; hook push.1 <<<'echo ok > "$fx/reads"'; BATCH_PUSH_GAP=150 BATCH_STARVED_GAP=0 BATCH_LAND_YIELD_CAP=0 land; landed
grep -q "the merger's turn" "$fx/err" || fail "not waited for"
echo "ok 7 the merger's new group is seen, and its turn waited for"
(( ! FAILS )) || { echo "test_batch_main_rest: $FAILS failed" >&2; exit 1; }
echo "test_batch_main_rest: ok"
