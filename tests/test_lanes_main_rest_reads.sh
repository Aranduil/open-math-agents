#!/usr/bin/env bash
# .github/lanes-main-rest, the lane's smaller Git reads (tools/site_batch.sh): the look at main beside the claims
# (--main-observe) and a checkout of the claim's tip, after GitHub refused them (HTTP 429). Against a local origin and
# the mock site; git and gh are stubs in front of the real ones. No network. Run: bash tests/test_lanes_main_rest_reads.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); fx=$(mktemp -d); PORT=$((20000 + RANDOM % 20000)); FAILS=0
export MOCK_SITE="$fx/site" fx; mkdir -p "$MOCK_SITE" "$fx/bin" "$fx/repo/tools" "$fx/repo/.github"
MOCK_THREADS=1 python3 -I "$here/tests/mock_site.py" "$PORT" 2>/dev/null & MOCK=$!
trap 'kill $MOCK 2>/dev/null' EXIT
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc SITE_PURGE=0 SHARD=site-4 GH_TOKEN=lane-token
for _ in $(seq 1 50); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done; echo true > "$MOCK_SITE/live"
far=$(( $(date +%s) + 7200 )); realgit=$(command -v git); export realgit
g() { "$realgit" "$@"; }
g init -q --bare -b main "$fx/origin.git"; g -C "$fx/origin.git" config uploadpack.allowFilter true; g -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true
g init -q -b main "$fx/seed"; mkdir -p "$fx/seed/statements" "$fx/seed/.github"
commit() { g -C "$fx/seed" add -A && g -C "$fx/seed" commit -q --allow-empty -m "$1" && g -C "$fx/seed" push -q "file://$fx/origin.git" main; }
echo "theorem s1 : True" > "$fx/seed/statements/s1.lean"; commit one
cp "$here"/tools/{site_batch.sh,batch_lib.sh,main_sync.py,prooflen.py} "$fx/repo/tools/"
# git: $fx/refuse.<ls|fetch>: that many reads refused; every call logged with its second. gh: main's tip
cat > "$fx/bin/git" <<'P'
#!/usr/bin/env bash
k=""; case " $* " in *" ls-remote "*) k=ls ;; *" fetch "*) k=fetch ;; esac
if [[ -n $k ]]; then
  echo "$k $(date +%s%N)" >> "$fx/reads"; n=$(cat "$fx/refuse.$k" 2>/dev/null || echo 0)
  if (( n > 0 )); then echo $(( n - 1 )) > "$fx/refuse.$k"; echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 128; fi
fi
exec "$realgit" "$@"
P
cat > "$fx/bin/gh" <<'P'
#!/usr/bin/env bash
echo "$*" >> "$fx/gh.log"; [[ ! -e $fx/gh.refuses ]] || exit 1
[[ "$*" == "api repos/o/r/git/ref/heads/main --jq .object.sha" ]] && "$realgit" --git-dir="$fx/origin.git" rev-parse main
P
# sleep: a wait of a minute or more is noted and lasts one second here (never run_grp's own clock)
realsleep=$(command -v sleep); export realsleep
cat > "$fx/bin/sleep" <<'P'
#!/usr/bin/env bash
if [[ ${1:-} =~ ^[0-9]+$ ]] && (( $1 >= 60 )) && [[ $(tr '\0' ' ' < /proc/$PPID/cmdline) != *'command sleep'* ]]; then echo "$1" >> "$fx/waits"; exec "$realsleep" 1; fi
exec "$realsleep" "$@"
P
chmod +x "$fx/bin/git" "$fx/bin/gh" "$fx/bin/sleep"
lane() {  # <the switch's line, - for none>: a new checkout under it
  rm -f "$fx/seed/.github/lanes-main-rest" "$fx/repo/.github/lanes-main-rest"
  [[ $1 == - ]] || echo "$1" | tee "$fx/seed/.github/lanes-main-rest" > "$fx/repo/.github/lanes-main-rest"
  commit switch; n_ws=$(( ${n_ws:-0} + 1 )); ws="$fx/ws$n_ws"
  g clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$ws" 2>/dev/null
}
observe() {  # <ls-remotes refused> <fetches refused>
  local o; o=$(jq -r '.observedAt // empty' "$MOCK_SITE/main.json" 2>/dev/null) && [[ -n $o ]] && while (( $(date +%s) <= $(date -d "$o" +%s) )); do sleep 0.1; done
  echo "$1" > "$fx/refuse.ls"; echo "$2" > "$fx/refuse.fetch"; : > "$fx/reads"; : > "$fx/gh.log"; : > "$fx/waits"
  RC=0; PATH="$fx/bin:$PATH" WS="$ws" BC="$fx/bc" bash "$fx/repo/tools/site_batch.sh" "${3:---main-observe}" > "$fx/out" 2> "$fx/err" || RC=$?
}
tip() { g --git-dir="$fx/origin.git" rev-parse main; }
at() { jq -r .commit "$MOCK_SITE/main.json"; }
old=2026-01-01T00:00:00Z
stand() { jq -nc --arg c "$1" --arg o "$old" '{commit: $c, syncedAt: $o, observedAt: $o, gen: 7, pending: null, pendingAt: null, syncId: null, seq: 0}' > "$MOCK_SITE/main.json"; }
gaps() { awk '$1 == "fetch" || $1 == "ls" { if (p && $2 - p < 950000000) bad = 1; p = $2 } END { exit bad }' "$fx/reads"; }   # (never twice within the wait)

lane "on $far site-4"; observe 0 0 --main-sync; [[ $(at) == "$(tip)" ]] || fail "setup: $(tail -3 "$fx/err")"
stand "$(tip)"; observe 1 0; o=$(date -d "$(jq -r .observedAt "$MOCK_SITE/main.json")" +%s)
(( RC == 0 && $(date +%s) - o >= 60 && $(date +%s) - o < 90 )) && grep -q '(REST): confirmed' "$fx/err" && [[ $(wc -l < "$fx/gh.log") == 1 ]] || fail "tip through REST: exit $RC, $(( $(date +%s) - o )) s: $(cat "$fx/err")"
echo "theorem s2 : True" > "$fx/seed/statements/s2.lean"; commit two; observe 0 1
[[ $RC == 0 && $(at) == "$(tip)" && $(grep -c '^fetch' "$fx/reads") -ge 2 ]] && grep -q 'asked once more after' "$fx/err" || fail "main moved, its fetch refused once: exit $RC: $(cat "$fx/err")"
echo "theorem s3 : True" > "$fx/seed/statements/s3.lean"; commit three; observe 1 0
[[ $RC == 0 && $(at) == "$(tip)" && $(wc -l < "$fx/waits") == 1 ]] && gaps || fail "the tip refused, main moved: exit $RC: $(cat "$fx/err" "$fx/reads")"
echo "theorem s4 : True" > "$fx/seed/statements/s4.lean"; commit four; was=$(at); observe 0 9
[[ $RC == 1 && $(at) == "$was" && $(grep -c '^fetch' "$fx/reads") == 2 ]] || fail "refused twice: exit $RC, $(cat "$fx/reads")"
: > "$fx/gh.refuses"; stand "$(tip)"; observe 1 0; [[ $RC == 1 && $(jq -r .observedAt "$MOCK_SITE/main.json") == "$old" ]] || fail "REST refuses too: exit $RC"; rm "$fx/gh.refuses"
SITE_MAIN_OBSERVE_SECONDS=60 observe 1 0; [[ $RC == 0 ]] || fail "no time to wait, main unmoved: exit $RC"
stand "$was"; SITE_MAIN_OBSERVE_SECONDS=60 observe 1 0; [[ $RC == 1 && $(at) == "$was" && $(grep -c '^fetch' "$fx/reads") == 0 ]] || fail "no time to wait: Git asked: exit $RC"
echo "ok 1 the look at main: its tip through REST, its fetch once more after GitHub's wait, nothing sent on no answer"

for line in - "on $far site-5" "on 1000000000 site-4" "on $far batch" "on $far site-5 batch"; do
  lane "$line"; stand "$(tip)"; observe 1 0; [[ $RC == 1 && ! -s $fx/gh.log && $(jq -r .observedAt "$MOCK_SITE/main.json") == "$old" ]] || fail "switch [$line], the tip: exit $RC"
  stand "$was"; observe 0 1; [[ $RC == 1 && $(grep -c '^fetch' "$fx/reads") == 1 && $(at) == "$was" ]] || fail "switch [$line], the fetch: exit $RC, $(cat "$fx/reads")"
done
echo "ok 2 off, for another lane or expired: one try, as before"

# a checkout of the claim's tip: checkout_tip and the landing's cut, alone
eval "$(sed -n '/^checkout_tip() {/,/^}/p; /^lmr_on() {/,/^}/p; /^lmr_off() {/p; /^lmr_cut() {/p' "$here/tools/site_batch.sh")"
source "$here/tools/batch_lib.sh"
lane "on $far site-4"; WS=$ws; ROOT="$fx/repo"; BC="$fx/co"; SPLIT=""; G=(git -C "$WS"); TIP=$(tip); deadline=0; export BATCH_MAIN_REF=refs/remotes/origin/main; type -P gh > /dev/null || PATH="$PATH:$fx/bin"
log() { :; }; sleep() { waits+=("$1"); }
git_read() { tries_made=$(( tries_made + 1 )); if (( left > 0 )); then left=$(( left - 1 )); echo "$why" >&2; return 128; fi; }
co() { left=$1; why=$2; waits=(); tries_made=0; RC=0; checkout_tip 2> /dev/null || RC=$?; }
r429="fatal: unable to access 'x': The requested URL returned error: 429"
co 2 "$r429"; (( RC == 0 && ${#waits[@]} == 2 && waits[0] >= 60 && waits[0] <= 90 && waits[1] >= 120 && waits[1] <= 180 )) || fail "checkout refused twice: exit $RC, ${waits[*]}"
co 9 "$r429"; (( RC == 1 && tries_made == 3 )) || fail "checkout refused for good: exit $RC, $tries_made tries"
co 2 "fatal: early EOF"; [[ $RC == 0 && "${waits[*]}" == "10 20" ]] || fail "checkout, another failure: ${waits[*]}"
deadline=$(( $(date +%s) + 30 )); co 1 "$r429"; (( RC == 1 && tries_made == 1 )) || fail "checkout, no time to wait: exit $RC"; deadline=0
SHARD=site-3; co 2 "$r429"; [[ $RC == 0 && "${waits[*]}" == "10 20" ]] || fail "checkout, another lane: ${waits[*]}"; SHARD=site-4
echo "ok 3 a checkout refused with a 429 is tried again after GitHub's wait, any other failure as before"
cut() { LMR_WAIT=$1 LMR_MISS=$2; lmr_cut; }
LMR_TIP=x; export GIT_OBJECT_DIRECTORY="$fx/none"; got="$(cut 0 0)"; [[ $got == 90 && $LMR_TIP == x && -n $GIT_OBJECT_DIRECTORY ]] || fail "cut, main read through REST just before: $got"
unset GIT_OBJECT_DIRECTORY; LMR_TIP=""
[[ $(cut 0 0) == 90 && $(cut 1 0) == 0 && $(cut 2 0) == 0 && $(cut 0 1) == 0 && $(SHARD=site-3 cut 0 0) == 0 ]] || fail "cut: $(cut 0 0) $(cut 1 0) $(cut 2 0) $(cut 0 1)"
echo "ok 4 a Git read is cut sooner only while REST can stand in for it"
(( ! FAILS )) || { echo "test_lanes_main_rest_reads: $FAILS failed" >&2; exit 1; }
echo "test_lanes_main_rest_reads: ok"
