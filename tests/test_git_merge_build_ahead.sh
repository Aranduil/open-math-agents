#!/usr/bin/env bash
# .github/merger-build-ahead (tools/thin_heads.sh build_ahead): the leader reads and builds its group before the turn, and
# the same commits land. The local GitHub of tests/test_api_objects.sh (Git over HTTP, "gh" for REST) and its requests.
set -euo pipefail
tests=$(cd "$(dirname "$0")" && pwd)
source <(sed '/^# GitHub answers Git: nothing is asked through REST/,$d' "$tests/test_api_objects.sh")
declare -F lead landed clean history > /dev/null || { echo "test_git_merge_build_ahead: test_api_objects.sh has changed" >&2; exit 1; }
die() { echo "test_git_merge_build_ahead: $1" >&2; tail -n 25 "$fixture"/ws/merger_out.txt "$fixture"/*.log "$fixture"/*.err "$fixture/ticks" >&2 2>/dev/null || :; exit 1; }
control=$ws/base/.github/merger-build-ahead
on() { echo "use $(( $(date +%s) + 3600 ))" > "$control"; rm -f "$fixture/ticks"; }
passes() { for _ in $(seq 600); do [[ -e $fixture/ticks ]] && (( $(grep -c '^#gmbuildaheadn ' "$fixture/ticks") >= $1 )) && return 0; sleep 0.1; done; return 1; }
ahead() { local n; n=$(awk '$1 == "gmlead" { exit } $1 == "#gmbuildaheadn" { printf "%s ", $2 }' "$fixture/ticks"); echo ${n}; }   # what each pass left built
under_lock() { awk '$1 == "gmlead" { turn = 1 } turn && ($1 == "gmthinfetch" || $1 == "gmghfetch" || $1 == "gmrestmain" || $1 == "gmrestheads") { n++ } END { print n + 0 }' "$fixture/ticks"; }
line() { grep 'group commit' "$fixture/gm.err" | tail -n 1; }
says() { [[ $(line) == *" $1 "* ]] || die "$2: not '$1': $(line)"; }
heads() { local n c=0 want=""; for n in "$@"; do want+="$(seed rev-parse "pr$n") "; done   # what landed, in this order
  [[ $(origin log --first-parent --reverse --format=%P -"$#" main | awk '{ printf "%s ", $2 }') == "$want" ]] || die "not in the order $*"; }
answered() {  # $1 pull request, $2 its one answer (no request is answered twice, and none is left)
  local -a found; found=("$Q"/res/*."$1"."$waiter"); [[ ${#found[@]} == 1 && $(cat "${found[0]}") == $2* && -z $(ls "$Q/req" | grep "\.$1\.$waiter\$") ]] || die "#$1: $(cat "${found[@]}" 2>/dev/null), not $2"; }

# Off (no file, "off", past its time, anything else): nothing is built before the turn, the group of today.
wanted=""
for what in - off "use $(( $(date +%s) - 5 ))" "use $(( $(date +%s) + 3600 )) x"; do
  restart; rm -f "$control" "$fixture/ticks"; [[ $what == - ]] || echo "$what" > "$control"
  due=9 lead 1 "2 3 4 5" 6 || die "off ($what): the group did not land"
  landed "$three" 1 2 3 4 5 6; clean; says prebuilt=0 "off ($what)"
  ! grep -q gmbuildahead "$fixture/ticks" || die "off ($what): built ahead"
  [[ -n $wanted ]] || wanted=$(history "$three"); [[ $(history "$three") == "$wanted" ]] || die "off ($what): other commits"
done
ahead_is() { ( cd "$ws/work_2"; export GITHUB_WORKSPACE="$ws" OMA_WRITER_SPACING="${2:-1}"; source "$here/tools/thin_heads.sh"; THIN=${1:-1}; build_ahead_on && echo on || echo off ); }
soon=$(( $(date +%s) + 3600 ))
for what in "use $soon=on" "use $(( soon - 7200 ))=off" "use $soon x=off" "on=off" "use=off" "=off" "Use $soon=off" "off=off"; do
  printf '%s\n' "${what%=*}" > "$control"; [[ $(ahead_is) == "${what##*=}" ]] || die "'${what%=*}' is read as $(ahead_is)"
done
on; [[ $(ahead_is 0)$(ahead_is 1 0) == offoff ]] || die "on without thin heads, or without writer spacing"

# On, Git answers: all is read and built before the turn, nothing but the live refs is read under the lock. Same commits.
restart; on; due=30 lead 1 "2 3 4 5" 6 || die "on: the group did not land"
landed "$three" 1 2 3 4 5 6; clean; says prebuilt=6 on
[[ $(history "$three") == "$wanted" ]] || die "on: not the commits of today"
[[ $(under_lock) == 0 && ! -s $fixture/rest.log && ! -e $ws/git-refused-at ]] || die "on: read under the lock, or through REST"
# Git refuses: the same through REST, asked no more than under the lock (19 calls, tests/test_api_objects.sh).
restart; refuse; on; due=40 lead 1 "2 3 4 5" 6 || die "REST: the group did not land"
landed "$three" 1 2 3 4 5 6; clean; says prebuilt=6 REST; [[ $(line) == *" ahead=rest:6 "* && $(under_lock) == 0 ]] || die "REST: read under the lock"
[[ $(history "$three") == "$wanted" && $(count . rest.log) == 19 && $(count '^refused' server.log) == 1 ]] || die "REST: $(count . rest.log) calls"
# The early turn of a full group is taken when it opens, with the chain built.
restart; on; early=20 MERGER_EARLY_MIN_GROUP=5 lead 1 "2 3 4 5" || die "early: the group did not land"
landed "$three" 1 2 3 4 5; clean; says prebuilt=5 early; [[ $(line) =~ ordinary-early=[1-9] ]] || die "early: the plain turn: $(line)"

# Main moves while the leader waits: all are built again on it, before the turn. A request that came meanwhile is added.
restart; on; ( passes 1; origin update-ref refs/heads/main "$moved"; request 7 - ) & mover=$!
due=36 lead 1 "2 3 4 5" || die "moved: the group did not land"; wait "$mover"
landed "$moved" 1 2 3 4 5 7; clean; says prebuilt=6 moved; [[ $(ahead) == "5 6"* && $(under_lock) == 0 ]] || die "moved: $(ahead)"
# It moves after the last pass: the chain is left, the group is read and built under the lock as today.
restart; on; ( passes 1; origin update-ref refs/heads/main "$moved" ) & mover=$!
due=16 lead 1 "2 3 4 5" || die "moved late: the group did not land"; wait "$mover"
landed "$moved" 1 2 3 4 5; clean; says prebuilt=0 "moved late"

# Late arrivals. After the last pass: read and built at the turn, on the chain.
restart; on; ( passes 1; request 7 -; request 8 "$ws/base_3/.git" ) & mover=$!
due=16 lead 1 "2 3 4 5" || die "late: the group did not land"; wait "$mover"
landed "$three" 1 2 3 4 5 7 8; clean; says prebuilt=5 late; [[ $(line) == *" requests=7" ]] || die "late: $(line)"
heads 2 3 4 5 1 7 8
# One whose request is older than those already built takes its place: the chain is kept up to there only.
restart; on; ( passes 1; request 7 -; r=$(ls "$Q/req" | grep '\.7\.'); older=$(ls "$Q/req" | grep '\.4\.'); older=${older%%.*}
  mv "$Q/req/.hd.$r" "$Q/req/.hd.$(( older - 1 )).${r#*.}"; mv "$Q/req/$r" "$Q/req/$(( older - 1 )).${r#*.}" ) & mover=$!
due=30 lead 1 "2 3 4 5" || die "older: the group did not land"; wait "$mover"
landed "$three" 1 2 3 4 5 7; clean; says prebuilt=6 older; heads 2 3 7 4 5 1

# A head that changes on GitHub after it was read and built: its request alone goes back, the old head does not land.
restart; on; ( passes 1; origin update-ref refs/pull/4/head "$(seed rev-parse pr9)" ) & mover=$!
due=16 lead 1 "2 3 4 5" 6 || die "changed: the group did not land"; wait "$mover"
landed "$three" 1 2 3 5 6; clean; says prebuilt=2 changed; answered 4 DEFER; heads 2 3 5 6 1
! origin merge-base --is-ancestor "$(seed rev-parse pr4)" main || die "changed: the old head landed"
# A request whose row changes after it was built (another title): its own words land.
restart; on; ( passes 1; r=$(ls "$Q/req" | grep '\.5\.'); awk -F '\t' -v OFS='\t' -v t="$(printf 'new title' | base64 -w0)" '{ $6 = t; print }' "$Q/req/$r" > "$fixture/row"; mv "$fixture/row" "$Q/req/$r" ) & mover=$!
due=16 lead 1 "2 3 4 5" 6 || die "row: the group did not land"; wait "$mover"
landed "$three" 1 2 3 4 5 6; clean; says prebuilt=3 row; [[ $(origin log --first-parent --format=%s main~2 -1) == 'new title' ]] || die "row: the old title landed"
# A worker that stops takes its request with it.
restart; on; ( passes 1; rm "$Q"/req/*.3."$waiter" ) & mover=$!
due=16 lead 1 "2 3 4 5" 6 || die "gone: the group did not land"; wait "$mover"
landed "$three" 1 2 4 5 6; clean; says prebuilt=1 gone
# A head that nobody gives ends the chain: the others are built at the turn, it alone stays out.
restart; refuse; on; echo "nohead:$(seed rev-parse pr4)" > "$fixture/say"; due=28 lead 1 "2 3 4 5" 6 || die "unread: the group did not land"
landed "$three" 1 2 3 5 6; clean; says prebuilt=2 unread
# Refused with little time left: Git is asked once, nothing is noted and REST not asked before the turn.
restart; refuse; on; due=16 lead 1 "2 3 4 5" 6 || die "short: the group did not land"
landed "$three" 1 2 3 4 5 6; clean; says prebuilt=0 short
[[ $(awk '$1 == "gmlead" { exit } $1 == "gmrestheads" || $1 == "gmrestmain"' "$fixture/ticks" | wc -l) == 0 ]] || die "short: REST was asked before the turn"
# A file that came on main meanwhile: already there, as at the turn.
restart; on; put "$(path 5)" 'theorem p5 : True := trivial'; seed add -A; seed commit -qm '[site] p5'; there=$(seed rev-parse HEAD); publish "$there:refs/heads/main"; seed reset -q --hard "$moved"
due=20 lead 1 "2 3 4 5" 6 || die "on main: the group did not land"
landed "$there" 1 2 3 4 6; clean; says prebuilt=6 "on main"; answered 5 RULE

# GitHub refuses the push (429): the chain is given up and the group read and built anew, as today. Each lands once.
export MERGER_THROTTLE_PAUSE=1
restart; on; echo 1 > "$fixture/refuse.git-receive-pack"; due=16 lead 1 "2 3 4 5" 6 || die "refused: the group did not land"
landed "$three" 1 2 3 4 5 6; clean; says prebuilt=0 refused; [[ $(count '^refused-git-receive-pack' server.log) == 1 ]] || die "refused: not once"
for n in 2 3 4 5 6; do answered "$n" OK; done
# Refused for good: nothing lands, and the clock and the requests are left as with the switch off.
for how in off on; do
  restart; rm -f "$control"; [[ $how == off ]] || on
  echo 999 > "$fixture/refuse.git-receive-pack"; rc=0; due=16 lead 1 "2 3 4 5" 6 || rc=$?
  [[ $(origin rev-parse main) == "$three" ]] || die "refused for good, $how: it landed"
  left="$rc|$(count '^refused-git-receive-pack' server.log)|$(cut -f1 "$Q"/res/* | sort | uniq -c | tr -s ' \n' ' ')|$(ls "$Q/req" | grep -c "\.$waiter\$" || :)|$(( $(< "$fixture/clock") > $(date +%s) ))"
  if [[ $how == off ]]; then off=$left; else [[ $left == "$off" ]] || die "refused for good: $left with it, $off without"; fi
done
# Another writer moves main during the push: refused, then built on the new main. Its commit stays, each lands once.
restart; on; cat > "$fixture/origin.git/hooks/pre-receive" <<SH
#!/bin/sh
[ -e "$fixture/raced" ] || { touch "$fixture/raced"; unset GIT_QUARANTINE_PATH; git update-ref refs/heads/main $moved; }
SH
chmod +x "$fixture/origin.git/hooks/pre-receive"
due=16 lead 1 "2 3 4 5" 6 || die "race: the group did not land"
[[ -e $fixture/raced ]] || die "race: none"; landed "$moved" 1 2 3 4 5 6; clean; says prebuilt=0 race
for n in 2 3 4 5 6; do answered "$n" OK; done
echo "test_git_merge_build_ahead: ok"
