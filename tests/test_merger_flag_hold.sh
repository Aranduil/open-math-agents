#!/usr/bin/env bash
# merger_loop.sh verdict(): a proof that verdict_one.sh held for a flagged statement (content/open_review.json
# "flagged" on main, no proof on main yet) is held again at the same head from the id it saved, without running
# verdict_one.sh (no API call), and goes back to verdict_one.sh once the flag is resolved. Not marked done either way
# while held, like tools/merger_hold.txt.
set -eu -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
source "$root/tools/flagged_hold.sh"
eval "$(sed -n '/^tracked_credit_intent() {/,/^refresh   #/{ /^refresh   #/d; p; }' "$root/tools/merger_loop.sh")"
ROOT="$tmp"; B="$ROOT/base_1"
mkdir -p "$ROOT/done" "$B/tools" "$ROOT/base/content"
git -C "$ROOT/base" init -q -b main
review() { printf '{"flagged": {%s}}\n' "$1" > "$ROOT/base/content/open_review.json"
  git -C "$ROOT/base" add -A; git -C "$ROOT/base" -c user.email=t@e -c user.name=t commit -qm review; }
review '"mo-1": {"reason": "vacuous"}'
# the slot's verdict_one.sh: counts its runs and holds like the real one does for a flagged id
cat > "$B/tools/verdict_one.sh" <<'SH'
echo run >> "$MARK"
case ${HOLD_ID:-} in
  site) touch order_hold.flag; echo 'held: site receipt 42 has this path'; exit 0 ;;
  '') printf '%s\n' 'group commit: 1 merges fetch=1s build=2s push=3s' > git_merge.log; echo 'merged by git' ;;
  *) touch order_hold.flag; echo "held: statement $HOLD_ID is flagged (content/open_review.json on main)" ;;
esac
echo 'Tphases=pr=0 end=0'
SH
export MARK="$ROOT/runs"; : > "$MARK"
sha=$(printf '%040x' 7)
case_run() {  # $1 batch row id, optional $2 dispatch epoch
  mkdir -p "$ROOT/batch/$1"; echo 7 > "$ROOT/batch/$1/pr.txt"; echo '{"verdict":"accepted"}' > "$ROOT/batch/$1/verdict.json"
  touch "$ROOT/done/$1.3"
  verdict "$1" "$sha" 3 "https://example.invalid/run" 0 1 success "batch #7" batch "${@:2}" > "$ROOT/$1.stdout"
}
# first time: verdict_one.sh holds it; the id is saved for this head and the run is not marked done
dispatch_epoch=$(date +%s)
HOLD_ID=mo-1 OMA_ORDER_MODE=observe case_run r1 "$dispatch_epoch"
[[ $(wc -l < "$MARK") -eq 1 && $(cat "$ROOT/flaghold/7.$sha") == mo-1 ]]
[[ ! -e "$ROOT/done/r1.3" && ! -e "$ROOT/done/pr.7.$sha" ]]
grep -q '#7 run r1.3: held: statement mo-1 is flagged, no verdict yet' "$ROOT/vlog.txt"
held_summary=$(cat "$ROOT/r1.stdout")
[[ $held_summary == "#7 run r1.3: "*" head=$sha dispatched_at=$dispatch_epoch verdict_started_at="* ]]
[[ $held_summary =~ verdict_started_at=([0-9]+) && ${BASH_REMATCH[1]} -ge dispatch_epoch ]]
[[ $held_summary == *' order_mode=observe '* &&
   $held_summary == *'Tphases=pr=0 end=0exit 0 held: statement mo-1 is flagged, no verdict yet' ]]
grep -Fq "$held_summary" "$ROOT/vlog.txt"
# next scan: held from the saved id, verdict_one.sh not run
case_run r2
[[ $(wc -l < "$MARK") -eq 1 && ! -e "$ROOT/done/r2.3" ]]
grep -q '#7 run r2.3: held: statement mo-1 is flagged (content/open_review.json on main), no verdict yet' "$ROOT/vlog.txt"
[[ ! -s "$ROOT/r2.stdout" ]]
# a proof of mo-1 on main ends the hold: verdict_one.sh runs again and the head is marked done
mkdir -p "$ROOT/base/proofs"; echo proof > "$ROOT/base/proofs/mo-1.lean"
git -C "$ROOT/base" add -A; git -C "$ROOT/base" -c user.email=t@e -c user.name=t commit -qm proof
case_run r3
[[ $(wc -l < "$MARK") -eq 2 && ! -e "$ROOT/flaghold/7.$sha" && -e "$ROOT/done/pr.7.$sha" ]]
merged_summary=$(cat "$ROOT/r3.stdout")
[[ $merged_summary == *" head=$sha dispatched_at=unknown verdict_started_at="* ]]
[[ $merged_summary == *' order_mode=off group commit: 1 merges fetch=1s build=2s push=3s Tphases=pr=0 end=0exit 0 merged by git' ]]
# a resolved flag (the id left "flagged") ends a saved hold too
git -C "$ROOT/base" rm -q proofs/mo-1.lean; git -C "$ROOT/base" -c user.email=t@e -c user.name=t commit -qm undo
rm -f "$ROOT/done/pr.7.$sha"; echo mo-1 > "$ROOT/flaghold/7.$sha"
review '"mo-2": {}'
case_run r4
[[ $(wc -l < "$MARK") -eq 3 && ! -e "$ROOT/flaghold/7.$sha" && -e "$ROOT/done/pr.7.$sha" ]]
# a saved id that is not a plain id is cleaned to one, never used as a path or pattern
rm -f "$ROOT/done/pr.7.$sha"; printf '../mo-2;rm\n' > "$ROOT/flaghold/7.$sha"
case_run r5
[[ $(wc -l < "$MARK") -eq 4 ]]

# A flag that cleared during preflight must not label a new, unrelated hold.
rm -f "$ROOT/done/pr.7.$sha"; echo mo-1 > "$ROOT/flaghold/7.$sha"
HOLD_ID=site case_run r6
[[ $(wc -l < "$MARK") -eq 5 && ! -e "$ROOT/done/r6.3" && ! -e "$ROOT/done/pr.7.$sha" ]]
[[ ! -e "$ROOT/flaghold/7.$sha" ]]
grep -Eq '^#7 run r6\.3: [0-9]+s .*exit 0 $' "$ROOT/r6.stdout"
rc=0; grep -F 'is flagged' "$ROOT/r6.stdout" >/dev/null || rc=$?
[[ $rc == 1 ]]

# The owner's release list (.github/merger-flag-release on main, tools/flagged_hold.sh flaghold_released_set): one pull
# request, at one head, for one proof, in one repository, while its statement file is the blob the row names. Nothing
# else is released: another head, another pull request (also at the same head), another statement, a caller that does
# not say who it judges (the call form before the list), a list that is not the committed regular file of the commit
# read, or a list with one bad line. Default: no list, no row, nothing released.
commit() { git -C "$ROOT/base" add -A; git -C "$ROOT/base" -c user.email=t@e -c user.name=t commit -qm "$1"; }
ask() { flagged_hold "$1" repo=o/r "pr=$2" "head=$3" "$ROOT/base"; }
held() {  # $1 id, $2 pr, $3 head, then any other arguments in place of these: held, with the usual line
  local out; if (( $# > 3 )); then out=$(flagged_hold "$1" "${@:4}" "$ROOT/base"); else out=$(ask "$@"); fi
  [[ $out == "held: statement $1 is flagged (content/open_review.json on main)" ]] || { echo "not held: $*" >&2; return 1; }
}
free() {  # not held, and nothing printed
  if ask "$@" > "$ROOT/ask.out"; then echo "held: $*" >&2; return 1; fi
  [[ ! -s "$ROOT/ask.out" ]]
}
none() { [[ -z $(flaghold_released_set "$ROOT/base" "$(git -C "$ROOT/base" rev-parse HEAD)" o/r || :) ]]; }
rel="$ROOT/base/.github/merger-flag-release"
sha2=$(printf '%040x' 8)
# (heads and ids that are equal as numbers and differ as strings: a comparison by value would confuse them)
n1=1000000000000000000000000000000000000001; n2=1000000000000000000000000000000000000002
review '"mo-1": {}, "mo-3": {}, "1e3": {}, "1000": {}, "x.R1.H2": {}'
mkdir -p "$ROOT/base/statements" "$ROOT/base/reductions" "$ROOT/base/.github"
echo 'theorem one' > "$ROOT/base/statements/mo-1.lean"; echo 'theorem three' > "$ROOT/base/statements/mo-3.lean"
echo 'theorem same' > "$ROOT/base/statements/1e3.lean"; echo 'theorem same' > "$ROOT/base/statements/1000.lean"
echo 'theorem step' > "$ROOT/base/reductions/x.R1.lean"
commit statements
blob() { git -C "$ROOT/base" rev-parse "HEAD:$1"; }
s1=$(blob statements/mo-1.lean); s3=$(blob statements/mo-3.lean); sn=$(blob statements/1e3.lean); sr=$(blob reductions/x.R1.lean)
row1="o/r 7 $sha proofs/mo-1.lean $s1"
# no list: held, in both call forms, with the same line
held mo-1 7 "$sha"; held mo-1 - - ; none
[[ $(ask mo-1 7 "$sha") == "$(flagged_hold mo-1 "$ROOT/base")" ]]
# the list in the worktree only: main does not have it
printf '%s\n' "$row1" > "$rel"; held mo-1 7 "$sha"; none
# committed, but not as a regular file: executable, then a link to a regular file with the row
chmod +x "$rel"; commit "another mode"; held mo-1 7 "$sha"; none
chmod -x "$rel"; mv "$rel" "$ROOT/base/.github/rows"; ln -s rows "$rel"; commit "a link"; held mo-1 7 "$sha"; none
rm "$rel"; mv "$ROOT/base/.github/rows" "$rel"; commit "the list"
with=$(git -C "$ROOT/base" rev-parse HEAD)
# released: this pull request, this head, this proof
free mo-1 7 "$sha"
[[ $(flaghold_released_set "$ROOT/base" "$with" o/r) == "7 $sha mo-1" ]]
if flagged_hold mo-1 repo=o/r pr=7 "head=$sha" path=proofs/mo-1.lean "$ROOT/base" >/dev/null; then echo "held with its path"; exit 1; fi
held mo-1 7 "$sha2"                       # the same pull request at another head
held mo-1 8 "$sha"                        # another pull request at the same head: the head alone is nobody's filing
held mo-1 8 "$sha2"
held mo-3 7 "$sha"                        # the released pull request, another statement
held mo-1 - - "pr=7" "head=$sha"                                  # no repository given
held mo-1 - - repo=o/x "pr=7" "head=$sha"                         # another repository
held mo-1 - - repo=O/R "pr=7" "head=$sha"                         # (names are compared exactly)
held mo-1 - - repo=o/r "head=$sha"                                # no number
held mo-1 - - repo=o/r "pr=7"                                     # no head
held mo-1 - - repo=o/r repo=o/r "pr=7" "head=$sha"                # an argument given twice
held mo-1 - - repo=o/r "pr=7" "pr=7" "head=$sha"
held mo-1 - - repo=o/r "pr=7" "head=$sha" "head=$sha"
held mo-1 - - repo=o/r "pr=7" "head=$sha" path=proofs/mo-1.lean path=proofs/mo-1.lean
held mo-1 - - repo=o/r "pr=7" "head=$sha" path=proofs/mo-3.lean   # the checked file is not this proof
held mo-1 - - repo=o/r "pr=7" "head=$sha" path=statements/mo-1.lean
held mo-1 - - repo=o/r "pr=07" "head=$sha"                        # not a number as the merger writes it
held mo-1 - - repo=o/r "pr=7 " "head=$sha"
held mo-1 - - repo=o/r "pr=7" "head=${sha/7/A}"
held mo-1 - - repo=o/r "pr=7" "head=${sha:0:39}"
held mo-1 - -                                                     # the call form before the list: never released
# only the commit that is read counts: its parent has no valid list, and a commit that is not given has none
[[ -z $(flaghold_released_set "$ROOT/base" "$(git -C "$ROOT/base" rev-parse HEAD~1)" o/r || :) ]]
if flaghold_released_set "$ROOT/base" "" o/r; then echo "released without a commit"; exit 1; fi
if flaghold_released_set "$ROOT/base" HEAD o/r; then echo "released at a name, not a commit"; exit 1; fi
if flaghold_released_set "$ROOT/base" "$with" ""; then echo "released without a repository"; exit 1; fi
# the merger loop: the saved hold of the released head ends and verdict_one.sh decides it; without the repository's
# name, or at another head, it is held again from the saved id, verdict_one.sh not run
rm -f "$ROOT/done/pr.7.$sha"; echo mo-1 > "$ROOT/flaghold/7.$sha"
case_run r7
[[ $(wc -l < "$MARK") -eq 5 && -e "$ROOT/flaghold/7.$sha" && ! -e "$ROOT/done/pr.7.$sha" ]]
keep=$sha; sha=$sha2; echo mo-1 > "$ROOT/flaghold/7.$sha"
REPO=o/r case_run r8
[[ $(wc -l < "$MARK") -eq 5 && -e "$ROOT/flaghold/7.$sha" && ! -e "$ROOT/done/pr.7.$sha" ]]
rm -f "$ROOT/flaghold/7.$sha" "$ROOT/flaghold/7.$sha.ctx"; sha=$keep
REPO=o/r case_run r9
[[ $(wc -l < "$MARK") -eq 6 && ! -e "$ROOT/flaghold/7.$sha" && -e "$ROOT/done/pr.7.$sha" ]]
# the row names the statement as it was reviewed: changed, not a regular file or gone, the row releases nothing
echo 'theorem one, restated' > "$ROOT/base/statements/mo-1.lean"; commit restated; held mo-1 7 "$sha"; none
echo 'theorem one' > "$ROOT/base/statements/mo-1.lean"; commit back; free mo-1 7 "$sha"
chmod +x "$ROOT/base/statements/mo-1.lean"; commit "statement mode"; held mo-1 7 "$sha"
chmod -x "$ROOT/base/statements/mo-1.lean"; git -C "$ROOT/base" mv statements/mo-1.lean statements/mo-1.txt; commit moved; held mo-1 7 "$sha"
git -C "$ROOT/base" mv statements/mo-1.txt statements/mo-1.lean; commit back; free mo-1 7 "$sha"
printf '%s\n' "o/r 7 $sha proofs/mo-1.lean $s3" > "$rel"; commit "another statement's blob"; held mo-1 7 "$sha"; none
# several rows; a step proof's statement is its reduction (as tools/verdict_one.sh prerequisite_of names it)
printf '# oldest first\n\n%s\n%s\n%s\n' "$row1" "o/r 9 $n1 proofs/1e3.lean $sn" "o/r 12 $sha2 proofs/x.R1.H2.lean $sr" > "$rel"; commit rows
free mo-1 7 "$sha"; free 1e3 9 "$n1"; free x.R1.H2 12 "$sha2"
[[ $(flaghold_released_set "$ROOT/base" "$(git -C "$ROOT/base" rev-parse HEAD)" o/r | wc -l) -eq 3 ]]
held 1000 9 "$n1"                         # "1000" is not "1e3", though their statements are the same blob
held 1e3 9 "$n2"                          # nor is one 40-digit head another
held x.R1.H2 12 "$sha"; held mo-3 12 "$sha2"
eval "$(sed -n '/^prerequisite_of() {/,/^}/p' "$root/tools/verdict_one.sh")"
for PID in mo-1 1e3 x.R1.H2 x.R12.H4 a.b.R3.H1 x.R1.H5 x.R123.H1 .R1.H1 R1.H1 x.R1.H2.H3 "it's"; do
  [[ $(printf 'o/r 5 %s proofs/%s.lean %s\n' "$sha" "$PID" "$s1" | awk -v repo=o/r "$FLAGHOLD_RELEASE_ROWS") == \
     "5 $sha $PID $s1 $(prerequisite_of)" ]] || { echo "statement file of $PID differs from verdict_one.sh"; exit 1; }
done
# ONE bad line voids the whole list: the valid row of #7 releases nothing while it is there
bad() {  # $1 what, $2... the lines after the valid row (printf formats)
  local what=$1 line; shift
  { printf '%s\n' "$row1"; for line in "$@"; do printf "$line"; done; } > "$rel"; commit "bad: $what"
  held mo-1 7 "$sha" || { echo "released by a list with $what"; exit 1; }
  none || { echo "rows listed from a list with $what"; exit 1; }
}
bad "the statement listed twice" "o/r 8 $sha2 proofs/mo-1.lean $s1\n"
bad "the pull request listed twice" "o/r 7 $sha proofs/mo-3.lean $s3\n"
bad "the same row twice" "$row1\n"
bad "a sixth field" "o/r 8 $sha2 proofs/mo-3.lean $s3 extra\n"
bad "a comment after a row" "o/r 8 $sha2 proofs/mo-3.lean $s3 # oldest\n"
bad "no statement blob" "o/r 8 $sha2 proofs/mo-3.lean\n"
bad "no repository" "8 $sha2 proofs/mo-3.lean $s3\n"
bad "the old three fields" "8 $sha2 mo-3\n"
bad "two spaces" "o/r 8  $sha2 proofs/mo-3.lean $s3\n"
bad "a tab" "o/r 8\t$sha2 proofs/mo-3.lean $s3\n"
bad "a trailing space" "o/r 8 $sha2 proofs/mo-3.lean $s3 \n"
bad "a leading space" " o/r 8 $sha2 proofs/mo-3.lean $s3\n"
bad "a carriage return" "o/r 8 $sha2 proofs/mo-3.lean $s3\r\n"
bad "a line of spaces" "  \n"
bad "an indented comment" " # note\n"
bad "a NUL byte" "o/r 8 $sha2 proofs/mo-3.lean $s3\0\n"
bad "a NUL byte before text" "o/r 8 $sha2 proofs/mo-3.lean $s3\0junk\n"
bad "another repository" "o/x 8 $sha2 proofs/mo-3.lean $s3\n"
bad "a number with a leading zero" "o/r 08 $sha2 proofs/mo-3.lean $s3\n"
bad "a number that is too long" "o/r 1234567890 $sha2 proofs/mo-3.lean $s3\n"
bad "a short head" "o/r 8 ${sha2:0:39} proofs/mo-3.lean $s3\n"
bad "a head in capitals" "o/r 8 ${n1/1/A} proofs/mo-3.lean $s3\n"
bad "a short statement blob" "o/r 8 $sha2 proofs/mo-3.lean ${s3:0:39}\n"
bad "a statement path" "o/r 8 $sha2 statements/mo-3.lean $s3\n"
bad "a bare id" "o/r 8 $sha2 mo-3 $s3\n"
bad "a path in a directory" "o/r 8 $sha2 proofs/a/mo-3.lean $s3\n"
bad "a path with other characters" "o/r 8 $sha2 proofs/mo*3.lean $s3\n"
bad "no .lean" "o/r 8 $sha2 proofs/mo-3 $s3\n"
bad "words" "release everything\n"
# (the same row with nothing bad after it: released again, so each list above was refused for its one bad line)
printf '%s\n%s\n' "$row1" "o/r 8 $sha2 proofs/mo-3.lean $s3" > "$rel"; commit "valid again"
free mo-1 7 "$sha"; free mo-3 8 "$sha2"; held mo-3 7 "$sha"; held mo-1 8 "$sha2"; held mo-1 8 "$sha"
# removing the row brings its hold back; so does removing the file; a copy in the worktree changes nothing
printf '# none\n%s\n' "o/r 8 $sha2 proofs/mo-3.lean $s3" > "$rel"; commit "row removed"; held mo-1 7 "$sha"; free mo-3 8 "$sha2"
printf '# none\n\n' > "$rel"; commit "no row"; held mo-1 7 "$sha"; held mo-3 8 "$sha2"; none
[[ $(ask mo-1 7 "$sha") == "$(flagged_hold mo-1 "$ROOT/base")" ]]
flaghold_released_set "$ROOT/base" "$(git -C "$ROOT/base" rev-parse HEAD)" o/r   # (a list without rows is valid, and empty)
git -C "$ROOT/base" rm -q .github/merger-flag-release; commit "no list"; held mo-1 7 "$sha"
mkdir -p "$ROOT/base/.github"; printf '%s\n' "$row1" > "$rel"; held mo-1 7 "$sha"; rm -f "$rel"
git -C "$ROOT/base" cat-file -e "$with:.github/merger-flag-release"   # (an older commit still has the row: not read)
# a directory without git never reads the list: its file changes nothing
mkdir -p "$ROOT/plain/content" "$ROOT/plain/.github" "$ROOT/plain/statements"
printf '{"flagged": {"mo-9": {}}}\n' > "$ROOT/plain/content/open_review.json"; echo 'theorem nine' > "$ROOT/plain/statements/mo-9.lean"
( export GIT_CEILING_DIRECTORIES="$ROOT"
  [[ $(flagged_hold mo-9 repo=o/r pr=7 "head=$sha" "$ROOT/plain") == 'held: statement mo-9 is flagged'* ]]
  printf 'o/r 7 %s proofs/mo-9.lean %s\n' "$sha" "$(git hash-object "$ROOT/plain/statements/mo-9.lean")" > "$ROOT/plain/.github/merger-flag-release"
  [[ $(flagged_hold mo-9 repo=o/r pr=7 "head=$sha" "$ROOT/plain") == 'held: statement mo-9 is flagged'* ]] )
# the repository's own list, when it is there: a regular file that the parser accepts as a whole (one repository)
own="$root/.github/merger-flag-release"
if [[ -e $own || -L $own ]]; then
  [[ -f $own && ! -L $own && ! -x $own ]]
  own_repo=$(LC_ALL=C grep -v -e '^#' -e '^$' "$own" | head -n 1 | cut -d ' ' -f 1) || own_repo=""
  LC_ALL=C tr '\000' '\001' < "$own" | LC_ALL=C awk -v repo="${own_repo:-o/r}" "$FLAGHOLD_RELEASE_ROWS" > "$ROOT/own.rows" ||
    { echo ".github/merger-flag-release is not a valid list: it releases nothing"; exit 1; }
  [[ $(wc -l < "$ROOT/own.rows") -eq $(LC_ALL=C grep -vc -e '^#' -e '^$' "$own" || :) ]]
fi

(
  export RUNNER_TEMP="$ROOT/runner-temp"
  mkdir -p "$RUNNER_TEMP"
  printf '%s\n' '{"flagged":{"community-only":{}}}' > "$ROOT/base/content/community_review.json"
  review '"mo-2":{},"one\ntwo":{}'
  jq() { echo parse >> "$ROOT/flag-parses"; command jq "$@"; }
  [[ $(flagged_hold mo-2 "$ROOT/base") == *'content/open_review.json on main)' ]]
  [[ $(flagged_hold community-only "$ROOT/base") == *'content/community_review.json on main)' ]]
  git -C "$ROOT/base" -c user.email=t@e -c user.name=t commit --allow-empty -qm unrelated
  if flagged_hold two "$ROOT/base"; then echo "matched part of a multiline key"; exit 1; fi
  [[ $(flagged_hold community-only "$ROOT/base") == *'content/community_review.json on main)' ]]
  [[ $(wc -l < "$ROOT/flag-parses") -eq 2 ]]

  mkdir -p "$ROOT/base/proofs"
  echo proof > "$ROOT/base/proofs/community-only.lean"
  [[ $(flagged_hold community-only "$ROOT/base") == *'content/community_review.json on main)' ]]
  review '"new-flag":{}'
  if flagged_hold community-only "$ROOT/base"; then echo "held a committed proof"; exit 1; fi
  if flagged_hold mo-2 "$ROOT/base"; then echo "held a resolved flag"; exit 1; fi
  [[ $(flagged_hold new-flag "$ROOT/base") == *'content/open_review.json on main)' ]]
  touch "$ROOT/unavailable-temp"
  [[ $(RUNNER_TEMP="$ROOT/unavailable-temp" flagged_hold new-flag "$ROOT/base") == *'content/open_review.json on main)' ]]

  export RUNNER_TEMP="$ROOT/parallel-temp"
  flagged_hold new-flag "$ROOT/base" > "$ROOT/flag-a" & first=$!
  flagged_hold new-flag "$ROOT/base" > "$ROOT/flag-b" & second=$!
  wait "$first"; wait "$second"
  cmp "$ROOT/flag-a" "$ROOT/flag-b"
  grep -Fq 'held: statement new-flag' "$ROOT/flag-a"
)
echo 'Verified flagged-statement holds in the merger loop: saved, reused without verdict_one.sh, and released; and the release list: one pull request, head, proof and statement version, or nothing.'
