#!/usr/bin/env bash
# tools/lane_rest.sh lane_checkout when a file it needs is not here and nobody gives it: git's checkout that asks for
# nothing is not started (28 Dec: about 40 minutes each time, git going through main's whole history to say no), the one
# with a time limit is. With every file here, or LANE_CHECKOUT_DIRECT=0: as before.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
fail() { echo "FAIL: $*" >&2; exit 1; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t REAL_GIT LOG=$T/log
REAL_GIT=$(command -v git); mkdir "$T/bin"
cat > "$T/bin/git" <<'STUB'
#!/usr/bin/env bash
[[ " $* " != *" checkout "* ]] || echo "$([[ ${GIT_NO_LAZY_FETCH:-} == 1 ]] && echo asks-nothing || echo asks)" >> "$LOG"
exec "$REAL_GIT" "$@"
STUB
chmod +x "$T/bin/git"
git init -q --bare -b main "$T/o"; git --git-dir="$T/o" config uploadpack.allowFilter true; git --git-dir="$T/o" config uploadpack.allowAnySHA1InWant true
git init -q -b main "$T/seed"; mkdir "$T/seed/statements"
echo a > "$T/seed/statements/a.lean"; git -C "$T/seed" add -A; git -C "$T/seed" commit -qm a
echo b > "$T/seed/statements/b.lean"; git -C "$T/seed" add -A; git -C "$T/seed" commit -qm b; git -C "$T/seed" push -q "$T/o" main
ROOT=$here REPO=o/r; WS=$T/ws; export WS
set -uo pipefail
source "$here/tools/lane_rest.sh"
git_read() { "$@"; }
lane_rest_on() { return 0; }
lane_api() { return 1; }        # REST gives nothing
clone() { rm -rf "$WS"; git clone -q --filter=blob:none --no-checkout "file://$T/o" "$WS"; git -C "$WS" checkout -q main~1; to=$(git -C "$WS" rev-parse main); lane_notes; : > "$LOG"; }
export PATH="$T/bin:$PATH"

clone; git -C "$WS" config remote.origin.url "file://$T/refused"
if lane_checkout "$to" "$to" 2>/dev/null; then fail "a file nobody gave: checked out all the same"; fi
[[ $(sort -u "$LOG") == asks ]] || fail "a file not here: the checkouts were: $(xargs < "$LOG")"

# (GitHub answers again by then: the one with a limit reads it)
clone; lane_blobs() { cat > /dev/null; return 1; }
lane_checkout "$to" "$to" || fail "GitHub answering: not checked out"
[[ $(cat "$WS/statements/b.lean") == b && $(sort -u "$LOG") == asks ]] || fail "GitHub answering: $(xargs < "$LOG")"

clone; LANE_CHECKOUT_DIRECT=0 lane_checkout "$to" "$to" || fail "switch off: not checked out"
[[ $(head -n 1 "$LOG") == asks-nothing ]] || fail "switch off: $(xargs < "$LOG")"

source "$here/tools/lane_rest.sh"; lane_rest_on() { return 0; }
clone; lane_checkout "$to" "$to" || fail "every file here: not checked out"
[[ $(cat "$WS/statements/b.lean") == b && $(xargs < "$LOG") == asks-nothing ]] || fail "every file here: $(xargs < "$LOG")"
echo ok
