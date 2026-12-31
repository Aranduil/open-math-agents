#!/usr/bin/env bash
# .github/read_tree.sh sparse with READ_LIST=1: the commit's folders made again from the list of main's files (the artifact
# check-source, .github/check_source.py) and GitHub's comparison, no Git read; and the Git reads as before when any part is
# wrong. Offline, a few seconds: a local HTTP server for the REST API and for the raw host. Needs git, curl, python3.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); script=$here/.github/read_tree.sh
T=$(mktemp -d); trap 'kill "${server:-}" 2>/dev/null || true; rm -rf "${T:?}"' EXIT
fail() { echo "FAIL $*"; [[ ! -s $T/out ]] || sed 's/^/  | /' "$T/out"; exit 1; }
real=$(command -v git)
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t TZ=UTC

# old: main when the artifact was saved; main: later, with a file changed, one added and one removed; merge: a pull request's.
"$real" init -q -b main "$T/seed"; cd "$T/seed"
mkdir -p proofs/a statements reductions tools/sub data .github lib content/physics
echo p > proofs/a/p.lean; echo s > statements/s.lean; echo r > reductions/r.lean; echo t > tools/t.sh; chmod +x tools/t.sh; ln -s t.sh tools/link
echo u > tools/sub/u; echo d > data/d; echo w > .github/w.yml; echo l > lib/l.ts; echo e > "lib/é 1.ts"; echo c > content/physics/c; echo x > gone; cp "$here/.github/check_source.py" .github/
commit() { "$real" add -A; "$real" commit -qm "$1"; "$real" rev-parse HEAD; }
old=$(commit old)
echo t2 > tools/t.sh; echo s2 > statements/s2.lean; rm gone; main=$(commit main)
"$real" checkout -q -b pr; echo l2 > lib/l2.ts; commit pr > /dev/null
"$real" checkout -q main; "$real" merge -q --no-ff -m merge pr; merge=$("$real" rev-parse HEAD)
"$real" checkout -q -b x "$main"; echo run > lib/run.sh; chmod +x lib/run.sh; exec_=$(commit "a new program: the comparison gives no mode")
mkdir -p "$T/srv/o"; "$real" clone -q --bare "$T/seed" "$T/srv/o/r"
"$real" -C "$T/srv/o/r" config uploadpack.allowFilter true; "$real" -C "$T/srv/o/r" config uploadpack.allowAnySHA1InWant true

# git: counts each fetch and refuses the first $REFUSE of them; sleep: does not wait.
mkdir "$T/bin"
cat > "$T/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "* ]]; then
  echo "\$*" >> "$T/fetches"
  if (( \$(wc -l < "$T/fetches") <= \${REFUSE:-0} )); then echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 128; fi
fi
exec "$real" "\$@"
EOF
printf '#!/usr/bin/env bash\n' > "$T/bin/sleep"; chmod +x "$T/bin/git" "$T/bin/sleep"

cat > "$T/server.py" <<'EOF'
import hashlib, http.server, io, json, subprocess, sys, tarfile, zipfile
git, repo, old, token, d = sys.argv[1:]
run = lambda *a: subprocess.run([git, "-C", repo, *a], check=True, capture_output=True).stdout
def artifact(bad, made={}):
    if bad in made: return made[bad]  # the same bytes for the listing's digest and the download, whatever second each is asked in
    files = {p: h.split()[::2] for r in run("ls-tree", "-r", "-z", old).decode().split("\0") if r for h, p in [r.split("\t")]}
    if bad == "list": files.pop("lib/l.ts")
    out = io.BytesIO(); z = io.BytesIO()
    with tarfile.open(fileobj=out, mode="w:gz") as t:
        def add(n, b): m = tarfile.TarInfo(n); m.size = len(b); t.addfile(m, io.BytesIO(b))
        for p in files:
            if p.startswith(("tools/", "data/")) and p != "tools/link": add(p, run("cat-file", "blob", files[p][1]) if bad != "bytes" else b"wrong")
        add("index.json", json.dumps({"commit": old, "files": files}).encode())
    with zipfile.ZipFile(z, "w") as f: f.writestr("check-source.tar.gz", out.getvalue())
    made[bad] = z.getvalue(); return made[bad]
class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def answer(self, code, body=b""):
        if not isinstance(body, bytes): body = json.dumps(body).encode()
        self.send_response(code); self.send_header("Content-Length", str(len(body))); self.end_headers(); self.wfile.write(body)
    def do_GET(self):
        bad = open(d + "/bad").read(); path, _, query = self.path.partition("?"); auth = self.headers.get("Authorization")
        open(d + "/log", "a").write(self.path + "\n")
        if path.startswith("/raw/"):
            if auth: open(d + "/leak", "w").write(auth)
            sha, _, name = path[9:].partition("/")
            import urllib.parse
            return self.answer(404) if bad == "raw" else self.answer(200, run("cat-file", "blob", sha + ":" + urllib.parse.unquote(name)))
        if auth != "Bearer " + token: return self.answer(401)
        path = path.removeprefix("/repos/o/r/"); last = path.rpartition("/")[2]
        run_ = {"id": 7, "event": "schedule", "head_branch": "main", "conclusion": "success", "head_repository": {"id": 1}, "repository": {"id": 1}, "path": ".github/workflows/check-source.yml@main"}
        if path == "contents/.github/check_source.py" and query == "ref=main": return self.answer(200, run("cat-file", "blob", old + ":.github/check_source.py"))
        if path == "actions/artifacts":
            if bad == "rights": return self.answer(422)
            z = artifact(bad); row = {"id": 9, "name": "check-source", "expired": False, "created_at": "2026-12-30T00:00:00Z", "digest": "sha256:" + hashlib.sha256(z).hexdigest(),
                "workflow_run": {"id": 7, "head_branch": "main", "head_repository_id": 1, "repository_id": 1}}
            return self.answer(200, {"total_count": 1, "artifacts": [row]})
        if path == "actions/runs/7": return self.answer(200, run_)
        if path == "actions/artifacts/9/zip": return self.answer(200, artifact(bad))
        if path.startswith("git/commits/"):
            head, message = run("cat-file", "commit", last).decode().split("\n\n", 1); j = {"parents": [], "message": message.rstrip("\n"), "verification": {"payload": None, "signature": None}}
            import time
            for line in head.split("\n"):
                k, _, v = line.partition(" ")
                if k == "tree": j["tree"] = {"sha": v}
                elif k == "parent": j["parents"].append({"sha": v})
                else:
                    who, at, _ = v.rsplit(" ", 2); name, mail = who[:-1].split(" <"); j[k] = {"name": name, "email": mail, "date": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(int(at)))}
            return self.answer(200, j)
        if path.startswith("compare/"):
            a, b = last.split("..."); files = []
            for r in run("diff-tree", "-r", "--no-renames", a, b).decode().splitlines():
                h, name = r.split("\t"); _, _, _, new, s = h.split(); files.append({"filename": name, "status": {"A": "added", "D": "removed", "M": "modified"}[s], "sha": new})
            return self.answer(200, {"status": "ahead", "commits": [{"sha": b, "parents": []}], "files": files, "base_commit": {"sha": a}})
        self.answer(404)
s = http.server.ThreadingHTTPServer(("localhost", 0), H); open(d + "/port", "w").write(str(s.server_port)); s.serve_forever()
EOF
export GH_TOKEN=secret-token-of-the-job
: > "$T/bad"; python3 -I "$T/server.py" "$real" "$T/srv/o/r" "$old" "$GH_TOKEN" "$T" & server=$!
for _ in $(seq 100); do [[ -s $T/port ]] && break; command sleep 0.1; done
export GITHUB_API_URL=http://localhost:$(cat "$T/port") OMA_RAW_URL=http://localhost:$(cat "$T/port")/raw GITHUB_SERVER_URL="file://$T/srv" GITHUB_REPOSITORY=o/r GITHUB_SHA=$main

run() { # <dir> <what is wrong> <arguments of sparse>: in a new folder
  rm -rf "${T:?}/$1" "$T/log"; mkdir "$T/$1"; : > "$T/fetches"; : > "$T/log"; echo -n "$2" > "$T/bad"
  ( cd "$T/$1" && shift 2 && PATH="$T/bin:$PATH" bash "$script" sparse "$@" ) > "$T/out" 2>&1
}
fetches() { wc -l < "$T/fetches"; }
state() { # what the steps after it see
  ( cd "$T/$1"; "$real" rev-parse HEAD; "$real" for-each-ref; cat .git/shallow .git/info/sparse-checkout; "$real" ls-files -s -t; "$real" ls-tree -r -t HEAD; "$real" config --local -l | sort
    "$real" --no-lazy-fetch cat-file --batch-all-objects --batch-check | sort; "$real" --no-lazy-fetch status --porcelain; find . -path ./.git -prune -o -type f -printf '%m %P\n' -exec cat {} \; ) 2> /dev/null
}
few=$'/*\n!/*/\n/tools/\n/content/physics/\n' most=$'/*\n!/proofs/\n!/statements/\n!/reductions/\n'

# 1. The same repository and files as the two Git reads give, without one: main, and a pull request's merge.
for c in "$main" "$merge"; do for p in "$few" "$most"; do
  PATTERNS=$p run git "" "$c" || fail "1: Git"; [[ $(fetches) == 2 && ! -s $T/log ]] || fail "1: READ_LIST unset: $(cat "$T/log")"
  READ_LIST=1 REFUSE=99 PATTERNS=$p run list "" "$c" || fail "1: refused, and not read from the list"
  [[ $(fetches) == 0 ]] || fail "1: $(fetches) Git reads"
  diff <(state git) <(state list) > "$T/out" || fail "1: another state than Git's"
  "$real" -C "$T/list" fsck --connectivity-only > "$T/out" 2>&1 || fail "1: fsck"
done; done
[[ ! -e $T/leak ]] || fail "1: the raw host was given the token"
! grep -rqaF "$GH_TOKEN" "$T/list/.git" || fail "1: the token is on the disk"

# 2. More files than READ_LIST_MOST, or a raw host that gives none: the folders from the list, and one Git read.
READ_LIST=1 READ_LIST_MOST=1 PATTERNS=$most run list "" "$main" || fail "2: many files"
[[ $(fetches) == 1 ]] && ! grep -q '^/raw/' "$T/log" || fail "2: $(fetches) Git reads"
PATTERNS=$most run git "" "$main"; diff <(state git) <(state list) > "$T/out" || fail "2: another state than Git's"
READ_LIST=1 PATTERNS=$most run list raw "$main" && [[ $(fetches) == 1 ]] || fail "2: no raw host: $(fetches) Git reads"
diff <(state git) <(state list) > "$T/out" || fail "2: no raw host: another state than Git's"
READ_LIST=1 PATTERNS=$most run list bytes "$main" && diff <(state git) <(state list) > "$T/out" || fail "2: an artifact with other contents"
# (refused then: only that one is asked again)
READ_LIST=1 READ_LIST_MOST=1 REFUSE=1 PATTERNS=$most run list "" "$main" && [[ $(fetches) == 2 ]] && ! grep -q -e '--depth' "$T/fetches" || fail "2: refused once"

# 3. No right to the artifact, a list that is not main's, a new program (its mode is not in the comparison), two commits: Git, as before.
READ_LIST=1 PATTERNS=$few run list rights "$main" && [[ $(fetches) == 2 ]] || fail "3: rights"
READ_LIST=1 PATTERNS=$few run list list "$main" && [[ $(fetches) == 2 ]] || fail "3: list"
PATTERNS=$few run git "" "$main"; diff <(state git) <(state list) > "$T/out" || fail "3: another state than Git's"
READ_LIST=1 PATTERNS=$few run list "" "$exec_" && [[ $(fetches) == 2 ]] || fail "3: a new program"
READ_LIST=1 PATTERNS=$few run list "" "$merge" 2 && [[ $(fetches) == 2 && ! -s $T/log ]] || fail "3: two commits"
echo "all passed"
