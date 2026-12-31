#!/usr/bin/env bash
# The group leader merges a finished group with GitHub's REST merge, one by one, while Git pushes are refused
# (tools/rest_merge.sh, tools/rest_merge.py; switch .github/merger-rest-push). The whole of tools/git_merge.sh runs here,
# against a Git origin whose pushes are refused and a small API server on that same origin. No network. The spool, the
# locks and the clock are the test's own.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); SERVER=""
trap '[[ -z $SERVER ]] || kill "$SERVER" 2>/dev/null || :; rm -rf -- "$T"' EXIT
fail() { echo "FAIL: $*" >&2; tail -n 25 "$T"/gm.*.log "$T/ws/merger_out.txt" "$T/calls" >&2 2>/dev/null || :; exit 1; }
real_git=$(command -v git)
gh() { command gh "$@"; }; export -f gh   # (the merger's own is a function too)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t TZ=UTC T real_git
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
O=$T/origin.git
mkdir -p "$T/bin"

# --- GitHub's API, for the few requests made: on the origin itself. $T/fault: what goes wrong, one word a line.
cat > "$T/server.py" <<'P'
import base64, datetime, http.server, json, os, re, subprocess, sys
T, O = os.environ["T"], os.environ["T"] + "/origin.git"
def git(*a, data=None, env=None, ok=True):
    r = subprocess.run([os.environ["real_git"], "--git-dir", O, *a], input=data, capture_output=True, env={**os.environ, **(env or {})})
    if ok and r.returncode: raise ValueError(r.stderr)
    return r.stdout.decode().strip() if ok else r.returncode
def fault(word):
    """Once for each line of $T/fault."""
    try: lines = open(T + "/fault").read().split("\n")
    except OSError: return False
    if word not in lines: return False
    lines.remove(word); open(T + "/fault", "w").write("\n".join(lines)); return True
def stays(word):   # (a line that is not used up)
    try: return word in open(T + "/fault").read().split("\n")
    except OSError: return False
def stamp(p):
    t = datetime.datetime.fromisoformat(p["date"].replace("Z", "+00:00"))
    return f"{p['name']} <{p['email']}> {int(t.timestamp())} +0000"
class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def say(self, code, body):
        data = json.dumps(body).encode()
        self.send_response(code); self.send_header("Content-Length", str(len(data))); self.send_header("X-RateLimit-Remaining", "14000")
        self.end_headers(); self.wfile.write(data)
    def do(self):
        body = json.loads(self.rfile.read(int(self.headers.get("Content-Length") or 0)) or "null")
        token = self.headers.get("Authorization", "").removeprefix("token ")
        path = self.path.removeprefix("/repos/o/r/")
        open(T + "/calls", "a").write(f"{self.command} {path} {token}\n")
        main = git("rev-parse", "refs/heads/main")
        if os.path.exists(T + "/dark"): return self.say(502, {})
        if path == "/graphql" or path == "graphql":
            repo = {"nameWithOwner": "o/r", "main": {"name": "main", "target": {"__typename": "Commit", "oid": main}}}
            for n in sorted(set(re.findall(r"number:(\d+)", body["query"]))):
                head = git("rev-parse", f"refs/pull/{n}/head")
                repo[f"p{n}"] = {"number": int(n), "state": "MERGED" if n in merged else "OPEN", "isDraft": False, "baseRefName": "main", "headRefOid": head,
                                 "headRefName": f"b{n}", "headRef": {"name": f"b{n}", "target": {"__typename": "Commit", "oid": head}}}
            return self.say(200, {"data": {"repository": repo}})
        if self.command == "GET" and path == "git/ref/heads/main":
            if fault("unread"): return self.say(502, {})
            return self.say(200, {"ref": "refs/heads/main", "object": {"type": "commit", "sha": main}})
        if self.command == "GET" and path.startswith("compare/"):
            a, b = path[8:].split("?")[0].split("...")
            c = git("rev-list", "--reverse", f"{a}..{b}").split()
            return self.say(200, {"status": "ahead", "behind_by": 0, "base_commit": {"sha": a}, "total_commits": len(c), "commits": [{"sha": x} for x in c],
                "merge_base_commit": {"sha": a}, "files": changed(a, b)})
        if self.command == "GET" and path.startswith("pulls/"):
            n = path[6:]
            for word in ("other", "proofs/p12.R1.H1.lean", "proofs/p12.lean", "proofs/tw.R2.H1.lean", ".github/land-audit-stop", "-proofs/two.lean"):
                if fault(f"before{n} {word}"): move(at=None if word == "other" else word)
            head, done = git("rev-parse", f"refs/pull/{n}/head"), merged.get(n)
            return self.say(200, {"number": int(n), "state": "closed" if done else "open", "draft": False, "base": {"ref": "main"},
                                  "head": {"sha": head}, "changed_files": 2 if fault("two" + n) else 1, "merged": bool(done), "merge_commit_sha": done,
                                  "mergeable": False if stays("conflict" + n) else None})
        if self.command == "GET" and path.startswith("commits/"):
            if fault("unproven"): return self.say(502, {})
            c = path[8:]
            rows = [r.split("\t") for r in git("diff-tree", "-r", "--raw", "--no-abbrev", f"{c}^1", c).split("\n") if r]
            return self.say(200, {"sha": c, "parents": [{"sha": p} for p in git("log", "-1", "--format=%P", c).split()],
                "author": {"login": "github-actions[bot]"}, "committer": {"login": "web-flow" if git("log", "-1", "--format=%cn", c) == "GitHub" else "github-actions[bot]"},
                "commit": {"message": git("log", "-1", "--format=%B", c), "verification": {"verified": True}},
                "files": [{"filename": r[1], "status": {"A": "added", "M": "modified"}[r[0].split()[4]], "sha": r[0].split()[3]} for r in rows]})
        if self.command == "PUT" and path.startswith("pulls/") and path.endswith("/merge"):
            n = path[6:-6]
            head = git("rev-parse", f"refs/pull/{n}/head")
            if token != "job": return self.say(500, {})
            if fault("limit"): return self.say(403, {"message": "You have exceeded a secondary rate limit."})
            if fault("denied" + n): return self.say(403, {"message": "Resource not accessible by integration"})
            if stays("conflict" + n) or fault("notyet" + n): return self.say(405, {"message": "Pull Request is not mergeable"})
            if fault("modified" + n): return self.say(409, {"message": "Head branch was modified. Review and try the merge again."})
            if fault("lost" + n): return self.say(502, {})
            if fault("base"): return self.say(405, {"message": "Base branch was modified. Review and try the merge again."})
            if fault("same" + n): move(n); main = git("rev-parse", "refs/heads/main")
            if fault("race"): move(); main = git("rev-parse", "refs/heads/main")
            if body["sha"] != head: return self.say(409, {"message": "Head branch was modified. Review and try the merge again."})
            if n in merged: return self.say(405, {"message": "Pull Request is not mergeable"})
            if fault("lostbefore"): return self.say(502, {})
            if fault("other"):   # another writer lands the same head as its own commit, and our answer is lost
                c = git("commit-tree", git("merge-tree", "--write-tree", main, head).split("\n")[0], "-p", main, "-p", head, "-m", "[batch] x (#99)")
                git("update-ref", "refs/heads/main", c, main); merged[n] = c
                return self.say(502, {})
            env = {"GIT_COMMITTER_NAME": "GitHub", "GIT_COMMITTER_EMAIL": "noreply@github.com", "GIT_AUTHOR_NAME": "github-actions[bot]"}
            tree = git("merge-tree", "--write-tree", main, head).split("\n")[0]
            c = git("commit-tree", tree, "-p", main, "-p", head, "-m", body["commit_title"] + "\n\n" + body["commit_message"], env=env)
            git("update-ref", "refs/heads/main", c, main); merged[n] = c
            if fault("lostafter"): return self.say(502, {})
            return self.say(200, {"sha": c, "merged": True, "message": "Pull Request successfully merged"})
        # The Git calls: an object that is not here, or a main that is not an ancestor, is refused.
        if path.startswith("git/") and self.command in ("POST", "PATCH"):
            if token != "job": return self.say(500, {})
            here = lambda *oids: all(git("cat-file", "-e", oid, ok=False) == 0 for oid in oids)
            if fault("gitlimit"): return self.say(403, {"message": "You have exceeded a secondary rate limit."})
        if self.command == "POST" and path == "git/trees":
            if fault("treelost"): return self.say(502, {})
            if not here(body["base_tree"], *(e["sha"] for e in body["tree"])): return self.say(422, {"message": "tree.sha is not a valid blob"})
            env = {"GIT_INDEX_FILE": f"{T}/tree.index"}
            git("read-tree", body["base_tree"], env=env)
            for e in body["tree"]: git("update-index", "--add", "--cacheinfo", f"{e['mode']},{e['sha']},{e['path']}", env=env)
            return self.say(201, {"sha": git("write-tree", env=env)})
        if self.command == "POST" and path == "git/commits":
            if fault("commitlost"): return self.say(502, {})
            if not here(body["tree"], *body["parents"]): return self.say(422, {"message": "Parent does not exist"})
            if any(stays("oldhead" + n) and git("rev-parse", f"refs/pull/{n}/head") in body["parents"] for n in ("11", "12", "13", "14")):
                return self.say(403, {"message": "Resource not accessible by integration"})
            text = "".join([f"tree {body['tree']}\n", *(f"parent {p}\n" for p in body["parents"]), f"author {stamp(body['author'])}\n",
                            f"committer {stamp(body['committer'])}\n\n", body["message"], "\n" if fault("newline") else ""])
            return self.say(201, {"sha": git("hash-object", "-t", "commit", "-w", "--stdin", data=text.encode())})
        if self.command == "PATCH" and path == "git/refs/heads/main":
            assert body["force"] is False
            if fault("refdenied"): return self.say(403, {"message": "Resource not accessible by integration"})
            if fault("reflost"): return self.say(502, {})
            if fault("reflock"): move(); return self.say(422, {"message": "Reference cannot be updated"})
            if fault("refrace"): move(); main = git("rev-parse", "refs/heads/main")
            if git("merge-base", "--is-ancestor", main, body["sha"], ok=False): return self.say(422, {"message": "Update is not a fast forward"})
            git("update-ref", "refs/heads/main", body["sha"], main)
            for n in ("11", "12", "13", "14", "15"):
                if git("merge-base", "--is-ancestor", f"refs/pull/{n}/head", "refs/heads/main", ok=False) == 0:
                    merged[n] = next(c.split()[0] for c in git("log", "--first-parent", "--format=%H %P", "main").split("\n") if git("rev-parse", f"refs/pull/{n}/head") in c.split()[2:])
            if fault("refunder"): move(); return self.say(502, {})
            if fault("refdark"): open(T + "/dark", "w").close(); return self.say(502, {})
            if fault("refhalf"): return self.say(502, {})
            return self.say(200, {"ref": "refs/heads/main", "object": {"type": "commit", "sha": body["sha"]}})
        if path == "/reset": merged.clear(); return self.say(200, {})
        self.say(404, {})
    do_GET = do_POST = do_PUT = do_PATCH = do
merged = {}
def changed(a, b):
    rows = [r.split("\t") for r in git("diff-tree", "-r", "--raw", "--no-abbrev", a, b).split("\n") if r]
    return [{"filename": r[1], "status": {"A": "added", "M": "modified", "D": "removed"}[r[0].split()[4]], "sha": r[0].split()[3]} for r in rows]
def move(same=None, at=None):
    """Another writer's landing on main."""
    env = {"GIT_INDEX_FILE": T + "/move.index"}
    n = str(len(git("rev-list", "main").split()))
    git("read-tree", "main", env=env)
    blob = git("hash-object", "-w", "--stdin", data=n.encode())
    path = f"proofs/other{n}.lean"
    if same: blob, path = git("rev-parse", f"refs/pull/{same}/head:proofs/p{same}.lean"), f"proofs/p{same}.lean"
    if at and at[0] == "-": git("update-index", "--index-info", data=f"0 {'0' * 40}\t{at[1:]}\n".encode(), env=env)
    else: git("update-index", "--add", "--cacheinfo", f"100644,{blob},{at or path}", env=env)
    c = git("commit-tree", git("write-tree", env=env), "-p", "main", "-m", "[site] 1 files (claim c1)")
    git("update-ref", "refs/heads/main", c)
s = http.server.HTTPServer(("127.0.0.1", 0), H)
open(T + "/port.tmp", "w").write(str(s.server_port)); os.rename(T + "/port.tmp", T + "/port")
s.serve_forever()
P
# --- gh api, as much of it as is used.
cat > "$T/bin/gh" <<'P'
#!/usr/bin/env python3
import http.client, os, subprocess, sys
a = sys.argv[1:]
assert a.pop(0) == "api"
method, body, show, path, query = "GET", None, False, None, None
while a:
    x = a.pop(0)
    if x == "-i": show = True
    elif x == "--hostname": assert a.pop(0) == "github.com"
    elif x == "-X": method = a.pop(0)
    elif x == "--input": assert a.pop(0) == "-"; body = sys.stdin.buffer.read(); method = "POST" if method == "GET" else method
    elif x == "--jq": query = a.pop(0)
    elif x.startswith("-"): sys.exit(1)
    else: path = x
c = http.client.HTTPConnection("127.0.0.1", int(open(os.environ["T"] + "/port").read()))
c.request(method, "/" + path, body, {"Authorization": "token " + os.environ.get("GH_TOKEN", "")})
r = c.getresponse(); data = r.read()
if query and r.status < 300: data = subprocess.run(["jq", "-r", query], input=data, stdout=subprocess.PIPE).stdout
if show:
    print(f"HTTP/2.0 {r.status} x"); [print(f"{k}: {v}") for k, v in r.getheaders()]; print()
sys.stdout.flush(); sys.stdout.buffer.write(data)
if r.status >= 300: print(f"gh: secret-looking words (HTTP {r.status})", file=sys.stderr); sys.exit(1)
P
# --- Git: every push is refused ($T/push: how), and the origin has GitHub's name.
cat > "$T/bin/git" <<'P'
#!/usr/bin/env bash
[[ ! -e $T/dark || " $* " != *" ls-remote "* && " $* " != *" fetch "* ]] || exit 128
[[ $* != "-C base remote get-url origin" ]] || { echo https://github.com/o/r; exit; }
for a in "$@"; do [[ $a == push ]] || continue
  read -r how < "$T/push"; echo "$how" >> "$T/pushes"
  case $how in
    once) echo real > "$T/push"; echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 128 ;;
    429) echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 128 ;;
    late) "$real_git" "$@" > /dev/null 2>&1; echo "fatal: the remote end hung up unexpectedly" >&2; exit 128 ;;
    refs) echo " ! [remote rejected] main -> main (fatal error in commit_refs)" >&2; exit 1 ;;
    site) c=$("$real_git" -c user.name=t -c user.email=t@t --git-dir="$T/origin.git" commit-tree 'main^{tree}' -p main -m "[site] 1 files (claim c1)")
      "$real_git" --git-dir="$T/origin.git" update-ref refs/heads/main "$c"
      echo " ! [remote rejected] main -> main (fatal error in commit_refs)" >&2; exit 1 ;;
    rule) echo " ! [remote rejected] main (repository rule violations found)" >&2; exit 1 ;;
  esac; done
exec "$real_git" "$@"
P
chmod +x "$T/bin/gh" "$T/bin/git"
python3 "$T/server.py" & SERVER=$!
for _ in {1..50}; do [[ -s $T/port ]] && break; sleep 0.1; done

# --- main, four pull requests from an older main, and four worker slots.
git init -q --bare -b main "$O"; git init -q -b main "$T/seed"; cd "$T/seed"
mkdir -p tools .github data proofs reductions
for f in merger_spacing.sh verify_writer_head.py group_commits.py prooflen.py proved_ahead.py api_objects.py rest_merge.sh rest_merge.py api_land.py; do
  [[ ! -e $here/tools/$f ]] || cp "$here/tools/$f" tools/; done
echo '{"pairs": []}' > data/twins.json; echo 180 > .github/merger-push-gap; echo on > .github/merger-api-refs
echo "use 56 4102444800" > .github/merger-group-build   # (groups of four: tools/group_commits.py, as on the merger)
printf 'theorem t15 : True := by\n  have h : True := trivial\n  have k : True := h\n  exact k\n' > proofs/p15.lean   # (what pr15 replaces)
echo base > proofs/base.lean; echo x > reductions/x.lean
git add -A; git commit -qm base; old=$(git rev-parse HEAD)
echo two > proofs/two.lean; git add -A; git commit -qm two; START=$(git rev-parse HEAD)
git push -q "$O" main
for n in 11 12 13 14 15; do
  git checkout -q -b "pr$n" "$old"; echo "theorem t$n : True := trivial" > "proofs/p$n.lean"
  git add -A; git commit -qm "p$n"; git push -q "$O" "HEAD:refs/pull/$n/head"
done
cd "$T"
# (its own spool and locks: another run on this machine is not touched)
mkdir -p "$T/own/tools" "$T/own/data"; cp "$T/seed/data/twins.json" "$T/own/data/"; cp "$here/tools/proved_ahead.py" "$T/own/tools/"
sed "s#/tmp/oma-#$T/oma-#g" "$here/tools/git_merge.sh" > "$T/own/tools/git_merge.sh"

setup() {  # $1 the push's answer, $2 the switch's line, then faults
  git --git-dir="$O" update-ref refs/heads/main "$START"; GH_TOKEN=x "$T/bin/gh" api reset > /dev/null
  for n in 11 12 13 14 15; do git --git-dir="$O" update-ref "refs/pull/$n/head" "$(git -C seed rev-parse "pr$n")"; done
  rm -rf "$T/ws" "$T"/gm.*.log "$T"/oma-* "$T"/out.*; mkdir -p "$T/ws"
  git clone -q "$O" "$T/ws/base"
  [[ -z $2 ]] || printf '%s\n' "$2" > "$T/ws/base/.github/merger-rest-push"
  [[ -z ${LAND:-} ]] || printf '%s\n' "$LAND" > "$T/ws/base/.github/merger-api-land"
  : > "$T/ws/merger_out.txt"; : > "$T/calls"; : > "$T/pushes"; echo "$1" > "$T/push"; printf '%s\n' "${@:3}" > "$T/fault"
  echo $(( $(date +%s) - 1000 )) > "$T/clock"
}
far=4102444800
run() {  # the pull requests, a worker each, together; results in rc.<n> and out.<n>
  local n pids=(); began=$(date +%s)
  exec 5> "$T/oma-git-merge-main.lock"; flock 5   # (the group waits here until all are in the spool)
  for n in "$@"; do
    mkdir -p "$T/ws/work_$n"; [[ -e $T/ws/work_$n/base ]] || git clone -q "$O" "$T/ws/work_$n/base"
    # (no wait between two merges, but where the pace is what is tested)
    [[ -z ${TWINS:-} ]] || cp "$T/seed/data/twins.json" "$T/ws/work_$n/base/data/"
    [[ -n ${PACE:-} ]] || sed -i 's#^    space = 60 / .*#    space = 0#' "$T/ws/work_$n/base/tools/rest_merge.py"
    ( cd "$T/ws/work_$n" && exec 5>&- && rc=0 && env -u GIT_AUTHOR_NAME -u GIT_AUTHOR_EMAIL -u GIT_COMMITTER_NAME -u GIT_COMMITTER_EMAIL PATH="$T/bin:$PATH" GITHUB_WORKSPACE="$T/ws" OMA_WRITER_SPACING=1 MERGER_EARLY_MIN_GROUP=1 \
        MERGER_THROTTLE_PAUSE=0 MERGER_THROTTLE_RETRIES=1 OMA_REST_MERGE_PAUSE=0 OMA_WRITER_CLOCK="$T/clock" OMA_VERDICT_T0="$(date +%s)" \
        OMA_CATALOGUE_PIN="$([[ ${PIN:-} != "$n" ]] || echo "content/physics/problems/x.json=$(printf 'a%.0s' {1..40})")" \
        GH_TOKEN=app GH_TOKEN_BASE=job GH_BIN="$T/bin/gh" OMA_CREDIT_INTENT="$T/ws/intent.$n" OMA_LOCAL_NEGOTIATE=0 \
        REPO=o/r PR="$n" HEAD_SHA="$(git -C "$T/seed" rev-parse "pr$n")" FPATH="proofs/p$n.lean" MODE="$([[ $n == 15 ]] && echo replace || echo new)" TITLE="Proof é $n" \
        timeout "${LIMIT:-100}" bash "$T/own/tools/git_merge.sh" > "$T/out.$n" 2> "$T/gm.$n.log" || rc=$?; echo "$rc" > "$T/rc.$n" ) & pids+=($!)
    # (its request is in the spool before the next worker starts: the group has the order given here, however busy the machine is)
    for _ in {1..300}; do
      [[ -z $(find "$T/oma-merge-spool/req" -type f \( -name "[0-9]*.$n.*" -o -name ".[0-9]*.$n.*.pin" \) 2>/dev/null) ]] && kill -0 "$!" 2>/dev/null || break
      sleep 0.1
    done
  done
  flock -u 5; exec 5>&-
  wait "${pids[@]}"
}
puts() { grep -c '^PUT' "$T/calls" || :; }
landed() {  # each once, as its own commit: two parents, the second its head, its one file, and the commit its worker names
  local n c
  for n in "$@"; do
    c=$(git --git-dir="$O" log --first-parent --format='%H %P %cn %s' main | grep " (#$n)\$") || fail "$what: #$n is not on main"
    [[ $(wc -l <<< "$c") == 1 ]] || fail "$what: #$n is there twice"
    read -r c _ second name _ <<< "$c"
    [[ $second == "$(git -C seed rev-parse "pr$n")" && $name == GitHub &&
       $(git --git-dir="$O" diff-tree -r --name-status "$c^1" "$c") == $'A\tproofs/p'$n.lean ]] || fail "$what: #$n's commit"
    [[ $(cat "rc.$n") == 0 && $(cat "out.$n") == "$c" ]] || fail "$what: #$n's worker said $(cat "rc.$n") $(cat "out.$n")"
  done
}
nothing() { [[ $(git --git-dir="$O" rev-parse main) == "$START" ]] || fail "$what: main moved"; }
quiet() { ! grep -rqE 'secret-looking|\bjob\b|token app|exceeded' "$T"/gm.*.log "$T/ws/merger_out.txt" || fail "$what: GitHub's words or a token in a log"; }
again() { echo $(( $(date +%s) - 1000 )) > "$T/clock"; rm -f "$T"/clock.*; rm -rf "$T"/ws/work_*; : > "$T/calls"; : > "$T/pushes"; }

for how in 429 refs; do
  what="refused push ($how)"; setup $how "on $far 8"; run 11 12 13 14; landed 11 12 13 14; quiet
  [[ $(puts) == 4 && $(wc -l < pushes) == 1 ]] || fail "$what: calls"
  ! grep '^PUT' calls | grep -qv ' job$' || fail "$what: merged with the App's token"
done
echo "ok 1 a group whose Git push is refused is merged one by one: each once, each worker with its own commit"

what="the next group"; setup 429 "on $far 8"; run 11 12; landed 11 12; again; run 13 14; landed 11 12 13 14
[[ ! -s pushes && $(puts) == 2 ]] || fail "$what: Git was asked first"
echo "ok 2 the next group goes through REST at once"

what="ref failure while a site lane moved main"; setup site "on $far 8"; run 11 12 13; landed 11 12 13
[[ $(puts) == 3 && $(wc -l < pushes) == 1 ]] && grep -q 'kind=commit-refs main=moved' ws/merger_out.txt || fail "$what"
echo "ok 2b the same when another writer moved main during the failed push: the next turn goes through REST"

for line in "" off on "on 1600000000" "use $far" "on $far 0" "on $far 9" "on $far 2 x" "on $far"$'\n'"off" "ON $far"; do
  what="switch '$line'"; setup 429 "$line"; run 11
  nothing; [[ $(cat rc.11) == 3 && $(puts) == 0 ]] || fail "$what"
done
what="a rule's refusal"; setup rule "on $far 8"; run 11 12; nothing; [[ $(puts) == 0 ]] || fail "$what: went on through REST"
echo "ok 3 off without a valid switch, and after a refusal by a rule: today's answer, no merge"

what="secondary limit"; setup 429 "on $far 8" limit; run 11 12 13; nothing; quiet
[[ $(puts) == 1 && $(cat ws/rest-merge-stopped) == "on $far 8" ]] || fail "$what: asked again"
again; run 11 12; nothing; [[ $(puts) == 0 ]] || fail "$what: asked again by the next group"
echo "on $far 1" > ws/base/.github/merger-rest-push; again; run 11; landed 11
echo "ok 4 the first limit stops it until the switch is written anew"

what="lost answer, merged"; setup 429 "on $far 8" lostafter; run 11 12 13; landed 11 12 13; [[ $(puts) == 3 ]] || fail "$what: sent again"
what="lost answer, not merged"; setup 429 "on $far 8" lostbefore; run 11 12 13
[[ $(puts) == 3 && $(cat rc.1[123] | sort | tr -d '\n') == 003 ]] || fail "$what: $(cat rc.1[123])"
echo "ok 5 a lost answer is looked for on the pull request, not sent again"

what="base modified"; setup 429 "on $far 8" base; run 11 12; landed 11 12; [[ $(puts) == 3 ]] || fail "$what"
what="main moves under a merge"; setup 429 "on $far 8" race; run 11 12 13; landed 11 12 13; [[ $(puts) == 3 ]] || fail "$what"
grep -q 'end=moved merged=1' ws/merger_out.txt || fail "$what: the series went on on an unchecked main"
echo "ok 6 main moved: the series ends, the others are built and checked again on the new main"

what="one pull request refused"; setup 429 "on $far 8" denied12; LIMIT=20 run 11 12 13; landed 11 13
[[ -e ws/rest-merge-refused/12.$(git -C seed rev-parse pr12) && $(grep -c '^PUT pulls/12' calls) == 1 ]] || fail "$what"
what="refused ones do not stay in front"; setup 429 "on $far 8" denied11 denied12 denied13; run 11 12 13 14; landed 14
[[ $(cat rc.1[123] | sort -u) == 3 && ! -e ws/rest-merge-wait ]] || fail "$what: $(cat rc.1[123])"
again; run 11 12 13; [[ $(puts) == 0 && ! -s pushes && $(cat rc.1[123] | sort -u) == 3 ]] || fail "$what: asked again"
what="two files"; setup 429 "on $far 8" two12; run 11 12 13; landed 11 13; [[ $(cat rc.12) == 3 && $(puts) == 2 ]] || fail "$what"
echo "ok 7 a pull request that GitHub refuses, or that has another file, stays out; the others land"

what="unproven"; setup 429 "on $far 8" unproven unproven unproven unproven unproven unproven; run 11
[[ $(cat rc.11) == 3 ]] || fail "$what: credited unread"
# its next review: the closed pull request, the saved intent, one credit line
later() (  # $1: the pull request
  set +e; cd "$T"; eval "$(sed -n '/^recover_late_credit() {/,/^}/p' "$here/tools/verdict_one.sh")"
  gh() { GH_TOKEN=app "$T/bin/gh" "$@"; }; export -f gh; export PATH="$T/bin:$PATH" REPO=o/r PR=$1 HEAD_SHA; HEAD_SHA=$(git -C seed rev-parse "pr$1")
  : > fault; credit_intent=$T/ws/intent.$1 CREDIT_RETRY_FILE=$T/credit_retry; rm -f credit_retry; gh api "repos/o/r/pulls/$1" > pr.json; recover_late_credit
)
later 11
[[ $(cat credit_retry) == "11 $(git -C seed rev-parse pr11) $(git --git-dir="$O" rev-parse main)" ]] || fail "$what: not credited later"
echo "ok 8 a merge that could not be read again is credited by the next review, once"

what="the same file landed first"; setup 429 "on $far 8" same11; run 11 12; landed 12
[[ $(cat rc.11) == 3 && ! -s out.11 ]] && grep -q 'end=moved merged=0 back=1 kept=1' ws/merger_out.txt || fail "$what: credited"
( set +e; cd "$T"; eval "$(sed -n '/^recover_late_credit() {/,/^}/p' "$here/tools/verdict_one.sh")"
  gh() { GH_TOKEN=app "$T/bin/gh" "$@"; }; export -f gh; export PATH="$T/bin:$PATH" REPO=o/r PR=11 HEAD_SHA; HEAD_SHA=$(git -C seed rev-parse pr11)
  credit_intent=$T/ws/intent.11 CREDIT_RETRY_FILE=$T/credit_retry; rm -f credit_retry; gh api repos/o/r/pulls/11 > pr.json; recover_late_credit )
[[ ! -e credit_retry ]] || fail "$what: credited by the next review"
echo "ok 8b an empty merge (the same file landed first) gives no credit, now or later"

what="the same head as another writer's commit"; setup 429 "on $far 8" other; run 11 12; landed 12
[[ $(cat rc.11) != 0 && ! -s out.11 ]] && grep -q 'end=moved merged=0 back=1 kept=1' ws/merger_out.txt || fail "$what: #11's worker said $(cat rc.11) $(cat out.11)"
echo "ok 8d a head that another writer landed as its own commit is not credited as this pull request's merge"

what="a pinned request in the group"; setup 429 "on $far 8"; PIN=13 LIMIT=25 run 11 12 13; landed 11 12
! grep -q 'syntax error' gm.*.log && [[ $(puts) == 2 && $(cat rc.13) != 0 ]] || fail "$what"
echo "ok 8e a pinned request waits for Git, the others are merged and their leader ends as it should"

what="with merger-api-merge on"; setup 429 "on $far 8"; echo "use 60 $far" > ws/base/.github/merger-api-merge; run 11; nothing; [[ $(puts) == 0 ]] || fail "$what"
echo "ok 8c never beside the switch merger-api-merge"

what="the pace"; setup 429 "on $far 8"; PACE=1 run 11 12 13; landed 11 12 13
(( $(cat ws/rest-merge-last) - began >= 14 )) || fail "$what: three merges in $(( $(cat ws/rest-merge-last) - began )) s"
echo "ok 9 no more merges a minute than the switch says"

# --- .github/merger-rest-goes-on: another writer's landing does not end the series
goes() { setup 429 "on $far 8" "${@:2}"; printf -- "$1" > ws/base/.github/merger-rest-goes-on; }
series() { [[ $(grep -m1 -o 'end=[a-z]* merged=[0-9]*' ws/merger_out.txt) == "$1" ]] || fail "$what: the first series said $(grep -m1 'end=' ws/merger_out.txt)"; }
what="landings before and under the merges"; goes 'on 0\n' "before11 other" "before13 other" race; run 11 12 13 14; landed 11 12 13 14; quiet
series "end=done merged=4"; [[ $(puts) == 4 && $(git --git-dir="$O" log --format=%s main | grep -c '^\[site\]') == 3 ]] || fail "$what"
echo "ok 10 with merger-rest-goes-on a series goes on over other writers' landings"
for line in '' 'off\n' 'on 61\n' 'on 5 x\n' 'on\noff\n'; do
  what="goes-on '$line'"; goes "$line" "before12 other"; run 11 12 13; landed 11 12 13; series "end=moved merged=1"
done
for path in .github/land-audit-stop -proofs/two.lean; do
  what="a landing of $path"; goes 'on 0\n' "before12 $path"; run 11 12 13; landed 11 12 13; series "end=moved merged=1"
done
echo "ok 11 without it, and over a removed file or a file outside the proofs, the series ends"
what="a step of the same problem"; goes 'on 0\n' "before11 proofs/p12.R1.H1.lean"; run 11 12 13; landed 11 12 13; series "end=done merged=2"
what="the twin's step"; sed -i 's/\[\]/[["tw", "p12"]]/' "$T/seed/data/twins.json"
goes 'on 0\n' "before11 proofs/tw.R2.H1.lean"; TWINS=1 run 11 12 13; landed 11 12 13; series "end=done merged=2"
what="the same file from another writer"; goes 'on 0\n' "before11 proofs/p12.lean"; run 11 12 13; landed 11 13
series "end=done merged=2"; [[ $(cat rc.12) != 0 && ! -s out.12 ]] && ! grep -q '^PUT pulls/12' calls || fail "$what: asked for #12"
echo "ok 12 a pull request of a problem that the landing touched is built and checked again first"
what="the lanes' time"; goes 'on 4\n'; OMA_REST_MERGE_LANES=0 run 11 12; landed 11 12
(( $(cat ws/rest-merge-last) - began >= 8 )) || fail "$what: main was not left alone"
echo "ok 13 main is left to the lanes for the seconds given"

# --- a slot is for a pull request that REST can merge, and one bad answer does not end the work
ended() { grep -m1 -o 'end=[a-z]* merged=[0-9]* back=[0-9]* kept=[0-9]*' ws/merger_out.txt; }
note15=rest-merge-git-only/15.$(git -C seed rev-parse pr15)
what="a replacement in the group"; setup 429 "on $far 8"; LIMIT=60 run 11 12 15; landed 11 12
[[ $(ended) == "end=done merged=2 back=1 kept=0" && $(cat rc.15) == 3 && -e ws/$note15 ]] || fail "$what: $(ended), rc $(cat rc.15)"
! grep -q 'pulls/15' calls && [[ $(git --git-dir="$O" rev-parse main:proofs/p15.lean) == "$(git -C seed rev-parse main:proofs/p15.lean)" ]] || fail "$what: merged by REST"
what="a replacement alone"; setup 429 "on $far 8"; LIMIT=20 run 15; nothing; [[ -s pushes && ! -e ws/$note15 && $(puts) == 0 ]] || fail "$what: its push was not tried"
echo "ok 14 a replacement gives its place back at once, noted for the queue; alone, it still asks for a push"

for word in notyet modified; do
  what="refused once ($word)"; setup 429 "on $far 8" "${word}12"; run 11 12 13; landed 11 12 13
  [[ $(puts) == 4 && $(ended) == "end=done merged=3 back=0 kept=0" && ! -e ws/rest-merge-refused ]] || fail "$what: $(puts) merges asked, $(ended)"
done
what="a real conflict"; setup 429 "on $far 8" conflict12; run 11 12 13; landed 11 13
[[ $(puts) == 3 && $(cat rc.12) == 3 && -e ws/rest-merge-refused/12.$(git -C seed rev-parse pr12) ]] || fail "$what: $(puts) merges asked"
grep -q 'answers=200:2,405:1$' gm.*.log || fail "$what: GitHub's answers are not counted"
echo "ok 15 a pull request refused while GitHub works it out is asked once more, one with a conflict is not"

what="main unread before one merge"; setup 429 "on $far 8"; printf 'unread\n%.0s' {1..5} > fault; run 11 12 13; landed 11 12 13
[[ $(ended) == "end=done merged=2 back=0 kept=1" && $(puts) == 3 && ! -e ws/rest-merge-wait ]] || fail "$what: $(ended)"
what="main never read"; setup 429 "on $far 8"; printf 'unread\n%.0s' {1..99} > fault; LIMIT=60 run 11 12 13 14; nothing
[[ $(puts) == 0 && $(ended) == "end=wait merged=0 "* && -e ws/rest-merge-wait ]] || fail "$what: $(ended)"
echo "ok 16 an unread main leaves one request its turn, three in a row end the series; nothing is sent on it"

what="one merge not proven"; setup 429 "on $far 8" unproven unproven unproven unproven unproven; run 11 12 13; landed 12 13
[[ $(cat rc.11) == 3 && ! -s out.11 && $(ended) == "end=moved merged=0 back=1 kept=2" && ! -e ws/rest-merge-wait ]] || fail "$what: $(ended)"
what="three lost answers after a merge"; setup 429 "on $far 8" lost12 lost13 lost14; run 11 12 13 14; landed 11
[[ $(ended) == "end=wait merged=1 back=3 kept=0" && ! -e ws/rest-merge-wait ]] || fail "$what: $(ended)"
what="three lost answers and no merge"; setup 429 "on $far 8" lost11 lost12 lost13; LIMIT=20 run 11 12 13 14
[[ $(ended) == "end=wait merged=0 back=3 kept=1" && -e ws/rest-merge-wait ]] || fail "$what: $(ended)"
echo "ok 17 the five minutes' pause is for a series that merged nothing"

# --- the whole group in one update of main (tools/api_land.py, switch .github/merger-api-land)
LAND="on $far"
whole() { grep -o 'whole group: [a-z-]*' ws/merger_out.txt | cut -c14- | tr '\n' ' '; }
made() { yes "$(( $(date +%s) - 60 ))" | head -n "$1" > ws/content-calls || :; echo "$(( $(date +%s) - 3700 ))" >> ws/content-calls; }   # (and one that is over)
calls_made() { awk -v t="$(( $(date +%s) - 3600 ))" '$1 > t' ws/content-calls | wc -l; }
sent() { grep -c "^$1 .* job$" calls || :; }
pulls() { git --git-dir="$O" log --first-parent --format=%s "$START..main" | grep -oE '#[0-9]+' | sort | tr -d '#\n'; }
credited() { for n in "$@"; do   # (its own commit, with its head as second parent, on main)
    [[ $(cat "rc.$n") == 0 ]] && c=$(tail -n1 "out.$n") && [[ $c =~ ^[0-9a-f]{40}$ && $(git --git-dir="$O" rev-parse "$c^2") == "$(git -C seed rev-parse "pr$n")" ]] &&
      git --git-dir="$O" merge-base --is-ancestor "$c" main || fail "$what: #$n has no commit of its own on main"; done; }

what="a group with a replacement"; setup 429 "on $far 8"; run 11 12 13 15; credited 11 12 13 15
[[ $(whole) == "landed " && $(pulls) == 11121315 && $(puts) == 0 && $(wc -l < pushes) == 1 && $(sent POST) == 8 && $(sent PATCH) == 1 ]] || fail "$what: $(whole) $(pulls)"
[[ $(git --git-dir="$O" log -1 --format='%an %cn' main) == "github-actions[bot] github-actions[bot]" && ! -e ws/rest-merge-git-only ]] || fail "$what: not the commits of a push"
[[ $(git --git-dir="$O" rev-parse main:proofs/p15.lean) == "$(git -C seed rev-parse pr15:proofs/p15.lean)" ]] || fail "$what: the shorter proof is not on main"
grep -q 'api-land' gm.*.log || fail "$what: not named in the group's line"
what="the next group"; again; run 14; credited 14; [[ $(whole) == "landed landed " && ! -s pushes ]] || fail "$what: a push first"
what="a push without an answer, and no switch for the merges one by one"; setup refs ""; run 11 12 15; credited 11 12 15
[[ $(whole) == "landed " && $(pulls) == 111215 && $(wc -l < pushes) == 1 ]] || fail "$what: $(whole)"
echo "ok 18 a refused group, replacements too, lands with one update of main, with the very commits of the push; the next one at once"

for line in "" off "on" "on 1" "on $far 8" "$(printf 'on %s\nx' "$far")"; do
  what="switch '$line'"; LAND=$line setup 429 "on $far 8"; run 11 12; [[ -z $(whole) && $(sent POST) == 0 && $(sent PATCH) == 0 && $(puts) == 2 ]] || fail "$what: used"
done
what="budget low"; setup 429 "on $far 8"; : > ws/budget_low; LIMIT=20 run 11 12; [[ -z $(whole) && $(sent POST) == 0 ]] || fail "$what: used"
what="the hour's calls"; setup 429 "on $far 8"; made 436; run 11 12; landed 11 12; [[ $(calls_made) == 438 ]] || fail "$what: $(calls_made) counted"
[[ $(whole) == "limit " && $(sent POST) == 0 && $(puts) == 2 && ! -e ws/api-land-stopped && -e ws/api-land-wait ]] || fail "$what: $(whole)"
what="the last call of the hour"; LAND="" setup 429 "on $far 8"; made 479; LIMIT=20 run 11 12; landed 11
[[ $(puts) == 1 && $(calls_made) == 480 && ! -e ws/rest-merge-stopped ]] || fail "$what: $(puts) merges asked"
what="calls asked again are counted"; setup 429 "on $far 8" treelost commitlost; run 11 12; credited 11 12; [[ $(calls_made) == 7 ]] || fail "$what: $(calls_made)"
what="nothing left for a call asked again"; setup 429 "" treelost; made 435; OMA_CONTENT_HOUR=436 LIMIT=20 run 11 12; nothing
[[ $(whole) == "limit "* && $(sent PATCH) == 0 && ! -e ws/api-land-stopped ]] || fail "$what: $(whole)"
echo "ok 19 off without a valid switch, with a low budget or once the hour's calls are made: one by one"

what="another id"; setup 429 "on $far 8" newline; run 11 12 13; landed 11 12 13
[[ $(whole) == "stop " && $(sent PATCH) == 0 && $(puts) == 3 && $(cat ws/api-land-stopped) == "$LAND" ]] || fail "$what: $(whole)"
what="main may not be updated"; setup 429 "on $far 8" refdenied; run 11 12; landed 11 12
[[ $(whole) == "stop " && $(sent PATCH) == 1 && $(puts) == 2 && -e ws/api-land-stopped ]] || fail "$what: $(whole)"
what="a limit"; setup 429 "on $far 8" gitlimit; LIMIT=20 run 11 12; nothing
[[ $(whole) == "limit " && $(sent PATCH) == 0 && $(puts) == 0 && -e ws/api-land-stopped && ! -e ws/rest-merge-stopped ]] || fail "$what: $(whole)"
what="a head that GitHub refuses"; setup 429 "on $far 8" oldhead12; run 11 12 15; credited 11 15
[[ $(whole) == "refused landed " && $(sent PATCH) == 1 && $(puts) == 0 && $(cat rc.12) == 3 && $(cat ws/rest-merge-refused/12.$(git -C seed rev-parse pr12)) == api && ! -e ws/api-land-stopped ]] || fail "$what: $(whole)"
again; echo oldhead13 > fault; run 13 14; credited 14
[[ $(whole) == "refused landed refused landed " && $(cat rc.13) == 3 && ! -e ws/api-land-stopped ]] || fail "$what: another one after a landing: $(whole)"
what="two refused in a row"; setup 429 "on $far 8" oldhead12 oldhead13; run 11 12 13 14; landed 11 13 14
[[ $(whole) == "refused refused " && $(sent PATCH) == 0 && $(cat rc.12) == 3 && $(cat ws/api-land-stopped) == "$LAND" && -z $(ls ws/rest-merge-refused) ]] || fail "$what: $(whole)"
what="the same, a push is all that is left"; setup once "" oldhead12 oldhead13; run 11 12 13 14; credited 11 13 14
[[ $(whole) == "refused refused " && $(wc -l < pushes) == 2 && $(puts) == 0 && $(cat rc.12) == 3 ]] || fail "$what: $(whole)"
echo "ok 20 another id, a refusal or a limit: main is not touched; a refused pull request goes back alone, two in a row stop the route"

what="calls without an answer"; setup 429 "on $far 8" treelost commitlost commitlost; run 11 12; credited 11 12; [[ $(whole) == "landed " && $(sent POST) == 7 ]] || fail "$what: $(whole) $(sent POST)"
what="no answer at all"; setup 429 "on $far 8" treelost treelost treelost treelost treelost treelost treelost; run 11 12; landed 11 12
[[ $(whole) == "unsent " && $(sent PATCH) == 0 && $(puts) == 2 && -e ws/api-land-wait ]] || fail "$what: $(whole)"
for word in refrace reflock; do
what="main moved before the update ($word)"; setup 429 "on $far 8" "$word"; run 11 12; credited 11 12
[[ $(whole) == "moved landed " && $(puts) == 0 && $(sent PATCH) == 2 ]] && grep -q "rebuilding at once" ws/merger_out.txt || fail "$what: $(whole)"
done
echo "ok 21 an unanswered tree or commit is asked again; main moved: built again on the new one, and landed"

what="the update's answer is lost, it landed"; setup 429 "on $far 8" refhalf; run 11 12; credited 11 12; [[ $(whole) == "landed " && $(sent PATCH) == 1 && $(puts) == 0 ]] || fail "$what: $(whole)"
what="the update was lost"; setup 429 "on $far 8" reflost; run 11 12; credited 11 12; [[ $(whole) == "landed " && $(sent PATCH) == 2 ]] || fail "$what: $(whole)"
what="lost, landed, another writer on top"; setup 429 "on $far 8" refunder; run 11 12; credited 11 12
[[ $(whole) == "lost-landed " && $(sent PATCH) == 1 && $(puts) == 0 ]] || fail "$what: $(whole)"
what="lost twice"; setup 429 "on $far 8" reflost reflost; run 11 12; landed 11 12; [[ $(whole) == "lost " && $(sent PATCH) == 2 && $(puts) == 2 ]] || fail "$what: $(whole)"
what="lost twice, no merges one by one"; setup 429 "" reflost reflost; run 11 12; credited 11 12
[[ $(whole) == "lost landed " && $(wc -l < pushes) == 1 ]] || fail "$what: $(whole)"
what="nothing is answered after the update"; setup 429 "on $far 8" refdark; run 11 12; rm "$T/dark"
[[ $(whole) == "lost " && $(puts) == 0 && $(cat rc.11 rc.12) == $'3\n3' && ! -s out.11 ]] && ! grep -q '^GET pulls' calls || fail "$what: $(whole) $(cat rc.11 rc.12)"
for n in 11 12; do
  later "$n" > /dev/null; c=$(git --git-dir="$O" log --first-parent --format='%H %s' main | grep " (#$n)\$" | cut -d' ' -f1)
  [[ $(cat credit_retry) == "$n $(git -C seed rev-parse "pr$n") $c" ]] || fail "$what: #$n is not credited by its next review"
done
echo "ok 22 an update without an answer: main says whether it landed, and each merge is credited once"
echo "test_rest_merge: ok"
