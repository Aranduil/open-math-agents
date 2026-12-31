#!/usr/bin/env bash
# Git's reads of GitHub with the job's token (tools/batch_lib.sh git_read, the repository variable GIT_READ_TOKEN), against
# a local HTTPS Git server that answers as github.com (its own certificate, reached through a local proxy: git sends the
# header of http.https://github.com/ only there) and writes down the Authorization headers of every request.
# Checks: 1 the switch: on, one header, the job's; off, unset or no GH_TOKEN, none; a header set before it is replaced, not
# doubled. 2 a 401 or a 403: once more without the token, the list on standard input kept; a 429 or a missing ref is not
# asked again. 3 the token is in no command line, no clone's config, no output, and not left in the shell. 4 every push of
# tools/site_batch.sh, batch_pr.sh and batch_lib.sh, its own lines run here after a read with the token: one header on each
# request. 5 tools/ws_cache_fetch.sh, unchanged. 6 every fetch and ls-remote of the lanes' tools reads so, no push does.
# Run: bash tests/test_git_read.sh   (needs git, git http-backend, python3 and openssl; about 20 s)
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d) || exit 1
srv=""
trap '[[ -z $srv ]] || kill "$srv" 2>/dev/null; rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
unset GIT_READ_TOKEN GH_TOKEN GIT_CONFIG_COUNT https_proxy HTTPS_PROXY http_proxy HTTP_PROXY all_proxy ALL_PROXY no_proxy NO_PROXY GIT_SSL_CAINFO GIT_SSL_NO_VERIFY GIT_CONFIG_KEY_0 GIT_CONFIG_VALUE_0
export HOME="$T/home" GIT_CONFIG_NOSYSTEM=1 GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_TERMINAL_PROMPT=0
mkdir -p "$HOME" "$T/srv/o"
TOKEN=not-a-real-token-1234567890
BASIC=$(printf 'x-access-token:%s' "$TOKEN" | base64 -w0)
openssl req -x509 -newkey rsa:2048 -nodes -days 2 -subj /CN=github.com -addext subjectAltName=DNS:github.com \
  -keyout "$T/key" -out "$T/crt" 2>/dev/null || { echo "openssl could not make a certificate" >&2; exit 1; }
O=$T/srv/o/r; git init -q --bare -b main "$O"
git -C "$O" config http.receivepack true; git -C "$O" config uploadpack.allowFilter true; git -C "$O" config uploadpack.allowAnySHA1InWant true
git init -q -b main "$T/seed"; echo 1 > "$T/seed/f"; git -C "$T/seed" add f; git -C "$T/seed" commit -qm c1; git -C "$T/seed" push -q "$O" main
cat > "$T/srv.py" <<'PY'
import os, socketserver, ssl, subprocess, sys
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
T = sys.argv[1]
ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER); ctx.load_cert_chain(T + '/crt', T + '/key')
def mode():   # <status> auth | <status> always | (empty: serve)
    try: return open(T + '/mode').read().split()
    except OSError: return []
class H(BaseHTTPRequestHandler):
    protocol_version = 'HTTP/1.1'
    def log_message(self, *a): pass
    def do_CONNECT(self):
        self.send_response(200); self.end_headers(); self.wfile.flush()
        try: s = ctx.wrap_socket(self.connection, server_side=True)
        except (ssl.SSLError, OSError): self.close_connection = True; return
        self.connection = s; self.rfile = s.makefile('rb', -1)
        self.wfile = socketserver._SocketWriter(s); self.close_connection = False
    def body(self):
        if self.headers.get('Transfer-Encoding', '').lower() == 'chunked':
            b = b''
            while True:
                n = int(self.rfile.readline().split(b';')[0], 16); d = self.rfile.read(n); self.rfile.readline()
                if not n: return b
                b += d
        return self.rfile.read(int(self.headers.get('Content-Length') or 0))
    def serve(self):
        data = self.body(); auth = self.headers.get_all('Authorization') or []
        path, _, query = self.path.partition('?')
        with open(T + '/log', 'a') as f: f.write('%s %d %s\n' % (self.path, len(auth), '|'.join(auth)))
        m = mode()
        if m and (m[1] == 'always' or auth):
            self.send_response(int(m[0])); self.send_header('Content-Length', '0')
            if m[0] == '401': self.send_header('WWW-Authenticate', 'Basic realm="GitHub"')
            self.end_headers(); return
        env = {'PATH': os.environ['PATH'], 'GIT_PROJECT_ROOT': T + '/srv', 'GIT_HTTP_EXPORT_ALL': '1', 'PATH_INFO': path,
               'QUERY_STRING': query, 'REQUEST_METHOD': self.command, 'CONTENT_TYPE': self.headers.get('Content-Type', ''),
               'CONTENT_LENGTH': str(len(data)), 'HTTP_CONTENT_ENCODING': self.headers.get('Content-Encoding', ''),
               'GIT_PROTOCOL': self.headers.get('Git-Protocol', ''), 'REMOTE_USER': 't', 'REMOTE_ADDR': '127.0.0.1'}
        out = subprocess.run(['git', 'http-backend'], input=data, env=env, capture_output=True).stdout
        head, _, rest = out.partition(b'\r\n\r\n'); status = 200; hs = []
        for l in head.decode().split('\r\n'):
            k, _, v = l.partition(': ')
            if k == 'Status': status = int(v.split()[0])
            elif k: hs.append((k, v))
        self.send_response(status)
        for k, v in hs: self.send_header(k, v)
        self.send_header('Content-Length', str(len(rest))); self.end_headers(); self.wfile.write(rest)
    do_GET = do_POST = serve
s = ThreadingHTTPServer(('127.0.0.1', 0), H); s.daemon_threads = True
open(T + '/port.new', 'w').write(str(s.server_port)); os.rename(T + '/port.new', T + '/port')
s.serve_forever()
PY
python3 -I "$T/srv.py" "$T" 2> "$T/srv.err" & srv=$!
for _ in $(seq 100); do [[ -s $T/port ]] && break; sleep 0.1; done
[[ -s $T/port ]] || { echo "the test's server did not start" >&2; exit 1; }
git config --global http.proxy "http://127.0.0.1:$(< "$T/port")"
git config --global http.sslCAInfo "$T/crt"
git config --global protocol.version 2
WS=$T/ws; git clone -q https://github.com/o/r "$WS" || { echo "no clone through the test's server" >&2; cat "$T/srv.err" >&2; exit 1; }
cp "$WS/.git/config" "$T/config0"
source "$here/tools/batch_lib.sh" || exit 1
set +e
reset() { : > "$T/log"; : > "$T/mode"; [[ -z ${1:-} ]] || echo "$1" > "$T/mode"; }
heads() { awk '{ print $2 }' "$T/log" | sort -u | tr '\n' ' '; }   # the numbers of Authorization headers seen
G=(git -C "$WS")

# 1 the switch
GH_TOKEN=$TOKEN; export GH_TOKEN
rd() { git_read "${G[@]}" fetch -q --no-tags origin +refs/heads/main:refs/batch/main; }
reset; GIT_READ_TOKEN=1 rd || fail "1: the read failed"
[[ $(heads) == "1 " ]] || fail "1: on: headers $(heads)"
grep -vqF "AUTHORIZATION: basic $BASIC" <(awk '{ $1 = $2 = ""; print "AUTHORIZATION:" tolower($3) " " $4 }' "$T/log" | sed 's/AUTHORIZATION:/AUTHORIZATION: /') && fail "1: not the job's token"
for v in 0 "" yes; do reset; GIT_READ_TOKEN=$v rd || fail "1: off ($v): the read failed"; [[ $(heads) == "0 " ]] || fail "1: off ($v): headers $(heads)"; done
reset; rd; [[ $(heads) == "0 " ]] || fail "1: unset: headers $(heads)"
reset; ( unset GH_TOKEN; GIT_READ_TOKEN=1 rd ) || fail "1: no GH_TOKEN: the read failed"; [[ $(heads) == "0 " ]] || fail "1: no GH_TOKEN: headers $(heads)"
reset; ( export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=http.https://github.com/.extraheader GIT_CONFIG_VALUE_0="AUTHORIZATION: basic b3RoZXI="; GIT_READ_TOKEN=1 rd ) || fail "1: a header set before: the read failed"
[[ $(heads) == "1 " ]] && ! grep -q b3RoZXI= "$T/log" || fail "1: a header set before it is not replaced"
reset; GIT_READ_TOKEN=1 git_told "$T/told" "${G[@]}" ls-remote origin refs/heads/main > /dev/null || fail "1: git_told failed"
[[ $(heads) == "1 " ]] || fail "1: git_told: headers $(heads)"

export GIT_READ_TOKEN=1
# 2 refused
for c in 401 403; do
  reset "$c auth"; rd 2> "$T/err" || fail "2: $c: not read without the token ($(< "$T/err"))"
  [[ $(awk '{ print $2 }' "$T/log" | uniq | tr '\n' ' ') == "1 0 " && $(awk '$2 == 1' "$T/log" | wc -l) == 1 ]] || fail "2: $c: not one refusal, then the read without the token: $(cut -d' ' -f1,2 "$T/log")"
  grep -q "refused the job's token" "$T/err" || fail "2: $c: not said"
  (( GIT_READ_BAD == 1 )) || fail "2: $c: not kept for git_read_env"
  [[ $(git_read_env bash -c 'echo "${GIT_CONFIG_COUNT:-none}"') == none ]] || fail "2: $c: git_read_env still gives the token"
  reset "$c auth"; id=$(git -C "$O" rev-parse main); git_read "${G[@]}" fetch -q --no-tags --stdin origin <<< "+$id:refs/batch/in$c" 2> /dev/null
  [[ $(git -C "$WS" rev-parse -q --verify "refs/batch/in$c") == "$id" ]] || fail "2: $c: the list on standard input was lost"
  reset "$c always"; rd 2> /dev/null && fail "2: $c always: said read"
  [[ $(awk '{ print $2 }' "$T/log" | tr '\n' ' ') =~ ^1\ 0\ (0\ )?$ ]] || fail "2: $c always: more than one retry: $(cut -d' ' -f1,2 "$T/log")"
done
reset "429 always"; rd 2> /dev/null && fail "2: 429: said read"; [[ $(wc -l < "$T/log") == 1 ]] || fail "2: 429: asked again at once"
reset; git_read "${G[@]}" fetch -q origin refs/heads/none 2> /dev/null && fail "2: a missing ref: said read"; [[ $(heads) == "1 " ]] || fail "2: a missing ref: asked again"
reset; rd; (( GIT_READ_BAD == 0 )) || fail "2: a read that went through does not clear the refusal"
[[ $(git_read_env bash -c 'echo "$GIT_CONFIG_COUNT"') == 2 ]] || fail "2: git_read_env does not give the token"

# 3 not seen
git_read bash -c 'tr "\0" " " < /proc/$$/cmdline; tr "\0" " " < /proc/$PPID/cmdline; ps -ww -o args= -p $$' > "$T/args" 2>&1
grep -qF -e "$TOKEN" -e "$BASIC" "$T/args" && fail "3: the token on a command line"
( rd; GIT_TRACE=1 GIT_CURL_VERBOSE=1 rd; reset "403 auth"; rd ) > "$T/shown" 2>&1
grep -qF -e "$TOKEN" -e "$BASIC" "$T/shown" && fail "3: the token in the output"
cmp -s "$WS/.git/config" "$T/config0" || fail "3: the clone's config changed"
reset; git_read git clone -q --filter=blob:none --no-checkout https://github.com/o/r "$T/ws2" || fail "3: a clone failed"
[[ $(heads) == "1 " ]] || fail "3: a clone: headers $(heads)"
grep -qiE "extraheader|authorization|$BASIC" "$T/ws2/.git/config" && fail "3: the token in a new clone's config"
[[ -z ${GIT_CONFIG_COUNT:-}${GIT_CONFIG_KEY_0:-} ]] || fail "3: the token left in the shell"

# 4 the pushes: the auth=(...) line and the push command of each place, taken from the tool as they are
push() {  # $1 the tool, $2 text on its line, $3 what it is
  local line cmd env auth=() C c sc stage ref tag tip mk w=20 merger_push_s=20 LIVE
  mapfile -t line < <(grep -F -- "$2" "$here/$1" | grep -vE '^ *#')
  (( ${#line[@]} == 1 )) || { fail "4: $3: ${#line[@]} lines in $1"; return; }
  cmd=$(grep -oE 'timeout [^|&;]* push -q origin [^)|&;]*' <<< "${line[0]}" | sed -E 's/ +([12]?> ?(\/dev\/null.*)?)? *$//')
  [[ -n $cmd ]] || { fail "4: $3: no push on its line"; return; }
  eval "$(grep -E '^ *\[\[ -n \$\{GH_TOKEN:-\} \]\] && auth=\(' "$here/$1" | sort -u | head -1)"
  (( ${#auth[@]} == 4 )) || { fail "4: $3: no auth in $1"; return; }
  # after a read with the token; then with a header already in the environment: one all the same, the push's own
  for env in "" 1; do
    rd || fail "4: $3: the read before it"
    LIVE=$(git -C "$WS" rev-parse refs/batch/main); N=$(( N + 1 ))
    C=$(git -C "$WS" commit-tree -p "$LIVE" -m "$3 $N" "$LIVE^{tree}"); c=$C sc=$C tip=$C mk=$C
    ref=refs/oma/test-$N stage=refs/heads/test-$N; [[ $1 != tools/batch_pr.sh ]] || ref=refs/tags/batch-credit/$N; tag=$ref
    [[ $cmd != *'":$'* ]] || git -C "$WS" push -q "$O" "$C:$ref" "$C:$stage" || fail "4: $3: nothing to delete"
    reset
    ( [[ -z $env ]] || export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=http.https://github.com/.extraheader GIT_CONFIG_VALUE_0="AUTHORIZATION: basic b3RoZXI="
      eval "$cmd" ) > "$T/err" 2>&1 || fail "4: $3 ($env): not pushed: $(tail -2 "$T/err")"
    grep -q git-receive-pack "$T/log" || fail "4: $3 ($env): no push reached the server"
    [[ $(heads) == "1 " ]] && ! grep -q b3RoZXI= "$T/log" || fail "4: $3 ($env): headers $(heads)"
  done
}
N=0
push tools/site_batch.sh 'push -q origin "$c:$ref"' "site_batch, the probe ref"
push tools/site_batch.sh 'push -q origin ":$ref"' "site_batch, the probe ref deleted"
push tools/site_batch.sh 'push -q origin "$sc:$stage"' "site_batch, the staging branch"
push tools/site_batch.sh 'push -q origin ":$stage"' "site_batch, the staging branch deleted"
push tools/site_batch.sh 'push -q origin --force-with-lease="refs/heads/main:$LIVE" "$C:refs/heads/main"' "site_batch, main"
push tools/batch_pr.sh 'push -q origin "$tip:refs/heads/main"' "batch_pr, a group's main"
push tools/batch_pr.sh 'push -q origin "$C:refs/heads/main"' "batch_pr, one batch's main"
push tools/batch_pr.sh 'push -q origin "$mk:$ref"' "batch_pr, a credit marker"
push tools/batch_pr.sh 'push -q origin "$mk:$tag"' "batch_pr, a late credit's tag"
rd; reset; _sob_push "$(git -C "$WS" rev-parse refs/batch/main):refs/tags/oma-open-batches/test/1" > /dev/null 2>&1 || fail "4: _sob_push: not pushed"
[[ $(heads) == "1 " ]] && grep -q git-receive-pack "$T/log" || fail "4: _sob_push: headers $(heads)"
reset; ( export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=http.https://github.com/.extraheader GIT_CONFIG_VALUE_0="AUTHORIZATION: basic b3RoZXI="; _sob_push "$(git -C "$WS" rev-parse refs/batch/main):refs/tags/oma-open-batches/test/2" ) > /dev/null 2>&1 || fail "4: _sob_push, a header set before: not pushed"
[[ $(heads) == "1 " ]] && ! grep -q b3RoZXI= "$T/log" || fail "4: _sob_push, a header set before: headers $(heads)"
(( $(grep -hE '^[^#]*\bpush -q origin ' "$here"/tools/{site_batch,batch_pr,batch_lib,lane_rest,site_lane,site_batch_remote}.sh | wc -l) == 10 )) || fail "4: a push that this test does not know"

# 5 ws_cache_fetch.sh as the workflow runs it
rm -rf "$T/ws2"; git clone -q --single-branch --branch main --no-tags --filter=blob:none --no-checkout https://github.com/o/r "$T/ws2"
wsf() { reset "${1:-}"; : > "$T/out"; WS=$T/ws2 URL=https://github.com/o/r TODAY=$(date -u +%Y%m%d) RESTORED=oma-ws-v1-$(date -u +%Y%m%d) WS_FETCH_BUDGET=200 GITHUB_OUTPUT=$T/out bash "$here/tools/ws_cache_fetch.sh" > "$T/shown" 2>&1; }
wsf; grep -q ws-cache=fetch-ok "$T/shown" || fail "5: $(tail -3 "$T/shown")"; [[ $(heads) == "1 " ]] || fail "5: headers $(heads)"
wsf "403 auth"; grep -q ws-cache=fetch-ok "$T/shown" || fail "5: the token refused: $(tail -3 "$T/shown")"
GIT_READ_TOKEN=0 wsf; [[ $(heads) == "0 " ]] || fail "5: off: headers $(heads)"

# 6 in the tools: no read outside git_read (git_told and lane_git go through it), no push inside
for f in site_batch batch_pr batch_lib lane_rest site_lane site_batch_remote; do
  bad=$(sed -E ':a; /\\$/ { N; s/\\\n/ /; ta }' "$here/tools/$f.sh" | grep -E '(git|"\$\{G\[@\]\}"|mgit|_bop_git|timeout|run_grp) .*( fetch -|ls-remote --?[a-z]*|ls-remote origin|"\$\{SYNC_FETCH\[@\]\}")' |
    grep -vE '^ *#|git_read |git_told "|lane_git "|^ *(log|echo) |^SYNC_FETCH=')
  [[ -z $bad ]] || fail "6: $f.sh reads GitHub without git_read: $bad"
  grep -E '^[^#]*git_(read|told|read_env) [^#]* push ' "$here/tools/$f.sh" && fail "6: $f.sh pushes with git_read"
done
Y=$here/.github/workflows/batch-pr.yml
grep -q "^  GIT_READ_TOKEN: \${{ vars.GIT_READ_TOKEN || '1' }}\$" "$Y" || fail "6: no switch in batch-pr.yml"
# (not "Main with history, for the landing": the split's land job sources no file, tests/test_site_lane_split.sh 12, so that
# clone stays without the token)
for s in "Main's clone from the cache" "Main with history, for the checks and the batch commit" "Main tip only (depth 1), blob-less, no checkout" "Main with history, for the rules" "Main's work tree, for the checks and the batch commit" "Check and land the batch"; do
  step=$(awk -v s="      - name: $s" '$0 == s { on = 1; next } /^      - / { on = 0 } on' "$Y"); grep -q '^          GH_TOKEN: ' <<< "$step" || fail "6: no GH_TOKEN in the step: $s"
done
(( FAILS == 0 )) || { echo "$FAILS failed" >&2; exit 1; }
echo "git reads with the job's token: ok"
