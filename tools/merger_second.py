#!/usr/bin/env python3
"""The merger's files on a second checking server, compared only (repository variable MERGER_SECOND_CHECK=shadow; off by
default; tools/merger_hz1.sh starts it, docs/checking-boxes.md).

The heads the merger sent to its usual server (hz1/tries.tsv, the oldest pull request first) go to the second one too, and the two
verdicts are compared. Nothing is decided here: no queue row is written in any case, whatever the second server says.
  - No request to GitHub: the heads, their files and main's commit are read from the store tools/merger_hz1.py has
    already fetched (hz1/store; refs/hz1/main), as bytes, never run. A head that is not there is left out.
  - Only idle slots: a pass sends its few files (MERGER_SECOND_BATCH) only while the second server has nothing queued and
    a free slot, and as if received now, so a site lane's files go first.
  - The merger's own verdict: check-proof's when it gave one (hz1/checkproof.tsv), else the usual server's
    (hz1/results.jsonl).
  - The receipt is looked at and its code recorded ("unsigned": the server signs none). It decides nothing: this is a
    comparison, no accept to land on.

Subcommands: pass (exit 0: a batch was sent; 3: nothing to send; 4: the server has other work; 2: an error), report (each
new pair to $ROOT/merger_second_parity.jsonl, a line "MERGER_SECOND <kind> ..." for each difference), summary (Markdown),
cancel (what an earlier pass left in flight).

Environment: ROOT, GITHUB_RUN_ID, MERGER_HZ1_DEADLINE and the limits of tools/merger_hz1.py; MERGER_SECOND_BATCH (6,
1..20). State: $ROOT/second/. The second server's address and key id are read from $ROOT/second/server (two lines),
its key from $ROOT/second/key, both written by tools/merger_hz1.sh for this user alone: none is on a command line.
Logs: ids, paths and counts only; never the server's address, the key, a file's text or the server's reasons.
"""
import copy, hashlib, importlib.util, json, os, re, signal, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))


def server():
    """The second server's settings into this process's environment, where tools/leanfast.py looks for them."""
    for name in ("LEANFAST_URL", "LEANFAST_KEY_ID", "LEANFAST_SECRET", "LEANFAST_SECRET_FILE"):   # (never the usual server's)
        os.environ.pop(name, None)
    second = os.path.join(os.environ["ROOT"], "second")
    with open(os.path.join(second, "server"), encoding="ascii") as f:
        url, key_id = f.read().splitlines()
    os.environ.update(LEANFAST_URL=url, LEANFAST_KEY_ID=key_id, LEANFAST_SECRET_FILE=os.path.join(second, "key"))


server()
_spec = importlib.util.spec_from_file_location("merger_hz1", os.path.join(HERE, "merger_hz1.py"))
M = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(M)


def log(msg):
    print(time.strftime("%H:%M:%S", time.gmtime()) + " merger second: " + msg, file=sys.stderr, flush=True)


M.log = log   # (follow and cancel_inflight say it as this check's, not as the usual one's)


def configs():
    """(hz, me): the usual check's state (read only here) and this one's."""
    hz = M.Cfg()
    me = copy.copy(hz)
    me.dir = os.path.join(hz.root, "second")
    return hz, me


def answers(me):
    return {(r.get("pr"), r.get("head")): r for r in M.jsonl(me.p("results.jsonl"))
            if isinstance(r.get("pr"), int) and isinstance(r.get("head"), str)}


def sent_to_usual(hz):
    """(pr, head) of every file the usual server was sent, the oldest pull request first."""
    return sorted({(int(r[0]), r[1]) for r in M.tsv(hz.p("tries.tsv"), 2) if r[0].isdigit() and M.HEX40.fullmatch(r[1])})


def do_pass(hz, me) -> int:
    os.makedirs(me.dir, exist_ok=True)
    M.cancel_inflight(me)
    ans, tr, sk = answers(me), M.tries(me), M.skipped(me)
    cands = [k for k in sent_to_usual(hz) if k not in ans and k not in sk and tr.get(k, 0) < me.tries][:me.scan]
    if not cands:
        return 3
    if not M.hz1_idle(M.capacity(me)):
        return 4
    r = M.git(hz, "rev-parse", "--verify", "-q", "refs/hz1/main", timeout=30)
    oma = r.stdout.decode("ascii", "replace").strip()
    if r.returncode != 0 or not M.HEX40.fullmatch(oma):
        return 3
    batch = M.num("MERGER_SECOND_BATCH", 6, 1, M.BATCH_CAP)
    files, rows, paths = [], {}, set()
    for pr, h in cands:
        if len(files) >= batch or M.STOP.is_set():
            break
        added = M.added_files(hz, oma, h)
        if added is None:   # (not in the store)
            continue
        if len(added) != 1 or not M.PATH_RE.fullmatch(added[0]):   # (landed meanwhile, or not one new file)
            M.append(me.p("skip.tsv"), f"{pr}\t{h}\tnot one new file")
            continue
        path, sid = added[0], f"s{pr}"
        oid = M.tree_blob(hz, h, path)
        data = M.blob_bytes(hz, oid) if oid else None
        if data is None or sid in rows or path in paths:
            continue
        try:
            if M.AL.git_blob(data) != oid or len(data) > me.max_bytes:
                raise ValueError
            text = data.decode("utf-8")
        except ValueError:   # (UnicodeDecodeError is one)
            M.append(me.p("skip.tsv"), f"{pr}\t{h}\tbytes not sendable")
            continue
        files.append({"id": sid, "path": path, "content": text})
        paths.add(path)
        rows[sid] = {"pr": pr, "head": h, "path": path, "blob": oid, "sha": hashlib.sha256(data).hexdigest()}
    if not files:
        return 3
    body = M.capacity(me)   # (asked again: the heads took a moment to read)
    if not M.hz1_idle(body):
        return 4
    files = files[:M.room_of(body)]
    claim, ms = M.next_claim(me), int(time.time() * 1000)
    a = M.LF.call("POST", "/v1/batches", {"files": [dict(f, order=ms * 1000 + k) for k, f in enumerate(files)],
                                          "oma_commit": oma, "client_batch_id": f"{claim}-p1",
                                          "try_timeout_s": me.try_timeout, "lease_s": me.lease}, timeout=120)
    bid = (a.get("body") or {}).get("batch_id") if a.get("status") in (200, 202) else None
    if not isinstance(bid, str) or not re.fullmatch(r"[A-Za-z0-9_.:-]{1,80}", bid):
        log(f"the server took no batch (HTTP {a.get('status')})")
        return 4 if a.get("status") == 429 else 2
    M.write_atomic(me.p("inflight"), f"{bid}\n".encode())
    fl, counts = M.Flight(), {}
    fl.add(bid, [f["id"] for f in files])
    for f in files:
        M.append(me.p("tries.tsv"), f"{rows[f['id']]['pr']}\t{rows[f['id']]['head']}")
    log(f"batch {bid}: {len(files)} files on main {oma[:12]}")
    files = None

    def on_result(sid, res):
        r, v, why = rows[sid], res.get("verdict"), "none"
        if M.AL.sync_fault(res) or v not in ("accepted", "rejected"):
            counts["no verdict"] = counts.get("no verdict", 0) + 1
            return   # (sent again later, MERGER_HZ1_TRIES times at most)
        if v == "accepted":
            good, why, _ = M.AL.verify_receipt(res.get("receipt"), me.keys, -1, r["path"], r["sha"], r["blob"], time.time(),
                                               "accepted", claim=claim)
            why = "ok" if good else why
        env = str(res.get("env_commit"))
        counts[v] = counts.get(v, 0) + 1
        M.append(me.p("results.jsonl"), json.dumps({
            "t": int(time.time()), "pr": r["pr"], "head": r["head"], "path": r["path"], "second": v, "receipt": why,
            "sha256": r["sha"], "oma_commit": oma, "env_commit": env if M.HEX40.fullmatch(env) else None, "batch_id": bid},
            sort_keys=True))

    try:
        M.follow(me, fl, on_result)
    finally:
        done = not fl.left(fl.batches[0]) or M.cancel(bid)
        if done:   # (else named still: the next pass asks again)
            os.unlink(me.p("inflight"))
    log(f"batch {bid}: " + (", ".join(f"{k} {n}" for k, n in sorted(counts.items())) or "no answer"))
    return 0


def on_main(cfg, path) -> bool:
    """Is that path on base/'s main now? (names only)"""
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")
    try:
        r = subprocess.run(["git", "-C", cfg.base, "ls-tree", "--name-only", "HEAD", "--", path], capture_output=True, env=env,
                           timeout=30)
    except subprocess.TimeoutExpired:
        return False
    return bool(r.stdout.strip())


def pairs(hz, me):
    """Every head both answered. A difference where the second server refused a file that main holds by now is a kind of its
    own: the file may have landed before that check, which then refuses it as already there."""
    usual = {}
    for r in M.jsonl(hz.p("results.jsonl")):
        if r.get("hz1") in ("accepted", "rejected"):
            usual[(r.get("pr"), r.get("head"))] = (r["hz1"], "server")
    for r in M.tsv(hz.p("checkproof.tsv"), 6):
        if r[1].isdigit() and r[3] in ("accepted", "rejected"):
            usual[(int(r[1]), r[2])] = (r[3], "check-proof")
    out = []
    for k, r in sorted(answers(me).items()):
        if k not in usual:
            continue
        (v, by), s = usual[k], r["second"]
        kind = f"same_{s}" if s == v else f"second_{s}_merger_{v}"
        if kind == "second_rejected_merger_accepted" and on_main(hz, r["path"]):
            kind = "second_rejected_on_main_now"
        out.append({"pr": k[0], "head": k[1], "path": r["path"], "second": s, "merger": v, "by": by, "kind": kind,
                    "receipt": r.get("receipt"), "env_commit": r.get("env_commit"), "t": r.get("t")})
    return out


DIFFERS = ("second_accepted_merger_rejected", "second_rejected_merger_accepted")


def do_report(hz, me) -> int:
    os.makedirs(me.dir, exist_ok=True)
    seen = {tuple(r[:2]) for r in M.tsv(me.p("reported.tsv"), 2)}
    for p in pairs(hz, me):
        if (str(p["pr"]), p["head"]) in seen:
            continue
        M.append(os.path.join(me.root, "merger_second_parity.jsonl"), json.dumps(p, sort_keys=True))
        M.append(me.p("reported.tsv"), f"{p['pr']}\t{p['head']}")
        if p["kind"] in DIFFERS:
            print(f"MERGER_SECOND {p['kind']} pr={p['pr']} head={p['head']} path={p['path']} by={p['by']} "
                  f"env={p['env_commit'] or '-'}", flush=True)
    return 0


def do_summary(hz, me) -> int:
    ps, n, rc = pairs(hz, me), {}, {}
    for p in ps:
        n[p["kind"]] = n.get(p["kind"], 0) + 1
        if p["second"] == "accepted":
            rc[str(p["receipt"])] = rc.get(str(p["receipt"]), 0) + 1
    print(f"### The merger's files on the second checking server (compared only)\n\nCompared: {len(ps)} heads; "
          f"left out: {len(M.skipped(me))} (landed meanwhile, or not one new file)\n")
    print("| kind | heads |\n|---|---|")
    for k, v in sorted(n.items()):
        print(f"| {k} | {v} |")
    print("\nReceipts of its accepts: " + (", ".join(f"{k} {v}" for k, v in sorted(rc.items())) or "none") + "\n")
    for p in ps:
        if p["kind"] in DIFFERS:
            print(f"- {p['kind']}: #{p['pr']} `{p['path']}` head {p['head'][:12]}")
    print(f"\nMERGER_SECOND summary heads={len(ps)} " + " ".join(f"{k}={n.get(k, 0)}" for k in DIFFERS))
    return 0


def main(argv):
    signal.signal(signal.SIGTERM, lambda *_: M.STOP.set())
    signal.signal(signal.SIGINT, lambda *_: M.STOP.set())
    hz, me = configs()
    cmd = {"pass": do_pass, "report": do_report, "summary": do_summary}.get(argv[0] if argv else "")
    if cmd:
        return cmd(hz, me)
    if argv[:1] == ["cancel"]:
        M.cancel_inflight(me)
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
