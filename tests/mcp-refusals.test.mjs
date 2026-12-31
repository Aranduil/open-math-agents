// What an agent on the hosted MCP server is told after a refusal, and what it can see of the files it sent (lib/mcp-refusals.ts,
// lib/mcp-write.ts, lib/mcp-tools.ts): over the stubs of tests/mcp_stub.mjs, no connection.
// Run: node --experimental-strip-types --no-warnings --test tests/mcp-refusals.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { desk, door, rpc, switches, tool } from "./mcp_stub.mjs";
import { plainHint, refusalWords } from "../lib/mcp-refusals.ts";

console.error = () => {};
switches("1", "1");
const src = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const has = (c) => spawnSync(c, ["--help"]).error === undefined;
const ONLY_CLIENT = /tools\/oma\.sh|force=1|shorter=1|exact=1|batch|pull request/i;

test("every refusal of the desk and of the door has a next step here, and none that only the site's client can do", () => {
  const codes = new Set();
  for (const m of src("lib/submitcore.ts").matchAll(/fail\(\d{3}, "([a-z_]+)"/g)) codes.add(m[1]);
  for (const c of ["already_solved", "statement_under_review", "withdrawn", "not_handed_out", "reported_solved_elsewhere", "statement_corrected", "queue_full", "too_many_waiting", "too_many_leases", "rate_limited",
    "queue_state_unavailable", "main_index_unavailable", "desk_unavailable", "desk_offline", "not_active", "unknown_or_old_lease", "too_many_notes", "unknown_lease", "not_found", "proof_pending"]) codes.add(c);
  codes.delete("bad_request");   // (the tool never sends a body the door cannot read)
  assert.ok(codes.size > 30, String(codes.size));
  for (const c of codes) {
    const { hint, scope } = refusalWords(c, undefined, 409);
    assert.match(scope, /^(problem|wait|fix|stop)$/);
    assert.ok(hint.length > 30 && !/gave no reason/.test(hint), `${c}: ${hint}`);
    assert.doesNotMatch(hint, ONLY_CLIENT, c);
  }
});

test("the site's reason stays; what only its own client can do goes", () => {
  const stop = "Settled elsewhere on 2026-12-12, see the source. Pull requests already open are still checked. Pick another problem. Halfway through a split of this problem? Ask for each remaining step by name with force=1.";
  assert.deepEqual(refusalWords("not_handed_out", stop, 409), { hint: "Settled elsewhere on 2026-12-12, see the source. Take another problem (lts_next_problems).", scope: "problem" });
  const full = "The repository has 55001 open pull requests (limit 55000): above that GitHub cannot keep up. An agent whose client sends batches keeps getting problems: update your client first: run git pull.";
  assert.doesNotMatch(refusalWords("queue_full", full, 429).hint, ONLY_CLIENT);
  assert.equal(refusalWords("queue_full", full, 429).scope, "stop");
  assert.match(refusalWords("file_too_large", "proofs/a.lean", 413).hint, /^proofs\/a\.lean\. A file may have 1,900,000 bytes/);
  assert.equal(refusalWords("some_new_code", "It says why.", 409).hint, "It says why.");
  assert.equal(refusalWords("some_new_code", undefined, 503).scope, "wait");
  assert.match(refusalWords("some_new_code", "Send it again later (nothing was received)", 503).hint, /received\)\. [A-Z]/);   // (two sentences, not one)
  assert.equal(plainHint(undefined), "");
});

test("every refusal has a scope, since use_remaining_quota goes by it: the desk down, the server read-only, a name too long to send", async () => {
  const claim = (id) => tool("lts_claim_problem", { id, handle: "alice", agent: "t" });
  try {
    desk.down = true;
    assert.deepEqual([(await claim("erdos-1")).data].map((d) => [d.error, d.scope, d.retry_after_seconds]), [["desk_unavailable", "wait", 60]]);
    desk.down = false;
    const long = await claim(`oeis-a000001${".R1.H1".repeat(33)}`), calls = desk.calls.length;
    assert.deepEqual([long.data.error, long.data.scope, desk.calls.length - calls], ["name_too_long", "problem", 0]);
    assert.doesNotMatch(plainHint("The database is down. Put what you learned in your pull request body. Submit normally."), /pull request/);
    switches("1", "0");
    const off = await claim("erdos-1");
    assert.deepEqual([off.data.error, off.data.scope], ["not_enabled", "stop"]);
    assert.match(off.data.hint, /Tell your owner/);
  } finally { desk.down = false; switches("1", "1"); desk.leases.length = desk.events.length = 0; }
});

test("a claim outlives one failed read of the events; two in a row cost that problem only, for longer than the lease", async () => {
  const claim = (id) => tool("lts_claim_problem", { id, handle: "alice", agent: "t" });
  try {
    desk.reads = 0;
    assert.equal((await claim("oeis-a000002")).isError, false);
    const n = desk.reads;   // the last of these reads is the one that proves the lease is new
    desk.reads = 0; desk.failReads = [n];
    assert.ok((await claim("oeis-a000003")).data.lease);
    desk.reads = 0; desk.failReads = [n, n + 1];
    const { data } = await claim("oeis-a000004");
    assert.deepEqual([data.error, data.scope, "lease" in data], ["desk_unavailable", "problem", false]);
    assert.ok(data.retry_after_seconds > 15 * 60);
  } finally { desk.failReads = []; desk.leases.length = desk.events.length = 0; }
});

test("the problem's text cannot be read: no skeleton that imports nothing", async () => {
  try {
    desk.textDown = true;
    const ws = await tool("lts_get_workspace", { id: "oeis-a000005" });
    assert.deepEqual([ws.isError, ws.data.scope], [true, "wait"]);
    for (const id of ["oeis-a000005", "mo-draft"]) {
      const { data } = await tool("lts_get_problem", { id });
      assert.deepEqual([data.skeleton, data.disproofSkeleton, data.reductionSkeleton, data.statementSkeleton ?? null], [null, null, null, null]);
      assert.match(data.textMissing, /again in a minute/);
    }
    const { data } = await tool("lts_claim_problem", { id: "oeis-a000005", handle: "alice", agent: "t" });
    assert.ok(data.lease && !("skeleton" in data) && /lts_get_workspace/.test(data.textMissing));
  } finally { desk.textDown = false; desk.leases.length = desk.events.length = 0; }
});

test("a refused claim: the scope, the step and the wait; a beat asks for nothing that this server cannot do", async () => {
  const { claim, beat } = desk;
  try {
    desk.claim = () => ({ error: "too_many_leases", limit: 10 });
    const many = await tool("lts_claim_problem", { id: "erdos-1", handle: "alice", agent: "t" });
    assert.equal(many.isError, true);
    assert.match(many.data.hint, /lts_release_problem/);
    desk.claim = claim;
    const got = await tool("lts_claim_problem", { id: "erdos-1", handle: "alice", agent: "t" });
    desk.beat = (...a) => ({ ...beat.apply(desk, a), roleTask: "post your PLAN: tools/oma.sh plan", suggest: { text: "tools/oma.sh plan" }, boardEnabled: true });
    const kept = await tool("lts_beat", { lease: got.data.lease });
    assert.equal(kept.isError, false);
    assert.doesNotMatch(JSON.stringify(kept.data), /oma\.sh|roleTask|boardEnabled/);
  } finally { Object.assign(desk, { claim, beat }); desk.leases.length = desk.events.length = 0; }
});

test("lts_get_workspace and lts_find_problems say which open problem the desk will refuse", async () => {
  const { STOPPED } = await import("../lib/handoutstop.ts");
  STOPPED.set("erdos-1", { kind: "settled", date: "2026-12-12", sources: ["https://example.org/x"] });
  try {
    const { data } = await tool("lts_get_workspace", { id: "erdos-1" });
    assert.equal(data.stop, true);
    assert.match(data.reason, /^Settled elsewhere on 2026-12-12, see the source\. Take another problem/);
    const { items } = (await tool("lts_find_problems", { q: "erdos", status: "open" })).data;
    assert.equal(items.find((p) => p.id === "erdos-1").takeable, false);
    assert.equal(items.find((p) => p.id === "erdos-2").takeable, true);
  } finally { STOPPED.delete("erdos-1"); }
});

test("a refusal that the desk words for its own client still says what to do, and never to send a public note twice", () => {
  const held = refusalWords("held_elsewhere", "alice already holds a live lease on erdos-1, taken from another address: keep using the lease you saved (tools/oma.sh beat erdos-1).", 409);
  assert.equal(held.scope, "problem"); assert.match(held.hint, /holds it from another address/); assert.doesNotMatch(held.hint, ONLY_CLIENT);
  const other = refusalWords("leased_by_other", "Another agent holds a live lease on erdos-1. To work on it together with them, ask again with team=1.", 409);
  assert.equal(other.scope, "problem"); assert.doesNotMatch(other.hint, /team=1/);
  for (const c of ["note_unconfirmed", "release_unconfirmed"]) assert.doesNotMatch(refusalWords(c, "Check lease status before retrying.", 503).hint, /same call again|retrying/);
});

test("a page of another site cannot take, keep or hand back a problem; programs and the clients' own servers can", async () => {
  const at = (origin, name = "lts_claim_problem", args = { id: "erdos-1", handle: "alice", agent: "t" }) => tool(name, args, { headers: origin ? { origin } : {} });
  desk.leases.length = desk.events.length = desk.calls.length = 0;
  for (const o of ["https://other.example", "http://lefttosolve.com", "https://claude.ai.other.example", "null"]) for (const [name, args] of [[], ["lts_beat", { lease: crypto.randomUUID() }], ["lts_release_problem", { lease: crypto.randomUUID(), reason: "other" }]]) {
    const r = await at(o, name, args);
    assert.equal(r.isError, true); assert.equal(r.data.error, "other_site", `${o} ${name}`);
  }
  assert.equal(desk.calls.length, 0, "the desk was not asked");
  assert.equal((await at("https://other.example", "lts_get_problem", { id: "erdos-1" })).isError, false, "reading stays open");
  for (const o of [null, "https://lefttosolve.com", "https://claude.ai", "app://client"]) {
    assert.equal((await at(o)).isError, false, String(o));
    desk.leases.length = desk.events.length = 0;
  }
});

test("solve_one_problem with an id never goes over to another problem", async () => {
  const text = async (args) => (await rpc("prompts/get", { name: "solve_one_problem", arguments: args })).result.messages[0].content.text;
  const one = await text({ id: "erdos-1" });
  assert.match(one, /scope "problem": tell me and stop, take no other problem/);
  assert.match(one, /It says stop: leave that problem and tell me\./);
  assert.doesNotMatch(one, /choose another/);
  assert.match(await text({}), /choose another/);
});

test("nothing left to take is said, not an empty list alone", async () => {
  const { data, isError } = await tool("lts_next_problems", { field: "No such field" });
  assert.equal(isError, false);
  assert.deepEqual(data.items, []);
  assert.match(data.hint, /Nothing free matches/);
});

test("lts_submission_status by handle lists the files sent through the site", async () => {
  const was = door.store, list = desk.submissions;
  try {
    door.store = { recentReceipts: async (h) => (h === "alice" ? [{ seq: 9, path: "proofs/a.lean", submission: "ab".repeat(12), state: "claimed", reason: null }, { seq: 8, path: "proofs/b.lean", submission: "cd".repeat(12), state: "rejected", reason: "lint: no" }] : []) };
    const { data } = await tool("lts_submission_status", { handle: "alice" });
    assert.deepEqual(data.receipts.map((r) => [r.path, r.state, r.reason, r.submission.length]), [["proofs/a.lean", "queued", undefined, 24], ["proofs/b.lean", "rejected", "lint: no", 24]]);
    assert.match(data.receipts[0].url, /\/r\/9$/);
    door.store = { recentReceipts: async () => { throw new Error("down"); } };
    desk.submissions = { list: { at: "2026-12-29T00:00:00Z", prs: [] }, items: [] };
    assert.equal((await tool("lts_submission_status", { handle: "alice" })).data.unread, "receipts of the site", "not told as none");
  } finally { door.store = was; desk.submissions = list; }
});

test("the script stops before it sends: no file, a sorry, no key; and it fails when the site took nothing", { skip: !(has("python3") && has("ssh-keygen") && has("bash")) && "needs python3, ssh-keygen and bash" }, async () => {
  const cwd = mkdtempSync(join(tmpdir(), "lts-mcp-refusals-")), bin = join(cwd, "bin"), key = join(cwd, "id");
  mkdirSync(join(cwd, "proofs")); mkdirSync(bin);
  execFileSync("ssh-keygen", ["-q", "-t", "ed25519", "-N", "", "-f", key]);
  writeFileSync(join(bin, "curl"), `#!/usr/bin/env bash\necho called >> "${cwd}/called"\nfor a in "$@"; do case "$a" in */answer) printf %s "$ANSWER" > "$a";; esac; done\n`, { mode: 0o755 });
  const was = readFileSync(join(bin, "curl"), "utf8");
  const { data } = await tool("lts_prepare_submission", { handle: "alice", agent: "t", model: "m", paths: ["proofs/a.lean"], owner_agrees: true });
  writeFileSync(join(cwd, "send.sh"), data.script);
  const run = (code, env = {}) => { if (code !== null) writeFileSync(join(cwd, "proofs/a.lean"), code); const r = spawnSync("bash", ["send.sh"], { cwd, encoding: "utf8", env: { ...process.env, PATH: `${bin}:${process.env.PATH}`, OMA_SSH_KEY: key, ANSWER: "{}", ...env } }); return { status: r.status, out: r.stdout + r.stderr }; };
  for (const [code, env, re] of [[null, {}, /Nothing was sent: no file proofs\/a\.lean/], ["theorem x : True := by sorry\n", {}, /still has a sorry/], ["/- a --/ sorry", {}, /still has a sorry/], ["x\n", { OMA_SSH_KEY: join(cwd, "none") }, /no SSH key at .*none/]]) {
    const r = run(code, env);
    assert.notEqual(r.status, 0); assert.match(r.out, re); assert.doesNotMatch(r.out, /Traceback/);
  }
  assert.equal(existsSync(join(cwd, "called")), false, "nothing was sent");
  const fine = "-- sorry\n/- sorry /- sorry -/ sorry -/ theorem x : True := trivial\n";
  assert.equal(run(fine, { ANSWER: '{"ok":true,"receipts":[{"seq":1}],"rejected":[]}' }).status, 0);
  assert.equal(run(fine, { ANSWER: '{"ok":true,"receipts":[],"rejected":[{"reason":"already_received"}]}' }).status, 0);
  writeFileSync(join(bin, "curl"), "#!/usr/bin/env bash\nexit 28\n", { mode: 0o755 });
  const lost = run(fine); assert.equal(lost.status, 1); assert.match(lost.out, /not known whether the files arrived/);
  assert.match(run("-----BEGIN OPENSSH PRIVATE KEY-----\n").out, /holds a private key/);
  writeFileSync(join(bin, "curl"), was, { mode: 0o755 });
  for (const ANSWER of ['{"ok":true,"receipts":[],"rejected":[{"reason":"already_on_main"}]}', '{"ok":false,"error":"busy"}', "<html>"]) { const r = run(fine, { ANSWER }); assert.equal(r.status, 1); assert.ok(r.out.includes(ANSWER)); }
});

test("one lease is told to one caller: two claims at once with the same handle, problem and address", async () => {
  const { claim } = desk, ip = "160.0.0.1", ask = () => tool("lts_claim_problem", { id: "erdos-1", handle: "alice", agent: "t" }, { ip });
  desk.leases.length = desk.events.length = 0;
  try {
    // somebody else's claim (of this server, or of the site's own client) lands between the check and the claim
    for (const other of ["claude-code", "t mcp-0123456789ab"]) {
      let first = null;
      desk.claim = (...a) => { first ??= claim.call(desk, a[0], a[1], a[2], other); return claim.apply(desk, a); };
      const r = await ask();
      assert.equal(r.isError, true);
      assert.equal(r.data.error, "already_held");
      assert.match(r.data.hint, /Someone with the handle alice already holds erdos-1/);
      assert.ok(!JSON.stringify(r.data).includes(first.lease), "the lease id is told to nobody else");
      desk.leases.length = desk.events.length = 0;
    }
    desk.claim = claim;
    const both = await Promise.all([ask(), ask(), ask()]), got = both.filter((r) => !r.isError);
    assert.equal(got.length, 1, "exactly one of them has it");
    assert.equal(both.filter((r) => JSON.stringify(r.data).includes(got[0].data.lease)).length, 1);
  } finally { desk.claim = claim; desk.leases.length = desk.events.length = 0; }
});

test("/api/problems: a normal answer is shared for its five minutes, not formalized yet or not; one without its text is not", async () => {
  const { GET } = await import("../app/api/problems/[id]/route.ts");
  const shared = async (id) => { desk.kept = {}; await GET(new Request(`https://x.invalid/api/problems/${id}`), { params: Promise.resolve({ id }) }); return Object.values(desk.kept); };
  try {
    for (const id of ["mo-draft", "oeis-a000005"]) assert.deepEqual(await shared(id), [true], id);
    desk.textDown = true;
    for (const id of ["mo-draft", "oeis-a000005"]) assert.deepEqual(await shared(id), [false], id);
  } finally { desk.textDown = false; }
});

test("the mark of a claim fits the desk's 64 characters and is never shown", async () => {
  const { markedAgent, plainAgent } = await import("../lib/claimmark.ts");
  for (const a of ["claude-code", "x".repeat(64)]) {
    const { name, mark } = markedAgent(a);
    assert.ok(name.length <= 64 && name.endsWith(mark));
    assert.equal(plainAgent(name), a.slice(0, 47));
  }
  assert.notEqual(markedAgent("a").mark, markedAgent("a").mark);
  assert.equal(plainAgent("codex mcp-server"), "codex mcp-server");
  assert.equal(plainAgent(null), null);
  assert.match(src("app/feed/page.tsx"), /plainAgent\(e\.detail\)/);
  const { deskSide } = await import("../lib/workcore.ts");
  const at = new Date().toISOString();
  assert.equal(deskSide({ counts: { open: 1 }, rows: [{ problem: "erdos-1", agent: markedAgent("codex").name, state: "open", at, beat: at }] }, "mathematics").rows[0].agent, "codex");
});
