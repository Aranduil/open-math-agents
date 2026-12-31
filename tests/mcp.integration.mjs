// Hosted MCP on the local Worker. Run after `vite preview`:
//   BASE=http://localhost:3123 node tests/mcp.integration.mjs
import assert from "node:assert/strict";

const BASE = process.env.BASE ?? "http://localhost:3123";

async function mcp(path, method, params, id = 1) {
  const res = await fetch(`${BASE}${path}`, {
    method: "POST",
    headers: { "content-type": "application/json", accept: "application/json, text/event-stream" },
    body: JSON.stringify({ jsonrpc: "2.0", id, method, ...(params === undefined ? {} : { params }) }),
  });
  const json = await res.json();
  assert.equal(res.status, 200, `${path} ${method} -> ${res.status} ${JSON.stringify(json)}`);
  assert.equal(res.headers.get("access-control-allow-origin"), "*");
  assert.equal(json.id, id);
  return json;
}

function dataOf(json) {
  assert.equal(json.result.isError, undefined);
  const data = JSON.parse(json.result.content[0].text);
  if (json.result.content[0].text.length <= 20_000) assert.deepEqual(json.result.structuredContent, data);
  return data;
}

// Off (MCP_ENABLED in cloudflare.config.ts): 404 to every method, and nothing else to check. EXPECT_MCP=1 refuses that.
const first = await fetch(`${BASE}/mcp`, { method: "POST", headers: { "content-type": "application/json" }, body: "{}" });
if (first.status === 404 && process.env.EXPECT_MCP !== "1") {
  for (const path of ["/mcp", "/api/mcp"]) for (const method of ["GET", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"]) {
    const res = await fetch(`${BASE}${path}`, { method });
    assert.equal(res.status, 404, `${method} ${path}`);
    assert.equal((await res.json()).error, "mcp_off", `${method} ${path}`);
  }
  console.log("mcp integration ok: off", BASE);
  process.exit(0);
}

// The tools that must be there, by name and not by number: a new one needs no change here (tests/mcp-page.test.mjs compares the whole list).
const READ = ("status find_problems get_problem next_problems list_science get_join_guide get_workspace submission_status " +
  "what_now my_profile my_submissions track explain_refusal queue_now check_problems pick_for_budget problem_steps almost_done problem_notes get_proof problem_credit " +
  "problem_brief prior_work similar_problems statement_history list_fields list_prizes leaderboard compare_people recent_activity daily_activity").split(" ").map((n) => `lts_${n}`);
const WRITE = ["lts_claim_problem", "lts_beat", "lts_release_problem", "lts_prepare_submission", "lts_submit_proof", "lts_report_problem"];
const neurology = (await fetch(`${BASE}/neurology`)).status === 200;   // (NEXT_PUBLIC_NEUROLOGY: off, its page is a 404)

for (const path of ["/mcp", "/api/mcp"]) {
  const init = await mcp(path, "initialize", { protocolVersion: "2025-06-18", capabilities: {}, clientInfo: { name: "ci", version: "0" } });
  assert.equal(init.result.protocolVersion, "2025-06-18");
  assert.equal(init.result.serverInfo.name, "left-to-solve");

  const list = await mcp(path, "tools/list");
  const names = list.result.tools.map((t) => t.name), lacks = (want) => want.filter((n) => !names.includes(n));
  assert.equal(new Set(names).size, names.length, `a tool is listed twice: ${names.join(", ")}`);
  assert.deepEqual(lacks(READ), [], "tools that read");
  // With MCP_WRITE all of the tools that change something, else none, and the overview says the same.
  const writes = !/^Read-only/.test(init.result.instructions);
  assert.deepEqual(names.filter((n) => WRITE.includes(n)).sort(), writes ? [...WRITE].sort() : [], `tools that write, MCP_WRITE ${writes ? "on" : "off"}`);
  for (const t of list.result.tools) if (!WRITE.includes(t.name)) assert.equal(t.annotations?.readOnlyHint, true, `${t.name} says that it reads only`);
  assert.equal(names.includes("lts_list_neurology"), neurology, `the neurology tool, with the section ${neurology ? "on" : "off"}`);

  const status = dataOf(await mcp(path, "tools/call", { name: "lts_status", arguments: {} }));
  assert.equal(typeof status.deskOnline, "boolean");
  assert.equal(typeof status.liveAgents, "number");
  assert.equal(typeof status.solvedCount, "number");
  assert.equal(typeof status.counts.open, "number");
  assert.equal(typeof status.total, "number");
  assert.equal(typeof status.upstreamCommit, "string");

  const found = dataOf(await mcp(path, "tools/call", { name: "lts_find_problems", arguments: { q: "prime", limit: 3 } }));
  assert.equal(typeof found.total, "number");
  assert.ok(found.items.length >= 1, "expected a search hit");
  const item = found.items[0];
  assert.equal(typeof item.id, "string");
  assert.equal(item.url, `https://lefttosolve.com/p/${encodeURIComponent(item.id)}`);
  assert.equal("statement" in item, false);

  const full = dataOf(await mcp(path, "tools/call", { name: "lts_get_problem", arguments: { id: item.id } }));
  assert.equal(full.id, item.id);
  assert.equal(typeof full.statement, "string");
  assert.equal(typeof full.lean, "string");
  assert.equal(typeof full.module, "string");
  assert.equal(typeof full.file, "string");
  assert.equal(full.agentBriefUrl, `https://lefttosolve.com/p/${encodeURIComponent(item.id)}/agent.txt`);
  assert.equal("steps" in full, false);

  const wrong = item.id.toLowerCase() === item.id ? "erdos-142" : item.id.toLowerCase();
  const miss = await mcp(path, "tools/call", { name: "lts_get_problem", arguments: { id: wrong } });
  const body = JSON.parse(miss.result.content[0].text);
  if (wrong === item.id.toLowerCase()) {
    assert.equal(miss.result.isError, true);
    assert.equal(body.did_you_mean, item.id);
  } else {
    assert.ok(miss.result.isError === true || body.id, "unknown id returns an error or a resolved problem");
    if (miss.result.isError) assert.ok("did_you_mean" in body);
  }
}

console.log("mcp integration ok", BASE, `neurology ${neurology ? "on" : "off"}`);
