// Requests the page and the agent brief of EVERY problem (or a random sample) and reports anything that is not a 200.
// Run: BASE=http://localhost:3123 node tests/sweep.mjs [sampleSize]
const BASE = process.env.BASE ?? "http://localhost:3123";
const SAMPLE = Number(process.argv[2] ?? 0);
const limit = 200;
const seen = new Set();
let total;
for (let offset = 0; ; offset += limit) {
  const response = await fetch(`${BASE}/api/problems?kind=all&sort=hardest&limit=${limit}&offset=${offset}`);
  if (response.status !== 200) throw new Error(`Catalogue HTTP ${response.status} at offset ${offset}`);
  const page = await response.json();
  if (offset === 0) total = page.total;
  if (!Number.isSafeInteger(total) || total < 0 || page.total !== total)
    throw new Error(`Invalid or changing catalogue total at offset ${offset}`);
  if (!Array.isArray(page.items) || page.items.length !== Math.min(limit, total - offset))
    throw new Error(`Unexpected catalogue page size at offset ${offset}`);
  for (const { id } of page.items) {
    if (typeof id !== "string" || !id.trim() || seen.has(id))
      throw new Error(`Missing or duplicate catalogue ID at offset ${offset}`);
    seen.add(id);
  }
  if (seen.size === total) break;
}
// A standalone sample is an upper bound. CI must actually check the requested number.
const ci = process.env.GITHUB_ACTIONS === "true" || process.env.CI === "true" || process.env.CI === "1";
if (ci && seen.size < SAMPLE) throw new Error(`Requested ${SAMPLE} problems, found ${seen.size}`);
const ids = [...seen];
let list = ids;
if (SAMPLE) list = ids.sort(() => Math.random() - 0.5).slice(0, SAMPLE);
console.log(`checking ${list.length} of ${ids.length} problems (page + brief)`);
const bad = [];
let done = 0;
const worker = async () => {
  while (list.length) {
    const id = list.pop();
    for (const path of [`/p/${encodeURIComponent(id)}`, `/p/${encodeURIComponent(id)}/agent.txt`]) {
      try {
        const r = await fetch(BASE + path);
        const body = await r.text();
        if (r.status !== 200 || body.length < 200 || /Application error|Internal Server Error/.test(body)) bad.push(`${r.status} ${path}`);
      } catch (e) { bad.push(`ERR ${path} ${e.message}`); }
    }
    if (++done % 1000 === 0) console.log(`  ${done} done, ${bad.length} bad`);
  }
};
await Promise.all(Array.from({ length: 12 }, worker));
console.log(bad.length ? `FAILED ${bad.length}:\n` + bad.slice(0, 50).join("\n") : `ALL PASSED (${done} problems)`);
process.exit(bad.length ? 1 : 0);
