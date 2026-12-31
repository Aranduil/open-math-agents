import { siteHoldLong, submitLive, submitStore } from "@/lib/submitenv";
import { cachedJSON, inBackground } from "@/lib/edgecache";
import type { DeskHold } from "@/lib/submitcore";
import { acceptHolds } from "@/lib/acceptholds";
import { longHoldCuts, SITE_HOLD_LONG_MS, SITE_HOLD_MS, siteHolds, type LongHold } from "@/lib/taken-core";

/**
 * B(2), 21 Dec 2026: the receipts in the site's queue that keep proof paths from an asker (lib/taken-core.ts siteHolds,
 * the one rule of GET /api/desk/taken and the desk's handouts, app/api/desk/next):
 *   final   accepted for mirroring (while lib/acceptholds.ts says those holds are on), or accepted by the checking server
 *           and still open (checked): ONE shared set for every asker and path (lib/submitstore.ts deskFinalHolds, partial
 *           indexes only), cached FINAL_TTL_S seconds (this isolate, then the data centre's cache)
 *   window  another author's receipt of the last SITE_HOLD_MS (not a capped handle): per path and handle the earliest of
 *           the window (deskWindowHolds, read from the window's first receipt number on, so a path's older receipts are
 *           not scanned), kept per path in this isolate PATH_TTL_MS whatever the asker (the asker is applied here)
 * Review r1 (desk-site-held 9c52054), P1-A: every read runs inside the request's Budget (QUEUE_BUDGET_MS, at most
 * QUEUE_BUDGET_READS reads): once spent, the paths not known yet are answered "not held" (fail open, as the index of
 * main) and nothing more is read. P1-B: per-path memory instead of a key per random set of candidates. P1-C: knownHold
 * answers from memory without a read, so the desk skips known holds before drawing (lib/deskonmain.ts pickOffMain).
 */
export const QUEUE_BUDGET_MS = 1500;
/** The same budget when the desk fails closed: a budget that runs out is then a 503 (nobody gets a problem), not an early
 * handout, so waiting costs less than giving up. An isolate's first request makes about 7 reads one after the
 * other, each a round trip to the database's region, while it may be busy with other requests (22 Dec: 13,000 answers
 * 503 in a day). The client waits 30 s (tools/oma.sh next). */
export const STRICT_BUDGET_MS = 5000;
export const QUEUE_BUDGET_READS = 16;   // (10 in r3: 5 batches of 24 held paths spent it and gave a 503 on a healthy queue)
export const _QUEUE_BUDGET_NOTE = 0;   // (6 until 21 Dec: fail closed, a spent budget is a 503, and 3 rounds + 3 extra batches read up to 8)
export const FINAL_TTL_S = 60;
export const PATH_TTL_MS = 30_000;
const PATH_MAX = 50_000;
const WINDOW_SEQ_STEP_MS = 10 * 60_000;

/** maxDeadline: the end of the whole request's time (app/api/desk/next REQUEST_MS): the budget never runs past it, however
 * late it starts. why: the first thing that kept the queue from answering, for the logs: "budget" (the clock ran out),
 * "request" (the request's own time did), "reads" (QUEUE_BUDGET_READS), "failed" (a read threw), "truncated". */
export type Budget = { deadline: number; reads: number; spent: boolean; acc?: boolean; live?: boolean; ms?: number; maxDeadline?: number;
  why?: "budget" | "request" | "reads" | "failed" | "truncated"; longWould?: number };
/**
 * A request's budget for the queue's reads. Its clock starts at the first queue check (startBudget), not when the
 * request starts (desk-fail-closed review r1 P1-C: rate limiting, stats and routing before the first check spent it, and
 * a healthy request then answered 503). `now` given: started then (tests).
 */
export const queueBudget = (ms = QUEUE_BUDGET_MS, now?: number, maxDeadline?: number): Budget =>
  ({ deadline: now === undefined ? 0 : Math.min(now + ms, maxDeadline ?? Infinity), reads: 0, spent: false, ms, maxDeadline });
/** Starts the budget's clock if it has not started; its deadline (never past maxDeadline). */
export function startBudget(b: Budget, now = Date.now()): number {
  if (!b.deadline) b.deadline = Math.min(now + (b.ms ?? QUEUE_BUDGET_MS), b.maxDeadline ?? Infinity);
  return b.deadline;
}

/** f() within what is left of the budget; null when it is spent or runs out meanwhile (f then goes on unawaited). */
async function within<T>(b: Budget, f: () => Promise<T>, counted = true): Promise<T | null> {
  if (b.spent) return null;
  const left = startBudget(b) - Date.now();
  const outOfTime = () => { b.spent = true; b.why ??= b.maxDeadline !== undefined && b.deadline >= b.maxDeadline ? "request" : "budget"; };
  if (left <= 0) { outOfTime(); return null; }
  if (counted && b.reads >= QUEUE_BUDGET_READS) { b.spent = true; b.why ??= "reads"; return null; }
  if (counted) b.reads++;
  let timer: ReturnType<typeof setTimeout> | undefined;
  const out = new Promise<null>((res) => { timer = setTimeout(() => { outOfTime(); res(null); }, left); });
  const work = f();
  work.catch(() => {});   // (a read that fails after the budget ran out is not an unhandled rejection)
  try { return await Promise.race([work, out]); } catch (e) { b.why ??= "failed"; throw e; } finally { clearTimeout(timer); }
}

type Win = { seq: number; handle: string; receivedAt: string };
const WINDOW = new Map<string, { at: number; list: Win[]; long: boolean }>();
/** SITE_HOLD_LONG (lib/taken-core.ts): the handles' cuts, read at most every LONG_TTL_S (this isolate, then the data
 * centre's cache). Not readable: no long hold (the 24-hour rule alone, as before), never a 503. */
export const LONG_TTL_S = 600;
let LONG: { at: number; cut: Map<string, number> } | null = null;
let LONG_MODE: "on" | "count" | "off" = "off";
/** The long hold in force now (SITE_HOLD_LONG "on" and its cuts known), for siteHolds; else undefined (as before). */
export function currentLongHold(now = Date.now()): LongHold | undefined {
  // (cuts at most 2 x LONG_TTL_S old: a handle that crosses the cap is capped within 20 minutes; review r1 P2)
  return LONG_MODE === "on" && LONG && now - LONG.at <= 2 * LONG_TTL_S * 1000 ? { cut: LONG.cut } : undefined;
}
/** (tests) */
export function setLongHoldForTests(mode: "on" | "count" | "off", cut: Map<string, number> | null, now = Date.now()) {
  LONG_MODE = mode; LONG = cut ? { at: now, cut } : null;
}
let FINAL: { at: number; acc: boolean; holds: Record<string, DeskHold>; truncated?: boolean } | null = null;

/** (tests) */
export function forgetDeskHolds() { WINDOW.clear(); FINAL = null; LONG = null; LONG_MODE = "off"; LONG_READING = null; LONG_FAIL_AT = 0; COUNT_LOG = { at: 0, would: 0, asked: 0 }; }

function windowHold(path: string, by: string, capped: ReadonlySet<string>, now: number, long = currentLongHold(now)): DeskHold | null | undefined {
  const w = WINDOW.get(path);
  // (read for the other window length: not known for this one)
  if (!w || now - w.at > PATH_TTL_MS || w.long !== (LONG_MODE !== "off")) return undefined;
  if (!by) return null;
  return w.list.find((e) => siteHolds(e, by, now, capped, long)) ?? null;
}
const finalHold = (path: string, now: number) => (FINAL && now - FINAL.at <= 5 * FINAL_TTL_S * 1000 ? FINAL.holds[path] ?? null : null);

/** From memory only, no read: the hold on this path for `by` if one is known, else null (unknown counts as not held). */
export function knownHold(path: string, by: string, capped: ReadonlySet<string>, now = Date.now()): DeskHold | null {
  return finalHold(path, now) ?? windowHold(path, by, capped, now) ?? null;
}
/** The handles' cuts for the long hold, refreshed every LONG_TTL_S in the BACKGROUND (review r1 P1: never inside the
 * request's budget, so a slow or failing read can never make a 503 nor spend the budget of the holds' own reads): the
 * request goes on with the cuts it has; none yet (a new isolate): no long hold for that request (the 24-hour rule).
 * Review r2 P1s: the read runs in the request's waitUntil (edgecache inBackground), so it is not dropped with the
 * response; the in-flight mark carries its start, and a mark older than LONG_STALE_MS is taken as dropped all the same
 * (a promise the runtime dropped never settles, so its finally never clears the mark); and it starts only once this
 * isolate's store is initialised (store.initialized), after the request's own reads, so it never owns store.init().
 * A failed or truncated read waits LONG_TTL_S before the next try (r2 P2: no rescan on every request). */
let LONG_READING: { p: Promise<void>; at: number } | null = null;
let LONG_FAIL_AT = 0;
export const LONG_READ_MS = 5000;
const LONG_STALE_MS = 2 * LONG_READ_MS + 5000;
function refreshLongCuts(store: NonNullable<ReturnType<typeof submitStore>>, now: number) {
  if (LONG_READING && now - LONG_READING.at <= LONG_STALE_MS) return LONG_READING.p;
  if (LONG && now - LONG.at <= LONG_TTL_S * 1000) return null;
  if (now - LONG_FAIL_AT < LONG_TTL_S * 1000) return null;
  if (!store.initialized) return null;
  const step = Math.floor(now / (LONG_TTL_S * 1000)) * LONG_TTL_S * 1000;
  let timer: ReturnType<typeof setTimeout> | undefined;
  const read = cachedJSON(`desk-long-cuts:v1:${step}`, LONG_TTL_S, async () => {
    const r = await store.deskLongHoldRows(new Date(step - SITE_HOLD_LONG_MS).toISOString(), new Date(step - SITE_HOLD_MS).toISOString());
    // (more rows than the read's limit: the cuts would be wrong, so none, review r1 P2)
    if (r.truncated) throw new Error("deskLongHoldRows: truncated");
    const cut = longHoldCuts(r.rows);
    const kept = r.rows.filter((x) => { const c = cut.get(x.handle.toLowerCase()); return c === undefined || x.seq <= c; });
    console.log(`desk long hold (${LONG_MODE}): ${r.rows.length} receipts past 24 h in the queue, ${kept.length} would hold after the cap of ${cut.size} handles`);
    return { at: step, cut: Object.fromEntries(cut) };
  });
  read.catch(() => {});
  const mark: { p: Promise<void>; at: number } = { p: Promise.resolve(), at: now };
  mark.p = Promise.race([read, new Promise<null>((res) => { timer = setTimeout(() => res(null), LONG_READ_MS); })])
    .then((v) => {
      if (v) LONG = { at: Math.min(Date.now(), Number(v.at) || Date.now()), cut: new Map(Object.entries(v.cut as Record<string, number>).map(([k, n]) => [k, Number(n)])) };
      else LONG_FAIL_AT = Date.now();
    }, () => { LONG_FAIL_AT = Date.now(); /* kept as it was: without cuts, no long hold */ })
    .finally(() => { clearTimeout(timer); if (LONG_READING === mark) LONG_READING = null; });
  LONG_READING = mark;
  inBackground(mark.p, "desk long cuts");
  return mark.p;
}
/** (tests) the background read of the cuts, to wait for it */
export const longCutsSettled = () => LONG_READING?.p ?? Promise.resolve();
// (SITE_HOLD_LONG "count": the candidates "on" would hold, summed and logged at most once a minute per isolate, r1 P2)
let COUNT_LOG = { at: 0, would: 0, asked: 0 };

/**
 * The holds on these paths for `by` (siteHolds applied), reading what memory does not know within the budget. Without
 * `by`: final holds only. null when the queue cannot tell at all (no store, not live, nothing readable in the budget).
 */
export async function readDeskHolds(paths: string[], by: string, capped: ReadonlySet<string>, b: Budget, now = Date.now(), strict = false): Promise<Map<string, DeskHold> | null> {
  const store = submitStore();
  // (strict: a site without the submission store has no queue, so nothing is held there: empty, not "cannot tell")
  if (!paths.length) return null;
  if (!store) return strict ? new Map() : null;
  // (the live switch and the acceptance holds read once per request, r2 P2: not again for every lookup)
  // (strict: a switch that could not be read is "cannot tell", not shadow mode: submitLive's fallback after a failed KV
  // read is false, which strict would take as "nothing held"; the independent review of r4)
  b.live ??= (await within(b, () => (strict ? submitLive({ strict: true }) : submitLive()), false)) ?? undefined;
  // strict (the fail-closed desk, desk-fail-closed r1 P1-D): a site in SHADOW mode queues nothing, so it holds nothing
  // (an empty answer, not "cannot tell"); the switch unreadable is still null
  if (strict && b.live === false) return new Map();
  if (!b.live) return null;
  b.acc ??= (await within(b, () => acceptHolds(), false)) ?? undefined;
  // SITE_HOLD_LONG: the window reaches back SITE_HOLD_LONG_MS ("on" applies it, "count" only logs it)
  LONG_MODE = siteHoldLong();
  const longWin = LONG_MODE !== "off";
  const acc = b.acc ?? false;
  if (!FINAL || FINAL.acc !== acc || now - FINAL.at > FINAL_TTL_S * 1000) {
    try {
      const v = await within(b, () => cachedJSON(`desk-final-holds:v1:${acc ? "acc" : "-"}`, FINAL_TTL_S, async () => {
        const r = await store.deskFinalHolds(acc);
        return { at: Date.now(), holds: Object.fromEntries(r.holds), truncated: r.truncated };
      }));
      if (v) FINAL = { at: Math.min(now, Number(v.at) || now), acc, holds: v.holds as Record<string, DeskHold>, truncated: v.truncated === true };
    } catch { /* keep what is known */ }
  }
  const ps = [...new Set(paths)].slice(0, 200);
  const need = by ? ps.filter((p) => !finalHold(p, now) && windowHold(p, by, capped, now) === undefined) : [];
  let windowRead = !need.length;
  if (need.length) {
    try {
      const back = longWin ? SITE_HOLD_LONG_MS : SITE_HOLD_MS;
      const since = new Date(now - back).toISOString();
      const step = new Date(Math.floor((now - back) / WINDOW_SEQ_STEP_MS) * WINDOW_SEQ_STEP_MS).toISOString();
      const from = await within(b, () => cachedJSON(`desk-window-seq:v1:${step}`, WINDOW_SEQ_STEP_MS / 1000, async () => ({ seq: await store.receiptSeqAtOrAfter(step) })));
      // (long: per path and handle the earliest of the last SITE_HOLD_MS too, not only of the long window, review r1 P1:
      // a newer receipt of the last 24 h must still hold when the older one does not)
      const rows = from ? await within(b, () => longWin
        ? store.deskWindowHolds(need, Number(from.seq) || 1, since, new Date(now - SITE_HOLD_MS).toISOString())
        : store.deskWindowHolds(need, Number(from.seq) || 1, since)) : null;
      if (rows) {
        if (WINDOW.size + need.length > PATH_MAX) WINDOW.clear();
        for (const p of need) WINDOW.set(p, { at: now, list: rows.get(p) ?? [], long: longWin });
        windowRead = true;
      }
    } catch { /* unknown: not held */ }
  }
  // (after the request's own reads, so the store is initialised by them, never by the background read: review r2 P1)
  if (longWin && by) void refreshLongCuts(store, now);
  // (a path read for the other window length does not count, review r1 P2; nor one read too long ago, r2 P2)
  if (!FINAL && !ps.some((p) => { const w = WINDOW.get(p); return w?.long === longWin && now - w.at <= PATH_TTL_MS; })) return null;   // (nothing could be read: the queue cannot tell)
  // strict (r1 P1-D reverse): every part must be known: the final holds (within their use limit) and the window of each
  // path asked about; a part that could not be read is "cannot tell", never "not held"
  // strict (r4, Jannes's 20,001st pending mirror): the final holds are read up to a limit (submitstore deskFinalHolds,
  // 20,000 rows of each kind); a truncated set may miss the hold of a path asked about, so it is "cannot tell" too
  // (b.acc undefined: whether the acceptance holds are on could not be read, which is not "off": a final set kept from
  // when they were off would then pass for the answer)
  if (strict && FINAL?.truncated) b.why ??= "truncated";
  if (strict && (!windowRead || b.acc === undefined || !FINAL || FINAL.truncated || FINAL.acc !== acc || now - FINAL.at > 5 * FINAL_TTL_S * 1000)) return null;
  const out = new Map<string, DeskHold>();
  const long = currentLongHold(now);
  for (const p of ps) {
    const e = knownHold(p, by, capped, now);
    if (e && siteHolds(e, by, now, capped, long)) out.set(p, e);
  }
  // SITE_HOLD_LONG "count": the paths asked about that "on" would hold and today's rule does not, logged
  // (cuts as fresh as "on" would need them, r2 P2)
  if (LONG_MODE === "count" && by && LONG && now - LONG.at <= 2 * LONG_TTL_S * 1000) {
    const would = { cut: LONG.cut };
    let n = 0;
    for (const p of ps) {
      if (out.has(p)) continue;
      const w = WINDOW.get(p);
      if (w?.long && w.list.some((e) => siteHolds(e, by, now, capped, would))) n++;
    }
    b.longWould = (b.longWould ?? 0) + n;
    COUNT_LOG.would += n; COUNT_LOG.asked += ps.length;
    if (COUNT_LOG.would && now - COUNT_LOG.at >= 60_000) {
      console.log(`desk long hold (count): ${COUNT_LOG.would} of ${COUNT_LOG.asked} candidates asked about would be held`);
      COUNT_LOG = { at: now, would: 0, asked: 0 };
    }
  }
  return out;
}

/** MCP shortlists also need ordinary receipts without an asker and the asker's own files for 30 days.
 * Use the strict final read, then one fresh, path-bounded window for all three time bands. Never put
 * these longer rows in the desk's per-path cache or use a cached negative to recommend a problem. */
export async function shortlistHolds(proofs: string[], statements: string[], now: number) {
  const store = submitStore(), b = queueBudget();
  if (!store || !proofs.length || proofs.length + statements.length > 90) return null;
  const final = await readDeskHolds(proofs, "", new Set(), b, now, true);
  if (!final || b.live !== true || b.why || !FINAL || now - FINAL.at > FINAL_TTL_S * 1000) return null;
  const from = (ms: number) => new Date(now - ms).toISOString();
  const bands = [from(SITE_HOLD_MS)];
  if (LONG_MODE === "on") bands.unshift(from(SITE_HOLD_LONG_MS));
  if (statements.length) bands.unshift(from(30 * 86_400_000));
  // Same indexed lower bound as the desk, including for popular paths with a long receipt history.
  const step = new Date(Math.floor(Date.parse(bands[0]) / WINDOW_SEQ_STEP_MS) * WINDOW_SEQ_STEP_MS).toISOString();
  const start = await within(b, () => cachedJSON(`desk-window-seq:v1:${step}`, WINDOW_SEQ_STEP_MS / 1000, async () => ({ seq: await store.receiptSeqAtOrAfter(step) }))).catch(() => null);
  const rows = start && await within(b, () => store.deskWindowHolds([...proofs, ...statements], start.seq, bands[0], ...bands.slice(1))).catch(() => null);
  if (LONG_MODE === "on") void refreshLongCuts(store, now);
  const long = currentLongHold(now);
  return { final, rows, long, complete: !!rows && (LONG_MODE !== "on" || !!long) };
}
