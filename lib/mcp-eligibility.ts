import { shortlistHolds } from "@/lib/deskholds";
import { ON_MAIN_MAX_AGE_MS } from "@/lib/deskonmain";
import { eventOnAt, inEvent } from "@/lib/event";
import { freshMainSnapshot } from "@/lib/mainindex";
import { getPending, pendingCapped, pendingComplete } from "@/lib/pendingprs";
import { SITE } from "@/lib/site";
import { STEP_RE } from "@/lib/steps";
import { submitStore } from "@/lib/submitenv";
import { siteHolds, twinOf } from "@/lib/taken-core";

const proof = (id: string) => `proofs/${id}.lean`;
const statement = (id: string) => `statements/${id}.lean`;
type Waiting = { why: string; pr?: number; by?: string; since?: string; passed?: boolean };
export const COVERAGE = "Checks include the site's proof queue. The desk checks again and can see newer acceptances or splits. null: a source was incomplete. A late proof list leaves steps and split problems uncertain.";

/** At most 30 candidates, their twins and (for an identified asker) their own statements: one window query.
 * Ancestors only need the main index. Keep positive evidence even when another source is missing. */
export async function eligibility(ids: string[], handle: string | undefined, unread: string[],
  above: string[] = [], late: boolean | Promise<boolean> = false, stepsLate: boolean | Promise<boolean> = late) {
  const now = Date.now(), observedAt = new Date(now).toISOString();
  const taken: Record<string, Waiting> = Object.create(null);
  const own = new Map<string, { receipt: string; since: string }>();
  const paused = new Set<string>();
  if (!ids.length) return { taken, own, observedAt, paused };
  const all = [...new Set(ids.flatMap((id) => [id, twinOf(id) ?? id]))];
  const mainIds = [...new Set([...all, ...above])];
  if (mainIds.length > 200) unread.push("proofs on main above these steps");
  // Only the main-index projection depends on the date. Pending and queue reads can start immediately.
  // (late: the list is dated, so a split problem is uncertain; stepsLate: it is past the limit of lib/desklate.ts, so a step is too)
  const [pending, main, queue, dated, noStep] = await Promise.all([
    getPending().catch(() => null),
    Promise.resolve(late).then((old) => freshMainSnapshot(submitStore(), mainIds.slice(0, 200).map(proof), new Date(now), ON_MAIN_MAX_AGE_MS, old ? all : undefined)),
    shortlistHolds(all.map(proof), handle ? ids.map(statement) : [], now).catch(() => null),
    late, stepsLate,
  ]);
  if (!pending || !pendingComplete(pending)) unread.push("open pull requests and recent submissions");
  if (!main) unread.push("proofs on main");
  else if (dated && !main.splits) unread.push("reductions on main");
  if (!queue?.complete) unread.push("files waiting at the site");
  if (handle && !queue?.rows) unread.push("your own files waiting at the site");
  const capped = pendingCapped(), me = handle?.toLowerCase() ?? "";
  for (const id of mainIds) if (main?.files.has(proof(id))) taken[id] = { why: "on_main" };
  for (const id of ids) {
    const twin = twinOf(id), names = twin ? [id, twin] : [id], paths = names.map(proof);
    // A closure through child proofs leaves no parent proof file. See lib/deskclosed.ts.
    if (STEP_RE.test(id) ? noStep : dated && names.some((x) => main?.splits?.has(x))) paused.add(id);
    if (names.some((x) => taken[x]?.why === "on_main")) { taken[id] = { why: "on_main" }; continue; }
    // Same priority as siteHeld in desk/next: an event never exempts a final on either listing.
    const final = paths.map((p) => queue?.final.get(p)).find((r) => r?.accepted || r?.checked);
    const exempt = eventOnAt(now) && inEvent(id);
    // A named handout checks pending.has even for the asker's own PR or submit event.
    const pr = !exempt && names.map((x) => pending?.get(x)).find(Boolean);
    const rows = paths.flatMap((p) => queue?.rows?.get(p) ?? []);
    const file = final ?? (!exempt && rows.find((r) => siteHolds(r, me, now, capped, queue?.long)));
    if (me) {
      const mine = rows.concat(queue?.rows?.get(statement(id)) ?? []).find((r) => r.handle.toLowerCase() === me);
      if (mine) own.set(id, { receipt: `${SITE}/r/${mine.seq}`, since: mine.receivedAt });
    }
    if (pr && !final) taken[id] = { why: "pending", pr: pr.pr, by: me ? pr.by : undefined, since: pr.since, passed: !!pr.ok };
    else if (file) taken[id] = { why: "site", ...(me ? { by: file.handle, since: file.receivedAt } : {}), passed: !!final };
  }
  return { taken, own, observedAt, paused };
}
