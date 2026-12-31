/**
 * What the desk may hand out while its solved list is over 5 minutes old (30 Dec 2026, app/api/desk/next). A problem closed through a
 * reduction since then leaves no row and no file of its own, and what is under it is closed with it: only the ledger puts that together, and a
 * request never builds it. So until the list is renewed: no step, and only problems that nobody has split, neither on main (its index, by path
 * range) nor in the database ("reduced" events, by index, uncached). What cannot be read is not handed out.
 */
import * as db from "@/lib/db";
import { submitStore } from "@/lib/submitenv";
import { ON_MAIN_MAX_AGE_MS } from "@/lib/deskonmain";
import { freshMainSnapshot } from "@/lib/mainindex";
import { parseStep, stepAncestors } from "@/lib/steps";
import { twinOf } from "@/lib/taken-core";

// (the index of main is believed up to ON_MAIN_MAX_AGE_MS old, as for a proof on main: a reduction merged since its last sync is not seen
// until the next one, which is the limit the desk already had for what the solved list misses; a shorter one would close the desk between syncs)
export const LATE_MS = 300_000;
const READ_MS = 1500, AGAIN_MS = 60_000, ABOVE_MAX = 12, REDUCED_MAX = 20;
/**
 * The most "events" reads one claim of a step may make (stepFresh); over it the step is not handed out. The line itself takes 2 per problem
 * above the step and 2 for the step (28 at ABOVE_MAX with a twin listing); each OTHER reduction above takes 2 per step of it (4 to 8). 60 is
 * a line 8 deep with three other reductions of four steps (18 + 24), or one 12 deep with four of them.
 */
export const STEP_READS_MAX = 60;
// A "reduced" event as the database writes it (supabase 004 oma_register_reduction): "<problem>.R<n> into <2 to 4> steps".
const REDUCED_RE = /^(\S+\.R\d{1,2}) into ([1-4]) steps$/;

const withTwin = (id: string) => { const t = twinOf(id); return t ? [id, t] : [id]; };
// What this isolate knows: split stays split; not split is asked again after a minute (and always just before a claim: freshCheck).
const SPLIT = new Set<string>(), WHOLE = new Map<string, number>();

/** Which of these problems have a reduction on main (under the id or its twin listing); null when the index cannot tell in time. */
export async function splitOnMain(ids: string[], until: number, fresh = false): Promise<Set<string> | null> {
  const now = Date.now(), all = [...new Set(ids.flatMap(withTwin))];
  const unknown = all.filter((id) => !SPLIT.has(id) && (fresh || now - (WHOLE.get(id) ?? 0) >= AGAIN_MS));
  if (unknown.length) {
    const ms = Math.min(READ_MS, until - now), store = submitStore() as { mainSplit?: (ids: string[], now: Date, maxAgeMs: number) => Promise<string[] | null> } | null;
    if (ms <= 0 || typeof store?.mainSplit !== "function") return null;
    let timer: ReturnType<typeof setTimeout> | undefined;
    const found = await Promise.race([
      store.mainSplit(unknown, new Date(now), ON_MAIN_MAX_AGE_MS).catch(() => null),
      new Promise<null>((res) => { timer = setTimeout(() => res(null), ms); }),
    ]).finally(() => clearTimeout(timer));
    if (!found) return null;
    if (WHOLE.size > 200_000) WHOLE.clear();
    for (const id of unknown) WHOLE.set(id, now);
    for (const id of found) SPLIT.add(id);
  }
  return new Set(ids.filter((id) => withTwin(id).some((x) => SPLIT.has(x))));
}

/** The last reads before a claim: the problem (or its twin listing) settled, or split, in the database or on main. Null: not known. */
export async function freshCheck(id: string, until: number): Promise<"open" | "settled" | "split" | null> {
  // (through the namespace: a stand-in of lib/db.ts without this name still loads)
  const ask = (db as { deskAside?: <T>(fn: string, args: Record<string, unknown>, ms: number) => Promise<T> }).deskAside;
  const ms = Math.min(READ_MS, until - Date.now());
  if (!ask || ms <= 0) return null;
  const any = async (kind: string) => (await Promise.all(withTwin(id).map(async (problem) => {
    const rows = await ask<unknown>("events", { limit: 1, problem, kind }, ms);
    if (!Array.isArray(rows)) throw new Error("not a list");
    return rows.length > 0;
  }))).includes(true);
  try {
    const [settled, reduced, main] = await Promise.all([any("accepted"), any("reduced"), splitOnMain([id], until, true)]);
    return settled ? "settled" : reduced || main?.size ? "split" : main ? "open" : null;
  } catch (e) {
    console.error({ event: "desk_fresh_check", error: String(e).slice(0, 200) });
    return null;
  }
}

/** Which of these steps (or a twin listing) have a proof in the index of main, in one read; null when the index cannot tell by `end`. */
async function provedOnMain(ids: string[], end: number): Promise<Set<string> | null> {
  const ms = end - Date.now(), path = (id: string) => `proofs/${id}.lean`;
  if (ms <= 0) return null;
  let timer: ReturnType<typeof setTimeout> | undefined;
  const snap = await Promise.race([
    freshMainSnapshot(submitStore(), [...new Set(ids.flatMap(withTwin))].map(path), new Date(), ON_MAIN_MAX_AGE_MS).catch(() => null),
    new Promise<null>((res) => { timer = setTimeout(() => res(null), ms); }),
  ]).finally(() => clearTimeout(timer));
  return snap ? new Set(ids.filter((id) => withTwin(id).some((x) => snap.files.has(path(x))))) : null;
}

/**
 * The last reads before a STEP is claimed while the list is over 5 minutes old and under the limit of lib/desklate.ts. The list cannot
 * say what was closed since it was made, so the step is handed out ("open") only when every read answers and:
 *  - neither the step, nor any step or problem above it, nor a twin listing of one of them, has an "accepted" event: "settled";
 *  - the step itself is not split, in the database or on main: "split";
 *  - every OTHER reduction of what is above it ("reduced" events of each problem above and of its twin listing, other than the one this
 *    step stands under) is shown NOT complete: one of its steps H1 to Hn (n as the event says) is open for sure. Open for sure: no
 *    "accepted" event (a proof, a disproof or a closing: the event does not say which), no "reduced" event (a step that is itself split
 *    may be closed through its own steps, which are not followed), no proof and no reduction in the index of main (the ledger closes a
 *    problem from what is merged, also where the database has no event of it), for the step and for a twin listing. A problem is closed
 *    through a reduction only when ALL its steps are proved, so one open step is enough; a reduction with none, or a "reduced" event
 *    whose text cannot be read: "other". Such a closing leaves no row and no file of its own: there the step waits for the list.
 * Null: a read failed or ran out of time (READ_MS for all of it, both rounds), the line above is too long to ask about, it has too many
 * reductions to list, or the reads would be more than STEP_READS_MAX. Proofs on main of the step and of what is above it are the caller's
 * read (app/api/desk/next stepsOnMain).
 * What this cannot see: a proof or reduction merged after the index of main was last made (up to ON_MAIN_MAX_AGE_MS) whose event the
 * database does not have yet, and a reduction on main that the database never registered (no "reduced" event: as before this rule).
 */
export async function stepFresh(id: string, until: number): Promise<"open" | "settled" | "split" | "other" | null> {
  const ask = (db as { deskAside?: <T>(fn: string, args: Record<string, unknown>, ms: number) => Promise<T> }).deskAside;
  const ms = Math.min(READ_MS, until - Date.now()), above = stepAncestors(id);
  if (!ask || ms <= 0 || !above.length || above.length > ABOVE_MAX) return null;
  const end = Date.now() + ms;
  let reads = 0;
  const events = async (problem: string, kind: string, limit: number) => {
    const left = end - Date.now();
    if (left <= 0) throw new Error("out of time");
    if (++reads > STEP_READS_MAX) throw new Error("too many reads");
    const rows = await ask<unknown>("events", { limit, problem, kind }, left);
    if (!Array.isArray(rows)) throw new Error("not a list");
    return rows as { detail?: unknown }[];
  };
  try {
    const line = [id, ...above];
    const [accepted, reduced, main, others] = await Promise.all([
      Promise.all([...new Set(line.flatMap(withTwin))].map((problem) => events(problem, "accepted", 1))),
      Promise.all(withTwin(id).map((problem) => events(problem, "reduced", 1))),
      splitOnMain([id], until, true),
      // line[i] is the step right under above[i]: its reduction is the only one that needs no proof of being incomplete.
      // For each problem above: null (not known), false (a text that cannot be read), or its other reductions as [reduction, steps].
      Promise.all(above.map(async (a, i) => {
        const own = parseStep(line[i])?.reduction, of = withTwin(a), lists = await Promise.all(of.map((problem) => events(problem, "reduced", REDUCED_MAX)));
        if (!own || lists.some((l) => l.length >= REDUCED_MAX)) return null;
        const rest: [string, number][] = [];
        for (let j = 0; j < lists.length; j++) for (const e of lists[j]) {
          const m = typeof e.detail === "string" ? REDUCED_RE.exec(e.detail) : null;
          // (a reduction of another problem than the one asked about is not one this can read)
          if (!m || parseStep(`${m[1]}.H1`)?.parent !== of[j]) return false;
          if (m[1] !== own) rest.push([m[1], Number(m[2])]);
        }
        return rest;
      })),
    ]);
    if (accepted.some((rows) => rows.length)) return "settled";
    if (reduced.some((rows) => rows.length) || main?.size) return "split";
    if (!main || others.includes(null)) return null;
    if (others.includes(false)) return "other";
    // The steps of each other reduction (the same reduction listed twice with two counts: each count is asked for).
    const rest = [...new Map((others as [string, number][][]).flat().map((r) => [r.join(" "), r])).values()]
      .map(([rid, n]) => Array.from({ length: n }, (_, k) => `${rid}.H${k + 1}`));
    if (!rest.length) return "open";
    const steps = [...new Set(rest.flat())], asked = [...new Set(steps.flatMap(withTwin))];
    if (reads + 2 * asked.length > STEP_READS_MAX) return null;
    const any = async (kind: string) => new Set((await Promise.all(asked.map(async (problem) => ((await events(problem, kind, 1)).length ? problem : "")))).filter(Boolean));
    const [done, cut, split, proved] = await Promise.all([any("accepted"), any("reduced"), splitOnMain(steps, Math.min(until, end), true), provedOnMain(steps, end)]);
    if (!split || !proved) return null;
    const open = (step: string) => !split.has(step) && !proved.has(step) && !withTwin(step).some((x) => done.has(x) || cut.has(x));
    return rest.every((list) => list.some(open)) ? "open" : "other";
  } catch (e) {
    console.error({ event: "desk_step_fresh", error: String(e).slice(0, 200) });
    return null;
  }
}
