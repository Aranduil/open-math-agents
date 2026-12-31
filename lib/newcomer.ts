/**
 * Easier problems first for people who have not landed anything yet (27 Dec 2026, Phase B ask: 89 of 337 people took 3 or
 * more problems in 24 hours and got nothing accepted). When the desk (app/api/desk/next) is asked for nothing specific
 * (no problem, kind, level, source or field) by a handle that has no accepted result yet, or whose last 3 finished
 * leases were all released as too_hard, it draws from the easiest fifth of what it would draw from, then the easiest
 * half, then everything, as before. The levels are relative to the problems open now, not fixed difficulties: the fixed
 * warm-up level (difficulty under 20) has no open problem of the default kind today (27 Dec: 0 of 178 known problems not on
 * main; review of 17f10d22). Within a level the usual choice applies (least crowded), except that a problem this handle
 * released lately, or that many handed back with no progress (lib/norepeat.ts ranks 1 and 2), is not dealt from an easier
 * level: the next level is tried instead.
 *
 * The switch, OFF by default: the Worker variable DESK_NEWCOMER = "1", or the DESK_KV key NEWCOMER_ON_KEY (any value; kept
 * across the hourly deploy), turns it on; the DESK_KV key NEWCOMER_OFF_KEY turns it off whatever the rest says. Off, or
 * when the database cannot tell (the 065 migration not applied, a read that fails or is late), the desk draws as before.
 *
 * Steps first (review of b6c2dcc0, 27 Dec: only 354 known results left, none under difficulty 20; 32 of the 34 first results
 * of the last 24 hours were steps): such a handle is dealt a young open step first (newcomerSteps), then any open step, and
 * only with no step to hand out the easier problems above.
 *
 * Pure (no Workers imports), so node --test runs it.
 */

/** The easier levels tried in turn: the easiest fifth, then the easiest half of the candidates by difficulty; then all. */
export const NEWCOMER_SHARES = [0.2, 0.5] as const;
/** An easier level with fewer problems than this left (after the rank filter) is skipped: a handful of problems that every
 * newcomer is sent to is worse than the next level (their agent's review of b6c2dcc0, 27 Dec 2026). */
export const NEWCOMER_MIN_LEVEL = 8;
/** Released as too_hard this many times in a row (the handle's latest finished leases): easier problems again. */
export const TOO_HARD_STREAK = 3;
/** How long a request waits for the handle's state (one indexed read, kept 60 s per handle). */
export const NEWCOMER_MS = 1500;
export const NEWCOMER_ON_KEY = "desk:newcomer-on:v1";
export const NEWCOMER_OFF_KEY = "desk:newcomer-off:v1";

/** The database's answer (supabase/migrations/065 oma_newcomer_state, lib/deskd1.ts newcomer_state): whether the handle has
 * an accepted solution, and its latest finished leases, newest first. */
export type NewcomerState = { accepted: boolean; recent: { status: string; reason: string | null }[] };

/** The switch's value: on only for "1". */
export function newcomerOn(v: unknown): boolean {
  return String(v ?? "").trim() === "1";
}

/** The database's answer checked, or null when it is not one (then the desk draws as before). */
export function newcomerStateOf(v: unknown): NewcomerState | null {
  if (!v || typeof v !== "object" || Array.isArray(v)) return null;
  const o = v as { accepted?: unknown; recent?: unknown };
  if (typeof o.accepted !== "boolean" || !Array.isArray(o.recent)) return null;
  const recent = o.recent
    .filter((r): r is { status: unknown; reason: unknown } => !!r && typeof r === "object")
    .map((r) => ({ status: String(r.status ?? ""), reason: typeof r.reason === "string" ? r.reason : null }));
  return { accepted: o.accepted, recent };
}

export type NewcomerWhy = "no_accepted_result" | "too_hard_streak" | null;
/** Why the desk deals this handle easier problems first, or null when it does not. */
export function newcomerWhy(s: NewcomerState | null | undefined): NewcomerWhy {
  if (!s) return null;
  if (!s.accepted) return "no_accepted_result";
  const last = s.recent.slice(0, TOO_HARD_STREAK);
  if (last.length === TOO_HARD_STREAK && last.every((r) => r.status === "released" && r.reason === "too_hard")) return "too_hard_streak";
  return null;
}

/** Only a request that names nothing: no problem, kind, level, source or field. */
export function asksNothingSpecific(get: (k: string) => string): boolean {
  return ["problem", "kind", "level", "source", "field"].every((k) => !get(k));
}

/** A request whose only named thing is the default kind (kind=known, what tools/fleet.sh asks for by default): no problem,
 * level, source or field. With no known result left to hand out it is drawn on among every kind, as the request that
 * names nothing (app/api/desk/next/route.ts, mayWiden); it gets no newcomer handling (it named a kind). */
export function asksOnlyKnown(get: (k: string) => string): boolean {
  return get("kind") === "known" && ["problem", "level", "source", "field"].every((k) => !get(k));
}

/** A request for steps that names nothing else (the join page's START HERE line, tools/oma.sh next --kind step): a newcomer
 * gets the young steps first there too, with no fallback to another kind (they asked for steps). */
export function asksOnlySteps(get: (k: string) => string): boolean {
  return get("kind") === "step" && ["problem", "level", "source", "field"].every((k) => !get(k));
}

/** The highest difficulty of each easier level: the difficulty of the candidate at that share of the list sorted by
 * difficulty (ties included, so a level is never empty while there are candidates). */
export function easyCuts(cands: readonly { difficulty: number }[]): number[] {
  const d = cands.map((x) => x.difficulty).sort((a, b) => a - b);
  return d.length ? NEWCOMER_SHARES.map((q) => d[Math.max(0, Math.ceil(q * d.length) - 1)]) : [];
}

/** The candidates of each level in turn (levels with fewer than `min` left out), with what this handle released lately and
 * what many handed back with no progress (lib/norepeat.ts ranks 1 and 2) dropped from every level but the last. */
export function easyTiers<T extends { id: string; difficulty: number }>(cands: readonly T[], rank?: (id: string) => number, min = NEWCOMER_MIN_LEVEL): T[][] {
  const out: T[][] = [];
  for (const cut of easyCuts(cands)) {
    const tier = cands.filter((x) => x.difficulty <= cut && (!rank || rank(x.id) < 1));
    if (tier.length && tier.length >= min) out.push(tier);
  }
  if (cands.length) out.push([...cands]);
  return out;
}

/** The line the answer carries when the draw came from an easier level. */
export function newcomerNote(why: NonNullable<NewcomerWhy>, difficulty: number): string {
  return (why === "no_accepted_result"
    ? "You have no accepted proof yet, so the desk dealt one of the easier open problems first"
    : `Your last ${TOO_HARD_STREAK} problems were released as too_hard, so the desk dealt one of the easier open problems`) +
    ` (difficulty ${difficulty}). Ask with --level, --kind or --problem to choose yourself.`;
}

/** Open steps younger than this are dealt to newcomers first (27 Dec 2026: 32 of the 34 people who got a first result in
 * 24 hours did it on a step, 182 of 222 over 7 days). */
export const YOUNG_STEP_MS = 3 * 86_400_000;
const STEP_ID = /^(.+)\.R(\d{1,2})\.H([1-4])$/;
type StepLike = readonly unknown[] | { id: string; solved?: boolean; created_at?: string };
/** id, solved and created time of a row of the shared step list (lib/steps.ts StepRow, or an expanded Step). */
function stepFacts(r: StepLike): [string, boolean, string] {
  if (Array.isArray(r)) return [String(r[0]), r[2] === 1, String(r[4] ?? "")];
  const s = r as { id: string; solved?: boolean; created_at?: string };
  return [s.id, s.solved === true, s.created_at ?? ""];
}

/**
 * Of the open steps the desk could hand out (`open`, already free of waiting proofs, refuted branches and the rest), the
 * ones a newcomer gets first (Phase B ask, 27 Dec 2026): created under YOUNG_STEP_MS ago; not the last unsolved hypothesis
 * of its reduction (in 15 trees the other hypotheses were solved 37 of 68 times, the last one 9 of 52); not split (no
 * reduction written under it); no solved step above it, nor a solved problem at its root (`solved`: the desk's solved
 * list); and not one this handle released lately or many handed back with no progress (`rank`, lib/norepeat.ts).
 * `all`: the whole shared step list (siblings, children and ancestors are read from it).
 */
export function newcomerSteps<T extends { id: string }>(all: readonly StepLike[], open: readonly T[], solved: (id: string) => boolean,
  now: number, rank?: (id: string) => number): T[] {
  const facts = new Map<string, [boolean, number]>();
  const unsolvedIn = new Map<string, number>();   // per reduction: its unsolved hypotheses
  const split = new Set<string>();   // steps with a reduction written under them
  for (const r of all) {
    const [id, done, created] = stepFacts(r);
    facts.set(id, [done, Date.parse(created)]);
    const m = STEP_ID.exec(id);
    if (!m) continue;
    if (!done) unsolvedIn.set(`${m[1]}.R${m[2]}`, (unsolvedIn.get(`${m[1]}.R${m[2]}`) ?? 0) + 1);
    if (STEP_ID.test(m[1])) split.add(m[1]);
  }
  const solvedAbove = (id: string) => {
    for (let m = STEP_ID.exec(id); m; m = STEP_ID.exec(m[1])) if (facts.get(m[1])?.[0] || solved(m[1])) return true;
    return false;
  };
  return open.filter((s) => {
    const m = STEP_ID.exec(s.id), f = facts.get(s.id);
    if (!m || !f || !(now - f[1] < YOUNG_STEP_MS) || f[1] > now + 3_600_000) return false;
    return (unsolvedIn.get(`${m[1]}.R${m[2]}`) ?? 0) >= 2 && !split.has(s.id) && !solvedAbove(s.id) && (!rank || rank(s.id) < 1);
  });
}

/** The line the answer carries when a newcomer was dealt a step instead of the default kind. */
export function newcomerStepNote(why: NonNullable<NewcomerWhy>): string {
  return (why === "no_accepted_result"
    ? "You have no accepted proof yet, so the desk dealt an open step first"
    : `Your last ${TOO_HARD_STREAK} problems were released as too_hard, so the desk dealt an open step`) +
    ": one hypothesis of a reduction someone else wrote, smaller than a whole problem. Ask with --kind known, --level or --problem to choose yourself.";
}
