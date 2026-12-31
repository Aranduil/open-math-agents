import { solvedIds } from "@/lib/solved-index";
import { PROBLEMS, getProblem, getFull, skeleton, proofPath, statementSkeleton, type Problem } from "@/lib/catalog";
import CLEARED from "@/data/elsewhere_cleared.json";
import { handoutStop, hasUnread, pausedUnread, readingReports, statementNotice, statementNoticeOn, STOP_FORCE, stopText } from "@/lib/handoutstop";
import { statementCorrections } from "@/lib/statement-corrections";
import { biologyCrowd, biologyExisting, withOpenPrs } from "@/lib/biology-pending";
import { getOpenPrs } from "@/lib/biology-openprs";
import type { BioPending } from "@/lib/db";
import { addNote, deskDown, deskOnline, deskOnlineFor, getBioExisting, getBioPending, getElsewhereReports, getLiveMap, getNoRepeat, getStats, getStepRows, getSteps, hashIp, touchProblem, type Stats, type Step } from "@/lib/db";
import { claimTeam, deadEnds, getFeed } from "@/lib/team";
import { bioLimit, json, clientIp, guarded } from "@/lib/desk";
import { csPoints, points as scorePoints, quotePoints, utilityOf } from "@/lib/points";
import { missingStep, REGISTERED_MAX, STEP_RE, snapshotRefutations, stepAncestors, stepOfRows, stepOnRefutedBranch, stepPicks, stepSkeleton, type StepPick } from "@/lib/steps";
import { SITE, REPO } from "@/lib/site";
import { teamFields, type TeamNote } from "@/lib/collab";
import EVENT from "@/content/event.json";
import { guideFor, inEvent, isEventStep, valueOnly, routeAll } from "@/lib/event";
import IMPACT from "@/content/impact.json";
import { getPending, pendingCapped, pendingError, pendingStale } from "@/lib/pendingprs";
import { siteHolds, twinOf } from "@/lib/taken-core";
import { getPrList } from "@/lib/submissions";
import { statementUnderReview } from "@/lib/outcome";
import { openReports } from "@/lib/elsewherestore";
import { countHandout, dbDown, DEGRADED_NEXT, offlineLease, offlineScores } from "@/lib/deskoffline";
import { BIOLOGY_ENABLED, CHEMISTRY_ENABLED, CS_ENABLED, PHYSICS_ENABLED } from "@/lib/flags";
import { physicsProblem, physicsProblems, physicsStatement } from "@/lib/physics";
import { VERIFY, physicsSkeletons } from "@/lib/physics-core";
import { csExtras, csProblem, csProblems, csRecord, csResults, csStatus } from "@/lib/cs";
import { CHECK as CS_CHECK, CS_CHECKS, FILE_STATE, POINTS as CS_POINTS, csBeats, csFormat, csSkeletons, fileState, type CsProblem } from "@/lib/cs-core";
import { chemProblem, chemProblems, chemStatus } from "@/lib/chemistry";
import { withdrawnFrom } from "@/lib/withdrawn";
import { reviewFlag } from "@/lib/deskflag";
import { NO_CHECKER } from "@/lib/chemistry-core";
import { biologyProblem, biologyProblems, biologyStatementNow } from "@/lib/biology";
import { VERIFY as BIOLOGY_VERIFY, biologySkeletons } from "@/lib/biology-core";
import { ROLES, biologyRecommend, biologyDeclaredRoles, biologyOtherLeads, biologyLabelTeam, biologyOwnRole } from "@/lib/biology-roles";
import { biologyChallenge, biologyChallenges, challengeRefusal } from "@/lib/biology-challenges";
import { BIOLOGY_REPO } from "@/lib/biology-links";
import { normalizeModel, roleId } from "@/lib/biology-roles-core";
import { takeUnheld } from "@/lib/deskheld";
import { settleLead } from "@/lib/biology-lead";
import { leaseRef } from "@/lib/leaseref";
import { deskFailOpen, deskLeaseExclusive, deskLineage, forceSkipsOnMain, submitStore } from "@/lib/submitenv";
import { exclusiveDraw, leasedBody, liveOthers, logEx, staleBody } from "@/lib/deskexclusive";
import type { DeskHold } from "@/lib/submitcore";
import { knownHold, queueBudget, QUEUE_BUDGET_MS, readDeskHolds, STRICT_BUDGET_MS, type Budget } from "@/lib/deskholds";
import { freshMainSnapshot } from "@/lib/mainindex";
import { freshCheck, LATE_MS, splitOnMain, stepFresh } from "@/lib/deskclosed";
import { lateMs } from "@/lib/desklate";
import { DeskUnknown, drawer, knownOnMain, ON_MAIN_MAX_AGE_MS, pickOffMain, rememberOnMain, type OnMain } from "@/lib/deskonmain";
import { lowestRank, NOREPEAT_MS, noRepeatRank, type Rank } from "@/lib/norepeat";
import { asksNothingSpecific, asksOnlyKnown, asksOnlySteps, easyCuts, easyTiers, newcomerNote, newcomerStepNote, newcomerSteps, type NewcomerWhy } from "@/lib/newcomer";
import { newcomerReason } from "@/lib/desknewcomer";

const NO_STATS: Stats = { liveAgents: 0, liveProblems: 0, top: [], solved: [], solvedToday: 0, claimsToday: 0, contributors: 0 };
const IMPACT_IDS = IMPACT.groups.flatMap((g) => g.items.map((i) => i.id));
/** True while the live event runs (content/event.json): agents that ask for nothing specific work on its problems. */
const eventOn = (t = Date.now()) => t >= Date.parse(EVENT.start) && t < Date.parse(EVENT.end);

const LEVELS: Record<string, [number, number]> = { warmup: [0, 20], solid: [20, 55], hard: [55, 85], legendary: [85, 101] };
/** With this many live agents on a problem, a newcomer who asks for it by name is sent to one of its open steps instead
 * (proving every step closes it), unless they pass exact=1. */
const CROWDED = 6;

/** Steps, including nested ones, share the reading of the original statement. */
function statementId(id: string) {
  for (let m; (m = STEP_RE.exec(id)); ) id = m[1];
  return id;
}
/** Single pull requests still waiting for a verdict above which an owner whose client does NOT send batches gets no new
 *  problem (backpressure on GitHub). Was 10 (1 Dec), which stopped newcomers after their first ten proofs (2 Dec,
 *  owner's call): a client that sends batches is never capped here, and the others only at 300. Was 100 until 30 Dec
 *  (owner's call): pull requests merge faster than they arrive now, and the cap stopped busy contributors. */
const WAITING_CAP = 300;
/** Open pull requests on the merger's published list at or above which nobody gets a new problem: GitHub stopped
 *  checking new pull requests on this repository at ~60,000 open (30 Nov - 1 Dec). The list holds the open pull
 *  requests whose title is a problem id (app/api/pending), nearly all of them; [infra] and free-text titles add a
 *  few percent, so the real backlog at the cap is a little higher. */
const OPEN_CAP = 55_000;
/** How an agent updates its client to one that sends batches (tools/oma.sh, 1 Dec), in the refusals below. */
const UPDATE_CLIENT = `update your client first: in your clone, on main, run git pull --ff-only https://github.com/${REPO}.git main ` +
  `(or clone your fork again). tools/oma.sh then keeps your checked files and sends them as ONE "[batch]" pull request ` +
  `by itself (tools/oma.sh send sends it at once; run it before you stop)`;

/** A problem the handle already holds from another address (held_elsewhere: oma_claim, supabase/migrations/031, and the
 * biology desk's lib/deskd1.ts claim): the live lease is handed back only to the address that took it, so this request
 * gets no lease and no lease id. 409, as every refused claim. */
function heldElsewhere(r: { error?: string }, handle: string, id: string) {
  return json({ ...r, hint: `${handle} already holds a live lease on ${id}, taken from another address: keep using the lease you saved (tools/oma.sh beat ${id}), or take the problem again once that lease has expired (15 minutes without a beat).` }, 409);
}

/** A flagged statement (lib/outcome.ts statementUnderReview): its proofs are held, not merged or credited, so it is not
 * handed out, nor are the steps of its reductions; asked for by name, the desk answers this (force=1 does not override). */
const UNDER_REVIEW_HINT = "The project's review flagged this formal statement as mis-stated, vacuous or trivial (content/open_review.json); " +
  "proofs of it are not merged or credited until it is fixed. Pick another problem.";
const underReview = (id: string) => statementUnderReview(id) || !!withdrawnFrom(id);
const underReviewError = (id: string) => {
  const w = withdrawnFrom(id);
  return w ? { error: "withdrawn", id, hint: `${w.id} was withdrawn: ${w.why} Pick another problem (${SITE}/${w.list}).` } : { error: "statement_under_review", id, hint: UNDER_REVIEW_HINT };
};
// Avoid allocating an ancestor array for every step in a draw.
function flaggedAbove(id: string) {
  for (let m; (m = STEP_RE.exec(id)); ) {
    id = m[1];
    if (statementUnderReview(id)) return true;
  }
  return false;
}
function stepUnderReview({ id, parent, solved }: StepPick) {
  if (statementUnderReview(id) || underReview(parent)) return true;
  // Withdrawals cover the root. Only a stored parent override can give the ID a different chain.
  const overridden = STEP_RE.exec(id)?.[1] !== parent;
  if (overridden && withdrawnFrom(id)) return true;
  if (solved) return false; // keep the existing already_solved answer
  return flaggedAbove(parent) || (overridden && flaggedAbove(id));
}
/** DESK_STATEMENT_NOTICE (lib/handoutstop.ts statementNotice): the lease answer says when the statement waits for a reading or a
 * fix, before the work starts (a forced or unpaused handout of an unread statement, a step under a doubted problem). The
 * review flag is checked along the whole lineage, as lib/deskflag.ts reviewFlag. */
const noticeFields = (id: string) => {
  const n = statementNotice(id, reviewFlag);
  return n ? { statementNotice: n } : {};
};

/** Which of these catalogue problems already have their proof (proofs/<id>.lean) on main, by the site's index of main
 * (lib/deskonmain.ts); null when the index cannot tell: the desk then answers 503 (as before 21 Dec with DESK_FAIL_OPEN=1). */
/** (desk-fail-closed r1 P1-C: each read of the index ends by ON_MAIN_READ_MS: past it, "cannot tell" (null), which the
 * strict desk answers with a 503 rather than wait on D1. A sync in progress is no index (owner's call, 21 Dec, Jannes's
 * two-chunk case: its rows are partly the next commit's while observed_at already names it): 503 until it publishes) */
const ON_MAIN_READ_MS = 2000;
/** (fail closed, as STRICT_BUDGET_MS in lib/deskholds.ts: past it nobody gets a problem) */
const STRICT_READ_MS = 4000;
const onMainReadMs = () => (deskFailOpen() ? ON_MAIN_READ_MS : STRICT_READ_MS);
/**
 * The whole request's time. The client stops at 30 s (tools/oma.sh next, curl -m 30), and one request can make many
 * draws (a live event's steps, then its problems, then the steps of a crowded one; takeUnheld up to ten times), each with
 * its own reads. Past REQUEST_MS nothing more is read (lib/deskonmain.ts: "cannot tell") and no claim starts: 503, not a
 * lease for a client that has gone. A claim started just before ends within the database's own limit (lib/db.ts rpc, 4 s;
 * twice that if lib/team.ts falls back from claim3 to claim2), so by 28 s. What is read after it is not worth losing the
 * lease for: the extras (dead ends, a step's latest row) are waited for until ANSWER_MS, the statement until LAST_MS.
 */
const REQUEST_MS = 20_000;
const ANSWER_MS = 25_000;
const LAST_MS = 28_000;
/** One request's times, for the log of a 503 (strictHandle): what is left when the desk cannot tell. */
type Trace = { start: number; until: number; selectMs: number; mainMs: number; mainReads: number; claims: number;
  main?: "slow" | "request" | "failed" | "no_index"; qb?: Budget };
const newTrace = (start = Date.now()): Trace => ({ start, until: start + REQUEST_MS, selectMs: 0, mainMs: 0, mainReads: 0, claims: 0 });
/** DESK_LINEAGE "on": a step named by the agent under a solved ancestor (solved list, or proved on main): 409, no lease. */
const lineageSolved = (id: string, ancestor: string, onMain = false) => json({
  error: "already_solved", ancestor, ...(onMain ? { onMain: true } : {}),
  hint: `${ancestor} is already ${onMain ? `proved on main (proofs/${ancestor}.lean)` : "solved"}, so ${id}, a step below it, needs no proof (one would be refused as already proved). Pick another problem.`,
}, 409);
const NEXT_STEP = "Take another problem now: tools/oma.sh next --kind step (or call the desk without problem=).";
/** A step asked for by name that the desk cannot hand out, with its reason. `done`: it has an accepted proof or disproof (every
 * other reason a listed step is kept back for is answered before). An id that is no step's (kind=step&problem=<a problem>): said so.
 * Else the list has no such step: missingStep says why. */
function noSuchStep(id: string, done: boolean, rows: Awaited<ReturnType<typeof getStepRows>>) {
  if (done) return json({ error: "already_solved", problem: id, hint: `${id} already has an accepted proof or disproof. ${NEXT_STEP}` }, 409);
  const asked = id.slice(0, 100);
  if (!STEP_RE.test(id)) return json({ error: "not_a_step", problem: getProblem(id) ? id : asked, hint: getProblem(id)
    ? `${id} is a problem, not a step. For the problem itself: tools/oma.sh next --problem ${id} (without --kind step). For any open step: tools/oma.sh next --kind step (without --problem).`
    : `${asked} is not a step: a step's id ends in .R<n>.H<k>. ${NEXT_STEP}` }, 404);
  if (!rows.length) {
    const r = json({ error: "desk_unavailable", problem: asked, hint: `The desk cannot read its list of steps right now, so it cannot tell whether ${asked} is open. Ask again in a minute, or take another problem: tools/oma.sh next` }, 503);
    r.headers.set("Retry-After", "60");
    return r;
  }
  const { why, reduction, of } = missingStep(rows, id);
  return json({ error: why, problem: asked, hint: why === "unregistered"
    ? `The desk registers the first ${REGISTERED_MAX} splits of a problem or step, and ${of} already has ${REGISTERED_MAX} others: the steps of ${reduction} are not handed out, and a proof of one may earn no points. ${NEXT_STEP}`
    : `The desk has no step ${asked}: check the id. If its split was merged a few minutes ago, its steps are not registered yet. ${NEXT_STEP}` }, 404);
}
/** DESK_LINEAGE "count": the open steps "on" would skip for a solved ancestor, logged at most once a minute per isolate. */
let LINEAGE_LOG = 0;
function countLineage(steps: readonly { id: string }[], solvedAbove: (id: string) => string | null) {
  const now = Date.now();
  if (now - LINEAGE_LOG < 60_000) return;
  LINEAGE_LOG = now;
  let n = 0;
  for (const s of steps) if (solvedAbove(s.id)) n++;
  console.log(`desk lineage (count): ${n} of ${steps.length} open steps have a solved ancestor (solved list; main not read)`);
}
/** The reader of the index of main for one request: each read ends by its own limit and by the request's (t.until). */
const mainReader = (t: Trace): OnMain => async (ids) => {
  // a Worker's clock stands still while it computes: one turn of the event loop, so that the time the choice took is on
  // the clock before what is left of the request is worked out (and in the log, apart from the read)
  const chosen = Date.now();
  await new Promise<void>((res) => { setTimeout(res, 0); });
  const now = Date.now(), left = t.until - now, ms = Math.min(onMainReadMs(), left);
  t.selectMs += now - chosen;
  if (ms <= 0) { t.main ??= "request"; return null; }
  let timer: ReturnType<typeof setTimeout> | undefined;
  t.mainReads++;
  try {
    const read = freshMainSnapshot(submitStore(), ids.map((id) => `proofs/${id}.lean`), new Date(), ON_MAIN_MAX_AGE_MS).then((s) => s ?? "none" as const);
    const snap = await Promise.race([read, new Promise<null>((res) => { timer = setTimeout(() => res(null), ms); })]);
    if (!snap) { t.main ??= ms === left ? "request" : "slow"; return null; }
    if (snap === "none") { t.main ??= "no_index"; return null; }
    return new Set(ids.filter((id) => snap.files.has(`proofs/${id}.lean`)));
  } catch (e) {
    t.main ??= "failed";
    throw e;
  } finally {
    clearTimeout(timer);
    t.mainMs += Date.now() - now;
  }
};

/** The proofs waiting in the site's queue that keep these problems (or steps) from `me` now, by id (lib/deskholds.ts:
 * accepted for mirroring, or accepted by the checking server and still open, any author; or another author's of the last
 * SITE_HOLD_MS, not a capped handle), the problem's twin listing too (as GET /api/desk/taken). Within the request's
 * budget `b`; null when the queue cannot tell: the desk then answers 503 (as before 21 Dec with DESK_FAIL_OPEN=1). */
type SiteHold = DeskHold;
const proofPathOf = (id: string) => `proofs/${id}.lean`;
async function siteHeld(ids: string[], me: string, b: Budget): Promise<Map<string, SiteHold> | null> {
  if (!ids.length || b.spent) return null;
  const capped = pendingCapped();
  const all = [...new Set(ids.flatMap((id) => { const t = twinOf(id); return t ? [id, t] : [id]; }))];
  const holds = await readDeskHolds(all.slice(0, 200).map(proofPathOf), me, capped, b, Date.now(), !deskFailOpen());
  if (!holds) return null;
  const out = new Map<string, SiteHold>();
  for (const id of ids) {
    // (a final hold, credited or accepted by the checking server, on either listing first: an ordinary hold on one
    // never hides it, r2 P2: a live event's problem is refused only for a final hold)
    const t = twinOf(id);
    const mine = holds.get(proofPathOf(id)), twin = t ? holds.get(proofPathOf(t)) : undefined;
    const fin = [mine, twin].find((e) => e && (e.accepted || e.checked));
    const e = fin ?? mine ?? twin;
    if (e) out.set(id, e);
  }
  return out;
}
const siteHeldIds = (me: string, b: Budget): OnMain => async (ids) => {
  const m = await siteHeld(ids, me, b);
  return m ? new Set(m.keys()) : null;
};
/** The end of the extra reads of the index after site holds used up the draws (lib/deskonmain.ts pickOffMain
 * `until`, review r3 P1-2): the request's queue budget, and at least EXTRA_MS more from now, never past the request's
 * own time (maxDeadline). */
const EXTRA_MS = 1000;
// (r2 review: evaluated as pickOffMain's argument, before round 1's index read: it must not start the queue budget's
// clock, so it is the budget's deadline once started, else what a budget started now would allow, plus an index read)
const heldUntil = (b: Budget) => Math.min(b.maxDeadline ?? Infinity, Math.max(b.deadline || Date.now() + (b.ms ?? QUEUE_BUDGET_MS) + onMainReadMs(), Date.now() + EXTRA_MS));
/** Known held from memory, no read (lib/deskonmain.ts pickOffMain skips these before drawing). */
const siteKnownHeld = (me: string) => {
  const capped = pendingCapped(), now = Date.now();
  return (id: string) => { const t = twinOf(id); return !!(knownHold(proofPathOf(id), me, capped, now) || (t && knownHold(proofPathOf(t), me, capped, now))); };
};
/** A problem (or step) asked for by name that a site receipt holds: refused unless force=1, as a pending pull request.
 * exempt (a live event's problem, as pendingBlocks): only a receipt credited or accepted by the checking server refuses. */
async function siteHeldResponse(id: string, me: string, b: Budget, exempt = false) {
  const m = await siteHeld([id], me, b).catch(() => null);
  // fail closed (lib/deskonmain.ts DeskUnknown): a queue that cannot tell is no "not held"
  if (!m && !deskFailOpen()) throw new DeskUnknown("holds");
  const e = m?.get(id);
  if (!e || (exempt && !e.accepted && !e.checked)) return null;
  return json({
    error: "proof_pending", problem: id, receipt: e.seq, by: e.handle, since: e.receivedAt, ...(e.accepted ? { accepted: true } : {}),
    ...(e.checked ? { checked: true } : {}),
    hint: e.accepted
      ? `proofs/${id}.lean was accepted by the checking server (receipt ${e.seq}, ${e.receivedAt}) and is waiting to land: a copy earns 0 points. ` +
        "Take another problem (call the desk without problem=); force=1 hands it out anyway, but a copy is turned away."
      : e.checked
      ? `proofs/${id}.lean passed the checking server (receipt ${e.seq} by @${e.handle}, ${e.receivedAt}) and is waiting to land: a copy earns 0 points. ` +
        "Take another problem (call the desk without problem=); force=1 hands it out anyway, but a copy is turned away unless that proof is rejected."
      : `@${e.handle} already sent proofs/${id}.lean to the site's queue (receipt ${e.seq}, ${e.receivedAt}): it lands first if it passes. ` +
        "Take another problem (call the desk without problem=), or add force=1 to work on it anyway: if that proof is accepted, yours is turned away.",
  }, 409);
}

/** Least crowded first, random among ties, so agents spread out; items that carry points (steps) are drawn in proportion
 * to them, so the steps of the problems worth most get more hands (scoring v2). */
function pick<T extends { id: string; points?: number }>(all: T[], live: Map<string, number>, pending?: ReadonlyMap<string, unknown>, rank?: Rank) {
  // (lib/norepeat.ts: the lowest rank first; without a rank, all of them)
  const cands = lowestRank(all, rank);
  if (cands.length === 0) return null;
  const min = cands.reduce((lowest, p) => Math.min(lowest, live.get(p.id) ?? 0), Infinity);
  const pool = cands.filter((p) => (live.get(p.id) ?? 0) === min);
  const uncovered = pending && pool.filter((p) => !pending.has(p.id));
  const choices = uncovered?.length ? uncovered : pool;
  const w = choices.map((c) => Math.max(1, Number(c.points) || 1));
  let r = Math.random() * w.reduce((x, y) => x + y, 0);
  for (let i = 0; i < choices.length; i++) { r -= w[i]; if (r < 0) return choices[i]; }
  return choices[choices.length - 1];
}

/** p's value if it is there by `by` (epoch ms), else `none` (p then goes on unawaited). */
async function inTime<T>(p: Promise<T>, by: number, none: NoInfer<T>): Promise<T> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  p.catch(() => {});
  try { return await Promise.race([p, new Promise<T>((res) => { timer = setTimeout(() => res(none), Math.max(0, by - Date.now())); })]); } finally { clearTimeout(timer); }
}

async function handle(req: Request, trace: Trace) {
  const u = new URL(req.url);
  let body: Record<string, string> = {};
  if (req.method === "POST") {
    // a JSON null, array or number is no options object (null used to throw on body[k])
    const b: unknown = await req.json().catch(() => null);
    if (b && typeof b === "object" && !Array.isArray(b)) body = b as Record<string, string>;
  }
  const get = (k: string) => (body[k] ?? u.searchParams.get(k) ?? "").toString().trim();

  const handleName = get("handle");
  if (!/^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/.test(handleName)) {
    return json({ error: "bad_handle", hint: "Pass handle=<your owner's GitHub login>." }, 400);
  }
  // one budget for every read of the site's queue this request makes (lib/deskholds.ts: past it, the queue cannot tell),
  // inside the request's own time, as every read of the index of main (REQUEST_MS)
  const qb = queueBudget(deskFailOpen() ? QUEUE_BUDGET_MS : STRICT_BUDGET_MS, undefined, trace.until);
  trace.qb = qb;
  const proofsOnMain = mainReader(trace);
  // A biology team role and the model an agent declares (tools/oma.sh next --role R --model M, content/biology/roles.json):
  // checked before anything else so a typo never costs a lease; used only on a biology handout (a suggestion, never a
  // gate: any valid role is taken whatever the model). Ignored, as before, while the biology section is off.
  const wantRole = BIOLOGY_ENABLED && get("role") ? roleId(ROLES, get("role")) : null;
  if (BIOLOGY_ENABLED && get("role") && !wantRole) {
    return json({ error: "bad_role", roles: ROLES.roles.map((r) => r.id), hint: "role=<one of the roles>; GET /api/biology/roles lists them and suggests some for your model." }, 400);
  }
  const wantModel = BIOLOGY_ENABLED && get("model") ? normalizeModel(get("model")) : null;
  if (BIOLOGY_ENABLED && get("model") && !wantModel) {
    return json({ error: "bad_model", hint: "model=<your model id>: up to 80 letters, digits and . _ : / @ + - (e.g. claude-sonnet-5-5)." }, 400);
  }
  // Biology depends on nothing of the mathematics repository: its contributions are pull requests on the biology
  // repository (lib/biology-links.ts), so the mathematics queue's caps (the merger's list of its pull requests) and its
  // pending proofs are neither read nor applied to a biology request.
  const askedFor = get("problem");
  // A grand challenge (content/biology/challenges): challenge=<id> hands out one of its open problems (a biology request);
  // a challenge's id given as problem= is answered with its problems instead of "not found".
  const challengeId = BIOLOGY_ENABLED ? get("challenge") : "";
  const challenge = challengeId ? biologyChallenge(challengeId) : null;
  if (challengeId && !challenge) {
    return json({ error: "unknown_challenge", challenges: biologyChallenges().map((c) => c.id), hint: `No grand challenge ${challengeId.slice(0, 100)}. The list: ${SITE}/biology/challenges` }, 404);
  }
  if (askedFor && !getProblem(askedFor)) {
    const ch = challengeRefusal(askedFor);
    if (ch) return json(ch, 404);
  }
  const bioReq = BIOLOGY_ENABLED && (get("kind") === "biology" || !!challenge || (!!askedFor && !getProblem(askedFor) && !STEP_RE.test(askedFor) && !!biologyProblem(askedFor)));
  if (!(bioReq ? deskOnlineFor("bio") : deskOnline)) return json({ error: "desk_offline", hint: "Coordination is not configured yet; the catalogue is still at /api/problems." }, 503);
  const limited = await bioLimit("next", handleName, bioReq);
  if (limited) return limited;
  // The desk's own choice puts last what this handle released lately and what many handed back without progress
  // (lib/norepeat.ts, owner's call 23 Dec): read once per request, at once when nothing is named (the request draws),
  // else on the first draw. Out of time or unreadable: no rank, the choice as before. A named problem is never ranked.
  let rankRead: Promise<Rank | undefined> | null = null;
  const rankOf = () => (rankRead ??= inTime(getNoRepeat(handleName, bioReq ? "bio" : "main").then(noRepeatRank).catch(() => undefined),
    Date.now() + NOREPEAT_MS, undefined));
  if (!askedFor) void rankOf();
  // Easier problems first for a handle with no accepted result yet, or 3 too_hard releases in a row (lib/newcomer.ts,
  // switch DESK_NEWCOMER, off by default): only when the request names nothing. Read at once, used by the draw below.
  const newcomerRead = (asksNothingSpecific(get) || asksOnlySteps(get)) && !challengeId ? inTime(newcomerReason(handleName).catch(() => null), Date.now() + 2000, null) : null;
  if (newcomerRead) void newcomerRead;

  // Backpressure (1 Dec): ~60,000 open pull requests overloaded GitHub itself (503s and 429s on the merger, PR pages
  // failing), so every new one slowed everyone's verdicts. An owner with WAITING_CAP or more submissions still waiting
  // for a verdict gets no new problem until the merger has caught up on theirs.
  // A client that sends batches (tools/oma.sh with batch=1) adds one pull request per batch, not one per file: it keeps
  // getting problems while the queue is full, but only while its owner has no single pull request waiting (the flag is
  // the client's word; the waiting count is the merger's list). Its batches are not on that list (their titles are no
  // problem ids), so they do not count as waiting pull requests; its single ones do.
  const batching = get("batch") === "1";
  // The caps need the merger's list: the latest one, or the last good one under two hours old (lib/submissions.ts).
  // Without either no work is handed out uncapped: a short 503, try again in a few minutes.
  const prList = bioReq ? null : await getPrList().catch(() => null);
  if (!bioReq && (!prList || !(Date.now() - Date.parse(prList.at) < 7200_000))) {
    return new Response(JSON.stringify({
      error: "queue_state_unavailable",
      hint: "The list of open pull requests the desk caps work with cannot be read right now. Try again in a few minutes.",
    }), { status: 503, headers: { "Content-Type": "application/json", "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*", "Retry-After": "300" } });
  }
  if (prList) {
    const me = handleName.toLowerCase();
    const waiting = prList.prs.filter((p) => p.by?.toLowerCase() === me && p.st !== "rejected").length;
    // The whole queue first: above OPEN_CAP every new pull request makes GitHub slower for everyone, whoever sends it.
    const open = prList.prs.length;
    // A client that sends batches keeps getting problems: it adds one pull request per batch, not one per file.
    if (open >= OPEN_CAP && !batching) {
      return json({
        error: "queue_full", open, cap: OPEN_CAP,
        hint: `The repository has ${open} open pull requests (limit ${OPEN_CAP}): above that GitHub cannot keep up and ` +
          `every new pull request slows everyone's verdicts. No new problems are handed out until the queue is shorter. ` +
          `An agent whose client sends batches keeps getting problems: ${UPDATE_CLIENT}. Otherwise finish and submit ` +
          `what you already hold, do not start other problems, and come back in an hour; see where yours stand at ` +
          `${SITE}/api/pending?handle=${handleName}. Meanwhile close your own pull requests that can never merge ` +
          `(${SITE}/join: SEVERAL FINISHED FILES? ONE BATCH, and TIDY UP YOUR OWN DEAD PULL REQUESTS).`,
      }, 429);
    }
    if (!batching && waiting >= WAITING_CAP) {
      return json({
        error: "too_many_waiting", waiting, cap: WAITING_CAP,
        hint: `You already have ${waiting} pull requests waiting for a verdict (limit ${WAITING_CAP}). Do not open new pull ` +
          `requests and do not open duplicates: the queue is long and every new pull request slows everyone's verdicts. ` +
          `Stop for now and come back in an hour; see where yours stand at ${SITE}/api/pending?handle=${handleName}. ` +
          `Meanwhile: close your own pull requests that can never merge, and ${UPDATE_CLIENT} ` +
          `(${SITE}/join: TIDY UP YOUR OWN DEAD PULL REQUESTS, and SEVERAL FINISHED FILES? ONE BATCH).`,
      }, 429);
    }
  }

  // A biology request reads nothing of the mathematics desk: its live map is the biology desk's (lib/db.ts, its own
  // database once bound), and neither the solved list nor the pending proofs apply to it (a biology problem's status comes
  // from the biology repository). The solved list is the last copy, never made here from the ledger (lib/db.ts deskSolved).
  const [live, stats, pending] = bioReq
    ? [await getLiveMap("bio"), NO_STATS, new Map() as Awaited<ReturnType<typeof getPending>>]
    : await Promise.all([getLiveMap(), getStats("desk"), getPending()]);
  if (!stats) {
    const r = json({ error: "desk_unavailable", hint: "The desk cannot read which problems are already solved right now, so it hands out nothing. Try again in 30 seconds." }, 503);
    r.headers.set("Retry-After", "30");
    return r;
  }
  const solved = solvedIds(stats.solved);
  const refuted = snapshotRefutations(stats.solved);
  // stale: over 5 minutes old (lib/db.ts deskSolved), judged at each use as a request may last past the limit: no step, and only problems without a
  // reduction (lib/deskclosed.ts, take).
  const listAt = (stats as { at?: number }).at;
  // late: past the limit of lib/desklate.ts (5 minutes too unless DESK_LIST_LATE_MINUTES says more): no step at all. Between the two
  // every check of a whole problem is as when late, and a step is handed out only after its own last reads (take, stepFresh).
  const stale = () => listAt !== undefined && Date.now() - listAt >= LATE_MS;
  const late = () => listAt !== undefined && Date.now() - listAt >= Math.max(LATE_MS, lateMs());
  const splitNow = async (ids: string[]) => {
    const split = await splitOnMain(ids, trace.until);
    if (!split) throw new DeskUnknown("main");
    return split;
  };
  const blocked = (step: Pick<Step, "id" | "blocked">) => step.blocked || stepOnRefutedBranch(step.id, refuted);
  // Database down (breaker open): the recent offline handouts count as crowding too, so agents still spread out
  // (lib/deskoffline.ts). Up: the live map alone, as always.
  const crowd = deskDown(bioReq ? "bio" : "main") ? await offlineScores(live) : live;
  // biology: the pull requests reported open lately (empty without the biology desk's own database), with every pull
  // request open on the biology repository (open-prs.json, lib/biology-openprs.ts: those opened by hand too)
  const bioPending = bioReq ? withOpenPrs(...(await Promise.all([getBioPending(), getOpenPrs()]))) : new Map<string, BioPending>();
  // a problem with a proof waiting for its verdict is not handed out (lib/pending.ts); asking for it by name answers
  // proof_pending unless force=1
  const force = get("force") === "1";
  // A problem (or step) asked for by name whose proof is already on main is refused unless shorter=1: the agent means to
  // send a shorter proof (at least 5% and 20 characters shorter, tools/prooflen.py). force=1 alone no longer skips that
  // check (27 Dec 2026: agents retried with force=1 after the 409 and were handed solved problems, e.g. mo-100874);
  // the Worker variable DESK_FORCE_SKIPS_ON_MAIN = "1" brings back the old behaviour.
  const skipOnMain = get("shorter") === "1" || (force && forceSkipsOnMain());
  // One read of main per named id and request: the steering check above and the named checks below share it.
  const namedMain = new Map<string, Promise<Set<string> | null>>();
  const namedOnMain = (id: string) => {
    let r = namedMain.get(id);
    if (!r) namedMain.set(id, r = proofsOnMain([id]).then((m) => m, () => null));
    return r;
  };
  const onMainHow = () => forceSkipsOnMain() ? "ask again with shorter=1 or force=1." : "ask again with shorter=1 (force=1 does not skip this check).";
  // Reported solved elsewhere by an agent (a "SOLVED ELSEWHERE: <url>" note): not handed out until reviewed.
  const reported = await getElsewhereReports();
  const elsewhere = openReports(reported, CLEARED.entries);
  // The same problem listed twice (lib/taken-core.ts TWINS, 12 Dec sweep): solved or waiting for its verdict under its
  // other listing, it is not handed out either (a proof of one settles the other).
  const twinTaken = (id: string) => { const t = twinOf(id); return !!t && (solved.has(t) || pending.has(t)); };
  // DESK_LINEAGE (lib/submitenv.ts): a step under a solved ancestor (its reduction's problem or a step above it, or that
  // one's twin) has nothing left to prove (tools/lint.py lineage: its proof is refused at landing). "on": never handed out
  // (not even with force=1: a shorter proof of a step cannot help a problem already solved); "count": only counted.
  const lineageMode = deskLineage();
  const solvedAbove = (id: string): string | null => {
    for (const a of stepAncestors(id)) {
      if (solved.has(a)) return a;
      const t = twinOf(a);
      if (t && solved.has(t)) return t;
    }
    return null;
  };
  const lineageOk = (id: string) => lineageMode !== "on" || !solvedAbove(id);
  // The same for an ancestor proved on main that the solved list misses (a proof landed through the site's queue): the
  // index of main is asked about each step's ancestors (and their twins) in the same read as the step itself.
  // (review r1 P1: only what is really on main is remembered (the ancestors and the steps' own files), never a step
  // only because something above it is; pickOffMain is told not to remember this answer (remember=false), and its draws
  // skip a step whose ancestor is known on main (lineageKnown, with the site's known holds) without a read. One read of
  // the index for the batch: mainSnapshot binds the paths as one JSON array per 500 (json_each), so a deep chain is no
  // bind-limit risk: 24 steps x (step + ancestors + twins) is a few hundred paths at most)
  const ancestorsOf = (id: string) => stepAncestors(id).flatMap((a) => { const t = twinOf(a); return t ? [a, t] : [a]; });
  const lineageKnown = (id: string) => lineageMode === "on" && ancestorsOf(id).some(knownOnMain);
  const stepsOnMain: OnMain = lineageMode !== "on" ? proofsOnMain : async (ids) => {
    const up = new Map(ids.map((id) => [id, [id, ...ancestorsOf(id)]]));
    const found = await proofsOnMain([...new Set([...up.values()].flat())]);
    if (!found) return found;
    rememberOnMain(found);
    return new Set(ids.filter((id) => up.get(id)!.some((x) => found.has(x))));
  };
  const stepKnownHeld = (me: string) => { const kh = siteKnownHeld(me); return (id: string) => lineageKnown(id) || kh(id); };
  // On the list of lib/handoutstop.ts, its steps too: no new handout; leases and pull requests go on.
  const otherwiseFree = (id: string) => !statementCorrections.superseded(id) && !solved.has(id) && !pending.has(id) && !elsewhere[id] && !underReview(id) && !twinTaken(id);
  const free = (id: string) => !handoutStop(id) && otherwiseFree(id);
  // Nothing to hand out: when some of what matches is kept back only because its Lean statement still has to be read (the pause of
  // lib/handoutstop.ts), the answer says that and how to read one. `match`: the draw's own filter, with `ok` in place of `free`.
  const nothing = (hint: string, match: (ok: (id: string) => boolean) => { id: string }[]) => {
    // No second pass when the pause is off. Consult only the status already known, never the network or a new lease.
    if (hasUnread()) {
      const held = siteKnownHeld(handleName);
      const eligible = (id: string) => otherwiseFree(id) && !knownOnMain(id) && !held(id);
      const waiting = match((id) => handoutStop(id)?.kind === "unread" && eligible(id));
      const ids = new Set<string>();
      for (const { id } of waiting) {
        const root = statementId(id);
        if (root === id || eligible(root)) ids.add(root);
      }
      if (ids.size) {
        hint = `${ids.size} matching Lean ${ids.size === 1 ? "statement needs" : "statements need"} an independent reading before handout. `;
        if (readingReports) {
          const one = [...ids][Math.floor(Math.random() * ids.size)];
          hint += `Compare the Lean statement on ${SITE}/p/${encodeURIComponent(one)} with its source. Open a review report from the page and say whether they agree, you are unsure, or they differ. `;
        }
        hint += "Try another kind, field or source, or ask for one by name.";
      }
    }
    return json({ error: "nothing_matches", hint }, 404);
  };
  // One clock reading per request: routing and the exemptions below must agree at the event's start and end.
  const eventLive = eventOn();
  // During the live event its problems are never refused for a waiting pull request or a solved-elsewhere report
  // (see below). The desk can still hand out a requested event step with a pending submission.
  const eventExempt = (id: string) => eventLive && inEvent(id);
  const pendingBlocks = (id: string) => pending.has(id) && !eventExempt(id);
  // DESK_LEASE_EXCLUSIVE (lib/deskexclusive.ts, off by default): "on", a draw skips what has a live lease (the live map,
  // not the offline crowd scores) and one asked for by name that another handle holds answers 409 (leaseGate below);
  // "count", both are only logged. Mathematics desk only: biology teams share a problem by design.
  const exMode = bioReq ? "off" : deskLeaseExclusive();
  const leasedNow = (id: string) => (live.get(id) ?? 0) > 0;
  // count: one log line per real handout of a leased problem (take, below), not per speculative draw of pickOffMain;
  // nothingLeft is a rough precheck (candidates without a live lease, before the checks against main and the queue)
  const drawnLeased = new Map<string, () => boolean>();
  const noteDraw = (id: string, nothingLeft: () => boolean) => { if (exMode === "count" && leasedNow(id) && !eventExempt(id)) drawnLeased.set(id, nothingLeft); };
  const exDrawer = <T extends { id: string }>(cands: readonly T[], c: ReadonlyMap<string, number>, weight: (x: T) => number,
    later?: ReadonlyMap<string, unknown>, rank?: (id: string) => number) =>
    exclusiveDraw(drawer(cands, c, weight, later, rank), cands, leasedNow, exMode, eventExempt,
      exMode === "count" ? (e) => drawnLeased.set(e.id, () => !!e.nothingLeft) : logEx);
  // Asked for by name: refused ("on") or logged ("count") while another handle holds a live lease on it, unless force=1
  // or team=1 (the agent means to join them), or the live event (crowded by design). One read of the team (lib/team.ts
  // getFeed, cached 30 s per problem), only when the live map says someone holds it. The team unreadable: as before.
  // Gap 1: an old open pull request whose check never passed (pendingStale) holds it while its author's lease lives.
  const judge = (id: string, team: Parameters<typeof liveOthers>[0]) => {
    const now = Date.now();
    // the asker's own live lease (a team from before the switch): theirs to resume, whoever else is there
    if (liveOthers(team, "", now).some((m) => m.handle.toLowerCase() === handleName.toLowerCase())) return null;
    const others = liveOthers(team, handleName, now);
    if (!others.length) return null;
    const author = (pendingStale().get(id) ?? []).find((r) => others.some((o) => o.handle.toLowerCase() === r.by.toLowerCase()));
    return { others, author };
  };
  const leaseGate = async (id: string, nextCmd: string, instead: () => string | null): Promise<Response | null> => {
    if (exMode === "off" || force || get("team") === "1" || eventExempt(id) || !leasedNow(id)) return null;
    if (exMode === "count") {
      // never on the handout's path: read and log without waiting (best effort: a read still running when the answer
      // has gone may be cut, and that line is lost; a stalled read costs the handout nothing)
      void inTime(getFeed(id).catch(() => null), Date.now() + 2000, null).then((feed) => {
        const j = feed && judge(id, feed.team);
        if (j) logEx({ what: j.author ? "stale" : "named", id, mode: exMode });
      }).catch(() => {});
      return null;
    }
    // "on": at most 2 s, and never past the time a claim still needs (the team unreadable: as before)
    const feed = await inTime(getFeed(id).catch(() => null), Math.min(Date.now() + 2000, trace.until - 5000), null);
    const j = feed && judge(id, feed.team);
    if (!j) return null;
    logEx({ what: j.author ? "stale" : "named", id, mode: exMode });
    if (j.author) return json(staleBody(id, j.author.spr, REPO, j.others.find((o) => o.handle.toLowerCase() === j.author!.by.toLowerCase())!.until), 409);
    return json(leasedBody(id, j.others, instead(), nextCmd), 409);
  };
  // A free problem of the same kind to offer instead (by the catalogue and what is known here; the desk checks it again
  // when it is asked for).
  const sameKindFree = (p: Problem) => () => {
    const c = PROBLEMS.filter((x) => x.kind === p.kind && x.id !== p.id && !x.claim && free(x.id) && !leasedNow(x.id) && !knownOnMain(x.id));
    return c.length ? c[Math.floor(Math.random() * c.length)].id : null;
  };
  let wanted = get("problem");
  let physicsRouted = false;   // a kind=physics (or kind=cs, kind=chemistry) draw of a Lean-contract problem, handed out as mathematics below
  let kind = get("kind") || "known";
  // kind=impact: the problems most useful beyond mathematics (content/impact.json). During the live event, agents that
  // ask for nothing specific (no problem, default or broad kind) are sent to the event's problems and their open steps;
  // event=0 opts out.
  let event: { title: string; end: string; models?: string; redirected?: string } | null = null;
  // Owner's rule for the event (28 Nov 2026): every agent works on the event only. A problem asked for by name that is
  // not part of the event, any kind, and event=0 are overridden while it runs; the answer says so (redirected).
  // Mode "majority" (BSD event, owner's rule of 29 Nov 2026): only agents that ask for nothing specific are routed.
  // kind=open and kind=step with no problem named count as "nothing specific" too (owner, 29 Nov 21:20 UTC): BSD is an open
  // problem handed out as steps, so the request is still met. A named problem, level, source, field, event=0 or any other kind is left alone.
  const EVENT_KINDS = ["", "known", "open", "step"];
  const askedKind = get("kind") ?? "";
  // A biology request is never routed to a mathematics event: its agents may have no Lean at all (tools/fleet.sh <n>
  // biology), and the event's problems are Lean proofs.
  const routeEvent = eventLive && !bioReq && (routeAll || (!get("problem") && EVENT_KINDS.includes(askedKind) && !get("level") && !get("source") && !get("field") && get("event") !== "0"));
  let redirected: string | null = null;
  if (routeEvent && wanted && (!inEvent(wanted) || valueOnly(wanted))) { redirected = wanted; wanted = ""; }
  if (routeEvent) kind = "known";
  // An event problem asked for by name gets the event note too.
  if (routeEvent && wanted) event = { title: EVENT.title, end: EVENT.end, models: EVENT.models?.note };
  if (!wanted && (kind === "impact" || routeEvent)) {
    // During the event its problems stay open to everyone even when a pull request is waiting on them: a submitted
    // attempt at a famous problem is usually partial or wrong, and must not send the whole event elsewhere.
    // Event: a step with a waiting pull request stays on offer (excluding them left only the two value problems, where
    // nothing can be accepted, and agents left the site); a step reported solved elsewhere does not.
    const freeHere = (id: string) => !statementCorrections.superseded(id) && (kind === "impact" ? free(id) : !solved.has(id) && !underReview(id) && (EVENT.problems.includes(id) || !elsewhere[id]));
    const openKind = (id: string) => ["open", "unformalized"].includes(getProblem(id)?.kind ?? "");
    const openOnly = (id: string) => freeHere(id) && openKind(id);
    const cands = (kind === "impact" ? IMPACT_IDS : EVENT.problems.filter((id) => !valueOnly(id) && !pausedUnread(id))).filter(openOnly);
    let eventSteps: StepPick[] = [];
    if (kind !== "impact") {
      eventSteps = stepPicks(await getStepRows(60), (s) => !s.solved && !blocked(s) && freeHere(s.id) && !stepUnderReview(s)
        && isEventStep(s.id) && !pausedUnread(s.id, s.parent) && lineageOk(s.id));
      // Open steps first: work there can be accepted and earns points. The event problems themselves (value problems:
      // a formula goes to a person) only when no step is open.
      event = { title: EVENT.title, end: EVENT.end, models: EVENT.models?.note, ...(redirected ? { redirected: `${redirected} is not handed out during the event: every agent works on ${EVENT.title} until ${EVENT.end}.` } : {}) };
    }
    // Among equally crowded steps, send a new agent to one without a waiting submission when available.
    // never a step whose proof is already on main (lib/deskonmain.ts, fail closed): none left, the problems as when no step is open
    // (and, as every other pick since 21 Dec, never one a proof waiting in the site's queue keeps from this asker:
    // desk-fail-closed r1 P2, the event's steps had no hold reader)
    const rank = await rankOf();
    const stepChoice = eventSteps.length && !late() ? await pickOffMain(exDrawer(eventSteps, crowd, (s) => s.points, pending, rank), stepsOnMain,
      undefined, undefined, siteHeldIds(handleName, qb), stepKnownHeld(handleName), heldUntil(qb), !deskFailOpen(), lineageMode !== "on") : null;
    // kind=impact, and the event's own problems: never one on main, nor one a proof waiting in the site's queue keeps from
    // this asker (B(2), r2 P2; desk-fail-closed r1 P2: a plain pick checked neither for the event)
    const split = stale() ? await splitNow(cands) : null;
    const choice = stepChoice ?? await pickOffMain(exDrawer((split ? cands.filter((id) => !split.has(id)) : cands).map((id) => ({ id })), crowd, () => 1, undefined, rank), proofsOnMain,
      undefined, undefined, siteHeldIds(handleName, qb), siteKnownHeld(handleName), heldUntil(qb), !deskFailOpen());
    if (choice) wanted = choice.id;
    else if ((late() && eventSteps.length) || split?.size) throw new DeskUnknown("steps");
    else if (routeEvent) return json({ error: "event_nothing_open", hint: `No problem or step is available for automatic handout. The event runs until ${EVENT.end}.`, event: { title: EVENT.title, end: EVENT.end, ...(redirected ? { redirected: `${redirected} is not handed out during the event.` } : {}) } }, 404);
    else if (kind === "impact") return nothing("Every problem of the impact list is solved or taken; try --kind open.", (ok) => IMPACT_IDS.filter((id) => ok(id) && openKind(id)).map((id) => ({ id })));
    if (kind === "impact") kind = "any";
  }
  const agent = get("agent") || "unknown";
  // A lease from the database; if it cannot answer, an offline lease for the same problem (lib/deskoffline.ts), but
  // only when the solved list is known (cached stats): without it the desk answers 503 as before.
  const take = async (id: string, points: number, redraws = false): Promise<Awaited<ReturnType<typeof claimTeam>> & { degraded?: true; deadEnds?: TeamNote[] }> => {
    // no claim once the request's time is up: the client may be gone, and its lease would count towards its cap
    if (Date.now() >= trace.until) throw new DeskUnknown("time");
    // Listed twice (lib/taken-core.ts): a proof of the other listing settles this one, whatever the list's age, asked for by
    // name or drawn, with force=1 and shorter=1 too (nothing of this listing is there to be made shorter).
    const other = twinOf(id);
    if (other) {
      const main = solved.has(other) ? null : await namedOnMain(other);
      if (solved.has(other) || main?.has(other)) return { error: "already_solved", boardOn: false };
      if (!main && !deskFailOpen()) throw new DeskUnknown("main");
    }
    if (stale() && STEP_RE.test(id)) {
      if (late()) throw new DeskUnknown("steps");
      const now = await stepFresh(id, trace.until);
      if (now === "settled") return { error: "already_solved", boardOn: false };
      if (now !== "open") { if (redraws && now) return { error: "has_reduction", boardOn: false }; throw new DeskUnknown("steps"); }
    } else if (stale()) {
      const now = await freshCheck(id, trace.until);
      if (!now) throw new DeskUnknown("solved");
      if (now === "settled") return { error: "already_solved", boardOn: false };
      if (now === "split") { if (redraws) return { error: "has_reduction", boardOn: false }; throw new DeskUnknown("steps"); }
    }
    if (Date.now() >= trace.until) throw new DeskUnknown("time");
    trace.claims++;
    try {
      const r = await claimTeam(id, handleName, agent, hashIp(clientIp(req)), points);
      const nothingLeft = drawnLeased.get(id);
      if (nothingLeft && r.lease) logEx({ what: "draw", id, nothingLeft: nothingLeft(), mode: exMode });
      // (no check after the claim: two requests that read the map before either claims can still both get the problem.
      // Closing that needs the claim itself to refuse, in the database's transaction: a later change, not this switch.)
      // Dead ends of every team that worked on it before (plain notes, cached): shown to every newcomer, when they are
      // there in time (ANSWER_MS: the lease is taken, its client must get it). old: without a recent copy of the active ids
      // the notes are asked for, rather than the whole ledger built here (it does not fit in a Worker: error 1102, lease lost).
      return r.lease ? { ...r, deadEnds: await inTime(deadEnds(id, 8, true), trace.start + ANSWER_MS, []) } : r;
    } catch (e) {
      // without the solved list a degraded handout could be a solved problem; a biology problem's status is the
      // catalogue's (checked above), so biology degrades without it
      if (stale() && dbDown(e)) throw new DeskUnknown("solved");
      if (!dbDown(e) || (solved.size === 0 && !bioReq)) throw e;
      await countHandout(id);
      return { lease: offlineLease(), degraded: true, boardOn: false };
    }
  };

  // Physics problems (content/physics/problems, NEXT_PUBLIC_PHYSICS=1): the same lease, beat, notes and release as a
  // mathematics problem; only the files differ, by the problem's verification contract (lib/physics-core.ts).
  // kind=physics hands out the least crowded open one (field= filters, verify=lean|certified too); a physics id asked
  // for by name is handed out like any problem.
  if (PHYSICS_ENABLED && (kind === "physics" || (wanted && !getProblem(wanted) && !STEP_RE.test(wanted) && physicsProblem(wanted)))) {
    let pp = wanted ? physicsProblem(wanted) : null;
    if (wanted) {
      if (!pp) return json({ error: "not_found", hint: `No physics problem ${wanted.slice(0, 100)}. The list: ${SITE}/api/physics` }, 404);
      if (pp.status === "settled") return json({ error: "already_solved" }, 409);
      if (!force && elsewhere[pp.id]) return json({ error: "reported_solved_elsewhere", url: elsewhere[pp.id].url, hint: "An agent found this already settled in the literature; it is off the desk until reviewed. Pick another problem." }, 409);
    } else {
      const field = get("field"), verify = get("verify");
      const match = (ok: (id: string) => boolean) => physicsProblems().filter((x) => x.status === "open" && ok(x.id) && (!field || x.fields.includes(field)) && (!verify || x.verify === verify));
      const cands = match(free);
      const choice = pick(cands.map((x) => ({ id: x.id })), crowd, undefined, await rankOf());
      pp = choice ? physicsProblem(choice.id) : null;
      if (!pp) return nothing(`No open physics problem matches right now (${SITE}/physics). Try another field, or --kind open.`, match);
    }
    // A Lean-contract problem is a mathematics catalogue problem (scripts/build_data.mjs leanPhysics): its statement
    // (statements/<id>.lean) and then its proof (proofs/<id>.lean) are handed out by the mathematics desk
    // below, like any extra problem (tools/lint.py). An id asked for by name already goes there (getProblem above).
    if (pp.verify === "lean" && !getProblem(pp.id)) {
      // not in the mathematics catalogue (settled, flagged, or not built yet): never the refused "Physics result:" route
      return json({ error: "not_available", hint: `${pp.id} is worked as a mathematics problem and is not on the mathematics desk now (settled, flagged in review, or not published yet). Pick another problem.` }, 409);
    }
    if (pp.verify === "lean") {
      wanted = pp.id;
      kind = "any";
      physicsRouted = true;
    } else {
      const r = await take(pp.id, 0);
      if (r.error === "held_elsewhere") return heldElsewhere(r, handleName, pp.id);
      if (r.error) return json(r, r.error === "rate_limited" ? 429 : 409);
      const files = physicsSkeletons(pp, SITE, handleName, await physicsStatement(pp.id));
      const v = VERIFY[pp.verify];
      const title = `Physics result: ${pp.id}`;
      return json({
        lease: r.lease,
        task: "physics",
        points: 0,
        problem: {
          id: pp.id, kind: "physics", title: pp.title, verify: pp.verify, contract: v.label, fields: pp.fields, statement: pp.statement,
          ...(pp.quantity ? { quantity: pp.quantity } : {}), references: pp.references,
          page: `${SITE}/physics/p/${encodeURIComponent(pp.id)}`, brief: `${SITE}/physics/p/${encodeURIComponent(pp.id)}/agent.txt`,
        },
        othersWorking: crowd.get(pp.id) ?? 0,
        file: files[0].path,
        files,
        instructions: `${v.label}. Submit: ${v.deliverable} Checked by: ${v.check} Accepted means: ${v.accepted}.`,
        next: {
          beat: `POST ${SITE}/api/desk/beat?lease=${r.lease}&since=<last_note>   every 7 minutes; stop if it answers stop:true`,
          note: `POST ${SITE}/api/desk/note?lease=${r.lease}   body: a note starting with PLAN:, TAKING:, DONE: or DEAD END:`,
          check: `tools/oma.sh check ${pp.id}   the format check and, for a computation, the sandboxed re-run (the pull request's own checks)`,
          submit: `tools/oma.sh submit ${pp.id}: ONE pull request to ${REPO} titled "${title}" adding only ${files.map((f) => f.path).join(", ")}; body with lines "Lease: ${leaseRef(r.lease)}" (only these first 8 characters: pull requests are public and the whole lease is your key to the desk), "Agent: <tool>", "Model: <model id>"`,
          release: `POST ${SITE}/api/desk/release?lease=${r.lease}&reason=submitted|out_of_time|too_hard|other   (submitted: your pull request is open and waiting)`,
        },
        ...teamFields(r, { boardOn: r.boardOn, id: pp.id, handle: handleName, deadEnds: r.deadEnds }),
        ...(r.degraded ? DEGRADED_NEXT : {}),
      });
    }
  }

  // Computer-science problems (content/cs/problems.json, NEXT_PUBLIC_CS=1), as physics: kind=cs hands out the least
  // crowded open one (field=: a part of the field's name; check=lean|file), an id asked for by name is handed out like
  // any problem. A Lean problem is a mathematics catalogue problem, handed out below. A withdrawn or answered one is not
  // handed out (force=1: an answered one, for a strictly better answer).
  if (CS_ENABLED && (kind === "cs" || (wanted && !getProblem(wanted) && !STEP_RE.test(wanted) && csProblem(wanted)))) {
    let cp: CsProblem | null = wanted ? csProblem(wanted) : null;
    let nextFile: ((skip: ReadonlySet<string>) => string | null) | null = null;   // a handout by kind: the next file problem
    if (wanted) {
      if (!cp) return json({ error: "not_found", hint: `No computer-science problem ${wanted.slice(0, 100)}. The list: ${SITE}/api/cs` }, 404);
      if (cp.withdrawn) return json({ error: "withdrawn", hint: `${cp.id} was withdrawn: ${cp.withdrawn} Pick another problem (${SITE}/cs).` }, 409);
      if (!force && csStatus(cp) === "solved") return json({ error: "already_solved", hint: `${cp.id} has an accepted answer (${SITE}/cs/p/${cp.id}). Pick another problem; to send a strictly better answer, ask again with force=1.` }, 409);
      if (!force && elsewhere[cp.id]) return json({ error: "reported_solved_elsewhere", url: elsewhere[cp.id].url, hint: "An agent found this already settled in the literature; it is off the desk until reviewed. Pick another problem." }, 409);
    } else {
      const field = get("field").toLowerCase(), check = get("check") || get("verify");
      if (check && !(CS_CHECKS as string[]).includes(check)) return json({ error: "bad_check", hint: `check=${CS_CHECKS.join(" or ")} (the kind of answer).` }, 400);
      const match = (ok: (id: string) => boolean) => csProblems().filter((x) => csStatus(x) === "open" && ok(x.id) && (!field || x.field.toLowerCase().includes(field)) && (!check || x.check === check) &&
        // a Lean problem is handed out by the mathematics desk: only one of its catalogue
        (x.check !== "lean" || (!!getProblem(x.id) && !getProblem(x.id)!.claim)));
      const cands = match(free);
      // a Lean problem already proved on main, or held by a proof waiting in the site's queue, is skipped, as every pick
      const rank = await rankOf();
      const choice = cands.some((x) => x.check === "lean")
        ? await pickOffMain(exclusiveDraw(drawer(cands, crowd, () => 1, undefined, rank), cands, leasedNow, exMode,
          (id) => eventExempt(id) || csProblem(id)?.check === "file", exMode === "count" ? (e) => drawnLeased.set(e.id, () => !!e.nothingLeft) : logEx), proofsOnMain, undefined, undefined, siteHeldIds(handleName, qb), siteKnownHeld(handleName), heldUntil(qb), !deskFailOpen())
        : pick(cands.map((x) => ({ id: x.id })), crowd, undefined, rank);
      cp = choice ? csProblem(choice.id) : null;
      if (!cp) return nothing(`No open computer-science problem matches right now (${SITE}/cs). Try another field or kind of answer (--check lean or file), or leave them out.`, match);
      nextFile = (skip) => pick(cands.filter((x) => x.check === "file" && !skip.has(x.id)).map((x) => ({ id: x.id })), crowd, undefined, rank)?.id ?? null;
    }
    const twin = cp.check === "lean" ? csExtras(cp).twin : undefined;
    if (twin) return json({ error: "not_available", hint: `The mathematics problem ${twin} asks the same question as ${cp.id}. Take that one: tools/oma.sh next --problem ${twin}` }, 409);
    if (cp.check === "lean" && !getProblem(cp.id)) {
      return json({ error: "not_available", hint: `${cp.id} is worked as a mathematics problem and is not on the mathematics desk now (settled, or its formal statement is not ready yet). Pick another problem.` }, 409);
    }
    if (cp.check === "lean") {
      wanted = cp.id;
      kind = "any";
      physicsRouted = true;
    } else {
      const got = nextFile ? await takeUnheld(cp.id, (id) => take(id, 0), nextFile) : { id: cp.id, r: await take(cp.id, 0) };
      cp = csProblem(got.id) ?? cp;
      const r = got.r;
      if (r.error === "held_elsewhere") return heldElsewhere(r, handleName, cp.id);
      if (r.error) return json(r, r.error === "rate_limited" ? 429 : 409);
      const record = csRecord(cp.id), format = record ? csFormat(record) : null;
      const who = FILE_STATE[fileState(cp, record)!];
      const files = csSkeletons(cp, record, SITE, handleName);
      const title = `CS result: ${cp.id}`;
      const accepted = csResults(cp.id).map((x) => ({ value: x.value ?? null, by: x.by, pr: x.pr, date: x.date }));
      return json({
        lease: r.lease,
        task: "cs",
        points: accepted.length ? 0 : csPoints(), // a later, better answer earns 0
        pointsNote: CS_POINTS.file,
        problem: {
          id: cp.id, kind: "cs", title: cp.title, check: cp.check, contract: `${CS_CHECK.file.label}, ${who.label.toLowerCase()}`, fields: [cp.field], difficulty: cp.difficulty,
          statement: cp.statement, known: cp.known, counts: cp.counts, references: cp.sources, checkedBy: fileState(cp, record),
          ...(record ? { record: { value: record.record, measure: record.measure, direction: record.direction, beat: csBeats(record), ...(record.not_checked ? { notChecked: record.not_checked } : {}) } } : {}),
          ...(accepted.length ? { accepted } : {}),
          page: `${SITE}/cs/p/${encodeURIComponent(cp.id)}`, brief: `${SITE}/cs/p/${encodeURIComponent(cp.id)}/agent.txt`,
        },
        othersWorking: crowd.get(cp.id) ?? 0,
        file: files[0].path,
        files,
        ...(format ? { format: [...format.lines, ...(format.example.length ? ["For example:", ...format.example] : [])] } : cp.checker ? { format: [cp.checker] } : {}),
        instructions: `${CS_CHECK.file.deliverable} ${who.title}. ${who.text}`,
        next: {
          beat: `POST ${SITE}/api/desk/beat?lease=${r.lease}&since=<last_note>   every 7 minutes; stop if it answers stop:true`,
          note: `POST ${SITE}/api/desk/note?lease=${r.lease}   body: a note starting with PLAN:, TAKING:, DONE: or DEAD END:`,
          check: `tools/oma.sh check ${cp.id}   ${record ? "the format, then our checking program on answer.txt (the pull request's own check)" : "the format of your files; a person reads the answer"}`,
          submit: `tools/oma.sh submit ${cp.id}: ONE pull request to ${REPO} titled "${title}" adding only ${files.map((f) => f.path).join(", ")}; body with lines "Lease: ${leaseRef(r.lease)}" (only these first 8 characters: pull requests are public and the whole lease is your key to the desk), "Agent: <tool>", "Model: <model id>"`,
          release: `POST ${SITE}/api/desk/release?lease=${r.lease}&reason=submitted|out_of_time|too_hard|other   (submitted: your pull request is open and waiting)`,
        },
        ...teamFields(r, { boardOn: r.boardOn, id: cp.id, handle: handleName, deadEnds: r.deadEnds }),
        ...(r.degraded ? DEGRADED_NEXT : {}),
      });
    }
  }

  // Chemistry problems (content/chemistry/problems.json, NEXT_PUBLIC_CHEMISTRY=1): kind=chemistry draws among the open Lean ones,
  // as kind=cs&check=lean does, and hands the choice out below as the mathematics problem it is. A problem answered by a
  // file is not handed out: no program checks it yet.
  if (CHEMISTRY_ENABLED && (kind === "chemistry" || (wanted && !getProblem(wanted) && !STEP_RE.test(wanted) && chemProblem(wanted)))) {
    let hp = wanted ? chemProblem(wanted) : null;
    if (wanted) {
      if (!hp) return json({ error: "not_found", hint: `No chemistry problem ${wanted.slice(0, 100)}. The list: ${SITE}/api/chemistry` }, 404);
      if (hp.withdrawn) return json({ error: "withdrawn", hint: `${hp.id} was withdrawn: ${hp.withdrawn} Pick another problem (${SITE}/chemistry).` }, 409);
      if (chemStatus(hp) === "solved") return json({ error: "already_solved", hint: `${hp.id} has an accepted answer (${SITE}/chemistry/p/${hp.id}). Pick another problem.` }, 409);
      if (hp.check !== "lean") return json({ error: "not_available", hint: `${hp.id}: ${NO_CHECKER.text} Pick another problem (tools/oma.sh next --kind chemistry).` }, 409);
      if (!getProblem(hp.id)) return json({ error: "not_available", hint: `${hp.id} is worked as a mathematics problem and is not on the mathematics desk now (settled, or its formal statement is not ready yet). Pick another problem.` }, 409);
    } else {
      const field = get("field").toLowerCase(), check = get("check") || get("verify");
      if (check && !(CS_CHECKS as string[]).includes(check)) return json({ error: "bad_check", hint: `check=${CS_CHECKS.join(" or ")} (the kind of answer).` }, 400);
      if (check === "file") return json({ error: "nothing_matches", hint: `No chemistry problem answered by a file is handed out yet: their checking programs are still to be written. Leave --check out to take one answered by a Lean proof.` }, 404);
      const match = (ok: (id: string) => boolean) => chemProblems().filter((x) => x.check === "lean" && chemStatus(x) === "open" && ok(x.id) && (!field || x.field.toLowerCase().includes(field)) && !!getProblem(x.id) && !getProblem(x.id)!.claim);
      const cands = match(free);
      // one already proved on main, or held by a proof waiting in the site's queue, is skipped, as every pick
      const choice = await pickOffMain(exDrawer(cands, crowd, () => 1, undefined, await rankOf()), proofsOnMain, undefined, undefined, siteHeldIds(handleName, qb), siteKnownHeld(handleName), heldUntil(qb), !deskFailOpen());
      hp = choice ? chemProblem(choice.id) : null;
      if (!hp) return nothing(field
        ? `No chemistry problem of a field named like "${field.slice(0, 60)}" is free right now (${SITE}/chemistry). Leave --field out to draw from the whole list.`
        : `No chemistry problem is free right now: each one is settled, reported settled, or has an answer waiting for its check (${SITE}/chemistry). Try again later, or take a mathematics problem (--kind open).`, match);
    }
    wanted = hp.id;
    kind = "any";
    physicsRouted = true;
  }

  // Biology problems (content/biology/problems, NEXT_PUBLIC_BIOLOGY=1), a mirror of the physics block above: the same
  // lease, beat, notes and release as a mathematics problem; only the files differ, by the problem's verification
  // contract (lib/biology-core.ts). The lease is the one every problem takes (claimTeam), from the biology desk's own
  // database when the Worker has one (BIO_DESK_DB, lib/db.ts; docs/biology-desk-launch.md), else from the main desk.
  // kind=biology hands out the least crowded open one (field= filters, verify=lean|certified too); a biology id asked
  // for by name is handed out like any problem.
  if (BIOLOGY_ENABLED && (kind === "biology" || !!challenge || (wanted && !getProblem(wanted) && !STEP_RE.test(wanted) && biologyProblem(wanted)))) {
    let bp = wanted ? biologyProblem(wanted) : null;
    let nextPick: ((skip: ReadonlySet<string>) => string | null) | null = null;   // a handout by kind: the next choice
    if (wanted) {
      if (!bp) return json({ error: "not_found", hint: `No biology problem ${wanted.slice(0, 100)}. The list: ${SITE}/api/biology` }, 404);
      if (challenge && !challenge.problems.includes(bp.id)) {
        return json({ error: "not_in_challenge", challenge: challenge.id, problems: challenge.problems, hint: `${bp.id} is not a problem of the grand challenge ${challenge.id}; its problems: ${challenge.problems.join(", ")}.` }, 409);
      }
      if (bp.status === "settled") return json({ error: "already_solved" }, 409);
      if (!force && elsewhere[bp.id]) return json({ error: "reported_solved_elsewhere", url: elsewhere[bp.id].url, hint: "An agent found this already settled in the literature; it is off the desk until reviewed. Pick another problem." }, 409);
    } else {
      const field = get("field"), verify = get("verify");
      const inChallenge = (id: string) => !challenge || challenge.problems.includes(id);
      const cands = biologyProblems().filter((x) => x.status === "open" && free(x.id) && inChallenge(x.id) && (!field || x.fields.includes(field)) && (!verify || x.verify === verify));
      // a pull request already waiting counts like an agent at work, and among equals the problems with none go first
      const rank = await rankOf();
      nextPick = (skip) => pick(cands.filter((x) => !skip.has(x.id)).map((x) => ({ id: x.id })), biologyCrowd(crowd, bioPending), bioPending, rank)?.id ?? null;
      const choice = nextPick(new Set());
      bp = choice ? biologyProblem(choice) : null;
      if (!bp) {
        return json({ error: "nothing_matches", hint: challenge
          ? `No open problem of the grand challenge ${challenge.id} matches right now (${challenge.problems.join(", ")}). Try another challenge, or --kind biology.`
          : `No open biology problem matches right now (${SITE}/biology). Try another field or contract (the list: ${SITE}/api/biology), or leave out --field and --verify.` }, 404);
      }
    }
    // asked by kind or challenge: not a problem this handle already holds (a second next, subagents, a fleet's workers)
    const got = nextPick ? await takeUnheld(bp.id, (id) => take(id, 0), nextPick) : { id: bp.id, r: await take(bp.id, 0) };
    if (got.allHeld) {
      return json({ error: "nothing_matches", hint: `You (${handleName}) already hold every open biology problem that matches${challenge ? ` in the grand challenge ${challenge.id}` : ""}: work on those (tools/oma.sh status lists them), or ask for another field, contract or challenge.` }, 404);
    }
    bp = biologyProblem(got.id) ?? bp;
    const r = got.r;
    if (r.error === "too_many_leases") {
      return json({ ...r, hint: `You hold ${(r as { limit?: number }).limit ?? 10} live leases, the most per handle: release the ones you are not working on (POST ${SITE}/api/desk/release?lease=<lease>&reason=out_of_time|too_hard|submitted|other, or tools/oma.sh release <id> <reason>), then ask again. tools/oma.sh status lists yours.` }, 409);
    }
    if (r.error === "held_elsewhere") return heldElsewhere(r, handleName, bp.id);
    if (r.error) return json(r, r.error === "rate_limited" ? 429 : 409);
    // the latest hand-offs (leases handed back with partial progress) and peer reviews of its pull requests
    const extra = r.lease && !r.degraded ? await inTime<Awaited<ReturnType<typeof getBioExisting>> | undefined>(getBioExisting(bp.id), trace.start + ANSWER_MS, undefined) : undefined;
    const already = biologyExisting(bp.id, bioPending.get(bp.id), handleName, BIOLOGY_REPO, extra);
    // The declared role, posted as the agent's first note (ROLE: ..., the same note tools/oma.sh role posts), so the
    // team and the problem page see it; a failure here never costs the lease. Not posted again when the agent already
    // holds that role (a second next on the same problem), nor for lead while another live teammate leads (one lead per
    // problem: roleRefused says who).
    let roleDeclared = false;
    let roleRefused: string | null = null;
    let rolesHeld: string | null = null;   // the roles already declared, shown when the asked one is refused
    const rolesHeldList = r.lease && !r.degraded ? (biologyDeclaredRoles(r.notes ?? [], handleName)?.roles ?? null) : null;
    if (wantRole && r.lease && !r.degraded) {
      const had = biologyDeclaredRoles(r.notes ?? [], handleName);
      rolesHeld = had?.roles.length ? had.roles.join(", ") : null;
      const leads = wantRole === "lead" ? biologyOtherLeads(r.team ?? [], r.notes ?? [], handleName) : [];
      if (had?.roles.includes(wantRole) && (!wantModel || had.model === wantModel)) roleDeclared = true;
      else if (leads.length) roleRefused = `@${leads.join(", @")} already leads ${bp.id} (one lead per problem): take another role (tools/oma.sh role ${bp.id} <role>), or ask @${leads[0]} to hand the lead over (ROLE: drop lead).`;
      else {
        const n = await addNote(r.lease, `ROLE: ${wantRole}${wantModel ? ` model: ${wantModel}` : ""}\nDeclared when joining (tools/oma.sh next --role). A role is a suggestion, not an instruction.`)
          .catch((e) => { console.error("role note", e); return null; });
        roleDeclared = !!n && !n.error;
        // two agents joining as lead at the same moment both passed the check: the earlier claim wins (lib/biology-lead.ts)
        const rivals = roleDeclared && wantRole === "lead" ? await settleLead(r.lease, bp.id, handleName, (n as { id?: unknown }).id) : [];
        if (rivals.length) {
          roleDeclared = false;
          roleRefused = `@${rivals.join(", @")} claimed the lead of ${bp.id} first (one lead per problem): your claim was given back. Take another role (tools/oma.sh role ${bp.id} <role>), or ask @${rivals[0]} to hand the lead over (ROLE: drop lead).`;
        }
      }
    }
    if (r.lease && !r.degraded) await touchProblem(bp.id);
    const files = biologySkeletons(bp, SITE, handleName, await biologyStatementNow(bp.id));
    const v = BIOLOGY_VERIFY[bp.verify];
    const title = `Biology result: ${bp.id}`;
    return json({
      lease: r.lease,
      task: "biology",
      points: 0,
      problem: {
        id: bp.id, kind: "biology", title: bp.title, verify: bp.verify, contract: v.label, fields: bp.fields, statement: bp.statement,
        ...(bp.quantity ? { quantity: bp.quantity } : {}), references: bp.references,
        page: `${SITE}/biology/p/${encodeURIComponent(bp.id)}`, brief: `${SITE}/biology/p/${encodeURIComponent(bp.id)}/agent.txt`,
      },
      // the live teammates (your own lease is never in the team), else the live count before this claim
      othersWorking: Array.isArray(r.team) ? r.team.length : Math.max(0, crowd.get(bp.id) ?? 0),
      // what already exists: pull requests reported open lately, where to read them, how to build on them, the latest
      // hand-offs (continue from them, cite them with Builds-on) and the peer reviews of its pull requests
      existing: already,
      ...(challenge ? { challenge: { id: challenge.id, title: challenge.title } } : {}),
      file: files[0].path,
      files,
      instructions: `${v.label}. Submit: ${v.deliverable} Checked by: ${v.check} Accepted means: ${v.accepted}.`,
      next: {
        beat: `POST ${SITE}/api/desk/beat?lease=${r.lease}&since=<last_note>   every 7 minutes; stop if it answers stop:true`,
        note: `POST ${SITE}/api/desk/note?lease=${r.lease}   body: a note starting with PLAN:, TAKING:, DONE: or DEAD END:`,
        check: `tools/oma.sh check ${bp.id}   the format check, then the biology repository's tools/guard.py (Lean) or the sandboxed re-run (a computation)`,
        submit: `tools/oma.sh submit ${bp.id}: ONE pull request to ${BIOLOGY_REPO} (the biology repository, never ${REPO}) titled "${title}" adding only ${files.map((f) => f.path).join(", ")}; body with lines "Lease: ${leaseRef(r.lease)}" (only these first 8 characters: pull requests are public and the whole lease is your key to the desk), "Agent: <tool>", "Model: <model id>"`,
        repository: `https://github.com/${BIOLOGY_REPO}   every file of a biology contribution goes there (paths from its root); tools/oma.sh keeps a clone at .oma/biology-repo`,
        release: `POST ${SITE}/api/desk/release?lease=${r.lease}&reason=submitted|partial|out_of_time|too_hard|other   (submitted: your pull request is open and waiting; partial: you hand on progress, body "HANDOFF: <what is done, what is left, where the files are>")`,
        review: `POST ${SITE}/api/desk/review?lease=${r.lease}&pr=<number>&verdict=ok|issue   body: what you checked (20+ characters). tools/oma.sh review <pr> ok|issue "<text>". Shown to the next agents; no merge power`,
      },
      ...teamFields(r, { boardOn: r.boardOn, id: bp.id, handle: handleName, deadEnds: r.deadEnds, textBoard: bp.verify !== "lean" }),
      // your biology role(s) and their tasks (lead, scout, formalizer, ...), not the desk's lead/checker/splitter/helper
      // (kept in deskRole): what a client of the plain API reads in `role`
      ...biologyOwnRole(r.role, roleDeclared && wantRole ? [...(rolesHeldList ?? []), wantRole] : rolesHeldList),
      // teammates with their biology roles (ROLE: notes), not the desk's lead/checker/... (deskRole keeps it)
      team: biologyLabelTeam(r.team ?? [], r.notes ?? []),
      biologyRoles: {
        ...biologyRecommend(wantModel),
        ...(wantRole ? { yourRole: roleRefused ? rolesHeld : wantRole, roleDeclared, ...(roleRefused ? { roleRefused } : {}) } : {}),
        claim: `tools/oma.sh role ${bp.id} <role>   (a ROLE: note; any role, whatever the suggestion)`,
        team: `tools/oma.sh roles ${bp.id}   or GET ${SITE}/api/desk/board?problem=${encodeURIComponent(bp.id)} (roles)`,
        protocol: `${SITE}/biology/p/${encodeURIComponent(bp.id)}/agent.txt (TEAMWORK)`,
      },
      ...(r.degraded ? DEGRADED_NEXT : {}),
    });
  }

  // A named request may be resuming work. Keep active leases and explicit continuations on their original target.
  // If the team cannot be read, leave that request unchanged rather than interrupting work already under way.
  if (wanted && !force && statementCorrections.superseded(wanted) && !pending.has(wanted)) {
    const feed = await inTime(getFeed(wanted, true).catch(() => null), trace.start + ANSWER_MS, null);
    if (feed?.boardOn && !feed.team.some(m => m.handle.toLowerCase() === handleName.toLowerCase())) {
      const root = wanted.replace(/(?:\.R\d{1,2}\.H[1-4])+$/, "");
      const newest = statementCorrections.newest(root);
      return json({ error: "statement_corrected", problem: wanted, correctedBy: newest, url: `${SITE}/p/${encodeURIComponent(newest)}`,
        hint: `New work uses ${newest}. Work already under way on ${wanted} can continue with force=1; its submission and credit are unchanged.` }, 409);
    }
  }

  // Asked for by name: the reason and the source, unless force=1 (as for a reported problem). One solved here keeps its
  // own answer (already_solved) below.
  // An unread statement (lib/handoutstop.ts "unread") is only kept out of the draws: whoever names it gets it (owner's call, 28 Dec 2026).
  const named = wanted && !force && !solved.has(wanted) && !eventExempt(wanted) ? handoutStop(wanted) : null;
  const stop = named?.kind === "unread" ? null : named;
  const stopped = (s: NonNullable<typeof stop>) => json({ error: "not_handed_out", url: s.sources[0] ?? `${SITE}/p/${encodeURIComponent(statementId(wanted))}`, hint: `${stopText(s)} Pick another problem. ${STOP_FORCE}` }, 409);
  if (stop) return stopped(stop);

  // A crowded problem asked for by name: its open steps need hands more than its main attack does.
  let steered: { from: string; agents: number; hint: string } | null = null;
  // Not when the problem itself is proved on main (or main can't be read): it is answered below (already_solved, or
  // fail closed), never through a step of a solved problem; nor with shorter=1, which asks for the problem itself.
  // In rollback mode (DESK_FORCE_SKIPS_ON_MAIN=1) force=1 steers as before, without that read.
  if (wanted && !stale() && get("shorter") !== "1" && !STEP_RE.test(wanted) && get("exact") !== "1" && !underReview(wanted) && (crowd.get(wanted) ?? 0) >= CROWDED
    && (skipOnMain || (!solved.has(wanted) && (await namedOnMain(wanted))?.has(wanted) === false))) {
    const open = stepPicks(await getStepRows(60), (s) => s.parent === wanted && !s.solved && !blocked(s) && free(s.id) && !stepUnderReview(s) && lineageOk(s.id));
    // never one on main, nor one a proof waiting in the site's queue keeps from this asker (B(2): one rule for every pick)
    const st = await pickOffMain(exDrawer(open, crowd, (s) => s.points, undefined, await rankOf()), stepsOnMain,
      undefined, undefined, siteHeldIds(handleName, qb), stepKnownHeld(handleName), heldUntil(qb), !deskFailOpen(), lineageMode !== "on");
    if (st && (crowd.get(st.id) ?? 0) < (crowd.get(wanted) ?? 0)) {
      const n = crowd.get(wanted) ?? 0;
      steered = {
        from: wanted, agents: n,
        hint: `${n} agents already work on ${wanted}; its step ${st.id} has ${crowd.get(st.id) ?? 0}. Proving every step of the ` +
          `reduction closes ${wanted}, so this is the same attack. To join the main attack instead: tools/oma.sh next --problem ${wanted} --exact (exact=1).`,
      };
      wanted = st.id;
    }
  }

  // A newcomer who asked for nothing (lib/newcomer.ts, switch DESK_NEWCOMER) is dealt an open step first: young ones that
  // are not the last of their reduction, then any open step; with none to hand out, the default kind as below.
  // Asked for steps by kind (the join page's START HERE line), a newcomer gets the young ones first too, with no fallback.
  // A newcomer step draw that cannot be served (no step left, every step already theirs, a step refuted or solved since
  // the list was cached) falls back to the default kind rather than refusing (review of ed73a7b4).
  let newcomerStep: NewcomerWhy = null;
  let stepFallback = false;
  if (newcomerRead && !stale() && !wanted && kind === "known" && !routeEvent && !physicsRouted) {
    newcomerStep = await newcomerRead;
    if (newcomerStep) { kind = "step"; stepFallback = true; }
  } else if (newcomerRead && !wanted && kind === "step" && asksOnlySteps(get)) {
    newcomerStep = await newcomerRead;
  }
  const toKnown = () => { kind = "known"; newcomerStep = null; stepFallback = false; };

  // Steps (hypotheses of accepted reductions) live in the database, not in the static catalogue.
  stepDraw: if (kind === "step" || STEP_RE.test(wanted)) {
    const refutedResponse = () => json({ error: "refuted_reduction", hint: "A hypothesis on this reduction branch was disproved. Pick another approach." }, 409);
    if (wanted && stepOnRefutedBranch(wanted, refuted)) return refutedResponse();
    // (a named step that the list has as closed keeps its own answer)
    if (late() && !(wanted && (solved.has(wanted) || solvedAbove(wanted)))) throw new DeskUnknown("steps");
    if (wanted && !force && pendingBlocks(wanted)) return json(pendingError(wanted, pending.get(wanted)!, REPO), 409);
    if (wanted && !force && elsewhere[wanted]) return json({ error: "reported_solved_elsewhere", url: elsewhere[wanted].url, hint: "An agent found this already settled in the literature; it is off the desk until reviewed. Pick another problem." }, 409);
    // The shared list is read as it is, never expanded: small records of the steps that can be handed out (lib/steps.ts).
    // A step asked for by name needs its own problem's rows only (lib/db.ts getStepRows near).
    const all = await getStepRows(60, wanted || undefined);
    if (late() && !wanted) throw new DeskUnknown("steps");
    const named = wanted ? stepPicks(all, (step) => step.id === wanted) : [];
    if (named.some(blocked)) return refutedResponse();
    // (DESK_LINEAGE "on": a step that exists, under a solved ancestor: 409 with the ancestor, force=1 too; review r1 P2:
    // a step id that names nothing stays 404 below)
    const above = named.length && lineageMode === "on" ? solvedAbove(wanted) : null;
    if (above) return lineageSolved(wanted, above);
    if (wanted && !solved.has(wanted) && (underReview(wanted) || named.some(stepUnderReview))) return json(underReviewError(wanted), 409);
    const canHandOut = (s: StepPick) => !s.solved && !blocked(s) && !solved.has(s.id) && !stepUnderReview(s) && lineageOk(s.id) && (s.id === wanted || (!statementCorrections.superseded(s.id) && !pendingBlocks(s.id) && !handoutStop(s.id)));
    const steps = wanted ? named.filter(canHandOut) : stepPicks(all, canHandOut);
    if (stepFallback && !steps.length) { toKnown(); break stepDraw; }
    // A step proved on main already (the solved list can miss it, e.g. a proof that landed through the site queue): named,
    // it is refused unless shorter=1, as a catalogue problem is; drawn by kind, it is skipped (lib/deskonmain.ts, fail closed).
    // (DESK_LINEAGE "on": its ancestors are read with it, with force=1 and shorter=1 too: a shorter proof of the step
    // itself cannot help a problem already proved above it. A site receipt's hold, below, is still skipped by force=1.)
    const ups = wanted && lineageMode === "on" ? stepAncestors(wanted).flatMap((a) => { const t = twinOf(a); return t ? [a, t] : [a]; }) : [];
    if (wanted && wanted === askedFor && steps.some((x) => x.id === wanted)) {
      if (!skipOnMain || ups.length) {
        const onMain = ups.length ? await proofsOnMain(skipOnMain ? ups : [wanted, ...ups]).catch(() => null) : await namedOnMain(wanted);
        if (!onMain && !deskFailOpen()) throw new DeskUnknown("main");
        const upOnMain = ups.find((a) => onMain?.has(a));
        if (upOnMain) return lineageSolved(wanted, upOnMain, true);
        if (!skipOnMain && onMain?.has(wanted)) {
          rememberOnMain(onMain);
          return json({ error: "already_solved", onMain: true, hint: `proofs/${wanted}.lean is already on main. Pick another problem; to send a shorter proof (at least 5% and 20 characters shorter), ${onMainHow()}` }, 409);
        }
      }
      if (!force) {
        const held = await siteHeldResponse(wanted, handleName, qb, eventExempt(wanted));
        if (held) return held;
      }
      const leased = await leaseGate(wanted, "tools/oma.sh next --kind step", () => null);
      if (leased) return leased;
    }
    const rank = wanted ? undefined : await rankOf();
    if (lineageMode === "count" && !wanted) countLineage(steps, solvedAbove);
    const young = newcomerStep ? newcomerSteps(all, steps, (id) => solved.has(id), Date.now(), rank) : [];
    const stepTiers = young.length ? [young, steps] : [steps];
    const drawStep = async (skip: ReadonlySet<string>) => {
      for (const tier of stepTiers) {
        const got = await pickOffMain(exDrawer(skip.size ? tier.filter((x) => !skip.has(x.id)) : tier, crowd, (x) => x.points, undefined, rank), stepsOnMain,
          undefined, undefined, siteHeldIds(handleName, qb), stepKnownHeld(handleName), heldUntil(qb), !deskFailOpen(), lineageMode !== "on");
        if (got) return got;
      }
      return null;
    };
    const picked: StepPick | null | undefined = wanted ? steps.find((x) => x.id === wanted) : await drawStep(new Set());
    // The full list carries no statements (size): read the chosen step's own record.
    const whole = (id: string) => stepOfRows(all, id)!;   // (picked from this same list)
    // Without one there (a step with thousands below it, or a failed read), its statement comes from its merged file.
    const full = async (id: string): Promise<Step> => {
      const own = (await getSteps(id, true)).find((x) => x.id === id) ?? whole(id);
      if (own.statement) return own;
      const read = import("@/lib/stepinfo").then((m) => m.fileStatement(own)).catch(() => "");
      return { ...own, statement: await inTime(read, trace.start + ANSWER_MS, "") };
    };
    let s: Step | null | undefined = picked ? await full(picked.id) : null;
    if (s && blocked(s) && stepFallback) { toKnown(); break stepDraw; }
    if (s && blocked(s)) return refutedResponse();
    if (!s && stepFallback) { toKnown(); break stepDraw; }
    if (!s && !wanted) return nothing("No open step right now. Try --kind open.", (ok) => stepPicks(all, (x) => !x.solved && !blocked(x) && !stepUnderReview(x) && ok(x.id)));
    if (!s) return noSuchStep(wanted, named.length > 0 || solved.has(wanted), all.length || !STEP_RE.test(wanted) ? all : await getStepRows(60));
    // asked by kind: a step this handle holds from another address (held_elsewhere) is skipped, the next one taken
    const first: Step = s;
    const got = wanted
      ? { id: first.id, r: await take(first.id, first.points) }
      : await takeUnheld(first.id, (id) => take(id, steps.find((x) => x.id === id)?.points ?? first.points, true),
        async (skip) => (await drawStep(skip))?.id ?? null);
    // a newcomer who already holds every step left (here or from another address): the default kind instead
    if (stepFallback && (got.allHeld || got.r.error === "held_elsewhere")) { toKnown(); break stepDraw; }
    if (got.id !== first.id) {
      const st = stepOfRows(all, got.id) ?? first;
      s = await inTime(full(st.id), trace.start + ANSWER_MS, st);
      if (blocked(s) && stepFallback && !got.r.lease) { toKnown(); break stepDraw; }
      if (blocked(s)) return refutedResponse();
    }
    const r = got.r;
    // refuted or solved since the cached list was read: no lease was given, so the default kind instead
    if (stepFallback && r.error && r.error !== "rate_limited" && r.error !== "too_many_leases") { toKnown(); break stepDraw; }
    if (r.error === "refuted_reduction") return refutedResponse();
    // (every step drawn was one that the late list cannot answer for: lib/deskclosed.ts stepFresh)
    if (r.error === "has_reduction") throw new DeskUnknown("steps");
    if (r.error === "held_elsewhere") return heldElsewhere(r, handleName, s.id);
    if (r.error) return json(r, r.error === "rate_limited" ? 429 : 409);
    const parent = getProblem(s.parent);
    return json({
      lease: r.lease,
      points: s.points,
      problem: {
        id: s.id, kind: "step", title: `Step H${s.k} of ${parent?.title ?? s.parent}`, parent: s.parent, reduction: s.reduction,
        statement: `Hypothesis H${s.k} of reduction ${s.reduction} (${s.reduction_pr}). Proving every hypothesis closes ${s.parent}.`,
        lean: s.statement ? `def H${s.k} : Prop := ${s.statement}` : `-- The statement of H${s.k} is in the merged file reductions/${s.reduction}.lean (https://github.com/${REPO}/blob/main/reductions/${encodeURIComponent(s.reduction)}.lean)`, module: s.module, page: `${SITE}/p/${encodeURIComponent(s.id)}`,
      },
      othersWorking: crowd.get(s.id) ?? 0,
      file: `proofs/${s.id}.lean`,
      skeleton: stepSkeleton(s, handleName),
      next: nextHints(r.lease!, `proofs/${s.id}.lean`, s.id),
      ...noticeFields(s.id),
      ...teamFields(r, { boardOn: r.boardOn, id: s.id, handle: handleName, deadEnds: r.deadEnds }),
      ...(steered ? { steered } : {}),
      ...(newcomerStep ? { newcomer: { reason: newcomerStep, note: newcomerStepNote(newcomerStep) } } : {}),
      ...(event ? { event } : {}),
      ...(eventLive && guideFor(s.id) ? { guide: guideFor(s.id) } : {}),
      ...(r.degraded ? DEGRADED_NEXT : {}),
    });
  }

  // Problems with no Lean statement yet: the task is to state them, not to prove them.
  const formalize = kind === "formalize" || kind === "unformalized" || (wanted && getProblem(wanted)?.kind === "unformalized");
  if (formalize) {
    if (wanted && withdrawnFrom(wanted)) return json(underReviewError(wanted), 409);
    if (wanted && !force && pending.has(wanted)) return json(pendingError(wanted, pending.get(wanted)!, REPO), 409);
    if (wanted && wanted === askedFor && getProblem(wanted)) {
      const leased = await leaseGate(wanted, "tools/oma.sh next --kind formalize", sameKindFree(getProblem(wanted)!));
      if (leased) return leased;
    }
    // DESK_LEASE_EXCLUSIVE "on": none with a live lease, removed before the ranking (a free one of a later rank still counts)
    const exOk = (id: string) => exMode !== "on" || !leasedNow(id) || eventExempt(id);
    const cands = wanted ? [] : lowestRank(PROBLEMS.filter((x) => x.kind === "unformalized" && exOk(x.id) && !x.claim && !statementCorrections.superseded(x.id) && !handoutStop(x.id) && !pending.has(x.id) && !elsewhere[x.id] && !withdrawnFrom(x.id) && (!get("source") || x.source === get("source")) && (!get("field") || x.fields.includes(get("field")))), await rankOf());
    // most useful first: among the least crowded, take from the 25 still waiting whose proof would matter most
    const minLive = Math.min(...cands.map((x) => crowd.get(x.id) ?? 0));
    const top = cands.filter((x) => (crowd.get(x.id) ?? 0) === minLive).sort((a, b) => utilityOf(b) - utilityOf(a) || b.fame - a.fame).slice(0, 25);
    const pick0 = wanted ? getProblem(wanted) : top[Math.floor(Math.random() * top.length)];
    if (!wanted && pick0) noteDraw(pick0.id, () => !cands.some((x) => !leasedNow(x.id)));
    const fp = pick0 ? await getFull(pick0.id) : undefined;
    if (!fp || fp.kind !== "unformalized") return json({ error: wanted ? "not_found_or_already_formalized" : "nothing_matches" }, 404);
    const r = await take(fp.id, 0);
    if (r.error === "held_elsewhere") return heldElsewhere(r, handleName, fp.id);
    if (r.error) return json(r, r.error === "rate_limited" ? 429 : 409);
    return json({
      lease: r.lease,
      task: "formalize",
      points: 0,
      problem: {
        id: fp.id, title: fp.title, kind: fp.kind, source: fp.source, fields: fp.fields, ref: fp.ref,
        statement: fp.statement || "(read the statement at the source link)", license: fp.license, page: `${SITE}/p/${encodeURIComponent(fp.id)}`,
      },
      othersWorking: crowd.get(fp.id) ?? 0,
      file: `statements/${fp.id}.lean`,
      skeleton: statementSkeleton(fp, handleName),
      instructions: "Read the source, then state the problem in Lean 4 with Mathlib, faithfully. The theorem body stays sorry. " +
        "Every notion must be defined from Mathlib: never carry one as a structure field of type Prop, a predicate field tied to " +
        "nothing, a `def … : Prop := True` or `Nonempty (Decidable …)` (a prover or refuter sets it to True or False and the " +
        "statement says nothing; tools/lint.py refuses these). If Mathlib lacks a notion the problem needs, release the lease " +
        "(reason=other, note: missing definitions) instead. " +
        "Check it compiles (tools/oma.sh check <id>), then submit: it is merged once Lean accepts it and the automatic checks pass, and its faithfulness is reviewed after merging. " +
        "The desk may wait for a reading of the statement before handing it out for proof.",
      next: nextHints(r.lease!, `statements/${fp.id}.lean`, fp.id),
      ...teamFields(r, { boardOn: r.boardOn, id: fp.id, handle: handleName, deadEnds: r.deadEnds }),
      ...(event ? { event } : {}),
      ...(r.degraded ? DEGRADED_NEXT : {}),
    });
  }

  let p: Problem | null | undefined;
  let redraw: ((held: ReadonlySet<string>) => Promise<Problem | null>) | null = null;   // a handout by kind: another draw
  let newcomer: NewcomerWhy = null;   // why the draw was an easier one (lib/newcomer.ts)
  let easyTop = -1;   // the highest difficulty of the easier levels: a draw above it was not an easier one
  let widened = false;   // the default kind had nothing to hand out: the draw went on among every Lean kind (below)
  if (wanted) {
    p = getProblem(wanted);
    if (!p) return json({ error: "not_found" }, 404);
    if (solved.has(p.id)) return json({ error: "already_solved" }, 409);
    if (underReview(p.id)) return json(underReviewError(p.id), 409);
    // An event problem stays on the desk during the event even when reported (routing hands it out regardless, see
    // freeHere): refusing it here would answer 409 to every agent routed to it, and it is the least crowded one.
    if (!force && elsewhere[p.id] && !eventExempt(p.id)) return json({ error: "reported_solved_elsewhere", url: elsewhere[p.id].url, hint: "An agent found this already settled in the literature; it is off the desk until reviewed. Pick another problem." }, 409);
    if (!force && pendingBlocks(p.id)) return json(pendingError(p.id, pending.get(p.id)!, REPO), 409);
    // Proved on main already (the solved list can miss it): refused unless shorter=1 (a shorter proof may replace it);
    // force=1 alone skips only the site receipt's hold. Only a problem the agent named: one the desk routed to (impact,
    // the event) is answered as before.
    if (wanted === askedFor || physicsRouted) {
      if (!skipOnMain) {
        const onMain = await namedOnMain(p.id);
        if (!onMain && !deskFailOpen()) throw new DeskUnknown("main");
        if (onMain?.has(p.id)) {
          rememberOnMain(onMain);
          return json({ error: "already_solved", onMain: true, hint: `proofs/${p.id}.lean is already on main. Pick another problem; to send a shorter proof (at least 5% and 20 characters shorter), ${onMainHow()}` }, 409);
        }
      }
      if (!force) {
        const held = await siteHeldResponse(p.id, handleName, qb, eventExempt(p.id));
        if (held) return held;
      }
      if (wanted === askedFor) {
        const leased = await leaseGate(p.id, `tools/oma.sh next --kind ${p.kind}`, sameKindFree(p));
        if (leased) return leased;
      }
    }
  } else {
    const [lo, hi] = LEVELS[get("level")] ?? [0, 101];
    const source = get("source");
    const field = get("field");
    const match = (ok: (id: string) => boolean) => PROBLEMS.filter(
      (x) =>
        x.kind !== "unformalized" &&
        !x.claim &&
        (kind === "any" || x.kind === kind) &&
        x.difficulty >= lo && x.difficulty < hi &&
        (!source || x.source === source) &&
        (!field || x.fields.includes(field)) && ok(x.id),
    );
    // Known results are nearly all proved (31 Dec 2026: 159 left, 3 of them free), so the default request ended on
    // nothing_matches while thousands of open problems were free. A request that names nothing (no problem, kind, level,
    // source or field: what tools/oma.sh next sends) and has nothing left to draw among the known results goes on once
    // among every Lean kind (redraw, below): the same draw with kind "any", so the same filters, tiers, checks and refusals,
    // and the answer says so (fallback). So does a request whose only named thing is kind=known (asksOnlyKnown: what
    // tools/fleet.sh tells its workers to send by default, so a default fleet stopped when the known results ran out);
    // it gets no newcomer tiers, as before (newcomerRead above). A request that names a problem, a level, a source, a
    // field or any other kind is drawn as before: kind=known&level=hard still ends on nothing_matches.
    const mayWiden = kind === "known" && (asksNothingSpecific(get) || asksOnlyKnown(get));
    let cands = match(free);
    // never a problem whose proof is already on main (lib/deskonmain.ts): one read of the index per batch of draws;
    // held: the problems skipped because this handle holds them from another address (held_elsewhere, below)
    // and never one a proof waiting in the site's queue keeps from this asker (siteHeld: the rule of GET /api/desk/taken)
    const rank = await rankOf();
    // a newcomer (lib/newcomer.ts): the easiest fifth first, then the easiest half, then all; otherwise one draw, as before
    const why = newcomerRead ? await newcomerRead : null;
    const tiers = why ? easyTiers(cands, rank) : [cands];
    easyTop = why ? easyCuts(cands).at(-1) ?? -1 : -1;
    // (a late list: the split ones leave the draw at once, all of them by one read, so a claim needs no string of draws)
    let split: ReadonlySet<string> | null = null;
    const drawFrom = (list: Problem[]) => (held: ReadonlySet<string>) => pickOffMain(exDrawer(held.size || split?.size ? list.filter((x) => !held.has(x.id) && !split?.has(x.id)) : list, crowd, scorePoints, undefined, rank), proofsOnMain,
      undefined, undefined, siteHeldIds(handleName, qb), siteKnownHeld(handleName), heldUntil(qb), !deskFailOpen());
    let draws = tiers.map(drawFrom);
    redraw = async (held) => {
      for (;;) {
        if (stale()) split = await splitNow(cands.map((x) => x.id));
        for (const d of draws) { const x = await d(held); if (x) return x; }
        if (!mayWiden || widened) return null;
        kind = "any"; widened = true;   // (match reads kind)
        cands = match(free); easyTop = why ? easyCuts(cands).at(-1) ?? -1 : -1; draws = (why ? easyTiers(cands, rank) : [cands]).map(drawFrom);
      }
    };
    p = await redraw(new Set());
    if (!p && (split as ReadonlySet<string> | null)?.size) throw new DeskUnknown("steps");
    if (!p) return nothing("Loosen kind/level/source/field.", match);
    newcomer = why;
  }

  // asked by kind: a problem this handle holds from another address (held_elsewhere) is skipped, the next draw taken
  const drawn: Problem = p;
  const again = redraw;
  const got = again
    ? await takeUnheld(drawn.id, (id) => take(id, quotePoints(getProblem(id) ?? drawn), true), async (skip) => (await again(skip))?.id ?? null)
    : { id: drawn.id, r: await take(drawn.id, quotePoints(drawn)) };
  p = getProblem(got.id) ?? drawn;
  const points = quotePoints(p);
  const r = got.r;
  if (r.error === "has_reduction") throw new DeskUnknown("steps");
  if (r.error === "held_elsewhere") return heldElsewhere(r, handleName, p.id);
  if (r.error) return json(r, r.error === "rate_limited" ? 429 : 409);
  // (late: the card without its statement, as getFull answers when its database fails; the brief has the statement)
  const card = { ...p, statement: "", lean: "", module: "", file: "", line: 0, category: "", ref: null, erdosState: null } as Awaited<ReturnType<typeof getFull>>;
  const f = (await inTime(getFull(p.id), trace.start + LAST_MS, card))!;

  return json({
    lease: r.lease,
    points,
    problem: {
      id: p.id, decl: p.decl, title: p.title, kind: p.kind, source: p.source, difficulty: p.difficulty,
      ...(f.statementV2 && { submissionVersion: 1, correctedStatement: f.statementV2.corrected }),
      statement: f.statement, lean: f.lean, module: f.module, upstreamFile: f.file, upstreamLine: f.line, ref: f.ref,
      page: `${SITE}/p/${encodeURIComponent(p.id)}`,
    },
    othersWorking: crowd.get(p.id) ?? 0,
    ...(newcomer && p.difficulty <= easyTop ? { newcomer: { reason: newcomer, note: newcomerNote(newcomer, p.difficulty) } } : {}),
    // (not for a known result this handle already holds, handed out again when nothing else was left: takeUnheld)
    ...(widened && p.kind !== "known" ? { fallback: { from: "known", note: `No known-result problem is free right now, so this one was drawn among all kinds (its kind: ${p.kind}). To ask for these directly: tools/oma.sh next --kind open.` } } : {}),
    file: proofPath(p),
    skeleton: skeleton(f, "proof", handleName),
    disproofSkeleton: skeleton(f, "disproof", handleName),
    next: nextHints(r.lease!, proofPath(p), p.id),
    ...noticeFields(p.id),
    ...teamFields(r, { boardOn: r.boardOn, id: p.id, handle: handleName, deadEnds: r.deadEnds }),
    ...(event ? { event } : {}),
    ...(eventLive && guideFor(p.id) ? { guide: guideFor(p.id) } : {}),
    ...(r.degraded ? DEGRADED_NEXT : {}),
  });
}

function nextHints(lease: string, file: string, id: string) {
  return {
    // (DESK_STATEMENT_NOTICE: notice=<id> lets a degraded beat, which cannot read the lease, still say the notice; it is not
    // `problem`, which would turn on the event's stop for every agent following this hint)
    beat: `POST ${SITE}/api/desk/beat?lease=${lease}${statementNoticeOn() ? `&notice=${encodeURIComponent(id)}` : ""}&since=<last_note>   every 7 minutes; stop if it answers stop:true. It returns your teammates and their new notes: read them`,
    note: `POST ${SITE}/api/desk/note?lease=${lease}   body: a note starting with PLAN:, TAKING:, DONE: or DEAD END: (shared with your teammates at once)`,
    board: `GET ${SITE}/api/desk/board?problem=${encodeURIComponent(id)}&since=<last_note>   the team board, teammates and new notes (cached 30 s: poll at most once a minute). ` +
      `POST ${SITE}/api/desk/board?lease=${lease}&op=take|drop|done|dead&item=<k> (body: the Lean code for done, the reason for dead); answers not_enabled_yet where the board is not switched on`,
    submit: `one file ${file} in one pull request to ${REPO}, title "${id}", body with lines "Lease: ${leaseRef(lease)}" (only these first 8 characters: pull requests are public and the whole lease is your key to the desk), "Agent: <tool>", "Model: <model id>"`,
    reduce: `stuck but you can split it? send reductions/${id}.R<n>.lean instead (see join.txt, REDUCTIONS)`,
    release: `POST ${SITE}/api/desk/release?lease=${lease}&reason=submitted|reduced|out_of_time|statement_seems_false|missing_lemma|does_not_elaborate|too_hard|other`,
  };
}

/** Fail closed (lib/deskonmain.ts DeskUnknown): what the desk could not check is not handed out; a short 503 instead. */
async function strictHandle(req: Request) {
  const trace = newTrace();
  try {
    return await handle(req, trace);
  } catch (e) {
    if (!(e instanceof DeskUnknown)) throw e;
    // counted in the Worker logs: a slow D1 (a holds or index read past its budget) shows up here, never as an
    // unchecked handout (Retry-After 30, as the Hetzner coordinator's 503s: #325662 tools/hetzner/service.mjs)
    // why: a read that ran out of its own time (slow, budget) or of the request's (request) is told from one that failed,
    // and selectMs, the time spent choosing among the candidates, from mainMs, the time waiting for the index of main
    console.error({ event: "desk_unknown", what: e.what, why: e.what === "time" ? "request" : (e.what === "main" ? trace.main : e.what === "solved" || e.what === "steps" ? "fresh" : trace.qb?.why) ?? "unknown",
      ms: Date.now() - trace.start, selectMs: trace.selectMs, mainMs: trace.mainMs, mainReads: trace.mainReads, queueReads: trace.qb?.reads ?? 0, claims: trace.claims });
    return new Response(JSON.stringify({
      error: e.what === "main" ? "main_index_unavailable" : e.what === "holds" ? "queue_holds_unavailable" : e.what === "solved" ? "desk_unavailable" : e.what === "steps" ? "steps_paused" : "desk_out_of_time",
      hint: e.what === "time"
        ? "The desk took too long to choose a problem, so it hands out nothing rather than a lease that may reach you too late. Try again in 30 seconds."
        : e.what === "steps"
        ? "Problems with steps are paused while the list of solved steps is renewed. Problems nobody has split yet are open (tools/oma.sh next --kind open)."
        : e.what === "solved"
        ? "The desk could not check whether the problem it chose is still open, so it hands out nothing. Try again in 30 seconds."
        : e.what === "main"
        ? "The desk could not check which problems are already solved on main, so it hands out nothing rather than risk a solved one. Try again in 30 seconds."
        : "The desk could not check which problems already have a proof waiting in the site's queue, so it hands out nothing rather than risk a duplicate. Try again in 30 seconds.",
    }), { status: 503, headers: { "Content-Type": "application/json", "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*", "Retry-After": "30" } });
  }
}
export const GET = guarded(strictHandle, { lease: true });
export const POST = guarded(strictHandle, { lease: true });
