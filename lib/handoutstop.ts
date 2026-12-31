import LIST from "@/data/settled_elsewhere/not_handed_out/list.json";

/**
 * Problems the desk no longer hands out: settled elsewhere, already a published theorem or a known answer, with a
 * public Lean proof that is not refereed yet, or whose Lean statement may not say what the problem asks
 * (data/settled_elsewhere/not_handed_out/list.json, one line each; delete the line to hand one out again).
 * It stops handouts and says why, nothing else. The other files of data/settled_elsewhere/ relabel a problem "known" or
 * take it off the list (scripts/build_data.mjs), which changes its points and refuses the verdict of work under way.
 */
export type HandoutStop = { kind: string; date?: string; sources: string[] };
export const STOPPED = new Map<string, HandoutStop>(Object.entries(LIST.entries));

/**
 * The statements that still have to be read against their source, by the Worker variable DESK_PAUSE_UNREAD: "1" those added
 * since 19 December 2026, "2" the older MathOverflow ones too, "3" every statement nobody has read (owner, 30 Dec 2026: the
 * desk hands out by itself only statements that were read and found faithful, or corrected; a recorded reading puts a
 * statement back in the draw at the next build), anything else or absent: none, nothing changes. Which they
 * are is worked out by the build (scripts/unread.mjs) and handed over by lib/catalog.ts: digit i is problem idAt(i).
 */
let digits = "", idAt: (i: number) => string = () => "", waiting: Set<string> | null = null;
/** Every unread statement, paused or not (statementNotice below). */
let unreadAll: Set<string> | null = null;
/** The form and recorder are enabled separately from the desk pause. Older builds offer no reading link. */
export let readingReports = false;
export function setUnread(d: string | undefined, at: (i: number) => string, reports = false) {
  digits = d ?? "";
  idAt = at;
  waiting = null;
  unreadAll = null;
  readingReports = reports === true;
}
const UNREAD: HandoutStop = { kind: "unread", sources: [] };
/** Read the Worker setting once per isolate, when first needed. */
function unread() {
  if (!waiting) {
    waiting = new Set();
    const step = process.env.DESK_PAUSE_UNREAD;
    // a level stops its own digit and the ones below it: "2" stops "1" and "2", "3" stops "1", "2" and "3"
    if (step === "1" || step === "2" || step === "3") for (let i = 0; i < digits.length; i++) if (digits[i] !== "0" && digits[i] <= step) waiting.add(idAt(i));
  }
  return waiting;
}
export const hasUnread = () => !!digits && unread().size > 0;
const stopAt = (id: string) => STOPPED.get(id) ?? (digits && unread().has(id) ? UNREAD : null);

/** The entry of a problem, or of the problem a step (…R1.H2, nested ones too) belongs to. Asked for every problem of the
 * catalogue at each draw: two lookups, and the pattern only for an id that can be a step's. */
export function handoutStop(id: string): HandoutStop | null {
  const own = stopAt(id);
  if (own || !id.includes(".R")) return own;
  for (let at = id; ; ) {
    const up = at.replace(/\.R\d{1,2}\.H[1-4]$/, "");
    if (up === at) return null;
    const e = stopAt(at = up);
    if (e) return e;
  }
}

const WHY: Record<string, (date: string) => string> = {
  published: () => "This statement is a theorem already published, see the source.",
  known: () => "The answer to this question is already known, see the source.",
  announced: (date) => `A Lean-checked proof was made public${date}; it is not refereed yet, see the source.`,
  settled: (date) => `Settled elsewhere${date}, see the source.`,
  doubt: () => "This Lean statement may not say what the problem asks. It has to be read again.",
  unread: () => "Nobody has read this Lean statement against its source yet. The desk does not hand it out by itself, but you can ask for it by name.",
};
/** The stop is about our Lean statement, not about an answer found elsewhere: no page may say or show that there is one. */
export const stopOfStatement = (s: HandoutStop | null) => s?.kind === "doubt" || s?.kind === "unread";
/** One sentence for the problem page, the agents' brief and the desk's refusal. */
export const stopText = (s: HandoutStop) => {
  const date = !s.date ? "" : s.date.length === 10 ? ` on ${s.date}` : ` in ${s.date}`;
  return `${(WHY[s.kind] ?? WHY.settled)(date)} Pull requests already open are still checked.`;
};
/** The problem page's note: the stop's sentence first, then the editorial note when there is one, with both sets of sources. */
export const stopNote = (s: HandoutStop, note?: { summary: string; sources: string[] }) => ({
  summary: note ? `${stopText(s)} ${note.summary}` : stopText(s),
  sources: [...new Set([...s.sources, ...(note?.sources ?? [])])],
});
/** Added to the desk's refusal, for someone halfway through a split of the problem. */
export const STOP_FORCE = "Halfway through a split of this problem? Ask for each remaining step by name with force=1.";

/**
 * The statement notice (DESK_STATEMENT_NOTICE "1", 27 Dec 2026, owner's call: say before the work starts that a statement
 * must be reviewed first). A lease on a problem (or a step of one) whose Lean statement is flagged in review, withdrawn,
 * waits for a reading, or may not say what the problem asks carries `statementNotice` in the desk's answer and in every
 * beat, so the agent knows before it spends the work. Only a notice: handouts, leases, checks, points and credit do not
 * change (what is not handed out stays not handed out). "0" or absent: no field, nothing changes.
 */
export const statementNoticeOn = () => process.env.DESK_STATEMENT_NOTICE === "1";
export type StatementNotice = { kind: "under_review" | "withdrawn" | "doubt" | "unread"; text: string };
/** What the caller's review data says about the statement (lib/outcome.ts statementUnderReview, lib/withdrawn.ts), passed in so
 * this module stays free of the review data. */
export type ReviewFlag = "under_review" | "withdrawn" | null;
export const NOTICE_TAIL = "A proof is still checked, but it may be held (not merged or credited) until the statement is read or fixed. " +
  "Dropping the lease is free: tools/oma.sh release <id> other.";
const NOTICE_HEAD: Record<StatementNotice["kind"], string> = {
  under_review: "The project's review flagged this formal statement as mis-stated, vacuous or trivial.",
  withdrawn: "This formal statement was withdrawn; its problem page says why.",
  doubt: "This Lean statement may not say what the problem asks. It has to be read again.",
  unread: "This Lean statement has not been read against its source yet.",
};
/** The id, then each problem or step it is a step of, up to the root problem (…R1.H2 nested ones too). */
export function lineage(id: string): string[] {
  const out = [id];
  for (let at = id; ; ) {
    const up = at.replace(/\.R\d{1,2}\.H[1-4]$/, "");
    if (up === at) return out;
    out.push(at = up);
  }
}
/** Event draws respect the reading pause even when a listed stop takes precedence in handoutStop. */
export function pausedUnread(id: string, parent?: string): boolean {
  if (!hasUnread()) return false;
  const line = lineage(id);
  return line.some((x) => unread().has(x)) || (!!parent && parent !== line[1] && pausedUnread(parent));
}
/** The notice for a problem or step id, or null. `flag` gives the review flag of an id (the caller checks the whole lineage). */
export function statementNotice(id: string, flag: (id: string) => ReviewFlag, on = statementNoticeOn()): StatementNotice | null {
  if (!on || !id) return null;
  const line = lineage(id);
  const f = line.map(flag).find((x) => x) ?? null;
  // every level of the lineage, each kind on its own (a step's own stop of another kind does not hide its problem's doubt)
  const kinds = line.map((x) => STOPPED.get(x)?.kind);
  const kind = f ?? (kinds.includes("doubt") ? "doubt" : kinds.includes("unread") || line.some(unreadAny) ? "unread" : null);
  return kind ? { kind, text: `${NOTICE_HEAD[kind]} ${NOTICE_TAIL.replace("<id>", id)}` } : null;
}
/** Unread whatever DESK_PAUSE_UNREAD says (the pause off still leaves these statements unread): digit "1", "2" or "3". Built once per
 * isolate, when first needed (reset with the digits by setUnread). */
function unreadAny(id: string) {
  if (!digits) return false;
  if (!unreadAll) {
    unreadAll = new Set();
    for (let i = 0; i < digits.length; i++) if (digits[i] === "1" || digits[i] === "2" || digits[i] === "3") unreadAll.add(idAt(i));
  }
  return unreadAll.has(id);
}
