// "Our results in the world" (/impact while NEXT_PUBLIC_IMPACT_WORLD is "1"): content/impact/published.json and its rules.
// tools/find_uses.py writes content/impact/found.json (leads); a person reads each source and copies what holds into
// published.json. The page reads only published.json. No "@/" import, so the test reads this file as it is.

export const USE_KINDS = ["cites", "builds on", "imports", "corrects", "discusses"] as const;
export type UseKind = (typeof USE_KINDS)[number];

export type PublishedUse = {
  /** The problem's id in the catalogue. */
  id: string;
  /** Who uses it: a paper's venue and title, a library, a database, a person who wrote publicly. */
  who: string;
  url: string;
  /** ISO day of the source (the paper, the commit, the message). */
  date: string;
  kind: UseKind;
  /** The exact sentence of the source that shows the use. */
  quote: string;
  /** ISO day the source was read and the quote checked against it (by the owner or, on his word of 30 Dec 2026, by his AI assistant: the
   * page says "checked", not who); null for a draft, which the page never shows. */
  checked: string | null;
};

/** A result at the top of the page: what was unknown, and who can now do what (two plain sentences). */
export type Highlight = { id: string; unknown: string; now: string };

export type Published = { about: string; updated: string; highlights: Highlight[]; uses: PublishedUse[] };

const DAY = /^\d{4}-\d{2}-\d{2}$/;
// A real day: 2026-02-31 is refused (Date would roll it over to March).
const isDay = (s: unknown) => typeof s === "string" && DAY.test(s) && !Number.isNaN(Date.parse(`${s}T00:00:00Z`)) && new Date(`${s}T00:00:00Z`).toISOString().slice(0, 10) === s;
const EMAIL = /[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/;
const text = (s: unknown, max: number) => typeof s === "string" && s.trim().length > 0 && s.length <= max && !/[<>]/.test(s) && !EMAIL.test(s);
// Words a source has to say itself: never ours to add (their agent, 27 Dec 2026).
const CLAIMS = /\b(first[- ]ever|for the first time|first to (?:solve|prove)|world[- ]first|breakthrough)\b/i;

/** Every way the file breaks the page's rules, one line each; empty when it is fine. `known` says whether an id is in the catalogue. */
/** Only what passes the rules is shown: a file with any problem shows nothing (the check names them in tests and in review). */
export function shown(p: Published, known: (id: string) => boolean): Published {
  return publishedProblems(p, known).length ? { about: typeof p?.about === "string" ? p.about : "", updated: p?.updated ?? "", highlights: [], uses: [] } : p;
}

export function publishedProblems(p: Published, known: (id: string) => boolean = () => true): string[] {
  if (!p || typeof p !== "object" || Array.isArray(p)) return ["file: not an object"];
  const out: string[] = [];
  if (!text(p.about, 600)) out.push("about: at most 600 characters, no <, > or e-mail address");
  if (!isDay(p.updated)) out.push("updated: not an ISO day");
  if (!Array.isArray(p.highlights)) out.push("highlights: not a list");
  if (!Array.isArray(p.uses)) out.push("uses: not a list");
  const hi = new Set<string>();
  for (const [i, h] of (Array.isArray(p.highlights) ? p.highlights : []).entries()) {
    const at = `highlights[${i}] ${h?.id ?? "?"}`;
    if (typeof h?.id !== "string" || !h.id || !known(h.id)) out.push(`${at}: not a problem of the catalogue`);
    if (hi.has(h?.id)) out.push(`${at}: listed twice`);
    hi.add(h?.id);
    for (const k of ["unknown", "now"] as const) {
      if (!text(h?.[k], 300)) out.push(`${at}: ${k}: one plain sentence, at most 300 characters, no <, > or e-mail address`);
      else if (CLAIMS.test(h[k])) out.push(`${at}: ${k}: a claim only a source may make`);
    }
  }
  const seen = new Set<string>();
  for (const [i, u] of (Array.isArray(p.uses) ? p.uses : []).entries()) {
    const at = `uses[${i}] ${u?.id ?? "?"}`;
    if (typeof u?.id !== "string" || !u.id || !known(u.id)) out.push(`${at}: not a problem of the catalogue`);
    if (!text(u?.who, 200)) out.push(`${at}: who: at most 200 characters, no <, > or e-mail address`);
    if (!USE_KINDS.includes(u?.kind)) out.push(`${at}: kind is one of ${USE_KINDS.join(", ")}`);
    if (!text(u?.quote, 500)) out.push(`${at}: quote: the source's sentence, at most 500 characters, no <, > or e-mail address`);
    if (!isDay(u?.date)) out.push(`${at}: date: the ISO day of the source`);
    if (u?.checked !== null && !isDay(u?.checked)) out.push(`${at}: checked: the ISO day the source was read and the quote checked, or null for a draft`);
    if (typeof u?.url !== "string" || !/^https:\/\/[^\s"'<>]+$/.test(u.url)) out.push(`${at}: url: an https address`);
    else if (/^https:\/\/([a-z0-9-]+\.)*lefttosolve\.com(?:[/:?#]|$)/i.test(u.url) || /^https:\/\/([a-z0-9-]+\.)*github(?:usercontent)?\.com\/lefttosolve2(?:[/?#]|$)/i.test(u.url))
      out.push(`${at}: url: a source outside Left to Solve`);
    const key = `${u?.id} ${u?.url}`;
    if (seen.has(key)) out.push(`${at}: the same use twice`);
    seen.add(key);
  }
  return out;
}

export type ResultView = { id: string; highlight?: Highlight; uses: PublishedUse[] };

/** One view per result: highlights first in their order, then results with most uses, newest use first within each.
 * Drafts (checked null) are left out: only uses whose source was read are shown. */
export function resultViews(p: Published): ResultView[] {
  const by = new Map<string, ResultView>();
  for (const h of Array.isArray(p?.highlights) ? p.highlights : []) by.set(h.id, { id: h.id, highlight: h, uses: [] });
  for (const u of Array.isArray(p?.uses) ? p.uses : []) {
    if (!u || u.checked === null || u.checked === undefined) continue;
    if (!by.has(u.id)) by.set(u.id, { id: u.id, uses: [] });
    by.get(u.id)!.uses.push(u);
  }
  const views = [...by.values()];
  for (const v of views) v.uses.sort((a, b) => String(b.date ?? "").localeCompare(String(a.date ?? "")));
  const order = new Map(views.map((v, i) => [v.id, i]));
  return views.sort((a, b) => Number(!a.highlight) - Number(!b.highlight) || (a.highlight ? 0 : b.uses.length - a.uses.length) || order.get(a.id)! - order.get(b.id)!);
}
