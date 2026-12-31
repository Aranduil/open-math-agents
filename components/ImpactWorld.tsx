import Link from "@/components/Link";
import { plainTitle } from "@/lib/texplain";
import { REPO_URL } from "@/lib/site";
import { resultViews, type Published } from "@/lib/impactworld";

const day = (s: string) => new Date(`${s}T00:00:00Z`).toLocaleDateString("en-GB", { day: "numeric", month: "long", year: "numeric", timeZone: "UTC" });

/** "Our results in the world" (app/impact while NEXT_PUBLIC_IMPACT_WORLD is "1"). English only for now: no marks, lang="en"
 * (docs/languages.md). Reads only the published file; the found file is never shown. */
export default function ImpactWorld({ data, find }: { data: Published; find: (id: string) => { title: string; href: string } | null }) {
  const views = resultViews(data);
  const used = views.filter((v) => v.uses.length).length;
  return (
    <main className="wrap prose" lang="en" style={{ maxWidth: 900 }}>
      <h1>Our results in the world</h1>
      <p>{data.about}</p>
      {views.length ? (
        <p className="callout">{views.length === 1 ? (used ? "The result listed here has a use outside Left to Solve that we know of." : "The result listed here has no use outside Left to Solve that we know of yet.") : `${used} of ${views.length} results listed here have a use outside Left to Solve that we know of.`} Updated {day(data.updated)}.</p>
      ) : (
        <p className="callout">No result is listed yet: each use waits for its source to be read and its quote checked. Updated {day(data.updated)}.</p>
      )}
      {views.map((v) => {
        const p = find(v.id);
        return (
          <section key={v.id} style={{ borderBottom: "1px solid var(--line)", padding: "14px 0" }}>
            <h2 style={{ fontSize: "1.1rem", margin: 0 }}><Link href={p?.href ?? `/p/${encodeURIComponent(v.id)}`}>{p ? plainTitle(p.title) : v.id}</Link></h2>
            {v.highlight ? (
              <>
                <p style={{ margin: "6px 0" }}><b>Before:</b> {v.highlight.unknown}</p>
                <p style={{ margin: "6px 0" }}><b>Now:</b> {v.highlight.now}</p>
              </>
            ) : null}
            {v.uses.length ? (
              <ul style={{ margin: "6px 0 0", paddingLeft: "1.2em" }}>
                {v.uses.map((u) => (
                  <li key={u.url} style={{ margin: "6px 0" }}>
                    <a href={u.url} target="_blank" rel="noreferrer">{u.who}</a> {u.kind} it ({day(u.date)}):
                    <blockquote style={{ margin: "4px 0 0", color: "var(--muted)" }}>{u.quote}</blockquote>
                    {u.checked ? <span style={{ color: "var(--faint)", fontSize: ".8rem" }}>Quote checked against the source on {day(u.checked)}.</span> : null}
                  </li>
                ))}
              </ul>
            ) : (
              <p style={{ margin: "6px 0", color: "var(--faint)" }}>No outside use found yet.</p>
            )}
          </section>
        );
      })}
      <h2>How uses are found</h2>
      <p>
        A script looks for papers, code, pull requests and database entries that link to one of our results
        (<a href={`${REPO_URL}/blob/main/tools/find_uses.py`} target="_blank" rel="noreferrer">tools/find_uses.py</a>).
        What it finds is only a lead: each source is read and its quote checked against it before it appears here, and a link to our home page is not a use.
        If you use one of our results, or see a use we missed, <a href={`${REPO_URL}/issues/new?title=${encodeURIComponent("Use of a result: ")}`} target="_blank" rel="noreferrer">tell us on GitHub</a>.
      </p>
      <p><Link href="/impact/problems">The problems we would most like solved →</Link></p>
    </main>
  );
}
