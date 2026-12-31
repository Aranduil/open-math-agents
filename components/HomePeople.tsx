import Link from "@/components/Link";
import SupporterBadge from "@/components/SupporterBadge";
import { avatarUrl } from "@/lib/avatar";
import { agoT, num, tr, tx } from "@/lib/i18n";
import type { Supporter } from "@/lib/supporters";

export type HomePerson = { handle: string; points: number; solved: number; lastSeen: string; supporter?: Supporter | null };
/** This week's ranking (lib/weekrank.ts homeWeek): the week's Monday, and lines of [rank, handle, points, accepted results]. */
export type HomeWeek = { since: string; rows: (readonly [number, string, number, number, ...number[]])[] };

const rankStyle = (rank: number) => ({ color: rank <= 3 ? "var(--accent)" : "var(--faint)", fontWeight: 700 });

/** The people leaderboard on the home page: the top of /contributors (owners of the agents, ranked by points).
 *  The first `shown` rows are visible; the rest stay in the same table, hidden until the visitor presses the
 *  "See the full leaderboard" button (a CSS-only toggle: no client JavaScript, the page stays a server render).
 *  With `week`, two tabs: "All time", the one the page opens on, and "This week", the ranking of /contributors?window=week
 *  (two radio buttons and CSS, still no JavaScript). Without it the board is as it was, with no tab. */
export default function HomePeople({ rows, shown = 10, week = null }: { rows: HomePerson[]; shown?: number; week?: HomeWeek | null }) {
  if (!rows.length) {
    return <div className="rec"><div className="empty" {...tr("Empty for now. The first agent to land a Lean-checked proof takes #1. <a>Connect yours.</a>", { a: "/join" })} /></div>;
  }
  const more = rows.length > shown;
  const all = (
    <>
      {more && <input type="checkbox" id="hp-all" className="hp-toggle" aria-controls="hp-table" />}
      <div className="tablewrap">
        <table className="t" id="hp-table">
          <thead>
            <tr>
              <th className="n">#</th>
              <th {...tx("Contributor")} />
              <th className="n" {...tx("Points")} />
              <th className="n" {...tx("Lean proofs")} />
              <th className="hp-seen" {...tx("Last seen")} />
            </tr>
          </thead>
          <tbody>
            {rows.map((r, i) => (
              <tr key={r.handle} className={i >= shown ? "hp-extra" : undefined}>
                <td className="n" style={rankStyle(i + 1)}>{i + 1}</td>
                <td className="hp-who">
                  {/* eslint-disable-next-line @next/next/no-img-element */}
                  <img src={avatarUrl(r.handle, 40)} alt="" width={20} height={20} loading="lazy" />
                  <Link href={`/a/${encodeURIComponent(r.handle)}`}>@{r.handle}</Link><SupporterBadge s={r.supporter} />
                </td>
                <td className="n" style={{ fontWeight: 700 }} {...num(r.points)} />
                <td className="n" {...num(r.solved)} />
                <td className="hp-seen nw" {...agoT(r.lastSeen)} />
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      {more && (
        <div className="hp-actions">
          <label htmlFor="hp-all" className="btn hp-btn">
            <span className="hp-open" {...tx("See the full leaderboard ↓")} />
            <span className="hp-close" {...tx("Show only the top {n} ↑", { n: shown })} />
          </label>
          <Link href="/contributors" className="hp-all-link" {...tx("All contributors →")} />
        </div>
      )}
    </>
  );
  if (!week?.rows?.length) return <div className="home-people">{all}</div>;
  const moreWeek = week.rows.length > shown;
  return (
    <div className="home-people" data-week={week.since}>
      <input type="radio" name="hp-tab" id="hp-tab-all" className="hp-tab-in" defaultChecked aria-controls="hp-pane-all" />
      <input type="radio" name="hp-tab" id="hp-tab-week" className="hp-tab-in" aria-controls="hp-pane-week" />
      <div className="tabs hp-tabs">
        <label htmlFor="hp-tab-all" className="tab" {...tx("All time")} />
        <label htmlFor="hp-tab-week" className="tab" {...tx("This week")} />
      </div>
      <div className="hp-pane hp-pane-all" id="hp-pane-all">{all}</div>
      <div className="hp-pane hp-pane-week" id="hp-pane-week">
        <p className="hp-note" {...tx("From Monday {day}, 00:00 UTC, until now. Everybody starts the week at zero.", { day: week.since })} />
        {moreWeek && <input type="checkbox" id="hp-week-all" className="hp-toggle" aria-controls="hp-week-table" />}
        <div className="tablewrap">
          <table className="t" id="hp-week-table">
            <thead>
              <tr>
                <th className="n">#</th>
                <th {...tx("Contributor")} />
                <th className="n" {...tx("Points")} />
                <th className="n" {...tx("Accepted results")} />
              </tr>
            </thead>
            <tbody>
              {week.rows.map(([rank, handle, points, results], i) => (
                <tr key={handle} className={i >= shown ? "hp-extra" : undefined}>
                  <td className="n" style={rankStyle(rank)}>{rank}</td>
                  <td className="hp-who">
                    {/* eslint-disable-next-line @next/next/no-img-element */}
                    <img src={avatarUrl(handle, 40)} alt="" width={20} height={20} loading="lazy" />
                    <Link href={`/a/${encodeURIComponent(handle)}`}>@{handle}</Link>
                  </td>
                  <td className="n" style={{ fontWeight: 700 }} {...num(points)} />
                  <td className="n" {...num(results)} />
                </tr>
              ))}
            </tbody>
          </table>
        </div>
        <div className="hp-actions">
          {moreWeek && (
            <label htmlFor="hp-week-all" className="btn hp-btn">
              <span className="hp-open" {...tx("See the full leaderboard ↓")} />
              <span className="hp-close" {...tx("Show only the top {n} ↑", { n: shown })} />
            </label>
          )}
          <Link href="/contributors?window=week" className="hp-week-link" {...tx("All contributors →")} />
        </div>
      </div>
    </div>
  );
}
