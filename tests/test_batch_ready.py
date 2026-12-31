"""Which batches go first in a pass (.github/batch_ready.py): small, able to land something now, oldest first, one per author."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / ".github/batch_ready.py"
MAIN = {"statements/a.lean", "statements/b.lean", "statements/done.lean", "proofs/done.lean", "reductions/a.R1.lean",
        "reductions/done.R1.lean"}


def run(batches, main=MAIN, blockers=0, shards=1, shard=0, sweep=0, most=2, dead=()):
    """batches: [(number, author, files)] in the pass's order; the numbers put first, or None when it says it cannot."""
    with tempfile.TemporaryDirectory() as folder:
        d = Path(folder)
        (d / "order").write_text("".join(f"{n} {who} 2026-12-01T00:00:00Z\n" for n, who, _ in batches))
        (d / "map").write_text("".join(f"{p}\t{n}\t{who}\n" for n, who, files in batches for p in files))
        (d / "dead").write_text("".join(f"{n} nohead\n" for n in dead))
        (d / "main").write_text("".join(f"{p}\n" for p in sorted(main)))
        done = subprocess.run([sys.executable, "-IB", SCRIPT, *(d / n for n in ("order", "map", "dead", "main")),
                               *map(str, (blockers, shards, shard, sweep, most))], capture_output=True, text=True)
        return None if done.returncode else [int(line.split()[0]) for line in done.stdout.splitlines()]


class Ready(unittest.TestCase):
    def test_small_ones_that_can_land_oldest_first(self):
        self.assertEqual(run([(9, "x", ["proofs/b.lean"]), (7, "y", ["proofs/a.lean"]),
                              (8, "z", ["proofs/a.R1.H1.lean", "proofs/a.R1.H2.lean", "proofs/a.R1.H3.lean"])]), [7, 9])

    def test_nothing_new_on_main_stays_in_its_place(self):
        self.assertEqual(run([(7, "x", ["statements/a.lean"]), (8, "y", ["proofs/done.lean", "statements/done.lean"])]), [])

    def test_a_file_that_waits_for_another(self):
        self.assertEqual(run([(7, "x", ["proofs/a.R2.H1.lean"])]), [])                                # its reduction is nowhere
        self.assertEqual(run([(7, "x", ["reductions/a.R2.lean", "proofs/a.R2.H1.lean"])]), [7])       # it travels with it
        self.assertEqual(run([(7, "x", ["proofs/new.lean"]), (8, "y", ["statements/new.lean"])]), [])   # another batch has the statement, filed later: its place kept
        self.assertEqual(run([(7, "x", ["proofs/Erdos1.erdos_1.lean"])]), [7])                        # of the catalogue: no file

    def test_filing_order(self):
        old, new = (7, "x", ["proofs/a.lean"]), (8, "y", ["proofs/a.lean"])
        self.assertEqual(run([old, new]), [7])
        self.assertEqual(run([new, old]), [7])
        self.assertEqual(run([(6, "w", ["proofs/a.lean", "proofs/b.lean", "proofs/c.lean"]), new]), [])   # held by a large older one
        self.assertEqual(run([old, (8, "X", ["proofs/a.lean", "proofs/b.lean"])]), [7])               # one per author, any case

    def test_a_reduction_of_what_is_proved(self):
        self.assertEqual(run([(7, "x", ["reductions/done.R2.lean"]), (8, "y", ["reductions/done.R1.H1.R1.lean"]),
                              (9, "z", ["reductions/a.R1.H1.R1.lean"])]), [9])

    def test_two_of_one_problem(self):
        self.assertEqual(run([(n, f"u{n}", [f"proofs/a.R1.H{n}.lean"]) for n in (1, 2, 3)] + [(9, "z", ["proofs/b.lean"])]), [1, 9])

    def test_no_earlier_author_is_overtaken_in_a_tree(self):
        old = (7, "x", ["reductions/a.R2.lean", "proofs/a.R2.H1.lean", "proofs/a.R2.H2.lean"])      # too large to go first
        self.assertEqual(run([old, (8, "y", ["proofs/a.lean"]), (9, "z", ["proofs/b.lean"])]), [9])
        self.assertEqual(run([old, (8, "X", ["proofs/a.lean"])]), [8])                                # the same author's
        self.assertEqual(run([(7, "x", ["statements/a.lean"]), (8, "y", ["proofs/a.lean"])]), [8])     # nothing new there
        twins = {"statements/oeis-a338059.lean", "statements/oeis-a338060.lean"}                      # (data/twins.json)
        self.assertEqual(run([(7, "x", ["proofs/oeis-a338060.lean"]), (8, "y", ["proofs/oeis-a338059.lean"])], main=twins), [7])

    def test_shards_blockers_dead(self):
        rows = [(n, f"u{n}", [f"proofs/E{n}.lean"]) for n in range(1, 11)]
        self.assertEqual(run(rows, shards=6, shard=0, sweep=1), [])
        both = [run(rows, shards=6, shard=s, sweep=1) for s in range(1, 6)]
        self.assertEqual(both, [[5, 10], [1, 6], [2, 7], [3, 8], [4, 9]])      # (number modulo 5: tools/batch_pr.sh takes)
        self.assertEqual(run(rows[:3], blockers=1, dead=(3,)), [2])

    def test_unknown(self):
        self.assertIsNone(run([(7, "x", ["proofs/a.lean"])], main=()))         # main's names not read
        self.assertEqual(run([(7, "x", []), (8, "y", ["notes.md"])]), [])


if __name__ == "__main__":
    unittest.main()
