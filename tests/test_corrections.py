#!/usr/bin/env python3
"""Correction lint checks use only example data in temporary directories."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


def statement(pid, header=""):
    ns = "OMA.S_" + re.sub(r"[^A-Za-z0-9]", "_", pid)
    return f"{header}import Mathlib\nnamespace {ns}\ntheorem main : ∀ n : Nat, n + 0 = n := by sorry\nend {ns}\n"


class Corrections(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="corrections-lint-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        for d in ("tools", "data", "statements", "proofs", "reductions"):
            (self.root / d).mkdir()
        shutil.copy(ROOT / "tools/lint.py", self.root / "tools/lint.py")
        self.write("data/catalog.json", {"problems": [{"id": "known", "kind": "known", "module": "FormalConjectures.Known", "decl": "Known.main"}]})
        self.write("data/extra.json", {"problems": [{"id": "sample"}, {"id": "other"}]})
        self.write("data/twins.json", {"pairs": []})
        self.write("statements/sample.lean", statement("sample"))

    def write(self, name, value):
        (self.root / name).write_text(value if isinstance(value, str) else json.dumps(value))

    def lint(self, pid="sample-c2", header="-- corrects: sample\n", *, source=None, folder="statements"):
        name = f"{folder}/{pid}.lean"
        self.write(name, source if source is not None else statement(pid, header))
        env = {k: v for k, v in os.environ.items() if not k.startswith("OMA_LINT_")}
        r = subprocess.run([sys.executable, "-I", "tools/lint.py", name, "data/catalog.json"], cwd=self.root, env=env, capture_output=True, text=True)
        self.assertNotIn("Traceback", r.stderr)
        out = json.loads(r.stdout)
        self.assertEqual(r.returncode, 0 if out["ok"] else 1)
        return out, r.stdout

    def refused(self, expected, **kwargs):
        out, _ = self.lint(**kwargs)
        self.assertFalse(out["ok"], out)
        self.assertIn(expected, "\n".join(out["errors"]))

    def test_first_correction(self):
        self.assertTrue(self.lint()[0]["ok"])

    def test_next_and_numeric_order(self):
        for k in range(2, 10):
            parent = "sample" if k == 2 else f"sample-c{k-1}"
            self.write(f"statements/sample-c{k}.lean", statement(f"sample-c{k}", f"-- corrects: {parent}\n"))
        self.assertTrue(self.lint("sample-c10", "-- corrects: sample-c9\n")[0]["ok"])

    def test_a_waiting_problem_whose_id_ends_in_c7_is_no_correction(self):
        self.write("data/extra.json", {"problems": [{"id": "sample"}, {"id": "other"}, {"id": "shannon-c7"}]})
        out, _ = self.lint("shannon-c7", "")
        self.assertTrue(out["ok"], out)
        self.write("statements/shannon-c7.lean", statement("shannon-c7"))
        self.assertTrue(self.lint("shannon-c7-c2", "-- corrects: shannon-c7\n")[0]["ok"])

    def test_missing_header(self):
        self.refused("first line must be exactly", header="")

    def test_wrong_header(self):
        self.refused("first line must be exactly", header="-- corrects: sample-c2\n")

    def test_exact_first_line(self):
        for header in ("\n-- corrects: sample\n", " -- corrects: sample\n", "-- corrects: sample \n"):
            with self.subTest(header=header):
                self.refused("first line must be exactly", header=header)

    def test_missing_parent(self):
        (self.root / "statements/sample.lean").unlink()
        self.refused("parent statements/sample.lean must exist on main")

    def test_different_base(self):
        self.write("statements/other.lean", statement("other"))
        self.refused("first line must be exactly -- corrects: sample", header="-- corrects: other\n")

    def test_skipped_number(self):
        self.refused("correction number must be 2", pid="sample-c3", header="-- corrects: sample-c2\n")

    def test_not_newest_parent(self):
        self.write("statements/sample-c3.lean", statement("sample-c3", "-- corrects: sample-c2\n"))
        self.refused("correction number must be 4")

    def test_nested_suffix(self):
        self.refused("is not a problem waiting for a statement", pid="sample-c2-c3", header="-- corrects: sample-c2-c2\n")
        self.write("statements/sample-c2.lean", statement("sample-c2", "-- corrects: sample\n"))
        self.write("statements/sample-c3.lean", statement("sample-c3", "-- corrects: sample-c2\n"))
        self.refused("is not a problem waiting for a statement", pid="sample-c3-c2", header="-- corrects: sample-c3\n")

    def test_orphan_statement_base(self):
        self.write("statements/orphan.lean", statement("orphan"))
        self.refused("is not a problem waiting for a statement", pid="orphan-c2", header="-- corrects: orphan\n")

    def test_line_breaks_as_the_build_reads_them(self):
        self.refused("first line must be exactly", source="-- corrects: sample\r-- note\n" + statement("sample-c2"))

    def test_twin_base(self):
        self.write("data/twins.json", {"pairs": [["sample", "known"]]})
        self.refused("has a twin in data/twins.json", header="-- corrects: sample\n")

    def test_other_headers(self):
        for key in ("difficulty", "title", "source", "kind", "prize", "Credit", "custom-key", "corrects"):
            with self.subTest(key=key):
                self.refused("no other header keys", header=f"-- corrects: sample\n-- {key}: example\n")

    def test_header_below_code(self):
        self.refused("no other header keys", source=statement("sample-c2", "-- corrects: sample\n") + "-- difficulty: 100\n")

    def test_non_correction_header(self):
        self.refused("only allowed on a correction ID", pid="sample", header="-- corrects: other\n")

    def test_ordinary_extra_statement_is_unchanged(self):
        out, raw = self.lint("other", "-- title: ordinary comment\n")
        self.assertTrue(out["ok"], out)
        baseline = json.loads((ROOT / "tests/corrections-baseline.json").read_text())
        self.assertEqual(raw, baseline["lint"])

    def test_unknown_ordinary_statement_is_unchanged(self):
        self.refused("not a problem waiting for a statement", pid="unknown", header="")

    def test_correction_proofs_and_older_proofs_remain_valid(self):
        for pid, parent in (("sample-c2", "sample"), ("sample-c3", "sample-c2")):
            self.write(f"statements/{pid}.lean", statement(pid, f"-- corrects: {parent}\n"))
        for pid in ("sample", "sample-c2", "sample-c3"):
            ns = "S_" + pid.replace("-", "_")
            proof = f"import OMAStatements.{ns}\ntheorem OMA.solution : type_of% @OMA.{ns}.main := by\n  simp\n"
            out, _ = self.lint(pid, source=proof, folder="proofs")
            self.assertTrue(out["ok"], out)
            self.assertEqual(out["type"], "proof")
            self.assertEqual(out["prerequisite"], f"statements/{pid}.lean")

    def test_proof_waits_for_merged_correction(self):
        self.refused("has no Lean statement yet", source="import Mathlib\n", folder="proofs")

    def test_catalogue_parent_kind_is_inherited_by_lint(self):
        self.write("statements/known.lean", statement("known"))
        self.write("statements/known-c2.lean", statement("known-c2", "-- corrects: known\n"))
        out, _ = self.lint("known-c2", folder="proofs", source="import OMAStatements.S_known_c2\ntheorem OMA.solution : type_of% @OMA.S_known_c2.main := by\n  simp\n")
        self.assertTrue(out["ok"], out)
        self.assertEqual(out["kind"], "known")

    def staged(self, pid, header):
        """Lint pid in a checkout that holds only what tools/proof_checkout.py restores from main (HEAD^1)."""
        def git(*args):
            subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", *args],
                           cwd=self.root, check=True, capture_output=True)
        shutil.copy(ROOT / "tools/proof_checkout.py", self.root / "tools/proof_checkout.py")
        git("init", "-q")
        git("add", "-A")
        git("commit", "-qm", "main")
        name = f"statements/{pid}.lean"
        self.write(name, statement(pid, header))
        git("add", name)
        git("commit", "-qm", "submission")
        shutil.rmtree(self.root / "content", ignore_errors=True)
        for f in (self.root / "statements").glob("*.lean"):
            if f.stem != pid:
                f.unlink()
        subprocess.run([sys.executable, "-I", "tools/proof_checkout.py", name], cwd=self.root, check=True,
                       capture_output=True)
        restored = sorted(f.name for f in (self.root / "statements").glob("*.lean") if f.stem != pid)
        out, _ = self.lint(pid, header)
        return restored, out

    def test_proposal_literal_predecessor_is_not_an_edition(self):
        (self.root / "content/proposals").mkdir(parents=True)
        self.write("content/proposals/sample-c2.json", {})
        self.write("statements/sample-c2.lean", statement("sample-c2"))
        _, out = self.staged("sample-c3", "-- corrects: sample-c2\n")
        self.assertIn("correction number must be 2", "\n".join(out["errors"]))

    def test_literal_proposal_wins_over_correction(self):
        (self.root / "content/proposals").mkdir(parents=True)
        self.write("content/proposals/sample-c2.json", {})
        _, out = self.staged("sample-c2", "")
        self.assertTrue(out["ok"], out)

    def test_physics_correction_requires_lean_contract(self):
        self.write("data/extra.json", {"problems": []})
        (self.root / "content/physics/problems").mkdir(parents=True)
        self.write("content/physics/problems/sample.json", {"verify": "answer"})
        _, out = self.staged("sample-c2", "-- corrects: sample\n")
        self.assertFalse(out["ok"], out)

    def test_physics_third_edition(self):
        self.write("data/extra.json", {"problems": []})
        (self.root / "content/physics/problems").mkdir(parents=True)
        self.write("content/physics/problems/sample.json", {"verify": "lean"})
        self.write("statements/sample-c2.lean", statement("sample-c2", "-- corrects: sample\n"))
        _, out = self.staged("sample-c3", "-- corrects: sample-c2\n")
        self.assertTrue(out["ok"], out)

    def test_checkout_restores_the_parent_of_a_c2(self):
        self.write("statements/other.lean", statement("other"))
        restored, out = self.staged("sample-c2", "-- corrects: sample\n")
        self.assertEqual(restored, ["sample.lean"])
        self.assertTrue(out["ok"], out)

    def test_checkout_restores_the_base_and_earlier_editions_of_a_c3(self):
        self.write("statements/sample-c2.lean", statement("sample-c2", "-- corrects: sample\n"))
        restored, out = self.staged("sample-c3", "-- corrects: sample-c2\n")
        self.assertEqual(restored, ["sample-c2.lean", "sample.lean"])
        self.assertTrue(out["ok"], out)

    def test_checkout_skips_the_missing_editions_of_an_id_ending_in_c7(self):
        self.write("data/extra.json", {"problems": [{"id": "sample"}, {"id": "shannon-c7"}]})
        restored, out = self.staged("shannon-c7", "")
        self.assertEqual(restored, [])
        self.assertTrue(out["ok"], out)

    def test_checkout_reads_editions_as_the_linter_does(self):
        pattern = r'r"(.+)-c([2-9]|[1-9][0-9])"'
        for tool in ("tools/lint.py", "tools/proof_checkout.py"):
            self.assertIn(pattern, (ROOT / tool).read_text(encoding="utf-8"), tool)
        for pid in ("sample-c0", "sample-c1", "sample-c02", "sample-c100"):
            listed = subprocess.run([sys.executable, "-I", str(ROOT / "tools/proof_checkout.py"), "--prerequisites",
                                     f"statements/{pid}.lean"], check=True, capture_output=True, text=True).stdout
            self.assertNotIn("statements/", listed, pid)


if __name__ == "__main__":
    unittest.main()
