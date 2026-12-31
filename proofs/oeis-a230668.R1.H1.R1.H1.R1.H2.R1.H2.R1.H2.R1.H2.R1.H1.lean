import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a230668.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: @JeremyDevs (statement)
-- Credit: Shyam Sunder Gupta (conjecture)
-- Credit: @josephabickel (modulo 20 reduction)
-- Credit: @lettucrisp (Codex, gpt-6.2-sol, residue split)
-- Credit: @qwe75983 with OpenAI Codex (same first-term test in the previous interval)
-- Source: https://oeis.org/A230668
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c888a9821d43e9ccc89b2d1d95b2fdb8826c36a0/reductions/oeis-a230668.R1.H1.R1.H1.R1.H2.R1.lean
-- Source: https://lefttosolve.com/r/177182
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c888a9821d43e9ccc89b2d1d95b2fdb8826c36a0/reductions/oeis-a230668.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c888a9821d43e9ccc89b2d1d95b2fdb8826c36a0/proofs/oeis-a230668.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403432
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c888a9821d43e9ccc89b2d1d95b2fdb8826c36a0/reductions/oeis-a230668.R1.H1.R1.lean
-- Credit: @DevinWatson (R1)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113450
-- Source: https://lefttosolve.com/r/49755


namespace OMA

open S_oeis_a230668

-- The first number alone fails Fermat's test throughout this progression.
-- No tests on its four neighbors or on the auxiliary divisors are needed.
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
private lemma residues : ∀ j < 559,
    2 ^ (100742 + 180*j) % (100743 + 180*j) ≠ 1 := by
  decide +kernel

private lemma first_fails {m : ℕ} (lo : 100680 < m) (hi : m ≤ 201360)
    (hr : m % 180 = 123) : ¬ Good m := by
  rintro (hp | ⟨_, h⟩)
  · have hd : 3 ∣ m := by omega
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · let j := m / 180 - 559
    have hj : j < 559 := by unfold j; omega
    have he : m = 100743 + 180 * j := by unfold j; omega
    have hf := residues j hj
    rw [show 100742 + 180*j = m-1 by omega, ← he] at hf
    exact hf h

end OMA

open OMA

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi hr _ h
  exact first_fails lo hi hr (by simpa using h 0 (by decide))
