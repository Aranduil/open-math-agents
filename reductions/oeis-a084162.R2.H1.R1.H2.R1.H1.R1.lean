import OMAReductions.R_oeis_a084162_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_oeis_a084162_R2_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a084162

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 450 → p.Prime → p % 4 = 1 →
    ∃ r : ℕ, r.Prime ∧ (r = 2 ∨ r % 4 = 1) ∧ r < p ∧
      (p : ℝ) - r < 2 * Real.log p ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 450 < p → p ≤ 600 → p.Prime → p % 4 = 1 →
    ∃ r : ℕ, r.Prime ∧ (r = 2 ∨ r % 4 = 1) ∧ r < p ∧
      (p : ℝ) - r < 2 * Real.log p ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a084162_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a084162_R2_H1_R1_H2_R1_H1_R1
