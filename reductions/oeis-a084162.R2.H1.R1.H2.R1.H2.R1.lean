import OMAReductions.R_oeis_a084162_R2_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a084162_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a084162

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → p % 4 = 1 →
    ∃ r : ℕ, r.Prime ∧ (r = 2 ∨ r % 4 = 1) ∧ r < p ∧
      (p : ℝ) - r < 2 * Real.log p ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → p % 4 = 1 →
    ∃ r : ℕ, r.Prime ∧ (r = 2 ∨ r % 4 = 1) ∧ r < p ∧
      (p : ℝ) - r < 2 * Real.log p ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a084162_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a084162_R2_H1_R1_H2_R1_H2_R1
