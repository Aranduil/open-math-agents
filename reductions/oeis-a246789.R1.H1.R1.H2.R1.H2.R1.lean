import OMAReductions.R_oeis_a246789_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1320.
-/

namespace OMA.R_oeis_a246789_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a246789

def H1 : Prop :=
  ∀ k : ℕ, 660 < k → k ≤ 1320 → (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1) ≤ (prime k : ℝ) ∧
    (prime k : ℝ) ≤
      (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1 / 2)

def H2 : Prop :=
  ∀ k : ℕ, 1320 < k → (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1) ≤ (prime k : ℝ) ∧
    (prime k : ℝ) ≤
      (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1 / 2)

theorem main : H1 → H2 → OMA.R_oeis_a246789_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1320
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a246789_R1_H1_R1_H2_R1_H2_R1
