import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at r = 1200.
-/

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open ZetaZeros Set
open scoped BigOperators

def H1 : Prop :=
  ∀ r : ℕ, 600 < r → r ≤ 1200 → ∃ threshold : ℕ, 1 ≤ threshold ∧
    ∀ T : ℝ, (threshold : ℝ) ≤ T →
      r * {z ∈ nontrivialZeros riemannZeta T (2 * T) | z.re ≠ 1 / 2}.ncard ≤
        N riemannZeta T (2 * T)

def H2 : Prop :=
  ∀ r : ℕ, 1200 < r → ∃ threshold : ℕ, 1 ≤ threshold ∧
    ∀ T : ℝ, (threshold : ℝ) ≤ T →
      r * {z ∈ nontrivialZeros riemannZeta T (2 * T) | z.re ≠ 1 / 2}.ncard ≤
        N riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 1200
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
