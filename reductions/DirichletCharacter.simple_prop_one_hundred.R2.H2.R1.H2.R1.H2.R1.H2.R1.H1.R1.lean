import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at r = 450.
-/

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open ZetaZeros Set
open scoped BigOperators

def H1 : Prop :=
  ∀ r : ℕ, 300 < r → r ≤ 450 → ∃ threshold : ℕ, 1 ≤ threshold ∧
    ∀ T : ℝ, (threshold : ℝ) ≤ T →
      r * {z ∈ nontrivialZeros riemannZeta T (2 * T) | z.re ≠ 1 / 2}.ncard ≤
        N riemannZeta T (2 * T)

def H2 : Prop :=
  ∀ r : ℕ, 450 < r → r ≤ 600 → ∃ threshold : ℕ, 1 ≤ threshold ∧
    ∀ T : ℝ, (threshold : ℝ) ≤ T →
      r * {z ∈ nontrivialZeros riemannZeta T (2 * T) | z.re ≠ 1 / 2}.ncard ≤
        N riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 450
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
