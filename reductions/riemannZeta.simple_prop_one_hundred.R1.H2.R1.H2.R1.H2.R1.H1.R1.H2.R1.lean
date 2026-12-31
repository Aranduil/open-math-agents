import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at j = 300.
-/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open ZetaZeros

def H1 : Prop :=
  ∀ j : ℕ, 150 < j → j ≤ 300 → j ≤ 300 → ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    2 ^ j * (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) ≤ Nd riemannZeta T (2 * T)

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → j ≤ 300 → ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    2 ^ j * (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) ≤ Nd riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 300
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
