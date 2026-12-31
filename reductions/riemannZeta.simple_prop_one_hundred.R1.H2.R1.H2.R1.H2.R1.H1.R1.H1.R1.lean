import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at j = 75.
-/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open ZetaZeros

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 75 → ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    2 ^ j * (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) ≤ Nd riemannZeta T (2 * T)

def H2 : Prop :=
  ∀ j : ℕ, 75 < j → j ≤ 150 → ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    2 ^ j * (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) ≤ Nd riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 j hhi
  by_cases h : j ≤ 75
  · exact h1 j h
  · exact h2 j (Nat.lt_of_not_ge h) hhi

end OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
