import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2_H2_R1_H1_R1_H1_R1

open ZetaZeros

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (k + 1) * N riemannZeta T (2 * T) ≤ (k + 2) * Ns riemannZeta T (2 * T)

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (k + 1) * N riemannZeta T (2 * T) ≤ (k + 2) * Ns riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2_H2_R1_H1_R1_H1_R1
