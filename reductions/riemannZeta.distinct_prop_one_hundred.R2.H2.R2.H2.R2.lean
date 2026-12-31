import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2

-- Reduction riemannZeta.distinct_prop_one_hundred.R2.H2.R2.H2.R2 of step riemannZeta.distinct_prop_one_hundred.R2.H2.R2.H2
-- Credit: @Gonhog-Creator

/-!
Case split at k = 0 of the simple-zero proportion core
((k+1) N <= (k+2) Ns eventually, for every k; equivalent in strength
to a positive-proportion-to-100-percent distinct-zeros statement).
H1 isolates k = 0, the weakest instance N <= 2 Ns - the case nearest
known results (~41.7 percent simple) - and H2 keeps all k >= 1.
-/

namespace OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2_H2_R2

open ZetaZeros

/-- The k = 0 case, N <= 2 Ns eventually. -/
def H1 : Prop := ∀ k : ℕ, k = 0 → ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (k + 1) * N riemannZeta T (2 * T) ≤ (k + 2) * Ns riemannZeta T (2 * T)

/-- All exponents k >= 1. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (k + 1) * N riemannZeta T (2 * T) ≤ (k + 2) * Ns riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2.H2 := by
  intro h1 h2 k
  by_cases hk : k = 0
  · exact h1 k hk
  · exact h2 k (by omega)

end OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2_H2_R2
