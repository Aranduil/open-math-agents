import OMAStatements.S_g_two_sided_simes

/-!
# Two-sided Gaussian Simes inequality

This split asks whether every entry of the correlation matrix is −1, 0 or 1.
It proves nothing by itself. The separate Lean proof of H1 covers a known case.
Zhang (2026, arXiv 2611.02513, equation (2.2) and Lemma A.3) proves equality
in this case. Simes (1986) proved equality for independent uniform p-values.
-/

namespace OMA.R_g_two_sided_simes_R1

open ProbabilityTheory OMA.S_g_two_sided_simes

/-- The two-sided Gaussian Simes bound when every correlation is −1, 0 or 1. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ R : Matrix (Fin m) (Fin m) ℝ,
    R.PosSemidef → (∀ i, R i i = 1) →
    (∀ i j, R i j = -1 ∨ R i j = 0 ∨ R i j = 1) →
    ∀ α : ℝ, 0 < α → α < 1 →
      multivariateGaussian 0 R
        {x | rejects α (fun i : Fin m => twoSidedP (x i))} ≤ ENNReal.ofReal α

/-- The two-sided Gaussian Simes bound when some nonzero correlation lies strictly between −1 and 1. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ R : Matrix (Fin m) (Fin m) ℝ,
    R.PosSemidef → (∀ i, R i i = 1) →
    (¬ ∀ i j, R i j = -1 ∨ R i j = 0 ∨ R i j = 1) →
    ∀ α : ℝ, 0 < α → α < 1 →
      multivariateGaussian 0 R
        {x | rejects α (fun i : Fin m => twoSidedP (x i))} ≤ ENNReal.ofReal α

theorem main : H1 → H2 → type_of% @OMA.S_g_two_sided_simes.main := by
  intro h₁ h₂ m hm R hR hd
  by_cases hc : ∀ i j, R i j = -1 ∨ R i j = 0 ∨ R i j = 1
  · exact h₁ m hm R hR hd hc
  · exact h₂ m hm R hR hd hc

end OMA.R_g_two_sided_simes_R1
