-- corrects: mo-245620
import Mathlib

/-!
# Empirical-maximum Hoeffding lower confidence bound

Source: https://mathoverflow.net/questions/245620/is-this-extension-of-hoeffdings-inequality-known
(question by PThomasCS and comments).
Parent formalization: `statements/mo-245620.lean`.
Credit: @yhay81

For i.i.d. real random variables `X_1, ..., X_{n+1}` taking values almost surely in `[a, b]`
and any `δ ∈ (0, 1/2]`, the question asks whether
`P(E[X_1] > X̄ - (max_i X_i - a) * sqrt(log(1/δ) / (2(n+1)))) ≥ 1 - δ`.

The parent statement formalized the literal strict inequality `>` including constant random
variables `X_i = a` a.s., where the event is empty and the probability is `0 < 1 - δ`.
This corrected edition states both:
1. The non-strict bound `≥` for all i.i.d. `X_i` in `[a, b]` a.s. (including `X_i = a` a.s.).
2. The literal strict bound `>` under the exact non-degeneracy hypothesis
   `¬ (∀ᵐ ω ∂μ, X 0 ω = a)` (in particular, for every non-constant `X_0`).

Both follow from the one-sided Dvoretzky--Kiefer--Wolfowitz--Massart inequality
`P(sup_x (F(x) - F_n(x)) ≥ ε) ≤ exp(-2 n ε^2)` applied via the layer-cake representation of the
mean and the empirical mean over `[a, max_i X_i]`.

Not covered: the upper confidence bound replacing `a` by `min_i X_i`, and the literature
reference question asked in the post.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_245620_c2

/-- The largest of a nonempty collection of real observations, preserved verbatim from
`mo-245620`. -/
noncomputable def sampleMax {Ω : Type} {n : ℕ}
    (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)

theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (X : Fin (n + 1) → Ω → ℝ) (a b δ : ℝ),
      (∀ i, Measurable (X i)) →
      iIndepFun X μ →
      (∀ i, IdentDistrib (X i) (X 0) μ μ) →
      (∀ i, ∀ᵐ ω ∂μ, a ≤ X i ω ∧ X i ω ≤ b) →
      0 < δ → δ ≤ 1 / 2 →
      1 - δ ≤
        (μ {ω | (∫ t, X 0 t ∂μ) ≥
          (∑ i, X i ω) / (n + 1 : ℝ) -
            (sampleMax X ω - a) *
              Real.sqrt (Real.log (1 / δ) / (2 * (n + 1 : ℝ)))}).toReal) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (X : Fin (n + 1) → Ω → ℝ) (a b δ : ℝ),
      (∀ i, Measurable (X i)) →
      iIndepFun X μ →
      (∀ i, IdentDistrib (X i) (X 0) μ μ) →
      (∀ i, ∀ᵐ ω ∂μ, a ≤ X i ω ∧ X i ω ≤ b) →
      ¬ (∀ᵐ ω ∂μ, X 0 ω = a) →
      0 < δ → δ ≤ 1 / 2 →
      1 - δ ≤
        (μ {ω | (∫ t, X 0 t ∂μ) >
          (∑ i, X i ω) / (n + 1 : ℝ) -
            (sampleMax X ω - a) *
              Real.sqrt (Real.log (1 / δ) / (2 * (n + 1 : ℝ)))}).toReal) := by
  sorry

end OMA.S_mo_245620_c2
