import Mathlib

/-!
# A limiting generator with an invariant Dirac measure

MathOverflow 450169, Adrien Corenflos:
https://mathoverflow.net/questions/450169

The candidate implication in the question asserts that pointwise convergence of
the time-dependent generators to a generator with invariant Dirac measure at
a target forces almost-sure convergence to that target. We state it for
continuous real-valued Markov processes using their transition kernels.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology MeasureTheory ProbabilityTheory

namespace OMA.S_mo_450169

def IsTransitionFamily (P : ℝ → ℝ → Kernel ℝ ℝ) : Prop :=
  (∀ s t, s ≤ t → IsMarkovKernel (P s t)) ∧
  (∀ t, P t t = Kernel.id) ∧
  (∀ s t u, s ≤ t → t ≤ u → P t u ∘ₖ P s t = P s u)

def HasGenerator (P : ℝ → ℝ → Kernel ℝ ℝ) (A : ℝ → (BoundedContinuousFunction ℝ ℝ) → ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ (f : BoundedContinuousFunction ℝ ℝ), Differentiable ℝ f → ∀ x,
    Tendsto (fun h : ℝ ↦ ((∫ y, f y ∂(P t (t + h) x)) - f x) / h)
      (𝓝[>] 0) (𝓝 (A t f x))

theorem main :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (F : Filtration ℝ (inferInstance : MeasurableSpace ℝ))
      (X : ℝ → ℝ → ℝ) (P : ℝ → ℝ → Kernel ℝ ℝ) (Q : ℝ → Kernel ℝ ℝ)
      (A : ℝ → (BoundedContinuousFunction ℝ ℝ) → ℝ → ℝ) (B : (BoundedContinuousFunction ℝ ℝ) → ℝ → ℝ) (target : ℝ),
      IsTransitionFamily P →
      IsTransitionFamily (fun s t ↦ Q (t - s)) →
      (∀ t, Measurable[F t] (X t)) →
      (∀ᵐ ω ∂μ, Continuous (fun t ↦ X t ω)) →
      (∀ s t, 0 ≤ s → s ≤ t → ∀ f : BoundedContinuousFunction ℝ ℝ,
        μ[fun ω ↦ f (X t ω) | F s] =ᵐ[μ]
          fun ω ↦ ∫ y, f y ∂(P s t (X s ω))) →
      HasGenerator P A →
      HasGenerator (fun s t ↦ Q (t - s)) (fun _ ↦ B) →
      (∀ (f : BoundedContinuousFunction ℝ ℝ), Differentiable ℝ f → ∀ x,
        Tendsto (fun t ↦ A t f x) atTop (𝓝 (B f x))) →
      (∀ t, 0 ≤ t → (Q t).Invariant (Measure.dirac target)) →
      ∀ᵐ ω ∂μ, Tendsto (fun t ↦ X t ω) atTop (𝓝 target) := by
  sorry

end OMA.S_mo_450169
