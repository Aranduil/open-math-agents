import OMAStatements.S_pointwise_multiple_ergodic_averages_arithmetic_progressions
import Mathlib

/-!
Structural reduction of `pointwise-multiple-ergodic-averages-arithmetic-progressions`
(Frantzikinakis, arXiv:1103.3808, Problem 11).

We prove basic iterate-periodicity identities and separate globally periodic
measure-preserving transformations (`H1`, where every multiple ergodic average
converges everywhere to its finite cycle average) from non-globally-periodic
systems (`H2`).
-/

namespace OMA.R_pointwise_multiple_ergodic_averages_arithmetic_progressions_R1

open OMA.S_pointwise_multiple_ergodic_averages_arithmetic_progressions
open MeasureTheory Filter Topology

lemma iterate_add_period {X : Type} {T : X → X} {m : ℕ}
    (hper : ∀ x, T^[m] x = x) (x : X) (n : ℕ) :
    T^[n + m] x = T^[n] x := by
  rw [Function.iterate_add_apply, hper]

lemma iterate_mod_period {X : Type} {T : X → X} {m : ℕ} (hm : 0 < m)
    (hper : ∀ x, T^[m] x = x) (x : X) :
    ∀ n : ℕ, T^[n] x = T^[n % m] x := by
  intro n
  have hdiv : ∀ q : ℕ, T^[m * q + n % m] x = T^[n % m] x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show m * (q + 1) + n % m = (m * q + n % m) + m by ring,
        iterate_add_period hper, ih]
  have h := hdiv (n / m)
  rwa [Nat.div_add_mod] at h

/-- Globally periodic measure-preserving systems (`exists m > 0, T^[m] = id`). -/
def H1 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    (∃ m : ℕ, 0 < m ∧ ∀ x, (⇑T)^[m] x = x) →
  ∀ k : ℕ, 3 ≤ k →
  ∀ f : ℕ → X → ℂ,
    (∀ j ∈ Finset.Icc 1 k, Measurable (f j)) →
    (∀ j ∈ Finset.Icc 1 k, ∃ C : ℝ, ∀ x, ‖f j x‖ ≤ C) →
    ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, ∏ j ∈ Finset.Icc 1 k, f j ((⇑T)^[j * n] x)) / (N : ℂ))
      atTop (𝓝 L)

/-- Non-globally-periodic measure-preserving systems (`forall m > 0, exists x, T^[m] x != x`). -/
def H2 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    (∀ m : ℕ, 0 < m → ∃ x, (⇑T)^[m] x ≠ x) →
  ∀ k : ℕ, 3 ≤ k →
  ∀ f : ℕ → X → ℂ,
    (∀ j ∈ Finset.Icc 1 k, Measurable (f j)) →
    (∀ j ∈ Finset.Icc 1 k, ∃ C : ℝ, ∀ x, ‖f j x‖ ≤ C) →
    ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, ∏ j ∈ Finset.Icc 1 k, f j ((⇑T)^[j * n] x)) / (N : ℂ))
      atTop (𝓝 L)

theorem main : H1 → H2 →
    type_of% @OMA.S_pointwise_multiple_ergodic_averages_arithmetic_progressions.main := by
  intro h1 h2 X _ μ _ T hT k hk f hmeas hbdd
  by_cases hper : ∃ m : ℕ, 0 < m ∧ ∀ x, (⇑T)^[m] x = x
  · exact h1 X μ T hT hper k hk f hmeas hbdd
  · push_neg at hper
    exact h2 X μ T hT hper k hk f hmeas hbdd

end OMA.R_pointwise_multiple_ergodic_averages_arithmetic_progressions_R1
