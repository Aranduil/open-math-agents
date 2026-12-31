-- corrects: mo-492230
import Mathlib

/-!
# Expected optimized phase agreement under pure complex Gaussian noise

Source: https://mathoverflow.net/questions/492230 (mgns)
Review: https://github.com/lefttosolve2/open-math-agents/issues/214498

The source asks how large the optimized score can be on average under noise.
This edition targets a finite-sample lower bound in terms of the weights, the
exact one-sample value, and a vanishing criterion for the mean fraction of
the perfect score on unit-weight complete graphs. It leaves the general
finite-sample exact value and tail probabilities open.

Each observation has independent real and imaginary parts of variance 1/2.
All phases are computed from the same sample covariance. Each unordered
off-diagonal pair appears once, with a fixed nonnegative weight.
-/

namespace OMA.S_mo_492230_c2

open MeasureTheory ProbabilityTheory Filter
open scoped ComplexConjugate Topology
noncomputable section

abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev Sample (n m : ℕ) := (Fin n × Fin m × Fin 2) → ℝ

def law (n m : ℕ) : Measure (Sample n m) :=
  Measure.pi fun _ => gaussianReal 0 (1 / 2)

def obs {n m : ℕ} (z : Sample n m) (i : Fin n) (k : Fin m) : ℂ :=
  ⟨z (i,k,0), z (i,k,1)⟩

def covariance {n m : ℕ} (z : Sample n m) (i j : Fin n) : ℂ :=
  ((m : ℝ)⁻¹ : ℂ) * ∑ k, obs z i k * conj (obs z j k)

def score {n m : ℕ} (w : Edge n → ℝ) (z : Sample n m) (θ : Fin n → ℝ) : ℝ :=
  ∑ e, w e * Real.cos ((covariance z e.1.1 e.1.2).arg - (θ e.1.1 - θ e.1.2))

def scores {n m : ℕ} (w : Edge n → ℝ) (z : Sample n m) : Set ℝ :=
  score w z '' {θ | ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi}

def optimum {n m : ℕ} (w : Edge n → ℝ) (z : Sample n m) : ℝ :=
  sSup (scores w z)

def expectedOpt {n : ℕ} (m : ℕ) (w : Edge n → ℝ) : ℝ :=
  ∫ z, optimum w z ∂law n m

def maxDegree {n : ℕ} [NeZero n] (w : Edge n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun h : Fin n =>
    ∑ e, if e.1.1 = h ∨ e.1.2 = h then w e else 0

/-- b₁ = π/4 and bₘ₊₁ = (2m/(2m+1)) bₘ for m ≥ 1. -/
def coefficient (m : ℕ) : ℝ :=
  Real.pi / 4 * ∏ k ∈ Finset.range (m - 1), (2 * ((k : ℝ) + 1)) / (2 * (k + 1) + 1)

def meanFraction (n m : ℕ) : ℝ :=
  expectedOpt m (fun _ : Edge n => 1) / (n.choose 2 : ℝ)

end

/-- For all fixed nonnegative weights the expected maximum dominates the
largest weighted degree plus an explicit fraction of the remaining weight.
At one sample the perfect score is attained on average. For unit weights the
normalized mean vanishes exactly when both dimensions diverge. -/
theorem main :
    (∀ (n m : ℕ) [NeZero n], 0 < m → ∀ w : Edge n → ℝ, (∀ e, 0 ≤ w e) →
      (∀ z : Sample n m, IsGreatest (scores w z) (optimum w z)) ∧
      Integrable (optimum w) (law n m) ∧
      maxDegree w + coefficient m * ((∑ e, w e) - maxDegree w) ≤ expectedOpt m w ∧
      expectedOpt m w ≤ ∑ e, w e ∧
      (m = 1 → expectedOpt m w = ∑ e, w e)) ∧
    (∀ n m : ℕ → ℕ, (∀ j, 2 ≤ n j) → (∀ j, 1 ≤ m j) →
      (Tendsto (fun j => meanFraction (n j) (m j)) atTop (𝓝 0) ↔
        Tendsto n atTop atTop ∧ Tendsto m atTop atTop)) := by
  sorry

end OMA.S_mo_492230_c2
