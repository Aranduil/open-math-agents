-- corrects: mo-401855
import Mathlib

/-!
Source: https://mathoverflow.net/questions/401855
Credit: @i-kacba
Formalization: AI-generated

For the question about primes we choose the predicted logarithmic growth
from the prime-pair heuristic. We state the prediction without assuming
that heuristic. Positive shifts are doubled to count both signs. The
all-integer calculation is background.
-/

namespace OMA.S_mo_401855_c2

open Filter
open scoped Topology

/-- Every prime other than `x` contributes, including primes larger than `x`. -/
noncomputable def alpha (x : ℕ) : ℝ :=
  (Real.log (x : ℝ)) ^ 2 *
    ∑' q : ℕ, if q.Prime ∧ q ≠ x then 1 / ((x : ℝ) - (q : ℝ)) ^ 2 else 0

noncomputable def twinFactor : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

noncomputable def singular (h : ℕ) : ℝ :=
  if Even h then 2 * twinFactor *
    ∏ p ∈ h.primeFactors.erase 2, (((p : ℝ) - 1) / ((p : ℝ) - 2))
  else 0

noncomputable def predicted : ℝ :=
  2 * ∑' n : ℕ, singular (n + 1) / ((n : ℝ) + 1) ^ 2

theorem main :
    Tendsto (fun N : ℕ =>
      (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, alpha p) /
        ((Nat.primeCounting N : ℝ) * Real.log N))
      atTop (𝓝 predicted) := by
  sorry

end OMA.S_mo_401855_c2
