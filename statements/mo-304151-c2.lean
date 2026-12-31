-- corrects: mo-304151
import Mathlib.RingTheory.Binomial
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Fixed-k asymptotic shifts for two sums of products of binomial coefficients (corrected edition)

Source: https://mathoverflow.net/questions/304151
Credit: @Magicalliuning

Correction of `mo-304151`: the original edition quantified `k ≤ n` uniformly inside the threshold
`∃ N, ∀ n ≥ N, ∀ k ≤ n` and conjoined both sums, so it was refuted via `k = 1` vs `k = 2`.
In the MathOverflow thread, Max Alekseyev's answer (https://mathoverflow.net/a/404399) analyzes
the natural fixed-`k` reading (`k ≥ 1` fixed as `n → ∞`), proving the sharp shift `β = 1` for
the second sum. For the first sum, each fixed `k ≥ 1` has sharp shift `1 - 1 / (2 * k)`, so no
single `k`-independent constant `α` exists even for fixed `k`.

This corrected edition reuses `firstSum`, `secondSum`, and `bounds` verbatim from `mo-304151`
and states the complete fixed-`k` characterization for all `k ≥ 1`:
1. For every `k ≥ 1`, `firstSum n k` satisfies `bounds` with shift `1 - 1 / (2 * k)` for all
   sufficiently large `n`.
2. For every `k ≥ 1`, `secondSum n k` satisfies `bounds` with shift `β = 1` for all sufficiently
   large `n`.
3. No single constant `α` works for `firstSum` uniformly across all fixed `k ≥ 1`.

Conventions:
* `Ring.choose` is the falling-factorial binomial polynomial over `ℝ`, matching `mo-304151`.
* Not covered: optional rational-function prefactors mentioned informally in the post.
-/

namespace OMA.S_mo_304151_c2

noncomputable def firstSum (n k : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (k + 1),
    Ring.choose (2 * (n : ℝ) - (s : ℝ) / 2) s *
    Ring.choose (2 * (n : ℝ) - 3 * (s : ℝ) / 2) (k - s)

noncomputable def secondSum (n k : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (k + 1),
    Ring.choose (2 * (n : ℝ) - (s : ℝ)) s *
    Ring.choose (2 * (n : ℝ) - (s : ℝ)) (k - s)

def bounds (S : ℕ → ℕ → ℝ) (a ε : ℝ) (n k : ℕ) : Prop :=
  Ring.choose (4 * (n : ℝ) - (a + ε) * (k : ℝ)) k ≤ S n k ∧
  S n k ≤ Ring.choose (4 * (n : ℝ) - (a - ε) * (k : ℝ)) k

theorem main :
    (∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      bounds firstSum (1 - 1 / (2 * (k : ℝ))) ε n k) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      bounds secondSum 1 ε n k) ∧
    (¬ ∃ α : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      bounds firstSum α ε n k) := by
  sorry

end OMA.S_mo_304151_c2
