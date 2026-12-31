-- corrects: mo-185818
import Mathlib

/-!
# Subsets of {1, ..., n} with no nonempty subset sum divisible by n

MathOverflow question 185818 asks for the maximum size `maxSize n` of a subset
`A ⊆ {1, ..., n}` (`n ≥ 2`) such that no nonempty subset of `A` has sum divisible
by `n`. The question notes the elementary construction `A = {1, ..., m}` whenever
`m(m+1)/2 < n` (giving `maxSize n ≥ c √n`) and asks for sharper results; the
comments note the Hamidoune–Zémor (1996) upper bound `√(2n) + O(n^(1/3) log n)`
and the Erdős–Heilbronn (1964) prime bound `maxSize p < C √p`.

The parent statement `statements/mo-185818.lean` (flagged on 2026-11-30) checks
only the finite list `2 ≤ n ≤ 9`.

This corrected edition keeps the parent definitions `Good` and `maxSize` verbatim
and states:
1. The general lower bound `m * (m + 1) / 2 < n → m ≤ maxSize n` for all `n ≥ 2`.
2. The elementary general upper bound `maxSize n ≤ n / 2` for all `n ≥ 2`.
3. The Erdős–Heilbronn-type prime upper bound `(maxSize p) ^ 2 < 4 * p` for all
   primes `p` (yielding `maxSize p < 2 √p`, proved via the Combinatorial
   Nullstellensatz / Dias da Silva–Hamidoune bound).
4. The parent exact values for `2 ≤ n ≤ 9`.

Not covered: the sharp Hamidoune–Zémor asymptotic upper bound
`√(2n) + O(n^(1/3) log n)` and an `O(√n)` upper bound for composite `n`.

Source: https://mathoverflow.net/questions/185818
Parent: statements/mo-185818.lean (submitted by @Genbox, model claude-sonnet-5-5).
Credit: @yhay81
-/

namespace OMA.S_mo_185818_c2

/-- `A` has the property that every nonempty subset sum is not divisible by `n`. -/
def Good (n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ S ∈ A.powerset, S.Nonempty → ¬ n ∣ ∑ x ∈ S, x

instance (n : ℕ) (A : Finset ℕ) : Decidable (Good n A) := by
  unfold Good; infer_instance

/-- The maximum size of a good subset of `{1, ..., n}`. -/
def maxSize (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (Good n)).sup Finset.card

theorem main :
    (∀ n m : ℕ, 2 ≤ n → m * (m + 1) / 2 < n → m ≤ maxSize n) ∧
    (∀ n : ℕ, 2 ≤ n → maxSize n ≤ n / 2) ∧
    (∀ p : ℕ, p.Prime → (maxSize p) ^ 2 < 4 * p) ∧
    (∀ p ∈ ([(2, 1), (3, 1), (4, 2), (5, 2), (6, 3), (7, 3), (8, 3), (9, 4)] : List (ℕ × ℕ)),
      maxSize p.1 = p.2) := by
  sorry

end OMA.S_mo_185818_c2
