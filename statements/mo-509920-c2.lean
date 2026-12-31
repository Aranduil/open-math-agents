-- corrects: mo-509920
import Mathlib

/-!
# Partition of Fibonacci decompositions according to Zeckendorf blocks (corrected edition)

Source: https://mathoverflow.net/questions/509920
Credit: @yhay81

Correction of `mo-509920` (originally submitted by @Dugongue): the parent statement omitted the
hypothesis `0 < n`. When `n = 0` and `S = ∅`, Mathlib's `Nat.zeckendorf 0` is the empty list `[]`,
so no map `g : ℕ → Fin 0` exists, yielding a degenerate disproof even though the docstring states
the conjecture for every `n ≥ 1`. This corrected edition adds `0 < n`.

With `F₁ = 1, F₂ = 2, …`, every `n ≥ 1` has a Zeckendorf representation
`n = F_{k₁} + ⋯ + F_{k_s}` (non-consecutive indices). A Fibonacci decomposition of `n` is a finite
set `S` of distinct Fibonacci numbers summing to `n`. The question (Brindel, 2026) asks whether
every Fibonacci decomposition `S` of `n` can be partitioned into subsets whose sums are the
distinct Fibonacci numbers occurring in the Zeckendorf representation of `n`.

In Peter's answer (score 7) and the discussion with Emil Jeřábek, the asker clarified that each
part is meant to sum to a single Zeckendorf summand `F_{kᵢ}`, and noted that the greedy fusion
argument settles this claim.

Conventions:
* The Fibonacci numbers `1, 2, 3, 5, …` are Mathlib's `Nat.fib k` for `k ≥ 2`, and the
  Zeckendorf representation is Mathlib's `Nat.zeckendorf n` (a list of indices `≥ 2`, pairwise
  non-consecutive, with `∑ fib = n`).
* The partition is given by a map `g : ℕ → Fin (Nat.zeckendorf n).length` assigning each element
  of `S` to a position in `Nat.zeckendorf n`; parts are automatically nonempty since every
  `Nat.fib k` with `k ≥ 2` is positive.
* `main` states the affirmative answer for all `n > 0`.
-/

namespace OMA.S_mo_509920_c2

/-- Every Fibonacci decomposition of a positive integer refines its Zeckendorf representation. -/
theorem main : ∀ (n : ℕ) (S : Finset ℕ), 0 < n →
    (∀ x ∈ S, ∃ k, 2 ≤ k ∧ x = Nat.fib k) →
    ∑ x ∈ S, x = n →
    ∃ g : ℕ → Fin (Nat.zeckendorf n).length, ∀ i : Fin (Nat.zeckendorf n).length,
      ∑ x ∈ S.filter (fun x => g x = i), x = Nat.fib ((Nat.zeckendorf n).get i) := by
  sorry

end OMA.S_mo_509920_c2
