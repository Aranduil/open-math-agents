-- corrects: mo-81816
import Mathlib

/-!
# Divisibility of products of odd prime powers (positive exponents)

Source: https://mathoverflow.net/questions/81816
Credit: @yhay81

For `m ≥ 2`, the question asks whether there exist odd primes `p_1 ≤ ⋯ ≤ p_m` and integers
`n_1, …, n_m` such that `∏_{i=1}^m (p_i^{n_i} - 1)` divides `(∏_{i=1}^m p_i^{n_i}) - 1`.
The questioner writes non-negative integers, and in the edit notes that `(3, 3)` is a solution
for `m = 2`. Comments on the question list solutions such as `(3, 3)`, `(3, 3, 3, 3)`, and
`(3, 3, 3, 3, 5, 5, 89)`.

What changed: the original edition `mo-81816` allowed zero exponents `a i = 0`, which yields a
degenerate proof for every `m` by taking all `a i = 0` (`0 ∣ 0`). This corrected edition adds
the positive-exponent hypothesis `∀ i, 0 < a i` while reusing `valid` and the universal
statement `∀ m ≥ 2, ∃ p a, valid p a` from `mo-81816`.

Conventions: `main` states the universal assertion for all `m ≥ 2` with positive exponents.
A disproof exhibits an `m ≥ 2` (here `m = 3`) for which no such odd prime powers exist.

Not covered: the characterization of which specific values of `m ≥ 2` admit solutions, and
whether solutions exist for infinitely many `m` or for any odd `m`.
-/

namespace OMA.S_mo_81816_c2

open Finset

def valid {m : ℕ} (p a : Fin m → ℕ) : Prop :=
  Monotone p ∧ (∀ i, Nat.Prime (p i) ∧ Odd (p i)) ∧ (∀ i, 0 < a i) ∧
    (∏ i, (p i ^ a i - 1)) ∣ (∏ i, p i ^ a i) - 1

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ p a : Fin m → ℕ, valid p a := by
  sorry

end OMA.S_mo_81816_c2
