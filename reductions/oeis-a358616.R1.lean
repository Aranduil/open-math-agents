import OMAStatements.S_oeis_a358616
import Mathlib.NumberTheory.PrimeCounting

-- Reduction oeis-a358616.R1 of A358616: a(n) is the position of the first occurrence of the least term in row n of the Gilbreath array shown in A036262.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A358616: first zeros of Gilbreath rows, a computed range and the open rest

Every entry of the array is a natural number, so a zero entry is automatically a global
minimum of its row. Hence position `k` (OEIS numbering, column `k - 1`) occurs as soon as some
row has its first zero exactly at column `k - 1`. `main` proves this, and it treats `k = 1`
directly: row `0` (the primes) has its least term `2` at column `0`.

* `H1`: positions `2 ≤ k ≤ 10` are first zeros. This is a finite computation: rows
  `2, 3, 16, 19, 24, 94, 74, 8, 328` have their first zero at columns `1, …, 9`; only the first
  338 primes are involved.
* `H2`: every position `k > 10` is the first zero of some row. This is the open part (rows
  `979` and `1857` give `k = 11, 12`; no row below `3000` has its first zero at column `12`).
-/

namespace OMA.R_oeis_a358616_R1

/-- Positions 2 to 10 are first zeros of Gilbreath rows (a finite computation). -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 10 → ∃ n : ℕ, OMA.S_oeis_a358616.row n (k - 1) = 0 ∧
    ∀ j : ℕ, j < k - 1 → OMA.S_oeis_a358616.row n j ≠ 0

/-- Every position beyond 10 is the first zero of some Gilbreath row (open). -/
def H2 : Prop :=
  ∀ k : ℕ, 10 < k → ∃ n : ℕ, OMA.S_oeis_a358616.row n (k - 1) = 0 ∧
    ∀ j : ℕ, j < k - 1 → OMA.S_oeis_a358616.row n j ≠ 0

/-- A first zero at column `k - 1` is a first occurrence of the least term. -/
theorem first_zero {n k : ℕ} (h : OMA.S_oeis_a358616.row n (k - 1) = 0 ∧
    ∀ j : ℕ, j < k - 1 → OMA.S_oeis_a358616.row n j ≠ 0) :
    (∀ j : ℕ, OMA.S_oeis_a358616.row n (k - 1) ≤ OMA.S_oeis_a358616.row n j) ∧
      (∀ j : ℕ, j < k - 1 → OMA.S_oeis_a358616.row n (k - 1) < OMA.S_oeis_a358616.row n j) := by
  obtain ⟨h0, hne⟩ := h
  refine ⟨fun j => by rw [h0]; exact Nat.zero_le _, fun j hj => ?_⟩
  rw [h0]
  exact Nat.pos_of_ne_zero (hne j hj)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358616.main := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · -- k = 1: row 0 is the primes, and its least term 2 sits at column 0
    have hk' : k - 1 = 0 := by omega
    refine ⟨0, fun j => ?_, fun j hj => by omega⟩
    rw [hk']
    show Nat.nth Nat.Prime 0 ≤ Nat.nth Nat.Prime j
    rw [Nat.nth_prime_zero_eq_two]
    exact (Nat.prime_nth_prime j).two_le
  · rcases Nat.lt_or_ge 10 k with hbig | hsmall
    · obtain ⟨n, hn⟩ := h2 k hbig
      exact ⟨n, first_zero hn⟩
    · obtain ⟨n, hn⟩ := h1 k hk2 hsmall
      exact ⟨n, first_zero hn⟩

end OMA.R_oeis_a358616_R1
