-- oeis-a090907.R1.H1: finite range 25 <= n <= 1000, by a chain of primes 29, 31, 37, ..., 991, 1187:
-- for a <= n < p (consecutive chain entries a, p) the prime p satisfies n < p and 5p < 6a <= 6n.
import OMAReductions.R_oeis_a090907_R1
import Mathlib

private def L : List ℕ := [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409, 487, 577, 691, 829, 991, 1187]

theorem OMA.solution : OMA.R_oeis_a090907_R1.H1 := by
  have key : ∀ n, n < 1001 → 25 ≤ n → ∃ p ∈ L, n < p ∧ 5 * p < 6 * n := by decide +kernel
  have hL : ∀ p ∈ L, p.Prime := by norm_num [L]
  intro n h25 h1000
  obtain ⟨p, hp, h⟩ := key n (by omega) h25
  exact ⟨p, hL p hp, h⟩
