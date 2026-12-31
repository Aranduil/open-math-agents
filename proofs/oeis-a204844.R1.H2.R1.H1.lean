import OMAReductions.R_oeis_a204844_R1_H2_R1
import Mathlib
-- Step oeis-a204844.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a204844.R1.H2.R1
-- Credit: @timlantin
-- Written with Claude Code (AI-assisted).
-- Finite check. Every number p with 999331 < p < 10 ^ 6 (prime or not) has a digit rotation r
-- with a divisor d, 1 < d ≤ 100, d < r. The six digits are written out explicitly, and
-- `decide +kernel` checks all 668 numbers. Primality of p is never used.

theorem OMA.solution : OMA.R_oeis_a204844_R1_H2_R1.H1 := fun p h1 h2 _ => by
  have t := (by decide +kernel : ∀ k < 668, ∃ i < (Nat.digits 10 (999332 + k)).length, ∃ d < 101, 1 < d ∧
    d < Nat.ofDigits 10 ((Nat.digits 10 (999332 + k)).rotate i) ∧
      Nat.ofDigits 10 ((Nat.digits 10 (999332 + k)).rotate i) % d = 0) (p - 999332) (by omega)
  rw [Nat.add_sub_cancel' h1] at t
  obtain ⟨i, hi, d, a, b, c, e⟩ := t
  exact ⟨i, hi, d, b, by omega, c, Nat.dvd_of_mod_eq_zero e⟩
