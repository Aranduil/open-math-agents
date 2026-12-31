import OMAReductions.R_mo_170350_R1
import Mathlib

-- Credit: @jmillertasirio
/- The first three primes already give an interval with the required sum. -/

open Finset OMA.S_mo_170350

theorem OMA.solution : OMA.R_mo_170350_R1.H1 := by
  refine ⟨(0, 2), by decide, ?_⟩
  change ∑ i ∈ Icc 0 2, primeAt i = primeAt 0 * primeAt 2
  rw [show Icc 0 2 = ({0, 1, 2} : Finset ℕ) by decide]
  norm_num [primeAt, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five]
