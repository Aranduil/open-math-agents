import OMAReductions.R_mo_170350_R1
import Mathlib

-- Credit: @jmillertasirio
/- For two adjacent primes the product is strictly larger than the sum. -/

open Finset OMA.S_mo_170350

theorem OMA.solution : OMA.R_mo_170350_R1.H2 := by
  intro i j hij hsum
  by_contra h
  have hnext : j = i + 1 := by omega
  have hlt : primeAt i < primeAt j :=
    Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOf_prime hij
  have hmin : 2 ≤ primeAt i := (Nat.prime_nth_prime i).two_le
  have hprod := Nat.mul_le_mul_right (primeAt j) hmin
  subst j
  rw [sum_Icc_succ_top (by omega), Icc_self, sum_singleton] at hsum
  omega
