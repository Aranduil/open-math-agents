import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R41
import Mathlib


-- adapted from `largest_prime` in Erdos1052.erdos_1052.R3.H2.R14.H1.lean
-- adapted from `prod_eq_two_mul` in Erdos1052.erdos_1052.R1.lean

open OMA.R_Erdos1052_erdos_1052_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨h0, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod h0.ne'] at hs
  have hp := Nat.prime_of_mem_primeFactors hP
  obtain ⟨r, hr, hrd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1
    (hs ▸ (Nat.dvd_of_mem_primeFactors hP).mul_left 2)
  have hpr := Nat.prime_of_mem_primeFactors hr
  rcases eq_or_ne r 2 with rfl | h2
  · exact .inl (by simpa only [Nat.factorization_def _ Nat.prime_two, add_comm] using hrd)
  refine .inr ⟨r, hr, h2, ?_, hrd⟩
  by_contra! he
  have h1 : n.factorization r = 1 := by
    have := hpr.factorization_pos_of_dvd h0.ne' (Nat.dvd_of_mem_primeFactors hr)
    omega
  rw [h1, pow_one] at hrd
  have := Nat.le_of_dvd (by omega) hrd
  rcases (hmax r hr).eq_or_lt with e | e
  · subst e
    exact hpr.one_lt.ne' (Nat.eq_one_of_dvd_one (Nat.dvd_add_self_right.1 hrd))
  · have := hp.eq_two_or_odd
    have := hpr.eq_two_or_odd
    have := hpr.two_le
    omega
