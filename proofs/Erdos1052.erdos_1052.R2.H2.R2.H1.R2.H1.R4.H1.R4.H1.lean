import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H1_R4
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R4.H1.R4.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R4.H1.R4
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H1_R4.H1 := by
  intro c a S hc ha hS hbal
  have hm : Odd (c * ∏ s ∈ S, s) := hc.mul (Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    fun s hs => (hS s hs).1.odd_of_ne_two (by
      rintro rfl
      exact (hS 2 hs).2 ((dvd_pow_self 2 (by omega : a ≠ 0)).mul_right c)))
  have h := congrArg (fun n : ℕ => n.factorization 2) hbal
  rw [Nat.factorization_mul (Finset.prod_pos fun _ _ => by positivity).ne'
    (Finset.prod_pos fun _ _ => by positivity).ne', Finsupp.add_apply,
    Nat.factorization_prod (g := fun p => 1 + p) fun _ _ => by positivity,
    Finsupp.finsetSum_apply] at h
  rw [h, show 2 * (2 ^ a * c) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) by ring,
    Nat.factorization_mul (by positivity) hm.pos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]
