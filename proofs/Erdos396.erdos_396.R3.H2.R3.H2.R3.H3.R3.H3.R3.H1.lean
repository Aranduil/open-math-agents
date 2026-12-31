import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3.H3.R3.H1: with p ^ (k + 1) ∣ n + 1 and a = i + 1 ≤ k + 1 < p ^ (k + 1),
-- v_p(n - i) = v_p((n + 1) - a) = v_p(a); so the sum is v_p((k + 1)!) ≤ k + 1
-- by (p - 1) v_p(m!) = m - s_p(m).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3.H1 := by
  intro k n p hp hkn _ hdiv
  have := Fact.mk hp
  have hlt := Nat.lt_pow_self hp.one_lt (n := k + 1)
  have h1 : p ^ ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ∣ (k + 1).factorial := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_range_add_one_eq_factorial]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have d : ∀ j ≤ k + 1, p ^ j ∣ n - i → p ^ j ∣ i + 1 := fun j hj h =>
      (Nat.dvd_add_right h).1 (by
        rw [show n - i + (i + 1) = n + 1 by omega]
        exact (pow_dvd_pow p hj).trans hdiv)
    rcases le_or_gt (padicValNat p (n - i)) (k + 1) with h | h
    · exact d _ h pow_padicValNat_dvd
    · have := Nat.le_of_dvd (by omega) (d _ le_rfl ((pow_dvd_pow p h.le).trans pow_padicValNat_dvd))
      omega
  exact ((padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).1 h1).trans
    ((Nat.le_mul_of_pos_left _ (by have := hp.two_le; omega)).trans
      ((sub_one_mul_padicValNat_factorial (k + 1)).le.trans (Nat.sub_le _ _)))
