import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1
-- n ≡ -1 mod p^(k+1) gives v_p(n-i) = v_p(i+1) for i <= k; the sum is v_p((k+1)!) <= k+1 by Legendre.

open Finset

-- Credit (first proof): @PieLord757
open Nat in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro p k n hp hk h
  calc ∑ i ∈ range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ range (k + 1), (i + 1).factorization p := sum_le_sum fun i hi => by
        have hi := mem_range.1 hi
        have d : ∀ w ≤ k + 1, w ≤ padicValNat p (n - i) → p ^ w ∣ i + 1 := fun w h1 h2 => by
          have := Nat.dvd_sub ((pow_dvd_pow p h1).trans h)
            ((pow_dvd_pow p h2).trans pow_padicValNat_dvd)
          rwa [show n + 1 - (n - i) = i + 1 by omega] at this
        rcases le_or_gt (padicValNat p (n - i)) (k + 1) with l | l
        · exact (hp.pow_dvd_iff_le_factorization (by omega)).1 (d _ l le_rfl)
        · have := Nat.le_of_dvd (by omega) (d (k + 1) le_rfl l.le)
          have := Nat.lt_pow_self hp.one_lt (n := k + 1)
          omega
    _ = (k + 1)!.factorization p := by
        rw [← prod_range_add_one_eq_factorial, Nat.factorization_prod fun i _ => by omega,
          Finsupp.finsetSum_apply]
    _ ≤ (k + 1) / (p - 1) := factorization_factorial_le_div_pred hp _
    _ ≤ k + 1 := Nat.div_le_self _ _
