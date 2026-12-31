import OMAStatements.S_mo_71234_c2
import Mathlib

section
open OMA.S_mo_71234_c2

theorem stirling_sum (n : ℕ) (T : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k * (n.stirlingSecond k : ℝ) * T k + n.stirlingSecond k * T (k + 1)) =
      ∑ k ∈ Finset.range (n + 2), ((n + 1).stirlingSecond k : ℝ) * T k := by
  have h := (Finset.sum_range_succ' (fun k => k * (n.stirlingSecond k : ℝ) * T k) (n + 1)).symm.trans
    (Finset.sum_range_succ _ (n + 1))
  simp [Nat.stirlingSecond_eq_zero_of_lt, add_mul, Finset.sum_add_distrib] at h
  simp [Finset.sum_range_succ' _ (n + 1), Nat.stirlingSecond_succ_succ, add_mul, Finset.sum_add_distrib, h]

theorem part2_aux (β x : ℝ) (n : ℕ) :
    ∀ t : ℝ, 0 < 1 + x * (Real.exp t - 1) →
      iteratedDeriv n (fun t : ℝ => (1 + x * (Real.exp t - 1)) ^ β) t =
        ∑ k ∈ Finset.range (n + 1),
          (n.stirlingSecond k : ℝ) * (fallingFact β k * x ^ k *
            (Real.exp (k * t) * (1 + x * (Real.exp t - 1)) ^ (β - k))) := by
  induction n with
  | zero => simp [fallingFact]
  | succ n ih =>
    intro t ht
    have hb := (((Real.hasDerivAt_exp t).sub_const 1).const_mul x).const_add 1
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq
      ((continuousAt_const.eventually_lt hb.continuousAt ht).mono ih)]
    refine (HasDerivAt.fun_sum fun k _ => by
      exact ((((hasDerivAt_id' t).const_mul (k : ℝ)).exp.mul
        (hb.rpow_const (Or.inl ht.ne'))).const_mul _).const_mul _).deriv.trans ?_
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (stirling_sum n _)
    simp only [fallingFact, Finset.prod_range_succ, pow_succ, Nat.cast_add_one, add_one_mul,
      Real.exp_add, ← sub_sub]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_71234_c2.main := by
  refine ⟨fun n m α x _ _ => ?_, fun n l α x hn _ _ => ?_⟩
  · have h : (fun z : ℝ => (1 + x * (1 + z) ^ α) ^ n) =ᶠ[nhds 0]
        fun z => ∑ k ∈ Finset.range (n + 1), n.choose k * x ^ k * (1 + z) ^ (α * k) := by
      filter_upwards [Ioi_mem_nhds neg_one_lt_zero] with z hz
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.rpow_mul_natCast (by linarith [hz.out])]
      ring
    rw [h.iteratedDeriv_eq, iteratedDeriv_fun_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_add m (fun y => y ^ (α * k))]
    simp [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, descPochhammer_eval_eq_prod_range,
      fallingFact, mul_right_comm]
    exact fun k _ => contDiffAt_const.mul
      ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by norm_num))
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [part2_aux _ x _ 0 (by simp), Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
    simp
    exact Finset.sum_congr rfl fun _ _ => by ring

end
