import OMAReductions.R_mo_514194_R2_H4_R1

-- Step mo-514194.R2.H4.R1.H1: hypothesis H1 of reduction mo-514194.R2.H4.R1
-- Credit: @benfavre

section
open MeasureTheory

private noncomputable def e0 (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

private lemma nz (r : ℂ) (t : ℝ) : ‖r * e0 t‖ = ‖r‖ := by
  rw [norm_mul, e0, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma cz (r : ℂ) : Continuous fun t => r * e0 t := by
  unfold e0
  fun_prop

private lemma mz (r : ℂ) (hr : r ≠ 0) (t : ℝ) : r * e0 t ≠ 0 :=
  mul_ne_zero hr (Complex.exp_ne_zero _)

private lemma int_zpow (r b : ℂ) (s : ℤ) :
    (∫ t in Set.Icc (0 : ℝ) 1, b * (r * e0 t) ^ s) = if s = 0 then b else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hs
  · simp [hs]
  have h (t : ℝ) : e0 t ^ s = Complex.exp (s * (2 * Real.pi * Complex.I) * t) := by
    rw [e0, ← Complex.exp_int_mul]
    push_cast
    ring_nf
  simp_rw [mul_zpow, h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex (by simp [hs, Real.pi_ne_zero])]
  simp [Complex.exp_int_mul_two_pi_mul_I]

private lemma integral_binom (r : ℂ) (hr : r ≠ 0) (n k : ℕ) (hk : k ≤ n) :
    (∫ t in Set.Icc (0 : ℝ) 1, (1 + r * e0 t) ^ n * (r * e0 t) ^ (-(k : ℤ))) = n.choose k := by
  have h (t : ℝ) : (1 + r * e0 t) ^ n * (r * e0 t) ^ (-(k : ℤ)) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (r * e0 t) ^ ((j : ℤ) - k) := by
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_eq_add_neg, zpow_add₀ (mz r hr t), zpow_natCast, one_pow]
    ring
  simp_rw [h]
  rw [integral_finsetSum _ fun j _ => ?_]
  · simp [int_zpow, sub_eq_zero, Nat.lt_succ_of_le hk]
  · exact (continuous_const.mul ((cz r).zpow₀ _ fun t => Or.inl (mz r hr t))).integrableOn_Icc

private lemma integral_neg_binom (r : ℂ) (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) (n : ℕ) (s : ℤ) :
    (∫ t in Set.Icc (0 : ℝ) 1, 1 / (1 - r * e0 t) ^ (n + 1) * (r * e0 t) ^ s) =
      if s ≤ 0 then ((s.natAbs + n).choose n : ℂ) else 0 := by
  have h : HasSum (fun m : ℕ => ∫ t in Set.Icc (0 : ℝ) 1,
        ((m + n).choose n : ℂ) * (r * e0 t) ^ m * (r * e0 t) ^ s)
      (∫ t in Set.Icc (0 : ℝ) 1, 1 / (1 - r * e0 t) ^ (n + 1) * (r * e0 t) ^ s) := by
    refine hasSum_integral_of_dominated_convergence
      (fun m _ => ((m + n).choose n : ℝ) * ‖r‖ ^ m * ‖r‖ ^ s) (fun m => ?_)
      (fun m => ae_of_all _ fun t => ?_) (ae_of_all _ fun _ => ?_) (integrable_const _)
      (ae_of_all _ fun t => ?_)
    · exact ((continuous_const.mul ((cz r).pow m)).mul
        ((cz r).zpow₀ s fun t => Or.inl (mz r hr0 t))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_pow, norm_zpow, nz, Complex.norm_natCast]
    · exact (hasSum_choose_mul_geometric_of_norm_lt_one n (r := ‖r‖)
        (by rwa [norm_norm])).summable.mul_right _
    · exact (hasSum_choose_mul_geometric_of_norm_lt_one n (r := r * e0 t)
        (by rwa [nz])).mul_right _
  simp_rw [← h.tsum_eq, mul_assoc, ← zpow_natCast, ← zpow_add₀ (mz r hr0 _), int_zpow]
  split_ifs
  · exact (tsum_eq_single s.natAbs fun m _ => if_neg (by omega)).trans (if_pos (by omega))
  · exact (tsum_congr fun m => if_neg (by omega)).trans tsum_zero

private lemma choose_sum_identity (n k : ℕ) (hn : n ≠ 0) (hk : 3 * k ≤ n) :
    ((2 * n - 3 * k).choose n : ℂ) + (2 * n - 3 * k - 1).choose n =
      3 * (2 * n - 3 * k).choose n * (n - 2 * k) / (2 * n - 3 * k) := by
  have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_mul_succ_eq (2 * n - 3 * k - 1) n)
  rw [show 2 * n - 3 * k - 1 + 1 = 2 * n - 3 * k by omega,
    show 2 * n - 3 * k - n = n - 3 * k by omega] at h
  push_cast [hk, show 3 * k ≤ 2 * n by omega] at h
  have h2 : (2 * n : ℂ) ≠ 3 * k := by exact_mod_cast (show 2 * n ≠ 3 * k by omega)
  rw [eq_div_iff (sub_ne_zero.mpr h2)]
  linear_combination h

theorem OMA.solution : OMA.R_mo_514194_R2_H4_R1.H1 := by
  intro n k hkn
  dsimp only
  have one_sub (r : ℂ) (hr : ‖r‖ < 1) (t : ℝ) : 1 - r * e0 t ≠ 0 :=
    sub_ne_zero.mpr fun h => hr.ne' (by rw [← nz r t, ← h, norm_one])
  let f : ℂ → ℤ → ℝ → ℂ := fun r s t => 1 / (1 - r * e0 t) ^ (n + 1) * (r * e0 t) ^ s
  let g : ℝ → ℂ := fun t => (1 + 3⁻¹ * e0 t) ^ n * (3⁻¹ * e0 t) ^ (-(k : ℤ))
  have hf (s : ℤ) : IntegrableOn (f 4⁻¹ s) (Set.Icc 0 1) :=
    ((continuous_const.div ((continuous_const.sub (cz 4⁻¹)).pow _)
      fun t => pow_ne_zero _ (one_sub 4⁻¹ (by norm_num) t)).mul
      ((cz 4⁻¹).zpow₀ s fun t => Or.inl (mz 4⁻¹ (by norm_num) t))).integrableOn_Icc
  let F : Fin 5 → ℝ → ℂ := ![f 4⁻¹ (-k), f 2⁻¹ (-(n - k : ℕ)),
    fun t => f 4⁻¹ (3 * k - n) t + f 4⁻¹ (3 * k - n + 1) t, g, g]
  refine (setIntegral_congr_fun measurableSet_Icc (g := fun a => ∏ j, F j (a j))
    fun a _ => ?_).trans ?_
  · have he (t : ℝ) (c : ℂ) : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) / c = c⁻¹ * e0 t :=
      div_eq_inv_mul _ _
    simp only [Fin.prod_univ_five, F, f, g, Matrix.cons_val, he]
    have hu0 := mz 4⁻¹ (by norm_num) (a 0)
    have hv0 := mz 2⁻¹ (by norm_num) (a 1)
    have hw0 := mz 4⁻¹ (by norm_num) (a 2)
    have hx0 := mz 3⁻¹ (by norm_num) (a 3)
    have hy0 := mz 3⁻¹ (by norm_num) (a 4)
    have h1u := one_sub 4⁻¹ (by norm_num) (a 0)
    have h1v := one_sub 2⁻¹ (by norm_num) (a 1)
    have h1w := one_sub 4⁻¹ (by norm_num) (a 2)
    set u := 4⁻¹ * e0 (a 0)
    set v := 2⁻¹ * e0 (a 1)
    set w := 4⁻¹ * e0 (a 2)
    set x := 3⁻¹ * e0 (a 3)
    set y := 3⁻¹ * e0 (a 4)
    simp only [zpow_add_one₀ hw0, zpow_sub₀ hw0, zpow_mul, zpow_neg, zpow_ofNat, zpow_natCast,
      pow_sub₀ v hv0 hkn, div_pow, mul_pow]
    field_simp
    ring
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod F,
    Fin.prod_univ_five]
  simp only [F, Matrix.cons_val, Pi.zero_apply, Pi.one_apply]
  rw [integral_add (hf _) (hf _)]
  simp (disch := first | assumption | norm_num) only [f, g, integral_neg_binom, integral_binom,
    neg_nonpos, Nat.cast_nonneg, if_true, Int.natAbs_neg, Int.natAbs_natCast]
  rw [add_comm k, show n - k + n = 2 * n - k by omega]
  by_cases hdiv : k ≤ n / 3
  · rw [if_pos hdiv]
    by_cases hn0 : n = 0
    · obtain rfl : k = 0 := by omega
      simp [hn0]
    have h2 : (if 3 * (k : ℤ) - n + 1 ≤ 0 then (((3 * (k : ℤ) - n + 1).natAbs + n).choose n : ℂ)
        else 0) = (2 * n - 3 * k - 1).choose n := by
      split_ifs
      · congr 2
        omega
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    rw [if_neg hn0, if_pos (show 3 * (k : ℤ) - n ≤ 0 by omega), h2,
      show (3 * (k : ℤ) - n).natAbs + n = 2 * n - 3 * k by omega,
      choose_sum_identity n k hn0 (by omega)]
    ring
  · rw [if_neg hdiv, if_neg (show ¬3 * (k : ℤ) - n ≤ 0 by omega),
      if_neg (show ¬3 * (k : ℤ) - n + 1 ≤ 0 by omega)]
    simp

end
