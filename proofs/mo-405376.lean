import OMAStatements.S_mo_405376

theorem OMA.solution : type_of% @OMA.S_mo_405376.main := by
  let r := ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : r < 1 :=
    inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hg := summable_geometric_of_lt_one hr hr1
  let G := ∑' j : ℕ, r ^ j
  have hG : 0 ≤ G := tsum_nonneg fun j => pow_nonneg hr j
  let f := fun p : ℕ => ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hf : Summable f := Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hf0 (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  refine ⟨∑' p : ℕ, f p * G, ?_⟩
  intro σ hσ N M
  refine le_trans ?_ ((hf.mul_right G).sum_le_tsum
    ((Finset.range N).filter Nat.Prime) (fun p _ => mul_nonneg (hf0 p) hG))
  refine Finset.sum_le_sum fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have hp1 : (1 : ℝ) ≤ p := le_trans (by norm_num) hp2
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp1
  rw [Finset.sum_Ico_eq_sum_range]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hg.sum_le_tsum (Finset.range (M - 3)) (fun j _ => pow_nonneg hr j)) (hf0 p))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hlog := ArithmeticFunction.vonMangoldt_le_log (n := p ^ (3 + j))
  have hratio := div_le_one_of_le₀ hlog (ArithmeticFunction.vonMangoldt_nonneg.trans hlog)
  rw [div_mul_eq_div_div_swap]
  refine (div_le_div_of_nonneg_right hratio (by positivity)).trans ?_
  rw [one_div, Nat.cast_pow]
  refine (inv_anti₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hp1) hσ)).trans ?_
  rw [← Real.rpow_natCast_mul hp0.le, Nat.cast_add, add_mul,
    Real.rpow_add hp0, mul_comm (j : ℝ), Real.rpow_mul_natCast hp0.le,
    mul_inv, ← inv_pow]
  have he : ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = 3 / 2 := by norm_num
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num))) j)
    (hf0 p)
