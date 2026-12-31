import OMAStatements.S_oeis_a181776

open Filter
open OMA.S_oeis_a181776 (carmichael countBelow)

private theorem carmichael_le (n : ℕ) : carmichael n ≤ n := by
  by_cases hn : n = 0
  · simp [carmichael, hn]
  · letI : NeZero n := ⟨hn⟩
    rw [carmichael, if_neg hn]
    exact (Nat.le_of_dvd Fintype.card_pos (Group.exponent_dvd_card (G := (ZMod n)ˣ))).trans
      (by rw [ZMod.card_units_eq_totient]; exact Nat.totient_le n)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181776.main) := by
  classical
  rintro ⟨s, ε, hdensity, hε, heq⟩
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  have hlog₂ := Real.tendsto_log_atTop.comp hlog
  have hlog₃ := Real.tendsto_log_atTop.comp hlog₂
  have hout : ∀ᶠ n in atTop, n ∉ s := by
    filter_upwards [hcast.eventually_gt_atTop 0, hlog₂.eventually_gt_atTop 0,
      hlog₃.eventually_gt_atTop 0, hε.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)]
      with n hn h₂ h₃ hεn
    intro hs
    have hexp : 0 < (1 + ε n) * (Real.log (Real.log (n : ℝ))) ^ 2 *
        Real.log (Real.log (Real.log (n : ℝ))) :=
      mul_pos (mul_pos (by linarith) (pow_pos h₂ 2)) h₃
    have hlt := mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr hexp) hn
    rw [mul_one, ← heq n hs] at hlt
    have hle : (carmichael (carmichael n) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (carmichael_le (carmichael n)).trans (carmichael_le n)
    exact (not_lt_of_ge hle) hlt
  obtain ⟨K, hK⟩ := eventually_atTop.mp hout
  have hcount (N : ℕ) : countBelow s N ≤ K := by
    unfold countBelow
    rw [← Finset.card_range K]
    apply Finset.card_le_card
    intro n hn
    exact Finset.mem_range.mpr (lt_of_not_ge fun h => hK n h (Finset.mem_filter.mp hn).2)
  have hlim : Tendsto (fun N : ℕ => (K : ℝ) / N) atTop (nhds 0) :=
    hcast.const_div_atTop (K : ℝ)
  have hle : (1 : ℝ) ≤ 0 := by
    apply le_of_tendsto_of_tendsto hdensity hlim
    exact Eventually.of_forall fun N =>
      div_le_div_of_nonneg_right (by exact_mod_cast hcount N) (Nat.cast_nonneg N)
  exact (not_le_of_gt zero_lt_one) hle
