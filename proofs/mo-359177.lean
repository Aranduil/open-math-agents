import OMAStatements.S_mo_359177

open OMA.S_mo_359177 NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_359177.main := by
  have sd {A : Type} [MetricSpace A] (x y : WithLp 1 (ℝ × A)) :
      dist x y = |x.fst - y.fst| + dist x.snd y.snd := by
    rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]; simp [Real.dist_eq]
  refine ⟨⟨WithLp 1 (ℝ × ℤ), inferInstance, inferInstance, ?_, ?_⟩,
    ⟨ℝ≥0, inferInstance, inferInstance, ?_, ?_⟩⟩
  · intro x y r _ h
    let t := r - dist x y
    refine ⟨WithLp.toLp 1 (y.fst + if x.fst ≤ y.fst then t else -t, y.snd), ?_⟩
    have he := sd x y; simp [sd]
    simp only [abs_eq_max_neg,max_def] at he ⊢
    grind
  · intro h
    obtain ⟨z, hzx, hzy, hz⟩ := h (WithLp.toLp 1 (0, 0)) (WithLp.toLp 1 (0, 1)) (by simp)
    have hp := dist_pos.mpr hzx
    have hq := dist_pos.mpr hzy
    rw [dist_comm _ z] at hz
    have he : dist (0:ℤ) 1 = 1 := by norm_num [Int.dist_eq]
    simp [sd, he,-dist_zero_right] at hp hq hz
    by_cases e : z.snd = 0
    · have h := Int.pairwise_one_le_dist (show z.snd ≠ 1 by omega)
      linarith [abs_nonneg z.fst]
    · linarith [Int.pairwise_one_le_dist e,abs_nonneg z.fst]
  · intro x y hxy
    refine ⟨(x + y) / 2, fun h => hxy ?_, fun h => hxy ?_, ?_⟩
    · ext; have := congrArg NNReal.toReal h; simp at this; linarith
    · ext; have := congrArg NNReal.toReal h; simp at this; linarith
    · simp only [NNReal.dist_eq, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
      simp only [abs_eq_max_neg,max_def]
      grind
  · intro h
    obtain ⟨z, hz1, hz2⟩ := h 1 0 2 (by norm_num) (by simp [NNReal.dist_eq])
    simp only [NNReal.dist_eq, NNReal.coe_one, NNReal.coe_zero, sub_zero, zero_sub,
      abs_one, abs_neg, abs_of_nonneg (NNReal.coe_nonneg z)] at hz1 hz2
    rw [show (z : ℝ) = 1 by linarith] at hz2; norm_num at hz2
