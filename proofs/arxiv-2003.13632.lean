import OMAStatements.S_arxiv_2003_13632

open Filter Topology OMA.S_arxiv_2003_13632

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13632.main := by
  have hE : Tendsto (fun t : ℝ => t⁻¹ * (Real.exp t - 1)) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
    simpa [Real.exp_zero, smul_eq_mul] using this
  have hA : Tendsto (fun t : ℝ => t⁻¹ * Real.arctan t) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_arctan 0).tendsto_slope_zero_right
    simpa [Real.arctan_zero, smul_eq_mul] using this
  have hpos : ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c := self_mem_nhdsWithin
  have hu0 : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (𝓝 0) (𝓝 (Real.sqrt (Real.exp 0 - 1))) :=
      ((Real.continuous_exp.sub continuous_const).sqrt).tendsto 0
    simp only [Real.exp_zero, sub_self, Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hu0, ?_⟩
    filter_upwards [hpos] with c hc
    exact Real.sqrt_pos.mpr (by linarith [Real.add_one_lt_exp hc.ne'])
  have hr : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1) / Real.sqrt c) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun c : ℝ => Real.sqrt (c⁻¹ * (Real.exp c - 1))) (𝓝[>] 0) (𝓝 1) := by
      simpa using hE.sqrt
    refine h1.congr' ?_
    filter_upwards [hpos] with c hc
    rw [← Real.sqrt_div' _ hc.le, div_eq_inv_mul]
  have hexp : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c)) (𝓝 0) (𝓝 (Real.sqrt (Real.exp 0))) :=
      (Real.continuous_exp.sqrt).tendsto 0
    simp only [Real.exp_zero, Real.sqrt_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  constructor
  · have h := (hA.comp hu).mul hr
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [hpos] with c hc
    have hu' : 0 < Real.sqrt (Real.exp c - 1) :=
      Real.sqrt_pos.mpr (by linarith [Real.add_one_lt_exp hc.ne'])
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    simp only [Function.comp, baseAngle]
    field_simp
  · have h := hr.mul (hu0.add hexp)
    rw [zero_add, one_mul] at h
    refine h.congr' ?_
    filter_upwards [hpos] with c hc
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    simp only [slitLength]
    field_simp
