import OMAStatements.S_mo_314180

theorem OMA.solution : type_of% @OMA.S_mo_314180.main := by
  rintro ⟨f, hf, h⟩
  refine not_tendsto_nhds_of_tendsto_atTop (Filter.tendsto_atTop_mono' _ ((Filter.eventually_ge_atTop 1).mono fun n hn => ?_)
    tendsto_natCast_atTop_atTop) _ ((hf.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat)
  have := h n 1 (by omega) isCoprime_one_right
  push_cast at this
  simp only [Function.comp_apply, this]
  exact Real.le_sqrt_of_sq_le (by linarith)
