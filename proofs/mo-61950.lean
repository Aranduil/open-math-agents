import OMAStatements.S_mo_61950

theorem OMA.solution : type_of% @OMA.S_mo_61950.main := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ⟨AlgHom.id ℝ ℂ⟩⟩
  · intro h
    obtain ⟨r, hr⟩ := h Complex.I
    have him : (algebraMap ℝ ℂ r).im = Complex.I.im := congrArg Complex.im hr
    simp at him
  · refine ⟨fun f => ?_⟩
    have h1 : f Complex.I * f Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    nlinarith
