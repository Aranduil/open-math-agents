import OMAReductions.R_maximum_seven_qubit_distance_two_code_R1

-- Step maximum-seven-qubit-distance-two-code.R1.H3: hypothesis H3 of reduction maximum-seven-qubit-distance-two-code.R1
-- Credit: @huurou
-- H3 := ∀ P : CodeOp, P * P = P → P.trace = 25 → P.rank = 25

theorem OMA.solution : OMA.R_maximum_seven_qubit_distance_two_code_R1.H3 := by
  intro P hP htr
  have hproj : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin :=
    (LinearMap.isProj_range_iff_isIdempotentElem P.mulVecLin).mpr <| by
      change P.mulVecLin.comp P.mulVecLin = P.mulVecLin
      rw [← Matrix.mulVecLin_mul, hP]
  have htr_rank : P.trace = (P.rank : ℂ) := by
    rw [Matrix.rank]
    exact (Matrix.trace_toLin'_eq P).symm.trans hproj.trace
  exact_mod_cast htr_rank.symm.trans htr
