import OMAStatements.S_mo_171478

/-! The zero operator on the real line is bounded and monotone. The radius itself violates the coercivity condition at level one, as in the previous proof.
Based on the earlier proof in the Left to Solve repository. -/
theorem OMA.solution : type_of% @OMA.S_mo_171478.main := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, fun _ => 0,
    fun _ => ⟨0, by simp⟩, continuous_const, by simp, ?_, fun h => ?_⟩
  · intro h
    obtain ⟨R, h⟩ := h 1
    have := h R (le_abs_self R)
    norm_num at this
  · obtain ⟨_, h⟩ := h 1
    exact zero_ne_one h
