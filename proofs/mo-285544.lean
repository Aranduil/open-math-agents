import OMAStatements.S_mo_285544

/-! Compare the identity and a triangular shear and rule out diagonal scaling at a zero entry.
Based on the earlier proof in the Left to Solve repository. -/
theorem OMA.solution : type_of% @OMA.S_mo_285544.main := by
  intro h
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  obtain ⟨l,m,H⟩ := h 2 1 N (by simp) (by simp [N, Matrix.det_fin_two])
    (by norm_num [Fin.forall_fin_two, N, Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two])
  rcases H with H | H <;> simpa [N] using H 0 1
