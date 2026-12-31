import OMAStatements.S_arxiv_2607_17210

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17210.main := by
  intro V _ _ R α E X Y hX hY hXY
  have hYX : inner ℝ Y X = 0 := by rw [real_inner_comm]; exact hXY
  simp only [OMA.S_arxiv_2607_17210.directionalCurvature, inner_add_left, inner_sub_left, inner_smul_left, hX, hY, hYX]
  simp only [RCLike.conj_to_real]
  rw [real_inner_comm X E]
  ring
