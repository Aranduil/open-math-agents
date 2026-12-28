import OMAStatements.S_arxiv_1901_08393

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_08393.main := by
  intro E _ _ e l t x d c C hc _ hs he ⟨w, hw, hl⟩ hd hx hg
  have k : e (x - d) (x - d) = l x - l d := by simp [hs d x, hx, hg d hd]
  have h := he (x - d)
  have : 0 < l d := by linarith [(he d).1, hg d hd, mul_pos hc (pow_pos (norm_pos_iff.2 fun h : d = 0 => hl (by rw [← hg w hw, h]; simp)) 2)]
  unfold OMA.S_arxiv_1901_08393.capacity
  refine ⟨by positivity, by gcongr; linarith [mul_nonneg hc.le (sq_nonneg ‖x - d‖)], by rw [k]; field_simp, h⟩
