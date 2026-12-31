import OMAReductions.R_mo_304687_R1

open OMA.S_mo_304687

theorem OMA.solution : OMA.R_mo_304687_R1.H1 := by
  intro X hX
  refine ⟨(1 : ℚ) / 2, ?_⟩
  unfold fractions
  rw [Finset.mem_biUnion]
  refine ⟨2, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by norm_num, ?_⟩, Nat.prime_two⟩
    exact Nat.le_floor (by norm_num; linarith)
  · rw [Finset.mem_image]
    refine ⟨1, by simp, by norm_num⟩
