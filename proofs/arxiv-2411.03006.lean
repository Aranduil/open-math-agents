import OMAStatements.S_arxiv_2411_03006

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_03006.main := by
  rintro d P Q R - - - rfl c - ⟨xP, hP, xQ, hQ, rfl⟩ hm hu
  have mP : IsMaxOn c P xP := fun z hz => by simpa using hm (Set.add_mem_add hz hQ)
  have mQ : IsMaxOn c Q xQ := fun z hz => by simpa using hm (Set.add_mem_add hP hz)
  refine ⟨xP, hP, xQ, hQ, mP, mQ, fun z hz h => add_right_cancel (hu _ (Set.add_mem_add hz hQ) fun w hw => (le_trans (hm hw) (by simpa using h hP) : c w ≤ _)), fun z hz h => add_left_cancel (hu _ (Set.add_mem_add hP hz) fun w hw => (le_trans (hm hw) (by simpa using h hQ) : c w ≤ _)), by simp⟩
