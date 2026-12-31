import OMAReductions.R_arxiv_2509_20144_c2_R1

theorem OMA.solution : OMA.R_arxiv_2509_20144_c2_R1.H2 := by
  intro K _ _ _ h
  exact False.elim (h ⟨0⟩)
