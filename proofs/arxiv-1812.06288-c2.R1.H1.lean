import OMAReductions.R_arxiv_1812_06288_c2_R1

open OMA.S_arxiv_1812_06288_c2

theorem OMA.solution : OMA.R_arxiv_1812_06288_c2_R1.H1 := by
  intro V _ G x y
  constructor
  · left
    simp
  · right; right
    simp
