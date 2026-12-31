import OMAReductions.R_arxiv_1812_06288_c2_R1

open OMA.S_arxiv_1812_06288_c2

theorem OMA.solution : OMA.R_arxiv_1812_06288_c2_R1.H2 := by
  intro V _ G x y
  ext z
  simp only [line, Set.mem_ofPred_eq]
  rw [SimpleGraph.dist_comm (u := z) (v := x),
      SimpleGraph.dist_comm (u := x) (v := y),
      SimpleGraph.dist_comm (u := z) (v := y),
      SimpleGraph.dist_comm (u := x) (v := z)]
  constructor
  · rintro (h | h | h)
    · right; right; linarith
    · right; left; linarith
    · left; linarith
  · rintro (h | h | h)
    · right; right; linarith
    · right; left; linarith
    · left; linarith
