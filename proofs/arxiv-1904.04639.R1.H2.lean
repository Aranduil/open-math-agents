import OMAReductions.R_arxiv_1904_04639_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_arxiv_1904_04639_R1.H2 := by
  unfold OMA.R_arxiv_1904_04639_R1.H2
  intro G _ hEmpty
  exfalso
  exact hEmpty ⟨1⟩
