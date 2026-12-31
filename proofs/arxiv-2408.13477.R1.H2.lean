import OMAReductions.R_arxiv_2408_13477_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_arxiv_2408_13477_R1.H2 := by
  unfold OMA.R_arxiv_2408_13477_R1.H2
  intro K _ _ f hEmpty
  exfalso
  exact hEmpty ⟨0⟩
