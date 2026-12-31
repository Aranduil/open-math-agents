import OMAReductions.R_g_planted_clique_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_g_planted_clique_R1.H1 := by
  unfold OMA.R_g_planted_clique_R1.H1
  intro δ hneg hpos
  exfalso
  first | omega | linarith | simp_all | decide | norm_num
