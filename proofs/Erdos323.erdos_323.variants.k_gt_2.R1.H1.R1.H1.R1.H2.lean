import OMAReductions.R_Erdos323_erdos_323_variants_k_gt_2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- An index greater than 152 cannot meet the small-index condition. -/

theorem OMA.solution : OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1_H1_R1_H1_R1.H2 := by
  intro k hlo _ hsmall
  omega
