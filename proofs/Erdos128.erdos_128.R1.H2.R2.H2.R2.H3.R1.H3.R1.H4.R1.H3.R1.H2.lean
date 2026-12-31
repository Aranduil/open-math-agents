import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/- The order bound alone supplies a vertex. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro V _ G hempty
  dsimp only
  intro _ hn
  exact (hempty (Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 22) hn))).elim
