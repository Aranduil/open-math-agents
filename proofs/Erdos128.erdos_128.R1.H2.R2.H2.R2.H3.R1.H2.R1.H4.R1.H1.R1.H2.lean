import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- The three-color case requires at least twelve vertices. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro V _ G c hempty
  dsimp only
  intro _ _ _ hn
  exact (hempty (Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 12) hn))).elim
