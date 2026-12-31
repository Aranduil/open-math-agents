import OMAReductions.R_oeis_a024451_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_oeis_a024451_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro r n _ upper _ lower
  exact False.elim ((by decide : ¬ (1200 : ℕ) < 600) (lower.trans_le upper))
