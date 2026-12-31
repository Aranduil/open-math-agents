import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The initial bounds alone exclude this case. -/

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p _ _ hi lo
  exact (not_le_of_gt (by decide : (1200 : ℕ) < 4111) (lo.trans hi)).elim
