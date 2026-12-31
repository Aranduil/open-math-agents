import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2.H2 := by
  intro B n
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm, and_assoc]
