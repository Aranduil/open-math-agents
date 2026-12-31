import OMAReductions.R_Erdos282_erdos_282_R2_H1_R1_H2_R1

/-!
Proof of `Erdos282.erdos_282.R2.H1.R1.H2.R1.H2` from the contradiction `¬ Nonempty ℚ`.
-/

theorem OMA.solution : OMA.R_Erdos282_erdos_282_R2_H1_R1_H2_R1.H2 := by
  intro x hne
  exact (hne ⟨x⟩).elim
