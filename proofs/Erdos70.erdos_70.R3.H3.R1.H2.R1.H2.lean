import OMAReductions.R_Erdos70_erdos_70_R3_H3_R1_H2_R1

/-!
Proof of `Erdos70.erdos_70.R3.H3.R1.H2.R1.H2` from the contradiction `¬ Nonempty (Ordinal.{0})`.
-/

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R3_H3_R1_H2_R1.H2 := by
  intro β hne
  exact (hne ⟨β⟩).elim
