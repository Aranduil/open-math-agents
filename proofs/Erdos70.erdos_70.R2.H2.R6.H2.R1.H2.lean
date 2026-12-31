import OMAReductions.R_Erdos70_erdos_70_R2_H2_R6_H2_R1

/-!
Vacuous proof of Erdos70.erdos_70.R2.H2.R6.H2.R1.H2:
the hypothesis supplies an ordinal beta while assuming not Nonempty Ordinal.
-/

theorem OMA.solution :
    OMA.R_Erdos70_erdos_70_R2_H2_R6_H2_R1.H2 := by
  intro β _ hne
  exact (hne ⟨β⟩).elim
