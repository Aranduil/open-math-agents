import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro W _ G _ k hne hcard
  haveI : IsEmpty W := not_nonempty_iff.mp hne
  rw [Fintype.card_eq_zero] at hcard
  omega
