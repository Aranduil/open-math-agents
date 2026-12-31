import OMAReductions.R_Homogeneous_countablyMonolithicSpace_card_lt_R2_H2_R1

theorem OMA.solution :
    OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R2_H2_R1.H2 := by
  intro X _ hne hcard
  have : IsEmpty X := not_nonempty_iff.mp hne
  exact (hcard (by rw [Cardinal.mk_eq_zero]; exact zero_le)).elim
