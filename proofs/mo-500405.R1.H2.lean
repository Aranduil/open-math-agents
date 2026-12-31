import OMAReductions.R_mo_500405_R1

theorem OMA.solution : OMA.R_mo_500405_R1.H2 := by
  intro k ⟨hk1, hk2, _hev, hdvd⟩
  have hk_eq : k = 2 := by omega
  subst hk_eq
  rw [bernoulli_two] at hdvd
  norm_num at hdvd
