import OMAReductions.R_mo_152889_c2_R1

open OMA.S_mo_152889_c2

theorem OMA.solution : OMA.R_mo_152889_c2_R1.H1 := by
  intro R _ q
  exact ⟨LinearEquiv.refl R (Fin 3 → R), fun v => rfl⟩
