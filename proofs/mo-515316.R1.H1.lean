import OMAReductions.R_mo_515316_R1

theorem OMA.solution : OMA.R_mo_515316_R1.H1 := by
  intro a b ⟨ha, _hb, hind⟩ hab
  subst hab
  have h := hind 1 (-1) (by
    have hq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    simp [hq])
  omega
