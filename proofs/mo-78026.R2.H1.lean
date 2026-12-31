import OMAReductions.R_mo_78026_R2

-- Credit: @GusEllerm

open OMA.S_mo_78026

theorem OMA.solution : OMA.R_mo_78026_R2.H1 := by
  intro M _ _ _ _ _ _ g F hiso p v w hvw
  by_contra hne
  have hsub : v - w ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < g.inner p (v - w) (v - w) := g.pos p (v - w) hsub
  have hzero : mfderiv I₂ I₄ F p (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have hinner : g.inner p (v - w) (v - w) = 0 := by
    rw [← hiso p (v - w) (v - w), hzero]
    change inner ℝ (0 : Space) (0 : Space) = 0
    exact inner_zero_left (0 : Space)
  linarith
