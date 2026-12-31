import OMAStatements.S_mo_291727

theorem OMA.solution : type_of% @OMA.S_mo_291727.main := by
  intro P Zp Z R h1 h2 hZ hR hprod hlim x c
  have hc : ∀ p, c p = (Zp p 2)⁻¹ := fun p => by simp [c, x, div_eq_mul_inv, h1 p]
  have hP : HasProd c (Z 2)⁻¹ := funext hc ▸ hprod.inv₀ hZ
  rw [hP.tprod_eq, ← div_eq_mul_inv]
  refine ⟨hP, rfl, by simpa [mul_div_assoc] using hlim.div_const (Z 2), fun p => ?_⟩
  simp only [hc, x]
  rw [eq_div_iff (h2 p), inv_mul_cancel₀ (h2 p), eq_comm]
