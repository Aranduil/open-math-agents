import OMAReductions.R_Erdos101_erdos_101_R50

private lemma r50_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  simp [AffineMap.lineMap_apply_module]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R50.H1 := by
  intro S B _ A B₀ C P hΔ _ _ _ L₁ _ L₂ _ L₃ _ r₁ r₂ r₃ u₁ u₂ u₃ _ _ _ _ _ _ hP1 hP2 hP3
  set Δ := (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)
  let β : EuclideanSpace ℝ (Fin 2) → ℝ := fun Q =>
    ((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0)) / Δ
  let γ : EuclideanSpace ℝ (Fin 2) → ℝ := fun Q =>
    ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) / Δ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ : β P = u₁ * (1 - r₁) ∧ γ P = u₁ * r₁ ∧ β P = 1 - u₂ ∧
      γ P = u₂ * (1 - r₂) ∧ β P = u₃ * r₃ ∧ γ P = 1 - u₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      [rw [← hP1]; rw [← hP1]; rw [← hP2]; rw [← hP2]; rw [← hP3]; rw [← hP3]] <;>
      simp only [β, γ, r50_lineMap_coord] <;> field_simp <;> simp only [Δ] <;> ring
  refine ⟨by linear_combination h3 + h6 - h1 - h2, ?_, ?_, ?_⟩
  · linear_combination r₂ * (1 - r₃) * (h4 + h5 - h1 - h2) - r₂ * r₃ * (h1 + h2 - h5 - h6) -
      (1 - r₂) * (1 - r₃) * (h1 + h2 - h3 - h4)
  · linear_combination r₃ * (1 - r₁) * (h3 + h2 - h6 - h5) - r₃ * r₁ * (h1 - h3) -
      (1 - r₃) * (1 - r₁) * (h5 - h3)
  · linear_combination r₁ * (1 - r₂) * (h6 - h4 - h3 + h1) - r₁ * r₂ * (h4 - h6) -
      (1 - r₁) * (1 - r₂) * (h2 - h6)
