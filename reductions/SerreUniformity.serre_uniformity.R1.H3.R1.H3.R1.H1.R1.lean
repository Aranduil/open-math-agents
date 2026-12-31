import OMAReductions.R_SerreUniformity_serre_uniformity_R1_H3_R1_H3_R1

-- Reduction SerreUniformity.serre_uniformity.R1.H3.R1.H3.R1.H1.R1 of step SerreUniformity.serre_uniformity.R1.H3.R1.H3.R1.H1
-- Credit: @adavidzh


namespace OMA.R_SerreUniformity_serre_uniformity_R1_H3_R1_H3_R1_H1_R1

open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Nonempty (WeierstrassCurve ℚ) → 0 < E.Δ → E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
      ¬ ∃ L₁ L₂ : AddSubgroup (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        L₁ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        L₂ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        Nat.card L₁ = p ∧ Nat.card L₂ = p ∧ L₁ ⊓ L₂ = ⊥ ∧
        (∃ σ₀ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ₀.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ₀.toAlgHom) = L₁) ∧
        (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂) ∨
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁)) ∧
        (∀ σ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁) →
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom) = L₁) →
          L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) (σ * τ).toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) (σ * τ).toAlgHom) = L₂)

/-- Second half. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ Nonempty (WeierstrassCurve ℚ) → 0 < E.Δ → E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
      ¬ ∃ L₁ L₂ : AddSubgroup (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        L₁ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        L₂ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        Nat.card L₁ = p ∧ Nat.card L₂ = p ∧ L₁ ⊓ L₂ = ⊥ ∧
        (∃ σ₀ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ₀.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ₀.toAlgHom) = L₁) ∧
        (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂) ∨
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁)) ∧
        (∀ σ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁) →
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom) = L₁) →
          L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) (σ * τ).toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) (σ * τ).toAlgHom) = L₂)

theorem main : H1 → H2 →
    OMA.R_SerreUniformity_serre_uniformity_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro E _inst1
  by_cases hc : Nonempty (WeierstrassCurve ℚ)
  · exact @h1 E _inst1 hc
  · exact @h2 E _inst1 hc

end OMA.R_SerreUniformity_serre_uniformity_R1_H3_R1_H3_R1_H1_R1
