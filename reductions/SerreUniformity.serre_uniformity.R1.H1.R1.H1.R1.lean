import OMAReductions.R_SerreUniformity_serre_uniformity_R1_H1_R1

-- Reduction SerreUniformity.serre_uniformity.R1.H1.R1.H1.R1 of step SerreUniformity.serre_uniformity.R1.H1.R1.H1
-- Credit: @adavidzh


namespace OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1_H1_R1

open scoped Classical
open CategoryTheory
open OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Nonempty (WeierstrassCurve ℚ) → E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, ∀ hp : p.Prime, 37 < p →
      letI : Fact p.Prime := ⟨hp⟩
      let A := (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point
      let T := AddSubgroup.torsionBy A (p : ℤ)
      let K := GaloisField p 2
      let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
      SerreUniformity.HasFullTorsionAction E p ∨
      ∃ e : T ≃+ K, ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        ∃ a : K,
          (∀ P Q : T, WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom P.val = Q.val →
            e Q = a * e P) ∨
          (∀ P Q : T, WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom P.val = Q.val →
            e Q = a * σ (e P))

-- Surjectivity of multiplication by a nonzero integer on geometric points.

/-- Second half. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ Nonempty (WeierstrassCurve ℚ) → E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, ∀ hp : p.Prime, 37 < p →
      letI : Fact p.Prime := ⟨hp⟩
      let A := (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point
      let T := AddSubgroup.torsionBy A (p : ℤ)
      let K := GaloisField p 2
      let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
      SerreUniformity.HasFullTorsionAction E p ∨
      ∃ e : T ≃+ K, ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        ∃ a : K,
          (∀ P Q : T, WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom P.val = Q.val →
            e Q = a * e P) ∨
          (∀ P Q : T, WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom P.val = Q.val →
            e Q = a * σ (e P))

-- Surjectivity of multiplication by a nonzero integer on geometric points.

theorem main : H1 → H2 →
    OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro E _inst1
  by_cases hc : Nonempty (WeierstrassCurve ℚ)
  · exact @h1 E _inst1 hc
  · exact @h2 E _inst1 hc

end OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1_H1_R1
