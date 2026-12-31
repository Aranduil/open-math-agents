import OMAReductions.R_arxiv_1812_04133_R1_H1_R1
import Mathlib

/-!
# The first lift at p ≥ 5
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

A single good prime q congruent to 1+p modulo p² suffices for H1,
via the Tate module and the determinant of Frobenius. H2 is a result
on abstract groups. H3 translates the two conventions for a full image.
-/
namespace OMA.R_arxiv_1812_04133_R1_H1_R1_H3_R1
open OMA.S_arxiv_1812_04133 Matrix
open scoped Classical MatrixGroups

/-- The two finite levels of one integral representation, with a single
prescribed determinant. No surjectivity hypothesis is needed. -/
def H1 : Prop :=
  ∀ (E : RationalCurve) (p : ℕ), p.Prime →
    ∃ ρ : (Closure ≃ₐ[ℚ] Closure) →* GL (Fin 2) (ZMod (p^2)),
      (∃ σ, (ρ σ).val.det = 1 + (p : ZMod (p^2))) ∧
      (∃ b : (Fin 2 → ZMod p) →+ GeometricPoint E,
        (Function.Injective b ∧ ∀ P, p • P = 0 → P ∈ b.range) ∧
        ∀ (σ : Closure ≃ₐ[ℚ] Closure) v,
          WeierstrassCurve.Affine.Point.map (W' := E.val.toAffine) σ.toAlgHom (b v) =
            b ((GeneralLinearGroup.map
              (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) (ρ σ)).val *ᵥ v)) ∧
      ∃ b : (Fin 2 → ZMod (p^2)) →+ GeometricPoint E,
        (Function.Injective b ∧ ∀ P, p^2 • P = 0 → P ∈ b.range) ∧
        ∀ (σ : Closure ≃ₐ[ℚ] Closure) v,
          WeierstrassCurve.Affine.Point.map (W' := E.val.toAffine) σ.toAlgHom (b v) =
            b ((ρ σ).val *ᵥ v)

/-- An abstract criterion using a single determinant in the principal units. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (p : ℕ), p.Prime → 5 ≤ p →
    ∀ ρ : G →* GL (Fin 2) (ZMod (p^2)),
      Function.Surjective ((GeneralLinearGroup.map
        (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))).comp ρ) →
      (∃ σ, (ρ σ).val.det = 1 + (p : ZMod (p^2))) → Function.Surjective ρ

/-- The matrix test in any torsion coordinates and at any modulus. -/
def H3 : Prop :=
  ∀ (E : RationalCurve) (m : ℕ) (b : (Fin 2 → ZMod m) →+ GeometricPoint E),
    (Function.Injective b ∧ ∀ P, m • P = 0 → P ∈ b.range) →
    ∀ r : (Closure ≃ₐ[ℚ] Closure) → GL (Fin 2) (ZMod m),
      (∀ (σ : Closure ≃ₐ[ℚ] Closure) v,
        WeierstrassCurve.Affine.Point.map (W' := E.val.toAffine) σ.toAlgHom (b v) =
          b ((r σ).val *ᵥ v)) → (ModSurjective E m ↔ Function.Surjective r)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1812_04133_R1_H1_R1.H3 := by
  intro arithmetic group matrices E p hp bound full
  obtain ⟨ρ,det,⟨b,i,e⟩,c,j,f⟩ := arithmetic E p hp
  apply (matrices E (p^2) c j ρ f).mpr
  apply group _ p hp bound ρ _ det
  exact (matrices E p b i
    ((GeneralLinearGroup.map
      (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))).comp ρ) e).mp full

end OMA.R_arxiv_1812_04133_R1_H1_R1_H3_R1
