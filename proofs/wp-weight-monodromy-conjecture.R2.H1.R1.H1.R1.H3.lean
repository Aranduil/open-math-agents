import OMAReductions.R_wp_weight_monodromy_conjecture_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open OMA.S_wp_weight_monodromy_conjecture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Functor CategoryTheory.Functor.IsDenseSubsite Opposite
open scoped AlgebraicGeometry Padic TensorProduct

noncomputable section
namespace FieldAut

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ FieldSpec K)

def base (σ : Galois K) : FieldSpec (AlgebraicClosure K) ⟶ FieldSpec (AlgebraicClosure K) :=
  Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)

theorem fixed (σ : Galois K) : base σ ≫ geometricMap K = geometricMap K := by
  unfold base geometricMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext (fun x => σ.commutes x)

theorem base_mul (σ τ : Galois K) : base (σ * τ) = base σ ≫ base τ := by
  unfold base
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem base_one : base (1 : Galois K) = 𝟙 _ := by
  exact Spec.map_id _

def arrow (σ : Galois K) : GeometricFiber f ⟶ GeometricFiber f :=
  pullback.lift (pullback.fst f (geometricMap K))
    (pullback.snd f (geometricMap K) ≫ base σ)
    (by rw [Category.assoc, fixed, pullback.condition])

theorem arrow_snd (σ : Galois K) : arrow f σ ≫ pullback.snd f (geometricMap K) =
    pullback.snd f (geometricMap K) ≫ base σ := pullback.lift_snd _ _ _

theorem arrow_fst (σ : Galois K) : arrow f σ ≫ pullback.fst f (geometricMap K) =
    pullback.fst f (geometricMap K) := pullback.lift_fst _ _ _

theorem arrow_mul (σ τ : Galois K) : arrow f (σ * τ) = arrow f σ ≫ arrow f τ := by
  apply pullback.hom_ext
  · rw [Category.assoc, arrow_fst, arrow_fst, arrow_fst]
  · rw [Category.assoc, arrow_snd, arrow_snd, ← Category.assoc, arrow_snd, base_mul, Category.assoc]

theorem arrow_one : arrow f (1 : Galois K) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [arrow_fst, Category.id_comp]
  · rw [arrow_snd,base_one,Category.comp_id,Category.id_comp]

def lift (σ : Galois K) : GeometricFiber f ≅ GeometricFiber f where
  hom := arrow f σ
  inv := arrow f σ⁻¹
  hom_inv_id := by rw [← arrow_mul, mul_inv_cancel, arrow_one]
  inv_hom_id := by rw [← arrow_mul, inv_mul_cancel, arrow_one]

theorem existsUniqueLift (σ : Galois K) :
    ∃! e : GeometricFiber f ≅ GeometricFiber f, IsGeometricAutomorphism f σ e := by
  refine ⟨lift f σ, ⟨arrow_fst f σ, arrow_snd f σ⟩, ?_⟩
  intro e he
  exact Iso.ext (pullback.hom_ext (he.1.trans (arrow_fst f σ).symm) (he.2.trans (arrow_snd f σ).symm))

end FieldAut
end

theorem OMA.solution : OMA.R_wp_weight_monodromy_conjecture_R2_H1_R1_H1_R1.H3 := by
  intro K _ X f σ
  exact FieldAut.existsUniqueLift f σ
