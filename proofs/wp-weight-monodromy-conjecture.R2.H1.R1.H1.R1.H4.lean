import OMAReductions.R_wp_weight_monodromy_conjecture_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open OMA.S_wp_weight_monodromy_conjecture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Functor CategoryTheory.Functor.IsDenseSubsite Opposite
open scoped AlgebraicGeometry Padic TensorProduct

noncomputable section
namespace SiteIso

variable (X : Scheme.{0}) (e : X ≅ X)


def unit (U : X.ProEt) : U ≅ (siteRebase X e.symm).obj ((siteRebase X e).obj U) where
  hom := MorphismProperty.Over.homMk (𝟙 U.left) (by
    change 𝟙 U.left ≫ ((U.hom ≫ e.hom) ≫ e.inv) = U.hom
    simp)
  inv := MorphismProperty.Over.homMk (𝟙 U.left) (by
    change 𝟙 U.left ≫ U.hom = (U.hom ≫ e.hom) ≫ e.inv
    simp)
  hom_inv_id := by
    apply MorphismProperty.Over.Hom.ext
    exact Category.id_comp _
  inv_hom_id := by
    apply MorphismProperty.Over.Hom.ext
    exact Category.id_comp _

def siteEquiv : X.ProEt ≌ X.ProEt where
  functor := siteRebase X e
  inverse := siteRebase X e.symm
  unitIso := NatIso.ofComponents (unit X e) (by
    intro U V f
    apply MorphismProperty.Over.Hom.ext
    change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
    simp)
  counitIso := NatIso.ofComponents (fun U => (unit X e.symm U).symm) (by
    intro U V f
    apply MorphismProperty.Over.Hom.ext
    change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
    simp)
  functor_unitIso_comp U := by
    apply MorphismProperty.Over.Hom.ext
    exact Category.id_comp _

instance equivalent : (siteRebase X e).IsEquivalence :=
  (siteEquiv X e).isEquivalence_functor

lemma preserve {U : X.ProEt} {S : Sieve U} (h : S ∈ Scheme.ProEt.topology X U) :
    S.functorPushforward (siteRebase X e) ∈ Scheme.ProEt.topology X _ := by
  apply Functor.mem_restrictedTopology_iff.mp
  apply Precoverage.toGrothendieck_comap_le_restrictedTopology (Scheme.ProEt.precoverage X)
  unfold Scheme.ProEt.precoverage
  rw [← Precoverage.comap_comp]
  exact h

instance dense : (siteRebase X e).IsDenseSubsite (Scheme.ProEt.topology X)
    (Scheme.ProEt.topology X) where
  functorPushforward_mem_iff {U S} := by
    refine ⟨fun h => ?_, preserve X e⟩
    let E := siteEquiv X e
    have h' : (S.functorPushforward E.functor).functorPushforward E.inverse ∈
        Scheme.ProEt.topology X _ := preserve X e.symm h
    rw [← Sieve.pullback_functorPushforward_equivalence_eq E S]
    exact (Scheme.ProEt.topology X).pullback_stable (E.unit.app U) h'

abbrev P := (siteRebase X e).sheafPushforwardContinuous Ab.{1}
  (Scheme.ProEt.topology X) (Scheme.ProEt.topology X)

instance sheafEq : (P X e).IsEquivalence := by
  let E := siteEquiv X e
  let _ : E.inverse.IsDenseSubsite (Scheme.ProEt.topology X) (Scheme.ProEt.topology X) :=
    dense X e.symm
  exact (E.sheafCongr (Scheme.ProEt.topology X) (Scheme.ProEt.topology X) Ab.{1}).isEquivalence_inverse

instance sheafAdd : (P X e).Additive where
  map_add := by intros; rfl

abbrev J := Scheme.ProEt.topology X
abbrev T := ⊤_ X.ProEt

def ht : IsTerminal (T X) := terminalIsTerminal
def ht' : IsTerminal ((siteRebase X e).obj (T X)) :=
  IsTerminal.isTerminalObj (siteRebase X e) (T X) (ht X)

def a : ConstantIntegerSheaf X ≅ (P X e).obj (ConstantIntegerSheaf X) :=
  (equivCommuteConstant' (J X) Ab.{1} (J X) (siteRebase X e) (ht X) (ht' X e)).app
    (AddCommGrpCat.of (ULift.{1} ℤ))

variable (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

def b : (P X e).obj (IntegralCoefficient X ℓ) ≅ IntegralCoefficient X ℓ :=
  Iso.refl _

section

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {Z Q : C} (s : Z ⟶ F.obj Z) (t : F.obj Q ⟶ Q) (n : ℕ)

def transport : AddMonoid.End (Ext Z Q n) where
  toFun ξ := ((Ext.mk₀ s).comp (F.mapExtAddHom Z Q n ξ) (zero_add n)).comp
    (Ext.mk₀ t) (add_zero n)
  map_zero' := by rw [_root_.map_zero, Ext.comp_zero, Ext.zero_comp]
  map_add' ξ η := by rw [_root_.map_add, Ext.comp_add, Ext.add_comp]

theorem intertwine (r : Q ⟶ Q) (h : F.map r ≫ t = t ≫ r) (ξ : Ext Z Q n) :
    transport F s t n (ξ.comp (Ext.mk₀ r) (add_zero n)) =
      (transport F s t n ξ).comp (Ext.mk₀ r) (add_zero n) := by
  change ((Ext.mk₀ s).comp ((ξ.comp (Ext.mk₀ r) (add_zero n)).mapExactFunctor F)
    (zero_add n)).comp (Ext.mk₀ t) (add_zero n) =
    (((Ext.mk₀ s).comp (ξ.mapExactFunctor F) (zero_add n)).comp
      (Ext.mk₀ t) (add_zero n)).comp (Ext.mk₀ r) (add_zero n)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, h,
    Ext.comp_assoc_of_third_deg_zero]

end

def onH : AddMonoid.End (X.EllAdicCohomology ℓ i) :=
  transport (P X e) (a X e).hom (b X e ℓ).hom i

theorem induced : IsCohomologyPullback X ℓ i e (onH X e ℓ i) := by
  refine ⟨dense X e, sheafEq X e, sheafAdd X e,
    inferInstanceAs (PreservesFiniteLimits (P X e)),
    inferInstanceAs (PreservesFiniteColimits (P X e)),
    T X, ht X, ht' X e, b X e ℓ, ?_, ?_⟩
  · intro U s x
    rfl
  · intro ξ
    rfl

theorem linear (S : ℤ_[ℓ] →+* AddMonoid.End (X.EllAdicCohomology ℓ i))
    (hs : IsCohomologyScalarAction X ℓ i S) (r : ℤ_[ℓ]) (ξ : X.EllAdicCohomology ℓ i) :
    onH X e ℓ i (S r ξ) = S r (onH X e ℓ i ξ) := by
  obtain ⟨m, hm, h⟩ := hs r
  have hcomm : (P X e).map m ≫ (b X e ℓ).hom = (b X e ℓ).hom ≫ m := by
    ext U s
    let z : ULift.{1} C(U.unop.left, ℤ_[ℓ]) := s
    let W := (siteRebase X e).obj U.unop
    change (m.hom.app (op W) z : ULift.{1} C(U.unop.left, ℤ_[ℓ])) =
      (m.hom.app (op U.unop) z : ULift.{1} C(U.unop.left, ℤ_[ℓ]))
    apply ULift.ext
    apply ContinuousMap.ext
    intro x
    exact (hm W z x).trans (hm U.unop z x).symm
  rw [h, h]
  exact intertwine (P X e) (a X e).hom (b X e ℓ).hom i m hcomm ξ

end SiteIso
end

theorem OMA.solution : OMA.R_wp_weight_monodromy_conjecture_R2_H1_R1_H1_R1.H4 := by
  intro Y e ℓ i _
  exact ⟨SiteIso.onH Y e ℓ i, SiteIso.induced Y e ℓ i, SiteIso.linear Y e ℓ i⟩
