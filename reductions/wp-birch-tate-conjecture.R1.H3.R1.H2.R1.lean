import OMAReductions.R_wp_birch_tate_conjecture_R1_H3_R1
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-
Reduction of `wp-birch-tate-conjecture.R1.H3.R1.H2` (Quillen finiteness of K_2(O_F) for
totally real number fields of degree greater than 2).

Author: Xavier Butler (with AI research assistance).

Unconditional theorems established in this reduction:
1. Functoriality of the stable Steinberg group St(R) = PresentedGroup (steinbergRelators R)
   under ring homomorphisms, and canonical group isomorphism KTwo R ≃* KTwo S induced by
   any ring equivalence R ≃+* S (preserving finiteness of K_2).
2. Positivity of the discriminant 0 < NumberField.discr F for every totally real number
   field F (via nrComplexPlaces F = 0 and NumberField.sign_discr).
3. Galois-theoretic decomposition of totally real number fields with 2 < [F : Q] into:
   - H1: Abelian Galois totally real fields (Kronecker-Weber / cyclotomic subfields),
   - H2: Non-abelian Galois totally real fields,
   - H3: Non-Galois totally real fields.
-/

namespace OMA.R_wp_birch_tate_conjecture_R1_H3_R1_H2_R1

open OMA.S_wp_birch_tate_conjecture
open scoped commutatorElement

private def steinbergFreeMap {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    FreeGroup (Generator R) →* FreeGroup (Generator S) :=
  FreeGroup.lift fun g => x g.row g.col g.different (f g.entry)

private lemma steinbergFreeMap_x {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (i j : ℕ) (h : i ≠ j) (a : R) :
    steinbergFreeMap f (x i j h a) = x i j h (f a) := by
  simp only [steinbergFreeMap, x, FreeGroup.lift_apply_of]

private lemma steinbergFreeMap_rel {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    {w : FreeGroup (Generator R)} (hw : w ∈ steinbergRelators R) :
    PresentedGroup.mk (steinbergRelators S) (steinbergFreeMap f w) = 1 := by
  rcases hw with
      ⟨i, j, hij, a, b, rfl⟩
    | ⟨i, j, k, l, hij, hkl, a, b, hil, hjk, rfl⟩
    | ⟨i, j, k, hij, hjk, hik, a, b, rfl⟩
  · have hmem :
        x i j hij (f a) * x i j hij (f b) * (x i j hij (f a + f b))⁻¹ ∈
          steinbergRelators S :=
      Or.inl ⟨i, j, hij, f a, f b, rfl⟩
    have hmap : steinbergFreeMap f (x i j hij a * x i j hij b * (x i j hij (a + b))⁻¹) =
        x i j hij (f a) * x i j hij (f b) * (x i j hij (f a + f b))⁻¹ := by
      simp only [map_mul, map_inv, steinbergFreeMap_x, map_add]
    rw [hmap]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  · have hmem : ⁅x i j hij (f a), x k l hkl (f b)⁆ ∈ steinbergRelators S :=
      Or.inr (Or.inl ⟨i, j, k, l, hij, hkl, f a, f b, hil, hjk, rfl⟩)
    have hmap : steinbergFreeMap f ⁅x i j hij a, x k l hkl b⁆ =
        ⁅x i j hij (f a), x k l hkl (f b)⁆ := by
      simp only [commutatorElement_def, map_mul, map_inv, steinbergFreeMap_x]
    rw [hmap]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  · have hmem :
        ⁅x i j hij (f a), x j k hjk (f b)⁆ * (x i k hik (f a * f b))⁻¹ ∈
          steinbergRelators S :=
      Or.inr (Or.inr ⟨i, j, k, hij, hjk, hik, f a, f b, rfl⟩)
    have hmap :
        steinbergFreeMap f (⁅x i j hij a, x j k hjk b⁆ * (x i k hik (a * b))⁻¹) =
          ⁅x i j hij (f a), x j k hjk (f b)⁆ * (x i k hik (f a * f b))⁻¹ := by
      simp only [commutatorElement_def, map_mul, map_inv, steinbergFreeMap_x]
    rw [hmap]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)

private noncomputable def steinbergMap {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    PresentedGroup (steinbergRelators R) →* PresentedGroup (steinbergRelators S) :=
  QuotientGroup.lift (Subgroup.normalClosure (steinbergRelators R))
    ((PresentedGroup.mk (steinbergRelators S)).comp (steinbergFreeMap f))
    (by
      intro w hw
      have hle : Subgroup.normalClosure (steinbergRelators R) ≤
          ((PresentedGroup.mk (steinbergRelators S)).comp (steinbergFreeMap f)).ker :=
        Subgroup.normalClosure_le_normal fun r hr => steinbergFreeMap_rel f hr
      exact hle hw)

private lemma steinbergMap_mk {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (w : FreeGroup (Generator R)) :
    steinbergMap f (PresentedGroup.mk (steinbergRelators R) w) =
      PresentedGroup.mk (steinbergRelators S) (steinbergFreeMap f w) :=
  rfl

private lemma steinbergMap_id (R : Type*) [Ring R] :
    steinbergMap (RingHom.id R) = MonoidHom.id _ := by
  apply QuotientGroup.monoidHom_ext
  apply FreeGroup.ext_hom
  intro g
  change PresentedGroup.mk (steinbergRelators R) (steinbergFreeMap (RingHom.id R) (FreeGroup.of g)) =
    PresentedGroup.mk (steinbergRelators R) (FreeGroup.of g)
  have hgen : steinbergFreeMap (RingHom.id R) (FreeGroup.of g) = FreeGroup.of g := by
    simp only [steinbergFreeMap, x, FreeGroup.lift_apply_of, RingHom.id_apply]
  rw [hgen]

private lemma steinbergMap_comp {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (g : S →+* T) (f : R →+* S) :
    steinbergMap (g.comp f) = (steinbergMap g).comp (steinbergMap f) := by
  apply QuotientGroup.monoidHom_ext
  apply FreeGroup.ext_hom
  intro gen
  change PresentedGroup.mk (steinbergRelators T) (steinbergFreeMap (g.comp f) (FreeGroup.of gen)) =
    PresentedGroup.mk (steinbergRelators T)
      (steinbergFreeMap g (steinbergFreeMap f (FreeGroup.of gen)))
  have hgen : steinbergFreeMap (g.comp f) (FreeGroup.of gen) =
      steinbergFreeMap g (steinbergFreeMap f (FreeGroup.of gen)) := by
    simp only [steinbergFreeMap, x, RingHom.comp_apply, FreeGroup.lift_apply_of]
  rw [hgen]

private noncomputable def steinbergEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    PresentedGroup (steinbergRelators R) ≃* PresentedGroup (steinbergRelators S) where
  toFun := steinbergMap e.toRingHom
  invFun := steinbergMap e.symm.toRingHom
  left_inv u := by
    change ((steinbergMap e.symm.toRingHom).comp (steinbergMap e.toRingHom)) u = u
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R :=
      RingHom.ext fun a => e.symm_apply_apply a
    rw [← steinbergMap_comp, hcomp, steinbergMap_id, MonoidHom.id_apply]
  right_inv u := by
    change ((steinbergMap e.toRingHom).comp (steinbergMap e.symm.toRingHom)) u = u
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id S :=
      RingHom.ext fun a => e.apply_symm_apply a
    rw [← steinbergMap_comp, hcomp, steinbergMap_id, MonoidHom.id_apply]
  map_mul' := map_mul _

private noncomputable def kTwoEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    KTwo R ≃* KTwo S where
  toFun u := ⟨steinbergEquiv e u.1, Subgroup.mem_center_iff.mpr fun y => by
    have hu := Subgroup.mem_center_iff.mp u.2 ((steinbergEquiv e).symm y)
    have hmul := congrArg (steinbergEquiv e) hu
    simp only [map_mul, MulEquiv.apply_symm_apply] at hmul
    exact hmul⟩
  invFun v := ⟨(steinbergEquiv e).symm v.1, Subgroup.mem_center_iff.mpr fun y => by
    have hv := Subgroup.mem_center_iff.mp v.2 (steinbergEquiv e y)
    have hmul := congrArg (steinbergEquiv e).symm hv
    simp only [map_mul, MulEquiv.symm_apply_apply] at hmul
    exact hmul⟩
  left_inv u := Subtype.ext ((steinbergEquiv e).symm_apply_apply u.1)
  right_inv v := Subtype.ext ((steinbergEquiv e).apply_symm_apply v.1)
  map_mul' u₁ u₂ := Subtype.ext (map_mul (steinbergEquiv e) u₁.1 u₂.1)

private lemma finite_kTwo_iff_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Finite (KTwo R) ↔ Finite (KTwo S) :=
  Equiv.finite_iff (kTwoEquiv e).toEquiv

private lemma discr_pos_of_isTotallyReal (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] :
    0 < NumberField.discr F := by
  have hsign := NumberField.sign_discr F
  rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero] at hsign
  exact Int.sign_eq_one_iff_pos.mp hsign

def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    2 < Module.finrank ℚ F → 0 < NumberField.discr F →
    IsGalois ℚ F → (∀ σ τ : F ≃ₐ[ℚ] F, σ * τ = τ * σ) →
    Finite (KTwo (NumberField.RingOfIntegers F))

def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    2 < Module.finrank ℚ F → 0 < NumberField.discr F →
    IsGalois ℚ F → (∃ σ τ : F ≃ₐ[ℚ] F, σ * τ ≠ τ * σ) →
    Finite (KTwo (NumberField.RingOfIntegers F))

def H3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    2 < Module.finrank ℚ F → 0 < NumberField.discr F →
    ¬ IsGalois ℚ F →
    Finite (KTwo (NumberField.RingOfIntegers F))

theorem main : H1 → H2 → H3 → OMA.R_wp_birch_tate_conjecture_R1_H3_R1.H2 := by
  intro h1 h2 h3 F _ _ _ hdeg
  have hdiscr : 0 < NumberField.discr F := discr_pos_of_isTotallyReal F
  by_cases hgal : IsGalois ℚ F
  · by_cases hab : ∀ σ τ : F ≃ₐ[ℚ] F, σ * τ = τ * σ
    · exact h1 F hdeg hdiscr hgal hab
    · push Not at hab
      exact h2 F hdeg hdiscr hgal hab
  · exact h3 F hdeg hdiscr hgal

end OMA.R_wp_birch_tate_conjecture_R1_H3_R1_H2_R1
