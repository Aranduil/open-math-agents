import OMAStatements.S_commutative_tachikawa_dualizing_conjecture

-- Reduction commutative-tachikawa-dualizing-conjecture.R1 of Commutative Tachikawa conjecture for dualizing complexes
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_commutative_tachikawa_dualizing_conjecture_R1

open CategoryTheory
open OMA.S_commutative_tachikawa_dualizing_conjecture

section Helpers

private noncomputable local instance instHasDC (R : Type) [CommRing R] :
    HasDerivedCategory (ModuleCat.{0} R) :=
  HasDerivedCategory.standard (ModuleCat.{0} R)

private lemma subsingleton_hom_of_iso_right {R : Type} [CommRing R]
    {X Y₁ Y₂ : DerivedCategory (ModuleCat.{0} R)} (e : Y₁ ≅ Y₂)
    (h : Subsingleton (X ⟶ Y₁)) : Subsingleton (X ⟶ Y₂) := by
  refine ⟨fun f g => ?_⟩
  have h1 : f ≫ e.inv = g ≫ e.inv := h.elim _ _
  have h2 := congrArg (fun u => u ≫ e.hom) h1
  simpa [Category.assoc] using h2

private lemma subsingleton_hom_of_iso_left {R : Type} [CommRing R]
    {X₁ X₂ Y : DerivedCategory (ModuleCat.{0} R)} (e : X₁ ≅ X₂)
    (h : Subsingleton (X₁ ⟶ Y)) : Subsingleton (X₂ ⟶ Y) := by
  refine ⟨fun f g => ?_⟩
  have h1 : e.hom ≫ f = e.hom ≫ g := h.elim _ _
  have h2 := congrArg (fun u => e.inv ≫ u) h1
  simpa [Category.assoc] using h2

private lemma hasFiniteInjDim_of_iso {R : Type} [CommRing R]
    {D₁ D₂ : DerivedCategory (ModuleCat.{0} R)} (e : D₁ ≅ D₂)
    (h : HasFiniteInjDim R D₁) : HasFiniteInjDim R D₂ := by
  rcases h with ⟨N, hN⟩
  refine ⟨N, fun M i hi => ?_⟩
  exact subsingleton_hom_of_iso_right ((shiftFunctor (DerivedCategory (ModuleCat.{0} R)) i).mapIso e) (hN M i hi)

private lemma hasFiniteInjDim_of_shift_iso {R : Type} [CommRing R]
    {D₁ D₂ : DerivedCategory (ModuleCat.{0} R)} (k : ℤ) (e : D₁ ≅ D₂⟦k⟧)
    (h : HasFiniteInjDim R D₁) : HasFiniteInjDim R D₂ := by
  rcases hasFiniteInjDim_of_iso e h with ⟨N, hN⟩
  refine ⟨N + k, fun M i hi => ?_⟩
  have hki : N < i - k := by omega
  have hsub := hN M (i - k) hki
  have hshift : (D₂⟦k⟧)⟦i - k⟧ ≅ D₂⟦i⟧ :=
    (shiftFunctorAdd' (DerivedCategory (ModuleCat.{0} R)) k (i - k) i (by omega)).symm.app D₂
  exact subsingleton_hom_of_iso_right hshift hsub

private lemma hasFiniteInjDim_ringObj_of_isField {R : Type} [CommRing R]
    (hF : IsField R) : HasFiniteInjDim R (ringObj R) := by
  refine ⟨0, fun M i hi => ?_⟩
  have hproj : Projective M := by
    let _ : Field R := hF.toField
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis R M)
  refine ⟨fun φ₁ φ₂ => ?_⟩
  dsimp only [ringObj, modObj] at φ₁ φ₂ ⊢
  let eShift : ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R))⟦i⟧ ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} R) (-i)).obj (ModuleCat.of R R) :=
    ((DerivedCategory.singleFunctors (ModuleCat.{0} R)).shiftIso i (-i) 0 (by omega)).app _
  have hzero : ∀ φ : (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj M ⟶
      ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R))⟦i⟧,
      φ ≫ eShift.hom = 0 := fun φ =>
    DerivedCategory.from_singleFunctor_obj_eq_zero_of_projective
      (L := (CochainComplex.singleFunctor (ModuleCat.{0} R) (-i)).obj (ModuleCat.of R R))
      (n := -i)
      (φ ≫ eShift.hom : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj M) ⟶
        DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} R) (-i)).obj (ModuleCat.of R R)))
      (by omega)
  exact (cancel_mono eShift.hom).mp ((hzero φ₁).trans (hzero φ₂).symm)

private lemma hasFiniteInjDim_ringObj_of_iso_ring {R : Type} [CommRing R]
    {ω : ModuleCat.{0} R} (e : ω ≅ ModuleCat.of R R)
    (h : HasFiniteInjDim R (modObj R ω)) : HasFiniteInjDim R (ringObj R) :=
  hasFiniteInjDim_of_iso ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).mapIso e) h

private lemma subsingleton_hom_modObj_neg_shift {R : Type} [CommRing R]
    (M N : ModuleCat.{0} R) (n : ℤ) (hn : n < 0) :
    Subsingleton (modObj R M ⟶ (modObj R N)⟦n⟧) := by
  refine subsingleton_of_forall_eq 0 fun φ => ?_
  let eShift : (modObj R N)⟦n⟧ ≅ (DerivedCategory.singleFunctor (ModuleCat.{0} R) (-n)).obj N :=
    ((DerivedCategory.singleFunctors (ModuleCat.{0} R)).shiftIso n (-n) 0 (by omega)).app N
  have _ : (modObj R M).IsLE 0 := by
    unfold modObj
    infer_instance
  have hzero : φ ≫ eShift.hom = 0 :=
    DerivedCategory.TStructure.t.zero (φ ≫ eShift.hom) 0 (-n) (by omega)
  have h2 := congrArg (fun u => u ≫ eShift.inv) hzero
  simpa [Category.assoc] using h2

private lemma bijective_smul_id_of_iso {R : Type} [CommRing R]
    {D₁ D₂ : DerivedCategory (ModuleCat.{0} R)} (e : D₁ ≅ D₂)
    (h : Function.Bijective (fun r : R => (r • 𝟙 D₁ : D₁ ⟶ D₁))) :
    Function.Bijective (fun r : R => (r • 𝟙 D₂ : D₂ ⟶ D₂)) := by
  let conj : (D₁ ⟶ D₁) ≃ (D₂ ⟶ D₂) :=
    { toFun := fun f => e.inv ≫ f ≫ e.hom
      invFun := fun g => e.hom ≫ g ≫ e.inv
      left_inv := fun f => by simp [Category.assoc]
      right_inv := fun g => by simp [Category.assoc] }
  have hcomp : (fun r : R => (r • 𝟙 D₂ : D₂ ⟶ D₂)) = conj ∘ (fun r : R => (r • 𝟙 D₁ : D₁ ⟶ D₁)) := by
    funext r
    simp [conj, Linear.comp_smul, Linear.smul_comp]
  rw [hcomp]
  exact conj.bijective.comp h

private lemma bijective_smul_id_modObj_iff {R : Type} [CommRing R] (ω : ModuleCat.{0} R) :
    Function.Bijective (fun r : R => (r • 𝟙 (modObj R ω) : modObj R ω ⟶ modObj R ω)) ↔
      Function.Bijective (fun r : R => (r • 𝟙 ω : ω ⟶ ω)) := by
  let F := DerivedCategory.singleFunctor (ModuleCat.{0} R) 0
  let eHom : (ω ⟶ ω) ≃ (modObj R ω ⟶ modObj R ω) := (Functor.FullyFaithful.ofFullyFaithful F).homEquiv
  have hcomp : (fun r : R => (r • 𝟙 (modObj R ω) : modObj R ω ⟶ modObj R ω)) =
      eHom ∘ (fun r : R => (r • 𝟙 ω : ω ⟶ ω)) := by
    funext r
    change r • 𝟙 (F.obj ω) = F.map (r • 𝟙 ω)
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rw [hcomp]
  exact ⟨fun h => (Function.Bijective.of_comp_iff' eHom.bijective _).mp h,
    fun h => eHom.bijective.comp h⟩

private def isoToLinEquiv {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (e : M ≅ N) :
    M ≃ₗ[R] N :=
  LinearEquiv.ofLinearMap e.hom.hom e.inv.hom
    (by
      ext x
      have h := congrArg (fun f : N ⟶ N => f x) e.inv_hom_id
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h ⊢
      exact h)
    (by
      ext x
      have h := congrArg (fun f : M ⟶ M => f x) e.hom_inv_id
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h ⊢
      exact h)

private lemma module_finite_of_iso {R : Type} [CommRing R] {M N : ModuleCat.{0} R}
    (e : M ≅ N) (h : Module.Finite R M) : Module.Finite R N :=
  Module.Finite.equiv (isoToLinEquiv e)

private lemma nontrivial_of_iso {R : Type} [CommRing R] {M N : ModuleCat.{0} R}
    (e : M ≅ N) (h : Nontrivial M) : Nontrivial N :=
  (isoToLinEquiv e).toEquiv.symm.nontrivial

private lemma canonical_of_concentrated_dualizing {R : Type} [CommRing R]
    {D : DerivedCategory (ModuleCat.{0} R)}
    (hD : IsDualizingComplex R D)
    (hN : IsABSNormalized R D)
    (hExt : ∀ n : ℤ, 0 < n → Subsingleton (D ⟶ (ringObj R)⟦n⟧))
    (hNeg : ∀ i : ℤ, i < 0 → Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) i).obj D)) :
    ∃ ω : ModuleCat.{0} R,
      Nonempty (D ≅ modObj R ω) ∧
      Nontrivial ω ∧
      Module.Finite R ω ∧
      HasFiniteInjDim R (modObj R ω) ∧
      (∀ n : ℤ, 0 < n → Subsingleton (modObj R ω ⟶ (modObj R ω)⟦n⟧)) ∧
      Function.Bijective (fun r : R => (r • 𝟙 ω : ω ⟶ ω)) ∧
      (∀ n : ℤ, 0 < n → Subsingleton (modObj R ω ⟶ (ringObj R)⟦n⟧)) := by
  have _ : D.IsGE 0 := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    exact (ModuleCat.isZero_iff_subsingleton).mpr (hNeg i hi)
  have _ : D.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    exact (ModuleCat.isZero_iff_subsingleton).mpr (hN.2 i hi)
  obtain ⟨ω, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE D 0
  have eH0 : (DerivedCategory.homologyFunctor (ModuleCat.{0} R) 0).obj D ≅ ω :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) 0).mapIso e) ≪≫
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} R) 0).app ω)
  refine ⟨ω, ⟨e⟩, nontrivial_of_iso eH0 hN.1, module_finite_of_iso eH0 (hD.2.1 0),
    hasFiniteInjDim_of_iso e hD.2.2.1, ?_, ?_, ?_⟩
  · intro n hn
    have h1 := hD.2.2.2.1 n (ne_of_gt hn)
    exact subsingleton_hom_of_iso_right
      ((shiftFunctor (DerivedCategory (ModuleCat.{0} R)) n).mapIso e)
      (subsingleton_hom_of_iso_left e h1)
  · exact (bijective_smul_id_modObj_iff ω).mp (bijective_smul_id_of_iso e hD.2.2.2.2)
  · intro n hn
    exact subsingleton_hom_of_iso_left e (hExt n hn)

private lemma dualizing_of_canonical {R : Type} [CommRing R] (ω : ModuleCat.{0} R)
    (hnt : Nontrivial ω)
    (hfin : Module.Finite R ω)
    (hinj : HasFiniteInjDim R (modObj R ω))
    (hExtSelf : ∀ n : ℤ, 0 < n → Subsingleton (modObj R ω ⟶ (modObj R ω)⟦n⟧))
    (hEnd : Function.Bijective (fun r : R => (r • 𝟙 ω : ω ⟶ ω))) :
    IsDualizingComplex R (modObj R ω) ∧ IsABSNormalized R (modObj R ω) := by
  have hH0 : ω ≅ (DerivedCategory.homologyFunctor (ModuleCat.{0} R) 0).obj (modObj R ω) :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} R) 0).app ω).symm
  have _ : (modObj R ω).IsGE 0 := by
    unfold modObj
    infer_instance
  have _ : (modObj R ω).IsLE 0 := by
    unfold modObj
    infer_instance
  have hsub_ne : ∀ i : ℤ, i ≠ 0 →
      Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) i).obj (modObj R ω)) := by
    intro i hi
    rw [← ModuleCat.isZero_iff_subsingleton]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact DerivedCategory.isZero_of_isGE (modObj R ω) 0 i hlt
    · exact DerivedCategory.isZero_of_isLE (modObj R ω) 0 i hgt
  refine ⟨⟨⟨0, 0, fun i hi => hsub_ne i (by omega)⟩, ?_, hinj, ?_,
      (bijective_smul_id_modObj_iff ω).mpr hEnd⟩,
    ⟨nontrivial_of_iso hH0 hnt, fun i hi => hsub_ne i (ne_of_gt hi)⟩⟩
  · intro i
    by_cases hi : i = 0
    · subst hi
      exact module_finite_of_iso hH0 hfin
    · have _ := hsub_ne i hi
      infer_instance
  · intro n hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact subsingleton_hom_modObj_neg_shift ω ω n hlt
    · exact hExtSelf n hgt

end Helpers

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
    ¬ IsField R →
    let _ : HasDerivedCategory (ModuleCat.{0} R) := HasDerivedCategory.standard (ModuleCat.{0} R)
    ∀ D : DerivedCategory (ModuleCat.{0} R),
      IsDualizingComplex R D →
      IsABSNormalized R D →
      (∀ k : ℤ, ¬ Nonempty (D ≅ (ringObj R)⟦k⟧)) →
      (∀ n : ℤ, 0 < n → Subsingleton (D ⟶ (ringObj R)⟦n⟧)) →
      ∀ i : ℤ, i < 0 → Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) i).obj D)

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
    ¬ IsField R →
    let _ : HasDerivedCategory (ModuleCat.{0} R) := HasDerivedCategory.standard (ModuleCat.{0} R)
    ∀ ω : ModuleCat.{0} R,
      Nontrivial ω →
      Module.Finite R ω →
      HasFiniteInjDim R (modObj R ω) →
      (∀ n : ℤ, 0 < n → Subsingleton (modObj R ω ⟶ (modObj R ω)⟦n⟧)) →
      Function.Bijective (fun r : R => (r • 𝟙 ω : ω ⟶ ω)) →
      ¬ Nonempty (ω ≅ ModuleCat.of R R) →
      (∀ n : ℤ, 0 < n → Subsingleton (modObj R ω ⟶ (ringObj R)⟦n⟧)) →
      ∃ (S : Type) (_ : CommRing S) (_ : IsNoetherianRing S) (_ : IsLocalRing S)
        (_ : IsArtinianRing S) (ωS : ModuleCat.{0} S),
        let _ : HasDerivedCategory (ModuleCat.{0} S) := HasDerivedCategory.standard (ModuleCat.{0} S)
        Nontrivial ωS ∧
        Module.Finite S ωS ∧
        HasFiniteInjDim S (modObj S ωS) ∧
        (∀ n : ℤ, 0 < n → Subsingleton (modObj S ωS ⟶ (modObj S ωS)⟦n⟧)) ∧
        Function.Bijective (fun s : S => (s • 𝟙 ωS : ωS ⟶ ωS)) ∧
        (∀ n : ℤ, 0 < n → Subsingleton (modObj S ωS ⟶ (ringObj S)⟦n⟧)) ∧
        (HasFiniteInjDim S (ringObj S) → HasFiniteInjDim R (ringObj R))

def H3 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsArtinianRing R],
    ¬ IsField R →
    let _ : HasDerivedCategory (ModuleCat.{0} R) := HasDerivedCategory.standard (ModuleCat.{0} R)
    ∀ ω : ModuleCat.{0} R,
      Nontrivial ω →
      Module.Finite R ω →
      HasFiniteInjDim R (modObj R ω) →
      (∀ n : ℤ, 0 < n → Subsingleton (modObj R ω ⟶ (modObj R ω)⟦n⟧)) →
      Function.Bijective (fun r : R => (r • 𝟙 ω : ω ⟶ ω)) →
      ¬ Nonempty (ω ≅ ModuleCat.of R R) →
      (∀ n : ℤ, 0 < n → Subsingleton (modObj R ω ⟶ (ringObj R)⟦n⟧)) →
      HasFiniteInjDim R (ringObj R)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_commutative_tachikawa_dualizing_conjecture.main := by
  intro h1 h2 h3 R _ _ _ D hD hN hExt
  by_cases hF : IsField R
  · exact hasFiniteInjDim_ringObj_of_isField hF
  by_cases hShift : ∃ k : ℤ, Nonempty (D ≅ (ringObj R)⟦k⟧)
  · rcases hShift with ⟨k, ⟨e⟩⟩
    exact hasFiniteInjDim_of_shift_iso k e hD.2.2.1
  have hNoShift : ∀ k : ℤ, ¬ Nonempty (D ≅ (ringObj R)⟦k⟧) := fun k hk => hShift ⟨k, hk⟩
  have hNeg := h1 R hF D hD hN hNoShift hExt
  obtain ⟨ω, _, hnt, hfin, hinj, hExtSelf, hEnd, hExtR⟩ :=
    canonical_of_concentrated_dualizing hD hN hExt hNeg
  by_cases hFree : Nonempty (ω ≅ ModuleCat.of R R)
  · rcases hFree with ⟨eω⟩
    exact hasFiniteInjDim_ringObj_of_iso_ring eω hinj
  obtain ⟨S, _, _, _, _, ωS, hntS, hfinS, hinjS, hExtSelfS, hEndS, hExtRS, hLift⟩ :=
    h2 R hF ω hnt hfin hinj hExtSelf hEnd hFree hExtR
  apply hLift
  by_cases hFS : IsField S
  · exact hasFiniteInjDim_ringObj_of_isField hFS
  by_cases hFreeS : Nonempty (ωS ≅ ModuleCat.of S S)
  · rcases hFreeS with ⟨eωS⟩
    exact hasFiniteInjDim_ringObj_of_iso_ring eωS hinjS
  exact h3 S hFS ωS hntS hfinS hinjS hExtSelfS hEndS hFreeS hExtRS

private theorem main_implies_H3
    (hmain : type_of% @OMA.S_commutative_tachikawa_dualizing_conjecture.main) : H3 := by
  intro R _ _ _ _ _ _ ω hnt hfin hinj hExtSelf hEnd _ hExtR
  have hD := dualizing_of_canonical ω hnt hfin hinj hExtSelf hEnd
  exact hmain R (modObj R ω) hD.1 hD.2 hExtR

end OMA.R_commutative_tachikawa_dualizing_conjecture_R1
