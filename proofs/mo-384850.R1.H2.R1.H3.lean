import OMAReductions.R_mo_384850_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

open AlgebraicGeometry CategoryTheory

namespace CurveExtension

open IsLocalRing

lemma valuation_of_principal (B : Type) [CommRing B] [IsDomain B] [IsLocalRing B]
    [IsNoetherianRing B] (h : (maximalIdeal B).IsPrincipal) : ValuationRing B := by
  by_cases hf : IsField B
  · let := hf.toField
    infer_instance
  exact ((IsDiscreteValuationRing.TFAE B hf).out 4 1).mp h

-- Going down bounds the height of the contracted prime. Unramifiedness
-- then identifies its extension to the local ring with the maximal ideal.
lemma valuation_etale (R A : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] [CommRing A] [IsDomain A] [Algebra R A]
    [Algebra.Etale R A] (hd : ringKrullDim A ≤ 1) (q : Ideal A) [q.IsPrime] :
    ValuationRing (Localization.AtPrime q) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  let p := q.under R
  have hp : p.height ≤ 1 := by
    have hq : q.height ≤ 1 := WithBot.coe_le_coe.mp
      (Ideal.height_le_ringKrullDim_of_isPrime.trans hd)
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q] at hq
    exact le_trans le_self_add hq
  have hpr : p.IsPrincipal := by
    rcases hp.eq_or_lt with h | h
    · exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h
    · rw [Ideal.height_eq_zero_iff_eq_bot.mp (Order.lt_one_iff.mp h)]
      infer_instance
  let := Localization.AtPrime.algebraOfLiesOver p q
  apply valuation_of_principal
  rw [← ((Algebra.isUnramifiedAt_iff_map_eq R p q).mp inferInstance).2]
  infer_instance

lemma valuation_iso {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    (e : R ≃+* S) (h : ValuationRing S) : ValuationRing R := by
  refine ValuationRing.iff_dvd_total.mpr ⟨fun a b => ?_⟩
  rcases (ValuationRing.iff_dvd_total.mp h).total (e a) (e b) with h' | h'
  · exact Or.inl (by simpa using map_dvd e.symm h')
  · exact Or.inr (by simpa using map_dvd e.symm h')

variable {k : Type} [Field k] {C : Scheme.{0}} [IsIntegral C]

lemma valuation_chart (s : C ⟶ Spec (.of k)) [Smooth s] (hd : topologicalKrullDim C = 1)
    (A : CommRingCat.{0}) (j : Spec A ⟶ C) [IsOpenImmersion j] (x : PrimeSpectrum A) :
    ValuationRing (C.presheaf.stalk (j x)) := by
  let g := Spec.preimage (j ≫ s)
  let := g.hom.toAlgebra
  have hs : Smooth (Spec.map g) := by
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.Smooth k A := RingHom.smooth_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp hs)
  obtain ⟨f,hf,n,alg,_,he⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := x.asIdeal)
  let B := Localization.Away f
  let i : Spec (.of B) ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have : IsOpenImmersion i := IsOpenImmersion.of_isLocalization f
  have hx : x ∈ Set.range i := by
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A B))
    rw [PrimeSpectrum.localization_away_comap_range B f]
    exact hf
  obtain ⟨y, rfl⟩ := hx
  have : Nonempty (Spec (.of B)) := ⟨y⟩
  have : IsDomain B := (affine_isIntegral_iff (.of B)).mp (isIntegral_of_isOpenImmersion (i ≫ j))
  have hB : ringKrullDim B ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← hd]
    exact (i ≫ j).isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  have : (y : PrimeSpectrum B).asIdeal.IsPrime := (y : PrimeSpectrum B).isPrime
  let e := asIso ((i ≫ j).stalkMap y) ≪≫ Spec.stalkIso (.of B) y
  exact valuation_iso e.commRingCatIsoToRingEquiv
    (valuation_etale (MvPolynomial (Fin n) k) B hB (y : PrimeSpectrum B).asIdeal)

lemma valuation_stalk (s : C ⟶ Spec (.of k)) [Smooth s] (hd : topologicalKrullDim C = 1)
    (x : C) : ValuationRing (C.presheaf.stalk x) := by
  obtain ⟨A,j,hj,⟨y,rfl⟩,-⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (show x ∈ (⊤ : C.Opens) from trivial)
  exact valuation_chart s hd A j y

variable {Y S : Scheme.{0}}

lemma generic_restriction (f : C.PartialMap Y) (x : C) (hx : x ∈ f.domain) :
    Spec.map (C.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      f.fromSpecStalkOfMem hx = f.fromFunctionField := by
  unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono f.domain.ι).mp
  rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

lemma valuative_lift (t : Y ⟶ S) [IsProper t]
    (R K : CommRingCat.{0}) [IsDomain R] [ValuationRing R] (hK : IsField K)
    (u : R ⟶ K) (hfrac : letI := u.hom.toAlgebra; IsFractionRing R K)
    (a : Spec K ⟶ Y) (b : Spec R ⟶ S) (w : a ≫ t = Spec.map u ≫ b) :
    ∃ l : Spec R ⟶ Y, Spec.map u ≫ l = a ∧ l ≫ t = b := by
  let := hK.toField
  let := u.hom.toAlgebra
  have : IsFractionRing R K := hfrac
  have hv : ValuativeCriterion.Existence t := by
    have h : UniversallyClosed t := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  obtain ⟨l,hl,hl'⟩ := (hv { R := R, K := K, i₁ := a, i₂ := b, commSq := ⟨w⟩ }).exists_lift
  exact ⟨l,hl,hl'⟩

lemma stalk_lift (s : C ⟶ S) (t : Y ⟶ S) [IsProper t]
    (f : C.PartialMap Y) (hf : f.hom ≫ t = f.domain.ι ≫ s)
    (x : C) [ValuationRing (C.presheaf.stalk x)] :
    ∃ l : Spec (C.presheaf.stalk x) ⟶ Y,
      Spec.map (C.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ l =
        f.fromFunctionField ∧ l ≫ t = C.fromSpecStalk x ≫ s := by
  have w : f.fromFunctionField ≫ t =
      Spec.map (C.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
        C.fromSpecStalk x ≫ s := by
    unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
    rw [Category.assoc, hf, Scheme.Opens.fromSpecStalkOfMem_ι_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  exact valuative_lift t (C.presheaf.stalk x) C.functionField
    (isField_stalk_of_closure_mem_irreducibleComponents C _
      (by simp [irreducibleComponents_eq_singleton]))
    (C.presheaf.stalkSpecializes (genericPoint_specializes x))
    (show IsFractionRing (C.presheaf.stalk x) C.functionField from inferInstance)
    f.fromFunctionField (C.fromSpecStalk x ≫ s) w

lemma mem_domain (s : C ⟶ S) (t : Y ⟶ S) [IsProper t]
    (f : C.PartialMap Y) (hf : f.hom ≫ t = f.domain.ι ≫ s)
    (x : C) [ValuationRing (C.presheaf.stalk x)] : x ∈ f.toRationalMap.domain := by
  obtain ⟨l,hl,hl'⟩ := stalk_lift s t f hf x
  let g := Scheme.PartialMap.ofFromSpecStalk s t l hl'
  have hx : x ∈ g.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk s t l hl'
  have he : g.fromSpecStalkOfMem hx = l :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk s t l hl'
  refine Scheme.RationalMap.mem_domain.mpr ⟨g,hx,?_⟩
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.RationalMap.fromFunctionField_toRationalMap, ← generic_restriction g x hx, he]
  exact hl

lemma extend_partial [Y.IsSeparated] (f : C.PartialMap Y)
    (h : ∀ x : C, x ∈ f.toRationalMap.domain) :
    ∃ i : C ⟶ Y, f.domain.ι ≫ i = f.hom := by
  let D := f.toRationalMap.domain
  have hr : Set.range (𝟙 C) ⊆ Set.range D.ι := by
    rw [Scheme.Opens.range_ι]
    exact fun x _ => h x
  let l := IsOpenImmersion.lift D.ι (𝟙 C) hr
  have hl : f.domain.ι ≫ l = C.homOfLE f.le_domain_toRationalMap := by
    apply (cancel_mono D.ι).mp
    rw [Category.assoc, IsOpenImmersion.lift_fac, Category.comp_id, Scheme.homOfLE_ι]
  let m : D.toScheme ⟶ Y := f.toRationalMap.toPartialMap.hom
  refine ⟨l ≫ m, ?_⟩
  rw [← Category.assoc, hl]
  exact f.toPartialMap_toRationalMap_restrict

lemma extend [S.IsSeparated] (s : C ⟶ S) (t : Y ⟶ S) [IsProper t]
    (hv : ∀ x : C, ValuationRing (C.presheaf.stalk x))
    {U : Scheme.{0}} [Nonempty U] (j : U ⟶ C) [IsOpenImmersion j] (p : U ⟶ Y)
    (hp : p ≫ t = j ≫ s) : ∃ i : C ⟶ Y, i ≫ t = s ∧ j ≫ i = p := by
  have : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from t]
    infer_instance
  have hd : Dense (j.opensRange : Set C) :=
    j.opensRange.2.dense (Set.range_nonempty j)
  let f : C.PartialMap Y := ⟨j.opensRange, hd, j.isoOpensRange.inv ≫ p⟩
  have hf : f.hom ≫ t = f.domain.ι ≫ s := by
    change (j.isoOpensRange.inv ≫ p) ≫ t = j.opensRange.ι ≫ s
    rw [Category.assoc, hp, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  obtain ⟨i,hi⟩ := extend_partial f (fun x => by
    have := hv x
    exact mem_domain s t f hf x)
  refine ⟨i, ?_, ?_⟩
  · have : IsDominant f.domain.ι := Opens.isDominant_ι f.dense_domain
    exact ext_of_isDominant f.domain.ι (by rw [← Category.assoc, hi, hf])
  · change j.opensRange.ι ≫ i = j.isoOpensRange.inv ≫ p at hi
    rw [← Scheme.Hom.isoOpensRange_hom_ι j, Category.assoc, hi, Iso.hom_inv_id_assoc]

end CurveExtension

theorem OMA.solution : OMA.R_mo_384850_R1_H2_R1.H3 := by
  intro k _ _ C X _ hC U _ j _ p hp
  obtain ⟨hs, -, hg, hd⟩ := hC
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  obtain ⟨i,hi,hj⟩ := CurveExtension.extend C.hom X.hom
    (CurveExtension.valuation_stalk C.hom hd) j p hp
  exact ⟨Over.homMk i hi, hj⟩
