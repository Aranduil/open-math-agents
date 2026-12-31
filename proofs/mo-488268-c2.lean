import OMAStatements.S_mo_488268_c2

namespace OMA.S_mo_488268_c2_proof

open CategoryTheory OMA.S_mo_488268_c2

/-! ## Part 1: Intrinsic categorical invariance under equivalence -/

section EquivalenceInvariance

private lemma unique_of_equiv {α β : Sort*} (e : α ≃ β) (h : Nonempty (Unique β)) :
    Nonempty (Unique α) := by
  rcases h with ⟨u⟩
  refine ⟨⟨⟨e.symm u.default⟩, fun a => ?_⟩⟩
  apply e.injective
  change e a = e (e.symm u.default)
  rw [e.apply_symm_apply]
  exact u.uniq (e a)

private lemma isZeroObj_of_iso {C : Type 1} [Category.{0} C] {Z₁ Z₂ : C} (e : Z₁ ≅ Z₂)
    (hZ : IsZeroObj Z₁) : IsZeroObj Z₂ := by
  rcases hZ with ⟨hinit, hterm⟩
  refine ⟨fun Y => ?_, fun Y => ?_⟩
  · exact unique_of_equiv (Iso.homCongr e.symm (Iso.refl Y)) (hinit Y)
  · exact unique_of_equiv (Iso.homCongr (Iso.refl Y) e.symm) (hterm Y)

private lemma isZeroObj_map {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (E : C ≌ D) {Z : C} (hZ : IsZeroObj Z) : IsZeroObj (E.functor.obj Z) := by
  rcases hZ with ⟨hinit, hterm⟩
  refine ⟨fun Y => ?_, fun Y => ?_⟩
  · let e₁ : (E.functor.obj Z ⟶ Y) ≃ (E.functor.obj Z ⟶ E.functor.obj (E.inverse.obj Y)) :=
      Iso.homCongr (Iso.refl _) (E.counitIso.app Y).symm
    let e₂ : (E.functor.obj Z ⟶ E.functor.obj (E.inverse.obj Y)) ≃ (Z ⟶ E.inverse.obj Y) :=
      E.fullyFaithfulFunctor.homEquiv.symm
    exact unique_of_equiv (e₁.trans e₂) (hinit (E.inverse.obj Y))
  · let e₁ : (Y ⟶ E.functor.obj Z) ≃ (E.functor.obj (E.inverse.obj Y) ⟶ E.functor.obj Z) :=
      Iso.homCongr (E.counitIso.app Y).symm (Iso.refl _)
    let e₂ : (E.functor.obj (E.inverse.obj Y) ⟶ E.functor.obj Z) ≃ (E.inverse.obj Y ⟶ Z) :=
      E.fullyFaithfulFunctor.homEquiv.symm
    exact unique_of_equiv (e₁.trans e₂) (hterm (E.inverse.obj Y))

private lemma isZeroObj_of_map {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (E : C ≌ D) {Z : C} (hZ : IsZeroObj (E.functor.obj Z)) : IsZeroObj Z :=
  isZeroObj_of_iso (E.unitIso.symm.app Z) (isZeroObj_map E.symm hZ)

private lemma isZeroMorph_comp_left {C : Type 1} [Category.{0} C]
    {A' A B : C} (a : A' ⟶ A) {f : A ⟶ B} (hf : IsZeroMorph f) : IsZeroMorph (a ≫ f) := by
  rcases hf with ⟨Z, hZ, g, h, rfl⟩
  exact ⟨Z, hZ, a ≫ g, h, (Category.assoc _ _ _).symm⟩

private lemma isZeroMorph_map {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (E : C ≌ D) {A B : C} {f : A ⟶ B} (hf : IsZeroMorph f) : IsZeroMorph (E.functor.map f) := by
  rcases hf with ⟨Z, hZ, g, h, rfl⟩
  exact ⟨E.functor.obj Z, isZeroObj_map E hZ, E.functor.map g, E.functor.map h,
    E.functor.map_comp g h⟩

private lemma isLineObj_map {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (E : C ≌ D) {U : C} (hU : IsLineObj U) : IsLineObj (E.functor.obj U) := by
  rcases hU with ⟨hU_nz, hU_epi⟩
  refine ⟨fun h => hU_nz (isZeroObj_of_map E h), fun Y' f' hf' => ?_⟩
  let e : E.functor.obj (E.inverse.obj Y') ≅ Y' := E.counitIso.app Y'
  let f : E.inverse.obj Y' ⟶ U := E.fullyFaithfulFunctor.preimage (e.hom ≫ f')
  have hmap_f : E.functor.map f = e.hom ≫ f' := E.fullyFaithfulFunctor.map_preimage _
  have hf_nz : ¬ IsZeroMorph f := by
    intro hzf
    have h1 : IsZeroMorph (e.hom ≫ f') := by
      rw [← hmap_f]
      exact isZeroMorph_map E hzf
    have h2 : IsZeroMorph (e.inv ≫ (e.hom ≫ f')) := isZeroMorph_comp_left e.inv h1
    rw [← Category.assoc, e.inv_hom_id, Category.id_comp] at h2
    exact hf' h2
  have : Epi f := hU_epi (E.inverse.obj Y') f hf_nz
  refine ⟨fun {W'} g₁ g₂ hcomp => ?_⟩
  let ew : E.functor.obj (E.inverse.obj W') ≅ W' := E.counitIso.app W'
  let k₁ : U ⟶ E.inverse.obj W' := E.fullyFaithfulFunctor.preimage (g₁ ≫ ew.inv)
  let k₂ : U ⟶ E.inverse.obj W' := E.fullyFaithfulFunctor.preimage (g₂ ≫ ew.inv)
  have hk : f ≫ k₁ = f ≫ k₂ := by
    apply E.fullyFaithfulFunctor.map_injective
    rw [E.functor.map_comp, E.functor.map_comp, hmap_f,
      E.fullyFaithfulFunctor.map_preimage, E.fullyFaithfulFunctor.map_preimage]
    calc (e.hom ≫ f') ≫ g₁ ≫ ew.inv
        = e.hom ≫ (f' ≫ g₁) ≫ ew.inv := by simp only [Category.assoc]
      _ = e.hom ≫ (f' ≫ g₂) ≫ ew.inv := by rw [hcomp]
      _ = (e.hom ≫ f') ≫ g₂ ≫ ew.inv := by simp only [Category.assoc]
  have hk_eq : k₁ = k₂ := cancel_epi f |>.mp hk
  have hg_eq : g₁ ≫ ew.inv = g₂ ≫ ew.inv := by
    have := congrArg E.functor.map hk_eq
    simpa only [k₁, k₂, E.fullyFaithfulFunctor.map_preimage] using this
  calc g₁ = (g₁ ≫ ew.inv) ≫ ew.hom := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = (g₂ ≫ ew.inv) ≫ ew.hom := by rw [hg_eq]
    _ = g₂ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma isBinaryCoprod_map {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (E : C ≌ D) {U S : C} {i₁ i₂ : U ⟶ S} (h : IsBinaryCoprod i₁ i₂) :
    IsBinaryCoprod (E.functor.map i₁) (E.functor.map i₂) := by
  intro Y' f' g'
  let e : E.functor.obj (E.inverse.obj Y') ≅ Y' := E.counitIso.app Y'
  let f : U ⟶ E.inverse.obj Y' := E.fullyFaithfulFunctor.preimage (f' ≫ e.inv)
  let g : U ⟶ E.inverse.obj Y' := E.fullyFaithfulFunctor.preimage (g' ≫ e.inv)
  rcases h (E.inverse.obj Y') f g with ⟨k, ⟨hk₁, hk₂⟩, hk_uniq⟩
  refine ⟨E.functor.map k ≫ e.hom, ⟨?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, ← E.functor.map_comp, hk₁, E.fullyFaithfulFunctor.map_preimage,
      Category.assoc, e.inv_hom_id, Category.comp_id]
  · rw [← Category.assoc, ← E.functor.map_comp, hk₂, E.fullyFaithfulFunctor.map_preimage,
      Category.assoc, e.inv_hom_id, Category.comp_id]
  · intro k' ⟨hk'₁, hk'₂⟩
    let k₀ : S ⟶ E.inverse.obj Y' := E.fullyFaithfulFunctor.preimage (k' ≫ e.inv)
    have hk₀_eq : k₀ = k := hk_uniq k₀ ⟨?_, ?_⟩
    · have hmap := congrArg E.functor.map hk₀_eq
      rw [E.fullyFaithfulFunctor.map_preimage] at hmap
      calc k' = (k' ≫ e.inv) ≫ e.hom := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        _ = E.functor.map k ≫ e.hom := by rw [hmap]
    · apply E.fullyFaithfulFunctor.map_injective
      rw [E.functor.map_comp, E.fullyFaithfulFunctor.map_preimage, E.fullyFaithfulFunctor.map_preimage,
        ← Category.assoc, hk'₁]
    · apply E.fullyFaithfulFunctor.map_injective
      rw [E.functor.map_comp, E.fullyFaithfulFunctor.map_preimage, E.fullyFaithfulFunctor.map_preimage,
        ← Category.assoc, hk'₂]

private lemma isMidpointWitness_map {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (E : C ≌ D) {U S : C} {i₁ i₂ c : U ⟶ S} (h : IsMidpointWitness i₁ i₂ c) :
    IsMidpointWitness (E.functor.map i₁) (E.functor.map i₂) (E.functor.map c) := by
  rcases h with ⟨hcop, hcod, hsw⟩
  refine ⟨isBinaryCoprod_map E hcop, ?_, ?_⟩
  · intro d' hd₁ hd₂
    let d : S ⟶ U := E.fullyFaithfulFunctor.preimage d'
    have hd_map : E.functor.map d = d' := E.fullyFaithfulFunctor.map_preimage d'
    have h1 : i₁ ≫ d = 𝟙 U := E.fullyFaithfulFunctor.map_injective (by
      rw [E.functor.map_comp, E.functor.map_id, hd_map, hd₁])
    have h2 : i₂ ≫ d = 𝟙 U := E.fullyFaithfulFunctor.map_injective (by
      rw [E.functor.map_comp, E.functor.map_id, hd_map, hd₂])
    rw [← hd_map, ← E.functor.map_comp, hcod d h1 h2, E.functor.map_id]
  · intro sw' hsw₁ hsw₂
    let sw : S ⟶ S := E.fullyFaithfulFunctor.preimage sw'
    have hsw_map : E.functor.map sw = sw' := E.fullyFaithfulFunctor.map_preimage sw'
    have h1 : i₁ ≫ sw = i₂ := E.fullyFaithfulFunctor.map_injective (by
      rw [E.functor.map_comp, hsw_map, hsw₁])
    have h2 : i₂ ≫ sw = i₁ := E.fullyFaithfulFunctor.map_injective (by
      rw [E.functor.map_comp, hsw_map, hsw₂])
    rw [← hsw_map, ← E.functor.map_comp, hsw sw h1 h2]

private lemma isMidpoint_map_iff {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (E : C ≌ D) {U S Y : C} {i₁ i₂ c : U ⟶ S} {f g m : U ⟶ Y} :
    IsMidpoint (E.functor.map i₁) (E.functor.map i₂) (E.functor.map c)
      (E.functor.map f) (E.functor.map g) (E.functor.map m) ↔
    IsMidpoint i₁ i₂ c f g m := by
  constructor
  · rintro ⟨h', h1, h2, hm⟩
    let h : S ⟶ Y := E.fullyFaithfulFunctor.preimage h'
    have hh : E.functor.map h = h' := E.fullyFaithfulFunctor.map_preimage h'
    refine ⟨h, ?_, ?_, ?_⟩
    · exact E.fullyFaithfulFunctor.map_injective (by rw [E.functor.map_comp, hh, h1])
    · exact E.fullyFaithfulFunctor.map_injective (by rw [E.functor.map_comp, hh, h2])
    · exact E.fullyFaithfulFunctor.map_injective (by rw [E.functor.map_comp, hh, hm])
  · rintro ⟨h, h1, h2, hm⟩
    refine ⟨E.functor.map h, ?_, ?_, ?_⟩
    · rw [← E.functor.map_comp, h1]
    · rw [← E.functor.map_comp, h2]
    · rw [← E.functor.map_comp, hm]

private lemma isNegInvolution_map {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (E : C ≌ D) {U : C} {ν : U ⟶ U} (h : IsNegInvolution ν) :
    IsNegInvolution (E.functor.map ν) := by
  rcases h with ⟨hsq, hne⟩
  refine ⟨by rw [← E.functor.map_comp, hsq, E.functor.map_id], ?_⟩
  intro heq
  apply hne
  apply E.fullyFaithfulFunctor.map_injective
  rw [heq, E.functor.map_id]

private lemma isSquareScalar_map_iff {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (E : C ≌ D) {U : C} {s : U ⟶ U} :
    IsSquareScalar (E.functor.map s) ↔ IsSquareScalar s := by
  constructor
  · rintro ⟨t', ht'⟩
    let t : U ⟶ U := E.fullyFaithfulFunctor.preimage t'
    refine ⟨t, E.fullyFaithfulFunctor.map_injective ?_⟩
    rw [E.functor.map_comp, E.fullyFaithfulFunctor.map_preimage, ht']
  · rintro ⟨t, rfl⟩
    exact ⟨E.functor.map t, E.functor.map_comp t t⟩

private lemma leScalar_map_iff {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (E : C ≌ D) {U : C} {s t : U ⟶ U} :
    LeScalar (E.functor.map s) (E.functor.map t) ↔ LeScalar s t := by
  constructor
  · rintro ⟨u', hu', hst⟩
    let u : U ⟶ U := E.fullyFaithfulFunctor.preimage u'
    have hu_map : E.functor.map u = u' := E.fullyFaithfulFunctor.map_preimage u'
    refine ⟨u, (isSquareScalar_map_iff E).mp (by rw [hu_map]; exact hu'), ?_⟩
    exact E.fullyFaithfulFunctor.map_injective (by rw [E.functor.map_comp, hu_map, hst])
  · rintro ⟨u, hu, rfl⟩
    exact ⟨E.functor.map u, (isSquareScalar_map_iff E).mpr hu, E.functor.map_comp u t⟩

private lemma factorsThrough_map_iff {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (E : C ≌ D) {U X : C} {f : U ⟶ X} {s : U ⟶ U} :
    FactorsThrough (E.functor.map f) (E.functor.map s) ↔ FactorsThrough f s := by
  constructor
  · rintro ⟨g', hg'⟩
    let g : U ⟶ X := E.fullyFaithfulFunctor.preimage g'
    have hg_map : E.functor.map g = g' := E.fullyFaithfulFunctor.map_preimage g'
    exact ⟨g, E.fullyFaithfulFunctor.map_injective (by rw [E.functor.map_comp, hg_map, hg'])⟩
  · rintro ⟨g, rfl⟩
    exact ⟨E.functor.map g, E.functor.map_comp s g⟩

private lemma isCatNorm_map_iff {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (E : C ≌ D) {U X : C} {f : U ⟶ X} {s : U ⟶ U} :
    IsCatNorm (E.functor.map f) (E.functor.map s) ↔ IsCatNorm f s := by
  constructor
  · rintro ⟨hsq, hfac, hmin⟩
    refine ⟨(isSquareScalar_map_iff E).mp hsq, (factorsThrough_map_iff E).mp hfac, ?_⟩
    intro t ht hft
    exact (leScalar_map_iff E).mp (hmin (E.functor.map t) ((isSquareScalar_map_iff E).mpr ht)
      ((factorsThrough_map_iff E).mpr hft))
  · rintro ⟨hsq, hfac, hmin⟩
    refine ⟨(isSquareScalar_map_iff E).mpr hsq, (factorsThrough_map_iff E).mpr hfac, ?_⟩
    intro t' ht' hft'
    let t : U ⟶ U := E.fullyFaithfulFunctor.preimage t'
    have ht_map : E.functor.map t = t' := E.fullyFaithfulFunctor.map_preimage t'
    rw [← ht_map] at ht' hft' ⊢
    exact (leScalar_map_iff E).mpr (hmin t ((isSquareScalar_map_iff E).mp ht')
      ((factorsThrough_map_iff E).mp hft'))

private lemma isCategoricalHilbert_of_iso {C : Type 1} [Category.{0} C] {X Y : C} (e : X ≅ Y)
    (hX : IsCategoricalHilbert X) : IsCategoricalHilbert Y := by
  rcases hX with ⟨U, S, i₁, i₂, c, ν, h, z, hU, hMW, hν, hz, hhalf, hpara⟩
  refine ⟨U, S, i₁, i₂, c, ν, h, z, hU, hMW, hν, hz, hhalf, ?_⟩
  intro f g mf df a b p q lhs rhs hmf hdf ha hb hp hq hlhs hrhs
  have mid_comp : ∀ {f₁ g₁ m₁ : U ⟶ Y}, IsMidpoint i₁ i₂ c f₁ g₁ m₁ →
      IsMidpoint i₁ i₂ c (f₁ ≫ e.inv) (g₁ ≫ e.inv) (m₁ ≫ e.inv) := by
    rintro f₁ g₁ m₁ ⟨k, hk1, hk2, hkm⟩
    exact ⟨k ≫ e.inv, by rw [← Category.assoc, hk1], by rw [← Category.assoc, hk2],
      by rw [← Category.assoc, hkm]⟩
  have fac_iff : ∀ {f₁ : U ⟶ Y} {s : U ⟶ U}, FactorsThrough (f₁ ≫ e.inv) s ↔ FactorsThrough f₁ s := by
    intro f₁ s
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k ≫ e.hom, ?_⟩
      calc f₁ = (f₁ ≫ e.inv) ≫ e.hom := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        _ = (s ≫ k) ≫ e.hom := by rw [hk]
        _ = s ≫ k ≫ e.hom := Category.assoc _ _ _
    · rintro ⟨k, hk⟩
      exact ⟨k ≫ e.inv, by rw [hk, Category.assoc]⟩
  have norm_comp : ∀ {f₁ : U ⟶ Y} {s : U ⟶ U}, IsCatNorm f₁ s → IsCatNorm (f₁ ≫ e.inv) s := by
    rintro f₁ s ⟨hsq, hfac, hmin⟩
    exact ⟨hsq, fac_iff.mpr hfac, fun t ht hft => hmin t ht (fac_iff.mp hft)⟩
  have hdf' : IsMidpoint i₁ i₂ c (f ≫ e.inv) (ν ≫ (g ≫ e.inv)) (df ≫ e.inv) := by
    have := mid_comp hdf
    rwa [Category.assoc] at this
  exact hpara (f ≫ e.inv) (g ≫ e.inv) (mf ≫ e.inv) (df ≫ e.inv) a b p q lhs rhs
    (mid_comp hmf) hdf' (norm_comp ha) (norm_comp hb) (norm_comp hp) (norm_comp hq) hlhs hrhs

private lemma isCategoricalHilbert_map {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (E : C ≌ D) (X : C) (hX : IsCategoricalHilbert X) :
    IsCategoricalHilbert (E.functor.obj X) := by
  rcases hX with ⟨U, S, i₁, i₂, c, ν, h, z, hU, hMW, hν, hz, hhalf, hpara⟩
  refine ⟨E.functor.obj U, E.functor.obj S, E.functor.map i₁, E.functor.map i₂, E.functor.map c,
    E.functor.map ν, E.functor.map h, E.functor.map z,
    isLineObj_map E hU, isMidpointWitness_map E hMW, isNegInvolution_map E hν,
    isZeroMorph_map E hz, ?_, ?_⟩
  · have h1 := (isMidpoint_map_iff E).mpr hhalf
    rwa [E.functor.map_id] at h1
  · intro f' g' mf' df' a' b' p' q' lhs' rhs' hmf' hdf' ha' hb' hp' hq' hlhs' hrhs'
    let f := E.fullyFaithfulFunctor.preimage f'
    let g := E.fullyFaithfulFunctor.preimage g'
    let mf := E.fullyFaithfulFunctor.preimage mf'
    let df := E.fullyFaithfulFunctor.preimage df'
    let a := E.fullyFaithfulFunctor.preimage a'
    let b := E.fullyFaithfulFunctor.preimage b'
    let p := E.fullyFaithfulFunctor.preimage p'
    let q := E.fullyFaithfulFunctor.preimage q'
    let lhs := E.fullyFaithfulFunctor.preimage lhs'
    let rhs := E.fullyFaithfulFunctor.preimage rhs'
    have hf : E.functor.map f = f' := E.fullyFaithfulFunctor.map_preimage f'
    have hg : E.functor.map g = g' := E.fullyFaithfulFunctor.map_preimage g'
    have hmf_eq : E.functor.map mf = mf' := E.fullyFaithfulFunctor.map_preimage mf'
    have hdf_eq : E.functor.map df = df' := E.fullyFaithfulFunctor.map_preimage df'
    have ha_eq : E.functor.map a = a' := E.fullyFaithfulFunctor.map_preimage a'
    have hb_eq : E.functor.map b = b' := E.fullyFaithfulFunctor.map_preimage b'
    have hp_eq : E.functor.map p = p' := E.fullyFaithfulFunctor.map_preimage p'
    have hq_eq : E.functor.map q = q' := E.fullyFaithfulFunctor.map_preimage q'
    have hlhs_eq : E.functor.map lhs = lhs' := E.fullyFaithfulFunctor.map_preimage lhs'
    have hrhs_eq : E.functor.map rhs = rhs' := E.fullyFaithfulFunctor.map_preimage rhs'
    rw [← hf, ← hg, ← hmf_eq] at hmf'
    rw [← hf, ← hg, ← hdf_eq, ← E.functor.map_comp] at hdf'
    rw [← hf, ← ha_eq] at ha'
    rw [← hg, ← hb_eq] at hb'
    rw [← hmf_eq, ← hp_eq] at hp'
    rw [← hdf_eq, ← hq_eq] at hq'
    rw [← hp_eq, ← hq_eq, ← hlhs_eq, ← E.functor.map_comp, ← E.functor.map_comp] at hlhs'
    rw [← ha_eq, ← hb_eq, ← hrhs_eq, ← E.functor.map_comp, ← E.functor.map_comp] at hrhs'
    have heq : lhs = h ≫ rhs := hpara f g mf df a b p q lhs rhs
      ((isMidpoint_map_iff E).mp hmf')
      ((isMidpoint_map_iff E).mp hdf')
      ((isCatNorm_map_iff E).mp ha')
      ((isCatNorm_map_iff E).mp hb')
      ((isCatNorm_map_iff E).mp hp')
      ((isCatNorm_map_iff E).mp hq')
      ((isMidpoint_map_iff E).mp hlhs')
      ((isMidpoint_map_iff E).mp hrhs')
    rw [← hlhs_eq, ← hrhs_eq, ← E.functor.map_comp, heq]

private theorem part1_equiv_invariance
    (C D : Type 1) [Category.{0} C] [Category.{0} D] (E : C ≌ D) (X : C) :
    IsCategoricalHilbert X ↔ IsCategoricalHilbert (E.functor.obj X) :=
  ⟨isCategoricalHilbert_map E X, fun h =>
    isCategoricalHilbert_of_iso (E.unitIso.symm.app X)
      (isCategoricalHilbert_map E.symm (E.functor.obj X) h)⟩

end EquivalenceInvariance

/-! ## Part 2: Exact characterization in `Ban1` -/

section Ban1Characterization

private noncomputable abbrev ban1Real : Ban1 :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance⟩

private noncomputable abbrev ban1L1Prod : Ban1 :=
  ⟨WithLp 1 (ℝ × ℝ), inferInstance, inferInstance, inferInstance⟩

private noncomputable abbrev ban1ZeroObj : Ban1 :=
  ⟨Fin 0 → ℝ, inferInstance, inferInstance, inferInstance⟩

@[local simp] private lemma ban1_id_toCLM (X : Ban1) :
    (𝟙 X : X ⟶ X).toCLM = ContinuousLinearMap.id ℝ X.carrier := rfl

@[local simp] private lemma ban1_comp_toCLM {X Y Z : Ban1} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toCLM = g.toCLM.comp f.toCLM := rfl

private lemma ban1Hom_ext {X Y : Ban1} {f g : Ban1Hom X Y} (h : f.toCLM = g.toCLM) : f = g := by
  cases f; cases g; simp only [Ban1Hom.mk.injEq]; exact h

private lemma ban1Hom_ext_apply {X Y : Ban1} {f g : X ⟶ Y}
    (h : ∀ x : X.carrier, f.toCLM x = g.toCLM x) : f = g :=
  ban1Hom_ext (ContinuousLinearMap.ext h)

private def ban1Zero (X Y : Ban1) : X ⟶ Y :=
  ⟨0, by simp⟩

@[local simp] private lemma ban1Zero_toCLM (X Y : Ban1) :
    (ban1Zero X Y).toCLM = 0 := rfl

private def ban1Smul (X : Ban1) (t : ℝ) (ht : |t| ≤ 1) : X ⟶ X :=
  ⟨t • ContinuousLinearMap.id ℝ X.carrier, by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖t • x‖ ≤ 1 * ‖x‖
    rw [norm_smul, Real.norm_eq_abs, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg x) ht⟩

@[local simp] private lemma ban1Smul_toCLM (X : Ban1) (t : ℝ) (ht : |t| ≤ 1) :
    (ban1Smul X t ht).toCLM = t • ContinuousLinearMap.id ℝ X.carrier := rfl

private lemma ban1_isZeroObj_iff {Z : Ban1} : IsZeroObj Z ↔ Subsingleton Z.carrier := by
  constructor
  · rintro ⟨hinit, _⟩
    rcases hinit Z with ⟨u⟩
    have hid : (𝟙 Z : Z ⟶ Z) = ban1Zero Z Z := u.uniq (𝟙 Z) |>.trans (u.uniq (ban1Zero Z Z)).symm
    refine ⟨fun a b => ?_⟩
    have ha : a = 0 := by
      have := congrArg (fun f : Z ⟶ Z => f.toCLM a) hid
      simpa using this
    have hb : b = 0 := by
      have := congrArg (fun f : Z ⟶ Z => f.toCLM b) hid
      simpa using this
    rw [ha, hb]
  · intro hsub
    refine ⟨fun Y => ⟨{ default := ban1Zero Z Y, uniq := fun f => ?_ }⟩,
            fun Y => ⟨{ default := ban1Zero Y Z, uniq := fun g => ?_ }⟩⟩
    · apply ban1Hom_ext_apply
      intro z
      rw [hsub.elim z 0, map_zero]
      rfl
    · apply ban1Hom_ext_apply
      intro y
      exact hsub.elim _ _

private lemma ban1_isZeroMorph_iff {X Y : Ban1} {f : X ⟶ Y} :
    IsZeroMorph f ↔ f.toCLM = 0 := by
  constructor
  · rintro ⟨Z, hZ, g, h, rfl⟩
    have hsub : Subsingleton Z.carrier := ban1_isZeroObj_iff.mp hZ
    ext x
    change h.toCLM (g.toCLM x) = 0
    rw [hsub.elim (g.toCLM x) 0, map_zero]
  · intro hf
    have hZ₀ : IsZeroObj ban1ZeroObj := ban1_isZeroObj_iff.mpr inferInstance
    refine ⟨ban1ZeroObj, hZ₀, ban1Zero X ban1ZeroObj, ban1Zero ban1ZeroObj Y, ?_⟩
    apply ban1Hom_ext
    rw [hf]
    ext x
    simp

/-- Every line object `U` in `Ban1` is 1-dimensional with a unit basis vector `u₀`
and a norm-1 coordinate functional `φ`. -/
private lemma ban1_line_exists_basis {U : Ban1} (hU : IsLineObj U) :
    ∃ (u₀ : U.carrier) (φ : StrongDual ℝ U.carrier),
      ‖u₀‖ = 1 ∧ ‖φ‖ = 1 ∧ φ u₀ = 1 ∧ ∀ u : U.carrier, u = (φ u) • u₀ := by
  rcases hU with ⟨hU_nz, hU_epi⟩
  have hnsub : ¬ Subsingleton U.carrier := fun h => hU_nz (ban1_isZeroObj_iff.mpr h)
  have hex : ∃ v : U.carrier, v ≠ 0 := by
    by_contra h
    push Not at h
    exact hnsub ⟨fun a b => by rw [h a, h b]⟩
  rcases hex with ⟨v, hv⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u₀ : U.carrier := ‖v‖⁻¹ • v
  have hu₀_norm : ‖u₀‖ = 1 := by
    simp only [u₀, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hv_pos.ne'
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu₀_norm
    norm_num at hu₀_norm
  have hspan : ∀ u : U.carrier, ∃ t : ℝ, u = t • u₀ := by
    intro u
    by_contra hu_not
    let L : Submodule ℝ U.carrier := Submodule.span ℝ ({u₀} : Set U.carrier)
    have hu_notL : u ∉ (L : Set U.carrier) := by
      intro hmem
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨t, ht⟩
      exact hu_not ⟨t, ht.symm⟩
    have : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton u₀)
    have hLclosed : IsClosed (L : Set U.carrier) := L.closed_of_finiteDimensional
    have hLconv : Convex ℝ (L : Set U.carrier) := L.convex
    rcases geometric_hahn_banach_closed_point hLconv hLclosed hu_notL with ⟨ψ, α, hαL, hαu⟩
    have hα_pos : 0 < α := by
      have h0 := hαL 0 (L.zero_mem)
      rwa [map_zero] at h0
    have hψu_pos : 0 < ψ u := hα_pos.trans hαu
    have hψu₀ : ψ u₀ = 0 := by
      by_contra hne
      let r : ℝ := (α + 1) / ψ u₀
      have hmem : r • u₀ ∈ (L : Set U.carrier) := by
        rw [SetLike.mem_coe, Submodule.mem_span_singleton]
        exact ⟨r, rfl⟩
      have hlt : ψ (r • u₀) < α := hαL (r • u₀) hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
      linarith
    have hψ_ne : ψ ≠ 0 := by
      intro h0
      rw [h0] at hψu_pos
      simp at hψu_pos
    have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ_ne
    let ψ' : StrongDual ℝ U.carrier := ‖ψ‖⁻¹ • ψ
    have hψ'_norm : ‖ψ'‖ ≤ 1 := by
      simp only [ψ', norm_smul, norm_inv, norm_norm]
      rw [inv_mul_cancel₀ hψ_pos.ne']
    let ι : ban1Real ⟶ U :=
      ⟨LinearMap.mkContinuous
        { toFun := fun t : ℝ => t • u₀
          map_add' := fun a b => add_smul a b u₀
          map_smul' := fun r a => by simp [smul_smul] }
        1 (fun t => by simp [norm_smul, hu₀_norm]),
       LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
    have hι_nz : ¬ IsZeroMorph ι := by
      intro hz
      have h0 := ban1_isZeroMorph_iff.mp hz
      have h1 : ι.toCLM (1 : ℝ) = 0 := by rw [h0]; rfl
      have h2 : ι.toCLM (1 : ℝ) = u₀ := by
        change (1 : ℝ) • u₀ = u₀
        exact one_smul ℝ u₀
      exact hu₀_ne (h2.symm.trans h1)
    have : Epi ι := hU_epi ban1Real ι hι_nz
    let f₁ : U ⟶ ban1Real := ⟨ψ', hψ'_norm⟩
    let f₂ : U ⟶ ban1Real := ban1Zero U ban1Real
    have hcomp : ι ≫ f₁ = ι ≫ f₂ := by
      apply ban1Hom_ext_apply
      intro t
      change ψ' (t • u₀) = 0
      simp only [ψ', FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul,
        hψu₀, mul_zero]
    have heq : f₁ = f₂ := (cancel_epi ι).mp hcomp
    have hzero : ψ' u = 0 := by
      have := congrArg (fun k : U ⟶ ban1Real => k.toCLM u) heq
      simpa [f₁, f₂] using this
    have hpos : 0 < ψ' u := by
      simp only [ψ', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hψ_pos) hψu_pos
    linarith
  obtain ⟨φ, hφ_norm, hφ_u₀⟩ := exists_dual_vector ℝ u₀ (by rw [hu₀_norm]; norm_num)
  rw [hu₀_norm] at hφ_u₀
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hφ_u₀
  refine ⟨u₀, φ, hu₀_norm, hφ_norm, hφ_u₀, fun u => ?_⟩
  rcases hspan u with ⟨t, rfl⟩
  rw [map_smul, smul_eq_mul, hφ_u₀, mul_one]

/-- `ban1Real` (= `Ban1.of ℝ`) is a line object in `Ban1`. -/
private lemma ban1_isLineObj_real : IsLineObj ban1Real := by
  refine ⟨fun h => ?_, fun Y f hf => ?_⟩
  · have hsub := ban1_isZeroObj_iff.mp h
    have : (0 : ℝ) = 1 := hsub.elim 0 1
    norm_num at this
  · have hne : f.toCLM ≠ 0 := fun h0 => hf (ban1_isZeroMorph_iff.mpr h0)
    have hex : ∃ y : Y.carrier, f.toCLM y ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (ContinuousLinearMap.ext h)
    rcases hex with ⟨y, hy⟩
    refine ⟨fun {Z} g₁ g₂ hcomp => ?_⟩
    apply ban1Hom_ext_apply
    intro r
    let y' : Y.carrier := (r / f.toCLM y) • y
    have hfy' : f.toCLM y' = r := by
      simp only [y', map_smul, smul_eq_mul]
      exact div_mul_cancel₀ r hy
    have h1 := congrArg (fun k : Y ⟶ Z => k.toCLM y') hcomp
    change g₁.toCLM (f.toCLM y') = g₂.toCLM (f.toCLM y') at h1
    rwa [hfy'] at h1

section LineObjectAlgebra

variable {U : Ban1} {u₀ : U.carrier} {φ : StrongDual ℝ U.carrier}

private lemma line_toCLM_apply (hcoord : ∀ u : U.carrier, u = (φ u) • u₀)
    {X : Ban1} (f : U ⟶ X) (u : U.carrier) :
    f.toCLM u = (φ u) • f.toCLM u₀ := by
  conv_lhs => rw [hcoord u]
  rw [map_smul]

private lemma line_hom_ext (hcoord : ∀ u : U.carrier, u = (φ u) • u₀)
    {X : Ban1} {f g : U ⟶ X} (h : f.toCLM u₀ = g.toCLM u₀) : f = g := by
  apply ban1Hom_ext_apply
  intro u
  rw [line_toCLM_apply hcoord f u, line_toCLM_apply hcoord g u, h]

private lemma line_norm_eval_le_one (hu₀ : ‖u₀‖ = 1) {X : Ban1} (f : U ⟶ X) :
    ‖f.toCLM u₀‖ ≤ 1 := by
  calc ‖f.toCLM u₀‖ ≤ ‖f.toCLM‖ * ‖u₀‖ := f.toCLM.le_opNorm u₀
    _ = ‖f.toCLM‖ := by rw [hu₀, mul_one]
    _ ≤ 1 := f.norm_le_one

private noncomputable def lineMap (hφ_norm : ‖φ‖ = 1) {X : Ban1} (x : X.carrier) (hx : ‖x‖ ≤ 1) :
    U ⟶ X :=
  ⟨φ.smulRight x, by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, one_mul]
    calc |φ u| * ‖x‖ ≤ (‖φ‖ * ‖u‖) * 1 := by
          gcongr
          simpa [Real.norm_eq_abs] using φ.le_opNorm u
      _ = ‖u‖ := by rw [hφ_norm, one_mul, mul_one]⟩

private lemma lineMap_apply_u₀ (hφ_norm : ‖φ‖ = 1) (hφ_u₀ : φ u₀ = 1)
    {X : Ban1} (x : X.carrier) (hx : ‖x‖ ≤ 1) :
    (lineMap hφ_norm x hx).toCLM u₀ = x := by
  simp [lineMap, hφ_u₀]

private lemma lineScalar_apply (hcoord : ∀ u : U.carrier, u = (φ u) • u₀)
    (s : U ⟶ U) (u : U.carrier) :
    s.toCLM u = (φ (s.toCLM u₀)) • u := by
  calc s.toCLM u = (φ u) • s.toCLM u₀ := line_toCLM_apply hcoord s u
    _ = (φ u) • ((φ (s.toCLM u₀)) • u₀) := congrArg ((φ u) • ·) (hcoord (s.toCLM u₀))
    _ = (φ (s.toCLM u₀)) • ((φ u) • u₀) := smul_comm _ _ _
    _ = (φ (s.toCLM u₀)) • u := by rw [← hcoord u]

private lemma lineScalar_inj (hcoord : ∀ u : U.carrier, u = (φ u) • u₀)
    {s₁ s₂ : U ⟶ U} (h : φ (s₁.toCLM u₀) = φ (s₂.toCLM u₀)) : s₁ = s₂ := by
  apply ban1Hom_ext_apply
  intro u
  rw [lineScalar_apply hcoord s₁ u, lineScalar_apply hcoord s₂ u, h]

private lemma lineScalar_comp (hcoord : ∀ u : U.carrier, u = (φ u) • u₀)
    (s₁ s₂ : U ⟶ U) :
    φ ((s₁ ≫ s₂).toCLM u₀) = φ (s₁.toCLM u₀) * φ (s₂.toCLM u₀) := by
  change φ (s₂.toCLM (s₁.toCLM u₀)) = _
  rw [lineScalar_apply hcoord s₂ (s₁.toCLM u₀), map_smul, smul_eq_mul, mul_comm]

private lemma lineScalar_ban1Smul (hφ_u₀ : φ u₀ = 1) (t : ℝ) (ht : |t| ≤ 1) :
    φ ((ban1Smul U t ht).toCLM u₀) = t := by
  simp [ban1Smul, hφ_u₀]

private lemma abs_lineScalar_le_one (hu₀ : ‖u₀‖ = 1) (hφ_norm : ‖φ‖ = 1) (s : U ⟶ U) :
    |φ (s.toCLM u₀)| ≤ 1 := by
  calc |φ (s.toCLM u₀)| = ‖φ (s.toCLM u₀)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ‖ * ‖s.toCLM u₀‖ := φ.le_opNorm _
    _ = ‖s.toCLM u₀‖ := by rw [hφ_norm, one_mul]
    _ ≤ 1 := line_norm_eval_le_one hu₀ s

private lemma line_isNegInvolution_iff (hφ_u₀ : φ u₀ = 1)
    (hcoord : ∀ u : U.carrier, u = (φ u) • u₀) (ν : U ⟶ U) :
    IsNegInvolution ν ↔ φ (ν.toCLM u₀) = -1 := by
  constructor
  · rintro ⟨hsq, hne⟩
    have hmul : φ (ν.toCLM u₀) * φ (ν.toCLM u₀) = 1 := by
      have := congrArg (fun k : U ⟶ U => φ (k.toCLM u₀)) hsq
      rw [lineScalar_comp hcoord] at this
      simpa [hφ_u₀] using this
    have h1 : (φ (ν.toCLM u₀) - 1) * (φ (ν.toCLM u₀) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hpos | hneg
    · exfalso
      apply hne
      apply lineScalar_inj hcoord
      have : φ ((𝟙 U : U ⟶ U).toCLM u₀) = 1 := hφ_u₀
      linarith
    · linarith
  · intro hval
    refine ⟨lineScalar_inj hcoord ?_, ?_⟩
    · rw [lineScalar_comp hcoord, hval]
      simp [hφ_u₀]
    · intro hid
      have := congrArg (fun k : U ⟶ U => φ (k.toCLM u₀)) hid
      change φ (ν.toCLM u₀) = φ u₀ at this
      linarith

private lemma line_isSquareScalar_iff (hu₀ : ‖u₀‖ = 1) (hφ_norm : ‖φ‖ = 1) (hφ_u₀ : φ u₀ = 1)
    (hcoord : ∀ u : U.carrier, u = (φ u) • u₀) (s : U ⟶ U) :
    IsSquareScalar s ↔ 0 ≤ φ (s.toCLM u₀) := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [lineScalar_comp hcoord]
    exact mul_self_nonneg _
  · intro hnonneg
    have hle1 : φ (s.toCLM u₀) ≤ 1 := (abs_le.mp (abs_lineScalar_le_one hu₀ hφ_norm s)).2
    let r : ℝ := Real.sqrt (φ (s.toCLM u₀))
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_le1 : r ≤ 1 := by
      have := Real.sqrt_le_sqrt hle1
      simpa [r] using this
    have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hr_le1⟩
    refine ⟨ban1Smul U r hr_abs, lineScalar_inj hcoord ?_⟩
    rw [lineScalar_comp hcoord, lineScalar_ban1Smul hφ_u₀, Real.mul_self_sqrt hnonneg]

private lemma line_leScalar_iff (hu₀ : ‖u₀‖ = 1) (hφ_norm : ‖φ‖ = 1) (hφ_u₀ : φ u₀ = 1)
    (hcoord : ∀ u : U.carrier, u = (φ u) • u₀) {s₁ s₂ : U ⟶ U}
    (hs₁ : 0 ≤ φ (s₁.toCLM u₀)) (hs₂ : 0 ≤ φ (s₂.toCLM u₀)) :
    LeScalar s₁ s₂ ↔ φ (s₁.toCLM u₀) ≤ φ (s₂.toCLM u₀) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [lineScalar_comp hcoord]
    have hu_le1 : φ (u.toCLM u₀) ≤ 1 := (abs_le.mp (abs_lineScalar_le_one hu₀ hφ_norm u)).2
    exact mul_le_of_le_one_left hs₂ hu_le1
  · intro hle
    by_cases hzero : φ (s₂.toCLM u₀) = 0
    · have hs₁0 : φ (s₁.toCLM u₀) = 0 := le_antisymm (hle.trans_eq hzero) hs₁
      refine ⟨𝟙 U, ⟨𝟙 U, by simp⟩, lineScalar_inj hcoord ?_⟩
      rw [lineScalar_comp hcoord, hs₁0, hzero, mul_zero]
    · have hs₂_pos : 0 < φ (s₂.toCLM u₀) := lt_of_le_of_ne hs₂ (Ne.symm hzero)
      let r : ℝ := φ (s₁.toCLM u₀) / φ (s₂.toCLM u₀)
      have hr_nonneg : 0 ≤ r := div_nonneg hs₁ hs₂_pos.le
      have hr_le1 : r ≤ 1 := (div_le_one hs₂_pos).mpr hle
      have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hr_le1⟩
      refine ⟨ban1Smul U r hr_abs,
        (line_isSquareScalar_iff hu₀ hφ_norm hφ_u₀ hcoord _).mpr (by
          rw [lineScalar_ban1Smul hφ_u₀]; exact hr_nonneg),
        lineScalar_inj hcoord ?_⟩
      rw [lineScalar_comp hcoord, lineScalar_ban1Smul hφ_u₀]
      exact (div_mul_cancel₀ _ hzero).symm

private lemma line_factorsThrough_iff (hu₀ : ‖u₀‖ = 1) (hφ_norm : ‖φ‖ = 1) (hφ_u₀ : φ u₀ = 1)
    (hcoord : ∀ u : U.carrier, u = (φ u) • u₀) {X : Ban1} (f : U ⟶ X) {s : U ⟶ U}
    (hs : 0 ≤ φ (s.toCLM u₀)) :
    FactorsThrough f s ↔ ‖f.toCLM u₀‖ ≤ φ (s.toCLM u₀) := by
  constructor
  · rintro ⟨g, rfl⟩
    change ‖g.toCLM (s.toCLM u₀)‖ ≤ _
    conv_lhs => rw [lineScalar_apply hcoord s u₀]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    exact mul_le_of_le_one_right hs (line_norm_eval_le_one hu₀ g)
  · intro hle
    by_cases hzero : φ (s.toCLM u₀) = 0
    · have hf0 : f.toCLM u₀ = 0 := norm_eq_zero.mp (le_antisymm (hle.trans_eq hzero) (norm_nonneg _))
      refine ⟨ban1Zero U X, line_hom_ext hcoord ?_⟩
      change f.toCLM u₀ = (ban1Zero U X).toCLM (s.toCLM u₀)
      simp [ban1Zero, hf0]
    · have hs_pos : 0 < φ (s.toCLM u₀) := lt_of_le_of_ne hs (Ne.symm hzero)
      let x : X.carrier := (φ (s.toCLM u₀))⁻¹ • f.toCLM u₀
      have hx_norm : ‖x‖ ≤ 1 := by
        simp only [x, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs_pos]
        rw [inv_mul_le_iff₀ hs_pos, mul_one]
        exact hle
      refine ⟨lineMap hφ_norm x hx_norm, line_hom_ext hcoord ?_⟩
      change f.toCLM u₀ = (lineMap hφ_norm x hx_norm).toCLM (s.toCLM u₀)
      rw [lineScalar_apply hcoord s u₀, map_smul, lineMap_apply_u₀ hφ_norm hφ_u₀]
      simp only [x, smul_smul, mul_inv_cancel₀ hzero, one_smul]

private lemma line_isCatNorm_iff (hu₀ : ‖u₀‖ = 1) (hφ_norm : ‖φ‖ = 1) (hφ_u₀ : φ u₀ = 1)
    (hcoord : ∀ u : U.carrier, u = (φ u) • u₀) {X : Ban1} (f : U ⟶ X) (s : U ⟶ U) :
    IsCatNorm f s ↔ φ (s.toCLM u₀) = ‖f.toCLM u₀‖ := by
  constructor
  · rintro ⟨hsq, hfac, hmin⟩
    have hs_nonneg : 0 ≤ φ (s.toCLM u₀) :=
      (line_isSquareScalar_iff hu₀ hφ_norm hφ_u₀ hcoord s).mp hsq
    have hge : ‖f.toCLM u₀‖ ≤ φ (s.toCLM u₀) :=
      (line_factorsThrough_iff hu₀ hφ_norm hφ_u₀ hcoord f hs_nonneg).mp hfac
    have hfn_le1 : |‖f.toCLM u₀‖| ≤ 1 := by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact line_norm_eval_le_one hu₀ f
    let t : U ⟶ U := ban1Smul U ‖f.toCLM u₀‖ hfn_le1
    have ht_val : φ (t.toCLM u₀) = ‖f.toCLM u₀‖ := lineScalar_ban1Smul hφ_u₀ _ _
    have ht_sq : IsSquareScalar t :=
      (line_isSquareScalar_iff hu₀ hφ_norm hφ_u₀ hcoord t).mpr (by rw [ht_val]; exact norm_nonneg _)
    have ht_fac : FactorsThrough f t :=
      (line_factorsThrough_iff hu₀ hφ_norm hφ_u₀ hcoord f (by rw [ht_val]; exact norm_nonneg _)).mpr
        (by rw [ht_val])
    have hle : φ (s.toCLM u₀) ≤ φ (t.toCLM u₀) :=
      (line_leScalar_iff hu₀ hφ_norm hφ_u₀ hcoord hs_nonneg (by rw [ht_val]; exact norm_nonneg _)).mp
        (hmin t ht_sq ht_fac)
    rw [ht_val] at hle
    exact le_antisymm hle hge
  · intro heq
    have hs_nonneg : 0 ≤ φ (s.toCLM u₀) := by rw [heq]; exact norm_nonneg _
    refine ⟨(line_isSquareScalar_iff hu₀ hφ_norm hφ_u₀ hcoord s).mpr hs_nonneg,
            (line_factorsThrough_iff hu₀ hφ_norm hφ_u₀ hcoord f hs_nonneg).mpr heq.ge, ?_⟩
    intro t ht_sq ht_fac
    have ht_nonneg : 0 ≤ φ (t.toCLM u₀) :=
      (line_isSquareScalar_iff hu₀ hφ_norm hφ_u₀ hcoord t).mp ht_sq
    have hle : ‖f.toCLM u₀‖ ≤ φ (t.toCLM u₀) :=
      (line_factorsThrough_iff hu₀ hφ_norm hφ_u₀ hcoord f ht_nonneg).mp ht_fac
    exact (line_leScalar_iff hu₀ hφ_norm hφ_u₀ hcoord hs_nonneg ht_nonneg).mpr (heq.trans_le hle)

/-- Universal midpoint formula in `Ban1`: for any line object `U` and any midpoint witness
`(i₁, i₂, c)`, `IsMidpoint i₁ i₂ c f g m` implies `m(u₀) = (1/2) • (f(u₀) + g(u₀))`. -/
private lemma ban1_isMidpoint_eval (hφ_u₀ : φ u₀ = 1)
    (hcoord : ∀ u : U.carrier, u = (φ u) • u₀)
    {S : Ban1} {i₁ i₂ c : U ⟶ S} (hMW : IsMidpointWitness i₁ i₂ c)
    {Y : Ban1} {f g m : U ⟶ Y} (hm : IsMidpoint i₁ i₂ c f g m) :
    m.toCLM u₀ = (1 / 2 : ℝ) • (f.toCLM u₀ + g.toCLM u₀) := by
  rcases hMW with ⟨hcop, hcod, hsw⟩
  rcases hcop U (𝟙 U) (𝟙 U) with ⟨d, ⟨hd₁, hd₂⟩, _⟩
  have hcd : c ≫ d = 𝟙 U := hcod d hd₁ hd₂
  rcases hcop S i₂ i₁ with ⟨sw, ⟨hsw₁, hsw₂⟩, _⟩
  have hcsw : c ≫ sw = c := hsw sw hsw₁ hsw₂
  rcases hcop U (𝟙 U) (ban1Zero U U) with ⟨p₁, ⟨hp₁₁, hp₁₂⟩, _⟩
  rcases hcop U (ban1Zero U U) (𝟙 U) with ⟨p₂, ⟨hp₂₁, hp₂₂⟩, hp₂_uniq⟩
  have hsw_p₁ : sw ≫ p₁ = p₂ := by
    apply hp₂_uniq (sw ≫ p₁)
    refine ⟨?_, ?_⟩
    · rw [← Category.assoc, hsw₁, hp₁₂]
    · rw [← Category.assoc, hsw₂, hp₁₁]
  have hcp_eq : c ≫ p₁ = c ≫ p₂ := by
    calc c ≫ p₁ = (c ≫ sw) ≫ p₁ := by rw [hcsw]
      _ = c ≫ (sw ≫ p₁) := Category.assoc _ _ _
      _ = c ≫ p₂ := by rw [hsw_p₁]
  have hdecomp : ∀ {W : Ban1} (f₁ g₁ : U ⟶ W) (k : S ⟶ W),
      i₁ ≫ k = f₁ → i₂ ≫ k = g₁ →
      k.toCLM = f₁.toCLM.comp p₁.toCLM + g₁.toCLM.comp p₂.toCLM := by
    intro W f₁ g₁ k hk₁ hk₂
    let k₁ : S ⟶ W :=
      ⟨(1 / 2 : ℝ) • k.toCLM, by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => ?_
        change ‖(1 / 2 : ℝ) • k.toCLM s‖ ≤ 1 * ‖s‖
        rw [norm_smul, Real.norm_eq_abs, one_mul]
        have h1 : ‖k.toCLM s‖ ≤ ‖s‖ :=
          (k.toCLM.le_opNorm s).trans (mul_le_of_le_one_left (norm_nonneg s) k.norm_le_one)
        have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [hhalf]
        linarith [norm_nonneg s]⟩
    let k₂ : S ⟶ W :=
      ⟨(1 / 2 : ℝ) • (f₁.toCLM.comp p₁.toCLM + g₁.toCLM.comp p₂.toCLM), by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => ?_
        change ‖(1 / 2 : ℝ) • (f₁.toCLM (p₁.toCLM s) + g₁.toCLM (p₂.toCLM s))‖ ≤ 1 * ‖s‖
        rw [norm_smul, Real.norm_eq_abs, one_mul]
        have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [hhalf]
        have hf1 : ‖f₁.toCLM (p₁.toCLM s)‖ ≤ ‖s‖ := by
          calc ‖f₁.toCLM (p₁.toCLM s)‖ ≤ ‖f₁.toCLM‖ * ‖p₁.toCLM s‖ := f₁.toCLM.le_opNorm _
            _ ≤ 1 * ‖p₁.toCLM s‖ := mul_le_mul_of_nonneg_right f₁.norm_le_one (norm_nonneg _)
            _ = ‖p₁.toCLM s‖ := one_mul _
            _ ≤ ‖p₁.toCLM‖ * ‖s‖ := p₁.toCLM.le_opNorm _
            _ ≤ 1 * ‖s‖ := mul_le_mul_of_nonneg_right p₁.norm_le_one (norm_nonneg _)
            _ = ‖s‖ := one_mul _
        have hg1 : ‖g₁.toCLM (p₂.toCLM s)‖ ≤ ‖s‖ := by
          calc ‖g₁.toCLM (p₂.toCLM s)‖ ≤ ‖g₁.toCLM‖ * ‖p₂.toCLM s‖ := g₁.toCLM.le_opNorm _
            _ ≤ 1 * ‖p₂.toCLM s‖ := mul_le_mul_of_nonneg_right g₁.norm_le_one (norm_nonneg _)
            _ = ‖p₂.toCLM s‖ := one_mul _
            _ ≤ ‖p₂.toCLM‖ * ‖s‖ := p₂.toCLM.le_opNorm _
            _ ≤ 1 * ‖s‖ := mul_le_mul_of_nonneg_right p₂.norm_le_one (norm_nonneg _)
            _ = ‖s‖ := one_mul _
        have htri := norm_add_le (f₁.toCLM (p₁.toCLM s)) (g₁.toCLM (p₂.toCLM s))
        linarith⟩
    rcases hcop W (i₁ ≫ k₁) (i₂ ≫ k₁) with ⟨kstar, _, huniq⟩
    have hk₁_eq : k₁ = kstar := huniq k₁ ⟨rfl, rfl⟩
    have hk₂_eq : k₂ = kstar := by
      apply huniq k₂
      refine ⟨ban1Hom_ext_apply fun u => ?_, ban1Hom_ext_apply fun u => ?_⟩
      · change (1 / 2 : ℝ) • (f₁.toCLM ((i₁ ≫ p₁).toCLM u) + g₁.toCLM ((i₁ ≫ p₂).toCLM u)) =
          (1 / 2 : ℝ) • (i₁ ≫ k).toCLM u
        rw [hp₁₁, hp₂₁, hk₁]
        simp
      · change (1 / 2 : ℝ) • (f₁.toCLM ((i₂ ≫ p₁).toCLM u) + g₁.toCLM ((i₂ ≫ p₂).toCLM u)) =
          (1 / 2 : ℝ) • (i₂ ≫ k).toCLM u
        rw [hp₁₂, hp₂₂, hk₂]
        simp
    have hkeq : k₁.toCLM = k₂.toCLM := congrArg Ban1Hom.toCLM (hk₁_eq.trans hk₂_eq.symm)
    ext s
    have hs := congrArg (fun T : S.carrier →L[ℝ] W.carrier => (2 : ℝ) • T s) hkeq
    change (2 : ℝ) • ((1 / 2 : ℝ) • k.toCLM s) =
      (2 : ℝ) • ((1 / 2 : ℝ) • (f₁.toCLM.comp p₁.toCLM + g₁.toCLM.comp p₂.toCLM) s) at hs
    rw [smul_smul, smul_smul] at hs
    norm_num at hs
    exact hs
  have hd_clm : d.toCLM = p₁.toCLM + p₂.toCLM := by
    have := hdecomp (𝟙 U) (𝟙 U) d hd₁ hd₂
    simpa using this
  have hsum_scalar : φ ((c ≫ p₁).toCLM u₀) + φ ((c ≫ p₂).toCLM u₀) = 1 := by
    have h1 : d.toCLM (c.toCLM u₀) = u₀ := congrArg (fun k : U ⟶ U => k.toCLM u₀) hcd
    rw [hd_clm] at h1
    change p₁.toCLM (c.toCLM u₀) + p₂.toCLM (c.toCLM u₀) = u₀ at h1
    have h2 := congrArg φ h1
    rw [map_add, hφ_u₀] at h2
    exact h2
  have hcp_val : φ ((c ≫ p₁).toCLM u₀) = 1 / 2 := by
    have hsame : φ ((c ≫ p₁).toCLM u₀) = φ ((c ≫ p₂).toCLM u₀) :=
      congrArg (fun k : U ⟶ U => φ (k.toCLM u₀)) hcp_eq
    linarith
  have hp₁_cu₀ : p₁.toCLM (c.toCLM u₀) = (1 / 2 : ℝ) • u₀ := by
    have h1 : (c ≫ p₁).toCLM u₀ = (φ ((c ≫ p₁).toCLM u₀)) • u₀ := hcoord _
    rw [hcp_val] at h1
    exact h1
  have hp₂_cu₀ : p₂.toCLM (c.toCLM u₀) = (1 / 2 : ℝ) • u₀ := by
    have h1 : (c ≫ p₂).toCLM u₀ = (c ≫ p₁).toCLM u₀ :=
      congrArg (fun k : U ⟶ U => k.toCLM u₀) hcp_eq.symm
    exact h1.trans hp₁_cu₀
  rcases hm with ⟨k, hk₁, hk₂, rfl⟩
  have hk_clm := hdecomp f g k hk₁ hk₂
  change k.toCLM (c.toCLM u₀) = _
  rw [hk_clm]
  change f.toCLM (p₁.toCLM (c.toCLM u₀)) + g.toCLM (p₂.toCLM (c.toCLM u₀)) = _
  rw [hp₁_cu₀, hp₂_cu₀, map_smul, map_smul, smul_add]

end LineObjectAlgebra

/-- Standard binary coproduct `ℝ ⊕₁ ℝ` (`WithLp 1 (ℝ × ℝ)`) and its midpoint witness in `Ban1`. -/
private noncomputable def stdI1 : ban1Real ⟶ ban1L1Prod :=
  ⟨LinearMap.mkContinuous
    { toFun := fun t : ℝ => WithLp.toLp 1 (t, (0 : ℝ))
      map_add' := fun a b => WithLp.ofLp_injective 1 (Prod.ext rfl (by simp))
      map_smul' := fun r a => WithLp.ofLp_injective 1 (Prod.ext rfl (by simp)) }
    1 (fun t => by
      rw [WithLp.prod_norm_eq_of_L1]
      simp),
   LinearMap.mkContinuous_norm_le _ zero_le_one _⟩

private noncomputable def stdI2 : ban1Real ⟶ ban1L1Prod :=
  ⟨LinearMap.mkContinuous
    { toFun := fun t : ℝ => WithLp.toLp 1 ((0 : ℝ), t)
      map_add' := fun a b => WithLp.ofLp_injective 1 (Prod.ext (by simp) rfl)
      map_smul' := fun r a => WithLp.ofLp_injective 1 (Prod.ext (by simp) rfl) }
    1 (fun t => by
      rw [WithLp.prod_norm_eq_of_L1]
      simp),
   LinearMap.mkContinuous_norm_le _ zero_le_one _⟩

private noncomputable def stdC : ban1Real ⟶ ban1L1Prod :=
  ⟨LinearMap.mkContinuous
    { toFun := fun t : ℝ => WithLp.toLp 1 (t / 2, t / 2)
      map_add' := fun a b => WithLp.ofLp_injective 1
        (Prod.ext (by change (a + b) / 2 = a / 2 + b / 2; ring)
                  (by change (a + b) / 2 = a / 2 + b / 2; ring))
      map_smul' := fun r a => WithLp.ofLp_injective 1
        (Prod.ext (by change (r * a) / 2 = r * (a / 2); ring)
                  (by change (r * a) / 2 = r * (a / 2); ring)) }
    1 (fun t => by
      rw [WithLp.prod_norm_eq_of_L1]
      change |t / 2| + |t / 2| ≤ 1 * |t|
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      linarith),
   LinearMap.mkContinuous_norm_le _ zero_le_one _⟩

private lemma withLp_prod_decomp (p : WithLp 1 (ℝ × ℝ)) :
    p = p.fst • stdI1.toCLM 1 + p.snd • stdI2.toCLM 1 :=
  WithLp.ofLp_injective 1
    (Prod.ext (by change p.fst = p.fst * 1 + p.snd * 0; ring)
              (by change p.snd = p.fst * 0 + p.snd * 1; ring))

private lemma std_isBinaryCoprod : IsBinaryCoprod stdI1 stdI2 := by
  intro Y f g
  have hf1 : ‖f.toCLM (1 : ℝ)‖ ≤ 1 := by
    calc ‖f.toCLM (1 : ℝ)‖ ≤ ‖f.toCLM‖ * ‖(1 : ℝ)‖ := f.toCLM.le_opNorm 1
      _ = ‖f.toCLM‖ := by simp
      _ ≤ 1 := f.norm_le_one
  have hg1 : ‖g.toCLM (1 : ℝ)‖ ≤ 1 := by
    calc ‖g.toCLM (1 : ℝ)‖ ≤ ‖g.toCLM‖ * ‖(1 : ℝ)‖ := g.toCLM.le_opNorm 1
      _ = ‖g.toCLM‖ := by simp
      _ ≤ 1 := g.norm_le_one
  let h : ban1L1Prod ⟶ Y :=
    ⟨LinearMap.mkContinuous
      { toFun := fun p : WithLp 1 (ℝ × ℝ) => p.fst • f.toCLM 1 + p.snd • g.toCLM 1
        map_add' := fun p q => by
          change (p.fst + q.fst) • f.toCLM 1 + (p.snd + q.snd) • g.toCLM 1 = _
          rw [add_smul, add_smul]
          abel
        map_smul' := fun r p => by
          change (r * p.fst) • f.toCLM 1 + (r * p.snd) • g.toCLM 1 =
            r • (p.fst • f.toCLM 1 + p.snd • g.toCLM 1)
          rw [smul_add, mul_smul, mul_smul] }
      1 (fun p => by
        rw [one_mul, WithLp.prod_norm_eq_of_L1]
        calc ‖p.fst • f.toCLM 1 + p.snd • g.toCLM 1‖
            ≤ ‖p.fst • f.toCLM 1‖ + ‖p.snd • g.toCLM 1‖ := norm_add_le _ _
          _ = ‖p.fst‖ * ‖f.toCLM 1‖ + ‖p.snd‖ * ‖g.toCLM 1‖ := by rw [norm_smul, norm_smul]
          _ ≤ ‖p.fst‖ * 1 + ‖p.snd‖ * 1 := by gcongr
          _ = ‖p.fst‖ + ‖p.snd‖ := by ring),
     LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
  refine ⟨h, ⟨?_, ?_⟩, ?_⟩
  · apply ban1Hom_ext_apply
    intro t
    change t • f.toCLM 1 + (0 : ℝ) • g.toCLM 1 = f.toCLM t
    rw [zero_smul, add_zero, ← map_smul, smul_eq_mul, mul_one]
  · apply ban1Hom_ext_apply
    intro t
    change (0 : ℝ) • f.toCLM 1 + t • g.toCLM 1 = g.toCLM t
    rw [zero_smul, zero_add, ← map_smul, smul_eq_mul, mul_one]
  · intro h' ⟨hh'₁, hh'₂⟩
    apply ban1Hom_ext_apply
    intro p
    conv_lhs => rw [withLp_prod_decomp p]
    rw [map_add, map_smul, map_smul]
    have h1 : h'.toCLM (stdI1.toCLM 1) = f.toCLM 1 :=
      congrArg (fun k : ban1Real ⟶ Y => k.toCLM 1) hh'₁
    have h2 : h'.toCLM (stdI2.toCLM 1) = g.toCLM 1 :=
      congrArg (fun k : ban1Real ⟶ Y => k.toCLM 1) hh'₂
    rw [h1, h2]
    rfl

private lemma std_isMidpointWitness : IsMidpointWitness stdI1 stdI2 stdC := by
  refine ⟨std_isBinaryCoprod, ?_, ?_⟩
  · intro d hd₁ hd₂
    apply ban1Hom_ext_apply
    intro t
    have hct : stdC.toCLM t = (t / 2) • stdI1.toCLM 1 + (t / 2) • stdI2.toCLM 1 :=
      WithLp.ofLp_injective 1
        (Prod.ext (by change t / 2 = t / 2 * 1 + t / 2 * 0; ring)
                  (by change t / 2 = t / 2 * 0 + t / 2 * 1; ring))
    change d.toCLM (stdC.toCLM t) = t
    rw [hct, map_add, map_smul, map_smul]
    have h1 : d.toCLM (stdI1.toCLM 1) = 1 :=
      congrArg (fun k : ban1Real ⟶ ban1Real => k.toCLM 1) hd₁
    have h2 : d.toCLM (stdI2.toCLM 1) = 1 :=
      congrArg (fun k : ban1Real ⟶ ban1Real => k.toCLM 1) hd₂
    rw [h1, h2]
    change t / 2 * 1 + t / 2 * 1 = t
    ring
  · intro sw hsw₁ hsw₂
    apply ban1Hom_ext_apply
    intro t
    have hct : stdC.toCLM t = (t / 2) • stdI1.toCLM 1 + (t / 2) • stdI2.toCLM 1 :=
      WithLp.ofLp_injective 1
        (Prod.ext (by change t / 2 = t / 2 * 1 + t / 2 * 0; ring)
                  (by change t / 2 = t / 2 * 0 + t / 2 * 1; ring))
    change sw.toCLM (stdC.toCLM t) = stdC.toCLM t
    rw [hct, map_add, map_smul, map_smul]
    have h1 : sw.toCLM (stdI1.toCLM 1) = stdI2.toCLM 1 :=
      congrArg (fun k : ban1Real ⟶ ban1L1Prod => k.toCLM 1) hsw₁
    have h2 : sw.toCLM (stdI2.toCLM 1) = stdI1.toCLM 1 :=
      congrArg (fun k : ban1Real ⟶ ban1L1Prod => k.toCLM 1) hsw₂
    rw [h1, h2, add_comm]

private lemma ban1_parallelogram_of_isCategoricalHilbert (X : Ban1)
    (hX : IsCategoricalHilbert X) :
    ∀ x y : X.carrier, ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
  rcases hX with ⟨U, S, i₁, i₂, c, ν, h, z, hU, hMW, hν, hz, hhalf, hpara⟩
  rcases ban1_line_exists_basis hU with ⟨u₀, φ, hu₀, hφ_norm, hφ_u₀, hcoord⟩
  have hν_val : φ (ν.toCLM u₀) = -1 := (line_isNegInvolution_iff hφ_u₀ hcoord ν).mp hν
  have hz_clm : z.toCLM = 0 := ban1_isZeroMorph_iff.mp hz
  have hh_u₀ : h.toCLM u₀ = (1 / 2 : ℝ) • u₀ := by
    have := ban1_isMidpoint_eval hφ_u₀ hcoord hMW hhalf
    simpa [hz_clm] using this
  have hh_val : φ (h.toCLM u₀) = 1 / 2 := by
    rw [hh_u₀, map_smul, smul_eq_mul, hφ_u₀, mul_one]
  have hunit : ∀ x y : X.carrier, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
    intro x y hx hy
    let f : U ⟶ X := lineMap hφ_norm x hx
    let g : U ⟶ X := lineMap hφ_norm y hy
    have hfu₀ : f.toCLM u₀ = x := lineMap_apply_u₀ hφ_norm hφ_u₀ x hx
    have hgu₀ : g.toCLM u₀ = y := lineMap_apply_u₀ hφ_norm hφ_u₀ y hy
    rcases hMW.1 X f g with ⟨k_fg, ⟨hk_fg1, hk_fg2⟩, _⟩
    let mf : U ⟶ X := c ≫ k_fg
    have hmf : IsMidpoint i₁ i₂ c f g mf := ⟨k_fg, hk_fg1, hk_fg2, rfl⟩
    have hmf_u₀ : mf.toCLM u₀ = (1 / 2 : ℝ) • (x + y) := by
      have := ban1_isMidpoint_eval hφ_u₀ hcoord hMW hmf
      rwa [hfu₀, hgu₀] at this
    rcases hMW.1 X f (ν ≫ g) with ⟨k_df, ⟨hk_df1, hk_df2⟩, _⟩
    let df : U ⟶ X := c ≫ k_df
    have hdf : IsMidpoint i₁ i₂ c f (ν ≫ g) df := ⟨k_df, hk_df1, hk_df2, rfl⟩
    have hνg_u₀ : (ν ≫ g).toCLM u₀ = -y := by
      change g.toCLM (ν.toCLM u₀) = -y
      rw [lineScalar_apply hcoord ν u₀, hν_val, map_smul, hgu₀, neg_one_smul]
    have hdf_u₀ : df.toCLM u₀ = (1 / 2 : ℝ) • (x - y) := by
      have := ban1_isMidpoint_eval hφ_u₀ hcoord hMW hdf
      rw [hfu₀, hνg_u₀, ← sub_eq_add_neg] at this
      exact this
    have ha_abs : |‖f.toCLM u₀‖| ≤ 1 := by
      rw [abs_of_nonneg (norm_nonneg _)]; exact line_norm_eval_le_one hu₀ f
    have hb_abs : |‖g.toCLM u₀‖| ≤ 1 := by
      rw [abs_of_nonneg (norm_nonneg _)]; exact line_norm_eval_le_one hu₀ g
    have hp_abs : |‖mf.toCLM u₀‖| ≤ 1 := by
      rw [abs_of_nonneg (norm_nonneg _)]; exact line_norm_eval_le_one hu₀ mf
    have hq_abs : |‖df.toCLM u₀‖| ≤ 1 := by
      rw [abs_of_nonneg (norm_nonneg _)]; exact line_norm_eval_le_one hu₀ df
    let a : U ⟶ U := ban1Smul U ‖f.toCLM u₀‖ ha_abs
    let b : U ⟶ U := ban1Smul U ‖g.toCLM u₀‖ hb_abs
    let p : U ⟶ U := ban1Smul U ‖mf.toCLM u₀‖ hp_abs
    let q : U ⟶ U := ban1Smul U ‖df.toCLM u₀‖ hq_abs
    have ha : IsCatNorm f a :=
      (line_isCatNorm_iff hu₀ hφ_norm hφ_u₀ hcoord f a).mpr (lineScalar_ban1Smul hφ_u₀ _ _)
    have hb : IsCatNorm g b :=
      (line_isCatNorm_iff hu₀ hφ_norm hφ_u₀ hcoord g b).mpr (lineScalar_ban1Smul hφ_u₀ _ _)
    have hp : IsCatNorm mf p :=
      (line_isCatNorm_iff hu₀ hφ_norm hφ_u₀ hcoord mf p).mpr (lineScalar_ban1Smul hφ_u₀ _ _)
    have hq : IsCatNorm df q :=
      (line_isCatNorm_iff hu₀ hφ_norm hφ_u₀ hcoord df q).mpr (lineScalar_ban1Smul hφ_u₀ _ _)
    rcases hMW.1 U (p ≫ p) (q ≫ q) with ⟨k_lhs, ⟨hk_lhs1, hk_lhs2⟩, _⟩
    let lhs : U ⟶ U := c ≫ k_lhs
    have hlhs : IsMidpoint i₁ i₂ c (p ≫ p) (q ≫ q) lhs := ⟨k_lhs, hk_lhs1, hk_lhs2, rfl⟩
    rcases hMW.1 U (a ≫ a) (b ≫ b) with ⟨k_rhs, ⟨hk_rhs1, hk_rhs2⟩, _⟩
    let rhs : U ⟶ U := c ≫ k_rhs
    have hrhs : IsMidpoint i₁ i₂ c (a ≫ a) (b ≫ b) rhs := ⟨k_rhs, hk_rhs1, hk_rhs2, rfl⟩
    have heq : lhs = h ≫ rhs := hpara f g mf df a b p q lhs rhs hmf hdf ha hb hp hq hlhs hrhs
    have hscalar := congrArg (fun k : U ⟶ U => φ (k.toCLM u₀)) heq
    rw [lineScalar_comp hcoord, hh_val] at hscalar
    have hlhs_val : φ (lhs.toCLM u₀) =
        (1 / 2 : ℝ) * (‖mf.toCLM u₀‖ * ‖mf.toCLM u₀‖ + ‖df.toCLM u₀‖ * ‖df.toCLM u₀‖) := by
      have h1 := congrArg φ (ban1_isMidpoint_eval hφ_u₀ hcoord hMW hlhs)
      rw [map_smul, map_add, smul_eq_mul, lineScalar_comp hcoord, lineScalar_comp hcoord,
        lineScalar_ban1Smul hφ_u₀, lineScalar_ban1Smul hφ_u₀] at h1
      exact h1
    have hrhs_val : φ (rhs.toCLM u₀) =
        (1 / 2 : ℝ) * (‖f.toCLM u₀‖ * ‖f.toCLM u₀‖ + ‖g.toCLM u₀‖ * ‖g.toCLM u₀‖) := by
      have h1 := congrArg φ (ban1_isMidpoint_eval hφ_u₀ hcoord hMW hrhs)
      rw [map_smul, map_add, smul_eq_mul, lineScalar_comp hcoord, lineScalar_comp hcoord,
        lineScalar_ban1Smul hφ_u₀, lineScalar_ban1Smul hφ_u₀] at h1
      exact h1
    rw [hlhs_val, hrhs_val, hfu₀, hgu₀, hmf_u₀, hdf_u₀, norm_smul, norm_smul,
      Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at hscalar
    linarith
  intro x y
  let M : ℝ := max ‖x‖ ‖y‖
  by_cases hM : M = 0
  · have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm ((le_max_left ‖x‖ ‖y‖).trans_eq hM) (norm_nonneg x))
    have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm ((le_max_right ‖x‖ ‖y‖).trans_eq hM) (norm_nonneg y))
    simp [hx0, hy0]
  · have hM_pos : 0 < M := lt_of_le_of_ne (le_trans (norm_nonneg x) (le_max_left _ _)) (Ne.symm hM)
    have hx' : ‖M⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hM_pos, inv_mul_le_iff₀ hM_pos, mul_one]
      exact le_max_left _ _
    have hy' : ‖M⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hM_pos, inv_mul_le_iff₀ hM_pos, mul_one]
      exact le_max_right _ _
    have hscaled := hunit (M⁻¹ • x) (M⁻¹ • y) hx' hy'
    rw [← smul_add, ← smul_sub, norm_smul, norm_smul, norm_smul, norm_smul,
      norm_inv, Real.norm_eq_abs, abs_of_pos hM_pos] at hscaled
    have hmul := congrArg (fun t => (M * M) * t) hscaled
    have hcancel : M * M * (M⁻¹ * M⁻¹) = 1 := by
      field_simp [hM]
    calc ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖
        = (M * M * (M⁻¹ * M⁻¹)) * (‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖) := by rw [hcancel, one_mul]
      _ = M * M * (M⁻¹ * ‖x + y‖ * (M⁻¹ * ‖x + y‖) + M⁻¹ * ‖x - y‖ * (M⁻¹ * ‖x - y‖)) := by ring
      _ = M * M * (2 * (M⁻¹ * ‖x‖ * (M⁻¹ * ‖x‖) + M⁻¹ * ‖y‖ * (M⁻¹ * ‖y‖))) := hmul
      _ = (M * M * (M⁻¹ * M⁻¹)) * (2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖)) := by ring
      _ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by rw [hcancel, one_mul]

private lemma ban1_isCategoricalHilbert_of_parallelogram (X : Ban1)
    (hpara : ∀ x y : X.carrier,
      ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖)) :
    IsCategoricalHilbert X := by
  let φ₀ : StrongDual ℝ ban1Real.carrier := ContinuousLinearMap.id ℝ ℝ
  have hu₀ : ‖(1 : ℝ)‖ = 1 := by simp
  have hφ₀_norm : ‖φ₀‖ = 1 := by
    change ‖ContinuousLinearMap.id ℝ ℝ‖ = 1
    exact ContinuousLinearMap.norm_id
  have hφ₀_u₀ : φ₀ (1 : ℝ) = 1 := rfl
  have hcoord₀ : ∀ u : ban1Real.carrier, u = (φ₀ u) • (1 : ℝ) := fun u => by simp [φ₀]
  let ν : ban1Real ⟶ ban1Real := ban1Smul ban1Real (-1) (by norm_num)
  let h : ban1Real ⟶ ban1Real := ban1Smul ban1Real (1 / 2) (by norm_num)
  let z : ban1Real ⟶ ban1Real := ban1Zero ban1Real ban1Real
  have hν : IsNegInvolution ν :=
    (line_isNegInvolution_iff hφ₀_u₀ hcoord₀ ν).mpr (lineScalar_ban1Smul hφ₀_u₀ (-1) (by norm_num))
  have hz : IsZeroMorph z := ban1_isZeroMorph_iff.mpr rfl
  have hhalf : IsMidpoint stdI1 stdI2 stdC (𝟙 ban1Real) z h := by
    rcases std_isBinaryCoprod ban1Real (𝟙 ban1Real) z with ⟨k, ⟨hk1, hk2⟩, _⟩
    refine ⟨k, hk1, hk2, ?_⟩
    have hm : IsMidpoint stdI1 stdI2 stdC (𝟙 ban1Real) z (stdC ≫ k) := ⟨k, hk1, hk2, rfl⟩
    have heval := ban1_isMidpoint_eval hφ₀_u₀ hcoord₀ std_isMidpointWitness hm
    apply line_hom_ext hcoord₀
    rw [heval]
    simp [h, z]
  refine ⟨ban1Real, ban1L1Prod, stdI1, stdI2, stdC, ν, h, z, ban1_isLineObj_real,
    std_isMidpointWitness, hν, hz, hhalf, ?_⟩
  intro f g mf df a b p q lhs rhs hmf hdf ha hb hp hq hlhs hrhs
  have hmf_u₀ : mf.toCLM 1 = (1 / 2 : ℝ) • (f.toCLM 1 + g.toCLM 1) :=
    ban1_isMidpoint_eval hφ₀_u₀ hcoord₀ std_isMidpointWitness hmf
  have hνg_u₀ : (ν ≫ g).toCLM 1 = -g.toCLM 1 := by
    change g.toCLM (ν.toCLM 1) = -g.toCLM 1
    simp [ν]
  have hdf_u₀ : df.toCLM 1 = (1 / 2 : ℝ) • (f.toCLM 1 - g.toCLM 1) := by
    have := ban1_isMidpoint_eval hφ₀_u₀ hcoord₀ std_isMidpointWitness hdf
    rw [hνg_u₀, ← sub_eq_add_neg] at this
    exact this
  have ha_val : a.toCLM 1 = ‖f.toCLM 1‖ :=
    (line_isCatNorm_iff hu₀ hφ₀_norm hφ₀_u₀ hcoord₀ f a).mp ha
  have hb_val : b.toCLM 1 = ‖g.toCLM 1‖ :=
    (line_isCatNorm_iff hu₀ hφ₀_norm hφ₀_u₀ hcoord₀ g b).mp hb
  have hp_val : p.toCLM 1 = ‖mf.toCLM 1‖ :=
    (line_isCatNorm_iff hu₀ hφ₀_norm hφ₀_u₀ hcoord₀ mf p).mp hp
  have hq_val : q.toCLM 1 = ‖df.toCLM 1‖ :=
    (line_isCatNorm_iff hu₀ hφ₀_norm hφ₀_u₀ hcoord₀ df q).mp hq
  have hlhs_val : lhs.toCLM 1 = (1 / 2 : ℝ) * (p.toCLM 1 * p.toCLM 1 + q.toCLM 1 * q.toCLM 1) := by
    have h1 := ban1_isMidpoint_eval hφ₀_u₀ hcoord₀ std_isMidpointWitness hlhs
    have hp2 : (p ≫ p).toCLM 1 = p.toCLM 1 * p.toCLM 1 := lineScalar_comp hcoord₀ p p
    have hq2 : (q ≫ q).toCLM 1 = q.toCLM 1 * q.toCLM 1 := lineScalar_comp hcoord₀ q q
    rw [hp2, hq2, smul_eq_mul] at h1
    exact h1
  have hrhs_val : rhs.toCLM 1 = (1 / 2 : ℝ) * (a.toCLM 1 * a.toCLM 1 + b.toCLM 1 * b.toCLM 1) := by
    have h1 := ban1_isMidpoint_eval hφ₀_u₀ hcoord₀ std_isMidpointWitness hrhs
    have ha2 : (a ≫ a).toCLM 1 = a.toCLM 1 * a.toCLM 1 := lineScalar_comp hcoord₀ a a
    have hb2 : (b ≫ b).toCLM 1 = b.toCLM 1 * b.toCLM 1 := lineScalar_comp hcoord₀ b b
    rw [ha2, hb2, smul_eq_mul] at h1
    exact h1
  apply lineScalar_inj hcoord₀
  rw [lineScalar_comp hcoord₀, lineScalar_ban1Smul hφ₀_u₀]
  change lhs.toCLM 1 = (1 / 2 : ℝ) * rhs.toCLM 1
  rw [hlhs_val, hrhs_val, ha_val, hb_val, hp_val, hq_val, hmf_u₀, hdf_u₀,
    norm_smul, norm_smul, Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have hp_xy := hpara (f.toCLM 1) (g.toCLM 1)
  linarith

private theorem part2_ban1_iff (X : Ban1) :
    IsCategoricalHilbert X ↔
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
        Nonempty (X.carrier ≃ₗᵢ[ℝ] H) := by
  constructor
  · intro hX
    have hpara := ban1_parallelogram_of_isCategoricalHilbert X hX
    exact ⟨X.carrier, X.normedAddCommGroup, InnerProductSpace.ofNorm ℝ hpara,
      X.completeSpace, ⟨LinearIsometryEquiv.refl ℝ X.carrier⟩⟩
  · rintro ⟨H, _, _, _, ⟨e⟩⟩
    apply ban1_isCategoricalHilbert_of_parallelogram X
    intro x y
    have h := parallelogram_law_with_norm_mul ℝ (e x) (e y)
    rw [← map_add, ← map_sub, e.norm_map, e.norm_map, e.norm_map, e.norm_map] at h
    exact h

end Ban1Characterization

/-! ## Part 3: Separation in dimension 2 -/

section DimensionTwoSeparation

private theorem part3_euclid_hilbert :
    IsCategoricalHilbert (Ban1.of (EuclideanSpace ℝ (Fin 2))) :=
  (part2_ban1_iff _).mpr
    ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
      ⟨LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))⟩⟩

private theorem part3_l1_not_hilbert :
    ¬ IsCategoricalHilbert (Ban1.of (WithLp 1 (Fin 2 → ℝ))) := by
  intro h
  have hpara := ban1_parallelogram_of_isCategoricalHilbert (Ban1.of (WithLp 1 (Fin 2 → ℝ))) h
  let x : WithLp 1 (Fin 2 → ℝ) := WithLp.toLp 1 ![1, 0]
  let y : WithLp 1 (Fin 2 → ℝ) := WithLp.toLp 1 ![0, 1]
  have hxy : ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := hpara x y
  have hx : ‖x‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [x]
  have hy : ‖y‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [y]
  have hadd : ‖x + y‖ = 2 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [x, y]
    norm_num
  have hsub : ‖x - y‖ = 2 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [x, y]
    norm_num
  rw [hx, hy, hadd, hsub] at hxy
  norm_num at hxy

end DimensionTwoSeparation

end OMA.S_mo_488268_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_488268_c2.main :=
  ⟨OMA.S_mo_488268_c2_proof.part1_equiv_invariance,
   OMA.S_mo_488268_c2_proof.part2_ban1_iff,
   OMA.S_mo_488268_c2_proof.part3_euclid_hilbert,
   OMA.S_mo_488268_c2_proof.part3_l1_not_hilbert⟩
