import OMAReductions.R_LocalUniformization_local_uniformization_R1_H1_R1

-- Credit: @Qwert-ly

/-!
# Local uniformization from a proper model regular over the centre

Lift the valuation to the model, then identify an affine neighbourhood of its
closed point with the spectrum of a subalgebra of the valuation ring.
-/

open CategoryTheory AlgebraicGeometry IsLocalRing

private lemma regular_chart {R : CommRingCat.{0}} {X : Scheme}
    (j : Spec R ⟶ X) [IsOpenImmersion j] (p : PrimeSpectrum R)
    (h : IsRegularLocalRing (X.presheaf.stalk (j p))) :
    IsRegularLocalRing (Localization.AtPrime p.asIdeal) := by
  have : IsIso (j.stalkMap p) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion j)).2 p
  exact IsRegularLocalRing.of_ringEquiv
    ((asIso (j.stalkMap p)) ≪≫ Spec.stalkIso R p).commRingCatIsoToRingEquiv

-- The generic fibre of the lifted map detects the kernel on an affine chart.
private lemma chart_injective {F : Type} [Field F] {X : Scheme} [IsIntegral X]
    {R : CommRingCat.{0}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (f : R ⟶ CommRingCat.of F)
    (h : j (Spec.map f (⊥ : PrimeSpectrum F)) = genericPoint X) :
    Function.Injective f.hom := by
  have : Nonempty (Spec R) := ⟨Spec.map f (⊥ : PrimeSpectrum F)⟩
  have : IsDomain R := (affine_isIntegral_iff R).mp (isIntegral_of_isOpenImmersion j)
  have hp : Spec.map f (⊥ : PrimeSpectrum F) = (⊥ : PrimeSpectrum R) := by
    apply j.isOpenEmbedding.injective
    rw [h, ← genericPoint_eq_bot_of_affine R, genericPoint_eq_of_isOpenImmersion]
  apply (RingHom.injective_iff_ker_eq_bot f.hom).mpr
  exact congrArg PrimeSpectrum.asIdeal hp

-- Realize the coordinate ring inside F, carrying the centre and regularity along.
private lemma uniformize_chart {k F : Type} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) (A : Subalgebra k F) [Algebra.FiniteType k A]
    [IsFractionRing A F] {R : Type} [CommRing R]
    (u : A →+* R) (v : R →+* 𝒪) (hu : u.FiniteType)
    (hv : Function.Injective ((algebraMap 𝒪 F).comp v))
    (hc : ∀ a : A, (v (u a) : F) = a)
    (hr : IsRegularLocalRing (Localization.AtPrime ((maximalIdeal 𝒪).comap v))) :
    𝒪.HasLocalUniformization k := by
  let : Algebra k R := (u.comp (algebraMap k A)).toAlgebra
  have hft : Algebra.FiniteType k R :=
    hu.comp (RingHom.finiteType_algebraMap.mpr inferInstance)
  let g : R →ₐ[k] F :=
    { (algebraMap 𝒪 F).comp v with
      commutes' := fun c => hc (algebraMap k A c) }
  let B := g.range
  let e : R ≃ₐ[k] B := AlgEquiv.ofInjective g hv
  have hB : ∀ b : B, (b : F) ∈ 𝒪 := by
    rintro ⟨_, r, rfl⟩
    exact (v r).property
  have hfrac : IsFractionRing B F := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective A z
    refine ⟨e (u a), e (u b), ?_⟩
    change z = (v (u a) : F) / (v (u b) : F)
    rw [hc, hc]
    exact hab.symm
  refine ⟨B, hB, Algebra.FiniteType.equiv hft e, hfrac, ?_⟩
  have hreg : IsRegularLocalRing
      (Localization.AtPrime ((𝒪.centerOn B hB).comap e.toRingEquiv)) := hr
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime ((𝒪.centerOn B hB).comap e.toRingEquiv)) _ e.toRingEquiv
      (e.toRingEquiv.map_primeCompl_comap_eq (𝒪.centerOn B hB)))

private lemma affine_factor {S : CommRingCat.{0}} [IsLocalRing S]
    {X : Scheme} (l : Spec S ⟶ X) :
    ∃ (R : CommRingCat) (j : Spec R ⟶ X) (_ : IsOpenImmersion j) (v : R ⟶ S),
      (Spec.map v ≫ j) = l := by
  obtain ⟨R, j, hj, y, hy⟩ := Scheme.exists_Spec_apply_eq (l (closedPoint S))
  have h : Set.range l ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    exact ((specializes_closedPoint (R := S) z).map l.continuous).mem_open
      j.isOpenEmbedding.isOpen_range ⟨y, hy⟩
  refine ⟨R, j, hj, Spec.preimage (IsOpenImmersion.lift j l h), ?_⟩
  rw [Spec.map_preimage, IsOpenImmersion.lift_fac]

private lemma uniformize_lift {k F : Type} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) (A : Subalgebra k F) [Algebra.FiniteType k A]
    [IsFractionRing A F] (hA : ∀ a : A, (a : F) ∈ 𝒪)
    {X : Scheme} [IsIntegral X] (π : X ⟶ Spec (.of A)) [LocallyOfFiniteType π]
    (l : Spec (.of 𝒪) ⟶ X)
    (hg : (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 F)) ≫ l)
      (⊥ : PrimeSpectrum F) = genericPoint X)
    (hc : (l ≫ π) = Spec.map (CommRingCat.ofHom (A.val.toRingHom.codRestrict 𝒪 hA)))
    (hr : IsRegularLocalRing (X.presheaf.stalk (l (closedPoint 𝒪)))) :
    𝒪.HasLocalUniformization k := by
  obtain ⟨R, j, hj, v, hv⟩ := affine_factor l
  let u := Spec.preimage (j ≫ π)
  have hu : LocallyOfFiniteType (Spec.map u) := by
    rw [Spec.map_preimage]
    infer_instance
  have he : (u ≫ v) = CommRingCat.ofHom (A.val.toRingHom.codRestrict 𝒪 hA) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, hv, hc]
  refine uniformize_chart 𝒪 A u.hom v.hom (HasRingHomProperty.Spec_iff.mp hu) ?_ ?_ ?_
  · apply chart_injective j (v ≫ CommRingCat.ofHom (algebraMap 𝒪 F))
    rw [Spec.map_comp]
    rw [← hv] at hg
    exact hg
  · intro a
    exact congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of 𝒪 => (f.hom a : F)) he
  · apply regular_chart j (Spec.map v (closedPoint 𝒪))
    rw [← hv] at hr
    exact hr

theorem OMA.solution : OMA.R_LocalUniformization_local_uniformization_R1_H1_R1.H1 := by
  intro k F _ _ _ 𝒪 A _ _ hA X π _ _ e he hreg
  let t := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecStalk (genericPoint X)
  let b := CommRingCat.ofHom (A.val.toRingHom.codRestrict 𝒪 hA)
  let i := CommRingCat.ofHom (algebraMap 𝒪 F)
  have hw : (t ≫ π) = Spec.map i ≫ Spec.map b := by
    rw [← Spec.map_comp]
    exact he
  have hproper : IsProper π := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hproper
  have hvc : ValuativeCriterion π := hproper.1.1.1
  obtain ⟨l, hl, hlπ⟩ := (hvc.existence
    { R := 𝒪, K := F, i₁ := t, i₂ := Spec.map b, commSq := ⟨hw⟩ }).exists_lift
  change (Spec.map i ≫ l) = t at hl
  change (l ≫ π) = Spec.map b at hlπ
  refine uniformize_lift 𝒪 A hA π l ?_ hlπ (hreg _ ?_)
  · rw [hl]
    have hpt : Spec.map (CommRingCat.ofHom e.toRingHom) (⊥ : PrimeSpectrum F) =
        closedPoint X.functionField :=
      Subsingleton.elim (α := PrimeSpectrum X.functionField) _ _
    exact (congrArg (X.fromSpecStalk (genericPoint X)) hpt).trans
      Scheme.fromSpecStalk_closedPoint
  · exact congrArg (fun f : Spec (.of 𝒪) ⟶ Spec (.of A) => f (closedPoint 𝒪)) hlπ
