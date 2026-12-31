import OMAReductions.R_mo_164616_R1

-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_164616 (Base modP geometricGeneric)
open scoped AlgebraicGeometry

noncomputable section

private theorem modP_apply_closed (p : ℕ) [Fact p.Prime] (x : Spec (CommRingCat.of (ZMod p))) :
    modP p x = IsLocalRing.closedPoint ℤ_[p] := by
  apply PrimeSpectrum.ext
  change x.asIdeal.comap PadicInt.toZMod = IsLocalRing.maximalIdeal ℤ_[p]
  haveI : x.asIdeal.IsPrime := x.isPrime
  rw [Ideal.eq_bot_of_prime x.asIdeal]
  exact PadicInt.ker_toZMod

set_option maxHeartbeats 800000 in
private theorem finite_of_small (p : ℕ) [Fact p.Prime] (X : Over (Base p))
    [IsProper X.hom]
    (h : topologicalKrullDim ↥((Over.pullback (modP p)).obj X).left ≤ 0) :
    IsFinite X.hom := by
  let f := X.hom
  let g := modP p
  let c : Base p := IsLocalRing.closedPoint ℤ_[p]
  change topologicalKrullDim ↥(pullback f g) ≤ 0 at h
  have : IsClosedImmersion g := IsClosedImmersion.spec_of_surjective _
    (ZMod.ringHom_surjective PadicInt.toZMod)
  have : IsLocallyNoetherian (pullback f g) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f g)
  have : IsLocallyArtinian (pullback f g) := .of_topologicalKrullDim_le_zero h
  have hr : Set.range (pullback.fst f g) = f ⁻¹' {c} := by
    rw [Scheme.Pullback.range_fst]
    congr 1
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact Set.mem_singleton_iff.mpr (modP_apply_closed p x)
    · rintro (rfl : z = c)
      exact ⟨IsLocalRing.closedPoint (ZMod p), modP_apply_closed p _⟩
  have hfib : DiscreteTopology ↥(f ⁻¹' {c}) := by
    rw [← hr]
    exact (pullback.fst f g).isEmbedding.toHomeomorph.discreteTopology
  have hc : ∀ x : X.left, f x = c → f.QuasiFiniteAt x := by
    intro x hx
    have : DiscreteTopology ↥(f ⁻¹' {f x}) := by rw [hx]; exact hfib
    have := (f.fiberHomeo (f x)).symm.discreteTopology
    exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
  have hq : f.quasiFiniteLocus = ⊤ := by
    apply top_unique
    intro x _
    by_contra hx
    have hclosed : IsClosed (f '' (↑f.quasiFiniteLocus : Set X.left)ᶜ) :=
      f.isClosedMap _ f.quasiFiniteLocus.isOpen.isClosed_compl
    have hmem : c ∈ f '' (↑f.quasiFiniteLocus : Set X.left)ᶜ := by
      apply (IsLocalRing.specializes_closedPoint (f x)).mem_closed hclosed
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyc⟩ := hmem
    exact hy (hc y hyc)
  have : LocallyQuasiFinite f := f.quasiFiniteLocus_eq_top_iff.mp hq
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

private theorem derivation_nonunit (K A : Type) [Field K] [CharZero K]
    [CommRing A] [Algebra K A] [Nontrivial A] (D : Derivation K A A)
    (x : A) (hx : IsNilpotent x) : ¬ IsUnit (D x) := by
  classical
  intro h
  let n := Nat.find hx
  have hn : x ^ n = 0 := Nat.find_spec hx
  have hn0 : n ≠ 0 := by
    intro e
    rw [e, pow_zero] at hn
    exact one_ne_zero hn
  cases hn' : n with
  | zero => exact hn0 hn'
  | succ m =>
    have hz : (m.succ : A) * (x ^ m * D x) = 0 := by
      have hd := D.leibniz_pow x m.succ
      have hpow : x ^ m.succ = 0 := by simpa only [hn'] using hn
      rw [hpow, map_zero] at hd
      simpa [nsmul_eq_mul, smul_eq_mul] using hd.symm
    have hu : IsUnit (m.succ : A) := by
      have he : algebraMap K A (m.succ : K) = (m.succ : A) := map_natCast _ _
      rw [← he]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))).map _
    have hzero : x ^ m = 0 := by
      have hprod : x ^ m * ((m.succ : A) * D x) = 0 := by
        simpa [mul_left_comm, mul_assoc] using hz
      exact (hu.mul h).mul_right_cancel (by simpa using hprod : x ^ m * ((m.succ : A) * D x) = 0 * ((m.succ : A) * D x))
    exact (Nat.find_min hx (show m < n by rw [hn']; omega)) hzero

set_option maxHeartbeats 800000 in
private theorem local_smooth_unramified (K A : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [IsLocalRing A] [Module.Finite K A]
    [Algebra.FormallySmooth K A] : Algebra.FormallyUnramified K A := by
  classical
  have : IsArtinianRing A := .of_finite K A
  let m := IsLocalRing.maximalIdeal A
  have hm : IsNilpotent m := (isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance
  have hs : Function.Surjective (algebraMap K (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  have hD (D : Derivation K A A) (x : A) : D x ∈ m := by
    obtain ⟨k, hk⟩ := hs (Ideal.Quotient.mk m x)
    have hmem : x - algebraMap K A k ∈ m := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, sub_eq_zero]
      exact hk.symm
    have hnil : IsNilpotent (x - algebraMap K A k) := by
      obtain ⟨n, hn⟩ := hm
      have hh := Ideal.pow_mem_pow hmem n
      rw [show m ^ n = (⊥ : Ideal A) from hn, Ideal.mem_bot] at hh
      exact ⟨n, hh⟩
    have hun := derivation_nonunit K A D _ hnil
    rw [map_sub, D.map_algebraMap, sub_zero] at hun
    exact hun
  have : Module.Free A Ω[A⁄K] := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis A Ω[A⁄K]
  have hcoord (i : Module.Free.ChooseBasisIndex A Ω[A⁄K]) :
      ∀ a : Ω[A⁄K], b.coord i a ∈ m := by
    have hle : Submodule.span A (Set.range (KaehlerDifferential.D K A)) ≤
        Submodule.comap (b.coord i) m := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact hD ((b.coord i).compDer (KaehlerDifferential.D K A)) a
    rw [KaehlerDifferential.span_range_derivation] at hle
    exact fun a => hle (Submodule.mem_top (x := a))
  have hi (i : Module.Free.ChooseBasisIndex A Ω[A⁄K]) : False := by
    have hh := hcoord i (b i)
    change b.repr (b i) i ∈ m at hh
    rw [b.repr_self, Finsupp.single_eq_same] at hh
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      (Ideal.eq_top_of_isUnit_mem m hh isUnit_one)
  exact ⟨⟨fun a d => b.repr.injective (Finsupp.ext fun i => (hi i).elim)⟩⟩

private theorem finite_smooth_etale (K A : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Module.Finite K A] [Algebra.FormallySmooth K A] :
    Algebra.FormallyEtale K A := by
  have : IsArtinianRing A := .of_finite K A
  have h : IsReduced A := by
    constructor
    intro x hx
    apply eq_zero_of_localization x
    intro J hJ
    let B := Localization.AtPrime J
    have : Module.Finite K B := Module.Finite.of_surjective
      (IsScalarTower.toAlgHom K A B).toLinearMap
      (IsArtinianRing.localization_surjective J.primeCompl B)
    have : Algebra.FormallySmooth A B := Algebra.FormallySmooth.of_isLocalization J.primeCompl
    have : Algebra.FormallySmooth K B := Algebra.FormallySmooth.comp K A B
    have : Algebra.FormallyUnramified K B := local_smooth_unramified K B
    have := Algebra.FormallyUnramified.isReduced_of_field K B
    exact (hx.map (algebraMap A B)).eq_zero
  have : IsReduced A := h
  have (I : MaximalSpectrum A) : Algebra.FormallyEtale K (A ⧸ I.asIdeal) := by
    letI := Ideal.Quotient.field I.asIdeal
    exact Algebra.FormallyEtale.of_isSeparable K _
  have : Algebra.FormallyEtale K (∀ I : MaximalSpectrum A, A ⧸ I.asIdeal) :=
    (Algebra.FormallyEtale.pi_iff _).mpr this
  exact Algebra.FormallyEtale.of_equiv ((IsArtinianRing.equivPi A).restrictScalars K).symm

private def affineRingMap {K : Type} [CommRing K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) : CommRingCat.of K ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso _).inv ≫ f.appTop

private theorem affineRingMap_spec {K : Type} [CommRing K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) : X.toSpecΓ ≫ Spec.map (affineRingMap f) = f := by
  rw [affineRingMap, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

set_option maxHeartbeats 800000 in
private theorem split_over_algClosed (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K)) [IsFinite f] [Smooth f]
    (x : Spec (CommRingCat.of K)) :
    Nonempty (Over.mk f ≅ Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap K (Fin (f.finrank x) → K))))) := by
  classical
  have : IsAffine X := isAffine_of_isAffineHom f
  let A := Γ(X, ⊤)
  let φ := affineRingMap f
  have hfac : X.isoSpec.hom ≫ Spec.map φ = f := affineRingMap_spec f
  have hfac' : Spec.map φ = X.isoSpec.inv ≫ f := X.isoSpec.eq_inv_comp.mpr hfac
  have hfinite : IsFinite (Spec.map φ) := by rw [hfac']; infer_instance
  have hsmooth : Smooth (Spec.map φ) := by rw [hfac']; infer_instance
  have hφf : φ.hom.Finite := (IsFinite.SpecMap_iff φ).mp hfinite
  have hφs : φ.hom.Smooth := HasRingHomProperty.Spec_iff.mp hsmooth
  algebraize [φ.hom]
  have : Algebra.FormallyEtale K A := finite_smooth_etale K A
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed K A
  have : Finite (PrimeSpectrum A) := by
    have : IsArtinianRing A := .of_finite K A
    infer_instance
  letI := Fintype.ofFinite (PrimeSpectrum A)
  have hr : f.finrank x = Fintype.card (PrimeSpectrum A) := by
    rw [← hfac, Scheme.Hom.finrank_comp_left_of_isIso]
    change (Spec.map (CommRingCat.ofHom (algebraMap K A))).finrank x = _
    calc
      _ = Module.rankAtStalk (R := K) A x := Scheme.Hom.finrank_SpecMap_algebraMap K A x
      _ = Module.finrank K A := by rw [Module.rankAtStalk_eq_finrank_of_free]; rfl
      _ = Module.finrank K (PrimeSpectrum A → K) := e.toLinearEquiv.finrank_eq
      _ = _ := Module.finrank_pi K
  let ei : Fin (f.finrank x) ≃ PrimeSpectrum A := Fintype.equivOfCardEq (by simpa using hr)
  let E : A ≃ₐ[K] (Fin (f.finrank x) → K) := e.trans (AlgEquiv.piCongrLeft' K _ ei.symm)
  let i := Scheme.Spec.mapIso E.toRingEquiv.toCommRingCatIso.symm.op
  refine ⟨Over.isoMk (X.isoSpec ≪≫ i) ?_⟩
  change (X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom E.symm.toRingHom)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (Fin (f.finrank x) → K))) = f
  have hc : CommRingCat.ofHom (algebraMap K (Fin (f.finrank x) → K)) ≫
      CommRingCat.ofHom E.symm.toRingHom = φ := by
    apply CommRingCat.hom_ext
    exact RingHom.ext E.symm.commutes
  rw [Category.assoc, ← Spec.map_comp, hc, hfac]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_164616_R1.H1 := by
  intro p hp X₁ X₂ hs₁ hp₁ hs₂ hp₂ ⟨e⟩ hd
  let s : Spec (CommRingCat.of (ZMod p)) := IsLocalRing.closedPoint (ZMod p)
  let t : Spec (CommRingCat.of (AlgebraicClosure ℚ_[p])) :=
    IsLocalRing.closedPoint (AlgebraicClosure ℚ_[p])
  have hd₂ : topologicalKrullDim ↥((Over.pullback (modP p)).obj X₂).left ≤ 0 := by
    let i := (Over.forget _).mapIso e
    exact (i.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq i.hom).symm ▸ hd
  have := finite_of_small p X₁ hd
  have := finite_of_small p X₂ hd₂
  let S₁ := pullback.snd X₁.hom (modP p)
  let S₂ := pullback.snd X₂.hom (modP p)
  let G₁ := pullback.snd X₁.hom (geometricGeneric p)
  let G₂ := pullback.snd X₂.hom (geometricGeneric p)
  change Over.mk S₁ ≅ Over.mk S₂ at e
  have he : e.hom.left ≫ S₂ = S₁ := Over.w e.hom
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  have hr₀ := congrFun (Scheme.Hom.finrank_comp_left_of_isIso e.hom.left S₂) s
  rw [he] at hr₀
  change (pullback.snd X₁.hom (modP p)).finrank s =
    (pullback.snd X₂.hom (modP p)).finrank s at hr₀
  rw [Scheme.Hom.finrank_pullback_snd, Scheme.Hom.finrank_pullback_snd] at hr₀
  have hr : G₁.finrank t = G₂.finrank t := by
    change (pullback.snd X₁.hom (geometricGeneric p)).finrank t =
      (pullback.snd X₂.hom (geometricGeneric p)).finrank t
    rw [Scheme.Hom.finrank_pullback_snd, Scheme.Hom.finrank_pullback_snd]
    have h₁ := X₁.hom.isLocallyConstant_finrank.apply_eq_of_isPreconnected
      isPreconnected_univ (x := geometricGeneric p t) (y := modP p s) trivial trivial
    have h₂ := X₂.hom.isLocallyConstant_finrank.apply_eq_of_isPreconnected
      isPreconnected_univ (x := geometricGeneric p t) (y := modP p s) trivial trivial
    exact h₁.trans (hr₀.trans h₂.symm)
  obtain ⟨i₁⟩ := split_over_algClosed _ G₁ t
  obtain ⟨i₂⟩ := split_over_algClosed _ G₂ t
  rw [hr] at i₁
  exact ⟨i₁ ≪≫ i₂.symm⟩
