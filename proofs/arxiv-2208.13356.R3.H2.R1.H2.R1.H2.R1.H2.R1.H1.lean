import OMAReductions.R_arxiv_2208_13356_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0364b3e06d1c3b91010358658966a9ae79491f15,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0).
-/

section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter OAI
open PiExponentSeshadri.Geometry PiExponentSeshadri.ModuleFlasque PiExponent.GeometrySupport
open PiExponentSeshadri.ProjectiveChartSections PiExponentSeshadri.BlowupGluing CechOne CechHigher
  PiExponentSeshadri.Frames

theorem twist_app {X : Scheme.{0}} (L : LineBundle X) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme) {M N : X.Modules} (β : M ⟶ N) (n : ℕ)
    [h : IsIso (β.app U)] : IsIso (((moduleTwistFunctor L n).map β).app U) := by
  rw [← U.ι_image_top] at h ⊢
  have : IsIso (((Scheme.Modules.restrictFunctor U.ι).map β).app ⊤) := h
  change IsIso (((moduleTwistFunctor L n ⋙ Scheme.Modules.restrictFunctor U.ι).map β).app ⊤)
  rw [← NatIso.naturality_2 (moduleTwistRestrictFrame L U e n), Scheme.Modules.Hom.comp_app,
    Scheme.Modules.Hom.comp_app]
  infer_instance

variable {X Y : Scheme.{0}} (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules}
  (β : M ⟶ (Scheme.Modules.pushforward f).obj N)

noncomputable def secMap {U : X.Opens} {W : Y.Opens} (h : W = f ⁻¹ᵁ U) :=
  (freeOpenAddEquiv W N).symm.toAddMonoidHom.comp <| (N.presheaf.map (eqToHom h).op).hom.comp <|
    (β.app U).hom.comp (freeOpenAddEquiv U M).toAddMonoidHom

theorem secMap_bij {U : X.Opens} {W : Y.Opens} (h : W = f ⁻¹ᵁ U) (hb : IsIso (β.app U)) :
    Function.Bijective (secMap f β h) :=
  (freeOpenAddEquiv _ _).symm.bijective.comp <|
    (ConcreteCategory.bijective_of_isIso (N.presheaf.map (eqToHom h).op)).comp <|
      (ConcreteCategory.bijective_of_isIso (β.app U)).comp (freeOpenAddEquiv _ _).bijective

theorem secMap_res {U U' : X.Opens} {W W' : Y.Opens} (h : W = f ⁻¹ᵁ U) (h' : W' = f ⁻¹ᵁ U')
    (i : U ≤ U') (j : W ≤ W') (b : freeOpen X.ringCatSheaf U' ⟶ M) :
    secMap f β h (restrictHom X.ringCatSheaf i b) =
      restrictHom Y.ringCatSheaf j (secMap f β h' b) := by
  subst h h'
  apply (freeOpenAddEquiv _ N).injective
  have h0 : ∀ {V : X.Opens} (c : freeOpen X.ringCatSheaf V ⟶ M),
      freeOpenAddEquiv _ N (secMap f β rfl c) = β.app V (freeOpenAddEquiv V M c) :=
    fun c => (AddEquiv.apply_symm_apply _ _).trans (by simp; rfl)
  exact (h0 _).trans <|
    (congrArg (β.app U) (freeOpenEquiv_naturality X.ringCatSheaf M (homOfLE i) b)).trans <|
    (ConcreteCategory.congr_hom (β.mapPresheaf.naturality (homOfLE i).op) _).trans <|
    (congrArg (N.presheaf.map (homOfLE j).op) (h0 b).symm).trans
      (freeOpenEquiv_naturality Y.ringCatSheaf N (homOfLE j) (secMap f β rfl b)).symm

theorem OMA.solution : OMA.R_arxiv_2208_13356_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hrees X R _ _ p _ I A hample
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsSeparated (Limits.terminal.from X) := by
    rw [← Limits.terminal.comp_from p]
    infer_instance
  choose V hx he _ using common_affine_frames A A
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x => ((V x).1 : Set X))
    fun x => (V x).1.isOpen.mem_nhds (hx x)
  let U := fun i : s => (V i).1
  refine PiExponent.BlowupJetSurjectivity.eventual_blowup_jetRestriction_surjective_of_section_comparison
    p I A hample U (fun i => (V i).2) (Opens.ext (by simpa [Set.iUnion_subtype, U] using hs)) ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun q : Σ k : Fin 2, Fin (k+1) → s =>
    eventually_atTop.2 (hrees I ⟨_, IsAffineOpen.iInf fun i => (V (q.2 i)).2⟩))
  refine ⟨N, fun n hn => ?_⟩
  let β := ExceptionalRecoveryMap.twistedMap (projection I) I (exceptionalLineBundle I)
    (exceptionalInclusion I) (exceptional_presents I) A n
  have hpre {k} (t : Fin k → s) : intersection (fun i => projection I ⁻¹ᵁ U i) t =
      projection I ⁻¹ᵁ intersection U t := by
    ext
    simp [intersection, Opens.coe_iInf]
  have key (k : Fin 2) (t : Fin (k+1) → s) :
      Function.Bijective (secMap (projection I) β (hpre t)) := by
    let o := ExceptionalRecoveryMap.ordinaryMap (projection I) I (exceptionalLineBundle I)
      (exceptionalInclusion I) (exceptional_presents I) n
    have : IsIso (o.app (intersection U t)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (hN n hn ⟨k, t⟩)
    have := twist_app A (intersection U t)
      (restrictOpenFrame (iInf_le (fun i => U (t i)) 0) (he (t 0)).some) o n
    apply secMap_bij
    unfold β ExceptionalRecoveryMap.twistedMap
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app]
    erw [Scheme.Modules.Hom.comp_app]
    exact IsIso.comp_isIso' this (IsIso.comp_isIso' inferInstance (IsIso.comp_isIso'
      (Scheme.Modules.Hom.isIso_iff_isIso_app.1 (Iso.isIso_hom _) _)
      (Scheme.Modules.Hom.isIso_iff_isIso_app.1 (Iso.isIso_inv _) _)))
  exact ⟨⟨fun t => .ofBijective _ (key 0 t), fun t => secMap (projection I) β (hpre t),
    fun t => secMap (projection I) β (hpre t), fun t => (key 1 t).injective,
    fun t j b => secMap_res _ _ _ _ _ _ b, fun t j b => secMap_res _ _ _ _ _ _ b⟩⟩

end
