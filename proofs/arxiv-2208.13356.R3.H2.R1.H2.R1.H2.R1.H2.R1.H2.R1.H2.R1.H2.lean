import OMAReductions.R_arxiv_2208_13356_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0364b3e06d1c3b91010358658966a9ae79491f15,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0).
-/

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.NefAmple ===
section
namespace OAI

open Set
open scoped Pointwise

namespace PiExponent.NefAmple

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]

def nonnegativeCone {ι : Type*} (degree : ι → E →L[ℝ] ℝ) : ConvexCone ℝ E where
  carrier := {x | ∀ i, 0 ≤ degree i x}
  smul_mem' := by
    intro c hc x hx i
    simpa only [map_smul, smul_eq_mul] using mul_nonneg hc.le (hx i)
  add_mem' := by
    intro x hx y hy i
    simpa only [map_add] using add_nonneg (hx i) (hy i)

omit [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in
@[simp] theorem mem_nonnegativeCone {ι : Type*} (degree : ι → E →L[ℝ] ℝ) (x : E) :
    x ∈ nonnegativeCone degree ↔ ∀ i, 0 ≤ degree i x := Iff.rfl

omit [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in
theorem isClosed_nonnegativeCone {ι : Type*} (degree : ι → E →L[ℝ] ℝ) :
    IsClosed (nonnegativeCone degree : Set E) := by
  have heq : (nonnegativeCone degree : Set E) = ⋂ i, {x | 0 ≤ degree i x} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter (fun i => isClosed_le continuous_const (degree i).continuous)

omit [IsTopologicalAddGroup E] in

theorem pos_smul_mem_interior (C : ConvexCone ℝ E) {x : E}
    (hx : x ∈ interior (C : Set E)) {c : ℝ} (hc : 0 < c) :
    c • x ∈ interior (C : Set E) := by
  have hs : c • (C : Set E) ⊆ (C : Set E) := by
    rintro _ ⟨y, hy, rfl⟩
    exact C.smul_mem hc hy
  apply interior_mono hs
  rw [interior_smul₀ hc.ne']
  exact smul_mem_smul_set hx

omit [ContinuousConstSMul ℝ E] in

theorem add_mem_interior (C : ConvexCone ℝ E) {x y : E}
    (hx : x ∈ C) (hy : y ∈ interior (C : Set E)) :
    x + y ∈ interior (C : Set E) := by
  have hm : x + y ∈ (C : Set E) + interior (C : Set E) := add_mem_add hx hy
  have hi : x + y ∈ interior ((C : Set E) + (C : Set E)) :=
    subset_interior_add_right hm
  apply interior_mono (s := (C : Set E) + (C : Set E)) ?_ hi
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact C.add_mem ha hb

theorem positive_combination_mem_interior (C : ConvexCone ℝ E) {x y : E}
    (hx : x ∈ C) (hy : y ∈ interior (C : Set E)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    a • x + b • y ∈ interior (C : Set E) :=
  add_mem_interior C (C.smul_mem ha hx) (pos_smul_mem_interior C hy hb)

theorem combination_denominator_pos {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ) :
    0 < a * (1 + σ) - 1 := by
  have hp : 0 < a * σ := mul_pos (zero_lt_one.trans ha) hσ
  nlinarith

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in

theorem interpolation_divisor_identity (A F : E) {a σ : ℝ}
    (ha : 1 < a) (hσ : 0 < σ) :
    ((a - 1) / (a * (1 + σ) - 1)) • (A - (1 + σ) • F) +
      (σ / (a * (1 + σ) - 1)) • (a • A - F) = A - F := by
  have hd : a * (1 + σ) - 1 ≠ 0 := (combination_denominator_pos ha hσ).ne'
  have hA : (a - 1) / (a * (1 + σ) - 1) +
      σ / (a * (1 + σ) - 1) * a = 1 := by field_simp; ring
  have hF : ((a - 1) / (a * (1 + σ) - 1)) * (1 + σ) +
      σ / (a * (1 + σ) - 1) = 1 := by field_simp; ring
  calc
    _ = ((a - 1) / (a * (1 + σ) - 1) + σ / (a * (1 + σ) - 1) * a) • A -
        (((a - 1) / (a * (1 + σ) - 1)) * (1 + σ) + σ / (a * (1 + σ) - 1)) • F := by
          simp only [smul_sub, smul_smul]
          rw [add_smul, add_smul]
          abel
    _ = A - F := by rw [hA, hF, one_smul, one_smul]

theorem interpolation_divisor_mem_interior (C : ConvexCone ℝ E) (A F : E)
    {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ)
    (hne : A - (1 + σ) • F ∈ C)
    (hin : a • A - F ∈ interior (C : Set E)) :
    A - F ∈ interior (C : Set E) := by
  have hd := combination_denominator_pos ha hσ
  rw [← interpolation_divisor_identity A F ha hσ]
  exact positive_combination_mem_interior C hne hin
    (div_pos (sub_pos.mpr ha) hd) (div_pos hσ hd)

omit [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in

theorem interpolation_degree_margin (degree : E →L[ℝ] ℝ) (A F : E)
    {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ)
    (hne : 0 ≤ degree (A - (1 + σ) • F)) :
    (σ / (a * (1 + σ) - 1)) * degree (a • A - F) ≤ degree (A - F) := by
  have hcoef : 0 < (a - 1) / (a * (1 + σ) - 1) :=
    div_pos (sub_pos.mpr ha) (combination_denominator_pos ha hσ)
  have he := congrArg degree (interpolation_divisor_identity A F ha hσ)
  simp only [map_add, map_smul, smul_eq_mul] at he
  have hn := mul_nonneg hcoef.le hne
  linarith

omit [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in

theorem interpolation_degree_pos (degree : E →L[ℝ] ℝ) (A F : E)
    {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ)
    (hne : 0 ≤ degree (A - (1 + σ) • F))
    (hpos : 0 < degree (a • A - F)) : 0 < degree (A - F) :=
  (mul_pos (div_pos hσ (combination_denominator_pos ha hσ)) hpos).trans_le
    (interpolation_degree_margin degree A F ha hσ hne)

end PiExponent.NefAmple

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Approximation.MixedSectionOpenExtension ===
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.TensorPure PiExponentSeshadri.SectionOpens
variable {X : Scheme.{0}}

theorem LineBundle.mixed_section_open_extension [IsIntegral X] [CompactSpace X]
    (L M : LineBundle X) (s : O X ⟶ L.sheaf)
    (hne : (sectionOpen X s : Set X).Nonempty)
    (w : O (sectionOpen X s).toScheme ⟶ M.sheaf.restrict (sectionOpen X s).ι) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O X ⟶ ((L.pow (n+1)).tensor M).sheaf,
      sectionOpen X t = (sectionOpen X s).ι ''ᵁ isoOpen w := by
  let U := sectionOpen X s
  obtain ⟨N,hN⟩ := L.divisible_mixed_extension M s hne (openSectionEquiv M.sheaf U w)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨t,ht,hv⟩ := hN n hn
  have hi : IsIso (restrictSection U.ι (powerSection s (n+1))) :=
    isIso_restricted_section _ _ (L.sectionOpen_power s (by omega))
  have hpre : U.ι ⁻¹ᵁ isoOpen t = isoOpen w := by
    rw [← isoOpen_restrictSection]
    have hval := mixed_value_restrict U (powerSection s (n+1)) w t hv
    have hpost := isoOpen_postcomp (tensorSection (restrictSection U.ι (powerSection s (n+1))) w)
      (moduleTensorRestrict U (L.pow (n+1)).sheaf M.sheaf).symm
    have hopen := section_open ((L.pow (n+1)).restrict U.ι) (M.restrict U.ι)
      (restrictSection U.ι (powerSection s (n+1))) w
    refine (congrArg isoOpen hval).trans (hpost.trans (hopen.trans ?_))
    have he : isoOpen (restrictSection U.ι (powerSection s (n+1))) = ⊤ := by
      apply top_unique
      intro x _
      apply (mem_isoOpen_iff _ x).mpr
      exact ⟨⊤, trivial, by infer_instance⟩
    exact (congrArg (fun V : U.toScheme.Opens => V ⊓ isoOpen w) he).trans (top_inf_eq _)
  refine ⟨t,?_⟩
  change isoOpen t = _
  rw [← hpre,Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι]
  exact (inf_eq_right.mpr ht).symm
end
end PiExponentSeshadri.Geometry

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.RelativeAffineSectionAmple ===
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.SectionOpens PiExponentSeshadri.Projective
variable {X : Scheme.{0}}

theorem LineBundle.eventual_twist_affine_cover [IsIntegral X] [CompactSpace X]
    (P J : LineBundle X) {κ : Type} (t : κ → (O X ⟶ P.sheaf))
    (ht : (⨆ i,isoOpen (t i)) = ⊤)
    (hlocal : ∀ i, ∃ (α : Type)
      (w : α → (O (isoOpen (t i)).toScheme ⟶ J.sheaf.restrict (isoOpen (t i)).ι)),
        (⨆ a,isoOpen (w a)) = ⊤ ∧ ∀ a, IsAffineOpen (isoOpen (w a))) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (σ : Type) (_ : Fintype σ)
      (s : σ → (O X ⟶ ((P.pow (n+1)).tensor J).sheaf)),
        (⨆ a,isoOpen (s a)) = ⊤ ∧
        (∀ a, IsAffineOpen (isoOpen (s a))) ∧
        (∀ a, (isoOpen (s a) : Set X).Nonempty) := by
  classical
  choose α w hw hwa using hlocal
  have hex (x : X) : ∃ i, x ∈ isoOpen (t i) := by
    apply Opens.mem_iSup.mp
    rw [ht]; trivial
  choose i hi using hex
  have hex' (x : X) : ∃ a, (⟨x,hi x⟩ : (isoOpen (t (i x))).toScheme) ∈
      isoOpen (w (i x) a) := by
    apply Opens.mem_iSup.mp
    erw [hw]; trivial
  choose a ha using hex'
  let V (x : X) : X.Opens := (isoOpen (t (i x))).ι ''ᵁ isoOpen (w (i x) (a x))
  have hxV (x : X) : x ∈ V x := ⟨⟨x,hi x⟩,ha x,rfl⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (by intro x _; exact Set.mem_iUnion.mpr ⟨x,hxV x⟩)
  choose N hN using fun x : F => P.mixed_section_open_extension J (t (i x.val))
    ⟨x.val,hi x.val⟩ (w (i x.val) (a x.val))
  refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
  choose s hs using fun x : F => hN x n ((Finset.le_sup (Finset.mem_univ x)).trans hn)
  refine ⟨F,inferInstance,s,?_,?_,?_⟩
  · apply top_unique
    intro x _
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hF (show x ∈ Set.univ from trivial))
    obtain ⟨hyF,hxy⟩ := Set.mem_iUnion.mp hy
    apply Opens.mem_iSup.mpr
    refine ⟨⟨y,hyF⟩,?_⟩
    rw [show isoOpen (s ⟨y,hyF⟩) = V y from hs ⟨y,hyF⟩]
    exact hxy
  · intro x
    rw [show isoOpen (s x) = V x.val from hs x]
    exact (hwa (i x.val) (a x.val)).image_of_isOpenImmersion _
  · intro x
    rw [show isoOpen (s x) = V x.val from hs x]
    exact ⟨x.val,hxV x.val⟩

end
end PiExponentSeshadri.Geometry

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Approximation.SectionDivision ===
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Frames
variable {X : Scheme.{0}}

lemma section_value_naturality {M : X.Modules} (s : O X ⟶ M)
    {U V : X.Opens} (h : V ≤ U) :
    M.presheaf.map (homOfLE h).op (s.app U (1 : Γ(X,U))) =
      s.app V (1 : Γ(X,V)) := by
  have ht := CategoryTheory.congr_fun (s.mapPresheaf.naturality (homOfLE h).op)
    (1 : Γ(X,U))
  change s.app V (X.presheaf.map (homOfLE h).op (1 : Γ(X,U))) =
    M.presheaf.map (homOfLE h).op (s.app U (1 : Γ(X,U))) at ht
  simpa only [map_one] using ht.symm

lemma section_eq_zero_of_top_value {M : X.Modules} (s : O X ⟶ M)
    (hs : s.app ⊤ (1 : Γ(X,⊤)) = 0) : s = 0 := by
  ext U a
  change Γ(X,U) at a
  change s.app U a = 0
  have h := s.app_smul (r := a) (x := (1 : Γ(X,U)))
  change s.app U (a*1 : Γ(X,U)) = a • s.app U (1 : Γ(X,U)) at h
  rw [mul_one] at h
  rw [h, ← section_value_naturality s (show U ≤ ⊤ from le_top), hs,map_zero,smul_zero]

lemma section_eq_zero_of_local_restrictions {M : X.Modules} (s : O X ⟶ M)
    (hs : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ restrictSection U.ι s = 0) : s = 0 := by
  apply section_eq_zero_of_top_value
  let F : (X : TopCat).Sheaf AddCommGrpCat := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  apply TopCat.Presheaf.section_ext F ⊤ (s.app ⊤ (1 : Γ(X,⊤))) 0
  intro x hx
  obtain ⟨U,hxU,hU⟩ := hs x
  have hv : s.app U (1 : Γ(X,U)) = 0 := by
    have ht := congrArg (fun q : O U.toScheme ⟶ M.restrict U.ι =>
      q.app ⊤ (1 : Γ(U.toScheme,⊤))) hU
    change s.app (U.ι ''ᵁ ⊤) ((U.ι.appIso ⊤).inv (1 : Γ(U.toScheme,⊤))) = 0 at ht
    rw [map_one] at ht
    have htop : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
      rw [Scheme.Hom.image_top_eq_opensRange,Scheme.Opens.opensRange_ι]
    suffices h : ∀ V : X.Opens, V = U → s.app V (1 : Γ(X,V)) = 0 →
        s.app U (1 : Γ(X,U)) = 0 from h _ htop ht
    intro V he ht
    subst V
    exact ht
  change M.presheaf.germ ⊤ x hx (s.app ⊤ (1 : Γ(X,⊤))) =
    M.presheaf.germ ⊤ x hx 0
  rw [← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE (show U ≤ ⊤ from le_top)) x hxU]
  rw [section_value_naturality s, hv, map_zero, map_zero]

theorem global_division_of_local_lifts {M N : X.Modules} (f : M ⟶ N) [Mono f]
    (s : O X ⟶ N)
    (hs : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ t : O U.toScheme ⟶ M.restrict U.ι,
        t ≫ (Scheme.Modules.restrictFunctor U.ι).map f = restrictSection U.ι s) :
    ∃! t : O X ⟶ M, t ≫ f = s := by
  have hz : s ≫ cokernel.π f = 0 := by
    apply section_eq_zero_of_local_restrictions
    intro x
    obtain ⟨U,hx,t,ht⟩ := hs x
    refine ⟨U,hx,?_⟩
    have hc : restrictSection U.ι (s ≫ cokernel.π f) =
        restrictSection U.ι s ≫ (Scheme.Modules.restrictFunctor U.ι).map (cokernel.π f) := by
      simp only [restrictSection]
      erw [Functor.map_comp, Category.assoc]
    rw [hc, ← ht, Category.assoc, ← Functor.map_comp,cokernel.condition,Functor.map_zero,comp_zero]
  refine ⟨Abelian.monoLift _ s hz,Abelian.monoLift_comp _ s hz,?_⟩
  intro t ht
  apply (cancel_mono f).mp
  rw [ht,Abelian.monoLift_comp]

lemma framed_local_division {M N : X.Modules} (e : M ≅ O X) (d : N ≅ O X)
    (f : M ⟶ N) (s : O X ⟶ N)
    (hs : coefficient d s ∈ Ideal.span {endValue (e.inv ≫ f ≫ d.hom)}) :
    ∃ t : O X ⟶ M, t ≫ f = s := by
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hs
  refine ⟨scalarEnd r ≫ e.inv,?_⟩
  apply (cancel_mono d.hom).mp
  apply endValue_injective
  rw [Category.assoc,Category.assoc,endValue_comp,endValue_scalarEnd]
  change r * endValue (e.inv ≫ f ≫ d.hom) = coefficient d s
  rw [mul_comm,← hr]

end
end PiExponentSeshadri.Geometry

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.ReesRelativeSections ===
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.InvertibleLocal
open CategoryTheory AlgebraicGeometry Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X Y Z : Scheme.{0}}

lemma frame_ideal [IsAffine X] {I : X.IdealSheafData} {f : Y ⟶ X}
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y) (h : PresentsPullbackIdeal I f J ι)
    (j : Z ⟶ Y) [IsOpenImmersion j] [IsAffine Z]
    (e : J.sheaf.restrict j ≅ O Z) :
    ((I.comap f).comap j).ideal ⟨⊤,isAffineOpen_top Z⟩ =
      Ideal.span {endValue (e.inv ≫ restrictedInclusion J ι j)} := by
  change _ = Ideal.span {UnitEndomorphism.equation (e.inv ≫ restrictedInclusion J ι j) ⊤}
  rw [← UnitEndomorphism.image_principal _ ⊤, ← restricted_image J ι h j ⟨⊤, isAffineOpen_top Z⟩]
  ext r
  change (∃ s, (restrictedInclusion J ι j).val.app (op ⊤) s = r) ↔
    ∃ s, (restrictedInclusion J ι j).val.app (op ⊤) (e.inv.val.app (op ⊤) s) = r
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨e.hom.val.app (op ⊤) s, ?_⟩
    have ht : e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) s) = s :=
      congrArg (fun k : J.sheaf.restrict j ⟶ J.sheaf.restrict j => k.val.app (op ⊤) s) e.hom_inv_id
    rw [ht]; exact hs
  · rintro ⟨s, hs⟩
    exact ⟨e.inv.val.app (op ⊤) s, hs⟩
end PiExponentSeshadri.InvertibleLocal

namespace PiExponentSeshadri.ReesGrading
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.SpecMaps

private theorem mono_inv_comp {D : Type*} [Category D] {A B C : D}
    (e : A ≅ B) (f : A ⟶ C) (hf : Mono f) : Mono (e.inv ≫ f) := by
  let := hf
  infer_instance

private theorem map_comp_through {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B T : C} {U V : D}
    (u : U ⟶ F.obj A) (s : A ⟶ B) (t : B ⟶ T) (v : F.obj T ⟶ V) :
    (u ≫ F.map s) ≫ F.map t ≫ v = (u ≫ F.map (s ≫ t)) ≫ v := by
  simp only [Functor.map_comp, Category.assoc]

variable {R : Type} [CommRing R] (I : Ideal R)
variable {B : Scheme.{0}} (f : B ⟶ Spec (.of R))
  (J : LineBundle B) (ι : J.sheaf ⟶ O B)
  (hJ : PresentsPullbackIdeal (IdealPullback.specIdeal I) f J ι)
include hJ

theorem relative_generator_section (a : I) :
    ∃ s : O B ⟶ J.sheaf,
      s ≫ ι = scalarEnd ((coordinate f) a.val) := by
  let : Mono ι := hJ.1
  obtain ⟨s,hs,-⟩ := global_division_of_local_lifts ι
      (scalarEnd ((coordinate f) a.val)) (by
    intro x
    obtain ⟨U,hx,⟨e⟩,-⟩ := common_affine_frames J J x
    let r := endValue (e.inv ≫ InvertibleLocal.restrictedInclusion J ι U.1.ι)
    have hI : I.map (coordinate (U.1.ι ≫ f)).hom = Ideal.span {r} := by
      rw [← IdealPullback.specIdeal_coordinate,Scheme.IdealSheafData.comap_comp]
      exact InvertibleLocal.frame_ideal J ι hJ U.1.ι e
    have hmem : coefficient (Scheme.Modules.restrictUnitIso U.1.ι)
        (restrictSection U.1.ι (scalarEnd ((coordinate f) a.val))) ∈ Ideal.span {r} := by
      rw [← hI]
      have he : coefficient (Scheme.Modules.restrictUnitIso U.1.ι)
          (restrictSection U.1.ι (scalarEnd ((coordinate f) a.val))) =
          coordinate (U.1.ι ≫ f) a.val := by
        erw [coefficient, endValue_restrict, endValue_scalarEnd]
        rw [coordinate_comp]
        rfl
      rw [he]
      exact Ideal.mem_map_of_mem _ a.property
    obtain ⟨t,ht⟩ := framed_local_division e (Scheme.Modules.restrictUnitIso U.1.ι)
      ((Scheme.Modules.restrictFunctor U.1.ι).map ι)
      (restrictSection U.1.ι (scalarEnd ((coordinate f) a.val))) hmem
    exact ⟨U.1,hx,t,ht⟩)
  exact ⟨s,hs⟩

theorem relative_generator_section_open (β : B ⟶ affineBlowup I) (hβ : β ≫ projection I = f) (a : I)
    (s : O B ⟶ J.sheaf)
    (hs : s ≫ ι = scalarEnd ((coordinate f) a.val)) :
    SectionOpens.isoOpen s = β ⁻¹ᵁ Proj.basicOpen (piece I) (generator I a) := by
  let : Mono ι := hJ.1
  ext x
  obtain ⟨U,hx,⟨e⟩,-⟩ := common_affine_frames J J x
  let g := e.inv ≫ InvertibleLocal.restrictedInclusion J ι U.1.ι
  have hg : Mono g := mono_inv_comp e (InvertibleLocal.restrictedInclusion J ι U.1.ι)
    (@InvertibleLocal.restrictedInclusion_mono _ _ J ι U.1.ι inferInstance hJ.1)
  let r := endValue g
  have hr : IsRegular r := @UnitEndomorphism.equation_regular U.1.toScheme g hg ⊤
  have hI : I.map (coordinate (U.1.ι ≫ f)).hom = Ideal.span {r} := by
    rw [← IdealPullback.specIdeal_coordinate,Scheme.IdealSheafData.comap_comp]
    exact InvertibleLocal.frame_ideal J ι hJ U.1.ι e
  let h := principalScheme I U.1.toScheme (coordinate (U.1.ι ≫ f)).hom r hI hr
  have hh : h = U.1.ι ≫ β := by
    apply invertible_unique I h (U.1.ι ≫ β) (U.1.ι ≫ f)
    · exact (principalScheme_projection I U.1.toScheme _ r hI hr).trans (factor _)
    · rw [Category.assoc,hβ]
    · exact InvertibleLocal.invertible_restrict _ _ ⟨J,ι,hJ⟩ U.1.ι
  have hscalar : coefficient e (restrictSection U.1.ι s) * r =
      coordinate (U.1.ι ≫ f) a.val := by
    have hcomp : (restrictSection U.1.ι s ≫ e.hom) ≫ g =
        restrictSection U.1.ι (scalarEnd ((coordinate f) a.val)) ≫
          (Scheme.Modules.restrictUnitIso U.1.ι).hom := by
      dsimp [g,InvertibleLocal.restrictedInclusion]
      simp only [Category.assoc,Iso.hom_inv_id_assoc]
      rw [← hs]
      simp only [restrictSection]
      exact map_comp_through (Scheme.Modules.restrictFunctor U.1.ι)
        (Scheme.Modules.restrictUnitIso U.1.ι).inv s ι
        (Scheme.Modules.restrictUnitIso U.1.ι).hom
    have H := congrArg (endValue (X := U.1.toScheme)) hcomp
    rw [coordinate_comp]
    exact ((endValue_comp (restrictSection U.1.ι s ≫ e.hom) g).symm.trans H).trans
      ((endValue_restrict U.1.ι (scalarEnd ((coordinate f) a.val))).trans
        (congrArg U.1.ι.appTop (endValue_scalarEnd ((coordinate f) a.val))))
  have hc : coefficient e (restrictSection U.1.ι s) =
      BlowupLift.coefficient I (coordinate (U.1.ι ≫ f)).hom r hI a := by
    apply hr.left
    exact (mul_comm _ _).trans (hscalar.trans
      (BlowupLift.mul_coefficient I _ r hI a).symm)
  have hloc : U.1.ι ⁻¹ᵁ SectionOpens.isoOpen s =
      U.1.ι ⁻¹ᵁ β ⁻¹ᵁ Proj.basicOpen (piece I) (generator I a) := by
    rw [preimage_isoOpen s U.1.ι e,hc]
    have H := principalScheme_preimage I U.1.toScheme _ r hI hr a
    change h ⁻¹ᵁ _ = _ at H
    rw [hh] at H
    exact H.symm
  exact SetLike.ext_iff.mp hloc ⟨x,hx⟩

end

open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.SpecMaps
variable {R : Type} [CommRing R] (I : Ideal R)
variable {B : Scheme.{0}} (f : B ⟶ Spec (.of R))
  (J : LineBundle B) (ι : J.sheaf ⟶ O B)
  (hJ : PresentsPullbackIdeal (IdealPullback.specIdeal I) f J ι)
include hJ

theorem relative_affine_section_cover (hf : IsBlowup (IdealPullback.specIdeal I) f) :
    ∃ s : I → (O B ⟶ J.sheaf),
      (⨆ a, SectionOpens.isoOpen (s a)) = ⊤ ∧
      ∀ a, IsAffineOpen (SectionOpens.isoOpen (s a)) := by
  classical
  let e : B ≅ affineBlowup I := hf.iso (rees_isBlowup I)
  let : IsIso e.hom := ⟨⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩⟩
  choose s hs using relative_generator_section I f J ι hJ
  have ho a := relative_generator_section_open I f J ι hJ e.hom
    (hf.iso_hom_comp (rees_isBlowup I)) a (s a) (hs a)
  refine ⟨s,?_,fun a => ?_⟩
  · simp only [ho]
    exact e.hom.iSup_preimage_eq_top (iSup_generator_basicOpen I)
  · rw [ho]
    exact @IsAffineOpen.preimage_of_isIso B (affineBlowup I) _
      (Proj.isAffineOpen_basicOpen (piece I) (generator I a) (generator_mem I a)
        (by decide : 0 < (1:ℕ))) e.hom e.isIso_hom
end PiExponentSeshadri.ReesGrading

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.BlowupAffineSections ===
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Frames
variable {X B : Scheme.{0}} {I : X.IdealSheafData} {π : B ⟶ X}

theorem IsBlowup.affine_section_cover [IsAffine X] (hπ : IsBlowup I π)
    (J : LineBundle B) (ι : J.sheaf ⟶ O B) (hJ : PresentsPullbackIdeal I π J ι) :
    ∃ (α : Type) (s : α → (O B ⟶ J.sheaf)),
      (⨆ a, SectionOpens.isoOpen (s a)) = ⊤ ∧
      ∀ a, IsAffineOpen (SectionOpens.isoOpen (s a)) := by
  let A := I.ideal ⟨⊤,isAffineOpen_top X⟩
  have hp := hπ.postIso X.isoSpec (IdealPullback.specIdeal A)
    (IdealPullback.specIdeal_comap_toSpec I)
  obtain ⟨s,hs,ha⟩ := ReesGrading.relative_affine_section_cover A
    (π ≫ X.isoSpec.hom) J ι (presents_post_toSpec J ι hJ) hp
  exact ⟨A,s,hs,ha⟩

end
end PiExponentSeshadri.Geometry

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.BlowupAmpleTwist ===
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.Geometry
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.SectionOpens PiExponentSeshadri.Projective
variable {X : Scheme.{0}}

variable {B : Scheme.{0}} {I : X.IdealSheafData} {π : B ⟶ X}

theorem IsBlowup.eventual_ample_exceptional_twist [IsIntegral B] [CompactSpace B]
    [CompactSpace X] (hπ : IsBlowup I π) (L : LineBundle X) (hL : L.IsAmple)
    (J : LineBundle B) (ι : J.sheaf ⟶ O B) (hJ : PresentsPullbackIdeal I π J ι) :
    ∃ a N : ℕ, 0 < a ∧ ∀ n : ℕ, N ≤ n →
      ((((L.pow a).pullback π).pow (n+1)).tensor J).IsAmple := by
  classical
  obtain ⟨a,ha,l,s,hs,hsa,-⟩ := L.ample_common_degree_cover hL
  let P := (L.pow a).pullback π
  let t (i : Fin l) : O B ⟶ P.sheaf := pullbackSection π (s i)
  have ht i : isoOpen (t i) = π ⁻¹ᵁ isoOpen (s i) := pullback_isoOpen_eq (L.pow a) (s i) π
  have hc : (⨆ i,isoOpen (t i)) = ⊤ := pullback_sections_cover s hs π
  have hloc (i : Fin l) : ∃ (α : Type)
      (w : α → (O (isoOpen (t i)).toScheme ⟶ J.sheaf.restrict (isoOpen (t i)).ι)),
        (⨆ a,isoOpen (w a)) = ⊤ ∧ ∀ a, IsAffineOpen (isoOpen (w a)) := by
    rw [ht]
    let U : X.affineOpens := ⟨isoOpen (s i),hsa i⟩
    let : IsAffine U.1.toScheme := U.2
    exact (hπ.morphismRestrict U.1).affine_section_cover (J.restrict (π ⁻¹ᵁ U.1).ι)
      (InvertibleLocal.restrictedInclusion J ι (π ⁻¹ᵁ U.1).ι)
      (presents_morphismRestrict J ι hJ U)
  obtain ⟨N,hN⟩ := P.eventual_twist_affine_cover J t hc hloc
  refine ⟨a,N,ha,fun n hn => ?_⟩
  obtain ⟨σ,hσ,q,hq,hqa,-⟩ := hN n hn
  exact ((P.pow (n+1)).tensor J).ample_of_affine_section_cover q hq hqa

end

open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Frames
variable {X B : Scheme.{0}} {I : X.IdealSheafData} {π : B ⟶ X}

theorem IsBlowup.exists_ample_exceptional_power_gt_one
    [IsIntegral B] [CompactSpace B] [CompactSpace X]
    (hπ : IsBlowup I π) (L : LineBundle X) (hL : L.IsAmple)
    (J : LineBundle B) (ι : J.sheaf ⟶ O B) (hJ : PresentsPullbackIdeal I π J ι) :
    ∃ a : ℕ, 1 < a ∧ (((L.pullback π).pow a).tensor J).IsAmple := by
  obtain ⟨a,N,ha,h⟩ := hπ.eventual_ample_exceptional_twist L hL J ι hJ
  refine ⟨a*(N+2), ?_, ?_⟩
  · have hmul := Nat.mul_le_mul_right (N+2) (Nat.succ_le_of_lt ha)
    omega
  · apply PiExponent.AmpleIso.isAmple_of_sheaf_iso _ _ _ (h (N+1) (by omega))
    exact moduleTensorIso
      ((modulePowFunctor (N+2)).mapIso (PullbackTensor.powIso π L a) ≪≫
        linePowerMul (L.pullback π) a (N+2)) (Iso.refl _)

end PiExponentSeshadri.Geometry

namespace PiExponentSeshadri.BlowupGluing
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]

theorem exists_ample_exceptional_power_gt_one (I : X.IdealSheafData)
    (hI : I.support ≠ ⊤) (L : LineBundle X) (hL : L.IsAmple) :
    ∃ a : ℕ, 1 < a ∧
      (((L.pullback (projection I)).pow a).tensor (exceptionalLineBundle I)).IsAmple := by
  let := scheme_isIntegral I hI
  let : CompactSpace (scheme I) := QuasiCompact.compactSpace_of_compactSpace (projection I)
  exact (isBlowup I).exists_ample_exceptional_power_gt_one L hL
    (exceptionalLineBundle I) (exceptionalInclusion I) (exceptional_presents I)

end PiExponentSeshadri.BlowupGluing

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.CurveTwoAffineVanishing ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveTwoAffineVanishing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} [IsNoetherian X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]

theorem cohomology_subsingleton (U V : X.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hcover : U ⊔ V = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (cohomology M n) := by
  let D : Fin 2 → X.Opens := ![U,V]
  have hD : ∀ i, IsAffineOpen (D i) := by
    intro i
    fin_cases i
    · exact hU
    · exact hV
  have hc : (⨆ i, D i) = ⊤ := by
    calc
      (⨆ i, D i) = U ⊔ V := le_antisymm
        (iSup_le (fun i => by
          fin_cases i
          · exact le_sup_left
          · exact le_sup_right))
        (sup_le (le_iSup D 0) (le_iSup D 1))
      _ = ⊤ := hcover
  exact ⟨fun x y =>
    (SerreVanishing.ext_eq_zero_of_affine_cover 2 (by decide) D hD hc M n hn x).trans
      (SerreVanishing.ext_eq_zero_of_affine_cover 2 (by decide) D hD hc M n hn y).symm⟩

end PiExponent.CurveTwoAffineVanishing

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.PencilCohomologyCharts ===
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.Geometry.BaseSections

section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {K : Type} [CommRing K] {X Y : Scheme.{0}}

def Sections (_k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) := OpenSections M U
instance (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    AddCommGroup (Sections k M U) := inferInstanceAs (AddCommGroup (OpenSections M U))
instance globalModule (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Module Γ(X,⊤) (Sections k M U) := inferInstanceAs (Module Γ(X,⊤) (OpenSections M U))
instance baseModule (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Module K (Sections k M U) := Module.compHom (OpenSections M U) k

def res (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    Sections k M V →ₗ[K] Sections k M U where
  toFun := openRestriction M h
  map_add' := map_add _
  map_smul' r m := (openRestriction M h).map_smul (k r) m

def congr (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens} (h : U = V) :
    Sections k M U ≃ₗ[K] Sections k M V := by
  subst V
  exact LinearEquiv.refl K _

lemma congr_res (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens} (h : U = V)
    (m : Sections k M ⊤) : congr k M h (res k M (show U ≤ ⊤ from le_top) m) = res k M (show V ≤ ⊤ from le_top) m := by
  subst V
  rfl

lemma congr_naturality (k : K →+* Γ(X,⊤)) (M : X.Modules)
    {U V U' V' : X.Opens} (eU : U = U') (eV : V = V')
    (h : U ≤ V) (h' : U' ≤ V') (m : Sections k M V) :
    congr k M eU (res k M h m) = res k M h' (congr k M eV m) := by
  subst U' V'
  rfl

def restrictEquiv (k : K →+* Γ(X,⊤)) (M : X.Modules)
    (f : Y ⟶ X) [IsOpenImmersion f] (U : Y.Opens) :
    Sections (f.appTop.hom.comp k) (M.restrict f) U ≃ₗ[K]
      Sections k M (f ''ᵁ U) where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' r m := (restrictedOpenSections M f U).map_smul (k r) m

lemma restrictEquiv_res (k : K →+* Γ(X,⊤)) (M : X.Modules)
    (f : Y ⟶ X) [IsOpenImmersion f] {U V : Y.Opens} (h : U ≤ V)
    (m : Sections (f.appTop.hom.comp k) (M.restrict f) V) :
    restrictEquiv k M f U (res _ _ h m) =
      res k M (f.image_mono h) (restrictEquiv k M f V m) := rfl

lemma chart_image_top (U : X.Opens) : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]

lemma chart_image_preimage (U V : X.Opens) : U.ι ''ᵁ U.ι ⁻¹ᵁ V = U ⊓ V := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

def chartTop (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) ⊤ ≃ₗ[K] Sections k M U :=
  (restrictEquiv k M U.ι ⊤).trans (congr k M (chart_image_top U))

def chartOverlap (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V : X.Opens) :
    Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) (U.ι ⁻¹ᵁ V) ≃ₗ[K]
      Sections k M (U ⊓ V) :=
  (restrictEquiv k M U.ι (U.ι ⁻¹ᵁ V)).trans
    (congr k M (chart_image_preimage U V))

lemma chartRestriction (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V : X.Opens)
    (m : Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) ⊤) :
    chartOverlap k M U V (res _ _ le_top m) =
      res k M (show U ⊓ V ≤ U from inf_le_left) (chartTop k M U m) := by
  change congr k M (chart_image_preimage U V)
    (restrictEquiv k M U.ι (U.ι ⁻¹ᵁ V) (res _ _ le_top m)) = _
  rw [restrictEquiv_res]
  exact congr_naturality k M (chart_image_preimage U V) (chart_image_top U)
    _ _ _

end

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial
variable {K : Type} [CommRing K] {X : Scheme.{0}}

abbrev polynomialModule (k : K →+* Γ(X,⊤)) (t : Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Module K[X] (Sections k M U) :=
  Module.compHom (Sections k M U) (Polynomial.eval₂RingHom k t)

theorem polynomialTower (k : K →+* Γ(X,⊤)) (t : Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    letI := polynomialModule k t M U
    IsScalarTower K K[X] (Sections k M U) := by
  let := polynomialModule k t M U
  apply IsScalarTower.of_algebraMap_smul
  intro r m
  change (Polynomial.eval₂RingHom k t) (Polynomial.C r) • (m : OpenSections M U) =
    k r • (m : OpenSections M U)
  simp

def polynomialRes (k : K →+* Γ(X,⊤)) (t : Γ(X,⊤)) (M : X.Modules)
    {U V : X.Opens} (h : U ≤ V) :
    letI := polynomialModule k t M U
    letI := polynomialModule k t M V
    Sections k M V →ₗ[K[X]] Sections k M U := by
  letI := polynomialModule k t M U
  letI := polynomialModule k t M V
  exact { toFun := openRestriction M h
          map_add' := map_add _
          map_smul' := fun r m => (openRestriction M h).map_smul _ m }

theorem polynomial_localization [IsAffine X] (k : K →+* Γ(X,⊤))
    (t : Γ(X,⊤)) (M : X.Modules) [M.IsQuasicoherent] :
    letI := polynomialModule k t M ⊤
    letI := polynomialModule k t M (X.basicOpen t)
    IsLocalizedModule.Away (Polynomial.X : K[X])
      (polynomialRes k t M (X.basicOpen_le t)) := by
  let e := Polynomial.eval₂RingHom k t
  let : Algebra K[X] Γ(X,⊤) := e.toAlgebra
  let := polynomialModule k t M ⊤
  let := polynomialModule k t M (X.basicOpen t)
  let : IsScalarTower K[X] Γ(X,⊤) (Sections k M ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower K[X] Γ(X,⊤) (Sections k M (X.basicOpen t)) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let f : Sections k M ⊤ →ₗ[Γ(X,⊤)] Sections k M (X.basicOpen t) :=
    openRestriction M (X.basicOpen_le t)
  have he : algebraMap K[X] Γ(X,⊤) Polynomial.X = t := by
    change (Polynomial.eval₂RingHom k t) Polynomial.X = t
    simp
  let : IsLocalizedModule (.powers (algebraMap K[X] Γ(X,⊤) Polynomial.X)) f := by
    rw [he]
    exact affine_openRestriction_localize M t
  exact IsLocalizedModule.restrictScalars_powers (Polynomial.X : K[X]) f

theorem polynomial_finite [IsAffine X] (k : K →+* Γ(X,⊤))
    (t : Γ(X,⊤)) (L : LineBundle X)
    (h : (Polynomial.eval₂RingHom k t).Finite) :
    letI := polynomialModule k t L.sheaf ⊤
    Module.Finite K[X] (Sections k L.sheaf ⊤) := by
  let : Algebra K[X] Γ(X,⊤) := (Polynomial.eval₂RingHom k t).toAlgebra
  let : Module.Finite K[X] Γ(X,⊤) := h
  let := polynomialModule k t L.sheaf ⊤
  let : Module.Finite Γ(X,⊤) (Sections k L.sheaf ⊤) := L.affine_openSections_finite
  let : IsScalarTower K[X] Γ(X,⊤) (Sections k L.sheaf ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  exact Module.Finite.trans Γ(X,⊤) (Sections k L.sheaf ⊤)

end PiExponentSeshadri.Geometry.BaseSections

namespace PiExponentSeshadri.Geometry
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y : Scheme.{0}}

def chartModuleEquiv (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    {N : Y.Modules} (e : M.restrict f ≅ N) :
    letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
    letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
    OpenSections (M.restrict f) ⊤ ≃ₗ[Γ(X,⊤)] OpenSections N ⊤ := by
  letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
  let E := moduleIsoSections e ⊤
  exact { E.toEquiv with
    map_add' := E.map_add
    map_smul' := fun r m => E.map_smul (f.appTop r) m }

def chartModuleMap (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    {N : Y.Modules} (e : M.restrict f ≅ N) :
    letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
    OpenSections M ⊤ →ₗ[Γ(X,⊤)] OpenSections N ⊤ := by
  letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
  letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  exact (chartModuleEquiv M f e).toLinearMap ∘ₗ openImmersionTop M f

theorem chartModuleMap_localize [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (f : Y ⟶ X) [IsOpenImmersion f] {N : Y.Modules} (e : M.restrict f ≅ N)
    (t : Γ(X,⊤)) (ht : f.opensRange = X.basicOpen t) :
    letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
    IsLocalizedModule.Away t (chartModuleMap M f e) := by
  let := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  let := Module.compHom (OpenSections N ⊤) f.appTop.hom
  let : IsLocalizedModule.Away t (openImmersionTop M f) :=
    openImmersionTop_localize M f t ht
  exact IsLocalizedModule.of_linearEquiv (.powers t) (openImmersionTop M f)
    (chartModuleEquiv M f e)

namespace BaseSections
variable {K : Type} [CommRing K]

def chartMap (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) {N : Y.Modules} (e : M.restrict f ≅ N) :
    Sections kX M ⊤ →ₗ[K] Sections kY N ⊤ := by
  letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
  refine { toFun := chartModuleMap M f e
           map_add' := (chartModuleMap M f e).map_add
           map_smul' := ?_ }
  intro r m
  have h := (chartModuleMap M f e).map_smul (kX r) m
  change _ = (f.appTop (kX r)) • (chartModuleMap M f e m) at h
  exact h.trans (congrArg (fun c : Γ(Y,⊤) => c • chartModuleMap M f e m)
    (RingHom.congr_fun hk r))

lemma chartMap_smul (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) {N : Y.Modules} (e : M.restrict f ≅ N)
    (r : Γ(X,⊤)) (m : Sections kX M ⊤) :
    chartMap kX kY f hk M e (r • m) = f.appTop r • chartMap kX kY f hk M e m := by
  let := Module.compHom (OpenSections N ⊤) f.appTop.hom
  exact (chartModuleMap M f e).map_smul r m

end BaseSections
end PiExponentSeshadri.Geometry

namespace PiExponentSeshadri.Geometry.BaseSections
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial
variable {K : Type} [CommRing K] {X Y : Scheme.{0}}

lemma eval_transport (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) (hk : f.appTop.hom.comp kX = kY) (t : Γ(X,⊤))
    (p : K[X]) : f.appTop ((Polynomial.eval₂RingHom kX t) p) =
      (Polynomial.eval₂RingHom kY (f.appTop t)) p := by
  have h : f.appTop.hom.comp (Polynomial.eval₂RingHom kX t) =
      Polynomial.eval₂RingHom kY (f.appTop t) := by
    apply Polynomial.ringHom_ext
    · intro r
      simpa using RingHom.congr_fun hk r
    · simp
  exact RingHom.congr_fun h p

def chartPolynomialMap (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) {N : Y.Modules} (e : M.restrict f ≅ N) (t : Γ(X,⊤)) :
    letI := polynomialModule kX t M ⊤
    letI := polynomialModule kY (f.appTop t) N ⊤
    Sections kX M ⊤ →ₗ[K[X]] Sections kY N ⊤ := by
  letI := polynomialModule kX t M ⊤
  letI := polynomialModule kY (f.appTop t) N ⊤
  refine { toFun := chartMap kX kY f hk M e
           map_add' := (chartMap kX kY f hk M e).map_add
           map_smul' := ?_ }
  intro p m
  change chartMap kX kY f hk M e ((Polynomial.eval₂RingHom kX t) p • m) =
    (Polynomial.eval₂RingHom kY (f.appTop t)) p • chartMap kX kY f hk M e m
  rw [chartMap_smul, eval_transport kX kY f hk]

theorem chartPolynomialMap_localize [IsAffine X]
    (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) [M.IsQuasicoherent] {N : Y.Modules} (e : M.restrict f ≅ N)
    (t : Γ(X,⊤)) (ht : f.opensRange = X.basicOpen t) :
    letI := polynomialModule kX t M ⊤
    letI := polynomialModule kY (f.appTop t) N ⊤
    IsLocalizedModule.Away (Polynomial.X : K[X])
      (chartPolynomialMap kX kY f hk M e t) := by
  let : Algebra K[X] Γ(X,⊤) := (Polynomial.eval₂RingHom kX t).toAlgebra
  let := polynomialModule kX t M ⊤
  let := polynomialModule kY (f.appTop t) N ⊤
  let : Module Γ(X,⊤) (Sections kY N ⊤) :=
    Module.compHom (OpenSections N ⊤) f.appTop.hom
  let : IsScalarTower K[X] Γ(X,⊤) (Sections kX M ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower K[X] Γ(X,⊤) (Sections kY N ⊤) :=
    .of_algebraMap_smul (fun p m => by
      change f.appTop ((Polynomial.eval₂RingHom kX t) p) • (m : OpenSections N ⊤) =
        (Polynomial.eval₂RingHom kY (f.appTop t)) p • (m : OpenSections N ⊤)
      rw [eval_transport kX kY f hk])
  let F : Sections kX M ⊤ →ₗ[Γ(X,⊤)] Sections kY N ⊤ := chartModuleMap M f e
  have he : algebraMap K[X] Γ(X,⊤) Polynomial.X = t := by
    change (Polynomial.eval₂RingHom kX t) Polynomial.X = t
    simp
  let : IsLocalizedModule (.powers (algebraMap K[X] Γ(X,⊤) Polynomial.X)) F := by
    rw [he]
    exact chartModuleMap_localize M f e t ht
  have h := IsLocalizedModule.restrictScalars_powers (Polynomial.X : K[X]) F
  exact h
end PiExponentSeshadri.Geometry.BaseSections

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.PencilCohomologyFiniteCharts ===
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.Projective

section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial HomogeneousLocalization
noncomputable local instance inst_Cohomology_PencilCohomologyFiniteCharts_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [CommRing K]

theorem pencil_polynomial_irrelevant_le :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ K)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X (R := K) : σ → MvPolynomial σ K)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn p hp
  change p ∈ idealOfVars σ K
  rw [← pow_one (idealOfVars σ K), mem_pow_idealOfVars_iff]
  intro d hd
  change 1 ≤ d.sum fun _ v => v
  rw [Finsupp.sum, ← hp.degree_eq_sum_deg_support hd]
  exact hn

def projectiveCoordinateCover : (Proj (homogeneousSubmodule σ K)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan _ (X (R := K))
    (m := fun _ => 1) (fun i => isHomogeneous_X K i) (fun _ => by decide)
    pencil_polynomial_irrelevant_le

open PiExponentSeshadri.Frames

lemma affine_evaluation_finite {R : Type} [CommRing R] {Y : Scheme}
    (f : R →+* Γ(Y,⊤)) [IsFinite (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f))] :
    f.Finite := by
  let g := Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)
  have hEq : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop = CommRingCat.ofHom f := by
    simp only [g, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  have h := g.finite_appTop.comp (RingHom.Finite.of_surjective
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective)
  change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom.Finite at h
  simpa only [hEq, CommRingCat.hom_ofHom] using h

lemma normalized_evalAway_polyToChart {R : Type} [CommRing R]
    (k : K →+* R) (a : σ → R) (i : σ) (hi : a i = 1) :
    (evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k a) (MvPolynomial.X i)
      (by simpa only [eval₂Hom_X',hi] using (isUnit_one : IsUnit (1 : R)))).comp
      (polyToChart i) = eval₂Hom k (fun j : ChartVariables i => a j) := by
  let F := evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k a) (MvPolynomial.X i)
    (by simpa only [eval₂Hom_X',hi] using (isUnit_one : IsUnit (1 : R)))
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, polyToChart, eval₂Hom_C]
    change F (chartConstants i r) = k r
    exact evalAway_constants i k a hi r
  · intro j
    simp only [RingHom.comp_apply, polyToChart, eval₂Hom_X']
    change F (chartCoordinate i j.val) = a j.val
    have H := evalAway_mk_clear (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k a) (isHomogeneous_X K i)
      (show IsUnit ((eval₂Hom k a) (MvPolynomial.X i)) by simpa only [eval₂Hom_X',hi] using
        (isUnit_one : IsUnit (1 : R))) 1 (X j.val) (by simpa using isHomogeneous_X K j.val)
    simpa only [chartCoordinate, eval₂Hom_X',hi,one_pow,mul_one] using H

theorem finite_sectionsMorphism_chart {X : Scheme} {M : X.Modules}
    (k : K →+* Γ(X,⊤)) (s : σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (i : σ) :
    IsAffine (SectionOpens.isoOpen (s i)).toScheme ∧
    (eval₂Hom ((SectionOpens.isoOpen (s i)).ι.appTop.hom.comp k)
      (fun j : ChartVariables i => coefficient (sectionFrame (s i))
        (restrictSection (SectionOpens.isoOpen (s i)).ι (s j)))).Finite := by
  let V := projectiveCoordinateCover (K := K) (σ := σ)
  let U := SectionOpens.isoOpen (s i)
  let k' := U.ι.appTop.hom.comp k
  let a : σ → Γ(U.toScheme,⊤) := fun j => coefficient (sectionFrame (s i))
    (restrictSection U.ι (s j))
  have hi : a i = 1 := sectionFrame_normalized (s i)
  let f := evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k' a) (MvPolynomial.X i)
    (by simpa only [eval₂Hom_X',hi] using (isUnit_one : IsUnit (1 : Γ(U.toScheme,⊤))))
  let g : U.toScheme ⟶ Spec (CommRingCat.of (Away (homogeneousSubmodule σ K) (MvPolynomial.X i))) :=
    U.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)
  have hV : IsOpenImmersion (V.f i) := by
    exact inferInstanceAs (IsOpenImmersion
      (Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide)))
  have H : IsPullback g U.ι (V.f i) (sectionsMorphism k s hs) := by
    apply @IsOpenImmersion.isPullback _ _ _ _ g U.ι (V.f i)
      (sectionsMorphism k s hs) (inferInstanceAs (IsOpenImmersion U.ι)) hV
    · exact (sectionsMorphism_local k s hs i).trans (Category.assoc _ _ _).symm
    · change _ ⁻¹ᵁ (Proj.awayι (homogeneousSubmodule σ K) (MvPolynomial.X i) _ _).opensRange = _
      erw [Proj.opensRange_awayι, sectionsMorphism_preimage, Scheme.Opens.opensRange_ι]
  have hg : IsFinite g := by
    exact MorphismProperty.of_isPullback H.flip (inferInstance : IsFinite (sectionsMorphism k s hs))
  refine ⟨isAffine_of_isAffineHom g, ?_⟩
  have hf := (@affine_evaluation_finite _ _ U.toScheme f hg).comp (RingHom.Finite.of_surjective
    (polyToChart (R := K) i) (polynomialChartEquiv (R := K) i).symm.surjective)
  rwa [normalized_evalAway_polyToChart k' a i hi] at hf

instance boolChartUnique (i : Bool) : Unique (ChartVariables i) where
  default := ⟨!i, by cases i <;> decide⟩
  uniq j := by rcases j with ⟨j,hj⟩; cases i <;> cases j <;> simp_all

theorem finite_pencil_chart {X : Scheme} {M : X.Modules}
    (k : K →+* Γ(X,⊤)) (s : Bool → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (i : Bool) :
    IsAffine (SectionOpens.isoOpen (s i)).toScheme ∧
    (Polynomial.eval₂RingHom ((SectionOpens.isoOpen (s i)).ι.appTop.hom.comp k)
      (coefficient (sectionFrame (s i))
        (restrictSection (SectionOpens.isoOpen (s i)).ι (s (!i))))).Finite := by
  obtain ⟨hA,hf⟩ := finite_sectionsMorphism_chart k s hs i
  refine ⟨hA, ?_⟩
  have h := hf.comp (RingHom.Finite.of_surjective
    (MvPolynomial.uniqueAlgEquiv K (ChartVariables i)).symm.toRingHom
    (MvPolynomial.uniqueAlgEquiv K (ChartVariables i)).symm.surjective)
  have he : (eval₂Hom ((SectionOpens.isoOpen (s i)).ι.appTop.hom.comp k)
      (fun j : ChartVariables i => coefficient (sectionFrame (s i))
        (restrictSection (SectionOpens.isoOpen (s i)).ι (s j)))).comp
      (MvPolynomial.uniqueAlgEquiv K (ChartVariables i)).symm.toRingHom =
      Polynomial.eval₂RingHom ((SectionOpens.isoOpen (s i)).ι.appTop.hom.comp k)
      (coefficient (sectionFrame (s i))
        (restrictSection (SectionOpens.isoOpen (s i)).ι (s (!i)))) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.uniqueAlgEquiv]
    · have hd : (default : ChartVariables i).val = !i :=
        congrArg Subtype.val (Subsingleton.elim (default : ChartVariables i)
          ⟨!i, by cases i <;> decide⟩)
      simpa [MvPolynomial.uniqueAlgEquiv] using congrArg
        (fun j => coefficient (sectionFrame (s i))
          (restrictSection (SectionOpens.isoOpen (s i)).ι (s j))) hd
  rwa [he] at h
end

open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames
variable {X : Scheme.{0}} {M : X.Modules}

lemma pencil_overlap_basic (s : Bool → (O X ⟶ M)) (i : Bool) :
    (SectionOpens.isoOpen (s i)).ι ⁻¹ᵁ SectionOpens.isoOpen (s (!i)) =
      (SectionOpens.isoOpen (s i)).toScheme.basicOpen
        (coefficient (sectionFrame (s i))
          (restrictSection (SectionOpens.isoOpen (s i)).ι (s (!i)))) :=
  preimage_isoOpen _ _ _

lemma pencil_overlap_reciprocal (s : Bool → (O X ⟶ M)) :
    let U := SectionOpens.isoOpen (s false)
    let V := SectionOpens.isoOpen (s true)
    let a := X.homOfLE (show U ⊓ V ≤ U from inf_le_left)
    let b := X.homOfLE (show U ⊓ V ≤ V from inf_le_right)
    a.appTop (coefficient (sectionFrame (s false)) (restrictSection U.ι (s true))) *
      b.appTop (coefficient (sectionFrame (s true)) (restrictSection V.ι (s false))) = 1 := by
  intro U V a b
  obtain ⟨c,hc⟩ := overlap_coefficients U.ι V.ι a b
    (by simp only [a,b, Scheme.homOfLE_ι])
    (sectionFrame (s false)) (sectionFrame (s true))
  have h0 := hc (s false)
  have h1 := hc (s true)
  have hv : b.appTop (coefficient (sectionFrame (s true))
      (restrictSection V.ι (s false))) = c := by
    simpa only [U, sectionFrame_normalized, map_one, mul_one] using h0
  rw [hv, mul_comm]
  simpa only [V, sectionFrame_normalized, map_one] using h1.symm

end PiExponentSeshadri.Projective

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.PencilCohomologyLaurent ===
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.LaurentTails
open LaurentPolynomial
open scoped LaurentPolynomial
variable {K M : Type*} [Field K] [AddCommGroup M]
  [Module K M] [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]

omit [IsScalarTower K K[T;T⁻¹] M] in
lemma positive_tail (A : Submodule K M)
    (hA : ∀ x ∈ A, (T 1 : K[T;T⁻¹]) • x ∈ A) {x : M} (hx : x ∈ A) :
    ∀ n : ℕ, (T (n : ℤ) : K[T;T⁻¹]) • x ∈ A := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    simpa only [Nat.cast_add, Nat.cast_one, add_comm (n : ℤ) 1, T_add, mul_smul]
      using hA _ ih

omit [IsScalarTower K K[T;T⁻¹] M] in
lemma negative_tail (B : Submodule K M)
    (hB : ∀ x ∈ B, (T (-1) : K[T;T⁻¹]) • x ∈ B) {x : M} (hx : x ∈ B) :
    ∀ n : ℕ, (T (-(n : ℤ)) : K[T;T⁻¹]) • x ∈ B := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have he : -((n + 1 : ℕ) : ℤ) = -1 + -(n : ℤ) := by omega
    simpa only [he, T_add, mul_smul] using hB _ ih

theorem quotient_finite [Module.Finite K[T;T⁻¹] M]
    (A B : Submodule K M)
    (hA : ∀ x ∈ A, (T 1 : K[T;T⁻¹]) • x ∈ A)
    (hB : ∀ x ∈ B, (T (-1) : K[T;T⁻¹]) • x ∈ B)
    (locA : ∀ x : M, ∃ n : ℕ, (T (n : ℤ) : K[T;T⁻¹]) • x ∈ A)
    (locB : ∀ x : M, ∃ n : ℕ, (T (-(n : ℤ)) : K[T;T⁻¹]) • x ∈ B) :
    Module.Finite K (M ⧸ (A ⊔ B)) := by
  classical
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := K[T;T⁻¹]) (M := M)
  choose a ha using fun i : Fin n => locA (s i)
  choose b hb using fun i : Fin n => locB (s i)
  let q := (A ⊔ B).mkQ
  let J := (i : Fin n) × ↥(Finset.Icc (-(b i : ℤ)) (a i : ℤ))
  let g : J → M ⧸ (A ⊔ B) := fun v => q ((T v.2.val : K[T;T⁻¹]) • s v.1)
  let W := Submodule.span K (Set.range g)
  have monomial (i : Fin n) (z : ℤ) : q ((T z : K[T;T⁻¹]) • s i) ∈ W := by
    by_cases hzA : (a i : ℤ) ≤ z
    · have he : z = ((z - a i).toNat : ℤ) + a i := by omega
      have hm : (T z : K[T;T⁻¹]) • s i ∈ A := by
        rw [he, T_add, mul_smul]
        exact positive_tail A hA (ha i) _
      have hq : q ((T z : K[T;T⁻¹]) • s i) = 0 :=
        (Submodule.Quotient.mk_eq_zero (A ⊔ B)).mpr ((show A ≤ A ⊔ B from le_sup_left) hm)
      rw [hq]; exact W.zero_mem
    · by_cases hzB : z ≤ -(b i : ℤ)
      · have he : z = -((-(b i : ℤ) - z).toNat : ℤ) + -(b i : ℤ) := by omega
        have hm : (T z : K[T;T⁻¹]) • s i ∈ B := by
          rw [he, T_add, mul_smul]
          exact negative_tail B hB (hb i) _
        have hq : q ((T z : K[T;T⁻¹]) • s i) = 0 :=
          (Submodule.Quotient.mk_eq_zero (A ⊔ B)).mpr ((show B ≤ A ⊔ B from le_sup_right) hm)
        rw [hq]; exact W.zero_mem
      · exact Submodule.subset_span ⟨⟨i,⟨z,Finset.mem_Icc.mpr (by omega)⟩⟩,rfl⟩
  have scalar_monomial (i : Fin n) (p : K[T;T⁻¹]) : q (p • s i) ∈ W := by
    induction p using LaurentPolynomial.induction_on' with
    | add p p' hp hp' => simpa only [add_smul, map_add] using W.add_mem hp hp'
    | C_mul_T z c =>
      rw [mul_smul, C_eq_algebraMap, algebraMap_smul, map_smul]
      exact W.smul_mem c (monomial i z)
  have spans : W = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨m,rfl⟩ := (A ⊔ B).mkQ_surjective x
    have hm : m ∈ Submodule.span K[T;T⁻¹] (Set.range s) := hs ▸ Submodule.mem_top
    have hp : ∀ p : K[T;T⁻¹], q (p • m) ∈ W := by
      induction hm using Submodule.span_induction with
      | mem m hm => obtain ⟨i,rfl⟩ := hm; exact scalar_monomial i
      | zero => intro p; simp
      | add x y hx hy ihx ihy =>
        intro p
        simpa only [smul_add, map_add] using W.add_mem (ihx p) (ihy p)
      | smul a x hx ih => intro p; simpa only [smul_smul] using ih (p * a)
    change q m ∈ W
    simpa only [one_smul] using hp 1
  exact Module.Finite.of_fg_top (spans ▸ Submodule.fg_span (Set.finite_range g))

end PiExponentSeshadri.LaurentTails

namespace PiExponentSeshadri.LaurentCech
open LaurentPolynomial
open scoped LaurentPolynomial Polynomial
variable {K N P Q : Type*} [Field K]
  [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module K N] [Module K P] [Module K Q]
  [Module K[X] N] [Module K[X] P] [Module K[X] Q]
  [IsScalarTower K K[X] N] [IsScalarTower K K[X] P] [IsScalarTower K K[X] Q]

omit [IsScalarTower K K[X] P] in
theorem cokernel_finite [Module.Finite K[X] N]
    (f : N →ₗ[K[X]] Q) [IsLocalizedModule.Away (Polynomial.X : K[X]) f]
    (g : P →ₗ[K] Q)
    (inverse_coordinate : ∀ y : P,
      (Polynomial.X : K[X]) • g ((Polynomial.X : K[X]) • y) = g y)
    (opposite_denominators : ∀ x : Q, ∃ n : ℕ, ∃ y : P,
      ((Polynomial.X : K[X])^n) • g y = x) :
    Module.Finite K (Q ⧸ ((f.restrictScalars K).range ⊔ g.range)) := by
  let : Module K[T;T⁻¹] Q := IsLocalizedModule.module
    (.powers (Polynomial.X : K[X])) f
  let : IsScalarTower K[X] K[T;T⁻¹] Q :=
    IsLocalizedModule.isScalarTower_module (.powers (Polynomial.X : K[X])) f
  let : IsScalarTower K K[T;T⁻¹] Q := .of_algebraMap_smul (fun c x => by
    rw [← C_eq_algebraMap, ← Polynomial.toLaurent_C,
      ← algebraMap_eq_toLaurent, algebraMap_smul]
    exact algebraMap_smul K[X] c x)
  let : Module.Finite K[T;T⁻¹] Q :=
    Module.Finite.of_isLocalizedModule (.powers (Polynomial.X : K[X])) f
  have pos (n : ℕ) (x : Q) : (T (n : ℤ) : K[T;T⁻¹]) • x =
      ((Polynomial.X : K[X])^n) • x := by
    rw [← Polynomial.toLaurent_X_pow, ← algebraMap_eq_toLaurent, algebraMap_smul]
  have pos1 (x : Q) : (T 1 : K[T;T⁻¹]) • x = (Polynomial.X : K[X]) • x := by
    simpa only [Nat.cast_one, pow_one] using pos 1 x
  have cancel (n : ℕ) (x : Q) : (T (-(n : ℤ)) : K[T;T⁻¹]) •
      ((T (n : ℤ) : K[T;T⁻¹]) • x) = x := by
    rw [← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  apply LaurentTails.quotient_finite (A := (f.restrictScalars K).range) (B := g.range)
  · rintro _ ⟨y,rfl⟩
    refine ⟨(Polynomial.X : K[X]) • y, ?_⟩
    change f ((Polynomial.X : K[X]) • y) = (T 1 : K[T;T⁻¹]) • f y
    rw [map_smul, pos1]
  · rintro _ ⟨y,rfl⟩
    refine ⟨(Polynomial.X : K[X]) • y, ?_⟩
    have h := congrArg (fun z : Q => (T (-1) : K[T;T⁻¹]) • z)
      (inverse_coordinate y)
    rw [← pos1] at h
    have hc (z : Q) : (T (-1) : K[T;T⁻¹]) • ((T 1 : K[T;T⁻¹]) • z) = z := by
      simpa only [Nat.cast_one] using cancel 1 z
    rw [hc] at h
    exact h
  · intro x
    obtain ⟨n,y,hy⟩ := (inferInstance : IsLocalizedModule.Away (Polynomial.X : K[X]) f).surj _ _ x
    refine ⟨n, y, ?_⟩
    change f y = (T (n : ℤ) : K[T;T⁻¹]) • x
    rw [pos]
    exact hy.symm
  · intro x
    obtain ⟨n,y,hy⟩ := opposite_denominators x
    refine ⟨n,y,?_⟩
    rw [← hy, ← pos n, cancel n]
end PiExponentSeshadri.LaurentCech

namespace PiExponentSeshadri.LaurentLattices

section
open LaurentPolynomial Polynomial Module
open scoped LaurentPolynomial
variable {K : Type*} [Field K]

instance : IsPrincipalIdealRing K[T;T⁻¹] where
  principal I := by
    obtain ⟨a,ha⟩ := (IsPrincipalIdealRing.principal (I.under K[X])).principal
    refine ⟨⟨algebraMap K[X] K[T;T⁻¹] a, ?_⟩⟩
    rw [← IsLocalization.map_under (Submonoid.powers (Polynomial.X : K[X]))
      K[T;T⁻¹] I, ha, Ideal.map_span, Set.image_singleton]

def boundedBelow {ι M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
    [Module K M] [IsScalarTower K K[T;T⁻¹] M]
    (b : Basis ι K[T;T⁻¹] M) (l : ℤ) : Submodule K M :=
  ⨅ i, (AddMonoidAlgebra.supported K K (Set.Ici l)).comap
    (((Finsupp.lapply i).comp b.repr.toLinearMap).restrictScalars K)

def boundedAbove {ι M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
    [Module K M] [IsScalarTower K K[T;T⁻¹] M]
    (b : Basis ι K[T;T⁻¹] M) (u : ℤ) : Submodule K M :=
  ⨅ i, (AddMonoidAlgebra.supported K K (Set.Iic u)).comap
    (((Finsupp.lapply i).comp b.repr.toLinearMap).restrictScalars K)

variable {ι M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
  [Module K M] [IsScalarTower K K[T;T⁻¹] M]

lemma mem_boundedBelow (b : Basis ι K[T;T⁻¹] M) (l : ℤ) (x : M) :
    x ∈ boundedBelow b l ↔ ∀ i z, z < l → ((b.repr x) i).coeff z = 0 := by
  simp only [boundedBelow, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, Finsupp.lapply_apply, AddMonoidAlgebra.mem_supported',
    Set.mem_Ici, not_le]

lemma mem_boundedAbove (b : Basis ι K[T;T⁻¹] M) (u : ℤ) (x : M) :
    x ∈ boundedAbove b u ↔ ∀ i z, u < z → ((b.repr x) i).coeff z = 0 := by
  simp only [boundedAbove, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, Finsupp.lapply_apply, AddMonoidAlgebra.mem_supported',
    Set.mem_Iic, not_le]

lemma coeff_T_mul (p : K[T;T⁻¹]) (n z : ℤ) :
    (T n * p).coeff z = p.coeff (z-n) := by
  simp only [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1
  omega

lemma below_shift (b : Basis ι K[T;T⁻¹] M) (l : ℤ) {x : M}
    (hx : x ∈ boundedBelow b l) (n : ℕ) :
    (T (n : ℤ) : K[T;T⁻¹]) • x ∈ boundedBelow b l := by
  rw [mem_boundedBelow] at hx ⊢
  intro i z hz
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_T_mul]
  exact hx i _ (by omega)

lemma above_shift (b : Basis ι K[T;T⁻¹] M) (u : ℤ) {x : M}
    (hx : x ∈ boundedAbove b u) (n : ℕ) :
    (T (-(n : ℤ)) : K[T;T⁻¹]) • x ∈ boundedAbove b u := by
  rw [mem_boundedAbove] at hx ⊢
  intro i z hz
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_T_mul]
  exact hx i _ (by omega)

theorem band_finite [Fintype ι] (b : Basis ι K[T;T⁻¹] M) (l u : ℤ) :
    Module.Finite K ↥(boundedBelow b l ⊓ boundedAbove b u) := by
  classical
  let W := boundedBelow b l ⊓ boundedAbove b u
  let J := ι × ↥(Finset.Icc l u)
  let φ : W →ₗ[K] (J → K) := LinearMap.pi (fun j =>
    (Finsupp.lapply j.2.val).comp ((AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap.comp
      ((((Finsupp.lapply j.1).comp b.repr.toLinearMap).restrictScalars K).comp W.subtype)))
  apply Module.Finite.of_injective φ
  intro x y hxy
  apply Subtype.ext
  apply b.repr.injective
  ext i z
  by_cases hzL : z < l
  · rw [(mem_boundedBelow b l x.val).mp x.property.1 i z hzL,
      (mem_boundedBelow b l y.val).mp y.property.1 i z hzL]
  · by_cases hzU : u < z
    · rw [(mem_boundedAbove b u x.val).mp x.property.2 i z hzU,
        (mem_boundedAbove b u y.val).mp y.property.2 i z hzU]
    · exact congrFun hxy (i,⟨z,Finset.mem_Icc.mpr (by omega)⟩)

lemma finite_generators_bounded [Fintype ι] {κ : Type*} [Fintype κ]
    (b : Basis ι K[T;T⁻¹] M) (s : κ → M) :
    ∃ l u : ℤ, ∀ j, s j ∈ boundedBelow b l ∧ s j ∈ boundedAbove b u := by
  classical
  let S : Set ℤ := ⋃ i, ⋃ j, (↑((b.repr (s j)) i).coeff.support : Set ℤ)
  have hS : S.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    Finset.finite_toSet _
  obtain ⟨l,hl⟩ := hS.bddBelow
  obtain ⟨u,hu⟩ := hS.bddAbove
  refine ⟨l,u,fun j => ⟨?_,?_⟩⟩
  · rw [mem_boundedBelow]
    intro i z hz
    by_contra hn
    have hm : z ∈ S := Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨j,Finsupp.mem_support_iff.mpr hn⟩⟩
    exact (not_le.mpr hz) (hl hm)
  · rw [mem_boundedAbove]
    intro i z hz
    by_contra hn
    have hm : z ∈ S := Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨j,Finsupp.mem_support_iff.mpr hn⟩⟩
    exact (not_le.mpr hz) (hu hm)

theorem intersection_finite [Module.Finite K[T;T⁻¹] M]
    [Module.IsTorsionFree K[T;T⁻¹] M]
    (A B : Submodule K M) {κ τ : Type*} [Fintype κ] [Fintype τ]
    (s : κ → M) (t : τ → M)
    (hA : A ≤ Submodule.span K (Set.range (fun j : κ × ℕ =>
      (T (j.2 : ℤ) : K[T;T⁻¹]) • s j.1)))
    (hB : B ≤ Submodule.span K (Set.range (fun j : τ × ℕ =>
      (T (-(j.2 : ℤ)) : K[T;T⁻¹]) • t j.1))) :
    Module.Finite K ↥(A ⊓ B) := by
  let b := Module.Free.chooseBasis K[T;T⁻¹] M
  obtain ⟨l,_,hs⟩ := finite_generators_bounded b s
  obtain ⟨_,u,ht⟩ := finite_generators_bounded b t
  have hbelow : A ≤ boundedBelow b l := hA.trans (Submodule.span_le.mpr (by
    rintro _ ⟨⟨j,n⟩,rfl⟩
    exact below_shift b l (hs j).1 n))
  have habove : B ≤ boundedAbove b u := hB.trans (Submodule.span_le.mpr (by
    rintro _ ⟨⟨j,n⟩,rfl⟩
    exact above_shift b u (ht j).2 n))
  let := band_finite b l u
  exact Module.Finite.of_injective (Submodule.inclusion (inf_le_inf hbelow habove))
    (Submodule.inclusion_injective _)

end

section
open LaurentPolynomial Polynomial Module
open scoped LaurentPolynomial
variable {K : Type*} [Field K]

instance laurent_finiteType : Algebra.FiniteType K K[T;T⁻¹] := by
  let : IsScalarTower K K[X] K[T;T⁻¹] := IsScalarTower.of_algebraMap_eq (fun c => by
    simp only [Polynomial.algebraMap_eq, algebraMap_eq_toLaurent, Polynomial.toLaurent_C,
      ← LaurentPolynomial.C_eq_algebraMap])
  let : Algebra.FinitePresentation K[X] K[T;T⁻¹] :=
    IsLocalization.Away.finitePresentation (Polynomial.X : K[X])
  let : Algebra.FiniteType K[X] K[T;T⁻¹] := inferInstance
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K K[X]) inferInstance

lemma quotient_finite (a : K[T;T⁻¹]) (ha : a ≠ 0) :
    Module.Finite K (K[T;T⁻¹] ⧸ Ideal.span {a}) := by
  have hlen := isFiniteLength_quotient_span_singleton K[T;T⁻¹]
    (mem_nonZeroDivisors_of_ne_zero ha)
  let := (isFiniteLength_iff_isNoetherian_isArtinian.mp hlen).2
  let : IsArtinianRing (K[T;T⁻¹] ⧸ Ideal.span {a}) :=
    isArtinian_of_tower K[T;T⁻¹] inferInstance
  exact Module.finite_of_isArtinianRing K _

theorem torsion_finite {M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
    [Module K M] [IsScalarTower K K[T;T⁻¹] M] [Module.Finite K[T;T⁻¹] M]
    (hM : Module.IsTorsion K[T;T⁻¹] M) : Module.Finite K M := by
  obtain ⟨a,ha,hn⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hM
  have hkill : Module.IsTorsionBy K[T;T⁻¹] M a := fun x =>
    Submodule.mem_annihilator.mp ha x trivial
  let hset : Module.IsTorsionBySet K[T;T⁻¹] M (Ideal.span {a}) :=
    (Module.isTorsionBySet_span_singleton_iff a).mpr hkill
  let := hset.module
  let : IsScalarTower K[T;T⁻¹] (K[T;T⁻¹] ⧸ Ideal.span {a}) M := hset.isScalarTower
  let : IsScalarTower K (K[T;T⁻¹] ⧸ Ideal.span {a}) M := hset.isScalarTower
  let : Module.Finite (K[T;T⁻¹] ⧸ Ideal.span {a}) M :=
    Module.Finite.of_restrictScalars_finite K[T;T⁻¹] _ M
  let := quotient_finite a (nonZeroDivisors.ne_zero hn)
  exact Module.Finite.trans (K[T;T⁻¹] ⧸ Ideal.span {a}) M
end

section
open LaurentPolynomial Polynomial Module
open scoped LaurentPolynomial
variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
  [Module K M] [IsScalarTower K K[T;T⁻¹] M]

theorem intersection_finite_general [Module.Finite K[T;T⁻¹] M]
    (A B : Submodule K M) {κ τ : Type*} [Fintype κ] [Fintype τ]
    (s : κ → M) (t : τ → M)
    (hA : A ≤ Submodule.span K (Set.range (fun j : κ × ℕ =>
      (T (j.2 : ℤ) : K[T;T⁻¹]) • s j.1)))
    (hB : B ≤ Submodule.span K (Set.range (fun j : τ × ℕ =>
      (T (-(j.2 : ℤ)) : K[T;T⁻¹]) • t j.1))) :
    Module.Finite K ↥(A ⊓ B) := by
  let D := Submodule.torsion K[T;T⁻¹] M
  let q := D.mkQ.restrictScalars K
  let : Module.Finite K D := torsion_finite Submodule.torsion_isTorsion
  have ha : A.map q ≤ Submodule.span K (Set.range (fun j : κ × ℕ =>
      (T (j.2 : ℤ) : K[T;T⁻¹]) • q (s j.1))) := by
    apply (Submodule.map_mono hA).trans
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨j,rfl⟩,rfl⟩
    exact ⟨j, (D.mkQ.map_smul _ _).symm⟩
  have hb : B.map q ≤ Submodule.span K (Set.range (fun j : τ × ℕ =>
      (T (-(j.2 : ℤ)) : K[T;T⁻¹]) • q (t j.1))) := by
    apply (Submodule.map_mono hB).trans
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨j,rfl⟩,rfl⟩
    exact ⟨j, (D.mkQ.map_smul _ _).symm⟩
  let := intersection_finite (A.map q) (B.map q) (fun i => q (s i))
    (fun i => q (t i)) ha hb
  let f : ↥(A ⊓ B) →ₗ[K] ↥(A.map q ⊓ B.map q) :=
    (q.comp (A ⊓ B).subtype).codRestrict _ (fun x =>
      ⟨Submodule.mem_map.mpr ⟨x.val,x.property.1,rfl⟩,
        Submodule.mem_map.mpr ⟨x.val,x.property.2,rfl⟩⟩)
  let g : f.ker →ₗ[K] D :=
    (((A ⊓ B).subtype.comp f.ker.subtype).codRestrict (D.restrictScalars K)
      (fun x => by
        have h : q x.val.val = 0 := congrArg Subtype.val x.property
        exact (Submodule.Quotient.mk_eq_zero D).mp h))
  let : Module.Finite K f.ker := Module.Finite.of_injective g (by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : D => (z : M)) h)
  let : Module.Finite K (↥(A ⊓ B) ⧸ f.ker) :=
    Module.Finite.equiv f.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient f.ker
end

open LaurentPolynomial Polynomial Module
open scoped LaurentPolynomial
variable {K N Q : Type*} [Field K] [AddCommGroup N] [AddCommGroup Q]
  [Module K N] [Module K Q] [Module K[X] N] [IsScalarTower K K[X] N]
  [Module K[T;T⁻¹] Q] [IsScalarTower K K[T;T⁻¹] Q]

omit [IsScalarTower K K[T;T⁻¹] Q] in
lemma range_le_lattice {ι : Type*} [Fintype ι] (s : ι → N)
    (hs : Submodule.span K[X] (Set.range s) = ⊤) (g : N →ₗ[K] Q) (d : ℤ)
    (hpow : ∀ (n : ℕ) (x : N), g ((Polynomial.X : K[X])^n • x) =
      (T (d*n) : K[T;T⁻¹]) • g x) :
    g.range ≤ Submodule.span K (Set.range (fun j : ι × ℕ =>
      (T (d*j.2) : K[T;T⁻¹]) • g (s j.1))) := by
  classical
  rintro _ ⟨x,rfl⟩
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp
    (show x ∈ Submodule.span K[X] (Set.range s) from hs ▸ trivial)
  rw [← hf, map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [← Polynomial.sum_C_mul_X_pow_eq (f i), Polynomial.sum, Finset.sum_smul, map_sum]
  apply Submodule.sum_mem
  intro n hn
  rw [mul_smul, ← Polynomial.algebraMap_eq, algebraMap_smul, map_smul, hpow]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,n),rfl⟩)

theorem range_intersection_finite [Module.Finite K[X] N]
    {P : Type*} [AddCommGroup P] [Module K P] [Module K[X] P]
    [IsScalarTower K K[X] P] [Module.Finite K[X] P]
    [Module.Finite K[T;T⁻¹] Q]
    (f : N →ₗ[K] Q) (g : P →ₗ[K] Q)
    (hf : ∀ x, f ((Polynomial.X : K[X]) • x) = (T 1 : K[T;T⁻¹]) • f x)
    (hg : ∀ x, g ((Polynomial.X : K[X]) • x) = (T (-1) : K[T;T⁻¹]) • g x) :
    Module.Finite K ↥(f.range ⊓ g.range) := by
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := K[X]) (M := N)
  obtain ⟨m,t,ht⟩ := Module.Finite.exists_fin (R := K[X]) (M := P)
  have hp (j : ℕ) (x : N) : f ((Polynomial.X : K[X])^j • x) =
      (T (1*(j : ℤ)) : K[T;T⁻¹]) • f x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul, hf, ih, ← mul_smul, ← T_add]
      congr 2
      omega
  have hn (j : ℕ) (x : P) : g ((Polynomial.X : K[X])^j • x) =
      (T ((-1)*(j : ℤ)) : K[T;T⁻¹]) • g x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul, hg, ih, ← mul_smul, ← T_add]
      congr 2
      omega
  apply intersection_finite_general f.range g.range (fun i => f (s i)) (fun i => g (t i))
  · simpa only [one_mul] using range_le_lattice s hs f 1 hp
  · simpa only [neg_one_mul] using range_le_lattice t ht g (-1) hn
end PiExponentSeshadri.LaurentLattices

namespace PiExponentSeshadri.LaurentCech
open LaurentPolynomial
open scoped LaurentPolynomial Polynomial
variable {K N P Q : Type*} [Field K]
  [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module K N] [Module K P] [Module K Q]
  [Module K[X] N] [Module K[X] P] [Module K[X] Q]
  [IsScalarTower K K[X] N] [IsScalarTower K K[X] P] [IsScalarTower K K[X] Q]

theorem intersection_finite [Module.Finite K[X] N] [Module.Finite K[X] P]
    (f : N →ₗ[K[X]] Q) [IsLocalizedModule.Away (Polynomial.X : K[X]) f]
    (g : P →ₗ[K] Q)
    (inverse_coordinate : ∀ y : P,
      (Polynomial.X : K[X]) • g ((Polynomial.X : K[X]) • y) = g y) :
    Module.Finite K ↥((f.restrictScalars K).range ⊓ g.range) := by
  let : Module K[T;T⁻¹] Q := IsLocalizedModule.module
    (.powers (Polynomial.X : K[X])) f
  let : IsScalarTower K[X] K[T;T⁻¹] Q :=
    IsLocalizedModule.isScalarTower_module (.powers (Polynomial.X : K[X])) f
  let : IsScalarTower K K[T;T⁻¹] Q := .of_algebraMap_smul (fun c x => by
    rw [← C_eq_algebraMap, ← Polynomial.toLaurent_C,
      ← algebraMap_eq_toLaurent, algebraMap_smul]
    exact algebraMap_smul K[X] c x)
  let : Module.Finite K[T;T⁻¹] Q :=
    Module.Finite.of_isLocalizedModule (.powers (Polynomial.X : K[X])) f
  have pos (n : ℕ) (x : Q) : (T (n : ℤ) : K[T;T⁻¹]) • x =
      ((Polynomial.X : K[X])^n) • x := by
    rw [← Polynomial.toLaurent_X_pow, ← algebraMap_eq_toLaurent, algebraMap_smul]
  have pos1 (x : Q) : (T 1 : K[T;T⁻¹]) • x = (Polynomial.X : K[X]) • x := by
    simpa only [Nat.cast_one, pow_one] using pos 1 x
  have cancel (n : ℕ) (x : Q) : (T (-(n : ℤ)) : K[T;T⁻¹]) •
      ((T (n : ℤ) : K[T;T⁻¹]) • x) = x := by
    rw [← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  apply LaurentLattices.range_intersection_finite (f.restrictScalars K) g
  · intro x
    change f ((Polynomial.X : K[X]) • x) = (T 1 : K[T;T⁻¹]) • f x
    rw [map_smul, pos1]
  · intro y
    have h := congrArg (fun z : Q => (T (-1) : K[T;T⁻¹]) • z)
      (inverse_coordinate y)
    rw [← pos1] at h
    have hc (z : Q) : (T (-1) : K[T;T⁻¹]) • ((T 1 : K[T;T⁻¹]) • z) = z := by
      simpa only [Nat.cast_one] using cancel 1 z
    rw [hc] at h
    exact h
end PiExponentSeshadri.LaurentCech

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.PencilCohomologyCech ===
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.ExtCokernel
open CategoryTheory CategoryTheory.Abelian
universe w v u t
variable {K : Type t} [CommRing K] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear K C] [HasExt.{w} C] {S : ShortComplex C}

def quotientEquiv (hS : S.ShortExact) (M : C)
    (hvan : ∀ x : Ext S.X₂ M 1, x = 0) :
    ((S.X₁ ⟶ M) ⧸ (LinearMap.range
      (Linear.leftComp K M S.f))) ≃ₗ[K] Ext S.X₃ M 1 := by
  let d : (S.X₁ ⟶ M) →ₗ[K] Ext S.X₃ M 1 :=
    (hS.extClass.precompOfLinear K M (add_zero 1)).comp Ext.linearEquiv₀.symm.toLinearMap
  have hd : Function.Surjective d := by
    intro x
    obtain ⟨y,hy⟩ := Ext.contravariant_sequence_exact₃ hS M x (hvan _) (n₀ := 0) rfl
    refine ⟨Ext.linearEquiv₀ (R := K) y, ?_⟩
    change hS.extClass.comp (Ext.mk₀ (Ext.linearEquiv₀ (R := K) y)) (add_zero 1) = x
    rwa [Ext.mk₀_linearEquiv₀_apply]
  have hk : LinearMap.range (Linear.leftComp K M S.f) = d.ker := by
    ext f
    constructor
    · rintro ⟨g,rfl⟩
      change hS.extClass.comp (Ext.mk₀ (S.f ≫ g)) (add_zero 1) = 0
      rw [← Ext.mk₀_comp_mk₀]
      exact ShortComplex.ShortExact.extClass_comp_assoc hS _
    · intro hf
      change hS.extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 at hf
      obtain ⟨y,hy⟩ := Ext.contravariant_sequence_exact₁ hS M (Ext.mk₀ f) rfl hf
      refine ⟨Ext.linearEquiv₀ (R := K) y, ?_⟩
      apply (Ext.linearEquiv₀ (R := K)).symm.injective
      change Ext.mk₀ (S.f ≫ Ext.linearEquiv₀ (R := K) y) = Ext.mk₀ f
      simpa only [← Ext.mk₀_comp_mk₀,
        Ext.mk₀_linearEquiv₀_apply] using hy
  exact (Submodule.quotEquivOfEq _ _ hk).trans (d.quotKerEquivOfSurjective hd)

end PiExponentSeshadri.ExtCokernel

namespace PiExponentSeshadri.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Abelian
open ModuleFlasque
variable {X : Scheme.{0}}
local instance : Linear Γ(X,⊤) (SheafOfModules X.ringCatSheaf) := sheafLinear X
local instance : HasExt.{1} (SheafOfModules X.ringCatSheaf) := schemeHasExt

private abbrev schemeFreeOpen_Cohomology_PencilCohomologyCech (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U

private abbrev schemeShortComplex (U V : X.Opens) : ShortComplex X.Modules :=
  ModuleMayerVietoris.shortComplex X.ringCatSheaf U V

private abbrev schemeFreeOpenEquiv (M : X.Modules) (U : X.Opens) :
    (schemeFreeOpen_Cohomology_PencilCohomologyCech U ⟶ M) ≃ₗ[Γ(X,⊤)] OpenSections M U :=
  freeOpenLinearEquiv M U

def twoChartImage (M : X.Modules) (U V : X.Opens) :
    Submodule Γ(X,⊤) (OpenSections M (U ⊓ V)) :=
  (openRestriction M (show U ⊓ V ≤ U from inf_le_left)).range ⊔
  (openRestriction M (show U ⊓ V ≤ V from inf_le_right)).range

lemma twoChartImage_eq (M : X.Modules) (U V : X.Opens) :
    (LinearMap.range (Linear.leftComp (C := X.Modules) (X := schemeFreeOpen_Cohomology_PencilCohomologyCech (U ⊓ V))
      (Y := schemeFreeOpen_Cohomology_PencilCohomologyCech U ⊞ schemeFreeOpen_Cohomology_PencilCohomologyCech V) Γ(X,⊤) M
      (schemeShortComplex U V).f)).map
      (schemeFreeOpenEquiv M (U ⊓ V)).toLinearMap = twoChartImage M U V := by
  simp only [schemeShortComplex, ModuleMayerVietoris.shortComplex]
  let P := twoChartImage M U V
  let l : schemeFreeOpen_Cohomology_PencilCohomologyCech (U ⊓ V) ⟶ schemeFreeOpen_Cohomology_PencilCohomologyCech U :=
    freeOpenMap X.ringCatSheaf (homOfLE (show U ⊓ V ≤ U from inf_le_left))
  let r : schemeFreeOpen_Cohomology_PencilCohomologyCech (U ⊓ V) ⟶ schemeFreeOpen_Cohomology_PencilCohomologyCech V :=
    freeOpenMap X.ringCatSheaf (homOfLE (show U ⊓ V ≤ V from inf_le_right))
  have hl (f : schemeFreeOpen_Cohomology_PencilCohomologyCech U ⟶ M) :
      schemeFreeOpenEquiv M (U ⊓ V) (l ≫ f) =
        openRestriction M inf_le_left (schemeFreeOpenEquiv M U f) :=
    freeOpenLinearEquiv_naturality M inf_le_left f
  have hr (f : schemeFreeOpen_Cohomology_PencilCohomologyCech V ⟶ M) :
      schemeFreeOpenEquiv M (U ⊓ V) (r ≫ f) =
        openRestriction M inf_le_right (schemeFreeOpenEquiv M V f) :=
    freeOpenLinearEquiv_naturality M inf_le_right f
  apply le_antisymm
  · rintro x ⟨f,⟨g,rfl⟩,rfl⟩
    have he : biprod.lift l (-r) ≫ g =
        l ≫ (biprod.inl ≫ g) - r ≫ (biprod.inr ≫ g) := by
      rw [biprod.lift_eq]
      simp only [Preadditive.add_comp, Category.assoc, Preadditive.neg_comp,
        sub_eq_add_neg]
    change schemeFreeOpenEquiv M (U ⊓ V)
      (biprod.lift l (-r) ≫ g) ∈ P
    rw [he, map_sub, hl, hr]
    exact P.sub_mem
      ((show (openRestriction M inf_le_left).range ≤ P from le_sup_left)
        ((openRestriction M inf_le_left).mem_range_self _))
      ((show (openRestriction M inf_le_right).range ≤ P from le_sup_right)
        ((openRestriction M inf_le_right).mem_range_self _))
  · apply sup_le
    · rintro x ⟨a,rfl⟩
      refine ⟨_, ⟨biprod.desc ((schemeFreeOpenEquiv M U).symm a) 0,rfl⟩, ?_⟩
      change schemeFreeOpenEquiv M (U ⊓ V)
        (biprod.lift l (-r) ≫ biprod.desc ((schemeFreeOpenEquiv M U).symm a) 0) = _
      rw [biprod.lift_desc, comp_zero, add_zero, hl, LinearEquiv.apply_symm_apply]
    · rintro x ⟨b,rfl⟩
      refine ⟨_, ⟨biprod.desc 0 (-((schemeFreeOpenEquiv M V).symm b)),rfl⟩, ?_⟩
      change schemeFreeOpenEquiv M (U ⊓ V)
        (biprod.lift l (-r) ≫ biprod.desc 0 (-((schemeFreeOpenEquiv M V).symm b))) = _
      rw [biprod.lift_desc, comp_zero, zero_add, Preadditive.neg_comp,
        Preadditive.comp_neg, neg_neg, hr, LinearEquiv.apply_symm_apply]

def twoAffineUnionExtOne [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ((OpenSections M (U ⊓ V)) ⧸ twoChartImage M U V) ≃ₗ[Γ(X,⊤)]
      Ext.{1} (C := X.Modules) (schemeFreeOpen_Cohomology_PencilCohomologyCech (U ⊔ V)) M 1 := by
  have hmid (y : Ext.{1} (C := X.Modules) (schemeFreeOpen_Cohomology_PencilCohomologyCech U ⊞ schemeFreeOpen_Cohomology_PencilCohomologyCech V) M 1) :
      y = 0 := by
    apply Ext.biprodAddEquiv.injective
    apply Prod.ext
    · simpa only [map_zero, Ext.biprodAddEquiv_apply_fst, Prod.fst_zero] using
        FiniteCoverCohomology.affine_open_ext_zero U hU M 0
          ((Ext.mk₀ biprod.inl).comp y (zero_add _))
    · simpa only [map_zero, Ext.biprodAddEquiv_apply_snd, Prod.snd_zero] using
        FiniteCoverCohomology.affine_open_ext_zero V hV M 0
          ((Ext.mk₀ biprod.inr).comp y (zero_add _))
  let e := Submodule.Quotient.equiv _ _ (schemeFreeOpenEquiv M (U ⊓ V))
    (twoChartImage_eq M U V)
  exact e.symm.trans (ExtCokernel.quotientEquiv
    (ModuleMayerVietoris.shortComplex_shortExact X.ringCatSheaf U V) M hmid)

def extSourceIso {E F : X.Modules} (e : E ≅ F) (M : X.Modules) (n : ℕ) :
    Ext.{1} (C := X.Modules) E M n ≃ₗ[Γ(X,⊤)] Ext.{1} (C := X.Modules) F M n where
  toFun := (Ext.mk₀ e.inv).precompOfLinear Γ(X,⊤) M (zero_add n)
  invFun := (Ext.mk₀ e.hom).precompOfLinear Γ(X,⊤) M (zero_add n)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp x (zero_add n)) (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]
  right_inv x := by
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zero_add n)) (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]

def twoAffineCohomologyOne [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hcover : U ⊔ V = ⊤) :
    ((OpenSections M (U ⊓ V)) ⧸ twoChartImage M U V) ≃ₗ[Γ(X,⊤)] cohomology M 1 := by
  let e := twoAffineUnionExtOne M U V hU hV
  rw [hcover] at e
  exact e.trans (extSourceIso (FreeOpenUnit.freeTopIso X.ringCatSheaf) M 1)

end PiExponentSeshadri.Geometry

namespace PiExponentSeshadri.Geometry.BaseSections

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial
variable {K : Type} [Field K] {U V W : Scheme.{0}} [IsAffine U] [IsAffine V]

theorem two_chart_cokernel_finite
    (kU : K →+* Γ(U,⊤)) (kV : K →+* Γ(V,⊤)) (kW : K →+* Γ(W,⊤))
    (a : W ⟶ U) (b : W ⟶ V) [IsOpenImmersion a] [IsOpenImmersion b]
    (hka : a.appTop.hom.comp kU = kW) (hkb : b.appTop.hom.comp kV = kW)
    (u : Γ(U,⊤)) (v : Γ(V,⊤))
    (ha : a.opensRange = U.basicOpen u) (hb : b.opensRange = V.basicOpen v)
    (huv : a.appTop u * b.appTop v = 1)
    (hu : (Polynomial.eval₂RingHom kU u).Finite)
    (L : LineBundle U) (P : LineBundle V) (N : W.Modules)
    (e : L.sheaf.restrict a ≅ N) (d : P.sheaf.restrict b ≅ N) :
    Module.Finite K (Sections kW N ⊤ ⧸
      ((chartMap kU kW a hka L.sheaf e).range ⊔
        (chartMap kV kW b hkb P.sheaf d).range)) := by
  let := polynomialModule kU u L.sheaf ⊤
  let := polynomialModule kV v P.sheaf ⊤
  let := polynomialModule kW (a.appTop u) N ⊤
  let := polynomialTower kU u L.sheaf ⊤
  let := polynomialTower kV v P.sheaf ⊤
  let := polynomialTower kW (a.appTop u) N ⊤
  let : Module.Finite K[X] (Sections kU L.sheaf ⊤) := polynomial_finite kU u L hu
  let F := chartPolynomialMap kU kW a hka L.sheaf e u
  let G := chartMap kV kW b hkb P.sheaf d
  let : IsLocalizedModule.Away (Polynomial.X : K[X]) F :=
    chartPolynomialMap_localize kU kW a hka L.sheaf e u ha
  have hInv (y : Sections kV P.sheaf ⊤) :
      (Polynomial.X : K[X]) • G ((Polynomial.X : K[X]) • y) = G y := by
    change (Polynomial.eval₂RingHom kW (a.appTop u)) Polynomial.X •
      G ((Polynomial.eval₂RingHom kV v) Polynomial.X • y) = G y
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [chartMap_smul, ← mul_smul, huv, one_smul]
  have hDen (x : Sections kW N ⊤) : ∃ n : ℕ, ∃ y : Sections kV P.sheaf ⊤,
      (Polynomial.X : K[X])^n • G y = x := by
    let : Module Γ(V,⊤) (OpenSections N ⊤) :=
      Module.compHom (OpenSections N ⊤) b.appTop.hom
    let G' := chartModuleMap P.sheaf b d
    let : IsLocalizedModule.Away v G' := chartModuleMap_localize P.sheaf b d v hb
    obtain ⟨n,y,hy⟩ := (inferInstance : IsLocalizedModule.Away v G').surj _ _ x
    refine ⟨n,y,?_⟩
    change (Polynomial.eval₂RingHom kW (a.appTop u)) (Polynomial.X^n) • G y = x
    simp only [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    change b.appTop (v^n) • (x : OpenSections N ⊤) = G' y at hy
    change (a.appTop u)^n • (G' y : OpenSections N ⊤) = x
    erw [← hy, map_pow, ← mul_smul, ← mul_pow, huv, one_pow, one_smul]
  exact LaurentCech.cokernel_finite F G hInv hDen
end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {K : Type} [Field K] {X : Scheme.{0}}

def twoBaseImage (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V : X.Opens) :
    Submodule K (Sections k M (U ⊓ V)) :=
  (res k M (show U ⊓ V ≤ U from inf_le_left)).range ⊔
    (res k M (show U ⊓ V ≤ V from inf_le_right)).range

end

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {K : Type} [Field K] {X : Scheme.{0}}

def twoBaseCohomologyOne [IsNoetherian X] (k : K →+* Γ(X,⊤))
    (M : X.Modules) [M.IsQuasicoherent] (U V : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hc : U ⊔ V = ⊤) :
    letI := Module.compHom (cohomology M 1) k
    (Sections k M (U ⊓ V) ⧸ twoBaseImage k M U V) ≃ₗ[K] cohomology M 1 := by
  letI : Algebra K Γ(X,⊤) := k.toAlgebra
  letI := Module.compHom (cohomology M 1) k
  letI : IsScalarTower K Γ(X,⊤) (cohomology M 1) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  letI : Module K (OpenSections M (U ⊓ V)) := Module.compHom _ k
  letI : IsScalarTower K Γ(X,⊤) (OpenSections M (U ⊓ V)) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  have he : twoBaseImage k M U V = (twoChartImage M U V).restrictScalars K := by
    apply Submodule.ext
    intro x
    change x ∈ twoBaseImage k M U V ↔
      (x : OpenSections M (U ⊓ V)) ∈ twoChartImage M U V
    simp only [twoBaseImage, twoChartImage]
    constructor
    · intro hx
      obtain ⟨y, hy, z, hz, h⟩ :=
        (Submodule.mem_sup (R := K) (M := Sections k M (U ⊓ V))).mp hx
      exact (Submodule.mem_sup (R := Γ(X,⊤)) (M := OpenSections M (U ⊓ V))).mpr
        ⟨y, hy, z, hz, h⟩
    · intro hx
      obtain ⟨y, hy, z, hz, h⟩ :=
        (Submodule.mem_sup (R := Γ(X,⊤)) (M := OpenSections M (U ⊓ V))).mp hx
      exact (Submodule.mem_sup (R := K) (M := Sections k M (U ⊓ V))).mpr
        ⟨y, hy, z, hz, h⟩
  let E := Submodule.Quotient.restrictScalarsEquiv K (twoChartImage M U V)
  let F := (twoAffineCohomologyOne M U V hU hV hc).restrictScalars K
  rw [he]
  exact E.trans F
end PiExponentSeshadri.Geometry.BaseSections

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.CurveFinitePushforwardCohomology ===
section
namespace OAI

namespace PiExponent.CurveFinitePushforwardCohomology
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Geometry.BaseSections

variable {K : Type} [Field K] {X Y : Scheme.{0}}

def sectionsEquiv (f : Y ⟶ X) (k : K →+* Γ(X,⊤)) (M : Y.Modules) (U : X.Opens) :
    Sections k ((Scheme.Modules.pushforward f).obj M) U ≃ₗ[K]
      Sections (f.appTop.hom.comp k) M (f ⁻¹ᵁ U) where
  toFun := fun x => x
  invFun := fun x => x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r m := by
    change Γ(M,f ⁻¹ᵁ U) at m
    let : Module Γ(Y,f ⁻¹ᵁ U) Γ(M,f ⁻¹ᵁ U) := (M.val.obj (op (f ⁻¹ᵁ U))).isModule
    change f.app U (restrictScalar X U (k r)) • (m : Γ(M,f ⁻¹ᵁ U)) =
      restrictScalar Y (f ⁻¹ᵁ U) (f.appTop (k r)) • m
    congr 1
    exact CategoryTheory.congr_fun (f.naturality (homOfLE le_top).op) (k r)

lemma sectionsEquiv_image (f : Y ⟶ X) (k : K →+* Γ(X,⊤)) (M : Y.Modules)
    (U V : X.Opens) :
    (twoBaseImage k ((Scheme.Modules.pushforward f).obj M) U V).map
        (sectionsEquiv f k M (U ⊓ V)).toLinearMap =
      twoBaseImage (f.appTop.hom.comp k) M (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [SetLike.mem_coe, twoBaseImage] at hy ⊢
    obtain ⟨a, ha, b, hb, h⟩ :=
      (Submodule.mem_sup (R := K)
        (M := Sections k ((Scheme.Modules.pushforward f).obj M) (U ⊓ V))).mp hy
    exact (Submodule.mem_sup (R := K)
      (M := Sections (f.appTop.hom.comp k) M ((f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)))).mpr
      ⟨a, ha, b, hb, h⟩
  · intro hx
    refine ⟨x, ?_, rfl⟩
    simp only [twoBaseImage] at hx ⊢
    obtain ⟨a, ha, b, hb, h⟩ :=
      (Submodule.mem_sup (R := K)
        (M := Sections (f.appTop.hom.comp k) M ((f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)))).mp hx
    exact (Submodule.mem_sup (R := K)
      (M := Sections k ((Scheme.Modules.pushforward f).obj M) (U ⊓ V))).mpr
      ⟨a, ha, b, hb, h⟩

def cohomologyOneEquiv (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (k : K →+* Γ(X,⊤))
    (M : Y.Modules) [M.IsQuasicoherent]
    [((Scheme.Modules.pushforward f).obj M).IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) :
    letI := Module.compHom (cohomology M 1) (f.appTop.hom.comp k)
    letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) 1) k
    cohomology M 1 ≃ₗ[K] cohomology ((Scheme.Modules.pushforward f).obj M) 1 := by
  letI := Module.compHom (cohomology M 1) (f.appTop.hom.comp k)
  letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) 1) k
  have hpre : (f ⁻¹ᵁ U) ⊔ (f ⁻¹ᵁ V) = ⊤ := by
    change f ⁻¹ᵁ (U ⊔ V) = ⊤
    rw [hcover, Scheme.Hom.preimage_top]
  let eY := twoBaseCohomologyOne (f.appTop.hom.comp k) M (f ⁻¹ᵁ U) (f ⁻¹ᵁ V)
    (hU.preimage f) (hV.preimage f) hpre
  let eX := twoBaseCohomologyOne k ((Scheme.Modules.pushforward f).obj M) U V hU hV hcover
  let eSections : Sections k ((Scheme.Modules.pushforward f).obj M) (U ⊓ V) ≃ₗ[K]
      Sections (f.appTop.hom.comp k) M ((f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)) :=
    sectionsEquiv f k M (U ⊓ V)
  let e := Submodule.Quotient.equiv _ _ eSections (sectionsEquiv_image f k M U V)
  exact eY.symm.trans (e.symm.trans eX)

def zeroSections (k : K →+* Γ(X,⊤)) (M : X.Modules) :
    letI := Module.compHom (cohomology M 0) k
    cohomology M 0 ≃ₗ[K] Sections k M ⊤ := by
  letI := Module.compHom (cohomology M 0) k
  let e := (Ext.linearEquiv₀ (R := Γ(X,⊤)) (X := structureSheaf X) (Y := M)).trans
    (globalHomLinearEquiv M)
  refine { toFun := e
           invFun := e.symm
           left_inv := e.left_inv
           right_inv := e.right_inv
           map_add' := e.map_add
           map_smul' := ?_ }
  intro r m
  change e (k r • m) = restrictScalar X ⊤ (k r) • e m
  rw [e.map_smul]
  congr 1
  change k r = X.presheaf.map (𝟙 (op ⊤)) (k r)
  rw [X.presheaf.map_id]
  rfl

def cohomologyZeroEquiv (f : Y ⟶ X) (k : K →+* Γ(X,⊤)) (M : Y.Modules) :
    letI := Module.compHom (cohomology M 0) (f.appTop.hom.comp k)
    letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) 0) k
    cohomology M 0 ≃ₗ[K] cohomology ((Scheme.Modules.pushforward f).obj M) 0 := by
  letI := Module.compHom (cohomology M 0) (f.appTop.hom.comp k)
  letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) 0) k
  let e := (sectionsEquiv f k M ⊤).trans
    (BaseSections.congr (f.appTop.hom.comp k) M (Scheme.Hom.preimage_top f))
  exact (zeroSections (f.appTop.hom.comp k) M).trans
    (e.symm.trans (zeroSections k ((Scheme.Modules.pushforward f).obj M)).symm)

def cohomologyLowEquiv (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (k : K →+* Γ(X,⊤))
    (M : Y.Modules) [M.IsQuasicoherent]
    [((Scheme.Modules.pushforward f).obj M).IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (n : ℕ) (hn : n ≤ 1) :
    letI := Module.compHom (cohomology M n) (f.appTop.hom.comp k)
    letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) k
    cohomology M n ≃ₗ[K] cohomology ((Scheme.Modules.pushforward f).obj M) n := by
  by_cases hn0 : n = 0
  · subst n
    exact cohomologyZeroEquiv f k M
  · have hn1 : n = 1 := by omega
    subst n
    exact cohomologyOneEquiv f k M U V hU hV hcover

theorem finiteDimensional_of_pushforward (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (k : K →+* Γ(X,⊤))
    (M : Y.Modules) [M.IsQuasicoherent]
    [((Scheme.Modules.pushforward f).obj M).IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (n : ℕ) (hn : n ≤ 1)
    (hfinite : letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) k
      FiniteDimensional K (cohomology ((Scheme.Modules.pushforward f).obj M) n)) :
    let := Module.compHom (cohomology M n) (f.appTop.hom.comp k)
    FiniteDimensional K (cohomology M n) := by
  let := Module.compHom (cohomology M n) (f.appTop.hom.comp k)
  let := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) k
  have := hfinite
  let e := cohomologyLowEquiv f k M U V hU hV hcover n hn
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

theorem finiteDimensional_pushforward (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (k : K →+* Γ(X,⊤))
    (M : Y.Modules) [M.IsQuasicoherent]
    [((Scheme.Modules.pushforward f).obj M).IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (n : ℕ) (hn : n ≤ 1)
    (hfinite : letI := Module.compHom (cohomology M n) (f.appTop.hom.comp k)
      FiniteDimensional K (cohomology M n)) :
    let := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) k
    FiniteDimensional K (cohomology ((Scheme.Modules.pushforward f).obj M) n) := by
  let := Module.compHom (cohomology M n) (f.appTop.hom.comp k)
  let := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) k
  have := hfinite
  let e := cohomologyLowEquiv f k M U V hU hV hcover n hn
  exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective

lemma baseScalars_comp (f : Y ⟶ X) (p : X ⟶ Spec (CommRingCat.of ℂ)) :
    baseScalars (f ≫ p) = f.appTop.hom.comp (baseScalars p) := by
  ext c
  simp only [baseScalars, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
    RingHom.comp_apply]

theorem cohomologyDimension_pushforward (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (p : X ⟶ Spec (CommRingCat.of ℂ))
    (M : Y.Modules) [M.IsQuasicoherent]
    [((Scheme.Modules.pushforward f).obj M).IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (n : ℕ) (hn : n ≤ 1) :
    cohomologyDimension p ((Scheme.Modules.pushforward f).obj M) n =
      cohomologyDimension (f ≫ p) M n := by
  unfold cohomologyDimension
  rw [baseScalars_comp]
  let := Module.compHom (cohomology M n) (f.appTop.hom.comp (baseScalars p))
  let := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) (baseScalars p)
  exact (cohomologyLowEquiv f (baseScalars p) M U V hU hV hcover n hn).finrank_eq.symm

theorem euler_one_pushforward (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (p : X ⟶ Spec (CommRingCat.of ℂ))
    (M : Y.Modules) [M.IsQuasicoherent]
    [((Scheme.Modules.pushforward f).obj M).IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) :
    eulerCharacteristic p 1 ((Scheme.Modules.pushforward f).obj M) =
      eulerCharacteristic (f ≫ p) 1 M := by
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n ≤ 1 := by
    have h := Finset.mem_range.mp hn
    omega
  rw [cohomologyDimension_pushforward f p M U V hU hV hcover n hn']

end
end PiExponent.CurveFinitePushforwardCohomology

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.PencilCohomologyPencil ===
section
namespace OAI

namespace PiExponentSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {K : Type} [CommRing K] {X : Scheme.{0}}

lemma congr_apply (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens}
    (h : U = V) (m : Sections k M U) :
    congr k M h m = M.presheaf.map (eqToHom h.symm).op m := by
  subst V
  change m = M.presheaf.map (𝟙 (op U)) m
  exact congrArg (fun f : M.presheaf.obj (op U) ⟶ M.presheaf.obj (op U) => f m)
    (M.presheaf.map_id (op U)).symm

def nestedRestriction (M : X.Modules) {U W : X.Opens} (h : W ≤ U) :
    (M.restrict U.ι).restrict (X.homOfLE h) ≅ M.restrict W.ι :=
  ((Scheme.Modules.restrictFunctorComp (X.homOfLE h) U.ι).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h)).app M

lemma nestedBase (k : K →+* Γ(X,⊤)) {U W : X.Opens} (h : W ≤ U) :
    (X.homOfLE h).appTop.hom.comp (U.ι.appTop.hom.comp k) = W.ι.appTop.hom.comp k := by
  rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
    Scheme.homOfLE_ι]

lemma chartTop_nested (k : K →+* Γ(X,⊤)) (M : X.Modules)
    {U W : X.Opens} (h : W ≤ U)
    (m : Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) ⊤) :
    chartTop k M W (chartMap (U.ι.appTop.hom.comp k) (W.ι.appTop.hom.comp k)
      (X.homOfLE h) (nestedBase k h) (M.restrict U.ι) (nestedRestriction M h) m) =
        res k M h (chartTop k M U m) := by
  simp only [chartTop, LinearEquiv.trans_apply, restrictEquiv, congr_apply,
    chartMap, chartModuleMap, LinearMap.coe_comp,
    chartModuleEquiv, moduleIsoSections, openImmersionTop, restrictedOpenSections,
    nestedRestriction, Iso.trans_hom, Iso.symm_hom, Iso.app_hom]
  change M.presheaf.map _ (M.presheaf.map _ (M.presheaf.map _ (M.presheaf.map _ m))) =
    M.presheaf.map _ (M.presheaf.map _ m)
  have map_comp_apply {A B C : X.Opensᵒᵖ} (f : A ⟶ B) (g : B ⟶ C)
      (x : M.presheaf.obj A) :
      M.presheaf.map g (M.presheaf.map f x) = M.presheaf.map (f ≫ g) x := by
    exact (congrArg (fun h : M.presheaf.obj A ⟶ M.presheaf.obj C => h x)
      (M.presheaf.map_comp f g)).symm
  simp only [map_comp_apply]
  refine (map_comp_apply _ _ _).trans ?_
  symm
  exact map_comp_apply _ _ _

lemma chartMap_range_coherent (k : K →+* Γ(X,⊤)) (M : X.Modules)
    {U W : X.Opens} (h : W ≤ U) :
    (chartMap (U.ι.appTop.hom.comp k) (W.ι.appTop.hom.comp k) (X.homOfLE h)
      (nestedBase k h) (M.restrict U.ι) (nestedRestriction M h)).range.map
        (chartTop k M W).toLinearMap = (res k M h).range := by
  ext x
  constructor
  · rintro ⟨y,⟨z,rfl⟩,rfl⟩
    exact ⟨chartTop k M U z, (chartTop_nested k M h z).symm⟩
  · rintro ⟨z,rfl⟩
    refine ⟨_, ⟨(chartTop k M U).symm z,rfl⟩, ?_⟩
    exact (chartTop_nested k M h _).trans
      (congrArg (res k M h) ((chartTop k M U).apply_symm_apply z))

end
end PiExponentSeshadri.Geometry.BaseSections

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.PencilCohomology ===
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.Geometry.BaseSections

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial
variable {K : Type} [Field K] {U V W : Scheme.{0}} [IsAffine U] [IsAffine V]

theorem two_chart_intersection_finite
    (kU : K →+* Γ(U,⊤)) (kV : K →+* Γ(V,⊤)) (kW : K →+* Γ(W,⊤))
    (a : W ⟶ U) (b : W ⟶ V) [IsOpenImmersion a] [IsOpenImmersion b]
    (hka : a.appTop.hom.comp kU = kW) (hkb : b.appTop.hom.comp kV = kW)
    (u : Γ(U,⊤)) (v : Γ(V,⊤))
    (ha : a.opensRange = U.basicOpen u) (_hb : b.opensRange = V.basicOpen v)
    (huv : a.appTop u * b.appTop v = 1)
    (hu : (Polynomial.eval₂RingHom kU u).Finite)
    (hv : (Polynomial.eval₂RingHom kV v).Finite)
    (L : LineBundle U) (P : LineBundle V) (N : W.Modules)
    (e : L.sheaf.restrict a ≅ N) (d : P.sheaf.restrict b ≅ N) :
    Module.Finite K ↥((chartMap kU kW a hka L.sheaf e).range ⊓
        (chartMap kV kW b hkb P.sheaf d).range) := by
  let := polynomialModule kU u L.sheaf ⊤
  let := polynomialModule kV v P.sheaf ⊤
  let := polynomialModule kW (a.appTop u) N ⊤
  let := polynomialTower kU u L.sheaf ⊤
  let := polynomialTower kV v P.sheaf ⊤
  let := polynomialTower kW (a.appTop u) N ⊤
  let : Module.Finite K[X] (Sections kU L.sheaf ⊤) := polynomial_finite kU u L hu
  let : Module.Finite K[X] (Sections kV P.sheaf ⊤) := polynomial_finite kV v P hv
  let F := chartPolynomialMap kU kW a hka L.sheaf e u
  let G := chartMap kV kW b hkb P.sheaf d
  let : IsLocalizedModule.Away (Polynomial.X : K[X]) F :=
    chartPolynomialMap_localize kU kW a hka L.sheaf e u ha
  have hInv (y : Sections kV P.sheaf ⊤) :
      (Polynomial.X : K[X]) • G ((Polynomial.X : K[X]) • y) = G y := by
    change (Polynomial.eval₂RingHom kW (a.appTop u)) Polynomial.X •
      G ((Polynomial.eval₂RingHom kV v) Polynomial.X • y) = G y
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [chartMap_smul, ← mul_smul, huv, one_smul]
  exact LaurentCech.intersection_finite F G hInv
end

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Projective PiExponentSeshadri.Frames
variable {K : Type} [Field K] {X : Scheme.{0}}

def twoBaseIntersection (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V : X.Opens) :
    Submodule K (Sections k M (U ⊓ V)) :=
  (res k M (show U ⊓ V ≤ U from inf_le_left)).range ⊓
    (res k M (show U ⊓ V ≤ V from inf_le_right)).range

theorem finite_pencil_intersection (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Bool → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (L : LineBundle X) :
    let U := SectionOpens.isoOpen (s false)
    let V := SectionOpens.isoOpen (s true)
    Module.Finite K ↥(twoBaseIntersection k L.sheaf U V) := by
  intro U V
  let W := U ⊓ V
  let a := X.homOfLE (show W ≤ U from inf_le_left)
  let b := X.homOfLE (show W ≤ V from inf_le_right)
  let kU := U.ι.appTop.hom.comp k
  let kV := V.ι.appTop.hom.comp k
  let kW := W.ι.appTop.hom.comp k
  let u := coefficient (sectionFrame (s false)) (restrictSection U.ι (s true))
  let v := coefficient (sectionFrame (s true)) (restrictSection V.ι (s false))
  obtain ⟨hU,hu⟩ := finite_pencil_chart k s hs false
  obtain ⟨hV,hv⟩ := finite_pencil_chart k s hs true
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  have ha : a.opensRange = U.toScheme.basicOpen u := by
    rw [Scheme.opensRange_homOfLE, Scheme.Hom.preimage_inf]
    simp only [Scheme.Opens.ι_preimage_self, top_inf_eq]
    exact pencil_overlap_basic s false
  have hb : b.opensRange = V.toScheme.basicOpen v := by
    rw [Scheme.opensRange_homOfLE, Scheme.Hom.preimage_inf]
    simp only [Scheme.Opens.ι_preimage_self, inf_top_eq]
    exact pencil_overlap_basic s true
  let e := nestedRestriction L.sheaf (show W ≤ U from inf_le_left)
  let d := nestedRestriction L.sheaf (show W ≤ V from inf_le_right)
  let F := chartMap kU kW a (nestedBase k inf_le_left) (L.restrict U.ι).sheaf e
  let G := chartMap kV kW b (nestedBase k inf_le_right) (L.restrict V.ι).sheaf d
  let : Module.Finite K ↥(F.range ⊓ G.range) :=
    two_chart_intersection_finite kU kV kW a b (nestedBase k inf_le_left)
      (nestedBase k inf_le_right) u v ha hb (pencil_overlap_reciprocal s) hu hv
      (L.restrict U.ι) (L.restrict V.ι) (L.sheaf.restrict W.ι) e d
  let E := chartTop k L.sheaf W
  have he : (F.range ⊓ G.range).map E.toLinearMap = twoBaseIntersection k L.sheaf U V := by
    rw [Submodule.map_inf E.toLinearMap E.injective]
    exact congrArg₂ (· ⊓ ·) (chartMap_range_coherent k L.sheaf inf_le_left)
      (chartMap_range_coherent k L.sheaf inf_le_right)
  let : Module.Finite K ↥((F.range ⊓ G.range).map E.toLinearMap) :=
    Module.Finite.equiv (E.submoduleMap (F.range ⊓ G.range))
  rw [← he]
  infer_instance
end PiExponentSeshadri.Geometry.BaseSections

namespace PiExponentSeshadri.Geometry
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Abelian
open PiExponentSeshadri.Projective PiExponentSeshadri.Frames BaseSections
variable {K : Type} [Field K] {X : Scheme.{0}}

lemma BaseSections.res_comp (k : K →+* Γ(X,⊤)) (M : X.Modules)
    {U V W : X.Opens} (h : U ≤ V) (g : V ≤ W) (m : Sections k M W) :
    res k M h (res k M g m) = res k M (h.trans g) m := by
  change M.presheaf.map (homOfLE h).op (M.presheaf.map (homOfLE g).op m) = _
  exact (congrArg (fun f : M.presheaf.obj (op W) ⟶ M.presheaf.obj (op U) => f m)
    (M.presheaf.map_comp (homOfLE g).op (homOfLE h).op)).symm

def BaseSections.globalIntersection [IsIntegral X] (k : K →+* Γ(X,⊤))
    (L : LineBundle X) (U V : X.Opens) :
    Sections k L.sheaf ⊤ →ₗ[K] ↥(twoBaseIntersection k L.sheaf U V) :=
  (res k L.sheaf (show U ⊓ V ≤ ⊤ from le_top)).codRestrict _ (by
    intro m
    exact ⟨⟨res k L.sheaf (show U ≤ ⊤ from le_top) m,
      res_comp k L.sheaf inf_le_left le_top m⟩,
      ⟨res k L.sheaf (show V ≤ ⊤ from le_top) m,
      res_comp k L.sheaf inf_le_right le_top m⟩⟩)

lemma BaseSections.globalIntersection_injective [IsIntegral X] (k : K →+* Γ(X,⊤))
    (L : LineBundle X) (U V : X.Opens) [Nonempty (U ⊓ V : X.Opens)] :
    Function.Injective (globalIntersection k L U V) := by
  intro a b h
  exact L.restriction_injective (homOfLE (show U ⊓ V ≤ ⊤ from le_top))
    (congrArg Subtype.val h)

def BaseSections.globalSectionsLinear (M : X.Modules) :
    GlobalSections X M ≃ₗ[Γ(X,⊤)] Γ(M,⊤) where
  toEquiv := FlasqueCohomology.globalHomEquiv X.ringCatSheaf M
  map_add' := by intro f g; rfl
  map_smul' := by
    intro r f
    change restrictScalar X ⊤ r • f.app ⊤ (1 : Γ(X,⊤)) = r • f.app ⊤ (1 : Γ(X,⊤))
    congr 1
    change (X.presheaf.map (𝟙 (op ⊤))) r = r
    rw [X.presheaf.map_id]
    rfl

def BaseSections.cohomologyZero (k : K →+* Γ(X,⊤)) (M : X.Modules) :
    letI := Module.compHom (cohomology M 0) k
    cohomology M 0 ≃ₗ[K] Sections k M ⊤ := by
  letI := Module.compHom (cohomology M 0) k
  let e := (Ext.linearEquiv₀ (R := Γ(X,⊤)) (X := structureSheaf X) (Y := M)).trans
    (globalSectionsLinear M)
  refine { toFun := e
           invFun := e.symm
           left_inv := e.left_inv
           right_inv := e.right_inv
           map_add' := e.map_add
           map_smul' := ?_ }
  intro r m
  change e (k r • m) = restrictScalar X ⊤ (k r) • e m
  rw [e.map_smul]
  congr 1
  change k r = X.presheaf.map (𝟙 (op ⊤)) (k r)
  rw [X.presheaf.map_id]
  rfl

theorem finite_pencil_H0_finite [IsIntegral X]
    (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Bool → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (hn : ¬ IsAffine X) (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 0) k
    Module.Finite K (cohomology L.sheaf 0) := by
  let U := SectionOpens.isoOpen (s false)
  let V := SectionOpens.isoOpen (s true)
  obtain ⟨hU,_⟩ := finite_pencil_chart k s hs false
  obtain ⟨hV,_⟩ := finite_pencil_chart k s hs true
  have hc : U ⊔ V = ⊤ := by
    apply top_unique
    intro x hx
    have : x ∈ ⨆ i, SectionOpens.isoOpen (s i) := hs ▸ hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp this
    cases i with
    | false => exact Or.inl hi
    | true => exact Or.inr hi
  have hneU : (U : Set X).Nonempty := by
    by_contra h
    have he : U = ⊥ := by ext x; simp [Set.not_nonempty_iff_eq_empty.mp h]
    rw [he, bot_sup_eq] at hc
    have : IsAffine (⊤ : X.Opens).toScheme := hc ▸ hV
    exact hn (.of_isIso X.topIso.inv)
  have hneV : (V : Set X).Nonempty := by
    by_contra h
    have he : V = ⊥ := by ext x; simp [Set.not_nonempty_iff_eq_empty.mp h]
    rw [he, sup_bot_eq] at hc
    have : IsAffine (⊤ : X.Opens).toScheme := hc ▸ hU
    exact hn (.of_isIso X.topIso.inv)
  obtain ⟨x,hxU,hxV⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen hneU hneV
  let : Nonempty (U ⊓ V : X.Opens) := ⟨⟨x,hxU,hxV⟩⟩
  let := finite_pencil_intersection k s hs L
  let : Module.Finite K (Sections k L.sheaf ⊤) := Module.Finite.of_injective
    (globalIntersection k L U V) (globalIntersection_injective k L U V)
  let := Module.compHom (cohomology L.sheaf 0) k
  exact Module.Finite.equiv (cohomologyZero k L.sheaf).symm

end PiExponentSeshadri.Geometry

namespace PiExponentSeshadri.Geometry.BaseSections
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Projective PiExponentSeshadri.Frames
variable {K : Type} [Field K] {X : Scheme.{0}}

theorem finite_pencil_cokernel (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Bool → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (L : LineBundle X) :
    let U := SectionOpens.isoOpen (s false)
    let V := SectionOpens.isoOpen (s true)
    Module.Finite K (Sections k L.sheaf (U ⊓ V) ⧸ twoBaseImage k L.sheaf U V) := by
  intro U V
  let W := U ⊓ V
  let a := X.homOfLE (show W ≤ U from inf_le_left)
  let b := X.homOfLE (show W ≤ V from inf_le_right)
  let kU := U.ι.appTop.hom.comp k
  let kV := V.ι.appTop.hom.comp k
  let kW := W.ι.appTop.hom.comp k
  let u := coefficient (sectionFrame (s false)) (restrictSection U.ι (s true))
  let v := coefficient (sectionFrame (s true)) (restrictSection V.ι (s false))
  obtain ⟨hU,hu⟩ := finite_pencil_chart k s hs false
  obtain ⟨hV,hv⟩ := finite_pencil_chart k s hs true
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  have ha : a.opensRange = U.toScheme.basicOpen u := by
    rw [Scheme.opensRange_homOfLE, Scheme.Hom.preimage_inf]
    simp only [Scheme.Opens.ι_preimage_self, top_inf_eq]
    exact pencil_overlap_basic s false
  have hb : b.opensRange = V.toScheme.basicOpen v := by
    rw [Scheme.opensRange_homOfLE, Scheme.Hom.preimage_inf]
    simp only [Scheme.Opens.ι_preimage_self, inf_top_eq]
    exact pencil_overlap_basic s true
  let e := nestedRestriction L.sheaf (show W ≤ U from inf_le_left)
  let d := nestedRestriction L.sheaf (show W ≤ V from inf_le_right)
  let F := chartMap kU kW a (nestedBase k inf_le_left) (L.restrict U.ι).sheaf e
  let G := chartMap kV kW b (nestedBase k inf_le_right) (L.restrict V.ι).sheaf d
  let : Module.Finite K (Sections kW (L.sheaf.restrict W.ι) ⊤ ⧸ (F.range ⊔ G.range)) :=
    two_chart_cokernel_finite kU kV kW a b (nestedBase k inf_le_left)
      (nestedBase k inf_le_right) u v ha hb (pencil_overlap_reciprocal s) hu
      (L.restrict U.ι) (L.restrict V.ι) (L.sheaf.restrict W.ι) e d
  let E := chartTop k L.sheaf W
  have he : (F.range ⊔ G.range).map E.toLinearMap = twoBaseImage k L.sheaf U V := by
    rw [Submodule.map_sup]
    exact congrArg₂ (· ⊔ ·) (chartMap_range_coherent k L.sheaf inf_le_left)
      (chartMap_range_coherent k L.sheaf inf_le_right)
  let q := Submodule.Quotient.equiv (F.range ⊔ G.range)
    (twoBaseImage k L.sheaf U V) E he
  exact Module.Finite.of_surjective q.toLinearMap q.surjective
end PiExponentSeshadri.Geometry.BaseSections

namespace PiExponentSeshadri.Geometry
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Projective PiExponentSeshadri.Frames BaseSections
variable {K : Type} [Field K] {X : Scheme.{0}} [IsNoetherian X]

theorem finite_pencil_H1_finite (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Bool → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 1) k
    Module.Finite K (cohomology L.sheaf 1) := by
  let U := SectionOpens.isoOpen (s false)
  let V := SectionOpens.isoOpen (s true)
  obtain ⟨hU,_⟩ := finite_pencil_chart k s hs false
  obtain ⟨hV,_⟩ := finite_pencil_chart k s hs true
  have hc : U ⊔ V = ⊤ := by
    apply top_unique
    intro x hx
    have : x ∈ ⨆ i, SectionOpens.isoOpen (s i) := hs ▸ hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp this
    cases i with
    | false => exact Or.inl hi
    | true => exact Or.inr hi
  let := Module.compHom (cohomology L.sheaf 1) k
  let := finite_pencil_cokernel k s hs L
  let e := twoBaseCohomologyOne k L.sheaf U V hU hV hc
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

end PiExponentSeshadri.Geometry

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.ProjectiveLineLaurent ===
section
namespace OAI

noncomputable section
namespace PiExponent.ProjectiveLine

open CategoryTheory AlgebraicGeometry
universe u
variable (F : Type u) [CommRing F]

def zeroPolynomialMap : Polynomial F →+* LaurentPolynomial F :=
  Polynomial.toLaurent

def infinityPolynomialMap : Polynomial F →+* LaurentPolynomial F :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

@[simp] theorem zeroPolynomialMap_C (r : F) :
    zeroPolynomialMap F (Polynomial.C r) = LaurentPolynomial.C r := by
  simp [zeroPolynomialMap]

@[simp] theorem zeroPolynomialMap_X :
    zeroPolynomialMap F Polynomial.X = LaurentPolynomial.T 1 := by
  simp [zeroPolynomialMap]

@[simp] theorem infinityPolynomialMap_C (r : F) :
    infinityPolynomialMap F (Polynomial.C r) = LaurentPolynomial.C r := by
  simp [infinityPolynomialMap]

@[simp] theorem infinityPolynomialMap_X :
    infinityPolynomialMap F Polynomial.X = LaurentPolynomial.T (-1) := by
  simp [infinityPolynomialMap]

theorem infinityPolynomialMap_eq_invert_comp :
    infinityPolynomialMap F =
      (LaurentPolynomial.invert (R := F)).toRingHom.comp (zeroPolynomialMap F) := by
  apply Polynomial.ringHom_ext
  · intro r
    simp
  · simp

def laurentInversion :
    Spec (CommRingCat.of (LaurentPolynomial F)) ⟶
      Spec (CommRingCat.of (LaurentPolynomial F)) :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := F)).toRingHom)

instance laurentInversion_isIso : IsIso (laurentInversion F) := by
  have : IsIso (CommRingCat.ofHom (LaurentPolynomial.invert (R := F)).toRingHom) :=
    (LaurentPolynomial.invert (R := F)).toRingEquiv.toCommRingCatIso.isIso_hom
  unfold laurentInversion
  infer_instance

def zeroChartOverlap :
    Spec (CommRingCat.of (LaurentPolynomial F)) ⟶ Spec (CommRingCat.of (Polynomial F)) :=
  Spec.map (CommRingCat.ofHom (zeroPolynomialMap F))

def infinityChartOverlap :
    Spec (CommRingCat.of (LaurentPolynomial F)) ⟶ Spec (CommRingCat.of (Polynomial F)) :=
  Spec.map (CommRingCat.ofHom (infinityPolynomialMap F))

theorem infinityChartOverlap_eq :
    infinityChartOverlap F = laurentInversion F ≫ zeroChartOverlap F := by
  unfold infinityChartOverlap laurentInversion zeroChartOverlap
  rw [infinityPolynomialMap_eq_invert_comp, CommRingCat.ofHom_comp, Spec.map_comp]

instance zeroChartOverlap_isOpenImmersion : IsOpenImmersion (zeroChartOverlap F) :=
  IsOpenImmersion.of_isLocalization (S := LaurentPolynomial F) (Polynomial.X : Polynomial F)

instance infinityChartOverlap_isOpenImmersion : IsOpenImmersion (infinityChartOverlap F) := by
  rw [infinityChartOverlap_eq]
  infer_instance

theorem zeroChartOverlap_opensRange :
    (zeroChartOverlap F).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial F) := by
  exact TopologicalSpace.Opens.ext
    (PrimeSpectrum.localization_away_comap_range (LaurentPolynomial F) Polynomial.X)

theorem infinityChartOverlap_opensRange :
    (infinityChartOverlap F).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial F) := by
  simpa only [infinityChartOverlap_eq] using
    (Scheme.Hom.opensRange_comp_of_isIso (laurentInversion F) (zeroChartOverlap F)).trans
      (zeroChartOverlap_opensRange F)

end PiExponent.ProjectiveLine

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.BirationalValuationStalk ===
section
namespace OAI

noncomputable section
namespace PiExponent.BirationalValuationStalk
open CategoryTheory AlgebraicGeometry

private theorem comp_eq_of_comp_eq {C : Type*} [Category C] {W X Y Z : C}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hcomp : g ≫ h = k) :
    (f ≫ g) ≫ h = f ≫ k :=
  (Category.assoc f g h).trans (congrArg (fun t => f ≫ t) hcomp)

universe u
variable {X : Scheme.{u}} [IsIntegral X]
variable {A E : Type u} [CommRing A] [IsLocalRing A]
  [Field E] [Algebra A E] [IsFractionRing A E]
variable (g : Spec (.of A) ⟶ X) (e : X.functionField ≃+* E)
variable (hgeneric : Spec.map (CommRingCat.ofHom (algebraMap A E)) ≫ g =
  Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecStalk (genericPoint X))

include hgeneric

omit [IsFractionRing A E] in
theorem stalkClosedPointTo_field_compatibility :
    (algebraMap A E).comp (Scheme.stalkClosedPointTo g).hom =
      e.toRingHom.comp
        (algebraMap (X.presheaf.stalk (g (IsLocalRing.closedPoint A))) X.functionField) := by
  have h : Scheme.stalkClosedPointTo g ≫ CommRingCat.ofHom (algebraMap A E) =
      X.presheaf.stalkSpecializes (genericPoint_specializes (g (IsLocalRing.closedPoint A))) ≫
        CommRingCat.ofHom e.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (g (IsLocalRing.closedPoint A)))).mp
    let q := X.fromSpecStalk (g (IsLocalRing.closedPoint A))
    have hleft := comp_eq_of_comp_eq
      (Spec.map (CommRingCat.ofHom (algebraMap A E)))
      (Spec.map (Scheme.stalkClosedPointTo g)) q g
      (Scheme.Spec_stalkClosedPointTo_fromSpecStalk g)
    have hright := comp_eq_of_comp_eq
      (Spec.map (CommRingCat.ofHom e.toRingHom))
      (Spec.map (X.presheaf.stalkSpecializes
        (genericPoint_specializes (g (IsLocalRing.closedPoint A))))) q
      (X.fromSpecStalk (genericPoint X))
      (X.SpecMap_stalkSpecializes_fromSpecStalk
        (genericPoint_specializes (g (IsLocalRing.closedPoint A))))
    have hmapLeft := congrArg (fun k => k ≫ q)
      (Spec.map_comp (Scheme.stalkClosedPointTo g) (CommRingCat.ofHom (algebraMap A E)))
    have hmapRight := congrArg (fun k => k ≫ q)
      (Spec.map_comp (X.presheaf.stalkSpecializes
        (genericPoint_specializes (g (IsLocalRing.closedPoint A))))
        (CommRingCat.ofHom e.toRingHom))
    exact hmapLeft.trans (hleft.trans (hgeneric.trans (hright.symm.trans hmapRight.symm)))
  exact CommRingCat.hom_ext_iff.mp h

theorem stalkClosedPointTo_bijective
    [ValuationRing (X.presheaf.stalk (g (IsLocalRing.closedPoint A)))] :
    Function.Bijective (Scheme.stalkClosedPointTo g).hom := by
  let α := (Scheme.stalkClosedPointTo g).hom
  let β := e.symm.toRingHom.comp (algebraMap A E)
  have hcomp : β.comp α =
      algebraMap (X.presheaf.stalk (g (IsLocalRing.closedPoint A))) X.functionField := by
    apply RingHom.ext
    intro a
    apply e.injective
    have h := RingHom.congr_fun (stalkClosedPointTo_field_compatibility g e hgeneric) a
    change e (e.symm ((algebraMap A E) (α a))) =
      e ((algebraMap (X.presheaf.stalk (g (IsLocalRing.closedPoint A))) X.functionField) a)
    rw [e.apply_symm_apply]
    exact h
  have hβ : Function.Injective β := e.symm.injective.comp (IsFractionRing.injective A E)
  have hbij := bijective_rangeRestrict_comp_of_valuationRing α β hcomp
  refine ⟨fun a b hab => hbij.1 (congrArg β.rangeRestrict hab), ?_⟩
  intro a
  obtain ⟨b, hb⟩ := hbij.2 (β.rangeRestrict a)
  refine ⟨b, hβ ?_⟩
  exact congrArg Subtype.val hb

theorem stalkMap_isIso
    [ValuationRing (X.presheaf.stalk (g (IsLocalRing.closedPoint A)))] :
    IsIso (g.stalkMap (IsLocalRing.closedPoint A)) := by
  have : IsIso (Scheme.stalkClosedPointTo g) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (stalkClosedPointTo_bijective g e hgeneric)
  change IsIso (g.stalkMap _ ≫ (stalkClosedPointIso (.of A)).hom) at this
  exact IsIso.of_isIso_comp_right _ (stalkClosedPointIso (.of A)).hom

end PiExponent.BirationalValuationStalk

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveFinitePushforwardCoherent ===
section
namespace OAI

namespace PiExponent.CurveFinitePushforwardCoherent
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CoherentAffineFinite FiniteGlobalPresentation ClosedPushforwardAffine
variable {X Y : Scheme.{0}}

private def presentationOfIso (X : Scheme.{0})
    {M N : SheafOfModules X.ringCatSheaf} (e : M ≅ N)
    (P : M.Presentation) : N.Presentation := by
  let : IsIso e.hom := e.isIso_hom
  exact P.ofIsIso e.hom

theorem affine_pushforward_sections_finite [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [IsFinite f] (M : X.Modules) [M.IsQuasicoherent]
    (hM : LocallyFinitelyGenerated M) :
    Module.Finite Γ(Y,⊤) Γ((Scheme.Modules.pushforward f).obj M,⊤) := by
  have hfin : Module.Finite Γ(X,f ⁻¹ᵁ (⊤ : Y.Opens)) Γ(M,f ⁻¹ᵁ (⊤ : Y.Opens)) := by
    simpa only [Scheme.Hom.preimage_top] using! affine_sections_finite_of_localGenerators M hM
  let σ : Γ(Y,⊤) →+* Γ(X,f ⁻¹ᵁ (⊤ : Y.Opens)) := (f.app ⊤).hom
  let : Algebra Γ(Y,⊤) Γ(X,f ⁻¹ᵁ (⊤ : Y.Opens)) := σ.toAlgebra
  let : Module.Finite Γ(Y,⊤) Γ(X,f ⁻¹ᵁ (⊤ : Y.Opens)) :=
    f.finite_app ⊤ (isAffineOpen_top Y)
  let : Module Γ(Y,⊤) Γ(M,f ⁻¹ᵁ (⊤ : Y.Opens)) := Module.compHom _ σ
  let : IsScalarTower Γ(Y,⊤) Γ(X,f ⁻¹ᵁ (⊤ : Y.Opens)) Γ(M,f ⁻¹ᵁ (⊤ : Y.Opens)) :=
    IsScalarTower.of_compHom _ _ _
  have h := Module.Finite.trans (R := Γ(Y,⊤))
    Γ(X,f ⁻¹ᵁ (⊤ : Y.Opens)) Γ(M,f ⁻¹ᵁ (⊤ : Y.Opens))
  exact h

theorem affine_pushforward_exists_finitePresentation [IsAffine X] [IsAffine Y]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsFinite f]
    (M : X.Modules) [M.IsQuasicoherent] (hM : LocallyFinitelyGenerated M) :
    ∃ P : ((Scheme.Modules.pushforward f).obj M).Presentation, P.IsFinite := by
  have := affine_pushforward_quasicoherent f M
  have := affine_pushforward_sections_finite f M hM
  exact affine_exists_finitePresentation_of_sections ((Scheme.Modules.pushforward f).obj M)

instance pushforward_isFinitePresentation (f : X ⟶ Y) [IsFinite f]
    [IsLocallyNoetherian Y] (M : X.Modules) [M.IsFinitePresentation] :
    ((Scheme.Modules.pushforward f).obj M).IsFinitePresentation := by
  let : M.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose.isQuasicoherent
  apply isFinitePresentation_of_affine_presentations
  intro U
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine (f ⁻¹ᵁ U.1).toScheme := U.2.preimage f
  have hM := (locallyFinitelyGenerated_of_finitePresentation M).restrict (f ⁻¹ᵁ U.1).ι
  let : (M.restrict (f ⁻¹ᵁ U.1).ι).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor (f ⁻¹ᵁ U.1).ι M
  obtain ⟨P,hP⟩ := affine_pushforward_exists_finitePresentation (f ∣_ U.1)
    (M.restrict (f ⁻¹ᵁ U.1).ι) hM
  exact ⟨presentationOfIso U.1.toScheme
    (PiExponentSeshadri.OpenBaseChange.iso f U.1 M).symm P,
    ⟨⟨hP.isFiniteType_generators.finite⟩, ⟨hP.isFiniteType_relations.finite⟩⟩⟩

end
end PiExponent.CurveFinitePushforwardCoherent

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveFunctionFieldCompatibility ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open CategoryTheory AlgebraicGeometry
universe u

def functionFieldRestriction {U X : Scheme.{u}} [IsIntegral U] [IsIntegral X]
    (i : U ⟶ X) [IsOpenImmersion i] : X.functionField ⟶ U.functionField :=
  eqToHom (congrArg (fun x => X.presheaf.stalk x)
    (genericPoint_eq_of_isOpenImmersion i).symm) ≫ i.stalkMap (genericPoint U)

private theorem stalkSpecializes_eqToHom (X : Scheme.{u}) {x y : X} (h : x = y) :
    X.presheaf.stalkSpecializes (Inseparable.of_eq h).specializes =
      eqToHom (congrArg (fun z => X.presheaf.stalk z) h.symm) := by
  subst y
  simp

theorem functionFieldRestriction_stalk {U X : Scheme.{u}} [IsIntegral U] [IsIntegral X]
    (i : U ⟶ X) [IsOpenImmersion i] (q : U) :
    X.presheaf.stalkSpecializes (genericPoint_specializes (i q)) ≫ functionFieldRestriction i =
      i.stalkMap q ≫ U.presheaf.stalkSpecializes (genericPoint_specializes q) := by
  unfold functionFieldRestriction
  rw [← Category.assoc, ← stalkSpecializes_eqToHom X (genericPoint_eq_of_isOpenImmersion i),
    TopCat.Presheaf.stalkSpecializes_comp]
  exact i.stalkSpecializes_stalkMap (genericPoint U) q (genericPoint_specializes q)

private theorem stalkMap_eqToHom {U X : Scheme.{u}} (i : U ⟶ X)
    (x y : U) (h : x = y) :
    i.stalkMap x ≫ eqToHom (congrArg (fun z => U.presheaf.stalk z) h) =
      eqToHom (congrArg (fun z => X.presheaf.stalk (i z)) h) ≫ i.stalkMap y := by
  subst y
  simp

theorem functionFieldRestriction_comp {V U X : Scheme.{u}}
    [IsIntegral V] [IsIntegral U] [IsIntegral X]
    (j : V ⟶ U) (i : U ⟶ X) [IsOpenImmersion j] [IsOpenImmersion i] :
    functionFieldRestriction (j ≫ i) = functionFieldRestriction i ≫ functionFieldRestriction j := by
  symm
  unfold functionFieldRestriction
  rw [Scheme.Hom.stalkMap_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (i.stalkMap (genericPoint U)),
    stalkMap_eqToHom i (genericPoint U) (j (genericPoint V))
      (genericPoint_eq_of_isOpenImmersion j).symm]
  simp

private theorem toStalk_eqToHom (A : CommRingCat.{u})
    (x y : PrimeSpectrum A) (h : x = y) :
    StructureSheaf.toStalk A x ≫ eqToHom (congrArg
      (fun z => (Spec A).presheaf.stalk z) h) = StructureSheaf.toStalk A y := by
  subst y
  exact Category.comp_id _

theorem functionFieldRestriction_toStalk {A B : CommRingCat.{u}} [IsDomain A] [IsDomain B]
    (f : A ⟶ B) [IsOpenImmersion (Spec.map f)] :
    StructureSheaf.toStalk A (genericPoint (Spec A)) ≫
      functionFieldRestriction (Spec.map f) =
      f ≫ StructureSheaf.toStalk B (genericPoint (Spec B)) := by
  unfold functionFieldRestriction
  erw [← Category.assoc, toStalk_eqToHom A _ _
    (genericPoint_eq_of_isOpenImmersion (Spec.map f)).symm]
  exact AlgebraicGeometry.stalkMap_toStalk f _

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.AffineFunctionFieldCompatibility ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open CategoryTheory AlgebraicGeometry
universe u
variable (A E : Type u) [CommRing A] [IsDomain A] [Field E]
  [Algebra A E] [IsFractionRing A E]

theorem isFractionRing_of_intermediate_domain
    (B : Type u) [CommRing B] [IsDomain B] [Algebra A B]
    [Algebra B E] [IsScalarTower A B E]
    (hB : Function.Injective (algebraMap B E)) : IsFractionRing B E where
  map_units b := isUnit_iff_ne_zero.mpr (by
    intro h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp b.2) (hB (by simpa using h)))
  surj z := by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) z
    have hn : algebraMap A B s ≠ 0 := by
      intro he
      have he' : algebraMap A E s = 0 := by
        rw [IsScalarTower.algebraMap_apply A B E, he, map_zero]
      exact (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
        ((IsFractionRing.injective A E) (by simp at he'))
    refine ⟨⟨algebraMap A B a, ⟨algebraMap A B s, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩⟩, ?_⟩
    simpa only [← IsScalarTower.algebraMap_apply A B E] using hs
  exists_of_eq {a b} h := ⟨1, by simpa using hB h⟩

def affineFunctionFieldEquiv : (Spec (.of A)).functionField ≃+* E := by
  letI : Algebra A (Spec (.of A)).functionField :=
    AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (.of A)
  letI : IsFractionRing A (Spec (.of A)).functionField :=
    functionField_isFractionRing_of_affine (.of A)
  exact (IsLocalization.algEquiv (nonZeroDivisors A) (Spec (.of A)).functionField E).toRingEquiv

@[simp] theorem affineFunctionFieldEquiv_toStalk (a : A) :
    affineFunctionFieldEquiv A E (StructureSheaf.toStalk A
      (genericPoint (Spec (.of A))) a) = algebraMap A E a := by
  let : Algebra A (Spec (.of A)).functionField :=
    AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (.of A)
  let : IsFractionRing A (Spec (.of A)).functionField :=
    functionField_isFractionRing_of_affine (.of A)
  exact (IsLocalization.algEquiv (nonZeroDivisors A)
    (Spec (.of A)).functionField E).commutes a

theorem affineFunctionFieldEquiv_stalk (q : PrimeSpectrum A)
    [Algebra (Localization.AtPrime q.asIdeal) E]
    [IsScalarTower A (Localization.AtPrime q.asIdeal) E]
    (a : (Spec (.of A)).presheaf.stalk q) :
    affineFunctionFieldEquiv A E
      ((Spec (.of A)).presheaf.stalkSpecializes (genericPoint_specializes q) a) =
      algebraMap (Localization.AtPrime q.asIdeal) E ((Spec.stalkIso (.of A) q).hom a) := by
  let : Algebra A ((Spec (.of A)).presheaf.stalk q) := StructureSheaf.stalkAlgebra A q
  let : Algebra A ((structurePresheafInCommRingCat A).stalk q) := StructureSheaf.stalkAlgebra A q
  let : IsLocalization.AtPrime ((Spec (.of A)).presheaf.stalk q) q.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk A q
  have heq : (affineFunctionFieldEquiv A E).toRingHom.comp
      ((Spec (.of A)).presheaf.stalkSpecializes (genericPoint_specializes q)).hom =
      (algebraMap (Localization.AtPrime q.asIdeal) E).comp
        (Spec.stalkIso (.of A) q).hom.hom := by
    apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
    apply RingHom.ext
    intro b
    change affineFunctionFieldEquiv A E
      ((Spec (.of A)).presheaf.stalkSpecializes (genericPoint_specializes q)
        (StructureSheaf.toStalk A q b)) =
      algebraMap (Localization.AtPrime q.asIdeal) E
        ((Spec.stalkIso (.of A) q).hom (StructureSheaf.toStalk A q b))
    have hs : (Spec (.of A)).presheaf.stalkSpecializes (genericPoint_specializes q)
        (StructureSheaf.toStalk A q b) =
        StructureSheaf.toStalk A (genericPoint (Spec (.of A))) b := by
      exact congrArg (fun h => h b)
        (StructureSheaf.toStalk_stalkSpecializes (R := A) (genericPoint_specializes q))
    have ht : (Spec.stalkIso (.of A) q).hom (StructureSheaf.toStalk A q b) =
        algebraMap A (Localization.AtPrime q.asIdeal) b :=
      (StructureSheaf.stalkIso A q).symm.commutes b
    rw [hs, ht, affineFunctionFieldEquiv_toStalk]
    exact IsScalarTower.algebraMap_apply A (Localization.AtPrime q.asIdeal) E b
  exact RingHom.congr_fun heq a

theorem affineFunctionFieldEquiv_naturality
    (B : Type u) [CommRing B] [IsDomain B] [Algebra A B]
    [Algebra B E] [IsFractionRing B E] [IsScalarTower A B E]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    (affineFunctionFieldEquiv B E).toRingHom.comp
      (functionFieldRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B)))).hom =
      (affineFunctionFieldEquiv A E).toRingHom := by
  let : Algebra A (Spec (.of A)).functionField :=
    AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (.of A)
  let : IsFractionRing A (Spec (.of A)).functionField :=
    functionField_isFractionRing_of_affine (.of A)
  apply IsLocalization.ringHom_ext (nonZeroDivisors A)
  apply RingHom.ext
  intro a
  change affineFunctionFieldEquiv B E
    (functionFieldRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (StructureSheaf.toStalk A (genericPoint (Spec (.of A))) a)) =
    affineFunctionFieldEquiv A E
      (StructureSheaf.toStalk A (genericPoint (Spec (.of A))) a)
  have h := congrArg (fun h => h a)
    (functionFieldRestriction_toStalk (CommRingCat.ofHom (algebraMap A B)))
  change functionFieldRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (StructureSheaf.toStalk A (genericPoint (Spec (.of A))) a) =
    StructureSheaf.toStalk B (genericPoint (Spec (.of B))) (algebraMap A B a) at h
  rw [h, affineFunctionFieldEquiv_toStalk, affineFunctionFieldEquiv_toStalk]
  exact (IsScalarTower.algebraMap_apply A B E a).symm

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.CurveBlowupImageBase ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace PiExponentSeshadri.Geometry
variable {X Y : Scheme.{0}}

theorem integral_scheme_image (f : X ⟶ Y) [QuasiCompact f] [IsIntegral X] : IsIntegral f.image := by
  let hred (U : Y.affineOpens) : _root_.IsReduced (Γ(Y,U.1) ⧸ f.ker.ideal U) := by
    rw [Scheme.Hom.ker_apply]
    exact isReduced_of_injective (RingHom.kerLift (f.app U.1).hom)
      (RingHom.kerLift_injective (f.app U.1).hom)
  let : ∀ U, AlgebraicGeometry.IsReduced (f.ker.subschemeCover.openCover.X U) := by
    intro U
    change IsReduced (Spec (.of (Γ(Y,U.1) ⧸ f.ker.ideal U)))
    exact (affine_isReduced_iff _).mpr (hred U)
  let : IsReduced f.image := IsReduced.of_openCover f.image f.ker.subschemeCover.openCover
  have hi : IsIrreducible (Set.range f.toImage) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (X := X)).image f.toImage
        f.toImage.continuous.continuousOn
  let : IrreducibleSpace f.image := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set f.image)
    rw [← f.toImage.denseRange.closure_range]
    exact hi.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end PiExponentSeshadri.Geometry

namespace PiExponent.CurveBlowupImage
open PiExponentSeshadri.Geometry
variable {C X B : Scheme.{0}}

theorem toImage_isProper (f : C ⟶ X) [IsProper f] : IsProper f.toImage := by
  let : IsProper (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  exact IsProper.of_comp f.toImage f.imageι

theorem toImage_restrict_isIso (f : C ⟶ X) [IsProper f] [IsIntegral C]
    (U : X.Opens) [IsClosedImmersion (f ∣_ U)] :
    IsIso (f.toImage ∣_ (f.imageι ⁻¹ᵁ U)) := by
  let := integral_scheme_image f
  let : IsClosedImmersion
      ((f.toImage ∣_ (f.imageι ⁻¹ᵁ U)) ≫ (f.imageι ∣_ U)) := by
    rw [← morphismRestrict_comp]
    exact Eq.mpr (congrArg (fun k : C ⟶ X => IsClosedImmersion (k ∣_ U))
      f.toImage_imageι) (inferInstance : IsClosedImmersion (f ∣_ U))
  let := IsClosedImmersion.of_comp_isClosedImmersion
    (f.toImage ∣_ (f.imageι ⁻¹ᵁ U)) (f.imageι ∣_ U)
  let : IsDominant (f.toImage ∣_ (f.imageι ⁻¹ᵁ U)) :=
    IsZariskiLocalAtTarget.restrict (inferInstance : IsDominant f.toImage) _
  exact isIso_of_isClosedImmersion_of_surjective _

theorem restricted_curve_isClosedImmersion (π : B ⟶ X)
    (C : NumericalAmpleness.IntegralCurve B) (U : X.Opens) [IsIso (π ∣_ U)] :
    IsClosedImmersion ((C.embedding ≫ π) ∣_ U) := by
  rw [morphismRestrict_comp]
  exact IsClosedImmersion.comp (C.embedding ∣_ π ⁻¹ᵁ U) (π ∣_ U)

theorem genericPoint_eq_of_isDominant (f : C ⟶ X)
    [IsIntegral C] [IsIntegral X] [IsDominant f] :
    f (genericPoint C) = genericPoint X := by
  apply IsGenericPoint.eq _ (genericPoint_spec X)
  simpa only [Set.image_univ, f.denseRange.closure_range] using
    (genericPoint_spec C).image f.continuous

theorem stalkMap_isIso_of_restrict (f : C ⟶ X) (U : X.Opens)
    [IsIso (f ∣_ U)] (x : C) (hx : f x ∈ U) : IsIso (f.stalkMap x) := by
  let q : (f ⁻¹ᵁ U).toScheme := ⟨x, hx⟩
  have hi : IsIso (((f ⁻¹ᵁ U).ι ≫ f).stalkMap q) := by
    rw [← morphismRestrict_ι]
    infer_instance
  rw [Scheme.Hom.stalkMap_comp] at hi
  change IsIso (f.stalkMap x ≫ (f ⁻¹ᵁ U).ι.stalkMap q) at hi
  have hq : IsIso ((f ⁻¹ᵁ U).ι.stalkMap q) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp
      (inferInstance : IsOpenImmersion (f ⁻¹ᵁ U).ι)).2 q
  exact @IsIso.of_isIso_comp_right CommRingCat _ _ _ _
    (f.stalkMap x) ((f ⁻¹ᵁ U).ι.stalkMap q) hq hi

end PiExponent.CurveBlowupImage

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveChartFunctionField ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open CategoryTheory AlgebraicGeometry
universe u
variable (A E : Type u) [CommRing A] [IsDomain A] [Field E]
  [Algebra A E] [IsFractionRing A E]

def affineChartFunctionFieldMap {X : Scheme.{u}} [IsIntegral X]
    (i : Spec (.of A) ⟶ X) [IsOpenImmersion i] : X.functionField →+* E :=
  (affineFunctionFieldEquiv A E).toRingHom.comp (functionFieldRestriction i).hom

theorem affineChartFunctionFieldMap_stalk {X : Scheme.{u}} [IsIntegral X]
    (i : Spec (.of A) ⟶ X) [IsOpenImmersion i] (q : PrimeSpectrum A)
    [Algebra (Localization.AtPrime q.asIdeal) E]
    [IsScalarTower A (Localization.AtPrime q.asIdeal) E]
    (a : X.presheaf.stalk (i q)) :
    affineChartFunctionFieldMap A E i
      (X.presheaf.stalkSpecializes (genericPoint_specializes (i q)) a) =
      algebraMap (Localization.AtPrime q.asIdeal) E
        ((Spec.stalkIso (.of A) q).hom (i.stalkMap q a)) := by
  have h := congrArg (fun h => h a) (functionFieldRestriction_stalk i q)
  change functionFieldRestriction i
    (X.presheaf.stalkSpecializes (genericPoint_specializes (i q)) a) =
    (Spec (.of A)).presheaf.stalkSpecializes (genericPoint_specializes q)
      (i.stalkMap q a) at h
  change affineFunctionFieldEquiv A E (_) = _
  rw [h]
  exact affineFunctionFieldEquiv_stalk A E q _

private theorem restriction_congr {U X : Scheme.{u}} [IsIntegral U] [IsIntegral X]
    {i j : U ⟶ X} [IsOpenImmersion i] [IsOpenImmersion j] (h : i = j) :
    functionFieldRestriction i = functionFieldRestriction j := by
  subst j
  rfl

theorem affineChartFunctionFieldMap_eq_of_overlap
    (B G : Type u) [CommRing B] [IsDomain B] [CommRing G] [IsDomain G]
    [Algebra B E] [IsFractionRing B E] [Algebra G E] [IsFractionRing G E]
    [Algebra A G] [Algebra B G] [IsScalarTower A G E] [IsScalarTower B G E]
    {X : Scheme.{u}} [IsIntegral X]
    (iA : Spec (.of A) ⟶ X) (iB : Spec (.of B) ⟶ X)
    [IsOpenImmersion iA] [IsOpenImmersion iB]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A G)))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B G)))]
    (h : Spec.map (CommRingCat.ofHom (algebraMap A G)) ≫ iA =
      Spec.map (CommRingCat.ofHom (algebraMap B G)) ≫ iB) :
    affineChartFunctionFieldMap A E iA = affineChartFunctionFieldMap B E iB := by
  have hr : functionFieldRestriction iA ≫
      functionFieldRestriction (Spec.map (CommRingCat.ofHom (algebraMap A G))) =
      functionFieldRestriction iB ≫
      functionFieldRestriction (Spec.map (CommRingCat.ofHom (algebraMap B G))) := by
    rw [← functionFieldRestriction_comp, ← functionFieldRestriction_comp]
    exact restriction_congr h
  apply RingHom.ext
  intro z
  have hz := congrArg (fun g => affineFunctionFieldEquiv G E (g z)) hr
  change affineFunctionFieldEquiv G E
    (functionFieldRestriction (Spec.map (CommRingCat.ofHom (algebraMap A G)))
      (functionFieldRestriction iA z)) =
    affineFunctionFieldEquiv G E
    (functionFieldRestriction (Spec.map (CommRingCat.ofHom (algebraMap B G)))
      (functionFieldRestriction iB z)) at hz
  have hA := RingHom.congr_fun (affineFunctionFieldEquiv_naturality A E G)
    (functionFieldRestriction iA z)
  have hB := RingHom.congr_fun (affineFunctionFieldEquiv_naturality B E G)
    (functionFieldRestriction iB z)
  exact hA.symm.trans (hz.trans hB)

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveGeometricFunctionField ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveGeometricFunctionField

open CategoryTheory AlgebraicGeometry

variable (k A E : Type*) [Field k] [CommRing A] [IsDomain A] [Field E]
  [Algebra k A] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
  [IsFractionRing A E]

omit [IsDomain A] in
theorem fractionField_essFiniteType [Algebra.FiniteType k A] :
    Algebra.EssFiniteType k E := by
  let : Algebra.EssFiniteType A E :=
    Algebra.EssFiniteType.of_isLocalization E (nonZeroDivisors A)
  exact Algebra.EssFiniteType.comp k A E

theorem fractionField_trdeg_eq_one [Algebra.FiniteType k A]
    (hdim : ringKrullDim A = 1) : Algebra.trdeg k E = 1 := by
  let : FaithfulSMul A E :=
    (faithfulSMul_iff_algebraMap_injective A E).mpr (IsFractionRing.injective A E)
  have hd : (Algebra.trdeg k A).toNat = 1 := by
    rw [PiExponentJets.W24.finiteType_domain_krullDim_eq_trdeg k A] at hdim
    exact_mod_cast hdim
  have he := PiExponentJets.W24.localization_trdeg_toNat_eq k A E
    (nonZeroDivisors A)
  exact Cardinal.toNat_eq_one.mp (he.symm.trans hd)

def coordinates {ι : Type*} (φ : MvPolynomial ι k →ₐ[k] A) : ι → E :=
  fun i => algebraMap A E (φ (MvPolynomial.X i))

omit [IsDomain A] in
theorem adjoin_coordinates_eq_top {ι : Type*}
    (φ : MvPolynomial ι k →ₐ[k] A) (hφ : Function.Surjective φ) :
    IntermediateField.adjoin k (Set.range (coordinates k A E φ)) = ⊤ := by
  let x := coordinates k A E φ
  let K := IntermediateField.adjoin k (Set.range x)
  have hψ : (IsScalarTower.toAlgHom k A E).comp φ = MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [x, coordinates]
  have hmem (a : A) : algebraMap A E a ∈ K := by
    obtain ⟨p, rfl⟩ := hφ a
    apply IntermediateField.algebra_adjoin_le_adjoin k (Set.range x)
    rw [← MvPolynomial.aeval_range]
    refine ⟨p, ?_⟩
    exact (congrArg (fun f : MvPolynomial ι k →ₐ[k] E => f p) hψ).symm
  apply top_le_iff.mp
  intro z _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
  exact K.div_mem (hmem a) (hmem b)

theorem of_surjective_coordinates {ι : Type*} [Finite ι]
    (φ : MvPolynomial ι k →ₐ[k] A) (hφ : Function.Surjective φ)
    (hdim : ringKrullDim A = 1) :
    Algebra.EssFiniteType k E ∧ Algebra.trdeg k E = 1 ∧
      IntermediateField.adjoin k (Set.range (coordinates k A E φ)) = ⊤ := by
  let : Algebra.FiniteType k A := Algebra.FiniteType.of_surjective φ hφ
  exact ⟨fractionField_essFiniteType k A E,
    fractionField_trdeg_eq_one k A E hdim, adjoin_coordinates_eq_top k A E φ hφ⟩

theorem finite_over_every_parameter [Algebra.FiniteType k A]
    (hdim : ringKrullDim A = 1) :
    ∀ f : E, Transcendental k f →
      FiniteDimensional (IntermediateField.adjoin k {f}) E := by
  let := fractionField_essFiniteType k A E
  exact CurveParameterFinite.finite_over_every_parameter k E
    (fractionField_trdeg_eq_one k A E hdim)

omit [IsDomain A] in
theorem ringKrullDim_eq_one_of_affine_iso
    (X : Scheme) (e : X ≅ Spec (.of A)) (hdim : topologicalKrullDim X = 1) :
    ringKrullDim A = 1 := by
  have h := e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  change topologicalKrullDim X = topologicalKrullDim (PrimeSpectrum A) at h
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at h
  exact h.symm.trans hdim

theorem of_affine_curve {ι : Type*} [Finite ι]
    (X : Scheme) (e : X ≅ Spec (.of A)) (hdim : topologicalKrullDim X = 1)
    (φ : MvPolynomial ι k →ₐ[k] A) (hφ : Function.Surjective φ) :
    Algebra.EssFiniteType k E ∧ Algebra.trdeg k E = 1 ∧
      IntermediateField.adjoin k (Set.range (coordinates k A E φ)) = ⊤ :=
  of_surjective_coordinates k A E φ hφ
    (ringKrullDim_eq_one_of_affine_iso A X e hdim)

noncomputable local instance intrinsicSectionAlgebra (X : Scheme) [IsIntegral X] :
    Algebra Γ(X, ⊤) X.functionField := by
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  exact (X.germToFunctionField ⊤).hom.toAlgebra

abbrev intrinsicFunctionFieldAlgebra (k : Type*) [Field k]
    (X : Scheme) [IsIntegral X] [Algebra k Γ(X, ⊤)] :
    Algebra k X.functionField :=
  ((algebraMap Γ(X, ⊤) X.functionField).comp (algebraMap k Γ(X, ⊤))).toAlgebra

theorem intrinsic_functionField (k : Type*) [Field k]
    (X : Scheme) [IsIntegral X] [IsAffine X] [Algebra k Γ(X, ⊤)]
    {ι : Type*} [Finite ι] (hdim : topologicalKrullDim X = 1)
    (φ : MvPolynomial ι k →ₐ[k] Γ(X, ⊤)) (hφ : Function.Surjective φ) :
    letI : Algebra k X.functionField := intrinsicFunctionFieldAlgebra k X
    Algebra.EssFiniteType k X.functionField ∧ Algebra.trdeg k X.functionField = 1 ∧
      IntermediateField.adjoin k
        (Set.range (coordinates k Γ(X, ⊤) X.functionField φ)) = ⊤ := by
  let : Algebra k X.functionField := intrinsicFunctionFieldAlgebra k X
  let : IsScalarTower k Γ(X, ⊤) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let : IsFractionRing Γ(X, ⊤) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X (⊤ : X.Opens) (isAffineOpen_top X)
  exact of_affine_curve k Γ(X, ⊤) X.functionField X X.isoSpec hdim φ hφ

end PiExponent.CurveGeometricFunctionField

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveImageOpenLocus ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace PiExponent.CurveBlowupImage
variable {C X : Scheme.{0}}

theorem nonconstant_of_closedImmersion_on_open (f : C ⟶ X)
    (hdim : topologicalKrullDim C = 1) (U : X.Opens)
    [IsClosedImmersion (f ∣_ U)] (hU : Nonempty (f ⁻¹ᵁ U)) :
    ¬ ∃ x : X, Set.range f ⊆ {x} := by
  rintro ⟨x, hx⟩
  have he : ∀ c : C, f c = x := fun c => hx ⟨c, rfl⟩
  obtain ⟨q⟩ := hU
  have hxU : x ∈ U := (he q.1) ▸ q.2
  let : Subsingleton C := ⟨fun a b => by
    have ha : f a ∈ U := (he a).symm ▸ hxU
    have hb : f b ∈ U := (he b).symm ▸ hxU
    have hab : (f ∣_ U) (⟨a,ha⟩ : (f ⁻¹ᵁ U).toScheme) =
        (f ∣_ U) (⟨b,hb⟩ : (f ⁻¹ᵁ U).toScheme) := by
      apply Subtype.ext
      exact (morphismRestrict_base_coe f U ⟨a, ha⟩).trans
        ((he a).trans ((he b).symm.trans (morphismRestrict_base_coe f U ⟨b, hb⟩).symm))
    exact congrArg Subtype.val ((f ∣_ U).isEmbedding.injective hab)⟩
  have hh := topologicalKrullDim_zero_of_discreteTopology C
  rw [hdim] at hh
  norm_num at hh

theorem exists_image_outside_closed_points [IsIntegral C] (f : C ⟶ X)
    (Z : Set X) (hZ : ∀ x ∈ Z, IsClosed ({x} : Set X))
    (hn : ¬ ∃ x : X, Set.range f ⊆ {x}) : ∃ c : C, f c ∉ Z := by
  by_contra h
  push Not at h
  have hc := hZ (f (genericPoint C)) (h (genericPoint C))
  apply hn
  refine ⟨f (genericPoint C), ?_⟩
  rintro _ ⟨c,rfl⟩
  have hh := ((genericPoint_spec C).specializes (Set.mem_univ c)).map f.continuous
  have hm := hh.mem_closure
  rwa [hc.closure_eq] at hm

end PiExponent.CurveBlowupImage

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationDimension ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponent.CurveZeroPole
open scoped Polynomial

universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)

def parameterCurveOpenCover : (parameterCurve f hf).OpenCover where
  I₀ := Bool
  X b := if b then Spec (.of (parameterChart f⁻¹ (transcendental_inverse f hf)))
    else Spec (.of (parameterChart f hf))
  f b := by
    cases b
    · exact zeroChartInclusion f hf
    · exact infinityChartInclusion f hf
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro x
      rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨false, q, rfl⟩
      · exact ⟨true, q, rfl⟩
    · intro b
      cases b <;> infer_instance

instance parameterChart_noetherian [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    IsNoetherianRing (parameterChart f hf) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  infer_instance

instance parameterCurve_noetherian [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    IsNoetherian (parameterCurve f hf) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  have hlocal : ∀ b, IsLocallyNoetherian ((parameterCurveOpenCover f hf).X b) := by
    intro b
    cases b <;> dsimp [parameterCurveOpenCover] <;> infer_instance
  have : IsLocallyNoetherian (parameterCurve f hf) :=
    (isLocallyNoetherian_iff_openCover (parameterCurveOpenCover f hf)).mpr hlocal
  exact ⟨⟩

noncomputable local instance inst_Geometry_CurveNormalizationDimension_1 {X : Type*} [TopologicalSpace X] [T0Space X] : PartialOrder X := specializationOrder X

theorem parameterCurve_dimension_le_one [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    topologicalKrullDim (parameterCurve f hf) ≤ 1 := by
  have hs (x : parameterCurve f hf) :
      ringKrullDim ((parameterCurve f hf).presheaf.stalk x) ≤ 1 := by
    by_cases hx : x = genericPoint (parameterCurve f hf)
    · subst x
      change ringKrullDim (parameterCurve f hf).functionField ≤ 1
      have h : Ring.KrullDimLE 1 (parameterCurve f hf).functionField := inferInstance
      exact (Ring.krullDimLE_iff.mp h)
    · let := parameterCurve_stalkDVR f hf x hx
      exact (Ring.krullDimLE_iff.mp (inferInstance :
        Ring.KrullDimLE 1 ((parameterCurve f hf).presheaf.stalk x)))
  change Order.krullDim (IrreducibleCloseds (parameterCurve f hf)) ≤ 1
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := parameterCurve f hf)),
    Order.krullDim_eq_iSup_coheight]
  exact iSup_le fun x => by simpa only [ringKrullDim_stalk_eq_coheight] using hs x

theorem parameterCurve_isClosed_of_ne_generic [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (x : parameterCurve f hf) (hx : x ≠ genericPoint (parameterCurve f hf)) :
    IsClosed ({x} : Set (parameterCurve f hf)) := by
  apply closure_subset_iff_isClosed.mp
  intro y hy
  have hyx : y ≤ x := specializes_iff_mem_closure.mpr hy
  by_contra hne
  have hylt : y < x := lt_of_le_of_ne hyx (by simpa using hne)
  have hdim : Order.krullDim (parameterCurve f hf) ≤ 1 := by
    have h := parameterCurve_dimension_le_one f hf
    change Order.krullDim (IrreducibleCloseds (parameterCurve f hf)) ≤ 1 at h
    rwa [Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := parameterCurve f hf))] at h
  have hyco : Order.coheight y ≤ (1 : ℕ∞) := by
    exact_mod_cast (Order.coheight_le_krullDim y).trans hdim
  have hxco : Order.coheight x < (1 : ℕ∞) :=
    Order.coheight_le_coe_iff.mp hyco x hylt
  have hxmax : IsMax x := Order.coheight_eq_zero.mp (Order.lt_one_iff.mp hxco)
  exact hx hxmax.eq_top

theorem parameterCurve_exists_nongeneric [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    ∃ x : parameterCurve f hf, x ≠ genericPoint (parameterCurve f hf) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let S := parameterChart f hf
  let : Module.IsTorsionFree F[X] S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  obtain ⟨q⟩ := (inferInstance : Nonempty ((zeroPrime F).primesOver S))
  let z : PrimeSpectrum S := ⟨q.val, q.property.1⟩
  have hz : z.asIdeal ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (zeroPrime_ne_bot F) q.property
  refine ⟨zeroChartInclusion f hf z, ?_⟩
  intro heq
  have hgen := genericPoint_eq_of_isOpenImmersion (zeroChartInclusion f hf)
  have he : z = genericPoint (Spec (.of S)) :=
    (zeroChartInclusion f hf).isOpenEmbedding.injective (heq.trans hgen.symm)
  apply hz
  rw [he, genericPoint_eq_bot_of_affine]
  rfl

theorem parameterCurve_isClosed_iff_ne_generic [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (x : parameterCurve f hf) :
    IsClosed ({x} : Set (parameterCurve f hf)) ↔
      x ≠ genericPoint (parameterCurve f hf) := by
  constructor
  · intro hclosed heq
    subst x
    obtain ⟨y, hy⟩ := parameterCurve_exists_nongeneric f hf
    have hy' : y ∈ closure ({genericPoint (parameterCurve f hf)} :
        Set (parameterCurve f hf)) := by rw [genericPoint_closure]; trivial
    rw [hclosed.closure_eq] at hy'
    exact hy hy'
  · exact parameterCurve_isClosed_of_ne_generic f hf x

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationOverlap ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open scoped Polynomial
open AlgebraicGeometry CategoryTheory
open PiExponent.CurveZeroPole
universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)

theorem zeroOverlap_range :
    letI := parameterPolynomialAlgebra f hf
    Set.range (zeroOverlap f hf) =
      (PrimeSpectrum.basicOpen (algebraMap F[X] (parameterChart f hf) Polynomial.X) :
        Set (PrimeSpectrum (parameterChart f hf))) := by
  let := parameterPolynomialAlgebra f hf
  let := parameterLaurentAlgebra f hf
  let := parameterLaurent_scalarTower f hf
  let : Algebra (parameterChart f hf) (parameterLaurentChart f hf) :=
    (parameterChartOverlapHom f hf).toAlgebra
  have hX : algebraMap F[X] E Polynomial.X = f := by
    rw [parameterPolynomialAlgebra_map]; simp
  have : IsLocalization.Away f E := IsLocalization.of_le_isUnit (by
    rintro x ⟨n, rfl⟩
    exact (isUnit_iff_ne_zero.mpr (fun h => hf (by rw [h]; exact isAlgebraic_zero))).pow n)
  have : IsLocalization.Away (algebraMap F[X] E Polynomial.X) E := by
    simpa only [hX] using (inferInstance : IsLocalization.Away f E)
  have : IsLocalization.Away (algebraMap F[X] (parameterChart f hf) Polynomial.X)
      (parameterLaurentChart f hf) :=
    integralClosureTower_isLocalizationAway (S := LaurentPolynomial F) (E := E) Polynomial.X
  exact PrimeSpectrum.localization_away_comap_range _ _

theorem infinityOverlap_range :
    letI := parameterPolynomialAlgebra f⁻¹ (transcendental_inverse f hf)
    Set.range (infinityOverlap f hf) =
      (PrimeSpectrum.basicOpen
        (algebraMap F[X] (parameterChart f⁻¹ (transcendental_inverse f hf)) Polynomial.X) :
        Set (PrimeSpectrum (parameterChart f⁻¹ (transcendental_inverse f hf)))) := by
  let e := (reciprocalLaurentChartEquiv f hf).symm
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  let g := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso g :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom)
  have hfac : infinityOverlap f hf =
      g ≫ zeroOverlap f⁻¹ (transcendental_inverse f hf) := by
    unfold infinityOverlap zeroOverlap
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  have hrange : Set.range (infinityOverlap f hf) =
      Set.range (zeroOverlap f⁻¹ (transcendental_inverse f hf)) := by
    rw [hfac]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨g z, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := g.surjective z
      exact ⟨w, rfl⟩
  exact hrange.trans (zeroOverlap_range f⁻¹ (transcendental_inverse f hf))

theorem infinityChart_mem_zero_iff
    (x : Spec (.of (parameterChart f⁻¹ (transcendental_inverse f hf)))) :
    infinityChartInclusion f hf x ∈ Set.range (zeroChartInclusion f hf) ↔
      x ∈ Set.range (infinityOverlap f hf) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, fi, fj, z, hzi, hzj⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (Limits.span (zeroOverlap f hf) (infinityOverlap f hf))).mp hy
    cases k with
    | none =>
      refine ⟨z, ?_⟩
      have he : fj = Limits.WalkingSpan.Hom.snd := Subsingleton.elim _ _
      rw [he, Limits.span_map_snd] at hzj; exact hzj
    | some k =>
      cases k with
      | left =>
        cases (show Limits.WidePushoutShape.Hom
          (some Limits.WalkingPair.left) (some Limits.WalkingPair.right) from fj)
      | right =>
        cases (show Limits.WidePushoutShape.Hom
          (some Limits.WalkingPair.right) (some Limits.WalkingPair.left) from fi)
  · rintro ⟨z, rfl⟩
    refine ⟨zeroOverlap f hf z, ?_⟩
    exact congrArg (fun g => g z) (parameterCurve_overlap_compatibility f hf)

theorem zeroChart_mem_infinity_iff
    (x : Spec (.of (parameterChart f hf))) :
    zeroChartInclusion f hf x ∈ Set.range (infinityChartInclusion f hf) ↔
      x ∈ Set.range (zeroOverlap f hf) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, fi, fj, z, hzi, hzj⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (Limits.span (zeroOverlap f hf) (infinityOverlap f hf))).mp hy.symm
    cases k with
    | none =>
      refine ⟨z, ?_⟩
      have he : fi = Limits.WalkingSpan.Hom.fst := Subsingleton.elim _ _
      rw [he, Limits.span_map_fst] at hzi; exact hzi
    | some k =>
      cases k with
      | left =>
        cases (show Limits.WidePushoutShape.Hom
          (some Limits.WalkingPair.left) (some Limits.WalkingPair.right) from fj)
      | right =>
        cases (show Limits.WidePushoutShape.Hom
          (some Limits.WalkingPair.right) (some Limits.WalkingPair.left) from fi)
  · rintro ⟨z, rfl⟩
    refine ⟨infinityOverlap f hf z, ?_⟩
    exact congrArg (fun g => g z) (parameterCurve_overlap_compatibility f hf).symm

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveModelFieldEmbedding ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open CategoryTheory AlgebraicGeometry
open scoped Polynomial nonZeroDivisors
open PiExponent.CurveZeroPole
universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)
variable [FiniteDimensional (IntermediateField.adjoin F {f}) E]

abbrev parameterChartFractionRing : IsFractionRing (parameterChart f hf) E :=
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  inferInstance

abbrev parameterChartLocalAlgebra (q : PrimeSpectrum (parameterChart f hf)) :
    Algebra (Localization.AtPrime q.asIdeal) E :=
  let := parameterChartFractionRing f hf
  IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime q.asIdeal) E
    q.asIdeal.primeCompl (nonZeroDivisors (parameterChart f hf))
    q.asIdeal.primeCompl_le_nonZeroDivisors

theorem parameterChartLocal_scalarTower (q : PrimeSpectrum (parameterChart f hf)) :
    letI := parameterChartLocalAlgebra f hf q
    IsScalarTower (parameterChart f hf) (Localization.AtPrime q.asIdeal) E := by
  let := parameterChartFractionRing f hf
  exact IsLocalization.localization_isScalarTower_of_submonoid_le
    (Localization.AtPrime q.asIdeal) E q.asIdeal.primeCompl
    (nonZeroDivisors (parameterChart f hf)) q.asIdeal.primeCompl_le_nonZeroDivisors

theorem parameterLaurentChartFractionRing : IsFractionRing (parameterLaurentChart f hf) E := by
  let := parameterChartFractionRing f hf
  let : Algebra (parameterChart f hf) (parameterLaurentChart f hf) :=
    (parameterChartOverlapHom f hf).toAlgebra
  have : IsScalarTower (parameterChart f hf) (parameterLaurentChart f hf) E :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact isFractionRing_of_intermediate_domain (parameterChart f hf) E
    (parameterLaurentChart f hf) Subtype.val_injective

theorem parameterCurveFunctionFieldEquiv_eq_infinity :
    letI : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    letI := parameterChartFractionRing f⁻¹ (transcendental_inverse f hf)
    (parameterCurveFunctionFieldEquiv f hf).toRingHom =
      affineChartFunctionFieldMap (parameterChart f⁻¹ (transcendental_inverse f hf)) E
        (infinityChartInclusion f hf) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  let := parameterChartFractionRing f hf
  let := parameterChartFractionRing f⁻¹ (transcendental_inverse f hf)
  let := parameterLaurentChartFractionRing f hf
  let : Algebra (parameterChart f hf) (parameterLaurentChart f hf) :=
    (parameterChartOverlapHom f hf).toAlgebra
  let : Algebra (parameterChart f⁻¹ (transcendental_inverse f hf))
      (parameterLaurentChart f hf) :=
    ((reciprocalLaurentChartEquiv f hf).symm.toRingHom.comp
      (parameterChartOverlapHom f⁻¹ (transcendental_inverse f hf))).toAlgebra
  have : IsScalarTower (parameterChart f hf) (parameterLaurentChart f hf) E :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (parameterChart f⁻¹ (transcendental_inverse f hf))
      (parameterLaurentChart f hf) E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (parameterChart f hf) (parameterLaurentChart f hf)))) :=
    zeroOverlap_isOpenImmersion f hf
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (parameterChart f⁻¹ (transcendental_inverse f hf))
        (parameterLaurentChart f hf)))) := infinityOverlap_isOpenImmersion f hf
  change affineChartFunctionFieldMap (parameterChart f hf) E (zeroChartInclusion f hf) = _
  exact affineChartFunctionFieldMap_eq_of_overlap (parameterChart f hf) E
    (parameterChart f⁻¹ (transcendental_inverse f hf)) (parameterLaurentChart f hf)
    (zeroChartInclusion f hf) (infinityChartInclusion f hf)
    (parameterCurve_overlap_compatibility f hf)

theorem zeroChartStalk_functionField_compatibility
    (q : PrimeSpectrum (parameterChart f hf))
    (a : (parameterCurve f hf).presheaf.stalk (zeroChartInclusion f hf q)) :
    letI := parameterChartLocalAlgebra f hf q
    parameterCurveFunctionFieldEquiv f hf
      (algebraMap ((parameterCurve f hf).presheaf.stalk (zeroChartInclusion f hf q))
        (parameterCurve f hf).functionField a) =
      algebraMap (Localization.AtPrime q.asIdeal) E ((zeroChartStalkIso f hf q).hom a) := by
  let := parameterChartFractionRing f hf
  let := parameterChartLocalAlgebra f hf q
  let := parameterChartLocal_scalarTower f hf q
  exact affineChartFunctionFieldMap_stalk (parameterChart f hf) E
    (zeroChartInclusion f hf) q a

theorem infinityChartStalk_functionField_compatibility
    (q : PrimeSpectrum (parameterChart f⁻¹ (transcendental_inverse f hf)))
    (a : (parameterCurve f hf).presheaf.stalk (infinityChartInclusion f hf q)) :
    letI : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    letI := parameterChartLocalAlgebra f⁻¹ (transcendental_inverse f hf) q
    parameterCurveFunctionFieldEquiv f hf
      (algebraMap ((parameterCurve f hf).presheaf.stalk (infinityChartInclusion f hf q))
        (parameterCurve f hf).functionField a) =
      algebraMap (Localization.AtPrime q.asIdeal) E ((infinityChartStalkIso f hf q).hom a) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  let := parameterChartFractionRing f⁻¹ (transcendental_inverse f hf)
  let := parameterChartLocalAlgebra f⁻¹ (transcendental_inverse f hf) q
  let := parameterChartLocal_scalarTower f⁻¹ (transcendental_inverse f hf) q
  change (parameterCurveFunctionFieldEquiv f hf).toRingHom _ = _
  rw [parameterCurveFunctionFieldEquiv_eq_infinity]
  exact affineChartFunctionFieldMap_stalk (parameterChart f⁻¹ (transcendental_inverse f hf)) E
    (infinityChartInclusion f hf) q a

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveModelPlaces ===
section
namespace OAI

noncomputable section
open scoped Polynomial nonZeroDivisors
namespace PiExponent.CurveModelPlaces
universe u
open CurveZeroPole CurveValuationCenter WeightedCurveDegree
open CurveNormalizationModel PlaceParameterModel
open AlgebraicGeometry CategoryTheory

theorem parameterValuationCenter_ne_bot
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) (hp : 0 ≤ p.valuation f) :
    parameterValuationCenter f hf p.valuation p.constants_nonneg hp ≠ ⊥ := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let S := parameterChart f hf
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective S (parameter p)
  have hbE : algebraMap S E b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S E)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have haE : algebraMap S E a ≠ 0 := by
    intro ha
    rw [ha, zero_div] at hab
    exact parameter_nonzero p hab.symm
  have hbval : 0 ≤ p.valuation (algebraMap S E b) :=
    parameterChart_mem_valuationSubring f hf p.valuation p.constants_nonneg hp b
  have hmul : parameter p * algebraMap S E b = algebraMap S E a :=
    (eq_div_iff hbE).mp hab.symm
  have hapos : 0 < p.valuation (algebraMap S E a) := by
    rw [← hmul, p.valuation.map_mul, parameter_value]
    exact lt_of_lt_of_le (by norm_num : (0 : WithTop ℤ) < 1)
      (le_add_of_nonneg_right hbval)
  have hamem : a ∈ parameterValuationCenter f hf p.valuation p.constants_nonneg hp :=
    (mem_parameterValuationCenter_iff f hf p.valuation p.constants_nonneg hp a).mpr hapos
  intro hzero
  rw [hzero, Ideal.mem_bot] at hamem
  exact haE (by rw [hamem, map_zero])

def chartCenter
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) (hp : 0 ≤ p.valuation f) :
    IsDedekindDomain.HeightOneSpectrum (parameterChart f hf) where
  asIdeal := parameterValuationCenter f hf p.valuation p.constants_nonneg hp
  isPrime := inferInstance
  ne_bot := parameterValuationCenter_ne_bot f hf p hp

def chartValuation
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf)) :
    AddValuation E (WithTop ℤ) :=
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let : Module.IsTorsionFree F[X] (FunctionField.ringOfIntegers F E) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  primeFieldValuation (parameterChart f hf) E q

theorem valuation_eq_chartCenter
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) (hp : 0 ≤ p.valuation f) :
    p.valuation = chartValuation f hf (chartCenter f hf p hp) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let S := parameterChart f hf
  let q := parameterValuationCenter f hf p.valuation p.constants_nonneg hp
  let A := Localization.AtPrime q
  let := IsLocalization.localizationAlgebraOfSubmonoidLe A E
    q.primeCompl S⁰ q.primeCompl_le_nonZeroDivisors
  let := IsLocalization.localization_isScalarTower_of_submonoid_le A E
    q.primeCompl S⁰ q.primeCompl_le_nonZeroDivisors
  let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl A E
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S
    (parameterValuationCenter_ne_bot f hf p hp) A
  change p.valuation = CurveLocalOrder.fractionAddValuation A E
  apply DVRValuationUnique.eq_fractionAddValuation p.valuation
  · exact parameterCenterLocal_nonneg f hf p.valuation p.constants_nonneg hp
  · intro a ha _
    exact parameterCenterLocal_positive f hf p.valuation p.constants_nonneg hp a ha
  · exact p.normalized

theorem chartValuation_nonneg
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf))
    (a : parameterChart f hf) : 0 ≤ chartValuation f hf q (a : E) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  exact primeFieldValuation_algebraMap_nonneg (parameterChart f hf) E q a

theorem chartValuation_positive_iff
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf))
    (a : parameterChart f hf) : 0 < chartValuation f hf q (a : E) ↔ a ∈ q.asIdeal := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  exact primeFieldValuation_positive_iff (parameterChart f hf) E q a

def chartPlace
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf)) :
    NormalizedPlace F E where
  valuation := chartValuation f hf q
  constants_nonneg c := by
    let := parameterPolynomialAlgebra f hf
    have hmap : ((algebraMap F[X] (parameterChart f hf) (Polynomial.C c)) : E) =
        algebraMap F E c := by
      change algebraMap F[X] E (Polynomial.C c) = _
      rw [parameterPolynomialAlgebra_map, Polynomial.aeval_C]
    rw [← hmap]
    exact chartValuation_nonneg f hf q _
  normalized := by
    let := parameterAlgebra f hf
    let := parameterPolynomialAlgebra f hf
    let := parameter_scalarTower f hf
    let := parameter_finite f hf
    exact primeFieldValuation_normalized (parameterChart f hf) E q

theorem chartPlace_parameter_nonneg
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf)) :
    0 ≤ (chartPlace f hf q).valuation f := by
  let := parameterPolynomialAlgebra f hf
  have hmap : ((algebraMap F[X] (parameterChart f hf) Polynomial.X) : E) = f := by
    change algebraMap F[X] E Polynomial.X = f
    rw [parameterPolynomialAlgebra_map, Polynomial.aeval_X]
  have hn := chartValuation_nonneg f hf q
    (algebraMap F[X] (parameterChart f hf) Polynomial.X)
  exact (congrArg (fun x : E => 0 ≤ chartValuation f hf q x) hmap).mp hn

@[simp] theorem chartPlace_chartCenter
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) (hp : 0 ≤ p.valuation f) :
    chartPlace f hf (chartCenter f hf p hp) = p :=
  NormalizedPlace.ext (valuation_eq_chartCenter f hf p hp).symm

@[simp] theorem chartCenter_chartPlace
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf)) :
    chartCenter f hf (chartPlace f hf q) (chartPlace_parameter_nonneg f hf q) = q := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext a
  exact (mem_parameterValuationCenter_iff f hf (chartPlace f hf q).valuation
    (chartPlace f hf q).constants_nonneg (chartPlace_parameter_nonneg f hf q) a).trans
      (chartValuation_positive_iff f hf q a)

def regularPlacesEquivChartPrimes
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    {p : NormalizedPlace F E // 0 ≤ p.valuation f} ≃
      IsDedekindDomain.HeightOneSpectrum (parameterChart f hf) where
  toFun p := chartCenter f hf p.1 p.2
  invFun q := ⟨chartPlace f hf q, chartPlace_parameter_nonneg f hf q⟩
  left_inv p := Subtype.ext (chartPlace_chartCenter f hf p.1 p.2)
  right_inv q := chartCenter_chartPlace f hf q

theorem parameterLaurentMap_mem
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹)
    (a : LaurentPolynomial F) :
    parameterLaurentMap f hf a ∈ p.valuation.toValuation.valuationSubring := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    exact p.valuation.toValuation.valuationSubring.toSubring.add_mem ha hb
  | C_mul_T n c =>
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn
      rw [parameterLaurentMap, LaurentPolynomial.eval₂_C_mul_T_n]
      exact p.valuation.toValuation.valuationSubring.toSubring.mul_mem
        (p.constants_nonneg c)
        (p.valuation.toValuation.valuationSubring.toSubring.pow_mem hp n)
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_not_ge hn)
      rw [parameterLaurentMap, LaurentPolynomial.eval₂_C_mul_T_neg_n]
      exact p.valuation.toValuation.valuationSubring.toSubring.mul_mem
        (p.constants_nonneg c)
        (p.valuation.toValuation.valuationSubring.toSubring.pow_mem hpinv k)

theorem parameterLaurentChart_mem
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹)
    (a : parameterLaurentChart f hf) :
    (a : E) ∈ p.valuation.toValuation.valuationSubring := by
  let := parameterLaurentAlgebra f hf
  exact integral_mem_valuationSubring p.valuation.toValuation
    (parameterLaurentMap_mem f hf p hp hpinv) a.property

def laurentValuationHom
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹) :
    parameterLaurentChart f hf →+* p.valuation.toValuation.valuationSubring where
  toFun a := ⟨a, parameterLaurentChart_mem f hf p hp hpinv a⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def laurentCenter
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹) :
    PrimeSpectrum (parameterLaurentChart f hf) :=
  ⟨(IsLocalRing.maximalIdeal p.valuation.toValuation.valuationSubring).comap
    (laurentValuationHom f hf p hp hpinv), inferInstance⟩

theorem laurentCenter_zero
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹) :
    zeroOverlap f hf (laurentCenter f hf p hp hpinv) =
      ⟨parameterValuationCenter f hf p.valuation p.constants_nonneg hp, inferInstance⟩ := by
  apply PrimeSpectrum.ext
  ext a
  rfl

theorem laurentCenter_infinity
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹) :
    infinityOverlap f hf (laurentCenter f hf p hp hpinv) =
      ⟨parameterValuationCenter f⁻¹ (transcendental_inverse f hf)
        p.valuation p.constants_nonneg hpinv, inferInstance⟩ := by
  apply PrimeSpectrum.ext
  ext a
  rfl

theorem center_images_eq
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹) :
    zeroChartInclusion f hf
      ⟨parameterValuationCenter f hf p.valuation p.constants_nonneg hp, inferInstance⟩ =
    infinityChartInclusion f hf
      ⟨parameterValuationCenter f⁻¹ (transcendental_inverse f hf)
        p.valuation p.constants_nonneg hpinv, inferInstance⟩ := by
  rw [← laurentCenter_zero f hf p hp hpinv, ← laurentCenter_infinity f hf p hp hpinv]
  exact congrArg (fun g => g (laurentCenter f hf p hp hpinv))
    (parameterCurve_overlap_compatibility f hf)

theorem regular_iff_inverse_not_positive
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) (f : E) (hf : f ≠ 0) :
    0 ≤ p.valuation f ↔ ¬ 0 < p.valuation f⁻¹ := by
  let z := Units.mk0 f hf
  change 0 ≤ p.valuation (z : E) ↔ ¬ 0 < p.valuation ((z : E)⁻¹)
  rw [← Units.val_inv_eq_inv_val, ← coe_integerOrder, ← coe_integerOrder, integerOrder_inv]
  change ((0 : ℤ) : WithTop ℤ) ≤ (integerOrder p.valuation z : WithTop ℤ) ↔
    ¬ ((0 : ℤ) : WithTop ℤ) < (-integerOrder p.valuation z : ℤ)
  rw [WithTop.coe_le_coe, WithTop.coe_lt_coe]
  omega

theorem inverse_positive_of_not_regular
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) (f : E) (hf : f ≠ 0)
    (hp : ¬ 0 ≤ p.valuation f) : 0 < p.valuation f⁻¹ := by
  exact Classical.not_not.mp ((not_congr (regular_iff_inverse_not_positive p f hf)).mp hp)

def placePoint
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E) : parameterCurve f hf :=
  if hp : 0 ≤ p.valuation f then
    zeroChartInclusion f hf
      ⟨parameterValuationCenter f hf p.valuation p.constants_nonneg hp, inferInstance⟩
  else
    infinityChartInclusion f hf
      ⟨parameterValuationCenter f⁻¹ (transcendental_inverse f hf)
        p.valuation p.constants_nonneg (inverse_positive_of_not_regular p f (fun h => hf (by rw [h]; exact isAlgebraic_zero)) hp).le,
        inferInstance⟩

theorem placePoint_eq_zero
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) :
    placePoint f hf p = zeroChartInclusion f hf
      ⟨parameterValuationCenter f hf p.valuation p.constants_nonneg hp, inferInstance⟩ := by
  simp only [placePoint, dif_pos hp]

theorem placePoint_eq_infinity
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f⁻¹) :
    placePoint f hf p = infinityChartInclusion f hf
      ⟨parameterValuationCenter f⁻¹ (transcendental_inverse f hf)
        p.valuation p.constants_nonneg hp, inferInstance⟩ := by
  by_cases h : 0 ≤ p.valuation f
  · rw [placePoint_eq_zero f hf p h]
    exact center_images_eq f hf p h hp
  · simp only [placePoint, dif_neg h]

theorem placePoint_ne_genericPoint
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) : placePoint f hf p ≠ genericPoint (parameterCurve f hf) := by
  by_cases hp : 0 ≤ p.valuation f
  · rw [placePoint_eq_zero f hf p hp]
    intro h
    have hq := (zeroChartInclusion f hf).injective
      (h.trans (genericPoint_eq_of_isOpenImmersion (zeroChartInclusion f hf)).symm)
    rw [genericPoint_eq_bot_of_affine] at hq
    exact parameterValuationCenter_ne_bot f hf p hp (congrArg PrimeSpectrum.asIdeal hq)
  · let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    have hi := (inverse_positive_of_not_regular p f (fun h => hf (by rw [h]; exact isAlgebraic_zero)) hp).le
    rw [placePoint_eq_infinity f hf p hi]
    intro h
    have hq := (infinityChartInclusion f hf).injective
      (h.trans (genericPoint_eq_of_isOpenImmersion (infinityChartInclusion f hf)).symm)
    rw [genericPoint_eq_bot_of_affine] at hq
    exact parameterValuationCenter_ne_bot f⁻¹ (transcendental_inverse f hf) p hi
      (congrArg PrimeSpectrum.asIdeal hq)

theorem regular_center_injective
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p q : NormalizedPlace F E) (hp : 0 ≤ p.valuation f) (hq : 0 ≤ q.valuation f)
    (h : parameterValuationCenter f hf p.valuation p.constants_nonneg hp =
      parameterValuationCenter f hf q.valuation q.constants_nonneg hq) : p = q := by
  have hc : chartCenter f hf p hp = chartCenter f hf q hq :=
    IsDedekindDomain.HeightOneSpectrum.ext h
  calc
    p = chartPlace f hf (chartCenter f hf p hp) := (chartPlace_chartCenter f hf p hp).symm
    _ = chartPlace f hf (chartCenter f hf q hq) := congrArg (chartPlace f hf) hc
    _ = q := chartPlace_chartCenter f hf q hq

theorem placePoint_mem_zero_iff
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E) :
    placePoint f hf p ∈ Set.range (zeroChartInclusion f hf) ↔ 0 ≤ p.valuation f := by
  constructor
  · intro h
    by_contra hp
    have hi := inverse_positive_of_not_regular p f (fun h => hf (by rw [h]; exact isAlgebraic_zero)) hp
    let q : PrimeSpectrum (parameterChart f⁻¹ (transcendental_inverse f hf)) :=
      ⟨parameterValuationCenter f⁻¹ (transcendental_inverse f hf)
        p.valuation p.constants_nonneg hi.le, inferInstance⟩
    have he : placePoint f hf p = infinityChartInclusion f hf q :=
      placePoint_eq_infinity f hf p hi.le
    have hm : infinityChartInclusion f hf q ∈ Set.range (zeroChartInclusion f hf) := he ▸ h
    have ho := (infinityChart_mem_zero_iff f hf q).mp hm
    let := parameterPolynomialAlgebra f⁻¹ (transcendental_inverse f hf)
    have h := (congrArg (fun s => q ∈ s) (infinityOverlap_range f hf)).mp ho
    change algebraMap F[X] (parameterChart f⁻¹ (transcendental_inverse f hf)) Polynomial.X ∉
      parameterValuationCenter f⁻¹ (transcendental_inverse f hf)
        p.valuation p.constants_nonneg hi.le at h
    apply h
    rw [mem_parameterValuationCenter_iff]
    have hmap : ((algebraMap F[X] (parameterChart f⁻¹ (transcendental_inverse f hf))
        Polynomial.X) : E) = f⁻¹ := by
      change algebraMap F[X] E Polynomial.X = f⁻¹
      rw [parameterPolynomialAlgebra_map, Polynomial.aeval_X]
    exact (congrArg (fun a : E => 0 < p.valuation a) hmap).mpr hi
  · intro hp
    rw [placePoint_eq_zero f hf p hp]
    exact ⟨_, rfl⟩

theorem placePoint_injective
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    Function.Injective (placePoint f hf) := by
  intro p q h
  have hreg : (0 ≤ p.valuation f) ↔ (0 ≤ q.valuation f) := by
    rw [← placePoint_mem_zero_iff f hf p, ← placePoint_mem_zero_iff f hf q, h]
  by_cases hp : 0 ≤ p.valuation f
  · have hq := hreg.mp hp
    rw [placePoint_eq_zero f hf p hp, placePoint_eq_zero f hf q hq] at h
    have hc := (zeroChartInclusion f hf).injective h
    exact regular_center_injective f hf p q hp hq (congrArg PrimeSpectrum.asIdeal hc)
  · have hq : ¬ 0 ≤ q.valuation f := fun hq => hp (hreg.mpr hq)
    have hip := (inverse_positive_of_not_regular p f (fun h => hf (by rw [h]; exact isAlgebraic_zero)) hp).le
    have hiq := (inverse_positive_of_not_regular q f (fun h => hf (by rw [h]; exact isAlgebraic_zero)) hq).le
    rw [placePoint_eq_infinity f hf p hip, placePoint_eq_infinity f hf q hiq] at h
    have hc := (infinityChartInclusion f hf).injective h
    let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    exact regular_center_injective f⁻¹ (transcendental_inverse f hf) p q hip hiq
      (congrArg PrimeSpectrum.asIdeal hc)

theorem exists_placePoint_eq
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (x : parameterCurve f hf) (hx : x ≠ genericPoint (parameterCurve f hf)) :
    ∃ p : NormalizedPlace F E, placePoint f hf p = x := by
  rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hq : q.asIdeal ≠ ⊥ := by
      intro h
      have heq : q = genericPoint (Spec (.of (parameterChart f hf))) := by
        rw [genericPoint_eq_bot_of_affine]
        exact PrimeSpectrum.ext h
      apply hx
      rw [heq]
      exact genericPoint_eq_of_isOpenImmersion (zeroChartInclusion f hf)
    let Q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf) :=
      ⟨q.asIdeal, q.isPrime, hq⟩
    let p := chartPlace f hf Q
    refine ⟨p, ?_⟩
    rw [placePoint_eq_zero f hf p (chartPlace_parameter_nonneg f hf Q)]
    congr 1
    apply PrimeSpectrum.ext
    exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
      (chartCenter_chartPlace f hf Q)
  · let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    have hq : q.asIdeal ≠ ⊥ := by
      intro h
      have heq : q = genericPoint
          (Spec (.of (parameterChart f⁻¹ (transcendental_inverse f hf)))) := by
        rw [genericPoint_eq_bot_of_affine]
        exact PrimeSpectrum.ext h
      apply hx
      rw [heq]
      exact genericPoint_eq_of_isOpenImmersion (infinityChartInclusion f hf)
    let Q : IsDedekindDomain.HeightOneSpectrum
        (parameterChart f⁻¹ (transcendental_inverse f hf)) := ⟨q.asIdeal, q.isPrime, hq⟩
    let p := chartPlace f⁻¹ (transcendental_inverse f hf) Q
    refine ⟨p, ?_⟩
    rw [placePoint_eq_infinity f hf p
      (chartPlace_parameter_nonneg f⁻¹ (transcendental_inverse f hf) Q)]
    congr 1
    apply PrimeSpectrum.ext
    exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
      (chartCenter_chartPlace f⁻¹ (transcendental_inverse f hf) Q)

def placesEquivNongenericPoints
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    NormalizedPlace F E ≃ {x : parameterCurve f hf // x ≠ genericPoint (parameterCurve f hf)} :=
  Equiv.ofBijective (fun p => ⟨placePoint f hf p, placePoint_ne_genericPoint f hf p⟩) ⟨
    fun _ _ h => placePoint_injective f hf (congrArg Subtype.val h),
    fun x => by
      obtain ⟨p, hp⟩ := exists_placePoint_eq f hf x.1 x.2
      exact ⟨p, Subtype.ext hp⟩⟩

def placesEquivClosedPoints
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    NormalizedPlace F E ≃ {x : parameterCurve f hf // IsClosed ({x} : Set (parameterCurve f hf))} :=
  (placesEquivNongenericPoints f hf).trans
    { toFun := fun x => ⟨x.1, (parameterCurve_isClosed_iff_ne_generic f hf x.1).mpr x.2⟩
      invFun := fun x => ⟨x.1, (parameterCurve_isClosed_iff_ne_generic f hf x.1).mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end PiExponent.CurveModelPlaces

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveModelLocalOrder ===
section
namespace OAI

noncomputable section
open scoped Polynomial nonZeroDivisors
namespace PiExponent.CurveModelLocalOrder
universe u
open CurveZeroPole CurveValuationCenter WeightedCurveDegree
open CurveNormalizationModel CurveModelPlaces
open AlgebraicGeometry CategoryTheory

def chartCenterLocalRingEquiv
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) (hp : 0 ≤ p.valuation f) :
    Localization.AtPrime (parameterValuationCenter f hf p.valuation p.constants_nonneg hp) ≃+*
      PlaceValuationRing.ring p := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let S := parameterChart f hf
  let q := parameterValuationCenter f hf p.valuation p.constants_nonneg hp
  let A := Localization.AtPrime q
  let := IsLocalization.localizationAlgebraOfSubmonoidLe A E
    q.primeCompl S⁰ q.primeCompl_le_nonZeroDivisors
  let := IsLocalization.localization_isScalarTower_of_submonoid_le A E
    q.primeCompl S⁰ q.primeCompl_le_nonZeroDivisors
  let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl A E
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S
    (parameterValuationCenter_ne_bot f hf p hp) A
  let φ := parameterCenterLocalHom f hf p.valuation p.constants_nonneg hp
  have he : p.valuation = CurveLocalOrder.fractionAddValuation A E :=
    valuation_eq_chartCenter f hf p hp
  apply RingEquiv.ofBijective φ
  constructor
  · intro a b hab
    apply IsFractionRing.injective A E
    have hh := congrArg (fun x : p.valuation.toValuation.valuationSubring => (x : E)) hab
    simpa only [φ, parameterCenterLocalHom_coe] using hh
  · intro x
    have hx : 0 ≤ CurveLocalOrder.fractionAddValuation A E (x : E) := by
      rw [← he]
      exact x.property
    obtain ⟨a, ha⟩ := (WeightedLocalLattice.exists_local_element_iff_nonnegative_order
      (A := A) (x : E)).mpr hx
    refine ⟨a, ?_⟩
    apply Subtype.ext
    exact (parameterCenterLocalHom_coe f hf p.valuation p.constants_nonneg hp a).trans ha

def chartCenterLocalAlgEquiv
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) (hp : 0 ≤ p.valuation f) :
    letI := ParameterResidueField.parameterChartConstants f hf
    Localization.AtPrime (parameterValuationCenter f hf p.valuation p.constants_nonneg hp) ≃ₐ[F]
      PlaceValuationRing.ring p := by
  let := ParameterResidueField.parameterChartConstants f hf
  refine { chartCenterLocalRingEquiv f hf p hp with commutes' := ?_ }
  intro c
  apply Subtype.ext
  change (parameterCenterLocalHom f hf p.valuation p.constants_nonneg hp
    (algebraMap F _ c) : E) = algebraMap F E c
  rw [IsScalarTower.algebraMap_apply F (parameterChart f hf)
    (Localization.AtPrime (parameterValuationCenter f hf p.valuation p.constants_nonneg hp))]
  rw [parameterCenterLocalHom_algebraMap]
  let := parameterPolynomialAlgebra f hf
  change (algebraMap F[X] E (Polynomial.C c)) = algebraMap F E c
  rw [parameterPolynomialAlgebra_map f hf, Polynomial.aeval_C]

def placePointStalkRingEquiv
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) :
    (parameterCurve f hf).presheaf.stalk (placePoint f hf p) ≃+*
      PlaceValuationRing.ring p := by
  by_cases hp : 0 ≤ p.valuation f
  · rw [placePoint_eq_zero f hf p hp]
    exact (zeroChartStalkIso f hf _).commRingCatIsoToRingEquiv.trans
      (chartCenterLocalRingEquiv f hf p hp)
  · letI : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    have hi := (inverse_positive_of_not_regular p f (fun h => hf (by rw [h]; exact isAlgebraic_zero)) hp).le
    rw [placePoint_eq_infinity f hf p hi]
    exact (infinityChartStalkIso f hf _).commRingCatIsoToRingEquiv.trans
      (chartCenterLocalRingEquiv f⁻¹ (transcendental_inverse f hf) p hi)

theorem addVal_ringEquiv
    {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (e : A ≃+* B) (a : A) :
    IsDiscreteValuationRing.addVal B (e a) = IsDiscreteValuationRing.addVal A a := by
  by_cases ha : a = 0
  · simp only [ha, map_zero, IsDiscreteValuationRing.addVal_zero]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_prime A
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ.irreducible
  rw [map_mul, map_pow, IsDiscreteValuationRing.addVal_def' u hπ.irreducible n]
  exact IsDiscreteValuationRing.addVal_def' (Units.map e.toMonoidHom u)
    (hπ.irreducible.map e) n

theorem placePointStalkRingEquiv_addVal
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E)
    (a : (parameterCurve f hf).presheaf.stalk (placePoint f hf p)) :
    letI := parameterCurve_stalkDVR f hf (placePoint f hf p) (placePoint_ne_genericPoint f hf p)
    IsDiscreteValuationRing.addVal (PlaceValuationRing.ring p)
      (placePointStalkRingEquiv f hf p a) =
    IsDiscreteValuationRing.addVal ((parameterCurve f hf).presheaf.stalk (placePoint f hf p)) a := by
  let := parameterCurve_stalkDVR f hf (placePoint f hf p) (placePoint_ne_genericPoint f hf p)
  exact addVal_ringEquiv (placePointStalkRingEquiv f hf p) a

theorem placePoint_valuation_stalk
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E)
    (a : (parameterCurve f hf).presheaf.stalk (placePoint f hf p)) :
    letI := parameterCurve_stalkDVR f hf (placePoint f hf p) (placePoint_ne_genericPoint f hf p)
    p.valuation ((placePointStalkRingEquiv f hf p a : PlaceValuationRing.ring p) : E) =
      CurveLocalOrder.enatToIntegerOrder
        (IsDiscreteValuationRing.addVal
          ((parameterCurve f hf).presheaf.stalk (placePoint f hf p)) a) := by
  let := parameterCurve_stalkDVR f hf (placePoint f hf p) (placePoint_ne_genericPoint f hf p)
  rw [PlaceValuationRing.valuation_eq_fractionAddValuation p]
  change CurveLocalOrder.fractionAddValuation (PlaceValuationRing.ring p) E
    (algebraMap (PlaceValuationRing.ring p) E (placePointStalkRingEquiv f hf p a)) = _
  rw [CurveLocalOrder.fractionAddValuation_algebraMap, CurveLocalOrder.localAddValuation_apply,
    placePointStalkRingEquiv_addVal]

theorem placePoint_valuation_eq_colength
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E)
    (a : (parameterCurve f hf).presheaf.stalk (placePoint f hf p)) (ha : a ≠ 0) :
    p.valuation ((placePointStalkRingEquiv f hf p a : PlaceValuationRing.ring p) : E) =
      CurveLocalOrder.enatToIntegerOrder
        (Module.length ((parameterCurve f hf).presheaf.stalk (placePoint f hf p))
          (((parameterCurve f hf).presheaf.stalk (placePoint f hf p)) ⧸ Ideal.span {a})) := by
  let := parameterCurve_stalkDVR f hf (placePoint f hf p) (placePoint_ne_genericPoint f hf p)
  simpa only [CurveLocalOrder.length_quotient_span_eq_addVal ha]
    using placePoint_valuation_stalk f hf p a

end PiExponent.CurveModelLocalOrder

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveProperImageDimension ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveProperImageDimension
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
universe u

theorem genericPoint_map {C Y : Scheme.{u}} [IsIntegral C] [IsIntegral Y]
    (f : C ⟶ Y) [IsDominant f] : f (genericPoint C) = genericPoint Y := by
  have h : IsGenericPoint (f (genericPoint C)) (Set.univ : Set Y) := by
    simpa only [Set.image_univ, f.denseRange.closure_range] using
      (genericPoint_spec C).image f.continuous
  exact h.eq (genericPoint_spec Y)

theorem target_nongeneric_isClosed {C Y : Scheme.{u}} [IsIntegral C] [IsIntegral Y]
    (f : C ⟶ Y) [IsProper f] [IsDominant f]
    (hdim : topologicalKrullDim C ≤ 1) (y : Y) (hy : y ≠ genericPoint Y) :
    IsClosed ({y} : Set Y) := by
  obtain ⟨c, rfl⟩ := f.surjective y
  have hc : c ≠ genericPoint C := by
    intro heq
    apply hy
    rw [heq, genericPoint_map f]
  simpa only [Set.image_singleton] using f.isClosedMap {c}
    (CurveMorphismFinite.isClosed_singleton_of_ne_genericPoint C hdim c hc)

theorem dimension_eq_one_of_proper_dominant {C Y : Scheme.{u}}
    [IsIntegral C] [IsIntegral Y] [Nontrivial Y]
    (f : C ⟶ Y) [IsProper f] [IsDominant f]
    (hdim : topologicalKrullDim C ≤ 1) : topologicalKrullDim Y = 1 := by
  let : PartialOrder Y := specializationOrder Y
  change Order.krullDim (IrreducibleCloseds Y) = 1
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  have hle := (Order.krullDim_le_one_iff_forall_isMin (α := Y)).mpr (by
    intro y hy z hzy
    have hclosed := target_nongeneric_isClosed f hdim y hy
    have hz : z ∈ closure ({y} : Set Y) := specializes_iff_mem_closure.mp hzy
    rw [hclosed.closure_eq] at hz
    exact (show z = y from hz).symm.le)
  have hge := (Order.one_le_krullDim_iff (α := Y)).mpr (by
    obtain ⟨y, hy⟩ := exists_ne (⊤ : Y)
    exact ⟨y, ⊤, lt_top_iff_ne_top.mpr hy⟩)
  exact le_antisymm hle hge

theorem image_dimension_eq_one {C X : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ X) [IsProper f] [IsIntegral f.image] [Nontrivial f.image]
    (hdim : topologicalKrullDim C = 1) : topologicalKrullDim f.image = 1 := by
  have : IsProper (f.toImage ≫ f.imageι) := by
    rw [Scheme.Hom.toImage_imageι]
    infer_instance
  let : IsProper f.toImage := IsProper.of_comp f.toImage f.imageι
  exact dimension_eq_one_of_proper_dominant f.toImage hdim.le

theorem image_nontrivial_of_nonconstant {C X : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ X) (hnonconstant : ¬ ∃ x : X, Set.range f ⊆ {x}) : Nontrivial f.image := by
  classical
  by_contra h
  let : Subsingleton f.image := not_nontrivial_iff_subsingleton.mp h
  apply hnonconstant
  refine ⟨f (genericPoint C), ?_⟩
  rintro _ ⟨c, rfl⟩
  change f c = f (genericPoint C)
  have hc : f.toImage c = f.toImage (genericPoint C) := Subsingleton.elim _ _
  have he := congrArg f.imageι hc
  simpa only [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι] using he

theorem image_dimension_eq_one_of_nonconstant {C X : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ X) [IsProper f] [IsIntegral f.image]
    (hdim : topologicalKrullDim C = 1)
    (hnonconstant : ¬ ∃ x : X, Set.range f ⊆ {x}) : topologicalKrullDim f.image = 1 := by
  let : Nontrivial f.image := image_nontrivial_of_nonconstant f hnonconstant
  exact image_dimension_eq_one f hdim

end PiExponent.CurveProperImageDimension

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveSectionDegree ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames

namespace PiExponent.CurveSectionDegree

variable {X : Scheme.{0}}

structure AffineFrameAt (L : LineBundle X) (x : X) where
  openSet : X.affineOpens
  mem : x ∈ openSet.1
  frame : L.sheaf.restrict openSet.1.ι ≅ O openSet.1.toScheme

 theorem nonempty_affineFrameAt (L : LineBundle X) (x : X) : Nonempty (AffineFrameAt L x) := by
  obtain ⟨V, hxV, ⟨eV⟩⟩ := L.locallyRankOne x
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hxV
  exact ⟨⟨⟨U,hU⟩, hxU, restrictOpenFrame hUV eV⟩⟩

def affineFrameAt (L : LineBundle X) (x : X) : AffineFrameAt L x :=
  Classical.choice (nonempty_affineFrameAt L x)

def coefficientGermAt (L : LineBundle X) (s : GlobalSections X L.sheaf) (x : X) :
    X.presheaf.stalk x :=
  SectionZeroStalk.sectionGerm L s (affineFrameAt L x).openSet
    (affineFrameAt L x).frame x (affineFrameAt L x).mem

theorem zeroPoint_ne_generic [IsIntegral X]
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0)
    (y : (SectionZeroIdeal.zeroIdeal L s).subscheme) :
    (SectionZeroIdeal.zeroIdeal L s).subschemeι y ≠ genericPoint X := by
  let I := SectionZeroIdeal.zeroIdeal L s
  intro hy
  have hg : genericPoint X ∈ (I.support : Set X) := by
    rw [← I.range_subschemeι]
    exact ⟨y,hy⟩
  have htop : (Set.univ : Set X) ⊆ I.support := by
    rw [← genericPoint_spec X]
    exact closure_minimal (Set.singleton_subset_iff.mpr hg) I.support.isClosed
  apply SectionZeroIdeal.zeroIdeal_ne_bot L s hs
  apply Scheme.IdealSheafData.support_eq_top_iff.mp
  exact TopologicalSpace.Closeds.ext (Set.Subset.antisymm (Set.subset_univ _) htop)

theorem euler_difference_eq_sum_zero_orders [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1)
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0)
    (hDVR : ∀ x : X, x ≠ genericPoint X → IsDiscreteValuationRing (X.presheaf.stalk x))
    (hfiniteO : ∀ n ≤ 1, letI := Module.compHom (cohomology (structureSheaf X) n) (baseScalars p)
      FiniteDimensional ℂ (cohomology (structureSheaf X) n))
    (hfiniteL : ∀ n ≤ 1, letI := Module.compHom (cohomology L.sheaf n) (baseScalars p)
      FiniteDimensional ℂ (cohomology L.sheaf n))
    [Subsingleton (cohomology (structureSheaf X) 2)] :
    letI : Finite (SectionZeroIdeal.zeroIdeal L s).subscheme :=
      finite_subscheme_of_curve p hd _ (SectionZeroIdeal.zeroIdeal_ne_bot L s hs)
    letI : Fintype (SectionZeroIdeal.zeroIdeal L s).subscheme := Fintype.ofFinite _
    eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) =
      ∑ y : (SectionZeroIdeal.zeroIdeal L s).subscheme,
        letI := hDVR _ (zeroPoint_ne_generic L s hs y)
        ((IsDiscreteValuationRing.addVal
          (X.presheaf.stalk ((SectionZeroIdeal.zeroIdeal L s).subschemeι y))
          (coefficientGermAt L s ((SectionZeroIdeal.zeroIdeal L s).subschemeι y))).toNat : ℤ) := by
  let I := SectionZeroIdeal.zeroIdeal L s
  have hI : I ≠ ⊥ := SectionZeroIdeal.zeroIdeal_ne_bot L s hs
  let : Finite I.subscheme := finite_subscheme_of_curve p hd I hI
  let : Fintype I.subscheme := Fintype.ofFinite _
  let : Mono s := L.mono_section s hs
  have heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : (L.pow 0).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ d : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map s ≫ d.hom))} := by
    intro x
    let F := affineFrameAt L x
    refine ⟨F.openSet, F.mem, Scheme.Modules.restrictUnitIso F.openSet.1.ι, F.frame, ?_⟩
    have h := SectionZeroIdeal.zeroIdeal_on_frame L s F.openSet F.frame
    simp only [coefficient, restrictSection] at h
    erw [Category.assoc] at h
    exact h
  let : Subsingleton (cohomology (L.pow 0).sheaf 2) := by
    change Subsingleton (cohomology (structureSheaf X) 2)
    infer_instance
  have hh := @CartierDegreeLength.cartier_euler_difference_eq_sum_local_lengths
    X inferInstance p inferInstance hd (L.pow 0) L s (L.mono_section s hs)
    I hI heq hfiniteO hfiniteL inferInstance
  refine hh.trans (Finset.sum_congr rfl fun y _ => ?_)
  let := hDVR _ (zeroPoint_ne_generic L s hs y)
  have h := SectionZeroStalk.zero_stalk_length_eq_order L s hs
    (affineFrameAt L (I.subschemeι y)).openSet
    (affineFrameAt L (I.subschemeι y)).frame y
    (affineFrameAt L (I.subschemeι y)).mem
  exact congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) h

end PiExponent.CurveSectionDegree

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveStalkGluing ===
section
namespace OAI

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace PiExponent.CurveStalkGluing

universe u

variable {X Y S : Scheme.{u}} [IsIntegral X]

theorem specMap_stalkFunctionField_fromSpecStalk (x : X) :
    Spec.map (CommRingCat.ofHom
      (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ X.fromSpecStalk x =
      X.fromSpecStalk (genericPoint X) := by
  change Spec.map (X.presheaf.stalkSpecializes
    ((genericPoint_spec X).specializes trivial)) ≫ X.fromSpecStalk x = _
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _

theorem isDominant_fromSpecFunctionField :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  constructor
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_univ_subset
  rw [← genericPoint_closure X]
  apply closure_mono
  rw [Set.singleton_subset_iff]
  exact ⟨IsLocalRing.closedPoint (X.presheaf.stalk (genericPoint X)), by simp⟩

theorem genericPoint_mem (U : X.Opens) (x : X) (hx : x ∈ U) :
    genericPoint X ∈ U :=
  (genericPoint_specializes x).mem_open U.isOpen hx

theorem specMap_stalkFunctionField_fromSpecStalkOfMem
    (U : X.Opens) (x : X) (hx : x ∈ U) :
    Spec.map (CommRingCat.ofHom
      (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
        U.fromSpecStalkOfMem x hx =
      U.fromSpecStalkOfMem (genericPoint X) (genericPoint_mem U x hx) := by
  apply (cancel_mono U.ι).mp
  simp only [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    specMap_stalkFunctionField_fromSpecStalk]

theorem overlap_eq (sX : X ⟶ S) (sY : Y ⟶ S) [IsSeparated sY]
    (η : Spec X.functionField ⟶ Y) (U V : X.Opens)
    (hU : genericPoint X ∈ U) (hV : genericPoint X ∈ V)
    (f : U.toScheme ⟶ Y) (g : V.toScheme ⟶ Y)
    (hf : f ≫ sY = U.ι ≫ sX) (hg : g ≫ sY = V.ι ≫ sX)
    (hfη : U.fromSpecStalkOfMem (genericPoint X) hU ≫ f = η)
    (hgη : V.fromSpecStalkOfMem (genericPoint X) hV ≫ g = η) :
    pullback.fst U.ι V.ι ≫ f = pullback.snd U.ι V.ι ≫ g := by
  let a := U.fromSpecStalkOfMem (genericPoint X) hU
  let b := V.fromSpecStalkOfMem (genericPoint X) hV
  have hab : a ≫ U.ι = b ≫ V.ι := by simp [a, b]
  let k : Spec X.functionField ⟶ pullback U.ι V.ι := pullback.lift a b hab
  let q : pullback U.ι V.ι ⟶ X := pullback.fst U.ι V.ι ≫ U.ι
  have hkq : k ≫ q = X.fromSpecStalk (genericPoint X) := by
    dsimp only [k, q]
    rw [← Category.assoc, pullback.lift_fst]
    exact Scheme.Opens.fromSpecStalkOfMem_ι U _ hU
  have : IsReduced (pullback U.ι V.ι) := isReduced_of_isOpenImmersion q
  have : IsDominant (k ≫ q) := by
    rw [hkq]
    exact isDominant_fromSpecFunctionField
  have : IsDominant k := IsDominant.of_comp_of_isOpenImmersion k q
  have hover : (pullback.fst U.ι V.ι ≫ f) ≫ sY =
      (pullback.snd U.ι V.ι ≫ g) ≫ sY := by
    rw [Category.assoc, hf, Category.assoc, hg]
    exact pullback.condition_assoc (f := U.ι) (g := V.ι) sX
  have hgeneric : k ≫ (pullback.fst U.ι V.ι ≫ f) =
      k ≫ (pullback.snd U.ι V.ι ≫ g) := by
    dsimp only [k]
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    exact hfη.trans hgη.symm
  exact ext_of_isDominant_of_isSeparated sY hover k hgeneric

theorem exists_morphism_of_stalk_maps
    (sX : X ⟶ S) (sY : Y ⟶ S) [LocallyOfFiniteType sY] [IsSeparated sY]
    (η : Spec X.functionField ⟶ Y)
    (H : ∀ x : X, ∃ φ : Spec (X.presheaf.stalk x) ⟶ Y,
      φ ≫ sY = X.fromSpecStalk x ≫ sX ∧
      Spec.map (CommRingCat.ofHom
        (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ φ = η) :
    ∃ g : X ⟶ Y, g ≫ sY = sX ∧ X.fromSpecStalk (genericPoint X) ≫ g = η := by
  classical
  choose φ hφover hφη using H
  have hspread (x : X) :=
    spread_out_of_isGermInjective' sX sY (φ x) (hφover x)
  choose U hx f hφ hf using hspread
  have hgen (x : X) : genericPoint X ∈ U x := genericPoint_mem (U x) x (hx x)
  have hfη (x : X) : (U x).fromSpecStalkOfMem (genericPoint X) (hgen x) ≫ f x = η := by
    rw [← specMap_stalkFunctionField_fromSpecStalkOfMem (U x) x (hx x),
      Category.assoc, ← hφ x]
    exact hφη x
  have hcover : IsOpenCover U := by
    change (⨆ x, U x) = ⊤
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  let 𝒰 := X.openCoverOfIsOpenCover U hcover
  have hcompat (x y : X) :
      pullback.fst (U x).ι (U y).ι ≫ f x =
        pullback.snd (U x).ι (U y).ι ≫ f y :=
    overlap_eq sX sY η (U x) (U y) (hgen x) (hgen y)
      (f x) (f y) (hf x) (hf y) (hfη x) (hfη y)
  let g : X ⟶ Y := 𝒰.glueMorphisms f hcompat
  have hg (x : X) : (U x).ι ≫ g = f x := 𝒰.ι_glueMorphisms f hcompat x
  refine ⟨g, ?_, ?_⟩
  · apply 𝒰.hom_ext
    intro x
    change X at x
    change (U x).ι ≫ g ≫ sY = (U x).ι ≫ sX
    rw [← Category.assoc, hg, hf]
  · let x : X := genericPoint X
    rw [← Scheme.Opens.fromSpecStalkOfMem_ι (U x) (genericPoint X) (hgen x),
      Category.assoc, hg]
    exact hfη x

end PiExponent.CurveStalkGluing

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.BirationalOpenIso ===
section
namespace OAI

noncomputable section
namespace PiExponent.BirationalOpenIso
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

theorem exists_open_iso_of_generic_inverse (f : Y ⟶ X)
    [LocallyOfFiniteType f] [IsSeparated f]
    (e : Y.functionField ≃+* X.functionField)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Y.fromSpecStalk (genericPoint Y) ≫ f = X.fromSpecStalk (genericPoint X)) :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ IsIso (f ∣_ U) := by
  let η : Spec X.functionField ⟶ Y :=
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Y.fromSpecStalk (genericPoint Y)
  have hηf : η ≫ f = X.fromSpecStalk (genericPoint X) ≫ 𝟙 X := by
    simpa only [η, Category.assoc, Category.comp_id] using! he
  obtain ⟨U, hU, g, hη, hg⟩ := spread_out_of_isGermInjective' (𝟙 X) f η hηf
  simp only [Category.comp_id] at hg
  let V : Y.Opens := f ⁻¹ᵁ U
  have hrange : Set.range g ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨g x, ?_⟩, rfl⟩
    change f (g x) ∈ U
    have hpoint := congrArg (fun k : U.toScheme ⟶ X => k x) hg
    change f (g x) = x.1 at hpoint
    rw [hpoint]
    exact x.2
  let s : U.toScheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι g hrange
  have hs : s ≫ V.ι = g := IsOpenImmersion.lift_fac _ _ _
  have hsr : s ≫ (f ∣_ U) = 𝟙 U.toScheme := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hs, hg, Category.id_comp]
  let : IsDominant (Y.fromSpecStalk (genericPoint Y)) :=
    CurveStalkGluing.isDominant_fromSpecFunctionField
  have hηdom : IsDominant η := by
    let : IsIso (CommRingCat.ofHom e.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
    dsimp only [η]
    infer_instance
  have : IsDominant (U.fromSpecStalkOfMem (genericPoint X) hU ≫ g) := by
    rw [← hη]
    exact hηdom
  have : IsDominant g := IsDominant.of_comp (U.fromSpecStalkOfMem (genericPoint X) hU) g
  have : IsDominant (s ≫ V.ι) := by rw [hs]; infer_instance
  have : IsDominant s := IsDominant.of_comp_of_isOpenImmersion s V.ι
  have hbase : ((f ∣_ U) ≫ s) ≫ (f ∣_ U) = (𝟙 V.toScheme) ≫ (f ∣_ U) := by
    rw [Category.assoc, hsr, Category.comp_id, Category.id_comp]
  have hdense : s ≫ ((f ∣_ U) ≫ s) = s ≫ 𝟙 V.toScheme := by
    rw [← Category.assoc, hsr, Category.id_comp, Category.comp_id]
  have hrs : (f ∣_ U) ≫ s = 𝟙 V.toScheme :=
    ext_of_isDominant_of_isSeparated (f ∣_ U) hbase s hdense
  exact ⟨U, hU, ⟨⟨s, hrs, hsr⟩⟩⟩

end PiExponent.BirationalOpenIso

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveCurveTwoAffine ===
section
namespace OAI

namespace PiExponent.ProjectiveCurveTwoAffine
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open PiExponentSeshadri.Projective PiExponentSeshadri.Geometry
noncomputable local instance inst_Geometry_ProjectiveCurveTwoAffine_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

variable {K σ : Type} [CommRing K] [Fintype σ]

def linearEquation (v : σ → K) : MvPolynomial σ K := ∑ i, C (v i) * X i

theorem linearEquation_homogeneous (v : σ → K) :
    linearEquation v ∈ PolyGrade K σ 1 :=
  IsHomogeneous.sum _ _ _ (fun _i _ => isHomogeneous_C_mul_X _ _)

def linearEquationLinear : (σ → K) →ₗ[K] MvPolynomial σ K where
  toFun := linearEquation
  map_add' v w := by simp [linearEquation, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp [linearEquation, Algebra.smul_def, Finset.mul_sum, mul_assoc]

theorem linearEquation_single_one [DecidableEq σ] (i : σ) :
    linearEquation (Pi.single i (1 : K)) = X i := by
  classical
  simp [linearEquation, Pi.single_apply, apply_ite, ite_mul]

theorem exists_hyperplane_avoiding {K σ ι : Type} [Field K] [Infinite K]
    [Fintype σ] [Finite ι] (x : ι → Proj (PolyGrade K σ)) :
    ∃ v : σ → K, ∀ i, x i ∈ Proj.basicOpen (PolyGrade K σ) (linearEquation v) := by
  classical
  let bad (i : ι) : Submodule K (σ → K) :=
    ((x i).asHomogeneousIdeal.toIdeal.restrictScalars K).comap
      (linearEquationLinear (K := K) (σ := σ))
  have hbad (i : ι) : bad i ≠ ⊤ := by
    intro h
    have hx : x i ∈ ⨆ j : σ, Proj.basicOpen (PolyGrade K σ) (X j) := by
      rw [standardChart_cover]
      trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    have hm : Pi.single j (1 : K) ∈ bad i := h ▸ Submodule.mem_top
    change linearEquation (Pi.single j (1 : K)) ∈ (x i).asHomogeneousIdeal at hm
    rw [linearEquation_single_one] at hm
    exact hj hm
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  exact ⟨v, hv⟩

theorem two_affine_cover_of_affine_projective_map
    {K σ : Type} [Field K] [Infinite K] [Fintype σ]
    {Y : Scheme.{0}} [IsIntegral Y] [NoetherianSpace Y]
    (j : Y ⟶ Proj (PolyGrade K σ)) [IsAffineHom j]
    (hd : topologicalKrullDim Y ≤ 1) :
    ∃ U V : Y.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  classical
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have hy : j y ∈ ⨆ i : σ, Proj.basicOpen (PolyGrade K σ) (X i) := by
    rw [standardChart_cover]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
  let U := j ⁻¹ᵁ Proj.basicOpen (PolyGrade K σ) (X i)
  have hU : IsAffineOpen U := (standardChart_isAffineOpen i).preimage j
  let Z : Set Y := (U : Set Y)ᶜ
  have hZ : Z.Finite := proper_closed_finite_of_dimension_one hd U.isOpen.isClosed_compl (by
    intro h
    have hyZ : y ∈ Z := h ▸ Set.mem_univ y
    exact hyZ hi)
  let : Finite Z := hZ.to_subtype
  obtain ⟨v, hv⟩ := exists_hyperplane_avoiding (fun z : Z => j z.val)
  let V := j ⁻¹ᵁ Proj.basicOpen (PolyGrade K σ) (linearEquation v)
  have hV : IsAffineOpen V :=
    (Proj.isAffineOpen_basicOpen _ _ (linearEquation_homogeneous v) (by decide)).preimage j
  refine ⟨U, V, hU, hV, top_unique ?_⟩
  intro z _
  by_cases hz : z ∈ U
  · exact Or.inl hz
  · exact Or.inr (hv ⟨z, hz⟩)

theorem two_affine_cover_of_closed_embedding
    {K σ : Type} [Field K] [Infinite K] [Fintype σ]
    {Y : Scheme.{0}} [IsIntegral Y] [IsNoetherian Y]
    (j : Y ⟶ Proj (PolyGrade K σ)) [IsClosedImmersion j]
    (hd : topologicalKrullDim Y ≤ 1) :
    ∃ U V : Y.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ :=
  two_affine_cover_of_affine_projective_map j hd

end
end PiExponent.ProjectiveCurveTwoAffine

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineProper ===
section
namespace OAI

noncomputable section
namespace PiExponent.ProjectiveLine

open CategoryTheory AlgebraicGeometry
noncomputable local instance inst_Geometry_ProjectiveLineProper_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u

abbrev projectiveLine (F : Type u) [CommRing F] : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule Bool F)

def constantsInDegreeZero (F : Type u) [CommRing F] :
    F →+* (MvPolynomial.homogeneousSubmodule Bool F 0) where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩
  map_one' := Subtype.ext MvPolynomial.C_1
  map_mul' a b := Subtype.ext (MvPolynomial.C_mul (a := a) (a' := b))
  map_zero' := Subtype.ext MvPolynomial.C_0
  map_add' a b := Subtype.ext (MvPolynomial.C_add (a := a) (a' := b))

theorem constantsInDegreeZero_bijective (F : Type u) [CommRing F] :
    Function.Bijective (constantsInDegreeZero F) := by
  constructor
  · intro a b h
    exact MvPolynomial.C_injective _ _ (congrArg Subtype.val h)
  · intro p
    have h : p.val.totalDegree = 0 :=
      (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr p.property
    refine ⟨p.val.coeff 0, ?_⟩
    apply Subtype.ext
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h).symm

def degreeZeroEquiv (F : Type u) [CommRing F] :
    F ≃+* (MvPolynomial.homogeneousSubmodule Bool F 0) :=
  RingEquiv.ofBijective (constantsInDegreeZero F) (constantsInDegreeZero_bijective F)

instance constantsInDegreeZero_isIso (F : Type u) [CommRing F] :
    IsIso (CommRingCat.ofHom (constantsInDegreeZero F)) :=
  (degreeZeroEquiv F).toCommRingCatIso.isIso_hom

def structureMap (F : Type u) [CommRing F] :
    projectiveLine F ⟶ Spec (CommRingCat.of F) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule Bool F) ≫
    Spec.map (CommRingCat.ofHom (constantsInDegreeZero F))

instance structureMap_isProper (F : Type u) [CommRing F] :
    IsProper (structureMap F) := by
  let A := MvPolynomial Bool F
  let 𝒜 := MvPolynomial.homogeneousSubmodule Bool F
  let : Algebra F (𝒜 0) := SetLike.GradeZero.instAlgebra 𝒜
  let : IsScalarTower F (𝒜 0) A := ⟨fun a b c => by
    change (a • (b : A)) * c = a • ((b : A) * c)
    exact smul_mul_assoc a (b : A) c⟩
  let : Algebra.FiniteType (𝒜 0) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType F (𝒜 0) A
  have hp : IsProper (Proj.toSpecZero 𝒜) := inferInstance
  have : IsIso (Spec.map (CommRingCat.ofHom (constantsInDegreeZero F))) := inferInstance
  unfold structureMap
  exact IsProper.stableUnderComposition.comp_mem _ _ hp inferInstance

end PiExponent.ProjectiveLine

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineCharts ===
section
namespace OAI

noncomputable section
namespace PiExponent.ProjectiveLine

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open PiExponentSeshadri.Projective
noncomputable local instance inst_Geometry_ProjectiveLineCharts_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable (F : Type u) [CommRing F]

instance boolChartVariablesUnique (i : Bool) : Unique (ChartVariables i) where
  default := ⟨!i, by cases i <;> decide⟩
  uniq j := by
    apply Subtype.ext
    rcases j with ⟨j, hj⟩
    cases i <;> cases j <;> simp_all

def lineEvaluation (i : Bool) : MvPolynomial Bool F →+* Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then 1 else Polynomial.X)

@[simp] theorem lineEvaluation_X (i j : Bool) :
    lineEvaluation F i (MvPolynomial.X j) = if j = i then 1 else Polynomial.X := by
  simp [lineEvaluation]

@[simp] theorem lineEvaluation_C (i : Bool) (r : F) :
    lineEvaluation F i (MvPolynomial.C r) = Polynomial.C r := by
  simp [lineEvaluation]

def chartRingEquiv (i : Bool) : PolyChart (R := F) i ≃+* Polynomial F :=
  (polynomialChartEquiv i).trans
    (MvPolynomial.uniqueAlgEquiv F (ChartVariables i)).toRingEquiv

lemma unique_dehomogenize (i : Bool) :
    (MvPolynomial.uniqueAlgEquiv F (ChartVariables i)).toRingHom.comp
      (dehomogenize (R := F) i) = lineEvaluation F i := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [dehomogenize, MvPolynomial.uniqueAlgEquiv_apply]
  · intro j
    by_cases h : j = i
    · subst j
      simp
    · simp [dehomogenize, h, MvPolynomial.uniqueAlgEquiv_apply]

lemma chartRingEquiv_eq_evalAway (i : Bool) :
    (chartRingEquiv F i).toRingHom =
      evalAway (𝒜 := PolyGrade F Bool) (lineEvaluation F i) (MvPolynomial.X i)
        (by simp) := by
  apply RingHom.ext
  intro x
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ (poly_X_mem (R := F) i) x
  change (MvPolynomial.uniqueAlgEquiv F (ChartVariables i))
    (chartToPoly i (Away.mk _ (poly_X_mem (R := F) i) n p hp)) = _
  rw [chartToPoly_mk]
  have h := RingHom.congr_fun (unique_dehomogenize F i) p
  change (MvPolynomial.uniqueAlgEquiv F (ChartVariables i)) (dehomogenize i p) = _ at h
  rw [h]
  symm
  simpa using evalAway_mk_clear (lineEvaluation F i) (poly_X_mem (R := F) i)
    (by simp) n p hp

def chartMap (i : Bool) : Spec (CommRingCat.of (Polynomial F)) ⟶ projectiveLine F :=
  Spec.map (CommRingCat.ofHom (chartRingEquiv F i).toRingHom) ≫
    Proj.awayι (PolyGrade F Bool) (MvPolynomial.X i) (poly_X_mem i) (by decide)

instance chartRingEquiv_isIso (i : Bool) :
    IsIso (CommRingCat.ofHom (chartRingEquiv F i).toRingHom) :=
  (chartRingEquiv F i).toCommRingCatIso.isIso_hom

instance chartMap_isOpenImmersion (i : Bool) : IsOpenImmersion (chartMap F i) := by
  unfold chartMap
  infer_instance

lemma chartMap_eq_fromUnitCoordinate (i : Bool) :
    chartMap F i = fromUnitCoordinate (𝒜 := PolyGrade F Bool)
      (lineEvaluation F i) (by decide) (poly_X_mem i) (by simp) := by
  unfold chartMap fromUnitCoordinate
  rw [chartRingEquiv_eq_evalAway]

@[simp] lemma chartMap_opensRange (i : Bool) :
    (chartMap F i).opensRange = Proj.basicOpen (PolyGrade F Bool) (MvPolynomial.X i) := by
  unfold chartMap
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

lemma chartMap_cover : (⨆ i : Bool, (chartMap F i).opensRange) = ⊤ := by
  simp only [chartMap_opensRange]
  exact standardChart_cover

lemma chartMap_preimage (i j : Bool) :
    chartMap F i ⁻¹ᵁ Proj.basicOpen (PolyGrade F Bool) (MvPolynomial.X j) =
      PrimeSpectrum.basicOpen (if j = i then (1 : Polynomial F) else Polynomial.X) := by
  rw [chartMap_eq_fromUnitCoordinate, fromUnitCoordinate_preimage _ (poly_X_mem i)
    (by simp) (by simp) (by decide) (poly_X_mem j), lineEvaluation_X]

lemma chartMap_preimage_other (i : Bool) :
    chartMap F i ⁻¹ᵁ (chartMap F (!i)).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial F) := by
  rw [chartMap_opensRange, chartMap_preimage]
  cases i <;> simp <;> rfl

lemma chartMap_structureMap (i : Bool) :
    chartMap F i ≫ structureMap F = Spec.map (CommRingCat.ofHom Polynomial.C) := by
  unfold chartMap structureMap
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change (chartRingEquiv F i) (chartConstants i r) = Polynomial.C r
  change (MvPolynomial.uniqueAlgEquiv F (ChartVariables i))
    (chartToPoly i (chartConstants i r)) = _
  simp [MvPolynomial.uniqueAlgEquiv_apply]

end PiExponent.ProjectiveLine

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineReciprocal ===
section
namespace OAI

noncomputable section
namespace PiExponent.ProjectiveLine

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open PiExponentSeshadri.Projective
noncomputable local instance inst_Geometry_ProjectiveLineReciprocal_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable (F : Type u) [CommRing F]

private def inverseCoordinateUnit : (LaurentPolynomial F)ˣ where
  val := LaurentPolynomial.T (-1)
  inv := LaurentPolynomial.T 1
  val_inv := by rw [← LaurentPolynomial.T_add]; norm_num
  inv_val := by rw [← LaurentPolynomial.T_add]; norm_num

private lemma zeroEvaluation_eq :
    (zeroPolynomialMap F).comp (lineEvaluation F false) =
      MvPolynomial.eval₂Hom LaurentPolynomial.C
        (fun j : Bool => if j = false then 1 else LaurentPolynomial.T 1) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [zeroPolynomialMap]
  · intro j
    cases j <;> simp [zeroPolynomialMap]

private lemma infinityEvaluation_eq :
    (infinityPolynomialMap F).comp (lineEvaluation F true) =
      MvPolynomial.eval₂Hom LaurentPolynomial.C
        (fun j : Bool => LaurentPolynomial.T (-1) *
          (if j = false then 1 else LaurentPolynomial.T 1)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, lineEvaluation_C, infinityPolynomialMap_C, MvPolynomial.eval₂Hom_C]
  · intro j
    simp only [RingHom.comp_apply, lineEvaluation_X, MvPolynomial.eval₂Hom_X']
    cases j with
    | false =>
      change infinityPolynomialMap F Polynomial.X = LaurentPolynomial.T (-1) * 1
      rw [infinityPolynomialMap_X, mul_one]
    | true =>
      change infinityPolynomialMap F 1 = LaurentPolynomial.T (-1) * LaurentPolynomial.T 1
      rw [map_one, ← LaurentPolynomial.T_add]
      norm_num

theorem reciprocalChart_compatibility :
    zeroChartOverlap F ≫ chartMap F false =
      infinityChartOverlap F ≫ chartMap F true := by
  unfold zeroChartOverlap infinityChartOverlap
  rw [chartMap_eq_fromUnitCoordinate, chartMap_eq_fromUnitCoordinate,
    fromUnitCoordinate_natural, fromUnitCoordinate_natural]
  let f := (zeroPolynomialMap F).comp (lineEvaluation F false)
  let g := (infinityPolynomialMap F).comp (lineEvaluation F true)
  have hf : IsUnit (f (MvPolynomial.X false)) := by simp [f, zeroPolynomialMap]
  have hg : IsUnit (g (MvPolynomial.X false)) := by
    simpa [g, infinityPolynomialMap] using LaurentPolynomial.isUnit_T (R := F) (-1)
  have hg' : IsUnit (g (MvPolynomial.X true)) := by simp [g, infinityPolynomialMap]
  have H : ∀ n p, p ∈ PolyGrade F Bool n →
      g p = (inverseCoordinateUnit F : LaurentPolynomial F) ^ n * f p := by
    intro n p hp
    change ((infinityPolynomialMap F).comp (lineEvaluation F true)) p = _
    rw [infinityEvaluation_eq]
    change MvPolynomial.eval₂ _ _ p = _
    rw [homogeneous_eval₂_scale hp]
    congr 1
    exact (RingHom.congr_fun (zeroEvaluation_eq F) p).symm
  exact (fromUnitCoordinate_scale (𝒜 := PolyGrade F Bool) f (by decide)
    (poly_X_mem false) hf g hg (inverseCoordinateUnit F) H).trans
      (fromUnitCoordinate_eq (𝒜 := PolyGrade F Bool) g (by decide) (by decide)
        (poly_X_mem false) (poly_X_mem true) hg hg')

theorem reciprocalChart_isPullback :
    CategoryTheory.IsPullback (infinityChartOverlap F) (zeroChartOverlap F)
      (chartMap F true) (chartMap F false) := by
  apply IsOpenImmersion.isPullback
  · exact reciprocalChart_compatibility F
  · rw [← show (!false) = true from rfl, chartMap_preimage_other,
      zeroChartOverlap_opensRange]

def affineChartCover : (projectiveLine F).OpenCover where
  I₀ := Bool
  X _ := Spec (CommRingCat.of (Polynomial F))
  f := chartMap F
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i => inferInstance⟩
    intro x
    have hx : x ∈ (⨆ i : Bool, (chartMap F i).opensRange) := by
      rw [chartMap_cover]
      trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hx with ⟨i, hi⟩
    exact ⟨i, hi⟩

end PiExponent.ProjectiveLine

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationProper ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open scoped Polynomial
open AlgebraicGeometry CategoryTheory
open PiExponent.CurveZeroPole
universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)

def parameterOverlapProjection : Spec (.of (parameterLaurentChart f hf)) ⟶
    Spec (.of (LaurentPolynomial F)) :=
  letI := parameterLaurentAlgebra f hf
  Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial F) (parameterLaurentChart f hf)))

theorem zeroOverlap_projection :
    zeroOverlap f hf ≫ parameterChartProjection f hf =
      parameterOverlapProjection f hf ≫ ProjectiveLine.zeroChartOverlap F := by
  let := parameterPolynomialAlgebra f hf
  let := parameterLaurentAlgebra f hf
  let := parameterLaurent_scalarTower f hf
  unfold zeroOverlap parameterChartProjection parameterOverlapProjection
    ProjectiveLine.zeroChartOverlap
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  apply Subtype.ext
  exact IsScalarTower.algebraMap_apply F[X] (LaurentPolynomial F) E p

theorem zeroOverlap_projection_assoc {Z : Scheme.{u}}
    (h : Spec (CommRingCat.of F[X]) ⟶ Z) :
    zeroOverlap f hf ≫ parameterChartProjection f hf ≫ h =
      parameterOverlapProjection f hf ≫ ProjectiveLine.zeroChartOverlap F ≫ h := by
  rw [← Category.assoc, zeroOverlap_projection, Category.assoc]

theorem infinityOverlap_projection :
    infinityOverlap f hf ≫ parameterChartProjection f⁻¹ (transcendental_inverse f hf) =
      parameterOverlapProjection f hf ≫ ProjectiveLine.infinityChartOverlap F := by
  let := parameterPolynomialAlgebra f⁻¹ (transcendental_inverse f hf)
  let := parameterLaurentAlgebra f hf
  unfold infinityOverlap parameterChartProjection parameterOverlapProjection
    ProjectiveLine.infinityChartOverlap
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    apply Subtype.ext
    change algebraMap F[X] E (Polynomial.C c) =
      parameterLaurentMap f hf (ProjectiveLine.infinityPolynomialMap F (Polynomial.C c))
    rw [parameterPolynomialAlgebra_map]
    simp [parameterLaurentMap, LaurentPolynomial.eval₂_C]
  · apply Subtype.ext
    change algebraMap F[X] E Polynomial.X =
      parameterLaurentMap f hf (ProjectiveLine.infinityPolynomialMap F Polynomial.X)
    rw [parameterPolynomialAlgebra_map]
    simp

theorem infinityOverlap_projection_assoc {Z : Scheme.{u}}
    (h : Spec (CommRingCat.of F[X]) ⟶ Z) :
    infinityOverlap f hf ≫ parameterChartProjection f⁻¹ (transcendental_inverse f hf) ≫ h =
      parameterOverlapProjection f hf ≫ ProjectiveLine.infinityChartOverlap F ≫ h := by
  rw [← Category.assoc, infinityOverlap_projection, Category.assoc]

def parameterCurveProjection : parameterCurve f hf ⟶ ProjectiveLine.projectiveLine F :=
  Limits.pushout.desc
    (parameterChartProjection f hf ≫ ProjectiveLine.chartMap F false)
    (parameterChartProjection f⁻¹ (transcendental_inverse f hf) ≫
      ProjectiveLine.chartMap F true) (by
      rw [zeroOverlap_projection_assoc, infinityOverlap_projection_assoc]
      rw [ProjectiveLine.reciprocalChart_compatibility])

theorem zeroChart_projection :
    zeroChartInclusion f hf ≫ parameterCurveProjection f hf =
      parameterChartProjection f hf ≫ ProjectiveLine.chartMap F false :=
  Limits.pushout.inl_desc _ _ _

theorem zeroChart_projection_assoc {Z : Scheme.{u}}
    (h : ProjectiveLine.projectiveLine F ⟶ Z) :
    zeroChartInclusion f hf ≫ parameterCurveProjection f hf ≫ h =
      parameterChartProjection f hf ≫ ProjectiveLine.chartMap F false ≫ h := by
  rw [← Category.assoc, zeroChart_projection, Category.assoc]

theorem infinityChart_projection :
    infinityChartInclusion f hf ≫ parameterCurveProjection f hf =
      parameterChartProjection f⁻¹ (transcendental_inverse f hf) ≫
        ProjectiveLine.chartMap F true :=
  Limits.pushout.inr_desc _ _ _

theorem parameterCurveProjection_preimage_zero :
    parameterCurveProjection f hf ⁻¹ᵁ (ProjectiveLine.chartMap F false).opensRange =
      (zeroChartInclusion f hf).opensRange := by
  ext x
  rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · change parameterCurveProjection f hf (zeroChartInclusion f hf q) ∈
      (ProjectiveLine.chartMap F false).opensRange ↔
        zeroChartInclusion f hf q ∈ Set.range (zeroChartInclusion f hf)
    rw [← Scheme.Hom.comp_apply, zeroChart_projection, Scheme.Hom.comp_apply]
    exact iff_of_true ⟨_, rfl⟩ ⟨q, rfl⟩
  · change parameterCurveProjection f hf (infinityChartInclusion f hf q) ∈
      (ProjectiveLine.chartMap F false).opensRange ↔
        infinityChartInclusion f hf q ∈ Set.range (zeroChartInclusion f hf)
    rw [← Scheme.Hom.comp_apply, infinityChart_projection, Scheme.Hom.comp_apply,
      infinityChart_mem_zero_iff]
    change parameterChartProjection f⁻¹ (transcendental_inverse f hf) q ∈
      (ProjectiveLine.chartMap F true ⁻¹ᵁ (ProjectiveLine.chartMap F (!true)).opensRange) ↔ _
    rw [ProjectiveLine.chartMap_preimage_other]
    let := parameterPolynomialAlgebra f⁻¹ (transcendental_inverse f hf)
    change q ∈ PrimeSpectrum.basicOpen
      (algebraMap F[X] (parameterChart f⁻¹ (transcendental_inverse f hf)) Polynomial.X) ↔ _
    rw [infinityOverlap_range]
    rfl

theorem parameterCurveProjection_preimage_infinity :
    parameterCurveProjection f hf ⁻¹ᵁ (ProjectiveLine.chartMap F true).opensRange =
      (infinityChartInclusion f hf).opensRange := by
  ext x
  rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · change parameterCurveProjection f hf (zeroChartInclusion f hf q) ∈
      (ProjectiveLine.chartMap F true).opensRange ↔
        zeroChartInclusion f hf q ∈ Set.range (infinityChartInclusion f hf)
    rw [← Scheme.Hom.comp_apply, zeroChart_projection, Scheme.Hom.comp_apply,
      zeroChart_mem_infinity_iff]
    change parameterChartProjection f hf q ∈
      (ProjectiveLine.chartMap F false ⁻¹ᵁ (ProjectiveLine.chartMap F (!false)).opensRange) ↔ _
    rw [ProjectiveLine.chartMap_preimage_other]
    let := parameterPolynomialAlgebra f hf
    change q ∈ PrimeSpectrum.basicOpen
      (algebraMap F[X] (parameterChart f hf) Polynomial.X) ↔ _
    rw [zeroOverlap_range]
    rfl
  · change parameterCurveProjection f hf (infinityChartInclusion f hf q) ∈
      (ProjectiveLine.chartMap F true).opensRange ↔
        infinityChartInclusion f hf q ∈ Set.range (infinityChartInclusion f hf)
    rw [← Scheme.Hom.comp_apply, infinityChart_projection, Scheme.Hom.comp_apply]
    exact iff_of_true ⟨_, rfl⟩ ⟨q, rfl⟩

theorem zeroChartProjection_isPullback :
    IsPullback (zeroChartInclusion f hf) (parameterChartProjection f hf)
      (parameterCurveProjection f hf) (ProjectiveLine.chartMap F false) :=
  (IsOpenImmersion.isPullback _ _ _ _ (zeroChart_projection f hf)
    (parameterCurveProjection_preimage_zero f hf)).flip

theorem infinityChartProjection_isPullback :
    IsPullback (infinityChartInclusion f hf)
      (parameterChartProjection f⁻¹ (transcendental_inverse f hf))
      (parameterCurveProjection f hf) (ProjectiveLine.chartMap F true) :=
  (IsOpenImmersion.isPullback _ _ _ _ (infinityChart_projection f hf)
    (parameterCurveProjection_preimage_infinity f hf)).flip

instance parameterCurveProjection_isFinite [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    IsFinite (parameterCurveProjection f hf) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  let hAffine := AlgebraicGeometry.IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop.{u}
  let : IsZariskiLocalAtTarget (@AlgebraicGeometry.IsFinite.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ hAffine
  apply IsZariskiLocalAtTarget.of_openCover (P := @AlgebraicGeometry.IsFinite.{u})
    (ProjectiveLine.affineChartCover F)
  intro i
  cases i
  · change IsFinite (Limits.pullback.snd (parameterCurveProjection f hf)
      (ProjectiveLine.chartMap F false))
    rw [← (zeroChartProjection_isPullback f hf).isoPullback_inv_snd]
    infer_instance
  · change IsFinite (Limits.pullback.snd (parameterCurveProjection f hf)
      (ProjectiveLine.chartMap F true))
    rw [← (infinityChartProjection_isPullback f hf).isoPullback_inv_snd]
    infer_instance

def parameterCurveStructureMap : parameterCurve f hf ⟶ Spec (.of F) :=
  parameterCurveProjection f hf ≫ ProjectiveLine.structureMap F

instance parameterCurveStructureMap_isProper [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    IsProper (parameterCurveStructureMap f hf) := by
  unfold parameterCurveStructureMap
  infer_instance

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.CurveNormalizationCohomology ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponent.CurveZeroPole
open PiExponentSeshadri.Geometry

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)
variable [CharZero F] [FiniteDimensional (IntermediateField.adjoin F {f}) E]

local instance : HasExt.{1} (parameterCurve f hf).Modules := HasExt.standard _

private def parameterCurveUnit : (parameterCurve f hf).Modules :=
  SheafOfModules.unit (parameterCurve f hf).ringCatSheaf

instance parameterCurve_isSeparated : (parameterCurve f hf).IsSeparated := by
  rw [Scheme.isSeparated_iff]
  rw [← terminal.comp_from (parameterCurveStructureMap f hf)]
  infer_instance

def parameterCurveAffineOpens (i : Fin 2) : (parameterCurve f hf).Opens :=
  if i = 0 then (zeroChartInclusion f hf).opensRange
  else (infinityChartInclusion f hf).opensRange

omit [CharZero F] [FiniteDimensional (IntermediateField.adjoin F {f}) E] in
theorem parameterCurveAffineOpens_affine (i : Fin 2) :
    IsAffineOpen (parameterCurveAffineOpens f hf i) := by
  unfold parameterCurveAffineOpens
  split <;> exact isAffineOpen_opensRange _

omit [CharZero F] [FiniteDimensional (IntermediateField.adjoin F {f}) E] in
theorem parameterCurveAffineOpens_cover :
    (⨆ i, parameterCurveAffineOpens f hf i) = ⊤ := by
  apply top_le_iff.mp
  intro x _
  rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · apply TopologicalSpace.Opens.mem_iSup.mpr
    exact ⟨0, by simp [parameterCurveAffineOpens, Scheme.Hom.mem_opensRange]⟩
  · apply TopologicalSpace.Opens.mem_iSup.mpr
    exact ⟨1, by simp [parameterCurveAffineOpens, Scheme.Hom.mem_opensRange]⟩

theorem parameterCurve_ext_zero
    (M : (parameterCurve f hf).Modules) [M.IsQuasicoherent]
    (q : ℕ) (hq : 2 ≤ q)
    (x : Ext.{1} (C := (parameterCurve f hf).Modules)
      (parameterCurveUnit f hf) M q) : x = 0 := by
  exact PiExponent.SerreVanishing.ext_eq_zero_of_affine_cover 2 (by omega)
    (parameterCurveAffineOpens f hf) (parameterCurveAffineOpens_affine f hf)
    (parameterCurveAffineOpens_cover f hf) M q hq x

theorem parameterCurve_lineBundle_ext_zero
    (L : LineBundle (parameterCurve f hf)) (q : ℕ) (hq : 2 ≤ q)
    (x : Ext.{1} (C := (parameterCurve f hf).Modules)
      (parameterCurveUnit f hf) L.sheaf q) :
    x = 0 := by
  let : L.sheaf.IsFinitePresentation :=
    PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  let : L.sheaf.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.sheaf).choose.isQuasicoherent
  exact parameterCurve_ext_zero f hf L.sheaf q hq x

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveModelGenericPoint ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open CategoryTheory AlgebraicGeometry
open scoped Polynomial
open PiExponent.CurveZeroPole
universe u

private theorem eqToHom_fromSpecStalk (X : Scheme.{u}) {x y : X} (h : x = y) :
    Spec.map (eqToHom (congrArg (fun z => X.presheaf.stalk z) h)) ≫
      X.fromSpecStalk x = X.fromSpecStalk y := by
  subst y
  simp

theorem functionFieldRestriction_fromSpecStalk {U X : Scheme.{u}}
    [IsIntegral U] [IsIntegral X] (i : U ⟶ X) [IsOpenImmersion i] :
    Spec.map (functionFieldRestriction i) ≫ X.fromSpecStalk (genericPoint X) =
      U.fromSpecStalk (genericPoint U) ≫ i := by
  unfold functionFieldRestriction
  rw [Spec.map_comp, Category.assoc,
    eqToHom_fromSpecStalk X (genericPoint_eq_of_isOpenImmersion i).symm]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk i

theorem affineFunctionFieldEquiv_fromSpecStalk
    (A E : Type u) [CommRing A] [IsDomain A] [Field E]
    [Algebra A E] [IsFractionRing A E] :
    Spec.map (CommRingCat.ofHom (affineFunctionFieldEquiv A E).toRingHom) ≫
      (Spec (.of A)).fromSpecStalk (genericPoint (Spec (.of A))) =
      Spec.map (CommRingCat.ofHom (algebraMap A E)) := by
  erw [Spec.fromSpecStalk_eq', ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact affineFunctionFieldEquiv_toStalk A E

private theorem affineRestriction_fromSpecStalk
    (A E : Type u) [CommRing A] [IsDomain A] [Field E]
    [Algebra A E] [IsFractionRing A E] {X : Scheme.{u}} [IsIntegral X]
    (i : Spec (.of A) ⟶ X) [IsOpenImmersion i] :
    Spec.map (functionFieldRestriction i ≫
      CommRingCat.ofHom (affineFunctionFieldEquiv A E).toRingHom) ≫
      X.fromSpecStalk (genericPoint X) =
      Spec.map (CommRingCat.ofHom (algebraMap A E)) ≫ i := by
  let e := Spec.map (CommRingCat.ofHom (affineFunctionFieldEquiv A E).toRingHom)
  let r := Spec.map (functionFieldRestriction i)
  let q := X.fromSpecStalk (genericPoint X)
  have hmap := congrArg (fun k => k ≫ q)
    (Spec.map_comp (functionFieldRestriction i)
      (CommRingCat.ofHom (affineFunctionFieldEquiv A E).toRingHom))
  have hrestrict := congrArg (fun k => e ≫ k) (functionFieldRestriction_fromSpecStalk i)
  have haffine := congrArg (fun k => k ≫ i) (affineFunctionFieldEquiv_fromSpecStalk A E)
  have hassoc := Category.assoc e
    ((Spec (.of A)).fromSpecStalk (genericPoint (Spec (.of A)))) i
  exact hmap.trans ((Category.assoc e r q).trans
    (hrestrict.trans (hassoc.symm.trans haffine)))

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)

def parameterChartConstantMap : F →+* parameterChart f hf :=
  letI := parameterPolynomialAlgebra f hf
  (algebraMap F[X] (parameterChart f hf)).comp Polynomial.C

theorem parameterChartConstantMap_toField :
    (algebraMap (parameterChart f hf) E).comp (parameterChartConstantMap f hf) =
      algebraMap F E := by
  let := parameterPolynomialAlgebra f hf
  apply RingHom.ext
  intro c
  change algebraMap F[X] E (Polynomial.C c) = algebraMap F E c
  rw [parameterPolynomialAlgebra_map]
  simp

theorem zeroChart_structureMap :
    zeroChartInclusion f hf ≫ parameterCurveStructureMap f hf =
      Spec.map (CommRingCat.ofHom (parameterChartConstantMap f hf)) := by
  unfold parameterCurveStructureMap
  rw [zeroChart_projection_assoc, ProjectiveLine.chartMap_structureMap,
    parameterChartProjection, ← Spec.map_comp]
  rfl

variable [FiniteDimensional (IntermediateField.adjoin F {f}) E]

def parameterCurveGenericPoint : Spec (.of E) ⟶ parameterCurve f hf :=
  Spec.map (CommRingCat.ofHom (parameterCurveFunctionFieldEquiv f hf).toRingHom) ≫
    (parameterCurve f hf).fromSpecStalk (genericPoint (parameterCurve f hf))

theorem parameterCurveGenericPoint_eq_zeroChart :
    parameterCurveGenericPoint f hf =
      Spec.map (CommRingCat.ofHom (algebraMap (parameterChart f hf) E)) ≫
        zeroChartInclusion f hf := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  change Spec.map (functionFieldRestriction (zeroChartInclusion f hf) ≫
      CommRingCat.ofHom (affineFunctionFieldEquiv (parameterChart f hf) E).toRingHom) ≫
      (parameterCurve f hf).fromSpecStalk (genericPoint (parameterCurve f hf)) = _
  exact affineRestriction_fromSpecStalk (parameterChart f hf) E (zeroChartInclusion f hf)

theorem parameterCurveGenericPoint_over_base :
    parameterCurveGenericPoint f hf ≫ parameterCurveStructureMap f hf =
      Spec.map (CommRingCat.ofHom (algebraMap F E)) := by
  rw [parameterCurveGenericPoint_eq_zeroChart, Category.assoc,
    zeroChart_structureMap, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact parameterChartConstantMap_toField f hf

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveGlobalMonomial ===
section
namespace OAI

noncomputable section
universe u
namespace PiExponent.CurveGlobalMonomial
open AlgebraicGeometry CategoryTheory
open CurveNormalizationModel CurveProperExtension CurveMonomialMap WeightedCompactification

theorem exists_extension
    {X Y S : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY]
    (hDVR : ∀ x : X, x ≠ genericPoint X → IsDiscreteValuationRing (X.presheaf.stalk x))
    (η : Spec X.functionField ⟶ Y)
    (hη : η ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX) :
    ∃ g : X ⟶ Y, g ≫ sY = sX ∧ X.fromSpecStalk (genericPoint X) ≫ g = η :=
  CurveStalkGluing.exists_morphism_of_stalk_maps sX sY η
    (exists_stalk_map sX sY hDVR η hη)

theorem exists_parameterCurve_extension
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (CommRingCat.of F)) [IsProper sY]
    (ηE : Spec (CommRingCat.of E) ⟶ Y)
    (hηE : ηE ≫ sY = Spec.map (CommRingCat.ofHom (algebraMap F E))) :
    ∃ g : parameterCurve f hf ⟶ Y,
      g ≫ sY = parameterCurveStructureMap f hf ∧ parameterCurveGenericPoint f hf ≫ g = ηE := by
  let e := parameterCurveFunctionFieldEquiv f hf
  let eSpec : Spec (CommRingCat.of E) ≅ Spec (parameterCurve f hf).functionField :=
    Scheme.Spec.mapIso e.toCommRingCatIso.op
  let η := eSpec.inv ≫ ηE
  have hη : η ≫ sY = (parameterCurve f hf).fromSpecStalk
      (genericPoint (parameterCurve f hf)) ≫ parameterCurveStructureMap f hf := by
    apply (cancel_epi eSpec.hom).mp
    change eSpec.hom ≫ (eSpec.inv ≫ ηE) ≫ sY = _
    rw [← Category.assoc, eSpec.hom_inv_id_assoc, hηE]
    exact (parameterCurveGenericPoint_over_base f hf).symm
  obtain ⟨g, hbase, hgeneric⟩ := exists_extension (parameterCurveStructureMap f hf) sY
    (parameterCurve_stalkDVR f hf) η hη
  refine ⟨g, hbase, ?_⟩
  change (eSpec.hom ≫ (parameterCurve f hf).fromSpecStalk
    (genericPoint (parameterCurve f hf))) ≫ g = ηE
  rw [Category.assoc, hgeneric]
  exact eSpec.hom_inv_id_assoc ηE

theorem exists_globalMonomialMap
    {F E ι σ : Type u} [Field F] [CharZero F] [Field E] [Algebra F E] [Finite σ]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (x : ι → E) :
    ∃ g : parameterCurve f hf ⟶ Proj (imageGrade (R := F) a),
      g ≫ projection a = parameterCurveStructureMap f hf ∧
      parameterCurveGenericPoint f hf ≫ g = genericMonomialMap a z hz coordinate hcoordinate x :=
  exists_parameterCurve_extension f hf (projection a)
    (genericMonomialMap a z hz coordinate hcoordinate x)
    (genericMonomialMap_over_base a z hz coordinate hcoordinate x)

end PiExponent.CurveGlobalMonomial

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveModelInfinityGenericPoint ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open CategoryTheory AlgebraicGeometry PiExponent.CurveZeroPole
universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)
variable [FiniteDimensional (IntermediateField.adjoin F {f}) E]

theorem parameterCurveGenericPoint_eq_infinityChart :
    parameterCurveGenericPoint f hf =
      Spec.map (CommRingCat.ofHom
        (algebraMap (parameterChart f⁻¹ (transcendental_inverse f hf)) E)) ≫
        infinityChartInclusion f hf := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  let := parameterChartFractionRing f⁻¹ (transcendental_inverse f hf)
  unfold parameterCurveGenericPoint
  rw [parameterCurveFunctionFieldEquiv_eq_infinity]
  change Spec.map (functionFieldRestriction (infinityChartInclusion f hf) ≫
      CommRingCat.ofHom
        (affineFunctionFieldEquiv (parameterChart f⁻¹ (transcendental_inverse f hf)) E).toRingHom) ≫
      (parameterCurve f hf).fromSpecStalk (genericPoint (parameterCurve f hf)) = _
  let i := infinityChartInclusion f hf
  let e := Spec.map (CommRingCat.ofHom
    (affineFunctionFieldEquiv (parameterChart f⁻¹ (transcendental_inverse f hf)) E).toRingHom)
  let r := Spec.map (functionFieldRestriction i)
  let q := (parameterCurve f hf).fromSpecStalk (genericPoint (parameterCurve f hf))
  have hmap := congrArg (fun k => k ≫ q)
    (Spec.map_comp (functionFieldRestriction i) (CommRingCat.ofHom
      (affineFunctionFieldEquiv (parameterChart f⁻¹ (transcendental_inverse f hf)) E).toRingHom))
  have hrestrict := congrArg (fun k => e ≫ k) (functionFieldRestriction_fromSpecStalk i)
  have haffine := congrArg (fun k => k ≫ i)
    (affineFunctionFieldEquiv_fromSpecStalk (parameterChart f⁻¹ (transcendental_inverse f hf)) E)
  have hassoc := Category.assoc e
    ((Spec (.of (parameterChart f⁻¹ (transcendental_inverse f hf)))).fromSpecStalk
      (genericPoint (Spec (.of (parameterChart f⁻¹ (transcendental_inverse f hf)))))) i
  exact hmap.trans ((Category.assoc e r q).trans
    (hrestrict.trans (hassoc.symm.trans haffine)))

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationMorphism ===
section
namespace OAI

noncomputable section
universe u
namespace PiExponent.CurveNormalizationMorphism
open AlgebraicGeometry CategoryTheory
open CurveNormalizationModel

abbrev structureFieldAlgebra
    {F : Type u} [Field F] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of F)) : Algebra F X.functionField :=
  (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p)).hom.toAlgebra

theorem genericPoint_over_structure
    {F : Type u} [Field F] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of F)) :
    letI := structureFieldAlgebra p
    X.fromSpecStalk (genericPoint X) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap F X.functionField)) := by
  let := structureFieldAlgebra p
  exact (Spec.map_preimage _).symm

theorem genericPoint_over_section_coefficients
    {F : Type u} [Field F] {X : Scheme.{u}} [IsIntegral X]
    [Algebra F Γ(X, ⊤)] :
    letI := CurveGeometricFunctionField.intrinsicFunctionFieldAlgebra F X
    X.fromSpecStalk (genericPoint X) ≫
      (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap F Γ(X, ⊤)))) =
        Spec.map (CommRingCat.ofHom (algebraMap F X.functionField)) := by
  let := CurveGeometricFunctionField.intrinsicFunctionFieldAlgebra F X
  rw [← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp]
  rfl

theorem isDominant_of_generic_identity
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (g : Y ⟶ X) (e : Y.functionField ≃+* X.functionField)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Y.fromSpecStalk (genericPoint Y) ≫ g = X.fromSpecStalk (genericPoint X)) :
    IsDominant g := by
  have : IsDominant ((Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Y.fromSpecStalk (genericPoint Y)) ≫ g) := by
    rw [Category.assoc, he]
    exact CurveStalkGluing.isDominant_fromSpecFunctionField
  exact IsDominant.of_comp (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Y.fromSpecStalk (genericPoint Y)) g

theorem nontrivial_of_dimension_one (X : Scheme.{u})
    (hdim : topologicalKrullDim X = 1) : Nontrivial X := by
  classical
  by_contra h
  have : Subsingleton X := not_nontrivial_iff_subsingleton.mp h
  have hzero := topologicalKrullDim_zero_of_discreteTopology X
  rw [hdim] at hzero
  norm_num at hzero

theorem exists_model_morphism
    {F : Type u} [Field F] [CharZero F]
    {X : Scheme.{u}} [IsIntegral X] [Algebra F X.functionField]
    (p : X ⟶ Spec (CommRingCat.of F)) [IsProper p]
    (hp : X.fromSpecStalk (genericPoint X) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap F X.functionField)))
    (f : X.functionField) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) X.functionField] :
    ∃ g : parameterCurve f hf ⟶ X,
      g ≫ p = parameterCurveStructureMap f hf ∧
      parameterCurveGenericPoint f hf ≫ g = X.fromSpecStalk (genericPoint X) ∧
      IsProper g ∧ IsDominant g := by
  obtain ⟨g, hover, hgeneric⟩ := CurveGlobalMonomial.exists_parameterCurve_extension
    f hf p (X.fromSpecStalk (genericPoint X)) hp
  have : IsProper (g ≫ p) := by
    rw [hover]
    infer_instance
  have : IsProper g := IsProper.of_comp g p
  have : IsDominant g := isDominant_of_generic_identity g
    (parameterCurveFunctionFieldEquiv f hf) (by
      simpa only [parameterCurveGenericPoint, Category.assoc] using hgeneric)
  exact ⟨g, hover, hgeneric, inferInstance, inferInstance⟩

theorem exists_intrinsic_model_morphism
    {F : Type u} [Field F] [CharZero F]
    {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of F)) [IsProper p] :
    letI := structureFieldAlgebra p
    ∀ (f : X.functionField) (hf : Transcendental F f),
      ∀ [FiniteDimensional (IntermediateField.adjoin F {f}) X.functionField],
      ∃ g : parameterCurve f hf ⟶ X,
        g ≫ p = parameterCurveStructureMap f hf ∧
        parameterCurveGenericPoint f hf ≫ g = X.fromSpecStalk (genericPoint X) ∧
        IsProper g ∧ IsDominant g := by
  let := structureFieldAlgebra p
  intro f hf hfinite
  exact exists_model_morphism p (genericPoint_over_structure p) f hf

theorem exists_finite_model_morphism
    {F : Type u} [Field F] [CharZero F]
    {X : Scheme.{u}} [IsIntegral X] [Nontrivial X] [Algebra F X.functionField]
    (p : X ⟶ Spec (CommRingCat.of F)) [IsProper p]
    (hp : X.fromSpecStalk (genericPoint X) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap F X.functionField)))
    (f : X.functionField) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) X.functionField] :
    ∃ g : parameterCurve f hf ⟶ X,
      g ≫ p = parameterCurveStructureMap f hf ∧
      parameterCurveGenericPoint f hf ≫ g = X.fromSpecStalk (genericPoint X) ∧
      IsFinite g ∧ ∃ U : X.Opens, genericPoint X ∈ U ∧ IsIso (g ∣_ U) := by
  obtain ⟨g, hover, hgeneric, hproper, hdominant⟩ := exists_model_morphism p hp f hf
  have : IsProper g := hproper
  have : IsDominant g := hdominant
  have hfinite : IsFinite g := CurveMorphismFinite.isFinite_of_proper_dominant g
    (parameterCurve_dimension_le_one f hf)
  obtain ⟨U, hU, hUiso⟩ := BirationalOpenIso.exists_open_iso_of_generic_inverse g
    (parameterCurveFunctionFieldEquiv f hf) (by
      simpa only [parameterCurveGenericPoint, Category.assoc] using hgeneric)
  exact ⟨g, hover, hgeneric, hfinite, U, hU, hUiso⟩

theorem exists_intrinsic_normalization_morphism
    {F : Type u} [Field F] [CharZero F]
    {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of F)) [IsProper p]
    (hdim : topologicalKrullDim X = 1) :
    letI := structureFieldAlgebra p
    ∀ (f : X.functionField) (hf : Transcendental F f),
      ∀ [FiniteDimensional (IntermediateField.adjoin F {f}) X.functionField],
      ∃ g : parameterCurve f hf ⟶ X,
        g ≫ p = parameterCurveStructureMap f hf ∧
        parameterCurveGenericPoint f hf ≫ g = X.fromSpecStalk (genericPoint X) ∧
        IsFinite g ∧ ∃ U : X.Opens, genericPoint X ∈ U ∧ IsIso (g ∣_ U) := by
  let := structureFieldAlgebra p
  intro f hf hfinite
  have : Nontrivial X := nontrivial_of_dimension_one X hdim
  exact exists_finite_model_morphism p (genericPoint_over_structure p) f hf

end PiExponent.CurveNormalizationMorphism

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationNonaffine ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponent.CurveZeroPole
universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)
variable [CharZero F] [FiniteDimensional (IntermediateField.adjoin F {f}) E]

theorem parameterCurve_not_isAffine : ¬ IsAffine (parameterCurve f hf) := by
  intro haff
  let X := parameterCurve f hf
  let p := parameterCurveStructureMap f hf
  have : IsAffine X := haff
  have : IsFinite p := IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨inferInstance, inferInstance⟩
  let : Algebra F Γ(X,⊤) :=
    (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom).toAlgebra
  have : Module.Finite F Γ(X,⊤) :=
    p.finite_appTop.comp (RingHom.Finite.of_surjective
      (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
      (Scheme.ΓSpecIso (CommRingCat.of F)).symm.commRingCatIsoToRingEquiv.surjective)
  have : IsArtinianRing Γ(X,⊤) := IsArtinianRing.of_finite F Γ(X,⊤)
  have : IsLocallyArtinian (Spec Γ(X,⊤)) :=
    Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  have : T1Space (Spec Γ(X,⊤)) := inferInstance
  have : T1Space X := X.isoSpec.hom.isEmbedding.t1Space
  exact (parameterCurve_isClosed_iff_ne_generic f hf
    (genericPoint (parameterCurve f hf))).mp isClosed_singleton rfl

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurvePlaceCenter ===
section
namespace OAI

noncomputable section
universe u
namespace PiExponent.CurvePlaceCenter
open AlgebraicGeometry CategoryTheory
open CurveZeroPole CurveValuationCenter CurveNormalizationModel CurveModelPlaces

theorem fractionSpec_isDominant
    (A E : Type u) [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E] :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A E))) := by
  constructor
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_univ_subset
  rw [← genericPoint_closure (Spec (CommRingCat.of A))]
  apply closure_mono
  rw [Set.singleton_subset_iff]
  refine ⟨(⊥ : PrimeSpectrum E), ?_⟩
  rw [genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  ext a
  change algebraMap A E a = 0 ↔ a = 0
  exact map_eq_zero_iff _ (IsFractionRing.injective A E)

theorem hom_ext_fraction
    (A E : Type u) [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
    {Y : Scheme.{u}} [Y.IsSeparated] (g h : Spec (CommRingCat.of A) ⟶ Y)
    (heq : Spec.map (CommRingCat.ofHom (algebraMap A E)) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap A E)) ≫ h) : g = h := by
  let := fractionSpec_isDominant A E
  exact ext_of_isDominant (Spec.map (CommRingCat.ofHom (algebraMap A E))) heq

def centerMorphism
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E) :
    Spec (CommRingCat.of (PlaceValuationRing.ring p)) ⟶ parameterCurve f hf :=
  if hp : 0 ≤ p.valuation f then
    Spec.map (CommRingCat.ofHom (parameterChartValuationHom f hf p.valuation p.constants_nonneg hp)) ≫
      zeroChartInclusion f hf
  else
    Spec.map (CommRingCat.ofHom (parameterChartValuationHom f⁻¹ (transcendental_inverse f hf)
      p.valuation p.constants_nonneg (inverse_positive_of_not_regular p f (fun h => hf (by rw [h]; exact isAlgebraic_zero)) hp).le)) ≫
      infinityChartInclusion f hf

theorem centerMorphism_closedPoint
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E) :
    centerMorphism f hf p (IsLocalRing.closedPoint (PlaceValuationRing.ring p)) =
      placePoint f hf p := by
  by_cases hp : 0 ≤ p.valuation f
  · simp only [centerMorphism, placePoint, dif_pos hp]
    rfl
  · simp only [centerMorphism, placePoint, dif_neg hp]
    rfl

theorem centerMorphism_generic_of_regular
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) (hp : 0 ≤ p.valuation f) :
    Spec.map (CommRingCat.ofHom (algebraMap (PlaceValuationRing.ring p) E)) ≫
      centerMorphism f hf p = parameterCurveGenericPoint f hf := by
  rw [centerMorphism, dif_pos hp, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, parameterCurveGenericPoint_eq_zeroChart]
  rfl

theorem centerMorphism_generic
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) :
    Spec.map (CommRingCat.ofHom (algebraMap (PlaceValuationRing.ring p) E)) ≫
      centerMorphism f hf p = parameterCurveGenericPoint f hf := by
  by_cases hp : 0 ≤ p.valuation f
  · exact centerMorphism_generic_of_regular f hf p hp
  · rw [centerMorphism, dif_neg hp, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, parameterCurveGenericPoint_eq_infinityChart]
    rfl

theorem centerMorphism_over_base
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) :
    centerMorphism f hf p ≫ parameterCurveStructureMap f hf =
      Spec.map (CommRingCat.ofHom (algebraMap F (PlaceValuationRing.ring p))) := by
  apply hom_ext_fraction (PlaceValuationRing.ring p) E
  rw [← Category.assoc, centerMorphism_generic, parameterCurveGenericPoint_over_base,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem centerMorphism_comp_eq_of_generic
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) {Y : Scheme.{u}} [Y.IsSeparated]
    (g : parameterCurve f hf ⟶ Y)
    (φ : Spec (CommRingCat.of (PlaceValuationRing.ring p)) ⟶ Y)
    (hφ : Spec.map (CommRingCat.ofHom (algebraMap (PlaceValuationRing.ring p) E)) ≫ φ =
      parameterCurveGenericPoint f hf ≫ g) : centerMorphism f hf p ≫ g = φ := by
  apply hom_ext_fraction (PlaceValuationRing.ring p) E
  rw [← Category.assoc, centerMorphism_generic]
  exact hφ.symm

end PiExponent.CurvePlaceCenter

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurvePlaceCenterStalk ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurvePlaceCenter
open CategoryTheory AlgebraicGeometry
open CurveZeroPole CurveValuationCenter CurveNormalizationModel CurveModelPlaces
universe u
variable {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)
variable [FiniteDimensional (IntermediateField.adjoin F {f}) E]
variable (p : NormalizedPlace F E)

instance centerMorphism_stalkMap_isIso :
    IsIso ((centerMorphism f hf p).stalkMap (IsLocalRing.closedPoint (PlaceValuationRing.ring p))) := by
  have hx : centerMorphism f hf p (IsLocalRing.closedPoint (PlaceValuationRing.ring p)) ≠
      genericPoint (parameterCurve f hf) := by
    rw [centerMorphism_closedPoint]
    exact placePoint_ne_genericPoint f hf p
  let := parameterCurve_stalkDVR f hf _ hx
  exact BirationalValuationStalk.stalkMap_isIso (centerMorphism f hf p)
    (parameterCurveFunctionFieldEquiv f hf) (centerMorphism_generic f hf p)

instance centerMorphism_stalkClosedPointTo_isIso :
    IsIso (Scheme.stalkClosedPointTo (centerMorphism f hf p)) := by
  unfold Scheme.stalkClosedPointTo
  infer_instance

def centerStalkIso :
    (parameterCurve f hf).presheaf.stalk (placePoint f hf p) ≅
      CommRingCat.of (PlaceValuationRing.ring p) :=
  (parameterCurve f hf).presheaf.stalkCongr
      (.of_eq (centerMorphism_closedPoint f hf p).symm) ≪≫
    asIso (Scheme.stalkClosedPointTo (centerMorphism f hf p))

theorem centerStalkIso_hom_eq :
    (centerStalkIso f hf p).hom =
      ((parameterCurve f hf).presheaf.stalkCongr
        (.of_eq (centerMorphism_closedPoint f hf p).symm)).hom ≫
      (centerMorphism f hf p).stalkMap (IsLocalRing.closedPoint (PlaceValuationRing.ring p)) ≫
      (stalkClosedPointIso (.of (PlaceValuationRing.ring p))).hom := rfl

omit [CharZero F] in
theorem centerMorphism_stalkClosedPointTo_field :
    (algebraMap (PlaceValuationRing.ring p) E).comp
        (Scheme.stalkClosedPointTo (centerMorphism f hf p)).hom =
      (parameterCurveFunctionFieldEquiv f hf).toRingHom.comp
        (algebraMap ((parameterCurve f hf).presheaf.stalk
          (centerMorphism f hf p (IsLocalRing.closedPoint (PlaceValuationRing.ring p))))
          (parameterCurve f hf).functionField) :=
  BirationalValuationStalk.stalkClosedPointTo_field_compatibility (centerMorphism f hf p)
    (parameterCurveFunctionFieldEquiv f hf) (centerMorphism_generic f hf p)

end PiExponent.CurvePlaceCenter

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectivePencilScalars ===
section
namespace OAI

namespace PiExponent.ProjectivePencilScalars
noncomputable section
open AlgebraicGeometry CategoryTheory

theorem projection_eq_structureMap (F : Type) [CommRing F] :
    polynomialProjectiveProjection F Bool = ProjectiveLine.structureMap F := by
  have hc : (polynomialGradeZeroEquiv F Bool).toRingHom =
      ProjectiveLine.constantsInDegreeZero F := by
    ext r
    rfl
  rw [polynomialProjectiveProjection, ProjectiveLine.structureMap, hc]

theorem scalars_comp_eq_structureScalars {F : Type} [CommRing F] {Y : Scheme.{0}}
    (f : Y ⟶ ProjectiveLine.projectiveLine F) :
    f.appTop.hom.comp (ProjectiveO1.scalars (R := F) (σ := Bool)) =
      (f ≫ ProjectiveLine.structureMap F).appTop.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom := by
  rw [ProjectiveO1.scalars, Scheme.Hom.comp_appTop, ← projection_eq_structureMap F]
  rfl

theorem scalars_comp_eq_baseScalars {Y : Scheme.{0}}
    (f : Y ⟶ ProjectiveLine.projectiveLine ℂ) :
    f.appTop.hom.comp (ProjectiveO1.scalars (R := ℂ) (σ := Bool)) =
      PiExponentSeshadri.Geometry.baseScalars (f ≫ ProjectiveLine.structureMap ℂ) :=
  scalars_comp_eq_structureScalars f

end
end PiExponent.ProjectivePencilScalars

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveFinitePencil ===
section
namespace OAI

noncomputable section
namespace PiExponent.ProjectivePencil

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry PiExponentSeshadri.Projective

variable {K σ : Type} [CommRing K] {X : Scheme.{0}}

def lineBundle (f : X ⟶ ProjectiveO1.projectiveSpace K σ) : LineBundle X :=
  (ProjectiveO1.lineBundle (R := K) (σ := σ)).pullback f

def coordinateSection (f : X ⟶ ProjectiveO1.projectiveSpace K σ) (i : σ) :
    O X ⟶ (lineBundle f).sheaf :=
  pullbackSection f (ProjectiveO1.coordinateSection (R := K) i)

def scalars (f : X ⟶ ProjectiveO1.projectiveSpace K σ) : K →+* Γ(X,⊤) :=
  f.appTop.hom.comp (ProjectiveO1.scalars (R := K) (σ := σ))

theorem sections_cover (f : X ⟶ ProjectiveO1.projectiveSpace K σ) :
    (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (coordinateSection f i)) = ⊤ :=
  pullback_sections_cover ProjectiveO1.coordinateSection ProjectiveO1.coordinateSection_cover f

theorem sectionsMorphism_eq (f : X ⟶ ProjectiveO1.projectiveSpace K σ) :
    sectionsMorphism (scalars f) (coordinateSection f) (sections_cover f) = f := by
  have h := sectionsMorphism_pullback
    (M := (ProjectiveO1.lineBundle (R := K) (σ := σ)).sheaf)
    (ProjectiveO1.scalars (R := K) (σ := σ))
    ProjectiveO1.coordinateSection ProjectiveO1.coordinateSection_cover f
  rw [ProjectiveO1.coordinate_sectionsMorphism_identity, Category.comp_id] at h
  exact h.symm

instance sectionsMorphism_isFinite (f : X ⟶ ProjectiveO1.projectiveSpace K σ)
    [IsFinite f] : IsFinite (sectionsMorphism (scalars f) (coordinateSection f) (sections_cover f)) := by
  rw [sectionsMorphism_eq]
  infer_instance

end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {K : Type} [Field K] {X : Scheme.{0}}

theorem H0_finite [IsIntegral X]
    (f : X ⟶ ProjectiveO1.projectiveSpace K Bool) [IsFinite f]
    (hn : ¬ IsAffine X) (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 0) (scalars f)
    Module.Finite K (cohomology L.sheaf 0) :=
  finite_pencil_H0_finite (scalars f) (coordinateSection f) (sections_cover f) hn L

theorem H1_finite [IsNoetherian X]
    (f : X ⟶ ProjectiveO1.projectiveSpace K Bool) [IsFinite f] (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 1) (scalars f)
    Module.Finite K (cohomology L.sheaf 1) :=
  finite_pencil_H1_finite (scalars f) (coordinateSection f) (sections_cover f) L

end
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

theorem scalars_eq_baseScalars
    (f : X ⟶ ProjectiveLine.projectiveLine ℂ) :
    scalars f = baseScalars (f ≫ ProjectiveLine.structureMap ℂ) :=
  ProjectivePencilScalars.scalars_comp_eq_baseScalars f

theorem H0_finite_complex [IsIntegral X]
    (f : X ⟶ ProjectiveLine.projectiveLine ℂ) [IsFinite f]
    (hn : ¬ IsAffine X) (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 0)
      (baseScalars (f ≫ ProjectiveLine.structureMap ℂ))
    Module.Finite ℂ (cohomology L.sheaf 0) := by
  rw [← scalars_eq_baseScalars f]
  exact H0_finite f hn L

theorem H1_finite_complex [IsNoetherian X]
    (f : X ⟶ ProjectiveLine.projectiveLine ℂ) [IsFinite f] (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 1)
      (baseScalars (f ≫ ProjectiveLine.structureMap ℂ))
    Module.Finite ℂ (cohomology L.sheaf 1) := by
  rw [← scalars_eq_baseScalars f]
  exact H1_finite f L

end PiExponent.ProjectivePencil

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.CurveNormalizationPolarization ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
variable {E : Type} [Field E] [Algebra ℂ E]
variable (f : E) (hf : Transcendental ℂ f)
variable [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]

def parameterCurvePolarization : LineBundle (parameterCurve f hf) :=
  (ProjectiveO1.lineBundle (R := ℂ) (σ := Bool)).pullback (parameterCurveProjection f hf)

theorem parameterCurvePolarization_ample : (parameterCurvePolarization f hf).IsAmple := by
  let : CompactSpace (ProjectiveO1.projectiveSpace ℂ Bool) :=
    QuasiCompact.compactSpace_of_compactSpace (polynomialProjectiveProjection ℂ Bool)
  exact LineBundle.IsAmple.pullback_finite _ ProjectiveO1.lineBundle_ample
    (parameterCurveProjection f hf)

theorem parameterCurve_finiteLineCohomology :
    CurveDegree.FiniteLineCohomology (parameterCurveStructureMap f hf) := by
  intro L n hn
  have h0 := ProjectivePencil.H0_finite_complex (parameterCurveProjection f hf)
    (parameterCurve_not_isAffine f hf) L
  have h1 := ProjectivePencil.H1_finite_complex (parameterCurveProjection f hf) L
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact h0
  · exact h1

theorem parameterCurve_lineCohomologyTwoZero :
    CurveDegree.LineCohomologyTwoZero (parameterCurve f hf) := by
  intro L
  apply subsingleton_of_forall_eq 0
  intro x
  exact parameterCurve_lineBundle_ext_zero f hf L 2 (by omega) x

theorem parameterCurve_tensor_euler_add (L M : LineBundle (parameterCurve f hf)) :
    eulerCharacteristic (parameterCurveStructureMap f hf) 1 (L.tensor M).sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1 M.sheaf =
    eulerCharacteristic (parameterCurveStructureMap f hf) 1 L.sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) :=
  CurveDegree.tensor_euler_add _ (parameterCurve_dimension_le_one f hf)
    (parameterCurvePolarization f hf) (parameterCurvePolarization_ample f hf)
    (parameterCurve_finiteLineCohomology f hf) (parameterCurve_lineCohomologyTwoZero f hf) L M

theorem parameterCurve_power_euler (L : LineBundle (parameterCurve f hf)) (n : ℕ) :
    eulerCharacteristic (parameterCurveStructureMap f hf) 1 (L.pow n).sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) =
    (n : ℤ) * (eulerCharacteristic (parameterCurveStructureMap f hf) 1 L.sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf))) :=
  CurveDegree.power_euler _ (parameterCurve_dimension_le_one f hf)
    (parameterCurvePolarization f hf) (parameterCurvePolarization_ample f hf)
    (parameterCurve_finiteLineCohomology f hf) (parameterCurve_lineCohomologyTwoZero f hf) L n

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.SectionOrderDivisor ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.CurveSectionDegree

namespace PiExponent.SectionOrderDivisor

variable {X : Scheme.{0}} [IsIntegral X]

abbrev CurvePoint (X : Scheme.{0}) [IsIntegral X] := {x : X // x ≠ genericPoint X}

omit [IsIntegral X] in
theorem mem_zero_support_iff_not_isUnit (L : LineBundle X) (s : GlobalSections X L.sheaf)
    (x : X) : x ∈ (SectionZeroIdeal.zeroIdeal L s).support ↔ ¬ IsUnit (coefficientGermAt L s x) := by
  let F := affineFrameAt L x
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := F.openSet) F.mem,
    SectionZeroIdeal.zeroIdeal_on_frame L s F.openSet F.frame,
    X.zeroLocus_span, X.zeroLocus_singleton]
  apply not_congr
  exact X.toRingedSpace.mem_basicOpen _ x F.mem

def orderAt (hDVR : ∀ x : X, x ≠ genericPoint X → IsDiscreteValuationRing (X.presheaf.stalk x))
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (x : CurvePoint X) : ℕ :=
  letI := hDVR x.1 x.2
  (IsDiscreteValuationRing.addVal (X.presheaf.stalk x.1) (coefficientGermAt L s x.1)).toNat

theorem orderAt_eq_zero_of_not_mem
    (hDVR : ∀ x : X, x ≠ genericPoint X → IsDiscreteValuationRing (X.presheaf.stalk x))
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (x : CurvePoint X)
    (hx : x.1 ∉ (SectionZeroIdeal.zeroIdeal L s).support) : orderAt hDVR L s x = 0 := by
  let := hDVR x.1 x.2
  have hu : IsUnit (coefficientGermAt L s x.1) :=
    not_not.mp ((mem_zero_support_iff_not_isUnit L s x.1).not.mp hx)
  unfold orderAt
  rw [IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu]
  rfl

def zeroPointEmbedding (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0) :
    (SectionZeroIdeal.zeroIdeal L s).subscheme ↪ CurvePoint X where
  toFun y := ⟨(SectionZeroIdeal.zeroIdeal L s).subschemeι y, zeroPoint_ne_generic L s hs y⟩
  inj' _y _z h := (SectionZeroIdeal.zeroIdeal L s).subschemeι.isEmbedding.injective
    (congrArg (fun q : CurvePoint X => (q : X)) h)

theorem orderAt_finite_support
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p] (hd : topologicalKrullDim X ≤ 1)
    (hDVR : ∀ x : X, x ≠ genericPoint X → IsDiscreteValuationRing (X.presheaf.stalk x))
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0) :
    (Function.support (orderAt hDVR L s)).Finite := by
  let : Finite (SectionZeroIdeal.zeroIdeal L s).subscheme :=
    finite_subscheme_of_curve p hd _ (SectionZeroIdeal.zeroIdeal_ne_bot L s hs)
  apply (Set.finite_range (zeroPointEmbedding L s hs)).subset
  intro x hx
  have hmem : x.1 ∈ (SectionZeroIdeal.zeroIdeal L s).support := by
    by_contra hn
    exact hx (orderAt_eq_zero_of_not_mem hDVR L s x hn)
  change x.1 ∈ ((SectionZeroIdeal.zeroIdeal L s).support : Set X) at hmem
  rw [← (SectionZeroIdeal.zeroIdeal L s).range_subschemeι] at hmem
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, Subtype.ext hy⟩

def divisor
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p] (hd : topologicalKrullDim X ≤ 1)
    (hDVR : ∀ x : X, x ≠ genericPoint X → IsDiscreteValuationRing (X.presheaf.stalk x))
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0) : CurvePoint X →₀ ℕ :=
  Finsupp.ofSupportFinite (orderAt hDVR L s) (orderAt_finite_support p hd hDVR L s hs)

@[simp] theorem divisor_apply
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p] (hd : topologicalKrullDim X ≤ 1)
    (hDVR : ∀ x : X, x ≠ genericPoint X → IsDiscreteValuationRing (X.presheaf.stalk x))
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0) (x : CurvePoint X) :
    divisor p hd hDVR L s hs x = orderAt hDVR L s x := rfl

theorem divisor_degree_eq_euler_difference
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p] (hd : topologicalKrullDim X ≤ 1)
    (hDVR : ∀ x : X, x ≠ genericPoint X → IsDiscreteValuationRing (X.presheaf.stalk x))
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0)
    (hfiniteO : ∀ n ≤ 1, letI := Module.compHom (cohomology (structureSheaf X) n) (baseScalars p)
      FiniteDimensional ℂ (cohomology (structureSheaf X) n))
    (hfiniteL : ∀ n ≤ 1, letI := Module.compHom (cohomology L.sheaf n) (baseScalars p)
      FiniteDimensional ℂ (cohomology L.sheaf n))
    [Subsingleton (cohomology (structureSheaf X) 2)] :
    (divisor p hd hDVR L s hs).sum (fun _ n => (n : ℤ)) =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  classical
  let I := SectionZeroIdeal.zeroIdeal L s
  let : Finite I.subscheme := finite_subscheme_of_curve p hd I
    (SectionZeroIdeal.zeroIdeal_ne_bot L s hs)
  let : Fintype I.subscheme := Fintype.ofFinite _
  let D := divisor p hd hDVR L s hs
  let T := Finset.univ.map (zeroPointEmbedding L s hs)
  have hDT : D.support ⊆ T := by
    intro x hx
    have hn : orderAt hDVR L s x ≠ 0 := by simpa [D] using Finsupp.mem_support_iff.mp hx
    have hm : x.1 ∈ I.support := by
      by_contra hh
      exact hn (orderAt_eq_zero_of_not_mem hDVR L s x hh)
    change x.1 ∈ (I.support : Set X) at hm
    rw [← I.range_subschemeι] at hm
    obtain ⟨y, hy⟩ := hm
    exact Finset.mem_map.mpr ⟨y, Finset.mem_univ y, Subtype.ext hy⟩
  rw [euler_difference_eq_sum_zero_orders p hd L s hs hDVR hfiniteO hfiniteL]
  change D.sum (fun _ n => (n : ℤ)) = _
  rw [D.sum_of_support_subset hDT (fun _ n => (n : ℤ)) (by simp)]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro y _
  rfl

end PiExponent.SectionOrderDivisor

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurvePlaceSectionDivisor ===
section
namespace OAI

noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open PiExponent.CurveNormalizationModel PiExponent.CurveModelPlaces
open PiExponent.CurveValuationCenter

namespace PiExponent.CurvePlaceSectionDivisor

variable {E : Type} [Field E] [Algebra ℂ E]
variable (f : E) (hf : Transcendental ℂ f)
variable [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]

def divisor (L : LineBundle (parameterCurve f hf))
    (s : GlobalSections (parameterCurve f hf) L.sheaf) (hs : s ≠ 0) :
    NormalizedPlace ℂ E →₀ ℕ :=
  Finsupp.domCongr (placesEquivNongenericPoints f hf).symm
    (SectionOrderDivisor.divisor (parameterCurveStructureMap f hf)
      (parameterCurve_dimension_le_one f hf) (parameterCurve_stalkDVR f hf) L s hs)

@[simp] theorem divisor_apply (L : LineBundle (parameterCurve f hf))
    (s : GlobalSections (parameterCurve f hf) L.sheaf) (hs : s ≠ 0)
    (p : NormalizedPlace ℂ E) :
    divisor f hf L s hs p =
      SectionOrderDivisor.orderAt (parameterCurve_stalkDVR f hf) L s
        ⟨placePoint f hf p, placePoint_ne_genericPoint f hf p⟩ := by
  rw [divisor, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  rfl

theorem degree_eq_euler_difference (L : LineBundle (parameterCurve f hf))
    (s : GlobalSections (parameterCurve f hf) L.sheaf) (hs : s ≠ 0)
    (hfiniteO : ∀ n ≤ 1,
      letI := Module.compHom (cohomology (structureSheaf (parameterCurve f hf)) n) (baseScalars (parameterCurveStructureMap f hf))
      FiniteDimensional ℂ (cohomology (structureSheaf (parameterCurve f hf)) n))
    (hfiniteL : ∀ n ≤ 1,
      letI := Module.compHom (cohomology L.sheaf n) (baseScalars (parameterCurveStructureMap f hf))
      FiniteDimensional ℂ (cohomology L.sheaf n)) :
    (divisor f hf L s hs).sum (fun _ n => (n : ℤ)) =
      eulerCharacteristic (parameterCurveStructureMap f hf) 1 L.sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) := by
  let : Subsingleton (cohomology (structureSheaf (parameterCurve f hf)) 2) := by
    apply subsingleton_of_forall_eq 0
    intro x
    exact parameterCurve_lineBundle_ext_zero f hf (L.pow 0) 2 (by omega) x
  rw [divisor, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp)]
  exact SectionOrderDivisor.divisor_degree_eq_euler_difference
    (parameterCurveStructureMap f hf) (parameterCurve_dimension_le_one f hf)
    (parameterCurve_stalkDVR f hf) L s hs hfiniteO hfiniteL

theorem degree_eq_euler_difference_full (L : LineBundle (parameterCurve f hf))
    (s : GlobalSections (parameterCurve f hf) L.sheaf) (hs : s ≠ 0) :
    (divisor f hf L s hs).sum (fun _ n => (n : ℤ)) =
      eulerCharacteristic (parameterCurveStructureMap f hf) 1 L.sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) :=
  degree_eq_euler_difference f hf L s hs
    (parameterCurve_finiteLineCohomology f hf (L.pow 0))
    (parameterCurve_finiteLineCohomology f hf L)

end PiExponent.CurvePlaceSectionDivisor

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.SupportedSheaf ===
section
namespace OAI

namespace PiExponentSeshadri.FiniteSupport
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
variable {X : TopCat.{0}}

lemma sections_subsingleton_of_stalks (F : X.Sheaf AddCommGrpCat.{0})
    (U : Opens X) (h : ∀ x ∈ U, Subsingleton (F.presheaf.stalk x)) :
    Subsingleton (F.obj.obj (op U)) := by
  constructor
  intro s t
  apply TopCat.Presheaf.section_ext F U s t
  intro x hx
  let := h x hx
  exact Subsingleton.elim _ _

lemma finite_closed_support_restriction_surjective
    (F : X.Sheaf AddCommGrpCat.{0}) (S : Set X) (hfin : S.Finite)
    (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (F.presheaf.stalk x))
    {U V : Opens X} (i : V ⟶ U) : Function.Surjective (F.obj.map i.op) := by
  classical
  intro s
  have hcS : IsClosed (S ∩ V) := by
    rw [← Set.biUnion_of_singleton (S ∩ (V : Set X))]
    exact (hfin.subset Set.inter_subset_left).isClosed_biUnion
      (fun x hx => hclosed x hx.1)
  let W : Opens X := U ⊓ ⟨(S ∩ V)ᶜ,hcS.isOpen_compl⟩
  let D : Bool → Opens X := fun b => if b then V else W
  let e : ∀ b, D b ⟶ U := fun b => homOfLE (by
    cases b
    · exact inf_le_left
    · exact i.le)
  have hcover : U ≤ ⨆ b, D b := by
    intro x hx
    by_cases hv : x ∈ V
    · exact Opens.mem_iSup.mpr ⟨true,hv⟩
    · exact Opens.mem_iSup.mpr ⟨false,hx,fun h => hv h.2⟩
  let t : ∀ b, F.obj.obj (op (D b)) := fun b => match b with
    | true => s
    | false => 0
  have hz : ∀ b c, b ≠ c → Subsingleton (F.obj.obj (op (D b ⊓ D c))) := by
    intro b c hbc
    apply sections_subsingleton_of_stalks
    intro x hx
    apply hsupp
    intro hs
    cases b <;> cases c
    · exact hbc rfl
    · exact hx.1.2 ⟨hs,hx.2⟩
    · exact hx.2.2 ⟨hs,hx.1⟩
    · exact hbc rfl
  have hcomp : TopCat.Presheaf.IsCompatible F.obj D t := by
    intro b c
    by_cases he : b = c
    · subst c; rfl
    · let := hz b c he
      exact Subsingleton.elim _ _
  obtain ⟨a,ha,_⟩ := F.existsUnique_gluing' D U e hcover t hcomp
  exact ⟨a,ha true⟩

lemma finite_closed_support_flasque (F : X.Sheaf AddCommGrpCat.{0})
    (S : Set X) (hfin : S.Finite)
    (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (F.presheaf.stalk x)) : F.IsFlasque where
  epi i := (AddCommGrpCat.epi_iff_surjective _).mpr
    (finite_closed_support_restriction_surjective F S hfin hclosed hsupp i.unop)

lemma finite_closed_support_global_germ_surjective
    (F : X.Sheaf AddCommGrpCat.{0}) (S : Set X) (hfin : S.Finite)
    (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (F.presheaf.stalk x)) (x : X) :
    Function.Surjective (F.presheaf.germ ⊤ x trivial) := by
  intro z
  obtain ⟨U,hx,s,hs⟩ := F.presheaf.exists_germ_eq z
  obtain ⟨t,ht⟩ := finite_closed_support_restriction_surjective F S hfin hclosed hsupp
    (homOfLE (le_top : U ≤ ⊤)) s
  refine ⟨t,?_⟩
  rw [← hs, ← ht, TopCat.Presheaf.germ_res_apply]

end
end PiExponentSeshadri.FiniteSupport

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.WeightedLocalSheaf ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry
open PiExponent.WeightedLocalLattice
open scoped BigOperators
universe u

namespace PiExponent.WeightedLocalSheaf

def monomialSheaf
    {A K : Type u} {ι : Type*} [CommRing A] [Field K] [Algebra A K]
    [Fintype ι] (x : ι → Kˣ) (monomials : Finset (ι → ℕ)) :
    (Spec (CommRingCat.of A)).Modules :=
  tilde (ModuleCat.of A (monomialLattice A x monomials))

def monomialFrame
    {A K : Type u} {ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Fintype ι]
    (x : ι → Kˣ) (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials) :
    monomialSheaf (A := A) x monomials ≅ structureSheaf (Spec (CommRingCat.of A)) :=
  (tilde.functor (CommRingCat.of A)).mapIso
    (monomialLattice_rank_one (A := A) x monomials hzero).some.symm.toModuleIso ≪≫
      tildeSelf

def monomialLineBundle
    {A K : Type u} {ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Fintype ι]
    (x : ι → Kˣ) (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials) :
    LineBundle (Spec (CommRingCat.of A)) where
  sheaf := monomialSheaf x monomials
  locallyRankOne _ := ⟨⊤, trivial, ⟨
    (Scheme.Modules.restrictFunctor (⊤ : (Spec (CommRingCat.of A)).Opens).ι).mapIso
      (monomialFrame x monomials hzero) ≪≫
        Scheme.Modules.restrictUnitIso (⊤ : (Spec (CommRingCat.of A)).Opens).ι⟩⟩

def monomialSectionMap
    {A K : Type*} {ι : Type*} [CommRing A] [Field K] [Algebra A K]
    [Fintype ι] (x : ι → Kˣ) (monomials : Finset (ι → ℕ))
    (a : ι → ℕ) (ha : a ∈ monomials) : A →ₗ[A] monomialLattice A x monomials where
  toFun c := ⟨c • ((∏ i, x i ^ a i : Kˣ) : K),
    Submodule.smul_mem _ c (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  map_add' c d := by ext; simp [add_smul]
  map_smul' c d := by ext; simp [mul_smul]

def monomialSection
    {A K : Type u} {ι : Type*} [CommRing A] [Field K] [Algebra A K]
    [Fintype ι] (x : ι → Kˣ) (monomials : Finset (ι → ℕ))
    (a : ι → ℕ) (ha : a ∈ monomials) :
    structureSheaf (Spec (CommRingCat.of A)) ⟶ monomialSheaf (A := A) x monomials :=
  tildeSelf.inv ≫ (tilde.functor (CommRingCat.of A)).map
    (ModuleCat.ofHom (monomialSectionMap x monomials a ha))

def generatedSheaf
    {A K : Type u} {ι : Type*} [CommRing A] [Field K] [Algebra A K]
    (y : ι → K) (s : Finset ι) : (Spec (CommRingCat.of A)).Modules :=
  tilde (ModuleCat.of A (generatedLattice A y s))

def generatedSectionMap
    {A K : Type*} {ι : Type*} [CommRing A] [Field K] [Algebra A K]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s) :
    A →ₗ[A] generatedLattice A y s where
  toFun c := ⟨c • y a, Submodule.smul_mem _ c (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  map_add' c d := by ext; simp [add_smul]
  map_smul' c d := by ext; simp [mul_smul]

theorem generatedSectionMap_bijective_of_span
    {A K : Type*} {ι : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s) (hya : y a ≠ 0)
    (hspan : generatedLattice A y s = Submodule.span A {y a}) :
    Function.Bijective (generatedSectionMap (A := A) y s a ha) := by
  constructor
  · intro c d h
    have h' := congrArg (fun z : generatedLattice A y s => (z : K)) h
    change c • y a = d • y a at h'
    simp only [Algebra.smul_def] at h'
    exact IsFractionRing.injective A K (mul_right_cancel₀ hya h')
  · intro z
    have hz := hspan.le z.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨c, Subtype.ext hc⟩

def generatedSection
    {A K : Type u} {ι : Type*} [CommRing A] [Field K] [Algebra A K]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s) :
    structureSheaf (Spec (CommRingCat.of A)) ⟶ generatedSheaf (A := A) y s :=
  tildeSelf.inv ≫ (tilde.functor (CommRingCat.of A)).map
    (ModuleCat.ofHom (generatedSectionMap y s a ha))

theorem generatedSection_isIso_of_minimum
    {A K : Type u} {ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s) (hya : y a ≠ 0)
    (hmin : ∀ b ∈ s, CurveLocalOrder.fractionAddValuation A K (y a) ≤
      CurveLocalOrder.fractionAddValuation A K (y b)) :
    IsIso (generatedSection (A := A) y s a ha) := by
  let e : A ≃ₗ[A] generatedLattice A y s := LinearEquiv.ofBijective
    (generatedSectionMap (A := A) y s a ha)
    (generatedSectionMap_bijective_of_span y s a ha hya
      (generatedLattice_eq_span_of_minimum y s a ha hya hmin))
  exact (tildeSelf.symm ≪≫ (tilde.functor (CommRingCat.of A)).mapIso e.toModuleIso).isIso_hom

def generatedLineBundle
    {A K : Type u} {ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s) (hya : y a ≠ 0)
    (hmin : ∀ b ∈ s, CurveLocalOrder.fractionAddValuation A K (y a) ≤
      CurveLocalOrder.fractionAddValuation A K (y b)) :
    LineBundle (Spec (CommRingCat.of A)) := by
  letI := generatedSection_isIso_of_minimum y s a ha hya hmin
  refine ⟨generatedSheaf y s, fun p => ⟨⊤, trivial, ⟨?_⟩⟩⟩
  exact (Scheme.Modules.restrictFunctor (⊤ : (Spec (CommRingCat.of A)).Opens).ι).mapIso
    (asIso (generatedSection (A := A) y s a ha)).symm ≪≫
      Scheme.Modules.restrictUnitIso (⊤ : (Spec (CommRingCat.of A)).Opens).ι

end PiExponent.WeightedLocalSheaf

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Jets.JetCenterIdentification ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace PiExponent.JetCenterIdentification
open CurveValuationCenter PlaceValuationRing CompactLogJetIdeal CompactJetPolynomial

variable {E : Type} [Field E] [Algebra ℂ E]

theorem centered_of_closedPoint_eq {m : ℕ} (p : NormalizedPlace ℂ E)
    (z : Fin (m+1) → E) (c : Fin m → ℂ)
    {X : Scheme} (j : affineSpace m ⟶ X) [IsOpenImmersion j]
    (q : Spec (CommRingCat.of (ring p)) ⟶ X)
    (hgeneric : Spec.map (CommRingCat.ofHom (algebraMap (ring p) E)) ≫ q =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval z).toRingHom) ≫ j)
    (hclosed : q (IsLocalRing.closedPoint (ring p)) = j (centerPoint c)) :
    CurveCenters.Centered z (Fin.cases 1 c) p := by
  have hr : Set.range q ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint y).map q.continuous).mem_open
      j.isOpenEmbedding.isOpen_range (hclosed ▸ Set.mem_range_self (centerPoint c))
  let g := IsOpenImmersion.lift j q hr
  have hg : g ≫ j = q := IsOpenImmersion.lift_fac j q hr
  let φ : coordinateRing m →+* ring p := (Spec.preimage g).hom
  have hgφ : Spec.map (CommRingCat.ofHom φ) = g := Spec.map_preimage g
  have hcomp : CommRingCat.ofHom φ ≫ CommRingCat.ofHom (algebraMap (ring p) E) =
      CommRingCat.ofHom (MvPolynomial.aeval z).toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, hgφ]
    apply (cancel_mono j).mp
    rw [Category.assoc, hg]
    exact hgeneric
  have hgc : g (IsLocalRing.closedPoint (ring p)) = centerPoint c := by
    apply j.isOpenEmbedding.injective
    change (g ≫ j) (IsLocalRing.closedPoint (ring p)) = _
    rw [hg, hclosed]
  have hcomap : PrimeSpectrum.comap φ (IsLocalRing.closedPoint (ring p)) =
      centerPoint c := by
    change (Spec.map (CommRingCat.ofHom φ)) (IsLocalRing.closedPoint (ring p)) = _
    rw [hgφ, hgc]
  intro i
  let P : coordinateRing m := MvPolynomial.X i - MvPolynomial.C (center c i)
  have hmem : φ P ∈ IsLocalRing.maximalIdeal (ring p) := by
    change P ∈ (PrimeSpectrum.comap φ (IsLocalRing.closedPoint (ring p))).asIdeal
    rw [hcomap]
    change P ∈ WeightedBezout.pointIdeal (center c)
    rw [WeightedBezout.mem_pointIdeal]
    simp [P]
  have hpos := p.valuation.toValuation.mem_maximalIdeal_iff.mp hmem
  have heval := congrArg
    (fun f : CommRingCat.of (coordinateRing m) ⟶ CommRingCat.of E => f P) hcomp
  change algebraMap (ring p) E (φ P) = MvPolynomial.aeval z P at heval
  change 0 < p.valuation (algebraMap (ring p) E (φ P)) at hpos
  rw [heval] at hpos
  simpa [P, center] using hpos

end PiExponent.JetCenterIdentification

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Jets.JetProductLocalization ===
section
namespace OAI

noncomputable section
open scoped BigOperators
namespace PiExponent.JetProductLocalization
open CompactJetPolynomial LogarithmicContactIdeal

variable {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A)]

def residueAlgHom : A →ₐ[ℂ] ℂ where
  __ := CurveLocalOrder.residueAugmentation ℂ A
  commutes' := CurveLocalOrder.residueAugmentation_algebraMap ℂ A

theorem residue_ne_zero_iff_isUnit (a : A) :
    CurveLocalOrder.residueAugmentation ℂ A a ≠ 0 ↔ IsUnit a := by
  change (CurveLocalOrder.residueCoefficientEquiv ℂ A).symm
    ((IsLocalRing.residue A) a) ≠ 0 ↔ IsUnit a
  rw [map_ne_zero_iff _ (CurveLocalOrder.residueCoefficientEquiv ℂ A).symm.injective,
    IsLocalRing.residue_ne_zero_iff_isUnit]

theorem residue_polynomial_aeval (a : A) (P : Polynomial ℂ) :
    CurveLocalOrder.residueAugmentation ℂ A (Polynomial.aeval a P) =
      P.eval (CurveLocalOrder.residueAugmentation ℂ A a) := by
  simpa [Polynomial.coe_aeval_eq_eval, residueAlgHom] using
    (Polynomial.aeval_algHom_apply (residueAlgHom (A := A)) a P).symm

theorem residue_truncatedCoordinates_succ {m : ℕ}
    (c : Fin m → ℂ) (T : Fin m → ℕ) (y : A) (x : Fin m → A)
    (hy : CurveLocalOrder.residueAugmentation ℂ A y = 1) (i : Fin m) :
    CurveLocalOrder.residueAugmentation ℂ A (truncatedCoordinates c y x T i.succ) =
      CurveLocalOrder.residueAugmentation ℂ A (x i) - c i := by
  have hlog : CurveLocalOrder.residueAugmentation ℂ A
      (Polynomial.aeval (y-1) (PowerSeries.trunc (T i) (PowerSeries.log ℂ))) = 0 := by
    rw [residue_polynomial_aeval, map_sub, map_one, hy, sub_self]
    exact logPolynomials_eval_zero T i
  simp only [truncatedCoordinates, Fin.cases_succ, map_sub,
    CurveLocalOrder.residueAugmentation_algebraMap, hlog, sub_zero]

theorem logarithmicIdeal_eq_top_of_residue_ne {m : ℕ}
    (c : Fin m → ℂ) (T : Fin m → ℕ) (e : Fin (m+1) → ℕ)
    (y : A) (x : Fin m → A)
    (hne : ¬ (CurveLocalOrder.residueAugmentation ℂ A y = 1 ∧
      ∀ i, CurveLocalOrder.residueAugmentation ℂ A (x i) = c i)) :
    logarithmicIdeal c y x T e = ⊤ := by
  classical
  have hunit : ∃ i : Fin (m+1), IsUnit (truncatedCoordinates c y x T i) := by
    by_cases hy : CurveLocalOrder.residueAugmentation ℂ A y = 1
    · have hx : ¬ ∀ i, CurveLocalOrder.residueAugmentation ℂ A (x i) = c i :=
        fun hx => hne ⟨hy, hx⟩
      obtain ⟨i, hi⟩ := not_forall.mp hx
      refine ⟨i.succ, (residue_ne_zero_iff_isUnit _).mp ?_⟩
      rw [residue_truncatedCoordinates_succ c T y x hy i]
      exact sub_ne_zero.mpr hi
    · refine ⟨0, (residue_ne_zero_iff_isUnit _).mp ?_⟩
      change CurveLocalOrder.residueAugmentation ℂ A (y-1) ≠ 0
      rw [map_sub, map_one]
      exact sub_ne_zero.mpr hy
  obtain ⟨i, hi⟩ := hunit
  apply Ideal.eq_top_of_isUnit_mem _
    (show truncatedCoordinates c y x T i ^ e i ∈ logarithmicIdeal c y x T e from
      Ideal.subset_span (Set.mem_range_self i))
  exact hi.pow (e i)

theorem map_powerIdeal_eq_top_of_ne {J : Type*} {m : ℕ}
    (c : J → Fin m → ℂ) (hc : Function.Injective c)
    (T : Fin m → ℕ) (e : Fin (m+1) → ℕ) (y : A) (x : Fin m → A)
    (j k : J) (hkj : k ≠ j)
    (hy : CurveLocalOrder.residueAugmentation ℂ A y = 1)
    (hx : ∀ i, CurveLocalOrder.residueAugmentation ℂ A (x i) = c j i) :
    (powerIdeal (c k) (logPolynomials T) e).map
      (MvPolynomial.aeval (Fin.cases y x)).toRingHom = ⊤ := by
  rw [map_powerIdeal_aeval]
  apply logarithmicIdeal_eq_top_of_residue_ne
  rw [hy]
  rintro ⟨_, hk⟩
  apply hkj
  apply hc
  funext i
  exact (hk i).symm.trans (hx i)

omit [IsLocalRing A] [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A)] in
theorem map_polynomialIdeal {J : Type*} [Fintype J] {m : ℕ}
    (c : J → Fin m → ℂ) (T : Fin m → ℕ) (e : Fin (m+1) → ℕ)
    (y : A) (x : Fin m → A) :
    (CompactLogJetIdeal.polynomialIdeal c T e).map
      (MvPolynomial.aeval (Fin.cases y x)).toRingHom =
        ∏ j, logarithmicIdeal (c j) y x T e := by
  unfold CompactLogJetIdeal.polynomialIdeal
  change Ideal.mapHom (MvPolynomial.aeval (Fin.cases y x)).toRingHom _ = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact map_powerIdeal_aeval (c j) T e y x

theorem map_polynomialIdeal_eq_selected {J : Type*} [Fintype J] {m : ℕ}
    (c : J → Fin m → ℂ) (hc : Function.Injective c)
    (T : Fin m → ℕ) (e : Fin (m+1) → ℕ) (y : A) (x : Fin m → A) (j : J)
    (hy : CurveLocalOrder.residueAugmentation ℂ A y = 1)
    (hx : ∀ i, CurveLocalOrder.residueAugmentation ℂ A (x i) = c j i) :
    (CompactLogJetIdeal.polynomialIdeal c T e).map
      (MvPolynomial.aeval (Fin.cases y x)).toRingHom = logarithmicIdeal (c j) y x T e := by
  classical
  rw [map_polynomialIdeal]
  apply Finset.prod_eq_single j
  · intro k _ hkj
    rw [Ideal.one_eq_top]
    rw [← map_powerIdeal_aeval]
    exact map_powerIdeal_eq_top_of_ne c hc T e y x j k hkj hy hx
  · simp

theorem map_polynomialIdeal_eq_top_outside {J : Type*} [Fintype J] {m : ℕ}
    (c : J → Fin m → ℂ) (T : Fin m → ℕ) (e : Fin (m+1) → ℕ)
    (y : A) (x : Fin m → A)
    (hout : ¬ ∃ j, CurveLocalOrder.residueAugmentation ℂ A y = 1 ∧
      ∀ i, CurveLocalOrder.residueAugmentation ℂ A (x i) = c j i) :
    (CompactLogJetIdeal.polynomialIdeal c T e).map
      (MvPolynomial.aeval (Fin.cases y x)).toRingHom = ⊤ := by
  rw [map_polynomialIdeal]
  rw [← Ideal.one_eq_top]
  apply Finset.prod_eq_one
  intro j _
  rw [Ideal.one_eq_top]
  exact logarithmicIdeal_eq_top_of_residue_ne (c j) T e y x (fun h => hout ⟨j, h⟩)

end PiExponent.JetProductLocalization

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.LocalAlgebra.FiniteSupportLocalIso ===
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.SectionOpens
variable {X : Scheme.{0}}

def openSectionModule (M : X.Modules) (U : X.Opens) : ModuleCat Γ(X,⊤) := by
  letI := Module.compHom Γ(M,U) (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
  exact ModuleCat.of Γ(X,⊤) Γ(M,U)

def openSectionRestriction (M : X.Modules) (U : X.Opens) :
    Γ(M,⊤) →ₗ[Γ(X,⊤)] openSectionModule M U where
  toFun := M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  map_add' := map_add _
  map_smul' := fun r s => M.map_smul _ r s

def disjointSupportCoverEquiv (M : X.Modules) {ι : Type*} (D : ι → X.Opens)
    (hcover : ⊤ ≤ ⨆ i, D i)
    (hz : ∀ i j, i ≠ j → Subsingleton Γ(M,D i ⊓ D j)) :
    Γ(M,⊤) ≃ₗ[Γ(X,⊤)] ((i : ι) → openSectionModule M (D i)) := by
  let F : (X : TopCat).Sheaf AddCommGrpCat :=
    (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let f := LinearMap.pi (fun i => openSectionRestriction M (D i))
  apply LinearEquiv.ofBijective f
  constructor
  · intro s t h
    apply F.eq_of_locally_eq' D ⊤ (fun _ => homOfLE le_top) hcover s t
    intro i
    exact congrFun h i
  · intro s
    have hc : TopCat.Presheaf.IsCompatible F.obj D s := by
      intro i j
      by_cases h : i = j
      · subst j; rfl
      · let : Subsingleton (F.obj.obj (op (D i ⊓ D j))) := hz i j h
        exact Subsingleton.elim _ _
    obtain ⟨t,ht,_⟩ := F.existsUnique_gluing' D ⊤ (fun _ => homOfLE le_top) hcover s hc
    exact ⟨t,funext ht⟩

def openSectionIso (M N : X.Modules) (U : X.Opens)
    (e : M.restrict U.ι ≅ N.restrict U.ι) :
    openSectionModule M U ≃ₗ[Γ(X,⊤)] openSectionModule N U := by
  let etop := ((Scheme.Modules.toPresheaf U.toScheme).mapIso e).app (op ⊤)
  let a := (M.restrictAppIso U.ι ⊤).symm ≪≫ etop ≪≫ N.restrictAppIso U.ι ⊤
  have E : openSectionModule M (U.ι ''ᵁ ⊤) ≃ₗ[Γ(X,⊤)]
      openSectionModule N (U.ι ''ᵁ ⊤) := by
    refine { toFun := fun x => a.hom x
             invFun := fun x => a.inv x
             left_inv := by intro s; exact ConcreteCategory.congr_hom a.hom_inv_id s
             right_inv := by intro s; exact ConcreteCategory.congr_hom a.inv_hom_id s
             map_add' := map_add _
             map_smul' := ?_ }
    intro r s
    change Γ(M,U.ι ''ᵁ ⊤) at s
    change (N.restrictAppIso U.ι ⊤).hom
        (e.hom.app ⊤ ((M.restrictAppIso U.ι ⊤).inv
          ((X.presheaf.map (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op r) • s))) =
      (X.presheaf.map (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op r) • a.hom s
    rw [Scheme.Modules.smul_restrictAppIso_inv_apply,e.hom.app_smul,
      Scheme.Modules.smul_restrictAppIso_hom_apply]
    simp only [← ConcreteCategory.comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  have htop : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
    rw [Scheme.Hom.image_top_eq_opensRange,Scheme.Opens.opensRange_ι]
  exact htop ▸ E

def finiteSupportLocallyIsoGlobal (M N : X.Modules) (S : Set X)
    (hfin : S.Finite) (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hM : ∀ x ∉ S, Subsingleton (M.presheaf.stalk x))
    (hN : ∀ x ∉ S, Subsingleton (N.presheaf.stalk x))
    (hloc : ∀ x ∈ S, ∃ U : X.Opens, x ∈ U ∧ Nonempty (M.restrict U.ι ≅ N.restrict U.ι)) :
    Γ(M,⊤) ≃ₗ[Γ(X,⊤)] Γ(N,⊤) := by
  classical
  choose U hx he using fun x : S => hloc x x.property
  let e : ∀ x : S, M.restrict (U x).ι ≅ N.restrict (U x).ι := fun x => (he x).some
  have hc : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    exact hfin.isClosed_biUnion hclosed
  have hcx (x : S) : IsClosed (S \ {x.val}) := by
    rw [← Set.biUnion_of_singleton (S \ {x.val})]
    exact (hfin.subset Set.sdiff_subset).isClosed_biUnion (fun y hy => hclosed y hy.1)
  let V : S → X.Opens := fun x => U x ⊓ ⟨(S \ {x.val})ᶜ,(hcx x).isOpen_compl⟩
  let D : Option S → X.Opens := fun x => match x with
    | none => ⟨Sᶜ,hc.isOpen_compl⟩
    | some x => V x
  have hV (x : S) : x.val ∈ V x := ⟨hx x,fun h => h.2 rfl⟩
  have hcover : ⊤ ≤ ⨆ i, D i := by
    intro x _
    by_cases hs : x ∈ S
    · exact Opens.mem_iSup.mpr ⟨some ⟨x,hs⟩,hV ⟨x,hs⟩⟩
    · exact Opens.mem_iSup.mpr ⟨none,hs⟩
  have honly (x : X) (hs : x ∈ S) (i : Option S) (hi : x ∈ D i) :
      i = some ⟨x,hs⟩ := by
    cases i with
    | none => exact (hi hs).elim
    | some y =>
      congr 1
      apply Subtype.ext
      by_contra hne
      exact hi.2 ⟨hs,fun h => hne h.symm⟩
  have hz (P : X.Modules) (hP : ∀ x ∉ S, Subsingleton (P.presheaf.stalk x)) :
      ∀ i j, i ≠ j → Subsingleton Γ(P,D i ⊓ D j) := by
    intro i j hij
    apply FiniteSupport.sections_subsingleton_of_stalks
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj P)
    intro x hx
    apply hP
    intro hs
    exact hij ((honly x hs i hx.1).trans (honly x hs j hx.2).symm)
  have eD (i : Option S) : openSectionModule M (D i) ≃ₗ[Γ(X,⊤)] openSectionModule N (D i) := by
    cases i with
    | none =>
      letI : Subsingleton (openSectionModule M (D none)) := by
        change Subsingleton Γ(M,D none)
        exact FiniteSupport.sections_subsingleton_of_stalks
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) _ (fun x hx => hM x hx)
      letI : Subsingleton (openSectionModule N (D none)) := by
        change Subsingleton Γ(N,D none)
        exact FiniteSupport.sections_subsingleton_of_stalks
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj N) _ (fun x hx => hN x hx)
      exact LinearEquiv.ofSubsingleton _ _
    | some x =>
      let hVu : V x ≤ U x := inf_le_left
      let nest (P : X.Modules) : (P.restrict (U x).ι).restrict (X.homOfLE hVu) ≅ P.restrict (V x).ι :=
        ((Scheme.Modules.restrictFunctorComp (X.homOfLE hVu) (U x).ι).app P).symm ≪≫
          (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι hVu)).app P
      exact openSectionIso M N (V x) ((nest M).symm ≪≫
        (Scheme.Modules.restrictFunctor (X.homOfLE hVu)).mapIso (e x) ≪≫ nest N)
  exact (disjointSupportCoverEquiv M D hcover (hz M hM)).trans
    ((LinearEquiv.piCongrRight eD).trans (disjointSupportCoverEquiv N D hcover (hz N hN)).symm)

end
end PiExponentSeshadri.Geometry

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationDegree ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.SectionOpens
variable {X : Scheme.{0}}

lemma cokernel_stalk_subsingleton {M N : X.Modules} (s : M ⟶ N) (x : X)
    (hx : x ∈ isoOpen s) :
    Subsingleton ((cokernel s).presheaf.stalk x) := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf ⋙
    TopCat.Sheaf.forget AddCommGrpCat X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat x
  let : F.PreservesZeroMorphisms := by
    constructor
    intro M N
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map (0 : M ⟶ N)).hom = 0
    rw [Functor.map_zero]
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map 0 = 0
    exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map_zero _ _
  let : PreservesColimitsOfSize.{0,0} F := by
    refine @comp_preservesColimits _ _ _ _ _ _ _ _ ?_ ?_
    · exact PiExponentSeshadri.ModuleSheafExact.toSheafPreservesColimits X.ringCatSheaf
    · exact inferInstanceAs (PreservesColimitsOfSize.{0,0}
        (TopCat.Sheaf.forget AddCommGrpCat.{0} (X : TopCat) ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x))
  obtain ⟨U,hx,hU⟩ := (mem_isoOpen_iff s x).mp hx
  let := hU
  let : IsIso (F.map s) := stalk_isIso_of_restrict s U.ι ⟨x,hx⟩
  have hz : IsZero (F.obj (cokernel s)) :=
    (isZero_cokernel_of_epi (F.map s)).of_iso (PreservesCokernel.iso F s)
  exact AddCommGrpCat.subsingleton_of_isZero hz

theorem finite_closed_complement [IsIntegral X] [IsNoetherian X]
    (hd : topologicalKrullDim X ≤ 1) (U : X.Opens) (hU : U ≠ ⊥) :
    ((U : Set X)ᶜ).Finite ∧ ∀ x ∉ U, IsClosed ({x} : Set X) := by
  have hproper : (U : Set X)ᶜ ≠ Set.univ := by
    intro he
    apply hU
    apply SetLike.coe_injective
    simpa using he
  refine ⟨proper_closed_finite_of_dimension_one hd U.isOpen.isClosed_compl hproper, ?_⟩
  intro x hx
  have hc : closure ({x} : Set X) ⊆ (U : Set X)ᶜ :=
    closure_minimal (Set.singleton_subset_iff.mpr hx) U.isOpen.isClosed_compl
  have hsub : (closure ({x} : Set X)).Subsingleton :=
    proper_irreducible_closed_subsingleton hd isClosed_closure
      isIrreducible_singleton.closure (fun he => hproper (Set.eq_univ_of_univ_subset (he ▸ hc)))
  have he : closure ({x} : Set X) = {x} := by
    apply Set.Subset.antisymm
    · intro y hy
      exact hsub hy (subset_closure (Set.mem_singleton x))
    · exact subset_closure
  exact he ▸ isClosed_closure

theorem stalk_subsingleton_of_localIso (M N : X.Modules) (x : X)
    (U : X.Opens) (hx : x ∈ U) (e : M.restrict U.ι ≅ N.restrict U.ι)
    [Subsingleton (N.presheaf.stalk x)] : Subsingleton (M.presheaf.stalk x) := by
  let a := (Scheme.Modules.restrictStalkNatIso U.ι ⟨x,hx⟩).app M
  let b := (Scheme.Modules.restrictStalkNatIso U.ι ⟨x,hx⟩).app N
  let d := (Scheme.Modules.toPresheaf U.toScheme ⋙
    TopCat.Presheaf.stalkFunctor Ab (⟨x,hx⟩ : U.toScheme)).mapIso e
  let c := a.symm ≪≫ d ≪≫ b
  constructor
  intro s t
  apply (ConcreteCategory.bijective_of_isIso c.hom).injective
  exact Subsingleton.elim (α := N.presheaf.stalk x) _ _

theorem tensor_stalk_subsingleton (M : X.Modules) (L : LineBundle X) (x : X)
    [Subsingleton (M.presheaf.stalk x)] :
    Subsingleton ((moduleTensor X M L.sheaf).presheaf.stalk x) := by
  obtain ⟨U,hx,⟨e⟩⟩ := L.locallyRankOne x
  exact stalk_subsingleton_of_localIso _ M x U hx
    ((moduleTensorRestrictFrame U L.sheaf e).app M)

theorem finite_support_euler (p : X ⟶ Spec (.of ℂ)) (M : X.Modules)
    (S : Set X) (hfin : S.Finite)
    (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (M.presheaf.stalk x)) (d : ℕ) :
    eulerCharacteristic p d M =
      letI := Module.compHom Γ(M,⊤) (baseScalars p)
      (Module.finrank ℂ Γ(M,⊤) : ℤ) := by
  let : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) :=
    PiExponentSeshadri.FiniteSupport.finite_closed_support_flasque _ S hfin hclosed hsupp
  unfold eulerCharacteristic
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul, cohomologyDimension_zero]
  · intro n hn hn0
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    let : Subsingleton (cohomology M (j+1)) := ⟨fun x y =>
      (PiExponentSeshadri.FlasqueCohomology.flasque_ext_zero X.ringCatSheaf j M x).trans
        (PiExponentSeshadri.FlasqueCohomology.flasque_ext_zero X.ringCatSheaf j M y).symm⟩
    simp [cohomologyDimension, Module.finrank_zero_of_subsingleton]
  · simp

theorem finite_support_tensor_euler (p : X ⟶ Spec (.of ℂ)) (M : X.Modules)
    (L : LineBundle X) (S : Set X) (hfin : S.Finite)
    (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (M.presheaf.stalk x)) (d : ℕ) :
    eulerCharacteristic p d (moduleTensor X M L.sheaf) = eulerCharacteristic p d M := by
  have ht (x : X) (hx : x ∉ S) :
      Subsingleton ((moduleTensor X M L.sheaf).presheaf.stalk x) := by
    let := hsupp x hx
    exact tensor_stalk_subsingleton M L x
  let e := finiteSupportLocallyIsoGlobal (moduleTensor X M L.sheaf) M S hfin hclosed ht hsupp
    (fun x _ => by
      obtain ⟨U,hx,⟨e⟩⟩ := L.locallyRankOne x
      exact ⟨U,hx,⟨(moduleTensorRestrictFrame U L.sheaf e).app M⟩⟩)
  let := Module.compHom Γ(moduleTensor X M L.sheaf,⊤) (baseScalars p)
  let := Module.compHom Γ(M,⊤) (baseScalars p)
  let ec : Γ(moduleTensor X M L.sheaf,⊤) ≃ₗ[ℂ] Γ(M,⊤) :=
    { e.toAddEquiv with
      map_smul' := fun r x => e.map_smul (baseScalars p r) x }
  rw [finite_support_euler p _ S hfin hclosed ht,
    finite_support_euler p M S hfin hclosed hsupp]
  exact_mod_cast ec.finrank_eq

theorem cokernel_tensor_euler [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of ℂ)) (hd : topologicalKrullDim X ≤ 1)
    {M N : X.Modules} (u : M ⟶ N) (hu : isoOpen u ≠ ⊥) (L : LineBundle X) (d : ℕ) :
    eulerCharacteristic p d (moduleTensor X (cokernel u) L.sheaf) =
      eulerCharacteristic p d (cokernel u) := by
  obtain ⟨hfin,hclosed⟩ := finite_closed_complement hd (isoOpen u) hu
  exact finite_support_tensor_euler p _ L (isoOpen u : Set X)ᶜ hfin hclosed
    (fun x hx => cokernel_stalk_subsingleton u x (not_not.mp hx)) d

end PiExponent.CurveNormalizationDegree

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.CurveNormalizationEuler ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite PiExponentSeshadri.Geometry PiExponentSeshadri.SectionOpens
variable {X : Scheme.{0}}

def LowCohomologyFinite (p : X ⟶ Spec (.of ℂ)) (M : X.Modules) : Prop :=
  ∀ n ≤ 1, letI := Module.compHom (cohomology M n) (baseScalars p)
    FiniteDimensional ℂ (cohomology M n)

theorem lowCohomologyFinite_of_iso (p : X ⟶ Spec (.of ℂ))
    {M N : X.Modules} (e : M ≅ N) (h : LowCohomologyFinite p N) :
    LowCohomologyFinite p M := by
  intro n hn
  let := Module.compHom (cohomology M n) (baseScalars p)
  let := Module.compHom (cohomology N n) (baseScalars p)
  let := h n hn
  exact Module.Finite.of_surjective (cohomologyIso p e n).symm.toLinearMap
    (cohomologyIso p e n).symm.surjective

theorem finite_support_positive_cohomology (M : X.Modules)
    (S : Set X) (hfin : S.Finite) (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (M.presheaf.stalk x)) (n : ℕ) :
    Subsingleton (cohomology M (n+1)) := by
  let : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) :=
    PiExponentSeshadri.FiniteSupport.finite_closed_support_flasque _ S hfin hclosed hsupp
  exact ⟨fun x y =>
    (PiExponentSeshadri.FlasqueCohomology.flasque_ext_zero X.ringCatSheaf n M x).trans
      (PiExponentSeshadri.FlasqueCohomology.flasque_ext_zero X.ringCatSheaf n M y).symm⟩

private theorem finite_middle {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K U] [Module.Finite K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (h : Function.Exact f g) :
    Module.Finite K V := by
  have he : Function.Exact f g.rangeRestrict := by
    intro x
    rw [Subtype.ext_iff]
    exact h x
  exact Module.Finite.of_exact he g.surjective_rangeRestrict

theorem finite_supported_quotient (p : X ⟶ Spec (.of ℂ))
    (T : ShortComplex X.Modules) (hT : T.ShortExact)
    (h₁ : LowCohomologyFinite p T.X₁) (h₂ : LowCohomologyFinite p T.X₂)
    (S : Set X) (hfin : S.Finite) (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (T.X₃.presheaf.stalk x)) :
    LowCohomologyFinite p T.X₃ := by
  intro n hn
  let := Module.compHom (cohomology T.X₃ n) (baseScalars p)
  cases n with
  | succ n =>
      let := finite_support_positive_cohomology T.X₃ S hfin hclosed hsupp n
      infer_instance
  | zero =>
      let := sheafComplexLinear p
      let : Module.Finite ℂ (Ext (structureSheaf X) T.X₂ 0) := by
        change @Module.Finite ℂ (cohomology T.X₂ 0) _ _ (complexExtModule p T.X₂ 0)
        rw [complexExtModule_eq]
        exact h₂ 0 (by omega)
      let : Module.Finite ℂ (Ext (structureSheaf X) T.X₁ (0+1)) := by
        change @Module.Finite ℂ (cohomology T.X₁ 1) _ _ (complexExtModule p T.X₁ 1)
        rw [complexExtModule_eq]
        exact h₁ 1 le_rfl
      have he := finite_middle
        (PiExponentSeshadri.Cohomology.cohomologyMap₂ (K := ℂ) (structureSheaf X) (S := T) 0)
        (PiExponentSeshadri.Cohomology.cohomologyBoundary (K := ℂ) (structureSheaf X) hT 0)
        (PiExponentSeshadri.Cohomology.cohomology_exact₃ (K := ℂ) (structureSheaf X) hT 0)
      change @Module.Finite ℂ (cohomology T.X₃ 0) _ _ (complexExtModule p T.X₃ 0) at he
      rw [complexExtModule_eq] at he
      exact he

theorem generic_extension_tensor_euler [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of ℂ)) (hd : topologicalKrullDim X ≤ 1)
    (B : X.Modules) (u : structureSheaf X ⟶ B) [Mono u]
    (hu : isoOpen u ≠ ⊥) (L : LineBundle X)
    (hO : LowCohomologyFinite p (structureSheaf X))
    (hB : LowCohomologyFinite p B) (hL : LowCohomologyFinite p L.sheaf)
    (hBL : LowCohomologyFinite p (moduleTensor X B L.sheaf))
    [Subsingleton (cohomology (structureSheaf X) 2)]
    [Subsingleton (cohomology L.sheaf 2)] :
    eulerCharacteristic p 1 (moduleTensor X B L.sheaf) - eulerCharacteristic p 1 B =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  let T := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
  have hT : T.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel T (cokernelIsCokernel u) }
  let TL := T.map (moduleTensorRightFunctor L.sheaf)
  have hTL : TL.ShortExact := moduleTensorRightFunctor_shortExact L T hT
  let S : Set X := (isoOpen u : Set X)ᶜ
  obtain ⟨hfin,hclosed⟩ := finite_closed_complement hd (isoOpen u) hu
  have hsupp (x : X) (hx : x ∉ S) : Subsingleton ((cokernel u).presheaf.stalk x) :=
    cokernel_stalk_subsingleton u x (not_not.mp hx)
  have hsuppt (x : X) (hx : x ∉ S) :
      Subsingleton ((moduleTensor X (cokernel u) L.sheaf).presheaf.stalk x) := by
    let := hsupp x hx
    exact tensor_stalk_subsingleton _ L x
  have hOL := lowCohomologyFinite_of_iso p (moduleTensorUnit L.sheaf) hL
  have hQ := finite_supported_quotient p T hT hO hB S hfin hclosed hsupp
  have hQL := finite_supported_quotient p TL hTL hOL hBL S hfin hclosed hsuppt
  let : Subsingleton (cohomology (moduleTensor X (structureSheaf X) L.sheaf) 2) := by
    let := Module.compHom (cohomology (moduleTensor X (structureSheaf X) L.sheaf) 2) (baseScalars p)
    let := Module.compHom (cohomology L.sheaf 2) (baseScalars p)
    exact (cohomologyIso p (moduleTensorUnit L.sheaf) 2).injective.subsingleton
  let : Subsingleton (cohomology TL.X₁ (1+1)) := by
    change Subsingleton (cohomology (moduleTensor X (structureSheaf X) L.sheaf) 2)
    infer_instance
  have h₀ := eulerCharacteristic_add p hT 1 hO hB hQ
  have h₁ := eulerCharacteristic_add p hTL 1 hOL hBL hQL
  change eulerCharacteristic p 1 B = eulerCharacteristic p 1 (structureSheaf X) +
    eulerCharacteristic p 1 (cokernel u) at h₀
  change eulerCharacteristic p 1 (moduleTensor X B L.sheaf) =
    eulerCharacteristic p 1 (moduleTensor X (structureSheaf X) L.sheaf) +
    eulerCharacteristic p 1 (moduleTensor X (cokernel u) L.sheaf) at h₁
  rw [eulerCharacteristic_iso p (moduleTensorUnit L.sheaf),
    cokernel_tensor_euler p hd u hu L 1] at h₁
  omega

end PiExponent.CurveNormalizationDegree

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationUnit ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.SectionOpens
variable {X Y : Scheme.{0}}

def unitMap (f : Y ⟶ X) : structureSheaf X ⟶
    (Scheme.Modules.pushforward f).obj (structureSheaf Y) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

theorem unitMap_mono (f : Y ⟶ X) [IsReduced X] [QuasiCompact f] [IsDominant f] :
    Mono (unitMap f) := by
  let : IsSchemeTheoreticallyDominant f := IsSchemeTheoreticallyDominant.of_isDominant f
  have h : Mono (unitMap f).val := by
    apply PresheafOfModules.mono_of_injective
    intro U
    exact f.app_injective U.unop
  exact (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map h

theorem dominant_of_iso_restrict [IsIntegral X] (f : Y ⟶ X)
    (U : X.Opens) (hU : U ≠ ⊥) [IsIso (f ∣_ U)] : IsDominant f := by
  have hne : (U : Set X).Nonempty := by
    by_contra hn
    apply hU
    apply SetLike.coe_injective
    exact Set.not_nonempty_iff_eq_empty.mp hn
  let : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense hne)
  have : IsDominant ((f ⁻¹ᵁ U).ι ≫ f) := by
    rw [← morphismRestrict_ι]
    infer_instance
  exact IsDominant.of_comp (f ⁻¹ᵁ U).ι f

theorem unitMap_restrict_isIso (f : Y ⟶ X) (U : X.Opens) [IsIso (f ∣_ U)] :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map (unitMap f)) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  have h := morphismRestrict_app f U V
  have hiso : IsIso ((f ∣_ U).app V) := by infer_instance
  have : IsIso (f.app (U.ι ''ᵁ V) ≫
      Y.presheaf.map (eqToHom (image_morphismRestrict_preimage f U V)).op) := by
    rw [← h]
    exact hiso
  have : IsIso (f.app (U.ι ''ᵁ V)) :=
    (isIso_comp_right_iff (f.app (U.ι ''ᵁ V))
      (Y.presheaf.map (eqToHom (image_morphismRestrict_preimage f U V)).op)).mp inferInstance
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ConcreteCategory.bijective_of_isIso (f.app (U.ι ''ᵁ V))

theorem unitMap_isoOpen_ne_bot (f : Y ⟶ X) (U : X.Opens)
    (hU : U ≠ ⊥) [IsIso (f ∣_ U)] : isoOpen (unitMap f) ≠ ⊥ := by
  have hle : U ≤ isoOpen (unitMap f) := by
    intro x hx
    exact (mem_isoOpen_iff _ x).mpr ⟨U,hx,unitMap_restrict_isIso f U⟩
  intro h
  exact hU (le_antisymm (h ▸ hle) bot_le)

def pushforwardPullbackIso (f : Y ⟶ X) (L : LineBundle X) :
    moduleTensor X ((Scheme.Modules.pushforward f).obj (structureSheaf Y)) L.sheaf ≅
      (Scheme.Modules.pushforward f).obj (L.pullback f).sheaf :=
  ProjectionFormula.iso f (structureSheaf Y) L ≪≫
    (Scheme.Modules.pushforward f).mapIso (moduleTensorUnit (L.pullback f).sheaf)

end PiExponent.CurveNormalizationDegree

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationInvariance ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationDegree
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X Y : Scheme.{0}}

theorem lowCohomologyFinite_pushforward (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (p : X ⟶ Spec (.of ℂ))
    (M : Y.Modules) [M.IsFinitePresentation]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (hM : LowCohomologyFinite (f ≫ p) M) :
    LowCohomologyFinite p ((Scheme.Modules.pushforward f).obj M) := by
  let : M.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose.isQuasicoherent
  let : ((Scheme.Modules.pushforward f).obj M).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((Scheme.Modules.pushforward f).obj M)).choose.isQuasicoherent
  intro n hn
  apply CurveFinitePushforwardCohomology.finiteDimensional_pushforward
    f (baseScalars p) M U V hU hV hcover n hn
  have hm := hM n hn
  rw [CurveFinitePushforwardCohomology.baseScalars_comp] at hm
  exact hm

theorem pullback_euler_degree_of_open_iso [IsIntegral X]
    [IsNoetherian X] [IsNoetherian Y] (f : Y ⟶ X) [IsFinite f]
    (p : X ⟶ Spec (.of ℂ)) (hd : topologicalKrullDim X ≤ 1)
    (W : X.Opens) (hW : W ≠ ⊥) [IsIso (f ∣_ W)]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (L : LineBundle X)
    (hO : LowCohomologyFinite p (structureSheaf X))
    (hL : LowCohomologyFinite p L.sheaf)
    (hOY : LowCohomologyFinite (f ≫ p) (structureSheaf Y))
    (hLY : LowCohomologyFinite (f ≫ p) (L.pullback f).sheaf)
    [Subsingleton (cohomology (structureSheaf X) 2)]
    [Subsingleton (cohomology L.sheaf 2)] :
    eulerCharacteristic (f ≫ p) 1 (L.pullback f).sheaf -
        eulerCharacteristic (f ≫ p) 1 (structureSheaf Y) =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  let : IsDominant f := dominant_of_iso_restrict f W hW
  let : Mono (unitMap f) := unitMap_mono f
  let : (structureSheaf Y).IsFinitePresentation :=
    GeometrySupport.LineBundleCoherent.structureSheaf_isFinitePresentation
  let : (L.pullback f).sheaf.IsFinitePresentation :=
    GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation (L.pullback f)
  let : (structureSheaf Y).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (structureSheaf Y)).choose.isQuasicoherent
  let : ((Scheme.Modules.pushforward f).obj (structureSheaf Y)).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((Scheme.Modules.pushforward f).obj (structureSheaf Y))).choose.isQuasicoherent
  let : ((Scheme.Modules.pushforward f).obj (L.pullback f).sheaf).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((Scheme.Modules.pushforward f).obj (L.pullback f).sheaf)).choose.isQuasicoherent
  have hB := lowCohomologyFinite_pushforward f p (structureSheaf Y) U V hU hV hcover hOY
  have hPL := lowCohomologyFinite_pushforward f p (L.pullback f).sheaf U V hU hV hcover hLY
  have hBL := lowCohomologyFinite_of_iso p (pushforwardPullbackIso f L) hPL
  have h := generic_extension_tensor_euler p hd
    ((Scheme.Modules.pushforward f).obj (structureSheaf Y)) (unitMap f)
    (unitMap_isoOpen_ne_bot f W hW) L hO hB hL hBL
  rw [eulerCharacteristic_iso p (pushforwardPullbackIso f L)] at h
  rw [CurveFinitePushforwardCohomology.euler_one_pushforward f p
    (L.pullback f).sheaf U V hU hV hcover,
    CurveFinitePushforwardCohomology.euler_one_pushforward f p
      (structureSheaf Y) U V hU hV hcover] at h
  exact h

theorem pullback_euler_degree [IsIntegral X] [IsIntegral Y]
    [IsNoetherian X] [IsNoetherian Y] (f : Y ⟶ X) [IsFinite f]
    (e : Y.functionField ≃+* X.functionField)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Y.fromSpecStalk (genericPoint Y) ≫ f = X.fromSpecStalk (genericPoint X))
    (p : X ⟶ Spec (.of ℂ)) (hd : topologicalKrullDim X ≤ 1)
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (L : LineBundle X)
    (hO : LowCohomologyFinite p (structureSheaf X))
    (hL : LowCohomologyFinite p L.sheaf)
    (hOY : LowCohomologyFinite (f ≫ p) (structureSheaf Y))
    (hLY : LowCohomologyFinite (f ≫ p) (L.pullback f).sheaf)
    [Subsingleton (cohomology (structureSheaf X) 2)]
    [Subsingleton (cohomology L.sheaf 2)] :
    eulerCharacteristic (f ≫ p) 1 (L.pullback f).sheaf -
        eulerCharacteristic (f ≫ p) 1 (structureSheaf Y) =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  obtain ⟨W,hW,hiso⟩ := BirationalOpenIso.exists_open_iso_of_generic_inverse f e he
  let := hiso
  have hw : W ≠ ⊥ := by
    intro hw
    simp only [hw, TopologicalSpace.Opens.mem_bot] at hW
  exact pullback_euler_degree_of_open_iso f p hd W hw U V hU hV hcover L hO hL hOY hLY

end PiExponent.CurveNormalizationDegree

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationProjective ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open CurveNormalizationModel

variable {X : Scheme.{0}} [IsIntegral X]
variable {σ : Type} [Finite σ] [Nonempty σ]
variable {E : Type} [Field E] [Algebra ℂ E]

theorem parameterCurve_pullback_euler_degree
    (p : X ⟶ Spec (.of ℂ)) [IsProper p]
    (j : X ⟶ ProjectiveO1.projectiveSpace ℂ σ) [IsClosedImmersion j]
    (hj : j ≫ polynomialProjectiveProjection ℂ σ = p)
    (hd : topologicalKrullDim X ≤ 1)
    (f : E) (hf : Transcendental ℂ f)
    [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
    (g : parameterCurve f hf ⟶ X) [IsFinite g]
    (hg : g ≫ p = parameterCurveStructureMap f hf)
    (W : X.Opens) (hW : W ≠ ⊥) [IsIso (g ∣_ W)] (L : LineBundle X) :
    eulerCharacteristic (parameterCurveStructureMap f hf) 1 (L.pullback g).sheaf -
        eulerCharacteristic (parameterCurveStructureMap f hf) 1
          (structureSheaf (parameterCurve f hf)) =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  let : Fintype σ := Fintype.ofFinite σ
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  let : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from p]
    infer_instance
  let : (structureSheaf X).IsFinitePresentation :=
    GeometrySupport.LineBundleCoherent.structureSheaf_isFinitePresentation
  let : (structureSheaf X).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (structureSheaf X)).choose.isQuasicoherent
  let : L.sheaf.IsFinitePresentation :=
    GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  obtain ⟨U,V,hU,hV,hcover⟩ :=
    ProjectiveCurveTwoAffine.two_affine_cover_of_closed_embedding j hd
  let : Subsingleton (cohomology (structureSheaf X) 2) :=
    CurveTwoAffineVanishing.cohomology_subsingleton U V hU hV hcover _ 2 le_rfl
  let : Subsingleton (cohomology L.sheaf 2) :=
    CurveTwoAffineVanishing.cohomology_subsingleton U V hU hV hcover _ 2 le_rfl
  have hO : LowCohomologyFinite p (structureSheaf X) := fun n _ =>
    ProjectiveFiniteCoordinates.projectiveOver_cohomology_finite p j hj _ n
  have hL : LowCohomologyFinite p L.sheaf := fun n _ =>
    ProjectiveFiniteCoordinates.projectiveOver_cohomology_finite p j hj _ n
  have hOY : LowCohomologyFinite (g ≫ p) (structureSheaf (parameterCurve f hf)) := by
    rw [hg]
    exact parameterCurve_finiteLineCohomology f hf ((parameterCurvePolarization f hf).pow 0)
  have hLY : LowCohomologyFinite (g ≫ p) (L.pullback g).sheaf := by
    rw [hg]
    exact parameterCurve_finiteLineCohomology f hf (L.pullback g)
  simpa only [hg] using
    pullback_euler_degree_of_open_iso g p hd W hW U V hU hV hcover L hO hL hOY hLY

theorem parameterCurve_pullback_euler_degree_of_ample
    (p : X ⟶ Spec (.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (hd : topologicalKrullDim X ≤ 1)
    (f : E) (hf : Transcendental ℂ f)
    [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
    (g : parameterCurve f hf ⟶ X) [IsFinite g]
    (hg : g ≫ p = parameterCurveStructureMap f hf)
    (W : X.Opens) (hW : W ≠ ⊥) [IsIso (g ∣_ W)] (L : LineBundle X) :
    eulerCharacteristic (parameterCurveStructureMap f hf) 1 (L.pullback g).sheaf -
        eulerCharacteristic (parameterCurveStructureMap f hf) 1
          (structureSheaf (parameterCurve f hf)) =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  classical
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := ⟨⟩
  obtain ⟨n,hn,τ,hτ,s,hs,hclosed⟩ := H.ample_projective_sections_noetherian p hH
  let : Fintype τ := hτ
  have : Nonempty τ := by
    have hx : genericPoint X ∈ (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) := by
      rw [hs]
      trivial
    obtain ⟨i,-⟩ := Opens.mem_iSup.mp hx
    exact ⟨i⟩
  let j : X ⟶ ProjectiveO1.projectiveSpace ℂ τ := sectionsMorphism (baseScalars p) s hs
  have : IsClosedImmersion j := hclosed
  have hj : j ≫ polynomialProjectiveProjection ℂ τ = p := by
    rw [← AmpleCohomologyFinite.projectiveBase_eq_polynomialProjectiveProjection]
    exact (sectionsMorphism_over (baseScalars p) s hs).trans (toSpec_scalarMap p)
  exact parameterCurve_pullback_euler_degree p j hj hd f hf g hg W hW L

theorem exists_intrinsic_normalization_preserving_degree
    (p : X ⟶ Spec (.of ℂ)) [IsProper p]
    (j : X ⟶ ProjectiveO1.projectiveSpace ℂ σ) [IsClosedImmersion j]
    (hj : j ≫ polynomialProjectiveProjection ℂ σ = p)
    (hdim : topologicalKrullDim X = 1) :
    letI := CurveNormalizationMorphism.structureFieldAlgebra p
    ∀ (f : X.functionField) (hf : Transcendental ℂ f),
      ∀ [FiniteDimensional (IntermediateField.adjoin ℂ {f}) X.functionField],
      ∃ g : parameterCurve f hf ⟶ X,
        g ≫ p = parameterCurveStructureMap f hf ∧
        parameterCurveGenericPoint f hf ≫ g = X.fromSpecStalk (genericPoint X) ∧
        IsFinite g ∧ ∀ L : LineBundle X,
          eulerCharacteristic (parameterCurveStructureMap f hf) 1 (L.pullback g).sheaf -
              eulerCharacteristic (parameterCurveStructureMap f hf) 1
                (structureSheaf (parameterCurve f hf)) =
            eulerCharacteristic p 1 L.sheaf -
              eulerCharacteristic p 1 (structureSheaf X) := by
  let := CurveNormalizationMorphism.structureFieldAlgebra p
  intro f hf hfinite
  obtain ⟨g,hg,hgeneric,hgfinite,W,hW,hiso⟩ :=
    CurveNormalizationMorphism.exists_intrinsic_normalization_morphism p hdim f hf
  let := hgfinite
  let := hiso
  have hw : W ≠ ⊥ := by
    intro hw
    simp only [hw, Opens.mem_bot] at hW
  exact ⟨g,hg,hgeneric,hgfinite,fun L =>
    parameterCurve_pullback_euler_degree p j hj hdim.le f hf g hg W hw L⟩

end PiExponent.CurveNormalizationDegree

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.LocalAlgebra.InvertibleIdealAway ===
section
namespace OAI

noncomputable section
namespace PiExponent.InvertibleIdealAway
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.InvertibleLocal
variable {X B C : Scheme.{0}}

private theorem isIso_of_comp_iso_hom {D : Type*} [Category D]
    {A B C : D} (f : A ⟶ B) (e : B ≅ C) (h : IsIso (f ≫ e.hom)) : IsIso f :=
  (isIso_comp_right_iff f e.hom).mp h

theorem restrictedInclusion_isIso_of_unit
    (I : X.IdealSheafData) (p : B ⟶ X)
    (J : LineBundle B) (ι : J.sheaf ⟶ structureSheaf B)
    (hJ : PresentsPullbackIdeal I p J ι)
    (U : B.Opens) (V : X.affineOpens) (hUV : U ≤ p ⁻¹ᵁ V.1)
    (hunit : (I.comap p).comap U.ι = ⊤) :
    IsIso (restrictedInclusion J ι U.ι) := by
  have : Mono ι := hJ.1
  let φ := restrictedInclusion J ι U.ι
  have : Mono φ := inferInstance
  apply PiExponentSeshadri.IdealModule.isIso_of_affine_app
  intro W
  have himage : ((φ.val.app (op W.1)).hom).range = ⊤ := by
    change ((restrictedInclusion J ι U.ι).val.app (op W.1)).hom.range = _
    rw [restricted_image_on_chart J ι hJ U.ι W V
      ((U.ι_image_le W.1).trans hUV), hunit]
    rfl
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · have : Mono φ.val := inferInstanceAs
      (Mono ((Scheme.Modules.toPresheafOfModules U.toScheme).map φ))
    exact PresheafOfModules.injective_of_mono φ.val (op W.1)
  · intro r
    have hr : r ∈ ((φ.val.app (op W.1)).hom).range := by
      rw [himage]
      trivial
    exact hr

theorem inclusion_isIso_of_comap_top
    (I : X.IdealSheafData) (p : B ⟶ X)
    (J : LineBundle B) (ι : J.sheaf ⟶ structureSheaf B)
    (hJ : PresentsPullbackIdeal I p J ι) (hunit : I.comap p = ⊤) : IsIso ι := by
  apply PiExponentSeshadri.SectionOpens.isIso_of_locally_isIso
  intro b
  obtain ⟨V, hV, hbV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show p b ∈ (⊤ : X.Opens) from trivial)
  let U := p ⁻¹ᵁ V
  have hi : IsIso (restrictedInclusion J ι U.ι) :=
    restrictedInclusion_isIso_of_unit I p J ι hJ U ⟨V, hV⟩ le_rfl (by
      rw [hunit, Scheme.IdealSheafData.comap_top])
  refine ⟨U, hbV, ?_⟩
  exact isIso_of_comp_iso_hom ((Scheme.Modules.restrictFunctor U.ι).map ι)
    (Scheme.Modules.restrictUnitIso U.ι) hi

theorem pullback_map_isIso_of_factors
    {M N : B.Modules} (ι : M ⟶ N) (g : C ⟶ B)
    (U : B.Opens) (h : C ⟶ U.toScheme) (hfac : h ≫ U.ι = g)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map ι)] :
    IsIso ((Scheme.Modules.pullback g).map ι) := by
  have : IsIso ((Scheme.Modules.pullback U.ι).map ι) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.ι) ι).mp inferInstance
  have : IsIso ((Scheme.Modules.pullback h).map ((Scheme.Modules.pullback U.ι).map ι)) :=
    inferInstance
  have hcomp : IsIso ((Scheme.Modules.pullback (h ≫ U.ι)).map ι) :=
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp h U.ι) ι).mp (by
      change IsIso ((Scheme.Modules.pullback h).map ((Scheme.Modules.pullback U.ι).map ι))
      infer_instance)
  exact hfac ▸ hcomp

theorem pullback_inclusion_isIso_of_avoids
    (I : X.IdealSheafData) (p : B ⟶ X)
    (J : LineBundle B) (ι : J.sheaf ⟶ structureSheaf B)
    (hJ : PresentsPullbackIdeal I p J ι) (g : C ⟶ B)
    (havoid : ∀ c, (g ≫ p) c ∉ I.support) :
    IsIso ((Scheme.Modules.pullback g).map ι) := by
  let V : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩
  let U : B.Opens := p ⁻¹ᵁ V
  have hunit : I.comap (U.ι ≫ p) = ⊤ :=
    CompactJetIdeal.restrict_eq_top_of_disjoint I (U.ι ≫ p) (fun u => u.property)
  have hpresent := presents_restrict_general I p J ι hJ U.ι
  have hinc : IsIso (restrictedInclusion J ι U.ι) :=
    inclusion_isIso_of_comap_top I (U.ι ≫ p) (restrictLineBundle J U.ι)
      (restrictedInclusion J ι U.ι) hpresent hunit
  have : IsIso ((Scheme.Modules.restrictFunctor U.ι).map ι) :=
    isIso_of_comp_iso_hom ((Scheme.Modules.restrictFunctor U.ι).map ι)
      (Scheme.Modules.restrictUnitIso U.ι) hinc
  have hrange : Set.range g ⊆ Set.range U.ι := by
    rintro _ ⟨c, rfl⟩
    exact ⟨⟨g c, havoid c⟩, rfl⟩
  let h : C ⟶ U.toScheme := IsOpenImmersion.lift U.ι g hrange
  exact pullback_map_isIso_of_factors ι g U h (IsOpenImmersion.lift_fac _ _ _)

def pullbackInclusion (J : LineBundle B) (ι : J.sheaf ⟶ structureSheaf B)
    (g : C ⟶ B) : (J.pullback g).sheaf ⟶ structureSheaf C :=
  (Scheme.Modules.pullback g).map ι ≫ (pullbackUnitIso g).hom

def pullbackIsoOfAvoids
    (I : X.IdealSheafData) (p : B ⟶ X)
    (J : LineBundle B) (ι : J.sheaf ⟶ structureSheaf B)
    (hJ : PresentsPullbackIdeal I p J ι) (g : C ⟶ B)
    (havoid : ∀ c, (g ≫ p) c ∉ I.support) :
    (J.pullback g).sheaf ≅ structureSheaf C := by
  exact @asIso C.Modules _ _ _ ((Scheme.Modules.pullback g).map ι)
    (pullback_inclusion_isIso_of_avoids I p J ι hJ g havoid) ≪≫ pullbackUnitIso g

def pullbackIsoOfComapTop
    (I : X.IdealSheafData) (p : B ⟶ X)
    (J : LineBundle B) (ι : J.sheaf ⟶ structureSheaf B)
    (hJ : PresentsPullbackIdeal I p J ι) (g : C ⟶ B)
    (hunit : I.comap (g ≫ p) = ⊤) :
    (J.pullback g).sheaf ≅ structureSheaf C := by
  apply pullbackIsoOfAvoids I p J ι hJ g
  intro c hc
  have hm : c ∈ (I.comap (g ≫ p)).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hc
  rw [hunit] at hm
  exact hm

end PiExponent.InvertibleIdealAway

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalSectionOrder ===
section
namespace OAI

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
universe u

namespace PiExponent.LocalSectionOrder

def localCoefficient
    {A : Type u} [CommRing A] {M : (Spec (CommRingCat.of A)).Modules}
    (e : M ≅ O (Spec (CommRingCat.of A)))
    (s : O (Spec (CommRingCat.of A)) ⟶ M) : A :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).hom (coefficient e s)

def localFrameChange
    {A : Type u} [CommRing A] {M : (Spec (CommRingCat.of A)).Modules}
    (e f : M ≅ O (Spec (CommRingCat.of A))) : Aˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom (frameChange e f)

theorem localCoefficient_change
    {A : Type u} [CommRing A] {M : (Spec (CommRingCat.of A)).Modules}
    (e f : M ≅ O (Spec (CommRingCat.of A)))
    (s : O (Spec (CommRingCat.of A)) ⟶ M) :
    localCoefficient f s = (localFrameChange e f : A) * localCoefficient e s := by
  unfold localCoefficient
  rw [coefficient_change e f s, map_mul]
  rfl

theorem zeroIdeal_frame_independent
    {A : Type u} [CommRing A] {M : (Spec (CommRingCat.of A)).Modules}
    (e f : M ≅ O (Spec (CommRingCat.of A)))
    (s : O (Spec (CommRingCat.of A)) ⟶ M) :
    Ideal.span {localCoefficient e s} = Ideal.span {localCoefficient f s} := by
  rw [localCoefficient_change e f,
    Ideal.span_singleton_mul_left_unit (localFrameChange e f).isUnit]

def sectionOrder
    {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {M : (Spec (CommRingCat.of A)).Modules}
    (e : M ≅ O (Spec (CommRingCat.of A)))
    (s : O (Spec (CommRingCat.of A)) ⟶ M) : ℕ∞ :=
  IsDiscreteValuationRing.addVal A (localCoefficient e s)

theorem sectionOrder_frame_independent
    {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {M : (Spec (CommRingCat.of A)).Modules}
    (e f : M ≅ O (Spec (CommRingCat.of A)))
    (s : O (Spec (CommRingCat.of A)) ⟶ M) :
    sectionOrder e s = sectionOrder f s := by
  unfold sectionOrder
  rw [localCoefficient_change e f, AddValuation.map_mul,
    IsDiscreteValuationRing.addVal_eq_zero_of_unit, zero_add]

theorem localCoefficient_eq_zero_iff
    {A : Type u} [CommRing A] {M : (Spec (CommRingCat.of A)).Modules}
    (e : M ≅ O (Spec (CommRingCat.of A)))
    (s : O (Spec (CommRingCat.of A)) ⟶ M) : localCoefficient e s = 0 ↔ s = 0 := by
  constructor
  · intro h
    have hc : coefficient e s = 0 := by
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom).1
      simpa only [localCoefficient, map_zero] using h
    have he : s ≫ e.hom = 0 := by
      ext U a
      change Γ(Spec (CommRingCat.of A), U) at a
      change (s ≫ e.hom).app U a = (0 : Γ(Spec (CommRingCat.of A), U))
      rw [end_apply, end_naturality]
      change a * (Spec (CommRingCat.of A)).presheaf.map _ (coefficient e s) = 0
      rw [hc, map_zero]
      exact mul_zero a
    apply (cancel_mono e.hom).mp
    simpa using he
  · intro h
    subst h
    unfold localCoefficient coefficient endValue
    rw [zero_comp]
    change (Scheme.ΓSpecIso (CommRingCat.of A)).hom (0 : Γ(Spec (CommRingCat.of A), ⊤)) = 0
    exact map_zero _

def zeroScheme
    {A : Type u} [CommRing A] {M : (Spec (CommRingCat.of A)).Modules}
    (e : M ≅ O (Spec (CommRingCat.of A)))
    (s : O (Spec (CommRingCat.of A)) ⟶ M) : Scheme :=
  Spec (CommRingCat.of (A ⧸ Ideal.span {localCoefficient e s}))

theorem zeroScheme_frame_independent
    {A : Type u} [CommRing A] {M : (Spec (CommRingCat.of A)).Modules}
    (e f : M ≅ O (Spec (CommRingCat.of A)))
    (s : O (Spec (CommRingCat.of A)) ⟶ M) : zeroScheme e s = zeroScheme f s := by
  unfold zeroScheme
  rw [zeroIdeal_frame_independent e f]

theorem zeroScheme_euler_eq_sectionOrder
    {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra ℂ A] [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A)]
    {M : (Spec (CommRingCat.of A)).Modules}
    (e : M ≅ O (Spec (CommRingCat.of A)))
    (s : O (Spec (CommRingCat.of A)) ⟶ M) (hs : s ≠ 0) (d : ℕ) :
    eulerCharacteristic
      (CurveZeroEuler.algebraStructureMap (A ⧸ Ideal.span {localCoefficient e s})) d
      (structureSheaf (zeroScheme e s)) = ((sectionOrder e s).toNat : ℤ) :=
  CurveZeroEuler.principal_zero_euler_eq_order ((localCoefficient_eq_zero_iff e s).not.mpr hs) d

end PiExponent.LocalSectionOrder

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveLocalCoefficients ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponentSeshadri.Projective PiExponentSeshadri.LineBundleGluing

namespace PiExponent.ProjectiveLocalCoefficients

variable {R A σ : Type} [CommRing R] [CommRing A]
noncomputable local instance inst_Geometry_ProjectiveLocalCoefficients_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

def normalizedMap (k : R →+* A) (z : σ → A) (i : σ) (hi : z i = 1) :
    Spec (CommRingCat.of A) ⟶ ProjectiveO1.projectiveSpace R σ :=
  fromUnitCoordinate (eval₂Hom k z) (by decide) (poly_X_mem i)
    (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : A)))

theorem chart_inverse_ratio (i j : σ) :
    (Proj.basicOpenIsoSpec (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).inv.appTop
      (ProjectiveO1.chartRatios i j) =
        (Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := R) i))).inv
          (chartCoordinate (R := R) i j) := by
  have h := ProjectiveO1.coordinateOpen_pullback (R := R) i
  have hc := congrArg (fun q => q ≫
    (Proj.basicOpenIsoSpec (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).inv.appTop) h
  simp only [Category.assoc, ← Scheme.Hom.comp_appTop,
    Iso.inv_hom_id, Scheme.Hom.id_appTop, Category.comp_id] at hc
  have hv := ConcreteCategory.congr_hom hc (chartCoordinate (R := R) i j)
  change (Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := R) i))).inv
      (chartCoordinate (R := R) i j) =
    (Proj.basicOpenIsoSpec (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).inv.appTop
      ((ProjectiveO1.coordinateOpen i).topIso.inv
        (Proj.awayToSection (PolyGrade R σ) (X i) (chartCoordinate (R := R) i j))) at hv
  rw [ProjectiveO1.awayToSection_coordinate] at hv
  exact hv.symm

theorem exists_frame_coordinate_coefficients
    (k : R →+* A) (z : σ → A) (i : σ) (hi : z i = 1) :
    ∃ e : (Scheme.Modules.pullback (normalizedMap k z i hi)).obj
        (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf ≅ O (Spec (CommRingCat.of A)),
      ∀ j : σ,
        LocalSectionOrder.localCoefficient (A := A) e
          (pullbackSection (normalizedMap k z i hi) (ProjectiveO1.coordinateSection j)) = z j := by
  let U := ProjectiveO1.coordinateOpen (R := R) i
  let ev := evalAway (𝒜 := PolyGrade R σ) (eval₂Hom k z) (X i)
    (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : A)))
  let q := Spec.map (CommRingCat.ofHom ev)
  let g := q ≫ (Proj.basicOpenIsoSpec (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).inv
  have hf : normalizedMap k z i hi = g ≫ U.ι := by
    simp only [normalizedMap, fromUnitCoordinate, Proj.awayι, g, q, ev, U, Category.assoc]
  rw [hf]
  obtain ⟨e, he⟩ := PullbackFrameCoefficient.exists_frame_of_factors_through_open U g
    (openFrame ProjectiveO1.coordinateCocycle i U le_rfl)
  refine ⟨e, fun j => ?_⟩
  have hcoef : coefficient (openFrame ProjectiveO1.coordinateCocycle i U le_rfl)
      (restrictSection U.ι (ProjectiveO1.coordinateSection j)) =
        ProjectiveO1.chartRatios i j := by
    exact ProjectiveO1.coordinateSection_coefficient_eq i j U le_rfl
  have hj := he (ProjectiveO1.coordinateSection j)
  rw [hcoef] at hj
  change coefficient e (pullbackSection (g ≫ U.ι) (ProjectiveO1.coordinateSection j)) =
    q.appTop ((Proj.basicOpenIsoSpec (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).inv.appTop
      (ProjectiveO1.chartRatios i j)) at hj
  rw [chart_inverse_ratio] at hj
  unfold LocalSectionOrder.localCoefficient
  erw [hj]
  change (q.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
    ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := R) i))).inv
      (chartCoordinate (R := R) i j)) = z j
  rw [Scheme.ΓSpecIso_naturality]
  change ev ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := R) i))).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := R) i))).inv
      (chartCoordinate (R := R) i j))) = z j
  rw [Iso.inv_hom_id_apply]
  exact evalAway_coordinate i k z hi j

end PiExponent.ProjectiveLocalCoefficients

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalPullbackSectionOrder ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.LocalSectionOrder PiExponent.CurveSectionDegree

namespace PiExponent.LocalPullbackSectionOrder

theorem topIso_germ_stalkMap {X : Scheme.{0}} (U : X.Opens) (y : U.toScheme) :
    U.topIso.hom ≫ X.presheaf.germ U (U.ι y) y.2 ≫ U.ι.stalkMap y =
      U.toScheme.presheaf.germ ⊤ y trivial := by
  have hmap : U.topIso.hom ≫ U.ι.app U =
      U.toScheme.presheaf.map (homOfLE (show U.ι ⁻¹ᵁ U ≤ ⊤ from le_top)).op := by
    rw [Scheme.Opens.ι_app, Scheme.Opens.topIso_hom]
    erw [← Functor.map_comp]
    rfl
  have hstalk := congrArg (fun k => U.topIso.hom ≫ k) (U.ι.germ_stalkMap U y y.2)
  have hres := congrArg (fun k => k ≫ U.toScheme.presheaf.germ (U.ι ⁻¹ᵁ U) y y.2) hmap
  exact hstalk.trans ((Category.assoc U.topIso.hom (U.ι.app U)
    (U.toScheme.presheaf.germ (U.ι ⁻¹ᵁ U) y y.2)).symm.trans
      (hres.trans (U.toScheme.presheaf.germ_res (homOfLE le_top) y y.2)))

theorem factor_coefficient_image {X : Scheme.{0}} {A : Type} [CommRing A] [IsLocalRing A]
    (U : X.Opens) (g : Spec (CommRingCat.of A) ⟶ U.toScheme)
    (c : Γ(U.toScheme, ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom (g.appTop c) =
      (Scheme.stalkClosedPointTo (g ≫ U.ι))
        (X.presheaf.germ U ((g ≫ U.ι) (IsLocalRing.closedPoint A))
          (g (IsLocalRing.closedPoint A)).2 (U.topIso.hom c)) := by
  have h := topIso_germ_stalkMap U (g (IsLocalRing.closedPoint A))
  have hg := Scheme.germ_stalkClosedPointTo g ⊤ trivial
  simp only [Scheme.stalkClosedPointTo_comp]
  change ((g.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom) c) =
    ((U.topIso.hom ≫ X.presheaf.germ U _ _ ≫ U.ι.stalkMap _ ≫
      Scheme.stalkClosedPointTo g) c)
  erw [← Category.assoc U.topIso.hom
    (X.presheaf.germ U _ _ ≫ U.ι.stalkMap _) (Scheme.stalkClosedPointTo g), h]
  rw [hg]
  congr 1

theorem exists_frame_coefficient_germ {X : Scheme.{0}} {A : Type}
    [CommRing A] [IsLocalRing A] (f : Spec (CommRingCat.of A) ⟶ X)
    (L : LineBundle X) :
    ∃ e : (Scheme.Modules.pullback f).obj L.sheaf ≅ O (Spec (CommRingCat.of A)),
      ∀ s : GlobalSections X L.sheaf,
      localCoefficient e (pullbackSection f s) =
        (Scheme.stalkClosedPointTo f) (coefficientGermAt L s (f (IsLocalRing.closedPoint A))) := by
  let F := affineFrameAt L (f (IsLocalRing.closedPoint A))
  have hr : Set.range f ⊆ Set.range F.openSet.1.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint y).map f.continuous).mem_open
      F.openSet.1.isOpen F.mem
  let g := IsOpenImmersion.lift F.openSet.1.ι f hr
  have hfac : g ≫ F.openSet.1.ι = f := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨e, he⟩ := PullbackFrameCoefficient.exists_frame_of_factors_through_open
    F.openSet.1 g F.frame
  have haux (f' : Spec (CommRingCat.of A) ⟶ X) (hf' : g ≫ F.openSet.1.ι = f') :
      ∃ e' : (Scheme.Modules.pullback f').obj L.sheaf ≅ O (Spec (CommRingCat.of A)),
      ∀ s : GlobalSections X L.sheaf,
        localCoefficient e' (pullbackSection f' s) =
          (Scheme.stalkClosedPointTo f')
            ((X.presheaf.germ F.openSet.1 (f' (IsLocalRing.closedPoint A))
              (by rw [← hf']; exact (g (IsLocalRing.closedPoint A)).2))
              (F.openSet.1.topIso.hom (coefficient F.frame (restrictSection F.openSet.1.ι s)))) := by
    subst f'
    refine ⟨e, fun s => ?_⟩
    unfold localCoefficient
    exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of A)).hom (he s)).trans
      (factor_coefficient_image F.openSet.1 g _)
  exact haux f hfac

theorem sectionOrder_eq_germ_order {X : Scheme.{0}} {A : Type}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (f : Spec (CommRingCat.of A) ⟶ X)
    [IsDomain (X.presheaf.stalk (f (IsLocalRing.closedPoint A)))]
    [IsDiscreteValuationRing (X.presheaf.stalk (f (IsLocalRing.closedPoint A)))]
    [IsIso (Scheme.stalkClosedPointTo f)]
    (L : LineBundle X) (s : GlobalSections X L.sheaf)
    (e : (Scheme.Modules.pullback f).obj L.sheaf ≅ O (Spec (CommRingCat.of A))) :
    sectionOrder e (pullbackSection f s) =
      IsDiscreteValuationRing.addVal (X.presheaf.stalk (f (IsLocalRing.closedPoint A)))
        (coefficientGermAt L s (f (IsLocalRing.closedPoint A))) := by
  obtain ⟨e', he'⟩ := exists_frame_coefficient_germ f L
  rw [sectionOrder_frame_independent e e', sectionOrder, he']
  exact CurveModelLocalOrder.addVal_ringEquiv
    (asIso (Scheme.stalkClosedPointTo f)).commRingCatIsoToRingEquiv _

end PiExponent.LocalPullbackSectionOrder

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurvePlaceSectionOrder ===
section
namespace OAI

noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.CurveNormalizationModel PiExponent.CurveModelPlaces
open PiExponent.CurveValuationCenter PiExponent.CurvePlaceCenter
open PiExponent.LocalSectionOrder

namespace PiExponent.CurvePlaceSectionOrder

variable {E : Type} [Field E] [Algebra ℂ E]
variable (f : E) (hf : Transcendental ℂ f)
variable [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]

theorem divisor_eq_local_order (L : LineBundle (parameterCurve f hf))
    (s : GlobalSections (parameterCurve f hf) L.sheaf) (hs : s ≠ 0)
    (p : NormalizedPlace ℂ E)
    (e : (Scheme.Modules.pullback (centerMorphism f hf p)).obj L.sheaf ≅
      O (Spec (CommRingCat.of (PlaceValuationRing.ring p)))) :
    CurvePlaceSectionDivisor.divisor f hf L s hs p =
      (sectionOrder e (pullbackSection (centerMorphism f hf p) s)).toNat := by
  let : IsDiscreteValuationRing ((parameterCurve f hf).presheaf.stalk
      ((centerMorphism f hf p) (IsLocalRing.closedPoint (PlaceValuationRing.ring p)))) := by
    rw [centerMorphism_closedPoint]
    exact parameterCurve_stalkDVR f hf _ (placePoint_ne_genericPoint f hf p)
  have h := LocalPullbackSectionOrder.sectionOrder_eq_germ_order
    (centerMorphism f hf p) L s e
  have hp : (centerMorphism f hf p) (IsLocalRing.closedPoint (PlaceValuationRing.ring p)) ≠
      genericPoint (parameterCurve f hf) := by
    rw [centerMorphism_closedPoint]
    exact placePoint_ne_genericPoint f hf p
  have h' : (sectionOrder e (pullbackSection (centerMorphism f hf p) s)).toNat =
      SectionOrderDivisor.orderAt (parameterCurve_stalkDVR f hf) L s
        ⟨(centerMorphism f hf p) (IsLocalRing.closedPoint (PlaceValuationRing.ring p)), hp⟩ :=
    congrArg ENat.toNat h
  have heq : (⟨(centerMorphism f hf p) (IsLocalRing.closedPoint (PlaceValuationRing.ring p)), hp⟩ :
      SectionOrderDivisor.CurvePoint (parameterCurve f hf)) =
        ⟨placePoint f hf p, placePoint_ne_genericPoint f hf p⟩ := by
    apply Subtype.ext
    exact centerMorphism_closedPoint f hf p
  rw [heq] at h'
  exact (CurvePlaceSectionDivisor.divisor_apply f hf L s hs p).trans h'.symm

end PiExponent.CurvePlaceSectionOrder

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.LocalAlgebra.OpenIsoFunctionField ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace PiExponent.CurveBlowupImage
variable {C X : Scheme.{0}} [IsIntegral C] [IsIntegral X]

def functionFieldMap (f : C ⟶ X) [IsDominant f] : X.functionField ⟶ C.functionField :=
  eqToHom (congrArg (fun x => X.presheaf.stalk x)
    (genericPoint_eq_of_isDominant f).symm) ≫ f.stalkMap (genericPoint C)

theorem functionFieldMap_isIso (f : C ⟶ X) [IsDominant f]
    (U : X.Opens) [IsIso (f ∣_ U)] (hU : Nonempty (f ⁻¹ᵁ U)) :
    IsIso (functionFieldMap f) := by
  have hx : f (genericPoint C) ∈ U := by
    apply ((genericPoint_spec C).mem_open_set_iff (f ⁻¹ᵁ U).isOpen).mpr
    obtain ⟨q⟩ := hU
    exact ⟨q.1, trivial, q.2⟩
  let := stalkMap_isIso_of_restrict f U (genericPoint C) hx
  unfold functionFieldMap
  infer_instance

def functionFieldIso (f : C ⟶ X) [IsDominant f]
    (U : X.Opens) [IsIso (f ∣_ U)] (hU : Nonempty (f ⁻¹ᵁ U)) :
    X.functionField ≅ C.functionField :=
  letI := functionFieldMap_isIso f U hU
  asIso (functionFieldMap f)

private theorem eqToHom_fromSpecStalk (X : Scheme.{0}) {x y : X} (h : x = y) :
    Spec.map (eqToHom (congrArg (fun z => X.presheaf.stalk z) h)) ≫
      X.fromSpecStalk x = X.fromSpecStalk y := by
  subst y
  simp

theorem functionFieldMap_fromSpecStalk (f : C ⟶ X) [IsDominant f] :
    Spec.map (functionFieldMap f) ≫ X.fromSpecStalk (genericPoint X) =
      C.fromSpecStalk (genericPoint C) ≫ f := by
  unfold functionFieldMap
  rw [Spec.map_comp, Category.assoc,
    eqToHom_fromSpecStalk X (genericPoint_eq_of_isDominant f).symm]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk f

theorem functionFieldIso_fromSpecStalk (f : C ⟶ X) [IsDominant f]
    (U : X.Opens) [IsIso (f ∣_ U)] (hU : Nonempty (f ⁻¹ᵁ U)) :
    Spec.map (functionFieldIso f U hU).hom ≫ X.fromSpecStalk (genericPoint X) =
      C.fromSpecStalk (genericPoint C) ≫ f :=
  functionFieldMap_fromSpecStalk f

end PiExponent.CurveBlowupImage

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.CurveBlowupImage ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace PiExponent.CurveBlowupImage
open PiExponentSeshadri.Geometry
variable {X B : Scheme.{0}}

def imageCurve (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x}) :
    NumericalAmpleness.IntegralCurve X :=
  let f := C.embedding ≫ π
  letI := integral_scheme_image f
  { scheme := f.image
    embedding := f.imageι
    closedImmersion := inferInstance
    integral := inferInstance
    dimension := CurveProperImageDimension.image_dimension_eq_one_of_nonconstant
      f C.dimension hn }

def imageMap (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x}) :
    C.scheme ⟶ (imageCurve π C hn).scheme := (C.embedding ≫ π).toImage

@[simp] theorem imageMap_comp (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x}) :
    imageMap π C hn ≫ (imageCurve π C hn).embedding = C.embedding ≫ π :=
  (C.embedding ≫ π).toImage_imageι

instance imageMap_isProper (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x}) :
    IsProper (imageMap π C hn) := toImage_isProper _

instance imageMap_isDominant (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x}) :
    IsDominant (imageMap π C hn) := by
  change IsDominant (C.embedding ≫ π).toImage
  infer_instance

theorem imageMap_isFinite (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B) [NoetherianSpace C.scheme]
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x}) :
    IsFinite (imageMap π C hn) := by
  let : Nontrivial (imageCurve π C hn).scheme :=
    CurveProperImageDimension.image_nontrivial_of_nonconstant (C.embedding ≫ π) hn
  exact CurveMorphismFinite.isFinite_of_proper_dominant (imageMap π C hn) C.dimension.le

theorem imageMap_restrict_isIso (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x})
    (U : X.Opens) [IsIso (π ∣_ U)] :
    IsIso (imageMap π C hn ∣_ ((imageCurve π C hn).embedding ⁻¹ᵁ U)) := by
  let := restricted_curve_isClosedImmersion π C U
  exact toImage_restrict_isIso (C.embedding ≫ π) U

theorem imageMap_preimage_nonempty (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x})
    (U : X.Opens) (hU : ∃ c : C.scheme, (C.embedding ≫ π) c ∈ U) :
    Nonempty (imageMap π C hn ⁻¹ᵁ ((imageCurve π C hn).embedding ⁻¹ᵁ U)) := by
  obtain ⟨c, hc⟩ := hU
  refine ⟨⟨c, ?_⟩⟩
  change (imageCurve π C hn).embedding (imageMap π C hn c) ∈ U
  simpa only [← Scheme.Hom.comp_apply, imageMap_comp] using hc

def imageFunctionFieldIso (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x})
    (U : X.Opens) [IsIso (π ∣_ U)]
    (hU : ∃ c : C.scheme, (C.embedding ≫ π) c ∈ U) :
    (imageCurve π C hn).scheme.functionField ≅ C.scheme.functionField :=
  letI := imageMap_restrict_isIso π C hn U
  functionFieldIso (imageMap π C hn) ((imageCurve π C hn).embedding ⁻¹ᵁ U)
    (imageMap_preimage_nonempty π C hn U hU)

theorem imageFunctionFieldIso_generic (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x})
    (U : X.Opens) [IsIso (π ∣_ U)]
    (hU : ∃ c : C.scheme, (C.embedding ≫ π) c ∈ U) :
    Spec.map (imageFunctionFieldIso π C hn U hU).hom ≫
      (imageCurve π C hn).scheme.fromSpecStalk
        (genericPoint (imageCurve π C hn).scheme) ≫
      (imageCurve π C hn).embedding =
    C.scheme.fromSpecStalk (genericPoint C.scheme) ≫ C.embedding ≫ π := by
  have h := functionFieldMap_fromSpecStalk (imageMap π C hn)
  change Spec.map (functionFieldMap (imageMap π C hn)) ≫ _ ≫ _ = _
  rw [← Category.assoc, h, Category.assoc, imageMap_comp]

theorem blowup_restrict_isIso {I : X.IdealSheafData} {π : B ⟶ X}
    (hπ : IsBlowup I π) : IsIso (π ∣_ I.support.compl) := by
  apply (hπ.morphismRestrict I.support.compl).isIso_of_invertible
  have he : I.comap (Scheme.Opens.ι (X := X) I.support.compl) = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    ext x
    change (x.val ∈ I.support ↔ False)
    exact iff_false_intro x.property
  rw [he]
  exact invertible_top _

end PiExponent.CurveBlowupImage

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.AdmissibleCurveImage ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace PiExponent.AdmissibleCurveImage
open AdmissibleBlowupGeometry CurveBlowupImage
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)

theorem center_point_isClosed (x : compactification d)
    (hx : x ∈ (centerIdeal d).support) : IsClosed ({x} : Set (compactification d)) := by
  change x ∈ ((centerIdeal d).support : Set (compactification d)) at hx
  rw [centerIdeal_support d] at hx
  obtain ⟨j, z, rfl⟩ := Set.mem_iUnion.mp hx
  let q := CompactLogJetIdeal.point (d.curveCenters j) ≫ affineChart d
  let : IsClosedImmersion q := CompactJetIdeal.section_isClosedImmersion
    (compactificationStructureMap d) q (by
      dsimp [q]
      rw [Category.assoc, affineChart_over, CompactLogJetIdeal.point_section])
  have he : Set.range q = {q z} := by
    ext x
    constructor
    · rintro ⟨z',rfl⟩
      exact congrArg q (Subsingleton.elim z' z)
    · rintro rfl
      exact ⟨z,rfl⟩
  rw [← he]
  exact q.isClosedEmbedding.isClosed_range

theorem meets_center_complement (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x}) :
    ∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (centerIdeal d).support.compl :=
  exists_image_outside_closed_points (C.embedding ≫ projection d)
    (centerIdeal d).support (center_point_isClosed d) hn

instance projection_restrict_isIso :
    IsIso (projection d ∣_ (centerIdeal d).support.compl) :=
  blowup_restrict_isIso (isBlowup d)

abbrev imageCurve (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x}) :=
  CurveBlowupImage.imageCurve (projection d) C hn

def functionFieldIso (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x}) :
    (imageCurve d C hn).scheme.functionField ≅ C.scheme.functionField :=
  imageFunctionFieldIso (projection d) C hn (centerIdeal d).support.compl
    (meets_center_complement d C hn)

theorem functionFieldIso_generic (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x}) :
    Spec.map (functionFieldIso d C hn).hom ≫
      (imageCurve d C hn).scheme.fromSpecStalk (genericPoint (imageCurve d C hn).scheme) ≫
      (imageCurve d C hn).embedding =
    C.scheme.fromSpecStalk (genericPoint C.scheme) ≫ C.embedding ≫ projection d :=
  imageFunctionFieldIso_generic (projection d) C hn (centerIdeal d).support.compl
    (meets_center_complement d C hn)

theorem image_meets_chart (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x})
    (hm : ∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange) :
    ∃ c : (imageCurve d C hn).scheme,
      (imageCurve d C hn).embedding c ∈ (affineChart d).opensRange := by
  obtain ⟨c,hc⟩ := hm
  refine ⟨CurveBlowupImage.imageMap (projection d) C hn c, ?_⟩
  simpa only [← Scheme.Hom.comp_apply, CurveBlowupImage.imageMap_comp] using hc

end PiExponent.AdmissibleCurveImage

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveImageAffineCoordinates ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveImageAffineCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {C X : Scheme.{0}} [IsIntegral C]
variable {ι : Type}

theorem preimage_surjective {R S : CommRingCat}
    (q : Spec S ⟶ Spec R) [IsClosedImmersion q] :
    Function.Surjective (Spec.preimage q) := by
  have he : Spec.preimage q = (Scheme.ΓSpecIso R).inv ≫ q.appTop ≫
      (Scheme.ΓSpecIso S).hom := by
    have h : Spec.preimage q = (Scheme.ΓSpecIso R).inv ≫
        (Spec.map (Spec.preimage q)).appTop ≫ (Scheme.ΓSpecIso S).hom := by
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    simpa only [Spec.map_preimage] using h
  rw [he]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).hom).surjective.comp
    ((q.app_surjective ⊤ (isAffineOpen_top _)).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).surjective)

def presentation (p : C ⟶ Spec (.of ℂ)) (U : C.affineOpens)
    (q : Spec Γ(C,U.1) ⟶ Spec (.of (MvPolynomial ι ℂ)))
    (hq : q ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ)) =
      U.2.fromSpec ≫ p) :
    letI := IntegralAffineOpenDimension.chartAlgebra p U
    MvPolynomial ι ℂ →ₐ[ℂ] Γ(C,U.1) := by
  letI := IntegralAffineOpenDimension.chartAlgebra p U
  refine ⟨(Spec.preimage q).hom,?_⟩
  intro c
  have h : CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ) ≫
      Spec.preimage q = Spec.preimage (U.2.fromSpec ≫ p) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact hq
  exact congrArg (fun φ : CommRingCat.of ℂ ⟶ Γ(C,U.1) => φ c) h

def coordinates (U : C.affineOpens) [Nonempty U.1]
    (q : Spec Γ(C,U.1) ⟶ Spec (.of (MvPolynomial ι ℂ))) : ι → C.functionField :=
  fun i => C.germToFunctionField U.1 ((Spec.preimage q) (MvPolynomial.X i))

theorem field_properties [Finite ι] (p : C ⟶ Spec (.of ℂ)) [LocallyOfFiniteType p]
    (hdim : topologicalKrullDim C = 1) (U : C.affineOpens) [Nonempty U.1]
    (q : Spec Γ(C,U.1) ⟶ Spec (.of (MvPolynomial ι ℂ))) [IsClosedImmersion q]
    (hq : q ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ)) =
      U.2.fromSpec ≫ p) :
    letI := IntegralAffineOpenDimension.functionFieldAlgebra p
    Algebra.EssFiniteType ℂ C.functionField ∧ Algebra.trdeg ℂ C.functionField = 1 ∧
      IntermediateField.adjoin ℂ (Set.range (coordinates U q)) = ⊤ := by
  let := IntegralAffineOpenDimension.chartAlgebra p U
  let := IntegralAffineOpenDimension.functionFieldAlgebra p
  let := IntegralAffineOpenDimension.chart_functionField_scalarTower p U
  let := functionField_isFractionRing_of_isAffineOpen C U.1 U.2
  have hdimA : ringKrullDim Γ(C,U.1) = 1 :=
    (IntegralAffineOpenDimension.affine_ring_dimension_eq p U).trans hdim
  exact CurveGeometricFunctionField.of_surjective_coordinates ℂ Γ(C,U.1) C.functionField
    (presentation p U q hq) (preimage_surjective q) hdimA

theorem coordinates_generic_map
    (p : C ⟶ Spec (.of ℂ)) (U : C.affineOpens) [Nonempty U.1]
    (q : Spec Γ(C,U.1) ⟶ Spec (.of (MvPolynomial ι ℂ)))
    (hq : q ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ)) =
      U.2.fromSpec ≫ p)
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) (i : C ⟶ X)
    (hchart : q ≫ j = U.2.fromSpec ≫ i) :
    letI := IntegralAffineOpenDimension.functionFieldAlgebra p
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (coordinates U q)).toRingHom) ≫ j =
      C.fromSpecStalk (genericPoint C) ≫ i := by
  let := IntegralAffineOpenDimension.chartAlgebra p U
  let := IntegralAffineOpenDimension.functionFieldAlgebra p
  let := IntegralAffineOpenDimension.chart_functionField_scalarTower p U
  have he : (MvPolynomial.aeval (coordinates U q)).toRingHom =
      (C.germToFunctionField U.1).hom.comp (Spec.preimage q).hom := by
    apply congrArg AlgHom.toRingHom
      (show MvPolynomial.aeval (coordinates U q) =
        (IsScalarTower.toAlgHom ℂ Γ(C,U.1) C.functionField).comp (presentation p U q hq) from ?_)
    apply MvPolynomial.algHom_ext
    intro a
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
    rfl
  rw [he, ← CommRingCat.hom_comp, CommRingCat.ofHom_hom, Spec.map_comp,
    Spec.map_preimage, Category.assoc, hchart, ← Category.assoc,
    IntegralAffineOpenDimension.germToFunctionField_fromSpec]

theorem transport_field_properties {F E : Type} [Field F] [Field E]
    [Algebra ℂ F] [Algebra ℂ E] [Algebra.EssFiniteType ℂ F]
    (e : F ≃ₐ[ℂ] E) (x : ι → F)
    (hd : Algebra.trdeg ℂ F = 1)
    (hx : IntermediateField.adjoin ℂ (Set.range x) = ⊤) :
    Algebra.EssFiniteType ℂ E ∧ Algebra.trdeg ℂ E = 1 ∧
      IntermediateField.adjoin ℂ (Set.range (e ∘ x)) = ⊤ := by
  refine ⟨Algebra.EssFiniteType.of_surjective e.toAlgHom e.surjective,
    e.trdeg_eq.symm.trans hd, ?_⟩
  rw [Set.range_comp]
  change IntermediateField.adjoin ℂ (e.toAlgHom '' Set.range x) = ⊤
  rw [← IntermediateField.adjoin_map ℂ (Set.range x) e.toAlgHom, hx,
    ← AlgHom.fieldRange_eq_map]
  exact e.fieldRange_eq_top

def fieldAlgEquiv {D : Scheme.{0}} [IsIntegral D]
    (pC : C ⟶ Spec (.of ℂ)) (pD : D ⟶ Spec (.of ℂ))
    (e : C.functionField ≅ D.functionField)
    (he : Spec.map e.hom ≫ C.fromSpecStalk (genericPoint C) ≫ pC =
      D.fromSpecStalk (genericPoint D) ≫ pD) :
    letI := IntegralAffineOpenDimension.functionFieldAlgebra pC
    letI := IntegralAffineOpenDimension.functionFieldAlgebra pD
    C.functionField ≃ₐ[ℂ] D.functionField := by
  letI := IntegralAffineOpenDimension.functionFieldAlgebra pC
  letI := IntegralAffineOpenDimension.functionFieldAlgebra pD
  refine { e.commRingCatIsoToRingEquiv with commutes' := ?_ }
  intro c
  have h : Spec.preimage (C.fromSpecStalk (genericPoint C) ≫ pC) ≫ e.hom =
      Spec.preimage (D.fromSpecStalk (genericPoint D) ≫ pD) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact he
  exact congrArg (fun φ : CommRingCat.of ℂ ⟶ D.functionField => φ c) h

end PiExponent.CurveImageAffineCoordinates

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveImageAffineChart ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveImageAffineCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {C X : Scheme.{0}} {ι : Type}

def affinePart (i : C ⟶ X) [IsClosedImmersion i]
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) [IsOpenImmersion j] : C.affineOpens :=
  ⟨i ⁻¹ᵁ j.opensRange, (isAffineOpen_opensRange j).preimage i⟩

def affinePresentation (i : C ⟶ X) [IsClosedImmersion i]
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) [IsOpenImmersion j] :
    Spec Γ(C,(affinePart i j).1) ⟶ Spec (.of (MvPolynomial ι ℂ)) :=
  (affinePart i j).2.isoSpec.inv ≫ (i ∣_ j.opensRange) ≫ j.isoOpensRange.inv

instance affinePresentation_isClosedImmersion (i : C ⟶ X) [IsClosedImmersion i]
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) [IsOpenImmersion j] :
    IsClosedImmersion (affinePresentation i j) := by
  unfold affinePresentation
  have hcomp : IsClosedImmersion ((i ∣_ j.opensRange) ≫ j.isoOpensRange.inv) :=
    IsClosedImmersion.comp _ _
  exact @IsClosedImmersion.comp _ _ _ _ _ inferInstance hcomp

theorem affinePresentation_comp (i : C ⟶ X) [IsClosedImmersion i]
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) [IsOpenImmersion j] :
    affinePresentation i j ≫ j = (affinePart i j).2.fromSpec ≫ i := by
  unfold affinePresentation IsAffineOpen.fromSpec
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => (affinePart i j).2.isoSpec.inv ≫ k)
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k => (i ∣_ j.opensRange) ≫ k)
          (Scheme.Hom.isoOpensRange_inv_comp j)).trans
          (morphismRestrict_ι i j.opensRange)))).trans
      (Category.assoc _ _ _).symm)

theorem affinePresentation_over (p : X ⟶ Spec (.of ℂ))
    (i : C ⟶ X) [IsClosedImmersion i]
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))) :
    affinePresentation i j ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ)) =
      (affinePart i j).2.fromSpec ≫ i ≫ p := by
  rw [← hj, ← Category.assoc, affinePresentation_comp, Category.assoc]

theorem affinePart_nonempty (i : C ⟶ X) [IsClosedImmersion i]
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) [IsOpenImmersion j]
    (h : ∃ c : C, i c ∈ j.opensRange) : Nonempty (affinePart i j).1 := by
  obtain ⟨c,hc⟩ := h
  exact ⟨⟨c,hc⟩⟩

end PiExponent.CurveImageAffineCoordinates

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.AdmissibleCurveCoordinates ===
section
namespace OAI

noncomputable section
namespace PiExponent.AdmissibleCurveCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AdmissibleBlowupGeometry
open CurveImageAffineCoordinates
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
variable (C : NumericalAmpleness.IntegralCurve (blowup d))
variable (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x})

abbrev imageCurve := AdmissibleCurveImage.imageCurve d C hn
abbrev sourceStructure := C.embedding ≫ structureMap d
abbrev imageStructure := (imageCurve d C hn).embedding ≫ compactificationStructureMap d
abbrev sourceAlgebra : Algebra ℂ C.scheme.functionField :=
  IntegralAffineOpenDimension.functionFieldAlgebra (sourceStructure d C)
abbrev imageAlgebra :
    Algebra ℂ (imageCurve d C hn).scheme.functionField :=
  IntegralAffineOpenDimension.functionFieldAlgebra (imageStructure d C hn)

def fieldEquiv :
    letI := imageAlgebra d C hn
    letI := sourceAlgebra d C
    (imageCurve d C hn).scheme.functionField ≃ₐ[ℂ] C.scheme.functionField :=
  fieldAlgEquiv (imageStructure d C hn) (sourceStructure d C)
    (AdmissibleCurveImage.functionFieldIso d C hn) (by
      simpa only [imageStructure, sourceStructure, structureMap, Category.assoc] using
        congrArg (fun f => f ≫ compactificationStructureMap d)
          (AdmissibleCurveImage.functionFieldIso_generic d C hn))

abbrev chart := affinePart (imageCurve d C hn).embedding (affineChart d)
abbrev chartPresentation := affinePresentation (imageCurve d C hn).embedding (affineChart d)

variable (hm : ∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange)

include hm in
theorem chart_nonempty : Nonempty (chart d C hn).1 :=
  affinePart_nonempty _ _ (AdmissibleCurveImage.image_meets_chart d C hn hm)

def imageCoordinates : Fin (d.m+1) → (imageCurve d C hn).scheme.functionField :=
  letI := chart_nonempty d C hn hm
  CurveImageAffineCoordinates.coordinates (chart d C hn) (chartPresentation d C hn)

def coordinates : Fin (d.m+1) → C.scheme.functionField :=
  letI := imageAlgebra d C hn
  letI := sourceAlgebra d C
  fieldEquiv d C hn ∘ imageCoordinates d C hn hm

def y : C.scheme.functionField := coordinates d C hn hm 0

def x : Fin d.m → C.scheme.functionField := fun i => coordinates d C hn hm i.succ

@[simp] theorem full_coordinates :
    (Fin.cases (y d C hn hm) (x d C hn hm) : Fin (d.m+1) → C.scheme.functionField) =
      coordinates d C hn hm := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem field_properties :
    letI := sourceAlgebra d C
    Algebra.EssFiniteType ℂ C.scheme.functionField ∧
      Algebra.trdeg ℂ C.scheme.functionField = 1 ∧
      IntermediateField.adjoin ℂ (Set.range (coordinates d C hn hm)) = ⊤ := by
  let := sourceAlgebra d C
  let := imageAlgebra d C hn
  let := chart_nonempty d C hn hm
  obtain ⟨ht,hd,hg⟩ := CurveImageAffineCoordinates.field_properties
    (imageStructure d C hn) (imageCurve d C hn).dimension
    (chart d C hn) (chartPresentation d C hn)
    (affinePresentation_over (compactificationStructureMap d) _ _ (affineChart_over d))
  let := ht
  exact transport_field_properties (fieldEquiv d C hn)
    (imageCoordinates d C hn hm) hd hg

theorem coordinates_generic_map :
    letI := sourceAlgebra d C
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) (coordinates d C hn hm)).toRingHom) ≫
      affineChart d = C.scheme.fromSpecStalk (genericPoint C.scheme) ≫
        C.embedding ≫ projection d := by
  let := sourceAlgebra d C
  let := imageAlgebra d C hn
  let := chart_nonempty d C hn hm
  have himage := CurveImageAffineCoordinates.coordinates_generic_map
    (imageStructure d C hn) (chart d C hn) (chartPresentation d C hn)
    (affinePresentation_over (compactificationStructureMap d) _ _ (affineChart_over d))
    (affineChart d) (imageCurve d C hn).embedding (affinePresentation_comp _ _)
  have he : (MvPolynomial.aeval (R := ℂ) (coordinates d C hn hm)).toRingHom =
      (AdmissibleCurveImage.functionFieldIso d C hn).hom.hom.comp
        (MvPolynomial.aeval (R := ℂ) (imageCoordinates d C hn hm)).toRingHom := by
    apply congrArg AlgHom.toRingHom
      (show MvPolynomial.aeval (R := ℂ) (coordinates d C hn hm) =
        (fieldEquiv d C hn).toAlgHom.comp
          (MvPolynomial.aeval (R := ℂ) (imageCoordinates d C hn hm)) from ?_)
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
    rfl
  rw [he, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc]
  rw [show Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval (R := ℂ) (imageCoordinates d C hn hm)).toRingHom) ≫ affineChart d =
      (imageCurve d C hn).scheme.fromSpecStalk (genericPoint (imageCurve d C hn).scheme) ≫
        (imageCurve d C hn).embedding from himage]
  exact AdmissibleCurveImage.functionFieldIso_generic d C hn

end PiExponent.AdmissibleCurveCoordinates

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Polynomials.CompositePullbackCoefficient ===
section
namespace OAI

noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames

namespace PiExponent.CompositePullbackCoefficient

theorem exists_frame {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {M : Z.Modules} (e : (Scheme.Modules.pullback (f ≫ g)).obj M ≅ O X) :
    ∃ e' : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅ O X,
      ∀ s : O Z ⟶ M,
      coefficient e' (pullbackSection f (pullbackSection g s)) =
        coefficient e (pullbackSection (f ≫ g) s) := by
  let F := Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f
  let G := Scheme.Modules.pullback (f ≫ g)
  let uF : F.obj (O Z) ≅ O X :=
    (Scheme.Modules.pullback f).mapIso (pullbackUnitIso g) ≪≫ pullbackUnitIso f
  obtain ⟨e', he'⟩ := PullbackFrameCoefficient.exists_frame_natIso_all
    F G (Scheme.Modules.pullbackComp f g) uF (pullbackUnitIso (f ≫ g)) e
  refine ⟨e', fun s => ?_⟩
  simpa only [F, G, uF, pullbackSection, Iso.trans_inv, Functor.mapIso_inv,
    Functor.comp_map, Functor.map_comp, Category.assoc] using he' s

end PiExponent.CompositePullbackCoefficient

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Polynomials.WeightedMonomialPole ===
section
namespace OAI

noncomputable section
open scoped BigOperators
namespace PiExponent.WeightedMonomialPole

open WeightedCurveDegree WeightedPolynomialPole PolynomialPoleBound

variable {K ι : Type*} [Field K] [Fintype ι]

theorem coordinateOrder_le_realValuation (v : AddValuation K (WithTop ℤ)) (x : K) :
    ((coordinateOrder v x : ℝ) : WithTop ℝ) ≤ realValuation v x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [realValuation_of_ne_zero v x hx]

theorem realValuation_le_iff (v : AddValuation K (WithTop ℤ)) (x y : K) :
    realValuation v x ≤ realValuation v y ↔ v x ≤ v y :=
  (Int.cast_strictMono (R := ℝ)).withTop_map.le_iff_le

theorem monomial_order_lower (v : AddValuation K (WithTop ℤ)) (x : ι → K)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) (a : ι → ℕ) {R : ℚ}
    (ha : (∑ i, w i * (a i : ℚ)) ≤ R) :
    ((-(R : ℝ) * (coordinatePole v x w : ℝ) : ℝ) : WithTop ℝ) ≤
      realValuation v (∏ i, x i ^ a i) := by
  have hq : -R * coordinatePole v x w ≤
      ∑ i, (a i : ℚ) * (coordinateOrder v (x i) : ℚ) := by
    have h := monomial_pole_le w (fun i => (coordinateOrder v (x i) : ℚ)) hw a ha
    change -(∑ i, (a i : ℚ) * (coordinateOrder v (x i) : ℚ)) ≤ R * coordinatePole v x w at h
    linarith
  have hr : -(R : ℝ) * (coordinatePole v x w : ℝ) ≤
      ∑ i, (a i : ℝ) * (coordinateOrder v (x i) : ℝ) := by exact_mod_cast hq
  apply (WithTop.coe_le_coe.mpr hr).trans
  rw [WithTop.coe_sum, valuation_prod]
  apply Finset.sum_le_sum
  intro i hi
  rw [(realValuation v).map_pow]
  simpa only [← WithTop.coe_nsmul, nsmul_eq_mul] using
    nsmul_le_nsmul_right (coordinateOrder_le_realValuation v (x i)) (a i)

theorem coordinateOrder_pow (v : AddValuation K (WithTop ℤ))
    (x : K) (hx : x ≠ 0) (n : ℕ) :
    coordinateOrder v (x ^ n) = (n : ℤ) * coordinateOrder v x := by
  rw [coordinateOrder, dif_neg (pow_ne_zero n hx), coordinateOrder, dif_neg hx]
  have hu : Units.mk0 (x ^ n) (pow_ne_zero n hx) = (Units.mk0 x hx) ^ n := by
    apply Units.ext
    rfl
  rw [hu, integerOrder_pow]

theorem exists_attaining_monomial [DecidableEq ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → K)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (_hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (M : Finset (ι → ℕ)) (hzero : 0 ∈ M)
    (hpure : ∀ i, Pi.single i (powers i) ∈ M) :
    ∃ a ∈ M, (∏ i, x i ^ a i) ≠ 0 ∧
      (coordinateOrder v (∏ i, x i ^ a i) : ℚ) = -R * coordinatePole v x w := by
  by_cases hD : coordinatePole v x w = 0
  · refine ⟨0, hzero, by simp, ?_⟩
    simp [hD, coordinateOrder, integerOrder_one]
  have hDpos : 0 < coordinatePole v x w :=
    lt_of_le_of_ne (weightedPole_nonneg w _) (Ne.symm hD)
  obtain ⟨o, _, ho⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Option ι))) Finset.univ_nonempty
    (fun i => i.elim 0 (fun j => -(coordinateOrder v (x j) : ℚ) / w j))
  change coordinatePole v x w = _ at ho
  cases o with
  | none => exact False.elim (hD ho)
  | some i =>
    change coordinatePole v x w = -(coordinateOrder v (x i) : ℚ) / w i at ho
    have hx : x i ≠ 0 := by
      intro hx
      have hh : coordinatePole v x w = 0 := by simpa [hx, coordinateOrder] using ho
      exact hD hh
    have heval : (∏ j, x j ^ (Pi.single i (powers i) : ι → ℕ) j) = x i ^ powers i := by
      simp [Pi.single_apply]
    refine ⟨Pi.single i (powers i), hpure i, ?_, ?_⟩
    · rw [heval]
      exact pow_ne_zero _ hx
    · rw [heval, coordinateOrder_pow v (x i) hx]
      push_cast
      change (powers i : ℚ) * (coordinateOrder v (x i) : ℚ) = -R * coordinatePole v x w
      rw [ho, ← hpowers i]
      field_simp [ne_of_gt (hw i)]

theorem exists_minimizing_monomial [DecidableEq ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → K)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (M : Finset (ι → ℕ)) (hzero : 0 ∈ M)
    (hpure : ∀ i, Pi.single i (powers i) ∈ M)
    (hbudget : ∀ a ∈ M, (∑ i, w i * (a i : ℚ)) ≤ R) :
    ∃ a ∈ M, (∏ i, x i ^ a i) ≠ 0 ∧
      (coordinateOrder v (∏ i, x i ^ a i) : ℚ) = -R * coordinatePole v x w ∧
      ∀ b ∈ M, v (∏ i, x i ^ a i) ≤ v (∏ i, x i ^ b i) := by
  obtain ⟨a,ha,han,hao⟩ := exists_attaining_monomial v x w hw hR powers hpowers M hzero hpure
  refine ⟨a,ha,han,hao,?_⟩
  intro b hb
  apply (realValuation_le_iff v _ _).mp
  rw [realValuation_of_ne_zero v _ han]
  have he : (coordinateOrder v (∏ i, x i ^ a i) : ℝ) =
      -(R : ℝ) * (coordinatePole v x w : ℝ) := by exact_mod_cast hao
  rw [he]
  exact monomial_order_lower v x w hw b (hbudget b hb)

end PiExponent.WeightedMonomialPole

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Approximation.WeightedSectionOrder ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.WeightedLocalSheaf PiExponent.WeightedLocalLattice
open PiExponent.LocalSectionOrder PiExponent.CurveLocalOrder
open scoped BigOperators

namespace PiExponent.WeightedSectionOrder

theorem coefficient_tilde_end {A : Type} [CommRing A] (f : A →ₗ[A] A) :
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      (endValue (tildeSelf.inv ≫
        (tilde.functor (CommRingCat.of A)).map (ModuleCat.ofHom f) ≫ tildeSelf.hom)) = f 1 := by
  have h := ConcreteCategory.congr_hom
    (tilde.toOpen_map_app (R := CommRingCat.of A) (ModuleCat.ofHom f) ⊤) (1 : A)
  change ((tilde.functor (CommRingCat.of A)).map (ModuleCat.ofHom f)).app ⊤
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv 1) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv (f 1) at h
  rw [map_one] at h
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
    (((tilde.functor (CommRingCat.of A)).map (ModuleCat.ofHom f)).app ⊤ (1 : Γ(Spec (CommRingCat.of A), ⊤))) = f 1
  rw [h]
  simp

variable {A K : Type} {ι : Type*} [CommRing A] [IsDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K]

def coordinateBasis (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s)
    (hya : y a ≠ 0) (hspan : generatedLattice A y s = Submodule.span A {y a}) :
    A ≃ₗ[A] generatedLattice A y s :=
  LinearEquiv.ofBijective (generatedSectionMap y s a ha)
    (generatedSectionMap_bijective_of_span y s a ha hya hspan)

def coordinateFrame (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s)
    (hya : y a ≠ 0) (hspan : generatedLattice A y s = Submodule.span A {y a}) :
    generatedSheaf (A := A) y s ≅ O (Spec (CommRingCat.of A)) :=
  (tilde.functor (CommRingCat.of A)).mapIso
    (coordinateBasis y s a ha hya hspan).symm.toModuleIso ≪≫ tildeSelf

theorem coordinate_coefficient (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s)
    (hya : y a ≠ 0) (hspan : generatedLattice A y s = Submodule.span A {y a})
    (b : ι) (hb : b ∈ s) :
    localCoefficient (coordinateFrame y s a ha hya hspan) (generatedSection y s b hb) =
      (coordinateBasis y s a ha hya hspan).symm
        ⟨y b, Submodule.subset_span ⟨b, hb, rfl⟩⟩ := by
  unfold localCoefficient coefficient coordinateFrame generatedSection
  erw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp_assoc]
  have h := coefficient_tilde_end
    ((coordinateBasis y s a ha hya hspan).symm.toLinearMap.comp
      (generatedSectionMap y s b hb))
  simp only [LinearMap.comp_apply] at h
  simp [generatedSectionMap] at h
  exact h

theorem coordinate_coefficient_image (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s)
    (hya : y a ≠ 0) (hspan : generatedLattice A y s = Submodule.span A {y a})
    (b : ι) (hb : b ∈ s) :
    algebraMap A K (localCoefficient (coordinateFrame y s a ha hya hspan)
      (generatedSection y s b hb)) = y b / y a := by
  rw [coordinate_coefficient, eq_div_iff hya]
  have h := (coordinateBasis y s a ha hya hspan).apply_symm_apply
    ⟨y b, Submodule.subset_span ⟨b, hb, rfl⟩⟩
  have hh := congrArg (fun z : generatedLattice A y s => (z : K)) h
  change (coordinateBasis y s a ha hya hspan).symm
    ⟨y b, Submodule.subset_span ⟨b, hb, rfl⟩⟩ • y a = y b at hh
  simpa only [Algebra.smul_def] using hh

theorem coordinate_coefficient_ne_zero (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s)
    (hya : y a ≠ 0) (hspan : generatedLattice A y s = Submodule.span A {y a})
    (b : ι) (hb : b ∈ s) (hyb : y b ≠ 0) :
    localCoefficient (coordinateFrame y s a ha hya hspan) (generatedSection y s b hb) ≠ 0 := by
  intro h
  have hr := coordinate_coefficient_image y s a ha hya hspan b hb
  rw [h, map_zero] at hr
  exact div_ne_zero hyb hya hr.symm

def sectionZeroEuler [Algebra ℂ A]
    {M : (Spec (CommRingCat.of A)).Modules}
    (e : M ≅ O (Spec (CommRingCat.of A))) (t : O (Spec (CommRingCat.of A)) ⟶ M)
    (d : ℕ) : ℤ :=
  eulerCharacteristic (CurveZeroEuler.algebraStructureMap
    (A ⧸ Ideal.span {localCoefficient e t})) d (structureSheaf (zeroScheme e t))

theorem coordinate_zero_euler_eq_order_difference
    [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A)]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s)
    (hya : y a ≠ 0) (hspan : generatedLattice A y s = Submodule.span A {y a})
    (b : ι) (hb : b ∈ s) (hyb : y b ≠ 0) (d : ℕ) :
    sectionZeroEuler (A := A) (coordinateFrame y s a ha hya hspan)
      (generatedSection y s b hb) d =
      WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y b) -
        WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y a) := by
  let c := localCoefficient (coordinateFrame y s a ha hya hspan) (generatedSection y s b hb)
  have hc : c ≠ 0 := coordinate_coefficient_ne_zero y s a ha hya hspan b hb hyb
  change eulerCharacteristic (CurveZeroEuler.algebraStructureMap (A ⧸ Ideal.span {c})) d
    (structureSheaf (Spec (CommRingCat.of (A ⧸ Ideal.span {c})))) = _
  rw [CurveZeroEuler.principal_zero_euler_eq_order hc]
  have hi := integerOrder_field_image_eq_length (K := K) hc
  have hu : Units.mk0 (algebraMap A K c)
      ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hc) =
      Units.mk0 (y b) hyb / Units.mk0 (y a) hya := by
    apply Units.ext
    simp only [Units.val_div_eq_div_val, Units.val_mk0]
    exact coordinate_coefficient_image y s a ha hya hspan b hb
  rw [hu, WeightedCurveDegree.integerOrder_div, length_quotient_span_eq_addVal hc] at hi
  simpa only [WeightedPolynomialPole.coordinateOrder, dif_neg hyb, dif_neg hya] using hi.symm

theorem exists_constant_section_zero_euler_eq_weighted_pole
    [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A)] [Fintype ι] [DecidableEq ι]
    (x : ι → K) (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (M : Finset (ι → ℕ)) (hzero : 0 ∈ M)
    (hpure : ∀ i, Pi.single i (powers i) ∈ M)
    (hbudget : ∀ a ∈ M, (∑ i, w i * (a i : ℚ)) ≤ R) (d : ℕ) :
    let y : (ι → ℕ) → K := fun a => ∏ i, x i ^ a i
    let t : O (Spec (CommRingCat.of A)) ⟶ generatedSheaf (A := A) y M :=
      generatedSection (A := A) y M 0 hzero
    ∃ e : generatedSheaf (A := A) y M ≅ O (Spec (CommRingCat.of A)),
      t ≠ 0 ∧
      (sectionZeroEuler (A := A) (M := generatedSheaf (A := A) y M) e t d : ℚ) =
      R * WeightedPolynomialPole.coordinatePole (fractionAddValuation A K) x w := by
  dsimp only
  obtain ⟨a, ha, hya, hao, hmin⟩ := WeightedMonomialPole.exists_minimizing_monomial
    (fractionAddValuation A K) x w hw hR powers hpowers M hzero hpure hbudget
  let y : (ι → ℕ) → K := fun b => ∏ i, x i ^ b i
  have hspan : generatedLattice A y M = Submodule.span A {y a} :=
    generatedLattice_eq_span_of_minimum y M a ha hya hmin
  let e := coordinateFrame y M a ha hya hspan
  have hyzero : y 0 ≠ 0 := by simp [y]
  refine ⟨e, (localCoefficient_eq_zero_iff e _).not.mp
    (coordinate_coefficient_ne_zero y M a ha hya hspan 0 hzero hyzero), ?_⟩
  have h := coordinate_zero_euler_eq_order_difference y M a ha hya hspan 0 hzero hyzero d
  have hz : WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y 0) = 0 := by
    simp [y, WeightedPolynomialPole.coordinateOrder]
  rw [hz, zero_sub] at h
  change _ = R * WeightedPolynomialPole.coordinatePole (fractionAddValuation A K) x w
  rw [show e = coordinateFrame y M a ha hya hspan from rfl, h]
  push_cast
  exact neg_eq_iff_eq_neg.mpr (by simpa [y] using hao)

end PiExponent.WeightedSectionOrder

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveLatticePullback ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.WeightedLocalSheaf PiExponent.WeightedLocalLattice
open PiExponent.WeightedSectionOrder PiExponent.LocalSectionOrder

namespace PiExponent.ProjectiveLatticePullback

variable {R A K σ : Type} [CommRing R] [CommRing A] [IsDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K] [Fintype σ]

def latticeCoordinates (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a}) (b : σ) : A :=
  localCoefficient (A := A) (coordinateFrame y Finset.univ a (Finset.mem_univ a) hya hspan)
    (generatedSection y Finset.univ b (Finset.mem_univ b))

theorem latticeCoordinates_self (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a}) :
    latticeCoordinates y a hya hspan a = 1 := by
  apply IsFractionRing.injective A K
  rw [map_one]
  exact (coordinate_coefficient_image y Finset.univ a (Finset.mem_univ a) hya hspan
    a (Finset.mem_univ a)).trans (div_self hya)

def latticeProjectiveMap (k : R →+* A) (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a}) :
    Spec (CommRingCat.of A) ⟶ ProjectiveO1.projectiveSpace R σ :=
  ProjectiveLocalCoefficients.normalizedMap k (latticeCoordinates y a hya hspan) a
    (latticeCoordinates_self y a hya hspan)

theorem exists_pullback_iso_preserving_sections
    (k : R →+* A) (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a}) :
    ∃ e : (Scheme.Modules.pullback (latticeProjectiveMap k y a hya hspan)).obj
        (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf ≅
      generatedSheaf (A := A) y Finset.univ,
      ∀ b : σ,
        pullbackSection (latticeProjectiveMap k y a hya hspan) (ProjectiveO1.coordinateSection b) ≫ e.hom =
          generatedSection (A := A) y Finset.univ b (Finset.mem_univ b) := by
  dsimp only [latticeProjectiveMap]
  let eL := coordinateFrame y Finset.univ a (Finset.mem_univ a) hya hspan
  obtain ⟨eP, heP⟩ := ProjectiveLocalCoefficients.exists_frame_coordinate_coefficients k
    (latticeCoordinates y a hya hspan) a (latticeCoordinates_self y a hya hspan)
  refine ⟨eP ≪≫ eL.symm, fun b => ?_⟩
  apply (cancel_mono eL.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply endValue_injective
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom).1
  exact heP b

theorem exists_pullback_frame_zeroEuler
    [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A)]
    (k : R →+* A) (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a}) :
    ∃ e : (Scheme.Modules.pullback (latticeProjectiveMap k y a hya hspan)).obj
        (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf ≅ O (Spec (CommRingCat.of A)),
      ∀ b : σ, y b ≠ 0 → ∀ d : ℕ,
        sectionZeroEuler (A := A) e
          (pullbackSection (latticeProjectiveMap k y a hya hspan) (ProjectiveO1.coordinateSection b)) d =
          WeightedPolynomialPole.coordinateOrder (CurveLocalOrder.fractionAddValuation A K) (y b) -
            WeightedPolynomialPole.coordinateOrder (CurveLocalOrder.fractionAddValuation A K) (y a) := by
  dsimp only [latticeProjectiveMap]
  let eL := coordinateFrame y Finset.univ a (Finset.mem_univ a) hya hspan
  obtain ⟨eP, heP⟩ := ProjectiveLocalCoefficients.exists_frame_coordinate_coefficients k
    (latticeCoordinates y a hya hspan) a (latticeCoordinates_self y a hya hspan)
  refine ⟨eP, fun b hb d => ?_⟩
  have hc := heP b
  change localCoefficient (A := A) eP _ = localCoefficient (A := A) eL _ at hc
  have h := coordinate_zero_euler_eq_order_difference y Finset.univ a (Finset.mem_univ a)
    hya hspan b (Finset.mem_univ b) hb d
  unfold sectionZeroEuler LocalSectionOrder.zeroScheme at h ⊢
  rw [hc]
  exact h

end PiExponent.ProjectiveLatticePullback

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveGlobalMonomialLocal ===
section
namespace OAI

noncomputable section

namespace PiExponent.ProjectiveLocalCoefficients
open AlgebraicGeometry CategoryTheory MvPolynomial
open PiExponentSeshadri.Projective
noncomputable local instance inst_Geometry_CurveGlobalMonomialLocal_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {R A B σ : Type} [CommRing R] [CommRing A] [CommRing B]

theorem normalizedMap_natural (h : A →+* B) (k : R →+* A)
    (y : σ → A) (i : σ) (hi : y i = 1) :
    Spec.map (CommRingCat.ofHom h) ≫ normalizedMap k y i hi =
      normalizedMap (h.comp k) (fun j => h (y j)) i (by rw [hi, map_one]) := by
  unfold normalizedMap
  rw [fromUnitCoordinate_natural]
  congr 1
  exact coordinates_eval_natural h k y

theorem normalizedMap_scale (k : R →+* A) (a b : σ → A)
    (i j : σ) (hi : a i = 1) (hj : b j = 1)
    (c : Aˣ) (hscale : ∀ q, b q = (c : A) * a q) :
    normalizedMap k a i hi = normalizedMap k b j hj := by
  let f := eval₂Hom k a
  let g := eval₂Hom k b
  have hf : IsUnit (f (MvPolynomial.X (R := R) i)) := by
    simpa only [f, eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : A))
  have hg : IsUnit (g (MvPolynomial.X (R := R) i)) := by
    simpa only [g, eval₂Hom_X', hscale i, hi, mul_one] using c.isUnit
  have hg' : IsUnit (g (MvPolynomial.X (R := R) j)) := by
    simpa only [g, eval₂Hom_X', hj] using (isUnit_one : IsUnit (1 : A))
  have H : ∀ n p, p ∈ homogeneousSubmodule σ R n →
      g p = (c : A) ^ n * f p := by
    intro n p hp
    change eval₂ k b p = _
    have hb : b = fun q => (c : A) * a q := funext hscale
    rw [hb]
    exact homogeneous_eval₂_scale hp k a c
  unfold normalizedMap
  exact (fromUnitCoordinate_scale (𝒜 := homogeneousSubmodule σ R) (d := 1) f (by decide) (coordinates_X_mem (K := R) i)
    hf g hg c H).trans
      (fromUnitCoordinate_eq (𝒜 := homogeneousSubmodule σ R) (d := 1) (e := 1) g (by decide) (by decide)
        (coordinates_X_mem (K := R) i) (coordinates_X_mem (K := R) j) hg hg')

end PiExponent.ProjectiveLocalCoefficients

namespace PiExponent.CurveGlobalMonomialLocal
open AlgebraicGeometry CategoryTheory MvPolynomial
open ProjectiveLatticePullback ProjectiveLocalCoefficients WeightedSectionOrder
open WeightedLocalLattice PiExponentSeshadri.Projective
open scoped BigOperators
noncomputable local instance inst_Geometry_CurveGlobalMonomialLocal_2 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

theorem latticeProjectiveMap_generic
    {F A E σ : Type} [CommRing F] [CommRing A] [IsDomain A]
    [Field E] [Algebra A E] [IsFractionRing A E] [Fintype σ]
    (k : F →+* A) (y : σ → E) (i : σ) (hi : y i ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y i})
    (z : σ) (hz : y z = 1) :
    Spec.map (CommRingCat.ofHom (algebraMap A E)) ≫ latticeProjectiveMap k y i hi hspan =
      normalizedMap ((algebraMap A E).comp k) y z hz := by
  rw [latticeProjectiveMap, normalizedMap_natural]
  apply normalizedMap_scale _ _ y i z _ hz (Units.mk0 (y i) hi)
  intro b
  change y b = y i * algebraMap A E (latticeCoordinates y i hi hspan b)
  rw [show algebraMap A E (latticeCoordinates y i hi hspan b) = y b / y i from
    coordinate_coefficient_image y Finset.univ i (Finset.mem_univ i) hi hspan b (Finset.mem_univ b)]
  field_simp

def monomialCoordinates {F E ι σ : Type} [CommRing F] [CommRing E] [Algebra F E]
    (a : σ → ι →₀ ℕ) (x : ι → E) (s : σ) : E :=
  eval₂Hom (algebraMap F E) x (monomial (a s) 1)

theorem monomialCoordinates_eq_prod
    {F E ι σ : Type} [CommRing F] [CommRing E] [Algebra F E] [Fintype ι]
    (a : σ → ι →₀ ℕ) (x : ι → E) (s : σ) :
    monomialCoordinates (F := F) a x s = ∏ j, x j ^ (a s j) := by
  rw [monomialCoordinates, eval₂Hom_monomial, map_one, one_mul]
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

@[simp] theorem monomialCoordinates_zero
    {F E ι σ : Type} [CommRing F] [CommRing E] [Algebra F E]
    (a : σ → ι →₀ ℕ) (x : ι → E) (z : σ) (hz : a z = 0) :
    monomialCoordinates (F := F) a x z = 1 := by
  simp [monomialCoordinates, hz]

theorem genericMonomialMap_comp_projectiveMonomialMap
    {F E ι σ : Type} [CommRing F] [CommRing E] [Algebra F E]
    (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (x : ι → E) :
    CurveMonomialMap.genericMonomialMap a z hz coordinate hcoordinate x ≫
      WeightedCompactification.projectiveMonomialMap a =
      normalizedMap (algebraMap F E) (monomialCoordinates (F := F) a x) z
        (monomialCoordinates_zero a x z hz) := by
  have heval : (eval₂Hom (algebraMap F E) x).comp
        (WeightedCompactification.affineMonomialMap (R := F) a) =
      eval₂Hom (algebraMap F E) (monomialCoordinates (F := F) a x) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [WeightedCompactification.affineMonomialMap]
    · intro b
      simp [WeightedCompactification.affineMonomialMap, monomialCoordinates]
  rw [CurveMonomialMap.genericMonomialMap, Category.assoc,
    WeightedCompactification.affineChartMap_comp_projectiveMonomialMap,
    fromUnitCoordinate_natural]
  unfold normalizedMap
  congr 1

theorem centerMorphism_eq_latticeProjectiveMap
    {F E σ : Type} [Field F] [Field E] [Algebra F E] [Fintype σ]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (g : CurveNormalizationModel.parameterCurve f hf ⟶ ProjectiveO1.projectiveSpace F σ)
    (y : σ → E) (z : σ) (hz : y z = 1)
    (hg : CurveNormalizationModel.parameterCurveGenericPoint f hf ≫ g =
      normalizedMap (algebraMap F E) y z hz)
    (p : CurveValuationCenter.NormalizedPlace F E) (i : σ) (hi : y i ≠ 0)
    (hspan : generatedLattice (PlaceValuationRing.ring p) y Finset.univ =
      Submodule.span (PlaceValuationRing.ring p) {y i}) :
    CurvePlaceCenter.centerMorphism f hf p ≫ g =
      latticeProjectiveMap (algebraMap F (PlaceValuationRing.ring p)) y i hi hspan := by
  apply CurvePlaceCenter.centerMorphism_comp_eq_of_generic f hf p
  rw [latticeProjectiveMap_generic _ y i hi hspan z hz, hg]
  rfl

theorem centerMorphism_globalMonomialMap
    {F E ι σ : Type} [Field F] [Field E] [Algebra F E] [Fintype σ]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ j, a (coordinate j) = Finsupp.single j 1)
    (x : ι → E)
    (g : CurveNormalizationModel.parameterCurve f hf ⟶
      Proj (WeightedCompactification.imageGrade (R := F) a))
    (hg : CurveNormalizationModel.parameterCurveGenericPoint f hf ≫ g =
      CurveMonomialMap.genericMonomialMap a z hz coordinate hcoordinate x)
    (p : CurveValuationCenter.NormalizedPlace F E) (i : σ)
    (hi : monomialCoordinates (F := F) a x i ≠ 0)
    (hspan : generatedLattice (PlaceValuationRing.ring p)
        (monomialCoordinates (F := F) a x) Finset.univ =
      Submodule.span (PlaceValuationRing.ring p) {monomialCoordinates (F := F) a x i}) :
    CurvePlaceCenter.centerMorphism f hf p ≫
        (g ≫ WeightedCompactification.projectiveMonomialMap a) =
      latticeProjectiveMap (algebraMap F (PlaceValuationRing.ring p))
        (monomialCoordinates (F := F) a x) i hi hspan := by
  apply centerMorphism_eq_latticeProjectiveMap f hf _ _ z
    (monomialCoordinates_zero a x z hz) _ p i hi hspan
  rw [← Category.assoc, hg]
  exact genericMonomialMap_comp_projectiveMonomialMap a z hz coordinate hcoordinate x

end PiExponent.CurveGlobalMonomialLocal

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveLatticeOrder ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.WeightedLocalSheaf PiExponent.WeightedLocalLattice
open PiExponent.WeightedSectionOrder PiExponent.LocalSectionOrder
open PiExponent.ProjectiveLatticePullback PiExponent.CurveLocalOrder

namespace PiExponent.ProjectiveLatticeOrder

variable {R A K σ : Type} [CommRing R] [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K] [Fintype σ]

theorem latticeCoordinates_order (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a})
    (b : σ) (hyb : y b ≠ 0) :
    ((IsDiscreteValuationRing.addVal A (latticeCoordinates y a hya hspan b)).toNat : ℤ) =
      WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y b) -
        WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y a) := by
  let c : A := latticeCoordinates y a hya hspan b
  have hc : c ≠ 0 := coordinate_coefficient_ne_zero y Finset.univ a
    (Finset.mem_univ a) hya hspan b (Finset.mem_univ b) hyb
  have hi := integerOrder_field_image_eq_length (K := K) hc
  have hu : Units.mk0 (algebraMap A K c)
      ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hc) =
      Units.mk0 (y b) hyb / Units.mk0 (y a) hya := by
    apply Units.ext
    simp only [Units.val_div_eq_div_val, Units.val_mk0]
    exact coordinate_coefficient_image y Finset.univ a (Finset.mem_univ a) hya hspan
      b (Finset.mem_univ b)
  rw [hu, WeightedCurveDegree.integerOrder_div, length_quotient_span_eq_addVal hc] at hi
  simpa only [WeightedPolynomialPole.coordinateOrder, dif_neg hyb, dif_neg hya] using hi.symm

theorem exists_frame_coordinate_orders
    (k : R →+* A) (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a}) :
    ∃ e : (Scheme.Modules.pullback (latticeProjectiveMap k y a hya hspan)).obj
      (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf ≅ O (Spec (CommRingCat.of A)),
      ∀ b : σ, y b ≠ 0 →
      ((sectionOrder e (pullbackSection (latticeProjectiveMap k y a hya hspan)
        (ProjectiveO1.coordinateSection b))).toNat : ℤ) =
        WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y b) -
          WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y a) := by
  dsimp only [latticeProjectiveMap]
  obtain ⟨e, he⟩ := ProjectiveLocalCoefficients.exists_frame_coordinate_coefficients k
    (latticeCoordinates y a hya hspan) a (latticeCoordinates_self y a hya hspan)
  refine ⟨e, fun b hb => ?_⟩
  unfold sectionOrder
  rw [he]
  exact latticeCoordinates_order y a hya hspan b hb

end PiExponent.ProjectiveLatticeOrder

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveGlobalCoordinateOrder ===
section
namespace OAI

noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.CurveNormalizationModel PiExponent.CurveModelPlaces
open PiExponent.CurveValuationCenter PiExponent.CurvePlaceCenter
open PiExponent.LocalSectionOrder PiExponent.WeightedLocalLattice
open PiExponent.ProjectiveLatticePullback PiExponent.WeightedPolynomialPole

namespace PiExponent.CurveGlobalCoordinateOrder

variable {E σ : Type} [Field E] [Algebra ℂ E] [Fintype σ]
variable (f : E) (hf : Transcendental ℂ f)
variable [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
variable (g : parameterCurve f hf ⟶ ProjectiveO1.projectiveSpace ℂ σ)
variable (y : σ → E) (z : σ) (hz : y z = 1)
variable (hg : parameterCurveGenericPoint f hf ≫ g =
  ProjectiveLocalCoefficients.normalizedMap (algebraMap ℂ E) y z hz)
include hg

omit [Fintype σ] in
theorem coordinateSection_ne_zero (b : σ) (hb : y b ≠ 0) :
    pullbackSection g (ProjectiveO1.coordinateSection b) ≠ 0 := by
  have hex : ∃ e : (Scheme.Modules.pullback (parameterCurveGenericPoint f hf ≫ g)).obj
      (ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).sheaf ≅ O (Spec (CommRingCat.of E)),
      localCoefficient e (pullbackSection (parameterCurveGenericPoint f hf ≫ g)
        (ProjectiveO1.coordinateSection b)) = y b := by
    rw [hg]
    obtain ⟨e, he⟩ := ProjectiveLocalCoefficients.exists_frame_coordinate_coefficients
      (algebraMap ℂ E) y z hz
    exact ⟨e, he b⟩
  obtain ⟨e, he⟩ := hex
  obtain ⟨e', he'⟩ := CompositePullbackCoefficient.exists_frame (parameterCurveGenericPoint f hf) g e
  have heq := congrArg (fun c => (Scheme.ΓSpecIso (CommRingCat.of E)).hom c)
    (he' (ProjectiveO1.coordinateSection b))
  change localCoefficient e' (pullbackSection (parameterCurveGenericPoint f hf)
    (pullbackSection g (ProjectiveO1.coordinateSection b))) =
    localCoefficient e (pullbackSection (parameterCurveGenericPoint f hf ≫ g)
      (ProjectiveO1.coordinateSection b)) at heq
  rw [he] at heq
  intro hs
  rw [hs] at heq
  have hz' : pullbackSection (parameterCurveGenericPoint f hf)
      (0 : O (parameterCurve f hf) ⟶
        (Scheme.Modules.pullback g).obj (ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).sheaf) = 0 := by
    simp [pullbackSection]
  rw [hz', (localCoefficient_eq_zero_iff _ _).mpr rfl] at heq
  exact hb heq.symm

theorem coordinate_divisor_order (p : NormalizedPlace ℂ E) (i : σ) (hi : y i ≠ 0)
    (hspan : generatedLattice (PlaceValuationRing.ring p) y Finset.univ =
      Submodule.span (PlaceValuationRing.ring p) {y i})
    (b : σ) (hb : y b ≠ 0) :
    (CurvePlaceSectionDivisor.divisor f hf
      ((ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).pullback g)
      (pullbackSection g (ProjectiveO1.coordinateSection b))
      (coordinateSection_ne_zero f hf g y z hz hg b hb) p : ℤ) =
      coordinateOrder p.valuation (y b) - coordinateOrder p.valuation (y i) := by
  have hmap := CurveGlobalMonomialLocal.centerMorphism_eq_latticeProjectiveMap
    f hf g y z hz hg p i hi hspan
  have hex : ∃ e : (Scheme.Modules.pullback (centerMorphism f hf p ≫ g)).obj
      (ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).sheaf ≅
        O (Spec (CommRingCat.of (PlaceValuationRing.ring p))),
      ((sectionOrder e (pullbackSection (centerMorphism f hf p ≫ g)
        (ProjectiveO1.coordinateSection b))).toNat : ℤ) =
        coordinateOrder p.valuation (y b) - coordinateOrder p.valuation (y i) := by
    rw [hmap, PlaceValuationRing.valuation_eq_fractionAddValuation]
    obtain ⟨e, he⟩ := ProjectiveLatticeOrder.exists_frame_coordinate_orders
      (algebraMap ℂ (PlaceValuationRing.ring p)) y i hi hspan
    exact ⟨e, he b hb⟩
  obtain ⟨e, he⟩ := hex
  obtain ⟨e', he'⟩ := CompositePullbackCoefficient.exists_frame (centerMorphism f hf p) g e
  erw [CurvePlaceSectionOrder.divisor_eq_local_order f hf _ _ _ p e']
  have heq := congrArg
    (fun c => (Scheme.ΓSpecIso (CommRingCat.of (PlaceValuationRing.ring p))).hom c)
    (he' (ProjectiveO1.coordinateSection b))
  change localCoefficient e' (pullbackSection (centerMorphism f hf p)
    (pullbackSection g (ProjectiveO1.coordinateSection b))) =
      localCoefficient e (pullbackSection (centerMorphism f hf p ≫ g)
        (ProjectiveO1.coordinateSection b)) at heq
  unfold sectionOrder at he ⊢
  exact (congrArg (fun c : PlaceValuationRing.ring p =>
    ((IsDiscreteValuationRing.addVal (PlaceValuationRing.ring p) c).toNat : ℤ)) heq).trans he

end PiExponent.CurveGlobalCoordinateOrder

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Polynomials.WeightedMonomialLattice ===
section
namespace OAI

noncomputable section
open scoped BigOperators
namespace PiExponent.WeightedMonomialLattice

open CurveLocalOrder WeightedLocalLattice WeightedPolynomialPole WeightedMonomialPole

theorem exists_weighted_generator
    {A K ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Fintype ι] [DecidableEq ι]
    (x : ι → K) (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (M : Finset (ι → ℕ)) (hzero : 0 ∈ M)
    (hpure : ∀ i, Pi.single i (powers i) ∈ M)
    (hbudget : ∀ a ∈ M, (∑ i, w i * (a i : ℚ)) ≤ R) :
    ∃ a ∈ M, (∏ i, x i ^ a i) ≠ 0 ∧
      (coordinateOrder (fractionAddValuation A K) (∏ i, x i ^ a i) : ℚ) =
        -R * coordinatePole (fractionAddValuation A K) x w ∧
      generatedLattice A (fun b => ∏ i, x i ^ b i) M =
        Submodule.span A {∏ i, x i ^ a i} ∧
      Nonempty (A ≃ₗ[A] generatedLattice A (fun b => ∏ i, x i ^ b i) M) := by
  obtain ⟨a,ha,han,hao,hmin⟩ := exists_minimizing_monomial
    (fractionAddValuation A K) x w hw hR powers hpowers M hzero hpure hbudget
  exact ⟨a,ha,han,hao,
    generatedLattice_eq_span_of_minimum _ M a ha han hmin,
    generatedLattice_rank_one_of_minimum _ M a ha han hmin⟩

end PiExponent.WeightedMonomialLattice

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Polynomials.WeightedMonomialFamilyLattice ===
section
namespace OAI

noncomputable section
open scoped BigOperators
open PiExponent.CurveValuationCenter PiExponent.WeightedPolynomialPole
open PiExponent.WeightedLocalLattice PiExponent.CurveGlobalMonomialLocal

namespace PiExponent.WeightedMonomialFamilyLattice

theorem exists_generator
    {E ι σ : Type} [Field E] [Algebra ℂ E] [Fintype ι] [Fintype σ]
    (p : NormalizedPlace ℂ E) (a : σ → ι →₀ ℕ) (x : ι → E)
    (z : σ) (hz : a z = 0) (w : ι → ℚ) (hw : ∀ j, 0 < w j)
    {R : ℚ} (hR : 0 < R) (powers : ι → ℕ)
    (hpowers : ∀ j, w j * (powers j : ℚ) = R)
    (pure : ι → σ) (hpure : ∀ j, a (pure j) = Finsupp.single j (powers j))
    (hbudget : ∀ s, (∑ j, w j * (a s j : ℚ)) ≤ R) :
    ∃ i : σ, monomialCoordinates (F := ℂ) a x i ≠ 0 ∧
      (coordinateOrder p.valuation (monomialCoordinates (F := ℂ) a x i) : ℚ) =
        -R * coordinatePole p.valuation x w ∧
      generatedLattice (PlaceValuationRing.ring p) (monomialCoordinates (F := ℂ) a x)
        Finset.univ = Submodule.span (PlaceValuationRing.ring p)
          {monomialCoordinates (F := ℂ) a x i} := by
  classical
  let M : Finset (ι → ℕ) := Finset.univ.image (fun s : σ => fun j => a s j)
  have hzero : 0 ∈ M := by
    apply Finset.mem_image.mpr
    refine ⟨z, Finset.mem_univ z, ?_⟩
    funext j
    simp [hz]
  have hpureM : ∀ j, Pi.single j (powers j) ∈ M := by
    intro j
    apply Finset.mem_image.mpr
    refine ⟨pure j, Finset.mem_univ _, ?_⟩
    ext k
    simp [hpure, Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hbudgetM : ∀ b ∈ M, (∑ j, w j * (b j : ℚ)) ≤ R := by
    intro b hb
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
    exact hbudget s
  obtain ⟨b, hb, hbn, hbo, hmin⟩ := WeightedMonomialPole.exists_minimizing_monomial
    p.valuation x w hw hR powers hpowers M hzero hpureM hbudgetM
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
  have hn : monomialCoordinates (F := ℂ) a x i ≠ 0 := by
    simpa only [monomialCoordinates_eq_prod] using hbn
  refine ⟨i, hn, ?_, ?_⟩
  · simpa only [monomialCoordinates_eq_prod] using hbo
  · apply generatedLattice_eq_span_of_minimum _ Finset.univ i (Finset.mem_univ i) hn
    intro j hj
    rw [← PlaceValuationRing.valuation_eq_fractionAddValuation]
    simpa only [monomialCoordinates_eq_prod] using
      hmin (fun k => a j k) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

end PiExponent.WeightedMonomialFamilyLattice

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.WeightedProjectiveCurveDegree ===
section
namespace OAI

noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.CurveNormalizationModel PiExponent.CurveValuationCenter
open PiExponent.CurveGlobalMonomialLocal PiExponent.WeightedPolynomialPole
open PiExponent.CurveGlobalCoordinateOrder

namespace PiExponent.WeightedProjectiveCurveDegree

variable {E ι σ : Type} [Field E] [Algebra ℂ E] [Fintype ι] [Fintype σ]
variable (f : E) (hf : Transcendental ℂ f)
variable [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]

theorem ambient_pullback_degree
    (a : σ → ι →₀ ℕ) (x : ι → E) (z : σ) (hz : a z = 0)
    (g : parameterCurve f hf ⟶ ProjectiveO1.projectiveSpace ℂ σ)
    (hg : parameterCurveGenericPoint f hf ≫ g =
      ProjectiveLocalCoefficients.normalizedMap (algebraMap ℂ E)
        (monomialCoordinates (F := ℂ) a x) z (monomialCoordinates_zero a x z hz))
    (w : ι → ℚ) (hw : ∀ j, 0 < w j) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ j, w j * (powers j : ℚ) = R)
    (pure : ι → σ) (hpure : ∀ j, a (pure j) = Finsupp.single j (powers j))
    (hbudget : ∀ s, (∑ j, w j * (a s j : ℚ)) ≤ R)
    (hfinite : ∀ q : E, Transcendental ℂ q →
      FiniteDimensional (IntermediateField.adjoin ℂ {q}) E) :
    ((eulerCharacteristic (parameterCurveStructureMap f hf) 1
        ((ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).pullback g).sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) : ℤ) : ℝ) =
      (R : ℝ) * CurveContactSum.weightedDegree hfinite x w := by
  classical
  let y := monomialCoordinates (F := ℂ) a x
  have hyz : y z = 1 := monomialCoordinates_zero a x z hz
  have hyzn : y z ≠ 0 := hyz ▸ one_ne_zero
  let L := (ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).pullback g
  let s := pullbackSection g (ProjectiveO1.coordinateSection z)
  have hs : s ≠ 0 := coordinateSection_ne_zero f hf g y z hyz hg z hyzn
  let D := CurvePlaceSectionDivisor.divisor f hf L s hs
  let P := CurveContactSum.weightedPoleDivisor hfinite x w
  have hcoeff : ∀ p, (D p : ℝ) = (R : ℝ) * (P p : ℝ) := by
    intro p
    obtain ⟨i, hi, horder, hspan⟩ := WeightedMonomialFamilyLattice.exists_generator
      p a x z hz w hw hR powers hpowers pure hpure hbudget
    have hd := coordinate_divisor_order f hf g y z hyz hg p i hi hspan z hyzn
    have hzero : coordinateOrder p.valuation (y z) = 0 := by
      rw [hyz]
      simp [coordinateOrder]
    rw [hzero, zero_sub] at hd
    have hq : (D p : ℚ) = R * coordinatePole p.valuation x w := by
      have hdq : (D p : ℚ) = -(coordinateOrder p.valuation (y i) : ℚ) := by
        exact_mod_cast hd
      rw [hdq, horder]
      ring
    exact_mod_cast hq
  let T := D.support ∪ P.support
  have hDT : D.support ⊆ T := Finset.subset_union_left
  have hPT : P.support ⊆ T := Finset.subset_union_right
  have hdeg := CurvePlaceSectionDivisor.degree_eq_euler_difference_full f hf L s hs
  change ((eulerCharacteristic (parameterCurveStructureMap f hf) 1 L.sheaf -
    eulerCharacteristic (parameterCurveStructureMap f hf) 1
      (structureSheaf (parameterCurve f hf)) : ℤ) : ℝ) = _
  rw [← hdeg]
  change ((D.sum (fun _ n => (n : ℤ)) : ℤ) : ℝ) = (R : ℝ) * P.sum (fun _ n => (n : ℝ))
  rw [D.sum_of_support_subset hDT (fun _ n => (n : ℤ)) (by simp),
    P.sum_of_support_subset hPT (fun _ n => (n : ℝ)) (by simp)]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => hcoeff p)

theorem weighted_pullback_degree
    (a : σ → ι →₀ ℕ) (x : ι → E) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ j, a (coordinate j) = Finsupp.single j 1)
    (g : parameterCurve f hf ⟶ Proj (WeightedCompactification.imageGrade (R := ℂ) a))
    (hg : parameterCurveGenericPoint f hf ≫ g =
      CurveMonomialMap.genericMonomialMap a z hz coordinate hcoordinate x)
    (w : ι → ℚ) (hw : ∀ j, 0 < w j) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ j, w j * (powers j : ℚ) = R)
    (pure : ι → σ) (hpure : ∀ j, a (pure j) = Finsupp.single j (powers j))
    (hbudget : ∀ s, (∑ j, w j * (a s j : ℚ)) ≤ R)
    (hfinite : ∀ q : E, Transcendental ℂ q →
      FiniteDimensional (IntermediateField.adjoin ℂ {q}) E) :
    ((eulerCharacteristic (parameterCurveStructureMap f hf) 1
        ((WeightedCompactification.lineBundle (R := ℂ) a).pullback g).sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) : ℤ) : ℝ) =
      (R : ℝ) * CurveContactSum.weightedDegree hfinite x w := by
  have he := eulerCharacteristic_iso (parameterCurveStructureMap f hf)
    ((Scheme.Modules.pullbackComp g (WeightedCompactification.projectiveMonomialMap a)).app
      (ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).sheaf) 1
  change eulerCharacteristic (parameterCurveStructureMap f hf) 1
      ((WeightedCompactification.lineBundle (R := ℂ) a).pullback g).sheaf = _ at he
  rw [he]
  apply ambient_pullback_degree f hf a x z hz _ _ w hw hR powers hpowers pure hpure hbudget hfinite
  rw [← Category.assoc, hg]
  exact genericMonomialMap_comp_projectiveMonomialMap a z hz coordinate hcoordinate x

end PiExponent.WeightedProjectiveCurveDegree

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizedDegreeTransfer ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizedDegreeTransfer
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open NumericalAmpleness CurveNormalizationModel
variable {B X : Scheme.{0}} {E : Type} [Field E] [Algebra ℂ E]

theorem curveDegree_eq_normalized
    (p : B ⟶ Spec (.of ℂ)) [IsProper p]
    (H : LineBundle B) (hH : H.IsAmple) (C : IntegralCurve B)
    (f : E) (hf : Transcendental ℂ f)
    [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
    (g : parameterCurve f hf ⟶ C.scheme) [IsFinite g]
    (hg : g ≫ C.embedding ≫ p = parameterCurveStructureMap f hf)
    (W : C.scheme.Opens) (hW : W ≠ ⊥) [IsIso (g ∣_ W)] (L : LineBundle B) :
    curveDegree p L C =
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
          (L.pullback (g ≫ C.embedding)).sheaf -
        eulerCharacteristic (parameterCurveStructureMap f hf) 1
          (structureSheaf (parameterCurve f hf)) := by
  have h := CurveNormalizationDegree.parameterCurve_pullback_euler_degree_of_ample
    (C.embedding ≫ p) (H.pullback C.embedding)
    (LineBundle.IsAmple.pullback_closedImmersion H hH C.embedding)
    C.dimension.le f hf g hg W hW (L.pullback C.embedding)
  have he := eulerCharacteristic_iso (parameterCurveStructureMap f hf)
    ((Scheme.Modules.pullbackComp g C.embedding).app L.sheaf) 1
  change eulerCharacteristic (parameterCurveStructureMap f hf) 1
    ((L.pullback C.embedding).pullback g).sheaf = _ at he
  rw [he] at h
  exact h.symm

theorem curveDegree_pullback_eq_normalized
    (p : B ⟶ Spec (.of ℂ)) [IsProper p]
    (H : LineBundle B) (hH : H.IsAmple) (C : IntegralCurve B)
    (f : E) (hf : Transcendental ℂ f)
    [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
    (g : parameterCurve f hf ⟶ C.scheme) [IsFinite g]
    (hg : g ≫ C.embedding ≫ p = parameterCurveStructureMap f hf)
    (W : C.scheme.Opens) (hW : W ≠ ⊥) [IsIso (g ∣_ W)]
    (π : B ⟶ X) (L : LineBundle X) :
    curveDegree p (L.pullback π) C =
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
          (L.pullback (g ≫ C.embedding ≫ π)).sheaf -
        eulerCharacteristic (parameterCurveStructureMap f hf) 1
          (structureSheaf (parameterCurve f hf)) := by
  rw [curveDegree_eq_normalized p H hH C f hf g hg W hW]
  have he := eulerCharacteristic_iso (parameterCurveStructureMap f hf)
    ((Scheme.Modules.pullbackComp (g ≫ C.embedding) π).app L.sheaf) 1
  change eulerCharacteristic (parameterCurveStructureMap f hf) 1
    ((L.pullback π).pullback (g ≫ C.embedding)).sheaf = _ at he
  rw [he]
  simp only [Category.assoc, LineBundle.pullback]

theorem weighted_curveDegree
    {ι σ : Type} [Fintype ι] [Fintype σ]
    (a : σ → ι →₀ ℕ) (x : ι → E) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ j, a (coordinate j) = Finsupp.single j 1)
    (p : B ⟶ Spec (.of ℂ)) [IsProper p]
    (H : LineBundle B) (hH : H.IsAmple) (C : IntegralCurve B)
    (f : E) (hf : Transcendental ℂ f)
    [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
    (g : parameterCurve f hf ⟶ C.scheme) [IsFinite g]
    (hg : g ≫ C.embedding ≫ p = parameterCurveStructureMap f hf)
    (W : C.scheme.Opens) (hW : W ≠ ⊥) [IsIso (g ∣_ W)]
    (π : B ⟶ Proj (WeightedCompactification.imageGrade (R := ℂ) a))
    (hcoord : parameterCurveGenericPoint f hf ≫ (g ≫ C.embedding ≫ π) =
      CurveMonomialMap.genericMonomialMap a z hz coordinate hcoordinate x)
    (w : ι → ℚ) (hw : ∀ j, 0 < w j) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ j, w j * (powers j : ℚ) = R)
    (pure : ι → σ) (hpure : ∀ j, a (pure j) = Finsupp.single j (powers j))
    (hbudget : ∀ s, (∑ j, w j * (a s j : ℚ)) ≤ R)
    (hfinite : ∀ q : E, Transcendental ℂ q →
      FiniteDimensional (IntermediateField.adjoin ℂ {q}) E) :
    (curveDegree p ((WeightedCompactification.lineBundle (R := ℂ) a).pullback π) C : ℝ) =
      (R : ℝ) * CurveContactSum.weightedDegree hfinite x w := by
  rw [curveDegree_pullback_eq_normalized p H hH C f hf g hg W hW]
  exact WeightedProjectiveCurveDegree.weighted_pullback_degree f hf a x z hz
    coordinate hcoordinate (g ≫ C.embedding ≫ π) hcoord w hw hR powers hpowers
    pure hpure hbudget hfinite

end PiExponent.CurveNormalizedDegreeTransfer

end

end OAI
end

section
variable [Fact OAI.PiExponent.CurveInequalityStatement]

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.AdmissibleCurveInequality__Tail ===
section
namespace OAI
noncomputable section
open scoped BigOperators
namespace PiExponent.AdmissibleParameters
variable {nu Lambda C : ℝ} (d : AdmissibleParameters nu Lambda C)

theorem exact_weighted_curve_inequality
    {E : Type} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
    (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) :
    let hres := PlaceLocalRing.residue_integral htrdeg.le
    let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
    let z : Fin (d.m+1) → E := Fin.cases y x
    let hz := CurveInequality.nonconstant_coordinates z hgen htrdeg
    (1+(d.sigma : ℝ)) * ∑ p ∈ CurveContactFamily.places hfinite z d.curveCenters hz,
      (CurveContactFamily.contact hres hfinite z d.curveCenters hz d.curveJetWeights p : ℝ) ≤
        CurveContactSum.weightedDegree hfinite z d.curveDegreeWeights :=
  (Fact.out (p := OAI.PiExponent.CurveInequalityStatement)) d y x d.curveCenters d.curveCenters_injective hgen htrdeg

end PiExponent.AdmissibleParameters
end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.BlowupCurveMargin ===
section
namespace OAI

noncomputable section
namespace PiExponent.BlowupCurveMargin
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open NumericalAmpleness
variable {B X : Scheme.{0}}

theorem curve_degree_laws (p : B ⟶ Spec (.of ℂ)) [IsProper p]
    (H : LineBundle B) (hH : H.IsAmple) (C : IntegralCurve B) :
    (∀ L M : LineBundle B, curveDegree p (L.tensor M) C =
      curveDegree p L C + curveDegree p M C) ∧
    (∀ (L : LineBundle B) (n : ℕ), curveDegree p (L.pow n) C =
      (n : ℤ) * curveDegree p L C) := by
  let HC := H.pullback C.embedding
  have hHC : HC.IsAmple := LineBundle.IsAmple.pullback_closedImmersion H hH C.embedding
  have hfinite := CurveDegree.finite_line_cohomology_of_ample (C.embedding ≫ p) HC hHC
  have hH2 : CurveDegree.LineCohomologyTwoZero C.scheme := by
    intro M
    exact ⟨fun a b =>
      (lineBundle_cohomology_zero_of_dimension_le 1 (C.embedding ≫ p) HC hHC M
        C.dimension.le 2 (by omega) a).trans
      (lineBundle_cohomology_zero_of_dimension_le 1 (C.embedding ≫ p) HC hHC M
        C.dimension.le 2 (by omega) b).symm⟩
  exact ⟨fun L M => curveDegree_tensor p H hH L M C hfinite hH2,
    fun L n => curveDegree_pow p H hH L C hfinite hH2 n⟩

def marginCoefficient (a : ℕ) (σ : ℝ) : ℝ := σ / ((a : ℝ) * (1 + σ) - 1)

theorem marginCoefficient_pos {a : ℕ} (ha : 1 < a) {σ : ℝ} (hσ : 0 < σ) :
    0 < marginCoefficient a σ := by
  apply div_pos hσ
  exact NefAmple.combination_denominator_pos (by exact_mod_cast ha) hσ

theorem margin_of_nonnegative_degree
    (p : B ⟶ Spec (.of ℂ)) [IsProper p] (A J : LineBundle B)
    (a : ℕ) (ha : 1 < a) (hample : ((A.pow a).tensor J).IsAmple)
    (σ : ℝ) (hσ : 0 < σ) (C : IntegralCurve B)
    (hn : 0 ≤ (curveDegree p A C : ℝ) + (1 + σ) * (curveDegree p J C : ℝ)) :
    marginCoefficient a σ * (curveDegree p ((A.pow a).tensor J) C : ℝ) ≤
      (curveDegree p (A.tensor J) C : ℝ) := by
  obtain ⟨ht,hp⟩ := curve_degree_laws p ((A.pow a).tensor J) hample C
  rw [ht, hp, ht]
  push_cast
  unfold marginCoefficient
  have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
  have hd := NefAmple.combination_denominator_pos ha' hσ
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  have hn' := mul_nonneg (sub_pos.mpr ha').le hn
  nlinarith

theorem curveDegree_zero_of_frame (p : B ⟶ Spec (.of ℂ))
    (J : LineBundle B) (C : IntegralCurve B)
    (e : (J.pullback C.embedding).sheaf ≅ structureSheaf C.scheme) :
    curveDegree p J C = 0 := by
  unfold curveDegree
  change eulerCharacteristic (C.embedding ≫ p) 1 (J.pullback C.embedding).sheaf - _ = 0
  rw [eulerCharacteristic_iso (C.embedding ≫ p) e 1]
  exact sub_self _

theorem margin_of_exceptional_frame
    (p : B ⟶ Spec (.of ℂ)) [IsProper p] (A J : LineBundle B)
    (a : ℕ) (ha : 1 < a) (hample : ((A.pow a).tensor J).IsAmple)
    (σ : ℝ) (hσ : 0 < σ) (C : IntegralCurve B)
    (e : (J.pullback C.embedding).sheaf ≅ structureSheaf C.scheme) :
    marginCoefficient a σ * (curveDegree p ((A.pow a).tensor J) C : ℝ) ≤
      (curveDegree p (A.tensor J) C : ℝ) := by
  have hj := curveDegree_zero_of_frame p J C e
  have hpos := curveDegree_pos_of_ample p ((A.pow a).tensor J) hample C
  obtain ⟨ht,hp⟩ := curve_degree_laws p ((A.pow a).tensor J) hample C
  rw [ht, hp, hj, add_zero] at hpos
  have ha' : (0 : ℤ) < a := by exact_mod_cast (Nat.zero_lt_of_lt ha)
  have hA := (mul_pos_iff_of_pos_left ha').mp hpos
  apply margin_of_nonnegative_degree p A J a ha hample σ hσ C
  rw [hj]
  simpa using (show (0 : ℝ) ≤ (curveDegree p A C : ℝ) by exact_mod_cast hA.le)

theorem margin_of_avoids_center
    (p : B ⟶ Spec (.of ℂ)) [IsProper p]
    (I : X.IdealSheafData) (π : B ⟶ X) (A J : LineBundle B)
    (ι : J.sheaf ⟶ structureSheaf B) (hJ : PresentsPullbackIdeal I π J ι)
    (a : ℕ) (ha : 1 < a) (hample : ((A.pow a).tensor J).IsAmple)
    (σ : ℝ) (hσ : 0 < σ) (C : IntegralCurve B)
    (havoid : ∀ c : C.scheme, (C.embedding ≫ π) c ∉ I.support) :
    marginCoefficient a σ * (curveDegree p ((A.pow a).tensor J) C : ℝ) ≤
      (curveDegree p (A.tensor J) C : ℝ) :=
  margin_of_exceptional_frame p A J a ha hample σ hσ C
    (InvertibleIdealAway.pullbackIsoOfAvoids I π J ι hJ C.embedding havoid)

theorem margin_of_image_outside_chart
    (p : B ⟶ Spec (.of ℂ)) [IsProper p]
    (I : X.IdealSheafData) (π : B ⟶ X) (A J : LineBundle B)
    (ι : J.sheaf ⟶ structureSheaf B) (hJ : PresentsPullbackIdeal I π J ι)
    (a : ℕ) (ha : 1 < a) (hample : ((A.pow a).tensor J).IsAmple)
    (σ : ℝ) (hσ : 0 < σ) (C : IntegralCurve B)
    (U : X.Opens) (hsupport : (I.support : Set X) ⊆ U)
    (hmiss : ∀ c : C.scheme, (C.embedding ≫ π) c ∉ U) :
    marginCoefficient a σ * (curveDegree p ((A.pow a).tensor J) C : ℝ) ≤
      (curveDegree p (A.tensor J) C : ℝ) :=
  margin_of_avoids_center p I π A J ι hJ a ha hample σ hσ C
    (fun c hc => hmiss c (hsupport hc))

theorem margin_of_contracted
    (p : B ⟶ Spec (.of ℂ)) [IsProper p] (π : B ⟶ X)
    (L : LineBundle X) (J : LineBundle B)
    (a : ℕ) (ha : 1 < a) (hample : (((L.pullback π).pow a).tensor J).IsAmple)
    (σ : ℝ) (hσ : 0 < σ) (C : IntegralCurve B)
    (x : X) (hc : Set.range (C.embedding ≫ π) ⊆ ({x} : Set X)) :
    marginCoefficient a σ * (curveDegree p (((L.pullback π).pow a).tensor J) C : ℝ) ≤
      (curveDegree p ((L.pullback π).tensor J) C : ℝ) := by
  have hA := ConstantPullbackDegree.curveDegree_eq_zero_of_contracted p L π C x hc
  have hpos := curveDegree_pos_of_ample p (((L.pullback π).pow a).tensor J) hample C
  obtain ⟨ht,hp⟩ := curve_degree_laws p (((L.pullback π).pow a).tensor J) hample C
  rw [ht, hp, hA, mul_zero, zero_add] at hpos
  apply margin_of_nonnegative_degree p (L.pullback π) J a ha hample σ hσ C
  rw [hA]
  exact add_nonneg (by norm_num) (mul_nonneg (by linarith)
    (by exact_mod_cast hpos.le))

variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
variable {E : Type} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]

def contactSum (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) : ℝ :=
  let hres := PlaceLocalRing.residue_integral htrdeg.le
  let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
  let z : Fin (d.m+1) → E := Fin.cases y x
  let hz := CurveInequality.nonconstant_coordinates z hgen htrdeg
  ∑ q ∈ CurveContactFamily.places hfinite z d.curveCenters hz,
    (CurveContactFamily.contact hres hfinite z d.curveCenters hz d.curveJetWeights q : ℝ)

def poleDegree (y : E) (x : Fin d.m → E) (htrdeg : Algebra.trdeg ℂ E = 1) : ℝ :=
  CurveContactSum.weightedDegree
    (CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg)
    (Fin.cases y x : Fin (d.m+1) → E) d.curveDegreeWeights

theorem actual_contact_bound (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) :
    (1 + (d.sigma : ℝ)) * contactSum d y x hgen htrdeg ≤ poleDegree d y x htrdeg :=
  d.exact_weighted_curve_inequality y x hgen htrdeg

theorem margin_of_actual_contact_degrees
    (p : B ⟶ Spec (.of ℂ)) [IsProper p] (A J : LineBundle B)
    (a : ℕ) (ha : 1 < a) (hample : ((A.pow a).tensor J).IsAmple)
    (C : IntegralCurve B) (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) (R : ℚ) (hR : 0 < R)
    (hA : (curveDegree p A C : ℝ) = (R : ℝ) * poleDegree d y x htrdeg)
    (hJ : (curveDegree p J C : ℝ) = -(R : ℝ) * contactSum d y x hgen htrdeg) :
    marginCoefficient a d.sigma * (curveDegree p ((A.pow a).tensor J) C : ℝ) ≤
      (curveDegree p (A.tensor J) C : ℝ) := by
  apply margin_of_nonnegative_degree p A J a ha hample d.sigma d.sigma_pos C
  rw [hA, hJ]
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR.le
  have h := mul_le_mul_of_nonneg_left (actual_contact_bound d y x hgen htrdeg) hR'
  nlinarith

end PiExponent.BlowupCurveMargin

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.ExceptionalCurveDegree ===
section
namespace OAI

namespace PiExponent.ExceptionalCurveDegree
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal PiExponent.SectionImageIdeal
variable {X Y : Scheme.{0}}

def inverseSection (J : LineBundle Y) (ι : J.sheaf ⟶ O Y) :
    GlobalSections Y J.inverse.sheaf :=
  (lineTensorInverseIso J).inv ≫ tensorInclusion J J.inverse ι

theorem inverseSection_zeroIdeal (J : LineBundle Y) (ι : J.sheaf ⟶ O Y)
    [J.sheaf.IsQuasicoherent] :
    zeroIdeal J.inverse (inverseSection J ι) = imageIdealSheaf ι := by
  classical
  have hc (y : Y) := common_affine_frames J J.inverse y
  choose U hy e f using hc
  let e' y := (e y).some
  let f' y := (f y).some
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U
  · apply top_unique
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hy y⟩
  · intro y
    let V := U y
    let a := Scheme.Modules.restrictUnitIso V.1.ι
    let b := tensorFrame J J.inverse V.1 (e' y) (f' y)
    rw [zeroIdeal_on_frame J.inverse (inverseSection J ι) V (f' y),
      imageIdealSheaf_on_frame ι V (e' y)]
    change Ideal.span {affineMapCoefficient V a (f' y)
      ((lineTensorInverseIso J).inv ≫ tensorInclusion J J.inverse ι)} = _
    erw [affineMapCoefficient_comp V a b (f' y),
      ← Ideal.span_singleton_mul_span_singleton]
    have hu : IsUnit (affineMapCoefficient V a b (lineTensorInverseIso J).inv) := by
      apply IsUnit.map V.1.topIso.hom.hom
      exact (end_isIso_iff _).mp
        (a.symm ≪≫ ((Scheme.Modules.restrictFunctor V.1.ι).mapIso
          (lineTensorInverseIso J)).symm ≪≫ b).isIso_hom
    rw [Ideal.span_singleton_eq_top.mpr hu, Ideal.top_mul]
    exact tensor_inclusion_ideal J J.inverse ι V (e' y) (f' y)

theorem inverseSection_zeroIdeal_eq_comap
    (I : X.IdealSheafData) (π : Y ⟶ X)
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y)
    (hJ : PresentsPullbackIdeal I π J ι) :
    zeroIdeal J.inverse (inverseSection J ι) = I.comap π := by
  let := GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation J
  rw [inverseSection_zeroIdeal, PresentedIdealIso.imageIdealSheaf_eq_comap I π J ι hJ]

theorem zeroIdeal_pullback (L : LineBundle X) (s : GlobalSections X L.sheaf)
    (f : Y ⟶ X) :
    zeroIdeal (L.pullback f) (pullbackSection f s) = (zeroIdeal L s).comap f := by
  classical
  have hlocal (y : Y) : ∃ V : Y.affineOpens, y ∈ V.1 ∧
      (zeroIdeal (L.pullback f) (pullbackSection f s)).ideal V =
        ((zeroIdeal L s).comap f).ideal V := by
    obtain ⟨U, hU, ⟨e⟩⟩ := PiExponentSeshadri.InvertibleLocal.affine_frame L (f y)
    obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset
      (show y ∈ f ⁻¹ᵁ U.1 from hU)
    let g := f.resLE U.1 V hVU
    obtain ⟨eF, he⟩ := exists_restricted_pullback_frame_all_of_factor f U.1 V g
      (Scheme.Hom.resLE_comp_ι f hVU).symm e
    refine ⟨⟨V, hV⟩, hyV, ?_⟩
    rw [zeroIdeal_on_frame (L.pullback f) (pullbackSection f s) ⟨V, hV⟩ eF,
      PiExponentSeshadri.IdealPullback.comap_ideal (zeroIdeal L s) f ⟨V, hV⟩ U hVU,
      zeroIdeal_on_frame L s U e, Ideal.map_span, Set.image_singleton]
    erw [he s]
    congr 2
    change V.topIso.hom ((f.resLE U.1 V hVU).appTop _) = _
    have ht : (f.resLE U.1 V hVU).appTop = U.1.topIso.hom ≫
        f.appLE U.1 V hVU ≫ V.topIso.inv := by
      simpa only [Scheme.Hom.appTop, Scheme.Hom.appLE_eq_app] using!
        (Scheme.Hom.resLE_app_top f hVU)
    rw [ht]
    simp only [CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  choose V hy hV using hlocal
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top V
  · apply top_unique
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hy y⟩
  · exact hV

theorem zeroIdeal_zero (L : LineBundle X) : zeroIdeal L 0 = ⊥ := by
  classical
  choose U hx e using fun x : X => PiExponentSeshadri.InvertibleLocal.affine_frame L x
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U
  · apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  · intro x
    rw [zeroIdeal_on_frame L 0 (U x) (e x).some]
    erw [restrictSection_zero, coefficient_zero, map_zero, Ideal.span_singleton_zero]
    rfl

theorem pullback_inverseSection_zeroIdeal
    (I : X.IdealSheafData) (π : Y ⟶ X)
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y)
    (hJ : PresentsPullbackIdeal I π J ι)
    {Z : Scheme.{0}} (g : Z ⟶ Y) :
    zeroIdeal (J.inverse.pullback g) (pullbackSection g (inverseSection J ι)) =
      I.comap (g ≫ π) := by
  rw [zeroIdeal_pullback, inverseSection_zeroIdeal_eq_comap I π J ι hJ,
    Scheme.IdealSheafData.comap_comp]

theorem pullback_inverseSection_ne_zero
    (I : X.IdealSheafData) (π : Y ⟶ X)
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y)
    (hJ : PresentsPullbackIdeal I π J ι)
    {Z : Scheme.{0}} (g : Z ⟶ Y) (hg : I.comap (g ≫ π) ≠ ⊥) :
    pullbackSection g (inverseSection J ι) ≠ 0 := by
  intro hs
  have h := pullback_inverseSection_zeroIdeal I π J ι hJ g
  rw [hs] at h
  exact hg (h.symm.trans (zeroIdeal_zero _))

theorem zeroIdeal_spec_top {A : Type} [CommRing A]
    (L : LineBundle (Spec (CommRingCat.of A)))
    (s : GlobalSections _ L.sheaf) (e : L.sheaf ≅ O (Spec (CommRingCat.of A))) :
    ((zeroIdeal L s).ideal ⟨⊤, isAffineOpen_top _⟩).map
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom =
        Ideal.span {LocalSectionOrder.localCoefficient e s} := by
  change (imageIdeal (L.dualSection s) ⊤).map _ = _
  rw [imageIdeal_top_of_frame (L.dualSection s)
    (InverseFrames.pairingFrame (lineTensorInverseIso L) e)]
  change (Ideal.span {endValue ((InverseFrames.pairingFrame (lineTensorInverseIso L) e).inv ≫
    InverseFrames.dualMap (lineTensorInverseIso L) s)}).map _ = _
  erw [InverseFrames.dualMap_coefficient]
  rw [Ideal.map_span, Set.image_singleton]
  rfl

def localIdeal {A : Type} [CommRing A] (I : X.IdealSheafData)
    (q : Spec (CommRingCat.of A) ⟶ X) : Ideal A :=
  ((I.comap q).ideal ⟨⊤, isAffineOpen_top _⟩).map
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom

theorem localIdeal_specIdeal {A B : Type} [CommRing A] [CommRing B]
    (I : Ideal B) (φ : B →+* A) :
    localIdeal (PiExponentSeshadri.IdealPullback.specIdeal I)
      (Spec.map (CommRingCat.ofHom φ)) = I.map φ := by
  unfold localIdeal
  rw [PiExponentSeshadri.IdealPullback.specIdeal_comap,
    PiExponentSeshadri.IdealPullback.specIdeal_top, Ideal.map_map]
  have he : (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom = RingHom.id A := by
    ext a
    exact (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id_apply a
  rw [he, Ideal.map_id]

theorem localIdeal_compactIdeal {A : Type} [CommRing A]
    {m : ℕ} {K : Type} [Fintype K] (c : K → Fin m → ℂ)
    (T : Fin m → ℕ) (e : Fin (m+1) → ℕ)
    (j : CompactLogJetIdeal.affineSpace m ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (φ : CompactLogJetIdeal.coordinateRing m →+* A) :
    localIdeal (CompactLogJetIdeal.compactIdeal c T e j)
      (Spec.map (CommRingCat.ofHom φ) ≫ j) =
        (CompactLogJetIdeal.polynomialIdeal c T e).map φ := by
  unfold localIdeal
  rw [Scheme.IdealSheafData.comap_comp, CompactLogJetIdeal.restrict_compactIdeal]
  exact localIdeal_specIdeal _ φ

theorem localIdeal_eq_top_of_not_mem {A : Type} [CommRing A] [IsLocalRing A]
    (I : X.IdealSheafData) (q : Spec (CommRingCat.of A) ⟶ X)
    (hq : q (IsLocalRing.closedPoint A) ∉ I.support) : localIdeal I q = ⊤ := by
  have havoid (a : Spec (CommRingCat.of A)) : q a ∉ I.support :=
    ((IsLocalRing.specializes_closedPoint a).map q.continuous).mem_open
      I.support.isClosed.isOpen_compl hq
  have ht := CompactJetIdeal.restrict_eq_top_of_disjoint I q havoid
  unfold localIdeal
  rw [ht]
  exact Ideal.map_top _

section Curve
open CurveNormalizationModel CurveValuationCenter CurvePlaceCenter
open LocalSectionOrder
variable {E : Type} [Field E] [Algebra ℂ E]
variable (f : E) (hf : Transcendental ℂ f)
variable [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]

theorem map_powerIdeal_eq_top_of_transcendental {m : ℕ}
    (z : Fin (m+1) → E) (hz : ∃ i, Transcendental ℂ (z i))
    (c : Fin m → ℂ) (T : Fin m → ℕ) (e : Fin (m+1) → ℕ) :
    (CompactJetPolynomial.powerIdeal c (CompactJetPolynomial.logPolynomials T) e).map
      (MvPolynomial.aeval z).toRingHom = ⊤ := by
  classical
  have hn : ∃ i, MvPolynomial.aeval z
      (CompactJetPolynomial.coordinates c (CompactJetPolynomial.logPolynomials T) i) ≠ 0 := by
    by_contra h
    push Not at h
    have hle : Ideal.span (Set.range
        (CompactJetPolynomial.coordinates c (CompactJetPolynomial.logPolynomials T))) ≤
        RingHom.ker (MvPolynomial.aeval z).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact h i
    rw [CompactJetPolynomial.span_coordinates c _
      (CompactJetPolynomial.logPolynomials_eval_zero T)] at hle
    obtain ⟨i, hi⟩ := hz
    have hc : MvPolynomial.X i - MvPolynomial.C (CompactJetPolynomial.center c i) ∈
        WeightedBezout.pointIdeal (CompactJetPolynomial.center c) := by
      change MvPolynomial.aeval (CompactJetPolynomial.center c) _ = 0
      simp
    have he := hle hc
    change MvPolynomial.aeval z _ = 0 at he
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at he
    exact hi (he ▸ isAlgebraic_algebraMap (CompactJetPolynomial.center c i))
  obtain ⟨i, hi⟩ := hn
  apply Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem _ (show
      CompactJetPolynomial.coordinates c (CompactJetPolynomial.logPolynomials T) i ^ e i ∈
        CompactJetPolynomial.powerIdeal c (CompactJetPolynomial.logPolynomials T) e from
          Ideal.subset_span (Set.mem_range_self i)))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
  exact (isUnit_iff_ne_zero.mpr hi).pow (e i)

theorem compactIdeal_comap_ne_bot_of_generic {m : ℕ} {K : Type} [Fintype K]
    (c : K → Fin m → ℂ) (T : Fin m → ℕ) (e : Fin (m+1) → ℕ)
    (j : CompactLogJetIdeal.affineSpace m ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (g : parameterCurve f hf ⟶ X) (z : Fin (m+1) → E)
    (hz : ∃ i, Transcendental ℂ (z i))
    (hgeneric : parameterCurveGenericPoint f hf ≫ g =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval z).toRingHom) ≫ j) :
    (CompactLogJetIdeal.compactIdeal c T e j).comap g ≠ ⊥ := by
  have htop : localIdeal (CompactLogJetIdeal.compactIdeal c T e j)
      (parameterCurveGenericPoint f hf ≫ g) = ⊤ := by
    rw [hgeneric, localIdeal_compactIdeal]
    unfold CompactLogJetIdeal.polynomialIdeal
    change Ideal.mapHom (MvPolynomial.aeval z).toRingHom _ = _
    rw [map_prod]
    have ht : ∀ k : K, (CompactJetPolynomial.powerIdeal (c k)
        (CompactJetPolynomial.logPolynomials T) e).map (MvPolynomial.aeval z).toRingHom = ⊤ :=
      fun k => map_powerIdeal_eq_top_of_transcendental z hz (c k) T e
    simp only [Ideal.mapHom_apply, ht]
    rw [← Ideal.one_eq_top]
    exact Finset.prod_const_one
  intro hzero
  have hb : localIdeal (CompactLogJetIdeal.compactIdeal c T e j)
      (parameterCurveGenericPoint f hf ≫ g) = ⊥ := by
    simp only [localIdeal, Scheme.IdealSheafData.comap_comp, hzero,
      Scheme.IdealSheafData.comap_bot]
    exact Ideal.map_bot
  exact bot_ne_top (hb.symm.trans htop)

theorem centerMorphism_eq_centeredLift [X.IsSeparated]
    {m : ℕ} (j : CompactLogJetIdeal.affineSpace m ⟶ X)
    (g : parameterCurve f hf ⟶ X) (z : Fin (m+1) → E)
    (hgeneric : parameterCurveGenericPoint f hf ≫ g =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval z).toRingHom) ≫ j)
    (p : NormalizedPlace ℂ E) (c : Fin m → ℂ)
    (hc : CurveCenters.Centered z (Fin.cases 1 c) p) :
    centerMorphism f hf p ≫ g =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval (PlaceCenteredBranch.lift p z (Fin.cases 1 c) hc)).toRingHom) ≫ j := by
  apply centerMorphism_comp_eq_of_generic f hf p g
  rw [hgeneric, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro P
  exact PlaceCenteredBranch.lift_aeval p z (Fin.cases 1 c) hc P

theorem localIdeal_length_eq_logContact [X.IsSeparated]
    {m K : ℕ} (c : Fin K → Fin m → ℂ) (hc : Function.Injective c)
    (T : Fin m → ℕ) (e : Fin (m+1) → ℕ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (R : ℚ) (he : ∀ i, v i * (e i : ℚ) = R)
    (hT : ∀ i, v i.succ < (T i : ℚ) * v 0)
    (j : CompactLogJetIdeal.affineSpace m ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (g : parameterCurve f hf ⟶ X) (z : Fin (m+1) → E)
    (hz : ∃ i, Transcendental ℂ (z i))
    (hgeneric : parameterCurveGenericPoint f hf ≫ g =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval z).toRingHom) ≫ j)
    (p : NormalizedPlace ℂ E)
    [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField (PlaceValuationRing.ring p))]
    (k : Fin K) (hcenter : CurveCenters.Centered z (Fin.cases 1 (c k)) p) :
    ((Module.length (PlaceValuationRing.ring p)
      ((PlaceValuationRing.ring p) ⧸
        localIdeal (CompactLogJetIdeal.compactIdeal c T e j)
          (centerMorphism f hf p ≫ g))).toNat : ℚ) =
      R * PlaceCenteredBranch.logContact p z (c k) hcenter
        (CurveContactFamily.nonconstant z (c k) hz) v := by
  let a := PlaceCenteredBranch.lift p z (Fin.cases 1 (c k)) hcenter
  have ha : (Fin.cases (a 0) (fun i => a i.succ) : Fin (m+1) → PlaceValuationRing.ring p) = a := by
    funext i
    cases i using Fin.cases <;> rfl
  have hy := PlaceCenteredBranch.lift_residue p z (Fin.cases 1 (c k)) hcenter 0
  have hx := fun i : Fin m =>
    PlaceCenteredBranch.lift_residue p z (Fin.cases 1 (c k)) hcenter i.succ
  rw [centerMorphism_eq_centeredLift f hf j g z hgeneric p (c k) hcenter,
    localIdeal_compactIdeal]
  have hm := JetProductLocalization.map_polynomialIdeal_eq_selected
    c hc T e (a 0) (fun i => a i.succ) k hy hx
  rw [ha] at hm
  rw [hm]
  exact LogarithmicContactIdeal.logarithmicIdeal_colength_eq_contact v hv (c k)
    (a 0) (fun i => a i.succ) hy hx
    (PlaceCenteredBranch.logLift_nonconstant p z (c k) hcenter
      (CurveContactFamily.nonconstant z (c k) hz)) T hT R e he

theorem divisor_eq_localIdeal_length
    (L : LineBundle (parameterCurve f hf))
    (s : GlobalSections _ L.sheaf) (hs : s ≠ 0) (p : NormalizedPlace ℂ E) :
    CurvePlaceSectionDivisor.divisor f hf L s hs p =
      (Module.length (PlaceValuationRing.ring p)
        ((PlaceValuationRing.ring p) ⧸ localIdeal (zeroIdeal L s) (centerMorphism f hf p))).toNat := by
  let q := centerMorphism f hf p
  obtain ⟨e, he⟩ := LocalPullbackSectionOrder.exists_frame_coefficient_germ q L
  have hn : localCoefficient e (pullbackSection q s) ≠ 0 := by
    rw [he s]
    apply (map_ne_zero_iff _
      (ConcreteCategory.bijective_of_isIso (Scheme.stalkClosedPointTo q)).injective).mpr
    exact SectionZeroStalk.sectionGerm_ne_zero L s hs
      (CurveSectionDegree.affineFrameAt L (q (IsLocalRing.closedPoint _))).openSet
      (CurveSectionDegree.affineFrameAt L (q (IsLocalRing.closedPoint _))).frame _
      (CurveSectionDegree.affineFrameAt L (q (IsLocalRing.closedPoint _))).mem
  have hi : localIdeal (zeroIdeal L s) q =
      Ideal.span {localCoefficient e (pullbackSection q s)} := by
    unfold localIdeal
    rw [← zeroIdeal_pullback L s q]
    exact zeroIdeal_spec_top (L.pullback q) (pullbackSection q s) e
  rw [CurvePlaceSectionOrder.divisor_eq_local_order f hf L s hs p e, hi,
    CurveLocalOrder.length_quotient_span_eq_addVal hn]
  rfl

variable (I : X.IdealSheafData) (π : Y ⟶ X)
variable (J : LineBundle Y) (ι : J.sheaf ⟶ O Y)
variable (hJ : PresentsPullbackIdeal I π J ι)
variable (g : parameterCurve f hf ⟶ Y) (hg : I.comap (g ≫ π) ≠ ⊥)

def idealDivisor : NormalizedPlace ℂ E →₀ ℕ :=
  CurvePlaceSectionDivisor.divisor f hf (J.inverse.pullback g)
    (pullbackSection g (inverseSection J ι))
    (pullback_inverseSection_ne_zero I π J ι hJ g hg)

theorem idealDivisor_apply (p : NormalizedPlace ℂ E) :
    idealDivisor f hf I π J ι hJ g hg p =
      (Module.length (PlaceValuationRing.ring p)
        ((PlaceValuationRing.ring p) ⧸
          localIdeal I (centerMorphism f hf p ≫ g ≫ π))).toNat := by
  erw [idealDivisor, divisor_eq_localIdeal_length]
  have hi : localIdeal
      (zeroIdeal (J.inverse.pullback g) (pullbackSection g (inverseSection J ι)))
        (centerMorphism f hf p) = localIdeal I (centerMorphism f hf p ≫ g ≫ π) := by
    simp only [localIdeal, pullback_inverseSection_zeroIdeal I π J ι hJ g,
      Scheme.IdealSheafData.comap_comp]
  rw [hi]

theorem degree_eq_neg_idealDivisor_sum :
    eulerCharacteristic (parameterCurveStructureMap f hf) 1 (J.pullback g).sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) =
      -(idealDivisor f hf I π J ι hJ g hg).sum (fun _ n => (n : ℤ)) := by
  have hd := CurvePlaceSectionDivisor.degree_eq_euler_difference_full f hf
    (J.inverse.pullback g) (pullbackSection g (inverseSection J ι))
    (pullback_inverseSection_ne_zero I π J ι hJ g hg)
  have ht := parameterCurve_tensor_euler_add f hf (J.pullback g) (J.inverse.pullback g)
  let e : ((J.pullback g).tensor (J.inverse.pullback g)).sheaf ≅
      structureSheaf (parameterCurve f hf) :=
    (PiExponentSeshadri.PullbackTensor.iso g J J.inverse).symm ≪≫
      (Scheme.Modules.pullback g).mapIso (lineTensorInverseIso J) ≪≫ pullbackUnitIso g
  have he := eulerCharacteristic_iso (parameterCurveStructureMap f hf) e 1
  change _ = -(CurvePlaceSectionDivisor.divisor f hf (J.inverse.pullback g)
    (pullbackSection g (inverseSection J ι)) _).sum (fun _ n => (n : ℤ))
  omega

theorem compactIdeal_degree_eq_neg_contact_sum [X.IsSeparated]
    {m K : ℕ} (c : Fin K → Fin m → ℂ) (hc : Function.Injective c)
    (T : Fin m → ℕ) (e : Fin (m+1) → ℕ) (hepos : ∀ i, 0 < e i)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (R : ℚ) (he : ∀ i, v i * (e i : ℚ) = R)
    (hT : ∀ i, v i.succ < (T i : ℚ) * v 0)
    (j : CompactLogJetIdeal.affineSpace m ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (pX : X ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated pX]
    (hj : j ≫ pX = CompactLogJetIdeal.structureMap m)
    (π : Y ⟶ X) (J : LineBundle Y) (ι : J.sheaf ⟶ O Y)
    (hJ : PresentsPullbackIdeal (CompactLogJetIdeal.compactIdeal c T e j) π J ι)
    (g : parameterCurve f hf ⟶ Y) (z : Fin (m+1) → E)
    (hz : ∃ i, Transcendental ℂ (z i))
    (hgeneric : parameterCurveGenericPoint f hf ≫ g ≫ π =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval z).toRingHom) ≫ j)
    (hres : ∀ p : NormalizedPlace ℂ E,
      Algebra.IsIntegral ℂ (IsLocalRing.ResidueField (PlaceValuationRing.ring p)))
    (hfinite : ∀ t : E, Transcendental ℂ t →
      FiniteDimensional (IntermediateField.adjoin ℂ {t}) E) :
    ((eulerCharacteristic (parameterCurveStructureMap f hf) 1 (J.pullback g).sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) : ℤ) : ℚ) =
      -R * ∑ p ∈ CurveContactFamily.places hfinite z c hz,
        CurveContactFamily.contact hres hfinite z c hz v p := by
  classical
  let I := CompactLogJetIdeal.compactIdeal c T e j
  have hg : I.comap (g ≫ π) ≠ ⊥ :=
    compactIdeal_comap_ne_bot_of_generic f hf c T e j (g ≫ π) z hz hgeneric
  let D := idealDivisor f hf I π J ι hJ g hg
  let P := CurveContactFamily.places hfinite z c hz
  have hzero (p : NormalizedPlace ℂ E) (hp : p ∉ P) : D p = 0 := by
    have havoid : (centerMorphism f hf p ≫ g ≫ π)
        (IsLocalRing.closedPoint (PlaceValuationRing.ring p)) ∉ I.support := by
      intro hmem
      change _ ∈ ((CompactLogJetIdeal.compactIdeal c T e j).support : Set X) at hmem
      rw [CompactLogJetIdeal.support_compactIdeal c T e hepos j pX hj] at hmem
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
      obtain ⟨a, ha⟩ := hk
      have hap : CompactLogJetIdeal.point (c k) a = CompactJetPolynomial.centerPoint (c k) := by
        have h := Set.mem_range_self (f := CompactLogJetIdeal.point (c k)) a
        rw [CompactLogJetIdeal.range_point] at h
        exact h
      have hclosed : (centerMorphism f hf p ≫ g ≫ π)
          (IsLocalRing.closedPoint (PlaceValuationRing.ring p)) =
          j (CompactJetPolynomial.centerPoint (c k)) := by
        exact ha.symm.trans (congrArg j hap)
      have hfield : Spec.map (CommRingCat.ofHom
          (algebraMap (PlaceValuationRing.ring p) E)) ≫
          (centerMorphism f hf p ≫ g ≫ π) =
          Spec.map (CommRingCat.ofHom (MvPolynomial.aeval z).toRingHom) ≫ j := by
        rw [← Category.assoc, centerMorphism_generic]
        exact hgeneric
      apply hp
      exact (CurveContactFamily.mem_places hfinite z c hz p).mpr
        ⟨k, JetCenterIdentification.centered_of_closedPoint_eq p z (c k) j _ hfield hclosed⟩
    change idealDivisor f hf I π J ι hJ g hg p = 0
    rw [idealDivisor_apply, localIdeal_eq_top_of_not_mem I _ havoid]
    simp
  have hsupport : D.support ⊆ P := by
    intro p hp
    by_contra h
    exact (Finsupp.mem_support_iff.mp hp) (hzero p h)
  have hvalue (p : NormalizedPlace ℂ E) (hp : p ∈ P) :
      (D p : ℚ) = R * CurveContactFamily.contact hres hfinite z c hz v p := by
    let := hres p
    have hp' : p ∈ CurveContactFamily.places hfinite z c hz := hp
    let k := CurveContactFamily.center hfinite z c hz p hp
    have hcenter := CurveContactFamily.centered hfinite z c hz p hp
    have h := localIdeal_length_eq_logContact f hf c hc T e v hv R he hT j (g ≫ π)
      z hz hgeneric p k hcenter
    change (idealDivisor f hf I π J ι hJ g hg p : ℚ) = _
    rw [idealDivisor_apply]
    simpa only [CurveContactFamily.contact, dif_pos hp', I, k] using h
  have hsum : D.sum (fun _ n => (n : ℚ)) =
      R * ∑ p ∈ P, CurveContactFamily.contact hres hfinite z c hz v p := by
    rw [D.sum_of_support_subset hsupport (fun _ n => (n : ℚ)) (by simp)]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p hp => hvalue p hp)
  have hd := degree_eq_neg_idealDivisor_sum f hf I π J ι hJ g hg
  have hdq : ((eulerCharacteristic (parameterCurveStructureMap f hf) 1 (J.pullback g).sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) : ℤ) : ℚ) =
      -D.sum (fun _ n => (n : ℚ)) := by
    simpa only [Int.cast_neg, Finsupp.sum, Int.cast_sum, Int.cast_natCast] using
      congrArg (fun a : ℤ => (a : ℚ)) hd
  rw [hsum] at hdq
  simpa only [neg_mul, P] using hdq

end Curve

theorem admissible_degree_eq_neg_contactSum
    {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
    {E : Type} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
    (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1)
    (f : E) (hf : Transcendental ℂ f) :
    letI := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg f hf
    ∀ (g : CurveNormalizationModel.parameterCurve f hf ⟶ AdmissibleBlowupGeometry.blowup d),
    CurveNormalizationModel.parameterCurveGenericPoint f hf ≫ g ≫
      AdmissibleBlowupGeometry.projection d =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (Fin.cases y x)).toRingHom) ≫
        AdmissibleBlowupGeometry.affineChart d →
    ((eulerCharacteristic (CurveNormalizationModel.parameterCurveStructureMap f hf) 1
        ((AdmissibleBlowupGeometry.J d).pullback g).sheaf -
      eulerCharacteristic (CurveNormalizationModel.parameterCurveStructureMap f hf) 1
        (structureSheaf (CurveNormalizationModel.parameterCurve f hf)) : ℤ) : ℝ) =
      -((AdmissibleBlowupGeometry.scale d).radius : ℝ) *
        BlowupCurveMargin.contactSum d y x hgen htrdeg := by
  let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
  let := hfinite f hf
  intro g hgeneric
  let hres := PlaceLocalRing.residue_integral htrdeg.le
  let z : Fin (d.m+1) → E := Fin.cases y x
  let hz := CurveInequality.nonconstant_coordinates z hgen htrdeg
  have hc : Function.Injective d.curveCenters := by
    let i : Fin d.m := ⟨0, by have := d.m_pos; omega⟩
    intro j k h
    exact d.curveCenters_injective i (congrFun h i)
  have h := compactIdeal_degree_eq_neg_contact_sum f hf d.curveCenters hc
    (AdmissibleBlowupGeometry.logCutoff d) (AdmissibleBlowupGeometry.scale d).jetPowers
    (AdmissibleBlowupGeometry.scale d).jetPowers_pos d.curveJetWeights d.curveJetWeights_pos
    (AdmissibleBlowupGeometry.scale d).radius (AdmissibleBlowupGeometry.scale d).jetPowers_eq
    (AdmissibleBlowupGeometry.logCutoff_strict d) (AdmissibleBlowupGeometry.affineChart d)
    (AdmissibleBlowupGeometry.compactificationStructureMap d)
    (AdmissibleBlowupGeometry.affineChart_over d)
    (AdmissibleBlowupGeometry.projection d) (AdmissibleBlowupGeometry.J d)
    (AdmissibleBlowupGeometry.exceptionalInclusion d)
    (AdmissibleBlowupGeometry.exceptional_presents d) g z hz hgeneric hres hfinite
  change _ = -((AdmissibleBlowupGeometry.scale d).radius : ℝ) *
    ∑ p ∈ CurveContactFamily.places hfinite z d.curveCenters hz,
      (CurveContactFamily.contact hres hfinite z d.curveCenters hz d.curveJetWeights p : ℝ)
  exact_mod_cast h

end
end PiExponent.ExceptionalCurveDegree

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.AdmissibleBlowupMargin ===
section
namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupMargin
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry NumericalAmpleness
open AdmissibleBlowupGeometry BlowupCurveMargin
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)

structure AffineCurveDegreeData (C : IntegralCurve (blowup d)) where
  E : Type
  [field : Field E]
  [algebra : Algebra ℂ E]
  [essFiniteType : Algebra.EssFiniteType ℂ E]
  y : E
  x : Fin d.m → E
  coordinates_generate : IntermediateField.adjoin ℂ
    (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤
  trdeg_one : Algebra.trdeg ℂ E = 1
  hyperplane_degree : (curveDegree (structureMap d) (A d) C : ℝ) =
    ((scale d).radius : ℝ) * poleDegree d y x trdeg_one
  exceptional_degree : (curveDegree (structureMap d) (J d) C : ℝ) =
    -((scale d).radius : ℝ) * contactSum d y x coordinates_generate trdeg_one

theorem uniform_margin_of_affine_curve_data
    (a : ℕ) (ha : 1 < a) (hample : (((A d).pow a).tensor (J d)).IsAmple)
    (hdata : ∀ C : IntegralCurve (blowup d),
      (¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ ({x} : Set _)) →
      (∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange) →
      Nonempty (AffineCurveDegreeData d C)) :
    ∀ C : IntegralCurve (blowup d),
      marginCoefficient a d.sigma *
          (curveDegree (structureMap d) (((A d).pow a).tensor (J d)) C : ℝ) ≤
        (curveDegree (structureMap d) ((A d).tensor (J d)) C : ℝ) := by
  classical
  intro C
  by_cases hc : ∃ x : compactification d,
      Set.range (C.embedding ≫ projection d) ⊆ ({x} : Set _)
  · obtain ⟨x,hx⟩ := hc
    exact margin_of_contracted (structureMap d) (projection d) (hyperplane d) (J d)
      a ha hample d.sigma d.sigma_pos C x hx
  · by_cases hm : ∃ c : C.scheme,
        (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange
    · obtain ⟨r⟩ := hdata C hc hm
      let := r.field
      let := r.algebra
      let := r.essFiniteType
      exact margin_of_actual_contact_degrees d (structureMap d) (A d) (J d)
        a ha hample C r.y r.x r.coordinates_generate r.trdeg_one
        (scale d).radius (by exact_mod_cast (scale d).radius_pos)
        r.hyperplane_degree r.exceptional_degree
    · exact margin_of_image_outside_chart (structureMap d) (centerIdeal d)
        (projection d) (A d) (J d) (exceptionalInclusion d) (exceptional_presents d)
        a ha hample d.sigma d.sigma_pos C (affineChart d).opensRange
        (centerIdeal_support_subset_chart d) (fun c hh => hm ⟨c,hh⟩)

theorem exists_positive_uniform_margin_of_affine_curve_data
    (a : ℕ) (ha : 1 < a) (hample : (((A d).pow a).tensor (J d)).IsAmple)
    (hdata : ∀ C : IntegralCurve (blowup d),
      (¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ ({x} : Set _)) →
      (∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange) →
      Nonempty (AffineCurveDegreeData d C)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : IntegralCurve (blowup d),
      ε * (curveDegree (structureMap d) (((A d).pow a).tensor (J d)) C : ℝ) ≤
        (curveDegree (structureMap d) ((A d).tensor (J d)) C : ℝ) :=
  ⟨marginCoefficient a d.sigma,marginCoefficient_pos ha d.sigma_pos,
    uniform_margin_of_affine_curve_data d a ha hample hdata⟩

end PiExponent.AdmissibleBlowupMargin

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.AdmissibleBlowupPolarization ===
section
namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupGeometry
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry NumericalAmpleness
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)

theorem exists_ampleExponent : ∃ a : ℕ, 1 < a ∧ (((A d).pow a).tensor (J d)).IsAmple :=
  PiExponentSeshadri.BlowupGluing.exists_ample_exceptional_power_gt_one
    (centerIdeal d) (centerIdeal_support_ne_top d) (hyperplane d) (hyperplane_ample d)

def ampleExponent : ℕ := (exists_ampleExponent d).choose

theorem ampleExponent_gt_one : 1 < ampleExponent d := (exists_ampleExponent d).choose_spec.1

def H : LineBundle (blowup d) := ((A d).pow (ampleExponent d)).tensor (J d)

theorem H_ample : (H d).IsAmple := (exists_ampleExponent d).choose_spec.2

def interpolationBundle : LineBundle (blowup d) := (A d).tensor (J d)

def uniformMargin : ℝ := BlowupCurveMargin.marginCoefficient (ampleExponent d) d.sigma

theorem uniformMargin_pos : 0 < uniformMargin d :=
  BlowupCurveMargin.marginCoefficient_pos (ampleExponent_gt_one d) d.sigma_pos

theorem uniform_curve_margin_of_affine_curve_data
    (hdata : ∀ C : IntegralCurve (blowup d),
      (¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ ({x} : Set _)) →
      (∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange) →
      Nonempty (AdmissibleBlowupMargin.AffineCurveDegreeData d C)) :
    ∀ C : IntegralCurve (blowup d),
      uniformMargin d * (curveDegree (structureMap d) (H d) C : ℝ) ≤
        (curveDegree (structureMap d) (interpolationBundle d) C : ℝ) :=
  AdmissibleBlowupMargin.uniform_margin_of_affine_curve_data d (ampleExponent d)
    (ampleExponent_gt_one d) (H_ample d) hdata

end PiExponent.AdmissibleBlowupGeometry

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.AdmissibleCurveModel ===
section
namespace OAI

noncomputable section
namespace PiExponent.AdmissibleCurveModel
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AdmissibleBlowupGeometry CurveNormalizationModel
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)

structure ModelData (C : NumericalAmpleness.IntegralCurve (blowup d)) where
  E : Type
  [field : Field E]
  [algebra : Algebra ℂ E]
  [essFiniteType : Algebra.EssFiniteType ℂ E]
  coordinates : Fin (d.m+1) → E
  coordinates_generate : IntermediateField.adjoin ℂ (Set.range coordinates) = ⊤
  trdeg_one : Algebra.trdeg ℂ E = 1
  parameter : E
  parameter_transcendental : Transcendental ℂ parameter
  [parameterFinite : FiniteDimensional (IntermediateField.adjoin ℂ {parameter}) E]
  normalization : parameterCurve parameter parameter_transcendental ⟶ C.scheme
  [normalizationFinite : IsFinite normalization]
  normalization_over : normalization ≫ C.embedding ≫ structureMap d =
    parameterCurveStructureMap parameter parameter_transcendental
  chart : C.scheme.Opens
  chart_nonempty : chart ≠ ⊥
  [chartIso : IsIso (normalization ∣_ chart)]
  generic_coordinates : parameterCurveGenericPoint parameter parameter_transcendental ≫
      (normalization ≫ C.embedding ≫ projection d) =
    CurveMonomialMap.genericMonomialMap (exponents d) (constantIndex d)
      ((scale d).exponents_constant d.curveDegreeWeights_pos) (coordinateIndex d)
      ((scale d).exponents_coordinate d.curveDegreeWeights_pos) coordinates

theorem existsModelData (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ t : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {t})
    (hm : ∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange) :
    Nonempty (ModelData d C) := by
  let := AdmissibleCurveCoordinates.sourceAlgebra d C
  have hp := AdmissibleCurveCoordinates.field_properties d C hn hm
  let := hp.1
  let z := AdmissibleCurveCoordinates.coordinates d C hn hm
  have hfinite := CurveParameterFinite.finite_over_every_parameter ℂ C.scheme.functionField hp.2.1
  obtain ⟨i,hi⟩ := CurveInequality.nonconstant_coordinates z hp.2.2 hp.2.1
  let f := z i
  have hf : Transcendental ℂ f := hi
  let := hfinite f hf
  obtain ⟨g,hg,hgeneric,hgfinite,W,hW,hWiso⟩ :=
    CurveNormalizationMorphism.exists_intrinsic_normalization_morphism
      (C.embedding ≫ structureMap d) C.dimension f hf
  let := hgfinite
  let := hWiso
  have hWne : W ≠ ⊥ := by
    intro he
    simp only [he, Opens.mem_bot] at hW
  have hc : parameterCurveGenericPoint f hf ≫ (g ≫ C.embedding ≫ projection d) =
      CurveMonomialMap.genericMonomialMap (exponents d) (constantIndex d)
        ((scale d).exponents_constant d.curveDegreeWeights_pos) (coordinateIndex d)
        ((scale d).exponents_coordinate d.curveDegreeWeights_pos) z := by
    change parameterCurveGenericPoint f hf ≫ (g ≫ C.embedding ≫ projection d) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval z).toRingHom) ≫ affineChart d
    rw [← Category.assoc, ← Category.assoc, hgeneric]
    exact (AdmissibleCurveCoordinates.coordinates_generic_map d C hn hm).symm
  exact ⟨{ E := C.scheme.functionField
           field := inferInstance
           algebra := inferInstance
           essFiniteType := hp.1
           coordinates := z
           coordinates_generate := hp.2.2
           trdeg_one := hp.2.1
           parameter := f
           parameter_transcendental := hf
           parameterFinite := inferInstance
           normalization := g
           normalizationFinite := hgfinite
           normalization_over := hg
           chart := W
           chart_nonempty := hWne
           chartIso := hWiso
           generic_coordinates := hc }⟩

end PiExponent.AdmissibleCurveModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.AdmissibleCurveModelDegrees ===
section
namespace OAI

noncomputable section
namespace PiExponent.AdmissibleCurveModel
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open AdmissibleBlowupGeometry CurveNormalizationModel
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)

def degreeData (C : NumericalAmpleness.IntegralCurve (blowup d))
    (r : ModelData d C) : AdmissibleBlowupMargin.AffineCurveDegreeData d C := by
  letI := r.field
  letI := r.algebra
  letI := r.essFiniteType
  letI := r.parameterFinite
  letI := r.normalizationFinite
  letI := r.chartIso
  let y := r.coordinates 0
  let x := fun i : Fin d.m => r.coordinates i.succ
  have htuple : (Fin.cases y x : Fin (d.m+1) → r.E) = r.coordinates := by
    funext i
    cases i using Fin.cases <;> rfl
  have hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → r.E)) = ⊤ := by
    rw [htuple]
    exact r.coordinates_generate
  let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ r.E r.trdeg_one
  have hA : (NumericalAmpleness.curveDegree (structureMap d) (A d) C : ℝ) =
      ((scale d).radius : ℝ) * BlowupCurveMargin.poleDegree d y x r.trdeg_one := by
    change _ = ((scale d).radius : ℝ) *
      CurveContactSum.weightedDegree hfinite (Fin.cases y x) d.curveDegreeWeights
    rw [htuple]
    exact CurveNormalizedDegreeTransfer.weighted_curveDegree
      (exponents d) r.coordinates (constantIndex d)
      ((scale d).exponents_constant d.curveDegreeWeights_pos)
      (coordinateIndex d) ((scale d).exponents_coordinate d.curveDegreeWeights_pos)
      (structureMap d) (H d) (H_ample d) C r.parameter r.parameter_transcendental
      r.normalization r.normalization_over r.chart r.chart_nonempty
      (projection d) r.generic_coordinates d.curveDegreeWeights d.curveDegreeWeights_pos
      (by exact_mod_cast (scale d).radius_pos) (scale d).degreePowers
      (scale d).degreePowers_eq (pureIndex d)
      ((scale d).exponents_pure d.curveDegreeWeights_pos)
      ((scale d).budget d.curveDegreeWeights_pos) hfinite
  have hgeneric : parameterCurveGenericPoint r.parameter r.parameter_transcendental ≫
      (r.normalization ≫ C.embedding) ≫ projection d =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (Fin.cases y x)).toRingHom) ≫
        affineChart d := by
    have heval : (MvPolynomial.aeval r.coordinates).toRingHom =
        MvPolynomial.eval₂Hom (algebraMap ℂ r.E) r.coordinates := by
      apply RingHom.ext
      intro P
      exact MvPolynomial.aeval_def r.coordinates P
    rw [htuple, heval]
    simpa only [Category.assoc, CurveMonomialMap.genericMonomialMap, affineChart] using
      r.generic_coordinates
  have hJ : (NumericalAmpleness.curveDegree (structureMap d) (J d) C : ℝ) =
      -((scale d).radius : ℝ) * BlowupCurveMargin.contactSum d y x hgen r.trdeg_one := by
    have hd := CurveNormalizedDegreeTransfer.curveDegree_eq_normalized
      (structureMap d) (H d) (H_ample d) C r.parameter r.parameter_transcendental
      r.normalization r.normalization_over r.chart r.chart_nonempty (J d)
    have hn := ExceptionalCurveDegree.admissible_degree_eq_neg_contactSum
      d y x hgen r.trdeg_one r.parameter r.parameter_transcendental
      (r.normalization ≫ C.embedding) hgeneric
    exact (congrArg (fun n : ℤ => (n : ℝ)) hd).trans hn
  exact { E := r.E
          field := r.field
          algebra := r.algebra
          essFiniteType := r.essFiniteType
          y := y
          x := x
          coordinates_generate := hgen
          trdeg_one := r.trdeg_one
          hyperplane_degree := hA
          exceptional_degree := hJ }

end PiExponent.AdmissibleCurveModel

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.AdmissibleCurveDegreeData ===
section
namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupMargin
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AdmissibleBlowupGeometry CurveNormalizationModel
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)

theorem affineCurveDegreeData (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x})
    (hm : ∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange) :
    Nonempty (AffineCurveDegreeData d C) := by
  obtain ⟨r⟩ := AdmissibleCurveModel.existsModelData d C hn hm
  exact ⟨AdmissibleCurveModel.degreeData d C r⟩

end PiExponent.AdmissibleBlowupMargin

namespace PiExponent.AdmissibleBlowupGeometry
open AlgebraicGeometry
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)

theorem uniform_curve_margin :
    ∀ C : NumericalAmpleness.IntegralCurve (blowup d),
      uniformMargin d * (NumericalAmpleness.curveDegree (structureMap d) (H d) C : ℝ) ≤
        (NumericalAmpleness.curveDegree (structureMap d) (interpolationBundle d) C : ℝ) :=
  uniform_curve_margin_of_affine_curve_data d (AdmissibleBlowupMargin.affineCurveDegreeData d)

end PiExponent.AdmissibleBlowupGeometry

end

end OAI
end

end


theorem OMA.solution : OMA.R_arxiv_2208_13356_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hcurve
  letI : Fact OAI.PiExponent.CurveInequalityStatement := ⟨hcurve⟩
  intro ν Λ D d
  exact ⟨OAI.PiExponent.AdmissibleBlowupGeometry.ampleExponent d,
    OAI.PiExponent.AdmissibleBlowupGeometry.ampleExponent_gt_one d,
    OAI.PiExponent.AdmissibleBlowupGeometry.H_ample d,
    OAI.PiExponent.AdmissibleBlowupGeometry.uniformMargin d,
    OAI.PiExponent.AdmissibleBlowupGeometry.uniformMargin_pos d,
    OAI.PiExponent.AdmissibleBlowupGeometry.uniform_curve_margin d⟩
