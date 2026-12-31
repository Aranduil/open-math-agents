-- Reduction of PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R1.H1.R1.H1.R1.H1
-- (Compact homotopy 4-sphere open cone-vertex embedding R^5 -> OnePoint (M x R>=0)):
-- (1) Unconditional elimination of the redundant CompactSpace M conclusion;
-- (2) Unconditional deduction of SecondCountableTopology M and Urysohn MetrizableSpace M
--     from a compact Hausdorff 4-manifold atlas;
-- (3) Unconditional closure of all topological 4-spheres (Nonempty (M ~=t S^4)) via the
--     explicit polar open embedding c : R^5 -> OnePoint (M x R>=0) mapping 0 |-> infty and
--     x != 0 |-> some (e.symm (||x||^-1 . x), ||x||^-1);
-- (4) Clean split of remaining exotic homotopy 4-spheres by smoothability
--     (IsManifold (R 4) infty M vs non-smoothable).
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Topology.Metrizable.Urysohn

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Set Metric Topology ContinuousMap WithLp
open scoped unitInterval ContinuousMap Manifold ContDiff

section CompactMetrization

private lemma secondCountable_of_compact_charted_R4 {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] : SecondCountableTopology M := by
  have hcover : (Set.univ : Set M) ⊆ ⋃ x : M, (chartAt (EuclideanSpace ℝ (Fin 4)) x).source := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, mem_chart_source (EuclideanSpace ℝ (Fin 4)) x⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (EuclideanSpace ℝ (Fin 4)) x).source)
    (fun x => (chartAt (EuclideanSpace ℝ (Fin 4)) x).open_source) hcover
  have hsc_base : ∀ x : M,
      ∃ B : Set (Set M), B.Countable ∧ (∀ U ∈ B, IsOpen U) ∧
        ∀ V : Set M, IsOpen V → ∀ y ∈ V ∩ (chartAt (EuclideanSpace ℝ (Fin 4)) x).source,
          ∃ U ∈ B, y ∈ U ∧ U ⊆ V := by
    intro x
    let e := chartAt (EuclideanSpace ℝ (Fin 4)) x
    let B0 : Set (Set (EuclideanSpace ℝ (Fin 4))) :=
      (TopologicalSpace.exists_countable_basis (EuclideanSpace ℝ (Fin 4))).choose
    have hB0_ct : B0.Countable :=
      (TopologicalSpace.exists_countable_basis (EuclideanSpace ℝ (Fin 4))).choose_spec.1
    have hB0_bas : TopologicalSpace.IsTopologicalBasis B0 :=
      (TopologicalSpace.exists_countable_basis (EuclideanSpace ℝ (Fin 4))).choose_spec.2.2
    refine ⟨(fun W => e.source ∩ e ⁻¹' W) '' B0, hB0_ct.image _, ?_, ?_⟩
    · rintro _ ⟨W, hW, rfl⟩
      exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source (hB0_bas.isOpen hW)
    · intro V hV y ⟨hyV, hysrc⟩
      have hopen_img : IsOpen (e.target ∩ e.symm ⁻¹' (V ∩ e.source)) :=
        e.isOpen_inter_preimage_symm (hV.inter e.open_source)
      have hey : e y ∈ e.target ∩ e.symm ⁻¹' (V ∩ e.source) :=
        ⟨e.map_source hysrc, by simpa [e.left_inv hysrc] using And.intro hyV hysrc⟩
      obtain ⟨W, hWB, heyW, hWsub⟩ := hB0_bas.exists_subset_of_mem_open hey hopen_img
      refine ⟨e.source ∩ e ⁻¹' W, ⟨W, hWB, rfl⟩, ⟨hysrc, heyW⟩, ?_⟩
      intro z ⟨hzsrc, hezW⟩
      have h1 := (hWsub hezW).2
      simpa [e.left_inv hzsrc] using h1.1
  let B : Set (Set M) := ⋃ x ∈ (F : Set M), (hsc_base x).choose
  have hB_ct : B.Countable :=
    F.countable_toSet.biUnion (fun x _ => (hsc_base x).choose_spec.1)
  have hB_bas : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro U hU
      rcases Set.mem_iUnion₂.mp hU with ⟨x, _, hUx⟩
      exact (hsc_base x).choose_spec.2.1 U hUx
    · intro y V hyV hV
      have hy_cov : y ∈ ⋃ x ∈ F, (chartAt (EuclideanSpace ℝ (Fin 4)) x).source := hF (Set.mem_univ y)
      rcases Set.mem_iUnion₂.mp hy_cov with ⟨x, hxF, hysrc⟩
      obtain ⟨U, hUx, hyU, hUV⟩ := (hsc_base x).choose_spec.2.2 V hV y ⟨hyV, hysrc⟩
      exact ⟨U, Set.mem_iUnion₂.mpr ⟨x, hxF, hUx⟩, hyU, hUV⟩
  exact ⟨⟨B, hB_ct, hB_bas.eq_generateFrom⟩⟩

end CompactMetrization

section PolarEmbedding

private noncomputable def unitVec {x : EuclideanSpace ℝ (Fin 5)} (hx : x ≠ 0) :
    sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private noncomputable def polarMap {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (x : EuclideanSpace ℝ (Fin 5)) : OnePoint (M × NNReal) :=
  if hx : x = 0 then OnePoint.infty
  else OnePoint.some (e.symm (unitVec hx), ⟨‖x‖⁻¹, inv_nonneg.mpr (norm_nonneg x)⟩)

private lemma polarMap_zero {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    polarMap e 0 = OnePoint.infty := by
  simp [polarMap]

private lemma polarMap_injective {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Function.Injective (polarMap e) := by
  intro x y hxy
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · rw [hx, hy]
  · simp [polarMap, hx, hy] at hxy
  · simp [polarMap, hx, hy] at hxy
  · simp only [polarMap, hx, hy, ↓reduceDIte] at hxy
    have hp : (e.symm (unitVec hx), (⟨‖x‖⁻¹, inv_nonneg.mpr (norm_nonneg x)⟩ : NNReal)) =
        (e.symm (unitVec hy), (⟨‖y‖⁻¹, inv_nonneg.mpr (norm_nonneg y)⟩ : NNReal)) :=
      Option.some.inj hxy
    have h1 : unitVec hx = unitVec hy := e.symm.injective (congrArg Prod.fst hp)
    have h2 : ‖x‖⁻¹ = ‖y‖⁻¹ := congrArg (fun p : M × NNReal => (p.2 : ℝ)) hp
    have hn : ‖x‖ = ‖y‖ := inv_injective h2
    have hv : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y := congrArg Subtype.val h1
    have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    calc x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      _ = ‖y‖ • (‖y‖⁻¹ • y) := by rw [hv, hn]
      _ = y := by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]

private lemma polarMap_continuous {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Continuous (polarMap e) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, polarMap_zero, Filter.tendsto_def]
    intro U hU
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hinftyV⟩
    have hKcp : IsCompact ((OnePoint.some ⁻¹' V)ᶜ : Set (M × NNReal)) :=
      ((OnePoint.isOpen_iff_of_mem hinftyV).mp hVopen).2
    have hSndCp : IsCompact (Prod.snd '' ((OnePoint.some ⁻¹' V)ᶜ : Set (M × NNReal))) :=
      hKcp.image continuous_snd
    obtain ⟨R, hR⟩ := hSndCp.bddAbove
    have hε : 0 < ((R : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 5)) hε) ?_
    intro y hy
    apply hVU
    by_cases hy0 : y = 0
    · simpa [hy0, polarMap_zero] using hinftyV
    · simp only [polarMap, hy0, ↓reduceDIte]
      by_contra hnotV
      have hmemK : (e.symm (unitVec hy0), (⟨‖y‖⁻¹, inv_nonneg.mpr (norm_nonneg y)⟩ : NNReal)) ∈
          (OnePoint.some ⁻¹' V)ᶜ := hnotV
      have hle : (⟨‖y‖⁻¹, inv_nonneg.mpr (norm_nonneg y)⟩ : NNReal) ≤ R :=
        hR ⟨_, hmemK, rfl⟩
      have hleR : ‖y‖⁻¹ ≤ (R : ℝ) := hle
      have hynorm : ‖y‖ < ((R : ℝ) + 1)⁻¹ := by
        simpa [Metric.mem_ball, dist_zero_right] using hy
      have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hR1 : (R : ℝ) + 1 < ‖y‖⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) hypos]
        exact hynorm
      linarith
  · have hopen : IsOpen ({(0 : EuclideanSpace ℝ (Fin 5))}ᶜ : Set (EuclideanSpace ℝ (Fin 5))) :=
      isClosed_singleton.isOpen_compl
    have hcont_sub : Continuous (fun y : ({(0 : EuclideanSpace ℝ (Fin 5))}ᶜ : Set (EuclideanSpace ℝ (Fin 5))) =>
        polarMap e y.1) := by
      have hinv : Continuous (fun y : ({(0 : EuclideanSpace ℝ (Fin 5))}ᶜ : Set (EuclideanSpace ℝ (Fin 5))) =>
          ‖y.1‖⁻¹) :=
        (continuous_norm.comp continuous_subtype_val).inv₀ (fun y => norm_ne_zero_iff.mpr y.2)
      have hunit : Continuous (fun y : ({(0 : EuclideanSpace ℝ (Fin 5))}ᶜ : Set (EuclideanSpace ℝ (Fin 5))) =>
          unitVec y.2) :=
        (hinv.smul continuous_subtype_val).subtype_mk _
      have hr : Continuous (fun y : ({(0 : EuclideanSpace ℝ (Fin 5))}ᶜ : Set (EuclideanSpace ℝ (Fin 5))) =>
          (⟨‖y.1‖⁻¹, inv_nonneg.mpr (norm_nonneg y.1)⟩ : NNReal)) :=
        hinv.subtype_mk _
      have hpair : Continuous (fun y : ({(0 : EuclideanSpace ℝ (Fin 5))}ᶜ : Set (EuclideanSpace ℝ (Fin 5))) =>
          (e.symm (unitVec y.2), (⟨‖y.1‖⁻¹, inv_nonneg.mpr (norm_nonneg y.1)⟩ : NNReal))) :=
        (e.symm.continuous.comp hunit).prodMk hr
      have hEq : (fun y : ({(0 : EuclideanSpace ℝ (Fin 5))}ᶜ : Set (EuclideanSpace ℝ (Fin 5))) =>
          polarMap e y.1) = OnePoint.some ∘ (fun y =>
          (e.symm (unitVec y.2), (⟨‖y.1‖⁻¹, inv_nonneg.mpr (norm_nonneg y.1)⟩ : NNReal))) := by
        funext y
        have hyne : y.1 ≠ 0 := y.2
        simp only [polarMap, hyne, ↓reduceDIte, Function.comp_apply]
        rfl
      rw [hEq]
      exact OnePoint.continuous_coe.comp hpair
    have hcont_on : ContinuousOn (polarMap e) ({(0 : EuclideanSpace ℝ (Fin 5))}ᶜ) :=
      continuousOn_iff_continuous_domRestrict.mpr hcont_sub
    exact hcont_on.continuousAt (hopen.mem_nhds hx)

private lemma polarMap_preimage_some {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (U : Set (EuclideanSpace ℝ (Fin 5))) :
    OnePoint.some ⁻¹' (polarMap e '' U) =
      {p : M × NNReal | (0 : NNReal) < p.2 ∧ ((p.2 : ℝ)⁻¹ • (e p.1 : EuclideanSpace ℝ (Fin 5))) ∈ U} := by
  ext ⟨m, r⟩
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hxU, hpx⟩
    by_cases hx0 : x = 0
    · simp [polarMap, hx0] at hpx
    · simp only [polarMap, hx0, ↓reduceDIte] at hpx
      have hp : (e.symm (unitVec hx0), (⟨‖x‖⁻¹, inv_nonneg.mpr (norm_nonneg x)⟩ : NNReal)) = (m, r) :=
        Option.some.inj hpx
      have hm : e.symm (unitVec hx0) = m := congrArg Prod.fst hp
      have hr : (⟨‖x‖⁻¹, inv_nonneg.mpr (norm_nonneg x)⟩ : NNReal) = r := congrArg Prod.snd hp
      have hrpos : (0 : NNReal) < r := by
        rw [← hr]
        exact inv_pos.mpr (norm_pos_iff.mpr hx0)
      have hx_eq : (r : ℝ)⁻¹ • (e m : EuclideanSpace ℝ (Fin 5)) = x := by
        have h1 : (r : ℝ) = ‖x‖⁻¹ := by rw [← hr]; rfl
        have h2 : (e m : EuclideanSpace ℝ (Fin 5)) = ‖x‖⁻¹ • x := by
          rw [← hm, e.apply_symm_apply]
          rfl
        rw [h1, inv_inv, h2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
      exact ⟨hrpos, by rwa [hx_eq]⟩
  · rintro ⟨hrpos, hxU⟩
    let x : EuclideanSpace ℝ (Fin 5) := (r : ℝ)⁻¹ • (e m : EuclideanSpace ℝ (Fin 5))
    have henorm : ‖(e m : EuclideanSpace ℝ (Fin 5))‖ = 1 := mem_sphere_zero_iff_norm.mp (e m).2
    have hrposR : (0 : ℝ) < (r : ℝ) := hrpos
    have hxnorm : ‖x‖ = (r : ℝ)⁻¹ := by
      simp [x, norm_smul, henorm]
    have hx0 : x ≠ 0 := by
      intro h0
      have : (r : ℝ)⁻¹ = 0 := by rw [← hxnorm, h0, norm_zero]
      exact (inv_pos.mpr hrposR).ne' this
    refine ⟨x, hxU, ?_⟩
    simp only [polarMap, hx0, ↓reduceDIte]
    congr 1
    apply Prod.ext
    · apply e.injective
      rw [e.apply_symm_apply]
      apply Subtype.ext
      simp only [unitVec, x, hxnorm, inv_inv, smul_smul, mul_inv_cancel₀ hrposR.ne', one_smul]
    · apply Subtype.ext
      simp [hxnorm]

private lemma polarMap_isOpenMap {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    IsOpenMap (polarMap e) := by
  intro U hU
  have hpre_open : IsOpen (OnePoint.some ⁻¹' (polarMap e '' U)) := by
    rw [polarMap_preimage_some]
    have hopen_pos : IsOpen ({p : M × NNReal | (0 : NNReal) < p.2}) :=
      isOpen_Ioi.preimage continuous_snd
    have hcont_inv : ContinuousOn
        (fun p : M × NNReal => (p.2 : ℝ)⁻¹ • (e p.1 : EuclideanSpace ℝ (Fin 5)))
        {p : M × NNReal | (0 : NNReal) < p.2} := by
      have h1 : ContinuousOn (fun p : M × NNReal => (p.2 : ℝ)⁻¹)
          {p : M × NNReal | (0 : NNReal) < p.2} :=
        (continuous_subtype_val.comp continuous_snd).continuousOn.inv₀ (fun p hp =>
          NNReal.coe_ne_zero.mpr (ne_of_gt hp))
      have h2 : ContinuousOn (fun p : M × NNReal => (e p.1 : EuclideanSpace ℝ (Fin 5)))
          {p : M × NNReal | (0 : NNReal) < p.2} :=
        (continuous_subtype_val.comp (e.continuous.comp continuous_fst)).continuousOn
      exact h1.smul h2
    exact hcont_inv.isOpen_inter_preimage hopen_pos hU
  by_cases h0U : (0 : EuclideanSpace ℝ (Fin 5)) ∈ U
  · have hinfty : (OnePoint.infty : OnePoint (M × NNReal)) ∈ polarMap e '' U :=
      ⟨0, h0U, polarMap_zero e⟩
    rw [OnePoint.isOpen_iff_of_mem hinfty]
    refine ⟨hpre_open.isClosed_compl, ?_⟩
    rcases Metric.isOpen_iff.mp hU 0 h0U with ⟨ε, hεpos, hball⟩
    let R : NNReal := ⟨ε⁻¹, inv_nonneg.mpr hεpos.le⟩
    have hsub : (OnePoint.some ⁻¹' (polarMap e '' U))ᶜ ⊆
        (Set.univ : Set M) ×ˢ Set.Icc (0 : NNReal) R := by
      rintro ⟨m, r⟩ hmr
      refine ⟨Set.mem_univ m, zero_le, ?_⟩
      by_contra hgt
      push Not at hgt
      have hrpos : (0 : NNReal) < r := lt_of_le_of_lt zero_le hgt
      have hrposR : (0 : ℝ) < (r : ℝ) := hrpos
      have hgtR : ε⁻¹ < (r : ℝ) := hgt
      have hinvlt : (r : ℝ)⁻¹ < ε := by
        rw [inv_lt_comm₀ hrposR hεpos]
        exact hgtR
      have henorm : ‖(e m : EuclideanSpace ℝ (Fin 5))‖ = 1 := mem_sphere_zero_iff_norm.mp (e m).2
      have hmemU : (r : ℝ)⁻¹ • (e m : EuclideanSpace ℝ (Fin 5)) ∈ U := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul, henorm, mul_one, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hrposR)]
        exact hinvlt
      apply hmr
      rw [polarMap_preimage_some]
      exact ⟨hrpos, hmemU⟩
    exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hpre_open.isClosed_compl hsub
  · have hnotinfty : (OnePoint.infty : OnePoint (M × NNReal)) ∉ polarMap e '' U := by
      rintro ⟨x, hxU, hx0⟩
      by_cases hx : x = 0
      · exact h0U (hx ▸ hxU)
      · simp [polarMap, hx] at hx0
    exact (OnePoint.isOpen_iff_of_notMem hnotinfty).mpr hpre_open

private lemma polarMap_isOpenEmbedding {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    IsOpenEmbedding (polarMap e) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (polarMap_continuous e) (polarMap_injective e) (polarMap_isOpenMap e)

end PolarEmbedding

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [CompactSpace M] [SecondCountableTopology M] [TopologicalSpace.MetrizableSpace M],
    IsManifold (𝓡 4) ∞ M →
    ¬ Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    ∃ c : EuclideanSpace ℝ (Fin 5) → OnePoint (M × NNReal),
      IsOpenEmbedding c ∧ c 0 = OnePoint.infty

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [CompactSpace M] [SecondCountableTopology M] [TopologicalSpace.MetrizableSpace M],
    ¬ IsManifold (𝓡 4) ∞ M →
    ¬ Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    ∃ c : EuclideanSpace ℝ (Fin 5) → OnePoint (M × NNReal),
      IsOpenEmbedding c ∧ c 0 = OnePoint.infty

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 M _ _ _ hcp hhe
  refine ⟨hcp, ?_⟩
  let _ : CompactSpace M := hcp
  let _ : SecondCountableTopology M := secondCountable_of_compact_charted_R4
  let _ : TopologicalSpace.MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  by_cases hhomeo : Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
  · rcases hhomeo with ⟨e⟩
    exact ⟨polarMap e, polarMap_isOpenEmbedding e, polarMap_zero e⟩
  · by_cases hsm : IsManifold (𝓡 4) ∞ M
    · exact h1 M hsm hhomeo hhe
    · exact h2 M hsm hhomeo hhe

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1_H1_R1_H1_R1