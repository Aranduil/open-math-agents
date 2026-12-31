import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1_H2_R1
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.LinearAlgebra.Dimension.Finrank

/-
Proof of `wp-quantum-unique-ergodicity-conjecture.R2.H1.R1.H2.R1.H1`
(Chern–Kuiper 1952 / Otsuki 1954 non-embedding theorem for compact negatively
curved `d`-manifolds smoothly embedded in `ℝ^e` with `d + 2 ≤ e ≤ 2d - 1`).

Author: Xavier Butler (with AI research assistance).

Outline:
1. Farthest-point lemma on the compact nonempty manifold `M`: at a global maximizer
   `x₀` of `x ↦ ‖embed x‖²`, the chart map `F = embed ∘ chart.symm` is `C^∞` with
   injective differential `DF`, its normal vector `N = F z₀` is orthogonal to
   `K = range DF`, and the second-order optimality condition along lines gives
   `‖DF u‖² + ⟪N, D²F u u⟫ ≤ 0`, hence `b₀(u, u) := -⟪N, B u u⟫ > 0` for `u ≠ 0`.
2. Otsuki's algebraic lemma in codimension `q = e - d ≤ d - 1`: minimize `‖B u u‖²`
   over the compact ellipsoid `S = {u | b₀ u u = 1}` to obtain `u₀ ∈ S`. Because
   `dim Kᗮ = e - d < d = dim (Fin d → ℝ)`, the linear map `w ↦ B u₀ w` into `Kᗮ`
   has a nonzero kernel vector, which rescales to `w ∈ S` with `B u₀ w = 0` and
   `w ∉ span {u₀}`. Testing `u(t) = (1 + t²)⁻¹/² (u₀ + t • w) ∈ S` for small `t`
   yields `‖B u₀ u₀‖² ≤ ⟪B u₀ u₀, B w w⟫`, contradicting `NegativelyCurved embed`.
-/

namespace ChernKuiperOtsukiQUE

open Filter Topology Manifold MeasureTheory
open OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold RealInnerProductSpace

private theorem secondDeriv_nonpos_of_isLocalMax {g g' : ℝ → ℝ} {val : ℝ}
    (hmax : IsLocalMax g 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t)
    (h2 : HasDerivAt g' val 0) : val ≤ 0 := by
  by_contra hpos_val
  push Not at hpos_val
  have hg0 : g' 0 = 0 := hmax.hasDerivAt_eq_zero hd.self_of_nhds
  have hslope := h2.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g' t := by
    have hlt := hslope.eventually (lt_mem_nhds hpos_val)
    filter_upwards [hlt, self_mem_nhdsWithin] with t ht htpos
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    have htp : (0 : ℝ) < t := htpos
    exact (pos_iff_pos_of_mul_pos ht).mp (inv_pos.mpr htp)
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g' t ∧ HasDerivAt g (g' t) t ∧ g t ≤ g 0 :=
    hpos.and ((hd.filter_mono nhdsWithin_le_nhds).and
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds hmax))
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  have hε0 : (0 : ℝ) < ε := hε
  set t := ε / 2 with ht
  have ht0 : 0 < t := by positivity
  have htε : t < ε := by linarith
  have hcont : ContinuousOn g (Set.Icc 0 t) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hspos
    · exact hd.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hsub ⟨hspos, lt_of_le_of_lt hs.2 htε⟩).2.1.continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g g' ht0 hcont
    (fun s hs => (hsub ⟨hs.1, hs.2.trans htε⟩).2.1)
  have h1 := (hsub ⟨hξ.1, hξ.2.trans htε⟩).1
  have h3 := (hsub ⟨ht0, htε⟩).2.2
  rw [hξeq, sub_zero] at h1
  have hgt : 0 < g t - g 0 := by
    have hmul := mul_pos h1 ht0
    rwa [div_mul_cancel₀ _ ht0.ne'] at hmul
  linarith

private theorem farthest_point_derivatives {d e : ℕ}
    (F : Coordinates d → Ambient e) (z₀ : Coordinates d)
    (hF : ContDiffAt ℝ 3 F z₀) (hmax : IsLocalMax (fun z => ⟪F z, F z⟫) z₀) :
    (∀ w, ⟪F z₀, fderiv ℝ F z₀ w⟫ = 0) ∧
    (∀ u, ‖fderiv ℝ F z₀ u‖ ^ 2 + ⟪F z₀, fderiv ℝ (fderiv ℝ F) z₀ u u⟫ ≤ 0) ∧
    (∀ u v, fderiv ℝ (fderiv ℝ F) z₀ u v = fderiv ℝ (fderiv ℝ F) z₀ v u) ∧
    (∀ u v, fderiv ℝ (fun w => fderiv ℝ F w v) z₀ u = fderiv ℝ (fderiv ℝ F) z₀ u v) := by
  have hev : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 3 F z := hF.eventually (by simp)
  have hdiff : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (fderiv ℝ F z) z :=
    hev.mono fun z hz => (hz.differentiableAt (by norm_num)).hasFDerivAt
  have hF2 : ContDiffAt ℝ 2 (fderiv ℝ F) z₀ := hF.fderiv_right (by norm_num)
  have hDd : DifferentiableAt ℝ (fderiv ℝ F) z₀ := hF2.differentiableAt (by norm_num)
  have happ : ∀ u v, fderiv ℝ (fun w => fderiv ℝ F w v) z₀ u = fderiv ℝ (fderiv ℝ F) z₀ u v := by
    intro u v
    rw [fderiv_clm_apply hDd (differentiableAt_const v)]
    simp
  refine ⟨?_, ?_, ?_, happ⟩
  · intro w
    have h0 := hmax.fderiv_eq_zero
    have hd := (hdiff.self_of_nhds).inner ℝ (hdiff.self_of_nhds)
    rw [hd.fderiv] at h0
    have hval := congrArg (fun L => L w) h0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply] at hval
    rw [real_inner_comm (F z₀)] at hval
    change _ = (0 : ℝ) at hval
    linarith
  · intro u
    let p : ℝ → Coordinates d := fun t => z₀ + t • u
    have hp : ∀ t, HasDerivAt p u t := fun t => by
      simpa only [id, one_smul] using ((hasDerivAt_id t).smul_const u).const_add z₀
    have hp0 : p 0 = z₀ := by simp [p]
    have hpt : Tendsto p (𝓝 0) (𝓝 z₀) := by
      have ht := (hp 0).continuousAt.tendsto
      rwa [hp0] at ht
    let g : ℝ → ℝ := fun t => ⟪F (p t), F (p t)⟫
    let g' : ℝ → ℝ := fun t => 2 * ⟪F (p t), fderiv ℝ F (p t) u⟫
    have hgmax : IsLocalMax g 0 := by
      have ht := hpt.eventually hmax
      filter_upwards [ht] with t ht'
      simpa [g, hp0] using ht'
    have hgd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t := by
      filter_upwards [hpt.eventually hdiff] with t ht
      have hA : HasDerivAt (fun s => F (p s)) (fderiv ℝ F (p t) u) t :=
        ht.comp_hasDerivAt t (hp t)
      refine (hA.inner ℝ hA).congr_deriv ?_
      simp only [g']
      rw [real_inner_comm (fderiv ℝ F (p t) u)]
      ring
    have hA0 : HasDerivAt (fun s => F (p s)) (fderiv ℝ F z₀ u) 0 := by
      have h' : HasFDerivAt F (fderiv ℝ F z₀) (p 0) := by
        rw [hp0]
        exact hdiff.self_of_nhds
      exact h'.comp_hasDerivAt (0 : ℝ) (hp 0)
    have hB0 : HasDerivAt (fun s => fderiv ℝ F (p s) u)
        (fderiv ℝ (fun w => fderiv ℝ F w u) z₀ u) 0 := by
      have hdB : DifferentiableAt ℝ (fun w => fderiv ℝ F w u) z₀ :=
        hDd.clm_apply (differentiableAt_const u)
      have h' : HasFDerivAt (fun w => fderiv ℝ F w u)
          (fderiv ℝ (fun w => fderiv ℝ F w u) z₀) (p 0) := by
        rw [hp0]
        exact hdB.hasFDerivAt
      exact h'.comp_hasDerivAt (0 : ℝ) (hp 0)
    have hg'0 := (hA0.inner ℝ hB0).const_mul 2
    simp only [hp0] at hg'0
    have hle := secondDeriv_nonpos_of_isLocalMax hgmax hgd hg'0
    rw [happ] at hle
    rw [← real_inner_self_eq_norm_sq]
    rw [real_inner_comm (fderiv ℝ F z₀ u) (fderiv ℝ F z₀ u)] at hle
    linarith
  · exact fun u v => (hF.isSymmSndFDerivAt (by norm_num [minSmoothness])) u v

private theorem chart_immersion_injective {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    (embed : M → Ambient e)
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed) (x₀ : M) :
    ContDiffAt ℝ ∞ (embed ∘ (chartAt (Coordinates d) x₀).symm) (chartAt (Coordinates d) x₀ x₀) ∧
    Function.Injective
      (fderiv ℝ (embed ∘ (chartAt (Coordinates d) x₀).symm) (chartAt (Coordinates d) x₀ x₀)) := by
  set ch := chartAt (Coordinates d) x₀ with hch
  set z₀ := ch x₀ with hz₀
  have hx₀ : x₀ ∈ ch.source := mem_chart_source _ x₀
  have hz₀t : z₀ ∈ ch.target := ch.map_source hx₀
  have hcz : ch.symm z₀ = x₀ := ch.left_inv hx₀
  have h := hemb.isImmersion.isImmersionAt x₀
  set φ := h.domChart
  set ψ := h.codChart
  have hφ := h.domChart_mem_maximalAtlas
  have hψ := h.codChart_mem_maximalAtlas
  have hxφ : x₀ ∈ φ.source := h.mem_domChart_source
  have hxψ : embed x₀ ∈ ψ.source := h.mem_codChart_source
  have hsymm : ContMDiffAt 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) ∞ ch.symm z₀ :=
    contMDiffOn_chart_symm.contMDiffAt (ch.open_target.mem_nhds hz₀t)
  have hF : ContDiffAt ℝ ∞ (embed ∘ ch.symm) z₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (hemb.isImmersion.contMDiff (ch.symm z₀)).comp z₀ hsymm
  have hτ : ContDiffAt ℝ ∞ (φ ∘ ch.symm) z₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    refine ContMDiffAt.comp z₀ ?_ hsymm
    rw [hcz]
    exact (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hxφ)
  have hτ' : ContDiffAt ℝ ∞ (ch ∘ φ.symm) (φ x₀) := by
    rw [← contMDiffAt_iff_contDiffAt]
    refine ContMDiffAt.comp (φ x₀) ?_
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hxφ)))
    rw [φ.left_inv hxφ]
    exact contMDiffOn_chart.contMDiffAt (ch.open_source.mem_nhds hx₀)
  have hψd : ContDiffAt ℝ ∞ ψ (embed x₀) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hxψ)
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hnb : ∀ᶠ z in 𝓝 z₀, z ∈ ch.target ∧ ch.symm z ∈ φ.source := by
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ ch.target := ch.open_target.mem_nhds hz₀t
    have hcont : ContinuousAt ch.symm z₀ := ch.continuousAt_symm hz₀t
    have h2 : ∀ᶠ z in 𝓝 z₀, ch.symm z ∈ φ.source :=
      hcont.preimage_mem_nhds (φ.open_source.mem_nhds (by rw [hcz]; exact hxφ))
    exact h1.and h2
  let L : Coordinates d →L[ℝ] Ambient e :=
    (h.equiv : _ →L[ℝ] Ambient e).comp (ContinuousLinearMap.inl ℝ (Coordinates d) h.complement)
  have hL : Function.Injective L := by
    intro a b hab
    have heq := h.equiv.injective hab
    exact (Prod.ext_iff.mp heq).1
  have hE1 : (ψ ∘ (embed ∘ ch.symm)) =ᶠ[𝓝 z₀] (L ∘ (φ ∘ ch.symm)) := by
    filter_upwards [hnb] with z hz
    have hy : φ (ch.symm z) ∈ (φ.extend 𝓘(ℝ, Coordinates d)).target := by
      rw [OpenPartialHomeomorph.extend_target]
      simp only [modelWithCornersSelf_coe_symm, Set.preimage_id_eq]
      exact ⟨φ.map_source hz.2, by simp⟩
    have hw := h.writtenInCharts hy
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq] at hw
    have heq : h.domChart.symm (φ (ch.symm z)) = ch.symm z := φ.left_inv hz.2
    rw [heq] at hw
    show h.codChart (embed (ch.symm z)) = L (φ (ch.symm z))
    rw [hw]
    rfl
  have hE2 : (ch ∘ φ.symm) ∘ (φ ∘ ch.symm) =ᶠ[𝓝 z₀] id := by
    filter_upwards [hnb] with z hz
    simp [φ.left_inv hz.2, ch.right_inv hz.1]
  refine ⟨hF, ?_⟩
  set DF := fderiv ℝ (embed ∘ ch.symm) z₀
  have hDF : HasFDerivAt (embed ∘ ch.symm) DF z₀ := (hF.differentiableAt hne).hasFDerivAt
  have hDτ := (hτ.differentiableAt hne).hasFDerivAt
  have hDτ' := (hτ'.differentiableAt hne).hasFDerivAt
  have hDψ := (hψd.differentiableAt hne).hasFDerivAt
  have hFz : (embed ∘ ch.symm) z₀ = embed x₀ := by simp [hcz]
  have hτz : (φ ∘ ch.symm) z₀ = φ x₀ := by simp [hcz]
  have hc1 : HasFDerivAt (ψ ∘ (embed ∘ ch.symm))
      ((fderiv ℝ ψ (embed x₀)).comp DF) z₀ := by
    have hDψ' : HasFDerivAt ψ (fderiv ℝ ψ (embed x₀)) ((embed ∘ ch.symm) z₀) := by
      rw [hFz]
      exact hDψ
    exact hDψ'.comp z₀ hDF
  have hc2 : HasFDerivAt (ψ ∘ (embed ∘ ch.symm))
      (L.comp (fderiv ℝ (φ ∘ ch.symm) z₀)) z₀ :=
    (L.hasFDerivAt.comp z₀ hDτ).congr_of_eventuallyEq hE1
  have hc3 : HasFDerivAt ((ch ∘ φ.symm) ∘ (φ ∘ ch.symm))
      ((fderiv ℝ (ch ∘ φ.symm) (φ x₀)).comp (fderiv ℝ (φ ∘ ch.symm) z₀)) z₀ := by
    have hDτ'' : HasFDerivAt (ch ∘ φ.symm) (fderiv ℝ (ch ∘ φ.symm) (φ x₀)) ((φ ∘ ch.symm) z₀) := by
      rw [hτz]
      exact hDτ'
    exact hDτ''.comp z₀ hDτ
  have hc4 : HasFDerivAt ((ch ∘ φ.symm) ∘ (φ ∘ ch.symm)) (ContinuousLinearMap.id ℝ _) z₀ :=
    (hasFDerivAt_id z₀).congr_of_eventuallyEq hE2
  have e12 := hc1.unique hc2
  have e34 := hc3.unique hc4
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h1 : L (fderiv ℝ (φ ∘ ch.symm) z₀ u) = 0 := by
    have hval := congrArg (fun T => T u) e12
    simp only [ContinuousLinearMap.comp_apply] at hval
    rw [← hval]
    simp [hu]
  have h2 : fderiv ℝ (φ ∘ ch.symm) z₀ u = 0 := hL (by rw [h1, map_zero])
  have hval := congrArg (fun T => T u) e34
  simp only [ContinuousLinearMap.comp_apply, h2, map_zero] at hval
  simpa using hval.symm

/-- Otsuki's algebraic lemma: if a symmetric bilinear map `B : ℝ^d × ℝ^d → Kᗮ` into a space
of dimension `e - d < d` has a direction `-N ∈ Kᗮ` along which `u ↦ -⟪N, B u u⟫` is
strictly positive definite, then there exist linearly independent `u₀, w` with
`0 ≤ ⟪B u₀ u₀, B w w⟫ - ‖B u₀ w‖²`. -/
private theorem otsuki_nonneg_plane {d e : ℕ} (hd : 1 ≤ d) (he : e < 2 * d)
    (D : Coordinates d →L[ℝ] Ambient e) (hD : Function.Injective D)
    (D2 : Coordinates d →L[ℝ] Coordinates d →L[ℝ] Ambient e)
    (hsymm : ∀ u v, D2 u v = D2 v u)
    (N : Ambient e) (hN : ∀ w, ⟪N, D w⟫ = 0)
    (h2 : ∀ u, ‖D u‖ ^ 2 + ⟪N, D2 u u⟫ ≤ 0) :
    let K := LinearMap.range D.toLinearMap
    let B := fun a b => D2 a b - K.starProjection (D2 a b)
    ∃ u v : Coordinates d, u ≠ 0 ∧ v ∉ Submodule.span ℝ {u} ∧
      0 ≤ ⟪B u u, B v v⟫ - ‖B u v‖ ^ 2 := by
  intro K B
  have hK_dim : Module.finrank ℝ K = d := by
    have hfin := LinearMap.finrank_range_of_inj (f := D.toLinearMap) hD
    simpa [Coordinates] using hfin
  have hW_dim : Module.finrank ℝ Kᗮ < d := by
    have hsum := K.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hK_dim] at hsum
    omega
  have hNW : N ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    rw [real_inner_comm]
    exact hN w
  have hBW : ∀ a b, B a b ∈ Kᗮ := fun a b => K.sub_starProjection_mem_orthogonal _
  have hB_symm : ∀ a b, B a b = B b a := fun a b => by
    simp only [B, hsymm a b]
  have hB_add_left : ∀ a₁ a₂ b, B (a₁ + a₂) b = B a₁ b + B a₂ b := fun a₁ a₂ b => by
    simp only [B, map_add, add_apply]
    abel
  have hB_add_right : ∀ a b₁ b₂, B a (b₁ + b₂) = B a b₁ + B a b₂ := fun a b₁ b₂ => by
    simp only [B, map_add]
    abel
  have hB_smul_left : ∀ (r : ℝ) a b, B (r • a) b = r • B a b := fun r a b => by
    simp only [B, map_smul, smul_apply, smul_sub]
  have hB_smul_right : ∀ (r : ℝ) a b, B a (r • b) = r • B a b := fun r a b => by
    simp only [B, map_smul, smul_sub]
  have hB_zero_right : ∀ a, B a 0 = 0 := fun a => by
    simp only [B, map_zero, sub_self]
  have hB_diag_cont : Continuous (fun u : Coordinates d => B u u) := by
    have hD2_diag : Continuous (fun u : Coordinates d => D2 u u) :=
      (D2.isBoundedBilinearMap.continuous).comp (continuous_id.prodMk continuous_id)
    exact hD2_diag.sub (K.starProjection.continuous.comp hD2_diag)
  let b₀ : Coordinates d → Coordinates d → ℝ := fun u v => -⟪N, B u v⟫
  have hb₀_eq : ∀ u v, b₀ u v = -⟪N, D2 u v⟫ := by
    intro u v
    simp only [b₀, B, inner_sub_right]
    rw [real_inner_comm (K.starProjection _) N,
      Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem _) hNW, sub_zero]
  have hb₀_pos : ∀ u : Coordinates d, u ≠ 0 → 0 < b₀ u u := by
    intro u hu
    rw [hb₀_eq]
    have hDu : D u ≠ 0 := fun h0 => hu (hD (by rw [h0, map_zero]))
    have hsq : 0 < ‖D u‖ ^ 2 := by positivity
    linarith [h2 u]
  have hb₀_smul : ∀ (r : ℝ) (u : Coordinates d), b₀ (r • u) (r • u) = r ^ 2 * b₀ u u := by
    intro r u
    simp only [b₀, hB_smul_left, hB_smul_right, inner_smul_right]
    ring
  have hb₀_cont : Continuous (fun u : Coordinates d => b₀ u u) :=
    (continuous_const.inner hB_diag_cont).neg
  -- Positive lower bound on the Euclidean unit sphere to prove the ellipsoid `S` is compact.
  let unitSph : Set (Coordinates d) := Metric.sphere 0 1
  have hSph_ne : unitSph.Nonempty := by
    let e₁ : Coordinates d := coordinateVector ⟨0, by omega⟩
    have he₁ : ‖e₁‖ = 1 := by
      rw [Pi.norm_def]
      have hsup : (Finset.univ.sup fun i : Fin d => ‖e₁ i‖₊) = 1 := by
        apply le_antisymm
        · refine Finset.sup_le fun i _ => ?_
          by_cases hi : i = ⟨0, by omega⟩
          · subst hi
            simp [e₁, coordinateVector]
          · simp [e₁, coordinateVector, Pi.single_eq_of_ne hi]
        · have hle := Finset.le_sup (f := fun i : Fin d => ‖e₁ i‖₊) (Finset.mem_univ ⟨0, by omega⟩)
          simpa [e₁, coordinateVector] using hle
      simp [hsup]
    exact ⟨e₁, by simp [unitSph, he₁]⟩
  have hSph_comp : IsCompact unitSph := isCompact_sphere 0 1
  obtain ⟨u_sph, hu_sph_mem, hu_sph_min⟩ :=
    hSph_comp.exists_isMinOn hSph_ne hb₀_cont.continuousOn
  have hm_pos : 0 < b₀ u_sph u_sph := by
    apply hb₀_pos
    intro h0
    have hnorm : ‖u_sph‖ = 1 := by simpa [unitSph] using hu_sph_mem
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  set m := b₀ u_sph u_sph
  have hcoercive : ∀ u : Coordinates d, m * ‖u‖ ^ 2 ≤ b₀ u u := by
    intro u
    by_cases hu : u = 0
    · subst hu
      simp [b₀, hB_zero_right]
    · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let v : Coordinates d := ‖u‖⁻¹ • u
      have hv_mem : v ∈ unitSph := by
        simp [unitSph, v, norm_smul, inv_mul_cancel₀ hnu.ne']
      have hmv : m ≤ b₀ v v := hu_sph_min hv_mem
      have hbv : b₀ v v = (‖u‖⁻¹) ^ 2 * b₀ u u := hb₀_smul ‖u‖⁻¹ u
      rw [hbv] at hmv
      have hsq : 0 < ‖u‖ ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hmv hsq.le
      have hcancel : (‖u‖⁻¹) ^ 2 * b₀ u u * ‖u‖ ^ 2 = b₀ u u := by
        field_simp [hnu.ne']
      linarith
  -- Compact nonempty ellipsoid `S = {u | b₀ u u = 1}`.
  let S : Set (Coordinates d) := {u | b₀ u u = 1}
  have hS_ne : S.Nonempty := by
    refine ⟨(Real.sqrt m)⁻¹ • u_sph, ?_⟩
    change b₀ ((Real.sqrt m)⁻¹ • u_sph) ((Real.sqrt m)⁻¹ • u_sph) = 1
    rw [hb₀_smul, inv_pow, Real.sq_sqrt hm_pos.le]
    exact inv_mul_cancel₀ hm_pos.ne'
  have hS_closed : IsClosed S := isClosed_eq hb₀_cont continuous_const
  have hS_bounded : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt m⁻¹, fun u hu => ?_⟩
    have hbu : b₀ u u = 1 := hu
    have hle : m * ‖u‖ ^ 2 ≤ 1 := by linarith [hcoercive u]
    have hsq : ‖u‖ ^ 2 ≤ m⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right hle (inv_pos.mpr hm_pos).le
      have hcan : m * ‖u‖ ^ 2 * m⁻¹ = ‖u‖ ^ 2 := by field_simp [hm_pos.ne']
      linarith
    have hnorm_le : ‖u‖ ≤ Real.sqrt m⁻¹ := by
      calc
        ‖u‖ = Real.sqrt (‖u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg u)).symm
        _ ≤ Real.sqrt m⁻¹ := Real.sqrt_le_sqrt hsq
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bounded
  -- Minimize `u ↦ ‖B u u‖²` over `S`.
  have hG_cont : Continuous (fun u : Coordinates d => ‖B u u‖ ^ 2) :=
    (hB_diag_cont.norm).pow 2
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hG_cont.continuousOn
  have hu₀_b : b₀ u₀ u₀ = 1 := hu₀_mem
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rw [h0] at hu₀_b
    simp [b₀, hB_zero_right] at hu₀_b
  -- Linear map `L : Coordinates d →ₗ[ℝ] Kᗮ` defined by `w ↦ ⟨B u₀ w, _⟩`.
  let L : Coordinates d →ₗ[ℝ] Kᗮ :=
    { toFun := fun w => ⟨B u₀ w, hBW u₀ w⟩
      map_add' := fun w₁ w₂ => Subtype.ext (hB_add_right u₀ w₁ w₂)
      map_smul' := fun r w => Subtype.ext (hB_smul_right r u₀ w) }
  have hL_not_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hdom : Module.finrank ℝ (Coordinates d) = d := by
      simp [Coordinates]
    rw [hdom] at hle
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    exact hL_not_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨w₀, hw₀_ker, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hBw₀ : B u₀ w₀ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hw₀_ker)
  have hbw₀_pos : 0 < b₀ w₀ w₀ := hb₀_pos w₀ hw₀_ne
  -- Rescale `w₀` to `w ∈ S`.
  let w : Coordinates d := (Real.sqrt (b₀ w₀ w₀))⁻¹ • w₀
  have hw_b : b₀ w w = 1 := by
    rw [hb₀_smul, inv_pow, Real.sq_sqrt hbw₀_pos.le]
    exact inv_mul_cancel₀ hbw₀_pos.ne'
  have hBu₀w : B u₀ w = 0 := by
    simp only [w, hB_smul_right, hBw₀, smul_zero]
  have hBwu₀ : B w u₀ = 0 := by rw [hB_symm, hBu₀w]
  have hbu₀w : b₀ u₀ w = 0 := by
    simp only [b₀, hBu₀w, inner_zero_right, neg_zero]
  have hbwu₀ : b₀ w u₀ = 0 := by
    simp only [b₀, hBwu₀, inner_zero_right, neg_zero]
  have hw_not_span : w ∉ Submodule.span ℝ {u₀} := by
    intro hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hr0 : r = 0 := by
      have h1 : b₀ u₀ (r • u₀) = 0 := by rwa [hr]
      have h2 : b₀ u₀ (r • u₀) = r * b₀ u₀ u₀ := by
        simp only [b₀, hB_smul_right, inner_smul_right]
        ring
      rw [hu₀_b, mul_one] at h2
      linarith
    rw [hr0, zero_smul] at hr
    rw [← hr] at hw_b
    simp [b₀, hB_zero_right] at hw_b
  -- Test ellipse `u(t) = (Real.sqrt (1 + t²))⁻¹ • (u₀ + t • w) ∈ S`.
  have hineq : ∀ t : ℝ,
      (1 + t ^ 2) ^ 2 * ‖B u₀ u₀‖ ^ 2 ≤
        ‖B u₀ u₀‖ ^ 2 + 2 * t ^ 2 * ⟪B u₀ u₀, B w w⟫ + t ^ 4 * ‖B w w‖ ^ 2 := by
    intro t
    have h1t : 0 < 1 + t ^ 2 := by positivity
    let ut : Coordinates d := (Real.sqrt (1 + t ^ 2))⁻¹ • (u₀ + t • w)
    have hB_lin : B (u₀ + t • w) (u₀ + t • w) = B u₀ u₀ + t ^ 2 • B w w := by
      have h1 : B (u₀ + t • w) (u₀ + t • w) =
          (B u₀ u₀ + B u₀ (t • w)) + (B (t • w) u₀ + B (t • w) (t • w)) := by
        rw [hB_add_left, hB_add_right, hB_add_right]
      have h2 : B u₀ (t • w) = 0 := by rw [hB_smul_right, hBu₀w, smul_zero]
      have h3 : B (t • w) u₀ = 0 := by rw [hB_smul_left, hBwu₀, smul_zero]
      have h4 : B (t • w) (t • w) = t ^ 2 • B w w := by
        rw [hB_smul_left, hB_smul_right, smul_smul, sq]
      rw [h1, h2, h3, h4, add_zero, zero_add]
    have hut_mem : ut ∈ S := by
      change b₀ ut ut = 1
      rw [hb₀_smul, inv_pow, Real.sq_sqrt h1t.le]
      have hsum : b₀ (u₀ + t • w) (u₀ + t • w) = 1 + t ^ 2 := by
        simp only [b₀, hB_lin, inner_add_right, inner_smul_right]
        have hu' : ⟪N, B u₀ u₀⟫ = -1 := by linarith [hu₀_b]
        have hw' : ⟪N, B w w⟫ = -1 := by linarith [hw_b]
        rw [hu', hw']
        ring
      rw [hsum]
      exact inv_mul_cancel₀ h1t.ne'
    have hmin_t : ‖B u₀ u₀‖ ^ 2 ≤ ‖B ut ut‖ ^ 2 := hu₀_min hut_mem
    have hBut : B ut ut = (1 + t ^ 2)⁻¹ • (B u₀ u₀ + t ^ 2 • B w w) := by
      simp only [ut, hB_smul_left, hB_smul_right, hB_lin, smul_smul, ← sq, inv_pow,
        Real.sq_sqrt h1t.le]
    rw [hBut, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1t), mul_pow, inv_pow] at hmin_t
    have hmul := mul_le_mul_of_nonneg_left hmin_t (sq_nonneg (1 + t ^ 2))
    have hcan : (1 + t ^ 2) ^ 2 * (((1 + t ^ 2) ^ 2)⁻¹ * ‖B u₀ u₀ + t ^ 2 • B w w‖ ^ 2) =
        ‖B u₀ u₀ + t ^ 2 • B w w‖ ^ 2 := by
      field_simp [h1t.ne']
    rw [hcan] at hmul
    have hexp : ‖B u₀ u₀ + t ^ 2 • B w w‖ ^ 2 =
        ‖B u₀ u₀‖ ^ 2 + 2 * t ^ 2 * ⟪B u₀ u₀, B w w⟫ + t ^ 4 * ‖B w w‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg t), mul_pow]
      ring
    linarith
  have hinner_ge : ‖B u₀ u₀‖ ^ 2 ≤ ⟪B u₀ u₀, B w w⟫ := by
    by_contra hlt
    push Not at hlt
    set δ := ‖B u₀ u₀‖ ^ 2 - ⟪B u₀ u₀, B w w⟫
    have hδ : 0 < δ := by linarith
    set den := ‖B w w‖ ^ 2 + 1
    have hden : 0 < den := by positivity
    set t := Real.sqrt (δ / den)
    have ht2 : t ^ 2 = δ / den := Real.sq_sqrt (div_pos hδ hden).le
    have ht2_pos : 0 < t ^ 2 := by rw [ht2]; exact div_pos hδ hden
    have hstep := hineq t
    have hdiff : t ^ 2 * (2 * δ) ≤ t ^ 4 * ‖B w w‖ ^ 2 := by
      have h1 : (1 + t ^ 2) ^ 2 * ‖B u₀ u₀‖ ^ 2 =
          ‖B u₀ u₀‖ ^ 2 + 2 * t ^ 2 * ‖B u₀ u₀‖ ^ 2 + t ^ 4 * ‖B u₀ u₀‖ ^ 2 := by ring
      have hnonneg : 0 ≤ t ^ 4 * ‖B u₀ u₀‖ ^ 2 := by positivity
      linarith
    have hdiv : 2 * δ ≤ t ^ 2 * ‖B w w‖ ^ 2 := by
      have hrew : t ^ 4 * ‖B w w‖ ^ 2 = t ^ 2 * (t ^ 2 * ‖B w w‖ ^ 2) := by ring
      rw [hrew] at hdiff
      exact le_of_mul_le_mul_left hdiff ht2_pos
    have hbound : t ^ 2 * ‖B w w‖ ^ 2 < δ := by
      rw [ht2, div_mul_eq_mul_div, div_lt_iff₀ hden]
      have : ‖B w w‖ ^ 2 < den := by linarith
      nlinarith
    linarith
  refine ⟨u₀, w, hu₀_ne, hw_not_span, ?_⟩
  rw [hBu₀w, norm_zero]
  have hsq_nonneg : 0 ≤ ‖B u₀ u₀‖ ^ 2 := sq_nonneg _
  linarith

private theorem chern_kuiper_otsuki_false {d e : ℕ} (hd : 3 ≤ d) (he : e ≤ 2 * d - 1)
    {M : Type} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    (embed : M → Ambient e)
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    (hneg : NegativelyCurved (d := d) embed) : False := by
  have hcont : Continuous embed := hemb.isEmbedding.continuous
  obtain ⟨x₀, -, hx₀max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((hcont.inner hcont).continuousOn : ContinuousOn (fun x => ⟪embed x, embed x⟫) Set.univ)
  set ch := chartAt (Coordinates d) x₀ with hch
  have hcz : ch.symm (ch x₀) = x₀ := ch.left_inv (mem_chart_source _ x₀)
  obtain ⟨hF, hinj⟩ := chart_immersion_injective embed hemb x₀
  have hmax : IsLocalMax (fun z => ⟪(embed ∘ ch.symm) z, (embed ∘ ch.symm) z⟫) (ch x₀) := by
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [Function.comp_apply, hcz]
    exact hx₀max (Set.mem_univ _)
  obtain ⟨hN, h2, hsym, happ⟩ :=
    farthest_point_derivatives (embed ∘ ch.symm) (ch x₀) (hF.of_le (by norm_cast)) hmax
  obtain ⟨u₀, w, hu₀, hw, hnonneg⟩ :=
    otsuki_nonneg_plane (by omega) (by omega) _ hinj _ hsym _ hN h2
  have hcurv := hneg x₀ u₀ w hu₀ hw
  simp only [secondFundamentalForm] at hcurv
  rw [← hch] at hcurv
  rw [happ u₀ u₀, happ w w, happ u₀ w] at hcurv
  dsimp only at hnonneg
  linarith

end ChernKuiperOtsukiQUE

theorem OMA.solution :
    OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro d e hd _ he M _ _ _ _ _ _ _ _ _ embed hemb hneg μ _ hpos _ _ _ _ _ _ _ _ _ _
  have hne : Nonempty M := by
    by_contra hemp
    have huniv : (Set.univ : Set M) = ∅ := by
      ext x
      exact ⟨fun _ => (hemp ⟨x⟩).elim, False.elim⟩
    rw [huniv, MeasureTheory.measure_empty] at hpos
    exact lt_irrefl 0 hpos
  exact (ChernKuiperOtsukiQUE.chern_kuiper_otsuki_false hd he embed hemb hneg).elim
