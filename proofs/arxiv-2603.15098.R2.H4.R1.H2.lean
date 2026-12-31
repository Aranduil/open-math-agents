import OMAReductions.R_arxiv_2603_15098_R2_H4_R1

/-!
以下内容从 OpenAI, openai/math, commit 0364b3e06d1c3b91010358658966a9ae79491f15
的 OAI/Analysis/CircleDomains、OAI/Geometry/StableBernstein 和 OAI/Geometry/Cannon
移植至本题。沿用原题球面及坐标定义，裁去无关模块并适配 Mathlib v4.33.1。
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- OAI.Analysis.CircleDomains.Uniformization.Conformal
section
namespace OMA
noncomputable section
open Set
open scoped OnePoint
namespace S_arxiv_2603_15098
theorem sphereInv_involutive : Function.Involutive sphereInv := by
  intro p
  cases p using OnePoint.rec with
  | infty => simp [sphereInv]
  | coe z =>
    by_cases hz : z = 0
    · subst z
      simp [sphereInv]
    · simp [sphereInv, hz, inv_ne_zero hz]
@[simp] theorem sphereInv_sphereInv (p : Sphere) : sphereInv (sphereInv p) = p :=
  sphereInv_involutive p
theorem chart_chartSymm (p : Sphere) (z : ℂ) :
    chart p (chartSymm p z) = z := by
  by_cases hp : p = ∞
  · simp [chart, chartSymm, hp, finiteCoord]
  · simp [chart, chartSymm, hp, finiteCoord]
theorem isConformalAt_id (p : Sphere) : IsConformalAt id p := by
  refine ⟨continuousAt_id, 1, one_ne_zero, ?_⟩
  have he : (fun z => chart (id p) (id (chartSymm p z))) = id := funext (chart_chartSymm p)
  rw [he]
  exact hasDerivAt_id _
theorem isConformalEquivalence_id (U : Set Sphere) :
    IsConformalEquivalence id U U := by
  refine ⟨fun p _ => isConformalAt_id p, fun _ h => h, id,
    fun p _ => isConformalAt_id p, fun _ h => h, ?_, ?_⟩
  · intro z _
    rfl
  · intro z _
    rfl
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Geometry.Cannon.Conformal.Sphere
section
namespace OMA
noncomputable section
open Set Filter Topology
open scoped OnePoint
namespace CannonMobius
open S_arxiv_2603_15098
@[simp] lemma inv_infty : sphereInv ∞=((0:ℂ):Sphere) := rfl
lemma inv_coe {z : ℂ} (hz : z ≠ 0) : sphereInv (z:Sphere)=(z⁻¹:ℂ) := by simp [sphereInv,hz]
def inversion : Sphere ≃ₜ Sphere where
  toFun := sphereInv
  invFun := sphereInv
  left_inv := inv_involutive
  right_inv := inv_involutive
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv
@[simp] lemma coordinate_coe (z : ℂ) : finiteCoord (z:Sphere)=z := rfl
@[simp] lemma coordinate_infty : finiteCoord ∞=0 := rfl
lemma coe_coordinate {p : Sphere} (hp : p ≠ ∞) : (finiteCoord p:Sphere)=p := by
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => rfl
@[simp] lemma coordinate_inv_coe (z : ℂ) : finiteCoord (sphereInv (z:Sphere))=z⁻¹ := by
  by_cases hz : z=0
  · simp [hz]
  · rw [inv_coe hz,coordinate_coe]
end CannonMobius
end
end OMA
end

-- OAI.Analysis.CircleDomains.Uniformization.ConformalComposition
section
namespace OMA
open Set Filter Classical
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
def chartTransform (p : Sphere) : Sphere ≃ₜ Sphere :=
  if p = ∞ then CannonMobius.inversion else Homeomorph.refl _
theorem chartTransform_involutive (p : Sphere) : Function.Involutive (chartTransform p) := by
  by_cases hp : p = ∞
  · rw [chartTransform, if_pos hp]
    change Function.Involutive sphereInv
    exact CannonMobius.inv_involutive
  · simp only [chartTransform, if_neg hp, Homeomorph.refl_apply]
    exact fun _ => rfl
theorem chart_eq_coordinate_transform (p q : Sphere) :
    chart p q = finiteCoord (chartTransform p q) := by
  unfold chart chartTransform
  split_ifs <;> rfl
theorem chartSymm_eq_transform (p : Sphere) (z : ℂ) :
    chartSymm p z = chartTransform p (z : Sphere) := by
  unfold chartSymm chartTransform
  split_ifs <;> rfl
theorem chartTransform_center_ne_infty (p : Sphere) : chartTransform p p ≠ ∞ := by
  by_cases hp : p = ∞
  · subst p
    rw [chartTransform, if_pos rfl]
    change sphereInv ∞ ≠ ∞
    exact OnePoint.coe_ne_infty 0
  · rw [chartTransform, if_neg hp]
    exact hp
theorem chartSymm_chart_of_ne (p q : Sphere) (hq : chartTransform p q ≠ ∞) :
    chartSymm p (chart p q) = q := by
  rw [chartSymm_eq_transform, chart_eq_coordinate_transform, CannonMobius.coe_coordinate hq]
  exact chartTransform_involutive p q
theorem chartSymm_chart_self (p : Sphere) : chartSymm p (chart p p) = p :=
  chartSymm_chart_of_ne p p (chartTransform_center_ne_infty p)
theorem continuous_chartSymm (p : Sphere) : Continuous (chartSymm p) := by
  have heq : chartSymm p = fun z : ℂ => chartTransform p (z : Sphere) :=
    funext (chartSymm_eq_transform p)
  rw [heq]
  exact (chartTransform p).continuous.comp OnePoint.continuous_coe
theorem eventually_chartSymm_chart (p : Sphere) :
    ∀ᶠ q in 𝓝 p, chartSymm p (chart p q) = q := by
  have hn : ∀ᶠ q in 𝓝 p, chartTransform p q ≠ ∞ :=
    ((chartTransform p).continuous.continuousAt).eventually
      (isOpen_compl_singleton.mem_nhds (chartTransform_center_ne_infty p))
  exact hn.mono (fun q hq => chartSymm_chart_of_ne p q hq)
theorem IsConformalEquivalence.trans
    {f g : Sphere → Sphere} {U V W : Set Sphere}
    (hf : IsConformalEquivalence f U V) (hg : IsConformalEquivalence g V W) :
    IsConformalEquivalence (g ∘ f) U W := by
  obtain ⟨hfc, hfUV, fi, hfic, hfiVU, hfleft, hfright⟩ := hf
  obtain ⟨hgc, hgVW, gi, hgic, hgiWV, hgleft, hgright⟩ := hg
  refine ⟨hgc.comp hfc hfUV, hgVW.comp hfUV, fi ∘ gi,
    hfic.comp hgic hgiWV, hfiVU.comp hgiWV, ?_, ?_⟩
  · intro z hz
    simp only [Function.comp_apply, hgleft (f z) (hfUV hz), hfleft z hz]
  · intro w hw
    simp only [Function.comp_apply, hfright (gi w) (hgiWV hw), hgright w hw]
theorem IsConformalEquivalence.symm_exists
    {f : Sphere → Sphere} {U V : Set Sphere} (hf : IsConformalEquivalence f U V) :
    ∃ g : Sphere → Sphere, IsConformalEquivalence g V U := by
  obtain ⟨hfc, hfUV, g, hgc, hgVU, hleft, hright⟩ := hf
  exact ⟨g, hgc, hgVU, f, hfc, hfUV, hright, hleft⟩
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Modulus.MobiusNormalization
section
namespace OMA
open Set Filter Function
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
def affineHomeomorph (a b : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := a * z + b
  invFun z := (z - b) / a
  left_inv z := by dsimp; field_simp; ring
  right_inv z := by dsimp; field_simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def affineSphere (a b : ℂ) (ha : a ≠ 0) : Sphere ≃ₜ Sphere :=
  (affineHomeomorph a b ha).onePointCongr
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Uniformization.MobiusConformal
section
namespace OMA
open Set Filter Function
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
@[simp] theorem finiteCoord_coe (z : ℂ) : finiteCoord (z : Sphere) = z := rfl
theorem finiteCoord_sphereInv_coe (z : ℂ) : finiteCoord (sphereInv (z : Sphere)) = z⁻¹ := by
  exact CannonMobius.coordinate_inv_coe z
@[simp] theorem chart_coe_apply (p : ℂ) (q : Sphere) :
    chart (p : Sphere) q = finiteCoord q := by
  simp [chart]
@[simp] theorem chart_coe_self (p : ℂ) : chart (p : Sphere) (p : Sphere) = p := by
  simp [finiteCoord]
@[simp] theorem chart_infty_apply (q : Sphere) :
    chart OnePoint.infty q = finiteCoord (sphereInv q) := by simp [chart]
@[simp] theorem sphereInv_infty : sphereInv OnePoint.infty = ((0 : ℂ) : Sphere) := rfl
@[simp] theorem sphereInv_zero : sphereInv ((0 : ℂ) : Sphere) = OnePoint.infty := by
  simp [sphereInv]
@[simp] theorem chart_infty_self : chart OnePoint.infty OnePoint.infty = 0 := by
  simp [finiteCoord]
@[simp] theorem chartSymm_coe_apply (p z : ℂ) : chartSymm (p : Sphere) z = (z : Sphere) := by
  simp [chartSymm]
@[simp] theorem affineSphere_coe (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    affineSphere a b ha (z : Sphere) = ((a * z + b : ℂ) : Sphere) := rfl
@[simp] theorem affineSphere_infty (a b : ℂ) (ha : a ≠ 0) :
    affineSphere a b ha OnePoint.infty = OnePoint.infty := rfl
set_option maxHeartbeats 480000 in
theorem isConformalAt_inversion (p : Sphere) : IsConformalAt CannonMobius.inversion p := by
  refine ⟨CannonMobius.inversion.continuous.continuousAt, ?_⟩
  cases p using OnePoint.rec with
  | infty =>
    refine ⟨1, one_ne_zero, ?_⟩
    have heq : (fun z => chart (sphereInv OnePoint.infty)
        (sphereInv (chartSymm OnePoint.infty z))) = id := by
      funext z
      simp only [sphereInv_infty, chart_coe_apply, chartSymm, ite_true,
        sphereInv_sphereInv, finiteCoord, OnePoint.elim_some, id_eq]
    change HasDerivAt (fun z => chart (sphereInv OnePoint.infty)
      (sphereInv (chartSymm OnePoint.infty z))) 1 (chart OnePoint.infty OnePoint.infty)
    rw [heq, chart_infty_self]
    exact hasDerivAt_id 0
  | coe z =>
    by_cases hz : z = 0
    · subst z
      refine ⟨1, one_ne_zero, ?_⟩
      have heq : (fun w => chart (sphereInv ((0 : ℂ) : Sphere))
          (sphereInv (chartSymm ((0 : ℂ) : Sphere) w))) = id := by
        funext w
        simp only [sphereInv_zero, chart_infty_apply, chartSymm_coe_apply,
          sphereInv_sphereInv, finiteCoord, OnePoint.elim_some, id_eq]
      change HasDerivAt (fun w => chart (sphereInv ((0 : ℂ) : Sphere))
        (sphereInv (chartSymm ((0 : ℂ) : Sphere) w))) 1 (chart ((0 : ℂ) : Sphere) ((0 : ℂ) : Sphere))
      rw [heq, chart_coe_self]
      exact hasDerivAt_id 0
    · refine ⟨-(z ^ 2)⁻¹, neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hz)), ?_⟩
      have hfp : sphereInv (z : Sphere) = ((z⁻¹ : ℂ) : Sphere) := by simp [sphereInv, hz]
      change HasDerivAt (fun w => chart (sphereInv (z : Sphere))
        (sphereInv (chartSymm (z : Sphere) w))) _ (chart (z : Sphere) (z : Sphere))
      simpa only [hfp, chart_coe_apply, chartSymm_coe_apply,
        finiteCoord_sphereInv_coe, finiteCoord_coe] using hasDerivAt_inv hz
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Sobolev.SmoothSphereCharts
section
namespace OMA
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
def sphereLocalMap (f : Sphere → Sphere) (p : Sphere) : ℂ → ℂ :=
  fun z => chart (f p) (f (chartSymm p z))
theorem isConformalAt_chartTransform (p q : Sphere) : IsConformalAt (chartTransform p) q := by
  by_cases hp : p = OnePoint.infty
  · rw [chartTransform, if_pos hp]
    exact isConformalAt_inversion q
  · rw [chartTransform, if_neg hp]
    exact isConformalAt_id q
theorem analyticAt_finite_map_of_conformal
    {f : Sphere → Sphere} {U : Set Sphere} (hU : IsOpen U)
    (hf : IsConformalOn f U) {z : ℂ} (hz : (z : Sphere) ∈ U)
    (hfinite : f (z : Sphere) ≠ OnePoint.infty) :
    AnalyticAt ℂ (fun w : ℂ => finiteCoord (f (w : Sphere))) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hmem : ∀ᶠ w : ℂ in 𝓝 z, (w : Sphere) ∈ U :=
    OnePoint.continuous_coe.continuousAt.eventually (hU.mem_nhds hz)
  have hfin : ∀ᶠ w : ℂ in 𝓝 z, f (w : Sphere) ≠ OnePoint.infty :=
    ((hf _ hz).1.comp OnePoint.continuous_coe.continuousAt).eventually
      (isOpen_compl_singleton.mem_nhds hfinite)
  filter_upwards [hmem, hfin] with w hw hfw
  obtain ⟨_, d, _, hd⟩ := hf _ hw
  have heq : (fun y => chart (f (w : Sphere)) (f (chartSymm (w : Sphere) y))) =
      (fun y : ℂ => finiteCoord (f (y : Sphere))) := by
    funext y
    simp only [chart, hfw, ite_false, chartSymm_coe_apply]
  rw [heq, chart_coe_self] at hd
  exact hd.differentiableAt
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Uniformization.ConformalLocalInverse
section
namespace OMA
open Set Filter Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem IsConformalOn.analyticAt_sphereLocalMap
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) {p : Sphere} (hp : p ∈ U) :
    AnalyticAt ℂ (sphereLocalMap f p) (chart p p) := by
  let g : Sphere → Sphere := chartTransform (f p) ∘ f ∘ chartTransform p
  let V : Set Sphere := (chartTransform p) ⁻¹' U
  have hV : IsOpen V := hU.preimage (chartTransform p).continuous
  have hg : IsConformalOn g V := by
    intro q hq
    exact (isConformalAt_chartTransform _ _).comp
      ((hf _ hq).comp (isConformalAt_chartTransform _ q))
  have hcenter : chartTransform p ((chart p p : ℂ) : Sphere) = p := by
    rw [← chartSymm_eq_transform]
    exact chartSymm_chart_self p
  have hzV : ((chart p p : ℂ) : Sphere) ∈ V := by
    change chartTransform p ((chart p p : ℂ) : Sphere) ∈ U
    rwa [hcenter]
  have hfin : g ((chart p p : ℂ) : Sphere) ≠ OnePoint.infty := by
    change chartTransform (f p) (f (chartTransform p ((chart p p : ℂ) : Sphere))) ≠ _
    rw [hcenter]
    exact chartTransform_center_ne_infty _
  have ha := analyticAt_finite_map_of_conformal hV hg hzV hfin
  have heq : (fun w : ℂ => finiteCoord (g (w : Sphere))) = sphereLocalMap f p := by
    funext w
    rw [sphereLocalMap, chart_eq_coordinate_transform, chartSymm_eq_transform]
    rfl
  rwa [heq] at ha
theorem map_chartSymm_nhds (p : Sphere) :
    map (chartSymm p) (𝓝 (chart p p)) = 𝓝 p := by
  have he : chartSymm p = fun z : ℂ => chartTransform p (z : Sphere) :=
    funext (chartSymm_eq_transform p)
  rw [he]
  change map (chartTransform p ∘ ((↑) : ℂ → Sphere)) (𝓝 (chart p p)) = _
  rw [← map_map, ← OnePoint.nhds_coe_eq, (chartTransform p).map_nhds_eq]
  congr 1
  rw [← chartSymm_eq_transform, chartSymm_chart_self]
theorem IsConformalOn.map_nhds_eq
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) {p : Sphere} (hp : p ∈ U) : map f (𝓝 p) = 𝓝 (f p) := by
  obtain ⟨hc, d, hd, hder⟩ := hf p hp
  have ha : ContDiffAt ℂ 1 (sphereLocalMap f p) (chart p p) :=
    (hf.analyticAt_sphereLocalMap hU hp).contDiffAt
  have hstrict : HasStrictDerivAt (sphereLocalMap f p) d (chart p p) :=
    ha.hasStrictDerivAt' hder (by norm_num)
  have hcenter : sphereLocalMap f p (chart p p) = chart (f p) (f p) := by
    simp only [sphereLocalMap, chartSymm_chart_self]
  have heq : (f ∘ chartSymm p) =ᶠ[𝓝 (chart p p)]
      (chartSymm (f p) ∘ sphereLocalMap f p) := by
    have ht : Tendsto (f ∘ chartSymm p) (𝓝 (chart p p)) (𝓝 (f p)) := by
      have hc' : ContinuousAt f (chartSymm p (chart p p)) := by
        rwa [chartSymm_chart_self]
      simpa only [Function.comp_apply, chartSymm_chart_self] using
        (hc'.comp (continuous_chartSymm p).continuousAt).tendsto
    filter_upwards [ht.eventually (eventually_chartSymm_chart (f p))] with z hz
    exact hz.symm
  calc
    map f (𝓝 p) = map (f ∘ chartSymm p) (𝓝 (chart p p)) := by
      rw [← map_map, map_chartSymm_nhds]
    _ = map (chartSymm (f p) ∘ sphereLocalMap f p) (𝓝 (chart p p)) := map_congr heq
    _ = map (chartSymm (f p)) (𝓝 (chart (f p) (f p))) := by
      rw [← map_map, hstrict.map_nhds_eq hd, hcenter]
    _ = 𝓝 (f p) := map_chartSymm_nhds (f p)
theorem IsConformalOn.isOpen_image
    {f : Sphere → Sphere} {U O : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) (hO : IsOpen O) (hOU : O ⊆ U) : IsOpen (f '' O) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p, hp, rfl⟩
  rw [← hf.map_nhds_eq hU (hOU hp)]
  exact image_mem_map (hO.mem_nhds hp)
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Uniformization.ConformalInverse
section
namespace OMA
open Set Filter Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem continuousAt_conformal_invFunOn
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) (hinj : InjOn f U) {p : Sphere} (hp : p ∈ U) :
    ContinuousAt (invFunOn f U) (f p) := by
  have hleft : (invFunOn f U ∘ f) =ᶠ[𝓝 p] id := by
    filter_upwards [hU.mem_nhds hp] with x hx
    exact hinj.leftInvOn_invFunOn hx
  change map (invFunOn f U) (𝓝 (f p)) ≤ 𝓝 (invFunOn f U (f p))
  rw [hinj.leftInvOn_invFunOn hp, ← hf.map_nhds_eq hU hp, map_map, map_congr hleft, map_id]
set_option maxHeartbeats 480000 in
theorem isConformalAt_invFunOn
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) (hinj : InjOn f U) {p : Sphere} (hp : p ∈ U) :
    IsConformalAt (invFunOn f U) (f p) := by
  obtain ⟨hfc, d, hd, hder⟩ := hf p hp
  have ha : ContDiffAt ℂ 1 (sphereLocalMap f p) (chart p p) :=
    (hf.analyticAt_sphereLocalMap hU hp).contDiffAt
  have hstrict : HasStrictDerivAt (sphereLocalMap f p) d (chart p p) :=
    ha.hasStrictDerivAt' hder (by norm_num)
  let g := invFunOn f U
  have hgp : g (f p) = p := hinj.leftInvOn_invFunOn hp
  let G : ℂ → ℂ := fun z => chart p (g (chartSymm (f p) z))
  have hsource : ∀ᶠ z in 𝓝 (chart p p), chartSymm p z ∈ U := by
    have ht : Tendsto (chartSymm p) (𝓝 (chart p p)) (𝓝 p) := by
      simpa only [chartSymm_chart_self] using
        (continuous_chartSymm p).continuousAt.tendsto (x := chart p p)
    exact ht.eventually (hU.mem_nhds hp)
  have htarget : ∀ᶠ z in 𝓝 (chart p p),
      chartSymm (f p) (chart (f p) (f (chartSymm p z))) = f (chartSymm p z) := by
    have ht : Tendsto (f ∘ chartSymm p) (𝓝 (chart p p)) (𝓝 (f p)) := by
      have hc' : ContinuousAt f (chartSymm p (chart p p)) := by
        rwa [chartSymm_chart_self]
      simpa only [Function.comp_apply, chartSymm_chart_self] using
        (hc'.comp (continuous_chartSymm p).continuousAt).tendsto
    exact ht.eventually (eventually_chartSymm_chart (f p))
  have hleft : ∀ᶠ z in 𝓝 (chart p p), G (sphereLocalMap f p z) = z := by
    filter_upwards [hsource, htarget] with z hz hs
    change chart p (g (chartSymm (f p) (chart (f p) (f (chartSymm p z))))) = z
    rw [hs]
    change chart p (invFunOn f U (f (chartSymm p z))) = z
    rw [hinj.leftInvOn_invFunOn hz, chart_chartSymm]
  have hgd := (hstrict.to_local_left_inverse hd hleft).hasDerivAt
  have hcenter : sphereLocalMap f p (chart p p) = chart (f p) (f p) := by
    simp only [sphereLocalMap, chartSymm_chart_self]
  rw [hcenter] at hgd
  refine ⟨continuousAt_conformal_invFunOn hf hU hinj hp, d⁻¹, inv_ne_zero hd, ?_⟩
  simpa only [G, g, hinj.leftInvOn_invFunOn hp] using hgd
theorem isConformalEquivalence_of_injOn
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) (hinj : InjOn f U) : IsConformalEquivalence f U (f '' U) := by
  refine ⟨hf, mapsTo_image _ _, invFunOn f U, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact isConformalAt_invFunOn hf hU hinj hp
  · rintro _ ⟨p, hp, rfl⟩
    exact invFunOn_apply_mem hp
  · exact hinj.leftInvOn_invFunOn
  · rintro _ ⟨p, hp, rfl⟩
    exact invFunOn_apply_eq hp
end S_arxiv_2603_15098
end
end OMA
end

open OMA.S_arxiv_2603_15098
theorem OMA.solution : OMA.R_arxiv_2603_15098_R2_H4_R1.H2 := by
  intro G f ho hf hj
  exact ⟨hf.isOpen_image ho ho (Set.Subset.refl G), isConformalEquivalence_of_injOn hf ho hj⟩
