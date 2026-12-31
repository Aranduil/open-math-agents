import OMAReductions.R_arxiv_2603_15098_R2
/-
改编自 OpenAI 的 openai/math，0364b3e06d1c3b91010358658966a9ae79491f15。
合并并裁剪 CircleDomains、Cannon 和 KLS 的有限圆域化证明，平面延拓改用给定假设。
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
初始平方根构造改自 Mathlib/Analysis/Complex/RiemannMapping.lean。
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
-/
noncomputable section
section
open Function Filter Metric Set
open scoped Pointwise Topology
namespace Complex
open Complex
set_option maxHeartbeats 480000 in
theorem koebeSquareRootBranch {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hU : U ≠ univ) :
    ∃ f : ℂ → ℂ, Injective f ∧ ¬Dense (f '' U) ∧ ∀ z ∈ U, deriv f z ≠ 0 := by
  wlog hU₀ : 0 ∉ U
  · rw [ne_univ_iff_exists_notMem] at hU
    rcases hU with ⟨a, ha⟩
    specialize this (hUo.vadd (-a)) (by simpa) (by simp [hU])
      (by simpa [mem_vadd_set_iff_neg_vadd_mem])
    rcases this with ⟨f, hf_inj, hf_dense, hdf⟩
    refine ⟨f ∘ (-a + ·), hf_inj.comp (add_right_injective (-a)), ?_, fun z hz ↦ ?_⟩
    · simpa only [← image_vadd, Set.image_image] using! hf_dense
    · simpa [Function.comp_def, deriv_comp_const_add] using hdf (-a + z) (mapsTo_image _ _ hz)
  rcases exists_continuousOn_pow_eq hUc hUo continuousOn_id (by rwa [image_id]) two_ne_zero
    with ⟨f, hfc, hf_inv⟩
  replace hf_inv : LeftInverse (· ^ 2) f := hf_inv
  have hf₀ : ∀ z ∈ U, f z ≠ 0 := by
    intro z hz hfz
    simpa [hfz, (ne_of_mem_of_not_mem hz hU₀).symm] using hf_inv z
  have hdf : ∀ z ∈ U, HasStrictDerivAt f (2 * f z)⁻¹ z := by
    intro z hz
    apply HasStrictDerivAt.of_local_left_inverse
    · exact hfc.continuousAt <| hUo.mem_nhds hz
    · simpa using hasStrictDerivAt_pow 2 (f z)
    · simpa using hf₀ z hz
    · exact .of_forall hf_inv
  refine ⟨f, hf_inv.injective, ?_, fun z hz ↦ ?_⟩
  · 
    simp only [Dense, not_forall, mem_closure_iff_frequently, not_frequently]
    rcases hUc.nonempty with ⟨x, hx⟩
    use -f x
    have : f '' U ∈ 𝓝 (f x) := by
      rw [← (hdf x hx).map_nhds_eq (by simpa using hf₀ x hx)]
      exact Filter.image_mem_map <| hUo.mem_nhds hx
    rw [nhds_neg, eventually_neg]
    filter_upwards [this]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain rfl : a = b := by
      rw [← hf_inv b, hab]
      simp [hf_inv a]
    refine hf₀ a ha ?_
    linear_combination hab / 2
  · simpa [(hdf z hz).hasDerivAt.deriv] using hf₀ z hz
lemma koebeDiskSeed {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hU : U ≠ univ) :
    ∃ f : ℂ → ℂ, MapsTo f U (ball 0 1) ∧ InjOn f U ∧ ∀ z ∈ U, deriv f z ≠ 0 := by
  rcases koebeSquareRootBranch hUo hUc hU with ⟨f, hf_inj, hfd, hdf⟩
  obtain ⟨x, ε, hε₀, hε⟩ : ∃ (x : ℂ) (ε : ℝ), 0 < ε ∧ ∀ a ∈ U, ε < dist (f a) x := by
    simpa [Dense, mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall] using hfd
  have hfx : ∀ z ∈ U, f z ≠ x := fun z hz ↦ by simpa using hε₀.trans (hε z hz)
  use fun z ↦ ε / (f z - x)
  refine ⟨?mapsTo, ?injOn, ?deriv⟩
  case mapsTo =>
    intro z hz
    rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hε₀.le, div_lt_one₀]
    · simpa [dist_eq_norm] using hε z hz
    · simpa [sub_eq_zero] using hfx z hz
  case injOn =>
    intro z hz w hw heq
    simpa [div_eq_mul_inv, hε₀.ne', hf_inj.eq_iff] using heq
  case deriv =>
    intro z hz
    have hdz : DifferentiableAt ℂ f z := differentiableAt_of_deriv_ne_zero (hdf z hz)
    rw [(hasDerivAt_const _ _).fun_div (hdz.hasDerivAt.sub_const _) _ |>.deriv] <;>
      simp [*, ne_of_gt, sub_eq_zero]
end Complex
end
section
namespace OMA
noncomputable section
open Set Classical
open scoped OnePoint
namespace S_arxiv_2603_15098
theorem IsConformalOn.mono {f : Sphere → Sphere} {U V : Set Sphere}
    (hf : IsConformalOn f U) (hVU : V ⊆ U) : IsConformalOn f V :=
  fun p hp ↦ hf p (hVU hp)
theorem isCircleDomain_univ : IsCircleDomain (univ : Set Sphere) := by
  refine ⟨isOpen_univ, isConnected_univ, ?_⟩
  intro p hp
  simp only [compl_univ, mem_empty_iff_false] at hp
end S_arxiv_2603_15098
open MeasureTheory Filter Bornology
open scoped Topology
namespace S_arxiv_2603_15098.LengthArea
end S_arxiv_2603_15098.LengthArea
end
end OMA
end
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
  convert (postTransparency := .instances) hasDerivAt_id (chart p p) using 1
  funext z
  exact chart_chartSymm p z
theorem isConformalEquivalence_id (U : Set Sphere) :
    IsConformalEquivalence id U U := by
  refine ⟨fun p _ => isConformalAt_id p, fun _ h => h, id,
    fun p _ => isConformalAt_id p, fun _ h => h, ?_, ?_⟩
  · intro z _
    rfl
  · intro z _
    rfl
theorem circleDomainModel_univ :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f univ V :=
  ⟨univ, id, isCircleDomain_univ, isConformalEquivalence_id univ⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
section
section
section
noncomputable section
open Set Filter Topology
open scoped OnePoint
namespace CannonMobius
open OMA.S_arxiv_2603_15098 (Sphere sphereInv finiteCoord)
@[simp] lemma inv_infty : sphereInv ∞=((0:ℂ):Sphere) := rfl
@[simp] lemma inv_zero : sphereInv ((0:ℂ):Sphere)=∞ := by simp [sphereInv]
lemma inv_coe {z : ℂ} (hz : z ≠ 0) : sphereInv (z:Sphere)=(z⁻¹:ℂ) := by simp [sphereInv,hz]
lemma inv_involutive : Function.Involutive sphereInv := by
  intro p
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z=0
    · simp [hz]
    · rw [inv_coe hz,inv_coe (inv_ne_zero hz),inv_inv]
lemma continuous_inv : Continuous sphereInv := by
  rw [OnePoint.continuous_iff]
  constructor
  · have ht : Tendsto (fun z : ℂ => ((z⁻¹:ℂ):Sphere)) (coclosedCompact ℂ)
        (𝓝 ((0:ℂ):Sphere)) := by
      apply OnePoint.continuous_coe.continuousAt.tendsto.comp
      simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
        (tendsto_inv₀_cobounded : Tendsto Inv.inv (Bornology.cobounded ℂ) (𝓝 (0:ℂ)))
    apply ht.congr'
    have hn : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
      rw [coclosedCompact_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    filter_upwards [hn] with z hz
    exact (inv_coe hz).symm
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z=0
    · subst z
      have ht : Tendsto (fun z : ℂ => ((z⁻¹:ℂ):Sphere)) (𝓝[≠] (0:ℂ)) (𝓝 ∞) := by
        apply OnePoint.tendsto_coe_infty.comp
        simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
          (tendsto_inv₀_nhdsNE_zero : Tendsto Inv.inv (𝓝[≠] (0:ℂ)) (Bornology.cobounded ℂ))
      have hcon : Tendsto (fun z : ℂ => sphereInv (z:Sphere)) (𝓝[≠] (0:ℂ)) (𝓝 ∞) := ht.congr'
        (Filter.Eventually.mono self_mem_nhdsWithin (fun z hz => (inv_coe hz).symm))
      have hw : ContinuousWithinAt (fun z : ℂ => sphereInv (z:Sphere)) (univ \ {0}) 0 := by
        simpa only [ContinuousWithinAt,compl_eq_univ_sdiff,inv_zero] using hcon
      exact (continuousWithinAt_univ _ _).mp (continuousWithinAt_sdiff_self.mp hw)
    · apply (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with w hw
      exact inv_coe hw
def inversion : Sphere ≃ₜ Sphere where
  toFun := sphereInv
  invFun := sphereInv
  left_inv := inv_involutive
  right_inv := inv_involutive
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv
end CannonMobius
noncomputable section
open Set Filter Topology
namespace CannonConformal
end CannonConformal
namespace CannonMobius
open OMA.S_arxiv_2603_15098 (Sphere sphereInv finiteCoord)
open Set Filter Topology
open scoped OnePoint
@[simp] lemma coordinate_coe (z : ℂ) : finiteCoord (z:Sphere)=z := rfl
@[simp] lemma coordinate_infty : finiteCoord ∞=0 := rfl
lemma coe_coordinate {p : Sphere} (hp : p ≠ ∞) : (finiteCoord p:Sphere)=p := by
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => rfl
lemma continuousAt_coordinate {p : Sphere} (hp : p ≠ ∞) : ContinuousAt finiteCoord p := by
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => exact OnePoint.continuousAt_coe.mpr continuousAt_id
def chart : Bool → Sphere ≃ₜ Sphere
  | false => 1
  | true => inversion
@[simp] lemma coordinate_inv_coe (z : ℂ) : finiteCoord (sphereInv (z:Sphere))=z⁻¹ := by
  by_cases hz : z=0
  · simp [hz]
  · rw [inv_coe hz,coordinate_coe]
end CannonMobius
end
end
end
section
noncomputable section
namespace CannonSphereReflection
open Set Metric Topology
open scoped OnePoint
abbrev S := OnePoint ℂ
def reflection : S ≃ₜ S :=
  Complex.conjCLE.toHomeomorph.onePointCongr.trans CannonMobius.inversion
lemma reflection_infty : reflection ∞=((0:ℂ):S) := by
  change OMA.S_arxiv_2603_15098.sphereInv ∞=_
  exact CannonMobius.inv_infty
lemma reflection_zero : reflection ((0:ℂ):S)=∞ := by
  change OMA.S_arxiv_2603_15098.sphereInv ((starRingEnd ℂ 0:ℂ):S)=_
  simpa only [map_zero] using CannonMobius.inv_zero
lemma reflection_coe {z : ℂ} (hz : z≠0) :
    reflection (z:S)=((starRingEnd ℂ z)⁻¹:ℂ) := by
  change OMA.S_arxiv_2603_15098.sphereInv ((starRingEnd ℂ z:ℂ):S)=_
  exact CannonMobius.inv_coe ((map_ne_zero (starRingEnd ℂ)).mpr hz)
lemma reflection_involutive : Function.Involutive reflection := by
  intro p
  induction p using OnePoint.rec with
  | infty => rw [reflection_infty,reflection_zero]
  | coe z =>
    by_cases hz : z=0
    · subst z; rw [reflection_zero,reflection_infty]
    · rw [reflection_coe hz,reflection_coe (inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hz))]
      simp
lemma reflection_image_closedBall :
    reflection '' ((↑) '' closedBall (0:ℂ) 1 : Set S)=
      (((↑) '' ball (0:ℂ) 1 : Set S))ᶜ := by
  ext p
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩ hp
    obtain ⟨w,hw,he⟩:=hp
    by_cases hz0 : z=0
    · subst z
      rw [reflection_zero] at he
      exact OnePoint.coe_ne_infty w he
    rw [reflection_coe hz0] at he
    have he' : w=(starRingEnd ℂ z)⁻¹ := OnePoint.coe_injective he
    rw [mem_ball,dist_zero_right,he',norm_inv,Complex.norm_conj] at hw
    rw [mem_closedBall,dist_zero_right] at hz
    have hn : 0<‖z‖ := norm_pos_iff.mpr hz0
    have hi : 1≤‖z‖⁻¹ := (one_le_inv₀ hn).mpr hz
    exact (not_lt_of_ge hi) hw
  · intro hp
    have hq : reflection p∈((↑) '' closedBall (0:ℂ) 1 : Set S) := by
      induction p using OnePoint.rec with
      | infty => rw [reflection_infty]; exact ⟨0,by simp,rfl⟩
      | coe z =>
        have hz : 1≤‖z‖ := by
          by_contra hh
          exact hp ⟨z,by simpa only [mem_ball,dist_zero_right] using lt_of_not_ge hh,rfl⟩
        have hz0 : z≠0 := by intro he; norm_num [he] at hz
        rw [reflection_coe hz0]
        refine ⟨(starRingEnd ℂ z)⁻¹,?_,rfl⟩
        rw [mem_closedBall,dist_zero_right,norm_inv,Complex.norm_conj]
        exact (inv_le_one₀ (norm_pos_iff.mpr hz0)).mpr hz
    exact ⟨reflection p,hq,reflection_involutive p⟩
end CannonSphereReflection
end
end
section
noncomputable section
namespace CannonSphereReflection
open Set Metric Topology
open scoped OnePoint
lemma onePoint_image (h : ℂ≃ₜℂ) (A : Set ℂ) :
    h.onePointCongr '' ((↑) '' A : Set S)=((↑) '' (h '' A) : Set S) := by
  rw [image_image,image_image]
  rfl
end CannonSphereReflection
end
end
end
end
end OMA
end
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
    change Function.Involutive OMA.S_arxiv_2603_15098.sphereInv
    exact CannonMobius.inv_involutive
  · simp only [chartTransform, if_neg hp, Homeomorph.refl_apply]
    exact fun _ => rfl
theorem chart_eq_coordinate_transform (p q : Sphere) :
    chart p q = OMA.S_arxiv_2603_15098.finiteCoord (chartTransform p q) := by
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
    change OMA.S_arxiv_2603_15098.sphereInv ∞ ≠ ∞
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
theorem IsConformalAt.comp {f g : Sphere → Sphere} {p : Sphere}
    (hg : IsConformalAt g (f p)) (hf : IsConformalAt f p) : IsConformalAt (g ∘ f) p := by
  obtain ⟨hfc, df, hdf, hfder⟩ := hf
  obtain ⟨hgc, dg, hdg, hgder⟩ := hg
  refine ⟨hgc.comp hfc, dg * df, mul_ne_zero hdg hdf, ?_⟩
  have hx : chart (f p) (f (chartSymm p (chart p p))) = chart (f p) (f p) := by
    rw [chartSymm_chart_self]
  have hgder' : HasDerivAt
      (fun z => chart (g (f p)) (g (chartSymm (f p) z))) dg
      (chart (f p) (f (chartSymm p (chart p p)))) := hx.symm ▸ hgder
  have hd := hgder'.comp (chart p p) hfder
  have hcont : Tendsto (fun z => f (chartSymm p z)) (𝓝 (chart p p)) (𝓝 (f p)) := by
    have hfc' : ContinuousAt f (chartSymm p (chart p p)) := by
      rw [chartSymm_chart_self]
      exact hfc
    have hc := hfc'.comp (continuous_chartSymm p).continuousAt
    simpa only [Function.comp_def, chartSymm_chart_self] using hc.tendsto
  have he := hcont.eventually (eventually_chartSymm_chart (f p))
  apply hd.congr_of_eventuallyEq
  filter_upwards [he] with z hz
  change chart (g (f p)) (g (f (chartSymm p z))) =
    chart (g (f p)) (g (chartSymm (f p) (chart (f p) (f (chartSymm p z)))))
  rw [hz]
theorem IsConformalOn.comp {f g : Sphere → Sphere} {U V : Set Sphere}
    (hg : IsConformalOn g V) (hf : IsConformalOn f U) (hUV : MapsTo f U V) :
    IsConformalOn (g ∘ f) U :=
  fun p hp => (hg (f p) (hUV hp)).comp (hf p hp)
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
theorem IsConformalEquivalence.bijOn
    {f : Sphere → Sphere} {U V : Set Sphere} (hf : IsConformalEquivalence f U V) :
    BijOn f U V := by
  obtain ⟨_, hmap, g, _, hgmap, hleft, hright⟩ := hf
  refine ⟨hmap, ?_, ?_⟩
  · intro x hx y hy hxy
    calc
      x = g (f x) := (hleft x hx).symm
      _ = g (f y) := congrArg g hxy
      _ = y := hleft y hy
  · intro y hy
    exact ⟨g y, hgmap hy, hright y hy⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
namespace S_arxiv_2603_15098
def IsComplementaryComponent (G K : Set Sphere) : Prop :=
  ∃ p ∈ Gᶜ, K = connectedComponentIn Gᶜ p
theorem IsComplementaryComponent.nonempty {G K : Set Sphere}
    (h : IsComplementaryComponent G K) : K.Nonempty := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p, mem_connectedComponentIn hp⟩
end S_arxiv_2603_15098
end OMA
end
section
namespace OMA
open Set Filter
open scoped Topology Manifold ContDiff
noncomputable section
namespace S_arxiv_2603_15098.FiniteTransfer
theorem contDiff_collar_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f χ : E → ℝ} {n : ℕ∞} (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (hχ : ContDiff ℝ n χ)
    (hzero : ∀ᶠ x in 𝓝ˢ Uᶜ, χ x = 0) (c : ℝ) :
    ContDiff ℝ n (fun x => c + χ x * (f x - c)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact contDiffAt_const.add
      (hχ.contDiffAt.mul ((hf.contDiffAt (hU.mem_nhds hx)).sub contDiffAt_const))
  · have heq : (fun y => c + χ y * (f y - c)) =ᶠ[𝓝 x] (fun _ => c) := by
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq heq
theorem exists_smooth_collar_extension {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U A : Set E} (hU : IsOpen U) (hA : IsClosed A) (hAU : A ⊆ U)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (c : ℝ) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝ˢ A] f ∧ ∀ x ∉ U, F x = c := by
  have hd : Disjoint Uᶜ A := Set.disjoint_left.mpr (fun x hx hxa => hx (hAU hxa))
  obtain ⟨χ, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, E)) hU.isClosed_compl hA hd (n := (⊤ : ℕ∞))
  have hχ : ContDiff ℝ ∞ (χ : E → ℝ) := contMDiff_iff_contDiff.mp χ.contMDiff
  refine ⟨fun x => c + χ x * (f x - c), contDiff_collar_cutoff hU hf hχ hzero c, ?_, ?_⟩
  · filter_upwards [hone] with x hx
    simp [hx]
  · intro x hx
    change c + χ x * (f x - c) = c
    rw [hzero.self_of_nhdsSet x hx]
    ring
end S_arxiv_2603_15098.FiniteTransfer
end
end OMA
end
section
namespace OMA
open Set Function
noncomputable section
namespace S_arxiv_2603_15098
theorem complexCovector_apply (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  calc
    L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg L hz
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098.FiniteTransfer
def normalizedArgument (z : ℂ) : UnitAddCircle :=
  AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z : Real.Angle)
end S_arxiv_2603_15098.FiniteTransfer
end
end OMA
end
section
namespace OMA
open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff
namespace S_arxiv_2603_15098
def PlanarSchoenflies : Prop :=
  ∀ γ : Circle → ℂ, Continuous γ → Injective γ →
    ∃ H : ℂ ≃ₜ ℂ, ∀ z : Circle, H (z : ℂ) = γ z
end S_arxiv_2603_15098
end OMA
end
section
namespace OMA
open Set Filter Function
open scoped Topology
namespace S_arxiv_2603_15098
def jordanInterior (H : ℂ ≃ₜ ℂ) : Set ℂ := H '' Metric.ball (0 : ℂ) 1
theorem jordanInterior_isOpen (H : ℂ ≃ₜ ℂ) : IsOpen (jordanInterior H) :=
  H.isOpenMap _ Metric.isOpen_ball
theorem closure_jordanInterior (H : ℂ ≃ₜ ℂ) :
    closure (jordanInterior H) = H '' Metric.closedBall (0 : ℂ) 1 := by
  rw [jordanInterior, ← H.image_closure, closure_ball _ one_ne_zero]
theorem isCompact_closure_jordanInterior (H : ℂ ≃ₜ ℂ) :
    IsCompact (closure (jordanInterior H)) := by
  rw [closure_jordanInterior]
  exact (isCompact_closedBall (0 : ℂ) 1).image H.continuous
theorem interior_closure_jordanInterior (H : ℂ ≃ₜ ℂ) :
    interior (closure (jordanInterior H)) = jordanInterior H := by
  rw [closure_jordanInterior, ← H.image_interior, interior_closedBall _ one_ne_zero]
  rfl
theorem frontier_jordanInterior (H : ℂ ≃ₜ ℂ) :
    frontier (jordanInterior H) = H '' Metric.sphere (0 : ℂ) 1 := by
  rw [jordanInterior, ← H.image_frontier, frontier_ball _ one_ne_zero]
theorem isConnected_jordanInterior (H : ℂ ≃ₜ ℂ) : IsConnected (jordanInterior H) :=
  (Metric.isConnected_ball zero_lt_one).image H H.continuous.continuousOn
private theorem planar_unit_sphere_connected : IsConnected (Metric.sphere (0 : ℂ) 1) :=
  isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one
theorem isConnected_frontier_jordanInterior (H : ℂ ≃ₜ ℂ) :
    IsConnected (frontier (jordanInterior H)) := by
  rw [frontier_jordanInterior]
  exact planar_unit_sphere_connected.image H H.continuous.continuousOn
private theorem planar_unit_exterior_connected :
    IsConnected (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  let g : ℂ × ℝ → ℂ := fun p => p.2 • p.1
  have hg : Continuous g := continuous_snd.smul continuous_fst
  have heq : g '' (Metric.sphere (0 : ℂ) 1 ×ˢ Ioi (1 : ℝ)) =
      (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨w, r⟩, ⟨hw, hr⟩, rfl⟩
      have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
      have hr0 : 0 < r := zero_lt_one.trans hr
      simpa [g, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hw'] using hr
    · intro hz
      have hz' : 1 < ‖z‖ := by simpa using hz
      have hn : ‖z‖ ≠ 0 := (zero_lt_one.trans hz').ne'
      refine ⟨(‖z‖⁻¹ • z, ‖z‖), ⟨?_, hz'⟩, ?_⟩
      · apply mem_sphere_zero_iff_norm.mpr
        simp [hn]
      · simp [g, hn]
  rw [← heq]
  exact (planar_unit_sphere_connected.prod isConnected_Ioi).image g hg.continuousOn
theorem isConnected_exterior_jordanInterior (H : ℂ ≃ₜ ℂ) :
    IsConnected (closure (jordanInterior H))ᶜ := by
  rw [closure_jordanInterior, ← H.image_compl]
  exact planar_unit_exterior_connected.image H H.continuous.continuousOn
private theorem subset_inside_or_exterior {S U : Set ℂ} (hU : IsOpen U)
    (hS : IsPreconnected S) (hdisj : Disjoint S (frontier U)) :
    S ⊆ U ∨ S ⊆ (closure U)ᶜ := by
  apply hS.subset_or_subset hU isClosed_closure.isOpen_compl
  · exact Set.disjoint_left.mpr (fun z hz hz' => hz' (subset_closure hz))
  · intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · right
      intro hzcl
      apply Set.disjoint_left.mp hdisj hz
      rw [frontier, hU.interior_eq]
      exact ⟨hzcl, hzU⟩
private theorem exterior_not_bounded {U : Set ℂ} (hU : Bornology.IsBounded U) :
    ¬ Bornology.IsBounded Uᶜ := by
  intro hUc
  apply NormedSpace.unbounded_univ ℝ ℂ
  simpa only [union_compl_self] using hU.union hUc
private theorem closed_fill_subset_of_frontier_subset {U V : Set ℂ}
    (hU : IsOpen U) (_hV : IsOpen V)
    (hVregular : interior (closure V) = V)
    (hUcompact : IsCompact (closure U)) (hVcompact : IsCompact (closure V))
    (hVexterior : IsPreconnected (closure V)ᶜ)
    (hfront : frontier U ⊆ V) : closure U ⊆ V := by
  have hdisj : Disjoint (closure V)ᶜ (frontier U) :=
    Set.disjoint_left.mpr (fun z hz hz' => hz (subset_closure (hfront hz')))
  have hext : (closure V)ᶜ ⊆ (closure U)ᶜ := by
    rcases subset_inside_or_exterior hU hVexterior hdisj with h | h
    · exact False.elim (exterior_not_bounded hVcompact.isBounded
        ((hUcompact.isBounded.subset subset_closure).subset h))
    · exact h
  have hcl : closure U ⊆ closure V := compl_subset_compl.mp hext
  have hUV : U ⊆ V := by
    calc
      U = interior U := hU.interior_eq.symm
      _ ⊆ interior (closure V) := interior_mono (subset_closure.trans hcl)
      _ = V := hVregular
  rw [closure_eq_self_union_frontier]
  exact union_subset hUV hfront
private theorem disjoint_or_nested_closed_fills {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hVregular : interior (closure V) = V)
    (hUcompact : IsCompact (closure U)) (hVcompact : IsCompact (closure V))
    (hUfront : IsPreconnected (frontier U)) (hVconn : IsPreconnected V)
    (hVext : IsPreconnected (closure V)ᶜ)
    (hdisj : Disjoint (frontier U) (frontier V)) :
    Disjoint (closure U) (closure V) ∨ closure U ⊆ V ∨ closure V ⊆ U := by
  rcases subset_inside_or_exterior hV hUfront hdisj with hfront | hfront
  · exact Or.inr (Or.inl (closed_fill_subset_of_frontier_subset hU hV hVregular
      hUcompact hVcompact hVext hfront))
  · have hd : Disjoint V (frontier U) := Set.disjoint_left.mpr (fun z hz hz' =>
      hfront hz' (subset_closure hz))
    rcases subset_inside_or_exterior hU hVconn hd with hVU | hVout
    · right; right
      intro z hz
      have hzclU := closure_mono hVU hz
      by_contra hzU
      have hzfront : z ∈ frontier U := by
        rw [frontier, hU.interior_eq]
        exact ⟨hzclU, hzU⟩
      exact hfront hzfront hz
    · left
      have hVclout : closure V ⊆ Uᶜ := by
        apply closure_minimal _ hU.isClosed_compl
        intro z hz hzU
        exact hVout hz (subset_closure hzU)
      apply Set.disjoint_left.mpr
      intro z hzU hzV
      have hnotU := hVclout hzV
      have hzfront : z ∈ frontier U := by
        rw [frontier, hU.interior_eq]
        exact ⟨hzU, hnotU⟩
      exact hfront hzfront hzV
theorem disjoint_or_nested_jordanInteriors (H K : ℂ ≃ₜ ℂ)
    (hdisj : Disjoint (frontier (jordanInterior H)) (frontier (jordanInterior K))) :
    Disjoint (closure (jordanInterior H)) (closure (jordanInterior K)) ∨
      closure (jordanInterior H) ⊆ jordanInterior K ∨
      closure (jordanInterior K) ⊆ jordanInterior H :=
  disjoint_or_nested_closed_fills (jordanInterior_isOpen H) (jordanInterior_isOpen K)
    (interior_closure_jordanInterior K) (isCompact_closure_jordanInterior H)
    (isCompact_closure_jordanInterior K) (isConnected_frontier_jordanInterior H).isPreconnected
    (isConnected_jordanInterior K).isPreconnected
    (isConnected_exterior_jordanInterior K).isPreconnected hdisj
theorem frontier_jordanInterior_eq_circle_range (H : ℂ ≃ₜ ℂ) (γ : Circle → ℂ)
    (hH : ∀ z : Circle, H (z : ℂ) = γ z) :
    frontier (jordanInterior H) = range γ := by
  rw [frontier_jordanInterior]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, (hH ⟨z, hz⟩).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, z.property, hH z⟩
end S_arxiv_2603_15098
end OMA
end
section
namespace OMA
open Set Filter Function Metric
open scoped Topology
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
theorem isPreconnected_compl_finite_open_disks
    {X I : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Finite I]
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hfront : ∀ i, IsPreconnected (frontier (U i)))
    (hdisj : Pairwise (Disjoint on fun i => closure (U i))) :
    IsPreconnected (⋃ i, U i)ᶜ := by
  classical
  let C : Set X := (⋃ i, U i)ᶜ
  have hC : IsClosed C := (isOpen_iUnion hU).isClosed_compl
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hC).mpr
  intro A B hA hB hcover hAB
  let A₀ := A ∩ C
  let B₀ := B ∩ C
  have hfrontC (i : I) : frontier (U i) ⊆ C := by
    intro x hx hxU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxU
    by_cases hij : i = j
    · subst j
      rw [(hU i).frontier_eq] at hx
      exact hx.2 hj
    · exact Set.disjoint_left.mp (hdisj hij) (frontier_subset_closure hx)
        (subset_closure hj)
  have hchoice (i : I) : frontier (U i) ⊆ A₀ ∨ frontier (U i) ⊆ B₀ := by
    apply (isPreconnected_iff_subset_of_disjoint_closed.mp (hfront i)) A₀ B₀
      (hA.inter hC) (hB.inter hC)
    · intro x hx
      exact (hcover (hfrontC i hx)).imp (fun h => ⟨h, hfrontC i hx⟩)
        (fun h => ⟨h, hfrontC i hx⟩)
    · apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨_, hxA, hxB⟩
      exact Set.disjoint_left.mp hAB hxA.1 hxB.1
  let P : Set I := {i | frontier (U i) ⊆ A₀}
  have hBfront (i : I) (hi : i ∉ P) : frontier (U i) ⊆ B₀ :=
    (hchoice i).resolve_left hi
  let A' := A₀ ∪ ⋃ i ∈ P, closure (U i)
  let B' := B₀ ∪ ⋃ i ∈ Pᶜ, closure (U i)
  have hA' : IsClosed A' := (hA.inter hC).union
    (P.toFinite.isClosed_biUnion (fun _ _ => isClosed_closure))
  have hB' : IsClosed B' := (hB.inter hC).union
    (Pᶜ.toFinite.isClosed_biUnion (fun _ _ => isClosed_closure))
  have hclC (i : I) : closure (U i) ∩ C ⊆ frontier (U i) := by
    intro x hx
    rw [frontier, (hU i).interior_eq]
    exact ⟨hx.1, fun hxU => hx.2 (mem_iUnion.mpr ⟨i, hxU⟩)⟩
  have hA'B' : Disjoint A' B' := by
    apply Set.disjoint_left.mpr
    intro x hxA hxB
    rcases hxA with hxA | hxA <;> rcases hxB with hxB | hxB
    · exact Set.disjoint_left.mp hAB hxA.1 hxB.1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxB
      exact Set.disjoint_left.mp hAB hxA.1 (hBfront i hi (hclC i ⟨hxi, hxA.2⟩)).1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxA
      exact Set.disjoint_left.mp hAB (hi (hclC i ⟨hxi, hxB.2⟩)).1 hxB.1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxA
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxB
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      exact Set.disjoint_left.mp (hdisj hij) hxi hxj
  have htotal : (univ : Set X) ⊆ A' ∪ B' := by
    intro x _
    by_cases hx : x ∈ C
    · exact (hcover hx).imp (fun h => Or.inl ⟨h, hx⟩) (fun h => Or.inl ⟨h, hx⟩)
    · have hxU : x ∈ ⋃ i, U i := by simpa only [C, mem_compl_iff, not_not] using hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      by_cases hiP : i ∈ P
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, hiP, subset_closure hi⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨i, hiP, subset_closure hi⟩))
  have hside := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
    isPreconnected_univ A' B' hA' hB' htotal hA'B'
  rcases hside with hside | hside
  · left
    intro x hx
    rcases hside (mem_univ x) with hxA | hxA
    · exact hxA.1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxA
      exact (hi (hclC i ⟨hxi, hx⟩)).1
  · right
    intro x hx
    rcases hside (mem_univ x) with hxB | hxB
    · exact hxB.1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxB
      exact (hBfront i hi (hclC i ⟨hxi, hx⟩)).1
theorem exists_disjoint_jordan_enlargements
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    (O : I → Set ℂ) (hO : ∀ i, IsOpen (O i))
    (hsub : ∀ i, closure (jordanInterior (H i)) ⊆ O i) :
    ∃ r : I → ℝ, (∀ i, 1 < r i) ∧
      (∀ i, H i '' closedBall (0 : ℂ) (r i) ⊆ O i) ∧
      Pairwise (Disjoint on fun i => H i '' closedBall (0 : ℂ) (r i)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hn : Pairwise (Disjoint on fun i => 𝓝ˢ (closure (jordanInterior (H i)))) := by
    intro i j hij
    exact disjoint_nhdsSet_nhdsSet isClosed_closure isClosed_closure (hdisj hij)
  obtain ⟨V, hV, hVdisj⟩ := hn.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet (closure (jordanInterior (H i))))
  have hex (i : I) : ∃ r : ℝ, 1 < r ∧
      H i '' closedBall (0 : ℂ) r ⊆ V i ∩ O i := by
    have hopen : IsOpen ((H i) ⁻¹' (V i ∩ O i)) :=
      ((hV i).1.inter (hO i)).preimage (H i).continuous
    have hcontain : closedBall (0 : ℂ) 1 ⊆ (H i) ⁻¹' (V i ∩ O i) := by
      intro x hx
      have hx' : H i x ∈ closure (jordanInterior (H i)) := by
        rw [closure_jordanInterior]
        exact mem_image_of_mem _ hx
      exact ⟨(hV i).2 hx', hsub i hx'⟩
    obtain ⟨δ, hδ, hδsub⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hopen hcontain
    refine ⟨δ + 1, by linarith, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    apply hδsub
    simpa only [cthickening_closedBall hδ.le zero_le_one] using hx
  choose r hr hrsub using hex
  refine ⟨r, hr, fun i x hx => (hrsub i hx).2, ?_⟩
  intro i j hij
  exact (hVdisj hij).mono (fun x hx => (hrsub i hx).1)
    (fun x hx => (hrsub j hx).1)
set_option maxHeartbeats 480000 in
theorem isPreconnected_exterior_finite_jordanInteriors
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) :
    IsPreconnected (⋃ i, closure (jordanInterior (H i)))ᶜ := by
  classical
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let O : Set ℂ := ({x, y} : Set ℂ)ᶜ
  have hO : IsOpen O := ((Set.finite_singleton y).insert x).isClosed.isOpen_compl
  have hsub (i : I) : closure (jordanInterior (H i)) ⊆ O := by
    intro z hz hzxy
    rcases hzxy with rfl | hzxy
    · exact hx (mem_iUnion.mpr ⟨i, hz⟩)
    · have hzy : z = y := mem_singleton_iff.mp hzxy
      subst z
      exact hy (mem_iUnion.mpr ⟨i, hz⟩)
  obtain ⟨r, hr, hrsub, hrdisj⟩ :=
    exists_disjoint_jordan_enlargements H hdisj (fun _ => O) (fun _ => hO) hsub
  let U : I → Set ℂ := fun i => H i '' ball (0 : ℂ) (r i)
  have hUopen (i : I) : IsOpen (U i) := (H i).isOpenMap _ isOpen_ball
  have hUcl (i : I) : closure (U i) = H i '' closedBall (0 : ℂ) (r i) := by
    change closure (H i '' ball (0 : ℂ) (r i)) = _
    rw [← (H i).image_closure, closure_ball _ (by linarith [hr i])]
  have hUfront (i : I) : IsPreconnected (frontier (U i)) := by
    change IsPreconnected (frontier (H i '' ball (0 : ℂ) (r i)))
    rw [← (H i).image_frontier, frontier_ball _ (by linarith [hr i])]
    exact ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num)
      (0 : ℂ) (by linarith [hr i])).image (H i) (H i).continuous.continuousOn).isPreconnected
  have hUd : Pairwise (Disjoint on fun i => closure (U i)) := by
    intro i j hij
    simpa only [hUcl] using hrdisj hij
  refine ⟨(⋃ i, U i)ᶜ, ?_, ?_, ?_,
    isPreconnected_compl_finite_open_disks U hUopen hUfront hUd⟩
  · intro z hz hzcl
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzcl
    rw [closure_jordanInterior] at hi
    obtain ⟨w, hw, rfl⟩ := hi
    apply hz
    exact mem_iUnion.mpr ⟨i, w, (closedBall_subset_ball (hr i)) hw, rfl⟩
  · intro hxU
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    have hxO := hrsub i (hUcl i ▸ subset_closure hi)
    exact hxO (by simp)
  · intro hyU
    obtain ⟨i, hi⟩ := mem_iUnion.mp hyU
    have hyO := hrsub i (hUcl i ▸ subset_closure hi)
    exact hyO (by simp)
theorem open_subset_finite_jordan_fills_of_frontier_subset
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    {U : Set ℂ} (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (hfront : frontier U ⊆ ⋃ i, closure (jordanInterior (H i))) :
    U ⊆ ⋃ i, closure (jordanInterior (H i)) := by
  let K : Set ℂ := ⋃ i, closure (jordanInterior (H i))
  have hKbdd : Bornology.IsBounded K :=
    (isCompact_iUnion (fun i => isCompact_closure_jordanInterior (H i))).isBounded
  have hS := isPreconnected_exterior_finite_jordanInteriors H hdisj
  have hsplit : Kᶜ ⊆ U ∨ Kᶜ ⊆ (closure U)ᶜ := by
    apply hS.subset_or_subset hU isClosed_closure.isOpen_compl
    · exact Set.disjoint_left.mpr (fun z hz hz' => hz' (subset_closure hz))
    · intro z hz
      by_cases hzU : z ∈ U
      · exact Or.inl hzU
      · right
        intro hzcl
        have hzfront : z ∈ frontier U := by
          rw [hU.frontier_eq]
          exact ⟨hzcl, hzU⟩
        exact hz (hfront hzfront)
  rcases hsplit with hin | hout
  · have hbad := hKbdd.union (hUbdd.subset hin)
    rw [union_compl_self] at hbad
    exact (NormedSpace.unbounded_univ ℝ ℂ hbad).elim
  · intro z hzU
    by_contra hzK
    exact hout hzK (subset_closure hzU)
theorem open_subset_finite_jordanInteriors_of_frontier_subset
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    {U : Set ℂ} (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (hcover : frontier U ⊆ ⋃ i, closure (jordanInterior (H i)))
    (hselected : ∀ i, frontier (jordanInterior (H i)) ⊆ frontier U) :
    U ⊆ ⋃ i, jordanInterior (H i) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp
    (open_subset_finite_jordan_fills_of_frontier_subset H hdisj hU hUbdd hcover hx)
  refine mem_iUnion.mpr ⟨i, ?_⟩
  by_contra hxi
  have hxfront : x ∈ frontier (jordanInterior (H i)) := by
    rw [(jordanInterior_isOpen (H i)).frontier_eq]
    exact ⟨hi, hxi⟩
  have hxf := hselected i hxfront
  rw [hU.frontier_eq] at hxf
  exact hxf.2 hx
end S_arxiv_2603_15098
end OMA
end
section
namespace OMA
open Set Filter Function Metric
open scoped Topology OnePoint
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
private theorem puncture_subset_of_boundary_color
    {X : Type*} [TopologicalSpace X] [T1Space X]
    {S A B U : Set X} {p : X} (hp : p ∉ S)
    (hconn : IsPreconnected (insert p S))
    (hA : IsClosed A) (hB : IsClosed B) (hcover : S ⊆ A ∪ B)
    (hAB : S ∩ (A ∩ B) = ∅) (hU : U ∈ 𝓝 p)
    (hcolor : U \ {p} ⊆ A) : S ⊆ A := by
  have hpB : p ∉ closure (S ∩ B) := by
    intro h
    obtain ⟨z, hzU, hzS, hzB⟩ := mem_closure_iff_nhds.mp h U hU
    have hzp : z ≠ p := fun heq => hp (heq ▸ hzS)
    have hzA := hcolor ⟨hzU, by simpa using hzp⟩
    have hbad : z ∈ S ∩ (A ∩ B) := ⟨hzS, hzA, hzB⟩
    simp only [hAB, mem_empty_iff_false] at hbad
  let A' := closure (S ∩ A) ∪ {p}
  let B' := closure (S ∩ B)
  have hcov : insert p S ⊆ A' ∪ B' := by
    intro z hz
    rcases hz with rfl | hz
    · exact Or.inl (Or.inr rfl)
    · rcases hcover hz with hzA | hzB
      · exact Or.inl (Or.inl (subset_closure ⟨hz, hzA⟩))
      · exact Or.inr (subset_closure ⟨hz, hzB⟩)
  have hdisj : insert p S ∩ (A' ∩ B') = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, hzA, hzB⟩
    rcases hz with rfl | hz
    · exact hpB hzB
    · have hzA' : z ∈ A := by
        rcases hzA with hzA | hzA
        · exact closure_minimal inter_subset_right hA hzA
        · exact (hp (mem_singleton_iff.mp hzA ▸ hz)).elim
      have hzB' : z ∈ B := closure_minimal inter_subset_right hB hzB
      have hbad : z ∈ S ∩ (A ∩ B) := ⟨hz, hzA', hzB'⟩
      simp only [hAB, mem_empty_iff_false] at hbad
  have hside := (isPreconnected_iff_subset_of_disjoint_closed.mp hconn) A' B'
    (isClosed_closure.union isClosed_singleton) isClosed_closure hcov hdisj
  rcases hside with hside | hside
  · intro z hz
    rcases hside (Or.inr hz) with hzA | hzA
    · exact closure_minimal inter_subset_right hA hzA
    · exact (hp (mem_singleton_iff.mp hzA ▸ hz)).elim
  · exact (hpB (hside (Or.inl rfl))).elim
theorem isPreconnected_puncture_of_connected_neighborhood
    {X : Type*} [TopologicalSpace X] [T1Space X]
    {S U : Set X} {p : X} (hp : p ∉ S)
    (hconn : IsPreconnected (insert p S)) (hU : U ∈ 𝓝 p)
    (hUS : U \ {p} ⊆ S) (hpuncture : IsPreconnected (U \ {p})) :
    IsPreconnected S := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr
  intro A B hA hB hcover hAB
  have hchoice := (isPreconnected_iff_subset_of_disjoint_closed.mp hpuncture)
    A B hA hB (hUS.trans hcover) (by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, hzA, hzB⟩
      have hbad : z ∈ S ∩ (A ∩ B) := ⟨hUS hz, hzA, hzB⟩
      simp only [hAB, mem_empty_iff_false] at hbad)
  rcases hchoice with hchoice | hchoice
  · exact Or.inl (puncture_subset_of_boundary_color hp hconn hA hB hcover hAB hU hchoice)
  · right
    apply puncture_subset_of_boundary_color hp hconn hB hA
      (by simpa only [union_comm] using hcover) _ hU hchoice
    simpa only [inter_comm A B] using hAB
theorem isConnected_complex_exterior_closedBall {R : ℝ} (hR : 0 ≤ R) :
    IsConnected (closedBall (0 : ℂ) R)ᶜ := by
  let g : ℂ × ℝ → ℂ := fun p => p.2 • p.1
  have hg : Continuous g := continuous_snd.smul continuous_fst
  have heq : g '' (sphere (0 : ℂ) 1 ×ˢ Ioi R) = (closedBall (0 : ℂ) R)ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨w, r⟩, ⟨hw, hr⟩, rfl⟩
      have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
      have hr0 : 0 < r := hR.trans_lt hr
      simpa [g, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hw'] using hr
    · intro hz
      have hz' : R < ‖z‖ := by simpa using hz
      have hn : ‖z‖ ≠ 0 := (hR.trans_lt hz').ne'
      refine ⟨(‖z‖⁻¹ • z, ‖z‖), ⟨?_, hz'⟩, ?_⟩
      · apply mem_sphere_zero_iff_norm.mpr
        simp [hn]
      · simp [g, hn]
  rw [← heq]
  exact ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num)
    (0 : ℂ) zero_le_one).prod isConnected_Ioi).image g hg.continuousOn
set_option maxHeartbeats 480000 in
theorem finite_part_connected_unbounded {K : Set Sphere}
    (hK : IsPreconnected K) (hinfty : ∞ ∈ interior K) :
    IsPreconnected (((↑) : ℂ → Sphere) ⁻¹' K) ∧
      ¬ Bornology.IsBounded (((↑) : ℂ → Sphere) ⁻¹' K) := by
  have hsmall := (OnePoint.isOpen_iff_of_mem hinfty).mp isOpen_interior
  obtain ⟨R, hR, hbound⟩ := hsmall.2.isBounded.exists_pos_norm_lt
  let E : Set ℂ := (closedBall (0 : ℂ) R)ᶜ
  let U : Set Sphere := (((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) R)ᶜ
  have hUopen : IsOpen U :=
    (OnePoint.isClosed_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).isOpen_compl
  have hinftyU : (∞ : Sphere) ∈ U := OnePoint.infty_notMem_image_coe
  have hUeq : U \ {∞} = ((↑) : ℂ → Sphere) '' E := by
    ext p
    cases p using OnePoint.rec with
    | infty => simp [U]
    | coe z => simp [U, E, OnePoint.coe_injective.mem_set_image]
  have hEs : E ⊆ ((↑) : ℂ → Sphere) ⁻¹' K := by
    intro z hz
    by_contra hzK
    have hzsmall : z ∈ (((↑) : ℂ → Sphere) ⁻¹' interior K)ᶜ := by
      intro h
      apply hzK
      change (z : Sphere) ∈ K
      exact interior_subset h
    have hn : R < ‖z‖ := by simpa [E] using hz
    exact (not_lt_of_ge (hbound z hzsmall).le) hn
  have hpuncture : IsPreconnected (U \ {∞}) := by
    rw [hUeq]
    exact (isConnected_complex_exterior_closedBall hR.le).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn
  have hset : insert (∞ : Sphere) (K \ {∞}) = K := by
    rw [insert_sdiff_singleton, insert_eq_of_mem (interior_subset hinfty)]
  have hfinite : IsPreconnected (K \ {∞}) := by
    apply isPreconnected_puncture_of_connected_neighborhood
      (by simp) (hset.symm ▸ hK) (hUopen.mem_nhds hinftyU) _ hpuncture
    rw [hUeq]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hEs hz, by simp⟩
  have himage : ((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' K) = K \ {∞} := by
    ext p
    cases p using OnePoint.rec with
    | infty => simp
    | coe z => simp [OnePoint.coe_injective.mem_set_image]
  refine ⟨OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image.mp
    (himage.symm ▸ hfinite), ?_⟩
  intro hb
  have hball : Bornology.IsBounded (closedBall (0 : ℂ) R) := isBounded_closedBall
  have htotal := hball.union (hb.subset hEs)
  rw [union_compl_self] at htotal
  exact NormedSpace.unbounded_univ ℝ ℂ htotal
end S_arxiv_2603_15098
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology
namespace S_arxiv_2603_15098
theorem closure_sphere_image_jordanInterior (H : ℂ ≃ₜ ℂ) :
    closure (((↑) : ℂ → Sphere) '' jordanInterior H) =
      ((↑) : ℂ → Sphere) '' closure (jordanInterior H) := by
  apply Set.Subset.antisymm
  · apply closure_minimal (image_mono subset_closure)
    exact OnePoint.isClosed_image_coe.mpr
      ⟨isClosed_closure, isCompact_closure_jordanInterior H⟩
  · exact image_closure_subset_closure_image OnePoint.continuous_coe
end S_arxiv_2603_15098
end OMA
end
section
namespace OMA
open Set Metric MeasureTheory
open scoped ENNReal
namespace S_arxiv_2603_15098
noncomputable def roundSphereEquiv :
    Sphere ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)
noncomputable abbrev sphereMetric : MetricSpace Sphere :=
  roundSphereEquiv.isEmbedding.comapMetricSpace roundSphereEquiv
local instance : MetricSpace Sphere := sphereMetric
noncomputable abbrev sphereBorel : MeasurableSpace Sphere := borel Sphere
local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
end S_arxiv_2603_15098
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
theorem connectedComponentIn_finite_disjoint_closed
    {X I : Type*} [TopologicalSpace X] [Finite I]
    (C : I → Set X) (hC : ∀ i, IsClosed (C i))
    (hconn : ∀ i, IsPreconnected (C i)) (hdisj : Pairwise (Disjoint on C))
    {i : I} {p : X} (hp : p ∈ C i) :
    connectedComponentIn (⋃ j, C j) p = C i := by
  classical
  let R : Set X := ⋃ j : {j : I // j ≠ i}, C j
  have hR : IsClosed R := isClosed_iUnion_of_finite (fun j => hC j)
  have hCR : Disjoint (C i) R := by
    apply Set.disjoint_left.mpr
    intro x hx hxR
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxR
    exact Set.disjoint_left.mp (hdisj j.property.symm) hx hj
  have hcover : (⋃ j, C j) ⊆ C i ∪ R := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  have hsub : connectedComponentIn (⋃ j, C j) p ⊆ C i := by
    have hs := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_connectedComponentIn (F := ⋃ j, C j) (x := p))
      (C i) R (hC i) hR ((connectedComponentIn_subset _ _).trans hcover)
      (by rw [hCR.inter_eq, inter_empty])
    rcases hs with h | h
    · exact h
    · exact fun x hx => (Set.disjoint_left.mp hCR hp
        (h (mem_connectedComponentIn (mem_iUnion.mpr ⟨i, hp⟩)))).elim
  exact hsub.antisymm ((hconn i).subset_connectedComponentIn hp (subset_iUnion C i))
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098.FiniteTransfer
def closedTerminalCap (H : ℂ ≃ₜ ℂ) : Set Sphere :=
  ((↑) : ℂ → Sphere) '' closure (jordanInterior H)
def openCompletedRegion {I : Type*} (H : I → ℂ ≃ₜ ℂ) : Set Sphere :=
  (⋃ i, closedTerminalCap (H i))ᶜ
theorem isCompact_closedTerminalCap (H : ℂ ≃ₜ ℂ) : IsCompact (closedTerminalCap H) :=
  (isCompact_closure_jordanInterior H).image OnePoint.continuous_coe
theorem nontrivial_closedTerminalCap (H : ℂ ≃ₜ ℂ) : (closedTerminalCap H).Nontrivial := by
  have hzero : H 0 ∈ closure (jordanInterior H) := by
    rw [closure_jordanInterior]
    exact ⟨0, by simp, rfl⟩
  have hone : H 1 ∈ closure (jordanInterior H) := by
    rw [closure_jordanInterior]
    exact ⟨1, by simp, rfl⟩
  refine ⟨(H 0 : ℂ), ⟨H 0, hzero, rfl⟩, (H 1 : ℂ), ⟨H 1, hone, rfl⟩, ?_⟩
  intro heq
  exact zero_ne_one (H.injective (OnePoint.coe_injective heq))
theorem disjoint_closedTerminalCaps {I : Type*} (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) :
    Pairwise (Disjoint on fun i => closedTerminalCap (H i)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro p ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  have hyx : y = x := OnePoint.coe_injective heq
  exact Set.disjoint_left.mp (hdisj hij) hx (hyx ▸ hy)
theorem isOpen_openCompletedRegion {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ) :
    IsOpen (openCompletedRegion H) :=
  (isClosed_iUnion_of_finite fun i => (isCompact_closedTerminalCap (H i)).isClosed).isOpen_compl
theorem isConnected_openCompletedRegion {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) :
    IsConnected (openCompletedRegion H) := by
  let S : Set ℂ := (⋃ i, closure (jordanInterior (H i)))ᶜ
  have hS : IsPreconnected S := isPreconnected_exterior_finite_jordanInteriors H hdisj
  have hinf : (∞ : Sphere) ∈ closure (((↑) : ℂ → Sphere) '' S) := by
    have hmem : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ∈ S := by
      rw [coclosedCompact_eq_cocompact]
      exact (isCompact_iUnion fun i => isCompact_closure_jordanInterior (H i)).compl_mem_cocompact
    exact mem_closure_of_tendsto OnePoint.tendsto_coe_infty
      (hmem.mono fun z hz => ⟨z, hz, rfl⟩)
  have hsub : ((↑) : ℂ → Sphere) '' S ⊆ openCompletedRegion H := by
    rintro _ ⟨z, hz, rfl⟩ hb
    obtain ⟨i, x, hx, heq⟩ := mem_iUnion.mp hb
    have hxz : x = z := OnePoint.coe_injective heq
    exact hz (mem_iUnion.mpr ⟨i, hxz ▸ hx⟩)
  have hupper : openCompletedRegion H ⊆ closure (((↑) : ℂ → Sphere) '' S) := by
    intro p hp
    cases p using OnePoint.rec with
    | infty => exact hinf
    | coe z =>
      apply subset_closure
      refine ⟨z, ?_, rfl⟩
      intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact hp (mem_iUnion.mpr ⟨i, z, hi, rfl⟩)
  refine ⟨⟨∞, ?_⟩, (hS.image _ OnePoint.continuous_coe.continuousOn).subset_closure hsub hupper⟩
  intro hb
  obtain ⟨i, z, _, heq⟩ := mem_iUnion.mp hb
  exact OnePoint.coe_ne_infty z heq
end S_arxiv_2603_15098.FiniteTransfer
end
end OMA
end
section
namespace OMA
namespace S_arxiv_2603_15098
open Set Function
open FiniteTransfer
def FiniteJordanModelUniformization : Prop :=
  ∀ (n : ℕ) (H : Fin n → ℂ ≃ₜ ℂ),
    Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) →
    ∀ e : Sphere ≃ₜ Sphere, ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f (e '' openCompletedRegion H) V
namespace FiniteTransfer
end FiniteTransfer
end S_arxiv_2603_15098
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
section
section
section
noncomputable section
noncomputable section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace CannonBeltrami
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
lemma memLp_multiply (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (f : Lp ℂ 2 ν) :
    MemLp (fun x => m x*f x) 2 ν := by
  apply (Lp.memLp f).of_le_mul (c:=k) (hm.mul (Lp.memLp f).aestronglyMeasurable)
  filter_upwards [hb] with x hx
  change ‖m x*f x‖ ≤ k*‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
def multiplyLp (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (f : Lp ℂ 2 ν) : Lp ℂ 2 ν :=
  (memLp_multiply m hm hb f).toLp
lemma multiplyLp_ae (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (f : Lp ℂ 2 ν) :
    multiplyLp m hm hb f =ᵐ[ν] fun x => m x*f x :=
  MemLp.coeFn_toLp _
lemma multiplyLp_add (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (f g : Lp ℂ 2 ν) :
    multiplyLp m hm hb (f+g)=multiplyLp m hm hb f+multiplyLp m hm hb g := by
  apply Lp.ext
  filter_upwards [multiplyLp_ae m hm hb (f+g),multiplyLp_ae m hm hb f,
    multiplyLp_ae m hm hb g,Lp.coeFn_add f g,
    Lp.coeFn_add (multiplyLp m hm hb f) (multiplyLp m hm hb g)] with x h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5
  rw [h1,h5,h2,h3,h4,mul_add]
lemma multiplyLp_smul (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (c : ℂ) (f : Lp ℂ 2 ν) :
    multiplyLp m hm hb (c • f)=c • multiplyLp m hm hb f := by
  apply Lp.ext
  filter_upwards [multiplyLp_ae m hm hb (c • f),multiplyLp_ae m hm hb f,
    Lp.coeFn_smul c f,Lp.coeFn_smul c (multiplyLp m hm hb f)] with x h1 h2 h3 h4
  simp only [Pi.smul_apply,smul_eq_mul] at h3 h4
  rw [h1,h4,h2,h3]
  exact mul_left_comm _ _ _
lemma norm_multiplyLp_le (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (_hk : 0 ≤ k) (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (f : Lp ℂ 2 ν) :
    ‖multiplyLp m hm hb f‖ ≤ k*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiplyLp_ae m hm hb f,hb] with x hx hx'
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right hx' (norm_nonneg _)
def multiplier (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := multiplyLp m hm hb
      map_add' := multiplyLp_add m hm hb
      map_smul' := multiplyLp_smul m hm hb }
    k (norm_multiplyLp_le m hm hk hb)
lemma multiplier_ae (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (f : Lp ℂ 2 ν) :
    multiplier m hm hk hb f =ᵐ[ν] fun x => m x*f x := multiplyLp_ae m hm hb f
lemma norm_multiplier_eq (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    (hunit : ∀ᵐ x ∂ν, ‖m x‖=1) (f : Lp ℂ 2 ν) :
    ‖multiplier m hm zero_le_one (hunit.mono (fun _ h => h.le)) f‖=‖f‖ := by
  let g := multiplier m hm zero_le_one (hunit.mono (fun _ h => h.le)) f
  have he : ∀ᵐ x ∂ν, ‖g x‖=‖f x‖ := by
    filter_upwards [multiplier_ae m hm zero_le_one (hunit.mono (fun _ h => h.le)) f,hunit] with x hx hx'
    dsimp [g]
    rw [hx,norm_mul,hx',one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono (fun _ h => h.le)))
    (Lp.norm_le_norm_of_ae_le (he.mono (fun _ h => h.ge)))
abbrev PlaneL2 := Lp (α:=ℂ) ℂ 2 volume
def beurlingSymbol (z : ℂ) : ℂ := if z=0 then 1 else star z/z
lemma measurable_beurlingSymbol : Measurable beurlingSymbol := by
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (continuous_star.measurable.div measurable_id)
lemma norm_beurlingSymbol (z : ℂ) : ‖beurlingSymbol z‖=1 := by
  by_cases hz : z=0
  · simp [beurlingSymbol,hz]
  · simp [beurlingSymbol,hz,norm_ne_zero_iff.mpr hz]
def symbolMultiplier : PlaneL2 →L[ℂ] PlaneL2 :=
  multiplier beurlingSymbol measurable_beurlingSymbol.aestronglyMeasurable zero_le_one
    (.of_forall (fun z => (norm_beurlingSymbol z).le))
def planeFourier : PlaneL2 ≃ₗᵢ[ℂ] PlaneL2 := Lp.fourierTransformₗᵢ ℂ ℂ
def beurling : PlaneL2 →L[ℂ] PlaneL2 :=
  planeFourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (symbolMultiplier.comp planeFourier.toContinuousLinearEquiv.toContinuousLinearMap)
lemma norm_symbolMultiplier (f : PlaneL2) : ‖symbolMultiplier f‖=‖f‖ :=
  norm_multiplier_eq beurlingSymbol measurable_beurlingSymbol.aestronglyMeasurable
    (.of_forall norm_beurlingSymbol) f
lemma norm_beurling (f : PlaneL2) : ‖beurling f‖=‖f‖ := by
  change ‖planeFourier.symm (symbolMultiplier (planeFourier f))‖=‖f‖
  rw [planeFourier.symm.norm_map,norm_symbolMultiplier,planeFourier.norm_map]
lemma fourier_beurling_ae (f : PlaneL2) :
    planeFourier (beurling f) =ᵐ[volume] fun z => beurlingSymbol z*planeFourier f z := by
  have he : planeFourier (beurling f)=symbolMultiplier (planeFourier f) :=
    planeFourier.apply_symm_apply _
  rw [he]
  exact multiplier_ae _ _ _ _ _
theorem solve_beltrami_l2 (μ : ℂ → ℂ) (hm : AEStronglyMeasurable μ volume)
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (b : PlaneL2) :
    ∃ h : PlaneL2, h-multiplier μ hm hk hb (beurling h)=b ∧
      ‖h‖ ≤ ‖b‖/(1-k) ∧
      ∀ h' : PlaneL2, h'-multiplier μ hm hk hb (beurling h')=b → h'=h := by
  let T : PlaneL2 →L[ℂ] PlaneL2 := (multiplier μ hm hk hb).comp beurling
  have hT (h : PlaneL2) : ‖T h‖ ≤ k*‖h‖ := by
    change ‖multiplyLp μ hm hb (beurling h)‖ ≤ k*‖h‖
    exact (norm_multiplyLp_le μ hm hk hb (beurling h)).trans_eq (by rw [norm_beurling])
  let f : PlaneL2 → PlaneL2 := fun h => T h+b
  have hf : ContractingWith ⟨k,hk⟩ f := by
    refine ⟨hk1, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (T x+b) (T y+b) ≤ k*dist x y
    rw [dist_add_right,dist_eq_norm,← map_sub,dist_eq_norm]
    exact hT (x-y)
  let h := hf.fixedPoint f
  have hfix : f h=h := hf.fixedPoint_isFixedPt
  have heq : h-T h=b := by dsimp [f] at hfix; exact sub_eq_iff_eq_add.mpr (hfix.symm.trans (add_comm _ _))
  refine ⟨h,heq,?_,?_⟩
  · apply (le_div_iff₀ (sub_pos.mpr hk1)).mpr
    have hn : ‖h‖ ≤ k*‖h‖+‖b‖ := by
      calc
        ‖h‖ = ‖T h+b‖ := congrArg norm hfix.symm
        _ ≤ ‖T h‖+‖b‖ := norm_add_le _ _
        _ ≤ k*‖h‖+‖b‖ := add_le_add (hT h) le_rfl
    nlinarith
  · intro h' hh'
    apply hf.fixedPoint_unique
    change T h'+b=h'
    change h'-T h'=b at hh'
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hh').symm
open FourierTransform
def translateL2 (a : ℂ) : PlaneL2 →ₗᵢ[ℂ] PlaneL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z : ℂ => z+a) (measurePreserving_add_right volume a)
lemma translateL2_ae (a : ℂ) (f : PlaneL2) :
    translateL2 a f =ᵐ[volume] fun z => f (z+a) :=
  Lp.coeFn_compMeasurePreserving _ _
lemma translate_schwartz (a : ℂ) (f : SchwartzMap ℂ ℂ) :
    translateL2 a (f.toLp 2)=(f.compSubConstCLM ℂ (-a)).toLp 2 := by
  change Lp.compMeasurePreserving _ _ ((f.memLp 2 volume).toLp f)=_
  rw [Lp.toLp_compMeasurePreserving]
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp ((f.memLp 2 volume).comp_measurePreserving
    (measurePreserving_add_right volume a)),(f.compSubConstCLM ℂ (-a)).coeFn_toLp 2 volume] with z h1 h2
  rw [h1,h2]
  simp
def translationPhase (a z : ℂ) : ℂ := Real.fourierChar (inner ℝ a z)
lemma continuous_translationPhase (a : ℂ) : Continuous (translationPhase a) := by
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))
lemma norm_translationPhase (a z : ℂ) : ‖translationPhase a z‖=1 := Circle.norm_coe _
def phaseMultiplier (a : ℂ) : PlaneL2 →L[ℂ] PlaneL2 :=
  multiplier (translationPhase a) (continuous_translationPhase a).aestronglyMeasurable
    zero_le_one (.of_forall fun z => (norm_translationPhase a z).le)
lemma fourier_translate_schwartz (a : ℂ) (f : SchwartzMap ℂ ℂ) :
    planeFourier (translateL2 a (f.toLp 2))=phaseMultiplier a (planeFourier (f.toLp 2)) := by
  rw [translate_schwartz]
  change 𝓕 ((f.compSubConstCLM ℂ (-a)).toLp 2)=phaseMultiplier a (𝓕 (f.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (f.compSubConstCLM ℂ (-a))).coeFn_toLp 2 volume,
    multiplier_ae (translationPhase a) (continuous_translationPhase a).aestronglyMeasurable
      zero_le_one (.of_forall fun z => (norm_translationPhase a z).le) ((𝓕 f).toLp 2),
    (𝓕 f).coeFn_toLp 2 volume] with z h1 h2 h3
  dsimp only [phaseMultiplier]
  rw [h1,h2,h3]
  have he := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ ℂ) (f : ℂ → ℂ) a) z
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ)
    (fun z => f (z- -a)) z = translationPhase a z*
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ) (f : ℂ → ℂ) z
  simpa only [Function.comp_def,translationPhase,innerₗ_apply_apply,
    sub_neg_eq_add,Circle.smul_def,smul_eq_mul] using he
lemma fourier_translateL2 (a : ℂ) (f : PlaneL2) :
    planeFourier (translateL2 a f)=phaseMultiplier a (planeFourier f) := by
  have he := (SchwartzMap.denseRange_toLpCLM (E:=ℂ) (F:=ℂ) (μ:=volume)
    (p:=2) (by norm_num)).equalizer
      (planeFourier.continuous.comp (translateL2 a).continuous)
      ((phaseMultiplier a).continuous.comp planeFourier.continuous)
      (funext (fun s => fourier_translate_schwartz a s))
  exact congrFun he f
lemma multipliers_commute (m n : ℂ → ℂ)
    (hm : AEStronglyMeasurable m volume) (hn : AEStronglyMeasurable n volume)
    {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hb : ∀ᵐ z ∂volume, ‖m z‖ ≤ k) (hc : ∀ᵐ z ∂volume, ‖n z‖ ≤ l) (f : PlaneL2) :
    multiplier m hm hk hb (multiplier n hn hl hc f)=
      multiplier n hn hl hc (multiplier m hm hk hb f) := by
  apply Lp.ext
  filter_upwards [multiplier_ae m hm hk hb (multiplier n hn hl hc f),
    multiplier_ae n hn hl hc (multiplier m hm hk hb f),
    multiplier_ae m hm hk hb f,multiplier_ae n hn hl hc f] with z h1 h2 h3 h4
  rw [h1,h2,h3,h4,mul_left_comm]
lemma translate_beurling (a : ℂ) (f : PlaneL2) :
    translateL2 a (beurling f)=beurling (translateL2 a f) := by
  apply planeFourier.injective
  have hf (g : PlaneL2) : planeFourier (beurling g)=symbolMultiplier (planeFourier g) :=
    planeFourier.apply_symm_apply _
  rw [fourier_translateL2,hf,hf,fourier_translateL2]
  exact multipliers_commute _ _ _ _ _ _ _ _ _
def directionSymbol (v z : ℂ) : ℂ := 2*Real.pi*Complex.I*(inner ℝ v z : ℝ)
lemma continuous_directionSymbol (v : ℂ) : Continuous (directionSymbol v) := by
  unfold directionSymbol
  fun_prop
lemma translationPhase_derivative (v z : ℂ) :
    HasDerivAt (fun t : ℝ => translationPhase (t • v) z) (directionSymbol v z) 0 := by
  have h := (Real.hasDerivAt_fourierChar (0*(inner ℝ v z))).scomp 0
    ((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ v z))
  simpa [translationPhase,directionSymbol,inner_smul_left,Complex.real_smul,
    Function.comp_def,mul_comm,mul_left_comm,mul_assoc,mul_add] using h
lemma translationPhase_slope (v z : ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • (translationPhase (t • v) z-1))
      (𝓝[≠] 0) (𝓝 (directionSymbol v z)) := by
  simpa [translationPhase] using (translationPhase_derivative v z).tendsto_slope_zero
set_option maxHeartbeats 480000 in
theorem memLp_directionSymbol_of_translation_bound (f : PlaneL2)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ a : ℂ, ‖translateL2 a f-f‖ ≤ C*‖a‖) (v : ℂ) :
    MemLp (fun z => directionSymbol v z*planeFourier f z) 2 volume ∧
      eLpNorm (fun z => directionSymbol v z*planeFourier f z) 2 volume ≤
        ENNReal.ofReal (C*‖v‖) := by
  let q (t : ℝ) : PlaneL2 := t⁻¹ • (planeFourier (translateL2 (t • v) f)-planeFourier f)
  let F (t : ℝ) (z : ℂ) := (t⁻¹ • (translationPhase (t • v) z-1))*planeFourier f z
  have hnorm (t : ℝ) : ‖q t‖ ≤ C*‖v‖ := by
    by_cases ht : t=0
    · simp [q,ht,mul_nonneg hC (norm_nonneg v)]
    · calc
        ‖q t‖ = |t|⁻¹*‖translateL2 (t • v) f-f‖ := by
          simp only [q,norm_smul,Real.norm_eq_abs,abs_inv,← map_sub,planeFourier.norm_map]
        _ ≤ |t|⁻¹*(C*‖t • v‖) :=
          mul_le_mul_of_nonneg_left (hb (t • v)) (inv_nonneg.mpr (abs_nonneg _))
        _ = C*‖v‖ := by
          rw [norm_smul,Real.norm_eq_abs]
          field_simp
  have hae (t : ℝ) : q t =ᵐ[volume] F t := by
    have ht := fourier_translateL2 (t • v) f
    filter_upwards [Lp.coeFn_smul (t⁻¹) (planeFourier (translateL2 (t • v) f)-planeFourier f),
      Lp.coeFn_sub (planeFourier (translateL2 (t • v) f)) (planeFourier f),
      multiplier_ae (translationPhase (t • v)) _ zero_le_one
        (.of_forall fun z => (norm_translationPhase (t • v) z).le) (planeFourier f)] with z h1 h2 h3
    dsimp only [q,F]
    simp only [Pi.smul_apply,Pi.sub_apply] at h1 h2
    rw [h1,h2,ht]
    change t⁻¹ • (phaseMultiplier (t • v) (planeFourier f) z-planeFourier f z)=_
    dsimp only [phaseMultiplier]
    rw [h3]
    simp only [smul_mul_assoc,sub_mul,one_mul]
  have hFm (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    ((Lp.memLp (q t)).aestronglyMeasurable.congr (hae t))
  have hbound : ∀ t, eLpNorm (F t) 2 volume ≤ ENNReal.ofReal (C*‖v‖) := by
    intro t
    rw [← eLpNorm_congr_ae (hae t),← Lp.enorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnorm t)
  have hlim : ∀ᵐ z ∂volume, Tendsto (fun t : ℝ => F t z) (𝓝[≠] 0)
      (𝓝 (directionSymbol v z*planeFourier f z)) := by
    exact .of_forall fun z => (translationPhase_slope v z).mul_const (planeFourier f z)
  have hmeas := (continuous_directionSymbol v).aestronglyMeasurable.mul
    (Lp.memLp (planeFourier f)).aestronglyMeasurable
  have he := Lp.eLpNorm_le_of_ae_tendsto (.of_forall hbound) hFm hlim
  exact ⟨⟨hmeas,he.trans_lt ENNReal.ofReal_lt_top⟩,he⟩
open scoped ENNReal
set_option maxHeartbeats 480000 in
lemma dominated_toLp_zero_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → X → ℂ} (hf : ∀ n, MemLp (f n) 2 ν)
    {g : X → ℂ} (hg : MemLp g 2 ν)
    (hb : ∀ n, ∀ᵐ x ∂ν, ‖f n x‖ ≤ ‖g x‖)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) l (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) l (𝓝 0) := by
  have hb' : ∀ n, (fun x => ‖f n x‖ₑ ^ (2:ℝ)) ≤ᵐ[ν] (fun x => ‖g x‖ₑ ^ (2:ℝ)) := by
    intro n
    filter_upwards [hb n] with x hx
    exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr hx) (by norm_num)
  have hfin : (∫⁻ x, ‖g x‖ₑ ^ (2:ℝ) ∂ν) ≠ ⊤ := by
    exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num) hg.2).ne
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun n => ‖f n x‖ₑ ^ (2:ℝ)) l (𝓝 (0:ℝ≥0∞)) := by
    filter_upwards [hl] with x hx
    have hc : Continuous (fun t : ℝ≥0∞ => t^(2:ℝ)) := ENNReal.continuous_rpow_const
    simpa only [Function.comp_def,enorm, nnnorm_zero, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<2)] using
      hc.continuousAt.tendsto.comp (ENNReal.tendsto_coe.mpr hx.nnnorm)
  have hi := tendsto_lintegral_filter_of_dominated_convergence' _
    (.of_forall fun n => (hf n).aestronglyMeasurable.enorm.pow_const (2:ℝ))
    (.of_forall hb') hfin hlim
  have heLp : Tendsto (fun n => eLpNorm (f n) 2 ν) l (𝓝 0) := by
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
    have hc : Continuous (fun t : ℝ≥0∞ => t^(1/2:ℝ)) := ENNReal.continuous_rpow_const
    simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hi
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf (0 : X → ℂ) (MemLp.zero : MemLp (0 : X → ℂ) 2 ν)).mpr
    (by simpa using heLp)
  simpa using h
lemma phase_slope_norm_le (v z : ℂ) (t : ℝ) :
    ‖t⁻¹ • (translationPhase (t • v) z-1)‖ ≤ ‖directionSymbol v z‖ := by
  by_cases ht : t=0
  · simp [ht]
  have he : translationPhase (t • v) z=
      Complex.exp (Complex.I*((2*Real.pi*(t*(inner ℝ v z)):ℝ):ℂ)) := by
    simp [translationPhase,Real.fourierChar_apply,
      mul_comm,mul_left_comm,mul_assoc,mul_add,add_mul]
  have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*(t*(inner ℝ v z)))
  rw [← he] at hh
  rw [norm_smul,Real.norm_eq_abs,abs_inv]
  calc
    |t|⁻¹*‖translationPhase (t • v) z-1‖ ≤
        |t|⁻¹*‖2*Real.pi*(t*(inner ℝ v z))‖ :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (abs_nonneg _))
    _ = ‖directionSymbol v z‖ := by
      simp only [directionSymbol,norm_mul,Complex.norm_I,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2),mul_one]
      norm_num
      field_simp
lemma fourier_difference_quotient_ae (f : PlaneL2) (v : ℂ) (t : ℝ) :
    (t⁻¹ • (planeFourier (translateL2 (t • v) f)-planeFourier f) : PlaneL2) =ᵐ[volume]
      fun z => (t⁻¹ • (translationPhase (t • v) z-1))*planeFourier f z := by
  have ht := fourier_translateL2 (t • v) f
  filter_upwards [Lp.coeFn_smul (t⁻¹) (planeFourier (translateL2 (t • v) f)-planeFourier f),
    Lp.coeFn_sub (planeFourier (translateL2 (t • v) f)) (planeFourier f),
    multiplier_ae (translationPhase (t • v)) _ zero_le_one
      (.of_forall fun z => (norm_translationPhase (t • v) z).le) (planeFourier f)] with z h1 h2 h3
  simp only [Pi.smul_apply,Pi.sub_apply] at h1 h2
  rw [h1,h2,ht]
  dsimp only [phaseMultiplier]
  rw [h3]
  simp only [smul_mul_assoc,sub_mul,one_mul]
lemma translateL2_zero (f : PlaneL2) : translateL2 0 f=f := by
  apply Lp.ext
  simpa using translateL2_ae 0 f
set_option maxHeartbeats 480000 in
theorem hasDerivAt_translateL2 (f : PlaneL2) (v : ℂ)
    (hd : MemLp (fun z => directionSymbol v z*planeFourier f z) 2 volume) :
    HasDerivAt (fun t : ℝ => translateL2 (t • v) f)
      (planeFourier.symm (hd.toLp (fun z => directionSymbol v z*planeFourier f z))) 0 := by
  let g (z : ℂ) := directionSymbol v z*planeFourier f z
  let F (t : ℝ) (z : ℂ) := (t⁻¹ • (translationPhase (t • v) z-1))*planeFourier f z
  let q (t : ℝ) : PlaneL2 := t⁻¹ • (planeFourier (translateL2 (t • v) f)-planeFourier f)
  have hae (t : ℝ) : q t =ᵐ[volume] F t := fourier_difference_quotient_ae f v t
  have hF (t : ℝ) : MemLp (F t) 2 volume := MemLp.ae_eq (hae t) (Lp.memLp (q t))
  have hE (t : ℝ) : (hF t).toLp (F t)=q t := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp (hF t)).trans (hae t).symm
  have hdom (t : ℝ) : ∀ᵐ z ∂volume, ‖(F t-g) z‖ ≤ ‖(2:ℂ)*g z‖ := by
    apply Filter.Eventually.of_forall
    intro z
    change ‖F t z-g z‖ ≤ ‖(2:ℂ)*g z‖
    calc
      ‖F t z-g z‖ ≤ ‖F t z‖+‖g z‖ := norm_sub_le _ _
      _ ≤ ‖directionSymbol v z‖*‖planeFourier f z‖+‖g z‖ := by
        gcongr
        exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right
          (phase_slope_norm_le v z t) (norm_nonneg _))
      _ = ‖(2:ℂ)*g z‖ := by simp [g]; ring
  have hlim : ∀ᵐ z ∂volume, Tendsto (fun t : ℝ => (F t-g) z) (𝓝[≠] 0) (𝓝 0) := by
    exact .of_forall fun z => by
      simpa only [F,g,Pi.sub_apply,sub_self] using
        ((translationPhase_slope v z).mul_const (planeFourier f z)).sub_const (g z)
  have hzero := dominated_toLp_zero_filter (fun t => (hF t).sub hd)
    (hd.const_mul (2:ℂ)) hdom hlim
  change Tendsto (fun t => (hF t).toLp (F t)-hd.toLp g) (𝓝[≠] 0) (𝓝 0) at hzero
  simp only [hE] at hzero
  have ht : Tendsto q (𝓝[≠] 0) (𝓝 (hd.toLp g)) := by
    simpa using hzero.add_const (hd.toLp g)
  have hi := planeFourier.symm.continuous.continuousAt.tendsto.comp ht
  have hsmul (t : ℝ) (x : PlaneL2) : planeFourier.symm (t • x)=t • planeFourier.symm x :=
    planeFourier.symm.toLinearEquiv.toLinearMap.map_smul_of_tower t x
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [Function.comp_def,q,zero_add,zero_smul,translateL2_zero,
    hsmul,map_sub,planeFourier.symm_apply_apply] using hi
end CannonBeltrami
namespace CannonBeltrami
open MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap
end CannonBeltrami
end
end
end
end
end
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace CannonBeltrami
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
open FourierTransform
open scoped ENNReal
set_option maxHeartbeats 480000 in
lemma multiplier_strong_convergence_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : ι → ℂ → ℂ) (ν : ℂ → ℂ)
    (hm : ∀ n, AEStronglyMeasurable (μ n) volume) (hn : AEStronglyMeasurable ν volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ n, ∀ᵐ z ∂volume, ‖μ n z‖ ≤ k)
    (hc : ∀ᵐ z ∂volume, ‖ν z‖ ≤ k)
    (ht : ∀ᵐ z ∂volume, Tendsto (fun n => μ n z) l (𝓝 (ν z))) (f : PlaneL2) :
    Tendsto (fun n => multiplier (μ n) (hm n) hk (hb n) f) l
      (𝓝 (multiplier ν hn hk hc f)) := by
  let Q (n : ι) := multiplier (μ n) (hm n) hk (hb n) f-multiplier ν hn hk hc f
  let F (n : ι) (z : ℂ) := (μ n z-ν z)*f z
  have he (n : ι) : Q n =ᵐ[volume] F n := by
    filter_upwards [Lp.coeFn_sub (multiplier (μ n) (hm n) hk (hb n) f)
      (multiplier ν hn hk hc f),multiplier_ae (μ n) (hm n) hk (hb n) f,
      multiplier_ae ν hn hk hc f] with z h1 h2 h3
    dsimp only [Q,F]
    simp only [Pi.sub_apply] at h1
    rw [h1,h2,h3,sub_mul]
  have hF (n : ι) : MemLp (F n) 2 volume := MemLp.ae_eq (he n) (Lp.memLp (Q n))
  have hdom (n : ι) : ∀ᵐ z ∂volume, ‖F n z‖ ≤ ‖((2*k:ℝ):ℂ)*f z‖ := by
    filter_upwards [hb n,hc] with z h2 h3
    dsimp only [F]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) hk)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith)
  have hlim : ∀ᵐ z ∂volume, Tendsto (fun n => F n z) l (𝓝 0) := by
    filter_upwards [ht] with z h2
    simpa only [F,sub_self,zero_mul] using (h2.sub_const (ν z)).mul_const (f z)
  have H := dominated_toLp_zero_filter hF
    ((Lp.memLp f).const_mul ((2*k:ℝ):ℂ)) hdom hlim
  have hE (n : ι) : (hF n).toLp (F n)=Q n := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp (hF n)).trans (he n).symm
  simp only [hE] at H
  exact (tendsto_sub_nhds_zero_iff).mp H
lemma multiplier_variable_convergence {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : ι → ℂ → ℂ) (ν : ℂ → ℂ)
    (hm : ∀ n, AEStronglyMeasurable (μ n) volume) (hn : AEStronglyMeasurable ν volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ n, ∀ᵐ z ∂volume, ‖μ n z‖ ≤ k)
    (hc : ∀ᵐ z ∂volume, ‖ν z‖ ≤ k)
    (ht : ∀ᵐ z ∂volume, Tendsto (fun n => μ n z) l (𝓝 (ν z)))
    (f : ι → PlaneL2) (g : PlaneL2) (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun n => multiplier (μ n) (hm n) hk (hb n) (f n)) l
      (𝓝 (multiplier ν hn hk hc g)) := by
  have hzero : Tendsto (fun n => multiplier (μ n) (hm n) hk (hb n) (f n-g)) l (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => norm_multiplyLp_le (μ n) (hm n) hk (hb n) (f n-g))
    simpa using (hf.sub_const g).norm.const_mul k
  have hconst := multiplier_strong_convergence_filter μ ν hm hn hk hb hc ht g
  simpa only [map_sub,sub_add_cancel,zero_add] using hzero.add hconst
lemma multiplier_coefficient_slope (a : ℝ → ℂ → ℂ)
    (hm : ∀ t, AEStronglyMeasurable (a t) volume)
    {k C : ℝ} (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hb : ∀ t, ∀ᵐ z ∂volume, ‖a t z‖ ≤ k)
    (hq : ∀ t, ∀ᵐ z ∂volume, ‖t⁻¹ • (a t z-a 0 z)‖ ≤ C)
    (t : ℝ) (f : PlaneL2) :
    multiplier (fun z => t⁻¹ • (a t z-a 0 z))
      (((hm t).sub (hm 0)).const_smul t⁻¹) hC (hq t) f=
      t⁻¹ • (multiplier (a t) (hm t) hk (hb t) f-
        multiplier (a 0) (hm 0) hk (hb 0) f) := by
  apply Lp.ext
  filter_upwards [multiplier_ae (fun z => t⁻¹ • (a t z-a 0 z)) _ hC (hq t) f,
    Lp.coeFn_smul t⁻¹ (multiplier (a t) (hm t) hk (hb t) f-
      multiplier (a 0) (hm 0) hk (hb 0) f),
    Lp.coeFn_sub (multiplier (a t) (hm t) hk (hb t) f)
      (multiplier (a 0) (hm 0) hk (hb 0) f),
    multiplier_ae (a t) (hm t) hk (hb t) f,
    multiplier_ae (a 0) (hm 0) hk (hb 0) f] with z h1 h2 h3 h4 h5
  simp only [Pi.smul_apply,Pi.sub_apply] at h2 h3
  rw [h1,h2,h3,h4,h5,smul_mul_assoc,sub_mul]
set_option maxHeartbeats 480000 in
theorem hasDerivAt_multiplier_product (a : ℝ → ℂ → ℂ) (d : ℂ → ℂ)
    (hm : ∀ t, AEStronglyMeasurable (a t) volume) (hdm : AEStronglyMeasurable d volume)
    {k C : ℝ} (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hb : ∀ t, ∀ᵐ z ∂volume, ‖a t z‖ ≤ k)
    (hq : ∀ t, ∀ᵐ z ∂volume, ‖t⁻¹ • (a t z-a 0 z)‖ ≤ C)
    (hdb : ∀ᵐ z ∂volume, ‖d z‖ ≤ C)
    (hd : ∀ᵐ z ∂volume, HasDerivAt (fun t => a t z) (d z) 0)
    (f : ℝ → PlaneL2) (f' : PlaneL2) (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t => multiplier (a t) (hm t) hk (hb t) (f t))
      (multiplier (a 0) (hm 0) hk (hb 0) f'+multiplier d hdm hC hdb (f 0)) 0 := by
  let am : ∀ t, AEStronglyMeasurable (fun z => t⁻¹ • (a t z-a 0 z)) volume :=
    fun t => ((hm t).sub (hm 0)).const_smul t⁻¹
  have ht : ∀ᵐ z ∂volume, Tendsto (fun t : ℝ => a t z) (𝓝[≠] 0) (𝓝 (a 0 z)) :=
    hd.mono fun z hz => hz.continuousAt.tendsto.mono_left inf_le_left
  have hqt : ∀ᵐ z ∂volume,
      Tendsto (fun t : ℝ => t⁻¹ • (a t z-a 0 z)) (𝓝[≠] 0) (𝓝 (d z)) := by
    filter_upwards [hd] with z hz
    simpa only [zero_add] using hz.tendsto_slope_zero
  have hfirst := multiplier_variable_convergence a (a 0) hm (hm 0) hk hb (hb 0) ht
    (fun t : ℝ => t⁻¹ • (f t-f 0)) f' (by simpa using hf.tendsto_slope_zero)
  have hsecond := multiplier_strong_convergence_filter
    (fun t z => t⁻¹ • (a t z-a 0 z)) d am hdm hC hq hdb hqt (f 0)
  have he (t : ℝ) :
      multiplier (a t) (hm t) hk (hb t) (t⁻¹ • (f t-f 0))+
      multiplier (fun z => t⁻¹ • (a t z-a 0 z)) (am t) hC (hq t) (f 0)=
      t⁻¹ • (multiplier (a t) (hm t) hk (hb t) (f t)-
        multiplier (a 0) (hm 0) hk (hb 0) (f 0)) := by
    rw [multiplier_coefficient_slope a hm hk hC hb hq]
    have hsmul : multiplier (a t) (hm t) hk (hb t) (t⁻¹ • (f t-f 0))=
        t⁻¹ • multiplier (a t) (hm t) hk (hb t) (f t-f 0) :=
      (multiplier (a t) (hm t) hk (hb t)).toLinearMap.map_smul_of_tower _ _
    rw [hsmul]
    simp only [map_sub,smul_sub]
    abel
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [zero_add,he] using hfirst.add hsecond
lemma translate_multiplier (a : ℂ) (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k : ℝ} (hk : 0 ≤ k)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) (f : PlaneL2) :
    translateL2 a (multiplier μ hm hk hb f)=
      multiplier (fun z => μ (z+a))
        (hm.comp_quasiMeasurePreserving (measurePreserving_add_right volume a).quasiMeasurePreserving)
        hk ((measurePreserving_add_right volume a).quasiMeasurePreserving.ae hb)
        (translateL2 a f) := by
  apply Lp.ext
  filter_upwards [translateL2_ae a (multiplier μ hm hk hb f),
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp
      (multiplier_ae μ hm hk hb f),
    multiplier_ae (fun z => μ (z+a)) _ hk _ (translateL2 a f),translateL2_ae a f]
      with z h1 h2 h3 h4
  simp only [Function.comp_def] at h2
  rw [h1,h2,h3,h4]
lemma lipschitz_coefficient_quotient (μ : ℂ → ℂ) {L : NNReal}
    (hL : LipschitzWith L μ) (v z : ℂ) (t : ℝ) :
    ‖t⁻¹ • (μ (z+t • v)-μ z)‖ ≤ L*‖v‖ := by
  by_cases ht : t=0
  · simp only [ht,inv_zero,zero_smul,norm_zero]
    positivity
  have hh := hL.dist_le_mul (z+t • v) z
  simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hh
  rw [norm_smul,Real.norm_eq_abs,abs_inv]
  calc
    |t|⁻¹*‖μ (z+t • v)-μ z‖ ≤ |t|⁻¹*(L*(|t| *‖v‖)) :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (abs_nonneg _))
    _ = L*‖v‖ := by field_simp
theorem hasDerivAt_translate_multiplier (μ d : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) (hdm : AEStronglyMeasurable d volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    {L : NNReal} (hL : LipschitzWith L μ) (v : ℂ)
    (hd : ∀ z, HasDerivAt (fun t : ℝ => μ (z+t • v)) (d z) 0)
    (hdb : ∀ᵐ z ∂volume, ‖d z‖ ≤ L*‖v‖)
    (f f' : PlaneL2) (hf : HasDerivAt (fun t : ℝ => translateL2 (t • v) f) f' 0) :
    HasDerivAt (fun t : ℝ => translateL2 (t • v) (multiplier μ hm hk hb f))
      (multiplier μ hm hk hb f'+
        multiplier d hdm (mul_nonneg L.coe_nonneg (norm_nonneg v)) hdb f) 0 := by
  let am (t : ℝ) := hm.comp_quasiMeasurePreserving
    (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving
  let ab (t : ℝ) := (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae hb
  have hq (t : ℝ) : ∀ᵐ z ∂volume,
      ‖t⁻¹ • (μ (z+t • v)-μ (z+(0:ℝ) • v))‖ ≤ L*‖v‖ := by
    exact .of_forall fun z => by simpa using lipschitz_coefficient_quotient μ hL v z t
  have ht := hasDerivAt_multiplier_product (fun t z => μ (z+t • v)) d am hdm hk
    (mul_nonneg L.coe_nonneg (norm_nonneg v)) ab hq hdb (.of_forall hd)
    (fun t : ℝ => translateL2 (t • v) f) f' hf
  have he : (fun t : ℝ => multiplier (fun z => μ (z+t • v)) (am t) hk (ab t)
      (translateL2 (t • v) f))=
      (fun t : ℝ => translateL2 (t • v) (multiplier μ hm hk hb f)) := by
    funext t
    exact (translate_multiplier (t • v) μ hm hk hb f).symm
  rw [he] at ht
  simpa only [zero_smul,add_zero,translateL2_zero] using ht
theorem differentiated_beltrami (μ d : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) (hdm : AEStronglyMeasurable d volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    {L : NNReal} (hL : LipschitzWith L μ) (v : ℂ)
    (hd : ∀ z, HasDerivAt (fun t : ℝ => μ (z+t • v)) (d z) 0)
    (hdb : ∀ᵐ z ∂volume, ‖d z‖ ≤ L*‖v‖)
    (h b h' b' : PlaneL2)
    (he : h-multiplier μ hm hk hb (beurling h)=b)
    (hh : HasDerivAt (fun t : ℝ => translateL2 (t • v) h) h' 0)
    (hb' : HasDerivAt (fun t : ℝ => translateL2 (t • v) b) b' 0) :
    h'-multiplier μ hm hk hb (beurling h')=
      b'+multiplier d hdm (mul_nonneg L.coe_nonneg (norm_nonneg v)) hdb (beurling h) := by
  have hs : HasDerivAt (fun t : ℝ => translateL2 (t • v) (beurling h)) (beurling h') 0 := by
    have ht := (beurling.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hh
    change HasDerivAt (fun t : ℝ => beurling (translateL2 (t • v) h)) (beurling h') 0 at ht
    simpa only [translate_beurling] using ht
  have hp := hasDerivAt_translate_multiplier μ d hm hdm hk hb hL v hd hdb (beurling h) (beurling h') hs
  have ht := hh.sub hp
  have hf : (fun t : ℝ => translateL2 (t • v) h-
      translateL2 (t • v) (multiplier μ hm hk hb (beurling h)))=
      (fun t : ℝ => translateL2 (t • v) b) := by
    funext t
    rw [← map_sub,he]
  change HasDerivAt (fun t : ℝ => translateL2 (t • v) h-
      translateL2 (t • v) (multiplier μ hm hk hb (beurling h))) _ 0 at ht
  rw [hf] at ht
  have hu := ht.unique hb'
  rw [← hu]
  abel
lemma translateL2_comp (a b : ℂ) (f : PlaneL2) :
    translateL2 a (translateL2 b f)=translateL2 (a+b) f := by
  apply Lp.ext
  filter_upwards [translateL2_ae a (translateL2 b f),
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp (translateL2_ae b f),
    translateL2_ae (a+b) f] with z h1 h2 h3
  simp only [Function.comp_def] at h2
  rw [h1,h2,h3,add_assoc]
lemma hasDerivAt_translateL2_at (f f' : PlaneL2) (v : ℂ)
    (hf : HasDerivAt (fun t : ℝ => translateL2 (t • v) f) f' 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => translateL2 (s • v) f) (translateL2 (t • v) f') t := by
  have ht : Tendsto (fun s : ℝ => s⁻¹ • (translateL2 (s • v) f-f))
      (𝓝[≠] 0) (𝓝 f') := by
    simpa only [zero_add,zero_smul,translateL2_zero] using hf.tendsto_slope_zero
  have hmap := (translateL2 (t • v)).continuous.continuousAt.tendsto.comp ht
  have he (s : ℝ) : translateL2 (t • v) (s⁻¹ • (translateL2 (s • v) f-f))=
      s⁻¹ • (translateL2 ((t+s) • v) f-translateL2 (t • v) f) := by
    have hsmul : translateL2 (t • v) (s⁻¹ • (translateL2 (s • v) f-f))=
        s⁻¹ • translateL2 (t • v) (translateL2 (s • v) f-f) :=
      (translateL2 (t • v)).toLinearMap.map_smul_of_tower _ _
    rw [hsmul,map_sub,translateL2_comp,← add_smul]
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [Function.comp_def,he] using hmap
lemma translation_line_bound (f f' : PlaneL2) (v : ℂ)
    (hf : HasDerivAt (fun t : ℝ => translateL2 (t • v) f) f' 0) (t : ℝ) :
    ‖translateL2 (t • v) f-f‖ ≤ ‖f'‖*|t| := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => (hasDerivAt_translateL2_at f f' v hf s).hasDerivWithinAt)
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => (translateL2 (s • v)).norm_map f' |>.le)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
  simpa only [zero_smul,translateL2_zero,sub_zero,Real.norm_eq_abs] using hh
theorem translation_bound_of_coordinate_derivatives (f fx fy : PlaneL2)
    (hx : HasDerivAt (fun t : ℝ => translateL2 (t • (1:ℂ)) f) fx 0)
    (hy : HasDerivAt (fun t : ℝ => translateL2 (t • Complex.I) f) fy 0) (a : ℂ) :
    ‖translateL2 a f-f‖ ≤ (‖fx‖+‖fy‖)*‖a‖ := by
  have ha : a=(a.re : ℝ) • (1:ℂ)+(a.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have he : ‖translateL2 a f-translateL2 (a.re • (1:ℂ)) f‖=
      ‖translateL2 (a.im • Complex.I) f-f‖ := by
    rw [show translateL2 a f = translateL2 (a.re • 1) (translateL2 (a.im • Complex.I) f) by
      rw [translateL2_comp, ← ha], ← map_sub]
    exact (translateL2 (a.re • (1:ℂ))).norm_map _
  calc
    ‖translateL2 a f-f‖ ≤ ‖translateL2 a f-translateL2 (a.re • (1:ℂ)) f‖+
        ‖translateL2 (a.re • (1:ℂ)) f-f‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖translateL2 (a.im • Complex.I) f-f‖+‖translateL2 (a.re • (1:ℂ)) f-f‖ := by rw [he]
    _ ≤ ‖fy‖*|a.im|+‖fx‖*|a.re| :=
      add_le_add (translation_line_bound f fy Complex.I hy a.im)
        (translation_line_bound f fx 1 hx a.re)
    _ ≤ (‖fx‖+‖fy‖)*‖a‖ := by
      nlinarith [mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm a) (norm_nonneg fy),
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm a) (norm_nonneg fx)]
theorem beltrami_solution_difference
    (μ ν : ℂ → ℂ) (hm : AEStronglyMeasurable μ volume)
    (hn : AEStronglyMeasurable ν volume) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) (hc : ∀ᵐ z ∂volume, ‖ν z‖ ≤ k)
    (h h' b b' : PlaneL2)
    (he : h-multiplier μ hm hk hb (beurling h)=b)
    (he' : h'-multiplier ν hn hk hc (beurling h')=b') :
    ‖h'-h‖ ≤ (‖b'-b‖+
      ‖multiplier ν hn hk hc (beurling h)-multiplier μ hm hk hb (beurling h)‖)/(1-k) := by
  let M := multiplier μ hm hk hb
  let N := multiplier ν hn hk hc
  have hid : h'-h = N (beurling (h'-h))+(b'-b)+(N (beurling h)-M (beurling h)) := by
    rw [map_sub,map_sub]
    change h-M (beurling h)=b at he
    change h'-N (beurling h')=b' at he'
    rw [← he,← he']
    abel
  have hnorm : ‖h'-h‖ ≤ k*‖h'-h‖+‖b'-b‖+‖N (beurling h)-M (beurling h)‖ := by
    calc
      ‖h'-h‖ = ‖N (beurling (h'-h))+(b'-b)+(N (beurling h)-M (beurling h))‖ := congrArg norm hid
      _ ≤ ‖N (beurling (h'-h))‖+‖b'-b‖+‖N (beurling h)-M (beurling h)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ k*‖h'-h‖+‖b'-b‖+‖N (beurling h)-M (beurling h)‖ := by
        gcongr
        exact (norm_multiplyLp_le ν hn hk hc (beurling (h'-h))).trans_eq
          (by rw [norm_beurling])
  apply (le_div_iff₀ (sub_pos.mpr hk1)).mpr
  nlinarith
theorem beltrami_translation_estimate (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) (h b : PlaneL2)
    (he : h-multiplier μ hm hk hb (beurling h)=b)
    (a : ℂ) {c : ℝ} (hc : ∀ᵐ z ∂volume, ‖μ (z+a)-μ z‖ ≤ c) :
    ‖translateL2 a h-h‖ ≤ (‖translateL2 a b-b‖+c*‖h‖)/(1-k) := by
  let hm' := hm.comp_quasiMeasurePreserving
    (measurePreserving_add_right volume a).quasiMeasurePreserving
  let hb' := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hb
  have he' : translateL2 a h-
      multiplier (fun z => μ (z+a)) hm' hk hb' (beurling (translateL2 a h))=
      translateL2 a b := by
    have ht := congrArg (translateL2 a) he
    rw [map_sub,translate_multiplier,translate_beurling] at ht
    exact ht
  have hd := beltrami_solution_difference μ (fun z => μ (z+a)) hm hm' hk hk1 hb hb'
    h (translateL2 a h) b (translateL2 a b) he he'
  refine hd.trans (div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (sub_pos.mpr hk1).le)
  rw [← norm_beurling h]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub
    (multiplier (fun z => μ (z+a)) hm' hk hb' (beurling h))
    (multiplier μ hm hk hb (beurling h)),
    multiplier_ae (fun z => μ (z+a)) hm' hk hb' (beurling h),
    multiplier_ae μ hm hk hb (beurling h),hc] with z h1 h2 h3 h4
  simp only [Pi.sub_apply] at h1
  rw [h1,h2,h3,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
theorem beltrami_difference_quotient_bound (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) (h b : PlaneL2)
    (he : h-multiplier μ hm hk hb (beurling h)=b)
    {L : NNReal} (hL : LipschitzWith L μ) {B : ℝ}
    (hB : ∀ a : ℂ, ‖translateL2 a b-b‖ ≤ B*‖a‖) (a : ℂ) :
    ‖translateL2 a h-h‖ ≤ ((B+L*‖h‖)/(1-k))*‖a‖ := by
  have hc : ∀ᵐ z ∂volume, ‖μ (z+a)-μ z‖ ≤ L*‖a‖ := by
    apply Filter.Eventually.of_forall
    intro z
    simpa only [dist_eq_norm,add_sub_cancel_left] using hL.dist_le_mul (z+a) z
  have hh := beltrami_translation_estimate μ hm hk hk1 hb h b he a hc
  calc
    ‖translateL2 a h-h‖ ≤ (‖translateL2 a b-b‖+(L*‖a‖)*‖h‖)/(1-k) := hh
    _ ≤ (B*‖a‖+(L*‖a‖)*‖h‖)/(1-k) :=
      div_le_div_of_nonneg_right (add_le_add (hB a) le_rfl) (sub_pos.mpr hk1).le
    _ = _ := by ring
def axis (b : Bool) : ℂ := if b then Complex.I else 1
def Sobolev : ℕ → PlaneL2 → Prop
  | 0, _ => True
  | n+1, f => Sobolev n f ∧ ∀ b : Bool, ∃ df : PlaneL2,
      HasDerivAt (fun t : ℝ => translateL2 (t • axis b) f) df 0 ∧ Sobolev n df
def BoundedSmooth : ℕ → (ℂ → ℂ) → Prop
  | 0, μ => AEStronglyMeasurable μ volume ∧ ∃ K : NNReal, ∀ z, ‖μ z‖ ≤ K
  | n+1, μ => BoundedSmooth n μ ∧ ∃ L : NNReal, LipschitzWith L μ ∧
      ∀ b : Bool, ∃ d : ℂ → ℂ, BoundedSmooth n d ∧
        ∀ z, HasDerivAt (fun t : ℝ => μ (z+t • axis b)) (d z) 0
lemma BoundedSmooth.zero {n : ℕ} {μ : ℂ → ℂ} (h : BoundedSmooth n μ) :
    BoundedSmooth 0 μ := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1
lemma Sobolev.add {n : ℕ} {f g : PlaneL2} (hf : Sobolev n f) (hg : Sobolev n g) :
    Sobolev n (f+g) := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih hf.1 hg.1, fun b => ?_⟩
    obtain ⟨df, hdf, hrf⟩ := hf.2 b
    obtain ⟨dg, hdg, hrg⟩ := hg.2 b
    refine ⟨df+dg, ?_, ih hrf hrg⟩
    convert (postTransparency := .instances) hdf.add hdg using 1; try rfl
    funext t
    exact map_add (translateL2 (t • axis b)) f g
lemma hasDerivAt_translate_beurling {f df : PlaneL2} {v : ℂ}
    (hf : HasDerivAt (fun t : ℝ => translateL2 (t • v) f) df 0) :
    HasDerivAt (fun t : ℝ => translateL2 (t • v) (beurling f)) (beurling df) 0 := by
  have ht := (beurling.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hf
  change HasDerivAt (fun t : ℝ => beurling (translateL2 (t • v) f)) (beurling df) 0 at ht
  simpa only [translate_beurling] using ht
lemma Sobolev.beurling {n : ℕ} {f : PlaneL2} (hf : Sobolev n f) :
    Sobolev n (beurling f) := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih hf.1, fun b => ?_⟩
    obtain ⟨df, hdf, hrf⟩ := hf.2 b
    exact ⟨CannonBeltrami.beurling df, hasDerivAt_translate_beurling hdf, ih hrf⟩
lemma coefficient_derivative_bound (μ d : ℂ → ℂ) {L : NNReal}
    (hL : LipschitzWith L μ) (v : ℂ)
    (hd : ∀ z, HasDerivAt (fun t : ℝ => μ (z+t • v)) (d z) 0) (z : ℂ) :
    ‖d z‖ ≤ L*‖v‖ := by
  have ht : Tendsto (fun t : ℝ => ‖t⁻¹ • (μ (z+t • v)-μ z)‖)
      (𝓝[≠] 0) (𝓝 ‖d z‖) := by
    simpa only [zero_add,zero_smul,add_zero] using (hd z).tendsto_slope_zero.norm
  exact le_of_tendsto ht (.of_forall fun t => lipschitz_coefficient_quotient μ hL v z t)
lemma Sobolev.multiplier {n : ℕ} {f : PlaneL2} (hf : Sobolev n f)
    (μ : ℂ → ℂ) (hμ : BoundedSmooth n μ)
    (hm : AEStronglyMeasurable μ volume) {k : ℝ} (hk : 0 ≤ k)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) :
    Sobolev n (multiplier μ hm hk hb f) := by
  induction n generalizing f μ k with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih hf.1 μ hμ.1 hm hk hb, fun b => ?_⟩
    obtain ⟨L,hL,hds⟩ := hμ.2
    obtain ⟨d,hd,he⟩ := hds b
    obtain ⟨df,hdf,hrf⟩ := hf.2 b
    have hdb : ∀ᵐ z ∂volume, ‖d z‖ ≤ L*‖axis b‖ :=
      Filter.Eventually.of_forall (coefficient_derivative_bound μ d hL (axis b) he)
    let M := CannonBeltrami.multiplier d hd.zero.1 (mul_nonneg L.coe_nonneg (norm_nonneg (axis b))) hdb
    refine ⟨CannonBeltrami.multiplier μ hm hk hb df + M f, ?_, ?_⟩
    · exact hasDerivAt_translate_multiplier μ d hm hd.zero.1 hk hb hL (axis b) he hdb f df hdf
    · exact (ih hrf μ hμ.1 hm hk hb).add
        (ih hf.1 d hd hd.zero.1 (mul_nonneg L.coe_nonneg (norm_nonneg (axis b))) hdb)
lemma Sobolev.translation_bound {n : ℕ} {f : PlaneL2} (hf : Sobolev (n+1) f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℂ, ‖translateL2 a f-f‖ ≤ B*‖a‖ := by
  obtain ⟨fx,hx,_⟩ := hf.2 false
  obtain ⟨fy,hy,_⟩ := hf.2 true
  refine ⟨‖fx‖+‖fy‖, add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  exact translation_bound_of_coordinate_derivatives f fx fy hx hy
set_option maxHeartbeats 480000 in
theorem beltrami_sobolev {n : ℕ} (μ : ℂ → ℂ) (hμ : BoundedSmooth n μ)
    (hm : AEStronglyMeasurable μ volume) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) (h b : PlaneL2)
    (he : h-multiplier μ hm hk hb (beurling h)=b) (hrb : Sobolev n b) :
    Sobolev n h := by
  induction n generalizing h b with
  | zero => trivial
  | succ n ih =>
    have hrh : Sobolev n h := ih hμ.1 h b he hrb.1
    obtain ⟨L,hL,hds⟩ := hμ.2
    obtain ⟨B,hB,hBt⟩ := hrb.translation_bound
    let C : ℝ := (B+L*‖h‖)/(1-k)
    have hC : 0 ≤ C := div_nonneg (add_nonneg hB (mul_nonneg L.coe_nonneg (norm_nonneg _)))
      (sub_pos.mpr hk1).le
    have hCt (a : ℂ) : ‖translateL2 a h-h‖ ≤ C*‖a‖ :=
      beltrami_difference_quotient_bound μ hm hk hk1 hb h b he hL hBt a
    refine ⟨hrh, fun j => ?_⟩
    let v := axis j
    let hd := (memLp_directionSymbol_of_translation_bound h hC hCt v).1
    let dh := planeFourier.symm (hd.toLp (fun z => directionSymbol v z*planeFourier h z))
    have hdh : HasDerivAt (fun t : ℝ => translateL2 (t • v) h) dh 0 :=
      hasDerivAt_translateL2 h v hd
    obtain ⟨d,hrd,hder⟩ := hds j
    obtain ⟨db,hdb,hrdb⟩ := hrb.2 j
    have hdbound : ∀ᵐ z ∂volume, ‖d z‖ ≤ L*‖v‖ :=
      Filter.Eventually.of_forall (coefficient_derivative_bound μ d hL v hder)
    let M := multiplier d hrd.zero.1 (mul_nonneg L.coe_nonneg (norm_nonneg v)) hdbound
    have hde : dh-multiplier μ hm hk hb (beurling dh)=db+M (beurling h) :=
      differentiated_beltrami μ d hm hrd.zero.1 hk hb hL v hder hdbound h b dh db he hdh hdb
    have hrs : Sobolev n (db+M (beurling h)) := hrdb.add
      (hrh.beurling.multiplier d hrd hrd.zero.1 (mul_nonneg L.coe_nonneg (norm_nonneg v)) hdbound)
    exact ⟨dh, hdh, ih hμ.1 dh (db+M (beurling h)) hde hrs⟩
open scoped SchwartzMap LineDeriv FourierTransform
lemma schwartz_lipschitz (f : SchwartzMap ℂ ℂ) : ∃ L : NNReal, LipschitzWith L f := by
  let d := SchwartzMap.fderivCLM ℝ ℂ ℂ f
  let K : NNReal := ⟨SchwartzMap.seminorm ℝ 0 0 d, apply_nonneg _ _⟩
  refine ⟨K, lipschitzWith_of_nnnorm_fderiv_le f.differentiable ?_⟩
  intro z
  change ‖fderiv ℝ f z‖₊ ≤ K
  exact_mod_cast d.norm_le_seminorm ℝ z
lemma schwartz_line_derivative (f : SchwartzMap ℂ ℂ) (v z : ℂ) :
    HasDerivAt (fun t : ℝ => f (z+t • v)) (∂_{v} f z) 0 := by
  have ht := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have hf := (f.hasFDerivAt (z+(0:ℝ) • v)).comp_hasDerivAt 0 ht
  convert (postTransparency := .instances) hf using 1 <;> simp only [zero_smul,add_zero,one_smul,
    SchwartzMap.lineDerivOp_apply_eq_fderiv,Function.comp_def,id_eq]
lemma schwartz_boundedSmooth (n : ℕ) (f : SchwartzMap ℂ ℂ) : BoundedSmooth n f := by
  induction n generalizing f with
  | zero =>
    exact ⟨f.continuous.aestronglyMeasurable,
      ⟨⟨SchwartzMap.seminorm ℝ 0 0 f, apply_nonneg _ _⟩, f.norm_le_seminorm ℝ⟩⟩
  | succ n ih =>
    obtain ⟨L,hL⟩ := schwartz_lipschitz f
    exact ⟨ih f, L,hL,fun b => ⟨(∂_{axis b} f : SchwartzMap ℂ ℂ), ih _, schwartz_line_derivative f (axis b)⟩⟩
lemma fourier_schwartz_derivative_ae (f : SchwartzMap ℂ ℂ) (v : ℂ) :
    planeFourier ((∂_{v} f).toLp 2) =ᵐ[volume]
      fun z => directionSymbol v z*planeFourier (f.toLp 2) z := by
  have hd : planeFourier ((∂_{v} f).toLp 2)=(𝓕 (∂_{v} f)).toLp 2 :=
    SchwartzMap.toLp_fourier_eq _
  have hf : planeFourier (f.toLp 2)=(𝓕 f).toLp 2 := SchwartzMap.toLp_fourier_eq _
  rw [hd,hf]
  filter_upwards [(𝓕 (∂_{v} f)).coeFn_toLp 2 volume,(𝓕 f).coeFn_toLp 2 volume] with z h1 h2
  rw [h1,h2,SchwartzMap.fourier_lineDerivOp_eq]
  have htemp : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  simp only [smul_apply,SchwartzMap.smulLeftCLM_apply_apply htemp]
  simp [directionSymbol,real_inner_comm,smul_eq_mul,mul_assoc]
lemma hasDerivAt_translateL2_of_fourier (f df : PlaneL2) (v : ℂ)
    (hae : planeFourier df =ᵐ[volume] fun z => directionSymbol v z*planeFourier f z) :
    HasDerivAt (fun t : ℝ => translateL2 (t • v) f) df 0 := by
  have hd : MemLp (fun z => directionSymbol v z*planeFourier f z) 2 volume :=
    MemLp.ae_eq hae (Lp.memLp (planeFourier df))
  have he : hd.toLp (fun z => directionSymbol v z*planeFourier f z)=planeFourier df := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp hd).trans hae.symm
  have hh := hasDerivAt_translateL2 f v hd
  have hi : planeFourier.symm (hd.toLp (fun z => directionSymbol v z*planeFourier f z))=df := by
    rw [he,planeFourier.symm_apply_apply]
  rw [hi] at hh
  exact hh
lemma schwartz_translation_derivative (f : SchwartzMap ℂ ℂ) (v : ℂ) :
    HasDerivAt (fun t : ℝ => translateL2 (t • v) (f.toLp 2)) ((∂_{v} f).toLp 2) 0 :=
  hasDerivAt_translateL2_of_fourier (f.toLp 2) ((∂_{v} f).toLp 2) v
    (fourier_schwartz_derivative_ae f v)
lemma schwartz_sobolev (n : ℕ) (f : SchwartzMap ℂ ℂ) : Sobolev n (f.toLp 2) := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    exact ⟨ih f, fun b => ⟨(∂_{axis b} f).toLp 2,
      schwartz_translation_derivative f (axis b), ih _⟩⟩
theorem solve_schwartz_beltrami (μ b : SchwartzMap ℂ ℂ) {k : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ h : PlaneL2,
      h-multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling h)=b.toLp 2 ∧
      ‖h‖ ≤ ‖b.toLp 2‖/(1-k) ∧ ∀ n : ℕ, Sobolev n h := by
  obtain ⟨h,he,hn,hu⟩ := solve_beltrami_l2 μ μ.continuous.aestronglyMeasurable hk hk1
    (.of_forall hb) (b.toLp 2)
  exact ⟨h,he,hn,fun n => beltrami_sobolev μ (schwartz_boundedSmooth n μ)
    μ.continuous.aestronglyMeasurable hk hk1 (.of_forall hb) h (b.toLp 2) he (schwartz_sobolev n b)⟩
lemma Sobolev.smul {n : ℕ} {f : PlaneL2} (hf : Sobolev n f) (c : ℂ) :
    Sobolev n (c • f) := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih hf.1, fun b => ?_⟩
    obtain ⟨df, hdf, hrf⟩ := hf.2 b
    refine ⟨c • df, ?_, ih hrf⟩
    convert (postTransparency := .instances) hdf.const_smul c using 1; try rfl
    funext t
    exact map_smul (translateL2 (t • axis b)) c f
lemma Sobolev.sub {n : ℕ} {f g : PlaneL2} (hf : Sobolev n f) (hg : Sobolev n g) :
    Sobolev n (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (hg.smul (-1))
def SmoothL2 (f : PlaneL2) : Prop := ∀ n : ℕ, Sobolev n f
lemma SmoothL2.derivative {f : PlaneL2} (hf : SmoothL2 f) (j : Bool) :
    ∃ df : PlaneL2, SmoothL2 df ∧
      planeFourier df =ᵐ[volume] fun z => directionSymbol (axis j) z*planeFourier f z := by
  obtain ⟨C,hC,hCt⟩ := (hf 1).translation_bound
  let hd := (memLp_directionSymbol_of_translation_bound f hC hCt (axis j)).1
  let df := planeFourier.symm (hd.toLp (fun z => directionSymbol (axis j) z*planeFourier f z))
  have hdf : HasDerivAt (fun t : ℝ => translateL2 (t • axis j) f) df 0 :=
    hasDerivAt_translateL2 f (axis j) hd
  refine ⟨df,?_,?_⟩
  · intro n
    obtain ⟨g,hg,hrg⟩ := (hf (n+1)).2 j
    rwa [hdf.unique hg]
  · change planeFourier (planeFourier.symm _) =ᵐ[volume] _
    rw [planeFourier.apply_symm_apply]
    exact MemLp.coeFn_toLp hd
lemma directionSymbol_square_sum (z : ℂ) :
    directionSymbol 1 z ^ 2 + directionSymbol Complex.I z ^ 2 =
      -(4*Real.pi^2:ℂ)*(‖z‖^2:ℝ) := by
  have hx : inner ℝ (1:ℂ) z=z.re := by
    simp [real_inner_eq_re_inner,RCLike.inner_apply]
  have hy : inner ℝ Complex.I z=z.im := by
    simp [real_inner_eq_re_inner,RCLike.inner_apply]
  rw [directionSymbol,directionSymbol,hx,hy,Complex.sq_norm,Complex.normSq_apply]
  push_cast
  calc
    (2*↑Real.pi*Complex.I*↑z.re)^2+(2*↑Real.pi*Complex.I*↑z.im)^2 =
      4*↑Real.pi^2*Complex.I^2*((z.re:ℂ)^2+(z.im:ℂ)^2) := by ring
    _ = _ := by rw [Complex.I_sq]; ring
lemma bessel_pointwise (z w : ℂ) :
    w-(4*Real.pi^2:ℂ)⁻¹*
      (directionSymbol 1 z*(directionSymbol 1 z*w)+
       directionSymbol Complex.I z*(directionSymbol Complex.I z*w)) =
      (1+(‖z‖^2:ℝ):ℂ)*w := by
  have hpi : (4*Real.pi^2:ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by positivity : (0:ℝ)<4*Real.pi^2))
  calc
    _ = w-(4*Real.pi^2:ℂ)⁻¹*
      ((directionSymbol 1 z^2+directionSymbol Complex.I z^2)*w) := by ring
    _ = _ := by rw [directionSymbol_square_sum]; field_simp; ring
lemma fourier_bessel_ae (f dxx dyy : PlaneL2) :
    planeFourier (f-(4*Real.pi^2:ℂ)⁻¹ • (dxx+dyy)) =ᵐ[volume]
      fun z => planeFourier f z-(4*Real.pi^2:ℂ)⁻¹*
        (planeFourier dxx z+planeFourier dyy z) := by
  let c : ℂ := (4*Real.pi^2:ℂ)⁻¹
  rw [map_sub,map_smul,map_add]
  filter_upwards [Lp.coeFn_sub (planeFourier f) (c • (planeFourier dxx+planeFourier dyy)),
    Lp.coeFn_smul c (planeFourier dxx+planeFourier dyy),
    Lp.coeFn_add (planeFourier dxx) (planeFourier dyy)] with z h1 h2 h3
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply] at h1 h2 h3
  rw [h1,h2,h3]
  rfl
lemma SmoothL2.bessel_step {f : PlaneL2} (hf : SmoothL2 f) :
    ∃ g : PlaneL2, SmoothL2 g ∧
      planeFourier g =ᵐ[volume] fun z => (1+(‖z‖^2:ℝ):ℂ)*planeFourier f z := by
  obtain ⟨dx,hrx,hx⟩ := hf.derivative false
  obtain ⟨dy,hry,hy⟩ := hf.derivative true
  obtain ⟨dxx,hrxx,hxx⟩ := hrx.derivative false
  obtain ⟨dyy,hryy,hyy⟩ := hry.derivative true
  let c : ℂ := (4*Real.pi^2:ℂ)⁻¹
  refine ⟨f-c • (dxx+dyy),fun n => (hf n).sub (((hrxx n).add (hryy n)).smul c),?_⟩
  filter_upwards [hx,hy,hxx,hyy,fourier_bessel_ae f dxx dyy] with z hx hy hxx hyy hz
  rw [hz,hxx,hyy,hx,hy]
  exact bessel_pointwise z (planeFourier f z)
lemma SmoothL2.fourier_weighted_memLp {f : PlaneL2} (hf : SmoothL2 f) (n : ℕ) :
    MemLp (fun z => ((1+‖z‖^2)^n:ℝ)*planeFourier f z) 2 volume := by
  induction n generalizing f with
  | zero => simpa using Lp.memLp (planeFourier f)
  | succ n ih =>
    obtain ⟨g,hrg,hg⟩ := hf.bessel_step
    apply MemLp.ae_eq (hf_Lp:=ih hrg)
    filter_upwards [hg] with z hz
    rw [hz]
    push_cast
    ring
open scoped ContDiff
lemma inverse_weight_memLp : MemLp (fun z : ℂ => (1+‖z‖^2)⁻¹) 2 volume := by
  have hc : Continuous (fun z : ℂ => (1+‖z‖^2)⁻¹) :=
    (continuous_const.add (continuous_norm.pow 2)).inv₀ (fun z : ℂ => show 1+‖z‖^2 ≠ 0 from ne_of_gt (by positivity))
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have hdim : (Module.finrank ℝ ℂ:ℝ)<4 := by norm_num
  have hi : Integrable (fun z : ℂ => Real.rpow (1+‖z‖^2) (-4/2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E:=ℂ) hdim
  apply hi.congr
  filter_upwards with z
  norm_num [Real.rpow_neg (by positivity : (0:ℝ)≤1+‖z‖^2),Real.rpow_two,inv_pow]
lemma SmoothL2.fourier_weighted_integrable {f : PlaneL2} (hf : SmoothL2 f) (n : ℕ) :
    Integrable (fun z => (1+‖z‖^2)^n*‖planeFourier f z‖) volume := by
  have hi := inverse_weight_memLp.integrable_mul (hf.fourier_weighted_memLp (n+1)).norm
  apply hi.congr
  filter_upwards with z
  change (1+‖z‖^2)⁻¹*‖((1+‖z‖^2)^(n+1):ℝ)*planeFourier f z‖=_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ (1+‖z‖^2)^(n+1)),pow_succ]
  have hn : (1+‖z‖^2) ≠ 0 := ne_of_gt (by positivity)
  field_simp
  rw [pow_succ]
  ring
lemma SmoothL2.fourier_moments {f : PlaneL2} (hf : SmoothL2 f) (n : ℕ) :
    Integrable (fun z => ‖z‖^n*‖planeFourier f z‖) volume := by
  apply (hf.fourier_weighted_integrable n).mono'
    (((continuous_norm.pow n).aestronglyMeasurable).mul
      (Lp.memLp (planeFourier f)).aestronglyMeasurable.norm)
  apply Filter.Eventually.of_forall
  intro z
  change ‖‖z‖^n*‖planeFourier f z‖‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  nlinarith [sq_nonneg (‖z‖-1)]
lemma SmoothL2.fourier_integrable {f : PlaneL2} (hf : SmoothL2 f) :
    Integrable (planeFourier f : ℂ → ℂ) volume := by
  apply integrable_norm_iff (Lp.memLp (planeFourier f)).aestronglyMeasurable |>.mp
  simpa using hf.fourier_moments 0
def smoothRepresentative (f : PlaneL2) : ℂ → ℂ := 𝓕⁻ (planeFourier f : ℂ → ℂ)
lemma SmoothL2.contDiff {f : PlaneL2} (hf : SmoothL2 f) :
    ContDiff ℝ ∞ (smoothRepresentative f) := by
  have hc : ContDiff ℝ ∞ (𝓕 (planeFourier f : ℂ → ℂ)) :=
    Real.contDiff_fourier (fun n _ => hf.fourier_moments n)
  have he : smoothRepresentative f=(fun z => (𝓕 (planeFourier f : ℂ → ℂ)) (-z)) := by
    funext z
    exact Real.fourierInv_eq_fourier_neg _ _
  rw [he]
  exact hc.comp contDiff_neg
end CannonBeltrami
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
namespace CannonBeltrami
lemma integral_inverse_fourier_mul {f g : ℂ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ z, (𝓕⁻ f) z*g z = ∫ z, f z*(𝓕⁻ g) z := by
  have hL : Continuous (fun p : ℂ × ℂ => (-(innerₗ ℂ)) p.1 p.2) :=
    continuous_inner.neg
  have he : (-(innerₗ ℂ)).flip= -(innerₗ ℂ) := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  have ht := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -(innerₗ ℂ)) Real.continuous_fourierChar hL hf hg
  rw [he] at ht
  exact ht
lemma inverse_fourier_l2_test (f : Lp ℂ 2 (volume : Measure ℂ))
    (hf : Integrable (f : ℂ → ℂ)) (g : SchwartzMap ℂ ℂ) :
    ∫ z, g z*(𝓕⁻ f : Lp ℂ 2 (volume : Measure ℂ)) z =
      ∫ z, g z*(𝓕⁻ (f : ℂ → ℂ)) z := by
  have ht := congrArg (fun u : TemperedDistribution ℂ ℂ => u g)
    (Lp.fourierInv_toTemperedDistribution_eq f)
  simp only [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,
    smul_eq_mul] at ht
  have hp := integral_inverse_fourier_mul hf g.integrable
  calc
    _ = ∫ z, (𝓕⁻ g) z*f z := ht.symm
    _ = ∫ z, f z*(𝓕⁻ (g : ℂ → ℂ)) z := by
      congr 1; funext z; rw [mul_comm,SchwartzMap.fourierInv_coe]
    _ = ∫ z, (𝓕⁻ (f : ℂ → ℂ)) z*g z := hp.symm
    _ = _ := by congr 1; funext z; exact mul_comm _ _
lemma inverse_fourier_l2_real_test (f : Lp ℂ 2 (volume : Measure ℂ))
    (hf : Integrable (f : ℂ → ℂ)) (g : ℂ → ℝ)
    (hgd : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) :
    ∫ z, g z • (𝓕⁻ f : Lp ℂ 2 (volume : Measure ℂ)) z =
      ∫ z, g z • (𝓕⁻ (f : ℂ → ℂ)) z := by
  have hgs' : HasCompactSupport (fun z => (g z:ℂ)) := HasCompactSupport.comp_left (g := Complex.ofReal) hgs Complex.ofReal_zero
  have hgd' : ContDiff ℝ ∞ (fun z => (g z:ℂ)) := Complex.ofRealCLM.contDiff.comp hgd
  let sg : SchwartzMap ℂ ℂ := hgs'.toSchwartzMap hgd'
  have ht := inverse_fourier_l2_test f hf sg
  change (∫ z, (g z : ℂ)*(𝓕⁻ f : Lp ℂ 2 (volume : Measure ℂ)) z) =
    (∫ z, (g z:ℂ)*(𝓕⁻ (f:ℂ → ℂ)) z) at ht
  simpa only [Complex.real_smul] using ht
lemma continuous_inverse_fourier {f : ℂ → ℂ} (hf : Integrable f) :
    Continuous (𝓕⁻ f) :=
  VectorFourier.fourierIntegral_continuous (L := -(innerₗ ℂ))
    Real.continuous_fourierChar continuous_inner.neg hf
theorem inverse_fourier_l2_ae (f : Lp ℂ 2 (volume : Measure ℂ))
    (hf : Integrable (f : ℂ → ℂ)) :
    (𝓕⁻ f : Lp ℂ 2 (volume : Measure ℂ)) =ᵐ[volume] 𝓕⁻ (f : ℂ → ℂ) := by
  have hloc : LocallyIntegrable (𝓕⁻ f : Lp ℂ 2 (volume : Measure ℂ)) volume :=
    (Lp.memLp (𝓕⁻ f)).locallyIntegrable (by norm_num)
  exact ae_eq_of_integral_contDiff_smul_eq hloc
    (continuous_inverse_fourier hf).locallyIntegrable (inverse_fourier_l2_real_test f hf)
end CannonBeltrami
namespace CannonBeltrami
open FourierTransform
open scoped RealInnerProductSpace
lemma SmoothL2.representative_ae {f : PlaneL2} (hf : SmoothL2 f) :
    f =ᵐ[volume] smoothRepresentative f := by
  have h := inverse_fourier_l2_ae (planeFourier f) hf.fourier_integrable
  have he : (𝓕⁻ (planeFourier f) : PlaneL2)=f := planeFourier.symm_apply_apply f
  rw [he] at h
  exact h
lemma SmoothL2.beurling {f : PlaneL2} (hf : SmoothL2 f) : SmoothL2 (beurling f) :=
  fun n => (hf n).beurling
lemma fourierSMulRight_inverse (f : ℂ → ℂ) (z v : ℂ) :
    VectorFourier.fourierSMulRight (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) f z v =
      directionSymbol v z*f z := by
  change -(2*(Real.pi:ℂ)*Complex.I) • (-inner ℝ z v) • f z = directionSymbol v z*f z
  simp only [Complex.real_smul,smul_eq_mul,directionSymbol]
  push_cast
  rw [real_inner_comm z v]
  ring
end CannonBeltrami
namespace CannonBeltrami
lemma smooth_beltrami_equation (μ b : SchwartzMap ℂ ℂ) {k : ℝ} (hk : 0 ≤ k)
    (hb : ∀ z, ‖μ z‖ ≤ k) (h : PlaneL2) (hh : SmoothL2 h)
    (he : h-multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling h)=b.toLp 2) :
    ∀ z, smoothRepresentative h z-μ z*smoothRepresentative (beurling h) z=b z := by
  have hae : (fun z => smoothRepresentative h z-μ z*smoothRepresentative (beurling h) z) =ᵐ[volume] b := by
    have he' := congrArg (fun f : PlaneL2 => (f : ℂ → ℂ)) he
    have h0 := Lp.coeFn_sub h (multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling h))
    rw [he'] at h0
    filter_upwards [h0,multiplier_ae μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling h),
      hh.representative_ae,hh.beurling.representative_ae,b.coeFn_toLp 2 volume] with z h1 h2 h3 h4 h5
    simp only [Pi.sub_apply] at h1
    rw [h2,h3,h4,h5] at h1
    exact h1.symm
  have heq := MeasureTheory.Measure.eq_of_ae_eq hae
    (hh.contDiff.continuous.sub (μ.continuous.mul hh.beurling.contDiff.continuous)) b.continuous
  exact congrFun heq
lemma smooth_beltrami_compactSupport (μ b : SchwartzMap ℂ ℂ)
    (hcμ : HasCompactSupport (μ : ℂ → ℂ)) (hcb : HasCompactSupport (b : ℂ → ℂ))
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ z, ‖μ z‖ ≤ k) (h : PlaneL2) (hh : SmoothL2 h)
    (he : h-multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling h)=b.toLp 2) :
    HasCompactSupport (smoothRepresentative h) := by
  have hp := smooth_beltrami_equation μ b hk hb h hh he
  apply (hcμ.union hcb).of_isClosed_subset isClosed_closure
  apply closure_minimal _ ((isClosed_tsupport μ).union (isClosed_tsupport b))
  intro z hz
  by_contra hn
  have hμz : μ z=0 := image_eq_zero_of_notMem_tsupport (fun hz' => hn (Or.inl hz'))
  have hbz : b z=0 := image_eq_zero_of_notMem_tsupport (fun hz' => hn (Or.inr hz'))
  have hhz : smoothRepresentative h z=0 := by simpa [hμz,hbz] using hp z
  exact hz hhz
theorem solve_compact_smooth_beltrami (μ b : SchwartzMap ℂ ℂ)
    (hcμ : HasCompactSupport (μ : ℂ → ℂ)) (hcb : HasCompactSupport (b : ℂ → ℂ))
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ h : SchwartzMap ℂ ℂ, HasCompactSupport (h : ℂ → ℂ) ∧
      ∀ z, h z-μ z*smoothRepresentative (beurling (h.toLp 2)) z=b z := by
  obtain ⟨h,he,hn,hh⟩ := solve_schwartz_beltrami μ b hk hk1 hb
  change SmoothL2 h at hh
  have hc := smooth_beltrami_compactSupport μ b hcμ hcb hk hb h hh he
  let hs : SchwartzMap ℂ ℂ := hc.toSchwartzMap hh.contDiff
  have hsLp : hs.toLp 2=h := by
    apply Lp.ext
    exact (hs.coeFn_toLp 2 volume).trans hh.representative_ae.symm
  refine ⟨hs,hc,?_⟩
  rw [hsLp]
  exact smooth_beltrami_equation μ b hk hb h hh he
end CannonBeltrami
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
namespace CannonBeltrami
def cauchySymbol (z : ℂ) : ℂ := (Real.pi*Complex.I*z)⁻¹
lemma measurable_cauchySymbol : Measurable cauchySymbol := by
  unfold cauchySymbol
  fun_prop
lemma norm_cauchySymbol (z : ℂ) : ‖cauchySymbol z‖ = Real.pi⁻¹*‖z‖⁻¹ := by
  simp [cauchySymbol,abs_of_pos Real.pi_pos,mul_comm]
lemma cauchySymbol_le_on_compl {z : ℂ} (hz : z ∉ ball (0:ℂ) 1) :
    ‖cauchySymbol z‖ ≤ Real.pi⁻¹ := by
  have hz' : 1 ≤ ‖z‖ := by simpa only [mem_ball_zero_iff,not_lt] using hz
  rw [norm_cauchySymbol]
  exact mul_le_of_le_one_right (inv_pos.mpr Real.pi_pos).le (inv_le_one_of_one_le₀ hz')
set_option maxHeartbeats 480000 in
lemma cauchy_fourier_moments (f : SchwartzMap ℂ ℂ) (n : ℕ) :
    Integrable (fun z => ‖z‖^n*‖cauchySymbol z*f z‖) volume := by
  let F : ℂ → ℝ := fun z => ‖z‖^n*‖cauchySymbol z*f z‖
  have hm : AEStronglyMeasurable F volume :=
    (continuous_norm.pow n).aestronglyMeasurable.mul
      (measurable_cauchySymbol.aestronglyMeasurable.mul f.continuous.aestronglyMeasurable).norm
  have hi : IntegrableOn F (ball (0:ℂ) 1) volume := by
    apply integrableOn_ball_of_norm_le_rpow (by norm_num : 1 ≤ Module.finrank ℝ ℂ)
      (α:=1) (C:=Real.pi⁻¹*SchwartzMap.seminorm ℝ 0 0 f) (by norm_num) _ hm
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz' : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    have hn : ‖z‖^n ≤ 1 := pow_le_one₀ (norm_nonneg _) hz'
    change ‖‖z‖^n*‖cauchySymbol z*f z‖‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_mul,norm_cauchySymbol]
    rw [Real.rpow_neg_one]
    calc
      ‖z‖^n*(Real.pi⁻¹*‖z‖⁻¹*‖f z‖) ≤ 1*(Real.pi⁻¹*‖z‖⁻¹*SchwartzMap.seminorm ℝ 0 0 f) := by
        gcongr
        exact f.norm_le_seminorm ℝ z
      _ = _ := by ring
  have ho : IntegrableOn F (ball (0:ℂ) 1)ᶜ volume := by
    apply ((f.integrable_pow_mul volume n).const_mul Real.pi⁻¹).integrableOn.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    change ‖‖z‖^n*‖cauchySymbol z*f z‖‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_mul]
    calc
      ‖z‖^n*(‖cauchySymbol z‖*‖f z‖) ≤ ‖z‖^n*(Real.pi⁻¹*‖f z‖) := by
        gcongr
        exact cauchySymbol_le_on_compl hz
      _ = _ := by ring
  have hh := hi.union ho
  simpa only [union_compl_self,integrableOn_univ] using hh
lemma cauchy_fourier_integrable (f : SchwartzMap ℂ ℂ) :
    Integrable (fun z => cauchySymbol z*f z) volume := by
  apply integrable_norm_iff (measurable_cauchySymbol.aestronglyMeasurable.mul
    f.continuous.aestronglyMeasurable) |>.mp
  simpa using cauchy_fourier_moments f 0
def cauchyTransform (f : SchwartzMap ℂ ℂ) : ℂ → ℂ :=
  𝓕⁻ (fun z => cauchySymbol z*(𝓕 f) z)
lemma contDiff_cauchyTransform (f : SchwartzMap ℂ ℂ) :
    ContDiff ℝ ∞ (cauchyTransform f) := by
  have hc : ContDiff ℝ ∞ (𝓕 (fun z => cauchySymbol z*(𝓕 f) z)) :=
    Real.contDiff_fourier (fun n _ => cauchy_fourier_moments (𝓕 f) n)
  have he : cauchyTransform f=(fun z => (𝓕 (fun w => cauchySymbol w*(𝓕 f) w)) (-z)) := by
    funext z
    exact Real.fourierInv_eq_fourier_neg _ _
  rw [he]
  exact hc.comp contDiff_neg
lemma cauchyTransform_zero_at_infty (f : SchwartzMap ℂ ℂ) :
    Tendsto (cauchyTransform f) (cocompact ℂ) (𝓝 0) := by
  have ht : Tendsto (𝓕 (fun z => cauchySymbol z*(𝓕 f) z)) (cocompact ℂ) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact _
  have he : cauchyTransform f=(fun z => (𝓕 (fun w => cauchySymbol w*(𝓕 f) w)) (-z)) := by
    funext z
    exact Real.fourierInv_eq_fourier_neg _ _
  rw [he]
  exact ht.comp (Homeomorph.neg ℂ).toCocompactMap.cocompact_tendsto'
end CannonBeltrami
namespace CannonBeltrami
open scoped RealInnerProductSpace
lemma schwartz_smoothL2 (f : SchwartzMap ℂ ℂ) : SmoothL2 (f.toLp 2) :=
  fun n => schwartz_sobolev n f
def smoothBeurling (f : SchwartzMap ℂ ℂ) : ℂ → ℂ :=
  smoothRepresentative (beurling (f.toLp 2))
lemma contDiff_smoothBeurling (f : SchwartzMap ℂ ℂ) : ContDiff ℝ ∞ (smoothBeurling f) :=
  (schwartz_smoothL2 f).beurling.contDiff
lemma smoothBeurling_fourier (f : SchwartzMap ℂ ℂ) (x : ℂ) :
    smoothBeurling f x = 𝓕⁻ (fun z => beurlingSymbol z*(𝓕 f) z) x := by
  unfold smoothBeurling smoothRepresentative
  apply Real.fourierInv_congr_ae
  have hf : planeFourier (f.toLp 2)=(𝓕 f).toLp 2 := SchwartzMap.toLp_fourier_eq _
  have hB := fourier_beurling_ae (f.toLp 2)
  rw [hf] at hB
  filter_upwards [hB,(𝓕 f).coeFn_toLp 2 volume] with z hz hz'
  rw [hz,hz']
lemma inverse_fourier_derivative (f : ℂ → ℂ) (hf : Integrable f volume)
    (hm : Integrable (fun z => ‖z‖*‖f z‖) volume) (x v : ℂ) :
    fderiv ℝ (𝓕⁻ f) x v = 𝓕⁻ (fun z => directionSymbol v z*f z) x := by
  let L := -(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
  have hi : Integrable (VectorFourier.fourierSMulRight L f) volume := by
    apply (hm.const_mul (2*Real.pi*‖L‖)).mono' hf.1.fourierSMulRight
    filter_upwards with z
    simpa only [mul_assoc] using VectorFourier.norm_fourierSMulRight_le L f z
  have hd := VectorFourier.hasFDerivAt_fourierIntegral L hf hm x
  change HasFDerivAt (𝓕⁻ f) _ x at hd
  rw [hd.fderiv,Real.fourierIntegral_continuousLinearMap_apply' hi]
  have he : (fun z => VectorFourier.fourierSMulRight L f z v)=
      (fun z => directionSymbol v z*f z) := funext (fun z => fourierSMulRight_inverse f z v)
  rw [he]
  rfl
lemma cauchySymbol_x {z : ℂ} (hz : z ≠ 0) :
    directionSymbol 1 z*cauchySymbol z=1+beurlingSymbol z := by
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hx : inner ℝ (1:ℂ) z=z.re := by simp [real_inner_eq_re_inner,RCLike.inner_apply]
  rw [directionSymbol,hx,cauchySymbol,beurlingSymbol,if_neg hz]
  field_simp
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.star_def] using (Complex.add_conj z).symm
lemma cauchySymbol_y {z : ℂ} (hz : z ≠ 0) :
    directionSymbol Complex.I z*cauchySymbol z=Complex.I*(beurlingSymbol z-1) := by
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hy : inner ℝ Complex.I z=z.im := by simp [real_inner_eq_re_inner,RCLike.inner_apply]
  rw [directionSymbol,hy,cauchySymbol,beurlingSymbol,if_neg hz]
  field_simp
  have hz' := Complex.sub_conj z
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring
lemma integrable_beurling_fourier (f : SchwartzMap ℂ ℂ) :
    Integrable (fun z => beurlingSymbol z*(𝓕 f) z) volume := by
  apply ((𝓕 f).integrable (μ:=volume)).norm.mono'
    (measurable_beurlingSymbol.aestronglyMeasurable.mul (𝓕 f).continuous.aestronglyMeasurable)
  filter_upwards with z
  simp [norm_beurlingSymbol]
lemma inverseFourier_add {f g : ℂ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (x : ℂ) :
    𝓕⁻ (fun z => f z+g z) x=𝓕⁻ f x+𝓕⁻ g x := by
  exact congrFun (VectorFourier.fourierIntegral_add (e:=Real.fourierChar)
    (L:= -innerₗ ℂ) Real.continuous_fourierChar (by exact continuous_inner.neg) hf hg) x
lemma inverseFourier_mul (f : ℂ → ℂ) (a x : ℂ) :
    𝓕⁻ (fun z => a*f z) x=a*𝓕⁻ f x := by
  exact congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
    (-innerₗ ℂ) f a) x
lemma inverseFourier_sub {f g : ℂ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (x : ℂ) :
    𝓕⁻ (fun z => f z-g z) x=𝓕⁻ f x-𝓕⁻ g x := by
  have he : (fun z => f z-g z)=(fun z => f z+(-1)*g z) := by ext z; ring
  rw [he,inverseFourier_add hf (hg.const_mul (-1)),inverseFourier_mul]
  ring
lemma cauchyTransform_derivative_x (f : SchwartzMap ℂ ℂ) (x : ℂ) :
    fderiv ℝ (cauchyTransform f) x 1 = f x+smoothBeurling f x := by
  have hm : Integrable (fun z => ‖z‖*‖cauchySymbol z*(𝓕 f) z‖) volume := by
    simpa only [pow_one] using cauchy_fourier_moments (𝓕 f) 1
  rw [cauchyTransform,inverse_fourier_derivative _ (cauchy_fourier_integrable _) hm]
  have hzero : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := volume.ae_ne 0
  have he : (fun z => directionSymbol 1 z*(cauchySymbol z*(𝓕 f) z)) =ᵐ[volume]
      fun z => (𝓕 f) z+beurlingSymbol z*(𝓕 f) z := by
    filter_upwards [hzero] with z hz
    rw [← mul_assoc,cauchySymbol_x hz]
    ring
  rw [Real.fourierInv_congr_ae he]
  rw [inverseFourier_add ((𝓕 f).integrable (μ:=volume)) (integrable_beurling_fourier f)]
  rw [← smoothBeurling_fourier,← SchwartzMap.fourierInv_coe,fourierInv_fourier_eq]
lemma cauchyTransform_derivative_y (f : SchwartzMap ℂ ℂ) (x : ℂ) :
    fderiv ℝ (cauchyTransform f) x Complex.I = Complex.I*(smoothBeurling f x-f x) := by
  have hm : Integrable (fun z => ‖z‖*‖cauchySymbol z*(𝓕 f) z‖) volume := by
    simpa only [pow_one] using cauchy_fourier_moments (𝓕 f) 1
  rw [cauchyTransform,inverse_fourier_derivative _ (cauchy_fourier_integrable _) hm]
  have hzero : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := volume.ae_ne 0
  have he : (fun z => directionSymbol Complex.I z*(cauchySymbol z*(𝓕 f) z)) =ᵐ[volume]
      fun z => Complex.I*(beurlingSymbol z*(𝓕 f) z-(𝓕 f) z) := by
    filter_upwards [hzero] with z hz
    rw [← mul_assoc,cauchySymbol_y hz]
    ring
  rw [Real.fourierInv_congr_ae he]
  rw [inverseFourier_mul,inverseFourier_sub (integrable_beurling_fourier f) ((𝓕 f).integrable (μ:=volume))]
  rw [← smoothBeurling_fourier,← SchwartzMap.fourierInv_coe,fourierInv_fourier_eq]
def partialZ (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
def partialBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
theorem cauchyTransform_partials (f : SchwartzMap ℂ ℂ) (z : ℂ) :
    partialBar (cauchyTransform f) z=f z ∧
    partialZ (cauchyTransform f) z=smoothBeurling f z := by
  simp only [partialZ,partialBar,cauchyTransform_derivative_x,cauchyTransform_derivative_y]
  constructor <;> ring_nf <;> simp [Complex.I_sq] <;> ring
end CannonBeltrami
namespace CannonBeltrami
lemma realCLM_apply (D : ℂ →L[ℝ] ℂ) (v : ℂ) :
    D v = (v.re:ℂ)*D 1+(v.im:ℂ)*D Complex.I := by
  have hv : v = v.re • (1:ℂ)+v.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv,map_add,map_smul,map_smul]
  simp only [Complex.real_smul]
lemma fderiv_wirtinger (f : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ f z v=partialZ f z*v+partialBar f z*star v := by
  rw [realCLM_apply]
  unfold partialZ partialBar
  have hv := Complex.re_add_im v
  conv_rhs => rw [← hv]
  simp only [map_add,map_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
lemma differentiableAt_of_partialBar_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (h0 : partialBar f z=0) : DifferentiableAt ℂ f z := by
  let A : ℂ →L[ℂ] ℂ := (partialZ f z) • ContinuousLinearMap.id ℂ ℂ
  apply (hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt (f':=A) ?_).differentiableAt
  ext v
  change partialZ f z*v = fderiv ℝ f z v
  rw [fderiv_wirtinger,h0,zero_mul,add_zero]
lemma partialBar_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : partialBar f z=0 := by
  unfold partialBar
  rw [hf.fderiv_restrictScalars ℝ]
  change (fderiv ℂ f z 1+Complex.I*fderiv ℂ f z Complex.I)/2=0
  have he : fderiv ℂ f z Complex.I=Complex.I*fderiv ℂ f z 1 := by
    simpa only [smul_eq_mul,mul_one] using (fderiv ℂ f z).map_smul Complex.I (1:ℂ)
  rw [he]
  calc
    (fderiv ℂ f z 1+Complex.I*(Complex.I*fderiv ℂ f z 1))/2 =
      ((1+Complex.I^2)*fderiv ℂ f z 1)/2 := by ring
    _ = 0 := by simp [Complex.I_sq]
lemma partials_const (a z : ℂ) :
    partialZ (fun _ : ℂ => a) z=0 ∧ partialBar (fun _ : ℂ => a) z=0 := by
  simp [partialZ,partialBar]
lemma partials_id (z : ℂ) : partialZ (fun w : ℂ => w) z=1 ∧
    partialBar (fun w : ℂ => w) z=0 := by
  simp [partialZ,partialBar]
lemma partials_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialZ (fun w => f w+g w) z=partialZ f z+partialZ g z ∧
    partialBar (fun w => f w+g w) z=partialBar f z+partialBar g z := by
  unfold partialZ partialBar
  have hd : HasFDerivAt (fun w => f w+g w) (fderiv ℝ f z+fderiv ℝ g z) z :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [hd.fderiv]
  simp only [add_apply]
  constructor <;> ring
lemma partials_sub {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialZ (fun w => f w-g w) z=partialZ f z-partialZ g z ∧
    partialBar (fun w => f w-g w) z=partialBar f z-partialBar g z := by
  unfold partialZ partialBar
  have hd : HasFDerivAt (fun w => f w-g w) (fderiv ℝ f z-fderiv ℝ g z) z :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [hd.fderiv]
  simp only [sub_apply]
  constructor <;> ring
lemma partials_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialZ (fun w => f w*g w) z=partialZ f z*g z+f z*partialZ g z ∧
    partialBar (fun w => f w*g w) z=partialBar f z*g z+f z*partialBar g z := by
  unfold partialZ partialBar
  rw [show fderiv ℝ (fun w => f w*g w) z =
    f z • fderiv ℝ g z+g z • fderiv ℝ f z from (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  constructor <;> ring
lemma partials_exp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    partialZ (fun w => Complex.exp (f w)) z=Complex.exp (f z)*partialZ f z ∧
    partialBar (fun w => Complex.exp (f w)) z=Complex.exp (f z)*partialBar f z := by
  simp only [partialZ,partialBar,hf.hasFDerivAt.cexp.fderiv,
    smul_apply,smul_eq_mul]
  constructor <;> ring
lemma contDiff_partials {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialZ f) ∧ ContDiff ℝ ∞ (partialBar f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hx : ContDiff ℝ ∞ (fun z => fderiv ℝ f z 1) := hd.clm_apply contDiff_const
  have hy : ContDiff ℝ ∞ (fun z => fderiv ℝ f z Complex.I) := hd.clm_apply contDiff_const
  exact ⟨(hx.sub (contDiff_const.mul hy)).div_const 2,
    (hx.add (contDiff_const.mul hy)).div_const 2⟩
set_option maxHeartbeats 480000 in
lemma wirtinger_commute {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    partialBar (partialZ f) z=partialZ (partialBar f) z := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  let Dx : ℂ → ℂ := fun w => fderiv ℝ f w 1
  let Dy : ℂ → ℂ := fun w => fderiv ℝ f w Complex.I
  have hx : DifferentiableAt ℝ Dx z := (hd z).clm_apply (differentiableAt_const _)
  have hy : DifferentiableAt ℝ Dy z := (hd z).clm_apply (differentiableAt_const _)
  have he (v w : ℂ) : fderiv ℝ (fun u => fderiv ℝ f u v) z w =
      fderiv ℝ (fderiv ℝ f) z w v := by
    rw [fderiv_clm_apply (hd z) (differentiableAt_const _)]
    simp
  have hxy : fderiv ℝ Dx z Complex.I = fderiv ℝ Dy z 1 := by
    rw [he,he]
    exact hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) _ _
  have hpx : fderiv ℝ (partialZ f) z =
      (2:ℂ)⁻¹ • (fderiv ℝ Dx z-Complex.I • fderiv ℝ Dy z) := by
    have heq : partialZ f=(fun w => (2:ℂ)⁻¹*(Dx w-Complex.I*Dy w)) := by
      ext w; dsimp [partialZ,Dx,Dy]; ring
    rw [heq]
    exact ((hx.hasFDerivAt.sub (hy.hasFDerivAt.const_mul Complex.I)).const_mul (2:ℂ)⁻¹).fderiv
  have hpy : fderiv ℝ (partialBar f) z =
      (2:ℂ)⁻¹ • (fderiv ℝ Dx z+Complex.I • fderiv ℝ Dy z) := by
    have heq : partialBar f=(fun w => (2:ℂ)⁻¹*(Dx w+Complex.I*Dy w)) := by
      ext w; dsimp [partialBar,Dx,Dy]; ring
    rw [heq]
    exact ((hx.hasFDerivAt.add (hy.hasFDerivAt.const_mul Complex.I)).const_mul (2:ℂ)⁻¹).fderiv
  change (fderiv ℝ (partialZ f) z 1+Complex.I*fderiv ℝ (partialZ f) z Complex.I)/2 =
    (fderiv ℝ (partialBar f) z 1-Complex.I*fderiv ℝ (partialBar f) z Complex.I)/2
  rw [hpx,hpy]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
  rw [hxy]
  ring
lemma liouville_partialBar {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    (hbar : ∀ z, partialBar f z=0) {c : ℂ} (ht : Tendsto f (cocompact ℂ) (𝓝 c)) :
    ∀ z, f z=c := by
  have hc : Differentiable ℂ f := fun z => differentiableAt_of_partialBar_zero (hf z) (hbar z)
  exact fun z => hc.apply_eq_of_tendsto_cocompact z ht
end CannonBeltrami
end
end
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
namespace CannonBeltrami
lemma hasCompactSupport_partialZ {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (partialZ f) := by
  apply hf.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport f))
  intro z hz
  by_contra hn
  have hd := fderiv_of_notMem_tsupport (𝕜:=ℝ) hn
  exact hz (by simp [partialZ,hd])
lemma smoothBeurling_decay (f : SchwartzMap ℂ ℂ) :
    Tendsto (smoothBeurling f) (cocompact ℂ) (𝓝 0) := by
  have ht : Tendsto (𝓕 (fun z => beurlingSymbol z*(𝓕 f) z)) (cocompact ℂ) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact _
  have he : smoothBeurling f=(fun z => (𝓕 (fun w => beurlingSymbol w*(𝓕 f) w)) (-z)) := by
    funext z
    rw [smoothBeurling_fourier,Real.fourierInv_eq_fourier_neg]
  rw [he]
  exact ht.comp (Homeomorph.neg ℂ).toCocompactMap.cocompact_tendsto'
lemma smoothBeurling_compatibility (f : SchwartzMap ℂ ℂ) (z : ℂ) :
    partialBar (smoothBeurling f) z=partialZ f z := by
  have hbar : partialBar (cauchyTransform f)=f := funext (fun z => (cauchyTransform_partials f z).1)
  have hz : partialZ (cauchyTransform f)=smoothBeurling f :=
    funext (fun z => (cauchyTransform_partials f z).2)
  rw [← hz,wirtinger_commute (contDiff_cauchyTransform f),hbar]
set_option maxHeartbeats 480000 in
theorem smooth_nonvanishing_factor (μ : SchwartzMap ℂ ℂ)
    (hcμ : HasCompactSupport (μ : ℂ → ℂ)) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ (h : SchwartzMap ℂ ℂ) (q : ℂ → ℂ), HasCompactSupport (h : ℂ → ℂ) ∧
      ContDiff ℝ ∞ q ∧ (∀ z, q z ≠ 0) ∧
      (∀ z, h z=μ z*q z) ∧ (∀ z, 1+smoothBeurling h z=q z) := by
  have hμ : ContDiff ℝ ∞ (μ : ℂ → ℂ) := μ.smooth ⊤
  let b : SchwartzMap ℂ ℂ := (hasCompactSupport_partialZ hcμ).toSchwartzMap (contDiff_partials hμ).1
  obtain ⟨w,hcw,hw⟩ := solve_compact_smooth_beltrami μ b hcμ
    (hasCompactSupport_partialZ hcμ) hk hk1 hb
  let q : ℂ → ℂ := fun z => Complex.exp (cauchyTransform w z)
  have hq : ContDiff ℝ ∞ q := (contDiff_cauchyTransform w).cexp
  have hc : HasCompactSupport (fun z => μ z*q z) := hcμ.mul_right
  let h : SchwartzMap ℂ ℂ := hc.toSchwartzMap (hμ.mul hq)
  refine ⟨h,q,hc,hq,fun z => Complex.exp_ne_zero _,fun z => rfl,?_⟩
  let g : ℂ → ℂ := fun z => q z-1-smoothBeurling h z
  have hg : ContDiff ℝ ∞ g := (hq.sub contDiff_const).sub (contDiff_smoothBeurling h)
  have hgz (z : ℂ) : partialBar g z=0 := by
    have hdq : DifferentiableAt ℝ q z := hq.differentiable (by simp) z
    have hdμ : DifferentiableAt ℝ (μ : ℂ → ℂ) z := hμ.differentiable (by simp) z
    have hdC : DifferentiableAt ℝ (cauchyTransform w) z :=
      (contDiff_cauchyTransform w).differentiable (by simp) z
    have hbq : partialBar q z=q z*w z := by
      rw [partials_exp hdC |>.2,(cauchyTransform_partials w z).1]
    have hpq : partialZ q z=q z*smoothBeurling w z := by
      rw [partials_exp hdC |>.1,(cauchyTransform_partials w z).2]
    have hwp : w z-μ z*smoothBeurling w z=partialZ μ z := hw z
    have hph : partialZ h z=partialZ μ z*q z+μ z*partialZ q z :=
      (partials_mul hdμ hdq).1
    change partialBar (fun z => (q z-1)-smoothBeurling h z) z=0
    rw [(partials_sub (f:=fun z => q z-1) (g:=smoothBeurling h) (hdq.sub (differentiableAt_const 1))
      ((contDiff_smoothBeurling h).differentiable (by simp) z)).2]
    rw [(partials_sub (g:=fun _ => (1:ℂ)) hdq (differentiableAt_const 1)).2,(partials_const 1 z).2,
      smoothBeurling_compatibility,hph,hbq,hpq]
    linear_combination q z*hwp
  have hqt : Tendsto q (cocompact ℂ) (𝓝 1) := by
    simpa [q, Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp (cauchyTransform_zero_at_infty w)
  have hgt : Tendsto g (cocompact ℂ) (𝓝 0) := by
    simpa [g] using (hqt.sub (tendsto_const_nhds (x:=(1:ℂ)))).sub (smoothBeurling_decay h)
  intro z
  have he := liouville_partialBar (hg.differentiable (by simp)) hgz hgt z
  change q z-1-smoothBeurling h z=0 at he
  linear_combination -he
lemma beltrami_fderiv_injective {F : ℂ → ℂ} {z μ : ℂ}
    (hμ : ‖μ‖ < 1) (he : partialBar F z=μ*partialZ F z)
    (hn : partialZ F z ≠ 0) : Function.Injective (fderiv ℝ F z) := by
  apply (fderiv ℝ F z).toLinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change fderiv ℝ F z v=0 at hv
  rw [fderiv_wirtinger,he] at hv
  have hv' : v+μ*star v=0 := by
    apply (mul_eq_zero.mp (show partialZ F z*(v+μ*star v)=0 by linear_combination hv)).resolve_left hn
  have hnorm : ‖v‖ ≤ ‖μ‖*‖v‖ := by
    have heq : v= -(μ*star v) := eq_neg_iff_add_eq_zero.mpr hv'
    nth_rw 1 [heq]
    simp
  have hz : ‖v‖=0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.mp hz
lemma localHomeomorph_of_beltrami {F : ℂ → ℂ} (hf : ContDiff ℝ ∞ F)
    (μ : ℂ → ℂ) (hb : ∀ z, ‖μ z‖ < 1)
    (he : ∀ z, partialBar F z=μ z*partialZ F z) (hn : ∀ z, partialZ F z ≠ 0) :
    IsLocalHomeomorphOn F univ := by
  intro z _
  have hi := beltrami_fderiv_injective (hb z) (he z) (hn z)
  let A : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective (fderiv ℝ F z)
    (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hd : HasFDerivAt F (A : ℂ →L[ℝ] ℂ) z :=
    (hf.differentiable (by simp) z).hasFDerivAt
  exact ⟨hf.contDiffAt.toOpenPartialHomeomorph F hd (by simp),
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),rfl⟩
lemma isProperMap_of_asymptotic_id {F : ℂ → ℂ} (hc : Continuous F)
    (ht : Tendsto (fun z => F z-z) (cocompact ℂ) (𝓝 0)) : IsProperMap F := by
  apply isProperMap_iff_tendsto_cocompact.mpr
  refine ⟨hc,?_⟩
  apply (show Tendsto (fun z => ‖F z‖) (cocompact ℂ) atTop →
    Tendsto F (cocompact ℂ) (cocompact ℂ) from fun h => by
      simpa only [← cobounded_eq_cocompact] using tendsto_norm_atTop_iff_cobounded.mp h)
  have he : ∀ᶠ z in cocompact ℂ, ‖F z-z‖ ≤ 1 :=
    (ht.norm.eventually (eventually_le_nhds (by norm_num : ‖(0:ℂ)‖ < 1)))
  have hn : Tendsto (fun z : ℂ => ‖z‖-1) (cocompact ℂ) atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right (cocompact ℂ) (-1)
      (tendsto_norm_cocompact_atTop (E:=ℂ))
  apply tendsto_atTop_mono' _ ?_ hn
  filter_upwards [he] with z hz
  have h := norm_sub_le (F z) (F z-z)
  have hh : F z-(F z-z)=z := by ring
  rw [hh] at h
  linarith
lemma global_homeomorph_of_proper_local {F : ℂ → ℂ} (hp : IsProperMap F)
    (hl : IsLocalHomeomorphOn F univ) : ∃ e : ℂ ≃ₜ ℂ, (e : ℂ → ℂ)=F := by
  have hcov : IsCoveringMap F := by
    apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
    apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    · intro z _
      apply (hp.isCompact_preimage isCompact_singleton).finite
      apply IsDiscrete.of_openPartialHomeomorph F subset_rfl
      intro x hx
      obtain ⟨e,he,hFe⟩ := hl x (mem_univ _)
      exact ⟨e,he,hFe.symm⟩
    · simpa only [preimage_univ] using hl
  obtain ⟨g,⟨hg0,hg⟩,huniq⟩ := hcov.existsUnique_continuousMap_lifts
    (ContinuousMap.id ℂ) (F 0) 0 rfl
  have hright : Function.RightInverse g F := fun x => congrFun hg x
  have hleft : Function.LeftInverse g F := by
    have he : F ∘ (g ∘ F)=F ∘ id := by ext x; exact hright (F x)
    have hh := hcov.eq_of_comp_eq (g.continuous.comp hp.continuous) continuous_id he 0 hg0
    exact fun x => congrFun hh x
  exact ⟨{ toFun := F
           invFun := g
           left_inv := hleft
           right_inv := hright
           continuous_toFun := hp.continuous
           continuous_invFun := g.continuous },rfl⟩
lemma contDiff_symm_beltrami (F : ℂ ≃ₜ ℂ) (hf : ContDiff ℝ ∞ (F : ℂ → ℂ))
    (μ : ℂ → ℂ) (hb : ∀ z, ‖μ z‖ < 1)
    (he : ∀ z, partialBar F z=μ z*partialZ F z) (hn : ∀ z, partialZ F z ≠ 0) :
    ContDiff ℝ ∞ (F.symm : ℂ → ℂ) := by
  let A (z : ℂ) : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective (fderiv ℝ F z)
    (LinearMap.ker_eq_bot.mpr (beltrami_fderiv_injective (hb z) (he z) (hn z)))
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (beltrami_fderiv_injective (hb z) (he z) (hn z))))
  exact F.contDiff_symm (f₀':=A) (fun z => (hf.differentiable (by simp) z).hasFDerivAt) hf
lemma smooth_beltrami_l2_bound (μ h : SchwartzMap ℂ ℂ)
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k)
    (he : ∀ z, h z-μ z*smoothBeurling h z=μ z) :
    ‖h.toLp 2 (μ:=volume)‖ ≤ ‖μ.toLp 2 (μ:=volume)‖/(1-k) := by
  obtain ⟨w,hw,hn,hunique⟩ := solve_beltrami_l2 μ μ.continuous.aestronglyMeasurable
    hk hk1 (.of_forall hb) (μ.toLp 2 (μ:=volume))
  have hh : h.toLp 2 (μ:=volume)-multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb)
      (beurling (h.toLp 2 (μ:=volume)))=μ.toLp 2 (μ:=volume) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (h.toLp 2 (μ:=volume))
      (multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling (h.toLp 2 (μ:=volume)))),
      multiplier_ae μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling (h.toLp 2 (μ:=volume))),
      h.coeFn_toLp 2 volume,μ.coeFn_toLp 2 volume,(schwartz_smoothL2 h).beurling.representative_ae]
      with z h1 h2 h3 h4 h5
    simp only [Pi.sub_apply] at h1
    rw [h1,h2,h3,h4,h5]
    exact he z
  rw [hunique _ hh]
  exact hn
set_option maxHeartbeats 480000 in
theorem smooth_principal_solution (μ : SchwartzMap ℂ ℂ)
    (hcμ : HasCompactSupport (μ : ℂ → ℂ)) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ (h : SchwartzMap ℂ ℂ) (F : ℂ ≃ₜ ℂ),
      HasCompactSupport (h : ℂ → ℂ) ∧
      (∀ z, F z=z+cauchyTransform h z) ∧
      ContDiff ℝ ∞ (F : ℂ → ℂ) ∧ ContDiff ℝ ∞ (F.symm : ℂ → ℂ) ∧
      (∀ z, partialBar F z=μ z*partialZ F z) ∧
      (∀ z, partialBar F z=h z ∧ partialZ F z=1+smoothBeurling h z) ∧
      ‖h.toLp 2 (μ:=volume)‖ ≤ ‖μ.toLp 2 (μ:=volume)‖/(1-k) := by
  obtain ⟨h,q,hch,hq,hqne,hh,hB⟩ := smooth_nonvanishing_factor μ hcμ hk hk1 hb
  let F : ℂ → ℂ := fun z => z+cauchyTransform h z
  have hF : ContDiff ℝ ∞ F := contDiff_id.add (contDiff_cauchyTransform h)
  have hp (z : ℂ) : partialBar F z=h z ∧ partialZ F z=1+smoothBeurling h z := by
    have hs := partials_add (f:=fun z : ℂ => z) (differentiableAt_id (𝕜:=ℝ))
      ((contDiff_cauchyTransform h).differentiable (by simp) z)
    refine ⟨?_,?_⟩
    · change partialBar (fun w => w+cauchyTransform h w) z=h z
      rw [hs.2,(partials_id z).2,(cauchyTransform_partials h z).1,zero_add]
    · change partialZ (fun w => w+cauchyTransform h w) z=1+smoothBeurling h z
      rw [hs.1,(partials_id z).1,(cauchyTransform_partials h z).2]
  have he (z : ℂ) : partialBar F z=μ z*partialZ F z := by rw [(hp z).1,(hp z).2,hB,hh]
  have hn (z : ℂ) : partialZ F z ≠ 0 := by rw [(hp z).2,hB]; exact hqne z
  have ht : Tendsto (fun z => F z-z) (cocompact ℂ) (𝓝 0) := by
    simpa [F] using cauchyTransform_zero_at_infty h
  obtain ⟨e,heF⟩ := global_homeomorph_of_proper_local
    (isProperMap_of_asymptotic_id hF.continuous ht)
    (localHomeomorph_of_beltrami hF μ (fun z => (hb z).trans_lt hk1) he hn)
  have heq (z : ℂ) : h z-μ z*smoothBeurling h z=μ z := by
    rw [hh]
    linear_combination -μ z*hB z
  refine ⟨h,e,hch,?_,?_,?_,?_,?_,smooth_beltrami_l2_bound μ h hk hk1 hb heq⟩
  · intro z; rw [heF]
  · simpa only [heF] using hF
  · apply contDiff_symm_beltrami e (by simpa only [heF] using hF) μ
      (fun z => (hb z).trans_lt hk1)
    · simpa only [heF] using he
    · simpa only [heF] using hn
  · simpa only [heF] using he
  · simpa only [heF] using hp
end CannonBeltrami
namespace CannonBeltrami
lemma partials_comp {F G : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ F (G z)) (hg : DifferentiableAt ℝ G z) :
    partialZ (F ∘ G) z=partialZ F (G z)*partialZ G z+partialBar F (G z)*star (partialBar G z) ∧
    partialBar (F ∘ G) z=partialZ F (G z)*partialBar G z+partialBar F (G z)*star (partialZ G z) := by
  have hd := (hf.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  constructor
  · change (fderiv ℝ (F ∘ G) z 1-Complex.I*fderiv ℝ (F ∘ G) z Complex.I)/2= _
    rw [hd]
    simp only [ContinuousLinearMap.comp_apply]
    rw [fderiv_wirtinger F (G z),fderiv_wirtinger F (G z)]
    simp only [partialZ,partialBar,map_div₀,map_add,map_mul,Complex.star_def,
      Complex.conj_I,map_ofNat]
    ring_nf
  · change (fderiv ℝ (F ∘ G) z 1+Complex.I*fderiv ℝ (F ∘ G) z Complex.I)/2= _
    rw [hd]
    simp only [ContinuousLinearMap.comp_apply]
    rw [fderiv_wirtinger F (G z),fderiv_wirtinger F (G z)]
    simp only [partialZ,partialBar,map_div₀,map_sub,map_mul,Complex.star_def,
      Complex.conj_I,map_ofNat]
    ring_nf
lemma inverse_partialBar (F : ℂ ≃ₜ ℂ) (hf : Differentiable ℝ (F : ℂ → ℂ))
    (hg : Differentiable ℝ (F.symm : ℂ → ℂ)) (μ : ℂ → ℂ)
    (he : ∀ z, partialBar F z=μ z*partialZ F z)
    (hn : ∀ z, partialZ F z ≠ 0) (z : ℂ) :
    partialBar F.symm z= -μ (F.symm z)*star (partialZ F.symm z) := by
  have hp := (partials_comp (hf (F.symm z)) (hg z)).2
  have hid : (F : ℂ → ℂ) ∘ F.symm=id := funext F.apply_symm_apply
  rw [hid] at hp
  change partialBar (fun w : ℂ => w) z = _ at hp
  rw [(partials_id z).2,he] at hp
  apply mul_left_cancel₀ (hn (F.symm z))
  linear_combination -hp
end CannonBeltrami
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace CannonBeltrami
lemma realCLM_det_wirtinger (D : ℂ →L[ℝ] ℂ) (a b : ℂ)
    (hD : ∀ v, D v=a*v+b*star v) :
    D.det = ‖a‖^2-‖b‖^2 := by
  change LinearMap.det (D : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  rw [Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe,
    Complex.coe_basisOneI,Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.coe_basisOneI_repr,hD,
    star_one,mul_one,Complex.star_def,Complex.conj_I]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im]
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply]
  ring
lemma realCLM_opNorm_wirtinger (D : ℂ →L[ℝ] ℂ) (a b : ℂ)
    (hD : ∀ v, D v=a*v+b*star v) : ‖D‖ ≤ ‖a‖+‖b‖ := by
  apply D.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  rw [hD]
  calc
    _ ≤ ‖a*v‖+‖b*star v‖ := norm_add_le _ _
    _ = (‖a‖+‖b‖)*‖v‖ := by simp only [norm_mul,norm_star]; ring
theorem wirtinger_energy_distortion (D : ℂ →L[ℝ] ℂ) (a b : ℂ)
    (hD : ∀ v, D v=a*v+b*star v) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hba : ‖b‖ ≤ k*‖a‖) :
    0 ≤ D.det ∧ ‖D‖^2 ≤ ((1+k)/(1-k))*|D.det| := by
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hnorm_sq : ‖b‖^2 ≤ k^2*‖a‖^2 := by
    simpa only [mul_pow] using (sq_le_sq₀ hb (mul_nonneg hk ha)).mpr hba
  have hk_sq : k^2 ≤ 1 := by nlinarith
  have hd := realCLM_det_wirtinger D a b hD
  have hdet : 0 ≤ D.det := by
    rw [hd]
    exact sub_nonneg.mpr (hnorm_sq.trans
      ((mul_le_mul_of_nonneg_right hk_sq (sq_nonneg ‖a‖)).trans_eq (one_mul _)))
  refine ⟨hdet,?_⟩
  rw [abs_of_nonneg hdet,hd]
  have hn := realCLM_opNorm_wirtinger D a b hD
  have hns : ‖D‖^2 ≤ (‖a‖+‖b‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg ha hb)).mpr hn
  have hprod : 0 ≤ (k*‖a‖-‖b‖)*(‖a‖+‖b‖) :=
    mul_nonneg (sub_nonneg.mpr hba) (add_nonneg ha hb)
  apply hns.trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr hk1)).mpr
  nlinarith
end CannonBeltrami
namespace CannonBeltrami
def twoPointNormalize (F : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ where
  toFun z := (F z-F 0)/(F 1-F 0)
  invFun w := F.symm ((F 1-F 0)*w+F 0)
  left_inv z := by
    have hc : F 1-F 0 ≠ 0 := sub_ne_zero.mpr (fun h => one_ne_zero (F.injective h))
    simp [mul_div_cancel₀ _ hc]
  right_inv w := by
    have hc : F 1-F 0 ≠ 0 := sub_ne_zero.mpr (fun h => one_ne_zero (F.injective h))
    simp [hc]
  continuous_toFun := (F.continuous.sub continuous_const).div_const _
  continuous_invFun := F.symm.continuous.comp ((continuous_const.mul continuous_id).add continuous_const)
@[simp] lemma twoPointNormalize_apply (F : ℂ ≃ₜ ℂ) (z : ℂ) :
    twoPointNormalize F z=(F z-F 0)/(F 1-F 0) := rfl
@[simp] lemma twoPointNormalize_symm_apply (F : ℂ ≃ₜ ℂ) (z : ℂ) :
    (twoPointNormalize F).symm z=F.symm ((F 1-F 0)*z+F 0) := rfl
end CannonBeltrami
end
end
end
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
lemma schwartz_principal_density_equation (μ h : SchwartzMap ℂ ℂ)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ z, ‖μ z‖ ≤ k)
    (he : ∀ z, h z-μ z*smoothBeurling h z=μ z) :
    h.toLp 2 (μ:=volume)-multiplier μ μ.continuous.aestronglyMeasurable hk
      (.of_forall hb) (beurling (h.toLp 2 (μ:=volume)))=μ.toLp 2 (μ:=volume) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (h.toLp 2 (μ:=volume))
    (multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb)
      (beurling (h.toLp 2 (μ:=volume)))),
    multiplier_ae μ μ.continuous.aestronglyMeasurable hk (.of_forall hb)
      (beurling (h.toLp 2 (μ:=volume))),
    h.coeFn_toLp 2 volume, μ.coeFn_toLp 2 volume,
    (schwartz_smoothL2 h).beurling.representative_ae] with z h1 h2 h3 h4 h5
  simp only [Pi.sub_apply] at h1
  rw [h1,h2,h3,h4,h5]
  exact he z
lemma principal_density_strong_convergence
    (μ : ℂ → ℂ) (ν : ℕ → ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume)
    (hn : ∀ n, AEStronglyMeasurable (ν n) volume)
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hc : ∀ n, ∀ᵐ z ∂volume, ‖ν n z‖ ≤ k)
    (ht : ∀ᵐ z ∂volume, Tendsto (fun n => ν n z) atTop (𝓝 (μ z)))
    (g b : PlaneL2) (gₙ bₙ : ℕ → PlaneL2)
    (he : g-multiplier μ hm hk hb (beurling g)=b)
    (heₙ : ∀ n, gₙ n-multiplier (ν n) (hn n) hk (hc n) (beurling (gₙ n))=bₙ n)
    (hlim : Tendsto bₙ atTop (𝓝 b)) : Tendsto gₙ atTop (𝓝 g) := by
  have hmul := multiplier_strong_convergence_filter ν μ hn hm hk hc hb ht (beurling g)
  have hbn := (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
  have hmn := (tendsto_iff_norm_sub_tendsto_zero.mp hmul)
  have hmajor := (hbn.add hmn).div_const (1-k)
  simp only [zero_add, zero_div] at hmajor
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hmajor
  exact beltrami_solution_difference μ (ν n) hm (hn n) hk hk1 hb (hc n)
    g (gₙ n) b (bₙ n) he (heₙ n)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
lemma compact_coefficient_memLp {μ : ℂ → ℂ} {K : Set ℂ} {k : ℝ}
    (hm : AEStronglyMeasurable μ volume) (hK : IsCompact K)
    (hk : 0 ≤ k) (hb : ∀ z, ‖μ z‖ ≤ k) (hs : ∀ z ∉ K, μ z = 0) :
    MemLp μ 2 volume := by
  have hB : MemLp (K.indicator (fun _ : ℂ => (k : ℂ))) 2 volume :=
    memLp_indicator_const 2 hK.measurableSet _ (Or.inr hK.measure_lt_top.ne)
  apply hB.of_le hm
  filter_upwards [] with z
  by_cases hz : z ∈ K
  · simpa only [indicator_of_mem hz, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hk] using hb z
  · simp only [hs z hz, norm_zero, indicator_of_notMem hz, le_refl]
lemma compact_coefficient_L2_convergence {μ : ℂ → ℂ} {ν : ℕ → ℂ → ℂ}
    {K : Set ℂ} {k : ℝ}
    (hm : AEStronglyMeasurable μ volume)
    (hn : ∀ n, AEStronglyMeasurable (ν n) volume)
    (hK : IsCompact K) (hk : 0 ≤ k)
    (hb : ∀ z, ‖μ z‖ ≤ k) (hc : ∀ n z, ‖ν n z‖ ≤ k)
    (hs : ∀ z ∉ K, μ z = 0) (ht : ∀ n z, z ∉ K → ν n z = 0)
    (hl : ∀ᵐ z ∂volume, Tendsto (fun n => ν n z) atTop (𝓝 (μ z))) :
    Tendsto (fun n => (compact_coefficient_memLp (hn n) hK hk (hc n) (ht n)).toLp (ν n))
      atTop (𝓝 ((compact_coefficient_memLp hm hK hk hb hs).toLp μ)) := by
  let hμ := compact_coefficient_memLp hm hK hk hb hs
  let hν := fun n => compact_coefficient_memLp (hn n) hK hk (hc n) (ht n)
  have hB : MemLp (K.indicator (fun _ : ℂ => ((2*k : ℝ) : ℂ))) 2 volume :=
    memLp_indicator_const 2 hK.measurableSet _ (Or.inr hK.measure_lt_top.ne)
  have hdom : ∀ n, ∀ᵐ z ∂volume,
      ‖(ν n - μ) z‖ ≤ ‖K.indicator (fun _ : ℂ => ((2*k : ℝ) : ℂ)) z‖ := by
    intro n
    filter_upwards [] with z
    by_cases hz : z ∈ K
    · simp only [Pi.sub_apply, indicator_of_mem hz, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2*k by linarith)]
      exact (norm_sub_le _ _).trans (by linarith [hc n z, hb z])
    · simp only [Pi.sub_apply, hs z hz, ht n z hz, sub_self, norm_zero,
        indicator_of_notMem hz, le_refl]
  have hzero := dominated_toLp_zero_filter (fun n => (hν n).sub hμ) hB hdom
    (hl.mono (fun z hz => by simpa only [Pi.sub_apply, sub_self] using hz.sub_const (μ z)))
  change Tendsto (fun n => (hν n).toLp (ν n) - hμ.toLp μ) atTop (𝓝 0) at hzero
  simpa only [zero_add, sub_add_cancel] using hzero.add_const (hμ.toLp μ)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
section
section
section
noncomputable section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
open Set Topology
namespace CannonContinuum
lemma clopen_neighborhood_of_component {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] (x : X) {U : Set X} (hU : IsOpen U)
    (hC : connectedComponent x ⊆ U) :
    ∃ W : Set X, IsClopen W ∧ x ∈ W ∧ W ⊆ U := by
  let S := {s : Set X // IsClopen s ∧ x ∈ s}
  have hnull : Uᶜ ∩ ⋂ s : S, (s : Set X) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen]
    exact disjoint_iff_inter_eq_empty.mp (disjoint_compl_left_iff_subset.mpr hC)
  obtain ⟨T, hT⟩ := hU.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun s : S => (s : Set X)) (fun s => s.property.1.isClosed)
    hnull
  refine ⟨⋂ s ∈ T, (s : Set X), isClopen_biInter_finset (fun s _ => s.property.1),
    mem_iInter₂.mpr (fun s _ => s.property.2), ?_⟩
  exact disjoint_compl_left_iff_subset.mp (disjoint_iff_inter_eq_empty.mpr hT)
theorem component_meets_level {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    (f : X → ℝ) (hf : Continuous f) (r : ℝ)
    (x : {z : X // r ≤ f z}) (hbelow : ∃ y : X, f y < r) :
    ∃ z ∈ connectedComponent x, f (z : X) = r := by
  let K : Set X := {z | r ≤ f z}
  have hK : IsClosed K := isClosed_le continuous_const hf
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  by_contra hn
  push Not at hn
  have hC : connectedComponent x ⊆ {z : K | r < f (z : X)} := by
    intro z hz
    exact lt_of_le_of_ne z.property (Ne.symm (hn z hz))
  obtain ⟨W, hW, hxW, hWU⟩ := clopen_neighborhood_of_component (X := K) x
    (isOpen_lt continuous_const (hf.comp continuous_subtype_val)) hC
  let V : Set X := Subtype.val '' W
  have hVc : IsClosed V := hK.isClosedMap_subtype_val W hW.isClosed
  have hVo : IsOpen V := by
    obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW.isOpen
    have hV : V = O ∩ {z | r < f z} := by
      ext z
      constructor
      · rintro ⟨z', hz', rfl⟩
        exact ⟨by simpa only [← hOW, mem_preimage] using hz', hWU hz'⟩
      · rintro ⟨hzO, hzr⟩
        refine ⟨⟨z, show r ≤ f z from hzr.le⟩, ?_, rfl⟩
        simpa only [← hOW, mem_preimage] using hzO
    rw [hV]
    exact hO.inter (isOpen_lt continuous_const hf)
  have hVall : V = univ := (show IsClopen V from ⟨hVc, hVo⟩).eq_univ ⟨x, x, hxW, rfl⟩
  obtain ⟨y, hy⟩ := hbelow
  have hyV : y ∈ V := by rw [hVall]; trivial
  obtain ⟨z, hz, hzy⟩ := hyV
  have := z.property
  rw [hzy] at this
  exact (not_lt_of_ge this) hy
end CannonContinuum
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
section
section
section
noncomputable section
noncomputable section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open Set Metric MeasureTheory Filter Complex
open scoped Topology
namespace CannonPlane
lemma integral_sq_cauchy {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    (∫ t in a..b, f t)^2 ≤ (b-a)*(∫ t in a..b, (f t)^2) := by
  let aa := ∫ t in a..b, f t
  let bb := ∫ t in a..b, (f t)^2
  let m := aa/(b-a)
  have hfi := hf.intervalIntegrable (μ := volume) a b
  have hf2 : IntervalIntegrable (fun t => (f t)^2) volume a b :=
    (hf.pow 2).intervalIntegrable a b
  have he : (∫ t in a..b, (f t-m)^2)=bb-2*m*aa+m^2*(b-a) := by
    calc
      _ = ∫ t in a..b, ((f t)^2-2*m*f t+m^2) :=
        intervalIntegral.integral_congr fun _ _ => by ring
      _ = bb-2*m*aa+m^2*(b-a) := by
        rw [intervalIntegral.integral_add (hf2.sub (hfi.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hf2 (hfi.const_mul _),intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp only [smul_eq_mul,aa,bb]
        ring
  have hp : 0 ≤ ∫ t in a..b, (f t-m)^2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  rw [he] at hp
  have ht : 0 < b-a := sub_pos.mpr hab
  have hid : (b-a)*(bb-2*m*aa+m^2*(b-a))=(b-a)*bb-aa^2 := by
    dsimp only [m]
    field_simp
    ring
  have h := mul_nonneg ht.le hp
  rw [hid] at h
  dsimp only [aa,bb] at h
  linarith
lemma polar_circle (p : ℝ × ℝ) : Complex.polarCoord.symm p=circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
lemma continuous_polar_circle : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
  simp only [circleMap]
  fun_prop
set_option maxHeartbeats 480000 in
lemma disk_polar_integral_zero {g : ℂ → ℝ} (hg : Continuous g) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in closedBall (0 : ℂ) R, g z) =
      ∫ r in (0 : ℝ)..R, r*(∫ t in (-Real.pi)..Real.pi, g (circleMap 0 r t)) := by
  let A : Set (ℝ × ℝ) := Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi
  let T : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi
  let q : ℝ × ℝ → ℝ := fun p => p.1*g (circleMap 0 p.1 p.2)
  have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioo
  have hT : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Ioo
  have hq : Continuous q := continuous_fst.mul (hg.comp continuous_polar_circle)
  have hi : IntegrableOn q A :=
    (hq.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have hid (p : ℝ × ℝ) : T.indicator
      (fun p => p.1*(closedBall (0 : ℂ) R).indicator g (Complex.polarCoord.symm p)) p =
      A.indicator q p := by
    by_cases ht : p ∈ T
    · rw [Set.indicator_of_mem ht]
      have hr : 0 < p.1 := ht.1
      have hc : Complex.polarCoord.symm p ∈ closedBall (0 : ℂ) R ↔ p.1 ≤ R := by
        simp only [mem_closedBall,dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hr]
      by_cases hle : p.1 ≤ R
      · rw [Set.indicator_of_mem (hc.mpr hle),Set.indicator_of_mem (show p ∈ A from ⟨⟨hr,hle⟩,ht.2⟩)]
        simp only [q,polar_circle]
      · rw [Set.indicator_of_notMem (not_iff_not.mpr hc |>.mpr hle),
          Set.indicator_of_notMem (show p ∉ A from fun hp => hle hp.1.2),mul_zero]
    · rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem
        (show p ∉ A from fun hp => ht ⟨hp.1.1,hp.2⟩)]
  calc
    _ = ∫ z, (closedBall (0 : ℂ) R).indicator g z := (integral_indicator measurableSet_closedBall).symm
    _ = ∫ p in T, p.1*(closedBall (0 : ℂ) R).indicator g (Complex.polarCoord.symm p) := by
      simpa only [T,smul_eq_mul,_root_.polarCoord] using
        (Complex.integral_comp_polarCoord_symm ((closedBall (0 : ℂ) R).indicator g)).symm
    _ = ∫ p, A.indicator q p := by rw [← integral_indicator hT]; exact integral_congr_ae (.of_forall hid)
    _ = ∫ p in A, q p := integral_indicator hA
    _ = ∫ r in Ioc (0 : ℝ) R, ∫ t in Ioo (-Real.pi) Real.pi, r*g (circleMap 0 r t) := by
      rw [Measure.volume_eq_prod] at hi ⊢
      exact setIntegral_prod q hi
    _ = ∫ r in (0 : ℝ)..R, r*(∫ t in (-Real.pi)..Real.pi, g (circleMap 0 r t)) := by
      rw [intervalIntegral.integral_of_le hR]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      dsimp only
      rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
lemma translated_disk_integral (g : ℂ → ℝ) (c : ℂ) (R : ℝ) :
    (∫ z in closedBall (0 : ℂ) R, g (c+z)) = ∫ z in closedBall c R, g z := by
  rw [← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall]
  calc
    _ = ∫ z, (closedBall c R).indicator g (c+z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      have he : c+z ∈ closedBall c R ↔ z ∈ closedBall (0 : ℂ) R := by
        simp only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero]
      by_cases hz : z ∈ closedBall (0 : ℂ) R
      · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (he.mpr hz)]
      · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem (not_iff_not.mpr he |>.mpr hz)]
    _ = _ := integral_add_left_eq_self _ c
lemma disk_polar_integral {g : ℂ → ℝ} (hg : Continuous g) (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in closedBall c R, g z) =
      ∫ r in (0 : ℝ)..R, r*(∫ t in (-Real.pi)..Real.pi, g (circleMap c r t)) := by
  rw [← translated_disk_integral g c R]
  have hc : Continuous (fun z : ℂ => g (c+z)) := hg.comp (continuous_const.add continuous_id)
  simpa only [circleMap,zero_add] using disk_polar_integral_zero hc hR
lemma continuous_circle_integral {g : ℂ → ℝ} (hg : Continuous g) (c : ℂ) :
    Continuous (fun r : ℝ => ∫ t in (-Real.pi)..Real.pi, g (circleMap c r t)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
  exact hg.comp (by simp only [circleMap]; fun_prop)
end CannonPlane
namespace CannonMetricQC
open MeasureTheory Set Metric Filter Function ContinuousLinearMap
open scoped Topology Convolution ENNReal NNReal
end CannonMetricQC
noncomputable section
namespace CannonMetricQC
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal NNReal
end CannonMetricQC
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace CannonMetricQC
end CannonMetricQC
namespace CannonMetricQC
open MeasureTheory Set Metric Filter Function ContinuousLinearMap
open scoped Topology Convolution ENNReal NNReal
end CannonMetricQC
namespace CannonMetricQC
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal
end CannonMetricQC
namespace CannonMetricQC
open MeasureTheory Filter
open scoped Topology
end CannonMetricQC
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace CannonRealPlane
lemma integral_sq_cauchy {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    (∫ t in a..b, f t)^2 ≤ (b-a)*(∫ t in a..b, (f t)^2) := by
  let aa := ∫ t in a..b, f t
  let bb := ∫ t in a..b, (f t)^2
  let m := aa/(b-a)
  have hfi := hf.intervalIntegrable (μ := volume) a b
  have hf2 : IntervalIntegrable (fun t => (f t)^2) volume a b :=
    (hf.pow 2).intervalIntegrable a b
  have he : (∫ t in a..b, (f t-m)^2)=bb-2*m*aa+m^2*(b-a) := by
    calc
      _ = ∫ t in a..b, ((f t)^2-2*m*f t+m^2) :=
        intervalIntegral.integral_congr fun _ _ => by ring
      _ = bb-2*m*aa+m^2*(b-a) := by
        rw [intervalIntegral.integral_add (hf2.sub (hfi.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hf2 (hfi.const_mul _),intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp only [smul_eq_mul,aa,bb]
        ring
  have hp : 0 ≤ ∫ t in a..b, (f t-m)^2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  rw [he] at hp
  have ht : 0 < b-a := sub_pos.mpr hab
  have hid : (b-a)*(bb-2*m*aa+m^2*(b-a))=(b-a)*bb-aa^2 := by
    dsimp only [m]
    field_simp
    ring
  have h := mul_nonneg ht.le hp
  rw [hid] at h
  dsimp only [aa,bb] at h
  linarith
lemma line_energy_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {q : ℝ → ℝ}
    (hq : Continuous q) (hp : ∀ x, 0 ≤ q x) (hb : ∀ x, ‖deriv f x‖ ≤ q x)
    {a b x y : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x-f y‖^2 ≤ (b-a)*(∫ t in a..b, (q t)^2) := by
  have hbound (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      ‖f y-f x‖ ≤ ∫ t in a..b, q t := by
    apply (norm_sub_le_integral_of_norm_deriv_le_of_le hxy hf.continuous.continuousOn
      (hf.differentiable (by simp)).differentiableOn (.of_forall (fun t _ => hb t))
      (hq.intervalIntegrable x y)).trans
    exact intervalIntegral.integral_mono_interval hx.1 hxy hy.2 (.of_forall hp)
      (hq.intervalIntegrable a b)
  have h : ‖f x-f y‖ ≤ ∫ t in a..b, q t := by
    rcases le_total x y with hxy | hyx
    · rw [norm_sub_rev]; exact hbound x y hx hy hxy
    · exact hbound y x hy hx hyx
  have hn : 0 ≤ ∫ t in a..b, q t := intervalIntegral.integral_nonneg hab.le (fun t _ => hp t)
  exact ((sq_le_sq₀ (norm_nonneg _) hn).mpr h).trans (integral_sq_cauchy hq hab)
lemma continuous_line_integral {q : ℝ × ℝ → ℝ} (hq : Continuous q) (a b : ℝ) :
    Continuous (fun x => ∫ y in Icc a b, q (x,y)) :=
  continuous_parametric_integral_of_continuous (f:=fun x y => q (x,y)) hq isCompact_Icc
lemma exists_line_below_average {f : ℝ → ℝ} (hf : Continuous f) {a b E : ℝ}
    (hab : a < b) (hE : (∫ x in Icc a b, f x) ≤ E) :
    ∃ x ∈ Icc a b, f x ≤ E/(b-a) := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,left_mem_Icc.mpr hab.le⟩ hf.continuousOn
  refine ⟨x,hx,(le_div_iff₀ (sub_pos.mpr hab)).mpr ?_⟩
  have hm : (b-a)*f x ≤ ∫ t in Icc a b, f t := by
    calc
      _ = ∫ _t in Icc a b, f x := by simp [Real.volume_real_Icc,hab.le,smul_eq_mul]
      _ ≤ _ := setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
        (hf.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc (fun t ht => hmin ht)
  linarith
lemma rectangle_fubini {q : ℝ × ℝ → ℝ} (hq : Continuous q) (a b : ℝ) :
    (∫ p in Icc a b ×ˢ Icc a b, q p) = ∫ x in Icc a b, ∫ y in Icc a b, q (x,y) := by
  have hi : IntegrableOn q (Icc a b ×ˢ Icc a b) volume :=
    hq.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hi ⊢
  exact setIntegral_prod q hi
lemma rectangle_fubini_swap {q : ℝ × ℝ → ℝ} (hq : Continuous q) (a b : ℝ) :
    (∫ p in Icc a b ×ˢ Icc a b, q p) = ∫ y in Icc a b, ∫ x in Icc a b, q (x,y) := by
  rw [rectangle_fubini hq]
  have hi : IntegrableOn q (Icc a b ×ˢ Icc a b) volume :=
    hq.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hi
  change Integrable q ((volume.prod volume).restrict (Icc a b ×ˢ Icc a b)) at hi
  rw [← Measure.prod_restrict (Icc a b) (Icc a b)] at hi
  exact integral_integral_swap hi
lemma vertical_slice_energy {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {a b x y y' : ℝ} (hab : a < b) (hy : y ∈ Icc a b) (hy' : y' ∈ Icc a b) :
    ‖u (x,y)-u (x,y')‖^2 ≤ (b-a)*(∫ t in Icc a b, ‖fderiv ℝ u (x,t)‖^2) := by
  have hf : ContDiff ℝ 1 (fun t : ℝ => u (x,t)) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hq : Continuous (fun t : ℝ => ‖fderiv ℝ u (x,t)‖) :=
    ((hu.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).norm
  have hd (t : ℝ) : ‖deriv (fun s : ℝ => u (x,s)) t‖ ≤ ‖fderiv ℝ u (x,t)‖ := by
    have hs : HasDerivAt (fun s : ℝ => (x,s)) (0,1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have H := (hu.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t hs
    simp only [Function.comp_def] at H
    rw [H.deriv]
    simpa using ContinuousLinearMap.le_opNorm (fderiv ℝ u (x,t)) (0,1)
  have H := line_energy_bound hf hq (fun t => norm_nonneg _) hd hab hy hy'
  rw [intervalIntegral.integral_of_le hab.le,← integral_Icc_eq_integral_Ioc] at H
  exact H
lemma horizontal_slice_energy {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {a b x x' y : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (hx' : x' ∈ Icc a b) :
    ‖u (x,y)-u (x',y)‖^2 ≤ (b-a)*(∫ t in Icc a b, ‖fderiv ℝ u (t,y)‖^2) := by
  have hf : ContDiff ℝ 1 (fun t : ℝ => u (t,y)) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hq : Continuous (fun t : ℝ => ‖fderiv ℝ u (t,y)‖) :=
    ((hu.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).norm
  have hd (t : ℝ) : ‖deriv (fun s : ℝ => u (s,y)) t‖ ≤ ‖fderiv ℝ u (t,y)‖ := by
    have hs : HasDerivAt (fun s : ℝ => (s,y)) (1,0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have H := (hu.differentiable (by simp) (t,y)).hasFDerivAt.comp_hasDerivAt t hs
    simp only [Function.comp_def] at H
    rw [H.deriv]
    simpa using ContinuousLinearMap.le_opNorm (fderiv ℝ u (t,y)) (1,0)
  have H := line_energy_bound hf hq (fun t => norm_nonneg _) hd hab hx hx'
  rw [intervalIntegral.integral_of_le hab.le,← integral_Icc_eq_integral_Ioc] at H
  exact H
def RectCrossing (u : ℝ × ℝ → ℝ) (c : ℝ) (A B δ : ℝ) : Prop :=
  ∃ a b : ℝ, a ∈ Icc A B ∧ b ∈ Icc A B ∧ δ ≤ b-a ∧
    ((∀ t ∈ Icc a b, ∃ y ∈ Icc A B, u (t,y)=c) ∨
     (∀ t ∈ Icc a b, ∃ x ∈ Icc A B, u (x,t)=c))
lemma norm_sq_triangle (a b c : ℝ) : ‖a-c‖^2 ≤ 2*‖a-b‖^2+2*‖b-c‖^2 := by
  have h := norm_sub_le_norm_sub_add_norm_sub a b c
  have hsq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
  nlinarith [sq_nonneg (‖a-b‖-‖b-c‖)]
set_option maxHeartbeats 480000 in
theorem rectangle_capacity_bound {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {A B δ : ℝ} (hAB : A < B) (hδ : 0 < δ)
    (h0 : RectCrossing u 0 A B δ) (h1 : RectCrossing u 1 A B δ) :
    1 ≤ 8*((B-A)/δ+1)*(∫ p in Icc A B ×ˢ Icc A B, ‖fderiv ℝ u p‖^2) := by
  let q (p : ℝ × ℝ) := ‖fderiv ℝ u p‖^2
  let E := ∫ p in Icc A B ×ˢ Icc A B, q p
  let V (x : ℝ) := ∫ y in Icc A B, q (x,y)
  let H (y : ℝ) := ∫ x in Icc A B, q (x,y)
  have hq : Continuous q := (hu.continuous_fderiv (by simp)).norm.pow 2
  have hV : Continuous V := continuous_line_integral hq A B
  have hH : Continuous H := continuous_line_integral (hq.comp continuous_swap) A B
  have hqp (p : ℝ × ℝ) : 0 ≤ q p := sq_nonneg _
  have hVp (x : ℝ) : 0 ≤ V x := integral_nonneg (fun y => hqp _)
  have hHp (y : ℝ) : 0 ≤ H y := integral_nonneg (fun x => hqp _)
  have hEp : 0 ≤ E := integral_nonneg hqp
  have hEV : (∫ x in Icc A B, V x)=E := (rectangle_fubini hq A B).symm
  have hEH : (∫ y in Icc A B, H y)=E := (rectangle_fubini_swap hq A B).symm
  obtain ⟨x,hx,hxE⟩ := exists_line_below_average hV hAB hEV.le
  obtain ⟨y,hy,hyE⟩ := exists_line_below_average hH hAB hEH.le
  have hcross (c : ℝ) (hc : RectCrossing u c A B δ) :
      ‖u (x,y)-c‖^2 ≤ 2*((B-A)/δ+1)*E := by
    obtain ⟨a,b,ha,hb,hspan,hcross⟩ := hc
    have hab : a < b := by linarith
    have hsub : Icc a b ⊆ Icc A B := Icc_subset_Icc ha.1 hb.2
    rcases hcross with hvertical | hhorizontal
    · have hint : (∫ t in Icc a b, V t) ≤ E := by
        rw [← hEV]
        exact setIntegral_mono_set (hV.continuousOn.integrableOn_compact isCompact_Icc)
          (.of_forall hVp) (.of_forall hsub)
      obtain ⟨t,ht,htE⟩ := exists_line_below_average hV hab hint
      have htE' : V t ≤ E/δ := htE.trans (div_le_div_of_nonneg_left hEp hδ hspan)
      obtain ⟨s,hs,heq⟩ := hvertical t ht
      have hv := vertical_slice_energy hu hAB hy hs (x:=t)
      have hh := horizontal_slice_energy hu hAB hx (hsub ht) (y:=y)
      have htri := norm_sq_triangle (u (x,y)) (u (t,y)) (u (t,s))
      rw [heq] at htri hv
      change ‖u (t,y)-c‖^2 ≤ (B-A)*V t at hv
      change ‖u (x,y)-u (t,y)‖^2 ≤ (B-A)*H y at hh
      have hv' := hv.trans (mul_le_mul_of_nonneg_left htE' (sub_pos.mpr hAB).le)
      have hh' := hh.trans (mul_le_mul_of_nonneg_left hyE (sub_pos.mpr hAB).le)
      rw [mul_div_cancel₀ _ (sub_pos.mpr hAB).ne'] at hh'
      have hid : (B-A)*(E/δ)=((B-A)/δ)*E := by ring
      rw [hid] at hv'
      nlinarith
    · have hint : (∫ t in Icc a b, H t) ≤ E := by
        rw [← hEH]
        exact setIntegral_mono_set (hH.continuousOn.integrableOn_compact isCompact_Icc)
          (.of_forall hHp) (.of_forall hsub)
      obtain ⟨t,ht,htE⟩ := exists_line_below_average hH hab hint
      have htE' : H t ≤ E/δ := htE.trans (div_le_div_of_nonneg_left hEp hδ hspan)
      obtain ⟨s,hs,heq⟩ := hhorizontal t ht
      have hv := vertical_slice_energy hu hAB hy (hsub ht) (x:=x)
      have hh := horizontal_slice_energy hu hAB hx hs (y:=t)
      have htri := norm_sq_triangle (u (x,y)) (u (x,t)) (u (s,t))
      rw [heq] at htri hh
      change ‖u (x,y)-u (x,t)‖^2 ≤ (B-A)*V x at hv
      change ‖u (x,t)-c‖^2 ≤ (B-A)*H t at hh
      have hv' := hv.trans (mul_le_mul_of_nonneg_left hxE (sub_pos.mpr hAB).le)
      have hh' := hh.trans (mul_le_mul_of_nonneg_left htE' (sub_pos.mpr hAB).le)
      rw [mul_div_cancel₀ _ (sub_pos.mpr hAB).ne'] at hv'
      have hid : (B-A)*(E/δ)=((B-A)/δ)*E := by ring
      rw [hid] at hh'
      nlinarith
  have H0 := hcross 0 h0
  have H1 := hcross 1 h1
  have ht := norm_sq_triangle (0:ℝ) (u (x,y)) 1
  simp only [zero_sub,norm_neg,norm_one,one_pow] at ht
  simp only [sub_zero] at H0
  change 1 ≤ 8*((B-A)/δ+1)*E
  nlinarith
lemma preconnected_rectCrossing {u : ℝ × ℝ → ℝ} {c : ℝ}
    {E : Set (ℝ × ℝ)} (hEc : IsPreconnected E) {A B δ : ℝ}
    (hbox : E ⊆ Icc A B ×ˢ Icc A B) (hu : ∀ p ∈ E, u p=c)
    {p q : ℝ × ℝ} (hp : p ∈ E) (hq : q ∈ E) (hd : δ ≤ dist p q) :
    RectCrossing u c A B δ := by
  have hpB := hbox hp
  have hqB := hbox hq
  have hd' : δ ≤ dist p.1 q.1 ∨ δ ≤ dist p.2 q.2 := by
    simpa only [Prod.dist_eq,le_max_iff] using hd
  have hcases (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hfB : ∀ r ∈ E, f r ∈ Icc A B)
      (hh : δ ≤ dist (f p) (f q)) :
      ∃ a b : ℝ, a ∈ Icc A B ∧ b ∈ Icc A B ∧ δ ≤ b-a ∧
        (∀ t ∈ Icc a b, ∃ r ∈ E, f r=t) := by
    rw [Real.dist_eq] at hh
    rcases le_total (f p) (f q) with hle | hle
    · refine ⟨f p,f q,hfB p hp,hfB q hq,?_,?_⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hh
        linarith
      · intro t ht
        exact hEc.intermediate_value hp hq hf.continuousOn ht
    · refine ⟨f q,f p,hfB q hq,hfB p hp,?_,?_⟩
      · simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using hh
      · intro t ht
        exact hEc.intermediate_value hq hp hf.continuousOn ht
  rcases hd' with hdx | hdy
  · obtain ⟨a,b,ha,hb,hab,hfill⟩ := hcases Prod.fst continuous_fst (fun r hr => (hbox hr).1) hdx
    refine ⟨a,b,ha,hb,hab,Or.inl ?_⟩
    intro t ht
    obtain ⟨r,hr,heq⟩ := hfill t ht
    refine ⟨r.2,(hbox hr).2,?_⟩
    rw [← heq]
    exact hu r hr
  · obtain ⟨a,b,ha,hb,hab,hfill⟩ := hcases Prod.snd continuous_snd (fun r hr => (hbox hr).2) hdy
    refine ⟨a,b,ha,hb,hab,Or.inr ?_⟩
    intro t ht
    obtain ⟨r,hr,heq⟩ := hfill t ht
    refine ⟨r.1,(hbox hr).1,?_⟩
    rw [← heq]
    exact hu r hr
theorem continuum_capacity_bound {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {E F : Set (ℝ × ℝ)} (hEc : IsPreconnected E) (hFc : IsPreconnected F)
    {A B δ : ℝ} (hAB : A < B) (hδ : 0 < δ)
    (hEB : E ⊆ Icc A B ×ˢ Icc A B) (hFB : F ⊆ Icc A B ×ˢ Icc A B)
    (hE : ∀ p ∈ E, u p=0) (hF : ∀ p ∈ F, u p=1)
    (hdE : ∃ p ∈ E, ∃ q ∈ E, δ ≤ dist p q)
    (hdF : ∃ p ∈ F, ∃ q ∈ F, δ ≤ dist p q) :
    1 ≤ 8*((B-A)/δ+1)*(∫ p in Icc A B ×ˢ Icc A B, ‖fderiv ℝ u p‖^2) := by
  obtain ⟨p,hp,q,hq,hd⟩ := hdE
  obtain ⟨r,hr,s,hs,hd'⟩ := hdF
  exact rectangle_capacity_bound hu hAB hδ
    (preconnected_rectCrossing hEc hEB hE hp hq hd)
    (preconnected_rectCrossing hFc hFB hF hr hs hd')
end CannonRealPlane
end
end
end
end
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace CannonPlane
open Set Metric MeasureTheory
lemma realProd_to_complex_norm (p : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm p‖ ≤ 2*‖p‖ := by
  rw [Complex.equivRealProdCLM_symm_apply]
  calc
    _ ≤ ‖(p.1:ℂ)‖+‖(p.2:ℂ)*Complex.I‖ := norm_add_le _ _
    _ = ‖p.1‖+‖p.2‖ := by simp
    _ ≤ 2*‖p‖ := by have h1 := norm_fst_le p; have h2 := norm_snd_le p; linarith
lemma realProd_to_complex_opNorm : ‖(Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)‖ ≤ 2 := by
  exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) realProd_to_complex_norm
def planeBox (R : ℝ) : Set ℂ := Complex.equivRealProdCLM ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R)
lemma planeBox_compact (R : ℝ) : IsCompact (planeBox R) :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
lemma closedBall_subset_planeBox (R : ℝ) : closedBall (0:ℂ) R ⊆ planeBox R := by
  intro z hz
  have hz' : ‖z‖ ≤ R := by simpa using hz
  have hr := Complex.abs_re_le_norm z |>.trans hz'
  have hi := Complex.abs_im_le_norm z |>.trans hz'
  exact ⟨abs_le.mp hr,abs_le.mp hi⟩
lemma coordinate_energy_bound (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) (R : ℝ) :
    (∫ p in Icc (-R) R ×ˢ Icc (-R) R, ‖fderiv ℝ (u ∘ Complex.equivRealProdCLM.symm) p‖^2) ≤
      4*(∫ z in planeBox R, ‖fderiv ℝ u z‖^2) := by
  let e := Complex.equivRealProdCLM.symm
  let S := Icc (-R) R ×ˢ Icc (-R) R
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcomp : ContDiff ℝ 1 (u ∘ e) := hu.comp e.contDiff
  have hq : Continuous (fun p => ‖fderiv ℝ u (e p)‖^2) :=
    ((hu.continuous_fderiv (by simp)).comp e.continuous).norm.pow 2
  have hchange : (∫ z in planeBox R, ‖fderiv ℝ u z‖^2) =
      ∫ p in S, ‖fderiv ℝ u (e p)‖^2 := by
    have H := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun p => ‖fderiv ℝ u (e p)‖^2) S
    simpa only [Complex.measurableEquivRealProd,Homeomorph.toMeasurableEquiv_coe,
      ContinuousLinearEquiv.coe_toHomeomorph,ContinuousLinearEquiv.symm_apply_apply,e,planeBox] using H
  rw [hchange,← integral_const_mul]
  apply setIntegral_mono_on
    ((hcomp.continuous_fderiv (by simp)).norm.pow 2 |>.continuousOn.integrableOn_compact hS)
    ((hq.const_mul 4).continuousOn.integrableOn_compact hS) hS.measurableSet
  intro p hp
  change ‖fderiv ℝ (u ∘ e) p‖^2 ≤ 4*‖fderiv ℝ u (e p)‖^2
  rw [fderiv_comp p (hu.differentiable (by simp) (e p)) e.differentiableAt,e.fderiv]
  have hc := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ u (e p)) e.toContinuousLinearMap
  have hn := hc.trans (mul_le_mul_of_nonneg_left realProd_to_complex_opNorm (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖fderiv ℝ u (e p)‖*2)).mpr hn
  nlinarith
set_option maxHeartbeats 480000 in
theorem plane_continuum_capacity (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u)
    {E F : Set ℂ} (hEc : IsPreconnected E) (hFc : IsPreconnected F)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hEB : E ⊆ closedBall 0 R) (hFB : F ⊆ closedBall 0 R)
    (hE : ∀ z ∈ E, u z=0) (hF : ∀ z ∈ F, u z=1)
    (hdE : ∃ p ∈ E, ∃ q ∈ E, δ ≤ dist p q)
    (hdF : ∃ p ∈ F, ∃ q ∈ F, δ ≤ dist p q) :
    1 ≤ 32*(4*R/δ+1)*(∫ z in planeBox R, ‖fderiv ℝ u z‖^2) := by
  let e := Complex.equivRealProdCLM
  have hwide (T : Set ℂ) (hT : ∃ p ∈ T, ∃ q ∈ T, δ ≤ dist p q) :
      ∃ p ∈ e '' T, ∃ q ∈ e '' T, δ/2 ≤ dist p q := by
    obtain ⟨p,hp,q,hq,hd⟩ := hT
    refine ⟨e p,⟨p,hp,rfl⟩,e q,⟨q,hq,rfl⟩,?_⟩
    have hh := realProd_to_complex_norm (e p-e q)
    rw [map_sub,e.symm_apply_apply,e.symm_apply_apply] at hh
    rw [dist_eq_norm] at hd ⊢
    linarith
  have hbox (T : Set ℂ) (hT : T ⊆ closedBall 0 R) :
      e '' T ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    rintro p ⟨z,hz,rfl⟩
    exact closedBall_subset_planeBox R (hT hz)
  have H := CannonRealPlane.continuum_capacity_bound (hu.comp e.symm.contDiff)
    (hEc.image e e.continuous.continuousOn) (hFc.image e e.continuous.continuousOn)
    (by linarith : -R < R) (by positivity : 0 < δ/2) (hbox E hEB) (hbox F hFB)
    (by rintro p ⟨z,hz,rfl⟩; simpa only [Function.comp_apply,e.symm_apply_apply] using hE z hz)
    (by rintro p ⟨z,hz,rfl⟩; simpa only [Function.comp_apply,e.symm_apply_apply] using hF z hz)
    (hwide E hdE) (hwide F hdF)
  have henergy := coordinate_energy_bound u hu R
  have hC : 0 ≤ 8*((R- -R)/(δ/2)+1) := by
    have : 0 ≤ R- -R := by linarith
    positivity
  have hh := mul_le_mul_of_nonneg_left henergy hC
  have hid : 8*((R- -R)/(δ/2)+1)*4=32*(4*R/δ+1) := by ring
  rw [← mul_assoc,hid] at hh
  exact H.trans hh
end CannonPlane
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace CannonPlane
lemma smoothTransition_deriv_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv Real.smoothTransition t=0 := by
  rcases ht with ht | ht
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with x hx
      exact Real.smoothTransition.zero_of_nonpos hx.le
    simpa only [deriv_const] using he.deriv_eq
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1:ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      exact Real.smoothTransition.one_of_one_le hx.le
    simpa only [deriv_const] using he.deriv_eq
lemma smoothTransition_deriv_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hc : Continuous (fun t => |deriv Real.smoothTransition t|) :=
    (Real.smoothTransition.contDiff (n:=1) |>.continuous_deriv (by simp)).abs
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image hc.continuousOn
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro t
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · exact (hC ⟨t,ht,rfl⟩).trans (le_max_left _ _)
  · have ht' : t < 0 ∨ 1 < t := by simpa only [mem_Icc,not_and_or,not_le] using ht
    rw [smoothTransition_deriv_zero ht',abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)
def annularCutoff (r R : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (Real.log (‖z‖/r)/Real.log (R/r))
lemma annularCutoff_inner {r R : ℝ} (hr : 0 < r) (hrR : r < R) {z : ℂ} (hz : ‖z‖ ≤ r) :
    annularCutoff r R z=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hL : 0 < Real.log (R/r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  apply div_nonpos_of_nonpos_of_nonneg _ hL.le
  exact Real.log_nonpos (div_nonneg (norm_nonneg _) hr.le) ((div_le_one hr).mpr hz)
lemma annularCutoff_outer {r R : ℝ} (hr : 0 < r) (hrR : r < R) {z : ℂ} (hz : R ≤ ‖z‖) :
    annularCutoff r R z=1 := by
  apply Real.smoothTransition.one_of_one_le
  have hL : 0 < Real.log (R/r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  apply (one_le_div hL).mpr
  exact Real.log_le_log (div_pos (hr.trans hrR) hr) (div_le_div_of_nonneg_right hz hr.le)
lemma annularCutoff_contDiff {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ContDiff ℝ ∞ (annularCutoff r R) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z=0
  · subst z
    have he : annularCutoff r R =ᶠ[𝓝 (0:ℂ)] fun _ => (0:ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with z hz
      apply annularCutoff_inner hr hrR
      exact (show ‖z‖ < r by simpa only [mem_ball,dist_zero_right] using hz).le
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact Real.smoothTransition.contDiffAt.comp z
      (((contDiffAt_id.norm ℝ hz).div_const r).log (div_ne_zero (norm_ne_zero_iff.mpr hz) hr.ne') |>.div_const _)
lemma annularCutoff_fderiv_zero_inner {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {z : ℂ} (hz : ‖z‖ < r) : fderiv ℝ (annularCutoff r R) z=0 := by
  have he : annularCutoff r R =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    exact annularCutoff_inner hr hrR hw.le
  simpa only [fderiv_const_apply] using he.fderiv_eq (𝕜:=ℝ)
lemma annularCutoff_fderiv_zero_outer {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {z : ℂ} (hz : R < ‖z‖) : fderiv ℝ (annularCutoff r R) z=0 := by
  have he : annularCutoff r R =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact annularCutoff_outer hr hrR hw.le
  simpa only [fderiv_const_apply] using he.fderiv_eq (𝕜:=ℝ)
lemma annularCutoff_fderiv_bound {r R C : ℝ} (hr : 0 < r) (hrR : r < R)
    (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C) {z : ℂ} (hz : z ≠ 0) :
    ‖fderiv ℝ (annularCutoff r R) z‖ ≤ C/(Real.log (R/r)*‖z‖) := by
  let L := Real.log (R/r)
  have hL : 0 < L := Real.log_pos ((one_lt_div hr).mpr hrR)
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) z :=
    (contDiffAt_id.norm ℝ hz : ContDiffAt ℝ 1 (fun w : ℂ => ‖w‖) z).differentiableAt (by simp)
  have hdiv : HasFDerivAt (fun w : ℂ => ‖w‖/r) (r⁻¹ • fderiv ℝ (fun w : ℂ => ‖w‖) z) z := by
    simpa only [Pi.smul_def,smul_eq_mul,div_eq_mul_inv,mul_comm] using hn.hasFDerivAt.const_smul r⁻¹
  have hlog := (Real.hasDerivAt_log (div_ne_zero hzn.ne' hr.ne')).comp_hasFDerivAt z hdiv
  have hscale : HasFDerivAt (fun w : ℂ => Real.log (‖w‖/r)/L)
      (L⁻¹ • ((‖z‖/r)⁻¹ • (r⁻¹ • fderiv ℝ (fun w : ℂ => ‖w‖) z))) z := by
    simpa only [Function.comp_def,Pi.smul_def,smul_eq_mul,div_eq_mul_inv,mul_comm] using hlog.const_smul L⁻¹
  have ht := (Real.smoothTransition.contDiff (n:=1) |>.differentiable (by simp) (Real.log (‖z‖/r)/L)).hasDerivAt
  have hd := ht.comp_hasFDerivAt z hscale
  change HasFDerivAt (annularCutoff r R) _ z at hd
  rw [hd.fderiv]
  simp only [norm_smul,Real.norm_eq_abs]
  rw [norm_fderiv_norm hn]
  simp only [abs_inv,abs_of_pos hr,abs_of_pos hL,abs_of_pos (div_pos hzn hr)]
  calc
    _ = |deriv Real.smoothTransition (Real.log (‖z‖/r)/L)|/(L*‖z‖) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (hC _) (mul_pos hL hzn).le
end CannonPlane
end
end
end
end
end
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace CannonPlane
open Complex
set_option maxHeartbeats 480000 in
theorem annularCutoff_energy {r R C : ℝ} (hr : 0 < r) (hrR : 2*r ≤ R)
    (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C) :
    (∫ z in closedBall (0:ℂ) R, ‖fderiv ℝ (annularCutoff r R) z‖^2) ≤
      4*Real.pi*C^2/Real.log (R/r) := by
  have hrR' : r < R := by linarith
  let L := Real.log (R/r)
  have hL : 0 < L := Real.log_pos ((one_lt_div hr).mpr hrR')
  let q (z : ℂ) := ‖fderiv ℝ (annularCutoff r R) z‖^2
  have hq : Continuous q := ((annularCutoff_contDiff hr hrR').continuous_fderiv (by simp)).norm.pow 2
  let e (ρ : ℝ) := ρ*(∫ t in (-Real.pi)..Real.pi, q (circleMap 0 ρ t))
  have he : Continuous e := continuous_id.mul (continuous_circle_integral hq 0)
  have hzero (ρ : ℝ) (hρ : ρ ∈ Icc 0 (r/2)) : e ρ=0 := by
    dsimp only [e]
    have heq : (∫ t in (-Real.pi)..Real.pi, q (circleMap 0 ρ t))=0 := by
      apply (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
      intro _ _
      dsimp only [q]
      rw [annularCutoff_fderiv_zero_inner hr hrR']
      · simp
      · rw [norm_circleMap_zero,abs_of_nonneg hρ.1]
        linarith [hρ.2]
    rw [heq,mul_zero]
  have hsmall : (∫ ρ in (0:ℝ)..(r/2), e ρ)=0 := by
    apply (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
    intro ρ hρ
    rw [uIcc_of_le (by positivity)] at hρ
    exact hzero ρ hρ
  have hbound (ρ : ℝ) (hρ : 0 < ρ) :
      e ρ ≤ (2*Real.pi*C^2/L^2)*ρ⁻¹ := by
    have hang : (∫ t in (-Real.pi)..Real.pi, q (circleMap 0 ρ t)) ≤
        (2*Real.pi)*(C/(L*ρ))^2 := by
      calc
        _ ≤ ∫ _t in (-Real.pi)..Real.pi, (C/(L*ρ))^2 := by
          apply intervalIntegral.integral_mono_on (neg_le_self Real.pi_pos.le)
            ((hq.comp (continuous_circleMap 0 ρ)).intervalIntegrable _ _) intervalIntegrable_const
          intro angle _
          have hn : ‖circleMap 0 ρ angle‖=ρ := by rw [norm_circleMap_zero,abs_of_pos hρ]
          have hz : circleMap 0 ρ angle ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hρ)
          have hh := annularCutoff_fderiv_bound hr hrR' hC hz
          rw [hn] at hh
          exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg hC0 (mul_pos hL hρ).le)).mpr hh
        _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
    have hh := mul_le_mul_of_nonneg_left hang hρ.le
    have hid : ρ*((2*Real.pi)*(C/(L*ρ))^2)=(2*Real.pi*C^2/L^2)*ρ⁻¹ := by field_simp
    exact hh.trans_eq hid
  have hInv : IntervalIntegrable (fun ρ : ℝ => ρ⁻¹) volume (r/2) R :=
    ContinuousOn.intervalIntegrable (continuousOn_id.inv₀ (by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      change x ≠ 0
      intro hx0
      linarith [hx.1]))
  have hi := intervalIntegral.integral_mono_on (show r/2 ≤ R by linarith)
    (he.intervalIntegrable _ _) (hInv.const_mul (2*Real.pi*C^2/L^2))
    (fun ρ hρ => hbound ρ (by linarith [hρ.1]))
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos (by positivity) (by linarith)] at hi
  have hlog : Real.log (R/(r/2)) ≤ 2*L := by
    have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) ((le_div_iff₀ hr).mpr hrR)
    have hid : R/(r/2)=(R/r)*2 := by ring
    rw [hid,Real.log_mul (div_ne_zero (by linarith) hr.ne') (by norm_num)]
    dsimp only [L] at h2 ⊢
    linarith
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*Real.pi*C^2/L^2))
  have hid : (2*Real.pi*C^2/L^2)*(2*L)=4*Real.pi*C^2/L := by field_simp; ring
  rw [hid] at hi'
  rw [disk_polar_integral hq 0 (by linarith)]
  change (∫ ρ in (0:ℝ)..R, e ρ) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (he.intervalIntegrable 0 (r/2))
    (he.intervalIntegrable (r/2) R),hsmall,zero_add]
  exact hi'
end CannonPlane
end
end
end
end
end
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace CannonBeltrami
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 480000 in
theorem dirichlet_pullback_le (F : ℂ ≃ₜ ℂ) (hF : ContDiff ℝ 1 (F : ℂ → ℂ))
    (u : ℂ → E) (hu : ContDiff ℝ 1 u) {S : Set ℂ} (hS : IsCompact S)
    {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z, ‖fderiv ℝ (F : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F : ℂ → ℂ) z).det|) :
    (∫ z in S, ‖fderiv ℝ (u ∘ F) z‖^2) ≤
      K*(∫ w in F '' S, ‖fderiv ℝ u w‖^2) := by
  have huD : Continuous (fun z => ‖fderiv ℝ u z‖^2) :=
    (hu.continuous_fderiv (by simp)).norm.pow 2
  have hFi : ∀ z ∈ S, HasFDerivWithinAt (F : ℂ → ℂ) (fderiv ℝ (F : ℂ → ℂ) z) S z :=
    fun z _ => (hF.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul volume hS.measurableSet
    hFi F.injective.injOn (fun z => ‖fderiv ℝ u z‖^2)
  have hint : IntegrableOn (fun z => |(fderiv ℝ (F : ℂ → ℂ) z).det| *‖fderiv ℝ u (F z)‖^2) S volume := by
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS.measurableSet
      hFi F.injective.injOn (fun z => ‖fderiv ℝ u z‖^2)).mp
    exact huD.continuousOn.integrableOn_compact (hS.image F.continuous)
  have hlint : IntegrableOn (fun z => ‖fderiv ℝ (u ∘ F) z‖^2) S volume :=
    ((hu.comp hF).continuous_fderiv (by simp)).norm.pow 2 |>.continuousOn.integrableOn_compact hS
  calc
    _ ≤ ∫ z in S, K*(|(fderiv ℝ (F : ℂ → ℂ) z).det| *‖fderiv ℝ u (F z)‖^2) := by
      apply setIntegral_mono_on hlint (hint.const_mul K) hS.measurableSet
      intro z _hz
      rw [fderiv_comp z (hu.differentiable (by simp) (F z)) (hF.differentiable (by simp) z)]
      have hn := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ u (F z)) (fderiv ℝ (F : ℂ → ℂ) z)
      have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
      have hdistortion := mul_le_mul (hD z) (le_refl (‖fderiv ℝ u (F z)‖^2))
        (sq_nonneg _) (mul_nonneg hK (abs_nonneg _))
      nlinarith [hdistortion]
    _ = K*(∫ z in S, |(fderiv ℝ (F : ℂ → ℂ) z).det| *‖fderiv ℝ u (F z)‖^2) := integral_const_mul _ _
    _ = _ := by rw [hchange]; rfl
end CannonBeltrami
end
end
end
end
end
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace CannonPlane
lemma annularCutoff_energy_on {r R C : ℝ} (hr : 0 < r) (hrR : 2*r ≤ R)
    (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C) (S : Set ℂ) :
    (∫ z in S, ‖fderiv ℝ (annularCutoff r R) z‖^2) ≤
      4*Real.pi*C^2/Real.log (R/r) := by
  let q (z : ℂ) := ‖fderiv ℝ (annularCutoff r R) z‖^2
  have hrR' : r < R := by linarith
  have hq : Continuous q := ((annularCutoff_contDiff hr hrR').continuous_fderiv (by simp)).norm.pow 2
  have hz (z : ℂ) (hz : z ∉ closedBall (0:ℂ) R) : q z=0 := by
    have hzn : R < ‖z‖ := by simpa using hz
    dsimp only [q]
    rw [annularCutoff_fderiv_zero_outer hr hrR' hzn]
    simp
  have hc : HasCompactSupport q := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:ℂ) R) (Function.support_subset_iff'.mpr hz)
  have hi := hq.integrable_of_hasCompactSupport hc (μ:=volume)
  have hg : (∫ z in closedBall (0:ℂ) R, q z) = ∫ z, q z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hz
  have hp : 0 ≤ᵐ[volume] q := .of_forall (fun z => sq_nonneg _)
  calc
    _ ≤ ∫ z, q z := setIntegral_le_integral hi hp
    _ = ∫ z in closedBall (0:ℂ) R, q z := hg.symm
    _ ≤ _ := annularCutoff_energy hr hrR hC0 hC
theorem annular_condenser_bound (F : ℂ ≃ₜ ℂ)
    (hF : ContDiff ℝ 1 (F.symm : ℂ → ℂ)) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z, ‖fderiv ℝ (F.symm : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F.symm : ℂ → ℂ) z).det|)
    {r R C S δ : ℝ} (hr : 0 < r) (hrR : 2*r ≤ R)
    (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    (hS : 0 < S) (hδ : 0 < δ)
    {E G : Set ℂ} (hEc : IsPreconnected E) (hGc : IsPreconnected G)
    (hEB : E ⊆ closedBall 0 S) (hGB : G ⊆ closedBall 0 S)
    (hE : ∀ z ∈ E, ‖F.symm z‖ ≤ r) (hG : ∀ z ∈ G, R ≤ ‖F.symm z‖)
    (hdE : ∃ p ∈ E, ∃ q ∈ E, δ ≤ dist p q)
    (hdG : ∃ p ∈ G, ∃ q ∈ G, δ ≤ dist p q) :
    Real.log (R/r) ≤ 128*(4*S/δ+1)*K*Real.pi*C^2 := by
  have hrR' : r < R := by linarith
  have hL : 0 < Real.log (R/r) := Real.log_pos ((one_lt_div hr).mpr hrR')
  let u := annularCutoff r R
  have hu : ContDiff ℝ 1 u := (annularCutoff_contDiff hr hrR').of_le (by simp)
  have hcap := plane_continuum_capacity (u ∘ F.symm) (hu.comp hF) hEc hGc hS hδ hEB hGB
    (fun z hz => annularCutoff_inner hr hrR' (hE z hz))
    (fun z hz => annularCutoff_outer hr hrR' (hG z hz)) hdE hdG
  have htrans := CannonBeltrami.dirichlet_pullback_le F.symm hF u hu
    (planeBox_compact S) hK hD
  have hupper := annularCutoff_energy_on hr hrR hC0 hC (F.symm '' planeBox S)
  have hc : 0 ≤ 32*(4*S/δ+1) := by positivity
  have hh := hcap.trans (mul_le_mul_of_nonneg_left (htrans.trans
    (mul_le_mul_of_nonneg_left hupper hK)) hc)
  have hid : 32*(4*S/δ+1)*(K*(4*Real.pi*C^2/Real.log (R/r))) =
      (128*(4*S/δ+1)*K*Real.pi*C^2)/Real.log (R/r) := by ring
  rw [hid] at hh
  simpa only [one_mul] using (le_div_iff₀ hL).mp hh
end CannonPlane
end
end
end
end
end
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Topology
namespace CannonContinuum
theorem stop_inside {X : Type*} [MetricSpace X]
    {D : Set X} (hD : IsCompact D) (hconn : IsConnected D)
    {p x : X} {r : ℝ} (hx : x ∈ D) (hxr : dist x p < r)
    (hout : ∃ y ∈ D, r < dist y p) :
    ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ C ⊆ D ∧ x ∈ C ∧
      (∃ z ∈ C, dist z p = r) ∧ ∀ z ∈ C, dist z p ≤ r := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let : PreconnectedSpace D := Subtype.preconnectedSpace hconn.isPreconnected
  let f : D → ℝ := fun z => -dist (z : X) p
  have hf : Continuous f := (continuous_subtype_val.dist continuous_const).neg
  let K : Set D := {z | -r ≤ f z}
  let xK : K := ⟨⟨x,hx⟩,neg_le_neg hxr.le⟩
  have hK : IsClosed K := isClosed_le continuous_const hf
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have hbelow : ∃ y : D, f y < -r := by
    obtain ⟨y,hy,hyr⟩ := hout
    exact ⟨⟨y,hy⟩,neg_lt_neg hyr⟩
  obtain ⟨z,hz,hzr⟩ := component_meets_level f hf (-r) xK hbelow
  let g : K → X := fun z => z.val.val
  have hg : Continuous g := continuous_subtype_val.comp continuous_subtype_val
  refine ⟨g '' connectedComponent xK,isClosed_connectedComponent.isCompact.image hg,
    isConnected_connectedComponent.image g hg.continuousOn,?_,?_,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact y.val.property
  · exact ⟨xK,mem_connectedComponent,rfl⟩
  · refine ⟨g z,⟨z,hz,rfl⟩,?_⟩
    exact neg_injective hzr
  · rintro _ ⟨y,hy,rfl⟩
    exact neg_le_neg_iff.mp y.property
end CannonContinuum
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Topology
namespace CannonPlane
lemma segment_isCompact (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)
lemma segment_isConnected (a b : ℂ) : IsConnected (segment ℝ a b) := by
  rw [segment_eq_image]
  exact (isConnected_Icc (by norm_num : (0:ℝ) ≤ 1)).image _ (by fun_prop)
lemma ray_image_escapes (F : ℂ ≃ₜ ℂ) {b : ℂ} (hb : b ≠ 0) (S : ℝ) :
    ∃ t : ℝ, 1 ≤ t ∧ S < ‖F (t • b)‖ := by
  obtain ⟨M,hM,hbound⟩ := ((isCompact_closedBall (0:ℂ) S).image F.symm.continuous).isBounded.exists_pos_norm_lt
  let t : ℝ := 1+M/‖b‖
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have ht : 1 ≤ t := by dsimp [t]; linarith [div_nonneg hM.le hb0.le]
  refine ⟨t,ht,?_⟩
  by_contra hn
  have hin : t • b ∈ F.symm '' closedBall (0:ℂ) S := by
    refine ⟨F (t • b),?_,F.symm_apply_apply _⟩
    simpa using le_of_not_gt hn
  have hm := hbound _ hin
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ t)] at hm
  dsimp only [t] at hm
  have hh : (1+M/‖b‖)*‖b‖=‖b‖+M := by field_simp
  rw [hh] at hm
  linarith
lemma norm_ge_of_mem_radial_segment {b z : ℂ} {t : ℝ} (ht : 1 ≤ t)
    (hz : z ∈ segment ℝ b (t • b)) : ‖b‖ ≤ ‖z‖ := by
  obtain ⟨a₁,a₂,ha₁,ha₂,ha,rfl⟩ := hz
  rw [smul_smul,← add_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg ha₁ (mul_nonneg ha₂ (by linarith)))]
  have hc : 1 ≤ a₁+a₂*t := by nlinarith
  nlinarith [norm_nonneg b]
set_option maxHeartbeats 480000 in
theorem annular_ratio (F : ℂ ≃ₜ ℂ) (hF0 : F 0=0)
    (hF : ContDiff ℝ 1 (F.symm : ℂ → ℂ)) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z, ‖fderiv ℝ (F.symm : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F.symm : ℂ → ℂ) z).det|)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : 2*‖a‖ ≤ ‖b‖) :
    Real.log (‖b‖/‖a‖) ≤
      128*(16*‖F b‖/min ‖F a‖ ‖F b‖+1)*K*Real.pi*C^2 := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hAf : F a ≠ 0 := by rw [← hF0]; exact fun h => ha (F.injective h)
  have hBf : F b ≠ 0 := by rw [← hF0]; exact fun h => hb (F.injective h)
  have hA : 0 < ‖F a‖ := norm_pos_iff.mpr hAf
  have hB : 0 < ‖F b‖ := norm_pos_iff.mpr hBf
  let d := min ‖F a‖ ‖F b‖/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdA : d < ‖F a‖ := by have := min_le_left ‖F a‖ ‖F b‖; dsimp [d]; linarith
  have hdB : d ≤ ‖F b‖ := by have := min_le_right ‖F a‖ ‖F b‖; dsimp [d]; linarith
  let D := F '' segment ℝ (0:ℂ) a
  have hDc : IsCompact D := (segment_isCompact 0 a).image F.continuous
  have hDconn : IsConnected D := (segment_isConnected 0 a).image F F.continuous.continuousOn
  have h0D : (0:ℂ) ∈ D := ⟨0,left_mem_segment ℝ 0 a,hF0⟩
  have hfar : ∃ y ∈ D, d < dist y 0 := ⟨F a,⟨a,right_mem_segment ℝ 0 a,rfl⟩,by simpa using hdA⟩
  obtain ⟨E,hEc,hEconn,hED,h0E,⟨e,heE,he⟩,heB⟩ :=
    CannonContinuum.stop_inside hDc hDconn h0D (by simpa using hd) hfar
  obtain ⟨t,ht,htF⟩ := ray_image_escapes F hb (2*‖F b‖)
  let D' := F '' segment ℝ b (t • b)
  have hD'c : IsCompact D' := (segment_isCompact b (t • b)).image F.continuous
  have hD'conn : IsConnected D' := (segment_isConnected b (t • b)).image F F.continuous.continuousOn
  have hbD' : F b ∈ D' := ⟨b,left_mem_segment ℝ b (t • b),rfl⟩
  have hfar' : ∃ y ∈ D', 2*‖F b‖ < dist y 0 :=
    ⟨F (t • b),⟨t • b,right_mem_segment ℝ b (t • b),rfl⟩,by simpa using htF⟩
  obtain ⟨G,hGc,hGconn,hGD,hbG,⟨g,hgG,hg⟩,hgB⟩ :=
    CannonContinuum.stop_inside hD'c hD'conn hbD' (by simpa using (show ‖F b‖ < 2*‖F b‖ by linarith)) hfar'
  have hEin : ∀ z ∈ E, ‖F.symm z‖ ≤ ‖a‖ := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hED hz
    rw [F.symm_apply_apply]
    have hh := (convex_closedBall (0:ℂ) ‖a‖).segment_subset
      (mem_closedBall.mpr (by simp)) (mem_closedBall.mpr (by simp)) hw
    simpa using hh
  have hGout : ∀ z ∈ G, ‖b‖ ≤ ‖F.symm z‖ := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hGD hz
    rw [F.symm_apply_apply]
    exact norm_ge_of_mem_radial_segment ht hw
  have hGwide : d ≤ dist (F b) g := by
    have hh := dist_triangle g (F b) 0
    rw [hg,dist_comm g (F b),dist_zero_right] at hh
    linarith
  have hh := annular_condenser_bound F hF hK hD ha0 hab hC0 hC
    (by positivity : 0 < 2*‖F b‖) hd hEconn.isPreconnected hGconn.isPreconnected
    (fun z hz => mem_closedBall.mpr ((heB z hz).trans (by linarith)))
    (fun z hz => mem_closedBall.mpr (hgB z hz)) hEin hGout
    ⟨0,h0E,e,heE,by rw [dist_comm,he]⟩ ⟨F b,hbG,g,hgG,hGwide⟩
  convert (postTransparency := .instances) hh using 1
  dsimp [d]
  ring
end CannonPlane
namespace CannonPlane
def centeredHomeomorph (F : ℂ ≃ₜ ℂ) (x : ℂ) : ℂ ≃ₜ ℂ where
  toFun z := F (z+x)-F x
  invFun w := F.symm (w+F x)-x
  left_inv z := by simp
  right_inv w := by simp
  continuous_toFun := (F.continuous.comp (continuous_id.add continuous_const)).sub continuous_const
  continuous_invFun := (F.symm.continuous.comp (continuous_id.add continuous_const)).sub continuous_const
@[simp] lemma centeredHomeomorph_apply (F : ℂ ≃ₜ ℂ) (x z : ℂ) :
    centeredHomeomorph F x z = F (z+x)-F x := rfl
@[simp] lemma centeredHomeomorph_symm_apply (F : ℂ ≃ₜ ℂ) (x z : ℂ) :
    (centeredHomeomorph F x).symm z = F.symm (z+F x)-x := rfl
lemma centered_symm_contDiff (F : ℂ ≃ₜ ℂ) (hF : ContDiff ℝ 1 (F.symm : ℂ → ℂ)) (x : ℂ) :
    ContDiff ℝ 1 ((centeredHomeomorph F x).symm : ℂ → ℂ) :=
  (hF.comp (contDiff_id.add contDiff_const)).sub contDiff_const
lemma centered_symm_fderiv (F : ℂ ≃ₜ ℂ) (hF : ContDiff ℝ 1 (F.symm : ℂ → ℂ)) (x z : ℂ) :
    fderiv ℝ ((centeredHomeomorph F x).symm : ℂ → ℂ) z = fderiv ℝ (F.symm : ℂ → ℂ) (z+F x) := by
  have h := ((hF.differentiable (by simp) (z+F x)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).add_const (F x))).sub_const x
  change fderiv ℝ (fun w => F.symm (w+F x)-x) z = _
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using h.fderiv
theorem annular_ratio_at (F : ℂ ≃ₜ ℂ)
    (hF : ContDiff ℝ 1 (F.symm : ℂ → ℂ)) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z, ‖fderiv ℝ (F.symm : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F.symm : ℂ → ℂ) z).det|)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    {x a b : ℂ} (ha : a ≠ x) (hb : b ≠ x) (hab : 2*dist a x ≤ dist b x) :
    Real.log (dist b x/dist a x) ≤
      128*(16*dist (F b) (F x)/min (dist (F a) (F x)) (dist (F b) (F x))+1)*K*Real.pi*C^2 := by
  have h := annular_ratio (centeredHomeomorph F x) (by simp [centeredHomeomorph])
    (centered_symm_contDiff F hF x) hK
    (by intro z; rw [centered_symm_fderiv F hF]; exact hD _)
    hC0 hC (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
    (by simpa only [dist_eq_norm] using hab)
  simpa only [centeredHomeomorph_apply,sub_add_cancel,dist_eq_norm] using h
set_option maxHeartbeats 480000 in
theorem smooth_qc_uniform_shrink {K : ℝ} (hK : 0 ≤ K) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ F : ℂ ≃ₜ ℂ,
      ContDiff ℝ 1 (F.symm : ℂ → ℂ) →
      (∀ z, ‖fderiv ℝ (F.symm : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F.symm : ℂ → ℂ) z).det|) →
      ∀ x a b : ℂ, b ≠ x → dist a x < η*dist b x →
        dist (F a) (F x) < ε*dist (F b) (F x) := by
  intro ε hε
  obtain ⟨C,hC1,hC⟩ := smoothTransition_deriv_bound
  have hC0 : 0 ≤ C := by linarith
  let e := min ε 1
  have he : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have he1 : e ≤ 1 := min_le_right _ _
  let L := 128*(16/e+1)*K*Real.pi*C^2
  let η := min (1/2:ℝ) (Real.exp (-(L+1)))
  have hη : 0 < η := lt_min (by norm_num) (Real.exp_pos _)
  refine ⟨η,hη,?_⟩
  intro F hF hD x a b hb hab
  have hB : 0 < dist (F b) (F x) := dist_pos.mpr (fun hh => hb (F.injective hh))
  by_cases ha : a=x
  · subst a
    simpa only [dist_self] using mul_pos hε hB
  have hr : 0 < dist a x := dist_pos.mpr ha
  have hR : 0 < dist b x := dist_pos.mpr hb
  have h2 : 2*dist a x ≤ dist b x := by
    have hh := mul_le_mul_of_nonneg_right (min_le_left (1/2:ℝ) (Real.exp (-(L+1)))) hR.le
    dsimp only [η] at hab
    nlinarith
  have hlog := annular_ratio_at F hF hK hD hC0 hC ha hb h2
  by_contra hn
  have hn' : ε*dist (F b) (F x) ≤ dist (F a) (F x) := le_of_not_gt hn
  have hmin : e*dist (F b) (F x) ≤ min (dist (F a) (F x)) (dist (F b) (F x)) := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_right heε hB.le).trans hn'
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right he1 hB.le
  have hminpos : 0 < min (dist (F a) (F x)) (dist (F b) (F x)) := (mul_pos he hB).trans_le hmin
  have hdiv : dist (F b) (F x)/min (dist (F a) (F x)) (dist (F b) (F x)) ≤ 1/e := by
    apply (div_le_div_iff₀ hminpos he).mpr
    simpa only [one_mul,mul_comm] using hmin
  have hupper : 128*(16*dist (F b) (F x)/min (dist (F a) (F x)) (dist (F b) (F x))+1)*K*Real.pi*C^2 ≤ L := by
    dsimp only [L]
    have hh : 16*dist (F b) (F x)/min (dist (F a) (F x)) (dist (F b) (F x)) ≤ 16/e := by
      simpa only [div_eq_mul_inv,mul_assoc,one_mul] using mul_le_mul_of_nonneg_left hdiv (by norm_num : (0:ℝ) ≤ 16)
    gcongr
  have hsource : dist a x/dist b x < Real.exp (-(L+1)) := by
    apply (div_lt_iff₀ hR).mpr
    exact hab.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
  have hlogsmall := Real.log_lt_log (div_pos hr hR) hsource
  rw [Real.log_exp] at hlogsmall
  have hlogeq : Real.log (dist b x/dist a x) = -Real.log (dist a x/dist b x) := by
    simpa only [inv_div] using Real.log_inv (dist a x/dist b x)
  rw [hlogeq] at hlog
  linarith [hlog.trans hupper]
end CannonPlane
noncomputable section
open Set Metric Filter Topology
namespace CannonPlane
def UniformRelativeControl {ι : Type*} (F : ι → ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ i x a b, b ≠ x →
    dist a x < η*dist b x → dist (F i a) (F i x) < ε*dist (F i b) (F i x)
theorem relative_control_equicontinuous {ι : Type*} (F : ι → ℂ → ℂ)
    (hF : UniformRelativeControl F) (hb : ∀ z, ∃ B : ℝ, ∀ i, ‖F i z‖ ≤ B) :
    Equicontinuous F := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  let b := x+1
  have hbx : b ≠ x := by simp [b]
  have hdist : 0 < dist b x := dist_pos.mpr hbx
  obtain ⟨A,hA⟩ := hb x
  obtain ⟨B,hB⟩ := hb b
  let L := max (A+B) 0+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hble : A+B ≤ L := by dsimp [L]; linarith [le_max_left (A+B) 0]
  obtain ⟨η,hη,hcontrol⟩ := hF (ε/L) (div_pos hε hL)
  refine ⟨η*dist b x,mul_pos hη hdist,fun y hy i => ?_⟩
  have hh := hcontrol i x y b hbx hy
  have hdf : dist (F i b) (F i x) ≤ L := by
    have ht := dist_triangle (F i b) 0 (F i x)
    simp only [dist_zero_left,dist_zero_right] at ht
    linarith [hA i,hB i]
  have hbound := mul_le_mul_of_nonneg_left hdf (div_pos hε hL).le
  rw [div_mul_cancel₀ ε hL.ne'] at hbound
  rw [dist_comm]
  exact hh.trans_le hbound
end CannonPlane
noncomputable section
open Set Filter Topology Metric
namespace CannonPlane
def homeomorphMap (F : ℂ ≃ₜ ℂ) : C(ℂ,ℂ) := ⟨F,F.continuous⟩
lemma complex_map_subsequence (f : ℕ → C(ℂ,ℂ))
    (heq : Equicontinuous (fun n z => f n z))
    (hb : ∀ z, ∃ B, ∀ n, ‖f n z‖ ≤ B) :
    ∃ F : C(ℂ,ℂ), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 F) := by
  classical
  have : T2Space (UniformOnFun ℂ ℂ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      apply eq_univ_of_forall
      intro x
      exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hcompact : IsCompact (closure (range f)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun g : C(ℂ,ℂ) => (g : ℂ → ℂ)) (𝔖 := {K | IsCompact K}) (fun _ h => h)
    · exact ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K hK
      have hindex : ∀ g : range f, ∃ n, f n=g.val := fun g => g.property
      choose index hindex using hindex
      have heq' := heq.comp index
      have heq'' : Equicontinuous (fun g : range f => (g.val : ℂ → ℂ)) := by
        convert (postTransparency := .instances) heq' using 1
        funext g x
        exact congrArg (fun h : C(ℂ,ℂ) => h x) (hindex g).symm
      exact heq''.equicontinuousOn K
    · intro K _hK z _hz
      obtain ⟨B,hB⟩ := hb z
      refine ⟨closedBall (0 : ℂ) B,isCompact_closedBall _ _,?_⟩
      rintro g ⟨n,rfl⟩
      simpa only [mem_closedBall,dist_zero_right] using hB n
  obtain ⟨F,_hF,φ,hφ,ht⟩ := hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨F,φ,hφ,ht⟩
set_option maxHeartbeats 480000 in
theorem pointwise_bounded_homeomorph_subsequence (F : ℕ → ℂ ≃ₜ ℂ)
    (heq : Equicontinuous (fun n z => F n z))
    (heq' : Equicontinuous (fun n z => (F n).symm z))
    (hb : ∀ z, ∃ B, ∀ n, ‖F n z‖ ≤ B)
    (hb' : ∀ z, ∃ B, ∀ n, ‖(F n).symm z‖ ≤ B) :
    ∃ H : ℂ ≃ₜ ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => homeomorphMap (F (φ n))) atTop (𝓝 (homeomorphMap H)) ∧
      Tendsto (fun n => homeomorphMap (F (φ n)).symm) atTop (𝓝 (homeomorphMap H.symm)) := by
  obtain ⟨f,φ,hφ,ht⟩ := complex_map_subsequence (fun n => homeomorphMap (F n)) heq hb
  obtain ⟨g,ψ,hψ,ht'⟩ := complex_map_subsequence (fun n => homeomorphMap (F (φ n)).symm)
    (heq'.comp φ) (by
      intro z
      obtain ⟨B,hB⟩ := hb' z
      exact ⟨B,fun n => hB (φ n)⟩)
  have htF : Tendsto (fun n => homeomorphMap (F (φ (ψ n)))) atTop (𝓝 f) := ht.comp hψ.tendsto_atTop
  have htG : Tendsto (fun n => homeomorphMap (F (φ (ψ n))).symm) atTop (𝓝 g) := ht'
  have hfg (z : ℂ) : f (g z)=z := by
    have hz : Tendsto (fun n => (F (φ (ψ n))).symm z) atTop (𝓝 (g z)) :=
      (continuous_eval_const z).tendsto g |>.comp htG
    have h := continuous_eval.tendsto (f,g z) |>.comp (htF.prodMk_nhds hz)
    have h' : Tendsto (fun _ : ℕ => z) atTop (𝓝 (f (g z))) := by simpa [Function.comp_def,homeomorphMap] using h
    exact tendsto_nhds_unique h' tendsto_const_nhds
  have hgf (z : ℂ) : g (f z)=z := by
    have hz : Tendsto (fun n => F (φ (ψ n)) z) atTop (𝓝 (f z)) :=
      (continuous_eval_const z).tendsto f |>.comp htF
    have h := continuous_eval.tendsto (g,f z) |>.comp (htG.prodMk_nhds hz)
    have h' : Tendsto (fun _ : ℕ => z) atTop (𝓝 (g (f z))) := by simpa [Function.comp_def,homeomorphMap] using h
    exact tendsto_nhds_unique h' tendsto_const_nhds
  let H : ℂ ≃ₜ ℂ := {
    toFun := f
    invFun := g
    left_inv := hgf
    right_inv := hfg
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }
  exact ⟨H,φ ∘ ψ,hφ.comp hψ,htF,htG⟩
end CannonPlane
namespace CannonPlane
end CannonPlane
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Topology
noncomputable section
open Set Metric Filter Topology
noncomputable section
open Set Filter Topology Metric
namespace CannonBeltrami
open MeasureTheory Set Metric
lemma partialZ_norm_le (F : ℂ → ℂ) (z : ℂ) : ‖partialZ F z‖ ≤ ‖fderiv ℝ F z‖ := by
  unfold partialZ
  rw [norm_div]
  have hx := (fderiv ℝ F z).le_opNorm (1:ℂ)
  have hy := (fderiv ℝ F z).le_opNorm Complex.I
  have hh := norm_sub_le (fderiv ℝ F z 1) (Complex.I*fderiv ℝ F z Complex.I)
  simp only [norm_one,mul_one,Complex.norm_I,norm_mul,one_mul] at hx hy hh
  norm_num
  linarith
end CannonBeltrami
namespace CannonBeltrami
open MeasureTheory Filter Set Metric
open scoped Topology SchwartzMap ContDiff
lemma smooth_integration_by_parts (F : ℂ → ℂ) (hf : ContDiff ℝ 1 F)
    (φ : SchwartzMap ℂ ℂ) (hc : HasCompactSupport (φ : ℂ → ℂ)) (v : ℂ) :
    (∫ z, F z*fderiv ℝ (φ : ℂ → ℂ) z v) = -(∫ z, fderiv ℝ F z v*φ z) := by
  have hdf : Continuous (fun z => fderiv ℝ F z v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous (fun z => fderiv ℝ (φ : ℂ → ℂ) z v) :=
    (φ.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (hdf.mul φ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hf.continuous.mul hdφ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  · exact (hf.continuous.mul φ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · intro z _; exact hf.differentiable (by simp) z
  · intro z _; exact φ.differentiable z
lemma tendsto_l2_test (f : ℕ → Lp ℂ 2 (volume : Measure ℂ))
    {g : Lp ℂ 2 (volume : Measure ℂ)} (ht : Tendsto f atTop (𝓝 g)) (φ : SchwartzMap ℂ ℂ) :
    Tendsto (fun n => ∫ z, φ z*f n z) atTop (𝓝 (∫ z, φ z*g z)) := by
  have h := ((Lp.toTemperedDistributionCLM ℂ volume 2).continuous.tendsto g).comp ht
  have h' := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp h φ
  simpa only [Function.comp_def,Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_apply,smul_eq_mul] using h'
lemma integral_test_add_const (f : Lp ℂ 2 (volume : Measure ℂ))
    (φ : SchwartzMap ℂ ℂ) (v : ℂ) :
    (∫ z, (v+f z)*φ z) = v*(∫ z, φ z)+(∫ z, φ z*f z) := by
  have hi : Integrable (fun z => φ z*f z) := (φ.memLp 2 volume).integrable_mul (Lp.memLp f)
  simp_rw [add_mul]
  rw [integral_add (φ.integrable.const_mul v) (by simpa only [mul_comm] using hi),integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact .of_forall (fun z => mul_comm _ _)
lemma bounded_displacement_test_tendsto (F : ℕ → ℂ → ℂ) (G : ℂ → ℂ)
    (hf : ∀ n, Continuous (F n)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n z, ‖F n z-z‖ ≤ C)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (G z)))
    (φ : SchwartzMap ℂ ℂ) (hc : HasCompactSupport (φ : ℂ → ℂ)) (v : ℂ) :
    Tendsto (fun n => ∫ z, F n z*fderiv ℝ (φ : ℂ → ℂ) z v) atTop
      (𝓝 (∫ z, G z*fderiv ℝ (φ : ℂ → ℂ) z v)) := by
  let D : ℂ → ℂ := fun z => fderiv ℝ (φ : ℂ → ℂ) z v
  have hd : Continuous D := (φ.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcD : HasCompactSupport D := hc.fderiv_apply ℝ v
  have hdom : Integrable (fun z => (‖z‖+‖C‖)*‖D z‖) :=
    ((continuous_norm.add continuous_const).mul hd.norm).integrable_of_hasCompactSupport
      hcD.norm.mul_left
  apply tendsto_integral_of_dominated_convergence (fun z => (‖z‖+‖C‖)*‖D z‖)
    (fun n => ((hf n).mul hd).aestronglyMeasurable) hdom
  · intro n
    exact .of_forall (fun z => by
      change ‖F n z*D z‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg hC]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hh := norm_le_norm_add_norm_sub z (F n z)
      rw [norm_sub_rev] at hh
      exact hh.trans (add_le_add le_rfl (hb n z)))
  · exact .of_forall (fun z => (ht z).mul_const (D z))
theorem smooth_limit_weak_derivative (F : ℕ → ℂ → ℂ) (G : ℂ → ℂ)
    (hf : ∀ n, ContDiff ℝ 1 (F n)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n z, ‖F n z-z‖ ≤ C) (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (G z)))
    (v : ℂ) (d : ℕ → Lp ℂ 2 (volume : Measure ℂ)) (a : Lp ℂ 2 (volume : Measure ℂ))
    (hd : ∀ n, ∀ᵐ z ∂volume, fderiv ℝ (F n) z v=v+d n z)
    (hdt : Tendsto d atTop (𝓝 a)) :
    ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, G z*fderiv ℝ (φ : ℂ → ℂ) z v) = -(∫ z, (v+a z)*φ z) := by
  intro φ hc
  have hleft := bounded_displacement_test_tendsto F G (fun n => (hf n).continuous) hC hb ht φ hc v
  have hright : Tendsto (fun n => -(∫ z, (v+d n z)*φ z)) atTop
      (𝓝 (-(∫ z, (v+a z)*φ z))) := by
    simp_rw [integral_test_add_const]
    exact (tendsto_const_nhds.add (tendsto_l2_test d hdt φ)).neg
  apply tendsto_nhds_unique hleft
  apply hright.congr
  intro n
  rw [smooth_integration_by_parts (F n) (hf n) φ hc v]
  congr 1
  apply integral_congr_ae
  filter_upwards [hd n] with z hz
  rw [hz]
end CannonBeltrami
namespace CannonBeltrami
end CannonBeltrami
noncomputable section
open Set Filter Topology
namespace CannonHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
end CannonHilbert
namespace CannonHilbert
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [InnerProductSpace ℂ E]
end CannonHilbert
open MeasureTheory
open scoped ENNReal
namespace CannonHilbert
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
end CannonHilbert
namespace CannonBeltrami
open CannonHilbert
end CannonBeltrami
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Topology
noncomputable section
open Set Metric Filter Topology
noncomputable section
open Set Filter Topology Metric
noncomputable section
open Set Filter Topology
open MeasureTheory
open scoped ENNReal
noncomputable section
open Set Metric Filter Topology
noncomputable section
open MeasureTheory Filter Set Metric Function ContinuousLinearMap
open scoped Topology Convolution ContDiff Pointwise
namespace CannonBeltrami
def mollifier (n : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := 1 / ((n : ℝ)+1)
  rOut := 2 / ((n : ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by apply (div_lt_div_iff_of_pos_right (by positivity)).mpr; norm_num
def mollify (μ : ℂ → ℂ) (n : ℕ) : ℂ → ℂ :=
  (mollifier n).normed volume ⋆[lsmul ℝ ℝ, volume] μ
lemma locallyIntegrable_bounded {μ : ℂ → ℂ} (hm : AEStronglyMeasurable μ volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ z, ‖μ z‖ ≤ k) : LocallyIntegrable μ volume := by
  apply (show LocallyIntegrable (fun _ : ℂ => k) volume from
    continuous_const.locallyIntegrable).mono hm
  exact .of_forall (fun z => by simpa only [Real.norm_eq_abs,abs_of_nonneg hk] using hb z)
lemma mollify_smooth {μ : ℂ → ℂ} (hm : LocallyIntegrable μ volume) (n : ℕ) :
    ContDiff ℝ ∞ (mollify μ n) :=
  (mollifier n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (mollifier n).contDiff_normed hm
lemma mollify_bound {μ : ℂ → ℂ} (hm : AEStronglyMeasurable μ volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ z, ‖μ z‖ ≤ k) (n : ℕ) (z : ℂ) :
    ‖mollify μ n z‖ ≤ k := by
  have h := dist_convolution_le (x₀:=z) (z₀:=0) hk
    (mollifier n).support_normed_eq.subset (mollifier n).nonneg_normed
    (mollifier n).integral_normed hm (fun x _ => by simpa using hb x)
  simpa only [dist_zero_right, mollify] using h
lemma mollify_zero {μ : ℂ → ℂ} {R : ℝ} (hs : ∀ z, R ≤ ‖z‖ → μ z=0)
    (n : ℕ) {z : ℂ} (hz : R+2 ≤ ‖z‖) : mollify μ n z=0 := by
  by_contra hh
  have hm : z ∈ support (mollify μ n) := hh
  obtain ⟨x,hx,y,hy,hxy⟩ := support_convolution_subset (lsmul ℝ ℝ) hm
  have hxr : ‖x‖ < 2 := by
    rw [(mollifier n).support_normed_eq] at hx
    have hx' : ‖x‖ < 2 / ((n : ℝ)+1) := by simpa only [mem_ball,dist_zero_right,mollifier] using hx
    exact hx'.trans_le ((div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) n]))
  have hyr : ‖y‖ < R := by
    by_contra hy'
    exact hy (hs y (le_of_not_gt hy'))
  have htri := norm_add_le x y
  change x+y=z at hxy
  rw [hxy] at htri
  linarith
lemma mollify_compact {μ : ℂ → ℂ} {R : ℝ} (hs : ∀ z, R ≤ ‖z‖ → μ z=0) (n : ℕ) :
    HasCompactSupport (mollify μ n) := by
  apply (isCompact_closedBall (0 : ℂ) (R+2)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have hn : ‖z‖ < R+2 := by
    by_contra hh
    exact hz (mollify_zero hs n (le_of_not_gt hh))
  simpa only [mem_closedBall,dist_zero_right] using hn.le
lemma mollify_ae_tendsto {μ : ℂ → ℂ} (hm : LocallyIntegrable μ volume) :
    ∀ᵐ z ∂volume, Tendsto (fun n => mollify μ n z) atTop (𝓝 (μ z)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K:=2) _ _ hm
  · have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
    simpa [mollifier,div_eq_mul_inv] using h
  · exact .of_forall (fun n => by dsimp [mollifier]; ring_nf; exact le_refl _)
theorem exists_smooth_coefficient_approximation {μ : ℂ → ℂ}
    (hm : AEStronglyMeasurable μ volume) {k R : ℝ} (hk : 0 ≤ k)
    (hb : ∀ z, ‖μ z‖ ≤ k) (hs : ∀ z, R ≤ ‖z‖ → μ z=0) :
    ∃ ν : ℕ → SchwartzMap ℂ ℂ,
      (∀ n, HasCompactSupport (ν n : ℂ → ℂ)) ∧
      (∀ n z, ‖ν n z‖ ≤ k) ∧
      (∀ n z, R+2 ≤ ‖z‖ → ν n z=0) ∧
      (∀ᵐ z ∂volume, Tendsto (fun n => ν n z) atTop (𝓝 (μ z))) := by
  let ν (n : ℕ) := (mollify_compact hs n).toSchwartzMap
    (mollify_smooth (locallyIntegrable_bounded hm hk hb) n)
  exact ⟨ν,fun n => mollify_compact hs n,mollify_bound hm hk hb,
    fun n z hz => mollify_zero hs n hz,mollify_ae_tendsto (locallyIntegrable_bounded hm hk hb)⟩
end CannonBeltrami
namespace CannonBeltrami
end CannonBeltrami
namespace CannonBeltrami
open CannonPlane
end CannonBeltrami
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end OMA
end
section
namespace OMA
open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
lemma density_operator_equation {μ : ℂ → ℂ} (hm : MemLp μ 2 volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (g : PlaneL2) (he : ∀ᵐ z ∂volume, g z=μ z*(1+beurling g z)) :
    g-multiplier μ hm.aestronglyMeasurable hk hb (beurling g)=hm.toLp μ := by
  apply Lp.ext
  filter_upwards [he, Lp.coeFn_sub g (multiplier μ hm.aestronglyMeasurable hk hb (beurling g)),
    multiplier_ae μ hm.aestronglyMeasurable hk hb (beurling g),
    MemLp.coeFn_toLp hm] with z hz hsub hmul hμ
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hmul, hμ, hz]
  ring
structure PrincipalSmoothApproximation (g : PlaneL2) (k R : ℝ) where
  coefficient : ℕ → SchwartzMap ℂ ℂ
  density : ℕ → SchwartzMap ℂ ℂ
  map : ℕ → ℂ ≃ₜ ℂ
  coefficient_compact : ∀ n, HasCompactSupport (coefficient n : ℂ → ℂ)
  coefficient_bound : ∀ n z, ‖coefficient n z‖ ≤ k
  coefficient_zero : ∀ n z, R+2 ≤ ‖z‖ → coefficient n z=0
  density_compact : ∀ n, HasCompactSupport (density n : ℂ → ℂ)
  values : ∀ n z, map n z=z+cauchyTransform (density n) z
  smooth : ∀ n, ContDiff ℝ ∞ (map n : ℂ → ℂ)
  inverse_smooth : ∀ n, ContDiff ℝ ∞ ((map n).symm : ℂ → ℂ)
  equation : ∀ n z, partialBar (map n) z=coefficient n z*partialZ (map n) z
  partials : ∀ n z, partialBar (map n) z=density n z ∧
    partialZ (map n) z=1+smoothBeurling (density n) z
  strong_density : Tendsto (fun n => (density n).toLp 2 (μ:=volume)) atTop (𝓝 g)
set_option maxHeartbeats 480000 in
lemma exists_principal_smooth_approximation_with_coefficient (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k R : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k)
    (hs : ∀ z, R ≤ ‖z‖ → μ z=0) (g : PlaneL2)
    (he : ∀ᵐ z ∂volume, g z=μ z*(1+beurling g z)) :
    ∃ S : PrincipalSmoothApproximation g k R,
      ∀ᵐz ∂volume,Tendsto (fun n => S.coefficient n z) atTop (𝓝 (μ z)) := by
  classical
  obtain ⟨ν, hνc, hνb, hνs, hνlim⟩ := exists_smooth_coefficient_approximation hm hk hb hs
  have hsol (n : ℕ) := smooth_principal_solution (ν n) (hνc n) hk hk1 (hνb n)
  choose h F hhc hF hsm hsmi heq hpart hnorm using hsol
  let K := Metric.closedBall (0 : ℂ) (R+2)
  have hzμ : ∀ z ∉ K, μ z=0 := by
    intro z hz
    apply hs
    have hh : R+2 < ‖z‖ := by simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hz
    linarith
  have hzν : ∀ n z, z ∉ K → ν n z=0 := by
    intro n z hz
    apply hνs n z
    have hh : R+2 < ‖z‖ := by simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hz
    exact hh.le
  let hμ := compact_coefficient_memLp hm (isCompact_closedBall _ _) hk hb hzμ
  have hcoeff : Tendsto (fun n => (ν n).toLp 2 (μ:=volume)) atTop (𝓝 (hμ.toLp μ)) := by
    simpa only [SchwartzMap.toLp] using compact_coefficient_L2_convergence hm
      (fun n => (ν n).continuous.aestronglyMeasurable) (isCompact_closedBall _ _)
      hk hb hνb hzμ hzν hνlim
  have hdens : Tendsto (fun n => (h n).toLp 2 (μ:=volume)) atTop (𝓝 g) := by
    apply principal_density_strong_convergence μ (fun n => (ν n : ℂ → ℂ)) hm
      (fun n => (ν n).continuous.aestronglyMeasurable) hk hk1
      (.of_forall hb) (fun n => .of_forall (hνb n)) hνlim g (hμ.toLp μ)
      (fun n => (h n).toLp 2 (μ:=volume)) (fun n => (ν n).toLp 2 (μ:=volume))
      (density_operator_equation hμ hk (.of_forall hb) g he) _ hcoeff
    intro n
    apply schwartz_principal_density_equation (ν n) (h n) hk (hνb n)
    intro z
    have h1 := heq n z
    rw [(hpart n z).1, (hpart n z).2] at h1
    linear_combination h1
  exact ⟨⟨ν, h, F, hνc, hνb, hνs, hhc, hF, hsm, hsmi, heq, hpart, hdens⟩,hνlim⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter
open scoped Topology OnePoint Matrix.Norms.Elementwise
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
def sphereLocalMap (f : Sphere → Sphere) (p : Sphere) : ℂ → ℂ :=
  fun z => chart (f p) (f (chartSymm p z))
end S_arxiv_2603_15098
end
end OMA
end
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
def affineMobius (a b : ℂ) (ha : a ≠ 0) : Mobius :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; 0, 1] (by simpa using ha)
theorem affineSphere_eq_smul (a b : ℂ) (ha : a ≠ 0) (p : Sphere) :
    affineSphere a b ha p = affineMobius a b ha • p := by
  cases p using OnePoint.rec with
  | infty => simp [affineSphere, OnePoint.smul_infty_eq_ite, affineMobius]
  | coe z => simp [affineSphere, affineHomeomorph, OnePoint.smul_some_eq_ite, affineMobius]
theorem isRoundClosedDisk_image_mobius {K : Set Sphere} (hK : IsRoundClosedDisk K)
    (M : Mobius) : IsRoundClosedDisk ((fun p : Sphere => M • p) '' K) := by
  obtain ⟨N, rfl⟩ := hK
  refine ⟨M * N, ?_⟩
  rw [Set.image_image]
  congr 1
  funext p
  exact (mul_smul M N p).symm
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
def pointToInfinity (p : Sphere) : Sphere ≃ₜ Sphere :=
  p.elim (Homeomorph.refl _) (fun z =>
    (affineSphere 1 (-z) one_ne_zero).trans CannonMobius.inversion)
theorem pointToInfinity_apply_self (p : Sphere) : pointToInfinity p p = OnePoint.infty := by
  cases p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change OMA.S_arxiv_2603_15098.sphereInv (affineSphere 1 (-z) one_ne_zero (z : Sphere)) = OnePoint.infty
    have heq : affineSphere 1 (-z) one_ne_zero (z : Sphere) = ((0 : ℂ) : Sphere) := by
      simp [affineSphere, affineHomeomorph]
    rw [heq]
    exact CannonMobius.inv_zero
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
@[simp] theorem finiteCoord_coe (z : ℂ) : finiteCoord (z : Sphere) = z := rfl
theorem finiteCoord_sphereInv_coe (z : ℂ) : finiteCoord (sphereInv (z : Sphere)) = z⁻¹ := by
  change OMA.S_arxiv_2603_15098.finiteCoord (OMA.S_arxiv_2603_15098.sphereInv (z : Sphere)) = z⁻¹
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
theorem affine_chart_at_infinity (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    chart OnePoint.infty (affineSphere a b ha (chartSymm OnePoint.infty z)) = z / (a + b * z) := by
  by_cases hz : z = 0
  · simp [hz, chart, chartSymm, sphereInv, affineSphere, finiteCoord]
  · have hden : a * z⁻¹ + b = (a + b * z) / z := by field_simp
    have hs : chartSymm OnePoint.infty z = ((z⁻¹ : ℂ) : Sphere) := by
      simp [chartSymm, sphereInv, hz]
    rw [hs, affineSphere_coe]
    rw [chart_infty_apply, finiteCoord_sphereInv_coe, hden, inv_div]
theorem isConformalAt_affineSphere (a b : ℂ) (ha : a ≠ 0) (p : Sphere) :
    IsConformalAt (affineSphere a b ha) p := by
  refine ⟨(affineSphere a b ha).continuous.continuousAt, ?_⟩
  cases p using OnePoint.rec with
  | infty =>
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    have hd := (hasDerivAt_id (0 : ℂ)).div
      ((hasDerivAt_const (0 : ℂ) a).add ((hasDerivAt_id (0 : ℂ)).const_mul b))
      (by simpa using ha)
    have heq : (fun z => chart (affineSphere a b ha OnePoint.infty)
        (affineSphere a b ha (chartSymm OnePoint.infty z))) = fun z => z / (a + b * z) := by
      funext z
      exact affine_chart_at_infinity a b ha z
    rw [heq, chart_infty_self]
    have hscalar : (1 * (a + b * 0) - 0 * (0 + b * 1)) / (a + b * 0) ^ 2 = a⁻¹ := by
      simp only [mul_zero, add_zero, zero_mul, sub_zero, one_mul]
      field_simp
    convert (postTransparency := .instances) hd using 1
    · rfl
    · exact hscalar.symm
  | coe z =>
    refine ⟨a, ha, ?_⟩
    simpa only [affineSphere_coe, chart_coe_apply, chartSymm_coe_apply,
      finiteCoord, OnePoint.elim_some, id_eq, mul_one] using
        ((hasDerivAt_id z).const_mul a).add_const b
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
def IsSmoothSphereAt (f : Sphere → Sphere) (p : Sphere) : Prop :=
  ContinuousAt f p ∧ ContDiffAt ℝ ∞ (sphereLocalMap f p) (chart p p)
def IsSmoothSphereOn (f : Sphere → Sphere) (U : Set Sphere) : Prop :=
  ∀ p ∈ U, IsSmoothSphereAt f p
theorem IsSmoothSphereAt.comp {f g : Sphere → Sphere} {p : Sphere}
    (hg : IsSmoothSphereAt g (f p)) (hf : IsSmoothSphereAt f p) :
    IsSmoothSphereAt (g ∘ f) p := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  have hx : sphereLocalMap f p (chart p p) = chart (f p) (f p) := by
    simp only [sphereLocalMap, chartSymm_chart_self]
  have hd := (hx.symm ▸ hg.2).comp (chart p p) hf.2
  have hcont : Tendsto (fun z => f (chartSymm p z)) (𝓝 (chart p p)) (𝓝 (f p)) := by
    have hfc : ContinuousAt f (chartSymm p (chart p p)) := by
      rw [chartSymm_chart_self]
      exact hf.1
    simpa only [Function.comp_def, chartSymm_chart_self] using
      (hfc.comp (continuous_chartSymm p).continuousAt).tendsto
  apply hd.congr_of_eventuallyEq
  filter_upwards [hcont.eventually (eventually_chartSymm_chart (f p))] with z hz
  change chart (g (f p)) (g (f (chartSymm p z))) =
    chart (g (f p)) (g (chartSymm (f p) (chart (f p) (f (chartSymm p z)))))
  rw [hz]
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
section
namespace OMA
open Set Function
open scoped OnePoint
noncomputable section
namespace S_arxiv_2603_15098
theorem affineSphere_symm_eq (a b : ℂ) (ha : a ≠ 0) :
    (affineSphere a b ha).symm = affineSphere a⁻¹ (-b / a) (inv_ne_zero ha) := by
  apply Homeomorph.ext
  intro p
  cases p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change (((z - b) / a : ℂ) : Sphere) = ((a⁻¹ * z + -b / a : ℂ) : Sphere)
    congr 1
    ring
theorem isConformalAt_affineSphere_symm (a b : ℂ) (ha : a ≠ 0) (p : Sphere) :
    IsConformalAt (affineSphere a b ha).symm p := by
  rw [affineSphere_symm_eq]
  exact isConformalAt_affineSphere _ _ _ p
theorem isConformalAt_pointToInfinity (p q : Sphere) :
    IsConformalAt (pointToInfinity p) q := by
  cases p using OnePoint.rec with
  | infty => exact isConformalAt_id q
  | coe z =>
    change IsConformalAt (CannonMobius.inversion ∘ affineSphere 1 (-z) one_ne_zero) q
    exact (isConformalAt_inversion _).comp (isConformalAt_affineSphere _ _ _ q)
theorem isConformalAt_pointToInfinity_symm (p q : Sphere) :
    IsConformalAt (pointToInfinity p).symm q := by
  cases p using OnePoint.rec with
  | infty => exact isConformalAt_id q
  | coe z =>
    change IsConformalAt ((affineSphere 1 (-z) one_ne_zero).symm ∘ CannonMobius.inversion) q
    exact (isConformalAt_affineSphere_symm _ _ _ _).comp (isConformalAt_inversion q)
theorem isConformalEquivalence_of_homeomorph (e : Sphere ≃ₜ Sphere) (U : Set Sphere)
    (he : IsConformalOn e U) (hi : IsConformalOn e.symm (e '' U)) :
    IsConformalEquivalence e U (e '' U) := by
  refine ⟨he, mapsTo_image _ _, e.symm, hi, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [e.symm_apply_apply] using hp
  · intro p _
    exact e.symm_apply_apply p
  · intro p _
    exact e.apply_symm_apply p
theorem isConformalEquivalence_pointToInfinity (p : Sphere) (U : Set Sphere) :
    IsConformalEquivalence (pointToInfinity p) U (pointToInfinity p '' U) :=
  isConformalEquivalence_of_homeomorph _ U (fun q _ => isConformalAt_pointToInfinity p q)
    (fun q _ => isConformalAt_pointToInfinity_symm p q)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Asymptotics
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem analyticAt_dslope_zero {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) :
    AnalyticAt ℂ (dslope u 0) 0 := by
  obtain ⟨p, hp⟩ := hu
  exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
theorem reciprocal_germ_normalization {u : ℂ → ℂ}
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0) (hdu : deriv u 0 ≠ 0) :
    ∃ (a b : ℂ) (R : ℂ → ℂ), a ≠ 0 ∧ AnalyticAt ℂ R 0 ∧
      ∀ z : ℂ, z ≠ 0 → a * (u z)⁻¹ + b = z⁻¹ + z * R z := by
  let v := dslope u 0
  have hv : AnalyticAt ℂ v 0 := analyticAt_dslope_zero hu
  have hv0 : v 0 ≠ 0 := by simpa only [v, dslope_same] using hdu
  let q : ℂ → ℂ := fun z => (v z)⁻¹
  have hq : AnalyticAt ℂ q 0 := hv.inv hv0
  let r := dslope q 0
  let t := dslope r 0
  have ht : AnalyticAt ℂ t 0 := analyticAt_dslope_zero (analyticAt_dslope_zero hq)
  have hu_eq (z : ℂ) : u z = z * v z := by
    simpa only [sub_zero, smul_eq_mul, hu0] using (sub_smul_dslope u 0 z).symm
  have hq_eq (z : ℂ) : q z = q 0 + z * r 0 + z ^ 2 * t z := by
    have h1 : z * r z = q z - q 0 := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope q 0 z
    have h2 : z * t z = r z - r 0 := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope r 0 z
    calc
      q z = q 0 + z * r z := by linear_combination -h1
      _ = q 0 + z * r 0 + z ^ 2 * t z := by linear_combination -z * h2
  refine ⟨v 0, -(v 0 * r 0), fun z => v 0 * t z, hv0, analyticAt_const.mul ht, ?_⟩
  intro z hz
  calc
    v 0 * (u z)⁻¹ + -(v 0 * r 0) = v 0 * z⁻¹ * q z - v 0 * r 0 := by
      rw [hu_eq, mul_inv_rev]
      dsimp only [q]
      ring
    _ = z⁻¹ + z * (v 0 * t z) := by
      rw [hq_eq]
      dsimp only [q]
      field_simp
      ring
theorem finiteCoord_sphereInv (p : Sphere) : finiteCoord (sphereInv p) = (finiteCoord p)⁻¹ := by
  cases p using OnePoint.rec with
  | infty => simp [finiteCoord]
  | coe z => simpa only [finiteCoord_coe] using finiteCoord_sphereInv_coe z
theorem analyticAt_infty_chart
    {f : Sphere → Sphere} {U : Set Sphere} (hU : IsOpen U) (hf : IsConformalOn f U)
    (hinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty) :
    AnalyticAt ℂ (sphereLocalMap f OnePoint.infty) 0 := by
  let F : Sphere → Sphere := CannonMobius.inversion ∘ f ∘ CannonMobius.inversion
  let V : Set Sphere := CannonMobius.inversion ⁻¹' U
  have hV : IsOpen V := hU.preimage CannonMobius.inversion.continuous
  have hF : IsConformalOn F V := by
    intro p hp
    exact (isConformalAt_inversion _).comp ((hf _ hp).comp (isConformalAt_inversion p))
  have hzero : ((0 : ℂ) : Sphere) ∈ V := by
    change OMA.S_arxiv_2603_15098.sphereInv ((0 : ℂ) : Sphere) ∈ U
    simpa only [CannonMobius.inv_zero] using hinf
  have hFzero : F ((0 : ℂ) : Sphere) = ((0 : ℂ) : Sphere) := by
    change OMA.S_arxiv_2603_15098.sphereInv (f (OMA.S_arxiv_2603_15098.sphereInv ((0 : ℂ) : Sphere))) = _
    rw [CannonMobius.inv_zero, hfix, CannonMobius.inv_infty]
  have ha := analyticAt_finite_map_of_conformal hV hF hzero
    (by rw [hFzero]; exact OnePoint.coe_ne_infty (0 : ℂ))
  change AnalyticAt ℂ (fun z : ℂ => finiteCoord (sphereInv (f (sphereInv (z : Sphere))))) 0 at ha
  have heq : sphereLocalMap f OnePoint.infty =
      (fun z : ℂ => finiteCoord (sphereInv (f (sphereInv (z : Sphere))))) := by
    funext z
    change chart (f OnePoint.infty) (f (chartSymm OnePoint.infty z)) = _
    rw [hfix, chart_infty_apply, chartSymm, if_pos rfl]
  rw [heq]
  exact ha
theorem affine_normalization_expansion
    {f : Sphere → Sphere} {U : Set Sphere} (hU : IsOpen U) (hf : IsConformalOn f U)
    (hinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty) :
    ∃ (a b : ℂ) (R : ℂ → ℂ), a ≠ 0 ∧ AnalyticAt ℂ R 0 ∧
      ∀ z : ℂ, z ≠ 0 → a * finiteCoord (f (z : Sphere)) + b = z + z⁻¹ * R z⁻¹ := by
  have ha := analyticAt_infty_chart hU hf hinf hfix
  have hzero : sphereLocalMap f OnePoint.infty 0 = 0 := by
    simp only [sphereLocalMap, chartSymm, ite_true, sphereInv_zero, hfix, chart_infty_self]
  obtain ⟨_, d, hd, hder⟩ := hf _ hinf
  have hder' : HasDerivAt (sphereLocalMap f OnePoint.infty) d 0 := by
    change HasDerivAt (sphereLocalMap f OnePoint.infty) d
      (chart OnePoint.infty OnePoint.infty) at hder
    rw [chart_infty_self] at hder
    exact hder
  have hdu : deriv (sphereLocalMap f OnePoint.infty) 0 ≠ 0 := hder'.deriv.symm ▸ hd
  obtain ⟨a, b, R, hane, hR, hexp⟩ := reciprocal_germ_normalization ha hzero hdu
  refine ⟨a, b, R, hane, hR, ?_⟩
  intro z hz
  have h := hexp z⁻¹ (inv_ne_zero hz)
  have hchart : (sphereLocalMap f OnePoint.infty z⁻¹)⁻¹ = finiteCoord (f (z : Sphere)) := by
    simp only [sphereLocalMap, hfix, chart_infty_apply, chartSymm, ite_true]
    have hinv : sphereInv ((z⁻¹ : ℂ) : Sphere) = (z : Sphere) := by
      simp [sphereInv, inv_ne_zero hz]
    rw [hinv, finiteCoord_sphereInv, inv_inv]
  simpa only [hchart, inv_inv] using h
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
theorem finite_image_of_fixes_infty
    {U : Set Sphere} {f : Sphere → Sphere} (hinj : InjOn f U)
    (hU : OnePoint.infty ∈ U) (hf : f OnePoint.infty = OnePoint.infty)
    {z : ℂ} (hz : (z : Sphere) ∈ U) : f (z : Sphere) ≠ OnePoint.infty := by
  intro h
  exact OnePoint.coe_ne_infty z (hinj hz hU (h.trans hf.symm))
namespace FiniteTransfer
end FiniteTransfer
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def IsPrincipalNormalized (f : Sphere → Sphere) : Prop :=
  f OnePoint.infty = OnePoint.infty ∧
    (fun z : ℂ => finiteCoord (f (z : Sphere)) - z) =O[cobounded ℂ] (fun z => z⁻¹)
theorem affine_normalization_bigO
    {f : Sphere → Sphere} {U : Set Sphere} (hU : IsOpen U) (hf : IsConformalOn f U)
    (hinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty) :
    ∃ a b : ℂ, a ≠ 0 ∧
      (fun z : ℂ => a * finiteCoord (f (z : Sphere)) + b - z) =O[cobounded ℂ] (fun z => z⁻¹) := by
  obtain ⟨a, b, R, ha, hR, hexp⟩ := affine_normalization_expansion hU hf hinf hfix
  have hb : (fun z : ℂ => R z⁻¹) =O[cobounded ℂ] (fun _ => (1 : ℂ)) := by
    simpa only [Function.comp_def] using
      (hR.continuousAt.isBigO (F := ℂ)).comp_tendsto (tendsto_inv₀_cobounded (α := ℂ))
  have hp := (isBigO_refl (fun z : ℂ => z⁻¹) (cobounded ℂ)).mul hb
  refine ⟨a, b, ha, hp.congr' ?_ ?_⟩
  · have hn : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
      rw [Metric.cobounded_eq_cocompact]
      exact (isCompact_singleton.compl_mem_cocompact : {0}ᶜ ∈ cocompact ℂ)
    filter_upwards [hn] with z hz
    change z⁻¹ * R z⁻¹ = a * finiteCoord (f (z : Sphere)) + b - z
    rw [hexp z hz]
    ring
  · exact Eventually.of_forall (fun z => mul_one z⁻¹)
theorem principal_normalize_at_infty
    {f : Sphere → Sphere} {U : Set Sphere} (hU : IsOpen U) (hf : IsConformalOn f U)
    (hinj : InjOn f U) (hinf : OnePoint.infty ∈ U)
    (hfix : f OnePoint.infty = OnePoint.infty) :
    ∃ (a b : ℂ) (ha : a ≠ 0), IsPrincipalNormalized (affineSphere a b ha ∘ f) := by
  obtain ⟨a, b, ha, hbig⟩ := affine_normalization_bigO hU hf hinf hfix
  refine ⟨a, b, ha, ?_, ?_⟩
  · simp only [Function.comp_apply, hfix, affineSphere_infty]
  · have hm : ∀ᶠ z : ℂ in cobounded ℂ, (z : Sphere) ∈ U := by
      have hm := OnePoint.tendsto_coe_infty (hU.mem_nhds hinf)
      change {z : ℂ | (z : Sphere) ∈ U} ∈ cobounded ℂ
      rw [Metric.cobounded_eq_cocompact]
      rw [coclosedCompact_eq_cocompact] at hm
      exact hm
    apply hbig.congr' _ EventuallyEq.rfl
    filter_upwards [hm] with z hz
    have hfin := finite_image_of_fixes_infty hinj hinf hfix hz
    have hp : f (z : Sphere) = ((finiteCoord (f (z : Sphere)) : ℂ) : Sphere) :=
      (CannonMobius.coe_coordinate hfin).symm
    have he := congrArg (fun p : Sphere => finiteCoord (affineSphere a b ha p)) hp
    simpa only [Function.comp_apply, affineSphere_coe, finiteCoord_coe] using
      congrArg (fun w : ℂ => w - z) he.symm
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def invertedPrincipalRemainder (F : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (fun w => F w⁻¹ - w⁻¹) 0 0
theorem invertedPrincipalRemainder_analytic {F : ℂ → ℂ}
    (hF : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z)
    (ht : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0)) :
    AnalyticAt ℂ (invertedPrincipalRemainder F) 0 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · have hd := (tendsto_inv₀_nhdsNE_zero (α := ℂ)).eventually hF
    filter_upwards [hd, self_mem_nhdsWithin] with w hw hw0
    have hn : w ≠ 0 := hw0
    have hi : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) w := differentiableAt_inv hn
    have hh := (hw.comp w hi).sub hi
    apply hh.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hn] with z hz
    exact Function.update_of_ne hz _ _
  · exact continuousAt_update_same.mpr
      (ht.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ)))
theorem principal_exterior_expansion {F : ℂ → ℂ}
    (hF : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z)
    (ht : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0)) :
    ∃ (c : ℂ) (T : ℂ → ℂ), AnalyticAt ℂ T 0 ∧
      ∀ z : ℂ, z ≠ 0 → F z - z = c * z⁻¹ + z⁻¹ ^ 2 * T z⁻¹ := by
  let u := invertedPrincipalRemainder F
  have hu : AnalyticAt ℂ u 0 := invertedPrincipalRemainder_analytic hF ht
  have hu0 : u 0 = 0 := Function.update_self _ _ _
  let v := dslope u 0
  let T := dslope v 0
  have hv : AnalyticAt ℂ v 0 := analyticAt_dslope_zero hu
  refine ⟨v 0, T, analyticAt_dslope_zero hv, ?_⟩
  intro z hz
  have h1 : z⁻¹ * v z⁻¹ = u z⁻¹ := by
    simpa only [sub_zero, smul_eq_mul, hu0] using sub_smul_dslope u 0 z⁻¹
  have h2 : z⁻¹ * T z⁻¹ = v z⁻¹ - v 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope v 0 z⁻¹
  have he : u z⁻¹ = F z - z := by
    dsimp only [u, invertedPrincipalRemainder]
    rw [Function.update_of_ne (inv_ne_zero hz), inv_inv]
  rw [he] at h1
  linear_combination -h1 - z⁻¹ * h2
theorem principal_bigO_of_exterior_holomorphic {F : ℂ → ℂ}
    (hF : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z)
    (ht : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0)) :
    (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹) := by
  let u := invertedPrincipalRemainder F
  have hu : AnalyticAt ℂ u 0 := invertedPrincipalRemainder_analytic hF ht
  have hu0 : u 0 = 0 := Function.update_self _ _ _
  let v := dslope u 0
  have hv : AnalyticAt ℂ v 0 := analyticAt_dslope_zero hu
  have hb : (fun z : ℂ => v z⁻¹) =O[cobounded ℂ] (fun _ => (1 : ℂ)) := by
    simpa only [Function.comp_def] using
      (hv.continuousAt.isBigO (F := ℂ)).comp_tendsto (tendsto_inv₀_cobounded (α := ℂ))
  have hp := (isBigO_refl (fun z : ℂ => z⁻¹) (cobounded ℂ)).mul hb
  apply hp.congr'
  · have hn : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
      rw [Metric.cobounded_eq_cocompact]
      exact (isCompact_singleton.compl_mem_cocompact : {0}ᶜ ∈ cocompact ℂ)
    filter_upwards [hn] with z hz
    have hh := sub_smul_dslope u 0 z⁻¹
    simp only [sub_zero, smul_eq_mul] at hh
    change z⁻¹ * v z⁻¹ = u z⁻¹ - u 0 at hh
    rw [hu0, sub_zero] at hh
    simpa only [u, invertedPrincipalRemainder,
      Function.update_of_ne (inv_ne_zero hz), inv_inv] using hh
  · exact Eventually.of_forall (fun z => mul_one z⁻¹)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def ExteriorCoefficientAreaTheorem : Prop :=
  ∀ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 1 < ‖z‖} → InjOn F {z | 1 < ‖z‖} →
    (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹) →
    ∃ c : ℕ → ℂ, Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖c n‖ ^ 2) ∧
      (∑' n : ℕ, ((n : ℝ) + 1) * ‖c n‖ ^ 2) ≤ 1 ∧
      ∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n => c n * (z⁻¹) ^ (n + 1)) (F z - z)
theorem norm_coefficient_le_one {c : ℕ → ℂ}
    (hc : Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖c n‖ ^ 2))
    (hbound : (∑' n : ℕ, ((n : ℝ) + 1) * ‖c n‖ ^ 2) ≤ 1) (n : ℕ) : ‖c n‖ ≤ 1 := by
  have hterm : ((n : ℝ) + 1) * ‖c n‖ ^ 2 ≤ 1 :=
    (hc.le_tsum n (fun i _ => mul_nonneg (by positivity) (sq_nonneg _))).trans hbound
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcross : 0 ≤ (n : ℝ) * ‖c n‖ ^ 2 := mul_nonneg hn (sq_nonneg _)
  nlinarith [norm_nonneg (c n)]
theorem norm_exterior_series_le_one {c : ℕ → ℂ} {z w : ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 1) (hz : 2 ≤ ‖z‖)
    (hw : HasSum (fun n => c n * (z⁻¹) ^ (n + 1)) w) : ‖w‖ ≤ 1 := by
  let r : ℝ := ‖z‖⁻¹
  have hr0 : 0 ≤ r := inv_nonneg.mpr (norm_nonneg z)
  have hrhalf : r ≤ 1 / 2 := by
    dsimp only [r]
    simpa only [one_div] using
      (inv_le_inv₀ (by linarith : 0 < ‖z‖) (by norm_num : (0 : ℝ) < 2)).mpr hz
  have hr1 : r < 1 := by linarith
  have hg : HasSum (fun n : ℕ => r ^ (n + 1)) (r / (1 - r)) := by
    simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  have hle := hw.norm_le_of_bounded hg (fun n => show ‖c n * (z⁻¹) ^ (n + 1)‖ ≤ r ^ (n + 1) from by
    rw [norm_mul, norm_pow, norm_inv]
    exact mul_le_of_le_one_left (pow_nonneg hr0 _) (hc n))
  refine hle.trans ?_
  apply (div_le_one (by linarith : 0 < 1 - r)).mpr
  linarith
theorem ExteriorCoefficientAreaTheorem.exterior_bound
    (harea : ExteriorCoefficientAreaTheorem) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hinj : InjOn F {z | 1 < ‖z‖})
    (hnorm : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∀ z : ℂ, 2 ≤ ‖z‖ → ‖F z - z‖ ≤ 1 := by
  obtain ⟨c, hc, hbound, hseries⟩ := harea F hF hinj hnorm
  intro z hz
  exact norm_exterior_series_le_one (norm_coefficient_le_one hc hbound) hz
    (hseries z (by linarith))
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem principal_remainder_rescale {F : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hF : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    (fun z => F (a * z) / a - z) =O[cobounded ℂ] (fun z => z⁻¹) := by
  have hs := hF.comp_tendsto (tendsto_mul_left_cobounded ha)
  have hi : (fun z : ℂ => (a * z)⁻¹) =O[cobounded ℂ] (fun z => z⁻¹) := by
    simpa only [smul_eq_mul, mul_inv_rev, mul_comm] using
      (IsBigO.const_smul_self (f' := fun z : ℂ => z⁻¹) (l := cobounded ℂ) a⁻¹)
  have hm := (hs.trans hi).const_smul_left a⁻¹
  apply hm.congr_left
  intro z
  change a⁻¹ * (F (a * z) - a * z) = F (a * z) / a - z
  field_simp
theorem ExteriorCoefficientAreaTheorem.scaled_exterior_bound
    (harea : ExteriorCoefficientAreaTheorem) {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (hinj : InjOn F {z | R < ‖z‖})
    (hnorm : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∀ z : ℂ, 2 * R ≤ ‖z‖ → ‖F z - z‖ ≤ R := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hnormR : ‖(R : ℂ)‖ = R := by simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  let H : ℂ → ℂ := fun z => F ((R : ℂ) * z) / (R : ℂ)
  have harg {z : ℂ} (hz : 1 < ‖z‖) : R < ‖(R : ℂ) * z‖ := by
    rw [norm_mul, hnormR]
    nlinarith
  have hH : DifferentiableOn ℂ H {z | 1 < ‖z‖} := by
    intro z hz
    have hfd := (hF _ (harg hz)).differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (harg hz))
    exact ((hfd.comp z ((differentiableAt_id.const_mul (R : ℂ)))).div_const _).differentiableWithinAt
  have hHi : InjOn H {z | 1 < ‖z‖} := by
    intro z hz w hw heq
    have heq' : F ((R : ℂ) * z) = F ((R : ℂ) * w) := (div_left_inj' hRc).mp heq
    exact mul_left_cancel₀ hRc (hinj (harg hz) (harg hw) heq')
  have hnH := principal_remainder_rescale hRc hnorm
  intro z hz
  have hnormquot : ‖z / (R : ℂ)‖ = ‖z‖ / R := by rw [norm_div, hnormR]
  have hquot : 2 ≤ ‖z / (R : ℂ)‖ := by
    rw [hnormquot]
    exact (le_div_iff₀ hR).mpr (by linarith)
  have hb := harea.exterior_bound hH hHi hnH (z / (R : ℂ)) hquot
  have heq : H (z / (R : ℂ)) - z / (R : ℂ) = (F z - z) / (R : ℂ) := by
    dsimp only [H]
    rw [mul_div_cancel₀ z hRc]
    ring
  rw [heq, norm_div, hnormR] at hb
  exact (div_le_one hR).mp hb
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem norm_exterior_series_le_two_inv {c : ℕ → ℂ} {z w : ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 1) (hz : 2 ≤ ‖z‖)
    (hw : HasSum (fun n => c n * (z⁻¹) ^ (n + 1)) w) : ‖w‖ ≤ 2 * ‖z‖⁻¹ := by
  let r : ℝ := ‖z‖⁻¹
  have hr0 : 0 ≤ r := inv_nonneg.mpr (norm_nonneg z)
  have hrhalf : r ≤ 1 / 2 := by
    dsimp only [r]
    simpa only [one_div] using
      (inv_le_inv₀ (by linarith : 0 < ‖z‖) (by norm_num : (0 : ℝ) < 2)).mpr hz
  have hr1 : r < 1 := by linarith
  have hg : HasSum (fun n : ℕ => r ^ (n + 1)) (r / (1 - r)) := by
    simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  have hle := hw.norm_le_of_bounded hg (fun n => show ‖c n * (z⁻¹) ^ (n + 1)‖ ≤ r ^ (n + 1) from by
    rw [norm_mul, norm_pow, norm_inv]
    exact mul_le_of_le_one_left (pow_nonneg hr0 _) (hc n))
  refine hle.trans ?_
  change r / (1 - r) ≤ 2 * r
  apply (div_le_iff₀ (by linarith : 0 < 1 - r)).mpr
  nlinarith [mul_nonneg hr0 (show 0 ≤ 1 - 2 * r by linarith)]
theorem ExteriorCoefficientAreaTheorem.exterior_decay
    (harea : ExteriorCoefficientAreaTheorem) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hinj : InjOn F {z | 1 < ‖z‖})
    (hnorm : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∀ z : ℂ, 2 ≤ ‖z‖ → ‖F z - z‖ ≤ 2 * ‖z‖⁻¹ := by
  obtain ⟨c, hc, hbound, hseries⟩ := harea F hF hinj hnorm
  intro z hz
  exact norm_exterior_series_le_two_inv (norm_coefficient_le_one hc hbound) hz
    (hseries z (by linarith))
set_option maxHeartbeats 480000 in
theorem ExteriorCoefficientAreaTheorem.scaled_exterior_decay
    (harea : ExteriorCoefficientAreaTheorem) {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (hinj : InjOn F {z | R < ‖z‖})
    (hnorm : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∀ z : ℂ, 2 * R ≤ ‖z‖ → ‖F z - z‖ ≤ 2 * R ^ 2 / ‖z‖ := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hnormR : ‖(R : ℂ)‖ = R := by simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  let H : ℂ → ℂ := fun z => F ((R : ℂ) * z) / (R : ℂ)
  have harg {z : ℂ} (hz : 1 < ‖z‖) : R < ‖(R : ℂ) * z‖ := by
    rw [norm_mul, hnormR]
    nlinarith
  have hH : DifferentiableOn ℂ H {z | 1 < ‖z‖} := by
    intro z hz
    have hfd := (hF _ (harg hz)).differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (harg hz))
    exact ((hfd.comp z ((differentiableAt_id.const_mul (R : ℂ)))).div_const _).differentiableWithinAt
  have hHi : InjOn H {z | 1 < ‖z‖} := by
    intro z hz w hw heq
    have heq' : F ((R : ℂ) * z) = F ((R : ℂ) * w) := (div_left_inj' hRc).mp heq
    exact mul_left_cancel₀ hRc (hinj (harg hz) (harg hw) heq')
  have hnH := principal_remainder_rescale hRc hnorm
  intro z hz
  have hnormquot : ‖z / (R : ℂ)‖ = ‖z‖ / R := by rw [norm_div, hnormR]
  have hquot : 2 ≤ ‖z / (R : ℂ)‖ := by
    rw [hnormquot]
    exact (le_div_iff₀ hR).mpr (by linarith)
  have hb := harea.exterior_decay hH hHi hnH (z / (R : ℂ)) hquot
  have heq : H (z / (R : ℂ)) - z / (R : ℂ) = (F z - z) / (R : ℂ) := by
    dsimp only [H]
    rw [mul_div_cancel₀ z hRc]
    ring
  rw [heq, norm_div, hnormR, hnormquot] at hb
  have hzn : 0 < ‖z‖ := by linarith
  have hb' := (div_le_iff₀ hR).mp hb
  calc
    ‖F z - z‖ ≤ 2 * (‖z‖ / R)⁻¹ * R := hb'
    _ = 2 * R ^ 2 / ‖z‖ := by field_simp
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Asymptotics Bornology
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
namespace PrincipalSmoothApproximation
variable {g : PlaneL2} {k R : ℝ} (S : PrincipalSmoothApproximation g k R)
lemma holomorphic_exterior (n : ℕ) {z : ℂ} (hz : R+2 ≤ ‖z‖) :
    DifferentiableAt ℂ (S.map n : ℂ → ℂ) z := by
  apply differentiableAt_of_partialBar_zero ((S.smooth n).differentiable (by simp) z)
  rw [S.equation n z, S.coefficient_zero n z hz, zero_mul]
lemma principal (n : ℕ) :
    Tendsto (fun z => S.map n z-z) (cobounded ℂ) (𝓝 0) := by
  have h := cauchyTransform_zero_at_infty (S.density n)
  rw [Metric.cobounded_eq_cocompact]
  simpa only [S.values, add_sub_cancel_left] using h
lemma principal_bigO (n : ℕ) :
    (fun z => S.map n z-z) =O[cobounded ℂ] (fun z => z⁻¹) := by
  apply principal_bigO_of_exterior_holomorphic _ (S.principal n)
  exact (eventually_cobounded_le_norm (R+2)).mono fun z hz => S.holomorphic_exterior n hz
lemma exterior_bounds (harea : ExteriorCoefficientAreaTheorem) {T : ℝ}
    (hT : 0 < T) (hRT : R+2 ≤ T) :
    (∀ n z, 2*T ≤ ‖z‖ → ‖S.map n z-z‖ ≤ T) ∧
    ∀ n z, 2*T ≤ ‖z‖ → ‖S.map n z-z‖ ≤ 2*T^2/‖z‖ := by
  have hd (n : ℕ) : DifferentiableOn ℂ (S.map n : ℂ → ℂ) {z | T < ‖z‖} :=
    fun z hz => (S.holomorphic_exterior n (hRT.trans hz.le)).differentiableWithinAt
  exact ⟨fun n => harea.scaled_exterior_bound hT (hd n)
      (S.map n).injective.injOn (S.principal_bigO n),
    fun n => harea.scaled_exterior_decay hT (hd n)
      (S.map n).injective.injOn (S.principal_bigO n)⟩
end PrincipalSmoothApproximation
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma homeomorph_disk_bound (F : ℂ ≃ₜ ℂ) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hb : ∀ z, ‖z‖ = r → ‖F z‖ ≤ M) :
    ∀ z, ‖z‖ ≤ r → ‖F z‖ ≤ M := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    (nonempty_closedBall.mpr hr.le) F.continuous.norm.continuousOn
  have hxn : ‖x‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hxbound : ‖F x‖ ≤ M := by
    by_contra hn
    have hnorm : 0 < ‖F x‖ := lt_of_le_of_lt hM (lt_of_not_ge hn)
    have hxlt : ‖x‖ < r := lt_of_le_of_ne hxn (fun he => hn (hb x he))
    have hnhds : closedBall (0 : ℂ) r ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (by
        simpa only [mem_ball, dist_zero_right] using hxlt)) ball_subset_closedBall
    have hl : IsLocalMax (fun z => ‖F z‖) x := hmax.isLocalMax hnhds
    have hsq : IsLocalMax (fun z => ‖F z‖^2) x := by
      filter_upwards [hl] with z hz
      nlinarith [norm_nonneg (F z), norm_nonneg (F x)]
    have hsq' : IsLocalMax (fun z : ℂ => ‖z‖^2) (F x) := by
      have hsq'' : IsLocalMax (fun z => ‖F z‖^2) (F.symm (F x)) := by
        simpa only [F.symm_apply_apply] using hsq
      simpa only [Function.comp_def, F.apply_symm_apply] using
        hsq''.comp_continuous F.symm.continuous.continuousAt
    have he := hsq'.hasFDerivAt_eq_zero (hasStrictFDerivAt_norm_sq (F x)).hasFDerivAt
    have hz := congrArg (fun L : ℂ →L[ℝ] ℝ => L (F x)) he
    simp only [two_smul, add_apply, innerSL_apply_apply,
      zero_apply, real_inner_self_eq_norm_sq] at hz
    nlinarith
  intro z hz
  exact (hmax (by simpa only [mem_closedBall, dist_zero_right] using hz)).trans hxbound
lemma principal_homeomorph_pointwise_bounds (F : ℂ ≃ₜ ℂ) {R : ℝ} (hR : 0 < R)
    (hb : ∀ z, 2*R ≤ ‖z‖ → ‖F z-z‖ ≤ R) :
    (∀ z, ‖F z‖ ≤ max (3*R) (‖z‖+R)) ∧
      ∀ w, ‖F.symm w‖ ≤ max (2*R) (‖w‖+R) := by
  have hinner : ∀ z, ‖z‖ ≤ 2*R → ‖F z‖ ≤ 3*R := by
    apply homeomorph_disk_bound F (by positivity) (by positivity)
    intro z hz
    have := hb z hz.ge
    have := norm_le_norm_sub_add (F z) z
    linarith
  constructor
  · intro z
    by_cases hz : 2*R ≤ ‖z‖
    · apply le_trans _ (le_max_right _ _)
      linarith [norm_le_norm_sub_add (F z) z, hb z hz]
    · exact (hinner z (le_of_not_ge hz)).trans (le_max_left _ _)
  · intro w
    by_cases hw : 2*R ≤ ‖F.symm w‖
    · have hh := hb (F.symm w) hw
      rw [F.apply_symm_apply] at hh
      have hn := norm_le_norm_sub_add (F.symm w) w
      rw [norm_sub_rev] at hn
      apply le_trans _ (le_max_right _ _)
      linarith
    · exact (le_of_not_ge hw).trans (le_max_left _ _)
lemma principal_homeomorph_displacement_bound (F : ℂ ≃ₜ ℂ) {R : ℝ} (hR : 0 < R)
    (hb : ∀ z, 2*R ≤ ‖z‖ → ‖F z-z‖ ≤ R) :
    ∀ z, ‖F z-z‖ ≤ 5*R := by
  intro z
  by_cases hz : 2*R ≤ ‖z‖
  · exact (hb z hz).trans (by linarith)
  · have hzn : ‖z‖ < 2*R := lt_of_not_ge hz
    have hF := (principal_homeomorph_pointwise_bounds F hR hb).1 z
    have hm : max (3*R) (‖z‖+R) = 3*R := max_eq_left (by linarith)
    rw [hm] at hF
    exact (norm_sub_le (F z) z).trans (by linarith)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open CannonPlane
lemma principal_smooth_homeomorph_subsequence (F : ℕ → ℂ ≃ₜ ℂ)
    (hF : ∀ n, ContDiff ℝ 1 (F n : ℂ → ℂ))
    (hFi : ∀ n, ContDiff ℝ 1 ((F n).symm : ℂ → ℂ))
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R)
    (hD : ∀ n z, ‖fderiv ℝ (F n : ℂ → ℂ) z‖^2 ≤
      K*|(fderiv ℝ (F n : ℂ → ℂ) z).det|)
    (hDi : ∀ n z, ‖fderiv ℝ ((F n).symm : ℂ → ℂ) z‖^2 ≤
      K*|(fderiv ℝ ((F n).symm : ℂ → ℂ) z).det|)
    (hb : ∀ n z, 2*R ≤ ‖z‖ → ‖F n z-z‖ ≤ R) :
    ∃ H : ℂ ≃ₜ ℂ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => homeomorphMap (F (σ n))) atTop (𝓝 (homeomorphMap H)) ∧
      Tendsto (fun n => homeomorphMap (F (σ n)).symm) atTop
        (𝓝 (homeomorphMap H.symm)) := by
  have hr : UniformRelativeControl (fun n z => F n z) := by
    intro ε hε
    obtain ⟨η, hη, h⟩ := smooth_qc_uniform_shrink hK ε hε
    exact ⟨η, hη, fun n => h (F n) (hFi n) (hDi n)⟩
  have hri : UniformRelativeControl (fun n z => (F n).symm z) := by
    intro ε hε
    obtain ⟨η, hη, h⟩ := smooth_qc_uniform_shrink hK ε hε
    exact ⟨η, hη, fun n => h (F n).symm (hF n) (hD n)⟩
  have hbounds := fun n => principal_homeomorph_pointwise_bounds (F n) hR (hb n)
  have hbf : ∀ z, ∃ B, ∀ n, ‖F n z‖ ≤ B :=
    fun z => ⟨max (3*R) (‖z‖+R), fun n => (hbounds n).1 z⟩
  have hbi : ∀ z, ∃ B, ∀ n, ‖(F n).symm z‖ ≤ B :=
    fun z => ⟨max (2*R) (‖z‖+R), fun n => (hbounds n).2 z⟩
  exact pointwise_bounded_homeomorph_subsequence F
    (relative_control_equicontinuous _ hr hbf)
    (relative_control_equicontinuous _ hri hbi) hbf hbi
lemma principal_limit_decay {F : ℕ → ℂ → ℂ} {H : ℂ → ℂ} {R : ℝ}
    (hlim : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (H z)))
    (hb : ∀ n z, 2*R ≤ ‖z‖ → ‖F n z-z‖ ≤ 2*R^2/‖z‖) :
    Tendsto (fun z => H z-z) (Bornology.cobounded ℂ) (𝓝 0) := by
  have hbound (z : ℂ) (hz : 2*R ≤ ‖z‖) : ‖H z-z‖ ≤ 2*R^2/‖z‖ :=
    le_of_tendsto ((hlim z).sub_const z |>.norm) (.of_forall (fun n => hb n z hz))
  apply squeeze_zero_norm' (a := fun z : ℂ => 2*R^2/‖z‖) ?_ ?_
  · filter_upwards [eventually_cobounded_le_norm (2*R)] with z hz
    exact hbound z hz
  · simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop) :
        Tendsto (fun z : ℂ => (2*R^2)*‖z‖⁻¹) (Bornology.cobounded ℂ) (𝓝 ((2*R^2)*0)))
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
def principalDirectionalCorrection (g : PlaneL2) (v : ℂ) : PlaneL2 :=
  v • beurling g + star v • g
lemma principalDirectionalCorrection_ae (g : PlaneL2) (v : ℂ) :
    principalDirectionalCorrection g v =ᵐ[volume]
      fun z => v*beurling g z + star v*g z := by
  filter_upwards [Lp.coeFn_add (v • beurling g) (star v • g),
    Lp.coeFn_smul v (beurling g), Lp.coeFn_smul (star v) g] with z h1 h2 h3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
  exact h1.trans (congrArg₂ (· + ·) h2 h3)
lemma principalDirectionalCorrection_tendsto {gₙ : ℕ → PlaneL2} {g : PlaneL2}
    (hg : Tendsto gₙ atTop (𝓝 g)) (v : ℂ) :
    Tendsto (fun n => principalDirectionalCorrection (gₙ n) v) atTop
      (𝓝 (principalDirectionalCorrection g v)) :=
  (((beurling.continuous.tendsto g).comp hg).const_smul v).add (hg.const_smul (star v))
namespace PrincipalSmoothApproximation
variable {g : PlaneL2} {k R : ℝ} (S : PrincipalSmoothApproximation g k R)
lemma directional_derivative_ae (n : ℕ) (v : ℂ) :
    (fun z => fderiv ℝ (S.map n : ℂ → ℂ) z v) =ᵐ[volume]
      fun z => v+principalDirectionalCorrection ((S.density n).toLp 2 (μ:=volume)) v z := by
  filter_upwards [principalDirectionalCorrection_ae ((S.density n).toLp 2 (μ:=volume)) v,
    (S.density n).coeFn_toLp 2 volume,
    (schwartz_smoothL2 (S.density n)).beurling.representative_ae] with z hc hd hB
  change (beurling ((S.density n).toLp 2 (μ:=volume))) z =
    smoothBeurling (S.density n) z at hB
  rw [hc, hd, hB, fderiv_wirtinger, (S.partials n z).1, (S.partials n z).2]
  ring
lemma limit_weak_direction {H : ℂ → ℂ} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (ht : ∀ z, Tendsto (fun n => S.map (σ n) z) atTop (𝓝 (H z)))
    {T : ℝ} (hT : 0 < T)
    (hb : ∀ n z, 2*T ≤ ‖z‖ → ‖S.map n z-z‖ ≤ T) (v : ℂ) :
    ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, H z*fderiv ℝ (φ : ℂ → ℂ) z v) =
        -(∫ z, (v+principalDirectionalCorrection g v z)*φ z) := by
  apply smooth_limit_weak_derivative (fun n z => S.map (σ n) z) H
    (fun n => (S.smooth (σ n)).of_le (by simp)) (by positivity : 0 ≤ 5*T)
    (fun n => principal_homeomorph_displacement_bound (S.map (σ n)) hT (hb (σ n))) ht v
    (fun n => principalDirectionalCorrection ((S.density (σ n)).toLp 2 (μ:=volume)) v)
    (principalDirectionalCorrection g v) (fun n => S.directional_derivative_ae (σ n) v)
  exact (principalDirectionalCorrection_tendsto S.strong_density v).comp hσ.tendsto_atTop
end PrincipalSmoothApproximation
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
lemma smooth_homeomorph_partialZ_ne_zero (F : ℂ ≃ₜ ℂ)
    (hF : Differentiable ℝ (F : ℂ → ℂ))
    (hFi : Differentiable ℝ (F.symm : ℂ → ℂ)) (μ : ℂ → ℂ)
    (he : ∀ z, partialBar F z=μ z*partialZ F z) (z : ℂ) : partialZ F z ≠ 0 := by
  intro hz
  have hz' : partialBar F z=0 := by rw [he z, hz, mul_zero]
  have hzero : fderiv ℝ (F : ℂ → ℂ) z 1=0 := by
    rw [fderiv_wirtinger F z, hz, hz']
    simp
  have hc := ((hFi (F z)).hasFDerivAt.comp z (hF z).hasFDerivAt).fderiv
  have hid : (F.symm : ℂ → ℂ) ∘ F=id := funext F.symm_apply_apply
  rw [hid, fderiv_id] at hc
  have hh := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hc
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    hzero, map_zero] at hh
  exact one_ne_zero hh
lemma smooth_beltrami_two_sided_distortion (F : ℂ ≃ₜ ℂ)
    (hF : ContDiff ℝ ∞ (F : ℂ → ℂ))
    (hFi : ContDiff ℝ ∞ (F.symm : ℂ → ℂ)) (μ : ℂ → ℂ)
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k)
    (he : ∀ z, partialBar F z=μ z*partialZ F z) :
    (∀ z, ‖fderiv ℝ (F : ℂ → ℂ) z‖^2 ≤
      ((1+k)/(1-k))*|(fderiv ℝ (F : ℂ → ℂ) z).det|) ∧
    ∀ z, ‖fderiv ℝ (F.symm : ℂ → ℂ) z‖^2 ≤
      ((1+k)/(1-k))*|(fderiv ℝ (F.symm : ℂ → ℂ) z).det| := by
  have hd := hF.differentiable (by simp)
  have hdi := hFi.differentiable (by simp)
  have hn := smooth_homeomorph_partialZ_ne_zero F hd hdi μ he
  constructor
  · intro z
    exact (wirtinger_energy_distortion _ _ _ (fderiv_wirtinger F z) hk hk1 (by
      rw [he, norm_mul]
      exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))).2
  · intro z
    have hi := inverse_partialBar F hd hdi μ he hn z
    exact (wirtinger_energy_distortion _ _ _ (fderiv_wirtinger F.symm z) hk hk1 (by
      rw [hi, norm_mul, norm_neg, norm_star]
      exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))).2
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami CannonPlane
structure PrincipalMapLimit {g : PlaneL2} {k R : ℝ}
    (S : PrincipalSmoothApproximation g k R) where
  map : ℂ ≃ₜ ℂ
  index : ℕ → ℕ
  index_strict : StrictMono index
  forward : Tendsto (fun n => homeomorphMap (S.map (index n))) atTop
    (𝓝 (homeomorphMap map))
  inverse : Tendsto (fun n => homeomorphMap (S.map (index n)).symm) atTop
    (𝓝 (homeomorphMap map.symm))
  principal : Tendsto (fun z => map z-z) (Bornology.cobounded ℂ) (𝓝 0)
  weak : ∀ (v : ℂ) (φ : SchwartzMap ℂ ℂ), HasCompactSupport (φ : ℂ → ℂ) →
    (∫ z, map z*fderiv ℝ (φ : ℂ → ℂ) z v) =
      -(∫ z, (v+principalDirectionalCorrection g v z)*φ z)
namespace PrincipalSmoothApproximation
variable {g : PlaneL2} {k R : ℝ} (S : PrincipalSmoothApproximation g k R)
lemma exists_principal_limit_data (harea : ExteriorCoefficientAreaTheorem)
    (hk : 0 ≤ k) (hk1 : k < 1) {T : ℝ} (hT : 0 < T) (hRT : R+2 ≤ T) :
    Nonempty (PrincipalMapLimit S) := by
  have hK : 0 ≤ (1+k)/(1-k) := div_nonneg (by linarith) (by linarith)
  have hdist (n : ℕ) := smooth_beltrami_two_sided_distortion (S.map n)
    (S.smooth n) (S.inverse_smooth n) (S.coefficient n) hk hk1
    (S.coefficient_bound n) (S.equation n)
  obtain ⟨hb, hdecay⟩ := S.exterior_bounds harea hT hRT
  obtain ⟨H, σ, hσ, hlim, hinverse⟩ := principal_smooth_homeomorph_subsequence S.map
    (fun n => (S.smooth n).of_le (by simp))
    (fun n => (S.inverse_smooth n).of_le (by simp)) hK hT
    (fun n => (hdist n).1) (fun n => (hdist n).2) hb
  have hp (z : ℂ) : Tendsto (fun n => S.map (σ n) z) atTop (𝓝 (H z)) :=
    (continuous_eval_const z).tendsto (homeomorphMap H) |>.comp hlim
  exact ⟨⟨H, σ, hσ, hlim, hinverse,
    principal_limit_decay hp (fun n => hdecay (σ n)),
    fun v => S.limit_weak_direction hσ hp hT hb v⟩⟩
end PrincipalSmoothApproximation
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric Asymptotics Bornology Real
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma circleAverage_comp_inv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (r : ℝ) :
    circleAverage (fun z => f z⁻¹) 0 r = circleAverage f 0 r⁻¹ := by
  rw [circleAverage_eq_circleAverage_zero_one,
    circleAverage_eq_circleAverage_zero_one (f := f)]
  simp only [add_zero, mul_inv_rev, Complex.ofReal_inv]
  have he : (fun z : ℂ => f (z⁻¹ * (r : ℂ)⁻¹)) =
      (fun z : ℂ => f ((r : ℂ)⁻¹ * z)) ∘ (fun z => z⁻¹) := by
    funext z
    simp only [comp_apply, mul_comm]
  rw [he]
  simpa only [Function.comp_def] using
    (circleAverage_zero_one_congr_inv (f := fun z : ℂ => f ((r : ℂ)⁻¹ * z)))
lemma invertedPrincipalRemainder_analyticOnNhd {F : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0)) :
    AnalyticOnNhd ℂ (invertedPrincipalRemainder F) (ball 0 R⁻¹) := by
  have hfar : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with z hz
    exact (hF z hz).differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
  intro w hw
  by_cases hw0 : w = 0
  · subst w
    exact invertedPrincipalRemainder_analytic hfar ht
  · have hwR : R < ‖w⁻¹‖ := by
      rw [norm_inv]
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hwlt : ‖w‖ < R⁻¹ := by simpa only [mem_ball, dist_zero_right] using hw
      exact (lt_inv_comm₀ hR hwpos).mpr hwlt
    have ha := hF.analyticAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hwR)
    have hi : AnalyticAt ℂ (fun z : ℂ => z⁻¹) w := analyticAt_inv hw0
    apply ((ha.comp hi).sub hi).congr
    filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
    exact (Function.update_of_ne hz _ _).symm
def invertedPrincipalDerivative (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  1 - w^2 * deriv (invertedPrincipalRemainder F) w
lemma invertedPrincipalDerivative_eq {F : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0)
    (hF : DifferentiableAt ℂ F w⁻¹) :
    invertedPrincipalDerivative F w = deriv F w⁻¹ := by
  have hi : HasDerivAt (fun z : ℂ => z⁻¹) (-w⁻¹^2) w := by
    simpa only [inv_pow] using (hasDerivAt_inv hw)
  have hu := (hF.hasDerivAt.comp w hi).sub hi
  have hue : HasDerivAt (invertedPrincipalRemainder F)
      (deriv F w⁻¹ * (-w⁻¹^2) - (-w⁻¹^2)) w := by
    apply hu.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    exact Function.update_of_ne hz _ _
  rw [invertedPrincipalDerivative, hue.deriv]
  field_simp
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric Real MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def diskTaylorCoefficient (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
lemma circleAverage_inv_pow_mul {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (n : ℕ) :
    circleAverage (fun z => (z^n)⁻¹ * f z) 0 r = diskTaylorCoefficient f n := by
  rw [circleAverage_eq_circleIntegral hr.ne']
  have he : (fun z : ℂ => (z-0)⁻¹ • ((z^n)⁻¹ * f z)) =
      (fun z : ℂ => (1/(z-0)^(n+1)) • f z) := by
    funext z
    simp only [sub_zero, smul_eq_mul, one_div, pow_succ, mul_inv_rev]
    ring
  rw [he, hf.circleIntegral_one_div_sub_center_pow_smul hr n]
  dsimp only [diskTaylorCoefficient]
  rw [smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
lemma fourier_negative_eq_circle_inv_pow {r T : ℝ} (hT : T = 2*Real.pi)
    (hr : 0 < r) (n : ℕ) (θ : ℝ) :
    fourier (-(n : ℤ)) (θ : AddCircle T) =
      (r : ℂ)^n * (circleMap 0 r θ ^ n)⁻¹ := by
  rw [fourier_coe_apply, hT]
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (-(n : ℤ) : ℤ) * θ / (2*Real.pi : ℝ)) =
      -((n : ℂ) * ((θ : ℂ)*Complex.I)) := by
    push_cast
    field_simp
  rw [harg, Complex.exp_neg, Complex.exp_nat_mul]
  rw [circleMap_zero, mul_pow, mul_inv_rev]
  have hn : (r : ℂ)^n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')
  field_simp
lemma holomorphic_circle_fourierCoefficient {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (n : ℕ) :
    fourierCoeffOn (show (0 : ℝ) < 2*Real.pi by positivity)
      (fun θ => f (circleMap 0 r θ)) (n : ℤ) =
      (r : ℂ)^n * diskTaylorCoefficient f n := by
  rw [fourierCoeffOn_eq_integral]
  simp_rw [fourier_negative_eq_circle_inv_pow (sub_zero (2*Real.pi)) hr n]
  simp only [smul_eq_mul, mul_assoc]
  rw [intervalIntegral.integral_const_mul, ← circleAverage_inv_pow_mul hr hf n]
  simp only [sub_zero, one_div, circleAverage, Complex.real_smul]
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric Real MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma diskTaylorCoefficient_mul_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (n k : ℕ) : diskTaylorCoefficient (fun z => z^k*f z) (n+k) =
      diskTaylorCoefficient f n := by
  have hp : ContDiffAt ℂ (n+k) (fun z : ℂ => z^k) 0 :=
    (contDiff_id.pow k).contDiffAt
  have hd : ContDiffAt ℂ (n+k) f 0 := hf.contDiffAt
  unfold diskTaylorCoefficient
  rw [iteratedDeriv_fun_mul hp hd]
  simp only [iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single k]
  · simp only [ite_true, Nat.add_sub_cancel_right]
    rw [Nat.cast_choose ℂ (by omega : k ≤ n+k), Nat.add_sub_cancel_right]
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk : ((n+k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  · intro i _ hik
    simp [hik]
  · intro hk
    exact (hk (Finset.mem_range.mpr (by omega))).elim
lemma diskTaylorCoefficient_deriv {f : ℂ → ℂ} (n : ℕ) :
    diskTaylorCoefficient (deriv f) n = (n+1 : ℂ)*diskTaylorCoefficient f (n+1) := by
  unfold diskTaylorCoefficient
  rw [← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hs : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
lemma invertedPrincipalDerivative_coefficient {F : ℂ → ℂ}
    (hF : AnalyticAt ℂ (invertedPrincipalRemainder F) 0) (n : ℕ) :
    diskTaylorCoefficient (invertedPrincipalDerivative F) (n+2) =
      -(n+1 : ℂ) * diskTaylorCoefficient (invertedPrincipalRemainder F) (n+1) := by
  have he : diskTaylorCoefficient (invertedPrincipalDerivative F) (n+2) =
      -diskTaylorCoefficient (fun z => z^2*deriv (invertedPrincipalRemainder F) z) (n+2) := by
    unfold diskTaylorCoefficient invertedPrincipalDerivative
    rw [iteratedDeriv_const_sub (by omega) 1, iteratedDeriv_neg]
    ring
  rw [he, diskTaylorCoefficient_mul_pow hF.deriv n 2, diskTaylorCoefficient_deriv]
  ring
lemma principal_laurent_hasSum {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ (invertedPrincipalRemainder F) (ball 0 1))
    {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun n => diskTaylorCoefficient (invertedPrincipalRemainder F) (n+1) *
      (z⁻¹)^(n+1)) (F z-z) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [norm_nonneg z])
  have hw : z⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, norm_inv]
    exact (inv_lt_one₀ (by linarith : 0 < ‖z‖)).mpr hz
  have hs := Complex.hasSum_taylorSeries_on_ball hF.differentiableOn hw
  have hsum : HasSum (fun n => diskTaylorCoefficient (invertedPrincipalRemainder F) n *
      (z⁻¹)^n) (invertedPrincipalRemainder F z⁻¹) := by
    convert (postTransparency := .instances) hs using 1
    funext n
    simp only [diskTaylorCoefficient, sub_zero, smul_eq_mul]
    ring
  have he := (hasSum_nat_add_iff' 1).mpr hsum
  simpa [diskTaylorCoefficient, invertedPrincipalRemainder, hz0] using he
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric Real MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma holomorphic_circle_memLp {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (sphere 0 r)) :
    MemLp (fun θ => f (circleMap 0 r θ)) 2 (volume.restrict (Ioc 0 (2*Real.pi))) := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) := by
    apply hf.comp_continuous (continuous_circleMap 0 r)
    intro θ
    simpa only [abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hc).isBounded.exists_norm_le
  apply MemLp.of_bound hc.aestronglyMeasurable.restrict C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact hC _ (mem_image_of_mem _ ⟨hθ.1.le, hθ.2⟩)
lemma holomorphic_circle_bessel {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (S : Finset ℕ) :
    ∑ n ∈ S, ‖diskTaylorCoefficient f n‖^2 * r^(2*n) ≤
      circleAverage (fun z => ‖f z‖^2) 0 r := by
  have hc : ContinuousOn f (sphere 0 r) := hf.continuousOn.mono sphere_subset_closedBall
  have hs := hasSum_sq_fourierCoeffOn (show (0 : ℝ) < 2*Real.pi by positivity)
    (holomorphic_circle_memLp hr hc)
  have hle := hs.summable.sum_le_tsum (s := S.image (fun n : ℕ => (n : ℤ)))
    (fun n _ => sq_nonneg ‖fourierCoeffOn (show (0 : ℝ) < 2*Real.pi by positivity)
      (fun θ => f (circleMap 0 r θ)) n‖)
  rw [hs.tsum_eq, Finset.sum_image (by intro a _ b _ hab; exact Int.ofNat_inj.mp hab)] at hle
  have he (n : ℕ) :
      ‖fourierCoeffOn (show (0 : ℝ) < 2*Real.pi by positivity)
        (fun θ => f (circleMap 0 r θ)) (n : ℤ)‖^2 =
        ‖diskTaylorCoefficient f n‖^2*r^(2*n) := by
    rw [holomorphic_circle_fourierCoefficient hr hf n, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    ring
  simp_rw [he] at hle
  simpa only [sub_zero, smul_eq_mul, circleAverage] using hle
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric Real MeasureTheory Asymptotics Bornology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def principalLaurentCoefficient (F : ℂ → ℂ) (n : ℕ) : ℂ :=
  diskTaylorCoefficient (invertedPrincipalRemainder F) (n+1)
lemma invertedPrincipalDerivative_analyticOnNhd {F : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0)) :
    AnalyticOnNhd ℂ (invertedPrincipalDerivative F) (ball 0 R⁻¹) := by
  have hu := invertedPrincipalRemainder_analyticOnNhd hR hF ht
  intro w hw
  exact analyticAt_const.sub ((analyticAt_id.pow 2).mul (hu w hw).deriv)
lemma exterior_derivative_inverse_circle_average {F : ℂ → ℂ} {R r : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (hr : R < r) :
    circleAverage (fun z => ‖deriv F z‖^2) 0 r =
      circleAverage (fun w => ‖invertedPrincipalDerivative F w‖^2) 0 r⁻¹ := by
  rw [← circleAverage_comp_inv]
  apply circleAverage_congr_sphere
  intro z hz
  have hzn : ‖z‖ = r := by
    simpa only [mem_sphere, dist_zero_right, abs_of_pos (hR.trans hr)] using hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hzn]; exact (hR.trans hr).ne')
  have hdz : DifferentiableAt ℂ F z⁻¹⁻¹ := by
    simpa only [inv_inv] using (hF z (by simpa only [mem_ofPred_eq, hzn] using hr)).differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (by simpa only [mem_ofPred_eq, hzn] using hr))
  dsimp only
  rw [invertedPrincipalDerivative_eq (inv_ne_zero hz0) hdz, inv_inv]
lemma exterior_derivative_finite_coefficients {F : ℂ → ℂ} {R r : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0)) (hr : R < r) (N : ℕ) :
    1 + ∑ n ∈ Finset.range N, ((n : ℝ)+1)^2 * ‖principalLaurentCoefficient F n‖^2 *
      (r⁻¹)^(2*(n+2)) ≤ circleAverage (fun z => ‖deriv F z‖^2) 0 r := by
  have hrp : 0 < r := hR.trans hr
  have hu := invertedPrincipalRemainder_analyticOnNhd hR hF ht
  have hg := invertedPrincipalDerivative_analyticOnNhd hR hF ht
  have hsub : closedBall (0 : ℂ) r⁻¹ ⊆ ball 0 R⁻¹ := by
    apply closedBall_subset_ball
    exact (inv_lt_inv₀ hrp hR).mpr hr
  have hb := holomorphic_circle_bessel (inv_pos.mpr hrp) (hg.differentiableOn.mono hsub)
    (insert 0 ((Finset.range N).image (fun n => n+2)))
  rw [exterior_derivative_inverse_circle_average hR hF hr]
  have hz : 0 ∉ (Finset.range N).image (fun n => n+2) := by simp
  rw [Finset.sum_insert hz, Finset.sum_image (by intro a _ b _ hab; change a+2 = b+2 at hab; omega)] at hb
  have hc0 : diskTaylorCoefficient (invertedPrincipalDerivative F) 0 = 1 := by
    simp [diskTaylorCoefficient, invertedPrincipalDerivative]
  simp only [hc0, norm_one, one_pow, mul_one, Nat.mul_zero, pow_zero] at hb
  convert (postTransparency := .instances) hb using 1
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [invertedPrincipalDerivative_coefficient (hu 0 (by simpa using inv_pos.mpr hR)),
    norm_mul, norm_neg]
  have hn : ‖(n+1 : ℂ)‖ = (n : ℝ)+1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n+1)
  rw [hn]
  dsimp only [principalLaurentCoefficient]
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric Asymptotics Bornology Real MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma exterior_derivative_continuousOn_circle {F : ℂ → ℂ} {R r : ℝ}
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (hr : R < r) :
    ContinuousOn (deriv F) (sphere 0 r) := by
  apply (hF.deriv (isOpen_lt continuous_const continuous_norm)).continuousOn.mono
  intro z hz
  simpa only [mem_ofPred_eq, (mem_sphere_zero_iff_norm.mp hz)] using hr
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
theorem lintegral_polar_annulus (g : ℂ → ℝ≥0∞) (hg : Measurable g)
    {a b : ℝ} (ha : 0 ≤ a) :
    (∫⁻ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, g z) =
      ∫⁻ r in Ioo a b, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * g (Complex.polarCoord.symm (r, θ)) := by
  let A := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}
  let S := Ioo a b
  let T := Ioo (-Real.pi) Real.pi
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 * g (Complex.polarCoord.symm p)
  have hA : MeasurableSet A := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hP : MeasurableSet polarCoord.target :=
    polarCoord.open_target.measurableSet
  have hf : Measurable f := by
    apply Measurable.mul (ENNReal.measurable_ofReal.comp measurable_fst)
    apply hg.comp
    change Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hpolar := Complex.lintegral_comp_polarCoord_symm (A.indicator g)
  rw [lintegral_indicator hA] at hpolar
  calc
    _ = ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 * (A.indicator g) (Complex.polarCoord.symm p) := hpolar.symm
    _ = ∫⁻ p, (S ×ˢ T).indicator f p := by
      rw [← lintegral_indicator hP]
      apply lintegral_congr
      intro p
      by_cases hp : p ∈ polarCoord.target
      · have hp0 : 0 < p.1 := hp.1
        have hmem : Complex.polarCoord.symm p ∈ A ↔ p.1 ∈ S := by
          simp only [A, S, mem_ofPred_eq, mem_Ioo, Complex.norm_polarCoord_symm,
            abs_of_pos hp0]
        by_cases hS : p.1 ∈ S
        · have hST : p ∈ S ×ˢ T := ⟨hS, hp.2⟩
          rw [indicator_of_mem hp, indicator_of_mem hST, indicator_of_mem (hmem.mpr hS)]
        · have hST : p ∉ S ×ˢ T := fun h => hS h.1
          rw [indicator_of_mem hp, indicator_of_notMem hST,
            indicator_of_notMem (fun h => hS (hmem.mp h)), mul_zero]
      · have hST : p ∉ S ×ˢ T := by
          rintro ⟨hS, hT⟩
          exact hp ⟨lt_of_le_of_lt ha hS.1, hT⟩
        rw [indicator_of_notMem hp, indicator_of_notMem hST]
    _ = ∫⁻ p in S ×ˢ T, f p := lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo) f
    _ = _ := setLIntegral_prod f hf.aemeasurable
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set MeasureTheory Metric Real
open scoped ENNReal
noncomputable section
namespace S_arxiv_2603_15098
lemma complex_polar_symm_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply]
  apply Complex.ext <;> simp [circleMap_zero_re, circleMap_zero_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
lemma lintegral_circleMap_annulus (q : ℂ → ℝ≥0∞) (hq : Measurable q)
    {a b : ℝ} (ha : 0 ≤ a) :
    (∫⁻ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, q z) =
      ∫⁻ r in Ioo a b, ENNReal.ofReal r *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, q (circleMap 0 r θ) := by
  rw [lintegral_polar_annulus q hq ha]
  apply lintegral_congr
  intro r
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_congr
  intro θ
  rw [complex_polar_symm_circleMap]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric Real MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma integral_radial_inverse_power {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    (∫ r in Ioo a b, r*(r⁻¹)^(2*(n+2))) =
      ((a⁻¹)^(2*(n+1))-(b⁻¹)^(2*(n+1))) / (2*((n : ℝ)+1)) := by
  have hn : (2*(n+2)) = (2*(n+1)+1)+1 := by omega
  have he (r : ℝ) (hr : r ≠ 0) : r*(r⁻¹)^(2*(n+2)) =
      r^(-((2*(n+1)+1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow, hn, pow_succ]
    field_simp
  have hzero : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [uIcc_of_le hab.le]
    intro h
    exact ha.not_ge h.1
  have h := integral_zpow (a := a) (b := b)
    (n := -((2*(n+1)+1 : ℕ) : ℤ)) (Or.inr ⟨by omega, hzero⟩)
  have hexp : -((2*(n+1)+1 : ℕ) : ℤ)+1 = -((2*(n+1) : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast] at h
  push_cast at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  calc
    _ = ∫ r in a..b, r^(-((2*(n+1)+1 : ℕ) : ℤ)) := by
      apply intervalIntegral.integral_congr
      intro r hr
      exact he r (ne_of_gt (ha.trans_le ((uIcc_of_le hab.le ▸ hr).1)))
    _ = _ := by
      push_cast
      rw [h, inv_pow, inv_pow]
      have hn0 : (n : ℝ)+1 ≠ 0 := by positivity
      field_simp
      ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric Real MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def finiteCoefficientRadialDensity (d : ℕ → ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  2*Real.pi*r*(1+∑ n ∈ Finset.range N,
    ((n : ℝ)+1)^2*d n*(r⁻¹)^(2*(n+2)))
lemma finiteCoefficientRadialDensity_nonneg {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (N : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ finiteCoefficientRadialDensity d N r := by
  unfold finiteCoefficientRadialDensity
  apply mul_nonneg (by positivity)
  apply add_nonneg zero_le_one
  exact Finset.sum_nonneg (fun n _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hd n)) (by positivity))
lemma finiteCoefficientRadialDensity_integrable {a b : ℝ} (ha : 0 < a)
    (d : ℕ → ℝ) (N : ℕ) : IntegrableOn (finiteCoefficientRadialDensity d N) (Ioo a b) := by
  have hi : ContinuousOn (fun r : ℝ => r⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ (fun r hr => ne_of_gt (ha.trans_le hr.1))
  have hc : ContinuousOn (finiteCoefficientRadialDensity d N) (Icc a b) := by
    unfold finiteCoefficientRadialDensity
    exact (continuousOn_const.mul continuousOn_id).mul (continuousOn_const.add
      (continuousOn_finsetSum _ (fun n _ => continuousOn_const.mul (hi.pow _))))
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
lemma finiteCoefficientRadialDensity_integral {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (d : ℕ → ℝ) (N : ℕ) :
    (∫ r in Ioo a b, finiteCoefficientRadialDensity d N r) =
      Real.pi*(b^2-a^2)+Real.pi*∑ n ∈ Finset.range N, ((n : ℝ)+1)*d n*
        ((a⁻¹)^(2*(n+1))-(b⁻¹)^(2*(n+1))) := by
  have hi : ContinuousOn (fun r : ℝ => r⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ (fun r hr => ne_of_gt (ha.trans_le hr.1))
  have ht (n : ℕ) : IntegrableOn
      (fun r : ℝ => (2*Real.pi*((n : ℝ)+1)^2*d n)*(r*(r⁻¹)^(2*(n+2)))) (Ioo a b) :=
    ((continuousOn_const.mul (continuousOn_id.mul (hi.pow _))).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hl : IntegrableOn (fun r : ℝ => 2*Real.pi*r) (Ioo a b) :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have he : finiteCoefficientRadialDensity d N = fun r => 2*Real.pi*r+
      ∑ n ∈ Finset.range N, (2*Real.pi*((n : ℝ)+1)^2*d n)*(r*(r⁻¹)^(2*(n+2))) := by
    funext r
    unfold finiteCoefficientRadialDensity
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [he, integral_add hl (integrable_finsetSum _ (fun n _ => ht n)),
    integral_finsetSum _ (fun n _ => ht n)]
  have hlin : (∫ r in Ioo a b, 2*Real.pi*r) = Real.pi*(b^2-a^2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hlin, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul, integral_radial_inverse_power ha hab n]
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace S_arxiv_2603_15098
lemma circleAverage_angular_lintegral {q : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hq : ContinuousOn q (sphere 0 r)) (hn : ∀ z ∈ sphere 0 r, 0 ≤ q z) :
    ENNReal.ofReal (2*Real.pi*circleAverage q 0 r) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (q (circleMap 0 r θ)) := by
  let g : ℝ → ℝ := fun θ => q (circleMap 0 r θ)
  have hmem (θ : ℝ) : circleMap 0 r θ ∈ sphere (0 : ℂ) r := by
    simpa only [abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ
  have hc : Continuous g := hq.comp_continuous (continuous_circleMap 0 r) hmem
  have hi : IntegrableOn g (Ioo (-Real.pi) Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).mp
      (hc.intervalIntegrable _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun θ => hn _ (hmem θ)))]
  congr 1
  have hp : Periodic g (2*Real.pi) := by
    intro θ
    dsimp only [g]
    rw [periodic_circleMap 0 r θ]
  have he := hp.intervalIntegral_add_eq (-Real.pi) 0
  have ha : -Real.pi+2*Real.pi = Real.pi := by ring
  rw [ha, zero_add, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at he
  rw [he]
  change 2*Real.pi*((2*Real.pi)⁻¹*(∫ θ in (0 : ℝ)..2*Real.pi, g θ)) = _
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2*Real.pi ≠ 0), one_mul]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric
open scoped Topology ContDiff
namespace S_arxiv_2603_15098.FiniteTransfer
def SmoothCircleOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → UnitAddCircle) (U : Set E) : Prop :=
  ∀ x ∈ U, ∀ a : ℝ, f x ≠ (a : UnitAddCircle) →
    ContDiffAt ℝ ∞ (fun y => (AddCircle.equivIco (1 : ℝ) a (f y) : ℝ)) x
end S_arxiv_2603_15098.FiniteTransfer
end OMA
end
section
namespace OMA
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098.FiniteTransfer
def circleRepresentative (t : UnitAddCircle) : ℝ := AddCircle.equivIco 1 0 t
def circleBranch {X : Type*} (f : X → UnitAddCircle) (a : ℝ) (x : X) : ℝ :=
  AddCircle.equivIco 1 a (f x)
@[simp] theorem coe_circleRepresentative (t : UnitAddCircle) :
    (circleRepresentative t : UnitAddCircle) = t := AddCircle.coe_equivIco
@[simp] theorem coe_circleBranch {X : Type*} (f : X → UnitAddCircle) (a : ℝ) (x : X) :
    (circleBranch f a x : UnitAddCircle) = f x := AddCircle.coe_equivIco
def circleCut {X : Type*} (f : X → UnitAddCircle) (x : X) : ℝ :=
  circleRepresentative (f x) - 1 / 2
theorem circleCut_ne {X : Type*} (f : X → UnitAddCircle) (x : X) :
    f x ≠ (circleCut f x : UnitAddCircle) := by
  intro heq
  let r := circleRepresentative (f x)
  let a := circleCut f x
  have hr : r ∈ Ico a (a + 1) := by dsimp [r, a, circleCut]; constructor <;> linarith
  have ha : a ∈ Ico a (a + 1) := ⟨le_rfl, by linarith⟩
  have h : (r : UnitAddCircle) = (a : UnitAddCircle) :=
    (coe_circleRepresentative (f x)).trans heq
  have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico hr ha).mp h
  dsimp [r, a, circleCut] at h'
  linarith
theorem smoothCircleAt_of_local_lift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → UnitAddCircle} {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ ∞ u x)
    (heq : (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 x] f) :
    ∀ a : ℝ, f x ≠ (a : UnitAddCircle) → ContDiffAt ℝ ∞ (circleBranch f a) x := by
  intro a ha
  have ha' : (u x : UnitAddCircle) ≠ (a : UnitAddCircle) := by
    have hx : (u x : UnitAddCircle) = f x := heq.self_of_nhds
    exact fun h => ha (hx.symm.trans h)
  have hmod : ¬ u x ≡ a [PMOD (1 : ℝ)] :=
    AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr ha'
  have hconst := (eventuallyEq_toIcoDiv_nhds (by norm_num : (0 : ℝ) < 1) a hmod).comp_tendsto
    hu.continuousAt
  have hloc : circleBranch f a =ᶠ[𝓝 x]
      (fun y => u y - (toIcoDiv (by norm_num : (0 : ℝ) < 1) a (u x) : ℝ)) := by
    filter_upwards [heq, hconst] with y hy hc
    change toIcoDiv (by norm_num : (0 : ℝ) < 1) a (u y) =
      toIcoDiv (by norm_num : (0 : ℝ) < 1) a (u x) at hc
    dsimp only [circleBranch]
    rw [← hy]
    change toIcoMod (by norm_num : (0 : ℝ) < 1) a (u y) = _
    simp only [toIcoMod, hc, zsmul_eq_mul, mul_one]
  exact (hu.sub contDiffAt_const).congr_of_eventuallyEq hloc
theorem smoothCircleOn_iff_local_lifts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → UnitAddCircle} {U : Set E} :
    SmoothCircleOn f U ↔ ∀ x ∈ U, ∃ u : E → ℝ,
      ContDiffAt ℝ ∞ u x ∧ (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 x] f := by
  constructor
  · intro hf x hx
    exact ⟨circleBranch f (circleCut f x), hf x hx _ (circleCut_ne f x),
      Filter.Eventually.of_forall (coe_circleBranch f _)⟩
  · intro hf x hx
    obtain ⟨u, hu, heq⟩ := hf x hx
    exact smoothCircleAt_of_local_lift hu heq
theorem SmoothCircleOn.continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → UnitAddCircle} {U : Set E} (hf : SmoothCircleOn f U) : ContinuousOn f U := by
  intro x hx
  obtain ⟨u, hu, heq⟩ := smoothCircleOn_iff_local_lifts.mp hf x hx
  exact (((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp hu.continuousAt).congr
    heq).continuousWithinAt
end S_arxiv_2603_15098.FiniteTransfer
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
structure PositiveJordanParametrization (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) γ
  periodic : Function.Periodic γ 1
  injective : InjOn γ (Ico 0 1)
  regular : ∀ t, deriv γ t ≠ 0
  boundary : γ '' Icc 0 1 = frontier (jordanInterior H)
  positive : ∀ z ∈ jordanInterior H, ∃ u : C(unitInterval, ℝ),
    (∀ t, (u t : UnitAddCircle) = normalizedArgument (γ t - z)) ∧ u 1 = u 0 + 1
def planarFormIntegral (P Q : ℂ → ℝ) (γ : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im
def unitCircleParam (c : ℂ) (r : ℝ) (t : ℝ) : ℂ := circleMap c r (2 * Real.pi * t)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open MeasureTheory Metric Set Function
open scoped ENNReal
namespace S_arxiv_2603_15098
theorem real_volume_ball (center : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (volume (ball center r)).toReal = Real.pi * r ^ 2 := by
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring
end S_arxiv_2603_15098
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
theorem contDiff_unitCircleParam (c : ℂ) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (unitCircleParam c r) :=
  (contDiff_circleMap c r).comp (contDiff_const.mul contDiff_id)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
structure RegularJordanParametrization (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) γ
  periodic : Function.Periodic γ 1
  injective : InjOn γ (Ico 0 1)
  regular : ∀ t, deriv γ t ≠ 0
  boundary : γ '' Icc 0 1 = frontier (jordanInterior H)
theorem RegularJordanParametrization.mem_frontier
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (t : ℝ) :
    γ t ∈ frontier (jordanInterior H) := by
  have he : γ (Int.fract t) = γ t := by
    simpa only [Int.fract, mul_one] using hγ.periodic.sub_int_mul_eq (x := t) ⌊t⌋
  rw [← he]
  exact hγ.boundary ▸ mem_image_of_mem γ
    (show Int.fract t ∈ Icc (0 : ℝ) 1 from ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def roundDiskChart (R : ℝ) (hR : 0 < R) : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ (R : ℂ) (by exact_mod_cast hR.ne')
theorem roundDiskChart_interior (R : ℝ) (hR : 0 < R) :
    jordanInterior (roundDiskChart R hR) = ball (0 : ℂ) R := by
  have hn : ‖(R : ℂ)‖ = R := by simp [abs_of_pos hR]
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball, dist_zero_right]
    change ‖(R : ℂ)*w‖ < R
    rw [norm_mul, hn]
    have hw' : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
    nlinarith
  · intro hz
    have hz' : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
    refine ⟨z/(R : ℂ), ?_, ?_⟩
    · rw [mem_ball, dist_zero_right]
      change ‖z/(R : ℂ)‖ < 1
      rw [norm_div, hn]
      exact (div_lt_one hR).mpr hz'
    · change (R : ℂ)*(z/(R : ℂ)) = z
      exact mul_div_cancel₀ z hRc
theorem unitCircleParam_hasDerivAt (R t : ℝ) :
    HasDerivAt (unitCircleParam 0 R)
      (circleMap 0 R (2*Real.pi*t) * Complex.I * (2*Real.pi)) t := by
  change HasDerivAt (fun s : ℝ => circleMap 0 R (2*Real.pi*s)) _ t
  convert (postTransparency := .instances) (hasDerivAt_circleMap 0 R (2*Real.pi*t)).scomp t
    ((hasDerivAt_id t).const_mul (2*Real.pi)) using 1 <;>
    simp only [Function.comp_def, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_one]
  ring
theorem unitCircleParam_regular (R : ℝ) (hR : 0 < R) :
    RegularJordanParametrization (roundDiskChart R hR) (unitCircleParam 0 R) := by
  have hp : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_circleMap 0 R).comp (contDiff_const.mul contDiff_id)
  · intro t
    change circleMap 0 R (2*Real.pi*(t+1)) = circleMap 0 R (2*Real.pi*t)
    rw [show 2*Real.pi*(t+1) = 2*Real.pi*t + 2*Real.pi by ring]
    exact periodic_circleMap 0 R _
  · intro a ha b hb heq
    apply (mul_left_cancel₀ hp.ne')
    apply injOn_circleMap_of_abs_sub_le' hR.ne' (a := 0) (b := 2*Real.pi) (by simp)
    · exact ⟨mul_nonneg hp.le ha.1, by nlinarith [ha.2]⟩
    · exact ⟨mul_nonneg hp.le hb.1, by nlinarith [hb.2]⟩
    · exact heq
  · intro t
    rw [(unitCircleParam_hasDerivAt R t).deriv]
    exact mul_ne_zero (mul_ne_zero (circleMap_ne_center hR.ne') Complex.I_ne_zero)
      (by exact_mod_cast hp.ne')
  · rw [roundDiskChart_interior, frontier_ball (0 : ℂ) hR.ne']
    apply Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      have hm : unitCircleParam 0 R t ∈ range (circleMap 0 R) := ⟨2*Real.pi*t, rfl⟩
      simpa only [range_circleMap, abs_of_pos hR] using hm
    · intro z hz
      have hz' : z ∈ circleMap 0 R '' Ioc 0 (2*Real.pi) := by
        simpa only [image_circleMap_Ioc, abs_of_pos hR] using hz
      obtain ⟨t, ht, rfl⟩ := hz'
      refine ⟨t/(2*Real.pi), ⟨le_of_lt (div_pos ht.1 hp), (div_le_one hp).mpr ht.2⟩, ?_⟩
      change circleMap 0 R (2*Real.pi*(t/(2*Real.pi))) = circleMap 0 R t
      rw [mul_div_cancel₀ t hp.ne']
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
def UnorientedFiniteCircleGreenFormula : Prop :=
  ∀ (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ), RegularJordanParametrization H γ →
    ∃ e : ℝ, |e| = 1 ∧
    ∀ (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ),
      (∀ i, 0 < r i) →
      Pairwise (Disjoint on fun i => Metric.closedBall (c i) (r i)) →
      (∀ i, Metric.closedBall (c i) (r i) ⊆ jordanInterior H) →
    ∀ O : Set ℂ, IsOpen O →
      (closure (jordanInterior H) \ ⋃ i, Metric.ball (c i) (r i)) ⊆ O →
    ∀ P Q : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) P O → ContDiffOn ℝ (⊤ : ℕ∞) Q O →
      e * planarFormIntegral P Q γ -
        ∑ i, planarFormIntegral P Q (unitCircleParam (c i) (r i)) =
        ∫ z in jordanInterior H \ ⋃ i, Metric.closedBall (c i) (r i),
          (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem radial_form_unitCircleParam (R : ℝ) :
    planarFormIntegral (fun z => -z.im) (fun z => z.re) (unitCircleParam 0 R) =
      2 * Real.pi * R^2 := by
  have hi (t : ℝ) :
      -(unitCircleParam 0 R t).im * (deriv (unitCircleParam 0 R) t).re +
      (unitCircleParam 0 R t).re * (deriv (unitCircleParam 0 R) t).im = 2*Real.pi*R^2 := by
    rw [(unitCircleParam_hasDerivAt R t).deriv]
    simp only [unitCircleParam, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, mul_one, sub_zero, add_zero,
      zero_add, circleMap_zero_re, circleMap_zero_im]
    calc
      _ = 2*Real.pi*R^2 * (Real.cos (2*Real.pi*t)^2 + Real.sin (2*Real.pi*t)^2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring
  simp only [planarFormIntegral, hi, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
set_option maxHeartbeats 480000 in
theorem round_disk_green (hgreen : UnorientedFiniteCircleGreenFormula)
    (R : ℝ) (hR : 0 < R) (O : Set ℂ) (hO : IsOpen O) (hRO : closedBall (0 : ℂ) R ⊆ O)
    (P Q : ℂ → ℝ) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P O)
    (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q O) :
    planarFormIntegral P Q (unitCircleParam 0 R) =
      ∫ z in ball (0 : ℂ) R, fderiv ℝ Q z 1 - fderiv ℝ P z Complex.I := by
  obtain ⟨e, _he, hg⟩ := hgreen (roundDiskChart R hR) (unitCircleParam 0 R)
    (unitCircleParam_regular R hR)
  have specialize (O : Set ℂ) (hO : IsOpen O) (hsub : closedBall (0 : ℂ) R ⊆ O)
      (P Q : ℂ → ℝ) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P O)
      (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q O) :
      e * planarFormIntegral P Q (unitCircleParam 0 R) =
        ∫ z in ball (0 : ℂ) R, fderiv ℝ Q z 1 - fderiv ℝ P z Complex.I := by
    simpa only [roundDiskChart_interior, iUnion_of_empty, sdiff_empty, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero] using
      hg 0 Fin.elim0 Fin.elim0 (by intro i; exact Fin.elim0 i)
        (by intro i; exact Fin.elim0 i) (by intro i; exact Fin.elim0 i)
        O hO (by simpa only [roundDiskChart_interior, iUnion_of_empty, sdiff_empty,
          closure_ball (0 : ℂ) hR.ne'] using hsub) P Q hP hQ
  have he1 : e = 1 := by
    have hh := specialize univ isOpen_univ (subset_univ _) (fun z => -z.im) (fun z => z.re)
      Complex.imCLM.contDiff.neg.contDiffOn Complex.reCLM.contDiff.contDiffOn
    have hd (z : ℂ) : fderiv ℝ (fun w : ℂ => w.re) z 1 -
        fderiv ℝ (fun w : ℂ => -w.im) z Complex.I = 2 := by
      rw [fderiv_fun_neg]
      change fderiv ℝ Complex.reCLM z 1 - -(fderiv ℝ Complex.imCLM z Complex.I) = 2
      rw [Complex.reCLM.fderiv, Complex.imCLM.fderiv]
      norm_num
    simp_rw [hd] at hh
    rw [radial_form_unitCircleParam, integral_const] at hh
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
      real_volume_ball 0 hR.le] at hh
    have hpos : 0 < 2*Real.pi*R^2 := by positivity
    nlinarith
  simpa only [he1, one_mul] using specialize O hO hRO P Q hP hQ
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma round_annulus_green (hgreen : UnorientedFiniteCircleGreenFormula)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : closedBall (0 : ℂ) b \ ball 0 a ⊆ O)
    (P Q : ℂ → ℝ) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P O)
    (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q O) :
    planarFormIntegral P Q (unitCircleParam 0 b) -
      planarFormIntegral P Q (unitCircleParam 0 a) =
      ∫ z in ball (0 : ℂ) b \ closedBall 0 a,
        (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨e, _, hg⟩ := hgreen (roundDiskChart b hb) (unitCircleParam 0 b)
    (unitCircleParam_regular b hb)
  have hzero := hg 0 Fin.elim0 Fin.elim0 (by intro i; exact Fin.elim0 i)
    (by intro i; exact Fin.elim0 i) (by intro i; exact Fin.elim0 i)
    univ isOpen_univ (subset_univ _) (fun z => -z.im) (fun z => z.re)
    Complex.imCLM.contDiff.neg.contDiffOn Complex.reCLM.contDiff.contDiffOn
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
    iUnion_of_empty, sdiff_empty, roundDiskChart_interior] at hzero
  rw [← round_disk_green hgreen b hb univ isOpen_univ (subset_univ _)
    (fun z : ℂ => -z.im) (fun z : ℂ => z.re)
      Complex.imCLM.contDiff.neg.contDiffOn Complex.reCLM.contDiff.contDiffOn,
    radial_form_unitCircleParam] at hzero
  have he : e = 1 := by
    have hp : 0 < 2*Real.pi*b^2 := by positivity
    nlinarith
  have h := hg 1 (fun _ => 0) (fun _ => a) (fun _ => ha)
    (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim)
    (by intro i; rw [roundDiskChart_interior]; exact closedBall_subset_ball hab)
    O hO (by simpa only [roundDiskChart_interior, iUnion_const,
      closure_ball _ hb.ne'] using hsub) P Q hP hQ
  simpa only [he, one_mul, Fin.sum_univ_one, roundDiskChart_interior, iUnion_const] using h
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma smooth_complex_partial_commute_at {v : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ (⊤ : ℕ∞) v z) (p q : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ v w q) z p =
      fderiv ℝ (fun w => fderiv ℝ v w p) z q := by
  have hd : DifferentiableAt ℝ (fderiv ℝ v) z :=
    ((hv.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).differentiableAt (by norm_num))
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  exact hv.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) _ _
lemma smooth_complex_partial_on {v : ℂ → ℝ} {O : Set ℂ}
    (hO : IsOpen O) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v O) (p : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ v z p) O := by
  intro z hz
  exact (((hv.contDiffAt (hO.mem_nhds hz)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt
lemma smooth_complex_jacobian_curl {a b : ℂ → ℝ} {O : Set ℂ}
    (hO : IsOpen O) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a O)
    (hb : ContDiffOn ℝ (⊤ : ℕ∞) b O) {z : ℂ} (hz : z ∈ O) :
    fderiv ℝ (fun z => a z * fderiv ℝ b z Complex.I) z 1 -
        fderiv ℝ (fun z => a z * fderiv ℝ b z 1) z Complex.I =
      fderiv ℝ a z 1 * fderiv ℝ b z Complex.I -
        fderiv ℝ a z Complex.I * fderiv ℝ b z 1 := by
  have had := (ha.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hbd (p : ℂ) := ((smooth_complex_partial_on hO hb p).contDiffAt
    (hO.mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_fun_mul had (hbd Complex.I), fderiv_fun_mul had (hbd 1)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [smooth_complex_partial_commute_at (hb.contDiffAt (hO.mem_nhds hz)) 1 Complex.I]
  ring
lemma holomorphic_real_jacobian {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) :
    fderiv ℝ (fun w => (F w).re) z 1 * fderiv ℝ (fun w => (F w).im) z Complex.I -
        fderiv ℝ (fun w => (F w).re) z Complex.I * fderiv ℝ (fun w => (F w).im) z 1 =
      ‖deriv F z‖^2 := by
  have hd := hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hre := (Complex.reCLM.hasFDerivAt.comp z hd).fderiv
  have him := (Complex.imCLM.hasFDerivAt.comp z hd).fderiv
  change fderiv ℝ (Complex.reCLM ∘ F) z 1 * fderiv ℝ (Complex.imCLM ∘ F) z Complex.I -
    fderiv ℝ (Complex.reCLM ∘ F) z Complex.I * fderiv ℝ (Complex.imCLM ∘ F) z 1 = _
  rw [hre, him]
  change (1 * deriv F z).re * (Complex.I * deriv F z).im -
    (Complex.I * deriv F z).re * (1 * deriv F z).im = _
  simp only [one_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, zero_sub, Complex.sq_norm, Complex.normSq_apply]
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def signedCurveArea (γ : ℝ → ℂ) : ℝ :=
    ∫ t in (0 : ℝ)..1, (γ t).re * (deriv γ t).im
theorem complex_real_linear_decomposition (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = L 1 * z.re + L Complex.I * z.im := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma signedCurveArea_local_image {F : ℂ → ℂ} {γ : ℝ → ℂ}
    (hF : ∀ t, DifferentiableAt ℝ F (γ t)) (hγ : Differentiable ℝ γ) :
    signedCurveArea (F ∘ γ) =
      planarFormIntegral (fun z => (F z).re * fderiv ℝ (fun w => (F w).im) z 1)
        (fun z => (F z).re * fderiv ℝ (fun w => (F w).im) z Complex.I) γ := by
  unfold signedCurveArea planarFormIntegral
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [Function.comp_def]
  have hd := (hF t).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt
  have hi := Complex.imCLM.hasFDerivAt.comp (γ t) (hF t).hasFDerivAt
  have hie (v : ℂ) : fderiv ℝ (fun w => (F w).im) (γ t) v =
      (fderiv ℝ F (γ t) v).im := by
    change fderiv ℝ (Complex.imCLM ∘ F) (γ t) v = _
    rw [hi.fderiv]
    rfl
  have hde : deriv (fun x => F (γ x)) t = fderiv ℝ F (γ t) (deriv γ t) := by
    simpa only [Function.comp_def] using hd.deriv
  rw [hde, ← hie, complex_real_linear_decomposition]
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory Metric Asymptotics Bornology
open scoped Topology ENNReal
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma exterior_annulus_area (hgreen : UnorientedFiniteCircleGreenFormula)
    {F : ℂ → ℂ} {R a b : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (ha : R < a) (hab : a < b) :
    signedCurveArea (fun t => F (unitCircleParam 0 b t)) -
      signedCurveArea (fun t => F (unitCircleParam 0 a t)) =
        ∫ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, ‖deriv F z‖^2 := by
  let O : Set ℂ := {z | R < ‖z‖}
  have hO : IsOpen O := isOpen_lt continuous_const continuous_norm
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) F O := (hF.contDiffOn hO).restrict_scalars ℝ
  have hRe : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (F z).re) O :=
    Complex.reCLM.contDiff.contDiffOn.comp hsm (mapsTo_univ _ _)
  have hIm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (F z).im) O :=
    Complex.imCLM.contDiff.contDiffOn.comp hsm (mapsTo_univ _ _)
  have hdiff (r : ℝ) (hr : R < r) (t : ℝ) : DifferentiableAt ℝ F (unitCircleParam 0 r t) := by
    have hz : unitCircleParam 0 r t ∈ O := by
      simpa only [O, mem_ofPred_eq, unitCircleParam, norm_circleMap_zero,
        abs_of_pos (hR.trans hr)] using hr
    exact ((hF _ hz).differentiableAt (hO.mem_nhds hz)).restrictScalars ℝ
  have hcurve (r : ℝ) : Differentiable ℝ (unitCircleParam 0 r) :=
    (contDiff_unitCircleParam 0 r).differentiable (by simp)
  rw [show (fun t => F (unitCircleParam 0 b t)) = F ∘ unitCircleParam 0 b from rfl,
    show (fun t => F (unitCircleParam 0 a t)) = F ∘ unitCircleParam 0 a from rfl,
    signedCurveArea_local_image (hdiff b (ha.trans hab)) (hcurve b),
    signedCurveArea_local_image (hdiff a ha) (hcurve a)]
  rw [round_annulus_green hgreen (hR.trans ha) hab O hO (by
    intro z hz
    have hza : a ≤ ‖z‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hz.2
    exact ha.trans_le hza) _ _ (hRe.mul (smooth_complex_partial_on hO hIm 1))
      (hRe.mul (smooth_complex_partial_on hO hIm Complex.I))]
  have he : ball (0 : ℂ) b \ closedBall 0 a = {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
    ext z
    simp only [Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le, mem_ofPred_eq, and_comm]
  rw [he]
  apply setIntegral_congr_fun ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet
  intro z hz
  have hzO : z ∈ O := ha.trans hz.1
  dsimp only
  rw [smooth_complex_jacobian_curl hO hRe hIm hzO]
  exact holomorphic_real_jacobian ((hF z hzO).differentiableAt (hO.mem_nhds hzO))
lemma exterior_annulus_energy_integrable {F : ℂ → ℂ} {R a b : ℝ}
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (ha : R < a) :
    IntegrableOn (fun z => ‖deriv F z‖^2) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  let C : Set ℂ := closedBall 0 b \ ball 0 a
  have hC : IsCompact C := (isCompact_closedBall (0 : ℂ) b).diff isOpen_ball
  have hCO : C ⊆ {z : ℂ | R < ‖z‖} := by
    intro z hz
    exact ha.trans_le (by simpa only [mem_ball, dist_zero_right, not_lt] using hz.2)
  have hc : IntegrableOn (fun z => ‖deriv F z‖^2) C volume := (((hF.deriv (isOpen_lt continuous_const continuous_norm)).continuousOn.norm.pow 2).mono hCO).integrableOn_compact hC
  apply hc.mono_set
  intro z hz
  exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hz.2.le,
    by simpa only [mem_ball, dist_zero_right, not_lt] using hz.1.le⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric Real MeasureTheory Asymptotics Bornology
open scoped Topology ENNReal
noncomputable section
namespace S_arxiv_2603_15098
lemma exterior_derivative_coefficient_angular {F : ℂ → ℂ} {R r : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0)) (hr : R < r) (N : ℕ) :
    ENNReal.ofReal (2*Real.pi*(1+∑ n ∈ Finset.range N,
      ((n : ℝ)+1)^2*‖principalLaurentCoefficient F n‖^2*(r⁻¹)^(2*(n+2)))) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖deriv F (circleMap 0 r θ)‖^2) := by
  rw [← circleAverage_angular_lintegral (q := fun z => ‖deriv F z‖^2) (hR.trans hr)
    ((exterior_derivative_continuousOn_circle hF hr).norm.pow 2)
    (fun _ _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (exterior_derivative_finite_coefficients hR hF ht hr N)
    (by positivity)
set_option maxHeartbeats 480000 in
lemma exterior_annulus_finite_coefficients {F : ℂ → ℂ} {R a b : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0))
    (ha : R < a) (hab : a < b) (N : ℕ) :
    Real.pi*(b^2-a^2)+Real.pi*∑ n ∈ Finset.range N,
      ((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2*
        ((a⁻¹)^(2*(n+1))-(b⁻¹)^(2*(n+1))) ≤
      ∫ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, ‖deriv F z‖^2 := by
  let d : ℕ → ℝ := fun n => ‖principalLaurentCoefficient F n‖^2
  have hn : ∀ n, 0 ≤ d n := fun n => sq_nonneg _
  have hle : (∫⁻ r in Ioo a b, ENNReal.ofReal (finiteCoefficientRadialDensity d N r)) ≤
      ∫⁻ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, ENNReal.ofReal (‖deriv F z‖^2) := by
    rw [lintegral_circleMap_annulus _ ((measurable_deriv F).norm.pow_const 2).ennreal_ofReal
      (hR.trans ha).le]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hrp : 0 ≤ r := (hR.trans (ha.trans hr.1)).le
    have he : finiteCoefficientRadialDensity d N r =
        r*(2*Real.pi*(1+∑ n ∈ Finset.range N,
          ((n : ℝ)+1)^2*‖principalLaurentCoefficient F n‖^2*(r⁻¹)^(2*(n+2)))) := by
      dsimp only [finiteCoefficientRadialDensity, d]
      ring
    rw [he, ENNReal.ofReal_mul hrp]
    gcongr
    exact exterior_derivative_coefficient_angular hR hF ht (ha.trans hr.1) N
  rw [← ofReal_integral_eq_lintegral_ofReal (finiteCoefficientRadialDensity_integrable
    (hR.trans ha) d N) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact finiteCoefficientRadialDensity_nonneg hn N (hR.trans (ha.trans hr.1)).le),
    ← ofReal_integral_eq_lintegral_ofReal (exterior_annulus_energy_integrable hF ha)
      (Eventually.of_forall (fun z => sq_nonneg ‖deriv F z‖))] at hle
  have hh := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg
    (fun z => sq_nonneg ‖deriv F z‖))).mp hle
  rw [finiteCoefficientRadialDensity_integral (hR.trans ha) hab d N] at hh
  exact hh
end S_arxiv_2603_15098
end
end OMA
end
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
section
namespace OMA
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def MontelExhaustion : Prop :=
  ∀ (D : ℕ → Set ℂ) (F : ℕ → ℂ → ℂ),
    (∀ n, IsOpen (D n)) → Monotone D →
    (∀ n, DifferentiableOn ℂ (F n) (D n)) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ ⋃ n, D n →
      ∃ M : ℝ, ∀ n z, z ∈ K → z ∈ D n → ‖F n z‖ ≤ M) →
    ∃ (s : ℕ → ℕ) (f : ℂ → ℂ), StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n => F (s n)) f atTop (⋃ n, D n)
def HurwitzUnivalentLimit : Prop :=
  ∀ (D : Set ℂ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
    IsOpen D → IsConnected D →
    (∀ᶠ n in atTop, DifferentiableOn ℂ (F n) D ∧ InjOn (F n) D) →
    TendstoLocallyUniformlyOn F f atTop D →
    (¬ ∃ c : ℂ, ∀ z ∈ D, f z = c) → InjOn f D
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
noncomputable section
namespace S_arxiv_2603_15098
structure IsSmoothSphereEquivalence (f fi : Sphere → Sphere) (U V : Set Sphere) : Prop where
  smooth : IsSmoothSphereOn f U
  mapsTo : MapsTo f U V
  smooth_inv : IsSmoothSphereOn fi V
  mapsTo_inv : MapsTo fi V U
  left_inv : ∀ p ∈ U, fi (f p) = p
  right_inv : ∀ p ∈ V, f (fi p) = p
theorem IsSmoothSphereEquivalence.bijOn
    {f fi : Sphere → Sphere} {U V : Set Sphere} (h : IsSmoothSphereEquivalence f fi U V) :
    BijOn f U V := by
  refine ⟨h.mapsTo, ?_, ?_⟩
  · intro x hx y hy heq
    simpa only [h.left_inv x hx, h.left_inv y hy] using congrArg fi heq
  · intro y hy
    exact ⟨fi y, h.mapsTo_inv hy, h.right_inv y hy⟩
theorem IsSmoothSphereEquivalence.symm
    {f fi : Sphere → Sphere} {U V : Set Sphere} (h : IsSmoothSphereEquivalence f fi U V) :
    IsSmoothSphereEquivalence fi f V U :=
  ⟨h.smooth_inv, h.mapsTo_inv, h.smooth, h.mapsTo, h.right_inv, h.left_inv⟩
theorem IsSmoothSphereEquivalence.trans
    {f fi g gi : Sphere → Sphere} {U V W : Set Sphere}
    (hf : IsSmoothSphereEquivalence f fi U V) (hg : IsSmoothSphereEquivalence g gi V W) :
    IsSmoothSphereEquivalence (g ∘ f) (fi ∘ gi) U W := by
  refine ⟨fun p hp => (hg.smooth _ (hf.mapsTo hp)).comp (hf.smooth p hp),
    hg.mapsTo.comp hf.mapsTo,
    fun p hp => (hf.smooth_inv _ (hg.mapsTo_inv hp)).comp (hg.smooth_inv p hp),
    hf.mapsTo_inv.comp hg.mapsTo_inv, ?_, ?_⟩
  · intro p hp
    simp only [Function.comp_apply, hg.left_inv _ (hf.mapsTo hp), hf.left_inv p hp]
  · intro p hp
    simp only [Function.comp_apply, hf.right_inv _ (hg.mapsTo_inv hp), hg.right_inv p hp]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
theorem coe_finiteCoord {p : Sphere} (hp : p ≠ OnePoint.infty) :
    ((finiteCoord p : ℂ) : Sphere) = p := CannonMobius.coe_coordinate hp
namespace IsSmoothSphereEquivalence
variable {f fi : Sphere → Sphere} {U V : Set Sphere}
variable (h : IsSmoothSphereEquivalence f fi U V)
variable (hU : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
include h hU hfix
theorem finite_forward {z : ℂ} (hz : (z : Sphere) ∈ U) : f (z : Sphere) ≠ OnePoint.infty :=
  finite_image_of_fixes_infty h.bijOn.injOn hU hfix hz
end IsSmoothSphereEquivalence
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem IsSmoothSphereEquivalence.isOpen_image
    {f fi : Sphere → Sphere} {U V : Set Sphere} (hf : IsSmoothSphereEquivalence f fi U V)
    (hV : IsOpen V) {S : Set Sphere} (hS : IsOpen S) (hSU : S ⊆ U) : IsOpen (f '' S) := by
  have heq : f '' S = V ∩ fi ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hf.mapsTo (hSU hx), ?_⟩
      change fi (f x) ∈ S
      rwa [hf.left_inv x (hSU hx)]
    · rintro ⟨hy, hiy⟩
      exact ⟨fi y, hiy, hf.right_inv y hy⟩
  rw [heq]
  have hc : ContinuousOn fi V := fun y hy => (hf.smooth_inv y hy).1.continuousWithinAt
  exact hc.isOpen_inter_preimage hV hS
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem closedBall_eq_affine_image {r : ℝ} (hr : 0 ≤ r) (c : ℂ) :
    closedBall c r = (fun u : ℂ => c + r • u) '' closedBall 0 1 := by
  rw [← affinity_unitClosedBall hr c]
  change (fun z : ℂ => c + z) '' ((fun u : ℂ => r • u) '' closedBall 0 1) = _
  rw [image_image]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def extendAtInfinity (F : ℂ → ℂ) : Sphere → Sphere :=
  fun p => p.elim OnePoint.infty (fun z => (F z : Sphere))
@[simp] theorem extendAtInfinity_infty (F : ℂ → ℂ) :
    extendAtInfinity F OnePoint.infty = OnePoint.infty := rfl
@[simp] theorem extendAtInfinity_coe (F : ℂ → ℂ) (z : ℂ) :
    extendAtInfinity F (z : Sphere) = (F z : Sphere) := rfl
theorem principal_remainder_tendsto_zero {F : ℂ → ℂ}
    (hF : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0) :=
  hF.trans_tendsto (tendsto_inv₀_cobounded (α := ℂ))
theorem principal_tendsto_cobounded {F : ℂ → ℂ}
    (hF : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    Tendsto F (cobounded ℂ) (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  apply tendsto_atTop.mpr
  intro A
  have hb : ∀ᶠ z in cobounded ℂ, ‖F z - z‖ ≤ 1 := by
    have hn : Tendsto (fun z => ‖F z - z‖) (cobounded ℂ) (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero] using (principal_remainder_tendsto_zero hF).norm
    have h := hn.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact h.mono (fun _ hz => hz.le)
  filter_upwards [hb, eventually_cobounded_le_norm (E := ℂ) (A + 1)] with z hz hzn
  have hn := norm_le_norm_sub_add z (F z)
  rw [norm_sub_rev] at hn
  linarith
theorem continuousAt_extendAtInfinity_infty {F : ℂ → ℂ}
    (hF : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ContinuousAt (extendAtInfinity F) OnePoint.infty := by
  rw [OnePoint.continuousAt_infty']
  change Tendsto (fun z : ℂ => (F z : Sphere)) (coclosedCompact ℂ) (𝓝 OnePoint.infty)
  have hcoe : Tendsto ((↑) : ℂ → Sphere) (cobounded ℂ) (𝓝 OnePoint.infty) := by
    simpa only [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] using
      (OnePoint.tendsto_coe_infty (X := ℂ))
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact hcoe.comp (principal_tendsto_cobounded hF)
theorem hasDerivAt_extendAtInfinity_chart {F : ℂ → ℂ}
    (hF : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    HasDerivAt (fun u => chart OnePoint.infty
      (extendAtInfinity F (chartSymm OnePoint.infty u))) 1 0 := by
  let G : ℂ → ℂ := fun u => chart OnePoint.infty
    (extendAtInfinity F (chartSymm OnePoint.infty u))
  have hG0 : G 0 = 0 := by simp [G, chart, chartSymm, sphereInv, finiteCoord]
  have hGu (u : ℂ) (hu : u ≠ 0) : G u = (F u⁻¹)⁻¹ := by
    simp only [G, chart, chartSymm, ite_true]
    have hsu : sphereInv (u : Sphere) = (u⁻¹ : ℂ) := by simp [sphereInv, hu]
    rw [hsu, extendAtInfinity_coe, finiteCoord_sphereInv_coe]
  have hid : Tendsto (fun u : ℂ => u) (𝓝[≠] (0 : ℂ)) (𝓝 0) := nhdsWithin_le_nhds
  have he := hid.mul ((principal_remainder_tendsto_zero hF).comp
    (tendsto_inv₀_nhdsNE_zero (α := ℂ)))
  have hprod : Tendsto (fun u : ℂ => u * F u⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).add he
    simp only [zero_mul, add_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≠ 0 := hu
    change 1 + u * (F u⁻¹ - u⁻¹) = u * F u⁻¹
    rw [mul_sub, mul_inv_cancel₀ hu']
    ring
  apply hasDerivAt_iff_tendsto_slope.mpr
  have h := hprod.inv₀ one_ne_zero
  simp only [inv_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u ≠ 0 := hu
  change (u * F u⁻¹)⁻¹ = slope G 0 u
  rw [slope_def_field, hG0, sub_zero, sub_zero, hGu u hu', div_eq_mul_inv, mul_inv_rev]
theorem isConformalAt_extendAtInfinity_infty {F : ℂ → ℂ}
    (hF : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    IsConformalAt (extendAtInfinity F) OnePoint.infty := by
  refine ⟨continuousAt_extendAtInfinity_infty hF, 1, one_ne_zero, ?_⟩
  simpa only [extendAtInfinity_infty, chart_infty_self] using hasDerivAt_extendAtInfinity_chart hF
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def HurwitzZeroFreeLimit : Prop :=
  ∀ (D : Set ℂ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
    IsOpen D → IsConnected D →
    (∀ᶠ n in atTop, DifferentiableOn ℂ (F n) D ∧ ∀ z ∈ D, F n z ≠ 0) →
    TendstoLocallyUniformlyOn F f atTop D →
    (∀ z ∈ D, f z = 0) ∨ (∀ z ∈ D, f z ≠ 0)
theorem isConformalAt_extendAtInfinity_coe
    {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) (hd : deriv F z ≠ 0) :
    IsConformalAt (extendAtInfinity F) (z : Sphere) := by
  refine ⟨OnePoint.continuousAt_coe.mpr ?_, deriv F z, hd, ?_⟩
  · exact OnePoint.continuous_coe.continuousAt.comp hF.continuousAt
  · simpa only [extendAtInfinity_coe, chart_coe_apply, chartSymm_coe_apply,
      chart_coe_self, finiteCoord_coe] using hF.hasDerivAt
theorem isConformalOn_extendAtInfinity
    {D : Set ℂ} {F : ℂ → ℂ} (hD : IsOpen D) (hF : DifferentiableOn ℂ F D)
    (hd : ∀ z ∈ D, deriv F z ≠ 0)
    (hnorm : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    IsConformalOn (extendAtInfinity F) (((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty}) := by
  rintro p (⟨z, hz, rfl⟩ | hp)
  · exact isConformalAt_extendAtInfinity_coe
      ((hF z hz).differentiableAt (hD.mem_nhds hz)) (hd z hz)
  · rw [mem_singleton_iff] at hp
    subst p
    exact isConformalAt_extendAtInfinity_infty hnorm
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem holomorphicHomeomorph_deriv_not_locally_zero
    (φ : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    {z : ℂ} (hz : z ∈ U) : ¬ ∀ᶠ w in 𝓝 z, deriv φ w = 0 := by
  intro hzero
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ((show ∀ᶠ w in 𝓝 z, w ∈ U from hU.mem_nhds hz).and hzero)
  have hsub : ball z r ⊆ U := fun w hw => (hball (by simpa only [mem_ball] using hw)).1
  obtain ⟨c, hc⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball z r).isPreconnected (hφ.mono hsub)
    (fun w hw => (hball (by simpa only [mem_ball] using hw)).2)
  let w : ℂ := z + (r/2 : ℝ)
  have hw : w ∈ ball z r := by
    rw [mem_ball, dist_eq_norm]
    dsimp only [w]
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have heq : w = z := φ.injective ((hc w hw).trans (hc z (mem_ball_self hr)).symm)
  have hr0 : (r/2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  exact hr0 (Complex.ofReal_injective (add_left_cancel (show z + (r/2 : ℝ) = z+0 by
    simpa only [add_zero] using heq)))
theorem holomorphicHomeomorph_inverse_differentiableAt
    (φ : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℂ φ.symm (φ z) := by
  have ha := hφ.analyticAt (hU.mem_nhds hz)
  have hn : ∀ᶠ w in 𝓝[≠] z, deriv φ w ≠ 0 :=
    ha.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (holomorphicHomeomorph_deriv_not_locally_zero φ hU hφ hz)
  have ht : Tendsto φ.symm (𝓝[≠] (φ z)) (𝓝[≠] z) := by
    change map φ.symm (𝓝[≠] (φ z)) ≤ 𝓝[≠] z
    rw [φ.symm.map_punctured_nhds_eq, φ.symm_apply_apply]
  apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    ?_ φ.symm.continuous.continuousAt).differentiableAt
  have hu : ∀ᶠ y in 𝓝 (φ z), φ.symm y ∈ U := by
    have ht₀ : Tendsto φ.symm (𝓝 (φ z)) (𝓝 z) := by
      simpa only [φ.symm_apply_apply] using φ.symm.continuous.tendsto (φ z)
    exact ht₀.eventually (hU.mem_nhds hz)
  filter_upwards [ht.eventually hn, hu.filter_mono nhdsWithin_le_nhds] with y hy hyU
  have hcont : ContDiffAt ℂ 1 φ (φ.symm y) :=
    (hφ.analyticAt (hU.mem_nhds hyU)).contDiffAt
  have hs := hcont.hasStrictDerivAt'
    ((hφ _ hyU).differentiableAt (hU.mem_nhds hyU)).hasDerivAt (by norm_num)
  have hi := hs.to_local_left_inverse hy (Eventually.of_forall φ.symm_apply_apply)
  simpa only [φ.apply_symm_apply] using hi.hasDerivAt.differentiableAt
theorem holomorphicHomeomorph_deriv_ne_zero
    (φ : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    {z : ℂ} (hz : z ∈ U) : deriv φ z ≠ 0 := by
  have hf := ((hφ z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hi := (holomorphicHomeomorph_inverse_differentiableAt φ hU hφ hz).hasDerivAt
  have hh := (hi.comp z hf).deriv
  have hid : ((φ.symm : ℂ → ℂ) ∘ (φ : ℂ → ℂ)) = id := funext φ.symm_apply_apply
  have hidder : deriv (id : ℂ → ℂ) z = 1 := (hasDerivAt_id z).deriv
  rw [hid, hidder] at hh
  intro hzero
  rw [hzero, mul_zero] at hh
  exact one_ne_zero hh
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma injOn_not_eventually_constant {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hi : InjOn F U) {z : ℂ} (hz : z ∈ U) :
    ¬ ∀ᶠ w in 𝓝 z, F w = F z := by
  intro hc
  have hUz : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hz
  have hf : ∀ᶠ w in 𝓝[≠] z, False := by
    filter_upwards [hUz.filter_mono nhdsWithin_le_nhds,
      hc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw he hne
    exact hne (hi hw hz he)
  obtain ⟨w, hw⟩ := Filter.Eventually.exists hf
  exact hw
lemma holomorphicInjOn_map_nhds {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : map F (𝓝 z) = 𝓝 (F z) := by
  apply le_antisymm
  · exact ((hF z hz).differentiableAt (hU.mem_nhds hz)).continuousAt
  · exact (hF.analyticAt (hU.mem_nhds hz)).eventually_constant_or_nhds_le_map_nhds.resolve_left
      (injOn_not_eventually_constant hU hi hz)
lemma continuousAt_holomorphic_invFunOn {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : ContinuousAt (invFunOn F U) (F z) := by
  have he : (invFunOn F U ∘ F) =ᶠ[𝓝 z] id := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hi.leftInvOn_invFunOn hw
  change map (invFunOn F U) (𝓝 (F z)) ≤ 𝓝 (invFunOn F U (F z))
  rw [hi.leftInvOn_invFunOn hz, ← holomorphicInjOn_map_nhds hU hF hi hz,
    map_map, map_congr he, map_id]
lemma holomorphicInjOn_deriv_not_eventually_zero {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : ¬ ∀ᶠ w in 𝓝 z, deriv F w = 0 := by
  intro hzero
  have hUz : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hz
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hUz.and hzero)
  have hsub : ball z r ⊆ U := fun w hw => (hb (by simpa only [mem_ball] using hw)).1
  obtain ⟨c, hc⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball z r).isPreconnected (hF.mono hsub)
    (fun w hw => (hb (by simpa only [mem_ball] using hw)).2)
  apply injOn_not_eventually_constant hU hi hz
  filter_upwards [ball_mem_nhds z hr] with w hw
  exact (hc w hw).trans (hc z (mem_ball_self hr)).symm
set_option maxHeartbeats 480000 in
lemma holomorphicInjOn_inverse_differentiableAt {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℂ (invFunOn F U) (F z) := by
  let g := invFunOn F U
  have hgc : ContinuousAt g (F z) := continuousAt_holomorphic_invFunOn hU hF hi hz
  have hgz : g (F z) = z := hi.leftInvOn_invFunOn hz
  have ha := hF.analyticAt (hU.mem_nhds hz)
  have hn : ∀ᶠ w in 𝓝[≠] z, deriv F w ≠ 0 :=
    ha.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (holomorphicInjOn_deriv_not_eventually_zero hU hF hi hz)
  have hgc' : Tendsto g (𝓝 (F z)) (𝓝 z) := by
    change Tendsto g (𝓝 (F z)) (𝓝 (g (F z))) at hgc
    simpa only [hgz] using hgc
  have himage : ∀ᶠ y in 𝓝 (F z), y ∈ F '' U := by
    rw [← holomorphicInjOn_map_nhds hU hF hi hz]
    exact image_mem_map (hU.mem_nhds hz)
  have hgun : ∀ᶠ y in 𝓝 (F z), g y ∈ U := by
    filter_upwards [himage] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    change invFunOn F U (F x) ∈ U
    rw [hi.leftInvOn_invFunOn hx]
    exact hx
  have ht : Tendsto g (𝓝[≠] (F z)) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hgc'.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [himage.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hne
    intro hgy
    have hright : F (g y) = y := invFunOn_eq hy
    rw [hgy] at hright
    exact hne hright.symm
  apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    ?_ hgc).differentiableAt
  filter_upwards [ht.eventually hn, hgun.filter_mono nhdsWithin_le_nhds,
    himage.filter_mono nhdsWithin_le_nhds] with y hy hyU hyimage
  have hcont : ContDiffAt ℂ 1 F (g y) := (hF.analyticAt (hU.mem_nhds hyU)).contDiffAt
  have hs := hcont.hasStrictDerivAt'
    ((hF _ hyU).differentiableAt (hU.mem_nhds hyU)).hasDerivAt (by norm_num)
  have hleft : (g ∘ F) =ᶠ[𝓝 (g y)] id := by
    filter_upwards [hU.mem_nhds hyU] with w hw
    exact hi.leftInvOn_invFunOn hw
  have hd := (hs.to_local_left_inverse hy hleft).hasDerivAt.differentiableAt
  rw [show F (g y) = y from invFunOn_eq hyimage] at hd
  exact hd
lemma holomorphicInjOn_deriv_ne_zero {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : deriv F z ≠ 0 := by
  have hf := ((hF z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hg := (holomorphicInjOn_inverse_differentiableAt hU hF hi hz).hasDerivAt
  have hleft : (invFunOn F U ∘ F) =ᶠ[𝓝 z] id := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hi.leftInvOn_invFunOn hw
  have hd := (hg.comp z hf).congr_of_eventuallyEq hleft.symm
  have he := hd.deriv
  rw [deriv_id] at he
  intro hzero
  rw [hzero, mul_zero] at he
  exact one_ne_zero he
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem interior_image_of_continuous_open
    {f : Sphere → Sphere} {G K : Set Sphere}
    (hc : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S))
    (hG : IsOpen G) (hi : InjOn f G) (hKG : K ⊆ G) :
    interior (f '' K) = f '' interior K := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    have hO : IsOpen (G ∩ f ⁻¹' interior (f '' K)) :=
      hc.isOpen_inter_preimage hG isOpen_interior
    have hsub : G ∩ f ⁻¹' interior (f '' K) ⊆ K := by
      rintro z ⟨hzG, hz⟩
      obtain ⟨w, hw, he⟩ := interior_subset hz
      exact (hi (hKG hw) hzG he) ▸ hw
    exact ⟨x, interior_maximal hsub hO ⟨hKG hx, hy⟩, rfl⟩
  · exact interior_maximal (image_mono interior_subset)
      (ho _ isOpen_interior (interior_subset.trans hKG))
theorem frontier_image_of_continuous_open
    {f : Sphere → Sphere} {G K : Set Sphere}
    (hc : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S))
    (hG : IsOpen G) (hi : InjOn f G) (hK : IsCompact K) (hKG : K ⊆ G) :
    frontier (f '' K) = f '' frontier K := by
  have hfc : IsClosed (f '' K) := (hK.image_of_continuousOn (hc.mono hKG)).isClosed
  rw [frontier, hfc.closure_eq, interior_image_of_continuous_open hc ho hG hi hKG,
    frontier, hK.isClosed.closure_eq]
  exact ((hi.mono hKG).image_sdiff_subset interior_subset).symm
theorem closure_image_interior_of_continuous
    {f : Sphere → Sphere} {G K : Set Sphere}
    (hf : ContinuousOn f G) (hK : IsCompact K) (hKG : K ⊆ G)
    (hregular : closure (interior K) = K) :
    closure (f '' interior K) = f '' K := by
  have hc : ContinuousOn f K := hf.mono hKG
  apply Subset.antisymm
  · exact closure_minimal (image_mono interior_subset) (hK.image_of_continuousOn hc).isClosed
  · have hci : ContinuousOn f (closure (interior K)) := hregular.symm ▸ hc
    simpa only [hregular] using hci.image_closure
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem unbounded_preconnected_subset_jordan_exterior
    {T : Set ℂ} (hT : IsPreconnected T) (hunbounded : ¬ Bornology.IsBounded T)
    (H : ℂ ≃ₜ ℂ) (havoid : Disjoint T (frontier (jordanInterior H))) :
    T ⊆ (closure (jordanInterior H))ᶜ := by
  have hsplit : T ⊆ jordanInterior H ∨ T ⊆ (closure (jordanInterior H))ᶜ := by
    apply hT.subset_or_subset (jordanInterior_isOpen H) isClosed_closure.isOpen_compl
    · exact Set.disjoint_left.mpr fun _ hx hy => hy (subset_closure hx)
    · intro z hz
      by_cases hi : z ∈ jordanInterior H
      · exact Or.inl hi
      · right
        intro hc
        exact Set.disjoint_left.mp havoid hz (by
          rw [(jordanInterior_isOpen H).frontier_eq]
          exact ⟨hc, hi⟩)
  rcases hsplit with h | h
  · exact (hunbounded ((isCompact_closure_jordanInterior H).isBounded.subset
      (h.trans subset_closure))).elim
  · exact h
set_option maxHeartbeats 480000 in
theorem sphere_jordan_core_recognition
    {I : Type*} [Finite I] {A : Set Sphere}
    (hregular : closure (interior A) = A)
    (hconn : IsPreconnected (interior A)) (hinf : OnePoint.infty ∈ interior A)
    (H : I → ℂ ≃ₜ ℂ)
    (hpair : Pairwise (fun i j => Disjoint (frontier (jordanInterior (H i)))
      (frontier (jordanInterior (H j)))))
    (hfront : frontier A = ⋃ i, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (H i))) :
    Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      Aᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (H i) := by
  have hAclosed : IsClosed A := hregular ▸ isClosed_closure
  let T : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' interior A
  have hT := finite_part_connected_unbounded hconn (by
    simpa only [interior_interior] using hinf)
  have hfrontA (i : I) : ((↑) : ℂ → Sphere) '' frontier (jordanInterior (H i)) ⊆ frontier A := by
    rw [hfront]
    exact subset_iUnion (fun j : I => ((↑) : ℂ → Sphere) '' frontier (jordanInterior (H j))) i
  have hTout (i : I) : T ⊆ (closure (jordanInterior (H i)))ᶜ := by
    apply unbounded_preconnected_subset_jordan_exterior hT.1 hT.2 (H i)
    apply Set.disjoint_left.mpr
    intro z hz hzfront
    have hzf := hfrontA i (mem_image_of_mem _ hzfront)
    exact hzf.2 hz
  have hAout (i : I) : A ⊆ (((↑) : ℂ → Sphere) '' jordanInterior (H i))ᶜ := by
    rw [← hregular]
    apply closure_minimal ?_ (OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen (H i))).isClosed_compl
    intro p hp hinside
    obtain ⟨z, hz, rfl⟩ := hinside
    exact hTout i hp (subset_closure hz)
  have hd : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) := by
    intro i j hij
    rcases disjoint_or_nested_jordanInteriors (H i) (H j) (hpair hij) with hd | hn | hn
    · exact hd
    · obtain ⟨z, hz⟩ := (isConnected_frontier_jordanInterior (H i)).nonempty
      have hzA : (z : Sphere) ∈ A := by
        simpa only [hAclosed.closure_eq] using frontier_subset_closure
          (hfrontA i (mem_image_of_mem _ hz))
      exact (hAout j hzA (mem_image_of_mem _ (hn (frontier_subset_closure hz)))).elim
    · obtain ⟨z, hz⟩ := (isConnected_frontier_jordanInterior (H j)).nonempty
      have hzA : (z : Sphere) ∈ A := by
        simpa only [hAclosed.closure_eq] using frontier_subset_closure
          (hfrontA j (mem_image_of_mem _ hz))
      exact (hAout i hzA (mem_image_of_mem _ (hn (frontier_subset_closure hz)))).elim
  let U : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' Aᶜ
  have hUo : IsOpen U := hAclosed.isOpen_compl.preimage OnePoint.continuous_coe
  have hUb : Bornology.IsBounded U := by
    have hc := ((OnePoint.isOpen_iff_of_mem hinf).mp isOpen_interior).2
    apply hc.isBounded.subset
    intro z hz hzint
    exact hz (interior_subset hzint)
  have hprefront : frontier U = ((↑) : ℂ → Sphere) ⁻¹' frontier A := by
    change frontier (((↑) : ℂ → Sphere) ⁻¹' Aᶜ) = _
    rw [← OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
      OnePoint.continuous_coe, frontier_compl]
  have hcover : frontier U ⊆ ⋃ i, closure (jordanInterior (H i)) := by
    intro z hz
    rw [hprefront] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hfront ▸ hz)
    have hzi : z ∈ frontier (jordanInterior (H i)) := OnePoint.coe_injective.mem_set_image.mp hi
    exact mem_iUnion.mpr ⟨i, frontier_subset_closure hzi⟩
  have hselected (i : I) : frontier (jordanInterior (H i)) ⊆ frontier U := by
    intro z hz
    rw [hprefront]
    exact hfrontA i (mem_image_of_mem _ hz)
  have hUfill := open_subset_finite_jordanInteriors_of_frontier_subset H hd hUo hUb hcover hselected
  refine ⟨hd, Subset.antisymm ?_ ?_⟩
  · intro p hp
    cases p using OnePoint.rec with
    | infty => exact (hp (interior_subset hinf)).elim
    | coe z =>
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hUfill hp)
      exact mem_iUnion.mpr ⟨i, z, hi, rfl⟩
  · intro p hp hpA
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact hAout i hpA hi
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
theorem exists_jordan_image_core_of_continuous_open
    (hschoenflies : PlanarSchoenflies)
    {f : Sphere → Sphere} {G K : Set Sphere}
    (hG : IsOpen G) (hf : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hi : InjOn f G)
    (hK : IsCompact K) (hKG : K ⊆ G)
    (hregular : closure (interior K) = K)
    (hconn : IsPreconnected (interior K)) (hinf : OnePoint.infty ∈ interior K)
    (hfix : f OnePoint.infty = OnePoint.infty)
    {I : Type*} [Finite I] (γ : I → Circle → ℂ)
    (hγ : ∀ i, Continuous (γ i)) (hγinj : ∀ i, Injective (γ i))
    (hγpair : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (hfront : frontier K = ⋃ i, ((↑) : ℂ → Sphere) '' range (γ i)) :
    ∃ H : I → ℂ ≃ₜ ℂ,
      (∀ i, frontier (jordanInterior (H i)) =
        range (fun t => finiteCoord (f ((γ i t : ℂ) : Sphere)))) ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      (f '' K)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (H i) := by
  have hγK (i : I) (t : Circle) : ((γ i t : ℂ) : Sphere) ∈ K := by
    apply hK.isClosed.closure_eq ▸ frontier_subset_closure
    rw [hfront]
    exact mem_iUnion.mpr ⟨i, γ i t, ⟨t, rfl⟩, rfl⟩
  have hinfG : OnePoint.infty ∈ G := hKG (interior_subset hinf)
  have hfinite (i : I) (t : Circle) : f ((γ i t : ℂ) : Sphere) ≠ OnePoint.infty :=
    finite_image_of_fixes_infty hi hinfG hfix (hKG (hγK i t))
  let δ : I → Circle → ℂ := fun i t => finiteCoord (f ((γ i t : ℂ) : Sphere))
  have hcoords (i : I) (t : Circle) : (δ i t : Sphere) = f ((γ i t : ℂ) : Sphere) :=
    CannonMobius.coe_coordinate (hfinite i t)
  have hδ (i : I) : Continuous (δ i) := by
    apply OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    have he : ((↑) : ℂ → Sphere) ∘ δ i = f ∘ ((↑) : ℂ → Sphere) ∘ γ i :=
      funext (hcoords i)
    rw [he]
    exact hf.comp_continuous (OnePoint.continuous_coe.comp (hγ i))
      (fun t => hKG (hγK i t))
  have hδinj (i : I) : Injective (δ i) := by
    intro x y hxy
    apply hγinj i
    apply OnePoint.coe_injective
    apply hi (hKG (hγK i x)) (hKG (hγK i y))
    exact (hcoords i x).symm.trans ((congrArg ((↑) : ℂ → Sphere) hxy).trans (hcoords i y))
  choose H hH using fun i => hschoenflies (δ i) (hδ i) (hδinj i)
  have hHfront (i : I) : frontier (jordanInterior (H i)) = range (δ i) :=
    frontier_jordanInterior_eq_circle_range (H i) (δ i) (hH i)
  have hHp : Pairwise (fun i j => Disjoint (frontier (jordanInterior (H i)))
      (frontier (jordanInterior (H j)))) := by
    intro i j hij
    rw [hHfront i, hHfront j]
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx⟩ ⟨y, hy⟩
    have he : ((γ i x : ℂ) : Sphere) = ((γ j y : ℂ) : Sphere) := by
      apply hi (hKG (hγK i x)) (hKG (hγK j y))
      exact (hcoords i x).symm.trans
        ((congrArg ((↑) : ℂ → Sphere) (hx.trans hy.symm)).trans (hcoords j y))
    exact Set.disjoint_left.mp (hγpair hij) ⟨x, rfl⟩ ⟨y, OnePoint.coe_injective he.symm⟩
  have himages (i : I) : f '' (((↑) : ℂ → Sphere) '' range (γ i)) =
      ((↑) : ℂ → Sphere) '' range (δ i) := by
    ext p
    constructor
    · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
      exact ⟨δ i t, ⟨t, rfl⟩, hcoords i t⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨((γ i t : ℂ) : Sphere), ⟨γ i t, ⟨t, rfl⟩, rfl⟩, (hcoords i t).symm⟩
  have htargetfront : frontier (f '' K) =
      ⋃ i, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (H i)) := by
    rw [frontier_image_of_continuous_open hf ho hG hi hK hKG, hfront, image_iUnion]
    congr 1
    funext i
    rw [hHfront i]
    exact himages i
  have htargetint := interior_image_of_continuous_open hf ho hG hi hKG
  have htargetregular : closure (interior (f '' K)) = f '' K := by
    rw [htargetint]
    exact closure_image_interior_of_continuous hf hK hKG hregular
  have htargetconn : IsPreconnected (interior (f '' K)) := by
    rw [htargetint]
    exact hconn.image f (hf.mono (interior_subset.trans hKG))
  have htargetinf : OnePoint.infty ∈ interior (f '' K) := by
    rw [htargetint]
    exact ⟨OnePoint.infty, hinf, hfix⟩
  obtain ⟨hd, he⟩ := sphere_jordan_core_recognition htargetregular htargetconn htargetinf H hHp htargetfront
  exact ⟨H, hHfront, hd, he⟩
theorem exists_jordan_image_core
    (hschoenflies : PlanarSchoenflies)
    {f : Sphere → Sphere} {G K : Set Sphere}
    (hG : IsOpen G) (hf : IsConformalOn f G) (hi : InjOn f G)
    (hK : IsCompact K) (hKG : K ⊆ G)
    (hregular : closure (interior K) = K)
    (hconn : IsPreconnected (interior K)) (hinf : OnePoint.infty ∈ interior K)
    (hfix : f OnePoint.infty = OnePoint.infty)
    {I : Type*} [Finite I] (γ : I → Circle → ℂ)
    (hγ : ∀ i, Continuous (γ i)) (hγinj : ∀ i, Injective (γ i))
    (hγpair : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (hfront : frontier K = ⋃ i, ((↑) : ℂ → Sphere) '' range (γ i)) :
    ∃ H : I → ℂ ≃ₜ ℂ,
      (∀ i, frontier (jordanInterior (H i)) =
        range (fun t => finiteCoord (f ((γ i t : ℂ) : Sphere)))) ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      (f '' K)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (H i) :=
  exists_jordan_image_core_of_continuous_open hschoenflies hG
    (fun p hp => (hf p hp).1.continuousWithinAt)
    (fun _ hS hSG => hf.isOpen_image hG hS hSG) hi hK hKG hregular hconn hinf hfix
    γ hγ hγinj hγpair hfront
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
def closedJordanCore {I : Type*} (H : I → ℂ ≃ₜ ℂ) : Set Sphere :=
  (⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (H i))ᶜ
theorem interior_finite_disjoint_closed
    {I : Type*} [Finite I] (C : I → Set Sphere)
    (hC : ∀ i, IsClosed (C i)) (hd : Pairwise (Disjoint on C)) :
    interior (⋃ i, C i) = ⋃ i, interior (C i) := by
  classical
  apply Subset.antisymm
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (interior_subset hp)
    let B : Set Sphere := ⋃ j : {j : I // j ≠ i}, C j
    have hB : IsClosed B := isClosed_iUnion_of_finite fun j => hC j
    have hpB : p ∉ B := by
      intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (hd j.property.symm) hi hj
    have hsub : interior (⋃ j, C j) ∩ Bᶜ ⊆ C i := by
      rintro q ⟨hq, hqB⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (interior_subset hq)
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact (hqB (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)).elim
    exact mem_iUnion.mpr ⟨i, interior_maximal hsub (isOpen_interior.inter hB.isOpen_compl) ⟨hp, hpB⟩⟩
  · exact iUnion_subset fun i => interior_mono (subset_iUnion C i)
theorem interior_closedTerminalCap (H : ℂ ≃ₜ ℂ) :
    interior (closedTerminalCap H) = ((↑) : ℂ → Sphere) '' jordanInterior H := by
  ext p
  cases p using OnePoint.rec with
  | infty =>
    have hnot : OnePoint.infty ∉ closedTerminalCap H := by
      rintro ⟨z, _, hz⟩
      exact OnePoint.coe_ne_infty z hz
    simp only [OnePoint.infty_notMem_image_coe, iff_false]
    exact fun h => hnot (interior_subset h)
  | coe z =>
    change z ∈ ((↑) : ℂ → Sphere) ⁻¹' interior (closedTerminalCap H) ↔ _
    rw [OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_interior_eq_interior_preimage
      OnePoint.continuous_coe]
    simp only [closedTerminalCap, OnePoint.coe_injective.preimage_image,
      interior_closure_jordanInterior, OnePoint.coe_injective.mem_set_image]
theorem interior_closedJordanCore {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ) :
    interior (closedJordanCore H) = openCompletedRegion H := by
  rw [closedJordanCore, interior_compl, closure_iUnion_of_finite]
  simp only [closure_sphere_image_jordanInterior]
  rfl
theorem closure_interior_closedJordanCore
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hd : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) :
    closure (interior (closedJordanCore H)) = closedJordanCore H := by
  rw [interior_closedJordanCore, openCompletedRegion, closure_compl,
    interior_finite_disjoint_closed (fun i => closedTerminalCap (H i))
      (fun i => (isCompact_closedTerminalCap (H i)).isClosed) (disjoint_closedTerminalCaps H hd)]
  simp only [interior_closedTerminalCap, closedJordanCore]
theorem frontier_closedJordanCore
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hd : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) :
    frontier (closedJordanCore H) =
      ⋃ i, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (H i)) := by
  rw [closedJordanCore, frontier_compl]
  have hUo : IsOpen (⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (H i)) :=
    isOpen_iUnion fun i => OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen (H i))
  rw [hUo.frontier_eq, closure_iUnion_of_finite]
  simp only [closure_sphere_image_jordanInterior]
  apply Subset.antisymm
  · rintro p ⟨hp, hnot⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hp
    refine mem_iUnion.mpr ⟨i, z, ?_, rfl⟩
    rw [(jordanInterior_isOpen (H i)).frontier_eq]
    exact ⟨hz, fun hi => hnot (mem_iUnion.mpr ⟨i, z, hi, rfl⟩)⟩
  · intro p hp
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hp
    refine ⟨mem_iUnion.mpr ⟨i, z, frontier_subset_closure hz, rfl⟩, ?_⟩
    intro hi
    obtain ⟨j, w, hw, he⟩ := mem_iUnion.mp hi
    have hwz : w = z := OnePoint.coe_injective he
    subst w
    by_cases hij : i = j
    · subst j
      exact hz.2 ((jordanInterior_isOpen (H i)).interior_eq.symm ▸ hw)
    · exact Set.disjoint_left.mp (hd hij) (frontier_subset_closure hz) (subset_closure hw)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem isOpen_finite_domain_with_infty
    {D : Set ℂ} (hD : IsOpen D) {R : ℝ}
    (hext : {z : ℂ | R ≤ ‖z‖} ⊆ D) :
    IsOpen (((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty}) := by
  have hc : IsCompact Dᶜ := by
    apply (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hD.isClosed_compl
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hn
    exact hz (hext (le_of_lt (lt_of_not_ge hn)))
  apply (OnePoint.isOpen_iff_of_mem' (by simp)).mpr
  simpa only [preimage_union, OnePoint.coe_injective.preimage_image,
    OnePoint.coe_preimage_infty, union_empty] using And.intro hc hD
theorem injOn_extendAtInfinity
    {D : Set ℂ} {F : ℂ → ℂ} (hF : InjOn F D) :
    InjOn (extendAtInfinity F) (((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty}) := by
  rintro p (⟨z, hz, rfl⟩ | hp) q (⟨w, hw, rfl⟩ | hq) he
  · exact congrArg ((↑) : ℂ → Sphere) (hF hz hw (OnePoint.coe_injective he))
  · rw [mem_singleton_iff] at hq
    subst q
    exact (OnePoint.coe_ne_infty (F z) he).elim
  · rw [mem_singleton_iff] at hp
    subst p
    exact (OnePoint.coe_ne_infty (F w) he.symm).elim
  · rw [mem_singleton_iff] at hp hq
    exact hp.trans hq.symm
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric Asymptotics Bornology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
set_option maxHeartbeats 480000 in
lemma exterior_closed_core_jordan (hsch : PlanarSchoenflies)
    {F : ℂ → ℂ} {R a : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (hi : InjOn F {z | R < ‖z‖})
    (hn : (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹)) (ha : R < a) :
    ∃ H : ℂ ≃ₜ ℂ,
      frontier (jordanInterior H) = range (fun z : Circle => F ((a : ℂ)*(z : ℂ))) ∧
      (F '' {z : ℂ | a ≤ ‖z‖})ᶜ = jordanInterior H := by
  have hap : 0 < a := hR.trans ha
  let D : Set ℂ := {z | R < ‖z‖}
  let G : Set Sphere := ((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty}
  let T : Fin 1 → ℂ ≃ₜ ℂ := fun _ => roundDiskChart a hap
  let K := closedJordanCore T
  have hD : IsOpen D := isOpen_lt continuous_const continuous_norm
  have hG : IsOpen G := isOpen_finite_domain_with_infty hD
    (R := R+1) (by
      intro z hz
      change R+1 ≤ ‖z‖ at hz
      change R < ‖z‖
      linarith)
  have hconf : IsConformalOn (extendAtInfinity F) G :=
    isConformalOn_extendAtInfinity hD hF
      (fun z hz => holomorphicInjOn_deriv_ne_zero hD hF hi hz) hn
  have hpair : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hKe : K = (((↑) : ℂ → Sphere) '' ball (0 : ℂ) a)ᶜ := by
    simp only [K, closedJordanCore, T, roundDiskChart_interior, iUnion_const]
  have hK : IsCompact K := by
    rw [hKe]
    exact (OnePoint.isOpen_image_coe.mpr isOpen_ball).isClosed_compl.isCompact
  have hKG : K ⊆ G := by
    intro p hp
    rw [hKe] at hp
    cases p using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z =>
      apply Or.inl
      refine ⟨z, ?_, rfl⟩
      have hz : a ≤ ‖z‖ := by
        by_contra hh
        exact hp ⟨z, by simpa only [mem_ball, dist_zero_right] using lt_of_not_ge hh, rfl⟩
      exact ha.trans_le hz
  have hreg : closure (interior K) = K := closure_interior_closedJordanCore T hpair
  have hconn : IsPreconnected (interior K) := by
    rw [show K = closedJordanCore T from rfl, interior_closedJordanCore]
    exact (isConnected_openCompletedRegion T hpair).isPreconnected
  have hinf : OnePoint.infty ∈ interior K := by
    rw [show K = closedJordanCore T from rfl, interior_closedJordanCore]
    simp only [openCompletedRegion, T, closedTerminalCap, mem_compl_iff, mem_iUnion]
    rintro ⟨i, z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  let γ : Fin 1 → Circle → ℂ := fun i z => T i (z : ℂ)
  have hγ (i : Fin 1) : Continuous (γ i) := (T i).continuous.comp continuous_subtype_val
  have hγi (i : Fin 1) : Injective (γ i) := (T i).injective.comp Subtype.val_injective
  have hγp : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hfront : frontier K = ⋃ i, ((↑) : ℂ → Sphere) '' range (γ i) := by
    rw [show K = closedJordanCore T from rfl, frontier_closedJordanCore T hpair]
    congr 1
    funext i
    rw [frontier_jordanInterior_eq_circle_range (T i) (γ i) (by intro z; rfl)]
  obtain ⟨H, hH, _, hfill⟩ := exists_jordan_image_core hsch hG hconf
    (injOn_extendAtInfinity hi) hK hKG hreg hconn hinf rfl γ hγ hγi hγp hfront
  refine ⟨H 0, ?_, ?_⟩
  · have hh := hH 0
    simp only [extendAtInfinity_coe, finiteCoord_coe] at hh
    change frontier (jordanInterior (H 0)) = range (fun z : Circle => F ((a : ℂ)*(z : ℂ))) at hh
    exact hh
  · have he := congrArg (fun S : Set Sphere => ((↑) : ℂ → Sphere) ⁻¹' S) hfill
    have hpre : ((↑) : ℂ → Sphere) ⁻¹' (extendAtInfinity F '' K) =
        F '' {z : ℂ | a ≤ ‖z‖} := by
      ext z
      constructor
      · rintro ⟨p, hp, heq⟩
        cases p using OnePoint.rec with
        | infty => exact (OnePoint.coe_ne_infty z heq.symm).elim
        | coe w =>
          refine ⟨w, ?_, OnePoint.coe_injective heq⟩
          rw [hKe] at hp
          by_contra hh
          exact hp ⟨w, by simpa only [mem_ball, dist_zero_right] using lt_of_not_ge hh, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(w : Sphere), ?_, rfl⟩
        rw [hKe]
        rintro ⟨v, hv, heq⟩
        have hvw := OnePoint.coe_injective heq
        subst v
        exact (not_lt_of_ge hw) (by simpa only [mem_ball, dist_zero_right] using hv)
    have hh : (F '' {z : ℂ | a ≤ ‖z‖})ᶜ = ⋃ i, jordanInterior (H i) := by
      simpa only [preimage_compl, hpre, preimage_iUnion,
        OnePoint.coe_injective.preimage_image] using he
    apply hh.trans
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      simpa only [Subsingleton.elim i (0 : Fin 1)] using hi
    · intro hz
      exact ⟨0, hz⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric Asymptotics Bornology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma exterior_image_circle_regular {F : ℂ → ℂ} {R a : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (hi : InjOn F {z | R < ‖z‖})
    (ha : R < a) (H : ℂ ≃ₜ ℂ)
    (hH : frontier (jordanInterior H) = range (fun z : Circle => F ((a : ℂ)*(z : ℂ)))) :
    RegularJordanParametrization H (fun t => F (unitCircleParam 0 a t)) := by
  have hap : 0 < a := hR.trans ha
  have hO : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hs := unitCircleParam_regular a hap
  have hin (t : ℝ) : unitCircleParam 0 a t ∈ {z : ℂ | R < ‖z‖} := by
    simpa only [mem_ofPred_eq, unitCircleParam, norm_circleMap_zero, abs_of_pos hap] using ha
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (fun t => F (unitCircleParam 0 a t)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact ((hF.analyticAt (hO.mem_nhds (hin t))).contDiffAt.restrict_scalars ℝ).comp t
      hs.smooth.contDiffAt
  refine ⟨hγ, fun t => congrArg F (hs.periodic t), ?_, ?_, ?_⟩
  · intro s hs' t ht' he
    exact hs.injective hs' ht' (hi (hin s) (hin t) he)
  · intro t
    have hf := ((hF _ (hin t)).differentiableAt (hO.mem_nhds (hin t))).hasDerivAt
    have hd := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      ((hs.smooth.differentiable (by simp) t).hasDerivAt)
    have he : deriv (fun t => F (unitCircleParam 0 a t)) t =
        deriv F (unitCircleParam 0 a t) * deriv (unitCircleParam 0 a) t := by
      change deriv (F ∘ unitCircleParam 0 a) t = _
      rw [hd.deriv]
      change deriv (unitCircleParam 0 a) t * deriv F (unitCircleParam 0 a t) = _
      exact mul_comm _ _
    rw [he]
    exact mul_ne_zero (holomorphicInjOn_deriv_ne_zero hO hF hi (hin t)) (hs.regular t)
  · have hc : range (fun z : Circle => (a : ℂ)*(z : ℂ)) =
        frontier (jordanInterior (roundDiskChart a hap)) := by
      symm
      exact frontier_jordanInterior_eq_circle_range (roundDiskChart a hap)
        (fun z : Circle => (a : ℂ)*(z : ℂ)) (by intro z; rfl)
    calc
      (fun t => F (unitCircleParam 0 a t)) '' Icc 0 1 =
          F '' (unitCircleParam 0 a '' Icc 0 1) := (image_image _ _ _).symm
      _ = F '' frontier (jordanInterior (roundDiskChart a hap)) := by rw [hs.boundary]
      _ = F '' range (fun z : Circle => (a : ℂ)*(z : ℂ)) := by rw [hc]
      _ = range (fun z : Circle => F ((a : ℂ)*(z : ℂ))) := (range_comp' _ _).symm
      _ = frontier (jordanInterior H) := hH.symm
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace S_arxiv_2603_15098
lemma regular_jordan_signed_area (hgreen : UnorientedFiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ) :
    |signedCurveArea γ| = (volume (jordanInterior H)).toReal := by
  obtain ⟨e, he, hg⟩ := hgreen H γ hγ
  have hh := hg 0 Fin.elim0 Fin.elim0 (by intro i; exact Fin.elim0 i)
    (by intro i; exact Fin.elim0 i) (by intro i; exact Fin.elim0 i)
    univ isOpen_univ (subset_univ _) (fun _ => 0) (fun z => z.re)
    contDiff_const.contDiffOn Complex.reCLM.contDiff.contDiffOn
  have hder (z : ℂ) : fderiv ℝ (fun w : ℂ => w.re) z 1 -
      fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z Complex.I = 1 := by
    change (fderiv ℝ Complex.reCLM z) 1 - _ = 1
    rw [Complex.reCLM.fderiv]
    simp only [fderiv_const_apply, Complex.reCLM_apply, Complex.one_re, zero_apply, sub_zero]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, iUnion_of_empty,
    sdiff_empty, hder, integral_const, Measure.real, Measure.restrict_apply_univ,
    smul_eq_mul, mul_one] at hh
  have hform : planarFormIntegral (fun _ => 0) (fun z => z.re) γ = signedCurveArea γ := by
    simp only [planarFormIntegral, signedCurveArea, zero_mul, zero_add]
  rw [hform] at hh
  have habs := congrArg abs hh
  simpa only [abs_mul, he, one_mul, abs_of_nonneg ENNReal.toReal_nonneg] using habs
lemma regular_jordan_signed_area_ne_zero (hgreen : UnorientedFiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ) :
    signedCurveArea γ ≠ 0 := by
  have hpos : 0 < volume (jordanInterior H) :=
    (jordanInterior_isOpen H).measure_pos volume (isConnected_jordanInterior H).nonempty
  have hfin : volume (jordanInterior H) ≠ ∞ :=
    ((measure_mono subset_closure).trans_lt
      (isCompact_closure_jordanInterior H).measure_lt_top).ne
  have hr : 0 < (volume (jordanInterior H)).toReal := ENNReal.toReal_pos hpos.ne' hfin
  have he := regular_jordan_signed_area hgreen H γ hγ
  intro hz
  rw [hz, abs_zero] at he
  exact hr.ne' he.symm
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma exterior_image_circle_deriv {F : ℂ → ℂ} {R a : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (ha : R < a) (t : ℝ) :
    deriv (fun t => F (unitCircleParam 0 a t)) t =
      deriv F (unitCircleParam 0 a t) *
        (unitCircleParam 0 a t * Complex.I * (2*Real.pi)) := by
  have hap : 0 < a := hR.trans ha
  have hz : unitCircleParam 0 a t ∈ {z : ℂ | R < ‖z‖} := by
    simpa only [mem_ofPred_eq, unitCircleParam, norm_circleMap_zero, abs_of_pos hap] using ha
  have hf := ((hF _ hz).differentiableAt
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)).hasDerivAt
  have hd := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    (unitCircleParam_hasDerivAt a t)
  change deriv (F ∘ unitCircleParam 0 a) t = _
  rw [hd.deriv]
  change (unitCircleParam 0 a t * Complex.I * (2*Real.pi)) *
      deriv F (unitCircleParam 0 a t) = _
  exact mul_comm _ _
set_option maxHeartbeats 480000 in
lemma exterior_circle_area_continuousOn {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) :
    ContinuousOn (fun a => signedCurveArea (fun t => F (unitCircleParam 0 a t))) (Ioi R) := by
  let : LocallyCompactSpace (Ioi R) := isOpen_Ioi.locallyCompactSpace
  let p : (Ioi R) × ℝ → ℂ := fun x => unitCircleParam 0 x.1.val x.2
  have hp : Continuous p := by
    dsimp only [p, unitCircleParam]
    exact (Real.circleMap.continuous (c := 0)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_const.mul continuous_snd))
  have hloc (x : (Ioi R) × ℝ) : p x ∈ {z : ℂ | R < ‖z‖} := by
    simpa only [p, unitCircleParam, mem_ofPred_eq, norm_circleMap_zero,
      abs_of_pos (hR.trans x.1.property), mem_Ioi] using x.1.property
  have hf : Continuous (fun x => F (p x)) := hF.continuousOn.comp_continuous hp hloc
  have hd : Continuous (fun x => deriv F (p x)) :=
    (hF.deriv (isOpen_lt continuous_const continuous_norm)).continuousOn.comp_continuous hp hloc
  let v : (Ioi R) → ℝ → ℝ := fun a t => (F (p (a,t))).re *
    (deriv F (p (a,t)) * (p (a,t) * Complex.I * (2*Real.pi))).im
  have hv : Continuous v.uncurry := by
    exact (Complex.continuous_re.comp hf).mul
      (Complex.continuous_im.comp (hd.mul ((hp.mul_const Complex.I).mul_const (2*Real.pi))))
  have hc := continuous_parametric_integral_of_continuous (μ := volume) hv (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert (postTransparency := .instances) hc using 1
  funext a
  change signedCurveArea (fun t => F (unitCircleParam 0 a.val t)) = _
  rw [signedCurveArea, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  change (F (unitCircleParam 0 a.val t)).re *
    (deriv (fun s => F (unitCircleParam 0 a.val s)) t).im = _
  rw [exterior_image_circle_deriv hR hF a.property]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem integral_unit_sin_sq :
    (∫ t in (0 : ℝ)..1, Real.sin (2*Real.pi*t)^2) = 1/2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x^2)
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  simp only [mul_zero, mul_one, integral_sin_sq, Real.sin_zero, zero_mul,
    Real.sin_two_pi, sub_zero, mul_zero, zero_add, smul_eq_mul]
  field_simp
theorem integral_unit_sin_cos :
    (∫ t in (0 : ℝ)..1, Real.sin (2*Real.pi*t)*Real.cos (2*Real.pi*t)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x*Real.cos x)
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  simp [integral_sin_mul_cos₁, Real.sin_two_pi]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def principalLeadingCurve (R : ℝ) (c : ℂ) (t : ℝ) : ℂ :=
    unitCircleParam 0 R t + c/unitCircleParam 0 R t
theorem principalLeadingCurve_hasDerivAt (R : ℝ) (hR : 0 < R) (c : ℂ) (t : ℝ) :
    HasDerivAt (principalLeadingCurve R c)
      ((unitCircleParam 0 R t-c/unitCircleParam 0 R t)*Complex.I*(2*Real.pi)) t := by
  have hn : unitCircleParam 0 R t ≠ 0 := by
    have hh : ‖unitCircleParam 0 R t‖ = R := by
      simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hR]
    intro he
    rw [he, norm_zero] at hh
    linarith
  have hd := unitCircleParam_hasDerivAt R t
  have he := hd.add ((hd.inv hn).const_mul c)
  convert (postTransparency := .instances) he using 1
  · funext s
    simp only [principalLeadingCurve, div_eq_mul_inv, Pi.add_apply, Pi.inv_apply]
  · simp only [unitCircleParam]
    field_simp
    ring
theorem integral_unit_cos_sq :
    (∫ t in (0 : ℝ)..1, Real.cos (2*Real.pi*t)^2) = 1/2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x^2)
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  simp only [mul_zero, mul_one, integral_cos_sq, Real.sin_zero, mul_zero,
    Real.sin_two_pi, sub_zero, zero_add, smul_eq_mul]
  field_simp
set_option maxHeartbeats 480000 in
theorem principal_leading_circle_area (R : ℝ) (hR : 0 < R) (c : ℂ) :
    signedCurveArea (principalLeadingCurve R c) = Real.pi*R^2-Real.pi*‖c‖^2/R^2 := by
  have hn (t : ℝ) : Complex.normSq (circleMap 0 R t) = R^2 := by
    rw [Complex.normSq_eq_norm_sq, norm_circleMap_zero, abs_of_pos hR]
  have hi (t : ℝ) :
      (principalLeadingCurve R c t).re * (deriv (principalLeadingCurve R c) t).im =
      (2*Real.pi*(R^2-c.re^2/R^2)) * Real.cos (2*Real.pi*t)^2 -
        (4*Real.pi*c.re*c.im/R^2) * (Real.sin (2*Real.pi*t)*Real.cos (2*Real.pi*t)) -
        (2*Real.pi*c.im^2/R^2) * Real.sin (2*Real.pi*t)^2 := by
    rw [(principalLeadingCurve_hasDerivAt R hR c t).deriv]
    simp only [principalLeadingCurve, unitCircleParam, Complex.add_re, Complex.sub_re,
      Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_re, hn,
      mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add,
      circleMap_zero_re, circleMap_zero_im]
    field_simp [hR.ne']
    ring
  have hs : IntervalIntegrable (fun t : ℝ => Real.sin (2*Real.pi*t)^2) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun t : ℝ => Real.cos (2*Real.pi*t)^2) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  have hsc : IntervalIntegrable (fun t : ℝ => Real.sin (2*Real.pi*t)*Real.cos (2*Real.pi*t)) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  simp only [signedCurveArea, hi]
  rw [intervalIntegral.integral_sub ((hc.const_mul _).sub (hsc.const_mul _)) (hs.const_mul _),
    intervalIntegral.integral_sub (hc.const_mul _) (hsc.const_mul _)]
  simp only [intervalIntegral.integral_const_mul, integral_unit_cos_sq,
    integral_unit_sin_sq, integral_unit_sin_cos, mul_zero, sub_zero]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem principalLeadingCurve_norm {R : ℝ} (hR : 1 ≤ R) (c : ℂ) (t : ℝ) :
    ‖principalLeadingCurve R c t‖ ≤ (1+‖c‖)*R := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hn : ‖unitCircleParam 0 R t‖ = R := by
    simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRp]
  have hq : ‖c/unitCircleParam 0 R t‖ ≤ ‖c‖*R := by
    rw [norm_div, hn, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ hR).trans hR) (norm_nonneg c)
  calc
    _ ≤ ‖unitCircleParam 0 R t‖+‖c/unitCircleParam 0 R t‖ := norm_add_le _ _
    _ ≤ R+‖c‖*R := add_le_add (le_of_eq hn) hq
    _ = _ := by ring
theorem principalLeadingCurve_deriv_norm {R : ℝ} (hR : 1 ≤ R) (c : ℂ) (t : ℝ) :
    ‖deriv (principalLeadingCurve R c) t‖ ≤ 2*Real.pi*(1+‖c‖)*R := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hn : ‖unitCircleParam 0 R t‖ = R := by
    simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRp]
  have hq : ‖c/unitCircleParam 0 R t‖ ≤ ‖c‖*R := by
    rw [norm_div, hn, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ hR).trans hR) (norm_nonneg c)
  rw [(principalLeadingCurve_hasDerivAt R hRp c t).deriv, norm_mul, norm_mul,
    Complex.norm_I, mul_one]
  have hc : ‖(2*Real.pi : ℂ)‖ = 2*Real.pi := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    _ ≤ (‖unitCircleParam 0 R t‖+‖c/unitCircleParam 0 R t‖)*(2*Real.pi) :=
      mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
    _ ≤ (R+‖c‖*R)*(2*Real.pi) :=
      mul_le_mul_of_nonneg_right (add_le_add (le_of_eq hn) hq) (by positivity)
    _ = _ := by ring
theorem principalLeadingCurve_smooth {R : ℝ} (hR : 0 < R) (c : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (principalLeadingCurve R c) := by
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (unitCircleParam 0 R) :=
    (contDiff_circleMap 0 R).comp (contDiff_const.mul contDiff_id)
  have hn (t : ℝ) : unitCircleParam 0 R t ≠ 0 := by
    have hh : ‖unitCircleParam 0 R t‖ = R := by
      simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hR]
    intro he
    rw [he, norm_zero] at hh
    linarith
  change ContDiff ℝ (⊤ : ℕ∞) (fun t => unitCircleParam 0 R t+c*(unitCircleParam 0 R t)⁻¹)
  exact hγ.add (contDiff_const.mul (hγ.inv hn))
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem unitCircleParam_deriv_norm {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖deriv (unitCircleParam 0 R) t‖ = 2*Real.pi*R := by
  rw [(unitCircleParam_hasDerivAt R t).deriv]
  simp only [norm_mul, norm_circleMap_zero, abs_of_nonneg hR, Complex.norm_I,
    mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def principalCircleRemainder (R : ℝ) (T : ℂ → ℂ) (t : ℝ) : ℂ :=
    (unitCircleParam 0 R t)⁻¹^2 * T (unitCircleParam 0 R t)⁻¹
theorem principalCircleRemainder_hasDerivAt {R : ℝ} (hR : 0 < R)
    {T : ℂ → ℂ} (t : ℝ) (hT : DifferentiableAt ℂ T (unitCircleParam 0 R t)⁻¹) :
    HasDerivAt (principalCircleRemainder R T)
      (2*(unitCircleParam 0 R t)⁻¹ *
          (-(deriv (unitCircleParam 0 R) t)/(unitCircleParam 0 R t)^2) *
          T (unitCircleParam 0 R t)⁻¹ +
        (unitCircleParam 0 R t)⁻¹^2 * (deriv T (unitCircleParam 0 R t)⁻¹ *
          (-(deriv (unitCircleParam 0 R) t)/(unitCircleParam 0 R t)^2))) t := by
  have hn : unitCircleParam 0 R t ≠ 0 := by
    have hh : ‖unitCircleParam 0 R t‖ = R := by
      simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hR]
    intro he
    rw [he, norm_zero] at hh
    linarith
  have hd : HasDerivAt (unitCircleParam 0 R) (deriv (unitCircleParam 0 R) t) t :=
    (unitCircleParam_hasDerivAt R t).differentiableAt.hasDerivAt
  have hi := hd.inv hn
  have ht := hT.hasDerivAt.comp t hi
  convert (postTransparency := .instances) (hi.pow 2).mul ht using 1
  · funext s
    rfl
  · norm_num
set_option maxHeartbeats 480000 in
theorem principalCircleRemainder_deriv_bound {R B C : ℝ} (hR : 1 ≤ R)
    (_hB : 0 ≤ B) (hC : 0 ≤ C) {T : ℂ → ℂ} (t : ℝ)
    (hT : DifferentiableAt ℂ T (unitCircleParam 0 R t)⁻¹)
    (hb : ‖T (unitCircleParam 0 R t)⁻¹‖ ≤ B)
    (hc : ‖deriv T (unitCircleParam 0 R t)⁻¹‖ ≤ C) :
    ‖deriv (principalCircleRemainder R T) t‖ ≤ 2*Real.pi*(2*B+C)/R^2 := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hn : ‖unitCircleParam 0 R t‖ = R := by
    simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRp]
  have hi : ‖(unitCircleParam 0 R t)⁻¹‖ = R⁻¹ := by rw [norm_inv, hn]
  have hd : ‖-(deriv (unitCircleParam 0 R) t)/(unitCircleParam 0 R t)^2‖ = 2*Real.pi/R := by
    rw [norm_div, norm_neg, unitCircleParam_deriv_norm hRp.le, norm_pow, hn]
    field_simp
  rw [(principalCircleRemainder_hasDerivAt hRp t hT).deriv]
  calc
    _ ≤ ‖2*(unitCircleParam 0 R t)⁻¹ *
          (-(deriv (unitCircleParam 0 R) t)/(unitCircleParam 0 R t)^2) *
          T (unitCircleParam 0 R t)⁻¹‖ +
        ‖(unitCircleParam 0 R t)⁻¹^2 * (deriv T (unitCircleParam 0 R t)⁻¹ *
          (-(deriv (unitCircleParam 0 R) t)/(unitCircleParam 0 R t)^2))‖ := norm_add_le _ _
    _ = 2*R⁻¹*(2*Real.pi/R)*‖T (unitCircleParam 0 R t)⁻¹‖ +
        R⁻¹^2*(‖deriv T (unitCircleParam 0 R t)⁻¹‖*(2*Real.pi/R)) := by
      simp only [norm_mul, Complex.norm_ofNat, hi, hd, norm_pow]
    _ ≤ 2*R⁻¹*(2*Real.pi/R)*B + R⁻¹^2*(C*(2*Real.pi/R)) := by gcongr
    _ = 2*Real.pi*(2*B*R⁻¹^2+C*R⁻¹^3) := by field_simp
    _ ≤ 2*Real.pi*(2*B*R⁻¹^2+C*R⁻¹^2) := by
      have hri : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
      have hh : R⁻¹^3 ≤ R⁻¹^2 := by
        calc
          _ = R⁻¹^2*R⁻¹ := by ring
          _ ≤ R⁻¹^2*1 := mul_le_mul_of_nonneg_left hri (sq_nonneg _)
          _ = _ := mul_one _
      gcongr
    _ = _ := by field_simp
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem inverse_circle_remainder_bound {T : ℂ → ℂ} (hT : ContinuousAt T 0) :
    ∃ B R₀ : ℝ, 0 ≤ B ∧ ∀ R ≥ R₀, 0 < R ∧
      ∀ t : ℝ, ‖T (unitCircleParam 0 R t)⁻¹‖ ≤ B := by
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hT 1 zero_lt_one
  refine ⟨‖T 0‖+1, max 1 (δ⁻¹+1), by positivity, ?_⟩
  intro R hR
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine ⟨hRp, ?_⟩
  intro t
  have hn : ‖(unitCircleParam 0 R t)⁻¹‖ < δ := by
    rw [norm_inv]
    simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRp]
    apply (inv_lt_comm₀ hRp hδ).mpr
    have hh := (le_max_right 1 (δ⁻¹+1)).trans hR
    linarith
  have he := hd (show dist ((unitCircleParam 0 R t)⁻¹) 0 < δ by
    simpa only [dist_zero_right] using hn)
  have hl : ‖T (unitCircleParam 0 R t)⁻¹-T 0‖ < 1 := by
    simpa only [dist_eq_norm] using he
  have ht := norm_add_le (T (unitCircleParam 0 R t)⁻¹-T 0) (T 0)
  rw [sub_add_cancel] at ht
  linarith
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem analyticAt_on_inverse_circles {T : ℂ → ℂ} (hT : AnalyticAt ℂ T 0) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∀ t : ℝ, AnalyticAt ℂ T (unitCircleParam 0 R t)⁻¹ := by
  obtain ⟨r, hr, hball⟩ := hT.exists_ball_analyticOnNhd
  filter_upwards [eventually_gt_atTop (max 1 r⁻¹)] with R hR
  have hRp : 0 < R := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hR)
  refine ⟨((le_max_left _ _).trans hR.le), ?_⟩
  intro t
  apply hball
  change dist (unitCircleParam 0 R t)⁻¹ 0 < r
  rw [dist_zero_right, norm_inv]
  simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRp]
  exact (inv_lt_comm₀ hRp hr).mpr ((le_max_right _ _).trans_lt hR)
theorem analytic_inverse_circle_bounds {T : ℂ → ℂ} (hT : AnalyticAt ℂ T 0) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      1 ≤ R ∧ ∀ t : ℝ, AnalyticAt ℂ T (unitCircleParam 0 R t)⁻¹ ∧
        ‖T (unitCircleParam 0 R t)⁻¹‖ ≤ B ∧
        ‖deriv T (unitCircleParam 0 R t)⁻¹‖ ≤ C := by
  obtain ⟨B, RB, hB, hb⟩ := inverse_circle_remainder_bound hT.continuousAt
  obtain ⟨C, RC, hC, hc⟩ := inverse_circle_remainder_bound hT.deriv.continuousAt
  refine ⟨B, C, hB, hC, ?_⟩
  filter_upwards [analyticAt_on_inverse_circles hT, eventually_ge_atTop RB,
    eventually_ge_atTop RC] with R hA hRB hRC
  refine ⟨hA.1, ?_⟩
  intro t
  exact ⟨hA.2 t, (hb R hRB).2 t, (hc R hRC).2 t⟩
theorem principalCircleRemainder_smooth {R : ℝ} (hR : 0 < R) {T : ℂ → ℂ}
    (hT : ∀ t : ℝ, AnalyticAt ℂ T (unitCircleParam 0 R t)⁻¹) :
    ContDiff ℝ (⊤ : ℕ∞) (principalCircleRemainder R T) := by
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (unitCircleParam 0 R) :=
    (contDiff_circleMap 0 R).comp (contDiff_const.mul contDiff_id)
  have hn (t : ℝ) : unitCircleParam 0 R t ≠ 0 := by
    have hh : ‖unitCircleParam 0 R t‖ = R := by
      simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hR]
    intro he
    rw [he, norm_zero] at hh
    linarith
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun t => (unitCircleParam 0 R t)⁻¹) := hγ.inv hn
  apply contDiff_iff_contDiffAt.mpr
  intro t
  exact (hi.contDiffAt.pow 2).mul
    (((hT t).contDiffAt.restrict_scalars ℝ).comp t hi.contDiffAt)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
theorem signedCurveArea_stability {F G : ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    {A B ε η : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (hε : 0 ≤ ε) (_hη : 0 ≤ η)
    (hGval : ∀ t, ‖G t‖ ≤ A) (hGder : ∀ t, ‖deriv G t‖ ≤ B)
    (hval : ∀ t, ‖F t-G t‖ ≤ ε) (hder : ∀ t, ‖deriv F t-deriv G t‖ ≤ η) :
    |signedCurveArea F-signedCurveArea G| ≤ ε*B+(A+ε)*η := by
  have hFi : IntervalIntegrable (fun t => (F t).re*(deriv F t).im) volume 0 1 :=
    ((Complex.continuous_re.comp hF.continuous).mul
      (Complex.continuous_im.comp hF.continuous_deriv_one)).intervalIntegrable _ _
  have hGi : IntervalIntegrable (fun t => (G t).re*(deriv G t).im) volume 0 1 :=
    ((Complex.continuous_re.comp hG.continuous).mul
      (Complex.continuous_im.comp hG.continuous_deriv_one)).intervalIntegrable _ _
  unfold signedCurveArea
  rw [← intervalIntegral.integral_sub hFi hGi]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := ε*B+(A+ε)*η) (fun t _ht => show
      ‖(F t).re*(deriv F t).im-(G t).re*(deriv G t).im‖ ≤ _ from by
      have hFn : ‖F t‖ ≤ A+ε := by
        calc
          _ = ‖(F t-G t)+G t‖ := by rw [sub_add_cancel]
          _ ≤ ‖F t-G t‖+‖G t‖ := norm_add_le _ _
          _ ≤ ε+A := add_le_add (hval t) (hGval t)
          _ = _ := add_comm _ _
      have heq : (F t).re*(deriv F t).im-(G t).re*(deriv G t).im =
          (F t-G t).re*(deriv G t).im+(F t).re*(deriv F t-deriv G t).im := by
        simp only [Complex.sub_re, Complex.sub_im]
        ring
      rw [heq]
      calc
        _ ≤ ‖(F t-G t).re*(deriv G t).im‖+‖(F t).re*(deriv F t-deriv G t).im‖ := norm_add_le _ _
        _ ≤ ‖F t-G t‖*‖deriv G t‖+‖F t‖*‖deriv F t-deriv G t‖ := by
          simp only [norm_mul, Real.norm_eq_abs]
          exact add_le_add
            (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
              (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
              (abs_nonneg _) (norm_nonneg _))
        _ ≤ _ := add_le_add
          (mul_le_mul (hval t) (hGder t) (norm_nonneg _) hε)
          (mul_le_mul hFn (hder t) (norm_nonneg _) (add_nonneg hA hε)))
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hh
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def principalAreaErrorBudget (K B C : ℝ) : ℝ :=
    2*Real.pi*K*(3*B+C)+2*Real.pi*B*(2*B+C)
theorem principal_area_budget_le {R K B C : ℝ} (hR : 1 ≤ R)
    (_hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    (B/R^2)*(2*Real.pi*K*R)+(K*R+B/R^2)*(2*Real.pi*(2*B+C)/R^2) ≤
      principalAreaErrorBudget K B C/R := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hri : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hri0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hRp.le
  have hp : R⁻¹^4 ≤ R⁻¹ := by
    calc
      _ = R⁻¹*R⁻¹^3 := by ring
      _ ≤ R⁻¹*1^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hri0 hri 3) hri0
      _ = _ := by ring
  calc
    _ = 2*Real.pi*K*(3*B+C)*R⁻¹+2*Real.pi*B*(2*B+C)*R⁻¹^4 := by
      field_simp
      ring
    _ ≤ 2*Real.pi*K*(3*B+C)*R⁻¹+2*Real.pi*B*(2*B+C)*R⁻¹ :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hp
        (show 0 ≤ 2*Real.pi*B*(2*B+C) by positivity))
    _ = _ := by unfold principalAreaErrorBudget; rw [div_eq_mul_inv]; ring
theorem principal_circle_decomposition {F : ℂ → ℂ} {c : ℂ} {T : ℂ → ℂ}
    (hexp : ∀ z : ℂ, z ≠ 0 → F z-z = c*z⁻¹+z⁻¹^2*T z⁻¹)
    {R : ℝ} (hR : 0 < R) :
    (fun t => F (unitCircleParam 0 R t)) =
      principalLeadingCurve R c + principalCircleRemainder R T := by
  funext t
  have hn : unitCircleParam 0 R t ≠ 0 := by
    have hh : ‖unitCircleParam 0 R t‖ = R := by
      simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hR]
    intro he
    rw [he, norm_zero] at hh
    linarith
  have hh := hexp _ hn
  change F (unitCircleParam 0 R t) = unitCircleParam 0 R t+c/unitCircleParam 0 R t +
    (unitCircleParam 0 R t)⁻¹^2*T (unitCircleParam 0 R t)⁻¹
  rw [div_eq_mul_inv]
  linear_combination hh
set_option maxHeartbeats 480000 in
theorem principal_circle_area_estimate {F : ℂ → ℂ} {c : ℂ} {T : ℂ → ℂ}
    (hexp : ∀ z : ℂ, z ≠ 0 → F z-z = c*z⁻¹+z⁻¹^2*T z⁻¹)
    {R B C : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hT : ∀ t : ℝ, AnalyticAt ℂ T (unitCircleParam 0 R t)⁻¹)
    (hb : ∀ t : ℝ, ‖T (unitCircleParam 0 R t)⁻¹‖ ≤ B)
    (hc : ∀ t : ℝ, ‖deriv T (unitCircleParam 0 R t)⁻¹‖ ≤ C) :
    |signedCurveArea (fun t => F (unitCircleParam 0 R t)) -
      (Real.pi*R^2-Real.pi*‖c‖^2/R^2)| ≤ principalAreaErrorBudget (1+‖c‖) B C/R := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let γ : ℝ → ℂ := fun t => F (unitCircleParam 0 R t)
  let G := principalLeadingCurve R c
  let E := principalCircleRemainder R T
  have heq : γ = G+E := principal_circle_decomposition hexp hRp
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := principalLeadingCurve_smooth hRp c
  have hE : ContDiff ℝ (⊤ : ℕ∞) E := principalCircleRemainder_smooth hRp hT
  have hγ : ContDiff ℝ (⊤ : ℕ∞) γ := by rw [heq]; exact hG.add hE
  have hval (t : ℝ) : ‖γ t-G t‖ ≤ B/R^2 := by
    rw [heq]
    simp only [Pi.add_apply, add_sub_cancel_left]
    change ‖(unitCircleParam 0 R t)⁻¹^2*T (unitCircleParam 0 R t)⁻¹‖ ≤ _
    rw [norm_mul, norm_pow, norm_inv]
    simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRp]
    calc
      _ ≤ R⁻¹^2*B := mul_le_mul_of_nonneg_left (hb t) (sq_nonneg _)
      _ = _ := by field_simp
  have hder (t : ℝ) : ‖deriv γ t-deriv G t‖ ≤ 2*Real.pi*(2*B+C)/R^2 := by
    rw [heq, deriv_add (hG.differentiable (by simp)).differentiableAt
      (hE.differentiable (by simp)).differentiableAt, add_sub_cancel_left]
    exact principalCircleRemainder_deriv_bound hR hB hC t (hT t).differentiableAt (hb t) (hc t)
  have hs := signedCurveArea_stability (hγ.of_le (by simp)) (hG.of_le (by simp))
    (show 0 ≤ (1+‖c‖)*R by positivity)
    (show 0 ≤ 2*Real.pi*(1+‖c‖)*R by positivity)
    (show 0 ≤ B/R^2 by positivity) (show 0 ≤ 2*Real.pi*(2*B+C)/R^2 by positivity)
    (principalLeadingCurve_norm hR c) (principalLeadingCurve_deriv_norm hR c) hval hder
  dsimp only [γ, G] at hs
  rw [principal_leading_circle_area R hRp c] at hs
  exact hs.trans (principal_area_budget_le hR (by positivity) hB hC)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
theorem principal_circle_area_limit {F : ℂ → ℂ} {c : ℂ} {T : ℂ → ℂ}
    (hT : AnalyticAt ℂ T 0)
    (hexp : ∀ z : ℂ, z ≠ 0 → F z-z = c*z⁻¹+z⁻¹^2*T z⁻¹) :
    Tendsto (fun R : ℝ => signedCurveArea (fun t => F (unitCircleParam 0 R t)) -
      Real.pi*R^2) atTop (𝓝 0) := by
  obtain ⟨B, C, hB, hC, hbounds⟩ := analytic_inverse_circle_bounds hT
  let M := principalAreaErrorBudget (1+‖c‖) B C
  have hlim : Tendsto (fun R : ℝ => M/R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)))
  have herr : Tendsto (fun R : ℝ => signedCurveArea (fun t => F (unitCircleParam 0 R t)) -
      signedCurveArea (principalLeadingCurve R c)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [hbounds] with R hR
    rw [Real.norm_eq_abs, principal_leading_circle_area R
      (lt_of_lt_of_le zero_lt_one hR.1) c]
    exact principal_circle_area_estimate hexp hR.1 hB hC
      (fun t => (hR.2 t).1) (fun t => (hR.2 t).2.1) (fun t => (hR.2 t).2.2)
  have hbase : Tendsto (fun R : ℝ => signedCurveArea (principalLeadingCurve R c) -
      Real.pi*R^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun R : ℝ => (-Real.pi*‖c‖^2)*(R⁻¹)^2) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using
        ((tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).pow 2).const_mul
          (-Real.pi*‖c‖^2)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [principal_leading_circle_area R hR c]
    simp only [div_eq_mul_inv, inv_pow]
    ring
  have hh := herr.add hbase
  convert (postTransparency := .instances) hh using 1
  · funext R
    ring
  · simp
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function MeasureTheory Metric Bornology Asymptotics
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma exterior_circle_area_eventually_pos {F : ℂ → ℂ} {R : ℝ}
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (hn : (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∀ᶠ a : ℝ in atTop, 0 < signedCurveArea (fun t => F (unitCircleParam 0 a t)) := by
  have hd : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with z hz
    exact (hF z hz).differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
  obtain ⟨c, T, hT, he⟩ := principal_exterior_expansion hd (principal_remainder_tendsto_zero hn)
  have hl := principal_circle_area_limit hT he
  have hsmall := hl.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with a ha ha1
  have hs : (1 : ℝ) ≤ a^2 := one_le_pow₀ ha1
  have hp := Real.pi_gt_three
  nlinarith
lemma exterior_circle_area_pos (hsch : PlanarSchoenflies)
    (hgreen : UnorientedFiniteCircleGreenFormula) {F : ℂ → ℂ} {R a : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (hi : InjOn F {z | R < ‖z‖})
    (hn : (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹)) (ha : R < a) :
    0 < signedCurveArea (fun t => F (unitCircleParam 0 a t)) := by
  let A : ℝ → ℝ := fun r => signedCurveArea (fun t => F (unitCircleParam 0 r t))
  have hnz {r : ℝ} (hr : R < r) : A r ≠ 0 := by
    obtain ⟨H, hH, _⟩ := exterior_closed_core_jordan hsch hR hF hi hn hr
    exact regular_jordan_signed_area_ne_zero hgreen H _
      (exterior_image_circle_regular hR hF hi hr H hH)
  have hcont : ContinuousOn A (Ioi R) := exterior_circle_area_continuousOn hR hF
  obtain ⟨b, hb, hab⟩ := Filter.Eventually.exists
    ((exterior_circle_area_eventually_pos hF hn).and (eventually_ge_atTop a))
  change 0 < A b at hb
  change 0 < A a
  by_contra h
  have ha0 : A a ≤ 0 := le_of_not_gt h
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hab
    (hcont.mono (fun r hr => ha.trans_le hr.1)) (show (0 : ℝ) ∈ Icc (A a) (A b) from ⟨ha0, hb.le⟩)
  exact hnz (ha.trans_le hr.1) he
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric Real MeasureTheory Asymptotics Bornology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma finite_principal_coefficient_sum_le (hsch : PlanarSchoenflies)
    (hgreen : UnorientedFiniteCircleGreenFormula) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hi : InjOn F {z | 1 < ‖z‖})
    (hn : (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹))
    {a : ℝ} (ha : 1 < a) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2*
      (a⁻¹)^(2*(n+1))) ≤ a^2 := by
  have hd : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1)] with z hz
    exact (hF z hz).differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
  obtain ⟨c, T, hT, he⟩ := principal_exterior_expansion hd (principal_remainder_tendsto_zero hn)
  have hlim := principal_circle_area_limit hT he
  have hs : Tendsto (fun b : ℝ => ∑ n ∈ Finset.range N,
      ((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2*(b⁻¹)^(2*(n+1)))
      atTop (𝓝 0) := by
    have hterm (n : ℕ) : Tendsto (fun b : ℝ =>
        ((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2*(b⁻¹)^(2*(n+1)))
        atTop (𝓝 0) := by
      have hp : Tendsto (fun b : ℝ => (b⁻¹)^(2*(n+1))) atTop (𝓝 0) := by
        simpa using ((tendsto_inv_atTop_zero : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 (0 : ℝ))).pow (2*(n+1)))
      simpa only [mul_zero] using hp.const_mul (((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2)
    simpa using tendsto_finsetSum (Finset.range N) (fun n _ => hterm n)
  have hle : ∀ᶠ b : ℝ in atTop,
      Real.pi*(∑ n ∈ Finset.range N, ((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2*
        (a⁻¹)^(2*(n+1))) ≤
      (signedCurveArea (fun t => F (unitCircleParam 0 b t))-Real.pi*b^2) +
        Real.pi*(∑ n ∈ Finset.range N, ((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2*
          (b⁻¹)^(2*(n+1))) + Real.pi*a^2 -
            signedCurveArea (fun t => F (unitCircleParam 0 a t)) := by
    filter_upwards [eventually_gt_atTop a] with b hab
    have hb := exterior_annulus_finite_coefficients (by norm_num) hF
      (principal_remainder_tendsto_zero hn) ha hab N
    rw [← exterior_annulus_area hgreen (by norm_num) hF ha hab] at hb
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hb
    nlinarith
  have ht := ((hlim.add (hs.const_mul Real.pi)).add_const (Real.pi*a^2)).sub_const
    (signedCurveArea (fun t => F (unitCircleParam 0 a t)))
  have h := ge_of_tendsto ht hle
  have hpos := exterior_circle_area_pos hsch hgreen (by norm_num) hF hi hn ha
  simp only [mul_zero, add_zero, zero_add] at h
  nlinarith [Real.pi_pos]
lemma exteriorCoefficientAreaTheorem (hsch : PlanarSchoenflies)
    (hgreen : UnorientedFiniteCircleGreenFormula) : ExteriorCoefficientAreaTheorem := by
  intro F hF hi hn
  let c := principalLaurentCoefficient F
  have hb (N : ℕ) : (∑ n ∈ Finset.range N, ((n : ℝ)+1)*‖c n‖^2) ≤ 1 := by
    have hs : ContinuousAt (fun a : ℝ => ∑ n ∈ Finset.range N,
        ((n : ℝ)+1)*‖c n‖^2*(a⁻¹)^(2*(n+1))) 1 := by
      apply tendsto_finsetSum
      intro n _
      exact continuousAt_const.mul (((continuousAt_id : ContinuousAt (fun a : ℝ => a) 1).inv₀
        (by norm_num)).pow (2*(n+1)))
    have ht : Tendsto (fun a : ℝ => ∑ n ∈ Finset.range N,
        ((n : ℝ)+1)*‖c n‖^2*(a⁻¹)^(2*(n+1))) (𝓝[>] 1)
        (𝓝 (∑ n ∈ Finset.range N, ((n : ℝ)+1)*‖c n‖^2)) := by
      simpa using hs.tendsto.mono_left nhdsWithin_le_nhds
    have ha : Tendsto (fun a : ℝ => a^2) (𝓝[>] 1) (𝓝 1) := by
      have h : Tendsto (fun a : ℝ => a^2) (𝓝[>] 1) (𝓝 ((1 : ℝ)^2)) :=
        ((continuousAt_id : ContinuousAt (fun a : ℝ => a) 1).pow 2).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa only [one_pow] using h
    apply le_of_tendsto_of_tendsto ht ha
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact finite_principal_coefficient_sum_le hsch hgreen hF hi hn ha N
  have hnonneg (n : ℕ) : 0 ≤ ((n : ℝ)+1)*‖c n‖^2 := by positivity
  refine ⟨c, summable_of_sum_range_le hnonneg hb, Real.tsum_le_of_sum_range_le hnonneg hb, ?_⟩
  intro z hz
  have hu : AnalyticOnNhd ℂ (invertedPrincipalRemainder F) (ball 0 1) := by
    simpa using invertedPrincipalRemainder_analyticOnNhd (by norm_num : (0 : ℝ) < 1)
      hF (principal_remainder_tendsto_zero hn)
  exact principal_laurent_hasSum hu hz
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
def pulledPlanarForm (P Q : ℂ → ℝ) (F : (ℝ × ℝ) → ℂ)
    (v : ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  P (F x) * ((fderiv ℝ F x) v).re + Q (F x) * ((fderiv ℝ F x) v).im
lemma pulledPlanarForm_contDiff {P Q : ℂ → ℝ} {F : (ℝ × ℝ) → ℂ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hF : ContDiff ℝ ∞ F)
    (v : ℝ × ℝ) : ContDiff ℝ ∞ (pulledPlanarForm P Q F v) := by
  have hd := (hF.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := v))
  exact ((hP.comp hF).mul (Complex.reCLM.contDiff.comp hd)).add
    ((hQ.comp hF).mul (Complex.imCLM.contDiff.comp hd))
lemma pulledPlanarForm_fderiv {P Q : ℂ → ℝ} {F : (ℝ × ℝ) → ℂ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hF : ContDiff ℝ ∞ F)
    (x v w : ℝ × ℝ) :
    (fderiv ℝ (pulledPlanarForm P Q F v) x) w =
      (fderiv ℝ P (F x)) ((fderiv ℝ F x) w) * ((fderiv ℝ F x) v).re +
      P (F x) * (((fderiv ℝ (fderiv ℝ F) x) w) v).re +
      ((fderiv ℝ Q (F x)) ((fderiv ℝ F x) w) * ((fderiv ℝ F x) v).im +
      Q (F x) * (((fderiv ℝ (fderiv ℝ F) x) w) v).im) := by
  have hFd : DifferentiableAt ℝ F x := hF.differentiable (by simp) x
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.contDiffAt.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).differentiableAt (by norm_num)
  have hv := hDF.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hpr := (hP.differentiable (by simp) (F x)).hasFDerivAt.comp x hFd.hasFDerivAt
  have hqr := (hQ.differentiable (by simp) (F x)).hasFDerivAt.comp x hFd.hasFDerivAt
  have hre := Complex.reCLM.hasFDerivAt.comp x hv
  have him := Complex.imCLM.hasFDerivAt.comp x hv
  have hh := (hpr.mul hre).add (hqr.mul him)
  change HasFDerivAt (fun y => P (F y) * ((fderiv ℝ F y) v).re +
    Q (F y) * ((fderiv ℝ F y) v).im) _ x at hh
  change (fderiv ℝ (fun y => P (F y) * ((fderiv ℝ F y) v).re +
    Q (F y) * ((fderiv ℝ F y) v).im) x) w = _
  rw [hh.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,_root_.zero_apply,Function.comp_apply,
    ContinuousLinearMap.flip_apply,map_zero,zero_add,
    Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]
  ring
lemma pulledPlanarForm_curl {P Q : ℂ → ℝ} {F : (ℝ × ℝ) → ℂ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hF : ContDiff ℝ ∞ F)
    (x : ℝ × ℝ) :
    (fderiv ℝ (pulledPlanarForm P Q F (0,1)) x) (1,0) -
      (fderiv ℝ (pulledPlanarForm P Q F (1,0)) x) (0,1) =
      ((((fderiv ℝ F x) (1,0)).re * ((fderiv ℝ F x) (0,1)).im -
        ((fderiv ℝ F x) (1,0)).im * ((fderiv ℝ F x) (0,1)).re) *
        ((fderiv ℝ Q (F x)) 1 - (fderiv ℝ P (F x)) Complex.I)) := by
  rw [pulledPlanarForm_fderiv hP hQ hF,pulledPlanarForm_fderiv hP hQ hF]
  have hsym := (hF.contDiffAt (x := x)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) (1,0) (0,1)
  rw [hsym]
  rw [complexCovector_apply (fderiv ℝ P (F x)) ((fderiv ℝ F x) (1,0)),
    complexCovector_apply (fderiv ℝ P (F x)) ((fderiv ℝ F x) (0,1)),
    complexCovector_apply (fderiv ℝ Q (F x)) ((fderiv ℝ F x) (1,0)),
    complexCovector_apply (fderiv ℝ Q (F x)) ((fderiv ℝ F x) (0,1))]
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
def curveNormalStrip (γ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  γ p.1 + p.2 • (Complex.I * deriv γ p.1)
lemma curveNormalStrip_contDiff {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (curveNormalStrip γ) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
  exact (hγ.comp contDiff_fst).add
    (contDiff_snd.smul (contDiff_const.mul (hd.comp contDiff_fst)))
lemma curveNormalStrip_fderiv {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (t : ℝ) (v : ℝ × ℝ) :
    (fderiv ℝ (curveNormalStrip γ) (t,0)) v =
      v.1 • deriv γ t + v.2 • (Complex.I * deriv γ t) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t,0) :=
    hasFDerivAt_fst
  have hγd : HasFDerivAt γ
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv γ t)) t :=
    (hγ.differentiable (by simp) t).hasDerivAt
  have h1 := hγd.comp (t,(0 : ℝ)) hfst
  have hN : DifferentiableAt ℝ (fun p : ℝ × ℝ => Complex.I * deriv γ p.1) (t,0) :=
    (contDiff_const.mul (hd.comp contDiff_fst)).differentiable (by simp) (t,0)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (t,0))).smul hN.hasFDerivAt
  have h := h1.add h2
  change HasFDerivAt (curveNormalStrip γ) _ (t,0) at h
  rw [h.fderiv]
  simp
lemma curveNormalStrip_jacobian {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    ((fderiv ℝ (curveNormalStrip γ) (t,0)) (1,0)).re *
        ((fderiv ℝ (curveNormalStrip γ) (t,0)) (0,1)).im -
      ((fderiv ℝ (curveNormalStrip γ) (t,0)) (1,0)).im *
        ((fderiv ℝ (curveNormalStrip γ) (t,0)) (0,1)).re = ‖deriv γ t‖ ^ 2 := by
  simp only [curveNormalStrip_fderiv hγ,one_smul,zero_smul,add_zero,zero_add,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_sub]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Function
noncomputable section
namespace S_arxiv_2603_15098
def complexTangentFrame (k : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight k +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I * k)
lemma complexTangentFrame_apply (k : ℂ) (v : ℝ × ℝ) :
    complexTangentFrame k v = v.1 • k + v.2 • (Complex.I * k) := rfl
lemma complexTangentFrame_eq_mul (k : ℂ) (v : ℝ × ℝ) :
    complexTangentFrame k v = Complex.equivRealProdCLM.symm v * k := by
  rw [complexTangentFrame_apply,Complex.equivRealProdCLM_symm_apply]
  simp only [Complex.real_smul]
  ring
lemma complexTangentFrame_bijective {k : ℂ} (hk : k ≠ 0) :
    Bijective (complexTangentFrame k) := by
  constructor
  · intro v w he
    rw [complexTangentFrame_eq_mul,complexTangentFrame_eq_mul] at he
    exact Complex.equivRealProdCLM.symm.injective (mul_right_cancel₀ hk he)
  · intro w
    refine ⟨Complex.equivRealProdCLM (w/k),?_⟩
    rw [complexTangentFrame_eq_mul,ContinuousLinearEquiv.symm_apply_apply,div_mul_cancel₀ _ hk]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma exists_regular_curve_normal_chart {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (t : ℝ) (ht : deriv γ t ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
      (t,0) ∈ e.source ∧ (∀ p, e p = curveNormalStrip γ p) ∧
      ContDiff ℝ ∞ e ∧ ContDiffAt ℝ ∞ e.symm (γ t) := by
  let L : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofBijective (complexTangentFrame (deriv γ t))
      (LinearMap.ker_eq_bot.mpr (complexTangentFrame_bijective ht).1)
      (LinearMap.range_eq_top.mpr (complexTangentFrame_bijective ht).2)
  have hc := curveNormalStrip_contDiff hγ
  have hdf : fderiv ℝ (curveNormalStrip γ) (t,0) = (L : (ℝ × ℝ) →L[ℝ] ℂ) := by
    apply ContinuousLinearMap.ext
    intro v
    exact curveNormalStrip_fderiv hγ t v
  have hd : HasFDerivAt (curveNormalStrip γ) (L : (ℝ × ℝ) →L[ℝ] ℂ) (t,0) := by
    rw [← hdf]
    exact (hc.differentiable (by simp) (t,0)).hasFDerivAt
  let e := hc.contDiffAt.toOpenPartialHomeomorph (curveNormalStrip γ) hd (by simp)
  have he : ∀ p, e p = curveNormalStrip γ p := fun _ => rfl
  have hp : (t,0) ∈ e.source := hc.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  refine ⟨e,hp,he,hc,?_⟩
  have hval : e (t,0) = γ t := by simp [he,curveNormalStrip]
  rw [← hval]
  apply e.contDiffAt_symm (e.map_source hp) (f₀' := L)
  · change HasFDerivAt (curveNormalStrip γ) _ (e.symm (e (t,0)))
    rw [e.left_inv hp]
    exact hd
  · change ContDiffAt ℝ ∞ (curveNormalStrip γ) (e.symm (e (t,0)))
    rw [e.left_inv hp]
    exact hc.contDiffAt
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma RegularJordanParametrization.fract_value
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (s : ℝ) :
    γ (Int.fract s) = γ s := by
  simpa only [Int.fract,mul_one] using hγ.periodic.sub_int_mul_eq (x := s) ⌊s⌋
lemma RegularJordanParametrization.eq_iff_fract
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (s t : ℝ) :
    γ s = γ t ↔ Int.fract s = Int.fract t := by
  constructor
  · intro h
    exact hγ.injective ⟨Int.fract_nonneg s,Int.fract_lt_one s⟩
      ⟨Int.fract_nonneg t,Int.fract_lt_one t⟩
      ((hγ.fract_value s).trans (h.trans (hγ.fract_value t).symm))
  · intro h
    rw [← hγ.fract_value s,← hγ.fract_value t,h]
lemma RegularJordanParametrization.eq_of_eq_short
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ)
    {s t : ℝ} (h : γ s = γ t) (hlo : -1 < s-t) (hhi : s-t < 1) : s = t := by
  obtain ⟨n,hn⟩ := Int.fract_eq_fract.mp ((hγ.eq_iff_fract s t).mp h)
  have hnlo : (-1 : ℤ) < n := by exact_mod_cast (hn ▸ hlo)
  have hnhi : n < (1 : ℤ) := by exact_mod_cast (hn ▸ hhi)
  have hn0 : n = 0 := by omega
  rw [hn0,Int.cast_zero] at hn
  exact sub_eq_zero.mp hn
lemma RegularJordanParametrization.centered_representative
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (s t : ℝ) :
    ∃ u ∈ Icc (t-1/2) (t+1/2), γ u = γ s := by
  let u := s - (⌊s-t+1/2⌋ : ℤ)
  have he : u = t + Int.fract (s-t+1/2) - 1/2 := by dsimp only [u,Int.fract]; ring
  refine ⟨u,?_,?_⟩
  · rw [he]
    exact ⟨by linarith [Int.fract_nonneg (s-t+1/2)],by linarith [Int.fract_lt_one (s-t+1/2)]⟩
  · simpa only [u,mul_one] using hγ.periodic.sub_int_mul_eq (x := s) ⌊s-t+1/2⌋
lemma RegularJordanParametrization.local_parameter_isolation
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ s : ℝ, dist (γ s) (γ t) < ε →
      ∃ u ∈ Ioo (t-δ) (t+δ), γ u = γ s := by
  let K := Icc (t-1/2) (t+1/2) \ Ioo (t-δ) (t+δ)
  have hK : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  have him : IsClosed (γ '' K) := (hK.image hγ.smooth.continuous).isClosed
  have hnot : γ t ∉ γ '' K := by
    rintro ⟨s,hs,he⟩
    have hst : s = t := hγ.eq_of_eq_short he
      (by linarith [hs.1.1]) (by linarith [hs.1.2])
    exact hs.2 (hst ▸ ⟨by linarith,by linarith⟩)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp him.isOpen_compl (γ t) hnot
  refine ⟨ε,hε,?_⟩
  intro s hs
  obtain ⟨u,hu,he⟩ := hγ.centered_representative s t
  refine ⟨u,?_,he⟩
  by_contra hout
  exact hball hs ⟨u,⟨hu,hout⟩,he⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma exists_regular_jordan_boundary_chart
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (t : ℝ) :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (U : Set ℂ),
      (t,0) ∈ e.source ∧ (∀ p, e p = curveNormalStrip γ p) ∧
      ContDiff ℝ ∞ e ∧ ContDiffAt ℝ ∞ e.symm (γ t) ∧
      IsOpen U ∧ γ t ∈ U ∧ U ⊆ e.target ∧
      (∀ z ∈ U, z ∈ frontier (jordanInterior H) ↔ (e.symm z).2 = 0) := by
  obtain ⟨e,ht,he,hs,his⟩ := exists_regular_curve_normal_chart hγ.smooth t (hγ.regular t)
  have hopen : IsOpen {s : ℝ | (s,0) ∈ e.source} :=
    e.open_source.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨δ,hδ,hδs⟩ := Metric.isOpen_iff.mp hopen t ht
  obtain ⟨ε,hε,hiso⟩ := hγ.local_parameter_isolation t hδ
  let U := ball (γ t) ε ∩ e.target
  have hval : e (t,0) = γ t := by simp [he,curveNormalStrip]
  refine ⟨e,U,ht,he,hs,his,isOpen_ball.inter e.open_target,
    ⟨mem_ball_self hε,hval ▸ e.map_source ht⟩,inter_subset_right,?_⟩
  intro z hz
  constructor
  · intro hzf
    obtain ⟨s,_,hes⟩ := hγ.boundary.symm ▸ hzf
    have hdist : dist (γ s) (γ t) < ε := hes.symm ▸ hz.1
    obtain ⟨u,hu,hue⟩ := hiso s hdist
    have huS : (u,0) ∈ e.source := hδs (by
      rw [mem_ball,Real.dist_eq]
      exact abs_sub_lt_iff.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩)
    have hue' : e (u,0) = z := by simpa [he,curveNormalStrip] using hue.trans hes
    have hinv := e.left_inv huS
    rw [hue'] at hinv
    exact congrArg Prod.snd hinv
  · intro hz0
    have hinv := e.right_inv hz.2
    have hpair : e.symm z = ((e.symm z).1,0) := Prod.ext rfl hz0
    rw [hpair,he] at hinv
    have hzγ : γ (e.symm z).1 = z := by
      simpa only [curveNormalStrip,zero_smul,add_zero] using hinv
    rw [← hzγ]
    exact hγ.mem_frontier _
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma connected_disjoint_jordan_boundary {S : Set ℂ} (hS : IsPreconnected S)
    (H : ℂ ≃ₜ ℂ) (hd : Disjoint S (frontier (jordanInterior H))) :
    S ⊆ jordanInterior H ∨ S ⊆ (closure (jordanInterior H))ᶜ := by
  apply hS.subset_or_subset (jordanInterior_isOpen H) isClosed_closure.isOpen_compl
  · exact Set.disjoint_left.mpr (fun z hz hz' => hz' (subset_closure hz))
  · intro z hz
    by_cases hzin : z ∈ jordanInterior H
    · exact Or.inl hzin
    · right
      intro hzc
      apply Set.disjoint_left.mp hd hz
      rw [frontier, (jordanInterior_isOpen H).interior_eq]
      exact ⟨hzc, hzin⟩
lemma jordan_local_sides (H : ℂ ≃ₜ ℂ) {N S T : Set ℂ} {x : ℂ}
    (hN : IsOpen N) (hxN : x ∈ N) (hx : x ∈ frontier (jordanInterior H))
    (hS : IsPreconnected S) (hT : IsPreconnected T)
    (hSf : Disjoint S (frontier (jordanInterior H)))
    (hTf : Disjoint T (frontier (jordanInterior H)))
    (hcover : N ⊆ closure (S ∪ T)) :
    (S ⊆ jordanInterior H ∧ T ⊆ (closure (jordanInterior H))ᶜ) ∨
      (T ⊆ jordanInterior H ∧ S ⊆ (closure (jordanInterior H))ᶜ) := by
  have hxin : x ∉ jordanInterior H := by
    intro hi
    exact hx.2 ((jordanInterior_isOpen H).interior_eq.symm ▸ hi)
  rcases connected_disjoint_jordan_boundary hS H hSf with hSi | hSo <;>
    rcases connected_disjoint_jordan_boundary hT H hTf with hTi | hTo
  · have hc : N ⊆ closure (jordanInterior H) :=
      hcover.trans (closure_mono (union_subset hSi hTi))
    have hi : x ∈ interior (closure (jordanInterior H)) :=
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hN.mem_nhds hxN) hc)
    rw [interior_closure_jordanInterior] at hi
    exact (hxin hi).elim
  · exact Or.inl ⟨hSi, hTo⟩
  · exact Or.inr ⟨hTi, hSo⟩
  · have hc : N ⊆ (jordanInterior H)ᶜ := by
      have hh := hcover.trans (closure_mono (union_subset hSo hTo))
      simpa only [closure_compl, interior_closure_jordanInterior] using hh
    obtain ⟨y, hyN, hyJ⟩ := mem_closure_iff.1 hx.1 N hN hxN
    exact (hc hyN hyJ).elim
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma normal_chart_jordan_sides (H : ℂ ≃ₜ ℂ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (U : Set ℂ)
    (hstraight : ∀ z ∈ U, z ∈ frontier (jordanInterior H) ↔ (e.symm z).2 = 0)
    (t r : ℝ) (hr : 0 < r)
    (hbox : Ioo (t-r) (t+r) ×ˢ Ioo (-r) r ⊆ e.source)
    (hBU : e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) ⊆ U)
    (ht : e (t,0) ∈ frontier (jordanInterior H)) :
    (e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ jordanInterior H ∧
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ (closure (jordanInterior H))ᶜ) ∨
    (e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ jordanInterior H ∧
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ (closure (jordanInterior H))ᶜ) := by
  let B := Ioo (t-r) (t+r) ×ˢ Ioo (-r) r
  let P := Ioo (t-r) (t+r) ×ˢ Ioo 0 r
  let M := Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0
  have hPB : P ⊆ B := fun q hq => ⟨hq.1,⟨by linarith [hq.2.1],hq.2.2⟩⟩
  have hMB : M ⊆ B := fun q hq => ⟨hq.1,⟨hq.2.1,by linarith [hq.2.2]⟩⟩
  have hN : IsOpen (e '' B) :=
    e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hbox
  have hP : IsPreconnected (e '' P) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image e
      (e.continuousOn.mono (hPB.trans hbox))
  have hM : IsPreconnected (e '' M) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image e
      (e.continuousOn.mono (hMB.trans hbox))
  have hPf : Disjoint (e '' P) (frontier (jordanInterior H)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,hq,rfl⟩ hf
    have he := (hstraight (e q) (hBU ⟨q,hPB hq,rfl⟩)).mp hf
    rw [e.left_inv (hbox (hPB hq))] at he
    linarith [hq.2.1]
  have hMf : Disjoint (e '' M) (frontier (jordanInterior H)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,hq,rfl⟩ hf
    have he := (hstraight (e q) (hBU ⟨q,hMB hq,rfl⟩)).mp hf
    rw [e.left_inv (hbox (hMB hq))] at he
    linarith [hq.2.2]
  have hcover : e '' B ⊆ closure ((e '' P) ∪ (e '' M)) := by
    rintro _ ⟨q,hq,rfl⟩
    have hc := e.continuousOn.continuousAt (e.open_source.mem_nhds (hbox hq))
    rcases le_total 0 q.2 with hpos | hneg
    · apply closure_mono subset_union_left
      apply mem_closure_image hc
      change q ∈ closure (Ioo (t-r) (t+r) ×ˢ Ioo 0 r)
      rw [closure_prod_eq,closure_Ioo (by linarith : t-r ≠ t+r),
        closure_Ioo (by linarith : (0 : ℝ) ≠ r)]
      exact ⟨⟨hq.1.1.le,hq.1.2.le⟩,⟨hpos,hq.2.2.le⟩⟩
    · apply closure_mono subset_union_right
      apply mem_closure_image hc
      change q ∈ closure (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0)
      rw [closure_prod_eq,closure_Ioo (by linarith : t-r ≠ t+r),
        closure_Ioo (by linarith : -r ≠ (0 : ℝ))]
      exact ⟨⟨hq.1.1.le,hq.1.2.le⟩,⟨hq.2.1.le,hneg⟩⟩
  apply jordan_local_sides H hN _ ht hP hM hPf hMf hcover
  exact ⟨(t,0),⟨⟨by linarith,by linarith⟩,⟨by linarith,hr⟩⟩,rfl⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma exists_openPartialHomeomorph_box
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) {x : ℂ} (hx : x ∈ e.source)
    {U : Set ℂ} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ r > 0, Ioo ((e x).1-r) ((e x).1+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r) ⊆
      e.target ∩ e.symm ⁻¹' U := by
  have hW := e.isOpen_inter_preimage_symm hU
  have hxW : e x ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source hx, by simpa only [mem_preimage, e.left_inv hx] using hxU⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW _ hxW
  refine ⟨r, hr, ?_⟩
  intro q hq
  apply hsub
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
def NormalSidePattern (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (t r : ℝ) (positive : Bool) : Prop :=
  ∀ s ∈ Ioo (t-r) (t+r), ∀ ρ ∈ Ioo (0 : ℝ) r,
    if positive then
      curveNormalStrip γ (s,ρ) ∈ jordanInterior H ∧
        curveNormalStrip γ (s,-ρ) ∈ (closure (jordanInterior H))ᶜ
    else
      curveNormalStrip γ (s,-ρ) ∈ jordanInterior H ∧
        curveNormalStrip γ (s,ρ) ∈ (closure (jordanInterior H))ᶜ
lemma exists_local_normal_side_pattern
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (t : ℝ) :
    ∃ r > 0, NormalSidePattern H γ t r true ∨ NormalSidePattern H γ t r false := by
  obtain ⟨e,U,ht,he,_,_,hU,htU,hUt,hstraight⟩ := exists_regular_jordan_boundary_chart hγ t
  have hval : e (t,0) = γ t := by simp [he,curveNormalStrip]
  have htE : γ t ∈ e.target := hval ▸ e.map_source ht
  obtain ⟨r,hr,hbox⟩ := exists_openPartialHomeomorph_box e.symm htE hU htU
  have heinv : e.symm (γ t) = (t,0) := by rw [← hval,e.left_inv ht]
  rw [heinv] at hbox
  simp only [zero_sub,zero_add,
    OpenPartialHomeomorph.symm_target,OpenPartialHomeomorph.symm_symm] at hbox
  have hB : Ioo (t-r) (t+r) ×ˢ Ioo (-r) r ⊆ e.source := hbox.trans inter_subset_left
  have hBU : e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hbox hp).2
  have hside := normal_chart_jordan_sides H e U hstraight t r hr hB hBU
    (hval.symm ▸ hγ.mem_frontier t)
  refine ⟨r,hr,?_⟩
  rcases hside with h | h
  · left
    intro s hs ρ hρ
    exact ⟨he (s,ρ) ▸ h.1 ⟨(s,ρ),⟨hs,hρ⟩,rfl⟩,
      he (s,-ρ) ▸ h.2 ⟨(s,-ρ),⟨hs,by constructor <;> linarith [hρ.1,hρ.2]⟩,rfl⟩⟩
  · right
    intro s hs ρ hρ
    exact ⟨he (s,-ρ) ▸ h.1 ⟨(s,-ρ),⟨hs,by constructor <;> linarith [hρ.1,hρ.2]⟩,rfl⟩,
      he (s,ρ) ▸ h.2 ⟨(s,ρ),⟨hs,hρ⟩,rfl⟩⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric Filter
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma regular_jordan_global_normal_side
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) :
    ∃ positive : Bool, ∀ t : ℝ, ∃ r > 0, ∀ ρ ∈ Ioo (0 : ℝ) r,
      if positive then
        curveNormalStrip γ (t,ρ) ∈ jordanInterior H ∧
          curveNormalStrip γ (t,-ρ) ∈ (closure (jordanInterior H))ᶜ
      else
        curveNormalStrip γ (t,-ρ) ∈ jordanInterior H ∧
          curveNormalStrip γ (t,ρ) ∈ (closure (jordanInterior H))ᶜ := by
  let S : Bool → Set ℝ := fun b => {x | ∃ t r, 0 < r ∧
    NormalSidePattern H γ t r b ∧ x ∈ Ioo (t-r) (t+r)}
  have ho (b : Bool) : IsOpen (S b) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨t,r,hr,hp,hx⟩
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx)
      (fun y hy => ⟨t,r,hr,hp,hy⟩)
  have hd : Disjoint (S true) (S false) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨t,r,hr,hp,hx⟩ ⟨u,s,hs,hn,hy⟩
    obtain ⟨ρ,hρ0,hρ⟩ := exists_between (lt_min hr hs)
    have hρr : ρ < r := hρ.trans_le (min_le_left _ _)
    have hρs : ρ < s := hρ.trans_le (min_le_right _ _)
    have hi : curveNormalStrip γ (x,ρ) ∈ jordanInterior H := (hp x hx ρ ⟨hρ0,hρr⟩).1
    have he : curveNormalStrip γ (x,ρ) ∈ (closure (jordanInterior H))ᶜ :=
      (hn x hy ρ ⟨hρ0,hρs⟩).2
    exact he (subset_closure hi)
  have hc : (univ : Set ℝ) ⊆ S true ∪ S false := by
    intro t _
    obtain ⟨r,hr,hp | hn⟩ := exists_local_normal_side_pattern hγ t
    · exact Or.inl ⟨t,r,hr,hp,by constructor <;> linarith⟩
    · exact Or.inr ⟨t,r,hr,hn,by constructor <;> linarith⟩
  have hall : (univ : Set ℝ) ⊆ S true ∨ (univ : Set ℝ) ⊆ S false :=
    isPreconnected_univ.subset_or_subset (ho true) (ho false) hd hc
  have hfinish (b : Bool) (hb : (univ : Set ℝ) ⊆ S b) :
      ∀ t : ℝ, ∃ r > 0, ∀ ρ ∈ Ioo (0 : ℝ) r,
        if b then
          curveNormalStrip γ (t,ρ) ∈ jordanInterior H ∧
            curveNormalStrip γ (t,-ρ) ∈ (closure (jordanInterior H))ᶜ
        else
          curveNormalStrip γ (t,-ρ) ∈ jordanInterior H ∧
            curveNormalStrip γ (t,ρ) ∈ (closure (jordanInterior H))ᶜ := by
    intro t
    obtain ⟨u,r,hr,hp,ht⟩ := hb (mem_univ t)
    exact ⟨r,hr,hp t ht⟩
  rcases hall with h | h
  · exact ⟨true,hfinish true h⟩
  · exact ⟨false,hfinish false h⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
noncomputable section
namespace S_arxiv_2603_15098
lemma complex_real_det_columns (B : ℂ →L[ℝ] ℂ) :
    B.det = (B 1).re * (B Complex.I).im - (B Complex.I).re * (B 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    ContinuousLinearMap.coe_coe, Matrix.cons_val_zero, Matrix.cons_val_one]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def planarMapJacobian (A : (ℝ × ℝ) →L[ℝ] ℂ) : ℝ :=
  (A (1,0)).re * (A (0,1)).im - (A (1,0)).im * (A (0,1)).re
lemma planarMapJacobian_det (A : (ℝ × ℝ) →L[ℝ] ℂ) :
    (A.comp (Complex.equivRealProdCLM : ℂ →L[ℝ] (ℝ × ℝ))).det =
      planarMapJacobian A := by
  rw [complex_real_det_columns]
  change (A (1,0)).re * (A (0,1)).im - (A (0,1)).re * (A (1,0)).im = _
  unfold planarMapJacobian
  ring
lemma integral_image_planarMap {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {F : (ℝ × ℝ) → ℂ} {A : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ℂ)}
    (hF : ∀ p ∈ S, HasFDerivAt F (A p) p) (hi : InjOn F S) (q : ℂ → ℝ) :
    (∫ z in F '' S, q z) =
      ∫ p in S, |planarMapJacobian (A p)| * q (F p) := by
  let e := Complex.equivRealProdCLM
  let T : Set ℂ := e ⁻¹' S
  let G : ℂ → ℂ := F ∘ e
  have hT : MeasurableSet T := hS.preimage e.continuous.measurable
  have hG : ∀ z ∈ T, HasFDerivWithinAt G ((A (e z)).comp (e : ℂ →L[ℝ] (ℝ × ℝ))) T z := by
    intro z hz
    exact ((hF (e z) hz).comp z e.hasFDerivAt).hasFDerivWithinAt
  have hiG : InjOn G T := by
    intro x hx y hy h
    exact e.injective (hi hx hy h)
  have himage : G '' T = F '' S := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨e x,hx,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨e.symm p,by simpa [T] using hp,by simp [G]⟩
  have hc := integral_image_eq_integral_abs_det_fderiv_smul volume hT hG hiG q
  rw [himage] at hc
  dsimp only [e] at hc
  simp only [planarMapJacobian_det,smul_eq_mul] at hc
  have he := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p => |planarMapJacobian (A p)| * q (F p)) S
  exact hc.trans he
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma continuous_planarMapJacobian {F : (ℝ × ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) :
    Continuous (fun p => planarMapJacobian (fderiv ℝ F p)) := by
  have hd := hF.continuous_fderiv (by simp)
  have h1 := hd.clm_apply (continuous_const (y := (1,0)))
  have h2 := hd.clm_apply (continuous_const (y := (0,1)))
  exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_im.comp h2)).sub
    ((Complex.continuous_im.comp h1).mul (Complex.continuous_re.comp h2))
set_option maxHeartbeats 480000 in
lemma exists_regular_jordan_normal_box
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (t : ℝ) :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (r : ℝ), 0 < r ∧ r < 1/4 ∧
      (∀ p, e p = curveNormalStrip γ p) ∧ ContDiff ℝ ∞ e ∧
      Icc (t-r,-r) (t+r,r) ⊆ e.source ∧
      (∀ p ∈ Icc (t-r,-r) (t+r,r),
        e p ∈ frontier (jordanInterior H) ↔ p.2 = 0) ∧
      (∀ p ∈ Icc (t-r,-r) (t+r,r), 0 < planarMapJacobian (fderiv ℝ e p)) := by
  obtain ⟨e,U,ht,he,hs,_,hU,htU,_,hstraight⟩ :=
    exists_regular_jordan_boundary_chart hγ t
  have hval : e (t,0) = γ t := by simp [he,curveNormalStrip]
  have hj : 0 < planarMapJacobian (fderiv ℝ e (t,0)) := by
    have hfe : (e : (ℝ × ℝ) → ℂ) = curveNormalStrip γ := funext he
    rw [hfe]
    change 0 < _
    rw [show planarMapJacobian (fderiv ℝ (curveNormalStrip γ) (t,0)) =
      ‖deriv γ t‖^2 from curveNormalStrip_jacobian hγ.smooth t]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hγ.regular t))
  let V := (e.source ∩ e ⁻¹' U) ∩ {p | 0 < planarMapJacobian (fderiv ℝ e p)}
  have hV : IsOpen V := (e.open_source.inter (hU.preimage hs.continuous)).inter
    (isOpen_lt continuous_const (continuous_planarMapJacobian hs))
  have htV : (t,0) ∈ V := ⟨⟨ht,by simpa [hval] using htU⟩,hj⟩
  obtain ⟨δ,hδ,hδV⟩ := Metric.isOpen_iff.mp hV (t,0) htV
  let r : ℝ := min (δ/2) (1/8)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hsub : Icc (t-r,-r) (t+r,r) ⊆ V := by
    intro p hp
    apply hδV
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero]
    have h1 : |p.1-t| ≤ r := abs_le.mpr ⟨by linarith [hp.1.1],by linarith [hp.2.1]⟩
    have h2 : |p.2| ≤ r := abs_le.mpr ⟨hp.1.2,hp.2.2⟩
    exact ⟨h1.trans_lt hrδ,h2.trans_lt hrδ⟩
  refine ⟨e,r,hr,(min_le_right _ _).trans_lt (by norm_num),he,hs,
    fun p hp => (hsub hp).1.1,?_,fun p hp => (hsub hp).2⟩
  intro p hp
  have h := hstraight (e p) (hsub hp).1.2
  rwa [e.left_inv (hsub hp).1.1] at h
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma periodic_deriv_of_periodic {γ : ℝ → ℂ} {T : ℝ} (hγ : Periodic γ T) :
    Periodic (deriv γ) T := by
  intro t
  rw [← deriv_comp_add_const]
  have h : (fun s => γ (s+T)) = γ := funext hγ
  rw [h]
lemma planarFormIntegrand_continuous {γ : ℝ → ℂ} {P Q : ℂ → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hP : Continuous P) (hQ : Continuous Q) :
    Continuous (fun t => P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im) := by
  have hd := (contDiff_infty_iff_deriv.mp hγ).2.continuous
  exact ((hP.comp hγ.continuous).mul (Complex.continuous_re.comp hd)).add
    ((hQ.comp hγ.continuous).mul (Complex.continuous_im.comp hd))
lemma planarFormIntegral_eq_shifted {γ : ℝ → ℂ} (hγ : Periodic γ 1)
    (P Q : ℂ → ℝ) (t : ℝ) :
    planarFormIntegral P Q γ =
      ∫ s in (t-1/2)..(t+1/2),
        P (γ s) * (deriv γ s).re + Q (γ s) * (deriv γ s).im := by
  have hd := periodic_deriv_of_periodic hγ
  have hp : Periodic (fun s => P (γ s) * (deriv γ s).re +
      Q (γ s) * (deriv γ s).im) 1 := by
    intro s
    dsimp only
    rw [hγ s,hd s]
  have h := hp.intervalIntegral_add_eq 0 (t-1/2)
  simpa only [planarFormIntegral,zero_add,show t-1/2+1 = t+1/2 by ring] using h
lemma normal_box_parameter_mem {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ) (hr : r < 1/4)
    (he : ∀ p, e p = curveNormalStrip γ p)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    {s : ℝ} (hs : s ∈ Icc (t-1/2) (t+1/2))
    (hmem : γ s ∈ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r)) :
    s ∈ Ioo (t-r) (t+r) := by
  obtain ⟨p,hp,hep⟩ := hmem
  have hpK : p ∈ Icc (t-r,-r) (t+r,r) :=
    ⟨⟨hp.1.1.le,hp.2.1.le⟩,⟨hp.1.2.le,hp.2.2.le⟩⟩
  have hp0 : p.2 = 0 := (hf p hpK).mp (hep.symm ▸ hγ.mem_frontier s)
  have hps : γ p.1 = γ s := by simpa only [he,curveNormalStrip,hp0,zero_smul,add_zero] using hep
  have hst : p.1 = s := hγ.eq_of_eq_short hps
    (by linarith [hp.1.1,hs.2]) (by linarith [hp.1.2,hs.1])
  exact hst ▸ hp.1
set_option maxHeartbeats 480000 in
lemma planarFormIntegral_localized {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ) (hr : 0 < r) (hrsmall : r < 1/4)
    (he : ∀ p, e p = curveNormalStrip γ p)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    {P Q : ℂ → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    (hzero : ∀ z ∉ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r), P z = 0 ∧ Q z = 0) :
    planarFormIntegral P Q γ =
      ∫ s in (t-r)..(t+r), P (γ s) * (deriv γ s).re + Q (γ s) * (deriv γ s).im := by
  let f := fun s => P (γ s) * (deriv γ s).re + Q (γ s) * (deriv γ s).im
  have hc : Continuous f := planarFormIntegrand_continuous hγ.smooth hP hQ
  have hz (s : ℝ) (hs : s ∈ Icc (t-1/2) (t+1/2))
      (hout : s ∉ Ioo (t-r) (t+r)) : f s = 0 := by
    have hn : γ s ∉ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) :=
      fun h => hout (normal_box_parameter_mem hγ e t r hrsmall he hf hs h)
    simp only [f,(hzero _ hn).1,(hzero _ hn).2,zero_mul,zero_add]
  have hl : (∫ s in (t-1/2)..(t-r), f s) = 0 := by
    calc
      _ = ∫ _s in (t-1/2)..(t-r), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (by linarith : t-1/2 ≤ t-r)] at hs
        exact hz s ⟨hs.1,by linarith [hs.2]⟩ (fun h => (not_lt_of_ge hs.2) h.1)
      _ = 0 := by simp
  have hu : (∫ s in (t+r)..(t+1/2), f s) = 0 := by
    calc
      _ = ∫ _s in (t+r)..(t+1/2), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (by linarith : t+r ≤ t+1/2)] at hs
        exact hz s ⟨by linarith [hs.1],hs.2⟩ (fun h => (not_lt_of_ge hs.1) h.2)
      _ = 0 := by simp
  rw [planarFormIntegral_eq_shifted hγ.periodic P Q t]
  change (∫ s in (t-1/2)..(t+1/2), f s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (t-1/2) (t-r)) (hc.intervalIntegrable (t-r) (t+1/2)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (t-r) (t+r)) (hc.intervalIntegrable (t+r) (t+1/2)),hl,hu]
  simp only [zero_add,add_zero]
  rfl
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma normal_box_boundary_not_image
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ)
    (hK : Icc (t-r,-r) (t+r,r) ⊆ e.source)
    {p : ℝ × ℝ} (hp : p ∈ Icc (t-r,-r) (t+r,r))
    (hedge : p.1 = t-r ∨ p.1 = t+r ∨ p.2 = -r ∨ p.2 = r) :
    e p ∉ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) := by
  rintro ⟨q,hq,heq⟩
  have hqK : q ∈ Icc (t-r,-r) (t+r,r) :=
    ⟨⟨hq.1.1.le,hq.2.1.le⟩,⟨hq.1.2.le,hq.2.2.le⟩⟩
  have heqp : q = p := e.injOn (hK hqK) (hK hp) heq
  subst q
  rcases hedge with h | h | h | h
  · exact (ne_of_gt hq.1.1) h
  · exact (ne_of_lt hq.1.2) h
  · exact (ne_of_gt hq.2.1) h
  · exact (ne_of_lt hq.2.2) h
lemma normal_box_jordan_sides (H : ℂ ≃ₜ ℂ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ) (hr : 0 < r)
    (hK : Icc (t-r,-r) (t+r,r) ⊆ e.source)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0) :
    (e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ jordanInterior H ∧
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ (closure (jordanInterior H))ᶜ) ∨
    (e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ jordanInterior H ∧
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ (closure (jordanInterior H))ᶜ) := by
  have hB : Ioo (t-r) (t+r) ×ˢ Ioo (-r) r ⊆ Icc (t-r,-r) (t+r,r) := by
    rintro p ⟨hp,hq⟩
    exact ⟨⟨hp.1.le,hq.1.le⟩,⟨hp.2.le,hq.2.le⟩⟩
  apply normal_chart_jordan_sides H e (e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r))
    ?_ t r hr (hB.trans hK) (subset_refl _) ?_
  · rintro z ⟨p,hp,rfl⟩
    rw [e.left_inv (hK (hB hp))]
    exact hf p (hB hp)
  · exact (hf (t,0) ⟨⟨by linarith,by linarith⟩,⟨by linarith,hr.le⟩⟩).mpr rfl
lemma normal_box_upper_inter (H : ℂ ≃ₜ ℂ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    (hp : e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ jordanInterior H)
    (hn : e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ (closure (jordanInterior H))ᶜ) :
    jordanInterior H ∩ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) =
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) := by
  ext z
  constructor
  · rintro ⟨hz,⟨p,hpB,rfl⟩⟩
    have hpos : 0 < p.2 := by
      by_contra h
      rcases lt_or_eq_of_le (not_lt.mp h) with hneg | hzero
      · exact hn ⟨p,⟨hpB.1,⟨hpB.2.1,hneg⟩⟩,rfl⟩ (subset_closure hz)
      · have hfront := (hf p ⟨⟨hpB.1.1.le,hpB.2.1.le⟩,
            ⟨hpB.1.2.le,hpB.2.2.le⟩⟩).mpr hzero
        exact hfront.2 ((jordanInterior_isOpen H).interior_eq.symm ▸ hz)
    exact ⟨p,⟨hpB.1,⟨hpos,hpB.2.2⟩⟩,rfl⟩
  · rintro ⟨p,hpP,rfl⟩
    exact ⟨hp ⟨p,hpP,rfl⟩,p,⟨hpP.1,⟨by linarith [hpP.2.1,hpP.2.2],hpP.2.2⟩⟩,rfl⟩
lemma normal_box_lower_inter (H : ℂ ≃ₜ ℂ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    (hp : e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ jordanInterior H)
    (hn : e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ (closure (jordanInterior H))ᶜ) :
    jordanInterior H ∩ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) =
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) := by
  ext z
  constructor
  · rintro ⟨hz,⟨p,hpB,rfl⟩⟩
    have hpos : p.2 < 0 := by
      by_contra h
      rcases lt_or_eq_of_le (not_lt.mp h) with hneg | hzero
      · exact hn ⟨p,⟨hpB.1,⟨hneg,hpB.2.2⟩⟩,rfl⟩ (subset_closure hz)
      · have hfront := (hf p ⟨⟨hpB.1.1.le,hpB.2.1.le⟩,
            ⟨hpB.1.2.le,hpB.2.2.le⟩⟩).mpr hzero.symm
        exact hfront.2 ((jordanInterior_isOpen H).interior_eq.symm ▸ hz)
    exact ⟨p,⟨hpB.1,⟨hpB.2.1,hpos⟩⟩,rfl⟩
  · rintro ⟨p,hpP,rfl⟩
    exact ⟨hp ⟨p,hpP,rfl⟩,p,⟨hpP.1,⟨hpP.2.1,by linarith [hpP.2.1,hpP.2.2]⟩⟩,rfl⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
set_option maxHeartbeats 480000 in
lemma integral_pulledPlanarForm_curl_rectangle
    {P Q : ℂ → ℝ} {F : (ℝ × ℝ) → ℂ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hF : ContDiff ℝ ∞ F)
    (a b : ℝ × ℝ) (hab : a ≤ b) :
    (∫ x in Icc a b,
      ((((fderiv ℝ F x) (1,0)).re * ((fderiv ℝ F x) (0,1)).im -
        ((fderiv ℝ F x) (1,0)).im * ((fderiv ℝ F x) (0,1)).re) *
        ((fderiv ℝ Q (F x)) 1 - (fderiv ℝ P (F x)) Complex.I))) =
      ((∫ s in a.1..b.1, pulledPlanarForm P Q F (1,0) (s,a.2)) +
        ∫ t in a.2..b.2, pulledPlanarForm P Q F (0,1) (b.1,t)) -
      (∫ s in a.1..b.1, pulledPlanarForm P Q F (1,0) (s,b.2)) -
        ∫ t in a.2..b.2, pulledPlanarForm P Q F (0,1) (a.1,t) := by
  let A := pulledPlanarForm P Q F (1,0)
  let B := pulledPlanarForm P Q F (0,1)
  have hA : ContDiff ℝ ∞ A := pulledPlanarForm_contDiff hP hQ hF _
  have hB : ContDiff ℝ ∞ B := pulledPlanarForm_contDiff hP hQ hF _
  have hder : Continuous (fun x => (fderiv ℝ B x) (1,0) + (fderiv ℝ (-A) x) (0,1)) :=
    ((hB.continuous_fderiv (by simp)).clm_apply continuous_const).add
      (((hA.neg).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hi : IntegrableOn (fun x => (fderiv ℝ B x) (1,0) +
      (fderiv ℝ (-A) x) (0,1)) (Icc a b) volume :=
    hder.continuousOn.integrableOn_compact isCompact_Icc
  have he := integral_divergence_prod_Icc_of_hasFDerivAt_of_le B (-A)
    (fderiv ℝ B) (fderiv ℝ (-A)) a b hab hB.continuous.continuousOn
    hA.neg.continuous.continuousOn
    (fun x _ => (hB.differentiable (by simp) x).hasFDerivAt)
    (fun x _ => (hA.neg.differentiable (by simp) x).hasFDerivAt) hi
  have hcurl (x : ℝ × ℝ) :
      (fderiv ℝ B x) (1,0) + (fderiv ℝ (-A) x) (0,1) =
      ((((fderiv ℝ F x) (1,0)).re * ((fderiv ℝ F x) (0,1)).im -
        ((fderiv ℝ F x) (1,0)).im * ((fderiv ℝ F x) (0,1)).re) *
        ((fderiv ℝ Q (F x)) 1 - (fderiv ℝ P (F x)) Complex.I)) := by
    rw [fderiv_neg]
    change (fderiv ℝ B x) (1,0) - (fderiv ℝ A x) (0,1) = _
    exact pulledPlanarForm_curl hP hQ hF x
  simp_rw [hcurl] at he
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at he
  change _ = _ at he
  rw [he]
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma normal_strip_base_form {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (P Q : ℂ → ℝ) (t : ℝ) :
    pulledPlanarForm P Q (curveNormalStrip γ) (1,0) (t,0) =
      P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im := by
  simp only [pulledPlanarForm,curveNormalStrip_fderiv hγ,
    one_smul,zero_smul,add_zero,curveNormalStrip]
lemma pulledPlanarForm_eq_zero {P Q : ℂ → ℝ} {F : (ℝ × ℝ) → ℂ}
    {p v : ℝ × ℝ} (hP : P (F p) = 0) (hQ : Q (F p) = 0) :
    pulledPlanarForm P Q F v p = 0 := by
  simp only [pulledPlanarForm,hP,hQ,zero_mul,zero_add]
set_option maxHeartbeats 480000 in
lemma normal_strip_upper_green {P Q : ℂ → ℝ} {γ : ℝ → ℂ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hγ : ContDiff ℝ ∞ γ)
    (a b R : ℝ) (hab : a ≤ b) (hR : 0 ≤ R)
    (hl : ∀ y ∈ uIcc 0 R, P (curveNormalStrip γ (a,y)) = 0 ∧
      Q (curveNormalStrip γ (a,y)) = 0)
    (hr : ∀ y ∈ uIcc 0 R, P (curveNormalStrip γ (b,y)) = 0 ∧
      Q (curveNormalStrip γ (b,y)) = 0)
    (ht : ∀ x ∈ uIcc a b, P (curveNormalStrip γ (x,R)) = 0 ∧
      Q (curveNormalStrip γ (x,R)) = 0) :
    (∫ p in Icc (a,0) (b,R), planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) *
      ((fderiv ℝ Q (curveNormalStrip γ p)) 1 -
        (fderiv ℝ P (curveNormalStrip γ p)) Complex.I)) =
      ∫ t in a..b, P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im := by
  have hh := integral_pulledPlanarForm_curl_rectangle hP hQ
    (curveNormalStrip_contDiff hγ) (a,0) (b,R) ⟨hab,hR⟩
  have hzright : (∫ y in 0..R,
      pulledPlanarForm P Q (curveNormalStrip γ) (0,1) (b,y)) = 0 := by
    calc
      _ = ∫ _y in (0 : ℝ)..R, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact pulledPlanarForm_eq_zero (hr y hy).1 (hr y hy).2
      _ = 0 := by simp
  have hzleft : (∫ y in 0..R,
      pulledPlanarForm P Q (curveNormalStrip γ) (0,1) (a,y)) = 0 := by
    calc
      _ = ∫ _y in (0 : ℝ)..R, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact pulledPlanarForm_eq_zero (hl y hy).1 (hl y hy).2
      _ = 0 := by simp
  have hztop : (∫ x in a..b,
      pulledPlanarForm P Q (curveNormalStrip γ) (1,0) (x,R)) = 0 := by
    calc
      _ = ∫ _x in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact pulledPlanarForm_eq_zero (ht x hx).1 (ht x hx).2
      _ = 0 := by simp
  change (∫ p in Icc (a,0) (b,R), planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) *
    ((fderiv ℝ Q (curveNormalStrip γ p)) 1 -
      (fderiv ℝ P (curveNormalStrip γ p)) Complex.I)) = _ at hh
  rw [hzright,hzleft,hztop,add_zero,sub_zero,sub_zero] at hh
  rw [hh]
  apply intervalIntegral.integral_congr
  intro t _
  exact normal_strip_base_form hγ P Q t
lemma normal_strip_lower_green {P Q : ℂ → ℝ} {γ : ℝ → ℂ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hγ : ContDiff ℝ ∞ γ)
    (a b R : ℝ) (hab : a ≤ b) (hR : 0 ≤ R)
    (hl : ∀ y ∈ uIcc (-R) 0, P (curveNormalStrip γ (a,y)) = 0 ∧
      Q (curveNormalStrip γ (a,y)) = 0)
    (hr : ∀ y ∈ uIcc (-R) 0, P (curveNormalStrip γ (b,y)) = 0 ∧
      Q (curveNormalStrip γ (b,y)) = 0)
    (hb : ∀ x ∈ uIcc a b, P (curveNormalStrip γ (x,-R)) = 0 ∧
      Q (curveNormalStrip γ (x,-R)) = 0) :
    (∫ p in Icc (a,-R) (b,0), planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) *
      ((fderiv ℝ Q (curveNormalStrip γ p)) 1 -
        (fderiv ℝ P (curveNormalStrip γ p)) Complex.I)) =
      -(∫ t in a..b, P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im) := by
  have hh := integral_pulledPlanarForm_curl_rectangle hP hQ
    (curveNormalStrip_contDiff hγ) (a,-R) (b,0) ⟨hab,neg_nonpos.mpr hR⟩
  have hzright : (∫ y in (-R)..0,
      pulledPlanarForm P Q (curveNormalStrip γ) (0,1) (b,y)) = 0 := by
    calc
      _ = ∫ _y in (-R)..(0 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact pulledPlanarForm_eq_zero (hr y hy).1 (hr y hy).2
      _ = 0 := by simp
  have hzleft : (∫ y in (-R)..0,
      pulledPlanarForm P Q (curveNormalStrip γ) (0,1) (a,y)) = 0 := by
    calc
      _ = ∫ _y in (-R)..(0 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact pulledPlanarForm_eq_zero (hl y hy).1 (hl y hy).2
      _ = 0 := by simp
  have hzbottom : (∫ x in a..b,
      pulledPlanarForm P Q (curveNormalStrip γ) (1,0) (x,-R)) = 0 := by
    calc
      _ = ∫ _x in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact pulledPlanarForm_eq_zero (hb x hx).1 (hb x hx).2
      _ = 0 := by simp
  change (∫ p in Icc (a,-R) (b,0), planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) *
    ((fderiv ℝ Q (curveNormalStrip γ p)) 1 -
      (fderiv ℝ P (curveNormalStrip γ p)) Complex.I)) = _ at hh
  rw [hzright,hzleft,hzbottom,add_zero,zero_sub,sub_zero] at hh
  rw [hh]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  exact normal_strip_base_form hγ P Q t
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma integral_normal_strip_image_rectangle {γ : ℝ → ℂ}
    (hγ : ContDiff ℝ ∞ γ) (a b c d : ℝ)
    (hi : InjOn (curveNormalStrip γ) (Icc (a,c) (b,d)))
    (hj : ∀ p ∈ Icc (a,c) (b,d),
      0 ≤ planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p)) (q : ℂ → ℝ) :
    (∫ z in (curveNormalStrip γ) '' (Ioo a b ×ˢ Ioo c d), q z) =
      ∫ p in Icc (a,c) (b,d),
        planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) * q (curveNormalStrip γ p) := by
  have hsub : Ioo a b ×ˢ Ioo c d ⊆ Icc (a,c) (b,d) := by
    rintro p ⟨hp,hq⟩
    exact ⟨⟨hp.1.le,hq.1.le⟩,⟨hp.2.le,hq.2.le⟩⟩
  rw [integral_image_planarMap (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun p _ => ((curveNormalStrip_contDiff hγ).differentiable (by simp) p).hasFDerivAt)
    (hi.mono hsub)]
  calc
    _ = ∫ p in Ioo a b ×ˢ Ioo c d,
        planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) * q (curveNormalStrip γ p) := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro p hp
      dsimp only
      rw [abs_of_nonneg (hj p (hsub hp))]
    _ = _ := by
      rw [← Icc_prod_Icc,Measure.volume_eq_prod]
      exact setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma planar_curl_zero_off_support {P Q : ℂ → ℝ} {N : Set ℂ}
    (hP : tsupport P ⊆ N) (hQ : tsupport Q ⊆ N) {z : ℂ} (hz : z ∉ N) :
    (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I = 0 := by
  rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (hQ h)),
    fderiv_of_notMem_tsupport ℝ (fun h => hz (hP h))]
  simp
set_option maxHeartbeats 480000 in
lemma localized_normal_green_upper {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ) (hr : 0 < r) (hrsmall : r < 1/4)
    (he : ∀ p, e p = curveNormalStrip γ p)
    (hK : Icc (t-r,-r) (t+r,r) ⊆ e.source)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    (hj : ∀ p ∈ Icc (t-r,-r) (t+r,r), 0 < planarMapJacobian (fderiv ℝ e p))
    (hp : e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ jordanInterior H)
    (hn : e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ (closure (jordanInterior H))ᶜ)
    {P Q : ℂ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hPs : tsupport P ⊆ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r))
    (hQs : tsupport Q ⊆ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r)) :
    planarFormIntegral P Q γ =
      ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  have hfe : (e : (ℝ × ℝ) → ℂ) = curveNormalStrip γ := funext he
  have hz : ∀ z ∉ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r), P z = 0 ∧ Q z = 0 := by
    intro z hz
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hz (hPs h)),
      image_eq_zero_of_notMem_tsupport (fun h => hz (hQs h))⟩
  have hedge (p : ℝ × ℝ) (hpK : p ∈ Icc (t-r,-r) (t+r,r))
      (hpe : p.1 = t-r ∨ p.1 = t+r ∨ p.2 = -r ∨ p.2 = r) :
      P (curveNormalStrip γ p) = 0 ∧ Q (curveNormalStrip γ p) = 0 := by
    rw [← he]
    exact hz _ (normal_box_boundary_not_image e t r hK hpK hpe)
  have hl (y : ℝ) (hy : y ∈ uIcc 0 r) :
      P (curveNormalStrip γ (t-r,y)) = 0 ∧ Q (curveNormalStrip γ (t-r,y)) = 0 := by
    rw [uIcc_of_le hr.le] at hy
    exact hedge _ ⟨⟨le_rfl,by linarith [hy.1]⟩,⟨by linarith,hy.2⟩⟩ (Or.inl rfl)
  have hright (y : ℝ) (hy : y ∈ uIcc 0 r) :
      P (curveNormalStrip γ (t+r,y)) = 0 ∧ Q (curveNormalStrip γ (t+r,y)) = 0 := by
    rw [uIcc_of_le hr.le] at hy
    exact hedge _ ⟨⟨by linarith,by linarith [hy.1]⟩,⟨le_rfl,hy.2⟩⟩ (Or.inr (Or.inl rfl))
  have ht (x : ℝ) (hx : x ∈ uIcc (t-r) (t+r)) :
      P (curveNormalStrip γ (x,r)) = 0 ∧ Q (curveNormalStrip γ (x,r)) = 0 := by
    rw [uIcc_of_le (by linarith : t-r ≤ t+r)] at hx
    exact hedge _ ⟨⟨hx.1,by linarith⟩,⟨hx.2,le_rfl⟩⟩ (Or.inr (Or.inr (Or.inr rfl)))
  have hsub : Icc (t-r,0) (t+r,r) ⊆ Icc (t-r,-r) (t+r,r) := by
    intro p hp
    exact ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,hp.2⟩
  have hi : InjOn (curveNormalStrip γ) (Icc (t-r,0) (t+r,r)) := by
    rw [← hfe]
    exact e.injOn.mono (hsub.trans hK)
  have hj' : ∀ p ∈ Icc (t-r,0) (t+r,r),
      0 ≤ planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) := by
    rw [← hfe]
    exact fun p hp => (hj p (hsub hp)).le
  have him := integral_normal_strip_image_rectangle hγ.smooth (t-r) (t+r) 0 r hi hj'
    (fun z => (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I)
  have harea : (∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I) =
      ∫ z in e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r),
        (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
    rw [← normal_box_upper_inter H e t r hf hp hn]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (jordanInterior_isOpen H).measurableSet inter_subset_left
    intro z hz'
    exact planar_curl_zero_off_support hPs hQs (fun h => hz'.2 ⟨hz'.1,h⟩)
  rw [planarFormIntegral_localized hγ e t r hr hrsmall he hf hP.continuous hQ.continuous hz]
  rw [harea,hfe,him]
  exact (normal_strip_upper_green hP hQ hγ.smooth (t-r) (t+r) r
    (by linarith) hr.le hl hright ht).symm
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma localized_normal_green_lower {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ) (hr : 0 < r) (hrsmall : r < 1/4)
    (he : ∀ p, e p = curveNormalStrip γ p)
    (hK : Icc (t-r,-r) (t+r,r) ⊆ e.source)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    (hj : ∀ p ∈ Icc (t-r,-r) (t+r,r), 0 < planarMapJacobian (fderiv ℝ e p))
    (hp : e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ jordanInterior H)
    (hn : e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ (closure (jordanInterior H))ᶜ)
    {P Q : ℂ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hPs : tsupport P ⊆ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r))
    (hQs : tsupport Q ⊆ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r)) :
    -planarFormIntegral P Q γ =
      ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  have hfe : (e : (ℝ × ℝ) → ℂ) = curveNormalStrip γ := funext he
  have hz : ∀ z ∉ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r), P z = 0 ∧ Q z = 0 := by
    intro z hz
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hz (hPs h)),
      image_eq_zero_of_notMem_tsupport (fun h => hz (hQs h))⟩
  have hedge (p : ℝ × ℝ) (hpK : p ∈ Icc (t-r,-r) (t+r,r))
      (hpe : p.1 = t-r ∨ p.1 = t+r ∨ p.2 = -r ∨ p.2 = r) :
      P (curveNormalStrip γ p) = 0 ∧ Q (curveNormalStrip γ p) = 0 := by
    rw [← he]
    exact hz _ (normal_box_boundary_not_image e t r hK hpK hpe)
  have hl (y : ℝ) (hy : y ∈ uIcc (-r) 0) :
      P (curveNormalStrip γ (t-r,y)) = 0 ∧ Q (curveNormalStrip γ (t-r,y)) = 0 := by
    rw [uIcc_of_le (neg_nonpos.mpr hr.le)] at hy
    exact hedge _ ⟨⟨le_rfl,hy.1⟩,⟨by linarith,by linarith [hy.2]⟩⟩ (Or.inl rfl)
  have hright (y : ℝ) (hy : y ∈ uIcc (-r) 0) :
      P (curveNormalStrip γ (t+r,y)) = 0 ∧ Q (curveNormalStrip γ (t+r,y)) = 0 := by
    rw [uIcc_of_le (neg_nonpos.mpr hr.le)] at hy
    exact hedge _ ⟨⟨by linarith,hy.1⟩,⟨le_rfl,by linarith [hy.2]⟩⟩ (Or.inr (Or.inl rfl))
  have ht (x : ℝ) (hx : x ∈ uIcc (t-r) (t+r)) :
      P (curveNormalStrip γ (x,-r)) = 0 ∧ Q (curveNormalStrip γ (x,-r)) = 0 := by
    rw [uIcc_of_le (by linarith : t-r ≤ t+r)] at hx
    exact hedge _ ⟨⟨hx.1,le_rfl⟩,⟨hx.2,by linarith⟩⟩ (Or.inr (Or.inr (Or.inl rfl)))
  have hsub : Icc (t-r,-r) (t+r,0) ⊆ Icc (t-r,-r) (t+r,r) := by
    intro p hp
    exact ⟨hp.1,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
  have hi : InjOn (curveNormalStrip γ) (Icc (t-r,-r) (t+r,0)) := by
    rw [← hfe]
    exact e.injOn.mono (hsub.trans hK)
  have hj' : ∀ p ∈ Icc (t-r,-r) (t+r,0),
      0 ≤ planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) := by
    rw [← hfe]
    exact fun p hp => (hj p (hsub hp)).le
  have him := integral_normal_strip_image_rectangle hγ.smooth (t-r) (t+r) (-r) 0 hi hj'
    (fun z => (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I)
  have harea : (∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I) =
      ∫ z in e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0),
        (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
    rw [← normal_box_lower_inter H e t r hf hp hn]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (jordanInterior_isOpen H).measurableSet inter_subset_left
    intro z hz'
    exact planar_curl_zero_off_support hPs hQs (fun h => hz'.2 ⟨hz'.1,h⟩)
  rw [planarFormIntegral_localized hγ e t r hr hrsmall he hf hP.continuous hQ.continuous hz]
  rw [harea,hfe,him]
  exact (normal_strip_lower_green hP hQ hγ.smooth (t-r) (t+r) r
    (by linarith) hr.le hl hright ht).symm
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric Bornology
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma normal_box_sides_fixed {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ) (hr : 0 < r)
    (he : ∀ p, e p = curveNormalStrip γ p)
    (hK : Icc (t-r,-r) (t+r,r) ⊆ e.source)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    (positive : Bool)
    (hglobal : ∃ δ > 0, ∀ ρ ∈ Ioo (0 : ℝ) δ,
      if positive then
        curveNormalStrip γ (t,ρ) ∈ jordanInterior H ∧
          curveNormalStrip γ (t,-ρ) ∈ (closure (jordanInterior H))ᶜ
      else
        curveNormalStrip γ (t,-ρ) ∈ jordanInterior H ∧
          curveNormalStrip γ (t,ρ) ∈ (closure (jordanInterior H))ᶜ) :
    if positive then
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ jordanInterior H ∧
        e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ (closure (jordanInterior H))ᶜ
    else
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ jordanInterior H ∧
        e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ (closure (jordanInterior H))ᶜ := by
  obtain ⟨δ,hδ,hg⟩ := hglobal
  obtain ⟨ρ,hρ0,hρ⟩ := exists_between (lt_min hr hδ)
  have hρr : ρ < r := hρ.trans_le (min_le_left _ _)
  have hρδ : ρ < δ := hρ.trans_le (min_le_right _ _)
  have hplus : e (t,ρ) ∈ e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) :=
    ⟨(t,ρ),⟨⟨by linarith,by linarith⟩,⟨hρ0,hρr⟩⟩,rfl⟩
  have hminus : e (t,-ρ) ∈ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) :=
    ⟨(t,-ρ),⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,rfl⟩
  rcases normal_box_jordan_sides H e t r hr hK hf with hleft | hright
  · cases positive
    · have hx := (hg ρ ⟨hρ0,hρδ⟩).2
      exact False.elim (hx (subset_closure (he (t,ρ) ▸ hleft.1 hplus)))
    · exact hleft
  · cases positive
    · exact hright
    · have hx := (hg ρ ⟨hρ0,hρδ⟩).1
      exact False.elim ((he (t,ρ) ▸ hright.2 hplus) (subset_closure hx))
lemma regular_jordan_local_green_sign {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ) :
    ∃ ε : ℝ, |ε| = 1 ∧ ∀ t : ℝ, ∃ N : Set ℂ, IsOpen N ∧ γ t ∈ N ∧ IsBounded N ∧
      ∀ P Q : ℂ → ℝ, ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q →
        tsupport P ⊆ N → tsupport Q ⊆ N →
        ε * planarFormIntegral P Q γ =
          ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  obtain ⟨positive,hglobal⟩ := regular_jordan_global_normal_side hγ
  refine ⟨if positive then 1 else -1,?_,?_⟩
  · cases positive <;> norm_num
  intro t
  obtain ⟨e,r,hr,hrs,he,hs,hK,hf,hj⟩ := exists_regular_jordan_normal_box hγ t
  let B := Ioo (t-r) (t+r) ×ˢ Ioo (-r) r
  have hBK : B ⊆ Icc (t-r,-r) (t+r,r) := by
    rintro p ⟨hp,hq⟩
    exact ⟨⟨hp.1.le,hq.1.le⟩,⟨hp.2.le,hq.2.le⟩⟩
  have hN : IsOpen (e '' B) :=
    e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (hBK.trans hK)
  have ht : γ t ∈ e '' B := by
    refine ⟨(t,0),⟨⟨by linarith,by linarith⟩,⟨by linarith,hr⟩⟩,?_⟩
    simp only [he,curveNormalStrip,zero_smul,add_zero]
  have hb : IsBounded (e '' B) :=
    ((isCompact_Icc.image hs.continuous).isBounded).subset (image_mono hBK)
  have hside := normal_box_sides_fixed e t r hr he hK hf positive (hglobal t)
  refine ⟨e '' B,hN,ht,hb,?_⟩
  intro P Q hP hQ hPs hQs
  cases positive
  · simpa using localized_normal_green_lower hγ e t r hr hrs he hK hf hj
      hside.1 hside.2 hP hQ hPs hQs
  · simpa using localized_normal_green_upper hγ e t r hr hrs he hK hf hj
      hside.1 hside.2 hP hQ hPs hQs
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma integral_compact_fderiv_eq_zero {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℂ) :
    (∫ z, (fderiv ℝ f z) v) = 0 := by
  have hd : Continuous (fun z => (fderiv ℝ f z) v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (fun z => (fderiv ℝ f z) v) volume := hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : ℂ => (1 : ℝ)) (g := f) (v := v)
    (by
      simp only [fderiv_const_apply,zero_apply,zero_mul]
      exact integrable_zero _ _ _)
    (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _)
    (fun z _ => hf.differentiable (by simp) z)
  simpa only [one_mul,fderiv_const_apply,zero_apply,zero_mul,integral_zero,neg_zero] using he
lemma integral_compact_planar_curl {P Q : ℂ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hcP : HasCompactSupport P) (hcQ : HasCompactSupport Q) :
    (∫ z, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I) = 0 := by
  have hiP : Integrable (fun z => (fderiv ℝ P z) Complex.I) volume := ((hP.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := Complex.I))).integrable_of_hasCompactSupport (hcP.fderiv_apply ℝ _)
  have hiQ : Integrable (fun z => (fderiv ℝ Q z) 1) volume := ((hQ.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := (1 : ℂ)))).integrable_of_hasCompactSupport (hcQ.fderiv_apply ℝ _)
  rw [integral_sub hiQ hiP,integral_compact_fderiv_eq_zero hQ hcQ,
    integral_compact_fderiv_eq_zero hP hcP,sub_self]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma interior_local_green {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ) (ε : ℝ)
    {P Q : ℂ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hcP : HasCompactSupport P) (hcQ : HasCompactSupport Q)
    (hPs : tsupport P ⊆ jordanInterior H) (hQs : tsupport Q ⊆ jordanInterior H) :
    ε * planarFormIntegral P Q γ =
      ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  have hb : planarFormIntegral P Q γ = 0 := by
    unfold planarFormIntegral
    calc
      _ = ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t _
        have hn : γ t ∉ jordanInterior H := by
          intro ht
          exact (hγ.mem_frontier t).2 ((jordanInterior_isOpen H).interior_eq.symm ▸ ht)
        have hp := image_eq_zero_of_notMem_tsupport (f := P) (fun h => hn (hPs h))
        have hq := image_eq_zero_of_notMem_tsupport (f := Q) (fun h => hn (hQs h))
        dsimp only
        rw [hp,hq,zero_mul,zero_mul,zero_add]
      _ = 0 := by simp
  have hi : (∫ z in jordanInterior H,
      (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I) =
      ∫ z, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [] with z hz
    exact planar_curl_zero_off_support hPs hQs hz
  rw [hb,mul_zero,hi,integral_compact_planar_curl hP hQ hcP hcQ]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section
namespace S_arxiv_2603_15098
lemma planarFormIntegral_finite_sum {ι : Type*} [Fintype ι]
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (A B : ι → ℂ → ℝ)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i)) :
    planarFormIntegral (fun z => ∑ i, A i z) (fun z => ∑ i, B i z) γ =
      ∑ i, planarFormIntegral (A i) (B i) γ := by
  unfold planarFormIntegral
  rw [← intervalIntegral.integral_finsetSum (fun i _ =>
    (planarFormIntegrand_continuous hγ (hA i) (hB i)).intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Finset.sum_add_distrib,Finset.sum_mul]
lemma integral_planar_curl_finite_sum {ι : Type*} [Fintype ι]
    (H : ℂ ≃ₜ ℂ) (A B : ι → ℂ → ℝ)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ∀ i, ContDiff ℝ ∞ (B i)) :
    (∫ z in jordanInterior H,
      (fderiv ℝ (fun w => ∑ i, B i w) z) 1 -
        (fderiv ℝ (fun w => ∑ i, A i w) z) Complex.I) =
      ∑ i, ∫ z in jordanInterior H, (fderiv ℝ (B i) z) 1 - (fderiv ℝ (A i) z) Complex.I := by
  have hi (i : ι) : IntegrableOn
      (fun z => (fderiv ℝ (B i) z) 1 - (fderiv ℝ (A i) z) Complex.I) (jordanInterior H) := by
    have hc := ((hB i).continuous_fderiv (by simp)).clm_apply (continuous_const (y := (1 : ℂ)))
    have hd := ((hA i).continuous_fderiv (by simp)).clm_apply (continuous_const (y := Complex.I))
    exact ((hc.sub hd).continuousOn.integrableOn_compact
      (isCompact_closure_jordanInterior H)).mono_set subset_closure
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply setIntegral_congr_fun (jordanInterior_isOpen H).measurableSet
  intro z _
  dsimp only
  rw [fderiv_fun_sum (fun i _ => (hB i).differentiable (by simp) z),
    fderiv_fun_sum (fun i _ => (hA i).differentiable (by simp) z)]
  simp only [_root_.sum_apply,Finset.sum_sub_distrib]
set_option maxHeartbeats 480000 in
lemma finite_green_assembly {ι : Type*} [Fintype ι]
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ)
    (ρ : ι → ℂ → ℝ) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i))
    (hsum : ∀ z ∈ closure (jordanInterior H), ∑ i, ρ i z = 1)
    (ε : ℝ) {P Q : ℂ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hlocal : ∀ i, ε * planarFormIntegral (fun z => ρ i z * P z) (fun z => ρ i z * Q z) γ =
      ∫ z in jordanInterior H,
        (fderiv ℝ (fun w => ρ i w * Q w) z) 1 -
          (fderiv ℝ (fun w => ρ i w * P w) z) Complex.I) :
    ε * planarFormIntegral P Q γ =
      ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  let A := fun i z => ρ i z * P z
  let B := fun i z => ρ i z * Q z
  have hA (i : ι) : ContDiff ℝ ∞ (A i) := (hρ i).mul hP
  have hB (i : ι) : ContDiff ℝ ∞ (B i) := (hρ i).mul hQ
  have hsumF (f : ℂ → ℝ) (z : ℂ) (hz : z ∈ closure (jordanInterior H)) :
      (∑ i, ρ i z * f z) = f z := by rw [← Finset.sum_mul,hsum z hz,one_mul]
  have hb : planarFormIntegral (fun z => ∑ i, A i z) (fun z => ∑ i, B i z) γ =
      planarFormIntegral P Q γ := by
    unfold planarFormIntegral
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [hsumF P _ (hγ.mem_frontier t).1,hsumF Q _ (hγ.mem_frontier t).1]
  have heq (f : ℂ → ℝ) (z : ℂ) (hz : z ∈ jordanInterior H) :
      (fun w => ∑ i, ρ i w * f w) =ᶠ[𝓝 z] f := by
    filter_upwards [(jordanInterior_isOpen H).mem_nhds hz] with w hw
    exact hsumF f w (subset_closure hw)
  have ha : (∫ z in jordanInterior H,
      (fderiv ℝ (fun w => ∑ i, B i w) z) 1 -
        (fderiv ℝ (fun w => ∑ i, A i w) z) Complex.I) =
      ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
    apply setIntegral_congr_fun (jordanInterior_isOpen H).measurableSet
    intro z hz
    change (fderiv ℝ (fun w => ∑ i, ρ i w * Q w) z) 1 -
      (fderiv ℝ (fun w => ∑ i, ρ i w * P w) z) Complex.I = _
    rw [(heq Q z hz).fderiv_eq,(heq P z hz).fderiv_eq]
  rw [← hb,planarFormIntegral_finite_sum hγ.smooth A B
      (fun i => (hA i).continuous) (fun i => (hB i).continuous),Finset.mul_sum]
  change (∑ i, ε * planarFormIntegral (fun z => ρ i z * P z)
    (fun z => ρ i z * Q z) γ) = _
  simp_rw [hlocal]
  exact (integral_planar_curl_finite_sum H A B hA hB).symm.trans ha
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric Bornology
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
namespace S_arxiv_2603_15098
lemma exists_finite_smooth_cover {K : Set ℂ} (hK : IsCompact K)
    (U : K → Set ℂ) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x : K, (x : ℂ) ∈ U x)
    (hb : ∀ x, IsBounded (U x)) :
    ∃ (I : Finset K) (ρ : I → ℂ → ℝ),
      (∀ i, ContDiff ℝ ∞ (ρ i)) ∧ (∀ i, HasCompactSupport (ρ i)) ∧
      (∀ i, tsupport (ρ i) ⊆ U i.val) ∧
      (∀ z ∈ K, ∑ i, ρ i z = 1) := by
  classical
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hxU ⟨z,hz⟩⟩
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover U hU hcover
  have hcover' : K ⊆ ⋃ i : I, U i.val := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_iUnion₂.mp (hI hz)
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hzx⟩
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,ℂ)) hK.isClosed (fun i : I => U i.val) (fun i => hU i.val) hcover'
  refine ⟨I,fun i z => p i z,?_,?_,hp,?_⟩
  · intro i
    exact contMDiff_iff_contDiff.mp (p i).contMDiff
  · intro i
    exact isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _,(hb i.val).subset (hp i)⟩
  · intro z hz
    simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one hz
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory Metric Bornology
open scoped Topology ContDiff BigOperators
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma regular_jordan_green {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ) :
    ∃ ε : ℝ, |ε| = 1 ∧ ∀ P Q : ℂ → ℝ, ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q →
      ε * planarFormIntegral P Q γ =
        ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  classical
  obtain ⟨ε,hε,hboundary⟩ := regular_jordan_local_green_sign hγ
  let K := closure (jordanInterior H)
  have hloc (x : K) : ∃ U : Set ℂ, IsOpen U ∧ (x : ℂ) ∈ U ∧ IsBounded U ∧
      ∀ P Q : ℂ → ℝ, ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q →
        HasCompactSupport P → HasCompactSupport Q → tsupport P ⊆ U → tsupport Q ⊆ U →
        ε * planarFormIntegral P Q γ =
          ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
    by_cases hx : (x : ℂ) ∈ jordanInterior H
    · refine ⟨jordanInterior H ∩ ball (x : ℂ) 1,
        (jordanInterior_isOpen H).inter isOpen_ball,⟨hx,mem_ball_self zero_lt_one⟩,
        isBounded_ball.subset inter_subset_right,?_⟩
      intro P Q hP hQ hcP hcQ hPs hQs
      exact interior_local_green hγ ε hP hQ hcP hcQ
        (hPs.trans inter_subset_left) (hQs.trans inter_subset_left)
    · have hxf : (x : ℂ) ∈ frontier (jordanInterior H) := by
        rw [frontier,(jordanInterior_isOpen H).interior_eq]
        exact ⟨x.property,hx⟩
      obtain ⟨t,_,ht⟩ := hγ.boundary.symm ▸ hxf
      obtain ⟨U,hU,htU,hUb,hh⟩ := hboundary t
      refine ⟨U,hU,ht ▸ htU,hUb,?_⟩
      intro P Q hP hQ _ _ hPs hQs
      exact hh P Q hP hQ hPs hQs
  choose U hU hxU hb hgreen using hloc
  obtain ⟨I,ρ,hρ,hρc,hρU,hρsum⟩ := exists_finite_smooth_cover
    (isCompact_closure_jordanInterior H) U hU hxU hb
  refine ⟨ε,hε,?_⟩
  intro P Q hP hQ
  apply finite_green_assembly hγ ρ hρ hρsum ε hP hQ
  intro i
  exact hgreen i.val (fun z => ρ i z * P z) (fun z => ρ i z * Q z)
    ((hρ i).mul hP) ((hρ i).mul hQ) (hρc i).mul_right (hρc i).mul_right
    (tsupport_mul_subset_left.trans (hρU i)) (tsupport_mul_subset_left.trans (hρU i))
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma integral_polar_disk (q : ℂ → ℝ) (R : ℝ) :
    (∫ z in ball (0 : ℂ) R, q z) =
      ∫ p in Icc (0, -Real.pi) (R, Real.pi), p.1 * q (Complex.polarCoord.symm p) := by
  let A := ball (0 : ℂ) R
  let S := Ioo (0 : ℝ) R
  let T := Ioo (-Real.pi) Real.pi
  let f : ℝ × ℝ → ℝ := fun p => p.1 * q (Complex.polarCoord.symm p)
  have hP : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hp := Complex.integral_comp_polarCoord_symm (A.indicator q)
  rw [integral_indicator isOpen_ball.measurableSet] at hp
  calc
    _ = ∫ p in polarCoord.target, p.1 * (A.indicator q) (Complex.polarCoord.symm p) := hp.symm
    _ = ∫ p, (S ×ˢ T).indicator f p := by
      rw [← integral_indicator hP]
      apply integral_congr_ae
      filter_upwards [] with p
      by_cases hp : p ∈ polarCoord.target
      · have hp0 : 0 < p.1 := hp.1
        have hmem : Complex.polarCoord.symm p ∈ A ↔ p.1 ∈ S := by
          simp only [A,S,mem_ball_zero_iff,mem_Ioo,Complex.norm_polarCoord_symm,
            abs_of_pos hp0,and_iff_right hp0]
        by_cases hS : p.1 ∈ S
        · have hST : p ∈ S ×ˢ T := ⟨hS,hp.2⟩
          rw [indicator_of_mem hp,indicator_of_mem hST,indicator_of_mem (hmem.mpr hS)]
        · have hST : p ∉ S ×ˢ T := fun h => hS h.1
          rw [indicator_of_mem hp,indicator_of_notMem hST,
            indicator_of_notMem (fun h => hS (hmem.mp h)),mul_zero]
      · have hST : p ∉ S ×ˢ T := fun h => hp ⟨h.1.1,h.2⟩
        rw [indicator_of_notMem hp,indicator_of_notMem hST]
    _ = ∫ p in S ×ˢ T, f p := integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)
    _ = _ := by
      rw [← Icc_prod_Icc,Measure.volume_eq_prod]
      exact setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma contDiff_complexPolarSymm : ContDiff ℝ ∞ (fun p => Complex.polarCoord.symm p) := by
  simp_rw [Complex.polarCoord_symm_apply]
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    (((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_snd))).add
      ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_snd)).mul (contDiff_const (c := Complex.I))))
lemma complexPolarSymm_fderiv (p v : ℝ × ℝ) :
    (fderiv ℝ (fun x => Complex.polarCoord.symm x) p) v =
      ((Real.cos p.2 * v.1 - p.1 * Real.sin p.2 * v.2 : ℝ) : ℂ) +
      ((Real.sin p.2 * v.1 + p.1 * Real.cos p.2 * v.2 : ℝ) : ℂ) * Complex.I := by
  have hd := Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (hasFDerivAt_polarCoord_symm p)
  change HasFDerivAt (fun x => Complex.polarCoord.symm x) _ p at hd
  rw [hd.fderiv]
  simp [fderivPolarCoordSymm,Matrix.toLin_finTwoProd_toContinuousLinearMap,
    Complex.equivRealProdCLM_symm_apply,sub_eq_add_neg,mul_assoc]
lemma complexPolarSymm_jacobian (p : ℝ × ℝ) :
    ((fderiv ℝ (fun x => Complex.polarCoord.symm x) p) (1,0)).re *
        ((fderiv ℝ (fun x => Complex.polarCoord.symm x) p) (0,1)).im -
      ((fderiv ℝ (fun x => Complex.polarCoord.symm x) p) (1,0)).im *
        ((fderiv ℝ (fun x => Complex.polarCoord.symm x) p) (0,1)).re = p.1 := by
  simp only [complexPolarSymm_fderiv,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,mul_neg,sub_zero,zero_add,add_zero,zero_sub]
  linear_combination p.1 * Real.sin_sq_add_cos_sq p.2
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma pulledPolarForm_periodic (P Q : ℂ → ℝ) (R : ℝ) :
    Periodic (fun θ => pulledPlanarForm P Q (fun p => Complex.polarCoord.symm p) (0,1) (R,θ))
      (2*Real.pi) := by
  intro θ
  simp only [pulledPlanarForm,complexPolarSymm_fderiv]
  simp only [Complex.polarCoord_symm_apply,Real.cos_add_two_pi,Real.sin_add_two_pi]
lemma pulledPolarForm_radius_zero (P Q : ℂ → ℝ) (θ : ℝ) :
    pulledPlanarForm P Q (fun p => Complex.polarCoord.symm p) (0,1) (0,θ) = 0 := by
  simp only [pulledPlanarForm,complexPolarSymm_fderiv]
  simp
lemma planarFormIntegral_circle_eq_polar (P Q : ℂ → ℝ) (R : ℝ) :
    planarFormIntegral P Q (unitCircleParam 0 R) =
      ∫ θ in (-Real.pi)..Real.pi,
        pulledPlanarForm P Q (fun p => Complex.polarCoord.symm p) (0,1) (R,θ) := by
  let B : ℝ → ℝ := fun θ =>
    pulledPlanarForm P Q (fun p => Complex.polarCoord.symm p) (0,1) (R,θ)
  have he : planarFormIntegral P Q (unitCircleParam 0 R) =
      ∫ t in (0 : ℝ)..1, (2*Real.pi) * B (2*Real.pi*t) := by
    unfold planarFormIntegral
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [(unitCircleParam_hasDerivAt R t).deriv]
    dsimp only [B,pulledPlanarForm]
    rw [complexPolarSymm_fderiv,complex_polar_symm_circleMap]
    dsimp only [unitCircleParam]
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      circleMap_zero_re,circleMap_zero_im]
    rw [show (2 : ℂ).re = 2 from rfl,show (2 : ℂ).im = 0 from rfl]
    ring
  rw [he]
  have hn : (∫ t in (0 : ℝ)..1, (2*Real.pi) * B (2*Real.pi*t)) =
      ∫ θ in (0 : ℝ)..2*Real.pi, B θ := by
    rw [intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul,mul_zero,mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left B (a := (0 : ℝ)) (b := 1) (2*Real.pi))
  rw [hn]
  have hp := (pulledPolarForm_periodic P Q R).intervalIntegral_add_eq (-Real.pi) 0
  have hbound : -Real.pi+2*Real.pi = Real.pi := by ring
  simpa only [hbound,zero_add] using hp.symm
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma roundDiskGreen {P Q : ℂ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) {R : ℝ} (hR : 0 < R) :
    planarFormIntegral P Q (unitCircleParam 0 R) =
      ∫ z in Metric.ball (0 : ℂ) R, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  have he := integral_pulledPlanarForm_curl_rectangle hP hQ contDiff_complexPolarSymm
    (0,-Real.pi) (R,Real.pi) ⟨hR.le,by linarith [Real.pi_pos]⟩
  simp only [complexPolarSymm_jacobian] at he
  rw [← planarFormIntegral_circle_eq_polar P Q R] at he
  simp_rw [pulledPolarForm_radius_zero] at he
  simp only [intervalIntegral.integral_zero,sub_zero] at he
  have hseam :
      (∫ s in (0 : ℝ)..R,
        pulledPlanarForm P Q (fun p => Complex.polarCoord.symm p) (1,0) (s,Real.pi)) =
      ∫ s in (0 : ℝ)..R,
        pulledPlanarForm P Q (fun p => Complex.polarCoord.symm p) (1,0) (s,-Real.pi) := by
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    simp only [pulledPlanarForm,complexPolarSymm_fderiv]
    simp [Complex.polarCoord_symm_apply]
  rw [hseam,← integral_polar_disk (fun z =>
    (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I) R] at he
  linarith
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma unitCircleParam_translate (c : ℂ) (R t : ℝ) :
    unitCircleParam c R t = c + unitCircleParam 0 R t := by
  simp only [unitCircleParam,circleMap,zero_add]
lemma planarFormIntegral_circle_translate (c : ℂ) (R : ℝ) (P Q : ℂ → ℝ) :
    planarFormIntegral P Q (unitCircleParam c R) =
      planarFormIntegral (fun z => P (c+z)) (fun z => Q (c+z)) (unitCircleParam 0 R) := by
  have heq : unitCircleParam c R = (fun t => c + unitCircleParam 0 R t) :=
    funext (unitCircleParam_translate c R)
  have hd (t : ℝ) : deriv (unitCircleParam c R) t = deriv (unitCircleParam 0 R) t := by
    rw [heq,deriv_const_add]
  unfold planarFormIntegral
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [unitCircleParam_translate,hd]
lemma integral_translated_ball (c : ℂ) (R : ℝ) (q : ℂ → ℝ) :
    (∫ z in ball c R, q z) = ∫ z in ball (0 : ℂ) R, q (c+z) := by
  have hm : MeasurePreserving (fun z : ℂ => c+z) volume volume :=
    measurePreserving_add_left volume c
  have he : MeasurableEmbedding (fun z : ℂ => c+z) :=
    (Homeomorph.addLeft c).measurableEmbedding
  have hb : (fun z : ℂ => c+z) ⁻¹' ball c R = ball 0 R := by
    ext z
    simp only [mem_preimage,mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero]
  have h := hm.setIntegral_preimage_emb he q (ball c R)
  rw [hb] at h
  exact h.symm
lemma translated_disk_green {P Q : ℂ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    planarFormIntegral P Q (unitCircleParam c R) =
      ∫ z in ball c R, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  rw [planarFormIntegral_circle_translate]
  have hPc : ContDiff ℝ ∞ (fun z => P (c+z)) := hP.comp (contDiff_const.add contDiff_id)
  have hQc : ContDiff ℝ ∞ (fun z => Q (c+z)) := hQ.comp (contDiff_const.add contDiff_id)
  rw [roundDiskGreen hPc hQc hR,integral_translated_ball c R
    (fun z => (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I)]
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro z _
  dsimp only
  rw [fderiv_comp_add_left,fderiv_comp_add_left]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory Metric
noncomputable section
namespace S_arxiv_2603_15098
theorem integral_inter_closedBall_eq_ball (U : Set ℂ) (c : ℂ) (r : ℝ) (q : ℂ → ℝ) :
    (∫ z in U ∩ closedBall c r, q z) = ∫ z in U ∩ ball c r, q z := by
  apply setIntegral_congr_set
  filter_upwards [(measure_eq_zero_iff_ae_notMem).mp (Measure.addHaar_sphere volume c r)] with z hz
  apply propext
  have hne : dist z c ≠ r := hz
  change (z ∈ U ∧ dist z c ≤ r) ↔ (z ∈ U ∧ dist z c < r)
  exact and_congr_right (fun _ => ⟨fun h => lt_of_le_of_ne h hne,fun h => h.le⟩)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory Metric
open scoped BigOperators
noncomputable section
namespace S_arxiv_2603_15098
lemma integral_finite_round_holes (H : ℂ ≃ₜ ℂ) {n : ℕ}
    (c : Fin n → ℂ) (r : Fin n → ℝ)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H)
    {q : ℂ → ℝ} (hq : Continuous q) :
    (∫ z in jordanInterior H, q z) - ∑ i, ∫ z in ball (c i) (r i), q z =
      ∫ z in jordanInterior H \ ⋃ i, closedBall (c i) (r i), q z := by
  have hj : IntegrableOn q (jordanInterior H) :=
    (hq.continuousOn.integrableOn_compact (isCompact_closure_jordanInterior H)).mono_set subset_closure
  have hcb (i : Fin n) : IntegrableOn q (closedBall (c i) (r i)) := hj.mono_set (hin i)
  have hsame (i : Fin n) : (∫ z in closedBall (c i) (r i), q z) =
      ∫ z in ball (c i) (r i), q z := by
    simpa only [univ_inter] using integral_inter_closedBall_eq_ball univ (c i) (r i) q
  rw [setIntegral_sdiff (MeasurableSet.iUnion fun _ => isClosed_closedBall.measurableSet)
    hj (iUnion_subset hin),integral_iUnion_fintype
      (fun _ => isClosed_closedBall.measurableSet) hd hcb]
  simp_rw [hsame]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma finite_hole_core_closed (H : ℂ ≃ₜ ℂ) {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ) :
    IsClosed (closure (jordanInterior H) \ ⋃ i, ball (c i) (r i)) :=
  isClosed_closure.sdiff (isOpen_iUnion fun _ => isOpen_ball)
lemma jordan_boundary_mem_finite_hole_core {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ) {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ)
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H) (t : ℝ) :
    γ t ∈ closure (jordanInterior H) \ ⋃ i, ball (c i) (r i) := by
  refine ⟨(hγ.mem_frontier t).1,?_⟩
  intro hm
  obtain ⟨i,hi⟩ := mem_iUnion.mp hm
  have hiJ := hin i (ball_subset_closedBall hi)
  exact (hγ.mem_frontier t).2 ((jordanInterior_isOpen H).interior_eq.symm ▸ hiJ)
lemma circle_mem_finite_hole_core (H : ℂ ≃ₜ ℂ) {n : ℕ}
    (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H) (i : Fin n) (t : ℝ) :
    unitCircleParam (c i) (r i) t ∈ closure (jordanInterior H) \ ⋃ j, ball (c j) (r j) := by
  have hs : unitCircleParam (c i) (r i) t ∈ sphere (c i) (r i) := by
    simpa only [unitCircleParam,abs_of_pos (hr i)] using
      circleMap_mem_sphere' (c i) (r i) (2*Real.pi*t)
  have hc : unitCircleParam (c i) (r i) t ∈ closedBall (c i) (r i) :=
    sphere_subset_closedBall hs
  refine ⟨subset_closure (hin i hc),?_⟩
  intro hm
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  by_cases hij : i = j
  · subst j
    have hdist : dist (unitCircleParam (c i) (r i) t) (c i) = r i := hs
    exact (not_lt_of_ge hdist.ge) hj
  · exact Set.disjoint_left.mp (hd hij) hc (ball_subset_closedBall hj)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
set_option maxHeartbeats 480000 in
lemma unorientedFiniteCircleGreenFormula : UnorientedFiniteCircleGreenFormula := by
  intro H γ hγ
  obtain ⟨ε,hε,hgreen⟩ := regular_jordan_green hγ
  refine ⟨ε,hε,?_⟩
  intro n c r hr hd hin O hO hsub P Q hP hQ
  let K := closure (jordanInterior H) \ ⋃ i, ball (c i) (r i)
  obtain ⟨p,hp,hep,_⟩ := exists_smooth_collar_extension hO
    (finite_hole_core_closed H c r) hsub hP 0
  obtain ⟨q,hq,heq,_⟩ := exists_smooth_collar_extension hO
    (finite_hole_core_closed H c r) hsub hQ 0
  have houter : planarFormIntegral p q γ = planarFormIntegral P Q γ := by
    unfold planarFormIntegral
    apply intervalIntegral.integral_congr
    intro t _
    have ht := jordan_boundary_mem_finite_hole_core hγ c r hin t
    dsimp only
    rw [hep.self_of_nhdsSet ht,heq.self_of_nhdsSet ht]
  have hcircle (i : Fin n) :
      planarFormIntegral p q (unitCircleParam (c i) (r i)) =
        planarFormIntegral P Q (unitCircleParam (c i) (r i)) := by
    unfold planarFormIntegral
    apply intervalIntegral.integral_congr
    intro t _
    have ht := circle_mem_finite_hole_core H c r hr hd hin i t
    dsimp only
    rw [hep.self_of_nhdsSet ht,heq.self_of_nhdsSet ht]
  have hsum : (∑ i, planarFormIntegral p q (unitCircleParam (c i) (r i))) =
      ∑ i, planarFormIntegral P Q (unitCircleParam (c i) (r i)) :=
    Finset.sum_congr rfl (fun i _ => hcircle i)
  have hcurl : Continuous (fun z => (fderiv ℝ q z) 1 - (fderiv ℝ p z) Complex.I) :=
    ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).sub
      ((hp.continuous_fderiv (by simp)).clm_apply continuous_const)
  calc
    ε * planarFormIntegral P Q γ - ∑ i, planarFormIntegral P Q (unitCircleParam (c i) (r i)) =
        ε * planarFormIntegral p q γ - ∑ i, planarFormIntegral p q (unitCircleParam (c i) (r i)) := by
      rw [houter,hsum]
    _ = ∫ z in jordanInterior H \ ⋃ i, closedBall (c i) (r i),
        (fderiv ℝ q z) 1 - (fderiv ℝ p z) Complex.I := by
      rw [hgreen p q hp hq]
      simp_rw [translated_disk_green hp hq _ (hr _)]
      exact integral_finite_round_holes H c r hd hin hcurl
    _ = _ := by
      apply setIntegral_congr_fun ((jordanInterior_isOpen H).measurableSet.diff
        (MeasurableSet.iUnion fun _ => isClosed_closedBall.measurableSet))
      intro z hz
      have hzK : z ∈ K := by
        refine ⟨subset_closure hz.1,?_⟩
        intro hm
        obtain ⟨i,hi⟩ := mem_iUnion.mp hm
        exact hz.2 (mem_iUnion.mpr ⟨i,ball_subset_closedBall hi⟩)
      have hpz := hep.filter_mono (nhds_le_nhdsSet hzK)
      have hqz := heq.filter_mono (nhds_le_nhdsSet hzK)
      dsimp only
      rw [hpz.fderiv_eq,hqz.fderiv_eq]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
lemma exists_compact_complex_beltrami_density (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k R : ℝ}
    (hk : 0≤k) (hk1 : k<1) (hb : ∀z,‖μ z‖≤k)
    (hs : ∀z,R≤‖z‖ → μ z=0) :
    ∃g : PlaneL2, ∀ᵐ z ∂volume,g z=μ z*(1+beurling g z) := by
  let hμ := compact_coefficient_memLp hm (isCompact_closedBall 0 R) hk hb
    (fun z hz => hs z (le_of_lt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hz)))
  obtain ⟨g,he,_,_⟩ := solve_beltrami_l2 μ hm hk hk1 (.of_forall hb) (hμ.toLp μ)
  refine ⟨g,?_⟩
  have hea := Lp.ext_iff.mp he
  filter_upwards [hea,Lp.coeFn_sub g (multiplier μ hm hk (.of_forall hb) (beurling g)),
    multiplier_ae μ hm hk (.of_forall hb) (beurling g),hμ.coeFn_toLp] with z hz hsub hmul hval
  simp only [Pi.sub_apply] at hsub
  rw [hsub,hmul,hval] at hz
  linear_combination hz
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
include schFact in
lemma exists_principal_complex_coefficient_data (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k R : ℝ}
    (hk : 0≤k) (hk1 : k<1) (hb : ∀z,‖μ z‖≤k)
    (hs : ∀z,R≤‖z‖ → μ z=0) :
    ∃ (g : PlaneL2) (S : PrincipalSmoothApproximation g k R) (_L : PrincipalMapLimit S),
      (∀ᵐz ∂volume,g z=μ z*(1+beurling g z)) ∧
      ∀ᵐz ∂volume,Tendsto (fun n => S.coefficient n z) atTop (𝓝 (μ z)) := by
  obtain ⟨g,he⟩ := exists_compact_complex_beltrami_density μ hm hk hk1 hb hs
  obtain ⟨S,hc⟩ := exists_principal_smooth_approximation_with_coefficient μ hm hk hk1 hb hs g he
  let T := max (R+2) 1
  have hT : 0<T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨L⟩ := S.exists_principal_limit_data
    (exteriorCoefficientAreaTheorem (Fact.out : PlanarSchoenflies) unorientedFiniteCircleGreenFormula)
    hk hk1 hT (le_max_left _ _)
  exact ⟨g,S,L,he,hc⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
private theorem planar_interior_image
    {f : ℂ → ℂ} {G K : Set ℂ} (hc : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hG : IsOpen G)
    (hi : InjOn f G) (hKG : K ⊆ G) : interior (f '' K) = f '' interior K := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    have hO : IsOpen (G ∩ f ⁻¹' interior (f '' K)) :=
      hc.isOpen_inter_preimage hG isOpen_interior
    have hsub : G ∩ f ⁻¹' interior (f '' K) ⊆ K := by
      rintro z ⟨hzG, hz⟩
      obtain ⟨w, hw, he⟩ := interior_subset hz
      exact (hi (hKG hw) hzG he) ▸ hw
    exact ⟨x, interior_maximal hsub hO ⟨hKG hx, hy⟩, rfl⟩
  · exact interior_maximal (image_mono interior_subset)
      (ho _ isOpen_interior (interior_subset.trans hKG))
private theorem planar_frontier_image
    {f : ℂ → ℂ} {G K : Set ℂ} (hc : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hG : IsOpen G)
    (hi : InjOn f G) (hK : IsCompact K) (hKG : K ⊆ G) :
    frontier (f '' K) = f '' frontier K := by
  have hfc : IsClosed (f '' K) := (hK.image_of_continuousOn (hc.mono hKG)).isClosed
  rw [frontier, hfc.closure_eq, planar_interior_image hc ho hG hi hKG,
    frontier, hK.isClosed.closure_eq]
  exact ((hi.mono hKG).image_sdiff_subset interior_subset).symm
private theorem open_eq_jordan_of_frontier
    (H : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (hf : frontier U = frontier (jordanInterior H)) :
    U = jordanInterior H := by
  have hsub : U ⊆ jordanInterior H := by
    have ht := open_subset_finite_jordanInteriors_of_frontier_subset (fun _ : Unit => H)
      (by intro i j hij; exact (hij (Subsingleton.elim _ _)).elim) hU hb
      (by simpa only [iUnion_const, hf] using frontier_subset_closure)
      (fun _ => hf.symm.subset)
    simpa only [iUnion_const] using ht
  apply Subset.antisymm hsub
  apply (isConnected_jordanInterior H).isPreconnected.subset_of_closure_inter_subset hU
  · obtain ⟨z, hz⟩ := hne
    exact ⟨z, hsub hz, hz⟩
  · rintro z ⟨hzcl, hzH⟩
    by_contra hzU
    have hzF : z ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hzcl, hzU⟩
    rw [hf, (jordanInterior_isOpen H).frontier_eq] at hzF
    exact hzF.2 hzH
theorem open_eq_jordanInterior_of_frontier
    (H : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (hf : frontier U = frontier (jordanInterior H)) :
    U = jordanInterior H := open_eq_jordan_of_frontier H hU hb hne hf
set_option maxHeartbeats 480000 in
theorem exists_jordan_image_disk (hsch : PlanarSchoenflies)
    {f : ℂ → ℂ} {G : Set ℂ} (hG : IsOpen G) (hc : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hi : InjOn f G)
    (H : ℂ ≃ₜ ℂ) (hHG : closure (jordanInterior H) ⊆ G) :
    ∃ K : ℂ ≃ₜ ℂ,
      f '' jordanInterior H = jordanInterior K ∧
      f '' closure (jordanInterior H) = closure (jordanInterior K) ∧
      frontier (jordanInterior K) = f '' frontier (jordanInterior H) := by
  let γ : Circle → ℂ := fun t => H t
  have hγ : Continuous γ := H.continuous.comp continuous_subtype_val
  have hγH (t : Circle) : γ t ∈ frontier (jordanInterior H) := by
    rw [frontier_jordanInterior]
    exact ⟨t, t.property, rfl⟩
  have hγG (t : Circle) : γ t ∈ G := hHG (frontier_subset_closure (hγH t))
  have hδ : Continuous (f ∘ γ) := hc.comp_continuous hγ hγG
  have hδinj : Injective (f ∘ γ) := by
    intro s t he
    apply Subtype.ext
    apply H.injective
    exact hi (hγG s) (hγG t) he
  obtain ⟨K, hK⟩ := hsch (f ∘ γ) hδ hδinj
  have hrange : range γ = frontier (jordanInterior H) := by
    rw [frontier_jordanInterior]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  have hfront : frontier (jordanInterior K) = f '' frontier (jordanInterior H) := by
    rw [frontier_jordanInterior_eq_circle_range K (f ∘ γ) hK, range_comp, hrange]
  let P := closure (jordanInterior H)
  have hPc : IsCompact P := isCompact_closure_jordanInterior H
  have hPi : interior P = jordanInterior H := interior_closure_jordanInterior H
  have hPfront : frontier P = frontier (jordanInterior H) := by
    simp only [frontier, P, closure_closure, interior_closure_jordanInterior,
      (jordanInterior_isOpen H).interior_eq]
  have hiimage : interior (f '' P) = f '' jordanInterior H := by
    rw [planar_interior_image hc ho hG hi hHG, hPi]
  have hreg : closure (f '' jordanInterior H) = f '' P := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure)
        (hPc.image_of_continuousOn (hc.mono hHG)).isClosed
    · exact (hc.mono hHG).image_closure
  have himagefront : frontier (f '' jordanInterior H) = frontier (jordanInterior K) := by
    rw [frontier, hreg, (ho _ (jordanInterior_isOpen H) (subset_closure.trans hHG)).interior_eq]
    rw [← hiimage]
    have he := planar_frontier_image hc ho hG hi hPc hHG
    rw [hPfront, ← hfront] at he
    simpa only [frontier, (hPc.image_of_continuousOn (hc.mono hHG)).isClosed.closure_eq] using he
  have himage : f '' jordanInterior H = jordanInterior K :=
    open_eq_jordan_of_frontier K (ho _ (jordanInterior_isOpen H) (subset_closure.trans hHG))
      ((hPc.image_of_continuousOn (hc.mono hHG)).isBounded.subset (image_mono subset_closure))
      ((isConnected_jordanInterior H).nonempty.image f) himagefront
  exact ⟨K, himage, by rw [← hreg, himage], hfront⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
theorem inversion_preimage_unitDisk :
    CannonMobius.inversion ⁻¹' (((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1) =
      (((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) 1)ᶜ := by
  ext p
  change OMA.S_arxiv_2603_15098.sphereInv p ∈ ((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1 ↔ _
  cases p using OnePoint.rec with
  | infty => simp [CannonMobius.inv_infty]
  | coe z =>
    by_cases hz : z = 0
    · subst z
      simp [CannonMobius.inv_zero]
    · have he : OMA.S_arxiv_2603_15098.sphereInv (z : Sphere) = ((z⁻¹ : ℂ) : Sphere) := by
        simp [OMA.S_arxiv_2603_15098.sphereInv, hz]
      rw [he]
      simpa only [OnePoint.coe_injective.mem_set_image, mem_ball, dist_zero_right,
        mem_compl_iff, mem_closedBall, not_le, norm_inv] using
        (inv_lt_one₀ (norm_pos_iff.mpr hz))
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
lemma isSimplyConnected_sphere_jordan_exterior (H : ℂ ≃ₜ ℂ) :
    IsSimplyConnected (closedTerminalCap H)ᶜ := by
  let e : Sphere ≃ₜ Sphere := H.onePointCongr.symm.trans CannonMobius.inversion
  have hpre : e ⁻¹' (((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1) =
      (closedTerminalCap H)ᶜ := by
    change H.onePointCongr.symm ⁻¹' (CannonMobius.inversion ⁻¹'
      (((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1)) = _
    rw [inversion_preimage_unitDisk,preimage_compl,← H.onePointCongr.image_eq_preimage_symm]
    congr 1
    simp only [closedTerminalCap,closure_jordanInterior,image_image,
      Homeomorph.onePointCongr_apply,OnePoint.map_some]
  have hball : IsSimplyConnected (ball (0 : ℂ) 1) := by
    let : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace (nonempty_ball.mpr zero_lt_one)
    change SimplyConnectedSpace (ball (0 : ℂ) 1)
    infer_instance
  rw [← hpre]
  exact e.isSimplyConnected_preimage.mpr
    (OnePoint.isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image.mpr hball)
lemma finite_chart_simplyConnected {S : Set Sphere} (hS : IsSimplyConnected S)
    (hi : ∞ ∉ S) : IsSimplyConnected (((↑) : ℂ → Sphere) ⁻¹' S) := by
  apply OnePoint.isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image.mp
  rw [image_preimage_eq_of_subset]
  · exact hS
  · intro x hx
    cases x using OnePoint.rec with
    | infty => exact (hi hx).elim
    | coe z => exact ⟨z,rfl⟩
lemma finite_chart_proper_of_complement_nontrivial {S : Set Sphere}
    (hS : Sᶜ.Nontrivial) : ((↑) : ℂ → Sphere) ⁻¹' S ≠ univ := by
  intro he
  have hsub : Sᶜ ⊆ {∞} := by
    intro x hx
    cases x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have hz : z ∈ ((↑) : ℂ → Sphere) ⁻¹' S := he.symm ▸ mem_univ z
      exact (hx hz).elim
  exact hS.not_subsingleton (fun _ hx _ hy => (mem_singleton_iff.mp (hsub hx)).trans (mem_singleton_iff.mp (hsub hy)).symm)
def jordanExteriorPlane (H : ℂ ≃ₜ ℂ) : Set ℂ :=
  ((↑) : ℂ → Sphere) ⁻¹'
    (pointToInfinity ((H 0 : ℂ) : Sphere) '' (closedTerminalCap H)ᶜ)
lemma jordan_exterior_plane_data (H : ℂ ≃ₜ ℂ) :
    IsOpen (jordanExteriorPlane H) ∧ IsSimplyConnected (jordanExteriorPlane H) ∧
      jordanExteriorPlane H ≠ univ ∧ (0 : ℂ) ∈ jordanExteriorPlane H := by
  let N := pointToInfinity ((H 0 : ℂ) : Sphere)
  have hcenter : ((H 0 : ℂ) : Sphere) ∈ closedTerminalCap H := by
    refine ⟨H 0,?_,rfl⟩
    rw [closure_jordanInterior]
    exact ⟨0,by simp,rfl⟩
  have hno : ∞ ∉ N '' (closedTerminalCap H)ᶜ := by
    rintro ⟨p,hp,he⟩
    have heq : p=((H 0 : ℂ) : Sphere) := N.injective
      (he.trans (pointToInfinity_apply_self _).symm)
    exact hp (heq.symm ▸ hcenter)
  have hnon : (N '' (closedTerminalCap H)ᶜ)ᶜ.Nontrivial := by
    rw [← N.image_compl,compl_compl]
    exact (nontrivial_closedTerminalCap H).image N.injective
  refine ⟨(N.isOpenMap _ (isCompact_closedTerminalCap H).isClosed.isOpen_compl).preimage
    OnePoint.continuous_coe, finite_chart_simplyConnected
      (N.isSimplyConnected_image.mpr (isSimplyConnected_sphere_jordan_exterior H)) hno,
    finite_chart_proper_of_complement_nontrivial hnon,?_⟩
  change ((0 : ℂ) : Sphere) ∈ N '' (closedTerminalCap H)ᶜ
  refine ⟨∞,?_,?_⟩
  · rintro ⟨z,_hz,he⟩
    exact OnePoint.coe_ne_infty z he
  · change CannonMobius.inversion (affineSphere 1 (-(H 0)) one_ne_zero ∞) = ((0 : ℂ) : Sphere)
    exact CannonMobius.inv_infty
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
section
open Set Function Metric
noncomputable section
namespace S_arxiv_2603_15098
structure NormalizedDiskEmbedding (U : Set ℂ) (a : ℂ) (f : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ f U
  injective : InjOn f U
  mapsTo : MapsTo f U (ball 0 1)
  at_base : f a=0
lemma exists_normalized_disk_embedding {U : Set ℂ} (hU : IsOpen U)
    (hc : IsSimplyConnected U) (hproper : U ≠ univ) {a : ℂ} (ha : a ∈ U) :
    ∃ f : ℂ → ℂ, NormalizedDiskEmbedding U a f ∧ deriv f a ≠ 0 := by
  obtain ⟨f,hmap,hinj,hd⟩ := Complex.koebeDiskSeed hU hc hproper
  let g : ℂ → ℂ := fun z => (f z-f a)/2
  have hdiff : DifferentiableOn ℂ f U := fun z hz =>
    (differentiableAt_of_deriv_ne_zero (hd z hz)).differentiableWithinAt
  have hg : NormalizedDiskEmbedding U a g := by
    refine ⟨hdiff.sub_const (f a) |>.div_const 2,?_,?_,?_⟩
    · intro x hx y hy he
      apply hinj hx hy
      change (f x-f a)/2=(f y-f a)/2 at he
      have hh := (div_left_inj' (by norm_num : (2:ℂ)≠0)).mp he
      linear_combination hh
    · intro z hz
      apply mem_ball_zero_iff.mpr
      change ‖(f z-f a)/2‖<1
      rw [norm_div]
      have hza : ‖f z‖<1 := mem_ball_zero_iff.mp (hmap hz)
      have haa : ‖f a‖<1 := mem_ball_zero_iff.mp (hmap ha)
      have hb := norm_sub_le (f z) (f a)
      norm_num
      linarith
    · dsimp [g]
      simp
  refine ⟨g,hg,?_⟩
  have hdg : HasDerivAt g (deriv f a/2) a :=
    ((differentiableAt_of_deriv_ne_zero (hd a ha)).hasDerivAt.sub_const (f a)).div_const 2
  rw [hdg.deriv]
  exact div_ne_zero (hd a ha) (by norm_num)
lemma normalized_disk_derivative_bound {U : Set ℂ} {a : ℂ} {f : ℂ → ℂ}
    (hf : NormalizedDiskEmbedding U a f) {r : ℝ} (hr : 0<r) (hball : ball a r ⊆ U) :
    ‖deriv f a‖≤1/r := by
  apply Complex.norm_deriv_le_div_of_mapsTo_ball (hf.holomorphic.mono hball) _ hr
  intro z hz
  rw [hf.at_base]
  exact ball_subset_closedBall (hf.mapsTo (hball hz))
end S_arxiv_2603_15098
end
end
end OMA
end
section
namespace OMA
open Set Function Filter Topology
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
theorem exists_montel_exhaustion_cutoffs (D : ℕ → Set ℂ)
    (hD : ∀ n, IsOpen (D n)) (hmono : Monotone D) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ φ : ℕ → C(ℂ, ℝ),
      (∀ n x, φ n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, tsupport (φ n) ⊆ D (s n)) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ ⋃ n, D n →
        ∀ᶠ n in atTop, ∀ x ∈ K, φ n x = 1) := by
  let U := ⋃ n, D n
  have hU : IsOpen U := isOpen_iUnion hD
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K : CompactExhaustion U := CompactExhaustion.choice U
  have hK (n : ℕ) : IsCompact (((↑) : U → ℂ) '' K n) :=
    (K.isCompact n).image continuous_subtype_val
  have hKU (n : ℕ) : ((↑) : U → ℂ) '' K n ⊆ ⋃ n, D n := by
    rintro z ⟨x,_,rfl⟩
    exact x.property
  choose m hm using (fun n => (hK n).elim_directed_cover D hD (hKU n) hmono.directed_le)
  let s : ℕ → ℕ := Nat.rec (m 0) (fun n k => max (k+1) (m (n+1)))
  have hs : StrictMono s := strictMono_nat_of_lt_succ (fun n => by
    change s n < max (s n+1) (m (n+1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
  have hms (n : ℕ) : m n ≤ s n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hKn (n : ℕ) : ((↑) : U → ℂ) '' K n ⊆ D (s n) :=
    (hm n).trans (hmono (hms n))
  choose φ hone _ hsupp hrange using (fun n =>
    exists_continuousMap_one_of_isCompact_subset_isOpen (hK n) (hD (s n)) (hKn n))
  refine ⟨s,hs,φ,hrange,hsupp,?_⟩
  intro L hL hLU
  have hLc : IsCompact (((↑) : U → ℂ) ⁻¹' L) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hL
      (by simpa only [Subtype.range_coe] using hLU)
  obtain ⟨N,hN⟩ := K.exists_superset_of_isCompact hLc
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x hx
  apply hone n
  exact ⟨⟨x,hLU hx⟩,K.subset hn (hN hx),rfl⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
theorem equicontinuous_cutoffs_of_local_holomorphic_bounds
    {U : Set ℂ} (F : ℕ → ℂ → ℂ) (G : ℕ → C(ℂ, ℂ))
    (hlocal : ∀ x ∈ U, ∃ r > 0, ∃ M > 0, ∀ᶠ n in atTop,
      DifferentiableOn ℂ (F n) (ball x r) ∧
      (∀ z ∈ ball x r, ‖F n z‖ ≤ M) ∧ EqOn (G n) (F n) (ball x r)) :
    Equicontinuous (fun n (x : U) => G n x) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨r,hr,M,hM,hlocal⟩ := hlocal x x.property
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlocal
  have hL : 0 < 2*M/r := div_pos (mul_pos (by norm_num) hM) hr
  have hinit : ∀ᶠ y : U in 𝓝 x, ∀ i : Fin N, dist (G i x) (G i y) < ε := by
    apply eventually_all.mpr
    intro i
    have hg : Tendsto (fun y : U => G i y) (𝓝 x) (𝓝 (G i x)) :=
      ((G i).continuous.comp continuous_subtype_val).tendsto x
    have hc : Tendsto (fun _ : U => G i x) (𝓝 x) (𝓝 (G i x)) := tendsto_const_nhds
    have ht := hc.dist hg
    have ht' : Tendsto (fun y : U => dist (G i x) (G i y)) (𝓝 x) (𝓝 0) := by
      simpa only [dist_self] using ht
    exact ht'.eventually (gt_mem_nhds hε)
  have hδ : 0 < min r (ε/(2*M/r)) := lt_min hr (div_pos hε hL)
  filter_upwards [hinit,ball_mem_nhds x hδ] with y hyinit hy
  intro n
  by_cases hn : n < N
  · exact hyinit ⟨n,hn⟩
  obtain ⟨hd,hb,he⟩ := hN n (Nat.le_of_not_gt hn)
  have hyc : dist (y : ℂ) (x : ℂ) < min r (ε/(2*M/r)) := hy
  have hyr : (y : ℂ) ∈ ball (x : ℂ) r := lt_of_lt_of_le hyc (min_le_left _ _)
  have hxr : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  have hm : MapsTo (F n) (ball (x : ℂ) r) (closedBall (F n x) (2*M)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb z hz,hb x hxr])
  rw [he hxr,he hyr,dist_comm]
  calc
    dist (F n y) (F n x) ≤ (2*M/r)*dist (y : ℂ) x :=
      Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hyr
    _ < (2*M/r)*(ε/(2*M/r)) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le hyc (min_le_right _ _)) hL
    _ = ε := mul_div_cancel₀ ε hL.ne'
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
theorem exists_montel_continuous_family (D : ℕ → Set ℂ) (F : ℕ → ℂ → ℂ)
    (hD : ∀ n, IsOpen (D n)) (hmono : Monotone D)
    (hF : ∀ n, DifferentiableOn ℂ (F n) (D n))
    (hbound : ∀ K : Set ℂ, IsCompact K → K ⊆ ⋃ n, D n →
      ∃ M : ℝ, ∀ n z, z ∈ K → z ∈ D n → ‖F n z‖ ≤ M) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ G : ℕ → C(ℂ, ℂ),
      (∀ K : Set ℂ, IsCompact K → K ⊆ ⋃ n, D n →
        ∀ᶠ n in atTop, EqOn (G n) (F (s n)) K) ∧
      Equicontinuous (fun n (x : ⋃ n, D n) => G n x) ∧
      (∀ x : ⋃ n, D n, ∃ B : ℝ, ∀ n, ‖G n x‖ ≤ B) := by
  obtain ⟨s,hs,φ,hφ,hφD,hφone⟩ := exists_montel_exhaustion_cutoffs D hD hmono
  have hcont (n : ℕ) : Continuous (fun z => φ n z • F (s n) z) := by
    apply ((φ n).continuous.continuousOn.smul (hF (s n)).continuousOn).continuous_of_tsupport_subset
      (hD (s n))
    exact (tsupport_smul_subset_left (f := (φ n : ℂ → ℝ)) (g := F (s n))).trans (hφD n)
  let G : ℕ → C(ℂ, ℂ) := fun n => ⟨fun z => φ n z • F (s n) z,hcont n⟩
  have heq (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ⋃ n, D n) :
      ∀ᶠ n in atTop, EqOn (G n) (F (s n)) K := by
    filter_upwards [hφone K hK hKU] with n hn
    intro z hz
    change φ n z • F (s n) z = F (s n) z
    rw [hn z hz,one_smul]
  refine ⟨s,hs,G,heq,?_,?_⟩
  · apply equicontinuous_cutoffs_of_local_holomorphic_bounds (fun n => F (s n)) G
    intro x hx
    obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.mp (isOpen_iUnion hD) x hx
    let r := δ/2
    have hr : 0 < r := half_pos hδ
    have hrδ : r < δ := by dsimp [r]; linarith
    have hbU : closedBall x r ⊆ ⋃ n, D n :=
      (closedBall_subset_ball hrδ).trans hδU
    obtain ⟨M,hM⟩ := hbound (closedBall x r) (isCompact_closedBall x r) hbU
    refine ⟨r,hr,|M|+1,by positivity,?_⟩
    filter_upwards [hφone (closedBall x r) (isCompact_closedBall x r) hbU] with n hn
    have hbD : closedBall x r ⊆ D (s n) := by
      intro z hz
      apply hφD n
      apply subset_closure
      change φ n z ≠ 0
      rw [hn z hz]
      exact one_ne_zero
    refine ⟨(hF (s n)).mono (ball_subset_closedBall.trans hbD),?_,?_⟩
    · intro z hz
      have hm := hM (s n) z (ball_subset_closedBall hz) (hbD (ball_subset_closedBall hz))
      linarith [le_abs_self M]
    · intro z hz
      change φ n z • F (s n) z = F (s n) z
      rw [hn z (ball_subset_closedBall hz),one_smul]
  · intro x
    obtain ⟨M,hM⟩ := hbound {x.val} isCompact_singleton (singleton_subset_iff.mpr x.property)
    refine ⟨max 0 M,?_⟩
    intro n
    by_cases hx : x.val ∈ D (s n)
    · change ‖φ n x.val • F (s n) x.val‖ ≤ max 0 M
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ n x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφ n x).2).trans
        ((hM (s n) x (mem_singleton _) hx).trans (le_max_right _ _))
    · have hz : φ n x.val = 0 := by
        by_contra hn
        exact hx (hφD n (subset_closure hn))
      change ‖φ n x.val • F (s n) x.val‖ ≤ max 0 M
      rw [hz,zero_smul,norm_zero]
      exact le_max_left _ _
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Topology
open scoped Topology UniformConvergence
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
theorem locally_uniform_complex_subsequence {U : Set ℂ} (hU : IsOpen U)
    (f : ℕ → C(U, ℂ)) (he : Equicontinuous (fun n z => f n z))
    (hb : ∀ z : U, ∃ B : ℝ, ∀ n, ‖f n z‖ ≤ B) :
    ∃ (v : C(U, ℂ)) (s : ℕ → ℕ), StrictMono s ∧
      TendstoLocallyUniformly (fun n z => f (s n) z) v atTop := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let S : Set C(U, ℂ) := range f
  let chooseIndex : S → ℕ := fun g => Classical.choose g.property
  have hchoose (g : S) : f (chooseIndex g) = g := Classical.choose_spec g.property
  have hse : Equicontinuous (fun g : S => ((g : C(U, ℂ)) : U → ℂ)) := by
    have hh := he.comp chooseIndex
    convert (postTransparency := .instances) hh using 1
    funext g z
    exact congrArg (fun a : C(U, ℂ) => a z) (hchoose g).symm
  have hcover : ⋃₀ {K : Set U | IsCompact K} = univ := by
    apply eq_univ_of_forall
    intro z
    exact mem_sUnion.mpr ⟨{z},isCompact_singleton,mem_singleton z⟩
  let : T2Space (U →ᵤ[{K : Set U | IsCompact K}] ℂ) :=
    UniformOnFun.t2Space_of_covering hcover
  have hclosed : IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set U | IsCompact K} ∘
        (fun g : C(U, ℂ) => (g : U → ℂ))) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hc : IsCompact (closure S) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun K hK => hK) hclosed
      (fun K _ => hse.equicontinuousOn K) (fun _ _ z _ => by
        obtain ⟨B,hB⟩ := hb z
        refine ⟨Metric.closedBall 0 B,isCompact_closedBall _ _,?_⟩
        rintro g ⟨n,rfl⟩
        simpa only [Metric.mem_closedBall,dist_zero_right] using hB n)
  obtain ⟨v,_,s,hs,hv⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨v,s,hs,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hv⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem montelExhaustion : MontelExhaustion := by
  classical
  intro D F hD hmono hF hbound
  obtain ⟨s,hs,G,heq,he,hb⟩ := exists_montel_continuous_family D F hD hmono hF hbound
  let U := ⋃ n, D n
  have hU : IsOpen U := isOpen_iUnion hD
  let H : ℕ → C(U, ℂ) := fun n => (G n).comp ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨v,t,ht,hv⟩ := locally_uniform_complex_subsequence hU H he hb
  let f : ℂ → ℂ := fun z => if hz : z ∈ U then v ⟨z,hz⟩ else 0
  have hf : (f ∘ ((↑) : U → ℂ)) = v := by
    funext z
    simp only [Function.comp_apply,f,dif_pos z.property]
  have hlim : TendstoLocallyUniformlyOn (fun n => G (t n)) f atTop U := by
    apply tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr
    rw [hf]
    exact hv
  refine ⟨s ∘ t,f,hs.comp ht,?_⟩
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
  intro K hKU hK
  have hKlim := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim K hKU hK
  exact hKlim.congr (ht.tendsto_atTop.eventually (heq K hK hKU))
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
theorem nonzero_limit_center_of_nonzero_circle
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn f (sphere c r))
    (hF : ∀ᶠ n in atTop, DiffContOnCl ℂ (F n) (ball c r) ∧
      ∀ z ∈ closedBall c r, F n z ≠ 0)
    (hlim : TendstoUniformlyOn F f atTop (sphere c r))
    (hcenter : Tendsto (fun n => F n c) atTop (𝓝 (f c)))
    (hboundary : ∀ z ∈ sphere c r, f z ≠ 0) : f c ≠ 0 := by
  intro hz
  obtain ⟨a,ha,hbound⟩ := (isCompact_sphere c r).exists_forall_le' hcont.norm
    (fun z hz => norm_pos_iff.mpr (hboundary z hz))
  have hu := Metric.tendstoUniformlyOn_iff.mp hlim (a/2) (half_pos ha)
  have hs : ∀ᶠ n in atTop, ‖F n c‖ < a/2 := by
    have ht := hcenter.norm
    rw [hz,norm_zero] at ht
    exact ht.eventually (gt_mem_nhds (half_pos ha))
  obtain ⟨n,hn,hu,hs⟩ := (hF.and (hu.and hs)).exists
  have hnz := hn.2 c (mem_closedBall_self hr.le)
  have hd : DiffContOnCl ℂ (fun z => (F n z)⁻¹) (ball c r) :=
    hn.1.inv (fun z hz => hn.2 z (closure_ball_subset_closedBall hz))
  have hmax : ‖(F n c)⁻¹‖ ≤ (a/2)⁻¹ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (by
      intro z hz
      rw [frontier_ball c hr.ne'] at hz
      have he := hu z hz
      have hb := hbound z hz
      have hlo : a/2 ≤ ‖F n z‖ := by
        have hd := norm_le_norm_add_norm_sub (F n z) (f z)
        rw [← dist_eq_norm,dist_comm (F n z)] at hd
        linarith
      rw [norm_inv]
      exact (inv_le_inv₀ (norm_pos_iff.mpr (hn.2 z (sphere_subset_closedBall hz)))
        (half_pos ha)).mpr hlo)
      (subset_closure (mem_ball_self hr))
  rw [norm_inv] at hmax
  have hlo := (inv_le_inv₀ (norm_pos_iff.mpr hnz) (half_pos ha)).mp hmax
  exact (not_lt_of_ge hlo) hs
theorem hurwitzZeroFreeLimit : HurwitzZeroFreeLimit := by
  intro D F f hD hconn hF hlim
  have hd : DifferentiableOn ℂ f D := hlim.differentiableOn (hF.mono (fun _ h => h.1)) hD
  have ha := hd.analyticOnNhd hD
  by_cases hzall : ∀ z ∈ D, f z = 0
  · exact Or.inl hzall
  right
  intro c hc hz
  have hn : ∀ᶠ z in 𝓝[≠] c, f z ≠ 0 := by
    rcases (ha c hc).eventually_eq_zero_or_eventually_ne_zero with he | hn
    · exact (hzall (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn.isPreconnected hc he)).elim
    · exact hn
  obtain ⟨ε,hε,hεn⟩ := Metric.mem_nhdsWithin_iff.mp hn
  obtain ⟨δ,hδ,hδD⟩ := Metric.isOpen_iff.mp hD c hc
  let r := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min hε hδ)
  have hrε : r < ε := by dsimp [r]; have := min_le_left ε δ; linarith
  have hrδ : r < δ := by dsimp [r]; have := min_le_right ε δ; linarith
  have hbD : closedBall c r ⊆ D := fun z hz => hδD (closedBall_subset_ball hrδ hz)
  have hnz : ∀ z ∈ sphere c r, f z ≠ 0 := by
    intro z hz
    apply hεn
    refine ⟨closedBall_subset_ball hrε (sphere_subset_closedBall hz),?_⟩
    change z ≠ c
    intro he
    have hh := mem_sphere.mp hz
    rw [he,dist_self] at hh
    exact hr.ne' hh.symm
  have hfseq : ∀ᶠ n in atTop, DiffContOnCl ℂ (F n) (ball c r) ∧
      ∀ z ∈ closedBall c r, F n z ≠ 0 := hF.mono (fun n hn =>
    ⟨DiffContOnCl.mk_ball (hn.1.mono (ball_subset_closedBall.trans hbD))
      (hn.1.continuousOn.mono hbD),fun z hz => hn.2 z (hbD hz)⟩)
  have hU : TendstoUniformlyOn F f atTop (sphere c r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere c r)).mp
      (hlim.mono (sphere_subset_closedBall.trans hbD))
  exact nonzero_limit_center_of_nonzero_circle hr
    (hd.continuousOn.mono (sphere_subset_closedBall.trans hbD)) hfseq hU (hlim.tendsto_at hc) hnz hz
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem hurwitzUnivalentLimit : HurwitzUnivalentLimit := by
  intro D F f hD hconn hF hlim hnonconstant
  have hd : DifferentiableOn ℂ f D := hlim.differentiableOn (hF.mono (fun _ h => h.1)) hD
  have ha := hd.analyticOnNhd hD
  intro x hx y hy heq
  by_contra hxy
  have hop : IsOpen (D ∩ {y}ᶜ) := hD.inter isClosed_singleton.isOpen_compl
  have hx' : x ∈ D ∩ {y}ᶜ := ⟨hx,hxy⟩
  obtain ⟨r,hr,hrD⟩ := Metric.isOpen_iff.mp hop x hx'
  have hbD : ball x r ⊆ D := fun z hz => (hrD hz).1
  have hseq : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun z => F n z-F n y) (ball x r) ∧
        ∀ z ∈ ball x r, F n z-F n y ≠ 0 := by
    filter_upwards [hF] with n hn
    refine ⟨(hn.1.mono hbD).sub_const (F n y),?_⟩
    intro z hz he
    have hh : z = y := hn.2 (hbD hz) hy (sub_eq_zero.mp he)
    exact (hrD hz).2 hh
  have hconst : TendstoLocallyUniformlyOn (fun n (_ : ℂ) => F n y)
      (fun _ => f y) atTop (ball x r) :=
    ((hlim.tendsto_at hy).tendstoUniformlyOn_const (ball x r)).tendstoLocallyUniformlyOn
  have hsub : TendstoLocallyUniformlyOn (fun n z => F n z-F n y)
      (fun z => f z-f y) atTop (ball x r) := (hlim.mono hbD).sub hconst
  rcases hurwitzZeroFreeLimit (ball x r) (fun n z => F n z-F n y)
    (fun z => f z-f y) isOpen_ball (Metric.isConnected_ball hr) hseq hsub with hz | hn
  · have hzero : (fun z => f z-f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [ball_mem_nhds x hr] with z hzr
      exact hz z hzr
    have hall := (ha.sub analyticOnNhd_const).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hconn.isPreconnected hx hzero
    exact hnonconstant ⟨f y,fun z hz => sub_eq_zero.mp (hall hz)⟩
  · exact hn x (mem_ball_self hr) (sub_eq_zero.mpr heq)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma exists_extremal_normalized_disk_embedding {U : Set ℂ}
    (hU : IsOpen U) (hc : IsConnected U) {a : ℂ} (ha : a ∈ U)
    (hseed : ∃ f : ℂ → ℂ, NormalizedDiskEmbedding U a f ∧ deriv f a ≠ 0) :
    ∃ f : ℂ → ℂ, NormalizedDiskEmbedding U a f ∧ deriv f a ≠ 0 ∧
      ∀ g : ℂ → ℂ, NormalizedDiskEmbedding U a g → ‖deriv g a‖≤‖deriv f a‖ := by
  let S : Set ℝ := {t | ∃ f : ℂ → ℂ, NormalizedDiskEmbedding U a f ∧ ‖deriv f a‖=t}
  obtain ⟨f₀,h₀,hd₀⟩ := hseed
  have hS : S.Nonempty := ⟨‖deriv f₀ a‖,f₀,h₀,rfl⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hbound : BddAbove S := by
    refine ⟨1/r,?_⟩
    rintro t ⟨f,hf,rfl⟩
    exact normalized_disk_derivative_bound hf hr hball
  have hpos : 0<sSup S := lt_of_lt_of_le (norm_pos_iff.mpr hd₀)
    (le_csSup hbound ⟨f₀,h₀,rfl⟩)
  obtain ⟨u,_hu,hu,huS⟩ := exists_seq_tendsto_sSup hS hbound
  choose F hF hderiv using huS
  obtain ⟨s,f,hs,hlim⟩ := montelExhaustion (fun _ => U) F (fun _ => hU)
    monotone_const (fun n => (hF n).holomorphic) (by
      intro K _hK hKU
      refine ⟨1,?_⟩
      intro n z _hz hzU
      exact (mem_ball_zero_iff.mp ((hF n).mapsTo hzU)).le)
  simp only [iUnion_const] at hlim
  have hhol : DifferentiableOn ℂ f U := hlim.differentiableOn
    (Eventually.of_forall (fun n => (hF (s n)).holomorphic)) hU
  have hderivlim := (hlim.deriv
    (Eventually.of_forall (fun n => (hF (s n)).holomorphic)) hU).tendsto_at ha
  have hext : ‖deriv f a‖=sSup S := by
    apply tendsto_nhds_unique hderivlim.norm
    have hseq : (fun n => ‖deriv (F (s n)) a‖) = u ∘ s := by
      funext n
      exact hderiv (s n)
    change Tendsto (fun n => ‖deriv (F (s n)) a‖) atTop (𝓝 (sSup S))
    rw [hseq]
    exact hu.comp hs.tendsto_atTop
  have hdn : deriv f a ≠ 0 := norm_pos_iff.mp (by rw [hext]; exact hpos)
  have hnotconst : ¬∃ c : ℂ, ∀ z ∈ U, f z=c := by
    rintro ⟨c,hc⟩
    have he : f =ᶠ[𝓝 a] (fun _ => c) := by
      filter_upwards [hU.mem_nhds ha] with z hz
      exact hc z hz
    exact hdn (by rw [he.deriv_eq,deriv_const])
  have hfa : f a=0 := by
    have h := hlim.tendsto_at ha
    have he : (fun n => F (s n) a) = (fun _ => (0:ℂ)) := by
      funext n
      exact (hF (s n)).at_base
    rw [he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hnorm (z : ℂ) (hz : z ∈ U) : ‖f z‖≤1 := by
    apply le_of_tendsto (hlim.tendsto_at hz).norm
    exact Eventually.of_forall (fun n => (mem_ball_zero_iff.mp ((hF (s n)).mapsTo hz)).le)
  have hmap : MapsTo f U (ball 0 1) := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    by_contra hh
    have he : ‖f z‖=1 := le_antisymm (hnorm z hz) (le_of_not_gt hh)
    have hm : IsMaxOn (norm ∘ f) U z := fun w hw => (hnorm w hw).trans he.ge
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      hc.isPreconnected hU hhol hz hm
    have heq := hconst ha
    rw [hfa] at heq
    change (0 : ℂ)=f z at heq
    have hhzero : ‖f z‖=0 := by rw [← heq]; simp
    linarith
  refine ⟨f,⟨hhol,?_,hmap,hfa⟩,hdn,?_⟩
  · exact hurwitzUnivalentLimit U (fun n => F (s n)) f hU hc
      (Eventually.of_forall (fun n => ⟨(hF (s n)).holomorphic,(hF (s n)).injective⟩))
      hlim hnotconst
  · intro g hg
    rw [hext]
    exact le_csSup hbound ⟨g,hg,rfl⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
noncomputable section
namespace S_arxiv_2603_15098
def diskFractionalMap (b z : ℂ) : ℂ := (z-b)/(1-star b*z)
lemma diskFractionalMap_denom_ne_zero {b z : ℂ} (hb : ‖b‖<1) (hz : ‖z‖<1) :
    1-star b*z ≠ 0 := by
  intro h
  have he : star b*z=1 := (sub_eq_zero.mp h).symm
  have hn : ‖star b*z‖<1 := by
    rw [norm_mul,norm_star]
    nlinarith [norm_nonneg b,norm_nonneg z]
  rw [he,norm_one] at hn
  exact (lt_irrefl _ hn)
lemma diskFractionalMap_norm_identity (b z : ℂ) :
    ‖1-star b*z‖^2-‖z-b‖^2=(1-‖b‖^2)*(1-‖z‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring
lemma diskFractionalMap_mem_ball {b z : ℂ} (hb : ‖b‖<1) (hz : ‖z‖<1) :
    ‖diskFractionalMap b z‖<1 := by
  have hd := diskFractionalMap_denom_ne_zero hb hz
  have hb' : 0<1-‖b‖^2 := by nlinarith [norm_nonneg b]
  have hz' : 0<1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have he := diskFractionalMap_norm_identity b z
  have hn : ‖z-b‖<‖1-star b*z‖ := by
    nlinarith [mul_pos hb' hz', norm_nonneg (z-b),norm_nonneg (1-star b*z)]
  simpa only [diskFractionalMap,norm_div,div_lt_one (norm_pos_iff.mpr hd)] using hn
lemma diskFractionalMap_hasDerivAt {b z : ℂ} (hb : ‖b‖<1) (hz : ‖z‖<1) :
    HasDerivAt (diskFractionalMap b)
      ((1-star b*b)/(1-star b*z)^2) z := by
  have hd := diskFractionalMap_denom_ne_zero hb hz
  have h := ((hasDerivAt_id z).sub_const b).div
    ((hasDerivAt_const z 1).sub ((hasDerivAt_id z).const_mul (star b))) hd
  convert (postTransparency := .instances) h using 1
  · rfl
  · dsimp
    ring
lemma diskFractionalMap_injective {b : ℂ} (hb : ‖b‖<1) :
    InjOn (diskFractionalMap b) (ball 0 1) := by
  intro x hx y hy he
  have hx' := diskFractionalMap_denom_ne_zero hb (mem_ball_zero_iff.mp hx)
  have hy' := diskFractionalMap_denom_ne_zero hb (mem_ball_zero_iff.mp hy)
  have hb' := diskFractionalMap_denom_ne_zero hb hb
  have he' := (div_eq_div_iff hx' hy').mp he
  have hf : (x-y)*(1-star b*b)=0 := by
    calc
      (x-y)*(1-star b*b) = (x-b)*(1-star b*y)-(y-b)*(1-star b*x) := by ring
      _ = 0 := sub_eq_zero.mpr he'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hb')
@[simp] lemma diskFractionalMap_self {b : ℂ} : diskFractionalMap b b=0 := by
  simp [diskFractionalMap]
@[simp] lemma diskFractionalMap_zero {b : ℂ} : diskFractionalMap b 0 = -b := by
  simp [diskFractionalMap]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma exists_root_disk_competitor {U : Set ℂ} (hU : IsOpen U)
    (hc : IsSimplyConnected U) {a : ℂ} {f : ℂ → ℂ}
    (hf : NormalizedDiskEmbedding U a f) {b : ℂ} (hb : ‖b‖<1)
    (hmiss : b ∉ f '' U) :
    ∃ r : ℂ → ℂ, ContinuousOn r U ∧ InjOn r U ∧ MapsTo r U (ball 0 1) ∧
      (∀ z, r z^2=diskFractionalMap b (f z)) ∧
      (∀ z ∈ U, r z ≠ 0) ∧
      (∀ z ∈ U, HasDerivAt r
        (((1-star b*b)/(1-star b*f z)^2*deriv f z)/(2*r z)) z) ∧
      r a^2 = -b := by
  let g := diskFractionalMap b ∘ f
  have hg (z : ℂ) (hz : z ∈ U) : HasDerivAt g
      ((1-star b*b)/(1-star b*f z)^2*deriv f z) z :=
    (diskFractionalMap_hasDerivAt hb (mem_ball_zero_iff.mp (hf.mapsTo hz))).comp z
      ((hf.holomorphic z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hgcont : ContinuousOn g U := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hgnz (z : ℂ) (hz : z ∈ U) : g z ≠ 0 := by
    intro he
    have hden := diskFractionalMap_denom_ne_zero hb (mem_ball_zero_iff.mp (hf.mapsTo hz))
    have he' : f z-b=0 := (div_eq_zero_iff.mp he).resolve_right hden
    exact hmiss ⟨z,hz,sub_eq_zero.mp he'⟩
  obtain ⟨r,hr,hpow⟩ := Complex.exists_continuousOn_pow_eq hc hU hgcont (by
    rintro ⟨z,hz,he⟩
    exact hgnz z hz he) (by norm_num : (2:ℕ)≠0)
  have hrnz (z : ℂ) (hz : z ∈ U) : r z ≠ 0 := by
    intro he
    have hh := hpow z
    rw [he,zero_pow (by norm_num)] at hh
    exact hgnz z hz hh.symm
  refine ⟨r,hr,?_,?_,hpow,hrnz,?_,?_⟩
  · intro x hx y hy he
    apply hf.injective hx hy
    apply diskFractionalMap_injective hb (hf.mapsTo hx) (hf.mapsTo hy)
    change g x=g y
    rw [← hpow x,← hpow y,he]
  · intro z hz
    apply mem_ball_zero_iff.mpr
    have hh : ‖r z‖^2=‖g z‖ := by rw [← norm_pow,hpow]
    have hlt := diskFractionalMap_mem_ball hb (mem_ball_zero_iff.mp (hf.mapsTo hz))
    change ‖g z‖<1 at hlt
    nlinarith [norm_nonneg (r z)]
  · intro z hz
    have hp : HasDerivAt (fun w : ℂ => w^2) (2*r z) (r z) := by
      simpa using hasDerivAt_pow 2 (r z)
    exact hp.of_comp_left (hr.continuousAt (hU.mem_nhds hz)) (hg z hz)
      (mul_ne_zero (by norm_num) (hrnz z hz)) (Filter.Eventually.of_forall hpow)
  · simpa only [g,Function.comp_apply,hf.at_base,diskFractionalMap_zero] using hpow a
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
noncomputable section
namespace S_arxiv_2603_15098
lemma disk_root_gain {t : ℝ} (ht0 : 0<t) (ht1 : t<1) :
    1 < (1-t^4)/((1-t^2)*(2*t)) := by
  have hd : 0<1-t^2 := by nlinarith
  have he : (1-t^4)/((1-t^2)*(2*t)) = (1+t^2)/(2*t) := by
    field_simp [ne_of_gt hd,ne_of_gt ht0]
    ring
  rw [he,lt_div_iff₀ (by positivity : 0<2*t)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht1.ne)]
lemma norm_one_sub_star_mul {z : ℂ} (hz : ‖z‖<1) :
    ‖1-star z*z‖=1-‖z‖^2 := by
  have hp : 0<1-‖z‖^2 := by nlinarith [norm_nonneg z]
  rw [Complex.star_def,Complex.conj_mul']
  simp only [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
set_option maxHeartbeats 480000 in
lemma improve_disk_embedding_of_omitted_value {U : Set ℂ}
    (hU : IsOpen U) (hc : IsSimplyConnected U) {a : ℂ} (ha : a ∈ U)
    {f : ℂ → ℂ} (hf : NormalizedDiskEmbedding U a f) (hdf : deriv f a ≠ 0)
    {b : ℂ} (hb : ‖b‖<1) (hmiss : b ∉ f '' U) :
    ∃ g : ℂ → ℂ, NormalizedDiskEmbedding U a g ∧ ‖deriv f a‖<‖deriv g a‖ := by
  obtain ⟨r,_hrcont,hrinj,hrmap,_hpow,hrnz,hrderiv,hbase⟩ :=
    exists_root_disk_competitor hU hc hf hb hmiss
  let v := r a
  have hv : ‖v‖<1 := mem_ball_zero_iff.mp (hrmap ha)
  have hv0 : 0<‖v‖ := norm_pos_iff.mpr (hrnz a ha)
  have hbnorm : ‖b‖=‖v‖^2 := by
    have hh := congrArg norm hbase
    simpa only [norm_pow,norm_neg,v] using hh.symm
  let g : ℂ → ℂ := diskFractionalMap v ∘ r
  have hdg (z : ℂ) (hz : z ∈ U) : HasDerivAt g
      (((1-star v*v)/(1-star v*r z)^2)*
        (((1-star b*b)/(1-star b*f z)^2*deriv f z)/(2*r z))) z :=
    (diskFractionalMap_hasDerivAt hv (mem_ball_zero_iff.mp (hrmap hz))).comp z (hrderiv z hz)
  have hg : NormalizedDiskEmbedding U a g := by
    refine ⟨fun z hz => (hdg z hz).differentiableAt.differentiableWithinAt,?_,?_,?_⟩
    · exact (diskFractionalMap_injective hv).comp hrinj hrmap
    · intro z hz
      exact mem_ball_zero_iff.mpr
        (diskFractionalMap_mem_ball hv (mem_ball_zero_iff.mp (hrmap hz)))
    · exact diskFractionalMap_self
  refine ⟨g,hg,?_⟩
  have hnormv := norm_one_sub_star_mul hv
  have hnormb := norm_one_sub_star_mul hb
  have hformula : ‖deriv g a‖ =
      ((1-‖v‖^4)/((1-‖v‖^2)*(2*‖v‖)))*‖deriv f a‖ := by
    rw [(hdg a ha).deriv,hf.at_base]
    change ‖((1-star v*v)/(1-star v*v)^2)*
      (((1-star b*b)/(1-star b*0)^2*deriv f a)/(2*v))‖ = _
    simp only [mul_zero,sub_zero,one_pow,div_one,norm_mul,norm_div,norm_pow,
      hnormv,hnormb,Complex.norm_ofNat,hbnorm]
    have hvp : 0<1-‖v‖^2 := by nlinarith [norm_nonneg v]
    field_simp
  rw [hformula]
  have hgain := disk_root_gain hv0 hv
  nlinarith [norm_pos_iff.mpr hdf]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
noncomputable section
namespace S_arxiv_2603_15098
lemma exists_normalized_riemann_disk_map {U : Set ℂ} (hU : IsOpen U)
    (hc : IsSimplyConnected U) (hproper : U ≠ univ) {a : ℂ} (ha : a ∈ U) :
    ∃ f : ℂ → ℂ, NormalizedDiskEmbedding U a f ∧
      BijOn f U (ball 0 1) ∧ deriv f a ≠ 0 := by
  obtain ⟨f,hf,hdf,hmax⟩ := exists_extremal_normalized_disk_embedding hU
    hc.isPathConnected.isConnected ha (exists_normalized_disk_embedding hU hc hproper ha)
  refine ⟨f,hf,⟨hf.mapsTo,hf.injective,?_⟩,hdf⟩
  intro b hb
  by_contra hmiss
  obtain ⟨g,hg,hgain⟩ := improve_disk_embedding_of_omitted_value hU hc ha hf hdf
    (mem_ball_zero_iff.mp hb) hmiss
  exact (not_lt_of_ge (hmax g hg)) hgain
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
noncomputable section
namespace S_arxiv_2603_15098
lemma conformalEquivalence_finiteLift {U V : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hbij : BijOn f U V) :
    IsConformalEquivalence (extendAtInfinity f)
      (((↑) : ℂ → Sphere) '' U) (((↑) : ℂ → Sphere) '' V) := by
  have hconf : IsConformalOn (extendAtInfinity f) (((↑) : ℂ → Sphere) '' U) := by
    rintro _ ⟨z,hz,rfl⟩
    exact isConformalAt_extendAtInfinity_coe
      ((hf z hz).differentiableAt (hU.mem_nhds hz))
      (holomorphicInjOn_deriv_ne_zero hU hf hbij.injOn hz)
  have hi : InjOn (extendAtInfinity f) (((↑) : ℂ → Sphere) '' U) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    have hxy : f x=f y := OnePoint.coe_injective he
    exact congrArg ((↑) : ℂ → Sphere) (hbij.injOn hx hy hxy)
  have himage : extendAtInfinity f '' (((↑) : ℂ → Sphere) '' U) =
      ((↑) : ℂ → Sphere) '' V := by
    calc
      _ = ((↑) : ℂ → Sphere) '' (f '' U) := by
        rw [image_image,image_image]
        rfl
      _ = _ := by rw [hbij.image_eq]
  simpa only [himage] using isConformalEquivalence_of_injOn hconf
    (OnePoint.isOpen_image_coe.mpr hU) hi
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
set_option maxHeartbeats 480000 in
lemma exists_jordan_exterior_circle_map (H : ℂ ≃ₜ ℂ) :
    ∃ F : Sphere → Sphere, F ∞=∞ ∧ IsConformalEquivalence F
      (closedTerminalCap H)ᶜ ((((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) 1)ᶜ) := by
  obtain ⟨hD,hsc,hproper,hzero⟩ := jordan_exterior_plane_data H
  obtain ⟨f,hf,hbij,_⟩ := exists_normalized_riemann_disk_map hD hsc hproper hzero
  let N := pointToInfinity ((H 0 : ℂ) : Sphere)
  let S := (closedTerminalCap H)ᶜ
  have hno : ∞ ∉ N '' S := by
    rintro ⟨p,hp,he⟩
    have hp' : p=((H 0 : ℂ) : Sphere) := N.injective
      (he.trans (pointToInfinity_apply_self _).symm)
    apply hp
    rw [hp']
    refine ⟨H 0,?_,rfl⟩
    rw [closure_jordanInterior]
    exact ⟨0,by simp,rfl⟩
  have hset : N '' S = ((↑) : ℂ → Sphere) '' jordanExteriorPlane H := by
    symm
    apply image_preimage_eq_of_subset
    intro x hx
    cases x using OnePoint.rec with
    | infty => exact (hno hx).elim
    | coe z => exact ⟨z,rfl⟩
  have hN := isConformalEquivalence_pointToInfinity ((H 0 : ℂ) : Sphere) S
  change IsConformalEquivalence N S (N '' S) at hN
  rw [hset] at hN
  have hF := conformalEquivalence_finiteLift hD hf.holomorphic hbij
  have hI := isConformalEquivalence_of_homeomorph CannonMobius.inversion
    (((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1)
    (fun p _ => isConformalAt_inversion p) (fun p _ => isConformalAt_inversion p)
  have himage : CannonMobius.inversion '' (((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1) =
      (((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) 1)ᶜ := by
    rw [CannonMobius.inversion.image_eq_preimage_symm]
    exact inversion_preimage_unitDisk
  rw [himage] at hI
  refine ⟨CannonMobius.inversion ∘ extendAtInfinity f ∘ N,?_,hN.trans (hF.trans hI)⟩
  change CannonMobius.inversion (extendAtInfinity f (N ∞))=∞
  have hN0 : N ∞=((0 : ℂ) : Sphere) := CannonMobius.inv_infty
  rw [hN0,extendAtInfinity_coe,hf.at_base]
  exact CannonMobius.inv_zero
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped ComplexConjugate
noncomputable section
namespace S_arxiv_2603_15098
theorem fractional_norm_square_identity (a b c d z : ℂ) :
    ‖((Complex.normSq a - Complex.normSq c : ℝ) : ℂ) * z + (conj a * b - conj c * d)‖ ^ 2 -
      ‖a * d - b * c‖ ^ 2 =
      (Complex.normSq a - Complex.normSq c) * (‖a * z + b‖ ^ 2 - ‖c * z + d‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
theorem fractional_norm_region_eq_closedBall
    (a b c d : ℂ) (hA : 0 < Complex.normSq a - Complex.normSq c) :
    {z : ℂ | ‖a * z + b‖ ≤ ‖c * z + d‖} =
      Metric.closedBall (-(conj a * b - conj c * d) / ((Complex.normSq a - Complex.normSq c : ℝ) : ℂ))
        (‖a * d - b * c‖ / (Complex.normSq a - Complex.normSq c)) := by
  let A : ℝ := Complex.normSq a - Complex.normSq c
  let B : ℂ := conj a * b - conj c * d
  have hA' : 0 < A := hA
  have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hnA : ‖(A : ℂ)‖ = A := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA']
  ext z
  change ‖a * z + b‖ ≤ ‖c * z + d‖ ↔ dist z (-B / (A : ℂ)) ≤ ‖a * d - b * c‖ / A
  have he : (A : ℂ) * z + B = (A : ℂ) * (z - -B / (A : ℂ)) := by field_simp; ring
  have hid := fractional_norm_square_identity a b c d z
  change ‖(A : ℂ) * z + B‖ ^ 2 - ‖a * d - b * c‖ ^ 2 =
    A * (‖a * z + b‖ ^ 2 - ‖c * z + d‖ ^ 2) at hid
  have hnorm : ‖(A : ℂ) * z + B‖ = A * dist z (-B / (A : ℂ)) := by
    rw [he, norm_mul, hnA, dist_eq_norm]
  rw [le_div_iff₀ hA, mul_comm (dist z (-B / (A : ℂ))) A, ← hnorm]
  constructor
  · intro h
    have hsq : ‖a * z + b‖ ^ 2 ≤ ‖c * z + d‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hp := mul_nonpos_of_nonneg_of_nonpos hA'.le (sub_nonpos.mpr hsq)
    linarith
  · intro h
    have hsq : ‖(A : ℂ) * z + B‖ ^ 2 ≤ ‖a * d - b * c‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    have hdif : ‖a * z + b‖ ^ 2 ≤ ‖c * z + d‖ ^ 2 := by nlinarith [hA']
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hdif
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped ComplexConjugate
noncomputable section
namespace S_arxiv_2603_15098
theorem mobius_smul_mem_unit_disk_iff (M : Mobius) (z : ℂ) :
    M • (z : Sphere) ∈ ((↑) : ℂ → Sphere) '' Metric.closedBall 0 1 ↔
      ‖M 0 0 * z + M 0 1‖ ≤ ‖M 1 0 * z + M 1 1‖ := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    simpa only [Matrix.det_fin_two] using M.det_ne_zero
  by_cases hden : M 1 0 * z + M 1 1 = 0
  · have hnum : M 0 0 * z + M 0 1 ≠ 0 := by
      intro hn
      apply hdet
      calc
        M 0 0 * M 1 1 - M 0 1 * M 1 0 =
            M 0 0 * (M 1 0 * z + M 1 1) - M 1 0 * (M 0 0 * z + M 0 1) := by ring
        _ = 0 := by rw [hden, hn]; ring
    simp only [OnePoint.smul_some_eq_ite, hden, ite_true, OnePoint.infty_notMem_image_coe,
      norm_zero, norm_le_zero_iff, hnum]
  · rw [OnePoint.smul_some_eq_ite, if_neg hden,
      OnePoint.coe_injective.mem_set_image, Metric.mem_closedBall, dist_zero_right,
      norm_div, div_le_one (norm_pos_iff.mpr hden)]
theorem mobius_leading_normSq_pos (M : Mobius)
    (hinf : M • (OnePoint.infty : Sphere) ∉ ((↑) : ℂ → Sphere) '' Metric.closedBall 0 1) :
    0 < Complex.normSq (M 0 0) - Complex.normSq (M 1 0) := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    simpa only [Matrix.det_fin_two] using M.det_ne_zero
  by_cases hc : M 1 0 = 0
  · have ha : M 0 0 ≠ 0 := by
      intro ha
      apply hdet
      simp only [ha, hc, zero_mul, mul_zero, sub_zero]
    rw [hc, Complex.normSq_zero, sub_zero]
    exact Complex.normSq_pos.mpr ha
  · rw [OnePoint.smul_infty_eq_ite, if_neg hc,
      OnePoint.coe_injective.mem_set_image, Metric.mem_closedBall, dist_zero_right,
      norm_div, not_le] at hinf
    have hn : ‖M 1 0‖ < ‖M 0 0‖ := by
      simpa only [one_mul] using (lt_div_iff₀ (norm_pos_iff.mpr hc)).mp hinf
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (M 1 0)]
theorem isRoundClosedDisk_eq_euclidean
    {K : Set Sphere} (hK : IsRoundClosedDisk K) (hinf : OnePoint.infty ∉ K) :
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ K = ((↑) : ℂ → Sphere) '' Metric.closedBall c r := by
  obtain ⟨M, rfl⟩ := hK
  let N : Mobius := M⁻¹
  let S : Set Sphere := ((↑) : ℂ → Sphere) '' Metric.closedBall 0 1
  have hmem (p : Sphere) : p ∈ (fun q : Sphere => M • q) '' S ↔ N • p ∈ S := by
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa only [N, inv_smul_smul] using hq
    · intro hp
      exact ⟨N • p, hp, smul_inv_smul M p⟩
  have hNinf : N • (OnePoint.infty : Sphere) ∉ S := by
    intro h
    exact hinf ((hmem _).mpr h)
  have hA := mobius_leading_normSq_pos N hNinf
  have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 ≠ 0 := by
    simpa only [Matrix.det_fin_two] using N.det_ne_zero
  let c : ℂ := -(conj (N 0 0) * N 0 1 - conj (N 1 0) * N 1 1) /
    ((Complex.normSq (N 0 0) - Complex.normSq (N 1 0) : ℝ) : ℂ)
  let r : ℝ := ‖N 0 0 * N 1 1 - N 0 1 * N 1 0‖ /
    (Complex.normSq (N 0 0) - Complex.normSq (N 1 0))
  have hregion : {z : ℂ | ‖N 0 0 * z + N 0 1‖ ≤ ‖N 1 0 * z + N 1 1‖} =
      Metric.closedBall c r := fractional_norm_region_eq_closedBall _ _ _ _ hA
  refine ⟨c, r, div_pos (norm_pos_iff.mpr hdet) hA, ?_⟩
  ext p
  cases p using OnePoint.rec with
  | infty => exact iff_of_false hinf OnePoint.infty_notMem_image_coe
  | coe z =>
    rw [hmem, mobius_smul_mem_unit_disk_iff,
      OnePoint.coe_injective.mem_set_image, ← hregion]
    rfl
theorem isRoundClosedDisk_coe_closedBall (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsRoundClosedDisk (((↑) : ℂ → Sphere) '' Metric.closedBall c r) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨affineMobius (r : ℂ) c hrc, ?_⟩
  rw [closedBall_eq_affine_image hr.le c, image_image, image_image]
  congr 1
  funext u
  rw [← affineSphere_eq_smul, affineSphere_coe]
  congr 1
  simp only [Complex.real_smul, mul_comm, add_comm]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
lemma exists_principal_jordan_circle_map (H : ℂ ≃ₜ ℂ) :
    ∃ (F : Sphere → Sphere) (c : ℂ) (r : ℝ), 0<r ∧ IsPrincipalNormalized F ∧
      IsConformalEquivalence F (closedTerminalCap H)ᶜ
        ((((↑) : ℂ → Sphere) '' closedBall c r)ᶜ) := by
  obtain ⟨f,hfix,hf⟩ := exists_jordan_exterior_circle_map H
  have hU : IsOpen (closedTerminalCap H)ᶜ :=
    (isCompact_closedTerminalCap H).isClosed.isOpen_compl
  have hi : ∞ ∈ (closedTerminalCap H)ᶜ := by
    rintro ⟨z,_hz,he⟩
    exact OnePoint.coe_ne_infty z he
  obtain ⟨a,b,ha,hnorm⟩ := principal_normalize_at_infty hU hf.1 hf.bijOn.injOn hi hfix
  let A := affineSphere a b ha
  let D := ((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) 1
  have hD : IsRoundClosedDisk D := isRoundClosedDisk_coe_closedBall 0 zero_lt_one
  have hAD : IsRoundClosedDisk (A '' D) := by
    have he : (A : Sphere → Sphere) = fun p => affineMobius a b ha • p :=
      funext (affineSphere_eq_smul a b ha)
    rw [he]
    exact isRoundClosedDisk_image_mobius hD _
  have hno : ∞ ∉ A '' D := by
    rintro ⟨p,hp,he⟩
    have hpinf : p=∞ := A.injective he
    subst p
    obtain ⟨z,_hz,hz⟩ := hp
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨c,r,hr,he⟩ := isRoundClosedDisk_eq_euclidean hAD hno
  have hA := isConformalEquivalence_of_homeomorph A Dᶜ
    (fun p _ => isConformalAt_affineSphere a b ha p)
    (fun p _ => isConformalAt_affineSphere_symm a b ha p)
  have htarget : A '' Dᶜ = (((↑) : ℂ → Sphere) '' closedBall c r)ᶜ := by
    rw [A.image_compl,he]
  rw [htarget] at hA
  exact ⟨A ∘ f,c,r,hr,hnorm,hf.trans hA⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def dilatedJordan (H : ℂ ≃ₜ ℂ) (r : ℝ) (hr : 0 < r) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (r : ℂ) (by exact_mod_cast hr.ne')).trans H
theorem jordanInterior_dilated (H : ℂ ≃ₜ ℂ) {r : ℝ} (hr : 0 < r) :
    jordanInterior (dilatedJordan H r hr) = H '' ball (0 : ℂ) r := by
  change (fun z : ℂ => H ((r : ℂ) * z)) '' ball 0 1 = H '' ball 0 r
  rw [← image_image]
  congr 1
  change (fun z : ℂ => r • z) '' ball 0 1 = ball 0 r
  exact smul_unitBall_of_pos (E := ℂ) hr
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def roundJordanAt (c : ℂ) (r : ℝ) (hr : 0 < r) : ℂ ≃ₜ ℂ :=
  dilatedJordan (Homeomorph.addRight c) r hr
theorem roundJordanAt_interior (c : ℂ) (r : ℝ) (hr : 0 < r) :
    jordanInterior (roundJordanAt c r hr) = ball c r := by
  rw [roundJordanAt, jordanInterior_dilated _ hr]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball, dist_eq_norm]
    change ‖(w + c) - c‖ < r
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero] using hw
  · intro hz
    refine ⟨z - c, ?_, ?_⟩
    · simpa only [mem_ball, dist_eq_norm, sub_zero] using hz
    · simp
theorem roundJordanAt_closure (c : ℂ) (r : ℝ) (hr : 0 < r) :
    closure (jordanInterior (roundJordanAt c r hr)) = closedBall c r := by
  rw [roundJordanAt_interior, closure_ball _ hr.ne']
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
lemma affineSphere_image_unit_closedBall (c : ℂ) {r : ℝ} (hr : 0<r) :
    affineSphere (r:ℂ) c (by exact_mod_cast hr.ne') ''
      (((↑) : ℂ → Sphere) '' closedBall 0 1) =
      ((↑) : ℂ → Sphere) '' closedBall c r := by
  rw [closedBall_eq_affine_image hr.le c,image_image,image_image]
  congr 1
  funext z
  rw [affineSphere_coe]
  congr 1
  simp only [Complex.real_smul,mul_comm,add_comm]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
noncomputable section
namespace S_arxiv_2603_15098
variable {X I : Type*} [TopologicalSpace X]
def reflectionWord (R : I → X ≃ₜ X) : List I → X ≃ₜ X
  | [] => Homeomorph.refl X
  | i::w => (reflectionWord R w).trans (R i)
def reflectionTile (R : I → X ≃ₜ X) (K : I → Set X) (w : List I) : Set X :=
  reflectionWord R w '' (⋃i,K i)ᶜ
@[simp] lemma reflectionTile_nil (R : I → X ≃ₜ X) (K : I → Set X) :
    reflectionTile R K []=(⋃i,K i)ᶜ := by
  simp [reflectionTile,reflectionWord]
lemma reflectionTile_cons (R : I → X ≃ₜ X) (K : I → Set X) (i : I) (w : List I) :
    reflectionTile R K (i::w)=R i '' reflectionTile R K w := by
  change ((R i) ∘ reflectionWord R w) '' (⋃j,K j)ᶜ=_
  rw [image_comp]
  rfl
lemma reflectionTile_cons_subset (R : I → X ≃ₜ X) (K U : I → Set X)
    (hUK : ∀i,U i⊆K i) (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hr : ∀i,R i '' (K i)ᶜ⊆U i) (i : I) (w : List I)
    (hw : (i::w).IsChain (·≠·)) : reflectionTile R K (i::w)⊆U i := by
  induction w generalizing i with
  | nil =>
    rw [reflectionTile_cons,reflectionTile_nil]
    exact (image_mono (compl_subset_compl.mpr (subset_iUnion K i))).trans (hr i)
  | cons j w ih =>
    obtain ⟨hij,ht⟩ := List.isChain_cons_cons.mp hw
    rw [reflectionTile_cons]
    apply Subset.trans (image_mono ?_) (hr i)
    intro x hx hxi
    exact Set.disjoint_left.mp (hd hij) hxi (hUK j (ih j ht hx))
set_option maxHeartbeats 480000 in
lemma reflectionTiles_pairwise_disjoint (R : I → X ≃ₜ X) (K U : I → Set X)
    (hUK : ∀i,U i⊆K i) (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hr : ∀i,R i '' (K i)ᶜ⊆U i) :
    Pairwise (fun w v : {w : List I // w.IsChain (·≠·)} =>
      Disjoint (reflectionTile R K w.val) (reflectionTile R K v.val)) := by
  classical
  have hbase (i : I) : Disjoint ((⋃j,K j)ᶜ) (U i) := by
    apply Set.disjoint_left.mpr
    intro x hx hi
    exact hx (mem_iUnion.mpr ⟨i,hUK i hi⟩)
  have haux (w : List I) : ∀v : List I,w.IsChain (·≠·) → v.IsChain (·≠·) → w≠v →
      Disjoint (reflectionTile R K w) (reflectionTile R K v) := by
    induction w with
    | nil =>
      intro v _ hv hne
      cases v with
      | nil => exact (hne rfl).elim
      | cons j v =>
        rw [reflectionTile_nil]
        exact (hbase j).mono_right (reflectionTile_cons_subset R K U hUK hd hr j v hv)
    | cons i w ih =>
      intro v hw hv hne
      cases v with
      | nil =>
        rw [reflectionTile_nil]
        exact ((hbase i).mono_right (reflectionTile_cons_subset R K U hUK hd hr i w hw)).symm
      | cons j v =>
        by_cases hij : i=j
        · subst j
          have hn : w≠v := fun he => hne (congrArg (List.cons i) he)
          have hdis := ih v (List.isChain_cons.mp hw).2 (List.isChain_cons.mp hv).2 hn
          rw [reflectionTile_cons,reflectionTile_cons]
          apply Set.disjoint_left.mpr
          rintro y ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
          have hba := (R i).injective he
          exact Set.disjoint_left.mp hdis ha (hba ▸ hb)
        · exact (hd hij).mono
            ((reflectionTile_cons_subset R K U hUK hd hr i w hw).trans (hUK i))
            ((reflectionTile_cons_subset R K U hUK hd hr j v hv).trans (hUK j))
  intro w v hne
  exact haux w.val v.val w.property v.property (fun he => hne (Subtype.ext he))
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
lemma affineSphere_image_unit_ball (c : ℂ) {r : ℝ} (hr : 0<r) :
    affineSphere (r:ℂ) c (by exact_mod_cast hr.ne') ''
      (((↑) : ℂ → Sphere) '' ball 0 1)=((↑) : ℂ → Sphere) '' ball c r := by
  have hb : ball c r=(fun z : ℂ => c+r • z) '' ball 0 1 := by
    rw [←affinity_unitBall hr c]
    change (fun z : ℂ => c+z) '' ((fun z : ℂ => r • z) '' ball 0 1)=_
    rw [image_image]
  rw [hb,image_image,image_image]
  congr 1
  funext z
  rw [affineSphere_coe]
  congr 1
  simp only [Complex.real_smul,mul_comm,add_comm]
def roundDiskReflection (c : ℂ) (r : ℝ) (hr : 0<r) : Sphere ≃ₜ Sphere :=
  let A := affineSphere (r:ℂ) c (by exact_mod_cast hr.ne')
  A.symm.trans (CannonSphereReflection.reflection.trans A)
lemma roundDiskReflection_involutive (c : ℂ) {r : ℝ} (hr : 0<r) :
    Involutive (roundDiskReflection c r hr) := by
  intro z
  dsimp [roundDiskReflection]
  rw [Homeomorph.symm_apply_apply,CannonSphereReflection.reflection_involutive,
    Homeomorph.apply_symm_apply]
lemma roundDiskReflection_closed_image (c : ℂ) {r : ℝ} (hr : 0<r) :
    roundDiskReflection c r hr '' (((↑) : ℂ → Sphere) '' closedBall c r)=
      (((↑) : ℂ → Sphere) '' ball c r)ᶜ := by
  let A := affineSphere (r:ℂ) c (by exact_mod_cast hr.ne')
  have hc : A '' (((↑) : ℂ → Sphere) '' closedBall 0 1)=
      ((↑) : ℂ → Sphere) '' closedBall c r := affineSphere_image_unit_closedBall c hr
  have ho : A '' (((↑) : ℂ → Sphere) '' ball 0 1)=
      ((↑) : ℂ → Sphere) '' ball c r := affineSphere_image_unit_ball c hr
  have hai : A.symm '' (((↑) : ℂ → Sphere) '' closedBall c r)=
      ((↑) : ℂ → Sphere) '' closedBall 0 1 := by
    rw [←hc,image_image]
    simp only [A.symm_apply_apply,image_id']
  calc
    _ = A '' (CannonSphereReflection.reflection ''
        (A.symm '' (((↑) : ℂ → Sphere) '' closedBall c r))) := by
      simp only [image_image]
      rfl
    _ = _ := by rw [hai,CannonSphereReflection.reflection_image_closedBall,A.image_compl,ho]
lemma roundDiskReflection_outer_image (c : ℂ) {r : ℝ} (hr : 0<r) :
    roundDiskReflection c r hr '' ((((↑) : ℂ → Sphere) '' closedBall c r)ᶜ)=
      ((↑) : ℂ → Sphere) '' ball c r := by
  rw [(roundDiskReflection c r hr).image_compl,roundDiskReflection_closed_image c hr,compl_compl]
lemma roundDiskReflection_coe (c : ℂ) {r : ℝ} (hr : 0<r) {z : ℂ} (hz : z≠c) :
    roundDiskReflection c r hr (z : Sphere)=
      ((c+(r:ℂ)^2/(starRingEnd ℂ (z-c)) : ℂ) : Sphere) := by
  have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have hn : (z-c)/(r:ℂ)≠0 := div_ne_zero (sub_ne_zero.mpr hz) hrC
  change affineSphere (r:ℂ) c hrC
    (CannonSphereReflection.reflection ((((z-c)/(r:ℂ) : ℂ) : Sphere)))=_
  rw [CannonSphereReflection.reflection_coe hn,affineSphere_coe]
  congr 1
  simp only [map_div₀,Complex.conj_ofReal]
  field_simp
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace S_arxiv_2603_15098
local instance : MetricSpace Sphere := sphereMetric
local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem measurable_finiteCoord : Measurable finiteCoord := by
  classical
  obtain ⟨j, hj, he⟩ := OnePoint.isOpenEmbedding_coe.measurableEmbedding.exists_measurable_extend
    (measurable_id (α := ℂ)) (fun _ => inferInstance)
  have hfun : ({OnePoint.infty} : Set Sphere).piecewise (fun _ => (0 : ℂ)) j = finiteCoord := by
    funext p
    cases p using OnePoint.rec with
    | infty => simp [finiteCoord]
    | coe z =>
      simpa only [mem_singleton_iff, OnePoint.coe_ne_infty, not_false_eq_true, piecewise_eq_of_notMem,
        finiteCoord_coe, comp_apply, id_eq] using congrFun he z
  rw [← hfun]
  exact measurable_const.piecewise (measurableSet_singleton _) hj
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
local instance : MetricSpace Sphere := sphereMetric
local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
def sphereCoefficient (a : ℂ) (f : ℂ → ℂ) : Sphere → ℂ := fun p => p.elim a f
@[simp] lemma sphereCoefficient_coe (a : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    sphereCoefficient a f (z : Sphere)=f z := rfl
@[simp] lemma sphereCoefficient_infty (a : ℂ) (f : ℂ → ℂ) :
    sphereCoefficient a f ∞=a := rfl
lemma sphereCoefficient_measurable (a : ℂ) {f : ℂ → ℂ} (hf : Measurable f) :
    Measurable (sphereCoefficient a f) := by
  classical
  have he : sphereCoefficient a f=({∞} : Set Sphere).piecewise (fun _ => a) (f ∘ finiteCoord) := by
    funext p
    induction p using OnePoint.rec with
    | infty => simp [sphereCoefficient]
    | coe z => simp [sphereCoefficient,OnePoint.coe_ne_infty]
  rw [he]
  exact measurable_const.piecewise (measurableSet_singleton _) (hf.comp measurable_finiteCoord)
def circleReflectionPhase (c z : ℂ) : ℂ :=
  if z=c then 1 else ((z-c)/(starRingEnd ℂ (z-c)))^2
def sphereReflectionPhase (c : ℂ) : Sphere → ℂ :=
  sphereCoefficient 1 (circleReflectionPhase c)
lemma circleReflectionPhase_norm (c z : ℂ) : ‖circleReflectionPhase c z‖=1 := by
  classical
  by_cases hz : z=c
  · simp [circleReflectionPhase,hz]
  · simp only [circleReflectionPhase,if_neg hz,norm_pow,norm_div,Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)),one_pow]
lemma sphereReflectionPhase_norm (c : ℂ) (p : Sphere) : ‖sphereReflectionPhase c p‖=1 := by
  induction p using OnePoint.rec with
  | infty => exact norm_one (α := ℂ)
  | coe z => exact circleReflectionPhase_norm c z
lemma circleReflectionPhase_measurable (c : ℂ) : Measurable (circleReflectionPhase c) := by
  classical
  apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
  exact ((measurable_id.sub_const c).div (Complex.continuous_conj.measurable.comp (measurable_id.sub_const c))).pow_const 2
lemma sphereReflectionPhase_measurable (c : ℂ) : Measurable (sphereReflectionPhase c) :=
  sphereCoefficient_measurable 1 (circleReflectionPhase_measurable c)
lemma roundDiskReflection_infty (c : ℂ) {r : ℝ} (hr : 0<r) :
    roundDiskReflection c r hr ∞=(c : Sphere) := by
  change affineSphere (r:ℂ) c (by exact_mod_cast hr.ne')
    (CannonSphereReflection.reflection ∞)=(c : Sphere)
  rw [CannonSphereReflection.reflection_infty,affineSphere_coe]
  simp only [mul_zero,zero_add]
lemma roundDiskReflection_center (c : ℂ) {r : ℝ} (hr : 0<r) :
    roundDiskReflection c r hr (c : Sphere)=∞ := by
  rw [←roundDiskReflection_infty c hr,roundDiskReflection_involutive c hr]
lemma sphereReflectionPhase_reflection (c : ℂ) {r : ℝ} (hr : 0<r) (p : Sphere) :
    sphereReflectionPhase c (roundDiskReflection c r hr p)=sphereReflectionPhase c p := by
  classical
  induction p using OnePoint.rec with
  | infty => simp [roundDiskReflection_infty,sphereReflectionPhase,circleReflectionPhase]
  | coe z =>
    by_cases hz : z=c
    · subst z
      simp [roundDiskReflection_center,sphereReflectionPhase,circleReflectionPhase]
    · rw [roundDiskReflection_coe c hr hz]
      have hn : c+(r:ℂ)^2/(starRingEnd ℂ (z-c))≠c := by
        have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
        intro hh
        have he : (r:ℂ)^2/(starRingEnd ℂ (z-c))=0 := by linear_combination hh
        exact (div_ne_zero (pow_ne_zero 2 hrC) (map_ne_zero (starRingEnd ℂ) |>.mpr (sub_ne_zero.mpr hz))) he
      simp only [sphereReflectionPhase,sphereCoefficient_coe,circleReflectionPhase,if_neg hz,
        if_neg hn,add_sub_cancel_left,map_div₀,map_pow,Complex.conj_ofReal,Complex.conj_conj]
      have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
      field_simp [hrC,sub_ne_zero.mpr hz]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
noncomputable section
namespace S_arxiv_2603_15098
variable {X I : Type*} [TopologicalSpace X] [DecidableEq I]
def reflectionReduceStep (i : I) : List I → List I
  | [] => [i]
  | j::w => if i=j then w else i::j::w
lemma reflectionReduceStep_isChain (i : I) (w : List I) (hw : w.IsChain (·≠·)) :
    (reflectionReduceStep i w).IsChain (·≠·) := by
  cases w with
  | nil => simp [reflectionReduceStep]
  | cons j w =>
    by_cases hij : i=j
    · simpa only [reflectionReduceStep,if_pos hij] using (List.isChain_cons.mp hw).2
    · simpa only [reflectionReduceStep,if_neg hij,List.isChain_cons_cons] using And.intro hij hw
lemma reflectionWord_reduceStep (R : I → X ≃ₜ X) (hR : ∀i,Involutive (R i))
    (i : I) (w : List I) (x : X) :
    reflectionWord R (reflectionReduceStep i w) x=R i (reflectionWord R w x) := by
  cases w with
  | nil => rfl
  | cons j w =>
    by_cases hij : i=j
    · subst j
      simp only [reflectionReduceStep,ite_true,reflectionWord,Homeomorph.trans_apply]
      exact (hR i _).symm
    · simp only [reflectionReduceStep,if_neg hij,reflectionWord,Homeomorph.trans_apply]
lemma reflectionTile_reduceStep (R : I → X ≃ₜ X) (hR : ∀i,Involutive (R i))
    (K : I → Set X) (i : I) (w : List I) :
    reflectionTile R K (reflectionReduceStep i w)=R i '' reflectionTile R K w := by
  unfold reflectionTile
  rw [image_image]
  exact image_congr (fun x _ => reflectionWord_reduceStep R hR i w x)
lemma reflection_tiles_union_invariant (R : I → X ≃ₜ X) (hR : ∀i,Involutive (R i))
    (K : I → Set X) (i : I) :
    R i '' (⋃w : {w : List I // w.IsChain (·≠·)},reflectionTile R K w.val)=
      ⋃w : {w : List I // w.IsChain (·≠·)},reflectionTile R K w.val := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨⟨reflectionReduceStep i w.val,reflectionReduceStep_isChain i w.val w.property⟩,?_⟩
    rw [reflectionTile_reduceStep R hR]
    exact mem_image_of_mem (R i) hw
  · intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    refine ⟨R i x,?_,hR i x⟩
    refine mem_iUnion.mpr ⟨⟨reflectionReduceStep i w.val,reflectionReduceStep_isChain i w.val w.property⟩,?_⟩
    rw [reflectionTile_reduceStep R hR]
    exact mem_image_of_mem (R i) hw
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
noncomputable section
namespace S_arxiv_2603_15098
variable {X I : Type*} [TopologicalSpace X]
def reflectionCoefficientWord (R : I → X ≃ₜ X) (V : I → X → ℂ → ℂ) :
    List I → (X → ℂ) → X → ℂ
  | [],f => f
  | i::w,f => fun x => V i x (reflectionCoefficientWord R V w f (R i x))
lemma reflectionCoefficientWord_bound (R : I → X ≃ₜ X) (V : I → X → ℂ → ℂ)
    (hV : ∀i x a,‖V i x a‖=‖a‖) (f : X → ℂ) {k : ℝ}
    (hf : ∀x,‖f x‖≤k) (w : List I) :
    ∀x,‖reflectionCoefficientWord R V w f x‖≤k := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    intro x
    change ‖V i x (reflectionCoefficientWord R V w f (R i x))‖≤k
    rw [hV]
    exact ih _
lemma reflectionCoefficientWord_measurable [MeasurableSpace X] [BorelSpace X]
    (R : I → X ≃ₜ X) (V : I → X → ℂ → ℂ)
    (hV : ∀i,Measurable (fun p : X × ℂ => V i p.1 p.2))
    (f : X → ℂ) (hf : Measurable f) (w : List I) :
    Measurable (reflectionCoefficientWord R V w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    exact (hV i).comp (measurable_id.prodMk (ih.comp (R i).continuous.measurable))
lemma reflectionCoefficientWord_reduceStep [DecidableEq I]
    (R : I → X ≃ₜ X) (hR : ∀i,Involutive (R i)) (V : I → X → ℂ → ℂ)
    (hV : ∀i x a,V i x (V i (R i x) a)=a) (f : X → ℂ) (i : I) (w : List I) (x : X) :
    reflectionCoefficientWord R V (reflectionReduceStep i w) f x=
      V i x (reflectionCoefficientWord R V w f (R i x)) := by
  cases w with
  | nil => rfl
  | cons j w =>
    by_cases hij : i=j
    · subst j
      simp only [reflectionReduceStep,ite_true,reflectionCoefficientWord]
      rw [hR i]
      exact (hV i x _).symm
    · simp only [reflectionReduceStep,if_neg hij,reflectionCoefficientWord]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
noncomputable section
namespace S_arxiv_2603_15098
variable {X I : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [Countable I] [DecidableEq I]
set_option maxHeartbeats 480000 in
lemma exists_reflection_coefficient_extension
    (R : I → X ≃ₜ X) (hR : ∀i,Involutive (R i)) (K U : I → Set X)
    (hUK : ∀i,U i⊆K i) (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hr : ∀i,R i '' (K i)ᶜ⊆U i)
    (htm : ∀w : List I,MeasurableSet (reflectionTile R K w))
    (V : I → X → ℂ → ℂ)
    (hVinv : ∀i x a,V i x (V i (R i x) a)=a)
    (hVzero : ∀i x,V i x 0=0) (hVnorm : ∀i x a,‖V i x a‖=‖a‖)
    (hVm : ∀i,Measurable (fun p : X × ℂ => V i p.1 p.2))
    (f : X → ℂ) (hf : Measurable f) {k : ℝ} (hk : 0≤k) (hb : ∀x,‖f x‖≤k) :
    ∃ E : X → ℂ,Measurable E ∧ (∀x,‖E x‖≤k) ∧
      EqOn E f (⋃i,K i)ᶜ ∧
      (∀x,x∉⋃w : {w : List I // w.IsChain (·≠·)},reflectionTile R K w.val → E x=0) ∧
      ∀i x,E x=V i x (E (R i x)) := by
  classical
  let W := {w : List I // w.IsChain (·≠·)}
  let B := ⋃w : W,reflectionTile R K w.val
  let T : Option W → Set X := fun a => match a with
    | none => Bᶜ
    | some w => reflectionTile R K w.val
  let g : Option W → X → ℂ := fun a => match a with
    | none => fun _ => 0
    | some w => reflectionCoefficientWord R V w.val f
  have hTm : ∀a,MeasurableSet (T a) := by
    intro a
    cases a with
    | none => exact (MeasurableSet.iUnion (fun w : W => htm w.val)).compl
    | some w => exact htm w.val
  have hgm : ∀a,Measurable (g a) := by
    intro a
    cases a with
    | none => exact measurable_const
    | some w => exact reflectionCoefficientWord_measurable R V hVm f hf w.val
  have hTd : Pairwise (fun a b => Disjoint (T a) (T b)) := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some w =>
        apply Set.disjoint_left.mpr
        intro x hx hxw
        exact hx (mem_iUnion.mpr ⟨w,hxw⟩)
    | some w =>
      cases b with
      | none =>
        apply Set.disjoint_left.mpr
        intro x hxw hx
        exact hx (mem_iUnion.mpr ⟨w,hxw⟩)
      | some v =>
        exact reflectionTiles_pairwise_disjoint R K U hUK hd hr
          (fun he => hab (congrArg some he))
  obtain ⟨E,hEm,hE⟩ := exists_measurable_piecewise T hTm g hgm (by
    intro a b hab x hx
    exact (Set.disjoint_left.mp (hTd hab) hx.1 hx.2).elim)
  have hEoff (x : X) (hx : x∉B) : E x=0 := hE none hx
  have hEtile (w : W) {x : X} (hx : x∈reflectionTile R K w.val) :
      E x=reflectionCoefficientWord R V w.val f x := hE (some w) hx
  refine ⟨E,hEm,?_,?_,hEoff,?_⟩
  · intro x
    by_cases hx : x∈B
    · obtain ⟨w,hw⟩ := mem_iUnion.mp hx
      rw [hEtile w hw]
      exact reflectionCoefficientWord_bound R V hVnorm f hb w.val x
    · rw [hEoff x hx,norm_zero]
      exact hk
  · intro x hx
    let w : W := ⟨[],by simp⟩
    exact hEtile w (by simpa only [w,reflectionTile_nil] using hx)
  · intro i x
    by_cases hx : x∈B
    · obtain ⟨w,hw⟩ := mem_iUnion.mp hx
      let v : W := ⟨reflectionReduceStep i w.val,reflectionReduceStep_isChain i w.val w.property⟩
      have hv : R i x∈reflectionTile R K v.val := by
        rw [show v.val=reflectionReduceStep i w.val from rfl,reflectionTile_reduceStep R hR]
        exact mem_image_of_mem (R i) hw
      rw [hEtile w hw,hEtile v hv]
      change reflectionCoefficientWord R V w.val f x=
        V i x (reflectionCoefficientWord R V (reflectionReduceStep i w.val) f (R i x))
      rw [reflectionCoefficientWord_reduceStep R hR V hVinv,hR i]
      exact (hVinv i x _).symm
    · have hy : R i x∉B := by
        intro hy
        have hm := mem_image_of_mem (R i) hy
        rw [reflection_tiles_union_invariant R hR K i] at hm
        rw [hR i] at hm
        exact hx hm
      rw [hEoff x hx,hEoff (R i x) hy,hVzero]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
local instance : MetricSpace Sphere := sphereMetric
local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
def roundReflectionCoefficient (c : ℂ) (p : Sphere) (a : ℂ) : ℂ :=
  sphereReflectionPhase c p * starRingEnd ℂ a
lemma roundReflectionCoefficient_zero (c : ℂ) (p : Sphere) :
    roundReflectionCoefficient c p 0=0 := by simp [roundReflectionCoefficient]
lemma roundReflectionCoefficient_norm (c : ℂ) (p : Sphere) (a : ℂ) :
    ‖roundReflectionCoefficient c p a‖=‖a‖ := by
  rw [roundReflectionCoefficient,norm_mul,sphereReflectionPhase_norm,one_mul,Complex.norm_conj]
lemma roundReflectionCoefficient_measurable (c : ℂ) :
    Measurable (fun p : Sphere × ℂ => roundReflectionCoefficient c p.1 p.2) :=
  ((sphereReflectionPhase_measurable c).comp measurable_fst).mul (Complex.continuous_conj.measurable.comp measurable_snd)
lemma roundReflectionCoefficient_involutive (c : ℂ) {r : ℝ} (hr : 0<r)
    (p : Sphere) (a : ℂ) :
    roundReflectionCoefficient c p
      (roundReflectionCoefficient c (roundDiskReflection c r hr p) a)=a := by
  simp only [roundReflectionCoefficient,map_mul,sphereReflectionPhase_reflection,Complex.conj_conj]
  have hphase : sphereReflectionPhase c p * starRingEnd ℂ (sphereReflectionPhase c p)=1 := by
    rw [Complex.mul_conj]
    simp only [Complex.normSq_eq_norm_sq,sphereReflectionPhase_norm,one_pow,Complex.ofReal_one]
  rw [←mul_assoc,hphase,one_mul]
set_option maxHeartbeats 480000 in
lemma exists_round_reflection_coefficient {I : Type*} [Finite I]
    (c : I → ℂ) (r : I → ℝ) (hr : ∀i,0<r i)
    (hd : Pairwise (fun i j => Disjoint
      (((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i))
      (((↑) : ℂ → Sphere) '' Metric.closedBall (c j) (r j))))
    (f : Sphere → ℂ) (hf : Measurable f) {k : ℝ} (hk : 0≤k) (hb : ∀p,‖f p‖≤k) :
    ∃E : Sphere → ℂ,Measurable E ∧ (∀p,‖E p‖≤k) ∧
      EqOn E f (⋃i,((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i))ᶜ ∧
      ∀i p,E p=roundReflectionCoefficient (c i) p
        (E (roundDiskReflection (c i) (r i) (hr i) p)) := by
  classical
  let R := fun i => roundDiskReflection (c i) (r i) (hr i)
  let K := fun i => ((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i)
  let U := fun i => ((↑) : ℂ → Sphere) '' Metric.ball (c i) (r i)
  have hK : ∀i,IsClosed (K i) := fun i =>
    ((isCompact_closedBall (c i) (r i)).image OnePoint.continuous_coe).isClosed
  have hbase : IsOpen (⋃i,K i)ᶜ := (isClosed_iUnion_of_finite hK).isOpen_compl
  have htm : ∀w : List I,MeasurableSet (reflectionTile R K w) := by
    intro w
    exact ((reflectionWord R w).isOpenMap _ hbase).measurableSet
  obtain ⟨E,hEm,hEb,hEf,_hEz,hEinv⟩ := exists_reflection_coefficient_extension R
    (fun i => roundDiskReflection_involutive (c i) (hr i)) K U
    (fun _ => image_mono Metric.ball_subset_closedBall) hd
    (fun i => (roundDiskReflection_outer_image (c i) (hr i)).subset) htm
    (fun i => roundReflectionCoefficient (c i))
    (fun i => roundReflectionCoefficient_involutive (c i) (hr i))
    (fun i => roundReflectionCoefficient_zero (c i))
    (fun i => roundReflectionCoefficient_norm (c i))
    (fun i => roundReflectionCoefficient_measurable (c i)) f hf hk hb
  exact ⟨E,hEm,hEb,hEf,hEinv⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function MeasureTheory Metric Bornology
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
local instance : MetricSpace Sphere := sphereMetric
local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
set_option maxHeartbeats 480000 in
lemma exists_compact_reflection_coefficient {I : Type*} [Finite I]
    (c : I → ℂ) (r : I → ℝ) (hr : ∀i,0<r i)
    (hd : Pairwise (fun i j => Disjoint
      (((↑) : ℂ → Sphere) '' closedBall (c i) (r i))
      (((↑) : ℂ → Sphere) '' closedBall (c j) (r j))))
    (μ : ℂ → ℂ) (hm : Measurable μ) {k R : ℝ}
    (hk : 0≤k) (hb : ∀z,‖μ z‖≤k) (hz : ∀z,R≤‖z‖ → μ z=0) :
    ∃ (E : Sphere → ℂ) (S : ℝ),Measurable E ∧ 0<S ∧ (∀p,‖E p‖≤k) ∧
      (∀z : ℂ,S≤‖z‖ → E (z : Sphere)=0) ∧
      EqOn E (sphereCoefficient 0 μ)
        (⋃i,((↑) : ℂ → Sphere) '' closedBall (c i) (r i))ᶜ ∧
      ∀i p,E p=roundReflectionCoefficient (c i) p
        (E (roundDiskReflection (c i) (r i) (hr i) p)) := by
  have hμb (p : Sphere) : ‖sphereCoefficient 0 μ p‖≤k := by
    induction p using OnePoint.rec with
    | infty => simpa only [sphereCoefficient_infty,norm_zero] using hk
    | coe z => exact hb z
  obtain ⟨E,hEm,hEb,hbase,hEinv⟩ := exists_round_reflection_coefficient c r hr hd
    (sphereCoefficient 0 μ) (sphereCoefficient_measurable 0 hm) hk hμb
  obtain ⟨B,hB,hbound⟩ := (isCompact_iUnion (fun i => isCompact_closedBall (c i) (r i))).isBounded.exists_pos_norm_lt
  let S := max B R
  have hS : 0<S := hB.trans_le (le_max_left B R)
  refine ⟨E,S,hEm,hS,hEb,?_,hbase,hEinv⟩
  intro z hsz
  have hout : (z : Sphere)∉⋃i,((↑) : ℂ → Sphere) '' closedBall (c i) (r i) := by
    intro hz'
    obtain ⟨i,w,hw,he⟩ := mem_iUnion.mp hz'
    have hwz : w=z := OnePoint.coe_injective he
    subst w
    have hlt := hbound z (mem_iUnion.mpr ⟨i,hw⟩)
    exact (not_lt_of_ge ((le_max_left B R).trans hsz)) hlt
  rw [hbase hout,sphereCoefficient_coe,hz z ((le_max_right B R).trans hsz)]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
def HasWeakPartialDeriv (i : Fin d) (g f : (EuclideanSpace ℝ (Fin d)) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ φ : (EuclideanSpace ℝ (Fin d)) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in Ω, g x * φ x
def HasWeakGrad (G : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ i : Fin d, HasWeakPartialDeriv i (fun x => G x i) f Ω
omit [NeZero d] in
theorem HasWeakPartialDeriv.ae_eq {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {i : Fin d} {g₁ g₂ f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (h1 : HasWeakPartialDeriv i g₁ f Ω) (h2 : HasWeakPartialDeriv i g₂ f Ω)
    (hg₁ : LocallyIntegrable g₁ (volume.restrict Ω))
    (hg₂ : LocallyIntegrable g₂ (volume.restrict Ω)) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  suffices h : ∀ᵐ x ∂(volume.restrict Ω), (g₁ - g₂) x = 0 by
    filter_upwards [h] with x hx
    simp [sub_eq_zero] at hx
    exact hx
  rw [ae_restrict_iff' hΩ.measurableSet]
  apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΩ
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict (hg₁.sub hg₂)
  · intro φ hφ hφ_supp hφ_tsupport
    have eq1 := h1 φ hφ hφ_supp hφ_tsupport
    have eq2 := h2 φ hφ hφ_supp hφ_tsupport
    have h_eq : ∫ x in Ω, g₁ x * φ x = ∫ x in Ω, g₂ x * φ x := by
      linarith
    have h_zero : ∀ x, x ∉ Ω → φ x • (g₁ - g₂) x = 0 := by
      intro x hx
      have hφx : φ x = 0 := by
        by_contra h
        exact hx (hφ_tsupport (subset_tsupport _ h))
      simp [hφx]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_zero]
    simp_rw [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub]
    · simp_rw [mul_comm (φ _)]
      linarith
    ·
      have : Integrable (fun x => φ x • g₁ x) (volume.restrict Ω) :=
        hg₁.integrable_smul_left_of_hasCompactSupport hφ.continuous hφ_supp
      simpa [smul_eq_mul] using this
    ·
      have : Integrable (fun x => φ x • g₂ x) (volume.restrict Ω) :=
        hg₂.integrable_smul_left_of_hasCompactSupport hφ.continuous hφ_supp
      simpa [smul_eq_mul] using this
omit [NeZero d] in
theorem HasWeakPartialDeriv.restrict {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ' : IsOpen Ω') (h_sub : Ω' ⊆ Ω)
    {i : Fin d} {g f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : HasWeakPartialDeriv i g f Ω) :
    HasWeakPartialDeriv i g f Ω' := by
  let _ := hΩ'
  intro φ hφ_smooth hφ_compact hφ_supp
  have hφ_supp_Ω : tsupport φ ⊆ Ω := hφ_supp.trans h_sub
  have key := hf φ hφ_smooth hφ_compact hφ_supp_Ω
  have h1 : ∀ x, x ∉ Ω' → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    have hx_notin : x ∉ tsupport φ := fun h => hx (hφ_supp h)
    have hφ_eq : φ =ᶠ[𝓝 x] 0 :=
      (isClosed_tsupport (f := φ)).isOpen_compl.eventually_mem hx_notin |>.mono
        (fun y hy => image_eq_zero_of_notMem_tsupport hy)
    rw [Filter.EventuallyEq.fderiv_eq hφ_eq]
    simp
  have h2 : ∀ x, x ∉ Ω' → g x * φ x = 0 := by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ_supp h))]
  have h3 : ∀ x, x ∉ Ω → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 :=
    fun x hx => h1 x (fun h => hx (h_sub h))
  have h4 : ∀ x, x ∉ Ω → g x * φ x = 0 :=
    fun x hx => h2 x (fun h => hx (h_sub h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    setIntegral_eq_integral_of_forall_compl_eq_zero h2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h3,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h4,
    key]
end DeGiorgi
end
end OMA
end
section
namespace OMA
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
def MemW1p (p : ℝ≥0∞) (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d)) := volume) : Prop :=
  MemLp f p (μ.restrict Ω) ∧
  ∀ i : Fin d, ∃ g : (EuclideanSpace ℝ (Fin d)) → ℝ,
    MemLp g p (μ.restrict Ω) ∧ HasWeakPartialDeriv i g f Ω
structure MemW1pWitness (p : ℝ≥0∞) (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d)) := volume) where
  memLp : MemLp f p (μ.restrict Ω)
  weakGrad : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))
  weakGrad_component_memLp : ∀ i : Fin d,
    MemLp (fun x => weakGrad x i) p (μ.restrict Ω)
  isWeakGrad : HasWeakGrad weakGrad f Ω
def MemW01p (p : ℝ≥0∞) (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d)) := volume) : Prop :=
  MemW1p p f Ω μ ∧
  ∃ (hw : MemW1pWitness p f Ω μ) (φ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ),
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
    (∀ n, HasCompactSupport (φ n)) ∧
    (∀ n, tsupport (φ n) ⊆ Ω) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - f x) p (μ.restrict Ω))
      atTop (nhds 0) ∧
    ∀ i : Fin d,
      Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
        p (μ.restrict Ω))
        atTop (nhds 0)
omit [NeZero d] in
theorem MemW1pWitness.memW1p
    {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hw : MemW1pWitness p f Ω μ) :
    MemW1p p f Ω μ := by
  refine ⟨hw.memLp, ?_⟩
  intro i
  exact ⟨fun x => hw.weakGrad x i, hw.weakGrad_component_memLp i, hw.isWeakGrad i⟩
set_option maxHeartbeats 480000 in
noncomputable def MemW1pWitness.add
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u v : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω) :
    MemW1pWitness 2 (fun x => u x + v x) Ω where
  memLp := hu.memLp.add hv.memLp
  weakGrad := fun x => hu.weakGrad x + hv.weakGrad x
  weakGrad_component_memLp := by
    intro i
    simpa using! (hu.weakGrad_component_memLp i).add (hv.weakGrad_component_memLp i)
  isWeakGrad := by
    intro i φ hφ hφ_supp hφ_sub
    let ei : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i (1 : ℝ)
    have hu_eq := hu.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hv_eq := hv.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hderiv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
      (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const
    have hderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
      hφ_supp.fderiv_apply (𝕜 := ℝ) ei
    have hu_int : Integrable (fun x => u x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hu_loc : LocallyIntegrable u (volume.restrict Ω) :=
        hu.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hu_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hv_int : Integrable (fun x => v x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hv_loc : LocallyIntegrable v (volume.restrict Ω) :=
        hv.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hv_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hgu_int : Integrable (fun x => hu.weakGrad x i * φ x) (volume.restrict Ω) := by
      have hgu_loc : LocallyIntegrable (fun x => hu.weakGrad x i) (volume.restrict Ω) :=
        (hu.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgu_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    have hgv_int : Integrable (fun x => hv.weakGrad x i * φ x) (volume.restrict Ω) := by
      have hgv_loc : LocallyIntegrable (fun x => hv.weakGrad x i) (volume.restrict Ω) :=
        (hv.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgv_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    have hfun :
        (fun x => (u x + v x) * (fderiv ℝ φ x) ei) =
          (fun x => u x * (fderiv ℝ φ x) ei + v x * (fderiv ℝ φ x) ei) := by
      ext x
      ring
    have hgrad :
        (fun x => (hu.weakGrad x i + hv.weakGrad x i) * φ x) =
          (fun x => hu.weakGrad x i * φ x + hv.weakGrad x i * φ x) := by
      ext x
      ring
    calc
      ∫ x in Ω, (u x + v x) * (fderiv ℝ φ x) ei
          = (-∫ x in Ω, hu.weakGrad x i * φ x) + (-∫ x in Ω, hv.weakGrad x i * φ x) := by
            rw [hfun, integral_add hu_int hv_int, hu_eq, hv_eq]
      _ = -((∫ x in Ω, hu.weakGrad x i * φ x) + (∫ x in Ω, hv.weakGrad x i * φ x)) := by
            ring
      _ = -∫ x in Ω, (hu.weakGrad x i * φ x + hv.weakGrad x i * φ x) := by
            rw [integral_add hgu_int hgv_int]
      _ = -∫ x in Ω, ((fun x => hu.weakGrad x + hv.weakGrad x) x i * φ x) := by
            congr 2
            ext x
            simpa [Pi.add_apply] using (congrFun hgrad x).symm
noncomputable def MemW1pWitness.restrict
    {p : ℝ≥0∞} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hΩ' : IsOpen Ω')
    (hsub : Ω' ⊆ Ω)
    (hw : MemW1pWitness p f Ω) :
    MemW1pWitness p f Ω' where
  memLp := hw.memLp.mono_measure (Measure.restrict_mono_set volume hsub)
  weakGrad := hw.weakGrad
  weakGrad_component_memLp := by
    intro i
    exact (hw.weakGrad_component_memLp i).mono_measure (Measure.restrict_mono_set volume hsub)
  isWeakGrad := by
    intro i
    exact HasWeakPartialDeriv.restrict hΩ' hsub (hw.isWeakGrad i)
set_option maxHeartbeats 480000 in
noncomputable def MemW1pWitness.smul
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : MemW1pWitness 2 u Ω) (c : ℝ) :
    MemW1pWitness 2 (fun x => c * u x) Ω where
  memLp := hu.memLp.const_mul c
  weakGrad := fun x => c • hu.weakGrad x
  weakGrad_component_memLp := by
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using (hu.weakGrad_component_memLp i).const_mul c
  isWeakGrad := by
    intro i φ hφ hφ_supp hφ_sub
    let ei : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i (1 : ℝ)
    have hu_eq := hu.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hderiv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
      (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const
    have hderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
      hφ_supp.fderiv_apply (𝕜 := ℝ) ei
    have hu_int : Integrable (fun x => u x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hu_loc : LocallyIntegrable u (volume.restrict Ω) :=
        hu.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hu_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hgu_int : Integrable (fun x => hu.weakGrad x i * φ x) (volume.restrict Ω) := by
      have hgu_loc : LocallyIntegrable (fun x => hu.weakGrad x i) (volume.restrict Ω) :=
        (hu.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgu_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    calc
      ∫ x in Ω, (c * u x) * (fderiv ℝ φ x) ei
          = ∫ x in Ω, c * (u x * (fderiv ℝ φ x) ei) := by
              congr with x
              ring
      _ = c * ∫ x in Ω, u x * (fderiv ℝ φ x) ei := by
            rw [integral_const_mul]
      _ = c * (-∫ x in Ω, hu.weakGrad x i * φ x) := by rw [hu_eq]
      _ = -(c * ∫ x in Ω, hu.weakGrad x i * φ x) := by ring
      _ = -∫ x in Ω, c * (hu.weakGrad x i * φ x) := by
            rw [integral_const_mul]
      _ = -∫ x in Ω, (c * hu.weakGrad x i) * φ x := by
            congr 2
            ext x
            ring
      _ = -∫ x in Ω, ((fun x => c • hu.weakGrad x) x i * φ x) := by
            simp [smul_eq_mul]
omit [NeZero d] in
theorem MemW01p.memW1p
    {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hf : MemW01p p f Ω μ) :
    MemW1p p f Ω μ :=
  hf.1
set_option maxHeartbeats 480000 in
theorem MemW01p.add
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u v : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : MemW01p 2 u Ω) (hv : MemW01p 2 v Ω) :
    MemW01p 2 (fun x => u x + v x) Ω := by
  let _ := (inferInstance : NeZero d)
  rcases hu with ⟨_, hwu, φu, hφu_smooth, hφu_compact, hφu_sub, hφu_fun, hφu_grad⟩
  rcases hv with ⟨_, hwv, φv, hφv_smooth, hφv_compact, hφv_sub, hφv_fun, hφv_grad⟩
  refine ⟨(hwu.add hwv).memW1p, hwu.add hwv, fun n x => φu n x + φv n x, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hφu_smooth n).add (hφv_smooth n)
  · intro n
    exact (hφu_compact n).add (hφv_compact n)
  · intro n
    exact (tsupport_add (φu n) (φv n)).trans <| union_subset (hφu_sub n) (hφv_sub n)
  ·
    have hupper :
        ∀ n,
          eLpNorm (fun x => (φu n x + φv n x) - (u x + v x)) 2 (volume.restrict Ω) ≤
            eLpNorm (fun x => φu n x - u x) 2 (volume.restrict Ω) +
              eLpNorm (fun x => φv n x - v x) 2 (volume.restrict Ω) := by
      intro n
      have hφu_mem : MemLp (φu n) 2 (volume.restrict Ω) :=
        ((hφu_smooth n).continuous.memLp_of_hasCompactSupport (hφu_compact n)).restrict Ω
      have hφv_mem : MemLp (φv n) 2 (volume.restrict Ω) :=
        ((hφv_smooth n).continuous.memLp_of_hasCompactSupport (hφv_compact n)).restrict Ω
      have hdu_mem : MemLp (fun x => φu n x - u x) 2 (volume.restrict Ω) :=
        hφu_mem.sub hwu.memLp
      have hdv_mem : MemLp (fun x => φv n x - v x) 2 (volume.restrict Ω) :=
        hφv_mem.sub hwv.memLp
      have hEq :
          (fun x => (φu n x + φv n x) - (u x + v x)) =
            (fun x => (φu n x - u x) + (φv n x - v x)) := by
        ext x
        ring
      rw [hEq]
      exact eLpNorm_add_le hdu_mem.1 hdv_mem.1 (by norm_num)
    have hsum :
        Tendsto
          (fun n =>
            eLpNorm (fun x => φu n x - u x) 2 (volume.restrict Ω) +
              eLpNorm (fun x => φv n x - v x) 2 (volume.restrict Ω))
          atTop (nhds (0 + 0)) :=
      hφu_fun.add hφv_fun
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hupper
    simpa using hsum
  · intro i
    have hupper :
        ∀ n,
          eLpNorm
              (fun x =>
                (fderiv ℝ (fun y => φu n y + φv n y) x) (EuclideanSpace.single i 1) -
                  (hwu.add hwv).weakGrad x i)
              2 (volume.restrict Ω) ≤
            eLpNorm
                (fun x => (fderiv ℝ (φu n) x) (EuclideanSpace.single i 1) - hwu.weakGrad x i)
                2 (volume.restrict Ω) +
              eLpNorm
                (fun x => (fderiv ℝ (φv n) x) (EuclideanSpace.single i 1) - hwv.weakGrad x i)
                2 (volume.restrict Ω) := by
      intro n
      let ei : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i (1 : ℝ)
      have hderiv_u_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun x => (fderiv ℝ (φu n) x) ei) :=
        ((hφu_smooth n).fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
      have hderiv_v_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun x => (fderiv ℝ (φv n) x) ei) :=
        ((hφv_smooth n).fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
      have hderiv_u_mem : MemLp (fun x => (fderiv ℝ (φu n) x) ei) 2 (volume.restrict Ω) :=
        (hderiv_u_smooth.continuous.memLp_of_hasCompactSupport ((hφu_compact n).fderiv_apply (𝕜 := ℝ) ei)).restrict Ω
      have hderiv_v_mem : MemLp (fun x => (fderiv ℝ (φv n) x) ei) 2 (volume.restrict Ω) :=
        (hderiv_v_smooth.continuous.memLp_of_hasCompactSupport ((hφv_compact n).fderiv_apply (𝕜 := ℝ) ei)).restrict Ω
      have hdu_mem :
          MemLp (fun x => (fderiv ℝ (φu n) x) ei - hwu.weakGrad x i) 2 (volume.restrict Ω) :=
        hderiv_u_mem.sub (hwu.weakGrad_component_memLp i)
      have hdv_mem :
          MemLp (fun x => (fderiv ℝ (φv n) x) ei - hwv.weakGrad x i) 2 (volume.restrict Ω) :=
        hderiv_v_mem.sub (hwv.weakGrad_component_memLp i)
      have hEq :
          (fun x =>
            (fderiv ℝ (fun y => φu n y + φv n y) x) ei - (hwu.add hwv).weakGrad x i) =
            (fun x =>
              ((fderiv ℝ (φu n) x) ei - hwu.weakGrad x i) +
                ((fderiv ℝ (φv n) x) ei - hwv.weakGrad x i)) := by
        ext x
        have hfd :
            fderiv ℝ (fun y => φu n y + φv n y) x =
              fderiv ℝ (φu n) x + fderiv ℝ (φv n) x := by
          have hu_diff : DifferentiableAt ℝ (φu n) x :=
            ((hφu_smooth n).contDiffAt).differentiableAt (by norm_num)
          have hv_diff : DifferentiableAt ℝ (φv n) x :=
            ((hφv_smooth n).contDiffAt).differentiableAt (by norm_num)
          exact fderiv_add hu_diff hv_diff
        simp [ei, MemW1pWitness.add, hfd]
        ring
      rw [hEq]
      exact eLpNorm_add_le hdu_mem.1 hdv_mem.1 (by norm_num)
    have hsum :
        Tendsto
          (fun n =>
            eLpNorm
                (fun x => (fderiv ℝ (φu n) x) (EuclideanSpace.single i 1) - hwu.weakGrad x i)
                2 (volume.restrict Ω) +
              eLpNorm
                (fun x => (fderiv ℝ (φv n) x) (EuclideanSpace.single i 1) - hwv.weakGrad x i)
                2 (volume.restrict Ω))
          atTop (nhds (0 + 0)) :=
      (hφu_grad i).add (hφv_grad i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hupper
    simpa using hsum
theorem MemW01p.smul
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : (EuclideanSpace ℝ (Fin d)) → ℝ} (c : ℝ)
    (hu : MemW01p 2 u Ω) :
    MemW01p 2 (fun x => c * u x) Ω := by
  let _ := (inferInstance : NeZero d)
  rcases hu with ⟨_, hwu, φ, hφ_smooth, hφ_compact, hφ_sub, hφ_fun, hφ_grad⟩
  refine ⟨(hwu.smul c).memW1p, hwu.smul c, fun n x => c * φ n x, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simpa [smul_eq_mul] using (contDiff_const.mul (hφ_smooth n))
  · intro n
    simpa [Pi.smul_apply, smul_eq_mul] using! (hφ_compact n).smul_left (f := fun _ : (EuclideanSpace ℝ (Fin d)) => c)
  · intro n
    simpa [Pi.smul_apply, smul_eq_mul] using
      (tsupport_smul_subset_right (fun _ : (EuclideanSpace ℝ (Fin d)) => c) (φ n)).trans (hφ_sub n)
  ·
    have hscaled :
        Tendsto
          (fun n =>
            ‖c‖ₑ * eLpNorm (fun x => φ n x - u x) 2 (volume.restrict Ω))
          atTop (nhds (‖c‖ₑ * 0)) :=
      ENNReal.Tendsto.const_mul hφ_fun (Or.inr ENNReal.coe_ne_top)
    have hEq :
        (fun n => eLpNorm (fun x => c * φ n x - c * u x) 2 (volume.restrict Ω)) =
          (fun n => ‖c‖ₑ * eLpNorm (fun x => φ n x - u x) 2 (volume.restrict Ω)) := by
      funext n
      have hfun :
          (fun x => c * φ n x - c * u x) = c • (fun x => φ n x - u x) := by
        ext x
        simp [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfun, eLpNorm_const_smul]
    rw [hEq]
    simpa using hscaled
  · intro i
    have hscaled :
        Tendsto
          (fun n =>
            ‖c‖ₑ *
              eLpNorm
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwu.weakGrad x i)
                2 (volume.restrict Ω))
          atTop (nhds (‖c‖ₑ * 0)) :=
      ENNReal.Tendsto.const_mul (hφ_grad i) (Or.inr ENNReal.coe_ne_top)
    have hEq :
        (fun n =>
          eLpNorm
            (fun x =>
              (fderiv ℝ (fun y => c * φ n y) x) (EuclideanSpace.single i 1) -
                (hwu.smul c).weakGrad x i)
            2 (volume.restrict Ω)) =
          (fun n =>
            ‖c‖ₑ *
              eLpNorm
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwu.weakGrad x i)
                2 (volume.restrict Ω)) := by
      funext n
      have hfun :
          (fun x =>
            (fderiv ℝ (fun y => c * φ n y) x) (EuclideanSpace.single i 1) -
              (hwu.smul c).weakGrad x i) =
            c • (fun x =>
              (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwu.weakGrad x i) := by
        ext x
        have hfd : fderiv ℝ (fun y => c * φ n y) x = c • fderiv ℝ (φ n) x := by
          simpa [smul_eq_mul] using! congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := φ n) c) x
        simp [MemW1pWitness.smul, Pi.smul_apply, smul_eq_mul, hfd]
        ring
      rw [hfun, eLpNorm_const_smul]
    rw [hEq]
    simpa using hscaled
theorem MemW01p.sub
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u v : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : MemW01p 2 u Ω) (hv : MemW01p 2 v Ω) :
    MemW01p 2 (fun x => u x - v x) Ω := by
  simpa [sub_eq_add_neg, Pi.smul_apply, smul_eq_mul] using hu.add (hv.smul (-1))
end DeGiorgi
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
local instance : MetricSpace Sphere := sphereMetric
local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
include schFact in
lemma exists_round_invariant_principal_approximation_with_coefficient {I : Type*} [Finite I]
    (c : I → ℂ) (r : I → ℝ) (hr : ∀i,0<r i)
    (hd : Pairwise (fun i j => Disjoint
      (((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i))
      (((↑) : ℂ → Sphere) '' Metric.closedBall (c j) (r j))))
    (μ : ℂ → ℂ) (hm : Measurable μ) {k R : ℝ}
    (hk : 0≤k) (hk1 : k<1) (hb : ∀z,‖μ z‖≤k) (hz : ∀z,R≤‖z‖ → μ z=0) :
    ∃ (E : Sphere → ℂ) (T : ℝ) (g : PlaneL2)
      (S : PrincipalSmoothApproximation g k T) (_L : PrincipalMapLimit S),
      Measurable E ∧ (∀z : ℂ,T≤‖z‖ → E (z : Sphere)=0) ∧ (∀p,‖E p‖≤k) ∧
      EqOn E (sphereCoefficient 0 μ)
        (⋃i,((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i))ᶜ ∧
      (∀i p,E p=roundReflectionCoefficient (c i) p
        (E (roundDiskReflection (c i) (r i) (hr i) p))) ∧
      (∀ᵐz ∂volume,g z=E (z : Sphere)*(1+beurling g z)) ∧
      ∀ᵐz ∂volume,Tendsto (fun n => S.coefficient n z) atTop (𝓝 (E (z : Sphere))) := by
  obtain ⟨E,T,hEm,hT,hEb,hEz,hEf,hEinv⟩ := exists_compact_reflection_coefficient c r hr hd μ hm hk hb hz
  have hμm : AEStronglyMeasurable (fun z : ℂ => E (z : Sphere)) volume :=
    (hEm.comp OnePoint.continuous_coe.measurable).aestronglyMeasurable
  obtain ⟨g,S,L,he,hc⟩ := exists_principal_complex_coefficient_data (fun z : ℂ => E (z : Sphere))
    hμm hk hk1 (fun z => hEb (z : Sphere)) hEz
  exact ⟨E,T,g,S,L,hEm,hEz,hEb,hEf,hEinv,he,hc⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
theorem IsSmoothSphereAt.continuousAt_finite_map
    {f : Sphere → Sphere} {z : ℂ} (hf : IsSmoothSphereAt f (z : Sphere))
    (hfinite : f (z : Sphere) ≠ OnePoint.infty) :
    ContinuousAt (fun w : ℂ => finiteCoord (f (w : Sphere))) z := by
  have he : sphereLocalMap f (z : Sphere) =
      fun w : ℂ => finiteCoord (f (w : Sphere)) := by
    funext w
    simp only [sphereLocalMap, chart, hfinite, ite_false, chartSymm_coe_apply]
  have hd := hf.2
  rw [he, chart_coe_self] at hd
  exact hd.continuousAt
theorem finite_part_image_eq {f : Sphere → Sphere} {S : Set ℂ}
    (hfinite : ∀ z ∈ S, f (z : Sphere) ≠ OnePoint.infty) :
    (fun z : ℂ => finiteCoord (f (z : Sphere))) '' S =
      ((↑) : ℂ → Sphere) ⁻¹' (f '' (((↑) : ℂ → Sphere) '' S)) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨x, hx, rfl⟩, (coe_finiteCoord (hfinite x hx)).symm⟩
  · rintro ⟨p, ⟨x, hx, rfl⟩, he⟩
    exact ⟨x, hx, by change finiteCoord (f (x : Sphere)) = z; rw [he, finiteCoord_coe]⟩
theorem IsSmoothSphereEquivalence.finite_open_embedding
    {f fi : Sphere → Sphere} {U V : Set Sphere} (h : IsSmoothSphereEquivalence f fi U V)
    (hinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty) (hV : IsOpen V) :
    ContinuousOn (fun z : ℂ => finiteCoord (f (z : Sphere))) (((↑) : ℂ → Sphere) ⁻¹' U) ∧
      (∀ S : Set ℂ, IsOpen S → S ⊆ ((↑) : ℂ → Sphere) ⁻¹' U →
        IsOpen ((fun z : ℂ => finiteCoord (f (z : Sphere))) '' S)) ∧
      InjOn (fun z : ℂ => finiteCoord (f (z : Sphere))) (((↑) : ℂ → Sphere) ⁻¹' U) := by
  refine ⟨fun z hz => ((h.smooth _ hz).continuousAt_finite_map
    (h.finite_forward hinf hfix hz)).continuousWithinAt, ?_, ?_⟩
  · intro S hS hSU
    rw [finite_part_image_eq (fun z hz => h.finite_forward hinf hfix (hSU hz))]
    apply IsOpen.preimage OnePoint.continuous_coe
    apply h.isOpen_image hV (OnePoint.isOpen_image_coe.mpr hS)
    rintro _ ⟨z, hz, rfl⟩
    exact hSU hz
  · intro x hx y hy he
    apply OnePoint.coe_injective
    apply h.bijOn.injOn hx hy
    exact (coe_finiteCoord (h.finite_forward hinf hfix hx)).symm.trans
      ((congrArg ((↑) : ℂ → Sphere) he).trans (coe_finiteCoord (h.finite_forward hinf hfix hy)))
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
lemma IsConformalOn.finite_open_embedding
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) (hi : InjOn f U) (hinf : ∞ ∈ U) (hfix : f ∞=∞) :
    DifferentiableOn ℂ (fun z : ℂ => finiteCoord (f (z : Sphere)))
        (((↑) : ℂ → Sphere) ⁻¹' U) ∧
    (∀ S : Set ℂ, IsOpen S → S ⊆ ((↑) : ℂ → Sphere) ⁻¹' U →
      IsOpen ((fun z : ℂ => finiteCoord (f (z : Sphere))) '' S)) ∧
    InjOn (fun z : ℂ => finiteCoord (f (z : Sphere)))
        (((↑) : ℂ → Sphere) ⁻¹' U) := by
  have hfin (z : ℂ) (hz : (z : Sphere) ∈ U) : f (z : Sphere) ≠ ∞ :=
    finite_image_of_fixes_infty hi hinf hfix hz
  refine ⟨fun z hz => (analyticAt_finite_map_of_conformal hU hf hz
    (hfin z hz)).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro S hS hSU
    rw [finite_part_image_eq (fun z hz => hfin z (hSU hz))]
    apply IsOpen.preimage OnePoint.continuous_coe
    exact hf.isOpen_image hU (OnePoint.isOpen_image_coe.mpr hS)
      (by rintro _ ⟨z,hz,rfl⟩; exact hSU hz)
  · intro x hx y hy he
    apply OnePoint.coe_injective
    apply hi hx hy
    exact (coe_finiteCoord (hfin x hx)).symm.trans
      ((congrArg ((↑) : ℂ → Sphere) he).trans (coe_finiteCoord (hfin y hy)))
lemma finite_part_sphere_image {f : Sphere → Sphere} {S : Set ℂ}
    (hfin : ∀ z ∈ S, f (z : Sphere) ≠ ∞) :
    ((↑) : ℂ → Sphere) '' ((fun z : ℂ => finiteCoord (f (z : Sphere))) '' S) =
      f '' (((↑) : ℂ → Sphere) '' S) := by
  rw [image_image, image_image]
  exact image_congr (fun z hz => coe_finiteCoord (hfin z hz))
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
include schFact in
lemma exists_conformal_jordan_cap_image
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) (hi : InjOn f U) (hinf : ∞ ∈ U) (hfix : f ∞=∞)
    (H : ℂ ≃ₜ ℂ) (hHU : closedTerminalCap H ⊆ U) :
    ∃ K : ℂ ≃ₜ ℂ, f '' closedTerminalCap H = closedTerminalCap K := by
  obtain ⟨hd,ho,hij⟩ := hf.finite_open_embedding hU hi hinf hfix
  have hsub : closure (jordanInterior H) ⊆ ((↑) : ℂ → Sphere) ⁻¹' U :=
    fun z hz => hHU ⟨z,hz,rfl⟩
  obtain ⟨K,_hKi,hKc,_hKf⟩ := exists_jordan_image_disk (Fact.out : PlanarSchoenflies)
    (hU.preimage OnePoint.continuous_coe) hd.continuousOn ho hij H hsub
  refine ⟨K,?_⟩
  rw [closedTerminalCap, ← finite_part_sphere_image
    (fun z hz => finite_image_of_fixes_infty hi hinf hfix (hsub hz)), hKc]
  rfl
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
include schFact in
set_option maxHeartbeats 480000 in
lemma exists_jordan_circularization_step_full {I : Type*} [Finite I]
    (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) (j : I) :
    ∃ (K : I → ℂ ≃ₜ ℂ) (F : Sphere → Sphere) (c : ℂ) (r : ℝ),
      0<r ∧ IsPrincipalNormalized F ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (K i))) ∧
      jordanInterior (K j)=ball c r ∧
      (∀ i, i≠j → F '' closedTerminalCap (H i)=closedTerminalCap (K i)) ∧
      IsConformalEquivalence F (closedTerminalCap (H j))ᶜ
        ((((↑) : ℂ → Sphere) '' closedBall c r)ᶜ) ∧
      IsConformalEquivalence F (openCompletedRegion H) (openCompletedRegion K) := by
  classical
  obtain ⟨F,c,r,hr,hnorm,hF⟩ := exists_principal_jordan_circle_map (H j)
  let D := ((↑) : ℂ → Sphere) '' closedBall c r
  have hS : IsOpen (closedTerminalCap (H j))ᶜ :=
    (isCompact_closedTerminalCap (H j)).isClosed.isOpen_compl
  have hinf : ∞ ∈ (closedTerminalCap (H j))ᶜ := by
    rintro ⟨z,_hz,he⟩
    exact OnePoint.coe_ne_infty z he
  have hold := disjoint_closedTerminalCaps H hdisj
  have hinside (i : I) (hi : i≠j) :
      closedTerminalCap (H i) ⊆ (closedTerminalCap (H j))ᶜ := by
    intro p hp hpj
    exact Set.disjoint_left.mp (hold hi) hp hpj
  have himages (i : I) (hi : i≠j) :
      ∃ K : ℂ ≃ₜ ℂ, F '' closedTerminalCap (H i)=closedTerminalCap K :=
    exists_conformal_jordan_cap_image hF.1 hS hF.bijOn.injOn hinf hnorm.1 (H i)
      (hinside i hi)
  let J := roundJordanAt c r hr
  let K : I → ℂ ≃ₜ ℂ := fun i => if hi : i=j then J else (himages i hi).choose
  have hKj : K j=J := by simp [K]
  have hselected : closedTerminalCap (K j)=D := by
    rw [hKj]
    exact congrArg (fun S : Set ℂ => ((↑) : ℂ → Sphere) '' S)
      (roundJordanAt_closure c r hr)
  have hother (i : I) (hi : i≠j) :
      F '' closedTerminalCap (H i)=closedTerminalCap (K i) := by
    simpa only [K,dif_neg hi] using (himages i hi).choose_spec
  have hout (i : I) (hi : i≠j) : closedTerminalCap (K i) ⊆ Dᶜ := by
    rw [← hother i hi]
    rintro _ ⟨p,hp,rfl⟩
    exact hF.bijOn.mapsTo (hinside i hi hp)
  have hnew : Pairwise (Disjoint on fun i => closedTerminalCap (K i)) := by
    intro i k hik
    change Disjoint (closedTerminalCap (K i)) (closedTerminalCap (K k))
    by_cases hij : i=j
    · subst i
      rw [hselected]
      exact Set.disjoint_left.mpr (fun p hp hk => hout k hik.symm hk hp)
    by_cases hkj : k=j
    · subst k
      rw [hselected]
      exact Set.disjoint_left.mpr (fun p hp hk => hout i hij hp hk)
    apply Set.disjoint_left.mpr
    intro p hp hk
    rw [← hother i hij] at hp
    rw [← hother k hkj] at hk
    obtain ⟨x,hx,rfl⟩ := hp
    obtain ⟨y,hy,he⟩ := hk
    have hyx : y=x := hF.bijOn.injOn (hinside k hkj hy) (hinside i hij hx) he
    exact Set.disjoint_left.mp (hold hik) hx (hyx ▸ hy)
  have hnewplane : Pairwise (Disjoint on fun i => closure (jordanInterior (K i))) := by
    intro i k hik
    exact Set.disjoint_left.mpr (fun z hz hk =>
      Set.disjoint_left.mp (hnew hik) ⟨z,hz,rfl⟩ ⟨z,hk,rfl⟩)
  have hsource : openCompletedRegion H ⊆ (closedTerminalCap (H j))ᶜ := by
    intro p hp hpj
    exact hp (mem_iUnion.mpr ⟨j,hpj⟩)
  have himage : F '' openCompletedRegion H=openCompletedRegion K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩ hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      by_cases hij : i=j
      · subst i
        rw [hselected] at hi
        exact hF.bijOn.mapsTo (hsource hx) hi
      · rw [← hother i hij] at hi
        obtain ⟨z,hz,he⟩ := hi
        have hzx : z=x := hF.bijOn.injOn (hinside i hij hz) (hsource hx) he
        exact hx (mem_iUnion.mpr ⟨i,hzx ▸ hz⟩)
    · intro y hy
      have hyout : y ∈ Dᶜ := by
        intro hyd
        exact hy (mem_iUnion.mpr ⟨j,hselected.symm ▸ hyd⟩)
      obtain ⟨x,hxS,hxy⟩ := hF.bijOn.surjOn hyout
      refine ⟨x,?_,hxy⟩
      intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      by_cases hij : i=j
      · exact hxS (hij ▸ hi)
      · apply hy
        apply mem_iUnion.mpr
        refine ⟨i,?_⟩
        rw [← hother i hij, ← hxy]
        exact mem_image_of_mem F hi
  refine ⟨K,F,c,r,hr,hnorm,hnewplane,?_,hother,hF,?_⟩
  · rw [hKj]
    exact roundJordanAt_interior c r hr
  · rw [← himage]
    exact isConformalEquivalence_of_injOn (fun p hp => hF.1 p (hsource hp))
      (isOpen_openCompletedRegion H) (hF.bijOn.injOn.mono hsource)
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function Metric Filter Asymptotics Bornology
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
structure FiniteJordanConfiguration (I : Type*) where
  hole : I → ℂ ≃ₜ ℂ
  disjoint : Pairwise (Disjoint on fun i => closure (jordanInterior (hole i)))
namespace FiniteJordanConfiguration
variable {I : Type*} [Finite I]
def region (C : FiniteJordanConfiguration I) : Set Sphere := openCompletedRegion C.hole
lemma region_open (C : FiniteJordanConfiguration I) : IsOpen C.region :=
  isOpen_openCompletedRegion C.hole
lemma region_connected (C : FiniteJordanConfiguration I) : IsConnected C.region :=
  isConnected_openCompletedRegion C.hole C.disjoint
structure Step (C : FiniteJordanConfiguration I) (j : I) where
  target : FiniteJordanConfiguration I
  map : Sphere → Sphere
  center : ℂ
  radius : ℝ
  radius_pos : 0<radius
  principal : IsPrincipalNormalized map
  selected : jordanInterior (target.hole j)=ball center radius
  others : ∀ i, i≠j → map '' closedTerminalCap (C.hole i)=closedTerminalCap (target.hole i)
  conformal : IsConformalEquivalence map C.region target.region
  exterior_conformal : IsConformalEquivalence map (closedTerminalCap (C.hole j))ᶜ
    ((((↑) : ℂ → Sphere) '' closedBall center radius)ᶜ)
include schFact in
lemma step_nonempty (C : FiniteJordanConfiguration I) (j : I) : Nonempty (Step C j) := by
  obtain ⟨K,F,c,r,hr,hp,hd,hsel,ho,hext,hconf⟩ :=
    exists_jordan_circularization_step_full C.hole C.disjoint j
  exact ⟨⟨⟨K,hd⟩,F,c,r,hr,hp,hsel,ho,hconf,hext⟩⟩
def chosenStep (C : FiniteJordanConfiguration I) (j : I) : Step C j :=
  Classical.choice (step_nonempty C j)
def iterate (C : FiniteJordanConfiguration I) (schedule : ℕ → I) : ℕ → FiniteJordanConfiguration I
  | 0 => C
  | n+1 => (chosenStep (iterate C schedule n) (schedule n)).target
def stageMap (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ) : Sphere → Sphere :=
  (chosenStep (iterate C schedule n) (schedule n)).map
def cumulativeMap (C : FiniteJordanConfiguration I) (schedule : ℕ → I) : ℕ → Sphere → Sphere
  | 0 => id
  | n+1 => stageMap C schedule n ∘ cumulativeMap C schedule n
include schFact in
lemma stageMap_conformal (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ) :
    IsConformalEquivalence (stageMap C schedule n) (iterate C schedule n).region
      (iterate C schedule (n+1)).region :=
  (chosenStep (iterate C schedule n) (schedule n)).conformal
include schFact in
lemma cumulativeMap_conformal (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ) :
    IsConformalEquivalence (cumulativeMap C schedule n) C.region
      (iterate C schedule n).region := by
  induction n with
  | zero => exact isConformalEquivalence_id C.region
  | succ n ih => exact ih.trans (stageMap_conformal C schedule n)
end FiniteJordanConfiguration
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
def IsAnalyticJordanCap (H : ℂ ≃ₜ ℂ) : Prop :=
  ∃ (S : Set ℂ) (α : ℂ → ℂ) (c : ℂ) (r : ℝ), IsOpen S ∧ 0<r ∧
    closedBall c r⊆S ∧ DifferentiableOn ℂ α S ∧ InjOn α S ∧
    α '' closedBall c r=closure (jordanInterior H)
lemma isAnalyticJordanCap_of_round {H : ℂ ≃ₜ ℂ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (he : jordanInterior H=ball c r) : IsAnalyticJordanCap H := by
  refine ⟨univ,id,c,r,isOpen_univ,hr,subset_univ _,differentiableOn_id,injective_id.injOn,?_⟩
  rw [image_id,he,closure_ball _ hr.ne']
lemma IsAnalyticJordanCap.conformal_image {H K : ℂ ≃ₜ ℂ} (hH : IsAnalyticJordanCap H)
    {f : Sphere → Sphere} {U V : Set Sphere}
    (hf : IsConformalEquivalence f U V) (hU : IsOpen U)
    (hinf : ∞∈U) (hfix : f ∞=∞) (hHU : closedTerminalCap H⊆U)
    (himage : f '' closedTerminalCap H=closedTerminalCap K) : IsAnalyticJordanCap K := by
  obtain ⟨S,α,c,r,hS,hr,hDS,hα,hi,hαeq⟩ := hH
  let g : ℂ → ℂ := fun z => finiteCoord (f (z : Sphere))
  let P := ((↑) : ℂ → Sphere) ⁻¹' U
  have hP : IsOpen P := hU.preimage OnePoint.continuous_coe
  obtain ⟨hgd,_,hgi⟩ := hf.1.finite_open_embedding hU hf.bijOn.injOn hinf hfix
  let W := S ∩ α ⁻¹' P
  have hW : IsOpen W := hα.continuousOn.isOpen_inter_preimage hS hP
  have hDW : closedBall c r⊆W := by
    intro z hz
    refine ⟨hDS hz,?_⟩
    apply hHU
    refine ⟨α z,?_,rfl⟩
    rw [←hαeq]
    exact mem_image_of_mem α hz
  have hfin : ∀z∈closure (jordanInterior H),f (z : Sphere)≠∞ :=
    fun z hz => finite_image_of_fixes_infty hf.bijOn.injOn hinf hfix (hHU ⟨z,hz,rfl⟩)
  have hgimage : g '' closure (jordanInterior H)=closure (jordanInterior K) := by
    apply OnePoint.coe_injective.image_injective
    rw [finite_part_sphere_image hfin]
    exact himage
  refine ⟨W,g ∘ α,c,r,hW,hr,hDW,?_,?_,?_⟩
  · exact hgd.comp (hα.mono inter_subset_left) (fun _ hz => hz.2)
  · exact hgi.comp (hi.mono inter_subset_left) (fun _ hz => hz.2)
  · rw [image_comp,hαeq,hgimage]
namespace FiniteJordanConfiguration
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I} {j : I}
omit [Finite I] in
lemma Step.analytic_selected (q : Step C j) : IsAnalyticJordanCap (q.target.hole j) :=
  isAnalyticJordanCap_of_round q.radius_pos q.selected
omit [Finite I] in
lemma Step.analytic_other (q : Step C j) {i : I} (hij : i≠j)
    (ha : IsAnalyticJordanCap (C.hole i)) : IsAnalyticJordanCap (q.target.hole i) := by
  let U := (closedTerminalCap (C.hole j))ᶜ
  have hU : IsOpen U := (isCompact_closedTerminalCap (C.hole j)).isClosed.isOpen_compl
  have hinf : ∞∈U := by
    rintro ⟨z,_,he⟩
    exact OnePoint.coe_ne_infty z he
  have hHU : closedTerminalCap (C.hole i)⊆U := by
    intro x hx hxj
    exact Set.disjoint_left.mp (disjoint_closedTerminalCaps C.hole C.disjoint hij) hx hxj
  exact ha.conformal_image q.exterior_conformal hU hinf q.principal.1 hHU (q.others i hij)
include schFact in
lemma iterate_analytic_of_visited (C : FiniteJordanConfiguration I) (schedule : ℕ → I)
    (n : ℕ) (i : I) (hv : ∃k<n,schedule k=i) :
    IsAnalyticJordanCap ((iterate C schedule n).hole i) := by
  induction n with
  | zero => obtain ⟨k,hk,_⟩ := hv;omega
  | succ n ih =>
    by_cases hi : i=schedule n
    · subst i
      exact (chosenStep (iterate C schedule n) (schedule n)).analytic_selected
    · apply (chosenStep (iterate C schedule n) (schedule n)).analytic_other hi
      apply ih
      obtain ⟨k,hk,hki⟩ := hv
      have hkn : k≠n := by
        intro he
        subst k
        exact hi hki.symm
      exact ⟨k,by omega,hki⟩
end FiniteJordanConfiguration
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
omit schFact in
lemma holomorphic_injOn_isOpen_image {S : Set ℂ} {f : ℂ → ℂ}
    (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) (hi : InjOn f S)
    {T : Set ℂ} (hT : IsOpen T) (hTS : T⊆S) : IsOpen (f '' T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  rw [←holomorphicInjOn_map_nhds hS hf hi (hTS hz)]
  exact image_mem_map (hT.mem_nhds hz)
include schFact in
lemma exists_analytic_jordan_parametrization {H : ℂ ≃ₜ ℂ} (hH : IsAnalyticJordanCap H) :
    ∃ (S : Set ℂ) (α : ℂ → ℂ) (c : ℂ) (r : ℝ), IsOpen S ∧ 0<r ∧
      closedBall c r⊆S ∧ DifferentiableOn ℂ α S ∧ InjOn α S ∧
      α '' closedBall c r=closure (jordanInterior H) ∧
      α '' sphere c r=frontier (jordanInterior H) := by
  obtain ⟨S,α,c,r,hS,hr,hDS,hα,hi,he⟩ := hH
  let J := roundJordanAt c r hr
  have hJcl : closure (jordanInterior J)=closedBall c r := roundJordanAt_closure c r hr
  have hJS : closure (jordanInterior J)⊆S := by rwa [hJcl]
  obtain ⟨K,_,hKcl,hKf⟩ := exists_jordan_image_disk (Fact.out : PlanarSchoenflies) hS hα.continuousOn
    (fun _ hT hTS => holomorphic_injOn_isOpen_image hS hα hi hT hTS) hi J hJS
  rw [hJcl,he] at hKcl
  have hKI : jordanInterior K=jordanInterior H := by
    calc
      jordanInterior K = interior (closure (jordanInterior K)) :=
        (interior_closure_jordanInterior K).symm
      _ = interior (closure (jordanInterior H)) := congrArg interior hKcl.symm
      _ = jordanInterior H := interior_closure_jordanInterior H
  have hJfront : frontier (jordanInterior J)=sphere c r := by
    rw [roundJordanAt_interior,frontier_ball _ hr.ne']
  refine ⟨S,α,c,r,hS,hr,hDS,hα,hi,he,?_⟩
  rw [←hJfront,←hKf,hKI]
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function Filter Metric Complex
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
include schFact in
set_option maxHeartbeats 480000 in
lemma exists_unit_analytic_jordan_parametrization {H:ℂ≃ₜℂ} (hH:IsAnalyticJordanCap H) :
    ∃S:Set ℂ, ∃β:ℂ→ℂ, IsOpen S ∧ closedBall 0 1⊆S ∧
      DifferentiableOn ℂ β S ∧ InjOn β S ∧
      β '' closedBall 0 1=closure (jordanInterior H) ∧
      β '' sphere 0 1=frontier (jordanInterior H) := by
  obtain ⟨W,α,c,r,hW,hr,hDW,hα,hi,hclosed,hboundary⟩ := exists_analytic_jordan_parametrization hH
  have hrc : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  let A : ℂ≃ₜℂ := (Homeomorph.mulLeft₀ (r:ℂ) hrc).trans (Homeomorph.addRight c)
  have hAnorm (z:ℂ) : ‖A z-c‖=r*‖z‖ := by
    change ‖(r:ℂ)*z+c-c‖=r*‖z‖
    rw [add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hAc : A '' closedBall 0 1=closedBall c r := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rw [mem_closedBall_iff_norm,hAnorm]
      have hz' := mem_closedBall_zero_iff.mp hz
      nlinarith
    · intro z hz
      obtain ⟨w,rfl⟩ := A.surjective z
      refine ⟨w,mem_closedBall_zero_iff.mpr ?_,rfl⟩
      rw [mem_closedBall_iff_norm,hAnorm] at hz
      nlinarith
  have hAs : A '' sphere 0 1=sphere c r := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rw [mem_sphere_iff_norm,hAnorm,mem_sphere_zero_iff_norm.mp hz,mul_one]
    · intro z hz
      obtain ⟨w,rfl⟩ := A.surjective z
      refine ⟨w,mem_sphere_zero_iff_norm.mpr ?_,rfl⟩
      rw [mem_sphere_iff_norm,hAnorm] at hz
      nlinarith
  let S := A ⁻¹' W
  have hS : IsOpen S := hW.preimage A.continuous
  have hDS : closedBall (0:ℂ) 1⊆S := by
    intro z hz
    exact hDW (hAc ▸ mem_image_of_mem A hz)
  have hAd : DifferentiableOn ℂ A S := by
    intro z _
    exact (((differentiableAt_const (r:ℂ)).mul differentiableAt_id).add_const c).differentiableWithinAt
  refine ⟨S,α ∘ A,hS,hDS,hα.comp hAd (fun _ hz => hz),hi.comp A.injective.injOn (fun _ hz => hz),?_,?_⟩
  · rw [image_comp,hAc,hclosed]
  · rw [image_comp,hAs,hboundary]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
def holomorphicPlaneChart {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    OpenPartialHomeomorph ℂ ℂ where
  toPartialEquiv := hi.toPartialEquiv f U
  open_source := hU
  open_target := holomorphic_injOn_isOpen_image hU hf hi hU Subset.rfl
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := by
    rintro y ⟨x,hx,rfl⟩
    exact (continuousAt_holomorphic_invFunOn hU hf hi hx).continuousWithinAt
lemma holomorphicPlaneChart_smooth {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    ContDiffOn ℝ ∞ (holomorphicPlaneChart hU hf hi) U := by
  intro x hx
  exact ((hf.analyticAt (hU.mem_nhds hx)).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
lemma holomorphicPlaneChart_inverse_smooth {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    ContDiffOn ℝ ∞ (holomorphicPlaneChart hU hf hi).symm (f '' U) := by
  intro y hy
  let e := holomorphicPlaneChart hU hf hi
  have hx : e.symm y∈U := e.map_target hy
  have hd : HasDerivAt (e : ℂ → ℂ) (deriv f (e.symm y)) (e.symm y) :=
    ((hf _ hx).differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have hs : ContDiffAt ℂ ∞ (e : ℂ → ℂ) (e.symm y) :=
    (hf.analyticAt (hU.mem_nhds hx)).contDiffAt
  exact ((e.contDiffAt_symm_deriv (holomorphicInjOn_deriv_ne_zero hU hf hi hx)
    hy hd hs).restrict_scalars ℝ).contDiffWithinAt
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
def chartConjugate (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ) (x : ℂ) : ℂ :=
  by
    classical
    exact if x∈e.target then e (T (e.symm x)) else x
lemma homeomorph_symm_eq_of_fixed {T : ℂ ≃ₜ ℂ} {x : ℂ} (hx : T x=x) : T.symm x=x := by
  apply T.injective
  rw [T.apply_symm_apply,hx]
lemma compactChart_maps_source (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hK : K⊆e.source) (hfix : ∀x∉K,T x=x) {x : ℂ} (hx : x∈e.source) :
    T x∈e.source := by
  by_contra hn
  have hfixed : T (T x)=T x := hfix _ (fun h => hn (hK h))
  have he : T x=x := T.injective hfixed
  rw [he] at hn
  exact hn hx
lemma chartConjugate_eq_off (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hfix : ∀x∉K,T x=x) {x : ℂ} (hx : x∉e '' K) :
    chartConjugate e T x=x := by
  unfold chartConjugate
  split_ifs with h
  · have hk : e.symm x∉K := fun hk => hx ⟨e.symm x,hk,e.right_inv h⟩
    rw [hfix _ hk,e.right_inv h]
  · rfl
lemma chartConjugate_left_inv (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hK : K⊆e.source) (hfix : ∀x∉K,T x=x) :
    LeftInverse (chartConjugate e T.symm) (chartConjugate e T) := by
  intro x
  by_cases hx : x∈e.target
  · have hs := compactChart_maps_source e T hK hfix (e.map_target hx)
    have ht := e.map_source hs
    change chartConjugate e T.symm (chartConjugate e T x)=x
    have hv : chartConjugate e T x=e (T (e.symm x)) := by
      rw [chartConjugate,if_pos hx]
    rw [hv,chartConjugate,if_pos ht,e.left_inv hs,T.symm_apply_apply,e.right_inv hx]
  · have hv : chartConjugate e T x=x := by rw [chartConjugate,if_neg hx]
    rw [hv,chartConjugate,if_neg hx]
lemma chartConjugate_continuous (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hKc : IsCompact K) (hK : K⊆e.source) (hfix : ∀x∉K,T x=x) :
    Continuous (chartConjugate e T) := by
  have himage : IsCompact (e '' K) := hKc.image_of_continuousOn (e.continuousOn.mono hK)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x∈e.target
  · have hs := compactChart_maps_source e T hK hfix (e.map_target hx)
    have he := e.continuousOn.continuousAt (e.open_source.mem_nhds hs)
    have hi := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx)
    have hT : ContinuousAt (T : ℂ → ℂ) (e.symm x) := T.continuous.continuousAt
    have hcomp : ContinuousAt (fun y => e (T (e.symm y))) x := ContinuousAt.comp (f := fun y => T (e.symm y)) (g := (e : ℂ → ℂ)) he
      (ContinuousAt.comp (f := (e.symm : ℂ → ℂ)) (g := (T : ℂ → ℂ)) hT hi)
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    simp only [chartConjugate,if_pos hy]
  · have ho : x∈(e '' K)ᶜ := by
      rintro ⟨z,hz,rfl⟩
      exact hx (e.map_source (hK hz))
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [himage.isClosed.isOpen_compl.mem_nhds ho] with y hy
    exact chartConjugate_eq_off e T hfix hy
def compactChartHomeomorph (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hKc : IsCompact K) (hK : K⊆e.source) (hfix : ∀x∉K,T x=x) : ℂ ≃ₜ ℂ :=
  { toFun := chartConjugate e T
    invFun := chartConjugate e T.symm
    left_inv := chartConjugate_left_inv e T hK hfix
    right_inv := chartConjugate_left_inv e T.symm hK
      (fun x hx => homeomorph_symm_eq_of_fixed (hfix x hx))
    continuous_toFun := chartConjugate_continuous e T hKc hK hfix
    continuous_invFun := chartConjugate_continuous e T.symm hKc hK
      (fun x hx => homeomorph_symm_eq_of_fixed (hfix x hx)) }
lemma chartConjugate_contDiff (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hKc : IsCompact K) (hK : K⊆e.source) (hfix : ∀x∉K,T x=x)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hT : ContDiff ℝ ∞ (T : ℂ → ℂ)) : ContDiff ℝ ∞ (chartConjugate e T) := by
  have himage : IsCompact (e '' K) := hKc.image_of_continuousOn (e.continuousOn.mono hK)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x∈e.target
  · have hs := compactChart_maps_source e T hK hfix (e.map_target hx)
    have he' := (he _ hs).contDiffAt (e.open_source.mem_nhds hs)
    have hi' := (hi _ hx).contDiffAt (e.open_target.mem_nhds hx)
    apply (he'.comp x (hT.contDiffAt.comp x hi')).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    simp only [chartConjugate,if_pos hy,comp_apply]
  · have ho : x∈(e '' K)ᶜ := by
      rintro ⟨z,hz,rfl⟩
      exact hx (e.map_source (hK hz))
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [himage.isClosed.isOpen_compl.mem_nhds ho] with y hy
    exact chartConjugate_eq_off e T hfix hy
lemma compactChartHomeomorph_image (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K A : Set ℂ} (hKc : IsCompact K) (hK : K⊆e.source) (hfix : ∀x∉K,T x=x)
    (hA : A⊆e.source) :
    compactChartHomeomorph e T hKc hK hfix '' (e '' A)=e '' (T '' A) := by
  rw [image_image,image_image]
  apply image_congr
  intro z hz
  change chartConjugate e T (e z)=e (T z)
  rw [chartConjugate,if_pos (e.map_source (hA hz)),e.left_inv (hA hz)]
lemma compactChartHomeomorph_inverse_smooth (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hKc : IsCompact K) (hK : K⊆e.source) (hfix : ∀x∉K,T x=x)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hT : ContDiff ℝ ∞ (T.symm : ℂ → ℂ)) :
    ContDiff ℝ ∞ ((compactChartHomeomorph e T hKc hK hfix).symm : ℂ → ℂ) :=
  chartConjugate_contDiff e T.symm hKc hK
    (fun x hx => homeomorph_symm_eq_of_fixed (hfix x hx)) he hi hT
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
def radialShrinkFactor (t a b r : ℝ) : ℝ :=
  t+(1-t)*Real.smoothTransition ((r^2-a^2)/(b^2-a^2))
def radialShrink (t a b : ℝ) (z : ℂ) : ℂ :=
  radialShrinkFactor t a b ‖z‖ • z
lemma radialShrinkFactor_pos {t a b r : ℝ} (ht : 0<t) (ht1 : t≤1) :
    0<radialShrinkFactor t a b r := by
  unfold radialShrinkFactor
  have := mul_nonneg (sub_nonneg.mpr ht1) (Real.smoothTransition.nonneg ((r^2-a^2)/(b^2-a^2)))
  linarith
lemma radialShrinkFactor_monotone {t a b : ℝ} (ht1 : t≤1) (ha : 0<a) (hab : a<b) :
    MonotoneOn (radialShrinkFactor t a b) (Ici 0) := by
  have hden : 0<b^2-a^2 := by nlinarith
  intro r hr s hs hrs
  unfold radialShrinkFactor
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht1)
  apply Real.smoothTransition.monotone
  apply div_le_div_of_nonneg_right _ hden.le
  have hr0 : 0≤r := hr
  have hs0 : 0 ≤ s := hs
  nlinarith
lemma radialShrinkRadius_strictMono {t a b : ℝ} (ht : 0<t) (ht1 : t≤1)
    (ha : 0<a) (hab : a<b) :
    StrictMonoOn (fun r => radialShrinkFactor t a b r*r) (Ici 0) := by
  intro r hr s hs hrs
  calc
    radialShrinkFactor t a b r*r < radialShrinkFactor t a b r*s :=
      mul_lt_mul_of_pos_left hrs (radialShrinkFactor_pos ht ht1)
    _ ≤ radialShrinkFactor t a b s*s := mul_le_mul_of_nonneg_right
      (radialShrinkFactor_monotone ht1 ha hab hr hs hrs.le) hs
lemma radialShrink_norm {t a b : ℝ} (ht : 0<t) (ht1 : t≤1) (z : ℂ) :
    ‖radialShrink t a b z‖=radialShrinkFactor t a b ‖z‖*‖z‖ := by
  rw [radialShrink,norm_smul,Real.norm_eq_abs,abs_of_pos (radialShrinkFactor_pos ht ht1)]
lemma radialShrink_inner {t a b : ℝ} (ha : 0<a) (hab : a<b) {z : ℂ} (hz : ‖z‖≤a) :
    radialShrink t a b z=t • z := by
  have hden : 0<b^2-a^2 := by nlinarith
  have harg : (‖z‖^2-a^2)/(b^2-a^2)≤0 := div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [norm_nonneg z]) hden.le
  simp only [radialShrink,radialShrinkFactor,Real.smoothTransition.zero_of_nonpos harg,
    mul_zero,add_zero]
lemma radialShrink_outer {t a b : ℝ} (ha : 0<a) (hab : a<b) {z : ℂ} (hz : b≤‖z‖) :
    radialShrink t a b z=z := by
  have hden : 0<b^2-a^2 := by nlinarith
  have harg : 1≤(‖z‖^2-a^2)/(b^2-a^2) := (le_div_iff₀ hden).mpr (by nlinarith)
  simp only [radialShrink,radialShrinkFactor,Real.smoothTransition.one_of_one_le harg,mul_one]
  have he : t+(1-t)=1 := by ring
  rw [he,one_smul]
lemma radialShrink_contDiff (t a b : ℝ) : ContDiff ℝ ∞ (radialShrink t a b) := by
  have hs : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((hs.sub contDiff_const).div_const _)))).smul contDiff_id
lemma radialShrink_injective {t a b : ℝ} (ht : 0<t) (ht1 : t≤1)
    (ha : 0<a) (hab : a<b) : Injective (radialShrink t a b) := by
  intro z w he
  have hn : ‖z‖=‖w‖ := (radialShrinkRadius_strictMono ht ht1 ha hab).injOn
    (norm_nonneg z) (norm_nonneg w) (by simpa only [radialShrink_norm ht ht1] using congrArg norm he)
  change radialShrinkFactor t a b ‖z‖ • z=radialShrinkFactor t a b ‖w‖ • w at he
  rw [hn] at he
  exact (smul_right_injective _ (radialShrinkFactor_pos ht ht1).ne') he
lemma radialShrink_surjective {t a b : ℝ} (_ht : 0<t) (_ht1 : t≤1)
    (ha : 0<a) (hab : a<b) : Surjective (radialShrink t a b) := by
  intro y
  by_cases hy : y=0
  · subst y
    exact ⟨0,by simp [radialShrink]⟩
  have hypos : 0<‖y‖ := norm_pos_iff.mpr hy
  by_cases hyb : b≤‖y‖
  · exact ⟨y,radialShrink_outer ha hab hyb⟩
  have hb : 0<b := ha.trans hab
  have hc : Continuous (fun r => radialShrinkFactor t a b r*r) := by
    unfold radialShrinkFactor
    fun_prop
  have hbval : radialShrinkFactor t a b b*b=b := by
    have hd : b^2-a^2≠0 := by nlinarith
    simp [radialShrinkFactor,hd]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hb.le hc.continuousOn
    (show ‖y‖∈Icc (radialShrinkFactor t a b 0*0) (radialShrinkFactor t a b b*b) by
      rw [mul_zero,hbval];exact ⟨hypos.le,le_of_lt (lt_of_not_ge hyb)⟩)
  change radialShrinkFactor t a b r*r=‖y‖ at he
  have hrpos : 0<r := by
    by_contra hn
    have hz : r=0 := le_antisymm (le_of_not_gt hn) hr.1
    rw [hz,mul_zero] at he
    exact hypos.ne' he.symm
  refine ⟨(r/‖y‖) • y,?_⟩
  have hn : ‖(r/‖y‖) • y‖=r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hrpos hypos),div_mul_cancel₀ _ hypos.ne']
  unfold radialShrink
  rw [hn,smul_smul]
  have hfac : radialShrinkFactor t a b r*(r/‖y‖)=1 := by
    rw [←mul_div_assoc,he,div_self hypos.ne']
  rw [hfac,one_smul]
def smoothRadialShrinkHomeomorph {t a b : ℝ} (ht : 0<t) (ht1 : t≤1)
    (ha : 0<a) (hab : a<b) : ℂ ≃ₜ ℂ := by
  let e := Equiv.ofBijective (radialShrink t a b)
    ⟨radialShrink_injective ht ht1 ha hab,radialShrink_surjective ht ht1 ha hab⟩
  have hc := (radialShrink_contDiff t a b).continuous
  have he : (fun z : ℂ => z)=ᶠ[cocompact ℂ] radialShrink t a b := by
    filter_upwards [(isCompact_closedBall (0:ℂ) b).compl_mem_cocompact] with z hz
    have hz' : b<‖z‖ := by
      simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hz
    exact (radialShrink_outer ha hab hz'.le).symm
  have hp : IsProperMap (radialShrink t a b) :=
    isProperMap_iff_tendsto_cocompact.mpr ⟨hc,tendsto_id.congr' he⟩
  exact e.toHomeomorphOfContinuousClosed hc hp.isClosedMap
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma radialShrink_fderiv_injective {t a b : ℝ} (ht : 0<t) (ht1 : t≤1)
    (ha : 0<a) (hab : a<b) (z : ℂ) :
    Injective (fderiv ℝ (radialShrink t a b) z) := by
  let q : ℝ → ℝ := fun s => t+(1-t)*Real.smoothTransition ((s-a^2)/(b^2-a^2))
  have hden : 0<b^2-a^2 := by nlinarith
  have hq : ContDiff ℝ ∞ q := by dsimp [q];fun_prop
  have hmono : Monotone q := by
    intro r s hrs
    dsimp [q]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht1)
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hrs _) hden.le)
  have hqp : 0<q (‖z‖^2) := radialShrinkFactor_pos ht ht1
  have hdq : 0≤deriv q (‖z‖^2) := hmono.deriv_nonneg
  have hcomp := (hq.differentiable (by simp) (‖z‖^2)).hasDerivAt.comp_hasFDerivAt z
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hf := hcomp.smul (hasFDerivAt_id z)
  have heq : (fun x : ℂ => q (‖x‖^2) • x)=radialShrink t a b := rfl
  change HasFDerivAt (fun x : ℂ => q (‖x‖^2) • x) _ z at hf
  rw [heq] at hf
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  rw [hf.fderiv] at hv
  have he : q (‖z‖^2) • v + (deriv q (‖z‖^2) * (2*(inner ℝ z v))) • z=0 := by
    simp only [add_apply,smul_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,comp_apply,id_eq] at hv
    have hscalar : deriv q (‖z‖^2) • (2 • (inner ℝ z v)) =
        deriv q (‖z‖^2) * (2 * (inner ℝ z v)) := by
      simp only [two_smul,smul_eq_mul]
      ring
    rwa [hscalar] at hv
  have hi := congrArg (fun w : ℂ => (inner ℝ v w)) he
  have hvv : (inner ℝ v v)=‖v‖^2 := real_inner_self_eq_norm_sq v
  have hzv : (inner ℝ v z)=(inner ℝ z v) := (real_inner_comm v z).symm
  simp only [inner_add_right,inner_smul_right,inner_zero_right,hvv,hzv] at hi
  have hsum : q (‖z‖^2)*‖v‖^2 + 2*deriv q (‖z‖^2)*(inner ℝ z v)^2=0 := by
    linear_combination hi
  have hnon : 0≤2*deriv q (‖z‖^2)*(inner ℝ z v)^2 :=
    mul_nonneg (mul_nonneg (by norm_num) hdq) (sq_nonneg _)
  have hz : q (‖z‖^2)*‖v‖^2=0 :=
    le_antisymm (by linarith) (mul_nonneg hqp.le (sq_nonneg _))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hqp.ne'))
lemma smoothRadialShrinkHomeomorph_inverse_contDiff {t a b : ℝ}
    (ht : 0<t) (ht1 : t≤1) (ha : 0<a) (hab : a<b) :
    ContDiff ℝ ∞ ((smoothRadialShrinkHomeomorph ht ht1 ha hab).symm : ℂ → ℂ) := by
  let H := smoothRadialShrinkHomeomorph ht ht1 ha hab
  let A (z : ℂ) : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ (radialShrink t a b) z).toLinearMap
      ⟨radialShrink_fderiv_injective ht ht1 ha hab z,
        (LinearMap.injective_iff_surjective).mp (radialShrink_fderiv_injective ht ht1 ha hab z)⟩).toContinuousLinearEquiv
  have hd (z : ℂ) : HasFDerivAt (H : ℂ → ℂ) (A z : ℂ →L[ℝ] ℂ) z :=
    ((radialShrink_contDiff t a b).differentiable (by simp) z).hasFDerivAt
  exact H.contDiff_symm hd (radialShrink_contDiff t a b)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
@[simp] lemma smoothRadialShrinkHomeomorph_apply {t a b : ℝ}
    (ht : 0<t) (ht1 : t≤1) (ha : 0<a) (hab : a<b) (z : ℂ) :
    smoothRadialShrinkHomeomorph ht ht1 ha hab z=radialShrink t a b z := rfl
lemma radialShrink_image_inner {t a b : ℝ} (ht : 0<t) (ha : 0<a) (hab : a<b) :
    radialShrink t a b '' closedBall 0 a=closedBall 0 (t*a) := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    have hn : ‖z‖≤a := mem_closedBall_zero_iff.mp hz
    rw [radialShrink_inner ha hab hn]
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hn ht.le
  · intro y hy
    have hn : ‖y‖≤t*a := mem_closedBall_zero_iff.mp hy
    have hz : ‖t⁻¹ • y‖≤a := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
      calc
        t⁻¹*‖y‖ ≤ t⁻¹*(t*a) := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr ht.le)
        _ = a := by field_simp
    refine ⟨t⁻¹ • y,mem_closedBall_zero_iff.mpr hz,?_⟩
    rw [radialShrink_inner ha hab hz,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
include schFact in
set_option maxHeartbeats 480000 in
lemma exists_analytic_cap_shrinker {H : ℂ ≃ₜ ℂ} (ha : IsAnalyticJordanCap H)
    {O : Set ℂ} (hO : IsOpen O) (hHO : closure (jordanInterior H)⊆O) :
    ∃ (β : ℂ → ℂ) (S K : Set ℂ), IsOpen S ∧ closedBall 0 1⊆S ∧
      DifferentiableOn ℂ β S ∧ InjOn β S ∧ IsCompact K ∧ K⊆O ∧
      β '' closedBall 0 1=closure (jordanInterior H) ∧
      (∀t:ℝ,0<t → t≤1 → ∃G : ℂ ≃ₜ ℂ,
        ContDiff ℝ ∞ (G : ℂ → ℂ) ∧ ContDiff ℝ ∞ (G.symm : ℂ → ℂ) ∧
        (∀z∉K,G z=z) ∧ G '' closure (jordanInterior H)=β '' closedBall 0 t) := by
  obtain ⟨S,β,hS,hDS,hβ,hi,hclosed,_⟩ := exists_unit_analytic_jordan_parametrization ha
  let U := S∩β ⁻¹' O
  have hU : IsOpen U := hβ.continuousOn.isOpen_inter_preimage hS hO
  have hDU : closedBall (0:ℂ) 1⊆U := by
    intro z hz
    exact ⟨hDS hz,hHO (hclosed ▸ mem_image_of_mem β hz)⟩
  obtain ⟨δ,hδ,hthick⟩ := (isCompact_closedBall (0:ℂ) 1).exists_cthickening_subset_open hU hDU
  rw [cthickening_closedBall hδ.le zero_le_one] at hthick
  let b := δ+1
  have hb : 1<b := by dsimp [b];linarith
  have hBU : closedBall (0:ℂ) b⊆U := hthick
  let e := holomorphicPlaneChart hU (hβ.mono inter_subset_left) (hi.mono inter_subset_left)
  let K := β '' closedBall 0 b
  have hK : IsCompact K := (isCompact_closedBall (0:ℂ) b).image_of_continuousOn
    (hβ.continuousOn.mono (hBU.trans inter_subset_left))
  have hKO : K⊆O := by rintro _ ⟨z,hz,rfl⟩;exact (hBU hz).2
  refine ⟨β,S,K,hS,hDS,hβ,hi,hK,hKO,hclosed,?_⟩
  intro t ht ht1
  let T := smoothRadialShrinkHomeomorph ht ht1 zero_lt_one hb
  have hfix : ∀z∉closedBall (0:ℂ) b,T z=z := by
    intro z hz
    apply radialShrink_outer zero_lt_one hb
    exact (lt_of_not_ge (by simpa only [mem_closedBall,dist_zero_right] using hz)).le
  let G := compactChartHomeomorph e T (isCompact_closedBall 0 b) hBU hfix
  have hes := holomorphicPlaneChart_smooth hU (hβ.mono inter_subset_left) (hi.mono inter_subset_left)
  have his := holomorphicPlaneChart_inverse_smooth hU (hβ.mono inter_subset_left) (hi.mono inter_subset_left)
  refine ⟨G,?_,?_,?_,?_⟩
  · exact chartConjugate_contDiff e T (isCompact_closedBall 0 b) hBU hfix hes his
      (radialShrink_contDiff t 1 b)
  · exact compactChartHomeomorph_inverse_smooth e T (isCompact_closedBall 0 b) hBU hfix hes his
      (smoothRadialShrinkHomeomorph_inverse_contDiff ht ht1 zero_lt_one hb)
  · intro z hz
    exact chartConjugate_eq_off e T hfix hz
  · rw [←hclosed]
    change G '' (e '' closedBall 0 1)=e '' closedBall 0 t
    rw [compactChartHomeomorph_image e T (isCompact_closedBall 0 b) hBU hfix hDU]
    change e '' (radialShrink t 1 b '' closedBall 0 1)=_
    rw [radialShrink_image_inner ht zero_lt_one hb,mul_one]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
def planeUnitBump : ContDiffBump (0 : ℂ) := ⟨1,2,zero_lt_one,one_lt_two⟩
def planeScaledBump (r : ℝ) (z : ℂ) : ℝ := planeUnitBump (r⁻¹ • z)
lemma planeScaledBump_smooth (r : ℝ) : ContDiff ℝ ∞ (planeScaledBump r) := by
  change ContDiff ℝ ∞ (fun z : ℂ => planeUnitBump (r⁻¹ • z))
  exact planeUnitBump.contDiff.comp
    ((contDiff_const (c := r⁻¹)).smul (contDiff_id : ContDiff ℝ ∞ (fun z : ℂ => z)))
lemma planeScaledBump_unit (r : ℝ) (z : ℂ) : planeScaledBump r z∈Icc 0 1 :=
  ⟨planeUnitBump.nonneg,planeUnitBump.le_one⟩
lemma planeScaledBump_one {r : ℝ} (hr : 0<r) {z : ℂ} (hz : ‖z‖≤r) :
    planeScaledBump r z=1 := by
  apply planeUnitBump.one_of_mem_closedBall
  change r⁻¹ • z∈closedBall (0:ℂ) 1
  apply mem_closedBall_zero_iff.mpr
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  exact (inv_mul_le_iff₀ hr).mpr (by simpa using hz)
lemma planeScaledBump_zero {r : ℝ} (hr : 0<r) {z : ℂ} (hz : 2*r≤‖z‖) :
    planeScaledBump r z=0 := by
  apply planeUnitBump.zero_of_le_dist
  change 2≤dist (r⁻¹ • z) 0
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  exact (le_inv_mul_iff₀ hr).mpr (by nlinarith)
lemma planeScaledBump_eventually_zero {r : ℝ} (hr : 0<r) {z : ℂ} (hz : 2*r<‖z‖) :
    planeScaledBump r =ᶠ[𝓝 z] 0 := by
  filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hz] with y hy
  exact planeScaledBump_zero hr hy.le
lemma exists_planeUnitBump_derivative_bound : ∃B:ℝ,0≤B ∧ ∀z,‖fderiv ℝ planeUnitBump z‖≤B := by
  obtain ⟨B,hB⟩ := ((planeUnitBump.contDiff : ContDiff ℝ 1 (planeUnitBump : ℂ → ℝ)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (planeUnitBump.hasCompactSupport.fderiv ℝ)
  exact ⟨max 0 B,le_max_left _ _,fun z => (hB z).trans (le_max_right _ _)⟩
lemma planeScaledBump_derivative_bound {B r : ℝ} (hB : ∀z,‖fderiv ℝ planeUnitBump z‖≤B)
    (hr : 0<r) (z : ℂ) : ‖fderiv ℝ (planeScaledBump r) z‖≤B/r := by
  have hd := ((planeUnitBump.contDiff : ContDiff ℝ 1 (planeUnitBump : ℂ → ℝ)).differentiable one_ne_zero (r⁻¹ • z)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).const_smul r⁻¹)
  change HasFDerivAt (planeScaledBump r) _ z at hd
  rw [hd.fderiv]
  calc
    ‖(fderiv ℝ planeUnitBump (r⁻¹ • z)).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖ ≤
        ‖fderiv ℝ planeUnitBump (r⁻¹ • z)‖*‖r⁻¹ • ContinuousLinearMap.id ℝ ℂ‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B*r⁻¹ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),ContinuousLinearMap.norm_id,mul_one]
      exact mul_le_mul_of_nonneg_right (hB _) (inv_nonneg.mpr hr.le)
    _ = B/r := by rw [div_eq_mul_inv]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter
open scoped Topology ContDiff NNReal
noncomputable section
namespace S_arxiv_2603_15098
lemma approximatesLinearOn_id_add {V : ℂ → ℂ} {L : ℝ≥0}
    (hV : LipschitzWith L V) :
    ApproximatesLinearOn (fun z => z + V z) ((ContinuousLinearEquiv.refl ℝ ℂ) : ℂ →L[ℝ] ℂ)
      univ L := by
  apply LipschitzOnWith.approximatesLinearOn
  rw [lipschitzOnWith_univ]
  convert (postTransparency := .instances) hV using 1
  ext z
  simp
def smallPerturbationHomeomorph (V : ℂ → ℂ) {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L < 1) : ℂ ≃ₜ ℂ :=
  (approximatesLinearOn_id_add hV).toHomeomorph (fun z => z + V z)
    (Or.inr (by simpa using hL))
@[simp] lemma smallPerturbationHomeomorph_apply (V : ℂ → ℂ) {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L < 1) (z : ℂ) :
    smallPerturbationHomeomorph V hV hL z = z + V z := rfl
lemma smallPerturbationHomeomorph_smooth {V : ℂ → ℂ} {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L < 1) (hs : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (smallPerturbationHomeomorph V hV hL) :=
  contDiff_id.add hs
lemma id_add_fderiv_injective {V : ℂ → ℂ} {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L < 1) {z : ℂ}
    (hd : DifferentiableAt ℝ V z) :
    Injective (fderiv ℝ (fun w => w + V w) z) := by
  have hb := norm_fderiv_le_of_lipschitz ℝ hV (x₀ := z)
  change Injective (fderiv ℝ (id + V) z)
  rw [fderiv_add differentiableAt_id hd, fderiv_id]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he : (fderiv ℝ V z) v = -v := by
    change v + (fderiv ℝ V z) v = 0 at hv
    exact eq_neg_of_add_eq_zero_right hv
  have hh : ‖v‖ ≤ (L : ℝ) * ‖v‖ := by
    calc
      ‖v‖ = ‖(fderiv ℝ V z) v‖ := by rw [he, norm_neg]
      _ ≤ ‖fderiv ℝ V z‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hL' : (L : ℝ) < 1 := hL
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
lemma smallPerturbationHomeomorph_inverse_smooth {V : ℂ → ℂ} {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L<1) (hs : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ ((smallPerturbationHomeomorph V hV hL).symm : ℂ → ℂ) := by
  let H := smallPerturbationHomeomorph V hV hL
  have hinj (z : ℂ) := id_add_fderiv_injective hV hL (hs.differentiable (by simp) z)
  let A (z : ℂ) : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun w => w+V w) z).toLinearMap
      ⟨hinj z,(LinearMap.injective_iff_surjective).mp (hinj z)⟩).toContinuousLinearEquiv
  have hd (z : ℂ) : HasFDerivAt (H : ℂ → ℂ) (A z : ℂ →L[ℝ] ℂ) z :=
    ((contDiff_id.add hs).differentiable (by simp) z).hasFDerivAt
  exact H.contDiff_symm hd (contDiff_id.add hs)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology ContDiff NNReal
noncomputable section
namespace S_arxiv_2603_15098
def localizedPlaneError (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ := planeScaledBump r z • f z
lemma localizedPlaneError_eventually_zero {r : ℝ} (hr : 0<r) (f : ℂ → ℂ)
    {z : ℂ} (hz : 2*r<‖z‖) : localizedPlaneError r f =ᶠ[𝓝 z] 0 := by
  filter_upwards [planeScaledBump_eventually_zero hr hz] with w hw
  simp only [localizedPlaneError,hw,zero_smul,Pi.zero_apply]
lemma localizedPlaneError_smooth {r : ℝ} (hr : 0<r) {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hsub : closedBall 0 (2*r)⊆U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (localizedPlaneError r f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z∈U
  · exact (planeScaledBump_smooth r).contDiffAt.smul ((hf z hz).contDiffAt (hU.mem_nhds hz))
  · have hn : 2*r<‖z‖ := lt_of_not_ge (fun h => hz (hsub (mem_closedBall_zero_iff.mpr h)))
    exact contDiffAt_const.congr_of_eventuallyEq (localizedPlaneError_eventually_zero hr f hn)
set_option maxHeartbeats 480000 in
lemma localizedPlaneError_derivative_bound {r B d : ℝ}
    (hr : 0<r) (hB0 : 0≤B) (hd0 : 0≤d)
    (hB : ∀z,‖fderiv ℝ planeUnitBump z‖≤B)
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hsub : closedBall 0 (2*r)⊆U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hf' : ∀z∈closedBall 0 (2*r),‖fderiv ℝ f z‖≤d)
    (hf0 : ∀z∈closedBall 0 (2*r),‖f z‖≤2*r*d) (z : ℂ) :
    ‖fderiv ℝ (localizedPlaneError r f) z‖≤d*(1+2*B) := by
  by_cases hz : z∈closedBall 0 (2*r)
  · have hfd := ((hf z (hsub hz)).contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp)
    have hp := ((planeScaledBump_smooth r).differentiable (by simp) z).hasFDerivAt.smul hfd.hasFDerivAt
    change HasFDerivAt (localizedPlaneError r f) _ z at hp
    rw [hp.fderiv]
    calc
      ‖planeScaledBump r z • fderiv ℝ f z + (fderiv ℝ (planeScaledBump r) z).smulRight (f z)‖ ≤
          ‖planeScaledBump r z • fderiv ℝ f z‖+‖(fderiv ℝ (planeScaledBump r) z).smulRight (f z)‖ := norm_add_le _ _
      _ = |planeScaledBump r z| *‖fderiv ℝ f z‖ + ‖fderiv ℝ (planeScaledBump r) z‖*‖f z‖ := by
        rw [norm_smul,Real.norm_eq_abs,ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ d+(B/r)*(2*r*d) := by
        have hu := planeScaledBump_unit r z
        apply add_le_add
        · rw [abs_of_nonneg hu.1]
          exact (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)).trans (by simpa using hf' z hz)
        · exact mul_le_mul (planeScaledBump_derivative_bound hB hr z) (hf0 z hz)
            (norm_nonneg _) (div_nonneg hB0 hr.le)
      _ = d*(1+2*B) := by field_simp
  · have he := localizedPlaneError_eventually_zero hr f
      (lt_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h)))
    rw [he.fderiv_eq]
    rw [fderiv_zero]
    simp only [Pi.zero_apply,norm_zero]
    positivity
lemma exists_localized_smooth_perturbation {r B d : ℝ}
    (hr : 0<r) (hB0 : 0≤B) (hd0 : 0≤d) (hsmall : d*(1+2*B)<1)
    (hB : ∀z,‖fderiv ℝ planeUnitBump z‖≤B)
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hsub : closedBall 0 (2*r)⊆U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hf' : ∀z∈closedBall 0 (2*r),‖fderiv ℝ f z‖≤d)
    (hf0 : ∀z∈closedBall 0 (2*r),‖f z‖≤2*r*d) :
    ∃H : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ (H : ℂ → ℂ) ∧ ContDiff ℝ ∞ (H.symm : ℂ → ℂ) ∧
      (∀z∈closedBall 0 r,H z=z+f z) ∧ (∀z,2*r≤‖z‖ → H z=z) := by
  let L : ℝ≥0 := ⟨d*(1+2*B),by positivity⟩
  have hs := localizedPlaneError_smooth hr hU hsub hf
  have hl : LipschitzWith L (localizedPlaneError r f) :=
    lipschitzWith_of_nnnorm_fderiv_le (hs.differentiable (by simp))
      (fun z => localizedPlaneError_derivative_bound hr hB0 hd0 hB hU hsub hf hf' hf0 z)
  have hL : L<1 := hsmall
  refine ⟨smallPerturbationHomeomorph _ hl hL,smallPerturbationHomeomorph_smooth hl hL hs,
    smallPerturbationHomeomorph_inverse_smooth hl hL hs,?_,?_⟩
  · intro z hz
    simp only [smallPerturbationHomeomorph_apply,localizedPlaneError,
      planeScaledBump_one hr (mem_closedBall_zero_iff.mp hz),one_smul]
  · intro z hz
    simp only [smallPerturbationHomeomorph_apply,localizedPlaneError,
      planeScaledBump_zero hr hz,zero_smul,add_zero]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
set_option maxHeartbeats 480000 in
lemma exists_smooth_local_error_extension {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0:ℂ)∈U) (hf : ContDiffOn ℝ ∞ f U)
    (hf0 : f 0=0) (hdf0 : fderiv ℝ f 0=0) {ε : ℝ} (hε : 0<ε) :
    ∃r:ℝ,0<r ∧ 2*r<ε ∧ ∃H : ℂ ≃ₜ ℂ,
      ContDiff ℝ ∞ (H : ℂ → ℂ) ∧ ContDiff ℝ ∞ (H.symm : ℂ → ℂ) ∧
      (∀z∈closedBall 0 r,H z=z+f z) ∧ (∀z,2*r≤‖z‖ → H z=z) := by
  obtain ⟨B,hB0,hB⟩ := exists_planeUnitBump_derivative_bound
  let d := 1/(2*(1+2*B))
  have hd : 0<d := by dsimp [d];positivity
  have hsmall : d*(1+2*B)<1 := by
    have hpos : 0<1+2*B := by positivity
    dsimp [d]
    field_simp
    nlinarith
  have hc : ContinuousAt (fun z => ‖fderiv ℝ f z‖) 0 :=
    ((hf 0 h0).contDiffAt (hU.mem_nhds h0)).continuousAt_fderiv (by simp) |>.norm
  have hevent : ∀ᶠ z in 𝓝 (0:ℂ), z∈U ∧ ‖fderiv ℝ f z‖<d := by
    have hn : ‖fderiv ℝ f 0‖<d := by rw [hdf0,norm_zero];exact hd
    have hmem : ∀ᶠ z in 𝓝 (0:ℂ), z∈U := hU.mem_nhds h0
    exact hmem.and (hc.eventually (gt_mem_nhds hn))
  obtain ⟨R,hR,hsubR⟩ := Metric.eventually_nhds_iff.mp hevent
  let r := min R ε/4
  have hr : 0<r := by dsimp [r];positivity
  have hrR : 2*r<R := by dsimp [r];linarith [min_le_left R ε]
  have hrε : 2*r<ε := by dsimp [r];linarith [min_le_right R ε]
  have hball (z : ℂ) (hz : z∈closedBall 0 (2*r)) : z∈U ∧ ‖fderiv ℝ f z‖<d := by
    apply hsubR
    rw [dist_zero_right]
    exact (mem_closedBall_zero_iff.mp hz).trans_lt hrR
  have hsub : closedBall (0:ℂ) (2*r)⊆U := fun z hz => (hball z hz).1
  have hval : ∀z∈closedBall (0:ℂ) (2*r),‖f z‖≤2*r*d := by
    intro z hz
    have hn := (convex_closedBall (0:ℂ) (2*r)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => ((hf w (hsub hw)).contDiffAt (hU.mem_nhds (hsub hw))).differentiableAt (by simp))
      (fun w hw => (hball w hw).2.le)
      (mem_closedBall_self (by positivity)) hz
    rw [hf0,sub_zero,sub_zero] at hn
    exact hn.trans (by nlinarith [mem_closedBall_zero_iff.mp hz])
  obtain ⟨H,hHs,hHi,hHin,hHout⟩ := exists_localized_smooth_perturbation hr hB0 hd.le hsmall hB
    hU hsub hf (fun z hz => (hball z hz).2.le) hval
  exact ⟨r,hr,hrε,H,hHs,hHi,hHin,hHout⟩
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
include schFact in
set_option maxHeartbeats 480000 in
lemma exists_smooth_analytic_cap_rounding {H : ℂ ≃ₜ ℂ} (ha : IsAnalyticJordanCap H)
    {O : Set ℂ} (hO : IsOpen O) (hHO : closure (jordanInterior H)⊆O) :
    ∃ (G : ℂ ≃ₜ ℂ) (c : ℂ) (r : ℝ),0<r ∧
      ContDiff ℝ ∞ (G : ℂ → ℂ) ∧ ContDiff ℝ ∞ (G.symm : ℂ → ℂ) ∧
      (∀z∉O,G z=z) ∧ G '' closure (jordanInterior H)=closedBall c r := by
  obtain ⟨β,S,K,hS,hDS,hβ,hi,hK,hKO,hclosed,hshrink⟩ := exists_analytic_cap_shrinker ha hO hHO
  have hzero : (0:ℂ)∈S := hDS (mem_closedBall_self zero_le_one)
  let d := deriv β 0
  have hd : d≠0 := holomorphicInjOn_deriv_ne_zero hS hβ hi hzero
  have hdn : 0<‖d‖ := norm_pos_iff.mpr hd
  let L : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ d hd).trans (Homeomorph.addRight (β 0))
  have hL (z : ℂ) : L z=d*z+β 0 := rfl
  have hLi (z : ℂ) : L.symm z=(z-β 0)/d := by
    apply L.injective
    rw [L.apply_symm_apply,hL,mul_div_cancel₀ _ hd,sub_add_cancel]
  have hLs : ContDiff ℝ ∞ (L : ℂ → ℂ) := contDiff_const.mul contDiff_id |>.add contDiff_const
  have hLis : ContDiff ℝ ∞ (L.symm : ℂ → ℂ) := by
    have he : (L.symm : ℂ → ℂ)=(fun z => (z-β 0)/d) := funext hLi
    rw [he]
    exact (contDiff_id.sub contDiff_const).div_const d
  let f : ℂ → ℂ := fun z => (β z-β 0)/d-z
  have hβs : ContDiffOn ℝ ∞ β S := holomorphicPlaneChart_smooth hS hβ hi
  have hfs : ContDiffOn ℝ ∞ f S :=
    ((hβs.sub contDiffOn_const).div_const d).sub contDiffOn_id
  have hf0 : f 0=0 := by simp [f]
  have hdf : HasDerivAt f 0 0 := by
    have hb := ((hβ 0 hzero).differentiableAt (hS.mem_nhds hzero)).hasDerivAt
    have hh := ((hb.sub_const (β 0)).div_const d).sub (hasDerivAt_id (0:ℂ))
    convert (postTransparency := .instances) hh using 1 <;> simp [f,d,div_self hd]
    rfl
  have hdf0 : fderiv ℝ f 0=0 := by
    rw [(hdf.hasFDerivAt.restrictScalars ℝ).fderiv]
    ext z
    simp
  have hcO : β 0∈O := hHO (hclosed ▸ mem_image_of_mem β (mem_closedBall_self zero_le_one))
  obtain ⟨ρ,hρ,hρO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hcO)
  let ε := min 1 (ρ/‖d‖)
  have hε : 0<ε := lt_min zero_lt_one (div_pos hρ hdn)
  obtain ⟨t,ht,htε,Q,hQs,hQis,hQin,hQout⟩ :=
    exists_smooth_local_error_extension hS hzero hfs hf0 hdf0 hε
  have ht1 : t≤1 := by dsimp [ε] at htε;linarith [min_le_left (1:ℝ) (ρ/‖d‖)]
  obtain ⟨T,hTs,hTis,hTout,hTimage⟩ := hshrink t ht ht1
  let P := L.symm.trans (Q.trans L)
  have hPs : ContDiff ℝ ∞ (P : ℂ → ℂ) := hLs.comp (hQs.comp hLis)
  have hPis : ContDiff ℝ ∞ (P.symm : ℂ → ℂ) := hLs.comp (hQis.comp hLis)
  have hPout (z : ℂ) (hz : z∉O) : P z=z := by
    have hdist : ρ≤‖z-β 0‖ := le_of_not_gt (fun hh => hz (hρO (mem_ball_iff_norm.mpr hh)))
    have hnorm : ‖z-β 0‖=‖d‖*‖L.symm z‖ := by
      have he := hL (L.symm z)
      rw [L.apply_symm_apply] at he
      calc
        ‖z-β 0‖=‖d*L.symm z‖ := by congr 1;linear_combination he
        _=‖d‖*‖L.symm z‖ := norm_mul _ _
    have hsmall : 2*t<ρ/‖d‖ := htε.trans_le (min_le_right _ _)
    have hlarge : 2*t≤‖L.symm z‖ := by
      rw [lt_div_iff₀ hdn] at hsmall
      nlinarith
    change L (Q (L.symm z))=z
    rw [hQout _ hlarge,L.apply_symm_apply]
  have hPimage : P '' (L '' closedBall 0 t)=β '' closedBall 0 t := by
    rw [image_image]
    apply image_congr
    intro z hz
    change L (Q (L.symm (L z)))=β z
    rw [L.symm_apply_apply,hQin z hz,hL]
    dsimp [f]
    field_simp
    ring
  have hLimage : L '' closedBall 0 t=closedBall (β 0) (‖d‖*t) := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      apply mem_closedBall_iff_norm.mpr
      rw [hL,add_sub_cancel_right,norm_mul]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hdn.le
    · intro z hz
      refine ⟨L.symm z,?_,L.apply_symm_apply z⟩
      apply mem_closedBall_zero_iff.mpr
      have hh : ‖z-β 0‖=‖d‖*‖L.symm z‖ := by
        conv_lhs => rw [←L.apply_symm_apply z,hL,add_sub_cancel_right,norm_mul]
      rw [mem_closedBall_iff_norm,hh] at hz
      nlinarith
  refine ⟨T.trans P.symm,β 0,‖d‖*t,mul_pos hdn ht,hPis.comp hTs,hTis.comp hPs,?_,?_⟩
  · intro z hz
    change P.symm (T z)=z
    rw [hTout z (fun h => hz (hKO h))]
    exact homeomorph_symm_eq_of_fixed (hPout z hz)
  · change (P.symm ∘ T) '' closure (jordanInterior H)=_
    rw [image_comp,hTimage,←hPimage,image_image]
    simpa only [P.symm_apply_apply,image_id'] using hLimage
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma homeomorph_maps_set_of_fixed_compl (T : ℂ ≃ₜ ℂ) {U : Set ℂ}
    (hfix : ∀z∉U,T z=z) {x : ℂ} (hx : x∈U) : T x∈U := by
  by_contra hn
  have he : T x=x := T.injective (hfix _ hn)
  rw [he] at hn
  exact hn hx
set_option maxHeartbeats 480000 in
lemma exists_disjoint_supported_composition {I : Type*} [Fintype I]
    (A U : I → Set ℂ) (hA : ∀i,A i⊆U i)
    (hU : Pairwise (fun i j => Disjoint (U i) (U j)))
    (T : I → ℂ ≃ₜ ℂ) (hs : ∀i,ContDiff ℝ ∞ (T i : ℂ → ℂ))
    (hsi : ∀i,ContDiff ℝ ∞ ((T i).symm : ℂ → ℂ))
    (hfix : ∀i z,z∉U i → T i z=z) :
    ∃P : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ (P : ℂ → ℂ) ∧
      ContDiff ℝ ∞ (P.symm : ℂ → ℂ) ∧
      (∀z,(∀i,z∉U i) → P z=z) ∧ ∀i,P '' A i=T i '' A i := by
  classical
  have hfixed (i j : I) (hij : i≠j) {B : Set ℂ} (hB : B⊆U j) : T i '' B=B := by
    calc
      T i '' B = id '' B := image_congr (fun z hz => hfix i z
        (fun hi => Set.disjoint_left.mp (hU hij) hi (hB hz)))
      _ = B := image_id B
  have hfamily (s : Finset I) :
      ∃P : ℂ ≃ₜ ℂ,ContDiff ℝ ∞ (P : ℂ → ℂ) ∧
        ContDiff ℝ ∞ (P.symm : ℂ → ℂ) ∧
        (∀z,(∀i,z∉U i) → P z=z) ∧ ∀i,P '' A i=if i∈s then T i '' A i else A i := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Homeomorph.refl ℂ,contDiff_id,contDiff_id,fun _ _ => rfl,?_⟩
      intro i
      simp
    | @insert i s hi ih =>
      obtain ⟨P,hPs,hPis,hPf,hP⟩ := ih
      refine ⟨P.trans (T i),(hs i).comp hPs,hPis.comp (hsi i),?_,?_⟩
      · intro z hz
        change T i (P z)=z
        rw [hPf z hz,hfix i z (hz i)]
      intro j
      change (T i ∘ P) '' A j=_
      rw [image_comp,hP]
      by_cases hji : j=i
      · subst j
        simp [hi]
      · by_cases hjs : j∈s
        · simp only [if_pos hjs,Finset.mem_insert,hji,false_or]
          exact hfixed i j (Ne.symm hji) (by
            rintro _ ⟨x,hx,rfl⟩
            exact homeomorph_maps_set_of_fixed_compl (T j) (hfix j) (hA j hx))
        · simp only [if_neg hjs,Finset.mem_insert,hji,false_or]
          exact hfixed i j (Ne.symm hji) (hA j)
  obtain ⟨P,hPs,hPis,hPf,hP⟩ := hfamily Finset.univ
  refine ⟨P,hPs,hPis,hPf,?_⟩
  intro i
  simpa only [Finset.mem_univ,if_pos] using hP i
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma finite_disjoint_closed_neighborhoods
    {X I : Type*} [TopologicalSpace X] [NormalSpace X] [Finite I]
    (A O : I → Set X) (hA : ∀ i, IsClosed (A i))
    (hO : ∀ i, IsOpen (O i)) (hAO : ∀ i, A i ⊆ O i)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∃ U : I → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, A i ⊆ U i) ∧
      (∀ i, closure (U i) ⊆ O i) ∧
      Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))) := by
  classical
  let B (i : I) := ⋃ j : {j : I // j≠i}, A j.val
  have hB (i : I) : IsClosed (B i) := isClosed_iUnion_of_finite (fun j => hA j.val)
  have hAB (i : I) : A i ⊆ O i \ B i := by
    intro x hx
    refine ⟨hAO i hx,?_⟩
    intro hb
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact Set.disjoint_left.mp (hd j.property.symm) hx hj
  choose Z hZo hAZ hZsub using fun i =>
    normal_exists_closure_subset (hA i) ((hO i).sdiff (hB i)) (hAB i)
  let V (i : I) := Z i \ ⋃ j : {j : I // j≠i}, closure (Z j.val)
  have hVo (i : I) : IsOpen (V i) :=
    (hZo i).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hAV (i : I) : A i ⊆ V i := by
    intro x hx
    refine ⟨hAZ i hx,?_⟩
    intro hb
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact (hZsub j.val hj).2 (mem_iUnion.mpr ⟨⟨i,j.property.symm⟩,hx⟩)
  have hVd : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hxi.2 (mem_iUnion.mpr ⟨⟨j,hij.symm⟩,subset_closure hxj.1⟩)
  choose U hUo hAU hUV using fun i =>
    normal_exists_closure_subset (hA i) (hVo i) (hAV i)
  refine ⟨U,hUo,hAU,?_,?_⟩
  · intro i x hx
    exact (hZsub i (subset_closure (hUV i hx).1)).1
  · intro i j hij
    exact (hVd hij).mono (hUV i) (hUV j)
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function Metric Bornology
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
include schFact in
lemma exists_finite_analytic_rounding {I : Type*} [Finite I]
    (C : FiniteJordanConfiguration I) (ha : ∀i,IsAnalyticJordanCap (C.hole i)) :
    ∃ (P : ℂ ≃ₜ ℂ) (c : I → ℂ) (r : I → ℝ) (R : ℝ),0<R ∧
      ContDiff ℝ ∞ (P : ℂ → ℂ) ∧ ContDiff ℝ ∞ (P.symm : ℂ → ℂ) ∧
      (∀z,R≤‖z‖ → P z=z) ∧ (∀i,0<r i) ∧
      ∀i,P '' closure (jordanInterior (C.hole i))=closedBall (c i) (r i) := by
  classical
  let := Fintype.ofFinite I
  let A := fun i => closure (jordanInterior (C.hole i))
  have hA (i : I) : IsCompact (A i) := isCompact_closure_jordanInterior (C.hole i)
  obtain ⟨R,hR,hbound⟩ := (isCompact_iUnion hA).isBounded.exists_pos_norm_lt
  obtain ⟨U,hU,hAU,hUR,hUd⟩ := finite_disjoint_closed_neighborhoods A
    (fun _ => ball (0:ℂ) R) (fun i => (hA i).isClosed) (fun _ => isOpen_ball)
    (fun i z hz => mem_ball_zero_iff.mpr (hbound _ (mem_iUnion.mpr ⟨i,hz⟩))) C.disjoint
  choose T c r hr hTs hTis hfix himage using fun i =>
    exists_smooth_analytic_cap_rounding (ha i) (hU i) (hAU i)
  have hUd' : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    exact (hUd hij).mono subset_closure subset_closure
  obtain ⟨P,hPs,hPis,hPf,hP⟩ := exists_disjoint_supported_composition A U hAU hUd'
    T hTs hTis hfix
  refine ⟨P,c,r,R,hR,hPs,hPis,?_,hr,?_⟩
  · intro z hz
    apply hPf
    intro i hi
    exact (not_lt_of_ge hz) (mem_ball_zero_iff.mp (hUR i (subset_closure hi)))
  · intro i
    exact (hP i).trans (himage i)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
lemma smooth_homeomorph_fderiv_injective (P : ℂ ≃ₜ ℂ)
    (hs : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    (z : ℂ) : Injective (fderiv ℝ (P : ℂ → ℂ) z) := by
  have he := ((hi.differentiable (by simp) (P z)).hasFDerivAt.comp z
    (hs.differentiable (by simp) z).hasFDerivAt).fderiv
  have hid : (P.symm : ℂ → ℂ) ∘ P=id := funext P.symm_apply_apply
  rw [hid,fderiv_id] at he
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hh := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) he
  simpa only [ContinuousLinearMap.comp_apply,hv,map_zero,ContinuousLinearMap.id_apply] using hh
lemma smooth_homeomorph_wirtinger_gap_ne_zero (P : ℂ ≃ₜ ℂ)
    (hs : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    (z : ℂ) : ‖partialZ P z‖^2-‖partialBar P z‖^2≠0 := by
  have hinj := smooth_homeomorph_fderiv_injective P hs hi z
  let E : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective (fderiv ℝ (P : ℂ → ℂ) z).toLinearMap
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  have hn : (fderiv ℝ (P : ℂ → ℂ) z).det≠0 := E.isUnit_det'.ne_zero
  rwa [realCLM_det_wirtinger _ _ _ (fderiv_wirtinger P z)] at hn
lemma homeomorph_partials_eq_id_off (P : ℂ ≃ₜ ℂ) {R : ℝ}
    (hfix : ∀z,R≤‖z‖ → P z=z) {z : ℂ} (hz : R<‖z‖) :
    partialZ P z=1 ∧ partialBar P z=0 := by
  have he : (P : ℂ → ℂ)=ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact hfix w hw.le
  have hid : id=(fun w : ℂ => w) := rfl
  simpa only [partialZ,partialBar,he.fderiv_eq,hid] using partials_id z
lemma compact_diffeomorphism_wirtinger_gap_pos (P : ℂ ≃ₜ ℂ)
    (hs : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    {R : ℝ} (hfix : ∀z,R≤‖z‖ → P z=z) (z : ℂ) :
    0<‖partialZ P z‖^2-‖partialBar P z‖^2 := by
  let q := fun w => ‖partialZ P w‖^2-‖partialBar P w‖^2
  have hq : Continuous q := (contDiff_partials hs).1.continuous.norm.pow 2 |>.sub
    ((contDiff_partials hs).2.continuous.norm.pow 2)
  let a : ℂ := ((max R 0+1 : ℝ) : ℂ)
  have ha : R<‖a‖ := by
    dsimp [a]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith [le_max_left R 0]
  have hqa : q a=1 := by
    obtain ⟨hZ,hB⟩ := homeomorph_partials_eq_id_off P hfix ha
    simp only [q,hZ,hB,norm_one,norm_zero,one_pow,zero_pow (by decide : 2≠0),sub_zero]
  by_contra hn
  have hz : q z≤0 := le_of_not_gt hn
  obtain ⟨w,hw⟩ := intermediate_value_univ z a hq ⟨hz,by rw [hqa];norm_num⟩
  exact smooth_homeomorph_wirtinger_gap_ne_zero P hs hi w hw
set_option maxHeartbeats 480000 in
lemma compact_diffeomorphism_beltrami (P : ℂ ≃ₜ ℂ)
    (hs : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    {R : ℝ} (hfix : ∀z,R≤‖z‖ → P z=z) :
    ∃ (μ : ℂ → ℂ) (k S : ℝ),ContDiff ℝ ∞ μ ∧ 0≤k ∧ k<1 ∧ 0<S ∧
      (∀z,‖μ z‖≤k) ∧ (∀z,S≤‖z‖ → μ z=0) ∧
      ∀z,partialBar P z=μ z*partialZ P z := by
  have hgap := compact_diffeomorphism_wirtinger_gap_pos P hs hi hfix
  have hZ (z : ℂ) : partialZ P z≠0 := by
    intro hz
    have hh := hgap z
    rw [hz,norm_zero,zero_pow (by decide : 2≠0),zero_sub] at hh
    nlinarith [sq_nonneg ‖partialBar P z‖]
  let μ := fun z => partialBar P z/partialZ P z
  have hμs : ContDiff ℝ ∞ μ := by
    convert (postTransparency := .instances) (contDiff_partials hs).2.mul ((contDiff_partials hs).1.inv hZ) using 1
    rfl
  have hμlt (z : ℂ) : ‖μ z‖<1 := by
    change ‖partialBar P z/partialZ P z‖<1
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (hZ z))]
    nlinarith [hgap z,norm_nonneg (partialZ P z),norm_nonneg (partialBar P z)]
  let S := max R 0+1
  have hS : 0<S := by dsimp [S];linarith [le_max_right R 0]
  have hzero (z : ℂ) (hz : S≤‖z‖) : μ z=0 := by
    have hz' : R<‖z‖ := by dsimp [S] at hz;linarith [le_max_left R 0]
    change partialBar P z/partialZ P z=0
    rw [(homeomorph_partials_eq_id_off P hfix hz').2,zero_div]
  obtain ⟨a,ha,hm⟩ := (isCompact_closedBall (0:ℂ) S).exists_isMaxOn
    ⟨0,mem_closedBall_self hS.le⟩ hμs.continuous.norm.continuousOn
  let k := (‖μ a‖+1)/2
  have hk : 0≤k := by dsimp [k];positivity
  have hk1 : k<1 := by dsimp [k];linarith [hμlt a]
  refine ⟨μ,k,S,hμs,hk,hk1,hS,?_,hzero,?_⟩
  · intro z
    by_cases hz : z∈closedBall (0:ℂ) S
    · have hb : ‖μ z‖≤‖μ a‖ := hm hz
      dsimp [k]
      linarith [hμlt a]
    · rw [hzero z (le_of_lt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hz)),norm_zero]
      exact hk
  · intro z
    exact (div_mul_cancel₀ (partialBar P z) (hZ z)).symm
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function Metric
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer CannonBeltrami
include schFact in
lemma exists_finite_analytic_rounding_coefficient {I : Type*} [Finite I]
    (C : FiniteJordanConfiguration I) (ha : ∀i,IsAnalyticJordanCap (C.hole i)) :
    ∃ (P : ℂ ≃ₜ ℂ) (c : I → ℂ) (r : I → ℝ) (μ : ℂ → ℂ) (k S : ℝ),
      ContDiff ℝ ∞ (P : ℂ → ℂ) ∧ ContDiff ℝ ∞ (P.symm : ℂ → ℂ) ∧
      (∀i,0<r i) ∧
      (∀i,P '' closure (jordanInterior (C.hole i))=closedBall (c i) (r i)) ∧
      ContDiff ℝ ∞ μ ∧ 0≤k ∧ k<1 ∧ 0<S ∧
      (∀z,‖μ z‖≤k) ∧ (∀z,S≤‖z‖ → μ z=0) ∧
      ∀z,partialBar P.symm z=μ z*partialZ P.symm z := by
  obtain ⟨P,c,r,R,hR,hPs,hPis,hPf,hr,hP⟩ := exists_finite_analytic_rounding C ha
  have hPif : ∀z,R≤‖z‖ → P.symm z=z := by
    intro z hz
    apply P.injective
    rw [P.apply_symm_apply,hPf z hz]
  obtain ⟨μ,k,S,hμ,hk,hk1,hS,hb,hz,he⟩ := compact_diffeomorphism_beltrami P.symm hPis hPs hPif
  exact ⟨P,c,r,μ,k,S,hPs,hPis,hr,hP,hμ,hk,hk1,hS,hb,hz,he⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
lemma rounding_round_disks_disjoint {I : Type*} (C : FiniteJordanConfiguration I)
    (P : ℂ ≃ₜ ℂ) (c : I → ℂ) (r : I → ℝ)
    (hp : ∀i,P '' closure (jordanInterior (C.hole i))=closedBall (c i) (r i)) :
    Pairwise (fun i j => Disjoint (((↑) : ℂ → Sphere) '' closedBall (c i) (r i))
      (((↑) : ℂ → Sphere) '' closedBall (c j) (r j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro p ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hyx : y=x := OnePoint.coe_injective he
  subst y
  rw [←hp i] at hx
  rw [←hp j] at hy
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,he⟩ := hy
  have hba : b=a := P.injective he
  exact Set.disjoint_left.mp (C.disjoint hij) ha (hba ▸ hb)
lemma rounding_spherical_cap_image {I : Type*} (C : FiniteJordanConfiguration I)
    (P : ℂ ≃ₜ ℂ) (c : I → ℂ) (r : I → ℝ)
    (hp : ∀i,P '' closure (jordanInterior (C.hole i))=closedBall (c i) (r i)) (i : I) :
    P.onePointCongr '' closedTerminalCap (C.hole i)=
      ((↑) : ℂ → Sphere) '' closedBall (c i) (r i) := by
  rw [closedTerminalCap,CannonSphereReflection.onePoint_image,hp]
lemma rounding_spherical_exterior_image {I : Type*} [Finite I] (C : FiniteJordanConfiguration I)
    (P : ℂ ≃ₜ ℂ) (c : I → ℂ) (r : I → ℝ)
    (hp : ∀i,P '' closure (jordanInterior (C.hole i))=closedBall (c i) (r i)) :
    P.onePointCongr '' C.region=(⋃i,((↑) : ℂ → Sphere) '' closedBall (c i) (r i))ᶜ := by
  change P.onePointCongr '' (⋃i,closedTerminalCap (C.hole i))ᶜ=_
  rw [P.onePointCongr.image_compl,image_iUnion]
  simp_rw [rounding_spherical_cap_image C P c r hp]
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer CannonBeltrami
local instance : MetricSpace Sphere := sphereMetric
local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
omit schFact in
structure AnalyticReflectionData {I : Type*} [Finite I] (C : FiniteJordanConfiguration I) where
  comparison : ℂ ≃ₜ ℂ
  center : I → ℂ
  radius : I → ℝ
  radius_pos : ∀i,0<radius i
  comparison_smooth : ContDiff ℝ ∞ (comparison : ℂ → ℂ)
  comparison_inverse_smooth : ContDiff ℝ ∞ (comparison.symm : ℂ → ℂ)
  cap_image : ∀i,comparison '' closure (jordanInterior (C.hole i))=closedBall (center i) (radius i)
  baseCoefficient : ℂ → ℂ
  bound : ℝ
  bound_nonneg : 0≤bound
  bound_lt_one : bound<1
  base_bound : ∀z,‖baseCoefficient z‖≤bound
  base_equation : ∀z,partialBar comparison.symm z=baseCoefficient z*partialZ comparison.symm z
  extension : Sphere → ℂ
  extension_measurable : Measurable extension
  extension_bound : ∀p,‖extension p‖≤bound
  extension_base : EqOn extension (sphereCoefficient 0 baseCoefficient) (comparison.onePointCongr '' C.region)
  extension_invariant : ∀i p,extension p=roundReflectionCoefficient (center i) p
    (extension (roundDiskReflection (center i) (radius i) (radius_pos i) p))
  density : PlaneL2
  supportRadius : ℝ
  extension_zero : ∀z : ℂ,supportRadius≤‖z‖ → extension (z : Sphere)=0
  approximation : PrincipalSmoothApproximation density bound supportRadius
  limitData : PrincipalMapLimit approximation
  density_equation : ∀ᵐz ∂volume,density z=extension (z : Sphere)*(1+beurling density z)
  coefficient_tendsto : ∀ᵐz ∂volume,Tendsto (fun n => approximation.coefficient n z)
    atTop (𝓝 (extension (z : Sphere)))
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
def principal (D : AnalyticReflectionData C) : ℂ ≃ₜ ℂ := D.limitData.map
end AnalyticReflectionData
include schFact in
lemma exists_analytic_reflection_data {I : Type*} [Finite I]
    (C : FiniteJordanConfiguration I) (ha : ∀i,IsAnalyticJordanCap (C.hole i)) :
    Nonempty (AnalyticReflectionData C) := by
  obtain ⟨P,c,r,μ,k,S,hPs,hPis,hr,hcap,hμs,hk,hk1,hS,hb,hz,he⟩ :=
    exists_finite_analytic_rounding_coefficient C ha
  have hd := rounding_round_disks_disjoint C P c r hcap
  obtain ⟨E,T,g,S,L,hEm,hEz,hEb,hEf,hEinv,hg,hc⟩ := exists_round_invariant_principal_approximation_with_coefficient
    c r hr hd μ hμs.continuous.measurable hk hk1 hb hz
  refine ⟨{
    comparison := P
    center := c
    radius := r
    radius_pos := hr
    comparison_smooth := hPs
    comparison_inverse_smooth := hPis
    cap_image := hcap
    baseCoefficient := μ
    bound := k
    bound_nonneg := hk
    bound_lt_one := hk1
    base_bound := hb
    base_equation := he
    extension := E
    extension_measurable := hEm
    extension_bound := hEb
    extension_base := ?_
    extension_invariant := hEinv
    density := g
    supportRadius := T
    extension_zero := hEz
    approximation := S
    limitData := L
    density_equation := hg
    coefficient_tendsto := hc }⟩
  rwa [rounding_spherical_exterior_image C P c r hcap]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
lemma partials_conjugate {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    partialZ (fun w => star (f w)) z=star (partialBar f z) ∧
    partialBar (fun w => star (f w)) z=star (partialZ f z) := by
  have hd := ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun w => star (f w)) z=_ at hd
  simp only [partialZ,partialBar,hd,ContinuousLinearMap.comp_apply]
  change (star (fderiv ℝ f z 1)-Complex.I*star (fderiv ℝ f z Complex.I))/2=_ ∧
    (star (fderiv ℝ f z 1)+Complex.I*star (fderiv ℝ f z Complex.I))/2=_
  simp only [map_div₀,map_add,map_sub,map_mul,Complex.star_def,Complex.conj_I,map_ofNat]
  constructor <;> ring
lemma smooth_reflection_conjugate_error (F : ℂ ≃ₜ ℂ)
    (hF : Differentiable ℝ (F : ℂ → ℂ)) (hFi : Differentiable ℝ (F.symm : ℂ → ℂ))
    (μ : ℂ → ℂ) (he : ∀w,partialBar F w=μ w*partialZ F w)
    {R : ℂ → ℂ} {z : ℂ} (hR : DifferentiableAt ℝ R z) (hRz : partialZ R z=0) :
    partialBar (fun w => star (F (R (F.symm w)))) (F z)=
      star (partialZ F (R z)) *
        (partialBar R z*star (μ (R z))-μ z*star (partialBar R z)) *
        star (partialZ F.symm (F z)) := by
  have hn := smooth_homeomorph_partialZ_ne_zero F hF hFi μ he
  have hi := inverse_partialBar F hF hFi μ he hn (F z)
  have hFR := (hF (R z)).comp z hR
  have hH := (Complex.conjCLE.differentiableAt.comp z hFR)
  have hH' : DifferentiableAt ℝ (fun w => star (F (R w))) (F.symm (F z)) := by
    rw [F.symm_apply_apply]
    convert (postTransparency := .instances) hH using 1; rfl
  have hc := (partials_comp hH' (hFi (F z))).2
  change partialBar ((fun w => star (F (R w))) ∘ F.symm) (F z)=_ at hc
  simp only [F.symm_apply_apply] at hi hc
  have hstar := partials_conjugate hFR
  have hcomp := partials_comp (hF (R z)) hR
  simp only [Function.comp_def] at hstar hcomp hc
  rw [hstar.1,hstar.2,hcomp.1,hcomp.2] at hc
  simp only [hRz,mul_zero,star_zero,zero_add,add_zero,he,hi] at hc
  rw [hc]
  simp only [star_mul,star_star]
  ring
lemma smooth_reflection_conjugate_phase_error (F : ℂ ≃ₜ ℂ)
    (hF : Differentiable ℝ (F : ℂ → ℂ)) (hFi : Differentiable ℝ (F.symm : ℂ → ℂ))
    (μ : ℂ → ℂ) (he : ∀w,partialBar F w=μ w*partialZ F w)
    {R : ℂ → ℂ} {z : ℂ} (hR : DifferentiableAt ℝ R z) (hRz : partialZ R z=0)
    (s : ℂ) (hs : partialBar R z=s*star (partialBar R z)) :
    partialBar (fun w => star (F (R (F.symm w)))) (F z)=
      star (partialZ F (R z))*star (partialBar R z)*
        (s*star (μ (R z))-μ z)*star (partialZ F.symm (F z)) := by
  rw [smooth_reflection_conjugate_error F hF hFi μ he hR hRz]
  conv_lhs => enter [1,2,1,1]; rw [hs]
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
def roundReflectionPlane (c : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  c+(r:ℂ)^2/(star (z-c))
lemma roundReflectionPlane_ne_center (c : ℂ) {r : ℝ} (hr : r≠0) {z : ℂ} (hz : z≠c) :
    roundReflectionPlane c r z≠c := by
  have hr' : (r:ℂ)≠0 := by exact_mod_cast hr
  intro hh
  have hh' : (r:ℂ)^2/star (z-c)=0 := by
    exact add_left_cancel (hh.trans (add_zero c).symm)
  exact (div_ne_zero (pow_ne_zero 2 hr') (star_ne_zero.mpr (sub_ne_zero.mpr hz))) hh'
lemma roundReflectionPlane_involutive (c : ℂ) {r : ℝ} (hr : r≠0) :
    Involutive (roundReflectionPlane c r) := by
  intro z
  by_cases hz : z=c
  · simp [roundReflectionPlane,hz]
  · have hr' : (r:ℂ)≠0 := by exact_mod_cast hr
    simp only [roundReflectionPlane,add_sub_cancel_left,map_div₀,map_pow,
      Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
    field_simp [sub_ne_zero.mpr hz,hr']
    ring
lemma roundReflectionPlane_differentiable {c z : ℂ} {r : ℝ} (hz : z≠c) :
    DifferentiableAt ℝ (roundReflectionPlane c r) z := by
  unfold roundReflectionPlane
  apply DifferentiableAt.const_add
  convert (postTransparency := .instances) ((Complex.conjCLE.differentiableAt.comp z (differentiableAt_id.sub_const c)).inv
      (star_ne_zero.mpr (sub_ne_zero.mpr hz))).const_mul ((r:ℂ)^2) using 1
  rfl
lemma partialZ_eq_deriv_of_complex {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    partialZ f z=deriv f z := by
  have hh := fderiv_wirtinger f z 1
  rw [partialBar_zero_of_differentiableAt hf,mul_one,zero_mul,add_zero] at hh
  rw [hf.fderiv_restrictScalars ℝ] at hh
  exact hh.symm
lemma roundReflectionPlane_partials {c z : ℂ} {r : ℝ} (hz : z≠c) :
    partialZ (roundReflectionPlane c r) z=0 ∧
      partialBar (roundReflectionPlane c r) z= -(r:ℂ)^2/(star (z-c))^2 := by
  let f : ℂ → ℂ := fun w => star c+(r:ℂ)^2/(w-c)
  have hd : HasDerivAt f (-(r:ℂ)^2/(z-c)^2) z := by
    convert (postTransparency := .instances) (((hasDerivAt_id z).sub_const c).inv (sub_ne_zero.mpr hz)).const_mul ((r:ℂ)^2)
      |>.const_add (star c) using 1
    · funext w; dsimp [f]; ring
    · dsimp; ring
  have he : roundReflectionPlane c r=fun w => star (f w) := by
    funext w
    simp [roundReflectionPlane,f]
  rw [he]
  have hh := partials_conjugate (hd.differentiableAt.restrictScalars ℝ)
  rw [partialBar_zero_of_differentiableAt hd.differentiableAt,
    partialZ_eq_deriv_of_complex hd.differentiableAt,hd.deriv] at hh
  simpa only [star_zero,map_neg,map_div₀,map_pow,Complex.star_def,Complex.conj_ofReal] using hh
lemma roundReflectionPlane_phase {c z : ℂ} {r : ℝ} (hz : z≠c) :
    partialBar (roundReflectionPlane c r) z=
      circleReflectionPhase c z*star (partialBar (roundReflectionPlane c r) z) := by
  rw [(roundReflectionPlane_partials hz).2]
  simp only [circleReflectionPhase,if_neg hz,map_neg,map_div₀,map_pow,
    Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
  field_simp [sub_ne_zero.mpr hz]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
lemma smooth_beltrami_pullback_cancellation (P : ℂ ≃ₜ ℂ)
    (hP : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hPi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    (μ : ℂ → ℂ) (he : ∀z,partialBar P.symm z=μ z*partialZ P.symm z)
    {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (P z)) :
    partialBar (f ∘ P) z=
      (partialBar f (P z)-μ (P z)*partialZ f (P z))*star (partialZ P z) := by
  have hd := hP.differentiable (by simp)
  have hdi := hPi.differentiable (by simp)
  have hn := smooth_homeomorph_partialZ_ne_zero P.symm hdi hd μ he
  have hi := inverse_partialBar P.symm hdi hd μ he hn z
  change partialBar P z= -μ (P z)*star (partialZ P z) at hi
  rw [(partials_comp hf (hd z)).2,hi]
  ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
lemma differentiable_homeomorph_quasiMeasurePreserving (P : ℂ ≃ₜ ℂ)
    (hPi : Differentiable ℝ (P.symm : ℂ → ℂ)) :
    Measure.QuasiMeasurePreserving P volume volume := by
  refine ⟨P.continuous.measurable,Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hs0
  rw [Measure.map_apply P.continuous.measurable hs]
  have heq : P.symm '' s=P ⁻¹' s := by simpa using P.symm.image_eq_preimage_symm s
  rw [←heq]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hPi.differentiableOn hs0
set_option maxHeartbeats 480000 in
lemma smooth_weighted_L2_pullback (P : ℂ ≃ₜ ℂ)
    (hP : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hPi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    {K : ℝ} (_hK : 0≤K)
    (hD : ∀z,‖fderiv ℝ (P : ℂ → ℂ) z‖^2≤K*|(fderiv ℝ (P : ℂ → ℂ) z).det|)
    {e : ℂ → ℂ} (he : MemLp e 2 volume) {A : Set ℂ} (hA : MeasurableSet A) :
    MemLp (fun z => e (P z)*star (partialZ P z)) 2 (volume.restrict A) ∧
      (∫z in A,‖e (P z)*star (partialZ P z)‖^2)≤K*(∫z in P '' A,‖e z‖^2) := by
  let q := fun z => e (P z)*star (partialZ P z)
  have hm : AEStronglyMeasurable q volume :=
    (he.aestronglyMeasurable.comp_quasiMeasurePreserving
      (differentiable_homeomorph_quasiMeasurePreserving P (hPi.differentiable (by simp)))).mul
      ((Complex.continuous_conj.comp (contDiff_partials hP).1.continuous).aestronglyMeasurable)
  have hf (z : ℂ) (_hz : z∈A) : HasFDerivWithinAt (P : ℂ → ℂ)
      (fderiv ℝ (P : ℂ → ℂ) z) A z :=
    (hP.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have hei : IntegrableOn (fun z => ‖e z‖^2) (P '' A) :=
    (he.integrable_norm_pow (p := 2) (by norm_num)).integrableOn
  have hw : IntegrableOn (fun z => |(fderiv ℝ (P : ℂ → ℂ) z).det| *‖e (P z)‖^2) A := by
    simpa only [smul_eq_mul] using
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hA hf
        P.injective.injOn (fun z => ‖e z‖^2)).mp hei
  have hb (z : ℂ) : ‖q z‖^2≤K*(|(fderiv ℝ (P : ℂ → ℂ) z).det| *‖e (P z)‖^2) := by
    have hz : ‖partialZ P z‖^2≤K*|(fderiv ℝ (P : ℂ → ℂ) z).det| :=
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (partialZ_norm_le P z)).trans (hD z)
    dsimp [q]
    rw [norm_mul,Complex.norm_conj,mul_pow]
    calc
      _ ≤ ‖e (P z)‖^2*(K*|(fderiv ℝ (P : ℂ → ℂ) z).det|) :=
        mul_le_mul_of_nonneg_left hz (sq_nonneg _)
      _ = _ := by ring
  have hqi : IntegrableOn (fun z => ‖q z‖^2) A := by
    apply (hw.const_mul K).mono' (hm.restrict.norm.pow 2)
    filter_upwards [] with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hb z
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.restrict).mpr hqi,?_⟩
  calc
    _ ≤ ∫z in A,K*(|(fderiv ℝ (P : ℂ → ℂ) z).det| *‖e (P z)‖^2) :=
      integral_mono_ae hqi (hw.const_mul K) (.of_forall hb)
    _ = K*(∫z in P '' A,‖e z‖^2) := by
      rw [integral_const_mul]
      congr 1
      symm
      simpa only [smul_eq_mul] using
        integral_image_eq_integral_abs_det_fderiv_smul volume hA hf P.injective.injOn (fun z => ‖e z‖^2)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma roundReflectionPlane_measurable (c : ℂ) (r : ℝ) :
    Measurable (roundReflectionPlane c r) :=
  measurable_const.add (measurable_const.div
    (Complex.continuous_conj.measurable.comp (measurable_id.sub_const c)))
lemma roundReflectionPlane_quasiMeasurePreserving (c : ℂ) {r : ℝ} (hr : r≠0) :
    Measure.QuasiMeasurePreserving (roundReflectionPlane c r) volume volume := by
  let R := roundReflectionPlane c r
  have hR := roundReflectionPlane_involutive c hr
  refine ⟨roundReflectionPlane_measurable c r,Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hs0
  rw [Measure.map_apply (roundReflectionPlane_measurable c r) hs]
  have heq : R ⁻¹' s=R '' s := by
    ext z
    constructor
    · intro hz
      exact ⟨R z,hz,hR z⟩
    · rintro ⟨w,hw,rfl⟩
      change roundReflectionPlane c r (roundReflectionPlane c r w)∈s
      rw [hR w]
      exact hw
  change volume (R ⁻¹' s)=0
  rw [heq]
  have hz : volume (s \ {c})=0 := measure_mono_null sdiff_subset hs0
  have hi : volume (R '' (s \ {c}))=0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun z hz => (roundReflectionPlane_differentiable
        (show z≠c from fun h => hz.2 (by simp [h]))).differentiableWithinAt) hz
  apply measure_mono_null (show R '' s⊆R '' (s \ {c}) ∪ {c} from ?_)
    (measure_union_null hi (measure_singleton c))
  rintro z ⟨w,hw,rfl⟩
  by_cases hwc : w=c
  · right
    simp [R,roundReflectionPlane,hwc]
  · exact Or.inl ⟨w,⟨hw,by simpa using hwc⟩,rfl⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami FiniteTransfer
local instance : MetricSpace Sphere := sphereMetric
local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
def reflectionDefect (D : AnalyticReflectionData C) (i : I) (n : ℕ) (z : ℂ) : ℂ :=
  circleReflectionPhase (D.center i) z *
    star (D.approximation.coefficient (D.limitData.index n)
      (roundReflectionPlane (D.center i) (D.radius i) z)) -
    D.approximation.coefficient (D.limitData.index n) z
lemma reflectionDefect_measurable (D : AnalyticReflectionData C) (i : I) (n : ℕ) :
    Measurable (D.reflectionDefect i n) :=
  ((circleReflectionPhase_measurable (D.center i)).mul
    (Complex.continuous_conj.measurable.comp
      ((D.approximation.coefficient _).continuous.measurable.comp
        (roundReflectionPlane_measurable _ _)))).sub
    (D.approximation.coefficient _).continuous.measurable
lemma reflectionDefect_bound (D : AnalyticReflectionData C) (i : I) (n : ℕ) (z : ℂ) :
    ‖D.reflectionDefect i n z‖≤2*D.bound := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_star,circleReflectionPhase_norm,one_mul]
  linarith [D.approximation.coefficient_bound (D.limitData.index n) z,
    D.approximation.coefficient_bound (D.limitData.index n)
      (roundReflectionPlane (D.center i) (D.radius i) z)]
lemma reflectionDefect_tendsto (D : AnalyticReflectionData C) (i : I) :
    ∀ᵐz ∂volume,Tendsto (fun n => D.reflectionDefect i n z) atTop (𝓝 0) := by
  have hR := roundReflectionPlane_quasiMeasurePreserving (D.center i) (D.radius_pos i).ne'
  filter_upwards [D.coefficient_tendsto,hR.ae D.coefficient_tendsto,volume.ae_ne (D.center i)]
    with z hz hRz hzc
  have he := D.extension_invariant i (z : Sphere)
  rw [roundDiskReflection_coe (D.center i) (D.radius_pos i) hzc] at he
  change D.extension (z : Sphere)=circleReflectionPhase (D.center i) z*
    star (D.extension (roundReflectionPlane (D.center i) (D.radius i) z : Sphere)) at he
  have ht := ((hRz.comp D.limitData.index_strict.tendsto_atTop).star.const_mul
    (circleReflectionPhase (D.center i) z)).sub
    (hz.comp D.limitData.index_strict.tendsto_atTop)
  simpa only [reflectionDefect,Function.comp_def,←he,sub_self] using ht
def reflectedApproximation (D : AnalyticReflectionData C) (i : I) (n : ℕ) (z : ℂ) : ℂ :=
  star (D.approximation.map (D.limitData.index n)
    (roundReflectionPlane (D.center i) (D.radius i)
      ((D.approximation.map (D.limitData.index n)).symm z)))
lemma reflectedApproximation_error (D : AnalyticReflectionData C) (i : I) (n : ℕ)
    {z : ℂ} (hz : z≠D.center i) :
    partialBar (D.reflectedApproximation i n) (D.approximation.map (D.limitData.index n) z)=
      star (partialZ (D.approximation.map (D.limitData.index n))
        (roundReflectionPlane (D.center i) (D.radius i) z))*
      star (partialBar (roundReflectionPlane (D.center i) (D.radius i)) z)*
      D.reflectionDefect i n z*
      star (partialZ (D.approximation.map (D.limitData.index n)).symm
        (D.approximation.map (D.limitData.index n) z)) := by
  exact smooth_reflection_conjugate_phase_error _
    ((D.approximation.smooth _).differentiable (by simp))
    ((D.approximation.inverse_smooth _).differentiable (by simp))
    _ (D.approximation.equation _) (roundReflectionPlane_differentiable hz)
    (roundReflectionPlane_partials hz).1 _ (roundReflectionPlane_phase hz)
end AnalyticReflectionData
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
set_option maxHeartbeats 480000 in
lemma PrincipalMapLimit.exists_localized_derivative_error
    {g : PlaneL2} {k R : ℝ} {S : PrincipalSmoothApproximation g k R} (L : PrincipalMapLimit S)
    {A : Set ℂ} (hA : MeasurableSet A) (hfin : volume A ≠ ∞)
    (δ : ℕ → ℂ → ℂ) (hδ : ∀n,AEStronglyMeasurable (δ n) volume)
    {B : ℝ} (hB : 0≤B) (hb : ∀n,∀ᵐz ∂volume,‖δ n z‖≤B)
    (ht : ∀ᵐz ∂volume,Tendsto (fun n => δ n z) atTop (𝓝 0)) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧ ∀n,∀ᵐz ∂volume,
      q n z=A.indicator (fun w => δ n w*partialZ (S.map (L.index n)) w) z := by
  let χ : ℂ → ℂ := A.indicator (fun _ => 1)
  have hχ : AEStronglyMeasurable χ volume := aestronglyMeasurable_const.indicator hA
  have hbχ : ∀ᵐz ∂volume,‖χ z‖≤(1:ℝ) := by
    filter_upwards [] with z
    by_cases hz : z∈A <;> simp [χ,hz]
  let M := multiplier χ hχ zero_le_one hbχ
  let b := indicatorConstLp 2 hA hfin (1:ℂ)
  let f (n : ℕ) := b+M (beurling ((S.density (L.index n)).toLp 2 (μ:=volume)))
  have hf : Tendsto f atTop (𝓝 (b+M (beurling g))) :=
    tendsto_const_nhds.add (M.continuous.tendsto _ |>.comp
      (beurling.continuous.tendsto _ |>.comp (S.strong_density.comp L.index_strict.tendsto_atTop)))
  let q (n : ℕ) := multiplier (δ n) (hδ n) hB (hb n) (f n)
  have hq : Tendsto q atTop (𝓝 0) := by
    have hh := multiplier_variable_convergence δ (fun _ => 0) hδ aestronglyMeasurable_zero hB hb
      (.of_forall fun _ => by simpa using hB) ht f (b+M (beurling g)) hf
    have hz : multiplier (fun _ : ℂ => (0:ℂ)) aestronglyMeasurable_zero hB
        (.of_forall fun _ => by simpa using hB) (b+M (beurling g))=0 := by
      apply Lp.ext
      filter_upwards [multiplier_ae (fun _ : ℂ => (0:ℂ)) aestronglyMeasurable_zero hB
        (.of_forall fun _ => by simpa using hB) (b+M (beurling g)),Lp.coeFn_zero ℂ 2 volume] with z hz h0
      rw [hz,h0,Pi.zero_apply,zero_mul]
    simpa only [hz] using hh
  refine ⟨q,hq,?_⟩
  intro n
  filter_upwards [multiplier_ae (δ n) (hδ n) hB (hb n) (f n),Lp.coeFn_add b (M (beurling
      ((S.density (L.index n)).toLp 2 (μ:=volume)))),
    indicatorConstLp_coeFn (p:=2) (hs:=hA) (hμs:=hfin) (c:=(1:ℂ)),
    multiplier_ae χ hχ zero_le_one hbχ (beurling ((S.density (L.index n)).toLp 2 (μ:=volume))),
    (schwartz_smoothL2 (S.density (L.index n))).beurling.representative_ae] with z hqz hfz hcz hMz hBz
  simp only [Pi.add_apply] at hfz
  change q n z=_
  rw [hqz,hfz,hcz,hMz]
  change δ n z*(A.indicator (fun _ => (1:ℂ)) z+χ z*_) = _
  by_cases hz : z∈A
  · simp only [χ,indicator_of_mem hz,one_mul]
    rw [hBz]
    exact congrArg (fun v : ℂ => δ n z*v) (S.partials (L.index n) z).2.symm
  · simp [χ,hz]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
def roundReflectionWeight (c : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  -(r:ℂ)^2/(star (z-c))^2
lemma roundReflectionWeight_measurable (c : ℂ) (r : ℝ) :
    Measurable (roundReflectionWeight c r) :=
  measurable_const.div ((Complex.continuous_conj.measurable.comp (measurable_id.sub_const c)).pow_const 2)
lemma roundReflection_abs_det {c z : ℂ} {r : ℝ} (hz : z≠c) :
    |(fderiv ℝ (roundReflectionPlane c r) z).det|=‖roundReflectionWeight c r z‖^2 := by
  rw [realCLM_det_wirtinger _ _ _ (fderiv_wirtinger _ z),
    (roundReflectionPlane_partials hz).1,(roundReflectionPlane_partials hz).2]
  simp [roundReflectionWeight]
set_option maxHeartbeats 480000 in
lemma roundReflectionWeighted_memLp (c : ℂ) {r : ℝ} (hr : r≠0)
    {e : ℂ → ℂ} (he : MemLp e 2 volume) :
    MemLp (fun z => e (roundReflectionPlane c r z)*star (roundReflectionWeight c r z)) 2 volume ∧
      (∫z,‖e (roundReflectionPlane c r z)*star (roundReflectionWeight c r z)‖^2)=∫z,‖e z‖^2 := by
  let R := roundReflectionPlane c r
  let A := ({c} : Set ℂ)ᶜ
  have ha : MeasurableSet A := (measurableSet_singleton c).compl
  have ha0 : volume.restrict A=volume :=
    Measure.restrict_eq_self_of_ae_mem (by simpa [A] using volume.ae_ne c)
  have hR := roundReflectionPlane_involutive c hr
  have himage : R '' A=A := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact roundReflectionPlane_ne_center c hr hw
    · intro hz
      exact ⟨R z,roundReflectionPlane_ne_center c hr hz,hR z⟩
  have hd (z : ℂ) (hz : z∈A) : HasFDerivWithinAt R (fderiv ℝ R z) A z :=
    (roundReflectionPlane_differentiable hz).hasFDerivAt.hasFDerivWithinAt
  have hi : IntegrableOn (fun z => ‖e z‖^2) (R '' A) :=
    (he.integrable_norm_pow (p:=2) (by norm_num)).integrableOn
  have hj := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ha hd
    hR.injective.injOn (fun z => ‖e z‖^2)).mp hi
  let q := fun z => e (R z)*star (roundReflectionWeight c r z)
  have heq : (fun z => |(fderiv ℝ R z).det| • ‖e (R z)‖^2) =ᵐ[volume.restrict A]
      fun z => ‖q z‖^2 := by
    filter_upwards [ae_restrict_mem ha] with z hz
    rw [roundReflection_abs_det hz]
    simp only [q,norm_mul,norm_star,mul_pow,smul_eq_mul,mul_comm]
  have hqi : Integrable (fun z => ‖q z‖^2) volume := by
    have hh := hj.congr heq
    rwa [ha0] at hh
  have hm : AEStronglyMeasurable q volume :=
    (he.aestronglyMeasurable.comp_quasiMeasurePreserving
      (roundReflectionPlane_quasiMeasurePreserving c hr)).mul
      (Complex.continuous_conj.measurable.comp (roundReflectionWeight_measurable c r)).aestronglyMeasurable
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hqi,?_⟩
  have hh := integral_image_eq_integral_abs_det_fderiv_smul volume ha hd
    hR.injective.injOn (fun z => ‖e z‖^2)
  rw [himage,ha0] at hh
  rw [←integral_congr_ae (by simpa only [ha0] using heq)]
  exact hh.symm
lemma exists_strong_reflection_pullback (c : ℂ) {r : ℝ} (hr : r≠0)
    (e : ℕ → PlaneL2) (he : Tendsto e atTop (𝓝 0)) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧ ∀n,∀ᵐz ∂volume,
      q n z=e n (roundReflectionPlane c r z)*star (roundReflectionWeight c r z) := by
  let f (n : ℕ) (z : ℂ) := e n (roundReflectionPlane c r z)*star (roundReflectionWeight c r z)
  have hf (n : ℕ) := roundReflectionWeighted_memLp c hr (Lp.memLp (e n))
  let q (n : ℕ) := (hf n).1.toLp (f n)
  have hnorm (n : ℕ) : ‖q n‖=‖e n‖ := by
    have hq : (∫z,‖f n z‖^2)=‖q n‖^2 := by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hf n).1.coeFn_toLp] with z hz
      rw [hz,real_inner_self_eq_norm_sq]
    have heq : (∫z,‖e n z‖^2)=‖e n‖^2 := by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      exact integral_congr_ae (.of_forall fun z => (real_inner_self_eq_norm_sq (e n z)).symm)
    have hh := (hf n).2
    change (∫z,‖f n z‖^2)=_ at hh
    rw [hq,heq] at hh
    nlinarith [norm_nonneg (q n),norm_nonneg (e n)]
  refine ⟨q,?_,fun n => (hf n).1.coeFn_toLp⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero,hnorm]
  simpa only [norm_zero] using he.norm
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami FiniteTransfer
lemma planeL2_norm_star (f : PlaneL2) : ‖star f‖=‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  exact (eLpNorm_congr_ae (Lp.coeFn_star f)).trans eLpNorm_star
lemma planeL2_star_tendsto_zero {f : ℕ → PlaneL2} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => star (f n)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero,planeL2_norm_star]
  simpa only [norm_zero] using h.norm
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
set_option maxHeartbeats 480000 in
lemma reflection_source_error (D : AnalyticReflectionData C) (i : I)
    {A : Set ℂ} (hA : MeasurableSet A) (hfin : volume A≠∞) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧ ∀n,∀ᵐz ∂volume,
      roundReflectionPlane (D.center i) (D.radius i) z∈A →
      q n z=star (partialZ (D.approximation.map (D.limitData.index n))
        (roundReflectionPlane (D.center i) (D.radius i) z))*
        star (roundReflectionWeight (D.center i) (D.radius i) z)*D.reflectionDefect i n z := by
  let R := roundReflectionPlane (D.center i) (D.radius i)
  have hR := roundReflectionPlane_quasiMeasurePreserving (D.center i) (D.radius_pos i).ne'
  let δ (n : ℕ) (z : ℂ) := star (D.reflectionDefect i n (R z))
  have hm (n : ℕ) : AEStronglyMeasurable (δ n) volume :=
    (Complex.continuous_conj.measurable.comp ((D.reflectionDefect_measurable i n).comp
      (roundReflectionPlane_measurable _ _))).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐz ∂volume,‖δ n z‖≤2*D.bound := by
    filter_upwards [] with z
    simpa only [δ,norm_star] using D.reflectionDefect_bound i n (R z)
  have ht : ∀ᵐz ∂volume,Tendsto (fun n => δ n z) atTop (𝓝 0) := by
    filter_upwards [hR.ae (D.reflectionDefect_tendsto i)] with z hz
    simpa only [star_zero] using hz.star
  obtain ⟨e,he,her⟩ := D.limitData.exists_localized_derivative_error hA hfin δ hm
    (mul_nonneg zero_le_two D.bound_nonneg) hb ht
  obtain ⟨q,hq,hqr⟩ := exists_strong_reflection_pullback (D.center i) (D.radius_pos i).ne'
    (fun n => star (e n)) (planeL2_star_tendsto_zero he)
  refine ⟨q,hq,?_⟩
  intro n
  filter_upwards [hqr n,hR.ae (Lp.coeFn_star (e n)),hR.ae (her n)] with z hqz hsz hez hzA
  rw [hqz,hsz]
  simp only [Pi.star_apply] at *
  rw [hez,indicator_of_mem hzA,star_mul]
  dsimp only [δ,R]
  rw [roundReflectionPlane_involutive (D.center i) (D.radius_pos i).ne' z,star_star]
  ring
end AnalyticReflectionData
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
set_option maxHeartbeats 480000 in
lemma exists_strong_variable_weighted_pullback (P : ℕ → ℂ ≃ₜ ℂ)
    (hP : ∀n,ContDiff ℝ ∞ (P n : ℂ → ℂ))
    (hPi : ∀n,ContDiff ℝ ∞ ((P n).symm : ℂ → ℂ))
    {K : ℝ} (hK : 0≤K)
    (hD : ∀n z,‖fderiv ℝ (P n : ℂ → ℂ) z‖^2≤K*|(fderiv ℝ (P n : ℂ → ℂ) z).det|)
    (e : ℕ → PlaneL2) (he : Tendsto e atTop (𝓝 0)) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧
      ∀n,∀ᵐz ∂volume,q n z=e n (P n z)*star (partialZ (P n) z) := by
  let f (n : ℕ) (z : ℂ) := e n (P n z)*star (partialZ (P n) z)
  have hh (n : ℕ) := smooth_weighted_L2_pullback (P n) (hP n) (hPi n) hK (hD n) (Lp.memLp (e n)) MeasurableSet.univ
  have hf (n : ℕ) : MemLp (f n) 2 volume := by simpa only [Measure.restrict_univ] using (hh n).1
  let q (n : ℕ) := (hf n).toLp (f n)
  have hb (n : ℕ) : ‖q n‖≤(K+1)*‖e n‖ := by
    have hi := (hh n).2
    have hq : (∫z,‖f n z‖^2)=‖q n‖^2 := by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hf n).coeFn_toLp] with z hz
      rw [hz,real_inner_self_eq_norm_sq]
    have heq : (∫z,‖e n z‖^2)=‖e n‖^2 := by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      exact integral_congr_ae (.of_forall fun z => (real_inner_self_eq_norm_sq (e n z)).symm)
    have his : ‖q n‖^2≤K*‖e n‖^2 := by
      change (∫z in Set.univ,‖f n z‖^2)≤K*(∫z in P n '' Set.univ,‖e n z‖^2) at hi
      simpa only [image_univ,(P n).surjective.range_eq,Measure.restrict_univ,hq,heq] using hi
    have hk : K≤(K+1)^2 := by nlinarith [sq_nonneg K]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp
    rw [mul_pow]
    exact his.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  refine ⟨q,?_,fun n => (hf n).coeFn_toLp⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  simpa only [norm_zero,mul_zero] using (he.norm.const_mul (K+1))
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma eventually_mapsTo_of_compact_convergence
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℕ → C(X, Y)} {g : C(X, Y)}
    (hf : Tendsto f atTop (𝓝 g)) {K : Set X} (hK : IsCompact K)
    {U : Set Y} (hU : IsOpen U) (h : MapsTo g K U) :
    ∀ᶠ n in atTop, MapsTo (f n) K U :=
  hf.eventually (ContinuousMap.eventually_mapsTo hK hU h)
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami FiniteTransfer
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma inverse_compact_away_pole (D : AnalyticReflectionData C) (i : I)
    {T : Set ℂ} (hT : IsCompact T) (hpole : D.principal (D.center i)∉T) :
    ∃K : Set ℂ,IsCompact K ∧ D.center i∉K ∧
      ∀ᶠn in atTop,MapsTo (D.approximation.map (D.limitData.index n)).symm T K := by
  have hsub : D.principal.symm '' T⊆({D.center i} : Set ℂ)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩ heq
    apply hpole
    have hh : z=D.principal (D.center i) := by
      calc
        z=D.principal (D.principal.symm z) := (D.principal.apply_symm_apply z).symm
        _=D.principal (D.center i) := congrArg D.principal heq
    exact hh ▸ hz
  obtain ⟨V,hV,hTV,hVc,hK⟩ := exists_open_between_and_isCompact_closure
    (hT.image D.principal.symm.continuous) isOpen_compl_singleton hsub
  refine ⟨closure V,hK,fun h => hVc h rfl,?_⟩
  have ht := eventually_mapsTo_of_compact_convergence D.limitData.inverse hT hV
    (fun z hz => hTV (mem_image_of_mem _ hz))
  exact ht.mono fun n hn z hz => subset_closure (hn hz)
set_option maxHeartbeats 480000 in
lemma reflection_target_error (D : AnalyticReflectionData C) (i : I)
    {T : Set ℂ} (hT : IsCompact T) (hpole : D.principal (D.center i)∉T) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧
      ∀ᶠn in atTop,∀ᵐz ∂volume,z∈T → partialBar (D.reflectedApproximation i n) z=q n z := by
  obtain ⟨K,hK,hc,hretain⟩ := D.inverse_compact_away_pole i hT hpole
  let R := roundReflectionPlane (D.center i) (D.radius i)
  have hRK : IsCompact (R '' K) := hK.image_of_continuousOn
    (fun z hz => (roundReflectionPlane_differentiable (show z≠D.center i from fun h => hc (h ▸ hz))).continuousAt.continuousWithinAt)
  obtain ⟨e,he,her⟩ := D.reflection_source_error i hRK.measurableSet hRK.measure_lt_top.ne
  let P (n : ℕ) := (D.approximation.map (D.limitData.index n)).symm
  let B := (1+D.bound)/(1-D.bound)
  have hB : 0≤B := div_nonneg (by linarith [D.bound_nonneg]) (by linarith [D.bound_lt_one])
  have hdist (n : ℕ) := (smooth_beltrami_two_sided_distortion
    (D.approximation.map (D.limitData.index n)) (D.approximation.smooth _)
    (D.approximation.inverse_smooth _) (D.approximation.coefficient _)
    D.bound_nonneg D.bound_lt_one (D.approximation.coefficient_bound _)
    (D.approximation.equation _)).2
  obtain ⟨q,hq,hqr⟩ := exists_strong_variable_weighted_pullback P
    (fun n => D.approximation.inverse_smooth _) (fun n => D.approximation.smooth _) hB hdist e he
  refine ⟨q,hq,?_⟩
  filter_upwards [hretain] with n hn
  have hP := differentiable_homeomorph_quasiMeasurePreserving (P n)
    ((D.approximation.smooth _).differentiable (by simp))
  filter_upwards [hqr n,hP.ae (her n)] with z hqz hez hzT
  have hzK := hn hzT
  have hzc : P n z≠D.center i := fun h => hc (h ▸ hzK)
  have hRz : R (P n z)∈R '' K := mem_image_of_mem _ hzK
  have herr := D.reflectedApproximation_error i n hzc
  have hw := (roundReflectionPlane_partials (r:=D.radius i) hzc).2
  change partialBar (D.reflectedApproximation i n)
      (D.approximation.map (D.limitData.index n) (P n z))=_ at herr
  simp only [P,Homeomorph.apply_symm_apply] at herr
  rw [hqz,hez hRz]
  rw [herr]
  change star (partialZ (D.approximation.map (D.limitData.index n)) (R (P n z)))*
      star (partialBar R (P n z))*D.reflectionDefect i n (P n z)*star (partialZ (P n) z)=_
  change partialBar R (P n z)=roundReflectionWeight (D.center i) (D.radius i) (P n z) at hw
  rw [hw]
end AnalyticReflectionData
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami FiniteTransfer
lemma roundReflectionPlane_contDiffAt {c z : ℂ} {r : ℝ} (hz : z≠c) :
    ContDiffAt ℝ ∞ (roundReflectionPlane c r) z := by
  have hs : ContDiffAt ℝ ∞ (fun w : ℂ => w-c) z :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have hi : ContDiffAt ℝ ∞ (fun w : ℂ => (star (w-c))⁻¹) z := by
    convert (postTransparency := .instances) (Complex.conjCLE.contDiff.contDiffAt.comp z hs).inv
      (star_ne_zero.mpr (sub_ne_zero.mpr hz)) using 1; rfl
  have hm : ContDiffAt ℝ ∞ (fun w : ℂ => (r:ℂ)^2*(star (w-c))⁻¹) z :=
    contDiffAt_const.mul hi
  convert (postTransparency := .instances) contDiffAt_const.add hm using 1; rfl
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma reflectedApproximation_contDiffAt (D : AnalyticReflectionData C) (i : I) (n : ℕ) {z : ℂ}
    (hz : (D.approximation.map (D.limitData.index n)).symm z≠D.center i) :
    ContDiffAt ℝ ∞ (D.reflectedApproximation i n) z := by
  have hh := (D.approximation.smooth (D.limitData.index n)).contDiffAt.comp z
    ((roundReflectionPlane_contDiffAt (r:=D.radius i) hz).comp z
      (D.approximation.inverse_smooth (D.limitData.index n)).contDiffAt)
  convert (postTransparency := .instances) Complex.conjCLE.contDiff.contDiffAt.comp z hh using 1; rfl
lemma eventually_reflectedApproximation_contDiffOn (D : AnalyticReflectionData C) (i : I)
    {T : Set ℂ} (hT : IsCompact T) (hpole : D.principal (D.center i)∉T) :
    ∀ᶠn in atTop,ContDiffOn ℝ 1 (D.reflectedApproximation i n) T := by
  obtain ⟨K,hK,hc,ht⟩ := D.inverse_compact_away_pole i hT hpole
  filter_upwards [ht] with n hn z hz
  exact (D.reflectedApproximation_contDiffAt i n (fun h => hc (h ▸ hn hz))).of_le
    (by simp) |>.contDiffWithinAt
end AnalyticReflectionData
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami FiniteTransfer
lemma locallyUniform_joint_tendsto {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hl : TendstoLocallyUniformly f g atTop) (hg : Continuous g) (z : ℂ) :
    Tendsto (fun p : ℕ × ℂ => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (g z)) :=
  (hg.continuousAt.tendsto.comp tendsto_snd).congr_uniformity
    (tendstoLocallyUniformly_iff_forall_tendsto.mp hl z)
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
def reflectedLimit (D : AnalyticReflectionData C) (i : I) (z : ℂ) : ℂ :=
  star (D.principal (roundReflectionPlane (D.center i) (D.radius i) (D.principal.symm z)))
lemma reflectedLimit_continuousAt (D : AnalyticReflectionData C) (i : I) {z : ℂ}
    (hz : z≠D.principal (D.center i)) : ContinuousAt (D.reflectedLimit i) z := by
  have hi : D.principal.symm z≠D.center i := by
    intro h
    apply hz
    rw [←h,D.principal.apply_symm_apply]
  exact Complex.continuous_conj.continuousAt.comp (D.principal.continuous.continuousAt.comp
    ((roundReflectionPlane_differentiable hi).continuousAt.comp D.principal.symm.continuous.continuousAt))
lemma reflectedApproximation_tendsto (D : AnalyticReflectionData C) (i : I) :
    TendstoLocallyUniformlyOn (D.reflectedApproximation i) (D.reflectedLimit i) atTop
      ({D.principal (D.center i)}ᶜ) := by
  have hf := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp D.limitData.forward
  have hi := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp D.limitData.inverse
  apply (isOpen_compl_singleton.tendstoLocallyUniformlyOn_iff_forall_tendsto).mpr
  intro z hz
  have hz' : z≠D.principal (D.center i) := hz
  have hzi : D.principal.symm z≠D.center i := by
    intro h
    apply hz'
    rw [←h,D.principal.apply_symm_apply]
  have h₁ := locallyUniform_joint_tendsto hi D.principal.symm.continuous z
  have h₂ := (roundReflectionPlane_differentiable (r:=D.radius i) hzi).continuousAt.tendsto.comp h₁
  have h₃ := (locallyUniform_joint_tendsto hf D.principal.continuous
    (roundReflectionPlane (D.center i) (D.radius i) (D.principal.symm z))).comp
      (tendsto_fst.prodMk h₂)
  have h₄ := Complex.continuous_conj.continuousAt.tendsto.comp h₃
  have h₀ : Tendsto (fun p : ℕ × ℂ => D.reflectedLimit i p.2) (atTop ×ˢ 𝓝 z)
      (𝓝 (D.reflectedLimit i z)) := (D.reflectedLimit_continuousAt i hz').tendsto.comp tendsto_snd
  exact (h₀.prodMk_nhds h₄).mono_right (nhds_le_uniformity _)
end AnalyticReflectionData
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory Complex
open scoped Topology Interval
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
def complexRectangleFlux (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫x : ℝ in z.re..w.re,f (x+z.im*I))-(∫x : ℝ in z.re..w.re,f (x+w.im*I))+
    I*(∫y : ℝ in z.im..w.im,f (w.re+y*I))-I*(∫y : ℝ in z.im..w.im,f (z.re+y*I))
lemma locally_uniform_curve_integral {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀n,Continuous (f n)) (hl : TendstoLocallyUniformly f g atTop)
    (γ : ℝ → ℂ) (hγ : Continuous γ) (a b : ℝ) :
    Tendsto (fun n => ∫t in a..b,f n (γ t)) atTop (𝓝 (∫t in a..b,g (γ t))) := by
  have ht := tendstoLocallyUniformly_iff_forall_isCompact.mp hl
    (γ '' uIcc a b) (isCompact_uIcc.image hγ)
  have hc : TendstoUniformlyOn (fun n t => f n (γ t)) (fun t => g (γ t)) atTop (uIcc a b) :=
    (ht.comp γ).mono (fun t ht => mem_image_of_mem γ ht)
  exact hc.tendsto_intervalIntegral_of_continuousOn (.of_forall fun n => (hf n |>.comp hγ).continuousOn)
lemma complexRectangleFlux_tendsto {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀n,Continuous (f n)) (hl : TendstoLocallyUniformly f g atTop) (z w : ℂ) :
    Tendsto (fun n => complexRectangleFlux (f n) z w) atTop (𝓝 (complexRectangleFlux g z w)) := by
  have h₁ := locally_uniform_curve_integral hf hl (fun x => x+z.im*I) (by fun_prop) z.re w.re
  have h₂ := locally_uniform_curve_integral hf hl (fun x => x+w.im*I) (by fun_prop) z.re w.re
  have h₃ := locally_uniform_curve_integral hf hl (fun y => w.re+y*I) (by fun_prop) z.im w.im
  have h₄ := locally_uniform_curve_integral hf hl (fun y => z.re+y*I) (by fun_prop) z.im w.im
  exact ((h₁.sub h₂).add (h₃.const_mul I)).sub (h₄.const_mul I)
lemma complexRectangleFlux_eq_bar_integral {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) (z w : ℂ) :
    complexRectangleFlux f z w=(2*I)*(∫x : ℝ in z.re..w.re,
      ∫y : ℝ in z.im..w.im,partialBar f (x+y*I)) := by
  have hi : IntegrableOn (fun p => I • fderiv ℝ f p 1-fderiv ℝ f p I)
      (uIcc z.re w.re ×ℂ uIcc z.im w.im) :=
    (((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).const_smul I |>.sub
      ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)).continuousOn.integrableOn_compact
        (isCompact_uIcc.reProdIm isCompact_uIcc)
  have he := integral_boundary_rect_of_differentiableOn_real f z w
    (hf.differentiable (by norm_num)).differentiableOn hi
  have hid (p : ℂ) : I • fderiv ℝ f p 1-fderiv ℝ f p I=(2*I)*partialBar f p := by
    simp only [smul_eq_mul,partialBar]
    ring_nf
    simp [I_sq]
    ring
  change complexRectangleFlux f z w=_ at he
  rw [he]
  simp_rw [hid,intervalIntegral.integral_const_mul]
lemma differentiableOn_of_vanishing_rectangle_errors {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hf : ∀n,ContDiff ℝ 1 (f n))
    (hl : TendstoLocallyUniformly f g atTop)
    (he : ∀z w,Rectangle z w⊆U →
      Tendsto (fun n => ∫x : ℝ in z.re..w.re,
        ∫y : ℝ in z.im..w.im,partialBar (f n) (x+y*I)) atTop (𝓝 0)) :
    DifferentiableOn ℂ g U := by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
  refine ⟨?_,(hl.continuous (.of_forall fun n => (hf n).continuous)).continuousOn⟩
  intro z w hzw
  have hz : complexRectangleFlux g z w=0 := by
    apply tendsto_nhds_unique (complexRectangleFlux_tendsto (fun n => (hf n).continuous) hl z w)
    have ht := (he z w hzw).const_mul (2*I)
    simpa only [complexRectangleFlux_eq_bar_integral (hf _),mul_zero] using ht
  rw [←add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq]
  exact hz
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory Complex
open scoped Topology Interval
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
lemma locally_uniform_curve_integral_on {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hf : ∀ᶠn in atTop,ContinuousOn (f n) U)
    (hl : TendstoLocallyUniformlyOn f g atTop U) (γ : ℝ → ℂ) (hγ : Continuous γ)
    (a b : ℝ) (hsub : MapsTo γ (uIcc a b) U) :
    Tendsto (fun n => ∫t in a..b,f n (γ t)) atTop (𝓝 (∫t in a..b,g (γ t))) := by
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hl
    (γ '' uIcc a b) (image_subset_iff.mpr hsub) (isCompact_uIcc.image hγ)
  have hc : TendstoUniformlyOn (fun n t => f n (γ t)) (fun t => g (γ t)) atTop (uIcc a b) :=
    (ht.comp γ).mono (fun t ht => mem_image_of_mem γ ht)
  exact hc.tendsto_intervalIntegral_of_continuousOn
    (hf.mono fun n hn => hn.comp hγ.continuousOn hsub)
lemma complexRectangleFlux_tendsto_on {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hf : ∀ᶠn in atTop,ContinuousOn (f n) U)
    (hl : TendstoLocallyUniformlyOn f g atTop U) (z w : ℂ) (hzw : Rectangle z w⊆U) :
    Tendsto (fun n => complexRectangleFlux (f n) z w) atTop (𝓝 (complexRectangleFlux g z w)) := by
  have h₁ := locally_uniform_curve_integral_on hU hf hl (fun x => x+z.im*I)
    (by fun_prop) z.re w.re (fun x hx => hzw (by change _ ∈ _ ∧ _ ∈ _; simpa using And.intro hx (left_mem_uIcc : z.im∈uIcc z.im w.im)))
  have h₂ := locally_uniform_curve_integral_on hU hf hl (fun x => x+w.im*I)
    (by fun_prop) z.re w.re (fun x hx => hzw (by change _ ∈ _ ∧ _ ∈ _; simpa using And.intro hx (right_mem_uIcc : w.im∈uIcc z.im w.im)))
  have h₃ := locally_uniform_curve_integral_on hU hf hl (fun y => w.re+y*I)
    (by fun_prop) z.im w.im (fun y hy => hzw (by change _ ∈ _ ∧ _ ∈ _; simpa using And.intro (right_mem_uIcc : w.re∈uIcc z.re w.re) hy))
  have h₄ := locally_uniform_curve_integral_on hU hf hl (fun y => z.re+y*I)
    (by fun_prop) z.im w.im (fun y hy => hzw (by change _ ∈ _ ∧ _ ∈ _; simpa using And.intro (left_mem_uIcc : z.re∈uIcc z.re w.re) hy))
  exact ((h₁.sub h₂).add (h₃.const_mul I)).sub (h₄.const_mul I)
lemma complexRectangleFlux_eq_bar_integral_on {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f U) (z w : ℂ) (hzw : Rectangle z w⊆U) :
    complexRectangleFlux f z w=(2*I)*(∫x : ℝ in z.re..w.re,
      ∫y : ℝ in z.im..w.im,partialBar f (x+y*I)) := by
  have hd := hf.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hi : IntegrableOn (fun p => I • fderiv ℝ f p 1-fderiv ℝ f p I) (Rectangle z w) :=
    ((hd.clm_apply continuousOn_const).const_smul I |>.sub
      (hd.clm_apply continuousOn_const)).mono hzw |>.integrableOn_compact
        (isCompact_uIcc.reProdIm isCompact_uIcc)
  have he := integral_boundary_rect_of_differentiableOn_real f z w
    ((hf.differentiableOn (by norm_num)).mono hzw) hi
  have hid (p : ℂ) : I • fderiv ℝ f p 1-fderiv ℝ f p I=(2*I)*partialBar f p := by
    simp only [smul_eq_mul,partialBar]
    ring_nf
    simp [I_sq]
    ring
  change complexRectangleFlux f z w=_ at he
  rw [he]
  simp_rw [hid,intervalIntegral.integral_const_mul]
lemma differentiableOn_of_local_rectangle_errors {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ᶠn in atTop,ContDiffOn ℝ 1 (f n) U)
    (hl : TendstoLocallyUniformlyOn f g atTop U)
    (he : ∀z w,Rectangle z w⊆U →
      Tendsto (fun n => ∫x : ℝ in z.re..w.re,
        ∫y : ℝ in z.im..w.im,partialBar (f n) (x+y*I)) atTop (𝓝 0)) :
    DifferentiableOn ℂ g U := by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
  refine ⟨?_,hl.continuousOn (hf.frequently.mono fun n hn => hn.continuousOn)⟩
  intro z w hzw
  have hz : complexRectangleFlux g z w=0 := by
    apply tendsto_nhds_unique (complexRectangleFlux_tendsto_on hU
      (hf.mono fun n hn => hn.continuousOn) hl z w hzw)
    have ht := (he z w hzw).const_mul (2*I)
    simp only [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hf] with n hn
    exact (complexRectangleFlux_eq_bar_integral_on hU hn z w hzw).symm
  rw [←add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq]
  exact hz
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory Complex
open scoped Topology Interval ENNReal
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
lemma tendsto_complex_setIntegral_L2 {q : ℕ → PlaneL2}
    (hq : Tendsto q atTop (𝓝 0)) {A : Set ℂ} (hA : MeasurableSet A)
    (hfin : volume A ≠ ∞) :
    Tendsto (fun n => ∫z in A,q n z) atTop (𝓝 0) := by
  have h := tendsto_const_nhds.inner (𝕜 := ℂ) hq
    (x := indicatorConstLp 2 hA hfin (1 : ℂ))
  simpa only [L2.inner_indicatorConstLp_one,inner_zero_right] using h
lemma doubleSetIntegral_eq_complex_integral {q : ℂ → ℂ} (a b c d : ℝ)
    (hq : IntegrableOn q (Ioc a b ×ℂ Ioc c d)) :
    (∫x in Ioc a b,∫y in Ioc c d,q (x+y*I))=
      ∫z in Ioc a b ×ℂ Ioc c d,q z := by
  let e := Complex.measurableEquivRealProd.symm
  have he := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hpre : e ⁻¹' (Ioc a b ×ℂ Ioc c d)=Ioc a b ×ˢ Ioc c d := by
    ext p
    rfl
  have hi := (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hq
  rw [hpre] at hi
  rw [←he.setIntegral_preimage_emb e.measurableEmbedding q, hpre,Measure.volume_eq_prod,←Measure.prod_restrict]
  rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at hi
  have hprod := integral_prod (q ∘ e) hi
  simp only [Function.comp_apply] at hprod
  rw [hprod]
  congr 1
  funext x
  congr 1
  funext y
  congr 1
  exact Complex.re_add_im (e (x,y))
lemma tendsto_doubleSetIntegral_L2 {q : ℕ → PlaneL2}
    (hq : Tendsto q atTop (𝓝 0)) (a b c d : ℝ) :
    Tendsto (fun n => ∫x in Ioc a b,∫y in Ioc c d,q n (x+y*I)) atTop (𝓝 0) := by
  have hm : MeasurableSet (Ioc a b ×ℂ Ioc c d) :=
    (measurableSet_Ioc.preimage Complex.continuous_re.measurable).inter
      (measurableSet_Ioc.preimage Complex.continuous_im.measurable)
  have hf : volume (Ioc a b ×ℂ Ioc c d) ≠ ∞ := by
    apply ne_of_lt
    exact (measure_mono (show Ioc a b ×ℂ Ioc c d⊆Icc a b ×ℂ Icc c d from
      fun z hz => ⟨⟨hz.1.1.le,hz.1.2⟩,⟨hz.2.1.le,hz.2.2⟩⟩)).trans_lt
        (isCompact_Icc.reProdIm isCompact_Icc).measure_lt_top
  have hi (n : ℕ) := integrableOn_Lp_of_measure_ne_top (q n) (by norm_num) hf
  simpa only [doubleSetIntegral_eq_complex_integral a b c d (hi _)] using
    tendsto_complex_setIntegral_L2 hq hm hf
lemma tendsto_doubleIntervalIntegral_L2 {q : ℕ → PlaneL2}
    (hq : Tendsto q atTop (𝓝 0)) (a b c d : ℝ) :
    Tendsto (fun n => ∫x in a..b,∫y in c..d,q n (x+y*I)) atTop (𝓝 0) := by
  by_cases hab : a≤b <;> by_cases hcd : c≤d
  · simpa only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd] using
      tendsto_doubleSetIntegral_L2 hq a b c d
  · simpa only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_ge (le_of_not_ge hcd),
      integral_neg,neg_zero] using (tendsto_doubleSetIntegral_L2 hq a b d c).neg
  · simpa only [intervalIntegral.integral_of_ge (le_of_not_ge hab),intervalIntegral.integral_of_le hcd,
      neg_zero] using (tendsto_doubleSetIntegral_L2 hq b a c d).neg
  · simpa only [intervalIntegral.integral_of_ge (le_of_not_ge hab),
      intervalIntegral.integral_of_ge (le_of_not_ge hcd),integral_neg,neg_neg] using
      tendsto_doubleSetIntegral_L2 hq b a d c
lemma doubleIntervalIntegral_congr_ae {f g : ℂ → ℂ} (z w : ℂ)
    (h : ∀ᵐp ∂volume,p∈Rectangle z w → f p=g p) :
    (∫x in z.re..w.re,∫y in z.im..w.im,f (x+y*I))=
      ∫x in z.re..w.re,∫y in z.im..w.im,g (x+y*I) := by
  have he := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hp := MeasureTheory.Measure.ae_ae_of_ae_prod (he.quasiMeasurePreserving.ae h)
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hp] with x hx hxI
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hx] with y hy hyI
  have heq : Complex.measurableEquivRealProd.symm (x,y)=(x:ℂ)+y*I := by
    exact (Complex.re_add_im _).symm
  rw [←heq]
  apply hy
  change x∈uIcc z.re w.re ∧ y∈uIcc z.im w.im
  exact ⟨uIoc_subset_uIcc hxI,uIoc_subset_uIcc hyI⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami FiniteTransfer
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma reflectedLimit_holomorphic (D : AnalyticReflectionData C) (i : I) :
    DifferentiableOn ℂ (D.reflectedLimit i) ({D.principal (D.center i)}ᶜ) := by
  intro z hz
  obtain ⟨V,hV,hzV,hVU,hK⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact ({z} : Set ℂ)) isOpen_compl_singleton
    (singleton_subset_iff.mpr hz)
  have hpole : D.principal (D.center i)∉closure V := fun h => hVU h rfl
  obtain ⟨q,hq,he⟩ := D.reflection_target_error i hK hpole
  have hs := (D.eventually_reflectedApproximation_contDiffOn i hK hpole).mono
    (fun n hn => hn.mono subset_closure)
  have hl := (D.reflectedApproximation_tendsto i).mono (subset_closure.trans hVU)
  have hh : DifferentiableOn ℂ (D.reflectedLimit i) V := by
    apply differentiableOn_of_local_rectangle_errors hV hs hl
    intro a b hab
    apply (tendsto_doubleIntervalIntegral_L2 hq a.re b.re a.im b.im).congr'
    filter_upwards [he] with n hn
    apply (doubleIntervalIntegral_congr_ae a b ?_).symm
    filter_upwards [hn] with w hw hwR
    exact hw (subset_closure (hab hwR))
  exact (hh.differentiableAt (hV.mem_nhds (hzV (mem_singleton z)))).differentiableWithinAt
end AnalyticReflectionData
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Filter Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def principalInversionGerm (F : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (fun w => (F w⁻¹)⁻¹) 0 0
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function
open scoped Topology ContDiff OnePoint
noncomputable section
namespace S_arxiv_2603_15098
lemma sphereLocalMap_onePointCongr_infty (F : ℂ ≃ₜ ℂ) :
    sphereLocalMap F.onePointCongr OnePoint.infty = principalInversionGerm F := by
  funext w
  by_cases hw : w = 0
  · subst w
    simp [sphereLocalMap, principalInversionGerm, Homeomorph.onePointCongr_apply,
      chart, chartSymm, sphereInv, finiteCoord]
  · simp only [principalInversionGerm, Function.update_of_ne hw]
    simp only [sphereLocalMap, Homeomorph.onePointCongr_apply, OnePoint.map_infty, OnePoint.map_some, chart_infty_apply,
      chartSymm, ite_true, sphereInv, OnePoint.elim_some, hw, ite_false]
    exact finiteCoord_sphereInv_coe _
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def spherePlaneMap (e : Sphere ≃ₜ Sphere) (_he : e OnePoint.infty=OnePoint.infty) (z : ℂ) : ℂ :=
  finiteCoord (e (z : Sphere))
lemma spherePlaneMap_finite (e : Sphere ≃ₜ Sphere) (he : e OnePoint.infty=OnePoint.infty) (z : ℂ) :
    e (z : Sphere)≠OnePoint.infty := by
  intro h
  exact OnePoint.coe_ne_infty z (e.injective (h.trans he.symm))
lemma coe_spherePlaneMap (e : Sphere ≃ₜ Sphere) (he : e OnePoint.infty=OnePoint.infty) (z : ℂ) :
    (spherePlaneMap e he z : Sphere)=e (z : Sphere) :=
  CannonMobius.coe_coordinate (spherePlaneMap_finite e he z)
lemma spherePlaneMap_continuous (e : Sphere ≃ₜ Sphere) (he : e OnePoint.infty=OnePoint.infty) :
    Continuous (spherePlaneMap e he) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (CannonMobius.continuousAt_coordinate (spherePlaneMap_finite e he z)).comp_of_eq
    ((e.continuous.comp OnePoint.continuous_coe).continuousAt) rfl
lemma sphereHomeomorph_symm_infty (e : Sphere ≃ₜ Sphere) (he : e OnePoint.infty=OnePoint.infty) :
    e.symm OnePoint.infty=OnePoint.infty := by
  apply e.injective
  rw [e.apply_symm_apply,he]
def spherePlaneHomeomorph (e : Sphere ≃ₜ Sphere) (he : e OnePoint.infty=OnePoint.infty) : ℂ ≃ₜ ℂ where
  toFun := spherePlaneMap e he
  invFun := spherePlaneMap e.symm (sphereHomeomorph_symm_infty e he)
  left_inv := by
    intro z
    apply OnePoint.coe_injective
    rw [coe_spherePlaneMap,coe_spherePlaneMap,e.symm_apply_apply]
  right_inv := by
    intro z
    apply OnePoint.coe_injective
    rw [coe_spherePlaneMap,coe_spherePlaneMap,e.apply_symm_apply]
  continuous_toFun := spherePlaneMap_continuous e he
  continuous_invFun := spherePlaneMap_continuous e.symm _
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
def reflectedSphere (D : AnalyticReflectionData C) (i : I) : Sphere ≃ₜ Sphere :=
  D.principal.onePointCongr.symm.trans
    ((roundDiskReflection (D.center i) (D.radius i) (D.radius_pos i)).trans
      (D.principal.onePointCongr.trans Complex.conjCLE.toHomeomorph.onePointCongr))
lemma reflectedSphere_pole (D : AnalyticReflectionData C) (i : I) :
    D.reflectedSphere i (D.principal (D.center i) : Sphere)=OnePoint.infty := by
  change Complex.conjCLE.toHomeomorph.onePointCongr (D.principal.onePointCongr
    (roundDiskReflection (D.center i) (D.radius i) (D.radius_pos i)
      (D.principal.onePointCongr.symm (D.principal (D.center i) : Sphere))))=_
  change Complex.conjCLE.toHomeomorph.onePointCongr (D.principal.onePointCongr
    (roundDiskReflection (D.center i) (D.radius i) (D.radius_pos i)
      (D.principal.symm (D.principal (D.center i)) : Sphere)))=_
  rw [D.principal.symm_apply_apply,roundDiskReflection_center]
  rfl
lemma reflectedSphere_infty (D : AnalyticReflectionData C) (i : I) :
    D.reflectedSphere i OnePoint.infty=(star (D.principal (D.center i)) : ℂ) := by
  change Complex.conjCLE.toHomeomorph.onePointCongr (D.principal.onePointCongr
    (roundDiskReflection (D.center i) (D.radius i) (D.radius_pos i) OnePoint.infty))=_
  rw [roundDiskReflection_infty]
  rfl
lemma reflectedSphere_coe (D : AnalyticReflectionData C) (i : I) {z : ℂ}
    (hz : z≠D.principal (D.center i)) :
    D.reflectedSphere i (z : Sphere)=(D.reflectedLimit i z : Sphere) := by
  have hi : D.principal.symm z≠D.center i := by
    intro h
    exact hz ((D.principal.apply_symm_apply z).symm.trans (congrArg D.principal h))
  change Complex.conjCLE.toHomeomorph.onePointCongr (D.principal.onePointCongr
    (roundDiskReflection (D.center i) (D.radius i) (D.radius_pos i)
      (D.principal.symm z : Sphere)))=_
  rw [roundDiskReflection_coe (D.center i) (D.radius_pos i) hi]
  rfl
def poleParameter (D : AnalyticReflectionData C) (i : I) : Sphere ≃ₜ Sphere :=
  CannonMobius.inversion.trans (affineSphere 1 (D.principal (D.center i)) one_ne_zero)
lemma poleParameter_infty (D : AnalyticReflectionData C) (i : I) :
    D.poleParameter i OnePoint.infty=(D.principal (D.center i) : Sphere) := by
  change affineSphere 1 _ one_ne_zero (CannonMobius.inversion OnePoint.infty)=_
  rw [show CannonMobius.inversion OnePoint.infty=(0:ℂ) from CannonMobius.inv_infty,affineSphere_coe]
  simp
lemma poleParameter_zero (D : AnalyticReflectionData C) (i : I) :
    D.poleParameter i (0:ℂ)=OnePoint.infty := by
  change affineSphere 1 _ one_ne_zero (CannonMobius.inversion (0:ℂ))=_
  rw [show CannonMobius.inversion (0:ℂ)=OnePoint.infty from CannonMobius.inv_zero]
  rfl
lemma poleParameter_coe (D : AnalyticReflectionData C) (i : I) {z : ℂ} (hz : z≠0) :
    D.poleParameter i (z : Sphere)=(D.principal (D.center i)+z⁻¹ : ℂ) := by
  change affineSphere 1 _ one_ne_zero (CannonMobius.inversion (z : Sphere))=_
  rw [show CannonMobius.inversion (z : Sphere)=(z⁻¹ : ℂ) from CannonMobius.inv_coe hz,
    affineSphere_coe]
  simp [add_comm]
lemma poleNormalized_fixes_infty (D : AnalyticReflectionData C) (i : I) :
    (D.poleParameter i |>.trans (D.reflectedSphere i)) OnePoint.infty=OnePoint.infty := by
  change D.reflectedSphere i (D.poleParameter i OnePoint.infty)=_
  rw [D.poleParameter_infty,D.reflectedSphere_pole]
def poleNormalized (D : AnalyticReflectionData C) (i : I) : ℂ ≃ₜ ℂ :=
  spherePlaneHomeomorph ((D.poleParameter i).trans (D.reflectedSphere i))
    (D.poleNormalized_fixes_infty i)
lemma poleNormalized_zero (D : AnalyticReflectionData C) (i : I) :
    D.poleNormalized i 0=star (D.principal (D.center i)) := by
  apply OnePoint.coe_injective
  rw [show (D.poleNormalized i 0 : Sphere)=D.reflectedSphere i (D.poleParameter i (0:ℂ)) from
    coe_spherePlaneMap _ (D.poleNormalized_fixes_infty i) 0,D.poleParameter_zero,D.reflectedSphere_infty]
lemma poleNormalized_coe (D : AnalyticReflectionData C) (i : I) {z : ℂ} (hz : z≠0) :
    D.poleNormalized i z=D.reflectedLimit i (D.principal (D.center i)+z⁻¹) := by
  apply OnePoint.coe_injective
  rw [show (D.poleNormalized i z : Sphere)=D.reflectedSphere i (D.poleParameter i (z : Sphere)) from
    coe_spherePlaneMap _ (D.poleNormalized_fixes_infty i) z,D.poleParameter_coe i hz,D.reflectedSphere_coe i]
  exact add_ne_left.mpr (inv_ne_zero hz)
end AnalyticReflectionData
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Filter
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma continuousAt_sphereLocalMap {f : Sphere → Sphere} {p : Sphere}
    (hf : ContinuousAt f p) :
    ContinuousAt (sphereLocalMap f p) (chart p p) := by
  have hfc : ContinuousAt f (chartSymm p (chart p p)) := by
    rwa [chartSymm_chart_self]
  have hc : ContinuousAt (fun z => chartTransform (f p) (f (chartSymm p z)))
      (chart p p) :=
    (chartTransform (f p)).continuous.continuousAt.comp
      (hfc.comp (continuous_chartSymm p).continuousAt)
  have hn : chartTransform (f p) (f (chartSymm p (chart p p))) ≠ OnePoint.infty := by
    rw [chartSymm_chart_self]
    exact chartTransform_center_ne_infty _
  have hh := (CannonMobius.continuousAt_coordinate hn).comp_of_eq hc rfl
  change ContinuousAt (fun z => chart (f p) (f (chartSymm p z))) (chart p p)
  simp_rw [chart_eq_coordinate_transform]
  simpa only [Function.comp_def, chart_eq_coordinate_transform] using hh
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Filter Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
def sphereLocalMapRegion (e : Sphere ≃ₜ Sphere) (p : Sphere) : Set ℂ :=
  {z | chartTransform (e p) (e (chartSymm p z)) ≠ OnePoint.infty}
lemma isOpen_sphereLocalMapRegion (e : Sphere ≃ₜ Sphere) (p : Sphere) :
    IsOpen (sphereLocalMapRegion e p) := by
  exact isOpen_compl_singleton.preimage
    ((chartTransform (e p)).continuous.comp (e.continuous.comp (continuous_chartSymm p)))
lemma center_mem_sphereLocalMapRegion (e : Sphere ≃ₜ Sphere) (p : Sphere) :
    chart p p ∈ sphereLocalMapRegion e p := by
  change chartTransform (e p) (e (chartSymm p (chart p p))) ≠ OnePoint.infty
  rw [chartSymm_chart_self]
  exact chartTransform_center_ne_infty _
lemma sphereLocalMap_injOn (e : Sphere ≃ₜ Sphere) (p : Sphere) :
    InjOn (sphereLocalMap e p) (sphereLocalMapRegion e p) := by
  intro z hz w hw heq
  have hz' := chartSymm_chart_of_ne (e p) (e (chartSymm p z)) hz
  have hw' := chartSymm_chart_of_ne (e p) (e (chartSymm p w)) hw
  have hh := congrArg (chartSymm (e p)) heq
  change chartSymm (e p) (chart (e p) (e (chartSymm p z))) =
    chartSymm (e p) (chart (e p) (e (chartSymm p w))) at hh
  rw [hz', hw'] at hh
  have hc := congrArg (chart p) (e.injective hh)
  simpa only [chart_chartSymm] using hc
lemma sphereLocalMap_deriv_ne_zero (e : Sphere ≃ₜ Sphere) (p : Sphere)
    (ha : AnalyticAt ℂ (sphereLocalMap e p) (chart p p)) :
    deriv (sphereLocalMap e p) (chart p p) ≠ 0 := by
  have hd := Complex.analyticAt_iff_eventually_differentiableAt.mp ha
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp hd
  apply holomorphicInjOn_deriv_ne_zero
    (hVo.inter (isOpen_sphereLocalMapRegion e p))
    (fun z hz => (hV hz.1).differentiableWithinAt)
    ((sphereLocalMap_injOn e p).mono inter_subset_right)
    ⟨hpV, center_mem_sphereLocalMapRegion e p⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Filter Set
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma exterior_homeomorph_inversion_analytic (F : ℂ ≃ₜ ℂ)
    (hF : ∀ᶠ z in Bornology.cobounded ℂ, DifferentiableAt ℂ (F : ℂ → ℂ) z) :
    AnalyticAt ℂ (principalInversionGerm F) 0 := by
  have hc := continuousAt_sphereLocalMap
    (f := (F.onePointCongr : Sphere → Sphere)) (p := OnePoint.infty)
    F.onePointCongr.continuous.continuousAt
  rw [sphereLocalMap_onePointCongr_infty, chart_infty_self] at hc
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
  have hn : ∀ᶠ z in Bornology.cobounded ℂ, F z ≠ 0 := by
    rw [Metric.cobounded_eq_cocompact]
    filter_upwards [(isCompact_singleton : IsCompact ({F.symm 0} : Set ℂ)).compl_mem_cocompact]
      with z hz
    intro hzero
    apply hz
    exact F.injective (hzero.trans (F.apply_symm_apply 0).symm)
  have hd := (tendsto_inv₀_nhdsNE_zero (α := ℂ)).eventually (hF.and hn)
  filter_upwards [hd, self_mem_nhdsWithin] with w hw hw0
  have hi : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) w := differentiableAt_inv hw0
  have hcomp := (hw.1.comp w hi).inv hw.2
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
  exact Function.update_of_ne hz _ _
lemma exterior_homeomorph_conformalAt_infty (F : ℂ ≃ₜ ℂ)
    (hF : ∀ᶠ z in Bornology.cobounded ℂ, DifferentiableAt ℂ (F : ℂ → ℂ) z) :
    IsConformalAt F.onePointCongr OnePoint.infty := by
  have ha : AnalyticAt ℂ (sphereLocalMap F.onePointCongr OnePoint.infty)
      (chart OnePoint.infty OnePoint.infty) := by
    rw [sphereLocalMap_onePointCongr_infty, chart_infty_self]
    exact exterior_homeomorph_inversion_analytic F hF
  refine ⟨F.onePointCongr.continuous.continuousAt, _,
    sphereLocalMap_deriv_ne_zero F.onePointCongr OnePoint.infty ha, ?_⟩
  convert (postTransparency := .instances) ha.differentiableAt.hasDerivAt using 1
  rfl
lemma exterior_homeomorph_conformalOn (F : ℂ ≃ₜ ℂ) {K : Set ℂ}
    (hK : IsCompact K) (hF : ∀ z ∉ K, DifferentiableAt ℂ (F : ℂ → ℂ) z) :
    IsConformalOn F.onePointCongr (((↑) : ℂ → Sphere) '' K)ᶜ := by
  have hdiff : DifferentiableOn ℂ (F : ℂ → ℂ) Kᶜ :=
    fun z hz => (hF z hz).differentiableWithinAt
  intro p hp
  cases p using OnePoint.rec with
  | infty =>
    apply exterior_homeomorph_conformalAt_infty F
    rw [Metric.cobounded_eq_cocompact]
    filter_upwards [hK.compl_mem_cocompact] with z hz
    exact hF z hz
  | coe z =>
    have hz : z ∉ K := by
      intro hz
      exact hp (mem_image_of_mem _ hz)
    refine ⟨F.onePointCongr.continuous.continuousAt, deriv F z,
      holomorphicHomeomorph_deriv_ne_zero F hK.isClosed.isOpen_compl hdiff hz, ?_⟩
    have heq : sphereLocalMap F.onePointCongr (z : Sphere) = F := by
      funext w
      simp [sphereLocalMap, Homeomorph.onePointCongr_apply, chart, chartSymm, finiteCoord]
    change HasDerivAt (sphereLocalMap F.onePointCongr (z : Sphere)) (deriv F z)
      (chart (z : Sphere) (z : Sphere))
    rw [heq, chart_coe_self]
    exact (hF z hz).hasDerivAt
lemma exterior_homeomorph_principal_normalization (F : ℂ ≃ₜ ℂ)
    (hF : ∀ᶠ z in Bornology.cobounded ℂ, DifferentiableAt ℂ (F : ℂ → ℂ) z) :
    ∃ (a b : ℂ) (ha : a ≠ 0),
      IsPrincipalNormalized (affineSphere a b ha ∘ F.onePointCongr) := by
  rw [Metric.cobounded_eq_cocompact] at hF
  obtain ⟨K, hK, hKF⟩ := Filter.mem_cocompact.mp hF
  have hU : IsOpen ((((↑) : ℂ → Sphere) '' K)ᶜ) :=
    (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hi : OnePoint.infty ∈ ((((↑) : ℂ → Sphere) '' K)ᶜ) := by simp
  exact principal_normalize_at_infty hU (exterior_homeomorph_conformalOn F hK hKF)
    F.onePointCongr.injective.injOn hi rfl
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma entire_homeomorph_affine (F : ℂ ≃ₜ ℂ) (hF : Differentiable ℂ (F : ℂ → ℂ)) :
    ∃a b : ℂ,a≠0 ∧ ∀z,F z=a*z+b := by
  obtain ⟨a,b,ha,hp⟩ := exterior_homeomorph_principal_normalization F (.of_forall hF)
  have ht := principal_remainder_tendsto_zero hp.2
  have he : Tendsto (fun z => a*F z+b-z) (cocompact ℂ) (𝓝 0) := by
    rw [←Metric.cobounded_eq_cocompact]
    simpa only [comp_apply,Homeomorph.onePointCongr_apply,OnePoint.map_some,affineSphere_coe,finiteCoord_coe] using ht
  have hd : Differentiable ℂ (fun z => a*F z+b-z) := by fun_prop
  have hz (z : ℂ) := hd.apply_eq_of_tendsto_cocompact z he
  refine ⟨a⁻¹,-b/a,inv_ne_zero ha,?_⟩
  intro z
  have hh := hz z
  field_simp
  linear_combination hh
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma poleNormalized_differentiableAt_ne_zero (D : AnalyticReflectionData C) (i : I)
    {z : ℂ} (hz : z≠0) : DifferentiableAt ℂ (D.poleNormalized i : ℂ → ℂ) z := by
  have hp : D.principal (D.center i)+z⁻¹ ∈ ({D.principal (D.center i)}ᶜ : Set ℂ) := by
    exact add_ne_left.mpr (inv_ne_zero hz)
  have hd := ((D.reflectedLimit_holomorphic i _ hp).differentiableAt
    (isOpen_compl_singleton.mem_nhds hp)).comp z
      ((differentiableAt_const (D.principal (D.center i))).add (differentiableAt_inv hz))
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  exact D.poleNormalized_coe i hw
lemma poleNormalized_holomorphic (D : AnalyticReflectionData C) (i : I) :
    Differentiable ℂ (D.poleNormalized i : ℂ → ℂ) := by
  have hzero : AnalyticAt ℂ (D.poleNormalized i : ℂ → ℂ) 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
      (D.poleNormalized i).continuous.continuousAt
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact D.poleNormalized_differentiableAt_ne_zero i hz
  intro z
  by_cases hz : z=0
  · subst z
    exact hzero.differentiableAt
  · exact D.poleNormalized_differentiableAt_ne_zero i hz
lemma reflectedLimit_fractional_linear (D : AnalyticReflectionData C) (i : I) :
    ∃A : ℂ,A≠0 ∧ ∀z : ℂ,z≠D.principal (D.center i) →
      D.reflectedLimit i z=star (D.principal (D.center i))+A/(z-D.principal (D.center i)) := by
  obtain ⟨A,b,hA,hf⟩ := entire_homeomorph_affine (D.poleNormalized i)
    (D.poleNormalized_holomorphic i)
  have hb : b=star (D.principal (D.center i)) := by
    have h := hf 0
    simpa only [mul_zero,zero_add,D.poleNormalized_zero i] using h.symm
  refine ⟨A,hA,?_⟩
  intro z hz
  have hw : (z-D.principal (D.center i))⁻¹≠0 := inv_ne_zero (sub_ne_zero.mpr hz)
  have h := D.poleNormalized_coe i hw
  rw [inv_inv,add_sub_cancel] at h
  rw [←h,hf,hb,div_eq_mul_inv,add_comm]
end AnalyticReflectionData
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
noncomputable section
namespace S_arxiv_2603_15098
lemma fractional_fixed_iff {a A z : ℂ} (hz : z≠a) :
    star a+A/(z-a)=star z ↔ A=((‖z-a‖^2 : ℝ) : ℂ) := by
  have hn : z-a≠0 := sub_ne_zero.mpr hz
  have hm : star (z-a)*(z-a)=((‖z-a‖^2 : ℝ) : ℂ) := by
    convert (postTransparency := .instances) Complex.conj_mul' (z-a) using 1
    · rfl
    · rw [Complex.ofReal_pow]
  constructor
  · intro h
    have hd : A/(z-a)=star (z-a) := by rw [star_sub]; linear_combination h
    exact ((div_eq_iff hn).mp hd).trans hm
  · intro h
    have hd : A/(z-a)=star (z-a) := (div_eq_iff hn).mpr (h.trans hm.symm)
    rw [hd,star_sub]
    ring
lemma roundReflectionPlane_fixed_iff {c z : ℂ} {r : ℝ} (hr : 0<r) (hz : z≠c) :
    roundReflectionPlane c r z=z ↔ z∈sphere c r := by
  have hn : star (z-c)≠0 := star_ne_zero.mpr (sub_ne_zero.mpr hz)
  have hm : (z-c)*star (z-c)=((‖z-c‖^2 : ℝ) : ℂ) := by
    convert (postTransparency := .instances) Complex.mul_conj' (z-c) using 1
    · rfl
    · rw [Complex.ofReal_pow]
  rw [roundReflectionPlane,mem_sphere,dist_eq_norm]
  constructor
  · intro h
    have hd : (r:ℂ)^2/star (z-c)=z-c := by linear_combination h
    have hs : (r:ℂ)^2=((‖z-c‖^2 : ℝ) : ℂ) := ((div_eq_iff hn).mp hd).trans hm
    have hs' : r^2=‖z-c‖^2 := by exact_mod_cast hs
    nlinarith [norm_nonneg (z-c)]
  · intro h
    have hd : (r:ℂ)^2/star (z-c)=z-c := by
      apply (div_eq_iff hn).mpr
      rw [hm,h]
      simp
    rw [hd,add_sub_cancel]
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma reflectedLimit_fixed_iff (D : AnalyticReflectionData C) (i : I) {z : ℂ}
    (hz : z≠D.principal (D.center i)) :
    D.reflectedLimit i z=star z ↔ D.principal.symm z∈sphere (D.center i) (D.radius i) := by
  have hi : D.principal.symm z≠D.center i := by
    intro h
    exact hz ((D.principal.apply_symm_apply z).symm.trans (congrArg D.principal h))
  rw [←roundReflectionPlane_fixed_iff (D.radius_pos i) hi]
  constructor
  · intro h
    have hh : D.principal (roundReflectionPlane (D.center i) (D.radius i)
        (D.principal.symm z))=z := star_injective h
    exact D.principal.injective (hh.trans (D.principal.apply_symm_apply z).symm)
  · intro h
    change star (D.principal (roundReflectionPlane (D.center i) (D.radius i)
      (D.principal.symm z)))=star z
    rw [h,D.principal.apply_symm_apply]
set_option maxHeartbeats 480000 in
lemma exists_round_boundary_image (D : AnalyticReflectionData C) (i : I) :
    ∃s : ℝ,0<s ∧ D.principal '' sphere (D.center i) (D.radius i)=
      sphere (D.principal (D.center i)) s := by
  obtain ⟨A,_hA,hform⟩ := D.reflectedLimit_fractional_linear i
  let w : ℂ := D.center i+(D.radius i : ℂ)
  have hw : w∈sphere (D.center i) (D.radius i) := by
    simp only [mem_sphere,dist_eq_norm,w,add_sub_cancel_left,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (D.radius_pos i)]
  have hwc : w≠D.center i := by
    intro h
    have h0 : (D.radius i : ℂ)=0 := add_left_cancel (h.trans (add_zero (D.center i)).symm)
    exact (D.radius_pos i).ne' (Complex.ofReal_eq_zero.mp h0)
  let s : ℝ := ‖D.principal w-D.principal (D.center i)‖
  have hs : 0<s := norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun h => hwc (D.principal.injective h)))
  have he : A=((s^2 : ℝ) : ℂ) := by
    apply (fractional_fixed_iff (fun h => hwc (D.principal.injective h))).mp
    rw [←hform _ (fun h => hwc (D.principal.injective h))]
    apply (D.reflectedLimit_fixed_iff i (fun h => hwc (D.principal.injective h))).mpr
    simpa only [D.principal.symm_apply_apply] using hw
  refine ⟨s,hs,?_⟩
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    have huc : u≠D.center i := by
      intro h
      subst u
      have h0 : (0:ℝ)=D.radius i := by simpa only [mem_sphere,dist_self] using hu
      exact (D.radius_pos i).ne' h0.symm
    have hn : D.principal u≠D.principal (D.center i) := fun h => huc (D.principal.injective h)
    have hf := (D.reflectedLimit_fixed_iff i hn).mpr
      (by simpa only [D.principal.symm_apply_apply] using hu)
    rw [hform _ hn] at hf
    have he' := (fractional_fixed_iff hn).mp hf
    have hsq : s^2=‖D.principal u-D.principal (D.center i)‖^2 := by
      exact_mod_cast he.symm.trans he'
    rw [mem_sphere,dist_eq_norm]
    nlinarith [norm_nonneg (D.principal u-D.principal (D.center i))]
  · intro hz
    have hn : z≠D.principal (D.center i) := by
      intro h
      subst z
      have h0 : (0:ℝ)=s := by simpa only [mem_sphere,dist_self] using hz
      linarith
    have hz' : ‖z-D.principal (D.center i)‖=s := by simpa only [mem_sphere,dist_eq_norm] using hz
    have hf : D.reflectedLimit i z=star z := by
      rw [hform _ hn]
      apply (fractional_fixed_iff hn).mpr
      rw [hz',he]
    exact ⟨D.principal.symm z,(D.reflectedLimit_fixed_iff i hn).mp hf,
      D.principal.apply_symm_apply z⟩
end AnalyticReflectionData
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
noncomputable section
namespace S_arxiv_2603_15098
lemma homeomorph_image_closedBall_of_sphere (F : ℂ ≃ₜ ℂ) {c a : ℂ} {r s : ℝ}
    (hr : 0<r) (hs : 0<s) (hf : F '' sphere c r=sphere a s) :
    F '' closedBall c r=closedBall a s := by
  have hb : F '' ball c r=ball a s := by
    rw [←roundJordanAt_interior a s hs]
    apply open_eq_jordanInterior_of_frontier _ (F.isOpenMap _ isOpen_ball)
      (((isCompact_closedBall c r).image F.continuous).isBounded.subset
        (image_mono ball_subset_closedBall))
      ((nonempty_ball.mpr hr).image F)
    rw [←F.image_frontier,frontier_ball _ hr.ne',hf,roundJordanAt_interior,
        frontier_ball _ hs.ne']
  rw [←closure_ball c hr.ne',F.image_closure,hb,closure_ball a hs.ne']
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma exists_round_cap_images (D : AnalyticReflectionData C) :
    ∃s : I → ℝ,(∀i,0<s i) ∧ ∀i,
      (D.comparison.trans D.principal) '' closure (jordanInterior (C.hole i))=
        closedBall (D.principal (D.center i)) (s i) := by
  choose s hs he using D.exists_round_boundary_image
  refine ⟨s,hs,?_⟩
  intro i
  change (D.principal ∘ D.comparison) '' closure (jordanInterior (C.hole i))=_
  rw [image_comp,D.cap_image]
  exact homeomorph_image_closedBall_of_sphere D.principal (D.radius_pos i) (hs i) (he i)
end AnalyticReflectionData
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
lemma PrincipalSmoothApproximation.exists_strong_beltrami_residual
    {g : PlaneL2} {k R : ℝ} (S : PrincipalSmoothApproximation g k R)
    (μ : ℂ → ℂ) (hμ : MemLp μ 2 volume) (hk : 0≤k)
    (hb : ∀ᵐz ∂volume,‖μ z‖≤k)
    (he : ∀ᵐz ∂volume,g z=μ z*(1+beurling g z)) :
    ∃e : ℕ → PlaneL2,Tendsto e atTop (𝓝 0) ∧
      ∀n,∀ᵐz ∂volume,e n z=partialBar (S.map n) z-μ z*partialZ (S.map n) z := by
  let M := multiplier μ hμ.aestronglyMeasurable hk hb
  let a (n : ℕ) := (S.density n).toLp 2 (μ:=volume)
  let e (n : ℕ) := a n-M (beurling (a n))-hμ.toLp μ
  have ha : Tendsto a atTop (𝓝 g) := S.strong_density
  have hB : Tendsto (fun n => beurling (a n)) atTop (𝓝 (beurling g)) :=
    (beurling.continuous.tendsto g).comp ha
  have hM : Tendsto (fun n => M (beurling (a n))) atTop (𝓝 (M (beurling g))) :=
    (M.continuous.tendsto (beurling g)).comp hB
  have hzero : g-M (beurling g)-hμ.toLp μ=0 := by
    rw [density_operator_equation hμ hk hb g he,sub_self]
  refine ⟨e,?_,?_⟩
  · simpa only [hzero] using (ha.sub hM).sub_const (hμ.toLp μ)
  · intro n
    filter_upwards [Lp.coeFn_sub (a n-M (beurling (a n))) (hμ.toLp μ),
      Lp.coeFn_sub (a n) (M (beurling (a n))),
      multiplier_ae μ hμ.aestronglyMeasurable hk hb (beurling (a n)),
      (S.density n).coeFn_toLp 2 volume,hμ.coeFn_toLp,
      (schwartz_smoothL2 (S.density n)).beurling.representative_ae] with z he' hs hm hd hmu hB'
    change e n z=_
    change beurling (a n) z=smoothBeurling (S.density n) z at hB'
    change M (beurling (a n)) z=μ z*beurling (a n) z at hm
    change a n z=S.density n z at hd
    simp only [Pi.sub_apply] at he' hs
    dsimp only [e]
    rw [he',hs,hm,hd,hmu,hB',(S.partials n z).1,(S.partials n z).2]
    ring
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami
set_option maxHeartbeats 480000 in
lemma exists_strong_weighted_pullback (P : ℂ ≃ₜ ℂ)
    (hP : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hPi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    {K : ℝ} (hK : 0≤K)
    (hD : ∀z,‖fderiv ℝ (P : ℂ → ℂ) z‖^2≤K*|(fderiv ℝ (P : ℂ → ℂ) z).det|)
    (e : ℕ → PlaneL2) (he : Tendsto e atTop (𝓝 0)) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧
      ∀n,∀ᵐz ∂volume,q n z=e n (P z)*star (partialZ P z) := by
  let f (n : ℕ) (z : ℂ) := e n (P z)*star (partialZ P z)
  have hh (n : ℕ) := smooth_weighted_L2_pullback P hP hPi hK hD (Lp.memLp (e n)) MeasurableSet.univ
  have hf (n : ℕ) : MemLp (f n) 2 volume := by simpa only [Measure.restrict_univ] using (hh n).1
  let q (n : ℕ) := (hf n).toLp (f n)
  have hb (n : ℕ) : ‖q n‖≤(K+1)*‖e n‖ := by
    have hi := (hh n).2
    have hq : (∫z,‖f n z‖^2)=‖q n‖^2 := by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hf n).coeFn_toLp] with z hz
      rw [hz,real_inner_self_eq_norm_sq]
    have heq : (∫z,‖e n z‖^2)=‖e n‖^2 := by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      exact integral_congr_ae (.of_forall fun z => (real_inner_self_eq_norm_sq (e n z)).symm)
    have his : ‖q n‖^2≤K*‖e n‖^2 := by
      change (∫z in Set.univ,‖f n z‖^2)≤K*(∫z in P '' Set.univ,‖e n z‖^2) at hi
      simpa only [image_univ,P.surjective.range_eq,Measure.restrict_univ,hq,heq] using hi
    have hk : K≤(K+1)^2 := by nlinarith [sq_nonneg K]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp
    rw [mul_pow]
    exact his.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  refine ⟨q,?_,fun n => (hf n).coeFn_toLp⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  simpa only [norm_zero,mul_zero] using (he.norm.const_mul (K+1))
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami FiniteTransfer
local instance : MetricSpace Sphere := sphereMetric
local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
def straighteningApproximation (D : AnalyticReflectionData C) (n : ℕ) : ℂ → ℂ :=
  (D.approximation.map (D.limitData.index n)) ∘ D.comparison
set_option maxHeartbeats 480000 in
lemma exists_straightening_residual (D : AnalyticReflectionData C) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧
      ∀n,∀ᵐ(z : ℂ) ∂volume,(z : Sphere)∈C.region →
        partialBar (D.straighteningApproximation n) z=q n z := by
  let μ := fun z : ℂ => D.extension (z : Sphere)
  have hμ : MemLp μ 2 volume := compact_coefficient_memLp
    ((D.extension_measurable.comp OnePoint.continuous_coe.measurable).aestronglyMeasurable)
    (isCompact_closedBall 0 D.supportRadius) D.bound_nonneg
    (fun z => D.extension_bound (z : Sphere)) (fun z hz => D.extension_zero z
      (le_of_lt (by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hz)))
  obtain ⟨e,he,her⟩ := D.approximation.exists_strong_beltrami_residual μ hμ D.bound_nonneg
    (.of_forall fun z => D.extension_bound (z : Sphere)) D.density_equation
  let P := D.comparison
  let K := (1+D.bound)/(1-D.bound)
  have hK : 0≤K := div_nonneg (by linarith [D.bound_nonneg]) (by linarith [D.bound_lt_one])
  have hdist := (smooth_beltrami_two_sided_distortion P.symm D.comparison_inverse_smooth
    D.comparison_smooth D.baseCoefficient D.bound_nonneg D.bound_lt_one D.base_bound D.base_equation).2
  obtain ⟨q,hq,hqr⟩ := exists_strong_weighted_pullback P D.comparison_smooth D.comparison_inverse_smooth
    hK hdist e he
  have hPq := differentiable_homeomorph_quasiMeasurePreserving P
    (D.comparison_inverse_smooth.differentiable (by simp))
  refine ⟨q ∘ D.limitData.index,hq.comp D.limitData.index_strict.tendsto_atTop,?_⟩
  intro n
  let j := D.limitData.index n
  filter_upwards [hqr j,hPq.ae (her j)] with z hqz hez hz
  have hbase : D.extension (P z : Sphere)=D.baseCoefficient (P z) :=
    D.extension_base (mem_image_of_mem D.comparison.onePointCongr hz)
  change partialBar (D.approximation.map j ∘ P) z=q j z
  rw [smooth_beltrami_pullback_cancellation P D.comparison_smooth D.comparison_inverse_smooth
    D.baseCoefficient D.base_equation (D.approximation.smooth j |>.differentiable (by simp) (P z))]
  rw [hqz,hez]
  change (partialBar (D.approximation.map j) (P z)-D.baseCoefficient (P z)*
      partialZ (D.approximation.map j) (P z))*star (partialZ P z)=
    (partialBar (D.approximation.map j) (P z)-D.extension (P z : Sphere)*
      partialZ (D.approximation.map j) (P z))*star (partialZ P z)
  rw [hbase]
end AnalyticReflectionData
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open CannonBeltrami FiniteTransfer
local instance : MetricSpace Sphere := sphereMetric
local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma straighteningApproximation_tendsto (D : AnalyticReflectionData C) :
    TendstoLocallyUniformly D.straighteningApproximation (D.principal ∘ D.comparison) atTop := by
  have h := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp D.limitData.forward
  exact h.comp D.comparison D.comparison.continuous
lemma straightening_holomorphic [Fact PlanarSchoenflies] (D : AnalyticReflectionData C) :
    DifferentiableOn ℂ (D.principal ∘ D.comparison) ((↑) ⁻¹' C.region) := by
  obtain ⟨q,hq,he⟩ := D.exists_straightening_residual
  apply differentiableOn_of_vanishing_rectangle_errors
    (C.region_open.preimage OnePoint.continuous_coe)
    (fun n => ((D.approximation.smooth _).comp D.comparison_smooth).of_le (by simp))
    D.straighteningApproximation_tendsto
  intro z w hzw
  have hi := tendsto_doubleIntervalIntegral_L2 hq z.re w.re z.im w.im
  apply hi.congr'
  apply Eventually.of_forall
  intro n
  apply (doubleIntervalIntegral_congr_ae z w ?_).symm
  filter_upwards [he n] with p hp hpR
  exact hp (hzw hpR)
end AnalyticReflectionData
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function Metric
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
include schFact in
set_option maxHeartbeats 480000 in
lemma exists_analytic_finite_uniformization {I : Type*} [Finite I]
    (C : FiniteJordanConfiguration I) (ha : ∀i,IsAnalyticJordanCap (C.hole i)) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f C.region V := by
  obtain ⟨D⟩ := exists_analytic_reflection_data C ha
  obtain ⟨s,hs,hcaps⟩ := D.exists_round_cap_images
  let H : ℂ ≃ₜ ℂ := D.comparison.trans D.principal
  let V : Set Sphere := H.onePointCongr '' C.region
  let K : Set ℂ := ⋃i,closure (jordanInterior (C.hole i))
  have hK : IsCompact K := isCompact_iUnion fun i => isCompact_closure_jordanInterior (C.hole i)
  have hr : C.region=(((↑) : ℂ → Sphere) '' K)ᶜ := by
    change (⋃i,((↑) : ℂ → Sphere) '' closure (jordanInterior (C.hole i)))ᶜ=_
    rw [image_iUnion]
  have hconf : IsConformalOn H.onePointCongr C.region := by
    rw [hr]
    apply exterior_homeomorph_conformalOn H hK
    intro z hz
    have hp : (z : Sphere)∈C.region := by
      rw [hr]
      simpa only [mem_compl_iff,OnePoint.coe_injective.mem_set_image] using hz
    exact (D.straightening_holomorphic z hp).differentiableAt
      ((C.region_open.preimage OnePoint.continuous_coe).mem_nhds hp)
  have hcomp : Vᶜ=⋃i,((↑) : ℂ → Sphere) '' closedBall (D.principal (D.center i)) (s i) := by
    have hh := rounding_spherical_exterior_image C H (fun i => D.principal (D.center i)) s hcaps
    change (H.onePointCongr '' C.region)ᶜ=_
    rw [hh,compl_compl]
  have hdisj := rounding_round_disks_disjoint C H (fun i => D.principal (D.center i)) s hcaps
  have hV : IsCircleDomain V := by
    refine ⟨H.onePointCongr.isOpenMap _ C.region_open,
      C.region_connected.image _ H.onePointCongr.continuous.continuousOn,?_⟩
    intro p hp
    have hp' := hp
    rw [hcomp] at hp'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp'
    right
    rw [hcomp,connectedComponentIn_finite_disjoint_closed
      (fun i => ((↑) : ℂ → Sphere) '' closedBall (D.principal (D.center i)) (s i))
      (fun i => ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed)
      (fun i => (convex_closedBall (D.principal (D.center i)) (s i)).isPreconnected.image _
        OnePoint.continuous_coe.continuousOn) hdisj hi]
    exact isRoundClosedDisk_coe_closedBall _ (hs i)
  exact ⟨V,H.onePointCongr,hV,isConformalEquivalence_of_injOn hconf C.region_open
    H.onePointCongr.injective.injOn⟩
end S_arxiv_2603_15098
end
end OMA
end
section
namespace OMA
open Set Function Metric Filter
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098.FiniteJordanConfiguration
def cyclicSchedule (m : ℕ) (n : ℕ) : Fin (m+1) := ⟨n%(m+1),Nat.mod_lt _ (by omega)⟩
end S_arxiv_2603_15098.FiniteJordanConfiguration
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
namespace FiniteJordanConfiguration
include schFact in
lemma cyclic_iterate_analytic {m : ℕ} (C : FiniteJordanConfiguration (Fin (m+1)))
    {n : ℕ} (hn : m+1≤n) (i : Fin (m+1)) :
    IsAnalyticJordanCap ((iterate C (cyclicSchedule m) n).hole i) := by
  apply iterate_analytic_of_visited
  refine ⟨i.val,lt_of_lt_of_le i.isLt hn,?_⟩
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I} {j : I}
end FiniteJordanConfiguration
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer FiniteJordanConfiguration
include schFact in
lemma exists_fin_jordan_uniformization (n : ℕ) (C : FiniteJordanConfiguration (Fin n)) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f C.region V := by
  cases n with
  | zero =>
    have he : C.region=univ := by
      change (⋃i : Fin 0,closedTerminalCap (C.hole i))ᶜ=univ
      simp
    rw [he]
    exact circleDomainModel_univ
  | succ m =>
    obtain ⟨V,f,hV,hf⟩ := exists_analytic_finite_uniformization
      (iterate C (cyclicSchedule m) (m+1)) (cyclic_iterate_analytic C le_rfl)
    exact ⟨V,f ∘ cumulativeMap C (cyclicSchedule m) (m+1),hV,
      (cumulativeMap_conformal C (cyclicSchedule m) (m+1)).trans hf⟩
include schFact in
lemma exists_finite_jordan_uniformization {I : Type*} [Finite I]
    (C : FiniteJordanConfiguration I) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f C.region V := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let C' : FiniteJordanConfiguration (Fin (Fintype.card I)) :=
    ⟨fun i => C.hole (e.symm i),fun i j hij => C.disjoint (e.symm.injective.ne hij)⟩
  have hreg : C'.region=C.region := by
    have hu : (⋃i,closedTerminalCap (C'.hole i))=⋃i,closedTerminalCap (C.hole i) := by
      ext p
      constructor
      · intro hp
        obtain ⟨i,hi⟩ := mem_iUnion.mp hp
        exact mem_iUnion.mpr ⟨e.symm i,hi⟩
      · intro hp
        obtain ⟨i,hi⟩ := mem_iUnion.mp hp
        apply mem_iUnion.mpr
        refine ⟨e i,?_⟩
        simpa only [C',e.symm_apply_apply] using hi
    exact congrArg compl hu
  obtain ⟨V,f,hV,hf⟩ := exists_fin_jordan_uniformization (Fintype.card I) C'
  exact ⟨V,f,hV,hreg ▸ hf⟩
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
lemma spherePlaneHomeomorph_onePointCongr (e : Sphere ≃ₜ Sphere)
    (he : e OnePoint.infty=OnePoint.infty) :
    (spherePlaneHomeomorph e he).onePointCongr=e := by
  ext p
  cases p using OnePoint.rec with
  | infty => exact he.symm
  | coe z => exact coe_spherePlaneMap e he z
lemma trans_closed_jordan_image (H P : ℂ ≃ₜ ℂ) :
    closure (jordanInterior (H.trans P))=P '' closure (jordanInterior H) := by
  change closure ((P ∘ H) '' _) = P '' closure (H '' _)
  rw [image_comp,P.image_closure]
include schFact in
lemma exists_finite_jordan_image_uniformization {I : Type*} [Finite I]
    (C : FiniteJordanConfiguration I) (e : Sphere ≃ₜ Sphere) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f (e '' C.region) V := by
  let N : Sphere ≃ₜ Sphere := pointToInfinity (e OnePoint.infty)
  let E : Sphere ≃ₜ Sphere := e.trans N
  have hE : E OnePoint.infty=OnePoint.infty := by
    exact pointToInfinity_apply_self (e OnePoint.infty)
  let P : ℂ ≃ₜ ℂ := spherePlaneHomeomorph E hE
  have hP : P.onePointCongr=E := spherePlaneHomeomorph_onePointCongr E hE
  let C' : FiniteJordanConfiguration I := {
    hole := fun i => (C.hole i).trans P
    disjoint := by
      intro i j hij
      change Disjoint (closure (jordanInterior ((C.hole i).trans P)))
        (closure (jordanInterior ((C.hole j).trans P)))
      rw [trans_closed_jordan_image,trans_closed_jordan_image]
      exact (C.disjoint hij).image P.injective.injOn (subset_univ _) (subset_univ _) }
  have hcap (i : I) : E '' closedTerminalCap (C.hole i)=closedTerminalCap (C'.hole i) := by
    rw [←hP,closedTerminalCap,CannonSphereReflection.onePoint_image]
    change ((↑) : ℂ → Sphere) '' (P '' closure (jordanInterior (C.hole i)))=_
    rw [←trans_closed_jordan_image]
    rfl
  have hreg : C'.region=E '' C.region := by
    change (⋃i,closedTerminalCap (C'.hole i))ᶜ=E '' (⋃i,closedTerminalCap (C.hole i))ᶜ
    rw [E.image_compl,image_iUnion]
    simp_rw [hcap]
  have hreg' : C'.region=N '' (e '' C.region) := by
    rw [hreg,image_image]
    rfl
  obtain ⟨V,f,hV,hf⟩ := exists_finite_jordan_uniformization C'
  rw [hreg'] at hf
  exact ⟨V,f ∘ N,hV,(isConformalEquivalence_pointToInfinity (e OnePoint.infty)
    (e '' C.region)).trans hf⟩
end S_arxiv_2603_15098
end
end OMA
end
section
variable [schFact : Fact OMA.S_arxiv_2603_15098.PlanarSchoenflies]
namespace OMA
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
include schFact in
theorem finiteJordanModelUniformization : FiniteJordanModelUniformization := by
  intro n H hd e
  exact exists_finite_jordan_image_uniformization ⟨H,hd⟩ e
end S_arxiv_2603_15098
end
end OMA
end
end
open OMA.S_arxiv_2603_15098 in
theorem OMA.solution : OMA.R_arxiv_2603_15098_R2.H3 := by
  intro h
  let : Fact PlanarSchoenflies := ⟨h⟩
  exact finiteJordanModelUniformization
