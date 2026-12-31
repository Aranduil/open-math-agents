import OMAStatements.S_mo_433914
import Mathlib

open Bundle Manifold Set
open scoped ContDiff Manifold
open OMA.S_mo_433914

namespace Symmetry
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M]

def dims (g : SmoothMetric n M) : Set ℕ := { d | AdmitsIsometryAction.{u, u} g d }

theorem realized {g : SmoothMetric n M} (h : 0 < symmetryDimension g) :
    AdmitsIsometryAction.{u,u} g (symmetryDimension g) := by
  change 0 < sSup (dims g) at h
  change sSup (dims g) ∈ dims g
  have hb : BddAbove (dims g) := by
    by_contra hn
    rw [Nat.sSup_of_not_bddAbove hn] at h
    exact lt_irrefl _ h
  apply Nat.sSup_mem
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, csSup_empty] at h
    exact lt_irrefl _ h
  · exact hb

open Filter
open scoped Topology
noncomputable section
-- 用轨道映射的微分检测忠实性。对切丛上的有限多个点应用这一结论，得到作用维数的统一上界。
section Orbit
variable {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
    [ChartedSpace (Coordinates d) G] [LieGroup (𝓡 d) ∞ G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N]

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
theorem orbit_constant {f : G → N} (hf : MDifferentiable (𝓡 d) J f)
    (heq : ∀ a : G, ∃ T : N → N, MDifferentiable J J T ∧
      f ∘ (a * ·) = T ∘ f)
    {v : GroupLieAlgebra (𝓡 d) G} (hv : mfderiv (𝓡 d) J f 1 v = 0)
    {γ : ℝ → G} {a b : ℝ} (ht₀ : 0 ∈ Ioo a b)
    (hc : IsMIntegralCurveOn γ (mulInvariantVectorField v) (Ioo a b)) (h0 : γ 0 = 1) :
    EqOn (f ∘ γ) (fun _ => f 1) (Ioo a b) := by
  have hd (a : G) : mfderiv (𝓡 d) J f a (mulInvariantVectorField v a) = 0 := by
    obtain ⟨T, hT, ha⟩ := heq a
    have hl : MDifferentiable (𝓡 d) (𝓡 d) (a * ·) :=
      (contMDiff_const.mul contMDiff_id : ContMDiff (𝓡 d) (𝓡 d) ∞ _).mdifferentiable (by simp)
    have h := mfderiv_comp (1 : G) (hf (a * 1)) (hl 1)
    rw [mfderiv_congr ha, mfderiv_comp 1 (hT _) (hf _)] at h
    have he := DFunLike.congr_fun h.symm v
    change mfderiv (𝓡 d) J f (a * 1) (mfderiv (𝓡 d) (𝓡 d) (a * ·) 1 v) =
      mfderiv J J T (f 1) (mfderiv (𝓡 d) J f 1 v) at he
    rw [hv, map_zero] at he
    unfold mulInvariantVectorField
    rw [mfderiv_congr_point (f := f) (mul_one a)] at he
    exact he
  let z : (x : N) → TangentSpace J x := fun _ => 0
  have hz : ContMDiff J J.tangent 1 (fun x => (⟨x, z x⟩ : TangentBundle J N)) :=
    contMDiff_zeroSection ℝ _
  have h1 : IsMIntegralCurveOn (f ∘ γ) z (Ioo a b) := by
    intro t ht'
    have ht := (hc t ht').hasMFDerivAt (isOpen_Ioo.mem_nhds ht')
    apply HasMFDerivAt.hasMFDerivWithinAt
    apply ((hf (γ t)).hasMFDerivAt.comp t ht).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro r
    change ℝ at r
    change mfderiv (𝓡 d) J f (γ t) (r • mulInvariantVectorField v (γ t)) =
      r • (0 : TangentSpace J (f (γ t)))
    rw [map_smul,hd]
  have h2 : IsMIntegralCurveOn (fun _ : ℝ => f 1) z (Ioo a b) := by
    intro t _
    apply HasMFDerivAt.hasMFDerivWithinAt
    apply (hasMFDerivAt_const _ _).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro r
    simp [z]
    rfl
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht₀ hz h1 h2 (by simp [h0])

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
theorem orbit_inj {ι : Type*} (f : ι → G → N)
    (hf : ∀ i, MDifferentiable (𝓡 d) J (f i))
    (heq : ∀ i (a : G), ∃ T : N → N, MDifferentiable J J T ∧
      f i ∘ (a * ·) = T ∘ f i)
    (hstab : ∀ a : G, (∀ i, f i a = f i 1) → a = 1) :
    ∀ v : Coordinates d, (∀ i, mfderiv (𝓡 d) J (f i) 1 v = 0) → v = 0 := by
    intro v hv
    let w : GroupLieAlgebra (𝓡 d) G := v
    let _ : LieGroup (𝓡 d) (minSmoothness ℝ 3) G := by
      rw [minSmoothness_of_isRCLikeNormedField]
      infer_instance
    have hw : ContMDiff (𝓡 d) (𝓡 d).tangent 1
        (fun x ↦ (⟨x, mulInvariantVectorField w x⟩ : TangentBundle (𝓡 d) G)) :=
      (contMDiff_mulInvariantVectorField w).of_le (le_trans (by norm_num : (1 : WithTop ℕ∞) ≤ 2) le_minSmoothness)
    obtain ⟨γ,h0,hc⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (0 : ℝ)
      (x₀ := (1 : G)) hw.contMDiffAt
    obtain ⟨r,hr,hr'⟩ := isMIntegralCurveAt_iff'.mp hc
    have ht₀ := Metric.mem_ball_self (x := (0 : ℝ)) hr
    rw [Real.ball_eq_Ioo] at ht₀ hr'
    have ha (i : ι) := orbit_constant (hf i) (heq i) (v := w) (hv i) ht₀ hr' h0
    have hg : γ =ᶠ[𝓝 (0 : ℝ)] (fun _ => 1) :=
      by
        filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
        exact
        hstab _ fun i => ha i ht
    have he := hc.hasMFDerivAt.mfderiv
    rw [hg.mfderiv_eq, mfderiv_const] at he
    have h1 := DFunLike.congr_fun he.symm (1 : ℝ)
    have ha1 : (fun y : G => 1 * y) = id := funext one_mul
    change (1 : ℝ) • mulInvariantVectorField w (γ 0) = 0 at h1
    have h2 : ∀ a : G, a = 1 → (mulInvariantVectorField w a : Coordinates d) = v := by
      rintro a rfl
      unfold mulInvariantVectorField
      rw [mfderiv_congr ha1, mfderiv_id]
      rfl
    rw [one_smul] at h1
    exact (h2 _ h0).symm.trans h1

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
theorem orbit_finrank [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (f : ι → G → N)
    (hf : ∀ i, MDifferentiable (𝓡 d) J (f i))
    (heq : ∀ i (a : G), ∃ T : N → N, MDifferentiable J J T ∧
      f i ∘ (a * ·) = T ∘ f i)
    (hstab : ∀ a : G, (∀ i, f i a = f i 1) → a = 1) :
    d ≤ Fintype.card ι * Module.finrank ℝ E := by
  let L : Coordinates d →ₗ[ℝ] (ι → E) :=
    LinearMap.pi fun i => (mfderiv (𝓡 d) J (f i) 1).toLinearMap
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    exact orbit_inj f hf heq hstab v (fun i => congrFun hv i)
  simpa [Coordinates, Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hinj
end Orbit

section Action
variable {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
    [ChartedSpace (Coordinates d) G] [LieGroup (𝓡 d) ∞ G] [MulAction G M]
    (ha : ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 n) ∞ (fun p : G × M => p.1 • p.2))

set_option maxHeartbeats 800000 in
abbrev TM (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Coordinates n) M] :=
  TangentBundle (𝓡 n) M

set_option maxHeartbeats 800000 in
def lift (a : G) : TM n M → TM n M :=
  tangentMap (𝓡 n) (𝓡 n) (fun x : M => a • x)

omit [IsManifold (𝓡 n) ∞ M] [TopologicalSpace G] in
set_option maxHeartbeats 800000 in
@[simp] theorem lift_one (v : TM n M) : lift (1 : G) v = v := by
  unfold lift
  rw [show (fun x : M => (1 : G) • x) = id from funext (one_smul G)]
  simp [tangentMap, mfderiv_id]

include ha

omit [IsManifold (𝓡 n) ∞ M] [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 800000 in
theorem smooth_smul (a : G) : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun x : M => a • x) :=
  ha.comp (contMDiff_const.prodMk contMDiff_id)

omit [IsManifold (𝓡 n) ∞ M] [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 800000 in
theorem lift_mul (a b : G) (v : TM n M) : lift (a * b) v = lift a (lift b v) := by
  unfold lift
  rw [show (fun x : M => (a * b) • x) = (fun x : M => a • x) ∘ (fun x => b • x)
      from funext (mul_smul a b), tangentMap_comp
        ((smooth_smul ha a).mdifferentiable (by simp))
        ((smooth_smul ha b).mdifferentiable (by simp))]
  rfl

set_option maxHeartbeats 800000 in
theorem smooth_lift (v : TM n M) :
    ContMDiff (𝓡 d) (𝓡 n).tangent ∞ (fun a : G => lift a v) := by
  let z : G → TM d G := fun a => ⟨a,0⟩
  have hz : ContMDiff (𝓡 d) (𝓡 d).tangent ∞ z := contMDiff_zeroSection ℝ _
  have hv : ContMDiff (𝓡 d) (𝓡 n).tangent ∞ (fun _ : G => v) := contMDiff_const
  have H := (ha.contMDiff_tangentMap (m := ∞) (by simp)).comp
    (contMDiff_equivTangentBundleProd_symm.comp (hz.prodMk hv))
  have hfun : (fun a : G => lift a v) = tangentMap ((𝓡 d).prod (𝓡 n)) (𝓡 n)
      (fun p : G × M => p.1 • p.2) ∘ (equivTangentBundleProd (𝓡 d) G (𝓡 n) M).symm ∘
        (fun a : G => (z a,v)) := by
    funext a
    let ins : M → G × M := fun x => (a,x)
    have hi : MDifferentiable (𝓡 n) ((𝓡 d).prod (𝓡 n)) ins :=
      mdifferentiable_const.prodMk mdifferentiable_id
    have h := tangentMap_comp_at v (ha.mdifferentiableAt (x := ins v.1) (by simp)) (hi _)
    unfold ins at h
    rw [tangentMap_prod_right] at h
    exact h
  rw [hfun]
  exact H

set_option maxHeartbeats 800000 in
def fixes (K : Set G) : Set M :=
  {x | ∀ a ∈ K, ∀ v : TangentSpace (𝓡 n) x, lift a (⟨x,v⟩ : TM n M) = ⟨x,v⟩}

omit ha [LieGroup (𝓡 d) ∞ G] [IsManifold (𝓡 n) ∞ M] [TopologicalSpace G] in
set_option maxHeartbeats 800000 in
theorem fixes_base {K : Set G} {x : M} (hx : x ∈ fixes (n := n) K) {a : G} (ha' : a ∈ K) :
    a • x = x :=
  congrArg (fun z : TM n M => z.1) (hx a ha' 0)

omit ha [IsManifold (𝓡 n) ∞ M] in
set_option maxHeartbeats 800000 in
theorem tm_ext {v w : TM n M} (h : v.1 = w.1)
    (h' : (v.2 : Coordinates n) = (w.2 : Coordinates n)) : v = w := by
  obtain ⟨p,v⟩ := v
  obtain ⟨q,w⟩ := w
  change p = q at h
  subst q
  exact congrArg (TotalSpace.mk p) h'

omit ha [IsManifold (𝓡 n) ∞ M] in
set_option maxHeartbeats 800000 in
local instance tm_t2 [T2Space M] : T2Space (TM n M) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro v w hvw
  by_cases hp : v.1 = w.1
  · let e := trivializationAt (Coordinates n) (TangentSpace (𝓡 n) (M := M)) v.1
    have hv : v ∈ e.source := e.mem_source.mpr (mem_baseSet_trivializationAt _ _ _)
    have hw : w ∈ e.source := e.mem_source.mpr (hp ▸ mem_baseSet_trivializationAt _ _ _)
    exact (e.continuousAt hv).tendsto.disjoint
      (disjoint_nhds_nhds.mpr (fun h => hvw (e.injOn hv hw h))) (e.continuousAt hw).tendsto
  · have hc := FiberBundle.continuous_proj (Coordinates n) (TangentSpace (𝓡 n) (M := M))
    exact (hc.tendsto v).disjoint (disjoint_nhds_nhds.mpr hp) (hc.tendsto w)

omit [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 800000 in
theorem fixes_closed [T2Space M] (K : Set G) : IsClosed (fixes (n := n) K : Set M) := by
  let S : Set (TM n M) := {v | ∀ a ∈ K, lift a v = v}
  have hs : IsClosed S := by
    simp only [S, ofPred_forall]
    apply isClosed_biInter
    intro a _
    exact isClosed_eq ((smooth_smul ha a).continuous_tangentMap (by simp)) continuous_id
  have hq : (fixes (n := n) K : Set M)ᶜ = (fun v : TM n M => v.1) '' Sᶜ := by
    ext x
    constructor
    · intro h
      by_contra h'
      exact h fun a ha v => by
        by_contra hv
        exact h' ⟨⟨x,v⟩, fun h'' => hv (h'' a ha), rfl⟩
    · rintro ⟨⟨y,v⟩,hv,rfl⟩ h
      exact hv fun a ha => h a ha v
  rw [← isOpen_compl_iff, hq]
  exact FiberBundle.isOpenMap_proj (Coordinates n) (TangentSpace (𝓡 n) (M := M)) _ hs.isOpen_compl

set_option maxHeartbeats 800000 in
theorem uniform_deriv {K : Set G} (hK : IsCompact K) {x : M} (hx : x ∈ fixes (n := n) K) :
    let e := chartAt (Coordinates n) x
    let F := fun (a : G) (y : Coordinates n) => e (a • e.symm y)
    ∀ᶠ y in 𝓝 (e x), ∀ a ∈ K, DifferentiableAt ℝ (F a) y ∧
      ‖fderiv ℝ (F a) y - ContinuousLinearMap.id ℝ (Coordinates n)‖ ≤ 1/2 := by
  intro e F
  have hx₀ : x ∈ e.source := mem_chart_source _ _
  let q := e x
  have hq : q ∈ e.target := e.map_source hx₀
  apply hK.eventually_forall_of_forall_eventually
  intro a ha'
  have hax := fixes_base hx ha'
  have ht : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm q :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hq)
  have hs : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e (a • e.symm q) := by
    rw [show e.symm q = x from e.left_inv hx₀, hax]
    exact contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hx₀)
  let I := (𝓡 n).prod (𝓡 d)
  let p : Coordinates n × G := (q,a)
  have hh : ContMDiffAt I (𝓡 n) ∞ (fun z : Coordinates n × G => F z.2 z.1) p :=
    hs.comp p (ha.contMDiffAt.comp p (contMDiffAt_snd.prodMk (ht.comp p contMDiffAt_fst)))
  have hd : ContinuousAt (fun z : Coordinates n × G => fderiv ℝ (F z.2) z.1) p := by
    have hu : ContMDiffAt (I.prod (𝓡 n)) (𝓡 n) ∞
        (Function.uncurry (fun z : Coordinates n × G => F z.2)) (p,q) :=
      hh.comp (f := fun z : (Coordinates n × G) × Coordinates n => (z.2,z.1.2)) (p,q)
        (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
    have hw := hu.mfderiv (fun z : Coordinates n × G => F z.2) Prod.fst
      (contMDiffAt_fst (n := 0)) (by simp)
    erw [inTangentCoordinates_model_space] at hw
    simp_rw [mfderiv_eq_fderiv] at hw
    exact hw.continuousAt
  have hf : fderiv ℝ (F a) q = ContinuousLinearMap.id ℝ (Coordinates n) := by
    have hd' : (mfderiv (𝓡 n) (𝓡 n) (fun y : M => a • y) x :
        Coordinates n →L[ℝ] Coordinates n) = ContinuousLinearMap.id ℝ (Coordinates n) := by
      apply ContinuousLinearMap.ext
      intro v
      exact congrArg (fun z : TM n M => (z.2 : Coordinates n)) (hx a ha' v)
    unfold mfderiv at hd'
    erw [if_pos ((smooth_smul ha a).mdifferentiable (by simp) x)] at hd'
    unfold writtenInExtChartAt at hd'
    simp only [hax, modelWithCornersSelf_coe, range_id, fderivWithin_univ] at hd'
    exact hd'
  have ht' : ∀ᶠ z : Coordinates n × G in 𝓝 p, z.1 ∈ e.target :=
    continuousAt_fst.preimage_mem_nhds (e.open_target.mem_nhds hq)
  have ha1 : ContinuousAt (fun z : Coordinates n × G => z.2 • e.symm z.1) p :=
    ha.continuous.continuousAt.comp
      (f := fun z : Coordinates n × G => (z.2,e.symm z.1))
      (continuousAt_snd.prodMk (ht.continuousAt.comp (f := Prod.fst) continuousAt_fst))
  have hs' : ∀ᶠ z : Coordinates n × G in 𝓝 p, z.2 • e.symm z.1 ∈ e.source :=
    ha1.preimage_mem_nhds (e.open_source.mem_nhds (by
      change a • e.symm q ∈ _
      rw [show e.symm q = x from e.left_inv hx₀, hax]
      exact hx₀))
  have he := (hd.sub continuousAt_const).norm.eventually
    (gt_mem_nhds (show ‖fderiv ℝ (F p.2) p.1 - ContinuousLinearMap.id ℝ (Coordinates n)‖ < 1/2 by
      change ‖fderiv ℝ (F a) q - _‖ < _
      rw [hf, sub_self, norm_zero]
      norm_num))
  filter_upwards [he, ht', hs'] with z hz hzt hzs
  have hzz : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (F z.2) z.1 :=
    (contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hzs)).comp (f := fun t => z.2 • e.symm t) z.1
      ((smooth_smul ha z.2).contMDiffAt.comp (f := e.symm) z.1
        (contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hzt)))
  exact ⟨hzz.contDiffAt.differentiableAt (by simp), le_of_lt hz⟩

set_option maxHeartbeats 800000 in
theorem fixes_near {K : Set G} (hK : IsCompact K) (h1 : (1 : G) ∈ K)
    (hm : ∀ a ∈ K, a * a ∈ K) {x : M} (hx : x ∈ fixes (n := n) K) :
    ∀ᶠ y in 𝓝 x, ∀ a ∈ K, a • y = y := by
  let e := chartAt (Coordinates n) x
  let F := fun (a : G) (y : Coordinates n) => e (a • e.symm y)
  have hx₀ : x ∈ e.source := mem_chart_source _ _
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (uniform_deriv ha hK hx)
  let B := Metric.ball (e x) r
  have hy : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ B :=
    (show ∀ᶠ y in 𝓝 x, y ∈ e.source from e.open_source.mem_nhds hx₀).and
      ((e.continuousAt hx₀).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  have hu : ∀ᶠ y in 𝓝 x, ∀ a ∈ K, a • y ∈ e.source ∧ e (a • y) ∈ B := by
    apply hK.eventually_forall_of_forall_eventually
    intro a ha'
    have ht : ContinuousAt (fun z : M × G => z.2 • z.1) (x,a) :=
      ha.continuous.continuousAt.comp (continuousAt_snd.prodMk continuousAt_fst)
    change Tendsto (fun z : M × G => z.2 • z.1) (𝓝 (x,a)) (𝓝 (a • x)) at ht
    rw [fixes_base hx ha'] at ht
    exact ht.eventually hy
  filter_upwards [hy, hu] with y hys hyu
  have hc : ContinuousOn (fun a : G => ‖e (a • y) - e y‖) K := by
    apply ContinuousOn.norm
    apply ContinuousOn.sub _ continuousOn_const
    exact e.continuousOn.comp (ha.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun a h => (hyu a h).1)
  obtain ⟨a, hak, hmax⟩ := hK.exists_isMaxOn ⟨1,h1⟩ hc
  have hzero : ‖e (a • y) - e y‖ = 0 := by
    have hbd : ∀ z ∈ B, ‖fderiv ℝ (F a) z - ContinuousLinearMap.id ℝ (Coordinates n)‖ ≤ 1 / 2 :=
      fun z hz => (hb hz a hak).2
    have hdiff : ∀ z ∈ B, DifferentiableAt ℝ (F a) z := fun z hz => (hb hz a hak).1
    have hmv := (convex_ball (e x) r).norm_image_sub_le_of_norm_fderiv_le' hdiff hbd
      hys.2 (hyu a hak).2
    simp only [F, e.left_inv hys.1, e.left_inv (hyu a hak).1,
      ContinuousLinearMap.id_apply, ← mul_smul] at hmv
    have htop : ‖e ((a * a) • y) - e y‖ ≤ ‖e (a • y) - e y‖ := hmax (hm a hak)
    have htri := norm_sub_norm_le ((2 : ℝ) • (e (a • y) - e y)) (e ((a * a) • y) - e y)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_sub_rev ((2 : ℝ) • (e (a • y) - e y))] at htri
    have heq : e ((a * a) • y) - e y - (2 : ℝ) • (e (a • y) - e y) =
        e ((a * a) • y) - e (a • y) - (e (a • y) - e y) := by rw [two_smul]; abel
    rw [heq] at htri
    linarith [norm_nonneg (e (a • y) - e y)]
  intro b hbk
  apply e.injOn (hyu b hbk).1 hys.1
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm ((show ‖e (b • y) - e y‖ ≤ ‖e (a • y) - e y‖ from hmax hbk).trans_eq
    hzero) (norm_nonneg _)

set_option maxHeartbeats 800000 in
theorem fixes_all [T2Space M] [PreconnectedSpace M] {K : Set G} (hK : IsCompact K)
    (h1 : (1 : G) ∈ K) (hm : ∀ a ∈ K, a * a ∈ K) {x : M} (hx : x ∈ fixes (n := n) K) :
    ∀ a ∈ K, ∀ y : M, a • y = y := by
  have ho : IsOpen (fixes (n := n) K : Set M) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [eventually_eventually_nhds.mpr (fixes_near ha hK h1 hm hz)] with y hy
    intro a ha' v
    have heq : (fun t : M => a • t) =ᶠ[𝓝 y] id := hy.mono fun t h => h a ha'
    have hd : (mfderiv (𝓡 n) (𝓡 n) (fun t : M => a • t) y :
        Coordinates n →L[ℝ] Coordinates n) = ContinuousLinearMap.id ℝ (Coordinates n) := by
      rw [heq.mfderiv_eq, mfderiv_id]
      rfl
    apply tm_ext heq.eq_of_nhds
    exact DFunLike.congr_fun hd v
  have hall := IsClopen.eq_univ ⟨fixes_closed ha K,ho⟩ ⟨x,hx⟩
  exact fun a h y => fixes_base (show y ∈ fixes (n := n) K by rw [hall]; trivial) h

set_option maxHeartbeats 800000 in
theorem bound [T2Space M] [ConnectedSpace M] [CompactSpace G] [FaithfulSMul G M] :
    d ≤ (n + 1) * (n + n) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let V : Option (Fin n) → TM n M := fun i => ⟨x, i.elim 0 b⟩
  let f := fun (i : Option (Fin n)) (a : G) => lift a (V i)
  have hstab : ∀ a : G, (∀ i, f i a = f i 1) → a = 1 := by
    intro a hav
    let K := {k : G | ∀ v : TangentSpace (𝓡 n) x, lift k (⟨x,v⟩ : TM n M) = ⟨x,v⟩}
    have hK : IsCompact K := by
      apply IsClosed.isCompact
      simp only [K, ofPred_forall]
      exact isClosed_iInter fun v => isClosed_eq (smooth_lift ha _).continuous continuous_const
    have h1 : (1 : G) ∈ K := fun v => lift_one _
    have hm : ∀ a ∈ K, a * a ∈ K := by
      intro g hg v
      rw [lift_mul ha, hg v, hg v]
    have hx : x ∈ fixes (n := n) K := fun _ h => h
    have hax : a • x = x :=
      congrArg (fun v : TM n M => v.1) ((hav none).trans (lift_one _))
    have hda : (mfderiv (𝓡 n) (𝓡 n) (fun t : M => a • t) x :
        Coordinates n →L[ℝ] Coordinates n) = ContinuousLinearMap.id ℝ (Coordinates n) := by
      apply ContinuousLinearMap.coe_injective
      apply b.toBasis.ext
      intro i
      exact congrArg (fun v : TM n M => (v.2 : Coordinates n)) ((hav (some i)).trans (lift_one _))
    have hak : a ∈ K := fun v => tm_ext hax (DFunLike.congr_fun hda v)
    exact eq_of_smul_eq_smul (α := M) fun y => (fixes_all ha hK h1 hm hx a hak y).trans
      (one_smul G y).symm
  have hf : ∀ i, MDifferentiable (𝓡 d) (𝓡 n).tangent (f i) :=
    fun i => (smooth_lift ha (V i)).mdifferentiable (by simp)
  have heq : ∀ i (a : G), ∃ T : TM n M → TM n M,
      MDifferentiable (𝓡 n).tangent (𝓡 n).tangent T ∧
      f i ∘ (a * ·) = T ∘ f i :=
    fun i a => ⟨lift a, ((smooth_smul ha a).contMDiff_tangentMap (m := ∞) (by simp)).mdifferentiable
      (by simp), funext fun g => lift_mul ha a g (V i)⟩
  simpa [Module.finrank_prod, Coordinates] using orbit_finrank f hf heq hstab
end Action

section Max
variable [T2Space M] [ConnectedSpace M]

set_option maxHeartbeats 800000 in
theorem dim_le {d : ℕ} {g : SmoothMetric n M} (hd : AdmitsIsometryAction.{u,u} g d) :
    d ≤ (n + 1) * (n + n) := by
  obtain ⟨G,hg,ht,h₂,hc,hch,hi,hl,hm,hf,hs,_⟩ := hd
  exact bound hs

set_option maxHeartbeats 800000 in
theorem bdd (g : SmoothMetric n M) : BddAbove (dims g) :=
  ⟨(n + 1) * (n + n), fun _ hd => dim_le hd⟩

set_option maxHeartbeats 800000 in
theorem le_dim {d : ℕ} {g : SmoothMetric n M} (hd : AdmitsIsometryAction.{u,u} g d) :
    d ≤ symmetryDimension g :=
  le_csSup (bdd g) (show d ∈ dims g from hd)

set_option maxHeartbeats 800000 in
theorem dim_bound (g : SmoothMetric n M) : symmetryDimension g ≤ (n + 1) * (n + n) := by
  by_cases h : 0 < symmetryDimension g
  · exact dim_le (realized h)
  · omega

set_option maxHeartbeats 800000 in
theorem exists_max (g₀ : SmoothMetric n M) : ∃ g : SmoothMetric n M, MaximizesSymmetry g := by
  let D := Set.range (symmetryDimension (M := M) (n := n))
  have hb : BddAbove D := by
    refine ⟨(n + 1) * (n + n), ?_⟩
    rintro _ ⟨g,rfl⟩
    exact dim_bound g
  obtain ⟨g,hg⟩ := Nat.sSup_mem (s := D) ⟨_,g₀,rfl⟩ hb
  refine ⟨g,fun h => ?_⟩
  rw [hg]
  exact le_csSup hb (mem_range_self h)

set_option maxHeartbeats 800000 in
theorem max_preserved {g h : SmoothMetric n M} (hg : MaximizesSymmetry g)
    (ha : AdmitsIsometryAction.{u,u} h (symmetryDimension g)) : MaximizesSymmetry h :=
  fun k => (hg k).trans (le_dim ha)

end Max

open MeasureTheory Metric
open scoped ENNReal
-- 若所有变形都来自缩放和拉回，则振幅估计迫使缩放因子增长。处处有核的方向又使归一化后的体积趋于零。
section Volume
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
theorem small_det (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ (A : E →L[ℝ] E), ‖A‖ ≤ C →
      (∃ v : E, ‖v‖ = 1 ∧ ‖A v‖ ^ 2 ≤ r) → |A.det| < ε := by
  let K := closedBall (0 : E →L[ℝ] E) C ×ˢ sphere (0 : E) 1
  have hk : IsCompact K := (isCompact_closedBall ..).prod (isCompact_sphere ..)
  suffices ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p ∈ K, ‖p.1 p.2‖ ^ 2 ≤ r → |p.1.det| < ε by
    filter_upwards [this] with r hr
    rintro A ha ⟨v,hv,hav⟩
    exact hr (A,v) ⟨by simpa using ha,by simpa using hv⟩ hav
  apply hk.eventually_forall_of_forall_eventually
  rintro ⟨A,v⟩ ⟨ha,hv⟩
  by_cases h : A v = 0
  · have hdet : A.det = 0 := by
      apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
      intro he
      have hm : v ∈ LinearMap.ker A.toLinearMap := h
      rw [he, Submodule.mem_bot] at hm
      simp [hm] at hv
    have hc : Continuous (fun z : ℝ × (E →L[ℝ] E) × E => |z.2.1.det|) :=
      (ContinuousLinearMap.continuous_det.comp continuous_snd.fst).abs
    filter_upwards [(hc.tendsto (0,A,v)).eventually
      (gt_mem_nhds (show |A.det| < ε by simpa [hdet] using hε))] with z hz _
    exact hz
  · have hc : Continuous (fun z : ℝ × (E →L[ℝ] E) × E => ‖z.2.1 z.2.2‖ ^ 2) :=
      (continuous_snd.fst.clm_apply continuous_snd.snd).norm.pow 2
    filter_upwards [Filter.Tendsto.eventually_lt (continuous_fst.tendsto (0,A,v))
      (hc.tendsto (0,A,v)) (show 0 < ‖A v‖ ^ 2 by positivity)] with z hz hle
    exact (not_le.mpr hz hle).elim

variable [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 800000 in
theorem volume_collapse (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {B : Set E} (hB : IsCompact B) (f : ℕ → E → E)
    (hf : ∀ i x, x ∈ B → DifferentiableAt ℝ (f i) x)
    (C : ℝ) (hb : ∀ i x, x ∈ B → ‖fderiv ℝ (f i) x‖ ≤ C)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hs : ∀ i x, x ∈ B → ∃ v, ‖v‖ = 1 ∧ ‖fderiv ℝ (f i) x v‖ ^ 2 ≤ r i) :
    Tendsto (fun i => μ (f i '' B)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hl : Tendsto (fun δ : ℝ => ENNReal.ofReal δ * μ B) (𝓝[>] 0) (𝓝 0) := by
    have ht := ENNReal.continuous_ofReal.continuousWithinAt
      (s := Ioi (0 : ℝ)) (x := 0)
    simpa [Function.comp_def] using ((ENNReal.continuous_mul_const hB.measure_lt_top.ne).tendsto _).comp ht.tendsto
  obtain ⟨δ,hδ,he⟩ := ((eventually_mem_nhdsWithin).and (hl.eventually (gt_mem_nhds hε))).exists
  filter_upwards [hr.eventually (small_det (E := E) C (show 0 < δ from hδ))] with i hi
  refine (addHaar_image_le_lintegral_abs_det_fderiv μ hB.measurableSet
    (fun x hx => (hf i x hx).hasFDerivAt.hasFDerivWithinAt)).trans ?_
  refine le_trans (b := ∫⁻ _ in B, ENNReal.ofReal δ ∂μ)
    (setLIntegral_mono' hB.measurableSet fun x hx =>
      ENNReal.ofReal_le_ofReal (hi _ (hb i x hx) (hs i x hx)).le) ?_
  rw [setLIntegral_const]
  exact le_of_lt he

end Volume


set_option maxHeartbeats 800000 in
def energy (g : SmoothMetric n M) (p : TangentBundle (𝓡 n) M) := g.inner p.1 p.2 p.2

set_option maxHeartbeats 800000 in
theorem energy_cont (g : SmoothMetric n M) : Continuous (energy g) := by
  let _ : RiemannianBundle (TangentSpace (𝓡 n) (M := M)) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (Coordinates n) (TangentSpace (𝓡 n) (M := M)) :=
    ⟨⟨g.inner,g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have hi : Continuous (fun p : TangentBundle (𝓡 n) M =>
      (⟨p.1,p.2⟩ : TangentBundle (𝓡 n) M)) := continuous_id
  exact hi.inner_bundle hi

set_option maxHeartbeats 800000 in
theorem energy_ge (g : SmoothMetric n M) (x : M) (v : TangentSpace (𝓡 n) x) :
    0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le

set_option maxHeartbeats 800000 in
theorem energy_smul (g : SmoothMetric n M) (x : M) (v : TangentSpace (𝓡 n) x) (c : ℝ) :
    g.inner x (c • v) (c • v) = c ^ 2 * g.inner x v v := by
  simp [sq, mul_assoc]

set_option maxHeartbeats 800000 in
abbrev Patch (n : ℕ) (M : Type u) [TopologicalSpace M] :=
  OpenPartialHomeomorph (Coordinates n) M

set_option maxHeartbeats 800000 in
def plain (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    (p : Patch n M) : Prop :=
  p.MDifferentiable (𝓡 n) (𝓡 n) ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ p p.source

set_option maxHeartbeats 800000 in
theorem patches (x : M) :
    ∃ (p : Patch n M) (B : Set (Coordinates n)), plain n M p ∧
      IsCompact B ∧ Convex ℝ B ∧ B ⊆ p.source ∧ p '' B ∈ 𝓝 x := by
  let e := chartAt (Coordinates n) x
  have hx : x ∈ e.source := mem_chart_source _ _
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  refine ⟨e.symm, closedBall (e x) r, ⟨(mdifferentiable_chart x).symm,
    contMDiffOn_chart_symm⟩, isCompact_closedBall .., convex_closedBall .., hb, ?_⟩
  filter_upwards [e.open_source.mem_nhds hx,
    (e.continuousAt hx).preimage_mem_nhds (closedBall_mem_nhds _ hr)] with y hy hy'
  exact ⟨e y, hy', e.left_inv hy⟩

set_option maxHeartbeats 800000 in
def push (p : Patch n M) (z : Coordinates n × Coordinates n) :
    TangentBundle (𝓡 n) M :=
  ⟨p z.1, mfderiv (𝓡 n) (𝓡 n) p z.1 z.2⟩

set_option maxHeartbeats 800000 in
theorem units_compact {p : Patch n M} (hp : plain n M p) {B : Set (Coordinates n)}
    (hb : IsCompact B) (hs : B ⊆ p.source) :
    IsCompact (push p '' (B ×ˢ sphere 0 1)) := by
  apply (hb.prod (isCompact_sphere ..)).image_of_continuousOn
  have hu : UniqueMDiffOn (𝓡 n) p.source := p.open_source.uniqueMDiffOn
  have ht := hp.2.continuousOn_tangentMapWithin (by simp) hu
  let m := (tangentBundleModelSpaceHomeomorph (𝓡 n)).symm
  have hm : Continuous (fun z : Coordinates n × Coordinates n => m z) := m.continuous
  refine (ht.comp hm.continuousOn (s := B ×ˢ sphere 0 1)
    (fun z hz => hs hz.1)).congr ?_
  intro z hz
  exact (tangentMapWithin_eq_tangentMap (p := m z) (hu _ (hs hz.1))
    (hp.1.mdifferentiableAt (hs hz.1))).symm

set_option maxHeartbeats 800000 in
theorem energy_bound (g : SmoothMetric n M) {p : Patch n M} (hp : plain n M p)
    {B : Set (Coordinates n)} (hb : IsCompact B) (hs : B ⊆ p.source) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ B, ∀ v : Coordinates n,
      energy g (push p (y,v)) ≤ C ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨c,hc⟩ := (units_compact hp hb hs).bddAbove_image (energy_cont g).continuousOn
  refine ⟨|c| + 1, by positivity, ?_⟩
  intro y hy v
  let L : Coordinates n →L[ℝ] TangentSpace (𝓡 n) (p y) := mfderiv (𝓡 n) (𝓡 n) p y
  by_cases hv : v = 0
  · change g.inner (p y) (L v) (L v) ≤ (|c| + 1)^2 * ‖v‖^2
    simp [hv]
  have hv' := norm_pos_iff.mpr hv
  have hm : ‖v‖⁻¹ • v ∈ sphere (0 : Coordinates n) 1 := by
    simp [norm_smul, hv'.ne']
  have hh : energy g (push p (y,‖v‖⁻¹ • v)) ≤ c :=
    hc ⟨_,⟨(y,_),⟨hy,hm⟩,rfl⟩,rfl⟩
  have he : energy g (push p (y,‖v‖⁻¹ • v)) = ‖v‖⁻¹ ^ 2 * energy g (push p (y,v)) := by
    change g.inner (p y) (L (‖v‖⁻¹ • v)) (L (‖v‖⁻¹ • v)) =
      ‖v‖⁻¹ ^ 2 * g.inner (p y) (L v) (L v)
    rw [map_smul,energy_smul]
  rw [he, inv_pow, inv_mul_eq_div] at hh
  apply (div_le_iff₀ (by positivity : 0 < ‖v‖ ^ 2)).mp
  exact hh.trans (by nlinarith [le_abs_self c, abs_nonneg c])

set_option maxHeartbeats 800000 in
theorem map_bound [CompactSpace M] (g : SmoothMetric n M)
    {f : M → Coordinates n} (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : M, ∀ v : TangentSpace (𝓡 n) x,
      (@norm (Coordinates n) _ (mfderiv (𝓡 n) (𝓡 n) f x v)) ^ 2 ≤ C * g.inner x v v := by
  let A := fun z : TangentBundle (𝓡 n) M =>
    (@norm (Coordinates n) _ (mfderiv (𝓡 n) (𝓡 n) f z.1 z.2)) ^ 2
  have ha : Continuous A := by
    have h := (tangentBundleModelSpaceHomeomorph (𝓡 n)).continuous.comp
      (hf.continuous_tangentMap (by simp))
    have h2 : Continuous (fun z : TangentBundle (𝓡 n) M =>
        (mfderiv (𝓡 n) (𝓡 n) f z.1 z.2 : Coordinates n)) :=
      (continuous_snd : Continuous (Prod.snd : Coordinates n × Coordinates n → Coordinates n)).comp h
    exact (continuous_pow 2).comp h2.norm
  let P : Set M → Prop := fun s => ∃ C : ℝ, 0 < C ∧ ∀ z : TangentBundle (𝓡 n) M,
    z.1 ∈ s → A z ≤ C * energy g z
  suffices P univ by
    obtain ⟨C,hC,h⟩ := this
    exact ⟨C,hC,fun x v => h ⟨x,v⟩ (mem_univ _)⟩
  apply isCompact_univ.induction_on (p := P)
  · exact ⟨1,one_pos, fun z hz => False.elim hz⟩
  · rintro s t hst ⟨C,hC,h⟩
    exact ⟨C,hC,fun z hz => h z (hst hz)⟩
  · rintro s t ⟨C,hC,h⟩ ⟨D,hD,h'⟩
    refine ⟨max C D,lt_max_of_lt_left hC,fun z hz => ?_⟩
    rcases hz with hz|hz
    · exact (h z hz).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (energy_ge ..))
    · exact (h' z hz).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (energy_ge ..))
  intro x _
  obtain ⟨p,B,hp,hb,_,hs,ht⟩ := patches (n := n) x
  refine ⟨p '' B, mem_nhdsWithin_of_mem_nhds ht, ?_⟩
  let K := push p '' (B ×ˢ sphere 0 1)
  have hpos : ∀ z ∈ K, 0 < energy g z := by
    rintro _ ⟨⟨y,v⟩,⟨hy,hv⟩,rfl⟩
    apply g.pos
    intro hh
    have he : v = 0 := hp.1.mfderiv_injective (hs hy) (hh.trans (map_zero _).symm)
    simp [he] at hv
  obtain ⟨c,hc⟩ := (units_compact hp hb hs).bddAbove_image
    (ha.continuousOn.div (energy_cont g).continuousOn (fun z hz => (hpos z hz).ne'))
  refine ⟨max 1 c, lt_max_of_lt_left one_pos, ?_⟩
  rintro ⟨x',v⟩ ⟨y,hy,hyx⟩
  change p y = x' at hyx
  subst x'
  obtain ⟨w,rfl⟩ := hp.1.mfderiv_surjective (hs hy) v
  change Coordinates n at w
  change A (push p (y,w)) ≤ max 1 c * energy g (push p (y,w))
  let L : Coordinates n →L[ℝ] TangentSpace (𝓡 n) (p y) := mfderiv (𝓡 n) (𝓡 n) p y
  let D : TangentSpace (𝓡 n) (p y) →L[ℝ] Coordinates n := mfderiv (𝓡 n) (𝓡 n) f (p y)
  change ‖D (L w)‖^2 ≤ max 1 c * g.inner (p y) (L w) (L w)
  by_cases hw : w = 0
  · simp [hw]
  have hw' : 0 < ‖(w : Coordinates n)‖ := norm_pos_iff.mpr hw
  have hm : push p (y,‖(w : Coordinates n)‖⁻¹ • w) ∈ K :=
    ⟨(y,_), ⟨hy, by simp [norm_smul, hw'.ne']⟩, rfl⟩
  have hle := (div_le_iff₀ (hpos _ hm)).mp ((show
      A (push p (y,‖(w : Coordinates n)‖⁻¹ • w)) / energy g (push p (y,‖(w : Coordinates n)‖⁻¹ • w)) ≤ c
      from hc (mem_image_of_mem _ hm)).trans (le_max_right 1 c))
  apply le_of_mul_le_mul_left _ (show 0 < ‖(w : Coordinates n)‖⁻¹ ^ 2 by positivity)
  change ‖D (L (‖w‖⁻¹ • w))‖^2 ≤ max 1 c * g.inner (p y)
    (L (‖w‖⁻¹ • w)) (L (‖w‖⁻¹ • w)) at hle
  rw [map_smul, energy_smul, map_smul, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_norm, mul_pow] at hle
  rw [mul_left_comm]
  exact hle

set_option maxHeartbeats 800000 in
def test (g : SmoothMetric n M) (f : M → ℝ) : Prop :=
  ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f ∧ ∀ x (v : TangentSpace (𝓡 n) x),
    (@norm (ℝ) _ (mfderiv (𝓡 n) 𝓘(ℝ) f x v)) ^ 2 ≤ g.inner x v v

set_option maxHeartbeats 800000 in
theorem local_osc (g : SmoothMetric n M) (x : M) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ f, test g f → ‖f y - f x‖ ≤ C := by
  obtain ⟨p,B,hp,hb,hcv,hs,ht⟩ := patches (n := n) x
  obtain ⟨D,hD,h⟩ := energy_bound g hp hb hs
  obtain ⟨u,hu,rfl⟩ := mem_of_mem_nhds ht
  refine ⟨D * Metric.diam B, ?_⟩
  filter_upwards [ht] with y hy
  obtain ⟨w,hw,rfl⟩ := hy
  rintro f ⟨hf,hd⟩
  have hdiff (z : Coordinates n) (hz : z ∈ B) : DifferentiableAt ℝ (f ∘ p) z :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((hf.mdifferentiableAt (by simp)).comp z (hp.1.mdifferentiableAt (hs hz)))
  have hbound (z : Coordinates n) (hz : z ∈ B) : ‖fderiv ℝ (f ∘ p) z‖ ≤ D := by
    apply ContinuousLinearMap.opNorm_le_bound _ hD.le
    intro v
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (hf.mdifferentiableAt (by simp))
      (hp.1.mdifferentiableAt (hs hz))]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (hd (p z) (mfderiv (𝓡 n) (𝓡 n) p z v)).trans (h z hz v)
  exact (hcv.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hu hw).trans
    (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact dist_le_diam_of_mem hb.isBounded hw hu)
      hD.le)

set_option maxHeartbeats 800000 in
theorem global_osc [CompactSpace M] [ConnectedSpace M] (g : SmoothMetric n M) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, test g f → ∀ x y, ‖f x - f y‖ ≤ C := by
  obtain ⟨o⟩ := (inferInstance : Nonempty M)
  let P := fun s : Set M => ∃ C : ℝ, ∀ x ∈ s, ∀ f, test g f → ‖f x - f o‖ ≤ C
  let S := {x : M | ∃ C : ℝ, ∀ f, test g f → ‖f x - f o‖ ≤ C}
  have hloc (x : M) (hx : x ∈ S) : ∃ t ∈ 𝓝 x, P t := by
    obtain ⟨A,hA⟩ := hx
    obtain ⟨B,hB⟩ := local_osc g x
    refine ⟨_,hB,B+A,?_⟩
    intro y hy f hf
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f x) _).trans (add_le_add (hy f hf) (hA f hf))
  have hs : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      obtain ⟨A,hA⟩ := local_osc g x
      filter_upwards [hA] with y hy
      rintro ⟨B,hB⟩
      exact hx ⟨A+B,fun f hf => (norm_sub_le_norm_sub_add_norm_sub _ (f y) _).trans
        (add_le_add (by rw [norm_sub_rev]; exact hy f hf) (hB f hf))⟩
    · apply isOpen_iff_mem_nhds.mpr
      intro x hx
      obtain ⟨t,ht,C,hC⟩ := hloc x hx
      exact mem_of_superset ht fun y hy => ⟨C,hC y hy⟩
  have hall : S = univ := hs.eq_univ ⟨o,0, by simp⟩
  have hu : P univ := by
    apply isCompact_univ.induction_on (p := P)
    · exact ⟨0,by simp⟩
    · rintro s t hst ⟨C,hC⟩
      exact ⟨C,fun x hx => hC x (hst hx)⟩
    · rintro s t ⟨C,hC⟩ ⟨D,hD⟩
      refine ⟨max C D,?_⟩
      rintro x (hx|hx) f hf
      · exact (hC x hx f hf).trans (le_max_left ..)
      · exact (hD x hx f hf).trans (le_max_right ..)
    intro x hx
    rw [nhdsWithin_univ]
    exact hloc x (hall.symm ▸ hx)
  obtain ⟨C,hC⟩ := hu
  refine ⟨2*|C|+1, by positivity, fun f hf x y => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f o) _).trans ?_
  rw [norm_sub_rev (f o)]
  linarith [hC x (mem_univ _) f hf, hC y (mem_univ _) f hf, le_abs_self C]


set_option maxHeartbeats 800000 in
abbrev Auto (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Coordinates n) M] :=
  Diffeomorph (𝓡 n) (𝓡 n) M M ∞

set_option maxHeartbeats 800000 in
def transported (g : SmoothMetric n M) (F : Auto n M) (x : M) (v : TangentSpace (𝓡 n) x) :=
  g.inner (F x) (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x v)

set_option maxHeartbeats 800000 in
theorem map_positive [T2Space M] (x : M) :
    ∃ f : M → Coordinates n, ContMDiff (𝓡 n) (𝓡 n) ∞ f ∧ 0 < volume (range f) := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (SmoothBumpFunction (𝓡 n) x))
  let e := chartAt (Coordinates n) x
  refine ⟨fun y => b y • e y, b.contMDiff_smul contMDiffOn_chart, ?_⟩
  apply Measure.measure_pos_of_mem_nhds volume (x := e x)
  refine mem_of_superset (e.image_mem_nhds (mem_chart_source _ _)
    (show {y | b y = 1} ∈ 𝓝 x from b.eventuallyEq_one)) ?_
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y,by simp [show b y = 1 from hy]⟩

set_option maxHeartbeats 800000 in
theorem no_collapse [T2Space M] [CompactSpace M] [Nonempty M]
    (g q : SmoothMetric n M) (F : ℕ → Auto n M) {C : ℝ} (hC : 0 < C)
    (hb : ∀ i x v, transported g (F i) x v ≤ C * q.inner x v v)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ i, 0 < r i)
    (hs : ∀ x : M, ∃ v : TangentSpace (𝓡 n) x, v ≠ 0 ∧
      ∀ i, transported g (F i) x v ≤ r i * q.inner x v v) : False := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨f,hf,hpos⟩ := map_positive (n := n) x
  obtain ⟨D,hD,hd⟩ := map_bound g hf
  let P := fun s : Set M => Tendsto (fun i => volume ((f ∘ F i) '' s)) atTop (𝓝 0)
  suffices P univ by
    have he (i : ℕ) : (f ∘ F i) '' univ = range f := by
      rw [image_comp, image_univ, (show Function.Surjective (⇑(F i)) from (F i).surjective).range_eq, image_univ]
    simp only [P, he] at this
    exact hpos.ne (tendsto_nhds_unique this tendsto_const_nhds)
  apply isCompact_univ.induction_on (p := P)
  · simp only [P,image_empty,measure_empty]; exact tendsto_const_nhds
  · intro s t hst ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) (fun _ => measure_mono (image_mono hst))
  · intro s t hst ht
    unfold P at hst ht ⊢
    have ht' := hst.add ht
    rw [zero_add] at ht'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ => zero_le)
    intro i
    simp only [image_union]
    exact measure_union_le _ _
  intro x _
  obtain ⟨p,B,hp,hk,_,hsub,hmem⟩ := patches (n := n) x
  refine ⟨p '' B,mem_nhdsWithin_of_mem_nhds hmem,?_⟩
  obtain ⟨L,hL,hl⟩ := energy_bound q hp hk hsub
  let U := fun i => (f ∘ F i) ∘ p
  have hu (i : ℕ) (y : Coordinates n) (hy : y ∈ B) : DifferentiableAt ℝ (U i) y :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((hf.comp (F i).contMDiff).mdifferentiableAt (by simp)).comp y
        (hp.1.mdifferentiableAt (hsub hy)))
  have hd' (i : ℕ) (y : Coordinates n) (hy : y ∈ B) (v : Coordinates n) :
      ‖fderiv ℝ (U i) y v‖ ^ 2 ≤ D * transported g (F i) (p y)
        (mfderiv (𝓡 n) (𝓡 n) p y v) := by
    unfold U
    rw [← mfderiv_eq_fderiv,
      mfderiv_comp y ((hf.comp (F i).contMDiff).mdifferentiableAt (by simp))
        (hp.1.mdifferentiableAt (hsub hy)),
      mfderiv_comp (p y) (hf.mdifferentiableAt (by simp))
        ((F i).mdifferentiable (by simp) _)]
    exact hd (F i (p y)) (mfderiv (𝓡 n) (𝓡 n) (F i) (p y) (mfderiv (𝓡 n) (𝓡 n) p y v))
  simp only [P, ← image_comp]
  refine volume_collapse volume hk U hu (Real.sqrt (D*C*L^2)) ?_
    (r := fun i => D * r i * L^2) (by simpa using (hr.const_mul D).mul_const (L^2)) ?_
  · intro i y hy
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine (hd' i y hy v).trans ?_
    calc
      _ ≤ D * (C * (L^2 * ‖v‖^2)) :=
        mul_le_mul_of_nonneg_left ((hb i _ _).trans
          (mul_le_mul_of_nonneg_left (hl y hy v) hC.le)) hD.le
      _ = _ := by ring
  · intro i y hy
    obtain ⟨v,hv,hv'⟩ := hs (p y)
    obtain ⟨w,rfl⟩ := hp.1.mfderiv_surjective (hsub hy) v
    change Coordinates n at w
    have hw : (w : Coordinates n) ≠ 0 := fun hw => hv (by erw [hw,map_zero])
    let a := ‖(w : Coordinates n)‖⁻¹
    have hw' : ‖a • (w : Coordinates n)‖ = 1 := by simp [a, norm_smul, hw]
    refine ⟨a • w,hw', (hd' i y hy _).trans ?_⟩
    have he := hl y hy (a • w)
    rw [hw',one_pow,mul_one] at he
    have hz : transported g (F i) (p y) (mfderiv (𝓡 n) (𝓡 n) p y (a • w)) ≤
        r i * energy q (push p (y,a • w)) := by
      simp only [energy,push,transported]
      erw [map_smul, map_smul, energy_smul,energy_smul,mul_left_comm (r i)]
      exact mul_le_mul_of_nonneg_left (hv' i) (sq_nonneg _)
    rw [mul_assoc D]
    exact mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left he (hrp i).le)) hD.le


set_option maxHeartbeats 800000 in
theorem test_of_comp (g : SmoothMetric n M) (F : Auto n M) {f : M → ℝ}
    (h : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f)
    (hb : ∀ x (v : TangentSpace (𝓡 n) x),
      (@norm (ℝ) _ (mfderiv (𝓡 n) 𝓘(ℝ) (f ∘ F) x v)) ^ 2 ≤ transported g F x v) : test g f := by
  refine ⟨h,?_⟩
  intro y v
  obtain ⟨x,rfl⟩ := F.surjective y
  have hs : Function.Surjective (mfderiv (𝓡 n) (𝓡 n) F x) := by
    have hd := mfderiv_comp x (F.symm.mdifferentiable (by simp) (F x))
      (F.mdifferentiable (by simp) x)
    rw [mfderiv_congr (show F.symm ∘ F = id from funext F.symm_apply_apply), mfderiv_id] at hd
    let L : Coordinates n →ₗ[ℝ] Coordinates n := (mfderiv (𝓡 n) (𝓡 n) F x).toLinearMap
    apply (LinearMap.injective_iff_surjective (f := L)).mp
    have hl : Function.LeftInverse (mfderiv (𝓡 n) (𝓡 n) F.symm (F x)) L :=
      fun w => DFunLike.congr_fun hd.symm w
    exact hl.injective
  obtain ⟨w,rfl⟩ := hs v
  have he := hb x w
  rw [mfderiv_comp x (h.mdifferentiableAt (by simp)) (F.mdifferentiable (by simp) x)] at he
  exact he

set_option maxHeartbeats 800000 in
def larger (g q : SmoothMetric n M) : Prop :=
  ∀ x (v : TangentSpace (𝓡 n) x), g.inner x v v ≤ q.inner x v v

set_option maxHeartbeats 800000 in
def expand (g q : SmoothMetric n M) (hq : larger g q) (t : ℝ) (ht : 0 ≤ t) :
    SmoothMetric n M where
  inner := g.inner + t • (q.inner - g.inner)
  symm x v w := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_apply,
      smul_apply, sub_apply, g.symm x v w, q.symm x v w]
  pos x v hv := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_apply,
      smul_apply, sub_apply, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (g.pos _ _ hv) (mul_nonneg ht (sub_nonneg.mpr (hq x v)))
  isVonNBounded x := by
    apply Bornology.IsVonNBounded.subset _ (g.isVonNBounded x)
    intro v hv
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_apply,
      smul_apply, sub_apply, smul_eq_mul] at hv
    exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr (hq x v)))) hv
  contMDiff := g.contMDiff.add_section
    ((q.contMDiff.sub_section g.contMDiff).const_smul_section (a := t))

set_option maxHeartbeats 800000 in
theorem expand_inner (g q : SmoothMetric n M) (hq : larger g q) (t : ℝ) (ht : 0 ≤ t)
    (x : M) (v w : TangentSpace (𝓡 n) x) :
    (expand g q hq t ht).inner x v w =
      g.inner x v w + t * (q.inner x v w - g.inner x v w) := rfl

set_option maxHeartbeats 800000 in
theorem scale_lower [CompactSpace M] [ConnectedSpace M] (g q : SmoothMetric n M)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) (x y : M) (hne : f x ≠ f y)
    (hdf : ∀ z (v : TangentSpace (𝓡 n) z),
      (@norm (ℝ) _ (mfderiv (𝓡 n) 𝓘(ℝ) f z v)) ^ 2 ≤ q.inner z v v - g.inner z v v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t c : ℝ) (F : Auto n M), 0 < t → 0 < c →
      (∀ z v, g.inner z v v + t * (q.inner z v v - g.inner z v v) =
        c * transported g F z v) → t ≤ C * c := by
  obtain ⟨D,hD,hd⟩ := global_osc g
  have hn : 0 < ‖f x - f y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨a,ha⟩ := exists_gt (D / ‖f x - f y‖)
  have hap := (div_pos hD hn).trans ha
  refine ⟨a^2, by positivity, ?_⟩
  intro t c F ht hc hp
  by_contra! hlt
  let u : M → ℝ := a • (f ∘ F.symm)
  have hu : test g u := by
    apply test_of_comp g F (f := u) ((contMDiff_const (c := a)).mul (hf.comp F.symm.contMDiff))
    intro z v
    have he : u ∘ F = a • f := funext fun z => by simp [u]
    rw [mfderiv_congr he,const_smul_mfderiv (hf.mdifferentiableAt (by simp))]
    change ‖a * (@id ℝ (mfderiv (𝓡 n) 𝓘(ℝ) f z v))‖ ^ 2 ≤ _
    rw [norm_mul,mul_pow,Real.norm_eq_abs,sq_abs]
    apply le_of_mul_le_mul_left _ hc
    rw [← hp, ← mul_assoc, mul_comm c]
    exact (mul_le_mul hlt.le (hdf z v) (sq_nonneg _) ht.le).trans
      (le_add_of_nonneg_left (energy_ge ..))
  have ho := hd u hu (F x) (F y)
  simp only [u,Pi.smul_apply,Function.comp_apply,F.symm_apply_apply,← smul_sub,norm_smul,
    Real.norm_of_nonneg hap.le] at ho
  exact (not_lt_of_ge ho) ((div_lt_iff₀ hn).mp ha)


set_option maxHeartbeats 800000 in
theorem obstruction [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (g q : SmoothMetric n M) (hq : larger g q)
    (hk : ∀ x : M, ∃ v : TangentSpace (𝓡 n) x, v ≠ 0 ∧ g.inner x v v = q.inner x v v)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) (x y : M) (hne : f x ≠ f y)
    (hdf : ∀ z (v : TangentSpace (𝓡 n) z),
      (@norm ℝ _ (mfderiv (𝓡 n) 𝓘(ℝ) f z v)) ^ 2 ≤ q.inner z v v - g.inner z v v)
    (hall : ∀ (t : ℝ) (ht : 0 ≤ t), ∃ (F : Auto n M) (c : ℝ),
      0 < c ∧ IsScaledPullback g (expand g q hq t ht) F c) : False := by
  obtain ⟨C,hC,hc⟩ := scale_lower g q hf x y hne hdf
  let t := fun i : ℕ => (i : ℝ) + 1
  have ht (i : ℕ) : 0 < t i := by unfold t; positivity
  choose F c hp he using fun i => hall (t i) (ht i).le
  have he' (i : ℕ) (z : M) (v : TangentSpace (𝓡 n) z) :
      g.inner z v v + t i * (q.inner z v v - g.inner z v v) =
        c i * transported g (F i) z v := he i z v v
  have hlow (i : ℕ) : t i ≤ C * c i := hc (t i) (c i) (F i) (ht i) (hp i) (he' i)
  have hr : Tendsto (fun i => C / t i) atTop (𝓝 0) := by
    simpa [t,div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  apply no_collapse g q F hC _ hr (fun i => div_pos hC (ht i))
  · intro z
    obtain ⟨v,hv,hg⟩ := hk z
    refine ⟨v,hv,fun i => ?_⟩
    have hz := he' i z v
    rw [hg, sub_self, mul_zero, add_zero] at hz
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (ht i)).mpr
    calc
      _ ≤ transported g (F i) z v * (C * c i) :=
        mul_le_mul_of_nonneg_left (hlow i) (energy_ge ..)
      _ = _ := by rw [hz]; ring
  · intro i z v
    apply le_of_mul_le_mul_left _ (hp i)
    rw [← he']
    calc
      _ ≤ t i * q.inner z v v := by
        have hh : 0 ≤ t i - 1 := by simp [t]
        nlinarith [mul_nonneg hh (energy_ge g z v)]
      _ ≤ (C * c i) * q.inner z v v :=
        mul_le_mul_of_nonneg_right (hlow i) (energy_ge ..)
      _ = _ := by ring

set_option maxHeartbeats 800000 in
def deformation (g : SmoothMetric n M) {G : Type u} [Group G] [MulAction G M] : Prop :=
  ∃ q : SmoothMetric n M, larger g q ∧
    (∀ a : G, IsScaledPullback q q (fun z : M => a • z) 1) ∧
    (∀ x : M, ∃ v : TangentSpace (𝓡 n) x, v ≠ 0 ∧ g.inner x v v = q.inner x v v) ∧
    ∃ (f : M → ℝ) (x y : M), ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f ∧ f x ≠ f y ∧
    ∀ z (v : TangentSpace (𝓡 n) z),
      (@norm ℝ _ (mfderiv (𝓡 n) 𝓘(ℝ) f z v)) ^ 2 ≤ q.inner z v v - g.inner z v v

open scoped InnerProductSpace
section
open ContinuousLinearMap
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 800000 in
abbrev bil (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :=
  E →L[ℝ] E →L[ℝ] ℝ

set_option maxHeartbeats 800000 in
def gram {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (L : E →L[ℝ] V) : bil E :=
  (L.precomp ℝ).comp ((innerSL ℝ).comp L)

set_option maxHeartbeats 800000 in
theorem gram_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (L : E →L[ℝ] V) (v w : E) : gram L v w = ⟪L v,L w⟫_ℝ := rfl

set_option maxHeartbeats 800000 in
def dv (f : M → V) (x : M) : TangentSpace (𝓡 n) x →L[ℝ] V :=
  mfderiv (𝓡 n) 𝓘(ℝ,V) f x

set_option maxHeartbeats 800000 in
theorem smooth_gram {f : M → V} (hf : ContMDiff (𝓡 n) 𝓘(ℝ,V) ∞ f) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,bil (Coordinates n))) ∞
      (fun x => TotalSpace.mk' (bil (Coordinates n))
        (E := fun y : M => bil (TangentSpace (𝓡 n) y)) x (gram (dv (n := n) f x))) := by
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let D := inTangentCoordinates (𝓡 n) 𝓘(ℝ,V) id f (mfderiv (𝓡 n) 𝓘(ℝ,V) f) x
  have hd : ContMDiffAt (𝓡 n) 𝓘(ℝ,Coordinates n →L[ℝ] V) ∞ D x :=
    (hf x).mfderiv_const (by simp)
  let b : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  have hh : ContMDiffAt (𝓡 n) 𝓘(ℝ,bil (Coordinates n)) ∞ (fun y => gram (D y)) x :=
    (hd.clm_precomp (F₃ := ℝ)).clm_comp ((contMDiffAt_const (c := b)).clm_comp hd)
  apply hh.congr_of_eventuallyEq
  let e := trivializationAt (Coordinates n) (TangentSpace (𝓡 n) (M := M)) x
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)] with y hy
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change inCoordinates (Coordinates n) (TangentSpace (𝓡 n)) (Coordinates n →L[ℝ] ℝ)
    (fun z : M => TangentSpace (𝓡 n) z →L[ℝ] ℝ) x y x y (gram (dv (n := n) f y)) v w =
      gram (D y) v w
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial M ℝ) hy hy (Set.mem_univ _)]
  simp only [D, inTangentCoordinates, id_eq, inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space, gram_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hy v, ← Trivialization.symmL_apply (R := ℝ) _ hy w]
  simp +instances [dv]
  rfl

set_option maxHeartbeats 800000 in
def augment (g : SmoothMetric n M) {f : M → V} (hf : ContMDiff (𝓡 n) 𝓘(ℝ,V) ∞ f) :
    SmoothMetric n M where
  inner := g.inner + fun x => gram (dv (n := n) f x)
  symm x v w := by
    change g.inner x v w + ⟪dv (n := n) f x v,dv (n := n) f x w⟫_ℝ = g.inner x w v + ⟪dv (n := n) f x w,dv (n := n) f x v⟫_ℝ
    rw [g.symm, real_inner_comm]
  pos x v hv := add_pos_of_pos_of_nonneg (g.pos x v hv) (real_inner_self_nonneg (x := dv (n := n) f x v))
  isVonNBounded x := by
    apply Bornology.IsVonNBounded.subset _ (g.isVonNBounded x)
    intro v hv
    exact lt_of_le_of_lt (le_add_of_nonneg_right (real_inner_self_nonneg (x := dv (n := n) f x v))) hv
  contMDiff := g.contMDiff.add_section (smooth_gram hf)

set_option maxHeartbeats 800000 in
theorem augment_inner (g : SmoothMetric n M) {f : M → V} (hf : ContMDiff (𝓡 n) 𝓘(ℝ,V) ∞ f)
    (x : M) (v w : TangentSpace (𝓡 n) x) :
    (augment g hf).inner x v w = g.inner x v w + ⟪dv (n := n) f x v,dv (n := n) f x w⟫_ℝ := rfl
-- 将等变映射的 Gram 形式加到度量上，可以保留原来的等距作用。
section Equivariant
variable {G : Type u} [Group G] [MulAction G M]

set_option maxHeartbeats 800000 in
theorem map_deformation (g : SmoothMetric n M) {f : M → V} (hf : ContMDiff (𝓡 n) 𝓘(ℝ,V) ∞ f)
    (x y : M) (hne : f x ≠ f y) (hk : ∀ z, ∃ v, v ≠ 0 ∧ dv (n := n) f z v = 0)
    (hg : ∀ a : G, IsScaledPullback g g (fun t : M => a • t) 1)
    (hs : ∀ a : G, MDifferentiable (𝓡 n) (𝓡 n) (fun z : M => a • z))
    (he : ∀ a : G, ∃ L : V →L[ℝ] V,
      (∀ v w, ⟪L v,L w⟫_ℝ = ⟪v,w⟫_ℝ) ∧ ∀ z : M, f (a • z) = L (f z)) :
    deformation (G := G) g := by
  refine ⟨augment g hf, ?_, ?_, ?_, ?_⟩
  · intro z v
    rw [augment_inner]
    exact le_add_of_nonneg_right real_inner_self_nonneg
  · intro a z v w
    obtain ⟨L,hL,ha⟩ := he a
    have hd := mfderiv_comp z (hf.mdifferentiableAt (x := a • z) (by simp)) (hs a z)
    rw [mfderiv_congr (show f ∘ (fun z => a • z) = L ∘ f from funext ha),
      mfderiv_comp z ((L.contMDiff (n := ∞)).mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
      L.mfderiv_eq] at hd
    have h (u : TangentSpace (𝓡 n) z) :
        dv (n := n) f (a • z) (mfderiv (𝓡 n) (𝓡 n) (fun t : M => a • t) z u) = L (dv (n := n) f z u) :=
      DFunLike.congr_fun hd.symm u
    have h' := hg a z v w
    dsimp only at h' ⊢
    rw [one_mul] at h'
    rw [augment_inner, augment_inner, h', h v, h w, hL, one_mul]
  · intro z
    obtain ⟨v,hv,hv'⟩ := hk z
    exact ⟨v,hv,by simp [augment_inner,hv']⟩
  · let w := f x - f y
    have hw : w ≠ 0 := sub_ne_zero.mpr hne
    let u : V := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by simp [u,norm_smul,hw]
    let L : V →L[ℝ] ℝ := innerSL ℝ u
    refine ⟨L ∘ f,x,y,L.contMDiff.comp hf,?_,?_⟩
    · intro hh
      have h0 : L w = 0 := by unfold w; rw [map_sub]; exact sub_eq_zero.mpr hh
      have hl : L w = ‖w‖⁻¹ * ‖w‖ ^ 2 := by
        change ⟪‖w‖⁻¹ • w,w⟫_ℝ = _
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw))
        (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))) (hl.symm.trans h0)
    · intro z v
      rw [mfderiv_comp z ((L.contMDiff (n := ∞)).mdifferentiableAt (by simp))
        (hf.mdifferentiableAt (by simp)), L.mfderiv_eq, augment_inner, add_sub_cancel_left,
        real_inner_self_eq_norm_sq]
      have hl : ‖⟪u,dv (n := n) f z v⟫_ℝ‖ ≤ ‖dv (n := n) f z v‖ := by simpa [hu] using
        (norm_inner_le_norm (𝕜 := ℝ) u (dv (n := n) f z v))
      exact pow_le_pow_left₀ (norm_nonneg _) hl 2

end Equivariant
end
section
section Mean
variable {d : ℕ} {G : Type u} [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [IsManifold (𝓡 d) ∞ G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {s : Set E} (hs : IsOpen s)

set_option maxHeartbeats 800000 in
def vary (F : G → E → V) (s : Set E) :=
  ∀ (a : G) (x : E), x ∈ s →
    ContMDiffAt ((𝓡 d).prod 𝓘(ℝ,E)) 𝓘(ℝ,V) ∞ (Function.uncurry F) (a,x)

omit [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
set_option maxHeartbeats 800000 in
theorem vary_diff {F : G → E → V} (hf : vary (d := d) F s) :
    vary (d := d) (fun a => fderiv ℝ (F a)) s := by
  intro a x hx
  let I := (𝓡 d).prod 𝓘(ℝ,E)
  have h : ContMDiffAt (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,V) ∞
      (Function.uncurry (fun p : G × E => F p.1)) ((a,x),x) :=
    (hf a x hx).comp (f := fun p : (G × E) × E => (p.1.1,p.2)) ((a,x),x)
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
  have h' := h.mfderiv (fun p : G × E => F p.1) Prod.snd (contMDiffAt_snd (n := ∞)) (by simp)
  erw [inTangentCoordinates_model_space] at h'
  simp_rw [mfderiv_eq_fderiv] at h'
  exact h'

omit [IsManifold (𝓡 d) ∞ G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
set_option maxHeartbeats 800000 in
theorem vary_fixed {F : G → E → V} (hf : vary (d := d) F s) {x : E} (hx : x ∈ s) :
    Continuous (fun a => F a x) := by
  apply continuous_iff_continuousAt.mpr
  exact fun a => (hf a x hx).continuousAt.comp (f := fun k => (k,x))
    (continuousAt_id.prodMk continuousAt_const)

omit [T2Space G] in
include hs in
set_option maxHeartbeats 800000 in
theorem vary_hasFDerivAt {F : G → E → V} (hf : vary (d := d) F s) {x : E} (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ a, F a y ∂μ) (∫ a, fderiv ℝ (F a) x ∂μ) x := by
  have hd := vary_diff hf
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  have hc : ContinuousOn (fun p : G × E => ‖fderiv ℝ (F p.1) p.2‖)
      (univ ×ˢ Metric.closedBall x r) :=
    fun p hp => (hd p.1 p.2 (hb hp.2)).continuousAt.norm.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_univ.prod (isCompact_closedBall ..)).bddAbove_image hc
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y a => F a y) (F' := fun y a => fderiv ℝ (F a) y)
    (Metric.closedBall_mem_nhds x hr) ?_ ?_ ?_ ?_ (integrable_const C) ?_
  · filter_upwards [hs.mem_nhds hx] with y hy
    exact (vary_fixed hf hy).aestronglyMeasurable
  · exact (vary_fixed hf hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (vary_fixed hd hx).aestronglyMeasurable
  · exact Eventually.of_forall fun a y hy => hC ⟨(a,y),⟨mem_univ _,hy⟩,rfl⟩
  · refine Eventually.of_forall fun a y hy => ?_
    have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (F a) y :=
      (hf a y (hb hy)).comp (f := fun t => (a,t)) y
        (contMDiffAt_const.prodMk contMDiffAt_id)
    exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt

omit [T2Space G] in
include hs in
set_option maxHeartbeats 800000 in
theorem vary_smooth {F : G → E → V} (hf : vary (d := d) F s) :
    ContDiffOn ℝ ∞ (fun y => ∫ a, F a y ∂μ) s := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing V with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun y hy => (vary_hasFDerivAt μ hs hf hy).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun y hy => (vary_hasFDerivAt μ hs hf hy).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (vary_diff hf)).congr (fun y hy => (vary_hasFDerivAt μ hs hf hy).fderiv)
end Mean

variable {d n : ℕ} {G : Type u} [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [CompactSpace G] [T2Space G]
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]

omit [T2Space G] in
set_option maxHeartbeats 800000 in
theorem mean_smooth [IsManifold (𝓡 d) ∞ G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasure μ] {F : G → M → ℝ}
    (hf : ContMDiff ((𝓡 d).prod (𝓡 n)) 𝓘(ℝ) ∞ (Function.uncurry F)) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun y => ∫ a, F a y ∂μ) := by
  intro x
  let e := chartAt (Coordinates n) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hh : vary (d := d) (fun a y => F a (e.symm y)) e.target := by
    intro a y hy
    have he : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm y :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hy)
    exact hf.contMDiffAt.comp (f := fun p : G × Coordinates n => (p.1,e.symm p.2))
      (a,y) (contMDiffAt_fst.prodMk (he.comp _ contMDiffAt_snd))
  have h := (vary_smooth μ e.open_target hh).contMDiffOn.contMDiffAt
    (e.open_target.mem_nhds (e.map_source hx))
  have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e x := contMDiffOn_chart.contMDiffAt
    (e.open_source.mem_nhds hx)
  apply (h.comp x hc).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply,e.left_inv hy]

set_option maxHeartbeats 800000 in
theorem orbit_separate [Group G] [LieGroup (𝓡 d) ∞ G] [MulAction G M]
    [T2Space M] [CompactSpace M]
    (ha : ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 n) ∞ (fun p : G × M => p.1 • p.2))
    {x y : M} (hn : ¬∃ a : G, a • x = y) :
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f ∧ f x ≠ f y ∧ ∀ a : G, ∀ z : M, f (a • z) = f z := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  have hcl (z : M) : IsClosed (range (fun a : G => a • z)) :=
    (isCompact_range (show Continuous (fun a : G => a • z) from
      ha.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  have hd : Disjoint (range (fun a : G => a • x)) (range (fun a : G => a • y)) := by
    apply disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    change b • y = a • x at hb
    exact hn ⟨b⁻¹*a, by rw [mul_smul,← hb,inv_smul_smul]⟩
  obtain ⟨h,hh,_,hx,hy⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (𝓡 n)
    (n := ⊤) (hcl x) (hcl y) hd
  let F := fun (a : G) (z : M) => h (a⁻¹ • z)
  have hf : ContMDiff ((𝓡 d).prod (𝓡 n)) 𝓘(ℝ) ∞ (Function.uncurry F) :=
    hh.comp (ha.comp (contMDiff_fst.inv.prodMk contMDiff_snd))
  refine ⟨fun z => ∫ a, F a z ∂μ, mean_smooth μ hf, ?_, ?_⟩
  · have h0 (a : G) : F a x = 0 := (hx _).mp ⟨a⁻¹,rfl⟩
    have h1 (a : G) : F a y = 1 := (hy _).mp ⟨a⁻¹,rfl⟩
    have hp : 0 < μ.real univ := ENNReal.toReal_pos (NeZero.ne (μ univ)) (measure_ne_top _ _)
    simpa [h0,h1,integral_const] using hp.ne
  · intro a z
    dsimp only
    rw [← integral_mul_left_eq_self (fun k => F k (a • z)) a]
    simp [F, mul_smul]

set_option maxHeartbeats 800000 in
theorem connected_action {g : SmoothMetric n M} (h : AdmitsIsometryAction.{u,u} g d) :
    ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : T2Space K)
      (_ : CompactSpace K) (_ : ConnectedSpace K) (_ : ChartedSpace (Coordinates d) K)
      (_ : LieGroup (𝓡 d) ∞ K) (action : MulAction K M),
    letI := action
    FaithfulSMul K M ∧
    ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 n) ∞ (fun p : K × M => p.1 • p.2) ∧
    ∀ k : K, IsScaledPullback g g (fun x : M => k • x) 1 := by
  obtain ⟨A,hA,ht,h₂,hc,hch,hman,hl,hm,hfaith,hs,hi⟩ := h
  let _ : IsTopologicalGroup A := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : LocallyConnectedSpace A := ChartedSpace.locallyConnectedSpace (Coordinates d) A
  let K := Subgroup.connectedComponentOfOne A
  let U : TopologicalSpace.Opens A := ⟨K,isOpen_connectedComponent⟩
  let _ : ChartedSpace (Coordinates d) K := inferInstanceAs (ChartedSpace (Coordinates d) U)
  let _ : IsManifold (𝓡 d) ∞ K := inferInstanceAs (IsManifold (𝓡 d) ∞ U)
  have hv : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun k : K => (k : A)) :=
    contMDiff_subtype_val (U := U)
  let _ : LieGroup (𝓡 d) ∞ K := {
    contMDiff_mul := (ContMDiff.subtypeVal_comp_iff U _).mp
      ((hv.comp contMDiff_fst).mul (hv.comp contMDiff_snd))
    contMDiff_inv := (ContMDiff.subtypeVal_comp_iff U _).mp hv.inv }
  have hcK : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  have hcoK : ConnectedSpace K := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  refine ⟨K,inferInstance,inferInstance,inferInstance,hcK,hcoK,inferInstance,inferInstance,
    inferInstance,?_,?_,fun k => hi k.val⟩
  · exact ⟨fun {a b} heq => Subtype.ext (eq_of_smul_eq_smul (α := M) heq)⟩
  · exact hs.comp ((hv.comp contMDiff_fst).prodMk contMDiff_snd)
set_option maxHeartbeats 800000 in
theorem nontransitive [Group G] [LieGroup (𝓡 d) ∞ G] [MulAction G M]
    [T2Space M] [CompactSpace M]
    (g : SmoothMetric n M) (hn : 1 < n)
    (ha : ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 n) ∞ (fun p : G × M => p.1 • p.2))
    (hg : ∀ a : G, IsScaledPullback g g (fun t : M => a • t) 1)
    (ht : ¬∀ x y : M, ∃ a : G, a • x = y) :
    deformation (G := G) g := by
  push Not at ht
  obtain ⟨x,y,h⟩ := ht
  obtain ⟨f,hf,hne,he⟩ := orbit_separate ha (x := x) (y := y) (by simpa using h)
  have hs (a : G) : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun z : M => a • z) :=
    ha.comp (contMDiff_const.prodMk contMDiff_id)
  refine map_deformation g hf x y hne ?_ hg (fun a => (hs a).mdifferentiable (by simp))
    (fun a => ⟨ContinuousLinearMap.id ℝ ℝ,fun _ _ => rfl,he a⟩)
  intro z
  by_contra! hh
  let L : Coordinates n →ₗ[ℝ] ℝ := (dv (n := n) f z).toLinearMap
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun v hv =>
    by_contradiction fun h0 => hh v h0 hv
  exact hn.not_ge (by simpa [Coordinates] using LinearMap.finrank_le_finrank_of_injective hi)
end
section Adjoint
variable {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]

set_option maxHeartbeats 800000 in
def conjG (a b : G) := a * b * a⁻¹

omit [TopologicalSpace G] in
set_option maxHeartbeats 800000 in
@[simp] theorem conjG_one (a : G) : conjG a 1 = 1 := by simp [conjG]

set_option maxHeartbeats 800000 in
theorem smooth_conjG (a : G) : ContMDiff (𝓡 d) (𝓡 d) ∞ (conjG a) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

set_option maxHeartbeats 800000 in
def Adj (a : G) : Coordinates d →L[ℝ] Coordinates d := mfderiv (𝓡 d) (𝓡 d) (conjG a) 1

set_option maxHeartbeats 800000 in
theorem smooth_Adj : ContMDiff (𝓡 d) 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates d) ∞
    (Adj (d := d) (G := G)) := by
  intro a
  let c : G → G := fun _ => 1
  have hf : ContMDiffAt ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞ (Function.uncurry conjG) (a, c a) :=
    ((contMDiffAt_fst.mul contMDiffAt_snd).mul contMDiffAt_fst.inv)
  have h := hf.mfderiv (m := ∞) conjG c contMDiffAt_const (by simp)
  rw [show (fun x => conjG x (c x)) = c from funext conjG_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with b
  have hc : c b ∈ (chartAt (Coordinates d) (c a)).source := mem_chart_source _ _
  erw [inTangentCoordinates_eq c c _ hc hc]
  have h1 := (tangentBundleCore (𝓡 d) G).coordChange_self (achart (Coordinates d) (1 : G)) (1 : G)
    (mem_chart_source _ _)
  dsimp only [c]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,h1,Adj]
  erw [ContinuousLinearMap.comp_apply,h1]

omit [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 800000 in
@[simp] theorem Adj_one : Adj (d := d) (1 : G) = ContinuousLinearMap.id ℝ _ := by
  unfold Adj
  rw [show conjG (1 : G) = id from by ext; simp [conjG],mfderiv_id]
  rfl

set_option maxHeartbeats 800000 in
theorem Adj_mul (a b : G) : Adj (d := d) (a * b) = (Adj a).comp (Adj b) := by
  unfold Adj
  rw [show conjG (a*b) = conjG a ∘ conjG b from by ext; simp [conjG,mul_assoc],
    mfderiv_comp _ ((smooth_conjG a).mdifferentiableAt (by simp))
      ((smooth_conjG b).mdifferentiableAt (by simp)), mfderiv_congr_point (conjG_one b)]
  rfl

set_option maxHeartbeats 800000 in
def br (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G] :
    Coordinates d →L[ℝ] Coordinates d →L[ℝ] Coordinates d :=
  mfderiv (𝓡 d) 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates d) (Adj (d := d)) (1 : G)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates d) M]

set_option maxHeartbeats 800000 in
def Xfield {n : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (Coordinates n) N]
    (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [MulAction G N] (p : N) : Coordinates d →L[ℝ] TangentSpace (𝓡 n) p :=
  mfderiv (𝓡 d) (𝓡 n) (fun a : G => a • p) 1

variable {n : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (Coordinates n) N]
    [IsManifold (𝓡 n) ∞ N] [MulAction G N]
    (hs : ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 n) ∞ (fun p : G × N => p.1 • p.2))
include hs

omit [LieGroup (𝓡 d) ∞ G] [IsManifold (𝓡 n) ∞ N] in
set_option maxHeartbeats 800000 in
theorem smooth_orbit (p : N) : ContMDiff (𝓡 d) (𝓡 n) ∞ (fun a : G => a • p) :=
  hs.comp (contMDiff_id.prodMk contMDiff_const)

omit [IsManifold (𝓡 n) ∞ N] in
set_option maxHeartbeats 800000 in
theorem Xfield_adj (a : G) (p : N) (v : Coordinates d) :
    Xfield G (a • p) (Adj a v) =
      mfderiv (𝓡 n) (𝓡 n) (fun q : N => a • q) p (Xfield G p v) := by
  have h₁ : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun q : N => a • q) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have h := mfderiv_comp (1 : G) ((smooth_orbit hs (a • p)).mdifferentiableAt (by simp))
    ((smooth_conjG a).mdifferentiableAt (by simp))
  have he : (fun b : G => b • a • p) ∘ conjG a =
      (fun q : N => a • q) ∘ (fun b : G => b • p) := by
    ext b
    simp [conjG,mul_smul]
  rw [mfderiv_congr he, mfderiv_comp _ (h₁.mdifferentiableAt (by simp))
    ((smooth_orbit hs p).mdifferentiableAt (by simp)),
    mfderiv_congr_point (f := fun b : G => b • a • p) (conjG_one a),
    mfderiv_congr_point (f := fun q : N => a • q) (one_smul G p)] at h
  exact DFunLike.congr_fun h.symm v

set_option maxHeartbeats 800000 in
theorem smooth_Xfield (v : Coordinates d) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun p : N => (⟨p, Xfield G p v⟩ : TangentBundle (𝓡 n) N)) := by
  let z : N → TangentBundle (𝓡 n) N := fun p => ⟨p,0⟩
  let w : TangentBundle (𝓡 d) G := ⟨1,v⟩
  have hz : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ z := contMDiff_zeroSection ℝ _
  have hw : ContMDiff (𝓡 n) (𝓡 d).tangent ∞ (fun _ : N => w) := contMDiff_const
  have H := (hs.contMDiff_tangentMap (m := ∞) (by simp)).comp
    (contMDiff_equivTangentBundleProd_symm.comp (hw.prodMk hz))
  apply H.congr
  intro p
  let ins : G → G × N := fun a => (a,p)
  have hi : MDifferentiable (𝓡 d) ((𝓡 d).prod (𝓡 n)) ins :=
    mdifferentiable_id.prodMk mdifferentiable_const
  have h := tangentMap_comp_at w (hs.mdifferentiableAt (x := ins w.1) (by simp)) (hi _)
  unfold ins at h
  rw [tangentMap_prod_left] at h
  refine Eq.trans ?_ h
  exact congrArg (fun q : N => (⟨q, (show Coordinates n from Xfield G p v)⟩ : TangentBundle (𝓡 n) N))
    (one_smul G p).symm

set_option maxHeartbeats 800000 in
theorem faithful_field [FaithfulSMul G N] [T2Space N] (v : Coordinates d)
    (hv : ∀ p : N, Xfield (d := d) (n := n) G p v = 0) : v = 0 := by
  let f (p : N) (a : G) := a • p
  have hh (p : N) : MDifferentiable (𝓡 d) (𝓡 n) (f p) :=
    (smooth_orbit hs p).mdifferentiable (by simp)
  apply orbit_inj f hh _ _ v hv
  · intro p a
    exact ⟨(fun y : N => a • y),
      (hs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp),
      funext fun b => mul_smul a b p⟩
  · exact fun a h => eq_of_smul_eq_smul (α := N) h

set_option maxHeartbeats 800000 in
theorem field_active [FaithfulSMul G N] [T2Space N]
    (ht : ∀ p q : N, ∃ a : G, a • p = q)
    {J : Submodule ℝ (Coordinates d)}
    (hj : ∀ a : G, ∀ v ∈ J, Adj a v ∈ J) (hne : J ≠ ⊥) (p : N) :
    ∃ v ∈ J, Xfield (d := d) (n := n) G p v ≠ 0 := by
  by_contra! hz
  apply hne
  apply eq_bot_iff.mpr
  intro v hv
  apply faithful_field hs
  intro q
  obtain ⟨a,rfl⟩ := ht p q
  have h := Xfield_adj hs a p (Adj a⁻¹ v)
  rw [hz _ (hj _ _ hv),map_zero,← ContinuousLinearMap.comp_apply (Adj (d := d) a) (Adj a⁻¹),← Adj_mul,
      mul_inv_cancel,Adj_one,ContinuousLinearMap.id_apply] at h
  exact h

set_option maxHeartbeats 800000 in
theorem field_variation [FaithfulSMul G N] [T2Space N] [Nonempty N]
    (g : SmoothMetric n N) {J : Submodule ℝ (Coordinates d)} (hj : n < Module.finrank ℝ J) :
    ∃ (v : J) (p q : N), g.inner p (Xfield (d := d) (n := n) G p v) (Xfield (d := d) (n := n) G p v) ≠
                         g.inner q (Xfield (d := d) (n := n) G q v) (Xfield (d := d) (n := n) G q v) := by
  obtain ⟨p⟩ := ‹Nonempty N›
  let L : J →ₗ[ℝ] Coordinates n := (Xfield (d := d) (n := n) G p).toLinearMap.comp J.subtype
  have hn : ¬Function.Injective L := fun h => hj.not_ge
    (by simpa [Coordinates] using LinearMap.finrank_le_finrank_of_injective h)
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨v,hv,hv'⟩ := hn
  have hh : ∃ q : N, Xfield (d := d) (n := n) G q v ≠ 0 := by
    by_contra! h
    exact hv' (Subtype.ext (faithful_field hs v h))
  obtain ⟨q,hq⟩ := hh
  refine ⟨v,p,q,?_⟩
  change Xfield (d := d) (n := n) G p v = 0 at hv
  rw [hv,map_zero]
  exact (g.pos q _ hq).ne
set_option maxHeartbeats 800000 in
theorem smooth_gram_fields (g : SmoothMetric n N) (u v : Coordinates d) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun p : N => g.inner p (Xfield G p u) (Xfield G p v)) := by
  let _ : RiemannianBundle (TangentSpace (𝓡 n) (M := N)) := ⟨g.toRiemannianMetric⟩
  exact (smooth_Xfield hs u).inner_bundle (smooth_Xfield hs v)

set_option maxHeartbeats 800000 in
theorem field_functions [CompactSpace G] (g : SmoothMetric n N) (v : Coordinates d) :
    ∃ f : N → C(G,ℝ), ContMDiff (𝓡 n) 𝓘(ℝ,C(G,ℝ)) ∞ f ∧
    ∀ (p : N) (a : G), f p a =
      g.inner p (Xfield G p (Adj a v)) (Xfield G p (Adj a v)) := by
  let b := Module.finBasis ℝ (Coordinates d)
  let ι := Fin (Module.finrank ℝ (Coordinates d))
  have hA : Continuous (fun a : G => Adj a v) :=
    (smooth_Adj (G := G) (d := d)).continuous.clm_apply continuous_const
  let r (i : ι) := (b.coord i).toContinuousLinearMap
  let F (i j : ι) : C(G,ℝ) :=
    ⟨fun a => (r i (Adj a v)) * (r j (Adj a v)),
     ((r i).continuous.comp hA).mul ((r j).continuous.comp hA)⟩
  let c (p : N) (i j : ι) :=
    g.inner p (Xfield G p (b i)) (Xfield G p (b j))
  refine ⟨fun p => ∑ i : ι, ∑ j : ι, c p i j • F i j,?_,?_⟩
  · exact ContMDiff.sum fun i _ => ContMDiff.sum fun j _ =>
      (smooth_gram_fields hs g (b i) (b j)).smul contMDiff_const
  · intro p a
    have hh : (∑ i : ι, r i (Adj a v) • b i) = Adj a v := b.sum_repr _
    dsimp only
    conv_rhs => rw [← hh]
    simp only [map_sum,map_smul,sum_apply,smul_apply,
      ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk,smul_eq_mul,F,c]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [g.symm]
    ring
end Adjoint
open MeasureTheory
section FunctionSpace
variable {G : Type u} [TopologicalSpace G] [CompactSpace G] [Group G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ]
    {M : Type u} [MulAction G M]

set_option maxHeartbeats 800000 in
theorem translateL2 (f : M → C(G,ℝ)) (he : ∀ (a : G) (p : M) (k : G), f (a • p) (a*k) = f p k)
    (a : G) :
    ∃ L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, (∀ v w, ⟪L v,L w⟫_ℝ = ⟪v,w⟫_ℝ) ∧
      ∀ p, ContinuousMap.toLp 2 μ ℝ (f (a • p)) = L (ContinuousMap.toLp 2 μ ℝ (f p)) := by
  have hp := measurePreserving_mul_left μ a⁻¹
  let L : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ _ hp
  refine ⟨L.toContinuousLinearMap,fun v w => L.inner_map_map v w,fun p => ?_⟩
  apply Lp.ext
  refine (ContinuousMap.coeFn_toLp μ (f (a • p))).trans (EventuallyEq.trans ?_
    (Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 μ ℝ (f p)) hp).symm)
  have h : (ContinuousMap.toLp 2 μ ℝ (f p)) =ᵐ[μ] f p := ContinuousMap.coeFn_toLp μ _
  filter_upwards [hp.quasiMeasurePreserving.ae h] with k hk
  change f (a • p) k = ContinuousMap.toLp 2 μ ℝ (f p) (a⁻¹*k)
  rw [show ContinuousMap.toLp 2 μ ℝ (f p) (a⁻¹*k) = f p (a⁻¹*k) from hk]
  simpa using he a p (a⁻¹*k)
end FunctionSpace
section AdKernel
variable {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]

set_option maxHeartbeats 800000 in
theorem deriv_Adj_apply (y v : Coordinates d) :
    mfderiv (𝓡 d) (𝓡 d) (fun a : G => Adj a y) 1 v = br G v y := by
  let L := ContinuousLinearMap.apply ℝ (Coordinates d) y
  have he : (fun a : G => Adj a y) = L ∘ Adj (d := d) := rfl
  rw [mfderiv_congr he, mfderiv_comp _ ((L.contMDiff (n := ∞)).mdifferentiableAt (by simp))
    ((smooth_Adj (d := d)).mdifferentiableAt (by simp)), L.mfderiv_eq]
  rfl

set_option maxHeartbeats 800000 in
theorem deriv_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : MDifferentiable (𝓡 d) 𝓘(ℝ,E) f)
    (v : Coordinates d) (J : Set (Coordinates d)) (hc : ∀ u ∈ J, br G v u = 0)
    (hfix : ∀ a : G, (∀ u ∈ J, Adj a u = u) → f a = f 1) :
    mfderiv (𝓡 d) 𝓘(ℝ,E) f 1 v = 0 := by
  let w : GroupLieAlgebra (𝓡 d) G := v
  let _ : LieGroup (𝓡 d) (minSmoothness ℝ 3) G := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hw : ContMDiff (𝓡 d) (𝓡 d).tangent 1
      (fun x ↦ (⟨x, mulInvariantVectorField w x⟩ : TangentBundle (𝓡 d) G)) :=
    (contMDiff_mulInvariantVectorField w).of_le (le_trans (by norm_num : (1 : WithTop ℕ∞) ≤ 2) le_minSmoothness)
  obtain ⟨γ,h0,hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (0 : ℝ)
    (x₀ := (1 : G)) hw.contMDiffAt
  obtain ⟨r,hr,hr'⟩ := isMIntegralCurveAt_iff'.mp hγ
  have ht₀ := Metric.mem_ball_self (x := (0 : ℝ)) hr
  rw [Real.ball_eq_Ioo] at ht₀ hr'
  have hg : f ∘ γ =ᶠ[𝓝 (0 : ℝ)] (fun _ => f 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    apply hfix
    intro u hu
    have hs : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun a : G => Adj a u) :=
      (smooth_Adj (d := d)).clm_apply contMDiff_const
    have hz := (deriv_Adj_apply (G := G) u v).trans (hc u hu)
    have h := orbit_constant (hs.mdifferentiable (by simp))
      (fun a => ⟨Adj a, (ContinuousLinearMap.contMDiff (Adj a) (n := ∞)).mdifferentiable (by simp),
        funext fun b => DFunLike.congr_fun (Adj_mul a b) u⟩) hz ht₀ hr' h0 ht
    simpa using h
  have h := mfderiv_comp (0 : ℝ) (hf _) hγ.hasMFDerivAt.mdifferentiableAt
  rw [hg.mfderiv_eq, mfderiv_const,hγ.hasMFDerivAt.mfderiv] at h
  have hh := DFunLike.congr_fun h.symm (1 : ℝ)
  change mfderiv (𝓡 d) 𝓘(ℝ,E) f (γ 0) ((1 : ℝ) • mulInvariantVectorField w (γ 0)) = 0 at hh
  have he : ∀ a : G, a = 1 → (mulInvariantVectorField w a : Coordinates d) = v := by
    rintro a rfl
    unfold mulInvariantVectorField
    rw [mfderiv_congr (show (fun y : G => 1 * y) = id from funext one_mul), mfderiv_id]
    rfl
  rw [one_smul,mfderiv_congr_point (f := f) h0] at hh
  let L : Coordinates d →L[ℝ] E := mfderiv (𝓡 d) 𝓘(ℝ,E) f 1
  exact (congrArg L (he (γ 0) h0)).symm.trans hh
end AdKernel
section Ideal
variable {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [CompactSpace G] [T2Space G]
    {n : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (Coordinates n) N]
    [IsManifold (𝓡 n) ∞ N] [MulAction G N] [FaithfulSMul G N] [T2Space N] [Nonempty N]

set_option maxHeartbeats 800000 in
theorem ideals_deform (g : SmoothMetric n N)
    (hs : ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 n) ∞ (fun p : G × N => p.1 • p.2))
    (hi : ∀ k : G, IsScaledPullback g g (fun x : N => k • x) 1)
    (ht : ∀ p q : N, ∃ a : G, a • p = q)
    (I J : Submodule ℝ (Coordinates d))
    (hI : ∀ a : G, ∀ v ∈ I, Adj a v ∈ I) (hJ : ∀ a : G, ∀ v ∈ J, Adj a v ∈ J)
    (hne : I ≠ ⊥) (hj : n < Module.finrank ℝ J)
    (hc : ∀ v ∈ I, ∀ u ∈ J, br G v u = 0) : deformation (G := G) g := by
  obtain ⟨u,p,q,hpq⟩ := field_variation hs g hj
  obtain ⟨f,hf,hval⟩ := field_functions hs g u
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let L : C(G,ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  let F := L ∘ f
  have hF : ContMDiff (𝓡 n) 𝓘(ℝ,Lp ℝ 2 μ) ∞ F := L.contMDiff.comp hf
  have he (a : G) (x : N) (k : G) : f (a • x) (a*k) = f x k := by
    rw [hval,hval,Adj_mul,ContinuousLinearMap.comp_apply,Xfield_adj hs]
    have hh := hi a x (Xfield G x (Adj k u.val)) (Xfield G x (Adj k u.val))
    dsimp only at hh
    rw [one_mul] at hh
    exact hh.symm
  have hneq : F p ≠ F q := by
    intro h
    have h' : f p = f q := (ContinuousMap.toLp_inj μ).mp h
    apply hpq
    simpa only [hval,Adj_one,ContinuousLinearMap.id_apply] using DFunLike.congr_fun h' (1 : G)
  refine map_deformation g hF p q hneq ?_ hi ?_ (translateL2 μ f he)
  · intro x
    obtain ⟨v,hv,hvx⟩ := field_active hs ht hI hne x
    refine ⟨_,hvx,?_⟩
    let r : G → N := fun a => a • x
    have hr := (smooth_orbit hs x).mdifferentiable (by simp)
    have h := deriv_fixed (hF.mdifferentiable (by simp) |>.comp hr) v J (hc v hv)
    have hz : ∀ a : G, (∀ w ∈ J, Adj a w = w) → (F ∘ r) a = (F ∘ r) 1 := by
      intro a ha
      simp only [Function.comp_apply,r,one_smul,F]
      apply congrArg L
      ext k
      rw [← he a x k,hval,hval,Adj_mul,ContinuousLinearMap.comp_apply,ha _ (hJ k _ u.property)]
    specialize h hz
    rw [mfderiv_comp _ (hF.mdifferentiableAt (by simp)) (hr _),
      mfderiv_congr_point (f := F) (one_smul G x)] at h
    exact h
  · intro a
    exact (hs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
end Ideal
section Skew
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
theorem second_piece {F : E × E → E} {x : E} (hf : ContDiffAt ℝ 2 F (x,x))
    {l : E → E × E} {L : E →L[ℝ] E × E} (hl : ∀ y, HasFDerivAt l L y)
    {k : E → E} {K : E →L[ℝ] E} (hk : ∀ y, HasFDerivAt k K y)
    (hx : l x = (x,x)) (h : F ∘ l =ᶠ[𝓝 x] k) (v : E) :
    fderiv ℝ (fderiv ℝ F) (x,x) (L v) (L v) = 0 := by
  let A := ContinuousLinearMap.apply ℝ E (L v)
  have hh : A ∘ fderiv ℝ F ∘ l =ᶠ[𝓝 x] (fun _ => K v) := by
    filter_upwards [h.eventuallyEq_nhds, (hl x).continuousAt.eventually
      (show ∀ᶠ t in 𝓝 (l x), ContDiffAt ℝ 2 F t from by rw [hx]; exact hf.eventually (by simp))] with y hy hy'
    have he := hy.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hy'.differentiableAt (by norm_num)) (hl y).differentiableAt,
      (hl y).fderiv,(hk y).fderiv] at he
    exact DFunLike.congr_fun he v
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (l x) := by
    rw [hx]
    exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have he := hh.fderiv_eq (𝕜 := ℝ)
  rw [(hasFDerivAt_const (𝕜 := ℝ) (K v) x).fderiv, fderiv_comp _ A.differentiableAt (hd.comp _ (hl x).differentiableAt),
      fderiv_comp _ hd (hl x).differentiableAt, A.fderiv, (hl x).fderiv,hx] at he
  exact DFunLike.congr_fun he v

set_option maxHeartbeats 800000 in
theorem second_diag {F : E × E → E} {x : E} (hf : ContDiffAt ℝ 2 F (x,x))
    (hl : ∀ᶠ y in 𝓝 x, F (y,x) = x) (hr : ∀ᶠ y in 𝓝 x, F (x,y) = y)
    (he : ∀ᶠ y in 𝓝 x, F (y,y) = y) (v : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun y => F (z,y)) x v) x v = 0 := by
  let A := ContinuousLinearMap.apply ℝ E (show E × E from (0,v))
  have hh : (fun z => fderiv ℝ (fun y => F (z,y)) x v) =ᶠ[𝓝 x]
      A ∘ fderiv ℝ F ∘ (fun z => (z,x)) := by
    have ht : ContinuousAt (fun z => (z,x)) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.eventually (hf.eventually (by simp))] with z hz
    have h := (hz.differentiableAt (by norm_num)).hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) z x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    change fderiv ℝ (F ∘ fun y => (z,y)) x v = _
    rw [h.fderiv]
    rfl
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd' := hd.hasFDerivAt.comp (f := fun z => (z,x)) x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) x x))
  rw [hh.fderiv_eq,(A.hasFDerivAt.comp x hd').fderiv]
  let B := fderiv ℝ (fderiv ℝ F) (x,x)
  change B (v,0) (0,v) = 0
  have hl' : B (v,0) (v,0) = 0 :=
    second_piece hf (fun y => (hasFDerivAt_id y).prodMk (hasFDerivAt_const (𝕜 := ℝ) x y))
      (fun y => hasFDerivAt_const (𝕜 := ℝ) x y) rfl hl v
  have hr' : B (0,v) (0,v) = 0 :=
    second_piece hf (fun y => (hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id y))
      (fun y => hasFDerivAt_id y) rfl hr v
  have he' : B (v,v) (v,v) = 0 :=
    second_piece hf (fun y => (hasFDerivAt_id y).prodMk (hasFDerivAt_id y))
      (fun y => hasFDerivAt_id y) rfl he v
  have hs : B (0,v) (v,0) = B (v,0) (0,v) := hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) _ _
  rw [show (v,v) = (v,0) + (0,v) from by simp] at he'
  simp only [map_add,add_apply,hl',hr',hs,zero_add,add_zero] at he'
  rw [← two_smul ℝ] at he'
  exact (smul_eq_zero.mp he').resolve_left (by norm_num)

end Skew
section Bracket
variable {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]

set_option maxHeartbeats 800000 in
theorem br_diag (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] (v : Coordinates d) : br G v v = 0 := by
  let e := chartAt (Coordinates d) (1 : G)
  let x := e (1 : G)
  have hx : (1 : G) ∈ e.source := mem_chart_source _ _
  have he : e.symm x = 1 := e.left_inv hx
  have ht := e.open_target.mem_nhds (e.map_source hx)
  let F (p : Coordinates d × Coordinates d) := e (conjG (e.symm p.1) (e.symm p.2))
  have hf : ContDiffAt ℝ 2 F (x,x) := by
    have hi : ContMDiffAt (𝓡 d) (𝓡 d) ∞ e.symm x := contMDiffOn_chart_symm.contMDiffAt ht
    have ha : ContMDiffAt (𝓡 d) (𝓡 d) ∞ e (conjG (e.symm x) (e.symm x)) := by
      rw [he,conjG_one]
      exact contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hx)
    have h1 : ContMDiffAt 𝓘(ℝ,Coordinates d × Coordinates d) (𝓡 d) ∞
        (fun p => e.symm p.1) (x,x) :=
      hi.comp (f := Prod.fst) (x,x) (contDiff_fst.contDiffAt.contMDiffAt)
    have h2 : ContMDiffAt 𝓘(ℝ,Coordinates d × Coordinates d) (𝓡 d) ∞
        (fun p => e.symm p.2) (x,x) :=
      hi.comp (f := Prod.snd) (x,x) (contDiff_snd.contDiffAt.contMDiffAt)
    have h : ContMDiffAt 𝓘(ℝ,Coordinates d × Coordinates d) (𝓡 d) ∞ F (x,x) :=
      ha.comp (f := fun p : Coordinates d × Coordinates d => conjG (e.symm p.1) (e.symm p.2)) _ ((h1.mul h2).mul h1.inv)
    exact h.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hl : ∀ᶠ y in 𝓝 x, F (y,x) = x := by
    filter_upwards with y
    dsimp only [F]
    rw [he,conjG_one]
  have hr : ∀ᶠ y in 𝓝 x, F (x,y) = y := by
    filter_upwards [ht] with y hy
    simp [F,he,conjG,e.right_inv hy]
  have hdiag : ∀ᶠ y in 𝓝 x, F (y,y) = y := by
    filter_upwards [ht] with y hy
    simp [F,conjG,e.right_inv hy]
  have heq : (fun z => fderiv ℝ (fun y => F (z,y)) x v) =
      (fun z => Adj (e.symm z) v) := by
    funext z
    unfold Adj
    rw [((smooth_conjG _).mdifferentiableAt (by simp)).mfderiv]
    unfold writtenInExtChartAt
    simp only [conjG_one, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have h0 := second_diag hf hl hr hdiag v
  rw [heq] at h0
  have hs : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun a : G => Adj a v) :=
    (smooth_Adj (d := d)).clm_apply contMDiff_const
  rw [← deriv_Adj_apply, (hs.mdifferentiableAt (by simp)).mfderiv]
  unfold writtenInExtChartAt
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact h0

set_option maxHeartbeats 800000 in
theorem br_anti (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] (v w : Coordinates d) : br G v w = -br G w v := by
  have h := br_diag G (v+w)
  simp only [map_add,add_apply,br_diag,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

end Bracket
open MeasureTheory
section Complement
variable {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]

set_option maxHeartbeats 800000 in
def stable (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    (J : Submodule ℝ (Coordinates d)) : Prop := ∀ a : G, ∀ v ∈ J, Adj a v ∈ J

set_option maxHeartbeats 800000 in
theorem br_mem {J : Submodule ℝ (Coordinates d)} (hj : stable G J) (v u : Coordinates d)
    (hu : u ∈ J) : br G v u ∈ J := by
  let f (a : G) := Adj a u
  have hf : ContMDiff (𝓡 d) (𝓡 d) ∞ f := (smooth_Adj (d := d)).clm_apply contMDiff_const
  have he : J.starProjection ∘ f = f :=
    funext fun a => Submodule.starProjection_eq_self_iff.mpr (hj a _ hu)
  have h := mfderiv_comp (1 : G) ((J.starProjection.contMDiff (n := ∞)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [mfderiv_congr he,J.starProjection.mfderiv_eq] at h
  rw [← deriv_Adj_apply]
  exact Submodule.starProjection_eq_self_iff.mp (DFunLike.congr_fun h.symm v)

set_option maxHeartbeats 800000 in
theorem stable_complement [T2Space G] [CompactSpace G]
    {J : Submodule ℝ (Coordinates d)} (hj : stable G J) :
    ∃ K : Submodule ℝ (Coordinates d), stable G K ∧ Disjoint J K ∧
      d ≤ Module.finrank ℝ J + Module.finrank ℝ K := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let P (a : G) := (Adj a).comp (J.starProjection.comp (Adj a⁻¹))
  have ha := (smooth_Adj (G := G) (d := d)).continuous
  have hp : Continuous P := ha.clm_comp (continuous_const.clm_comp (ha.comp continuous_inv))
  have hi : Integrable P μ := hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv (v : Coordinates d) : Integrable (fun a => P a v) μ :=
    (hp.clm_apply continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let R := ∫ a, P a ∂μ
  have hr (v : Coordinates d) : R v = ∫ a, P a v ∂μ := ContinuousLinearMap.integral_apply hi v
  have hJ : LinearMap.range R.toLinearMap ≤ J := by
    rintro _ ⟨v,rfl⟩
    change R v ∈ J
    rw [hr,← Submodule.starProjection_eq_self_iff,← J.starProjection.integral_comp_comm (hv v)]
    exact integral_congr_ae (Eventually.of_forall fun a =>
      Submodule.starProjection_eq_self_iff.mpr (hj a _ (J.starProjection_apply_mem _)))
  have hR (v : Coordinates d) (h : v ∈ J) : R v = μ.real univ • v := by
    have he (a : G) : P a v = v := by
      change Adj a (J.starProjection (Adj a⁻¹ v)) = v
      rw [Submodule.starProjection_eq_self_iff.mpr (hj _ _ h),
        ← ContinuousLinearMap.comp_apply,← Adj_mul,mul_inv_cancel,Adj_one,ContinuousLinearMap.id_apply]
    simp [hr,he,integral_const]
  refine ⟨LinearMap.ker R.toLinearMap,?_,?_,?_⟩
  · intro b v h
    change R v = 0 at h
    change R (Adj b v) = 0
    rw [hr,← integral_mul_left_eq_self (fun a => P a (Adj b v)) b]
    have he (a : G) : P (b*a) (Adj b v) = Adj b (P a v) := by
      simp only [P,ContinuousLinearMap.comp_apply,mul_inv_rev,Adj_mul]
      have hb : Adj b⁻¹ (Adj b v) = v := by
        rw [← ContinuousLinearMap.comp_apply,← Adj_mul,inv_mul_cancel,Adj_one,ContinuousLinearMap.id_apply]
      rw [hb]
    simp_rw [he]
    rw [(Adj b).integral_comp_comm (hv v),← hr,h,map_zero]
  · apply Submodule.disjoint_def.mpr
    intro v h h'
    change R v = 0 at h'
    rw [hR v h] at h'
    have hpos : 0 < μ.real univ := ENNReal.toReal_pos (NeZero.ne (μ univ)) (measure_ne_top _ _)
    exact (smul_eq_zero.mp h').resolve_left hpos.ne'
  · have h := R.toLinearMap.finrank_range_add_finrank_ker
    rw [show Module.finrank ℝ (Coordinates d) = d by simp [Coordinates]] at h
    exact h.ge.trans (Nat.add_le_add_right (Submodule.finrank_mono hJ) _)
end Complement
-- 对传递作用，利用伴随表示的不变子空间构造等变变形。
section ReductionLie
variable {d n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [CompactSpace G] [T2Space G]
    {N : Type u} [TopologicalSpace N] [ChartedSpace (Coordinates n) N]
    [IsManifold (𝓡 n) ∞ N] [MulAction G N] [FaithfulSMul G N] [T2Space N] [Nonempty N]

set_option maxHeartbeats 800000 in
def simpleAd (d : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G] :=
  ∀ J : Submodule ℝ (Coordinates d), stable G J → J = ⊥ ∨ J = ⊤

set_option maxHeartbeats 800000 in
theorem reducible_deform (g : SmoothMetric n N) (hd : n+n < d)
    (hs : ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 n) ∞ (fun p : G × N => p.1 • p.2))
    (hi : ∀ k : G, IsScaledPullback g g (fun x : N => k • x) 1)
    (ht : ∀ p q : N, ∃ a : G, a • p = q)
    (h : ¬ simpleAd d G) : deformation (G := G) g := by
  unfold simpleAd at h
  push Not at h
  obtain ⟨J,hJ,hne,htop⟩ := h
  obtain ⟨K,hK,hdis,hsize⟩ := stable_complement hJ
  have hc (v : Coordinates d) (hv : v ∈ J) (w : Coordinates d) (hw : w ∈ K) :
      br G v w = 0 := by
    refine Submodule.disjoint_def.mp hdis _ ?_ (br_mem hK v w hw)
    rw [br_anti]
    exact J.neg_mem (br_mem hJ _ _ hv)
  by_cases hj : n < Module.finrank ℝ J
  · have hk : K ≠ ⊥ := by
      rintro rfl
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
      simp [Coordinates] at hlt hsize
      omega
    exact ideals_deform g hs hi ht K J hK hJ hk hj fun v hv w hw => by
      rw [br_anti,hc w hw v hv,neg_zero]
  · exact ideals_deform g hs hi ht J K hJ hK hne (by omega) hc
end ReductionLie
section Rank
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
theorem along_kernel {g : E → F} {s : Set E} (hs : Convex ℝ s)
    {L : E →L[ℝ] F}
    (hd : ∀ z ∈ s, DifferentiableAt ℝ g z ∧ ∀ v, L v = 0 → fderiv ℝ g z v = 0)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (he : L y = L x) : g y = g x := by
  let c (t : ℝ) := x + t • (y-x)
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t ∈ s := by
    have h := hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert h using 1
    unfold c
    module
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (g ∘ c) 0 (Icc (0 : ℝ) 1) t := by
    obtain ⟨ha,hb⟩ := hd _ (hc t ht)
    have h' : HasDerivAt c (y-x) t := by
      simpa [c] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
    have hh := ha.hasFDerivAt.comp_hasDerivAt t h'
    rw [hb _ (by rw [map_sub,he,sub_self])] at hh
    exact hh.hasDerivWithinAt
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : F)) (C := 0) h (by simp) (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
  simpa [c,sub_eq_zero] using hh

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

set_option maxHeartbeats 800000 in
theorem partial_inverse (L : E →L[ℝ] F) :
    ∃ T : F →L[ℝ] E, ∀ v, L (T (L v)) = L v := by
  let l := L.toLinearMap
  obtain ⟨a,ha⟩ := l.rangeRestrict.exists_rightInverse_of_surjective l.range_rangeRestrict
  obtain ⟨b,hb⟩ := (LinearMap.range l).subtype.exists_leftInverse_of_injective
    (LinearMap.range l).ker_subtype
  refine ⟨(a.comp b).toContinuousLinearMap,fun v => ?_⟩
  change l (a (b ((LinearMap.range l).subtype (l.rangeRestrict v)))) = l v
  rw [show b ((LinearMap.range l).subtype (l.rangeRestrict v)) = l.rangeRestrict v from
    LinearMap.congr_fun hb _]
  exact congrArg (fun w : LinearMap.range l => (w : F)) (LinearMap.congr_fun ha (l.rangeRestrict v))

set_option maxHeartbeats 800000 in
def dimIm (L : E →L[ℝ] F) := Module.finrank ℝ (LinearMap.range L.toLinearMap)

omit [FiniteDimensional ℝ F] in
set_option maxHeartbeats 800000 in
theorem kernel_condition (L D : E →L[ℝ] F) (P : F →L[ℝ] F) (h : P.comp D = L)
    (hr : dimIm D ≤ dimIm L) (v : E) (hv : L v = 0) : D v = 0 := by
  have he : LinearMap.ker D.toLinearMap = LinearMap.ker L.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro w hw
      change D w = 0 at hw
      change L w = 0
      rw [← h,ContinuousLinearMap.comp_apply,hw,map_zero]
    · have ha := D.toLinearMap.finrank_range_add_finrank_ker
      have hb := L.toLinearMap.finrank_range_add_finrank_ker
      unfold dimIm at hr
      omega
  change v ∈ LinearMap.ker D.toLinearMap
  rw [he]
  exact hv

set_option maxHeartbeats 800000 in
theorem local_surj {f : E → F} {x : E} (hf : ContDiffAt ℝ 1 f x)
    (ho : ∀ s ∈ 𝓝 x, f '' s ∈ 𝓝 (f x))
    (hr : ∀ᶠ y in 𝓝 x, dimIm (fderiv ℝ f y) ≤ dimIm (fderiv ℝ f x)) :
    Function.Surjective (fderiv ℝ f x) := by
  let L := fderiv ℝ f x
  obtain ⟨T,hT⟩ := partial_inverse L
  let P := L.comp T
  let H (z : E) := z + T (f z - L z)
  have hh : ContDiffAt ℝ 1 H x :=
    contDiffAt_id.add (T.contDiff.contDiffAt.comp x (hf.sub L.contDiff.contDiffAt))
  have hH : HasFDerivAt H (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).add
      (T.hasFDerivAt.comp x ((hf.differentiableAt (by simp)).hasFDerivAt.sub L.hasFDerivAt))
    simp only [L,sub_self,ContinuousLinearMap.comp_zero,add_zero] at h
    exact h
  let e := hh.toOpenPartialHomeomorph H hH (by simp)
  have hx : x ∈ e.source := hh.mem_toOpenPartialHomeomorph_source hH (by simp)
  have hy : H x ∈ e.target := e.map_source hx
  have he : e.symm (H x) = x := e.left_inv hx
  have hi : ContDiffAt ℝ 1 e.symm (H x) := hh.to_localInverse hH (by simp)
  let g := f ∘ e.symm
  have hP : P ∘ g =ᶠ[𝓝 (H x)] L := by
    filter_upwards [e.open_target.mem_nhds hy] with y hy'
    have h : H (e.symm y) = y := e.right_inv hy'
    change L (T (f (e.symm y))) = L y
    conv_rhs => rw [← h]
    simp only [H,map_add,map_sub,hT]
    abel
  have h1 : ∀ᶠ y in 𝓝 (H x), DifferentiableAt ℝ g y ∧ ∀ v, L v = 0 → fderiv ℝ g y v = 0 := by
    have ha : Tendsto e.symm (𝓝 (H x)) (𝓝 x) := by
      have ha := hi.continuousAt.tendsto
      rw [he] at ha
      exact ha
    filter_upwards [ha.eventually hr,ha.eventually (hf.eventually (by simp)),
      hi.eventually (by simp),hP.eventuallyEq_nhds] with y hy1 hy2 hy3 hy4
    have hg : DifferentiableAt ℝ g y :=
      (hy2.differentiableAt (by simp)).comp _ (hy3.differentiableAt (by simp))
    have hd := hy4.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ P.differentiableAt hg,P.fderiv,L.fderiv] at hd
    refine ⟨hg,kernel_condition L _ P hd ?_⟩
    apply le_trans _ hy1
    unfold g dimIm
    rw [fderiv_comp _ (hy2.differentiableAt (by simp)) (hy3.differentiableAt (by simp))]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (h1.and hP : _ ∈ 𝓝 (H x))
  let s := e.source ∩ H ⁻¹' ball (H x) r
  have hs : s ∈ 𝓝 x := inter_mem (e.open_source.mem_nhds hx)
    (hh.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr))
  have hinj : ∀ w, P w = 0 → w = 0 := by
    intro w hw
    have ha : ContinuousAt (fun t : ℝ => f x + t • w) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, f x + t • w ∈ f '' s := by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      exact ha.preimage_mem_nhds (by simpa using ho s hs)
    obtain ⟨t,⟨z,hz,heq⟩,ht⟩ := (ht.and self_mem_nhdsWithin).exists
    have hz' : H z ∈ ball (H x) r := hz.2
    have hgz : g (H z) = f z := congrArg f (e.left_inv hz.1)
    have hgx : g (H x) = f x := congrArg f he
    have hL : L (H z) = L (H x) := by
      have h₁ : P (g (H z)) = L (H z) := (hball hz').2
      have h₂ : P (g (H x)) = L (H x) := (hball (mem_ball_self hr)).2
      rw [← h₁,← h₂,hgz,hgx,heq,map_add,map_smul,hw,smul_zero,add_zero]
    have hz0 := along_kernel (convex_ball _ _) (fun y hy => (hball hy).1)
      (mem_ball_self hr) hz' hL
    rw [hgz,hgx,heq,add_eq_left] at hz0
    exact (smul_eq_zero.mp hz0).resolve_left (ne_of_gt ht)
  exact fun v => ⟨T v, sub_eq_zero.mp (hinj (P v - v) (by
    rw [map_sub]; exact sub_eq_zero.mpr (hT (T v))))⟩
end Rank
section Sub
variable {d n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [CompactSpace G] [T2Space G]
    {N : Type u} [TopologicalSpace N] [ChartedSpace (Coordinates n) N]
    [IsManifold (𝓡 n) ∞ N] [MulAction G N] [T2Space N] [CompactSpace N]

set_option maxHeartbeats 800000 in
theorem dimIm_bound (L : Coordinates d →L[ℝ] Coordinates n)
    (A : Coordinates n →L[ℝ] Coordinates n) (B : Coordinates d →L[ℝ] Coordinates d) :
    dimIm (A.comp (L.comp B)) ≤ dimIm L := by
  change Module.finrank ℝ (LinearMap.range (A.toLinearMap.comp (L.comp B).toLinearMap)) ≤ _
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

omit [T2Space G] in
set_option maxHeartbeats 800000 in
theorem Xfield_onto
    (hs : ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 n) ∞ (fun p : G × N => p.1 • p.2))
    (ht : ∀ p q : N, ∃ a : G, a • p = q) (p : N) :
    Function.Surjective (mfderiv (𝓡 d) (𝓡 n) (fun a : G => a • p) 1) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : ContinuousSMul G N := ⟨hs.continuous⟩
  let _ : MulAction.IsPretransitive G N := ⟨ht⟩
  let f (a : G) := a • p
  have hf : ContMDiff (𝓡 d) (𝓡 n) ∞ f := hs.comp (contMDiff_id.prodMk contMDiff_const)
  let e := chartAt (Coordinates d) (1 : G)
  let b := chartAt (Coordinates n) (f 1)
  let x := e (1 : G)
  let F := b ∘ f ∘ e.symm
  have hx : (1 : G) ∈ e.source := mem_chart_source _ _
  have he : e.symm x = 1 := e.left_inv hx
  have hp : f 1 ∈ b.source := mem_chart_source _ _
  have hx' : x ∈ e.target := e.map_source hx
  have h1 : f (e.symm x) ∈ b.source := by rw [he]; exact hp
  have hi : ContMDiffAt (𝓡 d) (𝓡 d) ∞ e.symm x :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hx')
  have hb : ContMDiffAt (𝓡 n) (𝓡 n) ∞ b (f (e.symm x)) :=
    contMDiffOn_chart.contMDiffAt (b.open_source.mem_nhds h1)
  have hF : ContDiffAt ℝ 1 F x :=
    (hb.comp (f := f ∘ e.symm) x ((hf _).comp x hi)).contDiffAt.of_le (by simp)
  have ho : ∀ s ∈ 𝓝 x, F '' s ∈ 𝓝 (F x) := by
    intro s hs'
    have hfo : IsOpenMap f := isOpenMap_smul_of_sigmaCompact p
    unfold F
    rw [image_comp, image_comp]
    exact b.image_mem_nhds h1 (hfo.image_mem_nhds (e.symm.image_mem_nhds hx' hs'))
  have h0 : (mfderiv (𝓡 d) (𝓡 n) f 1 : Coordinates d →L[ℝ] Coordinates n) =
      fderiv ℝ F x := by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv]
    simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ]
    rfl
  suffices h : Function.Surjective (fderiv ℝ F x) by
    intro v
    obtain ⟨w,hw⟩ := h v
    exact ⟨w,(DFunLike.congr_fun h0 w).trans hw⟩
  apply local_surj hF ho
  have hy : ∀ᶠ y in 𝓝 x, f (e.symm y) ∈ b.source :=
    ((hf.continuous.continuousAt.comp hi.continuousAt).preimage_mem_nhds
      (b.open_source.mem_nhds h1))
  filter_upwards [e.open_target.mem_nhds hx',hy] with y hy₁ hy₂
  let a := e.symm y
  let A : N → Coordinates n := fun q => b (a • q)
  let B : Coordinates d → G := fun z => a⁻¹ * e.symm z
  have hB : B y = 1 := inv_mul_cancel a
  have hA : a • f (B y) ∈ b.source := by rw [hB]; simpa [f,a]
  have ha : ContMDiffAt (𝓡 n) (𝓡 n) ∞ A (f (B y)) := by
    have h' : ContMDiffAt (𝓡 n) (𝓡 n) ∞ b (a • f (B y)) :=
      contMDiffOn_chart.contMDiffAt (b.open_source.mem_nhds hA)
    exact h'.comp (f := fun z : N => a • z) (f (B y)) (hs.comp (contMDiff_const.prodMk contMDiff_id) _)
  have hc : ContMDiffAt (𝓡 d) (𝓡 d) ∞ B y :=
    contMDiffAt_const.mul (contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hy₁))
  have hABC : F = A ∘ f ∘ B := by
    funext z
    simp [A,B,F,f,mul_smul]
  rw [← mfderiv_eq_fderiv,mfderiv_congr hABC,
    mfderiv_comp y (ha.mdifferentiableAt (by simp))
      ((hf.mdifferentiableAt (by simp)).comp y (hc.mdifferentiableAt (by simp))),
    mfderiv_comp y (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)),
    mfderiv_congr_point (f := f) hB,← h0]
  exact dimIm_bound _ _ _
end Sub
set_option maxHeartbeats 800000 in
theorem disprove_of_no_simple_action [T2Space M] [ConnectedSpace M] [CompactSpace M]
    (g₀ : SmoothMetric n M) (h₀ : IsSymmetric g₀) (hi : ¬HasLocalProduct g₀)
    {d : ℕ} (hn : 1 < n) (hd : n+n < d) (g₁ : SmoothMetric n M) (h₁ : AdmitsIsometryAction.{u,u} g₁ d)
    (hdef : ∀ (e : ℕ), d ≤ e →
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
        [ConnectedSpace G] [ChartedSpace (Coordinates e) G] [LieGroup (𝓡 e) ∞ G] [MulAction G M] [FaithfulSMul G M],
        ContMDiff ((𝓡 e).prod (𝓡 n)) (𝓡 n) ∞ (fun p : G × M => p.1 • p.2) →
        (∀ x y : M, ∃ a : G, a • x = y) →
        (∀ p : M, Function.Surjective (Xfield (n := n) (d := e) G p)) → ¬simpleAd e G) :
    ¬ (type_of% @OMA.S_mo_433914.main.{u}) := by
  intro conjecture
  obtain ⟨g,hg,hunique⟩ := conjecture n M ⟨g₀,h₀,hi⟩
  have hle := (le_dim h₁).trans (hg g₁)
  obtain ⟨G,hG,ht,h₂,hc,hcon,hch,hl,hm,hfaith,hs,hiso⟩ := connected_action (realized ((Nat.zero_le _).trans_lt (hd.trans_le hle)))
  have h : deformation (G := G) g := by
    by_cases h : ∀ x y : M, ∃ a : G, a • x = y
    · exact reducible_deform g (hd.trans_le hle) hs hiso h (hdef _ hle G hs h (Xfield_onto hs h))
    · exact nontransitive g hn hs hiso h
  obtain ⟨q,hq,hqi,hk,f,x,y,hf,hne,hdf⟩ := h
  apply obstruction g q hq hk hf x y hne hdf
  intro t ht'
  apply hunique
  apply max_preserved hg
  refine ⟨G,hG,ht,h₂,hc,hch,inferInstance,hl,hm,hfaith,hs,?_⟩
  intro k z v w
  dsimp only
  have h := hiso k z v w
  have h' := hqi k z v w
  dsimp only at h h'
  rw [one_mul] at h h'
  rw [expand_inner,expand_inner,h,h',one_mul]
end
end Symmetry

open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open OMA.S_mo_433914
noncomputable section
namespace Symmetry
universe u
section Differential
variable {d : ℕ} {G : Type u} [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 600000 in
def diff (f : G → V) (p : G) : Coordinates d →L[ℝ] V := mfderiv (𝓡 d) 𝓘(ℝ,V) f p

set_option maxHeartbeats 600000 in
theorem chart_diff {f : G → V} {p : G}
    (hf : MDifferentiableAt (𝓡 d) 𝓘(ℝ,V) f p) :
    HasFDerivAt (f ∘ (chartAt (Coordinates d) p).symm) (diff (d := d) f p)
      (chartAt (Coordinates d) p p) := by
  have hh := hf.hasMFDerivAt.2
  erw [modelWithCornersSelf_coe,range_id,hasFDerivWithinAt_univ] at hh
  exact hh

set_option maxHeartbeats 600000 in
theorem diff_eval {f : G → V →L[ℝ] W} {h : G → V}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ,V →L[ℝ] W) ∞ f) (hh : ContMDiff (𝓡 d) 𝓘(ℝ,V) ∞ h)
    (p : G) (v : Coordinates d) :
    diff (fun a => f a (h a)) p v = f p (diff h p v) + diff f p v (h p) := by
  have h₁ := chart_diff (hf.mdifferentiableAt (x := p) (by simp))
  have h₂ := chart_diff (hh.mdifferentiableAt (x := p) (by simp))
  have h₃ := chart_diff ((hf.clm_apply hh).mdifferentiableAt (x := p) (by simp))
  have hd := DFunLike.congr_fun (h₃.unique (h₁.clm_apply h₂)) v
  simpa only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,(chartAt (Coordinates d) p).left_inv (mem_chart_source _ _)] using hd

set_option maxHeartbeats 600000 in
theorem diff_linear (L : V →L[ℝ] W) {f : G → V}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ,V) ∞ f) (p : G) (v : Coordinates d) :
    diff (fun a => L (f a)) p v = L (diff f p v) := by
  unfold diff
  change mfderiv (𝓡 d) 𝓘(ℝ,W) (L ∘ f) p v = _
  rw [mfderiv_comp _ L.mdifferentiableAt (hf.mdifferentiableAt (by simp)),L.mfderiv_eq]
  rfl

set_option maxHeartbeats 600000 in
theorem diff_const [IsManifold (𝓡 d) ∞ G] [PreconnectedSpace G]
    {f : G → V} (hf : ContMDiff (𝓡 d) 𝓘(ℝ,V) ∞ f)
    (hz : ∀ p, ∀ v : Coordinates d, diff f p v = 0) (p q : G) : f p = f q := by
  have ho : IsOpen (f ⁻¹' {f q}) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    let e := chartAt (Coordinates d) x
    have hx' : x ∈ e.source := mem_chart_source _ _
    have ha (y : Coordinates d) (hy : y ∈ e.target) :
        HasFDerivAt (f ∘ e.symm) (0 : Coordinates d →L[ℝ] V) y := by
      have he : ContMDiffAt (𝓡 d) (𝓡 d) ∞ e.symm y :=
        contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hy)
      have hh := (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
        (he.mdifferentiableAt (by simp)).hasMFDerivAt
      have h0 : mfderiv (𝓡 d) 𝓘(ℝ,V) f (e.symm y) = 0 := ContinuousLinearMap.ext (hz _)
      rw [h0,ContinuousLinearMap.zero_comp] at hh
      have h := hh.mfderiv
      rw [mfderiv_eq_fderiv] at h
      exact h ▸ hh.mdifferentiableAt.differentiableAt.hasFDerivAt
    have hh := e.open_target.isOpen_inter_preimage_of_fderiv_eq_zero
      (fun y hy => (ha y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (ha y hy).fderiv) {f q}
    have he : e x ∈ e.target ∩ (f ∘ e.symm) ⁻¹' {f q} :=
      ⟨e.map_source hx', by simpa only [mem_preimage,Function.comp_apply,e.left_inv hx'] using hx⟩
    filter_upwards [e.open_source.mem_nhds hx',
      (e.continuousAt hx').preimage_mem_nhds (hh.mem_nhds he)] with y hy h
    simpa only [mem_preimage,Function.comp_apply,e.left_inv hy] using h.2
  have hall := IsClopen.eq_univ (s := f ⁻¹' {f q})
    ⟨isClosed_singleton.preimage hf.continuous,ho⟩ ⟨q,rfl⟩
  exact show p ∈ f ⁻¹' {f q} from by rw [hall]; trivial

variable [Group G] [LieGroup (𝓡 d) ∞ G]

set_option maxHeartbeats 600000 in
theorem diff_right_const [PreconnectedSpace G] {f : G → V}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ,V) ∞ f)
    (hz : ∀ p, ∀ v : Coordinates d, diff (fun t : G => f (t*p)) 1 v = 0) (p q : G) :
    f p = f q := by
  apply diff_const hf _ p q
  intro a v
  let r : G → G := fun t => t * a
  let s : G → G := fun t => t * a⁻¹
  have hr : ContMDiff (𝓡 d) (𝓡 d) ∞ r := contMDiff_id.mul contMDiff_const
  have hs : ContMDiff (𝓡 d) (𝓡 d) ∞ s := contMDiff_id.mul contMDiff_const
  have he : f = (f ∘ r) ∘ s := by ext; simp [r,s]
  have ha : s a = 1 := mul_inv_cancel a
  unfold diff
  conv_lhs => rw [mfderiv_congr he,mfderiv_comp _ ((hf.comp hr).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)),mfderiv_congr_point (f := f ∘ r) ha]
  exact hz a _

end Differential
section Covariance
variable {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]

set_option maxHeartbeats 600000 in
theorem Adj_apply (a b : G) (v : Coordinates d) :
    Adj (a*b) v = Adj a (Adj b v) := DFunLike.congr_fun (Adj_mul a b) v

set_option maxHeartbeats 600000 in
theorem Adj_br (a : G) (v w : Coordinates d) :
    br G (Adj a v) (Adj a w) = Adj a (br G v w) := by
  let F (v : Coordinates d) (a : G) := Adj a v
  have hf (v : Coordinates d) : ContMDiff (𝓡 d) (𝓡 d) ∞ (F v) :=
    (smooth_Adj (d := d)).clm_apply contMDiff_const
  have he : F (Adj a w) ∘ conjG a = Adj a ∘ F w := by
    funext b
    simp only [F,Function.comp_apply,conjG,← Adj_apply,mul_assoc,
      inv_mul_cancel,mul_one]
  have hh := mfderiv_comp (1 : G) ((hf (Adj a w)).mdifferentiableAt (by simp))
    ((smooth_conjG a).mdifferentiableAt (by simp))
  rw [mfderiv_congr he,mfderiv_comp _ (Adj a).mdifferentiableAt ((hf w).mdifferentiableAt (by simp)),
    (Adj a).mfderiv_eq,mfderiv_congr_point (f := F (Adj a w)) (conjG_one a)] at hh
  rw [← deriv_Adj_apply,← deriv_Adj_apply]
  exact DFunLike.congr_fun hh.symm v

set_option maxHeartbeats 600000 in
theorem dual_zero [ConnectedSpace G] (hs : simpleAd d G) (hd : 1 < d)
    (L : Coordinates d →L[ℝ] ℝ) (hz : ∀ v w, L (br G v w) = 0) : L = 0 := by
  have hK : stable G (LinearMap.ker L.toLinearMap) := by
    intro a v hv
    let f (t : G) := L (Adj t v)
    have hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f :=
      L.contMDiff.comp ((smooth_Adj (d := d)).clm_apply contMDiff_const)
    have hc (b : G) (w : Coordinates d) : diff (fun t : G => f (t*b)) 1 w = 0 := by
      have he : (fun t : G => f (t*b)) = fun t : G => L (Adj t (Adj b v)) :=
        funext fun t => congrArg L (Adj_apply t b v)
      rw [he,diff_linear L ((smooth_Adj (d := d)).clm_apply contMDiff_const)]
      exact (congrArg L (deriv_Adj_apply (G := G) (Adj b v) w)).trans (hz _ _)
    have h := diff_right_const hf hc a 1
    change L (Adj a v) = 0
    simpa only [f,Adj_one,ContinuousLinearMap.id_apply,show L v = 0 from hv] using h
  rcases hs _ hK with he | he
  · have h := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    exact (hd.not_ge (by simpa [Coordinates] using h)).elim
  · exact ContinuousLinearMap.ext fun v => show v ∈ LinearMap.ker L.toLinearMap from he.symm ▸ Submodule.mem_top
end Covariance
open MeasureTheory
section Retraction
open ContinuousLinearMap
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
abbrev DualC (d : ℕ) := Coordinates d →L[ℝ] ℝ
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
abbrev PairC (d : ℕ) := Coordinates d →L[ℝ] DualC d
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
abbrev TriC (d : ℕ) := Coordinates d →L[ℝ] PairC d
variable {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
def cob (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G] :
    DualC d →ₗ[ℝ] PairC d where
  toFun L := (L.postcomp (Coordinates d)).comp (br G)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
def act₂ (A : Coordinates d →L[ℝ] Coordinates d) (B : PairC d) : PairC d :=
  (A.precomp ℝ).comp (B.comp A)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem act₂_apply (A : Coordinates d →L[ℝ] Coordinates d) (B : PairC d) (x y : Coordinates d) :
    act₂ A B x y = B (A x) (A y) := rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem smooth_act₂ (B : PairC d) :
    ContMDiff (𝓡 d) 𝓘(ℝ,PairC d) ∞ (fun a : G => act₂ (Adj a) B) := by
  have h := smooth_Adj (G := G) (d := d)
  exact (h.clm_precomp (F₃ := ℝ)).clm_comp (contMDiff_const.clm_comp h)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
def promote {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (l : E →ₗ[ℝ] F) : E →L[ℝ] F := l.toContinuousLinearMap

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem split_inj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (l : E →ₗ[ℝ] F) (hl : Function.Injective l) :
    ∃ j : F →L[ℝ] E, ∀ x, j (l x) = x := by
  obtain ⟨j,hj⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hl)
  exact ⟨j.toContinuousLinearMap,LinearMap.congr_fun hj⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem exists_ret [T2Space G] [CompactSpace G] [ConnectedSpace G]
    (hs : simpleAd d G) (hd : 1 < d) :
    ∃ R : PairC d →L[ℝ] DualC d, (∀ L : DualC d, R (cob G L) = L) ∧
      ∀ (a : G) (B : PairC d) (v : Coordinates d), R (act₂ (Adj a) B) v = R B (Adj a v) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  have hpos : 0 < μ.real univ := ENNReal.toReal_pos (NeZero.ne (μ univ)) (measure_ne_top _ _)
  have hj : Function.Injective (cob (d := d) G) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro L hL
    exact dual_zero hs hd L fun v w => DFunLike.congr_fun (DFunLike.congr_fun hL v) w
  obtain ⟨J,hj'⟩ := split_inj (E := DualC d) (F := PairC d) (cob (d := d) G) hj
  let f (B : PairC d) (a : G) : DualC d := (J (act₂ (Adj a) B)).comp (Adj a⁻¹)
  have hi (B : PairC d) : Integrable (f B) μ := by
    have h : Continuous (f B) :=
      (J.continuous.comp (smooth_act₂ B).continuous).clm_comp
        ((smooth_Adj (d := d)).continuous.comp continuous_inv)
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let r : PairC d →ₗ[ℝ] DualC d := {
    toFun := fun B => (μ.real univ)⁻¹ • ∫ a, f B a ∂μ
    map_add' := by
      intro B C
      have he (a : G) : f (B+C) a = f B a + f C a := by
        have h : act₂ (Adj a) (B+C) = act₂ (Adj a) B + act₂ (Adj a) C := by ext; rfl
        unfold f
        rw [h,map_add]
        rfl
      simp only [he,integral_add (hi B) (hi C),smul_add]
    map_smul' := by
      intro t B
      have he (a : G) : f (t • B) a = t • f B a := by
        have h : act₂ (Adj a) (t • B) = t • act₂ (Adj a) B := by ext; rfl
        unfold f
        rw [h,map_smul]
        rfl
      simp only [he,integral_smul,RingHom.id_apply]
      exact smul_comm _ _ _ }
  refine ⟨promote (E := PairC d) (F := DualC d) r,?_,?_⟩
  · intro L
    have he (a : G) : f (cob G L) a = L := by
      have h : act₂ (Adj a) (cob G L) = cob G (L.comp (Adj a)) := by
        ext v w
        exact congrArg L (Adj_br a v w)
      unfold f
      rw [h,show J (cob G (L.comp (Adj a))) = L.comp (Adj a) from hj' _]
      ext v
      simp only [comp_apply,← Adj_apply,mul_inv_cancel,Adj_one,id_apply]
    change (μ.real univ)⁻¹ • (∫ a, f (cob G L) a ∂μ) = L
    simp only [he,integral_const,inv_smul_smul₀ hpos.ne']
  · intro b B v
    change ((μ.real univ)⁻¹ • (∫ a, f (act₂ (Adj b) B) a ∂μ)) v =
      ((μ.real univ)⁻¹ • (∫ a, f B a ∂μ)) (Adj b v)
    rw [smul_apply,smul_apply,ContinuousLinearMap.integral_apply (hi _),
      ContinuousLinearMap.integral_apply (hi B),← integral_mul_left_eq_self (fun a => f B a (Adj b v)) b]
    congr 1
    apply integral_congr_ae
    filter_upwards with a
    have h : act₂ (Adj a) (act₂ (Adj b) B) = act₂ (Adj (b*a)) B := by
      ext x y
      simp only [act₂_apply,Adj_apply]
    unfold f
    rw [h,comp_apply,comp_apply,← Adj_apply,mul_inv_rev,inv_mul_cancel_right]
end Retraction
section RetInf
variable {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem diff_act₂ (B : PairC d) (x y z : Coordinates d) :
    diff (fun a : G => act₂ (Adj a) B) 1 x y z =
      B (br G x y) z + B y (br G x z) := by
  let k (t : Coordinates d) (a : G) := Adj a t
  have hk (t : Coordinates d) : ContMDiff (𝓡 d) (𝓡 d) ∞ (k t) :=
    (smooth_Adj (d := d)).clm_apply contMDiff_const
  let L : PairC d →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ z).comp
    (ContinuousLinearMap.apply ℝ (DualC d) y)
  have hh := diff_linear L (smooth_act₂ (G := G) B) 1 x
  change diff (fun a : G => (B ∘ k y) a (k z a)) 1 x = _ at hh
  rw [diff_eval (B.contMDiff.comp (hk y)) (hk z)] at hh
  have he := diff_linear B (hk y) 1 x
  have hw (u : Coordinates d) : diff (k u) (1 : G) x = br G x u := deriv_Adj_apply u x
  change diff (B ∘ k y) 1 x = _ at he
  rw [he,hw y,hw z,show k z 1 = z from by simp [k],add_comm] at hh
  simp only [Function.comp_apply,k,Adj_one,ContinuousLinearMap.id_apply] at hh
  exact hh.symm

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem ret_inf (R : PairC d →L[ℝ] DualC d)
    (he : ∀ (a : G) (B : PairC d) (v : Coordinates d), R (act₂ (Adj a) B) v = R B (Adj a v))
    (B : PairC d) (x y : Coordinates d) :
    R (diff (fun a : G => act₂ (Adj a) B) 1 x) y = R B (br G x y) := by
  let L := (ContinuousLinearMap.apply ℝ ℝ y).comp R
  have h := diff_linear L (smooth_act₂ (G := G) B) 1 x
  have hh : (fun a : G => L (act₂ (Adj a) B)) = fun a : G => R B (Adj a y) :=
    funext fun a => he a _ _
  rw [hh,diff_linear (R B) ((smooth_Adj (d := d)).clm_apply contMDiff_const)] at h
  exact h.symm.trans (congrArg (R B) (deriv_Adj_apply y x))
end RetInf
-- 对伴随不可约的群，利用括号和不变形式构造二形式。维数条件保证它能下降到齐性空间。
section Cartan
variable {d n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
def cocycle (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    (U : TriC d) : Prop :=
  ∀ a b y z, U y z (br G a b) + U z (br G y a) b + U z a (br G y b) -
    U y (br G z a) b - U y a (br G z b) + U (br G y z) a b = 0

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
def beta (R : PairC d →L[ℝ] DualC d) (U : TriC d) : PairC d := (R.comp U).flip

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem beta_apply (R : PairC d →L[ℝ] DualC d) (U : TriC d) (x y : Coordinates d) :
    beta R U x y = R (U y) x := rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem clm_sub_three {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (R : V →L[ℝ] W) (a b c : V) :
    R (-a+b-c) = -R a + R b - R c := by rw [map_sub,map_add,map_neg]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem beta_eq (R : PairC d →L[ℝ] DualC d)
    (hr : ∀ L : DualC d, R (cob G L) = L)
    (he : ∀ (a : G) (B : PairC d) (v : Coordinates d), R (act₂ (Adj a) B) v = R B (Adj a v))
    (hanti : ∀ x y : Coordinates d, br G x y = -br G y x)
    {U : TriC d} (hc : cocycle G U) (x y z : Coordinates d) :
    beta R U (br G x y) z - beta R U (br G x z) y - beta R U x (br G y z) = U y z x := by
  have h :
      -diff (fun a : G => act₂ (Adj a) (U z)) 1 y +
        diff (fun a : G => act₂ (Adj a) (U y)) 1 z - U (br G y z) = cob G (U y z) := by
    ext a b
    simp only [sub_apply,add_apply,neg_apply,diff_act₂]
    change _ = U y z (br G a b)
    linarith only [hc a b y z]
  have hh := congrArg (fun t : PairC d => R t x) h
  rw [hr,clm_sub_three (V := PairC d) (W := DualC d) R,sub_apply,add_apply,neg_apply,ret_inf R he,ret_inf R he] at hh
  rw [beta_apply,beta_apply,beta_apply,hanti x y,hanti x z,map_neg,map_neg]
  linarith only [hh]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem invariant_pair [ConnectedSpace G] (B : PairC d)
    (hb : ∀ x y z, B (br G x y) z + B y (br G x z) = 0) (a : G) (v w : Coordinates d) :
    B (Adj a v) (Adj a w) = B v w := by
  let f (a : G) := B (Adj a v) (Adj a w)
  let h (z : Coordinates d) (b : G) := Adj b z
  have hs (z : Coordinates d) : ContMDiff (𝓡 d) (𝓡 d) ∞ (h z) :=
    (smooth_Adj (d := d)).clm_apply contMDiff_const
  have hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f := (B.contMDiff.comp (hs v)).clm_apply (hs w)
  have hz (b : G) (x : Coordinates d) : diff (fun t : G => f (t*b)) 1 x = 0 := by
    have he : (fun t : G => f (t*b)) = fun t : G => (B ∘ h (Adj b v)) t (h (Adj b w) t) :=
      funext fun t => by simp only [Function.comp_apply,f,Adj_apply,h]
    rw [he,diff_eval (B.contMDiff.comp (hs _)) (hs _)]
    have h' (z : Coordinates d) : diff (B ∘ h z) 1 x = B (br G x z) :=
      (diff_linear B (hs z) 1 x).trans (congrArg B (deriv_Adj_apply z x))
    have h'' (z : Coordinates d) : diff (h z) 1 x = br G x z := deriv_Adj_apply z x
    rw [h',h'']
    simpa only [Function.comp_apply,h,Adj_one,ContinuousLinearMap.id_apply,add_comm] using
      hb x (Adj b v) (Adj b w)
  simpa only [f,Adj_one,ContinuousLinearMap.id_apply] using diff_right_const hf hz a 1

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem low_rank_pair (A : PairC d) (L : Coordinates d →L[ℝ] Coordinates n)
    (T : Coordinates n →L[ℝ] Coordinates d) (hT : ∀ v, L (T (L v)) = L v)
    (hA : ∀ v, L v = 0 → ∀ w, A w v = 0) (hd : n+n < d) :
    ¬ Function.Injective (A + A.flip) := by
  intro hinj
  let r : Coordinates d →ₗ[ℝ] (Coordinates n →ₗ[ℝ] ℝ) := {
    toFun := fun v => ((A v).comp T).toLinearMap
    map_add' := by intro x y; ext z; simp
    map_smul' := by intro t x; ext z; simp }
  let s := L.toLinearMap.prod r
  have hi : Function.Injective s := by
    apply (injective_iff_map_eq_zero s).mpr
    intro v hv
    have hl : L v = 0 := congrArg Prod.fst hv
    have hr (z : Coordinates n) : A v (T z) = 0 := DFunLike.congr_fun (congrArg Prod.snd hv) z
    apply hinj
    ext w
    have he := hA (w - T (L w)) (by rw [map_sub,hT,sub_self]) v
    rw [map_sub,hr,sub_zero] at he
    simp only [map_zero,add_apply,ContinuousLinearMap.flip_apply,he,hA _ hl,add_zero,zero_apply]
  exact hd.not_ge (by simpa [Coordinates,Module.finrank_prod,Module.finrank_linearMap] using
    LinearMap.finrank_le_finrank_of_injective hi)

end Cartan
section Horizontal
variable {d n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem ann_pair (A : PairC d) (hs : simpleAd d G)
    (ha : ∀ x y z, A (br G x y) z + A y (br G x z) = 0)
    (h : ¬Function.Injective A) : A = 0 := by
  have hh : stable G (LinearMap.ker A.toLinearMap) := by
    intro a v hv
    change A v = 0 at hv
    change A (Adj a v) = 0
    ext w
    have hc := invariant_pair A ha a v (Adj a⁻¹ w)
    rw [← Adj_apply,mul_inv_cancel,Adj_one,ContinuousLinearMap.id_apply,hv] at hc
    exact hc
  rcases hs _ hh with hh | hh
  · exact (h (LinearMap.ker_eq_bot.mp hh)).elim
  · exact ContinuousLinearMap.ext fun v => show v ∈ LinearMap.ker A.toLinearMap from
      hh.symm ▸ Submodule.mem_top

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem basic_primitive (A : PairC d) (hs : simpleAd d G)
    (hanti : ∀ x y : Coordinates d, br G x y = -br G y x)
    (L : Coordinates d →L[ℝ] Coordinates n) (T : Coordinates n →L[ℝ] Coordinates d)
    (hT : ∀ v, L (T (L v)) = L v)
    (hA : ∀ v, L v = 0 → ∀ w, A w v = 0) (hd : n+n < d)
    {U : TriC d} (hU : ∀ x y z, U x y z = -U z y x)
    (he : ∀ x y z, A (br G x y) z - A (br G x z) y - A x (br G y z) = U y z x) :
    ∀ v w, A v w = -A w v := by
  have hi (x y z : Coordinates d) :
      (A + A.flip) (br G x y) z + (A + A.flip) y (br G x z) = 0 := by
    have h1 := he y z x
    have h2 := he z y x
    rw [hanti y x,hanti z x,map_neg,map_neg] at h1
    rw [hanti z y,hanti z x,hanti y x,map_neg,map_neg,map_neg] at h2
    simp only [add_apply,ContinuousLinearMap.flip_apply]
    simp only [neg_apply] at h1 h2
    linarith only [h1,h2,hU z x y]
  have hh := ann_pair _ hs hi (low_rank_pair A L T hT hA hd)
  intro v w
  exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun (DFunLike.congr_fun hh v) w)
end Horizontal
section Log
variable {d n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]
    {H : Type u} [Group H] [TopologicalSpace H] [ChartedSpace (Coordinates n) H]
    [LieGroup (𝓡 n) ∞ H]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
def log0 (f : G → H) : Coordinates d →L[ℝ] Coordinates n :=
  mfderiv (𝓡 d) (𝓡 n) (fun a => f a * (f 1)⁻¹) 1

omit [LieGroup (𝓡 d) ∞ G] [LieGroup (𝓡 n) ∞ H] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem log0_eq {f : G → H} (hf : f 1 = 1) :
    log0 (d := d) (n := n) f = mfderiv (𝓡 d) (𝓡 n) f 1 := by
  unfold log0
  rw [mfderiv_congr (show (fun a => f a * (f 1)⁻¹) = f by funext a; simp [hf])]

omit [LieGroup (𝓡 d) ∞ G] [LieGroup (𝓡 n) ∞ H] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem log0_const (a : H) :
    log0 (d := d) (n := n) (fun _ : G => a) = 0 := by
  unfold log0
  rw [mfderiv_const]; rfl

omit [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem mul_at_one {f g : G → H} (hf : ContMDiff (𝓡 d) (𝓡 n) ∞ f)
    (hg : ContMDiff (𝓡 d) (𝓡 n) ∞ g) (h₁ : f 1 = 1) (h₂ : g 1 = 1) (v : Coordinates d) :
    (mfderiv (𝓡 d) (𝓡 n) (fun a => f a * g a) 1 v : Coordinates n) =
      @HAdd.hAdd (Coordinates n) (Coordinates n) (Coordinates n) _ (mfderiv (𝓡 d) (𝓡 n) f 1 v) (mfderiv (𝓡 d) (𝓡 n) g 1 v) := by
  let m (p : H × H) := p.1 * p.2
  let t (a : G) := (f a,g a)
  have hm : ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n) ∞ m := contMDiff_fst.mul contMDiff_snd
  have ht : ContMDiff (𝓡 d) ((𝓡 n).prod (𝓡 n)) ∞ t := hf.prodMk hg
  have hmul : ∀ p : H × H, p = (1,1) → ∀ u : TangentSpace ((𝓡 n).prod (𝓡 n)) p,
      mfderiv ((𝓡 n).prod (𝓡 n)) (𝓡 n) m p u =
        (show Coordinates n from (u : Coordinates n × Coordinates n).1 +
          (u : Coordinates n × Coordinates n).2) := by
    rintro p rfl u
    rw [mfderiv_prod_eq_add_apply (hm.mdifferentiableAt (by simp))]
    have hl : (fun y : H => m (y,1)) = id := funext mul_one
    have hr : (fun y : H => m (1,y)) = id := funext one_mul
    dsimp only
    rw [mfderiv_congr hl,mfderiv_congr hr,mfderiv_id]
    rfl
  have hh := mfderiv_comp (1 : G) (hm.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))
  have h := (DFunLike.congr_fun hh v).trans (hmul (t 1) (Prod.ext h₁ h₂) _)
  unfold t at h
  rw [mfderiv_prodMk (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))] at h
  exact h

omit [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem log0_mul {f g : G → H} (hf : ContMDiff (𝓡 d) (𝓡 n) ∞ f)
    (hg : ContMDiff (𝓡 d) (𝓡 n) ∞ g) (v : Coordinates d) :
    log0 (n := n) (fun a => f a * g a) v =
      log0 f v + Adj (f 1) (log0 g v) := by
  let F (a : G) := f a * (f 1)⁻¹
  let K (a : G) := g a * (g 1)⁻¹
  have hF : ContMDiff (𝓡 d) (𝓡 n) ∞ F := hf.mul contMDiff_const
  have hK : ContMDiff (𝓡 d) (𝓡 n) ∞ K := hg.mul contMDiff_const
  have hK1 : K 1 = 1 := mul_inv_cancel _
  have h := mul_at_one hF ((smooth_conjG (f 1)).comp hK) (mul_inv_cancel _)
    (by simp [K]) v
  rw [mfderiv_comp _ ((smooth_conjG (f 1)).mdifferentiableAt (by simp))
    (hK.mdifferentiableAt (by simp)), mfderiv_congr_point (f := conjG (f 1)) hK1] at h
  unfold log0
  rw [mfderiv_congr (show (fun a => f a * g a * (f 1 * g 1)⁻¹) =
    (fun a => F a * (conjG (f 1) ∘ K) a) by funext a; simp [F,K,conjG,mul_assoc])]
  exact h

omit [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem log0_inv {f : G → H} (hf : ContMDiff (𝓡 d) (𝓡 n) ∞ f) (v : Coordinates d) :
    log0 (n := n) (fun a => (f a)⁻¹) v = -Adj (f 1)⁻¹ (log0 f v) := by
  have h := log0_mul hf.inv hf v
  simp only [inv_mul_cancel,log0_const,zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h.symm

omit [LieGroup (𝓡 d) ∞ G] [LieGroup (𝓡 n) ∞ H] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem log0_shift {f : G → H} (h : H) :
    log0 (d := d) (n := n) (fun a => f a * h) = log0 f := by
  unfold log0
  rw [mfderiv_congr (show (fun a => f a * h * (f 1 * h)⁻¹) = (fun a => f a * (f 1)⁻¹) by funext a; simp [mul_assoc])]
end Log
section MixedCalc
variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem mixed_diff {f : E × F → V} {x : E} {y : F} (hf : ContDiffAt ℝ 2 f (x,y)) (u : E) (v : F) :
    fderiv ℝ (fun z => fderiv ℝ (fun t => f (z,t)) y v) x u =
      fderiv ℝ (fun t => fderiv ℝ (fun z => f (z,t)) x u) y v := by
  let A := ContinuousLinearMap.apply ℝ V (show E × F from (0,v))
  let B := ContinuousLinearMap.apply ℝ V (show E × F from (u,0))
  have h1 : (fun z => fderiv ℝ (fun t => f (z,t)) y v) =ᶠ[𝓝 x]
      A ∘ fderiv ℝ f ∘ (fun z => (z,y)) := by
    have ht : ContinuousAt (fun z => (z,y)) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.eventually (hf.eventually (by simp))] with z hz
    have h := (hz.differentiableAt (by norm_num)).hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) z y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
    change fderiv ℝ (f ∘ fun t => (z,t)) y v = _
    rw [h.fderiv]
    rfl
  have h2 : (fun t => fderiv ℝ (fun z => f (z,t)) x u) =ᶠ[𝓝 y]
      B ∘ fderiv ℝ f ∘ (fun t => (x,t)) := by
    have ht : ContinuousAt (fun t => (x,t)) y := continuousAt_const.prodMk continuousAt_id
    filter_upwards [ht.eventually (hf.eventually (by simp))] with t ht'
    have h := (ht'.differentiableAt (by norm_num)).hasFDerivAt.comp (f := fun z => (z,t)) x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))
    change fderiv ℝ (f ∘ fun z => (z,t)) x u = _
    rw [h.fderiv]
    rfl
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd1 := hd.hasFDerivAt.comp (f := fun z => (z,y)) x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x))
  have hd2 := hd.hasFDerivAt.comp (f := fun t => (x,t)) y
    ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
  rw [h1.fderiv_eq,h2.fderiv_eq,(A.hasFDerivAt.comp x hd1).fderiv,(B.hasFDerivAt.comp y hd2).fderiv]
  exact hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) (u,0) (0,v)
end MixedCalc

section Param
variable {d n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]
    {H : Type u} [Group H] [TopologicalSpace H] [ChartedSpace (Coordinates n) H]
    [LieGroup (𝓡 n) ∞ H]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type} [TopologicalSpace V] {I : ModelWithCorners ℝ E V}
    {P : Type u} [TopologicalSpace P] [ChartedSpace V P] [IsManifold I ∞ P]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem smooth_log0 {f : P → G → H}
    (hf : ContMDiff (I.prod (𝓡 d)) (𝓡 n) ∞ (Function.uncurry f)) :
    ContMDiff I 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates n) ∞
      (fun p => log0 (d := d) (n := n) (f p)) := by
  intro p
  let c : P → G := fun _ => 1
  let b : P → H := fun _ => 1
  let F (p : P) (a : G) := f p a * (f p 1)⁻¹
  have hF : ContMDiffAt (I.prod (𝓡 d)) (𝓡 n) ∞ (Function.uncurry F) (p,c p) :=
    (hf.mul (hf.comp (contMDiff_fst.prodMk contMDiff_const)).inv) _
  have h := hF.mfderiv (m := ∞) F c contMDiffAt_const (by simp)
  rw [show (fun x => F x (c x)) = b from funext fun _ => mul_inv_cancel _] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with q
  have hc : c q ∈ (chartAt (Coordinates d) (c p)).source := mem_chart_source _ _
  have hb : b q ∈ (chartAt (Coordinates n) (b p)).source := mem_chart_source _ _
  erw [inTangentCoordinates_eq c b _ hc hb]
  have h1 := (tangentBundleCore (𝓡 d) G).coordChange_self (achart (Coordinates d) (1 : G)) (1 : G)
    (mem_chart_source _ _)
  have h2 := (tangentBundleCore (𝓡 n) H).coordChange_self (achart (Coordinates n) (1 : H)) (1 : H)
    (mem_chart_source _ _)
  dsimp only [c,b]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,h2,log0,F]
  erw [ContinuousLinearMap.comp_apply,h1]
end Param
section MixedGroup
variable {d n m : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]
    {H : Type u} [Group H] [TopologicalSpace H] [ChartedSpace (Coordinates n) H]
    [LieGroup (𝓡 n) ∞ H]
    {M : Type u} [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M]

omit [LieGroup (𝓡 d) ∞ G] [LieGroup (𝓡 m) ∞ M] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem log_chart {f : G → M} (hf : ContMDiff (𝓡 d) (𝓡 m) ∞ f) (h : f 1 = 1) :
    log0 (d := d) (n := m) f =
      fderiv ℝ (fun u => chartAt (Coordinates m) (1 : M) (f ((chartAt (Coordinates d) (1 : G)).symm u)))
        (chartAt (Coordinates d) (1 : G) 1) := by
  rw [log0_eq h,(hf.mdifferentiableAt (by simp)).mfderiv]
  unfold writtenInExtChartAt
  simp only [h,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem mixed_log_axes {F : G → H → M}
    (hf : ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 m) ∞ (Function.uncurry F))
    (h1 : ∀ a, F a 1 = 1) (h2 : ∀ b, F 1 b = 1)
    (v : Coordinates d) (w : Coordinates n) :
    diff (fun a => log0 (n := m) (F a) w) 1 v =
      diff (fun b => log0 (n := m) (fun a => F a b) v) 1 w := by
  let e := chartAt (Coordinates d) (1 : G)
  let b := chartAt (Coordinates n) (1 : H)
  let c := chartAt (Coordinates m) (1 : M)
  let x := e 1
  let y := b 1
  have hx : e.symm x = 1 := e.left_inv (mem_chart_source _ _)
  have hy : b.symm y = 1 := b.left_inv (mem_chart_source _ _)
  let f (z : Coordinates d × Coordinates n) := c (F (e.symm z.1) (b.symm z.2))
  have h : ContDiffAt ℝ 2 f (x,y) := by
    have he : ContMDiffAt (𝓡 d) (𝓡 d) ∞ e.symm x :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source (mem_chart_source _ _)))
    have hb : ContMDiffAt (𝓡 n) (𝓡 n) ∞ b.symm y :=
      contMDiffOn_chart_symm.contMDiffAt (b.open_target.mem_nhds (b.map_source (mem_chart_source _ _)))
    have hc : ContMDiffAt (𝓡 m) (𝓡 m) ∞ c (F (e.symm x) (b.symm y)) := by
      rw [hy,h1]
      exact contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))
    have hh : ContMDiffAt 𝓘(ℝ,Coordinates d × Coordinates n) (𝓡 m) ∞ f (x,y) :=
      hc.comp (f := fun z : Coordinates d × Coordinates n => F (e.symm z.1) (b.symm z.2)) (x,y)
        ((hf _).comp (f := fun z : Coordinates d × Coordinates n => (e.symm z.1,b.symm z.2)) (x,y)
          ((he.comp (f := Prod.fst) (x,y) contDiff_fst.contDiffAt.contMDiffAt).prodMk
          (hb.comp (f := Prod.snd) (x,y) contDiff_snd.contDiffAt.contMDiffAt)))
    exact hh.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hfl (a : G) : ContMDiff (𝓡 n) (𝓡 m) ∞ (F a) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hfr (k : H) : ContMDiff (𝓡 d) (𝓡 m) ∞ (fun a => F a k) :=
    hf.comp (contMDiff_id.prodMk contMDiff_const)
  have hf' : ContMDiff ((𝓡 n).prod (𝓡 d)) (𝓡 m) ∞ (Function.uncurry (fun k a => F a k)) :=
    hf.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hd1 := chart_diff (((smooth_log0 hf).clm_apply (contMDiff_const (c := w))).mdifferentiableAt
    (x := 1) (by simp))
  have hd2 := chart_diff (((smooth_log0 hf').clm_apply (contMDiff_const (c := v))).mdifferentiableAt
    (x := 1) (by simp))
  rw [← hd1.fderiv,← hd2.fderiv]
  simp only [Function.comp_def,log_chart (hfl _) (h1 _),log_chart (hfr _) (h2 _)]
  exact mixed_diff h v w
end MixedGroup
section Structure
variable {d n m : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]
    {H : Type u} [Group H] [TopologicalSpace H] [ChartedSpace (Coordinates n) H]
    [LieGroup (𝓡 n) ∞ H]
    {M : Type u} [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Group G] [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem diff_sub {f g : G → V} (hf : ContMDiff (𝓡 d) 𝓘(ℝ,V) ∞ f)
    (hg : ContMDiff (𝓡 d) 𝓘(ℝ,V) ∞ g) (p : G) (v : Coordinates d) :
    diff (fun a => f a - g a) p v = diff f p v - diff g p v := by
  have h := (chart_diff ((hf.sub hg).mdifferentiableAt (x := p) (by simp))).unique
    ((chart_diff (hf.mdifferentiableAt (by simp))).sub (chart_diff (hg.mdifferentiableAt (by simp))))
  exact DFunLike.congr_fun h v

omit [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem log0_quot {f g : G → M} (hf : ContMDiff (𝓡 d) (𝓡 m) ∞ f)
    (hg : ContMDiff (𝓡 d) (𝓡 m) ∞ g) (v : Coordinates d) :
    log0 (n := m) (fun a => f a * (g a)⁻¹) v =
      log0 f v - Adj (f 1 * (g 1)⁻¹) (log0 g v) := by
  rw [log0_mul hf hg.inv,log0_inv hg,map_neg,Adj_apply,sub_eq_add_neg]

omit [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem diff_ad_log {f : G → M} (hf : ContMDiff (𝓡 d) (𝓡 m) ∞ f) (u : Coordinates d)
    (v : Coordinates m) :
    diff (fun a => Adj (f a * (f 1)⁻¹) v) 1 u = br M (log0 f u) v := by
  let b (a : G) := f a * (f 1)⁻¹
  have h1 : b 1 = 1 := mul_inv_cancel _
  have h : ContMDiff (𝓡 m) (𝓡 m) ∞ (fun q : M => Adj q v) :=
    (smooth_Adj (G := M) (d := m)).clm_apply contMDiff_const
  have hb : ContMDiff (𝓡 d) (𝓡 m) ∞ b := hf.mul contMDiff_const
  have he := mfderiv_comp (1 : G) (h.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))
  rw [mfderiv_congr_point (f := fun q : M => Adj q v) h1] at he
  exact (DFunLike.congr_fun he u).trans (deriv_Adj_apply (G := M) _ _)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem mixed_log {F : G → H → M}
    (hf : ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 m) ∞ (Function.uncurry F))
    (v : Coordinates d) (w : Coordinates n) :
    diff (fun a => log0 (n := m) (F a) w) 1 v -
      diff (fun b => log0 (n := m) (fun a => F a b) v) 1 w =
      br M (log0 (fun a => F a 1) v) (log0 (F 1) w) := by
  let L (a : G) (b : H) := F a b * (F 1 b)⁻¹ * (F a 1 * (F 1 1)⁻¹)⁻¹
  have hfl (a : G) : ContMDiff (𝓡 n) (𝓡 m) ∞ (F a) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hfr (b : H) : ContMDiff (𝓡 d) (𝓡 m) ∞ (fun a => F a b) :=
    hf.comp (contMDiff_id.prodMk contMDiff_const)
  have hL : ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 m) ∞ (Function.uncurry L) :=
    (hf.mul ((hfl 1).comp contMDiff_snd).inv).mul
      ((((hfr 1).comp contMDiff_fst).mul contMDiff_const).inv)
  have he := mixed_log_axes hL (fun a => by simp [L]) (fun b => by simp [L]) v w
  have ha (a : G) : log0 (n := m) (L a) w = log0 (F a) w -
      Adj (F a 1 * (F 1 1)⁻¹) (log0 (F 1) w) := by
    unfold L
    rw [log0_shift,log0_quot (hfl a) (hfl 1)]
  have hb (b : H) : log0 (n := m) (fun a => L a b) v =
      log0 (fun a => F a b) v - log0 (fun a => F a 1) v := by
    unfold L
    rw [log0_quot (f := fun a => F a b * (F 1 b)⁻¹) (g := fun a => F a 1 * (F 1 1)⁻¹)
      ((hfr b).mul contMDiff_const) ((hfr 1).mul contMDiff_const),
      log0_shift,log0_shift]
    simp
  have hv : ContMDiff (𝓡 d) (𝓡 m) ∞
      (fun a => Adj (F a 1 * (F 1 1)⁻¹) (log0 (n := m) (F 1) w)) :=
    ((smooth_Adj (d := m)).comp ((hfr 1).mul contMDiff_const)).clm_apply contMDiff_const
  have hf' : ContMDiff ((𝓡 n).prod (𝓡 d)) (𝓡 m) ∞ (Function.uncurry (fun b a => F a b)) :=
    hf.comp (contMDiff_snd.prodMk contMDiff_fst)
  simp_rw [ha,hb] at he
  rw [diff_sub ((smooth_log0 hf).clm_apply contMDiff_const) hv,
    diff_ad_log (hfr 1),diff_sub ((smooth_log0 hf').clm_apply contMDiff_const) contMDiff_const] at he
  simp only [diff,mfderiv_const] at he
  erw [show (0 : Coordinates n →L[ℝ] Coordinates m) w = 0 from rfl, sub_zero] at he
  exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp he)
end Structure
section Velocity
variable {d m : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]
    {M : Type u} [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
def speed (f : G → M) (p : G) : Coordinates d →L[ℝ] Coordinates m := log0 (fun t => f (t*p))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem smooth_speed {f : G → M} (hf : ContMDiff (𝓡 d) (𝓡 m) ∞ f) :
    ContMDiff (𝓡 d) 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates m) ∞
      (speed (d := d) (m := m) f) := by
  apply smooth_log0 (f := fun p t => f (t*p))
  exact hf.comp (contMDiff_snd.mul contMDiff_fst)

omit [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem log0_comp_one {f : G → M} (hf : ContMDiff (𝓡 d) (𝓡 m) ∞ f)
    {g : G → G} (hg : ContMDiff (𝓡 d) (𝓡 d) ∞ g) (h1 : g 1 = 1) (v : Coordinates d) :
    log0 (n := m) (f ∘ g) v = log0 f (mfderiv (𝓡 d) (𝓡 d) g 1 v) := by
  have hF : ContMDiff (𝓡 d) (𝓡 m) ∞ (fun a => f a * (f 1)⁻¹) := hf.mul contMDiff_const
  have hh := mfderiv_comp 1 (hF.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  rw [mfderiv_congr_point (f := fun a => f a * (f 1)⁻¹) h1] at hh
  unfold log0
  rw [show (fun a => (f ∘ g) a * ((f ∘ g) 1)⁻¹) =
      (fun a => f a * (f 1)⁻¹) ∘ g by ext; simp [h1]]
  exact DFunLike.congr_fun hh v

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem log_speed {H : Type u} {n : ℕ} [Group H] [TopologicalSpace H] [ChartedSpace (Coordinates n) H]
    [LieGroup (𝓡 n) ∞ H] {f : G → M} (hf : ContMDiff (𝓡 d) (𝓡 m) ∞ f)
    {g : H → G} (hg : ContMDiff (𝓡 n) (𝓡 d) ∞ g) (v : Coordinates n) :
    log0 (n := m) (f ∘ g) v = speed f (g 1) (log0 (n := d) g v) := by
  let F (a : G) := f (a * g 1) * (f (g 1))⁻¹
  let b (a : H) := g a * (g 1)⁻¹
  have hF : ContMDiff (𝓡 d) (𝓡 m) ∞ F :=
    (hf.comp (contMDiff_id.mul contMDiff_const)).mul contMDiff_const
  have hb : ContMDiff (𝓡 n) (𝓡 d) ∞ b := hg.mul contMDiff_const
  have hh := mfderiv_comp 1 (hF.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))
  rw [mfderiv_congr_point (f := F) (show b 1 = 1 from mul_inv_cancel _)] at hh
  rw [mfderiv_congr (show F ∘ b = (fun t => (f ∘ g) t * ((f ∘ g) 1)⁻¹) by
    funext t; simp [F,b])] at hh
  unfold speed log0
  rw [mfderiv_congr (show (fun a => f (a*g 1) * (f (1*g 1))⁻¹) = F by funext a; simp [F])]
  exact DFunLike.congr_fun hh v

omit [LieGroup (𝓡 m) ∞ M] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem diff_speed {f : G → V} (hf : ContMDiff (𝓡 d) 𝓘(ℝ,V) ∞ f)
    {g : M → G} (hg : ContMDiff (𝓡 m) (𝓡 d) ∞ g) (v : Coordinates m) :
    diff (f ∘ g) 1 v = diff (fun t => f (t*g 1)) 1 (log0 (n := d) g v) := by
  let F (a : G) := f (a * g 1)
  let b (a : M) := g a * (g 1)⁻¹
  have hF : ContMDiff (𝓡 d) 𝓘(ℝ,V) ∞ F := hf.comp (contMDiff_id.mul contMDiff_const)
  have hb : ContMDiff (𝓡 m) (𝓡 d) ∞ b := hg.mul contMDiff_const
  have hh := mfderiv_comp 1 (hF.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))
  rw [mfderiv_congr_point (f := F) (show b 1 = 1 from mul_inv_cancel _),
      mfderiv_congr (show F ∘ b = f ∘ g by funext t; simp [F,b])] at hh
  exact DFunLike.congr_fun hh v

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem right_structure {f : G → M} (hf : ContMDiff (𝓡 d) (𝓡 m) ∞ f)
    (p : G) (v w : Coordinates d) :
    diff (fun a => speed (d := d) (m := m) f (a*p) w) 1 v -
      diff (fun a => speed (d := d) (m := m) f (a*p) v) 1 w =
    br M (speed f p v) (speed f p w) - speed f p (br G v w) := by
  let F (a b : G) := f (b*(a*p))
  have hF : ContMDiff ((𝓡 d).prod (𝓡 d)) (𝓡 m) ∞ (Function.uncurry F) :=
    hf.comp (contMDiff_snd.mul (contMDiff_fst.mul contMDiff_const))
  have h : ∀ b : G, log0 (n := m) (fun a => F a b) v = speed f (b*p) (Adj b v) := by
    intro b
    have h' : ContMDiff (𝓡 d) (𝓡 m) ∞ (fun a => f (a*(b*p))) :=
      hf.comp (contMDiff_id.mul contMDiff_const)
    rw [show (fun a => F a b) = (fun a => f (a*(b*p))) ∘ conjG b from by
      funext a; simp [F,conjG,mul_assoc]]
    exact log0_comp_one h' (smooth_conjG b) (conjG_one b) v
  have hh := mixed_log hF v w
  have h1 : (fun a => F a 1) = fun a => f (a*p) := by ext; simp [F]
  have h2 : F 1 = fun a => f (a*p) := by ext; simp [F]
  rw [h1,h2,funext h] at hh
  have hd : ContMDiff (𝓡 d) 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates m) ∞
      (fun a : G => speed (d := d) (m := m) f (a*p)) :=
    (smooth_speed hf).comp (contMDiff_id.mul contMDiff_const)
  have hA : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun a : G => Adj a v) :=
    (smooth_Adj (d := d)).clm_apply contMDiff_const
  rw [diff_eval hd hA,show diff (fun a : G => Adj a v) 1 w = br G w v from deriv_Adj_apply _ _,
      one_mul,Adj_one,ContinuousLinearMap.id_apply] at hh
  have he (z : Coordinates d) : diff (fun a : G => speed (d := d) (m := m) f (a*p) z) 1 w =
      diff (fun a : G => speed (d := d) (m := m) f (a*p)) 1 w z :=
    diff_linear (ContinuousLinearMap.apply ℝ (Coordinates m) z) hd 1 w
  rw [he,br_anti G v w,map_neg,sub_neg_eq_add]
  rw [add_comm (speed _ _ _),← sub_sub] at hh
  exact sub_eq_iff_eq_add.mp hh
end Velocity
open MeasureTheory
section HaarDiff
variable {n d : ℕ} {G M : Type u} [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [IsManifold (𝓡 d) ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (μ : Measure G) [IsFiniteMeasure μ]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem mean_vector {F : G → M → V}
    (hf : ContMDiff ((𝓡 d).prod (𝓡 n)) 𝓘(ℝ,V) ∞ (Function.uncurry F)) :
    ContMDiff (𝓡 n) 𝓘(ℝ,V) ∞ (fun y => ∫ a, F a y ∂μ) := by
  intro x
  let e := chartAt (Coordinates n) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hh : vary (d := d) (fun a y => F a (e.symm y)) e.target := by
    intro a y hy
    have he : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm y :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hy)
    exact hf.contMDiffAt.comp (f := fun p : G × Coordinates n => (p.1,e.symm p.2))
      (a,y) (contMDiffAt_fst.prodMk (he.comp _ contMDiffAt_snd))
  have h := (vary_smooth μ e.open_target hh).contMDiffOn.contMDiffAt
    (e.open_target.mem_nhds (e.map_source hx))
  have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e x := contMDiffOn_chart.contMDiffAt
    (e.open_source.mem_nhds hx)
  apply (h.comp x hc).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply,e.left_inv hy]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem mean_diff {F : G → M → V}
    (hf : ContMDiff ((𝓡 d).prod (𝓡 n)) 𝓘(ℝ,V) ∞ (Function.uncurry F)) (x : M) (v : Coordinates n) :
    diff (fun y => ∫ a, F a y ∂μ) x v = ∫ a, diff (F a) x v ∂μ := by
  let e := chartAt (Coordinates n) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hh : vary (d := d) (fun a y => F a (e.symm y)) e.target := by
    intro a y hy
    have he : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm y :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hy)
    exact hf.contMDiffAt.comp (f := fun p : G × Coordinates n => (p.1,e.symm p.2))
      (a,y) (contMDiffAt_fst.prodMk (he.comp _ contMDiffAt_snd))
  have hd := vary_hasFDerivAt μ e.open_target hh (e.map_source hx)
  have ha := chart_diff ((mean_vector μ hf).mdifferentiableAt (x := x) (by simp))
  have hInt := (vary_fixed (vary_diff hh) (e.map_source hx)).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  rw [ha.unique hd,ContinuousLinearMap.integral_apply hInt]
  apply integral_congr_ae
  filter_upwards with a
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ,V) ∞ (F a) := hf.comp (contMDiff_const.prodMk contMDiff_id)
  exact DFunLike.congr_fun (chart_diff (hs.mdifferentiableAt (x := x) (by simp))).fderiv v
end HaarDiff

section HaarZero
variable {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
def rightD (f : G → V) (p : G) : Coordinates d →L[ℝ] V := diff (fun a => f (a*p)) 1

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem haar_zero (μ : Measure G) [IsFiniteMeasure μ] [Measure.IsMulLeftInvariant μ]
    {f : G → V} (hf : ContMDiff (𝓡 d) 𝓘(ℝ,V) ∞ f) (v : Coordinates d) :
    ∫ a, rightD f a v ∂μ = 0 := by
  have hh : ContMDiff ((𝓡 d).prod (𝓡 d)) 𝓘(ℝ,V) ∞
      (Function.uncurry (fun p a : G => f (a*p))) := hf.comp (contMDiff_snd.mul contMDiff_fst)
  have h := mean_diff μ hh 1 v
  rw [show (fun a : G => ∫ p, f (a*p) ∂μ) = (fun _ : G => ∫ p, f p ∂μ) from
    funext fun a => integral_mul_left_eq_self f a] at h
  simp only [diff,mfderiv_const] at h
  exact h.symm

end HaarZero
section RightContinuity
variable {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem smooth_rightD {f : G → V} (hf : ContMDiff (𝓡 d) 𝓘(ℝ,V) ∞ f) :
    ContMDiff (𝓡 d) 𝓘(ℝ,Coordinates d →L[ℝ] V) ∞ (rightD (d := d) f) := by
  intro p
  let F (p a : G) := f (a*p)
  let c : G → G := fun _ => 1
  let b (x : G) := F x (c x)
  have hF : ContMDiffAt ((𝓡 d).prod (𝓡 d)) 𝓘(ℝ,V) ∞ (Function.uncurry F) (p,c p) :=
    (hf.comp (contMDiff_snd.mul contMDiff_fst)) _
  have h := hF.mfderiv (m := ∞) F c contMDiffAt_const (by simp)
  apply h.congr_of_eventuallyEq
  filter_upwards with q
  have hc : c q ∈ (chartAt (Coordinates d) (c p)).source := mem_chart_source _ _
  have hb : b q ∈ (chartAt V (b p)).source := mem_univ _
  erw [inTangentCoordinates_eq c b _ hc hb,tangentBundleCore_coordChange_model_space]
  have h1 := (tangentBundleCore (𝓡 d) G).coordChange_self (achart (Coordinates d) (1 : G)) (1 : G)
    (mem_chart_source _ _)
  dsimp only [c]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,rightD,diff,F]
  erw [ContinuousLinearMap.comp_apply,h1]
end RightContinuity
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
local instance dualGroup (d : ℕ) : NormedAddCommGroup (DualC d) := inferInstance
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
local instance dualSpace (d : ℕ) : NormedSpace ℝ (DualC d) := inferInstance
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
local instance dualFinite (d : ℕ) : FiniteDimensional ℝ (DualC d) := inferInstance
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
local instance dualTopology (d : ℕ) : TopologicalSpace (DualC d) := inferInstance
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
local instance pairGroup (d : ℕ) : NormedAddCommGroup (PairC d) := inferInstance
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
local instance pairSpace (d : ℕ) : NormedSpace ℝ (PairC d) := inferInstance
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
local instance pairFinite (d : ℕ) : FiniteDimensional ℝ (PairC d) := inferInstance
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
local instance pairTopology (d : ℕ) : TopologicalSpace (PairC d) := inferInstance
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
local instance triGroup (d : ℕ) : NormedAddCommGroup (TriC d) := inferInstance
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
local instance triSpace (d : ℕ) : NormedSpace ℝ (TriC d) := inferInstance
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
local instance triFinite (d : ℕ) : FiniteDimensional ℝ (TriC d) := inferInstance
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
local instance triTopology (d : ℕ) : TopologicalSpace (TriC d) := inferInstance
section Three
variable {d m : ℕ}
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def pullTri (C : TriC m) (L : Coordinates d →L[ℝ] Coordinates m) : TriC d :=
  ((L.precomp ℝ).postcomp (Coordinates d)).comp ((L.precomp (DualC m)).comp (C.comp L))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem pullTri_app (C : TriC m) (L : Coordinates d →L[ℝ] Coordinates m) (x y z : Coordinates d) :
    pullTri C L x y z = C (L x) (L y) (L z) := rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def alt (C : TriC d) : Prop :=
  (∀ x y z, C x y z = -C z y x) ∧ (∀ x y z, C x y z = C y z x)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem alt.neg (C : TriC d) (hC : alt C) (x y z : Coordinates d) :
    C x y z = -C y x z := (hC.1 x y z).trans (congrArg Neg.neg (hC.2 z y x))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem alt.swap (C : TriC d) (hC : alt C) (x y z : Coordinates d) :
    C x y z = -C x z y := (hC.2 x y z).trans (hC.1 y z x)

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace V]
    {I : ModelWithCorners ℝ E V} {P : Type u} [TopologicalSpace P] [ChartedSpace V P]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_pullTri (C : TriC m) {f : P → Coordinates d →L[ℝ] Coordinates m}
    (hf : ContMDiff I 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates m) ∞ f) :
    ContMDiff I 𝓘(ℝ,TriC d) ∞ (fun p => pullTri C (f p)) :=
  ((hf.clm_precomp (F₃ := ℝ)).clm_postcomp (F₁ := Coordinates d)).clm_comp
    ((hf.clm_precomp (F₃ := DualC m)).clm_comp (contMDiff_const.clm_comp hf))

variable {n : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (Coordinates n) N]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem diff_tri (C : TriC m) {f g h : N → Coordinates m}
    (hf : ContMDiff (𝓡 n) (𝓡 m) ∞ f) (hg : ContMDiff (𝓡 n) (𝓡 m) ∞ g)
    (hh : ContMDiff (𝓡 n) (𝓡 m) ∞ h) (x : N) (v : Coordinates n) :
    diff (fun p => C (f p) (g p) (h p)) x v =
      C (diff f x v) (g x) (h x) + C (f x) (diff g x v) (h x) + C (f x) (g x) (diff h x v) := by
  have h1 : ContMDiff (𝓡 n) 𝓘(ℝ,PairC m) ∞ (fun p => C (f p)) := C.contMDiff.comp hf
  rw [diff_eval (h1.clm_apply hg) hh,diff_eval h1 hg,diff_linear C hf,add_apply]
  ring

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem diff_fixed {f : N → Coordinates d →L[ℝ] Coordinates m}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates m) ∞ f)
    (x : N) (v : Coordinates n) (w : Coordinates d) :
    diff (fun p => f p w) x v = diff f x v w :=
  diff_linear (ContinuousLinearMap.apply ℝ (Coordinates m) w) hf x v
end Three

section MeanTri
open MeasureTheory
variable {d m : ℕ} {G : Type u} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem integral_tri {f : G → TriC d} (hf : Continuous f) (x y z : Coordinates d) :
    (∫ a, f a ∂μ) x y z = ∫ a, f a x y z ∂μ := by
  let eval : TriC d →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ z).comp
    ((ContinuousLinearMap.apply ℝ (DualC d) y).comp (ContinuousLinearMap.apply ℝ (PairC d) x))
  exact (eval.integral_comp_comm (hf.integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _))).symm

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem integral_alt {f : G → TriC d} (hf : Continuous f) (ha : ∀ a, alt (f a)) :
    alt (∫ a, f a ∂μ) := by
  constructor
  · intro x y z
    rw [integral_tri μ hf,integral_tri μ hf,← integral_neg]
    exact integral_congr_ae <| Eventually.of_forall fun a => (ha a).1 x y z
  · intro x y z
    rw [integral_tri μ hf,integral_tri μ hf]
    exact integral_congr_ae <| Eventually.of_forall fun a => (ha a).2 x y z

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem alt_pull (C : TriC m) (hc : alt C) (L : Coordinates d →L[ℝ] Coordinates m) : alt (pullTri C L) :=
  ⟨fun x y z => hc.1 (L x) (L y) (L z),fun x y z => hc.2 (L x) (L y) (L z)⟩
end MeanTri
section Four
variable {d m : ℕ}

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def cross (C : TriC m) (T : Coordinates d →L[ℝ] Coordinates m)
    (B : Coordinates d → Coordinates d → Coordinates m) (a b y z : Coordinates d) :=
  C (B a b) (T y) (T z) + C (T b) (B a y) (T z) + C (T b) (T y) (B a z)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def boundary (C : TriC m) (T : Coordinates d →L[ℝ] Coordinates m)
    (B : Coordinates d → Coordinates d → Coordinates m) (a b y z : Coordinates d) :=
  C (T y) (T z) (B a b) + C (T z) (B y a) (T b) + C (T z) (T a) (B y b) -
  C (T y) (B z a) (T b) - C (T y) (T a) (B z b) + C (B y z) (T a) (T b)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem cross_alternating (C : TriC m) (h : alt C) (T : Coordinates d →L[ℝ] Coordinates m)
    (B : Coordinates d → Coordinates d → Coordinates m) (a b y z : Coordinates d) :
    cross C T B a b y z - cross C T B b a y z + cross C T B y a b z - cross C T B z a b y =
      boundary C T (fun x u => B x u - B u x) a b y z := by
  unfold cross boundary
  simp only [map_sub,sub_apply]
  linarith only [h.2 (B a b) (T y) (T z), h.1 (T b) (B a y) (T z),
    h.2 (T b) (T y) (B a z), h.2 (B b a) (T y) (T z), h.2 (T z) (T a) (B b y),
    alt.neg C h (T a) (T y) (B b z), h.2 (T z) (B y a) (T b),h.2 (T z) (T a) (B y b),
    h.2 (B y z) (T a) (T b), h.2 (T y) (B z a) (T b), h.2 (T y) (T a) (B z b),
    h.2 (B z y) (T a) (T b)]

variable {G M : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M]

omit [LieGroup (𝓡 d) ∞ G] [LieGroup (𝓡 m) ∞ M] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem cross_closed (C : TriC m) (h : alt C) (hc : cocycle M C)
    (T : Coordinates d →L[ℝ] Coordinates m) (B : Coordinates d → Coordinates d → Coordinates m)
    (he : ∀ x u, B x u - B u x = br M (T x) (T u) - T (br G x u)) (a b y z : Coordinates d) :
    cross C T B a b y z - cross C T B b a y z + cross C T B y a b z - cross C T B z a b y =
      -boundary C T (fun x u => T (br G x u)) a b y z := by
  rw [cross_alternating C h T B,funext (fun x => funext (he x))]
  unfold boundary
  simp only [map_sub,sub_apply]
  linarith only [hc (T a) (T b) (T y) (T z)]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem derivative_cross (C : TriC m)
    {T : G → Coordinates d →L[ℝ] Coordinates m}
    (hT : ContMDiff (𝓡 d) 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates m) ∞ T) (p : G)
    (a b y z : Coordinates d) :
    rightD (fun q => pullTri C (T q) b y z) p a =
      cross C (T p) (fun x v => rightD (fun q => T q v) p x) a b y z := by
  have h (v : Coordinates d) : ContMDiff (𝓡 d) (𝓡 m) ∞ (fun t : G => T (t*p) v) :=
    (hT.comp (contMDiff_id.mul contMDiff_const)).clm_apply contMDiff_const
  simp only [rightD,pullTri_app,cross]
  rw [diff_tri C (h b) (h y) (h z)]
  simp only [one_mul]

end Four
section Closed
open MeasureTheory
variable {d m : ℕ} {G M : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] [Measure.IsMulLeftInvariant μ]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem average_closed (C : TriC m) (h : alt C) (hc : cocycle M C)
    {f : G → M} (hf : ContMDiff (𝓡 d) (𝓡 m) ∞ f) :
    cocycle G (∫ p, pullTri C (speed (d := d) (m := m) f p) ∂μ) := by
  let T := speed (d := d) (m := m) f
  let P (p : G) := pullTri C (T p)
  let g (x y z : Coordinates d) (p : G) := P p x y z
  have hT := smooth_speed hf
  have hP : ContMDiff (𝓡 d) 𝓘(ℝ,TriC d) ∞ P := smooth_pullTri C hT
  have hg (x y z : Coordinates d) : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (g x y z) :=
    ((hP.clm_apply contMDiff_const).clm_apply contMDiff_const).clm_apply contMDiff_const
  have hi (x y z : Coordinates d) : Integrable (g x y z) μ :=
    (hg x y z).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let k (a b y z : Coordinates d) (p : G) := rightD (g b y z) p a
  have hk (a b y z : Coordinates d) : Integrable (k a b y z) μ :=
    ((smooth_rightD (hg b y z)).continuous.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz (a b y z : Coordinates d) : (∫ p, k a b y z p ∂μ) = 0 :=
    haar_zero μ (hg b y z) a
  intro a b y z
  let B (p : G) (x v : Coordinates d) := rightD (fun q => T q v) p x
  have hB (p : G) (x v : Coordinates d) :
      B p x v - B p v x = br M (T p x) (T p v) - T p (br G x v) := right_structure hf p x v
  have hr (p : G) (a b y z : Coordinates d) : k a b y z p = cross C (T p) (B p) a b y z :=
    derivative_cross C hT p a b y z
  have he (p : G) :
      g y z (br G a b) p + g z (br G y a) b p + g z a (br G y b) p -
      g y (br G z a) b p - g y a (br G z b) p + g (br G y z) a b p =
      -(k a b y z p - k b a y z p + k y a b z p - k z a b y p) := by
    rw [hr,hr,hr,hr,cross_closed C h hc (T p) (B p) (hB p),neg_neg]
    rfl
  change (∫ p, P p ∂μ) y z (br G a b) + (∫ p, P p ∂μ) z (br G y a) b +
    (∫ p, P p ∂μ) z a (br G y b) - (∫ p, P p ∂μ) y (br G z a) b -
    (∫ p, P p ∂μ) y a (br G z b) + (∫ p, P p ∂μ) (br G y z) a b = 0
  simp only [integral_tri μ hP.continuous]
  have hv := integral_congr_ae (μ := μ) (Eventually.of_forall he)
  rw [integral_add ((((hi _ _ _).fun_add (hi _ _ _)).fun_add (hi _ _ _)).sub' (hi _ _ _) |>.sub'
       (hi _ _ _)) (hi _ _ _), integral_sub ((((hi _ _ _).fun_add (hi _ _ _)).fun_add (hi _ _ _)).sub'
       (hi _ _ _)) (hi _ _ _),integral_sub (((hi _ _ _).fun_add (hi _ _ _)).fun_add (hi _ _ _)) (hi _ _ _),
       integral_add ((hi _ _ _).fun_add (hi _ _ _)) (hi _ _ _), integral_add (hi _ _ _) (hi _ _ _),
       integral_neg,integral_sub (((hk _ _ _ _).sub' (hk _ _ _ _)).fun_add (hk _ _ _ _)) (hk _ _ _ _),
       integral_add ((hk _ _ _ _).sub' (hk _ _ _ _)) (hk _ _ _ _),
       integral_sub (hk _ _ _ _) (hk _ _ _ _)] at hv
  simp only [hz,sub_zero,add_zero,neg_zero] at hv
  exact hv
end Closed
section CycleAlgebra
variable {n : ℕ}

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def varTri (C : TriC n) (x y z a b c : Coordinates n) :=
  C a y z + C x b z + C x y c

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem varTri_cycle (C : TriC n) (h : alt C) (x y z a b c : Coordinates n) :
    varTri C x y z a b c = varTri C y z x b c a := by
  unfold varTri
  linarith only [h.2 a y z,h.2 x b z,h.2 x y c]

variable {M : Type u} [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem cycle_algebra (C : TriC n) (hc : alt C) (h : cocycle M C)
    (ha : ∀ x y : Coordinates n, br M x y = -br M y x)
    (B U V W du dv dw bu bv bw uv uw vu vw wu wv : Coordinates n)
    (hu : du - bu = br M B U) (hv : dv - bv = br M B V) (hw : dw - bw = br M B W)
    (huv : uv - vu = br M U V - W) (hvw : vw - wv = br M V W - U)
    (hwu : wu - uw = br M W U - V) :
    varTri C U V W du dv dw =
    varTri C B V W bu uv uw + varTri C B W U bv vw vu + varTri C B U V bw wu wv := by
  have hh := h B U V W
  rw [ha V B,ha V U,ha W B] at hh
  simp only [map_neg,neg_apply] at hh
  have e₁ : C B V V = 0 := by linarith only [alt.swap C hc B V V]
  have e₂ : C B W W = 0 := by linarith only [alt.swap C hc B W W]
  have e₃ : C B U U = 0 := by linarith only [alt.swap C hc B U U]
  have g₁ := congrArg (fun t => C B t W) huv
  have g₂ := congrArg (fun t => C B t U) hvw
  have g₃ := congrArg (fun t => C B t V) hwu
  simp only [map_sub,sub_apply,e₁,e₂,e₃] at g₁ g₂ g₃
  unfold varTri
  rw [sub_eq_iff_eq_add.mp hu,sub_eq_iff_eq_add.mp hv,sub_eq_iff_eq_add.mp hw]
  simp only [map_add,add_apply]
  linarith only [hh,g₁,g₂,g₃,
    hc.2 (br M B U) V W,hc.1 W (br M B V) U,hc.2 U V (br M B W),
    hc.2 W B (br M U V),hc.2 V B (br M W U),hc.2 (br M V W) B U,
    alt.swap C hc B W (br M U V),alt.swap C hc B V (br M W U),alt.swap C hc B U (br M V W),
    hc.2 U bv W,hc.2 bw U V,alt.swap C hc B V uw,alt.swap C hc B W vu,alt.swap C hc B U wv]

end CycleAlgebra
section Cycle
variable {d m : ℕ} {G M : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def loopSpeed (F : G → M → M) (a : G) (p : M) : Coordinates m →L[ℝ] Coordinates m :=
  speed (F a) p

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def moveSpeed (F : G → M → M) (a : G) (p : M) : Coordinates d →L[ℝ] Coordinates m :=
  speed (fun b => F b p) a

variable {F : G → M → M}
    (hf : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (Function.uncurry F))
include hf

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_loopSpeed :
    ContMDiff ((𝓡 d).prod (𝓡 m)) 𝓘(ℝ,Coordinates m →L[ℝ] Coordinates m) ∞
      (Function.uncurry (loopSpeed (m := m) F)) := by
  apply smooth_log0 (f := fun q : G × M => fun t : M => F q.1 (t*q.2))
  exact hf.comp ((contMDiff_fst.comp contMDiff_fst).prodMk
    (contMDiff_snd.mul (contMDiff_snd.comp contMDiff_fst)))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_moveSpeed :
    ContMDiff ((𝓡 d).prod (𝓡 m)) 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates m) ∞
      (Function.uncurry (moveSpeed (d := d) (m := m) F)) := by
  apply smooth_log0 (f := fun q : G × M => fun t : G => F (t*q.1) q.2)
  exact hf.comp ((contMDiff_snd.mul (contMDiff_fst.comp contMDiff_fst)).prodMk
    (contMDiff_snd.comp contMDiff_fst))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem mixed_speed (a : G) (p : M) (x : Coordinates d) (u : Coordinates m) :
    rightD (fun b => loopSpeed F b p u) a x - rightD (fun q => moveSpeed F a q x) p u =
    br M (moveSpeed F a p x) (loopSpeed F a p u) := by
  let H (b : G) (q : M) := F (b*a) (q*p)
  have hh : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (Function.uncurry H) :=
    hf.comp ((contMDiff_fst.mul contMDiff_const).prodMk (contMDiff_snd.mul contMDiff_const))
  have h := mixed_log hh x u
  rw [show (fun b => H b 1) = (fun b => F (b*a) p) from by funext; simp [H],
    show H 1 = (fun q => F a (q*p)) from by funext; simp [H]] at h
  exact h

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def cycleVal (C : TriC m) (F : G → M → M) (u v w : Coordinates m) (a : G) (p : M) :=
  C (loopSpeed F a p u) (loopSpeed F a p v) (loopSpeed F a p w)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def cycleCon (C : TriC m) (F : G → M → M) (x : Coordinates d) (v w : Coordinates m) (a : G) (p : M) :=
  C (moveSpeed F a p x) (loopSpeed F a p v) (loopSpeed F a p w)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_cycleVal (C : TriC m) (u v w : Coordinates m) :
    ContMDiff ((𝓡 d).prod (𝓡 m)) 𝓘(ℝ) ∞ (Function.uncurry (cycleVal C F u v w)) := by
  have h (z : Coordinates m) : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞
      (fun q : G × M => loopSpeed F q.1 q.2 z) :=
    (smooth_loopSpeed hf).clm_apply contMDiff_const
  have hh : ContMDiff (𝓡 m) 𝓘(ℝ,PairC m) ∞ C := C.contMDiff
  exact ((hh.comp (h u)).clm_apply (h v)).clm_apply (h w)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_cycleCon (C : TriC m) (x : Coordinates d) (v w : Coordinates m) (a : G) :
    ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (cycleCon C F x v w a) := by
  have h (z : Coordinates m) : ContMDiff (𝓡 m) (𝓡 m) ∞
      (fun p : M => loopSpeed F a p z) :=
    ((smooth_loopSpeed hf).comp (contMDiff_const.prodMk contMDiff_id)).clm_apply contMDiff_const
  have h' : ContMDiff (𝓡 m) (𝓡 m) ∞ (fun p => moveSpeed F a p x) :=
    ((smooth_moveSpeed hf).comp (contMDiff_const.prodMk contMDiff_id)).clm_apply contMDiff_const
  have hh : ContMDiff (𝓡 m) 𝓘(ℝ,PairC m) ∞ C := C.contMDiff
  exact ((hh.comp h').clm_apply (h v)).clm_apply (h w)
end Cycle
-- 对一组满足循环括号关系的向量计算三形式的积分。作用群连通，沿作用的变分积分为零。
section Period
open MeasureTheory
variable {d m : ℕ} {G M : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M]
    {F : G → M → M}
    (hf : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (Function.uncurry F))
    {C : TriC m} (hc : alt C) (h : cocycle M C)
    {u v w : Coordinates m} (huv : br M u v = w) (hvw : br M v w = u) (hwu : br M w u = v)
include hf hc h huv hvw hwu

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem variation_period (a : G) (p : M) (x : Coordinates d) :
    rightD (fun b => cycleVal C F u v w b p) a x =
      rightD (cycleCon C F x v w a) p u + rightD (cycleCon C F x w u a) p v +
      rightD (cycleCon C F x u v a) p w := by
  let T := loopSpeed (m := m) F
  let B (q : M) := moveSpeed (m := m) F a q x
  let D (z : Coordinates m) := rightD (fun b => T b p z) a x
  let t (y z : Coordinates m) := rightD (fun q => T a q z) p y
  have ht (z : Coordinates m) : ContMDiff (𝓡 m) (𝓡 m) ∞ (fun q => T a (q*p) z) :=
    ((smooth_loopSpeed hf).comp (contMDiff_const.prodMk (contMDiff_id.mul contMDiff_const))).clm_apply
      contMDiff_const
  have hd (z : Coordinates m) : ContMDiff (𝓡 d) (𝓡 m) ∞ (fun b => T (b*a) p z) :=
    ((smooth_loopSpeed hf).comp ((contMDiff_id.mul contMDiff_const).prodMk contMDiff_const)).clm_apply
      contMDiff_const
  have hb : ContMDiff (𝓡 m) (𝓡 m) ∞ (fun q => B (q*p)) :=
    ((smooth_moveSpeed hf).comp (contMDiff_const.prodMk (contMDiff_id.mul contMDiff_const))).clm_apply
      contMDiff_const
  have he (y z : Coordinates m) (q : Coordinates m) :
      rightD (cycleCon C F x y z a) p q =
        varTri C (B p) (T a p y) (T a p z) (rightD B p q) (t q y) (t q z) := by
    have he' := diff_tri C hb (ht y) (ht z) 1 q
    simp only [one_mul] at he'
    exact he'
  have h0 : rightD (fun b => cycleVal C F u v w b p) a x =
      varTri C (T a p u) (T a p v) (T a p w) (D u) (D v) (D w) := by
    have he' := diff_tri C (hd u) (hd v) (hd w) 1 x
    simp only [one_mul] at he'
    exact he'
  have hs (y z : Coordinates m) : t y z - t z y =
      br M (T a p y) (T a p z) - T a p (br M y z) :=
    right_structure (f := F a) (hf.comp (contMDiff_const.prodMk contMDiff_id)) p y z
  rw [h0,he,he,he]
  refine cycle_algebra C hc h (br_anti M) (B p) (T a p u) (T a p v) (T a p w)
    (D u) (D v) (D w) (rightD B p u) (rightD B p v) (rightD B p w)
    (t u v) (t u w) (t v u) (t v w) (t w u) (t w v)
    (mixed_speed hf a p x u) (mixed_speed hf a p x v) (mixed_speed hf a p x w) ?_ ?_ ?_
  · rw [hs,huv]
  · rw [hs,hvw]
  · rw [hs,hwu]

omit hf hc h huv hvw hwu in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem integral_stationary [ConnectedSpace G] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ]
    {φ : G → M → ℝ} (hφ : ContMDiff ((𝓡 d).prod (𝓡 m)) 𝓘(ℝ) ∞ (Function.uncurry φ))
    (hz : ∀ k (x : Coordinates d), (∫ p, rightD (fun b => φ b p) k x ∂μ) = 0)
    (a b : G) : (∫ p, φ a p ∂μ) = ∫ p, φ b p ∂μ := by
  let f (a : G) := ∫ p, φ a p ∂μ
  have hp : ContMDiff ((𝓡 m).prod (𝓡 d)) 𝓘(ℝ) ∞ (Function.uncurry (fun p a => φ a p)) :=
    hφ.comp (f := fun q : M × G => (q.2,q.1)) (contMDiff_snd.prodMk contMDiff_fst)
  have h0 : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f := mean_vector μ (F := fun p a => φ a p) hp
  apply diff_right_const h0 _ a b
  intro k x
  have hs : ContMDiff ((𝓡 m).prod (𝓡 d)) 𝓘(ℝ) ∞
      (Function.uncurry (fun p t => φ (t*k) p)) :=
    hp.comp (f := fun q : M × G => (q.1,q.2*k)) (contMDiff_fst.prodMk (contMDiff_snd.mul contMDiff_const))
  exact (mean_diff μ (F := fun p t => φ (t*k) p) hs 1 x).trans (hz k x)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem const_period [ConnectedSpace G] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsTopologicalGroup M] (μ : Measure M) [IsFiniteMeasure μ] [Measure.IsMulLeftInvariant μ]
    (a b : G) : (∫ p, cycleVal C F u v w a p ∂μ) = ∫ p, cycleVal C F u v w b p ∂μ := by
  refine integral_stationary μ (φ := cycleVal C F u v w) (smooth_cycleVal hf C u v w) ?_ a b
  intro k x
  let r (z l j : Coordinates m) (p : M) := rightD (cycleCon C F x l j k) p z
  have hr (z l j : Coordinates m) : Integrable (r z l j) μ :=
    ((smooth_rightD (smooth_cycleCon hf C x l j k)).continuous.clm_apply continuous_const
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz (z l j : Coordinates m) : (∫ p, r z l j p ∂μ) = 0 :=
    haar_zero μ (smooth_cycleCon hf C x l j k) z
  have hv := integral_congr_ae (μ := μ) (Eventually.of_forall fun p =>
    variation_period hf hc h huv hvw hwu k p x)
  refine hv.trans ?_
  change (∫ p, r u v w p + r v w u p + r w u v p ∂μ) = 0
  rw [integral_add ((hr _ _ _).fun_add (hr _ _ _)) (hr _ _ _),integral_add (hr _ _ _) (hr _ _ _),
    hz,hz,hz,add_zero,add_zero]
end Period
section Nonzero
open MeasureTheory
variable {d m : ℕ} {G M : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M]
    [CompactSpace G] [CompactSpace M] [T2Space G] [T2Space M]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure G) [IsFiniteMeasure μ] (ν : Measure M) [IsFiniteMeasure ν]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def meanTri (μ : Measure G) (C : TriC m) (F : G → M → M) (p : M) :=
  ∫ a, pullTri C (loopSpeed (m := m) F a p) ∂μ

omit [CompactSpace M] [T2Space G] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_meanTri {F : G → M → M}
    (hf : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (Function.uncurry F)) (C : TriC m) :
    ContMDiff (𝓡 m) 𝓘(ℝ,TriC m) ∞ (meanTri μ C F) :=
  mean_vector μ (F := fun a p => pullTri C (loopSpeed (m := m) F a p))
    (smooth_pullTri C (smooth_loopSpeed hf))

omit [CompactSpace M] [T2Space G] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem meanTri_cont {F : G → M → M}
    (hf : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (Function.uncurry F)) (C : TriC m) (p : M) :
    Continuous (fun a => pullTri C (loopSpeed (m := m) F a p)) := by
  let f (q : G × M) := loopSpeed (m := m) F q.1 q.2
  have h : Continuous (fun q => pullTri C (f q)) :=
    (smooth_pullTri C (f := f) (smooth_loopSpeed hf)).continuous
  exact h.comp (f := fun a : G => (a,p)) (continuous_id.prodMk continuous_const)

omit [CompactSpace M] [T2Space G] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem meanTri_apply {F : G → M → M}
    (hf : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (Function.uncurry F)) (C : TriC m)
    (p : M) (u v w : Coordinates m) :
    meanTri μ C F p u v w = ∫ a, cycleVal C F u v w a p ∂μ := by
  have h := integral_tri μ (meanTri_cont hf C p) u v w
  simp only [pullTri_app] at h
  unfold meanTri cycleVal
  exact h

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem mean_nonzero [ConnectedSpace G] [IsTopologicalGroup M]
    [Measure.IsMulLeftInvariant ν] [NeZero μ] [NeZero ν]
    {F : G → M → M} (hf : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (Function.uncurry F))
    (h1 : F 1 = id) {C : TriC m} (hc : alt C) (h : cocycle M C)
    {u v w : Coordinates m} (huv : br M u v = w) (hvw : br M v w = u) (hwu : br M w u = v)
    (hp : C u v w ≠ 0) :
    (∫ p, meanTri μ C F p u v w ∂ν) ≠ 0 := by
  let _ : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact (Coordinates d) G
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (Coordinates m) M
  have hv : Integrable (Function.uncurry (cycleVal C F u v w)) (μ.prod ν) :=
    (smooth_cycleVal hf C u v w).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hid (p : M) : loopSpeed (m := m) F 1 p = ContinuousLinearMap.id ℝ _ := by
    have h0 : (fun a : M => F 1 (a*p)) = fun a => a*p := by rw [h1]; rfl
    unfold loopSpeed speed
    rw [h0]
    change log0 (d := m) (n := m) (fun t => id t * p) = _
    rw [log0_shift (f := id),log0_eq (show id (1 : M) = 1 from rfl),mfderiv_id]
    rfl
  have he (p : M) : cycleVal C F u v w 1 p = C u v w := by
    simp only [cycleVal,hid,ContinuousLinearMap.id_apply]
  have hμ : 0 < μ.real univ := ENNReal.toReal_pos (NeZero.ne (μ univ)) (measure_ne_top _ _)
  have hν : 0 < ν.real univ := ENNReal.toReal_pos (NeZero.ne (ν univ)) (measure_ne_top _ _)
  have hfun : (fun p => meanTri μ C F p u v w) = fun p => ∫ a, cycleVal C F u v w a p ∂μ :=
    funext fun p => meanTri_apply μ hf C p u v w
  rw [hfun,← integral_integral_swap hv]
  have heq : (fun a => ∫ p, cycleVal C F u v w a p ∂ν) =
      (fun _ : G => ∫ p, cycleVal C F u v w 1 p ∂ν) :=
    funext fun a => const_period hf hc h huv hvw hwu ν a 1
  rw [heq]
  simp_rw [he]
  simp only [integral_const,smul_eq_mul]
  exact mul_ne_zero hμ.ne' (mul_ne_zero hν.ne' hp)
end Nonzero
section VelocityAction
variable {d m : ℕ} {G M : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M] [MulAction G M]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def tangentAct (a : G) (p : M) : Coordinates m →L[ℝ] Coordinates m :=
  speed (fun q => a • q) p

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def evalAct (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [MulAction G M] (p : M) : Coordinates d →L[ℝ] Coordinates m :=
  log0 (fun a : G => a • p)

omit [TopologicalSpace G] [LieGroup (𝓡 d) ∞ G] [LieGroup (𝓡 m) ∞ M] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem tangentAct_one (p : M) : tangentAct (m := m) (1 : G) p = ContinuousLinearMap.id ℝ _ := by
  unfold tangentAct speed
  rw [show (fun t : M => (1 : G) • (t*p)) = (fun t => t*p) by funext; simp]
  change log0 (d := m) (n := m) (fun t => id t * p) = _
  rw [log0_shift (f := id),log0_eq (show id (1 : M) = 1 from rfl),mfderiv_id]
  rfl

variable (hs : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (fun p : G × M => p.1 • p.2))
include hs

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_evalAct :
    ContMDiff (𝓡 m) 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates m) ∞ (evalAct (M := M) (m := m) (d := d) G) :=
  smooth_log0 (f := fun p : M => fun a : G => a • p) (hs.comp (contMDiff_snd.prodMk contMDiff_fst))

omit [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem tangentAct_mul (a b : G) (p : M) (v : Coordinates m) :
    tangentAct (a*b) p v = tangentAct a (b • p) (tangentAct b p v) := by
  have ha : ContMDiff (𝓡 m) (𝓡 m) ∞ (fun q : M => a • q) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hb : ContMDiff (𝓡 m) (𝓡 m) ∞ (fun t : M => b • (t*p)) :=
    hs.comp (contMDiff_const.prodMk (contMDiff_id.mul contMDiff_const))
  have h := log_speed ha hb v
  simp only [Function.comp_def,one_mul,← mul_smul] at h
  exact h

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem evalAct_eq (p : M) (a : G) (v : Coordinates d) :
    evalAct (m := m) G (a • p) (Adj a v) = tangentAct a p (evalAct (m := m) (d := d) G p v) := by
  have h (p : M) : ContMDiff (𝓡 d) (𝓡 m) ∞ (fun b : G => b • p) :=
    hs.comp (contMDiff_id.prodMk contMDiff_const)
  have ha : ContMDiff (𝓡 m) (𝓡 m) ∞ (fun q : M => a • q) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have he := log0_comp_one (h (a • p)) (smooth_conjG a) (conjG_one a) v
  rw [show (fun b : G => b • a • p) ∘ conjG a =
    (fun q : M => a • q) ∘ (fun b : G => b • p) from by ext; simp [conjG,mul_smul],
    log_speed ha (h p),one_smul] at he
  exact he.symm

omit [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem evalAct_surj (p : M) (hsurj : Function.Surjective
    (mfderiv (𝓡 d) (𝓡 m) (fun a : G => a • p) 1)) :
    Function.Surjective (evalAct (d := d) (m := m) G p) := by
  let r (q : M) := q * p⁻¹
  let s (q : M) := q * p
  let f (a : G) := a • p
  have hr : ContMDiff (𝓡 m) (𝓡 m) ∞ r := contMDiff_id.mul contMDiff_const
  have ht : ContMDiff (𝓡 m) (𝓡 m) ∞ s := contMDiff_id.mul contMDiff_const
  have hf : ContMDiff (𝓡 d) (𝓡 m) ∞ f := hs.comp (contMDiff_id.prodMk contMDiff_const)
  have he := mfderiv_comp (1 : M) (hr.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))
  rw [mfderiv_congr (show r ∘ s = id from by ext; simp [r,s]),mfderiv_id,
    mfderiv_congr_point (f := r) (show s 1 = p from one_mul p)] at he
  have h := mfderiv_comp (1 : G) (hr.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [mfderiv_congr_point (f := r) (show f 1 = p from one_smul G p)] at h
  intro v
  obtain ⟨u,hu⟩ := hsurj (mfderiv (𝓡 m) (𝓡 m) s 1 v)
  use u
  have eh : evalAct (d := d) (m := m) G p = mfderiv (𝓡 d) (𝓡 m) (r ∘ f) 1 := by
    unfold evalAct log0
    rw [mfderiv_congr (show (fun a : G => a • p * ((1 : G) • p)⁻¹) = r ∘ f by
      funext; simp [r,f])]
  rw [eh,h]
  refine Eq.trans ?_ (DFunLike.congr_fun he.symm v)
  exact congrArg (fun w : Coordinates m => (show Coordinates m from mfderiv (𝓡 m) (𝓡 m) r p w)) hu
end VelocityAction
section Eval
variable {d m : ℕ} {G M : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M] [MulAction G M]
    (hs : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (fun p : G × M => p.1 • p.2))
include hs

omit [LieGroup (𝓡 d) ∞ G] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem along_orbit {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ,V) ∞ f) (p : M) (x : Coordinates d) :
    diff (fun a : G => f (a • p)) 1 x = rightD f p (evalAct (m := m) (d := d) G p x) := by
  have hp : ContMDiff (𝓡 d) (𝓡 m) ∞ (fun a : G => a • p) :=
    hs.comp (contMDiff_id.prodMk contMDiff_const)
  have h := diff_speed hf hp x
  rw [one_smul] at h
  exact h

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem eval_structure (p : M) (x y : Coordinates d) :
    rightD (fun q => evalAct (m := m) (d := d) G q y) p (evalAct (m := m) (d := d) G p x) -
      rightD (fun q => evalAct (m := m) (d := d) G q x) p (evalAct (m := m) (d := d) G p y) =
    br M (evalAct (m := m) (d := d) G p x) (evalAct (m := m) (d := d) G p y) - evalAct (m := m) (d := d) G p (br G x y) := by
  let K := evalAct (M := M) (m := m) (d := d) G
  let r (a : G) := a • p
  have hr : ContMDiff (𝓡 d) (𝓡 m) ∞ r := hs.comp (contMDiff_id.prodMk contMDiff_const)
  have hK : ContMDiff (𝓡 d) 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates m) ∞ (K ∘ r) :=
    (smooth_evalAct hs).comp hr
  have hA : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun a : G => Adj a y) :=
    (smooth_Adj (d := d)).clm_apply contMDiff_const
  have h0 : (K ∘ r) (1 : G) = K p := congrArg K (one_smul G p)
  have h1 : diff (fun a : G => tangentAct a p (K p y)) 1 x =
      K p (br G x y) + rightD (fun q => K q y) p (K p x) := by
    rw [show (fun a : G => tangentAct a p (K p y)) = (fun a : G => (K ∘ r) a (Adj a y)) from
      funext fun a => (evalAct_eq hs p a y).symm, diff_eval hK hA,h0,Adj_one,
      ContinuousLinearMap.id_apply,← diff_fixed hK,← along_orbit hs ((smooth_evalAct hs).clm_apply
      (contMDiff_const (c := y)))]
    have h : diff (fun a : G => Adj a y) 1 x = br G x y := deriv_Adj_apply _ _
    rw [h]
    rfl
  let F (a : G) (b : M) := a • (b*p)
  have hF : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (Function.uncurry F) :=
    hs.comp (contMDiff_fst.prodMk (contMDiff_snd.mul contMDiff_const))
  have h := mixed_log hF x (K p y)
  have hl : (fun a => F a 1) = r := by funext a; simp [F,r]
  have hv : log0 (d := m) (n := m) (F 1) = ContinuousLinearMap.id ℝ _ :=
    tangentAct_one (G := G) p
  rw [hl,hv,ContinuousLinearMap.id_apply] at h
  change diff (fun a : G => tangentAct a p (K p y)) 1 x -
      rightD (fun q => K q x) p (K p y) = br M (K p x) (K p y) at h
  rw [h1,add_sub_assoc,add_comm] at h
  exact eq_sub_iff_add_eq.mpr h
end Eval
section Invariant
open MeasureTheory
variable {d m : ℕ} {G M : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M] [MulAction G M]
    (hs : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (fun p : G × M => p.1 • p.2))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def back (a : G) (p : M) := a⁻¹ • p

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem inv_derivative (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] (v : Coordinates d) :
    (mfderiv (𝓡 d) (𝓡 d) (fun a : G => a⁻¹) 1 v : Coordinates d) = -v := by
  have h := log0_inv (f := @id G) (n := d) (d := d) contMDiff_id v
  rw [log0_eq (f := fun a : G => (id a)⁻¹) (by simp),
      log0_eq (f := @id G) rfl] at h
  simp only [id_eq,inv_one,Adj_one,mfderiv_id,ContinuousLinearMap.id_apply] at h
  exact h

include hs
omit [Group M] [LieGroup (𝓡 m) ∞ M] in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_back :
    ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (Function.uncurry (back (G := G) (M := M))) :=
  hs.comp (contMDiff_fst.inv.prodMk contMDiff_snd)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem speed_back (p : M) (a : G) (x : Coordinates d) :
    speed (m := m) (fun b : G => back b p) a x =
      -tangentAct a⁻¹ p (evalAct (m := m) (d := d) G p x) := by
  have hp : ContMDiff (𝓡 d) (𝓡 m) ∞ (fun b : G => b • p) :=
    hs.comp (contMDiff_id.prodMk contMDiff_const)
  have ha : ContMDiff (𝓡 m) (𝓡 m) ∞ (fun q : M => a⁻¹ • q) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hi : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun b : G => b⁻¹) := contMDiff_id.inv
  have h := log_speed ha (hp.comp hi) x
  rw [log0_comp_one hp hi inv_one,inv_derivative G] at h
  simp only [Function.comp_def,inv_one,one_smul,map_neg] at h
  unfold speed back
  simp only [mul_inv_rev,mul_smul]
  exact h

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
    (μ : Measure G) [IsFiniteMeasure μ] [Measure.IsMulLeftInvariant μ]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem avg_invariant (C : TriC m) (p : M) (b : G) (x y z : Coordinates m) :
    meanTri μ C back (b • p) (tangentAct b p x) (tangentAct b p y) (tangentAct b p z) =
      meanTri μ C back p x y z := by
  rw [meanTri_apply μ (smooth_back hs),meanTri_apply μ (smooth_back hs),
    ← integral_mul_left_eq_self (fun a => cycleVal C back (tangentAct b p x)
      (tangentAct b p y) (tangentAct b p z) a (b • p)) b]
  apply integral_congr_ae
  filter_upwards with a
  have h (v : Coordinates m) : loopSpeed back (b*a) (b • p) (tangentAct b p v) =
      loopSpeed back a p v := by
    change tangentAct (b*a)⁻¹ (b • p) (tangentAct b p v) = tangentAct a⁻¹ p v
    rw [← tangentAct_mul hs,mul_inv_rev,inv_mul_cancel_right]
  simp only [cycleVal,h]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem avg_cocycle (C : TriC m) (hc : alt C) (h : cocycle M C) (p : M) :
    cocycle G (pullTri (meanTri μ C back p) (evalAct (m := m) (d := d) G p)) := by
  have hp : ContMDiff (𝓡 d) (𝓡 m) ∞ (fun b : G => back b p) :=
    (smooth_back hs).comp (contMDiff_id.prodMk contMDiff_const)
  let T := speed (d := d) (m := m) (fun b : G => back b p)
  let U := pullTri (meanTri μ C back p) (evalAct (m := m) (d := d) G p)
  have he : (∫ a, pullTri C (T a) ∂μ) = -U := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    apply ContinuousLinearMap.ext
    intro z
    rw [integral_tri μ (smooth_pullTri C (smooth_speed hp)).continuous,neg_apply,neg_apply,neg_apply]
    unfold U
    rw [pullTri_app,meanTri_apply μ (smooth_back hs),← integral_neg]
    apply integral_congr_ae
    filter_upwards with a
    simp only [pullTri_app,speed_back hs,map_neg,neg_apply,neg_neg]
    rfl
  have hh := average_closed μ C hc h hp
  rw [he] at hh
  intro a b y z
  specialize hh a b y z
  simp only [neg_apply] at hh
  change U y z (br G a b) + U z (br G y a) b + U z a (br G y b) -
    U y (br G z a) b - U y a (br G z b) + U (br G y z) a b = 0
  linarith only [hh]
end Invariant
section Split
variable {d m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates m) M]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_split (K : M → Coordinates d →L[ℝ] Coordinates m)
    (hk : ContMDiff (𝓡 m) 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates m) ∞ K)
    (hs : ∀ p : M, Function.Surjective (K p)) :
    ∃ T : M → Coordinates m →L[ℝ] Coordinates d,
      ContMDiff (𝓡 m) 𝓘(ℝ,Coordinates m →L[ℝ] Coordinates d) ∞ T ∧
      ∀ (p : M) v, K p (T p v) = v := by
  let A (p : M) := ContinuousLinearMap.adjoint (K p)
  let B (p : M) := (K p).comp (A p)
  have hB (p : M) : (B p).IsInvertible := by
    have hinj : Function.Injective (A p) := by
      change Function.Injective (A p).toLinearMap
      apply LinearMap.ker_eq_bot.mp
      have ht : LinearMap.range (K p).toLinearMap = ⊤ := LinearMap.range_eq_top.mpr (hs p)
      exact ((K p).orthogonal_range).symm.trans (by rw [ht,Submodule.top_orthogonal_eq_bot])
    have hi : Function.Injective (B p) := (K p).self_comp_adjoint_injective_iff.mpr hinj
    let he := LinearEquiv.ofBijective (B p).toLinearMap
      ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
    exact ⟨he.toContinuousLinearEquiv,rfl⟩
  refine ⟨fun p => (A p).comp (B p).inverse,?_,fun p v => (hB p).self_apply_inverse v⟩
  let L : (Coordinates d →L[ℝ] Coordinates m) →L[ℝ] (Coordinates m →L[ℝ] Coordinates d) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have ha : ContMDiff (𝓡 m) 𝓘(ℝ,Coordinates m →L[ℝ] Coordinates d) ∞ A :=
    L.contMDiff.comp hk
  have hb : ContMDiff (𝓡 m) 𝓘(ℝ,Coordinates m →L[ℝ] Coordinates m) ∞ B := hk.clm_comp ha
  exact fun p => (ha p).clm_comp ((hB p).contDiffAt_map_inverse.contMDiffAt.comp p (hb p))
end Split
section Descent
variable {d m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates m) M]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def restrictPair (A : PairC d) (T : Coordinates m →L[ℝ] Coordinates d) : PairC m :=
  (T.precomp ℝ).comp (A.comp T)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_restrictPair {A : M → PairC d} {T : M → Coordinates m →L[ℝ] Coordinates d}
    (hA : ContMDiff (𝓡 m) 𝓘(ℝ,PairC d) ∞ A)
    (ht : ContMDiff (𝓡 m) 𝓘(ℝ,Coordinates m →L[ℝ] Coordinates d) ∞ T) :
    ContMDiff (𝓡 m) 𝓘(ℝ,PairC m) ∞ (fun p => restrictPair (A p) (T p)) :=
  (ht.clm_precomp (F₃ := ℝ)).clm_comp (hA.clm_comp ht)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_varyTri {C : M → TriC m} {L : M → Coordinates d →L[ℝ] Coordinates m}
    (hC : ContMDiff (𝓡 m) 𝓘(ℝ,TriC m) ∞ C)
    (hl : ContMDiff (𝓡 m) 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates m) ∞ L) :
    ContMDiff (𝓡 m) 𝓘(ℝ,TriC d) ∞ (fun p => pullTri (C p) (L p)) :=
  ((hl.clm_precomp (F₃ := ℝ)).clm_postcomp (F₁ := Coordinates d)).clm_comp
    ((hl.clm_precomp (F₃ := DualC m)).clm_comp (hC.clm_comp hl))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_beta (R : PairC d →L[ℝ] DualC d) {U : M → TriC d}
    (hu : ContMDiff (𝓡 m) 𝓘(ℝ,TriC d) ∞ U) :
    ContMDiff (𝓡 m) 𝓘(ℝ,PairC d) ∞ (fun p => beta R (U p)) := by
  let L := (ContinuousLinearMap.flipₗᵢ ℝ (Coordinates d) (Coordinates d) ℝ).toLinearIsometry.toContinuousLinearMap
  exact L.contMDiff.comp ((contMDiff_const (c := R)).clm_comp hu)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem descend_pair {A : M → PairC d} {K : M → Coordinates d →L[ℝ] Coordinates m}
    (ha : ContMDiff (𝓡 m) 𝓘(ℝ,PairC d) ∞ A)
    (hk : ContMDiff (𝓡 m) 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates m) ∞ K)
    (hs : ∀ p, Function.Surjective (K p))
    (he : ∀ p x y, A p x y = -A p y x) (hz : ∀ p v, K p v = 0 → ∀ w, A p w v = 0) :
    ∃ θ : M → PairC m, ContMDiff (𝓡 m) 𝓘(ℝ,PairC m) ∞ θ ∧
      (∀ p u v, θ p u v = -θ p v u) ∧ ∀ p x y, θ p (K p x) (K p y) = A p x y := by
  obtain ⟨T,ht,hT⟩ := smooth_split K hk hs
  refine ⟨fun p => restrictPair (A p) (T p), smooth_restrictPair ha ht,
    fun p u v => he p _ _, ?_⟩
  intro p x y
  have h (v w : Coordinates d) : A p w (T p (K p v)) = A p w v :=
    sub_eq_zero.mp (by rw [← map_sub]; exact hz p _ (by rw [map_sub,hT,sub_self]) _)
  change A p (T p (K p x)) (T p (K p y)) = _
  rw [h,he,h,← he]
end Descent
section Primitive
variable {d m : ℕ} {G M : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M] [MulAction G M]
    (hs : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (fun p : G × M => p.1 • p.2))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def turn (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [MulAction G M] (p : M) (x y : Coordinates d) : Coordinates m :=
  rightD (fun q => evalAct (m := m) G q y) p (evalAct (m := m) G p x) +
    evalAct (m := m) G p (br G x y)

include hs
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem turn_diff (p : M) (x y : Coordinates d) :
    diff (fun a : G => (evalAct (M := M) (m := m) (d := d) G) (a • p) (Adj a y)) 1 x = turn (m := m) G p x y := by
  have h0 : ContMDiff (𝓡 d) 𝓘(ℝ,Coordinates d →L[ℝ] Coordinates m) ∞
      (fun a : G => (evalAct (M := M) (m := m) (d := d) G) (a • p)) :=
    (smooth_evalAct hs).comp (hs.comp (contMDiff_id.prodMk contMDiff_const))
  have hA : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun a : G => Adj a y) :=
    (smooth_Adj (d := d)).clm_apply contMDiff_const
  rw [diff_eval h0 hA,show diff (fun a : G => Adj a y) 1 x = br G x y from deriv_Adj_apply _ _,
      one_smul,Adj_one,ContinuousLinearMap.id_apply,← diff_fixed h0,add_comm]
  have h1 : ContMDiff (𝓡 m) (𝓡 m) ∞ (fun p : M => (evalAct (M := M) (m := m) (d := d) G) p y) :=
    (smooth_evalAct hs).clm_apply contMDiff_const
  exact congrArg (fun w => w + (evalAct (M := M) (m := m) (d := d) G) p (br G x y)) (along_orbit hs h1 p x)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem turn_br (p : M) (x y : Coordinates d) :
    turn (m := m) G p x y - turn (m := m) G p y x =
      br M ((evalAct (M := M) (m := m) (d := d) G) p x) ((evalAct (M := M) (m := m) (d := d) G) p y) + (evalAct (M := M) (m := m) (d := d) G) p (br G x y) := by
  unfold turn
  rw [add_sub_add_comm,eval_structure hs,br_anti G y x, map_neg]
  abel

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem turn_identity {θ : M → PairC m} (hθ : ContMDiff (𝓡 m) 𝓘(ℝ,PairC m) ∞ θ)
    (hequiv : ∀ (a : G) (p : M) (x y : Coordinates d),
      θ (a • p) (evalAct (m := m) (d := d) G (a • p) (Adj a x)) (evalAct (m := m) (d := d) G (a • p) (Adj a y)) = θ p (evalAct (m := m) (d := d) G p x) (evalAct (m := m) (d := d) G p y))
    (p : M) (x y z : Coordinates d) :
    rightD (fun q => θ q ((evalAct (M := M) (m := m) (d := d) G) p y) ((evalAct (M := M) (m := m) (d := d) G) p z)) p ((evalAct (M := M) (m := m) (d := d) G) p x) +
    θ p (turn G p x y) ((evalAct (M := M) (m := m) (d := d) G) p z) + θ p ((evalAct (M := M) (m := m) (d := d) G) p y) (turn G p x z) = 0 := by
  let A (a : G) := θ (a • p)
  let Y (v : Coordinates d) (a : G) := (evalAct (M := M) (m := m) (d := d) G) (a • p) (Adj a v)
  have ha : ContMDiff (𝓡 d) 𝓘(ℝ,PairC m) ∞ A :=
    hθ.comp (hs.comp (contMDiff_id.prodMk contMDiff_const))
  have hy (v : Coordinates d) : ContMDiff (𝓡 d) (𝓡 m) ∞ (Y v) :=
    ((smooth_evalAct hs).comp (hs.comp (contMDiff_id.prodMk contMDiff_const))).clm_apply
      ((smooth_Adj (d := d)).clm_apply contMDiff_const)
  have h0 (v : Coordinates d) : Y v 1 = (evalAct (M := M) (m := m) (d := d) G) p v := by simp [Y]
  have eh : (fun a : G => A a (Y y a) (Y z a)) = fun _ : G => θ p ((evalAct (M := M) (m := m) (d := d) G) p y) ((evalAct (M := M) (m := m) (d := d) G) p z) :=
    funext fun a => hequiv a p y z
  have hh : diff (d := d) (fun a : G => A a (Y y a) (Y z a)) (1 : G) x = 0 := by
    rw [eh]
    simp only [diff,mfderiv_const]
    rfl
  have hd (v : Coordinates d) : diff (Y v) 1 x = turn (m := m) G p x v := turn_diff hs p x v
  rw [diff_eval (ha.clm_apply (hy y)) (hy z),diff_eval ha (hy y),hd,hd,h0,h0,
    show A 1 = θ p from congrArg θ (one_smul G p),add_apply] at hh
  let L : PairC m →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ ((evalAct (M := M) (m := m) (d := d) G) p z)).comp
    (ContinuousLinearMap.apply ℝ (DualC m) ((evalAct (M := M) (m := m) (d := d) G) p y))
  have h' := along_orbit hs (L.contMDiff.comp hθ) p x
  have he : rightD (fun q => θ q ((evalAct (M := M) (m := m) (d := d) G) p y) ((evalAct (M := M) (m := m) (d := d) G) p z)) p ((evalAct (M := M) (m := m) (d := d) G) p x) = diff A 1 x ((evalAct (M := M) (m := m) (d := d) G) p y) ((evalAct (M := M) (m := m) (d := d) G) p z) :=
    h'.symm.trans (diff_linear L ha 1 x)
  rw [he]
  rw [add_comm,add_comm (diff A 1 x ((evalAct (M := M) (m := m) (d := d) G) p y) ((evalAct (M := M) (m := m) (d := d) G) p z))]
  exact hh

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem primitive_derivative {θ : M → PairC m} (hθ : ContMDiff (𝓡 m) 𝓘(ℝ,PairC m) ∞ θ)
    (hequiv : ∀ (a : G) (p : M) (x y : Coordinates d),
      θ (a • p) (evalAct (m := m) (d := d) G (a • p) (Adj a x)) (evalAct (m := m) (d := d) G (a • p) (Adj a y)) = θ p (evalAct (m := m) (d := d) G p x) (evalAct (m := m) (d := d) G p y))
    (ha : ∀ p u v, θ p u v = -θ p v u)
    (p : M) (x y z : Coordinates d)
    (huv : br M ((evalAct (M := M) (m := m) (d := d) G) p x) ((evalAct (M := M) (m := m) (d := d) G) p y) = (evalAct (M := M) (m := m) (d := d) G) p z)
    (hvw : br M ((evalAct (M := M) (m := m) (d := d) G) p y) ((evalAct (M := M) (m := m) (d := d) G) p z) = (evalAct (M := M) (m := m) (d := d) G) p x)
    (hwu : br M ((evalAct (M := M) (m := m) (d := d) G) p z) ((evalAct (M := M) (m := m) (d := d) G) p x) = (evalAct (M := M) (m := m) (d := d) G) p y) :
    rightD (fun q => θ q ((evalAct (M := M) (m := m) (d := d) G) p y) ((evalAct (M := M) (m := m) (d := d) G) p z)) p ((evalAct (M := M) (m := m) (d := d) G) p x) +
    rightD (fun q => θ q ((evalAct (M := M) (m := m) (d := d) G) p z) ((evalAct (M := M) (m := m) (d := d) G) p x)) p ((evalAct (M := M) (m := m) (d := d) G) p y) +
    rightD (fun q => θ q ((evalAct (M := M) (m := m) (d := d) G) p x) ((evalAct (M := M) (m := m) (d := d) G) p y)) p ((evalAct (M := M) (m := m) (d := d) G) p z) =
    -(θ p ((evalAct (M := M) (m := m) (d := d) G) p (br G x y)) ((evalAct (M := M) (m := m) (d := d) G) p z) - θ p ((evalAct (M := M) (m := m) (d := d) G) p (br G x z)) ((evalAct (M := M) (m := m) (d := d) G) p y) -
        θ p ((evalAct (M := M) (m := m) (d := d) G) p x) ((evalAct (M := M) (m := m) (d := d) G) p (br G y z))) := by
  have h (v w t : Coordinates d) (hb : br M ((evalAct (M := M) (m := m) (d := d) G) p v) ((evalAct (M := M) (m := m) (d := d) G) p w) = (evalAct (M := M) (m := m) (d := d) G) p t) :
      θ p (turn G p v w) ((evalAct (M := M) (m := m) (d := d) G) p t) + θ p ((evalAct (M := M) (m := m) (d := d) G) p t) (turn G p w v) =
      θ p ((evalAct (M := M) (m := m) (d := d) G) p (br G v w)) ((evalAct (M := M) (m := m) (d := d) G) p t) := by
    have h0 : θ p ((evalAct (M := M) (m := m) (d := d) G) p t) ((evalAct (M := M) (m := m) (d := d) G) p t) = 0 := by linarith only [ha p ((evalAct (M := M) (m := m) (d := d) G) p t) ((evalAct (M := M) (m := m) (d := d) G) p t)]
    rw [ha p ((evalAct (M := M) (m := m) (d := d) G) p t),← sub_eq_add_neg,← sub_apply,← map_sub,turn_br hs,hb,
      map_add,add_apply,h0,zero_add]
  have hx := h z x y hwu
  rw [br_anti G z x,map_neg,map_neg,neg_apply] at hx
  linarith only [turn_identity hs hθ hequiv p x y z,turn_identity hs hθ hequiv p y z x,
    turn_identity hs hθ hequiv p z x y,h x y z huv,h y z x hvw,hx,
    ha p ((evalAct (M := M) (m := m) (d := d) G) p x) ((evalAct (M := M) (m := m) (d := d) G) p (br G y z))]
end Primitive
-- 一个全局二形式的外微分在上述循环上的积分为零，与原三形式的非零积分矛盾。
section Obstruct
open MeasureTheory
variable {d m : ℕ} {G M : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M] [MulAction G M]
    (hs : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (fun p : G × M => p.1 • p.2))

include hs in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem primitive_obstruction [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsTopologicalGroup M] (ν : Measure M) [IsFiniteMeasure ν] [Measure.IsMulLeftInvariant ν]
    (hk : ∀ p, Function.Surjective ((evalAct (M := M) (m := m) (d := d) G) p))
    {θ : M → PairC m} (hθ : ContMDiff (𝓡 m) 𝓘(ℝ,PairC m) ∞ θ)
    (hi : ∀ (a : G) (p : M) (x y : Coordinates d),
      θ (a • p) ((evalAct (M := M) (m := m) (d := d) G) (a • p) (Adj a x)) ((evalAct (M := M) (m := m) (d := d) G) (a • p) (Adj a y)) = θ p ((evalAct (M := M) (m := m) (d := d) G) p x) ((evalAct (M := M) (m := m) (d := d) G) p y))
    (ha : ∀ p u v, θ p u v = -θ p v u)
    {W : M → TriC m} (hw : ∀ p, alt (W p))
    (he : ∀ p x y z, θ p ((evalAct (M := M) (m := m) (d := d) G) p (br G x y)) ((evalAct (M := M) (m := m) (d := d) G) p z) - θ p ((evalAct (M := M) (m := m) (d := d) G) p (br G x z)) ((evalAct (M := M) (m := m) (d := d) G) p y) -
      θ p ((evalAct (M := M) (m := m) (d := d) G) p x) ((evalAct (M := M) (m := m) (d := d) G) p (br G y z)) = W p ((evalAct (M := M) (m := m) (d := d) G) p y) ((evalAct (M := M) (m := m) (d := d) G) p z) ((evalAct (M := M) (m := m) (d := d) G) p x))
    {u v w : Coordinates m} (huv : br M u v = w) (hvw : br M v w = u) (hwu : br M w u = v) :
    (∫ p, W p u v w ∂ν) = 0 := by
  let r (a b c : Coordinates m) (p : M) := rightD (fun q => θ q b c) p a
  have hf (b c : Coordinates m) : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (fun q => θ q b c) :=
    (hθ.clm_apply contMDiff_const).clm_apply contMDiff_const
  have hr (a b c : Coordinates m) : Integrable (r a b c) ν :=
    ((smooth_rightD (hf b c)).continuous.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz (a b c : Coordinates m) : (∫ p, r a b c p ∂ν) = 0 := haar_zero ν (hf b c) a
  have hv (p : M) : W p u v w = -(r u v w p + r v w u p + r w u v p) := by
    obtain ⟨x,hx⟩ := hk p u
    obtain ⟨y,hy⟩ := hk p v
    obtain ⟨z,hz'⟩ := hk p w
    have h := primitive_derivative hs hθ hi ha p x y z
      (by rw [hx,hy,hz',huv]) (by rw [hx,hy,hz',hvw]) (by rw [hx,hy,hz',hwu])
    rw [he,hx,hy,hz',← (hw p).2 u v w] at h
    exact (neg_eq_iff_eq_neg.mp h.symm)
  rw [show (fun p => W p u v w) = fun p => -(r u v w p + r v w u p + r w u v p) from funext hv,
    integral_neg,integral_add ((hr _ _ _).fun_add (hr _ _ _)) (hr _ _ _),
    integral_add (hr _ _ _) (hr _ _ _),hz,hz,hz,add_zero,add_zero,neg_zero]
end Obstruct
section Ascent
variable {d m : ℕ} {G M : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (Coordinates d) G]
    [LieGroup (𝓡 d) ∞ G] [Group M] [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    [LieGroup (𝓡 m) ∞ M] [MulAction G M] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    (hs : ContMDiff ((𝓡 d).prod (𝓡 m)) (𝓡 m) ∞ (fun p : G × M => p.1 • p.2))

include hs in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem descend_cycle (hG : simpleAd d G) (hd : m+m < d) (h1 : 1 < d)
    (hk : ∀ p, Function.Surjective ((evalAct (M := M) (m := m) (d := d) G) p)) {W : M → TriC m}
    (hw : ContMDiff (𝓡 m) 𝓘(ℝ,TriC m) ∞ W) (ha : ∀ p, alt (W p))
    (hc : ∀ p, cocycle G (pullTri (W p) ((evalAct (M := M) (m := m) (d := d) G) p)))
    (hi : ∀ (a : G) (p : M) x y z,
      W (a • p) (tangentAct a p x) (tangentAct a p y) (tangentAct a p z) = W p x y z) :
    ∃ θ : M → PairC m, ContMDiff (𝓡 m) 𝓘(ℝ,PairC m) ∞ θ ∧
      (∀ (a : G) (p : M) (x y : Coordinates d),
        θ (a • p) ((evalAct (M := M) (m := m) (d := d) G) (a • p) (Adj a x)) ((evalAct (M := M) (m := m) (d := d) G) (a • p) (Adj a y)) = θ p ((evalAct (M := M) (m := m) (d := d) G) p x) ((evalAct (M := M) (m := m) (d := d) G) p y)) ∧
      (∀ p u v, θ p u v = -θ p v u) ∧
      ∀ p x y z, θ p ((evalAct (M := M) (m := m) (d := d) G) p (br G x y)) ((evalAct (M := M) (m := m) (d := d) G) p z) - θ p ((evalAct (M := M) (m := m) (d := d) G) p (br G x z)) ((evalAct (M := M) (m := m) (d := d) G) p y) -
        θ p ((evalAct (M := M) (m := m) (d := d) G) p x) ((evalAct (M := M) (m := m) (d := d) G) p (br G y z)) = W p ((evalAct (M := M) (m := m) (d := d) G) p y) ((evalAct (M := M) (m := m) (d := d) G) p z) ((evalAct (M := M) (m := m) (d := d) G) p x) := by
  obtain ⟨R,hr,he⟩ := exists_ret hG h1
  let U (p : M) := pullTri (W p) ((evalAct (M := M) (m := m) (d := d) G) p)
  let A (p : M) := beta R (U p)
  have hA : ContMDiff (𝓡 m) 𝓘(ℝ,PairC d) ∞ A :=
    smooth_beta R (smooth_varyTri hw (smooth_evalAct hs))
  have hz (p : M) (v : Coordinates d) (hv : (evalAct (M := M) (m := m) (d := d) G) p v = 0) (w : Coordinates d) : A p w v = 0 := by
    have h : U p v = 0 := by
      apply ContinuousLinearMap.ext
      intro y
      apply ContinuousLinearMap.ext
      intro z
      simp only [U,pullTri_app,hv,map_zero,zero_apply]
    change R (U p v) w = 0
    rw [h,map_zero,zero_apply]
  have hb (p : M) (x y z : Coordinates d) :
      A p (br G x y) z - A p (br G x z) y - A p x (br G y z) = U p y z x :=
    beta_eq R hr he (br_anti G) (hc p) x y z
  have hsk (p : M) : ∀ x y, A p x y = -A p y x := by
    obtain ⟨T,_,hT⟩ := smooth_split (evalAct (M := M) (m := m) (d := d) G) (smooth_evalAct hs) hk
    exact basic_primitive (A p) hG (br_anti G) ((evalAct (M := M) (m := m) (d := d) G) p) (T p) (fun _ => hT p _) (hz p) hd
      (alt_pull _ (ha p) ((evalAct (M := M) (m := m) (d := d) G) p)).1 (hb p)
  obtain ⟨θ,hθ,hsk',hle⟩ := descend_pair hA (smooth_evalAct hs) hk hsk hz
  refine ⟨θ,hθ,?_,hsk',?_⟩
  · intro a p x y
    rw [hle,hle]
    have heq : act₂ (Adj a) (U (a • p) (Adj a y)) = U p y := by
      apply ContinuousLinearMap.ext
      intro z
      apply ContinuousLinearMap.ext
      intro t
      simp only [act₂_apply,U,pullTri_app,evalAct_eq hs,hi]
    change R (U (a • p) (Adj a y)) (Adj a x) = R (U p y) x
    rw [← he,heq]
  · intro p x y z
    rw [hle,hle,hle]
    exact hb p x y z
end Ascent
section GroupEnd
open MeasureTheory
variable {m : ℕ} {M : Type u} [Group M] [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (Coordinates m) M] [LieGroup (𝓡 m) ∞ M]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem disprove_group {C : TriC m} (hc : alt C) (h : cocycle M C)
    {u v w : Coordinates m} (huv : br M u v = w) (hvw : br M v w = u) (hwu : br M w u = v)
    (hp : C u v w ≠ 0) (g₀ : SmoothMetric m M) (h₀ : IsSymmetric g₀) (hi : ¬HasLocalProduct g₀)
    {e : ℕ} (hm : 1 < m) (he : m+m < e) (g₁ : SmoothMetric m M) (h₁ : AdmitsIsometryAction.{u,u} g₁ e) :
    ¬ (type_of% @OMA.S_mo_433914.main.{u}) := by
  apply disprove_of_no_simple_action g₀ h₀ hi hm he g₁ h₁
  intro d hd G instG topG t2G cpG cnG chartG lieG act faith hs _ hk hG
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : IsTopologicalGroup M := topologicalGroup_of_lieGroup (𝓡 m) ∞
  let _ : MeasurableSpace G := borel G
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : BorelSpace M := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let ν : Measure M := Measure.haar
  let F := back (G := G) (M := M)
  let W := meanTri μ C F
  have hk' (p : M) : Function.Surjective (evalAct (d := d) (m := m) G p) :=
    evalAct_surj hs p (hk p)
  have hF : F 1 = id := by funext p; simp [F,back]
  have hw (p : M) : alt (W p) :=
    integral_alt μ (f := fun a => pullTri C (loopSpeed (m := m) F a p))
      (meanTri_cont (smooth_back hs) C p) (fun _ => alt_pull C hc _)
  obtain ⟨θ,hθ,hiθ,haθ,heθ⟩ := descend_cycle hs hG (he.trans_le hd) (by omega) hk'
    (smooth_meanTri μ (smooth_back hs) C) hw (avg_cocycle hs μ C hc h)
    (fun a p => avg_invariant hs μ C p a)
  apply mean_nonzero μ ν (smooth_back hs) hF hc h huv hvw hwu hp
  exact primitive_obstruction hs ν hk' hθ hiθ haθ hw heθ huv hvw hwu
end GroupEnd
end Symmetry
end

open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open OMA.S_mo_433914
noncomputable section
namespace Symmetry
universe u
/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
-- Adapted from https://github.com/LeanPool/lean-pool/blob/main/LeanPool/AtiyahSinger/Geometry/OrthogonalGroupManifold.lean
-- Changes include Mathlib compatibility, imports and namespace.
namespace Rot
open Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator


set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
abbrev OrthogonalGroupModel (r : ℕ) : Type :=
  ↥(skewAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ))


set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem exists_orthogonalGroupCayleyChart (r : ℕ) :
    ∃ e : OpenPartialHomeomorph (Matrix.orthogonalGroup (Fin r) ℝ)
        (OrthogonalGroupModel r),
      e.source = {Q | (1 + Q.val).det ≠ 0} ∧ e.target = Set.univ ∧
      (1 : Matrix.orthogonalGroup (Fin r) ℝ) ∈ e.source ∧
      (∀ Q ∈ e.source, (e Q).val = (1 - Q.val) * (1 + Q.val)⁻¹) ∧
      ∀ A : OrthogonalGroupModel r,
        (e.symm A).val = (1 - A.val) * (1 + A.val)⁻¹ := by
  classical
  let M := Matrix (Fin r) (Fin r) ℝ
  let C : M → M := fun A ↦ (1 - A) * (1 + A)⁻¹
  have hskew_unit (A : OrthogonalGroupModel r) : IsUnit (1 + A.val) := by
    have hstar : A.val.transpose = -A.val := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using (skewAdjoint.mem_iff.mp A.property)
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (1 + A.val).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    change (1 + A.val) *ᵥ v = 0 at hv
    have hav : A.val *ᵥ v = -v := by
      have hz : v + A.val *ᵥ v = 0 := by simpa only [Matrix.add_mulVec,
        Matrix.one_mulVec] using hv
      exact eq_neg_of_add_eq_zero_right hz
    have hdot : v ⬝ᵥ (A.val *ᵥ v) = 0 := by
      have ht := Matrix.dotProduct_transpose_mulVec A.val v v
      rw [hstar, Matrix.neg_mulVec, dotProduct_neg] at ht
      linarith
    rw [hav, dotProduct_neg] at hdot
    exact dotProduct_self_eq_zero.mp (by linarith)
  have hright (A : M) (hA : IsUnit (1 + A)) : C A * (1 + A) = 1 - A := by
    dsimp [C]
    rw [mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
      mul_one]
  have hinvolution (A : M) (hA : IsUnit (1 + A)) :
      IsUnit (1 + C A) ∧ C (C A) = A := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
    have hcomm : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one]
      abel
    have hleft : (1 + A) * C A = 1 - A := by
      dsimp [C]
      rw [← mul_assoc, hcomm, mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one]
    have hsum : 1 + C A = (2 : ℝ) • (1 + A)⁻¹ := by
      apply hA.mul_left_inj.mp
      rw [add_mul, one_mul, hright A hA, smul_mul_assoc,
        Matrix.nonsing_inv_mul _ hdet]
      simp [two_smul]
    have htwo : IsUnit ((2 : ℝ) • (1 : M)) := by
      refine isUnit_iff_exists_inv.mpr ⟨(1 / 2 : ℝ) • 1, ?_⟩
      simp
    have hunit : IsUnit (1 + C A) := by
      rw [hsum, ← one_mul ((1 + A)⁻¹), ← smul_mul_assoc]
      exact htwo.mul (Matrix.isUnit_nonsing_inv_iff.mpr hA)
    refine ⟨hunit, hunit.mul_left_inj.mp ?_⟩
    rw [hright (C A) hunit]
    calc
      1 - C A = (1 - A) - C A + A := by abel
      _ = (1 + A) * C A - C A + A := by rw [hleft]
      _ = A * (1 + C A) := by
        simp only [mul_add, add_mul, one_mul, mul_one]
        abel
  have horth (A : OrthogonalGroupModel r) : C A.val ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    have hA := hskew_unit A
    have hstar : A.val.transpose = -A.val := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using (skewAdjoint.mem_iff.mp A.property)
    apply (Matrix.mem_orthogonalGroup_iff' _ ℝ).mpr
    apply hA.mul_left_inj.mp
    apply ((Matrix.isUnit_transpose _).mpr hA).mul_right_inj.mp
    calc
      (1 + A.val)ᵀ * ((C A.val)ᵀ * C A.val * (1 + A.val)) =
          (C A.val * (1 + A.val))ᵀ * (C A.val * (1 + A.val)) := by
        rw [Matrix.transpose_mul (C A.val) (1 + A.val)]
        simp only [mul_assoc]
      _ = (1 - A.val)ᵀ * (1 - A.val) := by rw [hright A.val hA]
      _ = (1 + A.val)ᵀ * (1 * (1 + A.val)) := by
        simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, hstar]
        simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one]
        abel
  have hskew (Q : Matrix.orthogonalGroup (Fin r) ℝ) (hQ : IsUnit (1 + Q.val)) :
      C Q.val ∈ skewAdjoint M := by
    apply skewAdjoint.mem_iff.mpr
    change (C Q.val)ᴴ = -C Q.val
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    apply hQ.mul_left_inj.mp
    apply ((Matrix.isUnit_transpose _).mpr hQ).mul_right_inj.mp
    have htrans : (1 + Q.val)ᵀ * (C Q.val)ᵀ = (1 - Q.val)ᵀ := by
      exact (Matrix.transpose_mul (C Q.val) (1 + Q.val)).symm.trans
        (congrArg Matrix.transpose (hright Q.val hQ))
    have hsum : (1 - Q.val)ᵀ * (1 + Q.val) +
        (1 + Q.val)ᵀ * (1 - Q.val) = 0 := by
      calc
        _ = (2 : ℝ) • (1 - Q.valᵀ * Q.val) := by
          simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, two_smul]
          simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one]
          abel
        _ = 0 := by rw [(Matrix.mem_orthogonalGroup_iff' _ ℝ).mp Q.property]; simp
    calc
      (1 + Q.val)ᵀ * ((C Q.val)ᵀ * (1 + Q.val)) =
          (1 - Q.val)ᵀ * (1 + Q.val) := by rw [← mul_assoc, htrans]
      _ = -((1 + Q.val)ᵀ * (1 - Q.val)) := eq_neg_of_add_eq_zero_left hsum
      _ = (1 + Q.val)ᵀ * (-C Q.val * (1 + Q.val)) := by
        rw [neg_mul, mul_neg, hright Q.val hQ]
  let P : M →L[ℝ] OrthogonalGroupModel r :=
    (show M →ₗ[ℝ] OrthogonalGroupModel r from skewAdjointPart ℝ).toContinuousLinearMap
  have hP (A : OrthogonalGroupModel r) : P A.val = A := by
    change (skewAdjointPart ℝ) A.val = A
    exact congrArg (fun L : OrthogonalGroupModel r →ₗ[ℝ] OrthogonalGroupModel r ↦ L A)
      (skewAdjointPart_comp_subtype_skewAdjoint (R := ℝ) (A := M))
  have hPQ (Q : Matrix.orthogonalGroup (Fin r) ℝ) (hQ : IsUnit (1 + Q.val)) :
      (P (C Q.val)).val = C Q.val :=
    congrArg Subtype.val (hP ⟨C Q.val, hskew Q hQ⟩)
  have hC (X : M) (hX : IsUnit (1 + X)) : ContinuousAt C X := by
    have hinv := NormedRing.inverse_continuousAt hX.unit
    simp only [IsUnit.unit_spec] at hinv
    have hplus : Continuous (fun Y : M ↦ 1 + Y) := continuous_const.add continuous_id
    have hinvc : ContinuousAt (fun Y : M ↦ Ring.inverse (1 + Y)) X :=
      hinv.comp hplus.continuousAt
    have hformula : C = fun Y : M ↦ (1 - Y) * Ring.inverse (1 + Y) := by
      funext Y
      exact congrArg (fun Z : M ↦ (1 - Y) * Z)
        (Matrix.nonsing_inv_eq_ringInverse (1 + Y))
    rw [hformula]
    exact (continuous_const.sub continuous_id).continuousAt.mul hinvc
  let e : OpenPartialHomeomorph (Matrix.orthogonalGroup (Fin r) ℝ)
      (OrthogonalGroupModel r) :=
    { toFun := fun Q ↦ P (C Q.val)
      invFun := fun A ↦ ⟨C A.val, horth A⟩
      source := {Q | (1 + Q.val).det ≠ 0}
      target := Set.univ
      map_source' := fun _ _ ↦ Set.mem_univ _
      map_target' := by
        intro A _
        exact ((Matrix.isUnit_iff_isUnit_det _).mp (hinvolution A.val (hskew_unit A)).1).ne_zero
      left_inv' := by
        intro Q hQ
        apply Subtype.ext
        change C (P (C Q.val)).val = Q.val
        have hunit : IsUnit (1 + Q.val) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hQ)
        rw [hPQ Q hunit, (hinvolution Q.val hunit).2]
      right_inv' := by
        intro A _
        change P (C (C A.val)) = A
        rw [(hinvolution A.val (hskew_unit A)).2, hP A]
      open_source := by
        exact isOpen_ne.preimage (by fun_prop :
          Continuous (fun Q : Matrix.orthogonalGroup (Fin r) ℝ ↦ (1 + Q.val).det))
      open_target := isOpen_univ
      continuousOn_toFun := by
        intro Q hQ
        apply P.continuous.continuousAt.comp_continuousWithinAt
        have hunit : IsUnit (1 + Q.val) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hQ)
        exact ((hC Q.val hunit).comp continuous_subtype_val.continuousAt).continuousWithinAt
      continuousOn_invFun := by
        apply Continuous.continuousOn
        apply Continuous.subtype_mk
        apply continuous_iff_continuousAt.mpr
        intro A
        exact (hC A.val (hskew_unit A)).comp continuous_subtype_val.continuousAt }
  refine ⟨e, rfl, rfl, ?_, ?_, fun _ ↦ rfl⟩
  · change (1 + (1 : M)).det ≠ 0
    have htwo : IsUnit ((2 : ℝ) • (1 : M)) := by
      refine isUnit_iff_exists_inv.mpr ⟨(1 / 2 : ℝ) • 1, ?_⟩
      simp
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (by simpa [two_smul] using htwo)).ne_zero
  · intro Q hQ
    exact hPQ Q ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hQ))


set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def orthogonalGroupCayleyChart (r : ℕ) :
    OpenPartialHomeomorph (Matrix.orthogonalGroup (Fin r) ℝ) (OrthogonalGroupModel r) :=
  (exists_orthogonalGroupCayleyChart r).choose


set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
instance orthogonalGroupChartedSpace (r : ℕ) :
    ChartedSpace (OrthogonalGroupModel r) (Matrix.orthogonalGroup (Fin r) ℝ) where
  atlas := Set.range fun Q : Matrix.orthogonalGroup (Fin r) ℝ ↦
    (Homeomorph.mulLeft Q⁻¹).toOpenPartialHomeomorph.trans (orthogonalGroupCayleyChart r)
  chartAt Q :=
    (Homeomorph.mulLeft Q⁻¹).toOpenPartialHomeomorph.trans (orthogonalGroupCayleyChart r)
  mem_chart_source Q := by
    change Q ∈ Set.univ ∧ Q⁻¹ * Q ∈ (orthogonalGroupCayleyChart r).source
    refine ⟨Set.mem_univ Q, ?_⟩
    simpa only [orthogonalGroupCayleyChart, inv_mul_cancel] using
      (exists_orthogonalGroupCayleyChart r).choose_spec.2.2.1
  chart_mem_atlas Q := ⟨Q, rfl⟩


set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem contMDiff_orthogonalGroup_iff {V H M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
    (I : ModelWithCorners ℝ V H) [TopologicalSpace M] [ChartedSpace H M]
    (r : ℕ) (k : ℕ∞ω) (f : M → Matrix.orthogonalGroup (Fin r) ℝ) :
    ContMDiff I 𝓘(ℝ, OrthogonalGroupModel r) k f ↔
      ∀ i j : Fin r, ContMDiff I 𝓘(ℝ) k (fun x ↦ (f x).val i j) := by
  classical
  let Mat := Matrix (Fin r) (Fin r) ℝ
  let G := Matrix.orthogonalGroup (Fin r) ℝ
  let C : Mat → Mat := fun A ↦ (1 - A) * (1 + A)⁻¹
  let P : Mat →L[ℝ] (OrthogonalGroupModel r) := LinearMap.toContinuousLinearMap
    (show Mat →ₗ[ℝ] (OrthogonalGroupModel r) from skewAdjointPart ℝ)
  have hP (A : OrthogonalGroupModel r) : P A.val = A := by
    exact congrArg (fun L : (OrthogonalGroupModel r) →ₗ[ℝ] (OrthogonalGroupModel r) ↦ L A)
      (skewAdjointPart_comp_subtype_skewAdjoint (R := ℝ) (A := Mat))
  have hinv (g : G) (A : OrthogonalGroupModel r) :
      ((chartAt (OrthogonalGroupModel r) g).symm A).val = g.val * C A.val := by
    change ((g⁻¹)⁻¹ * (orthogonalGroupCayleyChart r).symm A).val = _
    rw [inv_inv]
    change g.val * ((orthogonalGroupCayleyChart r).symm A).val = _
    congr 1
    exact (exists_orthogonalGroupCayleyChart r).choose_spec.2.2.2.2 A
  have hcenter (g : G) : chartAt (OrthogonalGroupModel r) g g = 0 := by
    change orthogonalGroupCayleyChart r (g⁻¹ * g) = _
    rw [inv_mul_cancel]
    apply Subtype.ext
    have h := (exists_orthogonalGroupCayleyChart r).choose_spec.2.2.2.1 1
      (exists_orthogonalGroupCayleyChart r).choose_spec.2.2.1
    exact h.trans (by simp)
  have hchart (g q : G) (hq : q ∈ (chartAt (OrthogonalGroupModel r) g).source) :
      chartAt (OrthogonalGroupModel r) g q = P (C (g⁻¹ * q).val) := by
    have hmem : g⁻¹ * q ∈ (orthogonalGroupCayleyChart r).source := hq.2
    have hformula : (orthogonalGroupCayleyChart r (g⁻¹ * q)).val = C (g⁻¹ * q).val :=
      (exists_orthogonalGroupCayleyChart r).choose_spec.2.2.2.1 _ hmem
    change orthogonalGroupCayleyChart r (g⁻¹ * q) = _
    rw [← hformula, hP]
  have hC (A : Mat) (hA : IsUnit (1 + A)) : ContDiffAt ℝ k C A := by
    have hi := contDiffAt_ringInverse ℝ (n := k) hA.unit
    simp only [IsUnit.unit_spec] at hi
    have hs : ContDiffAt ℝ k (fun B : Mat ↦ 1 - B) A :=
      contDiffAt_const.sub contDiffAt_id
    have ha : ContDiffAt ℝ k (fun B : Mat ↦ 1 + B) A :=
      contDiffAt_const.add contDiffAt_id
    change ContDiffAt ℝ k (fun B : Mat ↦ (1 - B) * (1 + B)⁻¹) A
    have hform : (fun B : Mat ↦ (1 - B) * (1 + B)⁻¹) =
        (fun B : Mat ↦ (1 - B) * Ring.inverse (1 + B)) := by
      funext B
      exact congrArg (fun D : Mat ↦ (1 - B) * D) (Matrix.nonsing_inv_eq_ringInverse (1 + B))
    rw [hform]
    exact hs.mul (hi.comp A ha)
  have htwo : IsUnit (1 + (1 : Mat)) := by
    have h : IsUnit ((2 : ℝ) • (1 : Mat)) := by
      refine isUnit_iff_exists_inv.mpr ⟨(1 / 2 : ℝ) • 1, ?_⟩
      simp
    simpa only [two_smul] using h
  let entry (i j : Fin r) : Mat →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let matrix : (Fin r → Fin r → ℝ) →L[ℝ] Mat :=
    LinearMap.toContinuousLinearMap (LinearMap.id : (Fin r → Fin r → ℝ) →ₗ[ℝ] Mat)
  constructor
  · intro hf i j x
    have hlocal := (contMDiffAt_iff_target.mp (hf x)).2
    have hcoords : ContMDiffAt I 𝓘(ℝ, OrthogonalGroupModel r) k
        (fun y ↦ chartAt (OrthogonalGroupModel r) (f x) (f y)) x := by
      simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] at hlocal
      convert! hlocal using 1
    have hCzero : ContDiffAt ℝ k C (0 : Mat) := hC 0 (by simp)
    have hvalue : ContMDiffAt I 𝓘(ℝ, Mat) k
        (fun y ↦ (f x).val * C (chartAt (OrthogonalGroupModel r) (f x) (f y)).val) x := by
      have hsub := ((skewAdjoint.submodule ℝ Mat).subtypeL.contDiff (n := k)).contMDiff
      have hCat : ContDiffAt ℝ k C
          (chartAt (OrthogonalGroupModel r) (f x) (f x)).val := by
        simpa only [hcenter, ZeroMemClass.coe_zero] using hCzero
      have hc := hCat.contMDiffAt.comp x (hsub.contMDiffAt.comp x hcoords)
      convert! ((ContinuousLinearMap.mul ℝ Mat (f x).val).contDiff.contMDiff.contMDiffAt.comp
        x hc) using 1
    have hentry := (entry i j).contDiff.contMDiff.contMDiffAt.comp x hvalue
    apply hentry.congr_of_eventuallyEq
    filter_upwards [(hf x).continuousAt.eventually
      ((chartAt (OrthogonalGroupModel r) (f x)).open_source.mem_nhds
        (mem_chart_source (OrthogonalGroupModel r) (f x)))] with y hy
    change (f y).val i j = ((f x).val * C (chartAt (OrthogonalGroupModel r) (f x) (f y)).val) i j
    rw [← hinv, (chartAt (OrthogonalGroupModel r) (f x)).left_inv hy]
  · intro hf
    have hentries : ContMDiff I 𝓘(ℝ, Fin r → Fin r → ℝ) k (fun x i j ↦ (f x).val i j) :=
      contMDiff_pi_space.mpr (fun i ↦ contMDiff_pi_space.mpr (hf i))
    have hmat : ContMDiff I 𝓘(ℝ, Mat) k (fun x ↦ (f x).val) :=
      matrix.contDiff.contMDiff.comp hentries
    intro x
    have hcontinuous : ContinuousAt f x :=
      (hmat x).continuousAt.codRestrict (fun y ↦ (f y).property)
    apply contMDiffAt_iff_target.mpr
    refine ⟨hcontinuous, ?_⟩
    have hprod : ContMDiffAt I 𝓘(ℝ, Mat) k
        (fun y ↦ ((f x)⁻¹).val * (f y).val) x :=
      (ContinuousLinearMap.mul ℝ Mat ((f x)⁻¹).val).contDiff.contMDiff.contMDiffAt.comp x (hmat x)
    have hone : ((f x)⁻¹).val * (f x).val = (1 : Mat) := by
      change ((f x)⁻¹ * f x).val = _
      rw [inv_mul_cancel]
      rfl
    have hc : ContMDiffAt I 𝓘(ℝ, Mat) k
        (fun y ↦ C (((f x)⁻¹).val * (f y).val)) x := by
      apply (hC _ ?_).contMDiffAt.comp x hprod
      rw [hone]
      exact htwo
    have hp := P.contDiff.contMDiff.contMDiffAt.comp x hc
    apply hp.congr_of_eventuallyEq
    filter_upwards [hcontinuous.eventually
      ((chartAt (OrthogonalGroupModel r) (f x)).open_source.mem_nhds
        (mem_chart_source (OrthogonalGroupModel r) (f x)))] with y hy
    change chartAt (OrthogonalGroupModel r) (f x) (f y) =
      P (C (((f x)⁻¹ * f y).val))
    exact hchart (f x) (f y) hy


set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem lieGroup_orthogonalGroup (r : ℕ) :
    LieGroup 𝓘(ℝ, OrthogonalGroupModel r) ∞ (Matrix.orthogonalGroup (Fin r) ℝ) := by
  classical
  let Mat := Matrix (Fin r) (Fin r) ℝ
  let G := Matrix.orthogonalGroup (Fin r) ℝ
  let C : Mat → Mat := fun A ↦ (1 - A) * (1 + A)⁻¹
  let P : Mat →L[ℝ] OrthogonalGroupModel r := LinearMap.toContinuousLinearMap
    (show Mat →ₗ[ℝ] OrthogonalGroupModel r from skewAdjointPart ℝ)
  have hP (A : OrthogonalGroupModel r) : P A.val = A := by
    exact congrArg (fun L : OrthogonalGroupModel r →ₗ[ℝ] OrthogonalGroupModel r ↦ L A)
      (skewAdjointPart_comp_subtype_skewAdjoint (R := ℝ) (A := Mat))
  have hC (A : Mat) (hA : IsUnit (1 + A)) : ContDiffAt ℝ ∞ C A := by
    have hi := contDiffAt_ringInverse ℝ (n := ∞) hA.unit
    simp only [IsUnit.unit_spec] at hi
    have hs : ContDiffAt ℝ ∞ (fun B : Mat ↦ 1 - B) A :=
      contDiffAt_const.sub contDiffAt_id
    have ha : ContDiffAt ℝ ∞ (fun B : Mat ↦ 1 + B) A :=
      contDiffAt_const.add contDiffAt_id
    change ContDiffAt ℝ ∞ (fun B : Mat ↦ (1 - B) * (1 + B)⁻¹) A
    have hform : (fun B : Mat ↦ (1 - B) * (1 + B)⁻¹) =
        (fun B : Mat ↦ (1 - B) * Ring.inverse (1 + B)) := by
      funext B
      exact congrArg (fun D : Mat ↦ (1 - B) * D) (Matrix.nonsing_inv_eq_ringInverse (1 + B))
    rw [hform]
    exact hs.mul (hi.comp A ha)
  have hchart (g q : G) (hq : q ∈ (chartAt (OrthogonalGroupModel r) g).source) :
      chartAt (OrthogonalGroupModel r) g q = P (C (g⁻¹ * q).val) := by
    have hmem : g⁻¹ * q ∈ (orthogonalGroupCayleyChart r).source := hq.2
    have hformula : (orthogonalGroupCayleyChart r (g⁻¹ * q)).val = C (g⁻¹ * q).val :=
      (exists_orthogonalGroupCayleyChart r).choose_spec.2.2.2.1 _ hmem
    change orthogonalGroupCayleyChart r (g⁻¹ * q) = _
    rw [← hformula, hP]
  have hinv (g : G) (A : OrthogonalGroupModel r) :
      ((chartAt (OrthogonalGroupModel r) g).symm A).val = g.val * C A.val := by
    change ((g⁻¹)⁻¹ * (orthogonalGroupCayleyChart r).symm A).val = _
    rw [inv_inv]
    change g.val * ((orthogonalGroupCayleyChart r).symm A).val = _
    congr 1
    exact (exists_orthogonalGroupCayleyChart r).choose_spec.2.2.2.2 A
  have hskewUnit (A : OrthogonalGroupModel r) : IsUnit (1 + A.val) := by
    let e := orthogonalGroupCayleyChart r
    let Q := e.symm A
    have htarget : A ∈ e.target := by
      have ht : e.target = Set.univ :=
        (exists_orthogonalGroupCayleyChart r).choose_spec.2.1
      rw [ht]
      trivial
    have hsource : Q ∈ e.source := e.map_target htarget
    have hdet : (1 + Q.val).det ≠ 0 := by
      have hs : e.source = {Q | (1 + Q.val).det ≠ 0} :=
        (exists_orthogonalGroupCayleyChart r).choose_spec.1
      rw [hs] at hsource
      exact hsource
    have hformula : A.val = C Q.val := by
      have h := (exists_orthogonalGroupCayleyChart r).choose_spec.2.2.2.1 Q hsource
      change (e Q).val = C Q.val at h
      rw [e.right_inv htarget] at h
      exact h
    have hsum : (1 + A.val) * (1 + Q.val) = (2 : ℝ) • (1 : Mat) := by
      rw [hformula, add_mul, one_mul]
      change 1 + Q.val + ((1 - Q.val) * (1 + Q.val)⁻¹) * (1 + Q.val) = _
      rw [mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), mul_one]
      simp [two_smul]
    refine isUnit_iff_exists_inv.mpr ⟨(1 / 2 : ℝ) • (1 + Q.val), ?_⟩
    rw [mul_smul_comm, hsum, smul_smul]
    norm_num
  let entry (i j : Fin r) : Mat →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let matrix : (Fin r → Fin r → ℝ) →L[ℝ] Mat :=
    LinearMap.toContinuousLinearMap (LinearMap.id : (Fin r → Fin r → ℝ) →ₗ[ℝ] Mat)
  have hentries (i j : Fin r) : ContMDiff 𝓘(ℝ, OrthogonalGroupModel r) 𝓘(ℝ) ∞
      (fun g : G ↦ g.val i j) :=
    (contMDiff_orthogonalGroup_iff 𝓘(ℝ, OrthogonalGroupModel r) r ∞ id).mp contMDiff_id i j
  have hmatrix : ContMDiff 𝓘(ℝ, OrthogonalGroupModel r) 𝓘(ℝ, Mat) ∞
      (fun g : G ↦ g.val) :=
    matrix.contDiff.contMDiff.comp
      (contMDiff_pi_space.mpr (fun i ↦ contMDiff_pi_space.mpr (hentries i)))
  have hinvSmooth (g : G) : ContMDiff 𝓘(ℝ, OrthogonalGroupModel r)
      𝓘(ℝ, OrthogonalGroupModel r) ∞ (chartAt (OrthogonalGroupModel r) g).symm := by
    apply (contMDiff_orthogonalGroup_iff 𝓘(ℝ, OrthogonalGroupModel r) r ∞ _).mpr
    intro i j A
    have hs := ((skewAdjoint.submodule ℝ Mat).subtypeL.contDiff (n := ∞)).contMDiff A
    have hc := (hC A.val (hskewUnit A)).contMDiffAt.comp A hs
    have hm := (ContinuousLinearMap.mul ℝ Mat g.val).contDiff.contMDiff.contMDiffAt.comp A hc
    have he := (entry i j).contDiff.contMDiff.contMDiffAt.comp A hm
    apply he.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun A ↦ congrArg (fun B : Mat ↦ B i j) (hinv g A))
  have hchartSmooth (g : G) : ContMDiffOn 𝓘(ℝ, OrthogonalGroupModel r)
      𝓘(ℝ, OrthogonalGroupModel r) ∞ (chartAt (OrthogonalGroupModel r) g)
      (chartAt (OrthogonalGroupModel r) g).source := by
    intro q hq
    have hdet : (1 + (g⁻¹ * q).val).det ≠ 0 := by
      have hmem : g⁻¹ * q ∈ (orthogonalGroupCayleyChart r).source := hq.2
      have hs : (orthogonalGroupCayleyChart r).source = {Q | (1 + Q.val).det ≠ 0} :=
        (exists_orthogonalGroupCayleyChart r).choose_spec.1
      rw [hs] at hmem
      exact hmem
    have hu : IsUnit (1 + (g⁻¹ * q).val) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hm := (ContinuousLinearMap.mul ℝ Mat (g⁻¹).val).contDiff.contMDiff.contMDiffAt.comp q
      (hmatrix q)
    have hc := (hC (g⁻¹ * q).val hu).contMDiffAt.comp q hm
    have hp := P.contDiff.contMDiff.contMDiffAt.comp q hc
    apply (hp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(chartAt (OrthogonalGroupModel r) g).open_source.mem_nhds hq] with y hy
    exact hchart g y hy
  have hmanifold : IsManifold 𝓘(ℝ, OrthogonalGroupModel r) ∞ G := by
    apply isManifold_of_contDiffOn
    intro e e' he he'
    obtain ⟨g, rfl⟩ := he
    obtain ⟨g', rfl⟩ := he'
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
    change ContDiffOn ℝ ∞
      (fun A ↦ chartAt (OrthogonalGroupModel r) g'
        ((chartAt (OrthogonalGroupModel r) g).symm A))
      ((chartAt (OrthogonalGroupModel r) g).symm ≫ₕ
        chartAt (OrthogonalGroupModel r) g').source
    intro A hA
    have hc := (hchartSmooth g').contMDiffAt
      ((chartAt (OrthogonalGroupModel r) g').open_source.mem_nhds hA.2)
    exact (hc.comp A (hinvSmooth g A)).contDiffAt.contDiffWithinAt
  let := hmanifold
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · apply (contMDiff_orthogonalGroup_iff
      (𝓘(ℝ, OrthogonalGroupModel r).prod 𝓘(ℝ, OrthogonalGroupModel r)) r ∞ _).mpr
    intro i j
    change ContMDiff _ 𝓘(ℝ) ∞
      (fun p : G × G ↦ ∑ a : Fin r, p.1.val i a * p.2.val a j)
    exact contMDiff_finsetSum (fun a _ ↦ ((hentries i a).comp contMDiff_fst).mul
      ((hentries a j).comp contMDiff_snd))
  · apply (contMDiff_orthogonalGroup_iff 𝓘(ℝ, OrthogonalGroupModel r) r ∞ _).mpr
    intro i j
    exact hentries j i


set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem compactSpace_orthogonalGroup (r : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin r) ℝ) := by
  classical
  let M := Matrix (Fin r) (Fin r) ℝ
  rcases subsingleton_or_nontrivial M with htrivial | hnontrivial
  · let := htrivial
    infer_instance
  · let := hnontrivial
    have hclosed : IsClosed (unitary M : Set M) := isClosed_unitary
    have hbound : (unitary M : Set M) ⊆ Metric.closedBall 0 1 := by
      intro Q hQ
      simpa only [Metric.mem_closedBall, dist_zero_right,
        CStarRing.norm_coe_unitary (⟨Q, hQ⟩ : unitary M)] using (le_refl (1 : ℝ))
    exact (isCompact_iff_compactSpace.mp
      ((isCompact_closedBall (0 : M) 1).of_isClosed_subset hclosed hbound))


end Rot


-- 把图册沿 ULift 搬运，以便在上游声明的任意宇宙中构造群。
set_option maxHeartbeats 600000 in
theorem up_lie {n : ℕ} (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace (Coordinates n) G] [LieGroup (𝓡 n) ∞ G] :
    ∃ (_ : ChartedSpace (Coordinates n) (ULift.{u} G)) (_ : LieGroup (𝓡 n) ∞ (ULift.{u} G)),
      ContMDiff (𝓡 n) (𝓡 n) ∞ (ULift.up : G → ULift.{u} G) ∧
      ContMDiff (𝓡 n) (𝓡 n) ∞ (ULift.down : ULift.{u} G → G) := by
  let e : ULift.{u} G ≃ₜ G := Homeomorph.ulift
  let c (p : ULift.{u} G) := e.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) p.down)
  let _ : ChartedSpace (Coordinates n) (ULift.{u} G) := {
    atlas := range c
    chartAt := c
    mem_chart_source := fun p => ⟨mem_univ _,mem_chart_source _ _⟩
    chart_mem_atlas := fun p => ⟨p,rfl⟩ }
  have hc (p q : ULift.{u} G) (hq : q ∈ (c p).source) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (Coordinates n) p.down) q.down :=
    contMDiffOn_chart.contMDiffAt ((chartAt (Coordinates n) p.down).open_source.mem_nhds hq.2)
  have hs (p : ULift.{u} G) (v : Coordinates n) (hv : v ∈ (c p).target) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (Coordinates n) p.down).symm v :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt (Coordinates n) p.down).open_target.mem_nhds hv.1)
  have hf : ContMDiff (𝓡 n) (𝓡 n) ∞ (ULift.up : G → ULift.{u} G) := by
    intro p
    exact contMDiffAt_iff_target.mpr ⟨continuous_uliftUp.continuousAt,
      hc (ULift.up p) (ULift.up p) (mem_chart_source (Coordinates n) _)⟩
  have hb : ContMDiff (𝓡 n) (𝓡 n) ∞ (ULift.down : ULift.{u} G → G) := by
    intro p
    exact contMDiffAt_iff_source.mpr
      (hs p (c p p) ((c p).map_source (mem_chart_source (Coordinates n) p))).contMDiffWithinAt
  let _ : IsManifold (𝓡 n) ∞ (ULift.{u} G) := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
      Function.id_comp,Function.comp_id,Set.preimage_id,Set.range_id,Set.inter_univ]
    intro v hv
    exact ((hc q ((c p).symm v) hv.2).comp v (hs p v hv.1)).contDiffAt.contDiffWithinAt
  let _ : LieGroup (𝓡 n) ∞ (ULift.{u} G) := {
    contMDiff_mul := hf.comp ((hb.comp contMDiff_fst).mul (hb.comp contMDiff_snd))
    contMDiff_inv := hf.comp hb.inv }
  exact ⟨inferInstance,inferInstance,hf,hb⟩


section Rebase
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type u}
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rebase {n : ℕ} (e : E ≃L[ℝ] Coordinates n) (G : Type u)
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G] :
    ∃ (_ : ChartedSpace (Coordinates n) G) (_ : LieGroup (𝓡 n) ∞ G),
      ContMDiff 𝓘(ℝ,E) (𝓡 n) ∞ (@id G) ∧ ContMDiff (𝓡 n) 𝓘(ℝ,E) ∞ (@id G) := by
  let c (p : G) := (chartAt E p).trans e.toHomeomorph.toOpenPartialHomeomorph
  let _ : ChartedSpace (Coordinates n) G := {
    atlas := range c
    chartAt := c
    mem_chart_source := fun p => ⟨mem_chart_source E p,mem_univ _⟩
    chart_mem_atlas := fun p => ⟨p,rfl⟩ }
  have hc (p q : G) (hq : q ∈ (c p).source) : ContMDiffAt 𝓘(ℝ,E) (𝓡 n) ∞ (c p) q :=
    e.contDiff.contMDiff.contMDiffAt.comp q
      (contMDiffOn_chart.contMDiffAt ((chartAt E p).open_source.mem_nhds hq.1))
  have hs (p : G) (v : Coordinates n) (hv : v ∈ (c p).target) :
      ContMDiffAt (𝓡 n) 𝓘(ℝ,E) ∞ (c p).symm v :=
    (contMDiffOn_chart_symm.contMDiffAt
      ((chartAt E p).open_target.mem_nhds hv.2)).comp v (e.symm.contDiff.contMDiff v)
  have hf : ContMDiff 𝓘(ℝ,E) (𝓡 n) ∞ (@id G) := by
    intro p
    exact contMDiffAt_iff_target.mpr ⟨continuousAt_id,hc p p (mem_chart_source (Coordinates n) p)⟩
  have hb : ContMDiff (𝓡 n) 𝓘(ℝ,E) ∞ (@id G) := by
    intro p
    exact contMDiffAt_iff_source.mpr
      (hs p (c p p) ((c p).map_source (mem_chart_source (Coordinates n) p))).contMDiffWithinAt
  let _ : IsManifold (𝓡 n) ∞ G := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
      Function.id_comp,Function.comp_id,Set.preimage_id,Set.range_id,Set.inter_univ]
    intro v hv
    exact ((hc q _ hv.2).comp v (hs p v hv.1)).contDiffAt.contDiffWithinAt
  let _ : LieGroup (𝓡 n) ∞ G := {
    contMDiff_mul := hf.comp ((hb.comp contMDiff_fst).mul (hb.comp contMDiff_snd))
    contMDiff_inv := hf.comp hb.inv }
  exact ⟨inferInstance,inferInstance,hf,hb⟩

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem prod_lie {a b : ℕ} (A B : Type u)
    [Group A] [TopologicalSpace A] [ChartedSpace (Coordinates a) A] [LieGroup (𝓡 a) ∞ A]
    [Group B] [TopologicalSpace B] [ChartedSpace (Coordinates b) B] [LieGroup (𝓡 b) ∞ B] :
    ∃ (_ : ChartedSpace (Coordinates (a+b)) (A × B)) (_ : LieGroup (𝓡 (a+b)) ∞ (A × B)),
      ContMDiff (𝓡 (a+b)) (𝓡 a) ∞ (@Prod.fst A B) ∧
      ContMDiff (𝓡 (a+b)) (𝓡 b) ∞ (@Prod.snd A B) := by
  let e := (LinearEquiv.ofFinrankEq (R := ℝ) (Coordinates a × Coordinates b) (Coordinates (a+b))
    (by simp [Coordinates,Module.finrank_prod])).toContinuousLinearEquiv
  let _ : ChartedSpace (Coordinates a × Coordinates b) (A × B) :=
    prodChartedSpace (Coordinates a) A (Coordinates b) B
  let _ : LieGroup 𝓘(ℝ,Coordinates a × Coordinates b) ∞ (A × B) := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (LieGroup ((𝓡 a).prod (𝓡 b)) ∞ (A × B))
  obtain ⟨C,L,_,h⟩ := rebase e (A × B)
  have h' : ContMDiff (𝓡 (a+b)) ((𝓡 a).prod (𝓡 b)) ∞ (@id (A × B)) := by
    rw [modelWithCornersSelf_prod] at h
    exact h
  exact ⟨C,L,contMDiff_fst.comp h',contMDiff_snd.comp h'⟩
end Rebase
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
abbrev Sk (r : ℕ) := ↥(skewAdjoint.submodule ℝ (Mat r))
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
abbrev O (r : ℕ) := Matrix.orthogonalGroup (Fin r) ℝ
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
abbrev above (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2}
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
abbrev num (r : ℕ) := Fintype.card (above r)
variable {r : ℕ}

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem skew_eq (A : Sk r) : (A.val)ᵀ = -A.val := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using skewAdjoint.mem_iff.mp A.property

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem isSk {A : Mat r} (h : Aᵀ = -A) : A ∈ skewAdjoint.submodule ℝ (Mat r) := by
  apply skewAdjoint.mem_iff.mpr
  exact (show Aᴴ = -A by rw [Matrix.conjTranspose_eq_transpose_of_trivial,h])

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem skew_ij (A : Sk r) (i j : Fin r) : A.val j i = -A.val i j :=
  congrArg (fun X : Mat r => X i j) (skew_eq A)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def entries (r : ℕ) : Sk r →ₗ[ℝ] (above r → ℝ) where
  toFun A p := A.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem sk_finrank (r : ℕ) : Module.finrank ℝ (Sk r) = num r := by
  have hi : Function.Injective (entries r) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro A h
    have h0 (i j : Fin r) (hij : i < j) : A.val i j = 0 := congrFun h ⟨(i,j),hij⟩
    apply Subtype.ext
    ext i j
    change A.val i j = 0
    rcases lt_trichotomy i j with hij|hij|hij
    · exact h0 i j hij
    · subst j
      linarith only [skew_ij A i i]
    · rw [skew_ij,h0 _ _ hij,neg_zero]
  have hs : Function.Surjective (entries r) := by
    intro f
    let U : Mat r := Matrix.of (fun i j => if h : i < j then f ⟨(i,j),h⟩ else 0)
    refine ⟨⟨U - Uᵀ,isSk (by rw [transpose_sub,transpose_transpose,neg_sub])⟩,?_⟩
    funext p
    change U p.val.1 p.val.2 - U p.val.2 p.val.1 = f p
    simp [U,p.property,not_lt.mpr (le_of_lt p.property)]
  simpa only [Module.finrank_pi] using (LinearEquiv.ofBijective (entries r) ⟨hi,hs⟩).finrank_eq

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem num8 : num 8 = 28 := by decide
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem num7 : num 7 = 21 := by decide
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
abbrev SO (r : ℕ) := ↥(Subgroup.connectedComponentOfOne (ULift.{u} (O r)))
variable {r n : ℕ}

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def mat (p : SO.{u} r) : Mat r := p.val.down.val

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem mat_inj : Function.Injective (mat.{u} (r := r)) :=
  fun _ _ h => Subtype.ext (ULift.ext _ _ (Subtype.ext h))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
@[simp] theorem mat_one : mat (1 : SO.{u} r) = 1 := rfl
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
@[simp] theorem mat_mul (a b : SO.{u} r) : mat (a*b) = mat a * mat b := rfl
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
@[simp] theorem mat_inv (a : SO.{u} r) : mat a⁻¹ = (mat a)ᵀ := by
  change (mat a)ᴴ = _
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem mat_left (a : SO.{u} r) : (mat a)ᵀ * mat a = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp a.val.down.property

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem mat_right (a : SO.{u} r) : mat a * (mat a)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff _ ℝ).mp a.val.down.property

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def entry (i j : Fin r) : Mat r →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def trL (r : ℕ) : Mat r →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A : Mat r => Aᵀ
      map_add' := transpose_add
      map_smul' := fun _ _ => rfl }

section SmoothMatrix
variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {f g : N → Mat r}

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem sm_mul (hf : ContMDiff I 𝓘(ℝ,Mat r) ∞ f) (hg : ContMDiff I 𝓘(ℝ,Mat r) ∞ g) :
    ContMDiff I 𝓘(ℝ,Mat r) ∞ (fun p => f p * g p) :=
  ((ContinuousLinearMap.mul ℝ (Mat r)).contMDiff.comp hf).clm_apply hg

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem sm_tr (hf : ContMDiff I 𝓘(ℝ,Mat r) ∞ f) :
    ContMDiff I 𝓘(ℝ,Mat r) ∞ (fun p => (f p)ᵀ) :=
  (trL r).contMDiff.comp hf

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem sm_entry (hf : ContMDiff I 𝓘(ℝ,Mat r) ∞ f) (i j : Fin r) :
    ContMDiff I 𝓘(ℝ) ∞ (fun p => f p i j) :=
  (entry i j).contMDiff.comp hf

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem sm_entries (hf : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (fun p => f p i j)) :
    ContMDiff I 𝓘(ℝ,Mat r) ∞ f := by
  let L : (Fin r → Fin r → ℝ) →L[ℝ] Mat r := LinearMap.toContinuousLinearMap
    (LinearMap.id : (Fin r → Fin r → ℝ) →ₗ[ℝ] Mat r)
  exact L.contMDiff.comp (f := fun p i j => f p i j)
    (contMDiff_pi_space.mpr fun i => contMDiff_pi_space.mpr (hf i))
end SmoothMatrix
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator
variable {r n : ℕ}

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
instance rotConnected (r : ℕ) : ConnectedSpace (SO.{u} r) :=
  isConnected_iff_connectedSpace.mp isConnected_connectedComponent

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
instance rotCompact (r : ℕ) : CompactSpace (SO.{u} r) := by
  let _ := compactSpace_orthogonalGroup r
  exact isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def Detect (n r : ℕ) [ChartedSpace (Coordinates n) (SO.{u} r)] :=
  ∀ {E H : Type} {N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    (f : N → SO.{u} r), ContMDiff I (𝓡 n) ∞ f ↔ ContMDiff I 𝓘(ℝ,Mat r) ∞ (fun p => mat (f p))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem Detect.smooth [ChartedSpace (Coordinates n) (SO.{u} r)] (hd : Detect.{u} n r) :
    ContMDiff (𝓡 n) 𝓘(ℝ,Mat r) ∞ (@mat.{u} r) := (hd id).mp contMDiff_id

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rot_atlas (h : num r = n) :
    ∃ (_ : ChartedSpace (Coordinates n) (SO.{u} r)) (_ : LieGroup (𝓡 n) ∞ (SO.{u} r)), Detect.{u} n r := by
  let _ := lieGroup_orthogonalGroup r
  let e := (LinearEquiv.ofFinrankEq (R := ℝ) (Sk r) (Coordinates n)
    (by rw [sk_finrank,h]; simp [Coordinates])).toContinuousLinearEquiv
  obtain ⟨C,L,hf,hb⟩ := rebase e (O r)
  obtain ⟨Cu,Lu,hu,hd⟩ := up_lie.{u} (n := n) (O r)
  let _ : LocallyConnectedSpace (ULift.{u} (O r)) :=
    ChartedSpace.locallyConnectedSpace (Coordinates n) (ULift.{u} (O r))
  let U : TopologicalSpace.Opens (ULift.{u} (O r)) :=
    ⟨Subgroup.connectedComponentOfOne (ULift.{u} (O r)),isOpen_connectedComponent⟩
  let _ : ChartedSpace (Coordinates n) (SO.{u} r) := inferInstanceAs (ChartedSpace (Coordinates n) U)
  let _ : IsManifold (𝓡 n) ∞ (SO.{u} r) := inferInstanceAs (IsManifold (𝓡 n) ∞ U)
  have hv : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun k : SO.{u} r => k.val) := contMDiff_subtype_val (U := U)
  let _ : LieGroup (𝓡 n) ∞ (SO.{u} r) := {
    contMDiff_mul := (ContMDiff.subtypeVal_comp_iff U _).mp
      ((hv.comp contMDiff_fst).mul (hv.comp contMDiff_snd))
    contMDiff_inv := (ContMDiff.subtypeVal_comp_iff U _).mp hv.inv }
  refine ⟨inferInstance,inferInstance,?_⟩
  intro E H N _ _ _ I _ _ f
  constructor
  · intro h
    apply sm_entries
    exact (contMDiff_orthogonalGroup_iff I r ∞ (fun p => (f p).val.down)).mp (hb.comp (hd.comp (hv.comp h)))
  · intro h
    apply (ContMDiff.subtypeVal_comp_iff U _).mp
    exact (hu.comp hf).comp ((contMDiff_orthogonalGroup_iff I r ∞ (fun p => (f p).val.down)).mpr (sm_entry h))
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator

section OnMatrix
variable {r n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    {f g : M → Mat r}

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dmul (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Mat r) ∞ f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ,Mat r) ∞ g)
    (p : M) (v : Coordinates n) :
    diff (fun x => f x * g x) p v = f p * diff g p v + diff f p v * g p := by
  let L := ContinuousLinearMap.mul ℝ (Mat r)
  have he := diff_eval (L.contMDiff.comp hf) hg p v
  rw [show diff (L ∘ f) p v = L (diff f p v) from diff_linear L hf p v] at he
  exact he

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dtr (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Mat r) ∞ f) (p : M) (v : Coordinates n) :
    diff (fun x => (f x)ᵀ) p v = (diff f p v)ᵀ := diff_linear (trL r) hf p v

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dconst (A : Mat r) (p : M) (v : Coordinates n) :
    diff (fun _ => A) p v = 0 := by unfold diff; rw [mfderiv_const]; rfl

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dproj {k : ℕ} {P : Type u} [TopologicalSpace P] [ChartedSpace (Coordinates k) P]
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Mat r) ∞ f) {g : P → M}
    (hg : ContMDiff (𝓡 k) (𝓡 n) ∞ g) (p : P) (q : M) (h : g p = q) (v : Coordinates k) :
    diff (fun x => f (g x)) p v = diff f q (mfderiv (𝓡 k) (𝓡 n) g p v) := by
  subst q
  exact DFunLike.congr_fun (mfderiv_comp p (hf.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))) v
end OnMatrix

section Represent
variable {r n : ℕ} [ChartedSpace (Coordinates n) (SO.{u} r)] [LieGroup (𝓡 n) ∞ (SO.{u} r)]
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Mat r) ∞ (@mat.{u} r))
include hf

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem mat_injective (p : SO.{u} r) : Function.Injective (diff (d := n) (@mat.{u} r) p) := by
  have hi : Function.Injective (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    refine orbit_inj (J := 𝓘(ℝ,Mat r)) (fun _ : Unit => @mat.{u} r)
      (fun _ => hf.mdifferentiable (by simp)) ?_ ?_ v (fun _ => hv)
    · intro _ a
      exact ⟨fun x => mat a * x,(sm_mul contMDiff_const contMDiff_id).mdifferentiable
        (by simp),funext (mat_mul a)⟩
    · exact fun a ha => mat_inj (ha ())
  let f (a : SO.{u} r) := a * p⁻¹
  let g (a : SO.{u} r) := a * p
  have h : ContMDiff (𝓡 n) (𝓡 n) ∞ f := contMDiff_id.mul contMDiff_const
  have hg : ContMDiff (𝓡 n) (𝓡 n) ∞ g := contMDiff_id.mul contMDiff_const
  have he : g ∘ f = id := by ext a; simp [f,g]
  have hl := mfderiv_comp p (hg.mdifferentiableAt (by simp)) (h.mdifferentiableAt (by simp))
  rw [mfderiv_congr he,mfderiv_id] at hl
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have h₀ := dproj hf h p 1 (mul_inv_cancel p) v
  rw [show (fun a => mat (f a)) = fun a => mat a * mat p⁻¹ from funext fun _ => rfl,
    dmul hf (contMDiff_const (c := mat p⁻¹)),dconst,hv,mul_zero,zero_mul,add_zero] at h₀
  have hv' : (mfderiv (𝓡 n) (𝓡 n) f p v : Coordinates n) = 0 :=
    hi (h₀.symm.trans (map_zero _).symm)
  have hh := DFunLike.congr_fun hl v
  let T : Coordinates n →L[ℝ] Coordinates n := mfderiv (𝓡 n) (𝓡 n) g (f p)
  exact Eq.trans (show v = T (mfderiv (𝓡 n) (𝓡 n) f p v) from hh)
    ((congrArg T hv').trans (map_zero T))

omit [LieGroup (𝓡 n) ∞ (SO.{u} r)] in
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem infinitesimal_skew (v : Coordinates n) : ((diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) v)ᵀ = -(diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) v := by
  have h := dmul hf (sm_tr hf) 1 v
  rw [show (fun p : SO.{u} r => mat p * (mat p)ᵀ) = fun _ => 1 from funext mat_right,
    dconst,dtr hf,mat_one,transpose_one,one_mul,mul_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem infinitesimal_surj (hd : num r = n) {X : Mat r} (hX : Xᵀ = -X) :
    ∃ v, (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) v = X := by
  let L : Coordinates n →ₗ[ℝ] Sk r :=
    ((diff (d := n) (@mat.{u} r) (1 : SO.{u} r))).toLinearMap.codRestrict _ (fun v => isSk (infinitesimal_skew hf v))
  have hi : Function.Injective L :=
    fun _ _ h => mat_injective hf 1 (congrArg Subtype.val h)
  have hdim : Module.finrank ℝ (Coordinates n) = Module.finrank ℝ (Sk r) := by
    rw [sk_finrank,hd]; simp [Coordinates]
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
    (⟨X,isSk hX⟩ : Sk r)
  exact ⟨v,congrArg Subtype.val hv⟩

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem mat_Adj (a : SO.{u} r) (v : Coordinates n) :
    (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) (Adj a v) = mat a * (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) v * (mat a)ᵀ := by
  have h := dproj hf (smooth_conjG a) 1 1 (conjG_one a) v
  have he : (fun b : SO.{u} r => mat (conjG a b)) = fun b => mat a * mat b * (mat a)ᵀ := by
    funext b; rw [conjG,mat_mul,mat_mul,mat_inv]
  rw [he,dmul (sm_mul (contMDiff_const (c := mat a)) hf) (contMDiff_const (c := (mat a)ᵀ)),
    dmul (contMDiff_const (c := mat a)) hf,dconst,dconst,zero_mul,add_zero,mul_zero,zero_add] at h
  exact h.symm

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem mat_br (x y : Coordinates n) :
    (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) (br (SO.{u} r) x y) = (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) x * (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) y - (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) y * (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) x := by
  have ha : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun a : SO.{u} r => Adj a y) :=
    (smooth_Adj (d := n)).clm_apply contMDiff_const
  have he := diff_linear (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) ha 1 x
  rw [show (fun a : SO.{u} r => (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) (Adj a y)) = fun a => mat a * (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) y * (mat a)ᵀ from
    funext fun a => mat_Adj hf a y,dmul (sm_mul hf (contMDiff_const (c := (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) y))) (sm_tr hf),
    dmul hf (contMDiff_const (c := (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) y)),dconst,dtr hf,mat_one,transpose_one,
    mul_zero,zero_add,one_mul,mul_one,infinitesimal_skew hf,mul_neg,add_comm,← sub_eq_add_neg,
    show diff (fun a : SO.{u} r => Adj a y) 1 x = br (SO.{u} r) x y from deriv_Adj_apply y x] at he
  exact he.symm

end Represent
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator

variable {r : ℕ}
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def frob (A B : Mat r) : ℝ := (Aᵀ * B).trace

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fsymm (A B : Mat r) : frob A B = frob B A := by
  unfold frob
  rw [← trace_transpose (Aᵀ * B),transpose_mul,transpose_transpose]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fpos {A : Mat r} (h : A ≠ 0) : 0 < frob A A := by
  unfold frob
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact lt_of_le_of_ne (posSemidef_conjTranspose_mul_self A).trace_nonneg
    (Ne.symm (mt trace_conjTranspose_mul_self_eq_zero_iff.mp h))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fzero {A : Mat r} (h : frob A A = 0) : A = 0 := by
  by_contra hn
  exact (fpos hn).ne' h

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def frobL (r : ℕ) : Mat r →L[ℝ] Mat r →L[ℝ] ℝ :=
  let L := (traceLinearMap (Fin r) ℝ ℝ).toContinuousLinearMap
  (L.postcomp (Mat r)).comp ((ContinuousLinearMap.mul ℝ (Mat r)).comp (trL r))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fadd (A B C : Mat r) : frob (A+B) C = frob A C + frob B C := by
  simp only [frob,transpose_add,add_mul,trace_add]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fadd' (A B C : Mat r) : frob A (B+C) = frob A B + frob A C := by
  simp only [frob,mul_add,trace_add]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fsub (A B C : Mat r) : frob (A-B) C = frob A C - frob B C := by
  simp only [frob,transpose_sub,sub_mul,trace_sub]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fsub' (A B C : Mat r) : frob A (B-C) = frob A B - frob A C := by
  simp only [frob,mul_sub,trace_sub]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fsmul (s : ℝ) (A B : Mat r) : frob (s • A) B = s * frob A B := by
  simp only [frob,transpose_smul,smul_mul_assoc,trace_smul,smul_eq_mul]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fsmul' (s : ℝ) (A B : Mat r) : frob A (s • B) = s * frob A B := by
  simp only [frob,mul_smul_comm,trace_smul,smul_eq_mul]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem ftr (A B : Mat r) : frob Aᵀ Bᵀ = frob A B := by
  exact trace_transpose_mul _ _

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fsks {A B : Mat r} (ha : Aᵀ = -A) (hb : Bᵀ = B) : frob A B = 0 := by
  have h := ftr A B
  rw [ha,hb] at h
  unfold frob at *
  rw [transpose_neg,neg_mul,trace_neg] at h
  linarith only [h]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fleft {Q : Mat r} (h : Qᵀ * Q = 1) (A B : Mat r) :
    frob (Q*A) (Q*B) = frob A B := by
  unfold frob
  rw [transpose_mul,mul_assoc,← mul_assoc Qᵀ,h,one_mul]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fright {Q : Mat r} (h : Q * Qᵀ = 1) (A B : Mat r) :
    frob (A*Q) (B*Q) = frob A B := by
  rw [← ftr,transpose_mul,transpose_mul,fleft (Q := Qᵀ) (by rwa [transpose_transpose]),ftr]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def blade (i j : Fin r) : Mat r := Matrix.single i j 1 - Matrix.single j i 1

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem blade_skew (i j : Fin r) : (blade i j)ᵀ = -blade i j := by
  simp only [blade,transpose_sub,transpose_single,neg_sub]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fblade {A : Mat r} (ha : Aᵀ = -A) (i j : Fin r) :
    frob (blade i j) A = 2 * A i j := by
  have h : A j i = -A i j := congrArg (fun X : Mat r => X i j) ha
  rw [frob,blade_skew,neg_mul,trace_neg,blade,sub_mul,trace_sub,trace_single_mul,
    trace_single_mul,one_smul,one_smul,h]
  ring

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem blade_coeff {i j : Fin r} (h : i ≠ j) : blade i j i j = 1 := by
  simp [blade,h]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem blade_mul {i j k : Fin r} (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k) :
    blade i j * blade j k - blade j k * blade i j = blade i k := by
  simp [blade,sub_mul,mul_sub,single_mul_single_of_ne,h,h.symm,h',h'.symm,h'',h''.symm]
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem cycTrace {r : ℕ} {X Y Z : Mat r} (hx : Xᵀ = -X) (hy : Yᵀ = -Y) (hz : Zᵀ = -Z) :
    frob (X*Y-Y*X) Z = frob (Y*Z-Z*Y) X := by
  simp only [frob,transpose_sub,transpose_mul,hx,hy,hz,neg_mul,mul_neg,neg_neg,sub_mul,trace_sub]
  rw [trace_mul_cycle Y X Z,trace_mul_cycle Y Z X]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem blade_rev {r : ℕ} (i j : Fin r) : blade i j = -blade j i := by
  rw [blade,blade,neg_sub]

section CForm
variable {r n : ℕ} [ChartedSpace (Coordinates n) (SO.{u} r)] [LieGroup (𝓡 n) ∞ (SO.{u} r)]
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Mat r) ∞ (@mat.{u} r))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def cart (r : ℕ) [ChartedSpace (Coordinates n) (SO.{u} r)] : TriC n :=
  let j := diff (d := n) (@mat.{u} r) (1 : SO.{u} r)
  let B := (j.precomp ℝ).comp ((frobL r).comp j)
  (B.postcomp (Coordinates n)).comp (br (SO.{u} r))

omit [LieGroup (𝓡 n) ∞ (SO.{u} r)] in
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem cart_eval (x y z : Coordinates n) :
    cart r x y z = frob ((diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) (br (SO.{u} r) x y)) ((diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) z) := rfl

include hf
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem cart_alt : alt (cart (n := n) r) := by
  have h (x y z : Coordinates n) : cart r x y z = cart r y z x := by
    rw [cart_eval,cart_eval,mat_br hf,mat_br hf]
    exact cycTrace (infinitesimal_skew hf x) (infinitesimal_skew hf y) (infinitesimal_skew hf z)
  refine ⟨fun x y z => ?_,h⟩
  rw [h x y z,cart_eval,cart_eval,br_anti (SO.{u} r) z y,map_neg]
  simp only [frob,transpose_neg,neg_mul,trace_neg,neg_neg]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem cart_cocycle : cocycle (SO.{u} r) (cart (n := n) r) := by
  let C := cart (n := n) r
  have ha : alt C := cart_alt hf
  have hj (x y z t : Coordinates n) :
      C (br (SO.{u} r) x y) z t + C (br (SO.{u} r) z x) y t - C (br (SO.{u} r) z y) x t = 0 := by
    have h : (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) (br (SO.{u} r) (br (SO.{u} r) x y) z) + (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) (br (SO.{u} r) (br (SO.{u} r) z x) y) -
        (diff (d := n) (@mat.{u} r) (1 : SO.{u} r)) (br (SO.{u} r) (br (SO.{u} r) z y) x) = 0 := by
      simp only [mat_br hf]
      noncomm_ring
    unfold C
    rw [cart_eval,cart_eval,cart_eval,← fadd,← fsub,h]
    simp [frob]
  have hpair (x y z t : Coordinates n) :
      C (br (SO.{u} r) x y) z t = C (br (SO.{u} r) z t) x y := by
    rw [ha.2,ha.2 (br (SO.{u} r) z t)]
    exact fsymm _ _
  intro a b y z
  change C y z (br (SO.{u} r) a b) + C z (br (SO.{u} r) y a) b + C z a (br (SO.{u} r) y b) -
    C y (br (SO.{u} r) z a) b - C y a (br (SO.{u} r) z b) + C (br (SO.{u} r) y z) a b = 0
  rw [ha.2 y z,ha.2 z (br (SO.{u} r) a b),ha.2 z (br (SO.{u} r) y a),ha.1 z a,
    ha.2 y (br (SO.{u} r) z a),ha.1 y a,hpair y z,alt.swap C ha (br (SO.{u} r) a b) y z]
  linarith only [hj a b y z,hj a b z y,alt.swap C ha (br (SO.{u} r) a b) y z]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem cart_period (hd : num r = n) (i j k : Fin r)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ x y z : Coordinates n, br (SO.{u} r) x y = z ∧ br (SO.{u} r) y z = x ∧ br (SO.{u} r) z x = y ∧
      cart r x y z ≠ 0 := by
  obtain ⟨x,hx⟩ := infinitesimal_surj hf hd (blade_skew i j)
  obtain ⟨y,hy⟩ := infinitesimal_surj hf hd (blade_skew j k)
  obtain ⟨z,hz⟩ := infinitesimal_surj hf hd (blade_skew i k)
  have h : br (SO.{u} r) x y = z := mat_injective hf 1 (by rw [mat_br hf,hx,hy,hz,blade_mul hij hjk hik])
  refine ⟨x,y,z,h,mat_injective hf 1 ?_,mat_injective hf 1 ?_,?_⟩
  · rw [mat_br hf,hy,hz,hx,blade_rev i k,mul_neg,neg_mul,neg_sub_neg,← neg_sub,
      blade_mul hjk hik.symm hij.symm,← blade_rev i j]
  · rw [mat_br hf,hz,hx,hy,blade_rev i k,neg_mul,mul_neg,neg_sub_neg,← neg_sub,
      blade_mul hik.symm hij hjk.symm,← blade_rev j k]
  · rw [cart_eval,h,hz,fblade (blade_skew i k),blade_coeff hik]
    norm_num
end CForm
end Rot
section Induce
open ContinuousLinearMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem bound_bilin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : bil E) (h : ∀ x : E, x ≠ 0 → 0 < B x x) :
    Bornology.IsVonNBounded ℝ {x : E | B x x < 1} := by
  rcases subsingleton_or_nontrivial E with hs|hs
  · apply Bornology.IsVonNBounded.subset _ (NormedSpace.isVonNBounded_ball ℝ E 1)
    intro x _
    rw [Subsingleton.elim x 0]
    exact Metric.mem_ball_self one_pos
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨x,hx,hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (B.continuous.clm_apply continuous_id).continuousOn
  have hx' : x ≠ 0 := by simp only [Metric.mem_sphere,dist_zero_right] at hx; exact norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hp := h x hx'
  apply Bornology.IsVonNBounded.subset _ (NormedSpace.isVonNBounded_ball ℝ E (1 + (B x x)⁻¹))
  intro v hv
  rw [Metric.mem_ball,dist_zero_right]
  by_contra! hle
  have hn : 1 < ‖v‖ := lt_of_lt_of_le (lt_add_of_pos_right _ (inv_pos.mpr hp)) hle
  have hn' := zero_lt_one.trans hn
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn'),
      inv_mul_cancel₀ hn'.ne']
  have hmul := mul_le_mul_of_nonneg_left (hmin hu) (sq_nonneg ‖v‖)
  change ‖v‖^2 * B x x ≤ ‖v‖^2 * B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) at hmul
  simp only [map_smul,smul_apply,smul_eq_mul] at hmul
  have he : ‖v‖^2 * (‖v‖⁻¹ * (‖v‖⁻¹ * B v v)) = B v v := by field_simp
  rw [he] at hmul
  have h1 := (inv_le_iff_one_le_mul₀ hp).mp (by linarith : (B x x)⁻¹ ≤ ‖v‖)
  have h2 := mul_le_mul_of_nonneg_right (show ‖v‖ ≤ ‖v‖^2 from by nlinarith) hp.le
  exact (show B v v < 1 from hv).not_ge (by linarith)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def pullB {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (b : bil V) (L : E →L[ℝ] V) : bil E := (L.precomp ℝ).comp (b.comp L)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem pullB_apply {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (b : bil V) (L : E →L[ℝ] V) (v w : E) : pullB b L v w = b (L v) (L w) := rfl

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def db (f : M → V) (x : M) : TangentSpace (𝓡 n) x →L[ℝ] V := mfderiv (𝓡 n) 𝓘(ℝ,V) f x
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_pullB (b : bil V) {f : M → V} (hf : ContMDiff (𝓡 n) 𝓘(ℝ,V) ∞ f) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,bil (Coordinates n))) ∞
      (fun x => TotalSpace.mk' (bil (Coordinates n))
        (E := fun y : M => bil (TangentSpace (𝓡 n) y)) x (pullB b (db (n := n) f x))) := by
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let D := inTangentCoordinates (𝓡 n) 𝓘(ℝ,V) id f (mfderiv (𝓡 n) 𝓘(ℝ,V) f) x
  have hd : ContMDiffAt (𝓡 n) 𝓘(ℝ,Coordinates n →L[ℝ] V) ∞ D x :=
    (hf x).mfderiv_const (by simp)
  have hh : ContMDiffAt (𝓡 n) 𝓘(ℝ,bil (Coordinates n)) ∞ (fun y => pullB b (D y)) x :=
    (hd.clm_precomp (F₃ := ℝ)).clm_comp ((contMDiffAt_const (c := b)).clm_comp hd)
  apply hh.congr_of_eventuallyEq
  let e := trivializationAt (Coordinates n) (TangentSpace (𝓡 n) (M := M)) x
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)] with y hy
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change inCoordinates (Coordinates n) (TangentSpace (𝓡 n)) (Coordinates n →L[ℝ] ℝ)
    (fun z : M => TangentSpace (𝓡 n) z →L[ℝ] ℝ) x y x y (pullB b (db (n := n) f y)) v w =
      pullB b (D y) v w
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial M ℝ) hy hy (Set.mem_univ _)]
  simp only [D, inTangentCoordinates, id_eq, inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space, pullB_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hy v, ← Trivialization.symmL_apply (R := ℝ) _ hy w]
  simp +instances [db]
  rfl

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def inducedMetric (b : bil V) (hs : ∀ x y, b x y = b y x) (hp : ∀ x, x ≠ 0 → 0 < b x x)
    {f : M → V} (hf : ContMDiff (𝓡 n) 𝓘(ℝ,V) ∞ f)
    (hi : ∀ p, Function.Injective (diff (d := n) f p)) : SmoothMetric n M where
  inner := fun p => pullB b (db (n := n) f p)
  symm _ _ _ := hs _ _
  pos p v hv := hp (diff (d := n) f p v) (fun h => hv (hi p (h.trans (map_zero _).symm)))
  isVonNBounded p := bound_bilin (pullB b (diff (d := n) f p))
    (fun v hv => hp (diff (d := n) f p v) (fun h => hv (hi p (h.trans (map_zero _).symm))))
  contMDiff := smooth_pullB b hf
end Induce
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator
variable {r n : ℕ} [ChartedSpace (Coordinates n) (SO.{u} r)] [LieGroup (𝓡 n) ∞ (SO.{u} r)]
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Mat r) ∞ (@mat.{u} r))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def standard : SmoothMetric n (SO.{u} r) :=
  inducedMetric (frobL r) fsymm (fun _ => fpos) hf (mat_injective hf)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem standard_inner (p : SO.{u} r) (v w : Coordinates n) :
    (standard hf).inner p v w = frob (diff (@mat.{u} r) p v) (diff (@mat.{u} r) p w) := rfl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem standard_sym : IsSymmetric (standard hf) := by
  intro a
  let s (p : SO.{u} r) := a * p⁻¹ * a
  have hs : ContMDiff (𝓡 n) (𝓡 n) ∞ s := (contMDiff_const.mul contMDiff_id.inv).mul contMDiff_const
  have hi : Function.Involutive s := by intro p; simp [s,mul_assoc]
  have ha : s a = a := by simp [s]
  let S : Diffeomorph (𝓡 n) (𝓡 n) (SO.{u} r) (SO.{u} r) ∞ := ⟨⟨s,s,hi,hi⟩,hs,hs⟩
  have hd (p : SO.{u} r) (q : SO.{u} r) (hq : s p = q) (v : Coordinates n) :
      diff (@mat.{u} r) q (mfderiv (𝓡 n) (𝓡 n) s p v : Coordinates n) =
      mat a * (diff (@mat.{u} r) p v)ᵀ * mat a := by
    rw [← dproj hf hs p q hq,
      show (fun x => mat (s x)) = fun x => mat a * (mat x)ᵀ * mat a by
        funext x; simp [s],
      dmul (sm_mul (contMDiff_const (c := mat a)) (sm_tr hf)) (contMDiff_const (c := mat a)),
      dmul (contMDiff_const (c := mat a)) (sm_tr hf),dconst,dtr hf,
      mul_zero,zero_mul,add_zero,zero_add]
  refine ⟨S,hi,ha,?_,?_⟩
  · intro p v w
    dsimp only
    rw [one_mul]
    have he (x y : Coordinates n) :
        frob (diff (@mat.{u} r) p x) (diff (@mat.{u} r) p y) =
        frob (diff (@mat.{u} r) (s p) (mfderiv (𝓡 n) (𝓡 n) s p x))
          (diff (@mat.{u} r) (s p) (mfderiv (𝓡 n) (𝓡 n) s p y)) := by
      rw [hd p (s p) rfl x,hd p (s p) rfl y,fright (mat_right a),fleft (mat_left a),ftr]
    exact he v w
  · intro v
    apply mat_injective hf a
    change Coordinates n at v
    have h := dmul hf (sm_tr hf) a v
    rw [show (fun p : SO.{u} r => mat p * (mat p)ᵀ) = fun _ => 1 from funext mat_right,
      dconst,dtr hf] at h
    change diff (d := n) (@mat.{u} r) a (mfderiv (𝓡 n) (𝓡 n) s a v) =
      diff (d := n) (@mat.{u} r) a (-v)
    rw [hd a a ha v,map_neg,eq_neg_of_add_eq_zero_left h.symm,neg_mul,mul_assoc,mat_left,mul_one]
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem skSwap {r : ℕ} {X : Mat r} (h : Xᵀ = -X) (i j : Fin r) : X j i = -X i j :=
  congrArg (fun Y : Mat r => Y i j) h

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem skDiag {r : ℕ} {X : Mat r} (h : Xᵀ = -X) (i : Fin r) : X i i = 0 := by
  linarith only [skSwap h i i]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem coeff_comm {r : ℕ} (A : Mat r) {k l t : Fin r} (hkl : k ≠ l) (hkt : k ≠ t)
    (hlt : l ≠ t) : (A * blade l t - blade l t * A) k t = A k l := by
  simp [blade,mul_sub,sub_mul,mul_single_apply_of_ne,single_mul_apply_of_ne,
    hkl,hkt,hlt.symm]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem coeff_off {r : ℕ} (A : Mat r) {i j k t : Fin r} (hki : k ≠ i) (hkj : k ≠ j)
    (hti : t ≠ i) (htj : t ≠ j) : (blade i j * A - A * blade i j) k t = 0 := by
  simp [blade,mul_sub,sub_mul,mul_single_apply_of_ne,single_mul_apply_of_ne,hki,hkj,hti,htj]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fifth (i j k l : Fin 8) :
    ∃ t : Fin 8, t ≠ i ∧ t ≠ j ∧ k ≠ t ∧ l ≠ t := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  omega

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem blade_projection (i j : Fin 8) (hij : i ≠ j)
    {A : Mat 8} (ha : Aᵀ = -A)
    (h : ∀ l t, ∃ B : Mat 8, A * blade l t - blade l t * A = blade i j * B - B * blade i j) :
    A = A i j • blade i j := by
  have hz (k l : Fin 8) (hki : k ≠ i) (hkj : k ≠ j) : A k l = 0 := by
    by_cases hkl : k = l
    · rw [hkl,skDiag ha]
    obtain ⟨t,hti,htj,hkt,hlt⟩ := fifth i j k l
    obtain ⟨B,hB⟩ := h l t
    rw [← coeff_comm A hkl hkt hlt,hB,coeff_off B hki hkj hti htj]
  ext k l
  by_cases hki : k = i
  · subst k
    by_cases hlj : l = j
    · subst l; simp [blade_coeff hij]
    by_cases hli : l = i
    · subst l; simp [skDiag ha,skDiag (blade_skew i j)]
    rw [skSwap ha,hz _ _ hli hlj]
    simp [blade,hij.symm,Ne.symm hlj]
  by_cases hkj : k = j
  · subst k
    by_cases hli : l = i
    · subst l
      rw [skSwap ha i j,Matrix.smul_apply,skSwap (blade_skew i j) i j,blade_coeff hij]
      simp
    by_cases hlj : l = j
    · subst l; simp [skDiag ha,skDiag (blade_skew i j)]
    rw [skSwap ha,hz _ _ hli hlj]
    simp [blade,hij,Ne.symm hli]
  rw [hz _ _ hki hkj]
  simp [blade,Ne.symm hki,Ne.symm hkj]

section SplitSk
variable (P Q : Mat 8 → Prop)
    (hp : ∀ X, P X → Xᵀ = -X) (hq : ∀ X, Q X → Xᵀ = -X)
    (ho : ∀ X, P X → ∀ Y, Q Y → frob X Y = 0)
    (hc : ∀ X, P X → ∀ Y, Q Y → X * Y = Y * X)
    (hd : ∀ Z : Mat 8, Zᵀ = -Z → ∃ A B, P A ∧ Q B ∧ A + B = Z)
include hp hq ho hc hd

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem zero_column {X : Mat 8} (hx : P X) (i j : Fin 8) (hne : X i j ≠ 0) :
    ∀ Y, Q Y → ∀ k, Y k i = 0 := by
  have hij : i ≠ j := by rintro rfl; exact hne (skDiag (hp _ hx) _)
  obtain ⟨A,B,hA,hB,hab⟩ := hd _ (blade_skew i j)
  have he : A = A i j • blade i j := by
    apply blade_projection i j hij (hp _ hA)
    intro l t
    obtain ⟨C,D,hC,hD,hcd⟩ := hd _ (blade_skew l t)
    refine ⟨C,?_⟩
    rw [← hcd,← hab,mul_add,add_mul,add_mul,mul_add,hc _ hA _ hD,hc _ hC _ hB]
    abel
  have hA' : A i j ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at he
    rw [he,zero_add] at hab
    have h := ho _ hx _ hB
    rw [hab,fsymm,fblade (hp _ hx)] at h
    exact hne (by linarith)
  intro Y hY k
  have hh := hc _ hA _ hY
  rw [he,smul_mul_assoc,mul_smul_comm] at hh
  have hm := smul_right_injective (Mat 8) hA' hh
  by_cases hi : k = i
  · rw [hi,skDiag (hq _ hY)]
  by_cases hj : k = j
  · have h := ho _ hA _ hY
    rw [he,fsmul,fblade (hq _ hY)] at h
    rw [hj,skSwap (hq _ hY) i j]
    have hz := (mul_eq_zero.mp h).resolve_left hA'
    linarith
  rw [← coeff_comm Y hi hj hij,hm,sub_self,Matrix.zero_apply]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem simple_sk (hP : ∃ X, P X ∧ X ≠ 0) (hQ : ∃ Y, Q Y ∧ Y ≠ 0) : False := by
  obtain ⟨X,hx,hX⟩ := hP
  obtain ⟨Y,hy,hY⟩ := hQ
  obtain ⟨i,j,hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! h; exact hX (Matrix.ext fun i j => h i j)
  obtain ⟨k,l,hkl⟩ : ∃ k l, Y k l ≠ 0 := by
    by_contra! h; exact hY (Matrix.ext fun i j => h i j)
  have h1 := zero_column P Q hp hq ho hc hd hx i j hij
  have h2 := zero_column Q P hq hp
    (fun _ hb _ ha => (fsymm _ _).trans (ho _ ha _ hb))
    (fun _ hb _ ha => (hc _ ha _ hb).symm)
    (by
      intro Z hz
      obtain ⟨A,B,ha,hb,h⟩ := hd Z hz
      exact ⟨B,A,hb,ha,(add_comm B A).trans h⟩)
    hy k l hkl
  have hik : i ≠ k := by
    intro h
    exact hkl (by rw [skSwap (hq _ hy),← h,h1 _ hy,neg_zero])
  obtain ⟨A,B,ha,hb,h⟩ := hd _ (blade_skew i k)
  have he : A i k + B i k = 1 := (congrArg (fun T : Mat 8 => T i k) h).trans (blade_coeff hik)
  rw [h2 _ ha,skSwap (hq _ hb),h1 _ hb] at he
  norm_num at he
end SplitSk
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator
-- 在局部乘积图中计算混合方向的二阶导数，用 Gauss 方程推出两组切向量的括号为零。
section Surface
variable {E V W Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {p : E}

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def dir (f : E → V) (x : E) (z : E) := fderiv ℝ f z x

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dir_smooth {f : E → V} (h : ContDiffAt ℝ ∞ f p) (v : E) :
    ContDiffAt ℝ ∞ (dir f v) p :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dir_sym {f : E → V} (h : ContDiffAt ℝ ∞ f p) (v w : E) :
    dir (dir f v) w p = dir (dir f w) v p := by
  have h₁ (u : E) : dir f u = (ContinuousLinearMap.apply ℝ V u) ∘ fderiv ℝ f := rfl
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold dir
  change fderiv ℝ (dir f v) p w = fderiv ℝ (dir f w) p v
  rw [h₁,h₁,fderiv_comp _ (ContinuousLinearMap.differentiableAt _) hd,
    fderiv_comp _ (ContinuousLinearMap.differentiableAt _) hd,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.fderiv]
  exact h.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) w v

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dir_lin (L : V →L[ℝ] W) {f : E → V} (h : ContDiffAt ℝ ∞ f p) (x : E) :
    dir (fun z => L (f z)) x p = L (dir f x p) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp p (h.differentiableAt (by simp)).hasFDerivAt).fderiv x

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dir_bilin (L : V →L[ℝ] W →L[ℝ] Z) {f : E → V} {g : E → W}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) (x : E) :
    dir (fun z => L (f z) (g z)) x p = L (f p) (dir g x p) + L (dir f x p) (g p) := by
  have h := (L.hasFDerivAt.comp p (hf.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hg.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun h.fderiv x

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dir_zero {f : E → V} {b : V} (h : f =ᶠ[𝓝 p] fun _ => b) (x : E) : dir f x p = 0 := by
  unfold dir
  rw [h.fderiv_eq,(hasFDerivAt_const (𝕜 := ℝ) b p).fderiv]
  rfl

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dir_line {f : E → V} (hf : ContDiffAt ℝ ∞ f p) (x : E)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f (p + t • x) = f p) : dir f x p = 0 := by
  let l (t : ℝ) := p + t • x
  have h0 : l 0 = p := by simp [l]
  have h1 : DifferentiableAt ℝ f (l 0) := by rw [h0]; exact hf.differentiableAt (by simp)
  have hl : HasDerivAt l x 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add p
  have hh := (h1.hasFDerivAt.comp_hasDerivAt 0 hl).deriv
  have he : f ∘ l =ᶠ[𝓝 0] fun _ => f p := h
  rw [he.deriv_eq,deriv_const,h0] at hh
  exact hh.symm

variable {r : ℕ} {F : E → Mat r}

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dir_frob {A B : E → Mat r} (hA : ContDiffAt ℝ ∞ A p) (hB : ContDiffAt ℝ ∞ B p)
    (x : E) : dir (fun z => frob (A z) (B z)) x p =
      frob (A p) (dir B x p) + frob (dir A x p) (B p) :=
  dir_bilin (frobL r) hA hB x

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dir_orth (hf : ContDiffAt ℝ ∞ F p)
    (ho : ∀ᶠ z in 𝓝 p, (F z)ᵀ * F z = 1) (x : E) :
    (F p)ᵀ * dir F x p + (dir F x p)ᵀ * F p = 0 := by
  have h := dir_bilin (ContinuousLinearMap.mul ℝ (Mat r))
    ((trL r).contDiff.contDiffAt.comp p hf) hf x
  have ht : dir ((trL r) ∘ F) x p = trL r (dir F x p) := dir_lin _ hf x
  rw [ht] at h
  exact h.symm.trans (dir_zero ho x)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dir_orth₂ (hu : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ F z)
    (ho : ∀ᶠ z in 𝓝 p, (F z)ᵀ * F z = 1) (hp : F p = 1) (x y : E) :
    let B := dir (dir F x) y p
    B + Bᵀ = dir F x p * dir F y p + dir F y p * dir F x p := by
  have hf := hu.self_of_nhds
  have hx (v : E) : (dir F v p)ᵀ = -dir F v p := by
    have h := dir_orth hf ho v
    rw [hp,transpose_one,one_mul,mul_one] at h
    exact eq_neg_of_add_eq_zero_right h
  let A (z : E) := (F z)ᵀ * dir F x z
  have he : A =ᶠ[𝓝 p] fun z => -(A z)ᵀ := by
    filter_upwards [hu,eventually_eventually_nhds.mpr ho] with z hz ho'
    unfold A
    rw [transpose_mul,transpose_transpose]
    exact eq_neg_of_add_eq_zero_left (dir_orth hz ho' x)
  have ha : ContDiffAt ℝ ∞ A p :=
    ((trL r).contDiff.contDiffAt.comp p hf).mul (dir_smooth hf x)
  have h := dir_bilin (ContinuousLinearMap.mul ℝ (Mat r))
    ((trL r).contDiff.contDiffAt.comp p hf) (dir_smooth hf x) y
  have ht : dir ((trL r) ∘ F) y p = trL r (dir F y p) := dir_lin _ hf y
  rw [ht] at h
  change dir A y p = (F p)ᵀ * dir (dir F x) y p + (dir F y p)ᵀ * dir F x p at h
  rw [hp,transpose_one,one_mul,hx,neg_mul] at h
  have hsk : dir A y p = -(dir A y p)ᵀ := by
    have e : dir A y p = dir (fun z => (-trL r) (A z)) y p := DFunLike.congr_fun he.fderiv_eq y
    exact e.trans (dir_lin (-trL r) ha y)
  rw [h,transpose_add,transpose_neg,transpose_mul,hx,hx,neg_mul,mul_neg,neg_neg] at hsk
  dsimp only
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr hsk using 1
  abel
end Surface
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator
section Koszul
variable {a b r : ℕ}
variable {F : (Coordinates a × Coordinates b) → Mat r} {s : Set (Coordinates a × Coordinates b)} {p : (Coordinates a × Coordinates b)}

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def separated (F : ((Coordinates a × Coordinates b)) → Mat r) (s : Set ((Coordinates a × Coordinates b))) :=
  ∃ (g₁ : Coordinates a → LinearMap.BilinForm ℝ (Coordinates a))
    (g₂ : Coordinates b → LinearMap.BilinForm ℝ (Coordinates b)),
    ∀ z ∈ s, ∀ x y, frob (dir F x z) (dir F y z) =
      g₁ z.1 x.1 y.1 + g₂ z.2 x.2 y.2

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem term_const {n : ℕ} (g : Coordinates n → LinearMap.BilinForm ℝ (Coordinates n))
    (p u v w : Coordinates n) (h : u = 0 ∨ v = 0 ∨ w = 0) (t : ℝ) :
    g (p + t • u) v w = g p v w := by
  rcases h with h | h | h <;> simp [h]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem metric_partial (hs : s ∈ 𝓝 p) (hf : ContDiffAt ℝ ∞ F p) (h : separated F s)
    (x y z : ((Coordinates a × Coordinates b))) (h₁ : x.1 = 0 ∨ y.1 = 0 ∨ z.1 = 0) (h₂ : x.2 = 0 ∨ y.2 = 0 ∨ z.2 = 0) :
    frob (dir (dir F z) x p) (dir F y p) + frob (dir (dir F y) x p) (dir F z p) = 0 := by
  obtain ⟨g₁,g₂,hg⟩ := h
  rw [fsymm (dir (dir F z) x p),← dir_frob (dir_smooth hf y) (dir_smooth hf z)]
  apply dir_line (((frobL r).contDiff.contDiffAt.comp p (dir_smooth hf y)).clm_apply (dir_smooth hf z))
  have ht : ContinuousAt (fun t : ℝ => p + t • x) 0 := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, p + t • x ∈ s :=
    ht.eventually (by simpa using hs)
  filter_upwards [he] with t ht
  change frob (dir F y (p + t • x)) (dir F z (p + t • x)) = frob (dir F y p) (dir F z p)
  rw [hg _ ht,hg _ (mem_of_mem_nhds hs)]
  exact congrArg₂ (· + ·) (term_const g₁ p.1 x.1 y.1 z.1 h₁ t)
    (term_const g₂ p.2 x.2 y.2 z.2 h₂ t)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem mixed_normal (hs : s ∈ 𝓝 p) (hf : ContDiffAt ℝ ∞ F p) (h : separated F s)
    (x y z : ((Coordinates a × Coordinates b))) (h₁ : x.1 = 0 ∨ y.1 = 0 ∨ z.1 = 0) (h₂ : x.2 = 0 ∨ y.2 = 0 ∨ z.2 = 0) :
    frob (dir (dir F x) y p) (dir F z p) = 0 := by
  have hx := metric_partial hs hf h x y z h₁ h₂
  have hy := metric_partial hs hf h y z x (by tauto) (by tauto)
  have hz := metric_partial hs hf h z x y (by tauto) (by tauto)
  rw [dir_sym hf z x,dir_sym hf y x] at hx
  rw [dir_sym hf z y] at hy
  linarith only [hx,hy,hz]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem flat (hs : IsOpen s) (hp : p ∈ s) (hf : ∀ z ∈ s, ContDiffAt ℝ ∞ F z)
    (h : separated F s) (x y : ((Coordinates a × Coordinates b))) (hx : x.2 = 0) (hy : y.1 = 0) :
    frob (dir (dir F x) x p) (dir (dir F y) y p) =
      frob (dir (dir F x) y p) (dir (dir F x) y p) := by
  have hu := hf p hp
  have hder (u : ((Coordinates a × Coordinates b))) (h₁ : x.1 = 0 ∨ u.1 = 0 ∨ y.1 = 0)
      (h₂ : x.2 = 0 ∨ u.2 = 0 ∨ y.2 = 0) (v : ((Coordinates a × Coordinates b))) :
      frob (dir (dir F x) u p) (dir (dir F y) v p) +
      frob (dir (dir (dir F x) u) v p) (dir F y p) = 0 := by
    rw [← dir_frob (dir_smooth (dir_smooth hu x) u) (dir_smooth hu y)]
    apply dir_zero (b := 0)
    filter_upwards [hs.mem_nhds hp] with q hq
    exact mixed_normal (hs.mem_nhds hq) (hf q hq) h x u y h₁ h₂
  have h1 := hder x (by tauto) (by tauto) y
  have h2 := hder y (by tauto) (by tauto) x
  rw [dir_sym (dir_smooth hu x) y x,dir_sym hu y x] at h2
  exact add_right_cancel (h1.trans h2.symm)
end Koszul
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator
section Gauss
variable {r : ℕ}

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem normMul {X Y : Mat r} (hx : Xᵀ = -X) (hy : Yᵀ = -Y) :
    frob (X*Y) (X*Y) = frob (X*X) (Y*Y) := by
  simp only [frob,transpose_mul,hx,hy,neg_mul,mul_neg,neg_neg]
  rw [mul_assoc Y,trace_mul_comm Y,mul_assoc,mul_assoc,mul_assoc]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem fsplit (U V : Mat r) :
    frob (U+Uᵀ) (V+Vᵀ) + frob (U-Uᵀ) (V-Vᵀ) = 4 * frob U V := by
  simp only [fadd,fadd',fsub,fsub',ftr]
  ring

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem star_perp {U X : Mat r} (hx : Xᵀ = -X) (hu : frob U X = 0) :
    frob (U-Uᵀ) X = 0 := by
  have ht := ftr U X
  rw [hx,hu] at ht
  rw [fsub,hu]
  unfold frob at *
  rw [mul_neg,trace_neg] at ht
  linarith only [ht]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem gauss {X Y U V W : Mat r} (hx : Xᵀ = -X) (hy : Yᵀ = -Y)
    (hu : U+Uᵀ = X*X + X*X) (hv : V+Vᵀ = Y*Y + Y*Y)
    (hw : W+Wᵀ = X*Y + Y*X)
    (ht : frob (U-Uᵀ) (V-Vᵀ) = 0) (hn : frob (W-Wᵀ) (W-Wᵀ) = 0)
    (hf : frob U V = frob W W) : X*Y = Y*X := by
  have he := fsplit U V
  have he' := fsplit W W
  rw [hu,hv,ht] at he
  rw [hw,hn] at he'
  simp only [fadd,fadd'] at he he'
  apply sub_eq_zero.mp
  apply fzero
  simp only [fsub,fsub']
  linarith only [he,he',hf,normMul hx hy,normMul hy hx,fsymm (X*X) (Y*Y)]
end Gauss

section FlatCommute
variable {a b : ℕ}
variable {F : (Coordinates a × Coordinates b) → Mat 8} {s : Set (Coordinates a × Coordinates b)} {p : (Coordinates a × Coordinates b)}

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem no_product_surface (hs : IsOpen s) (hp : p ∈ s) (hf : ∀ z ∈ s, ContDiffAt ℝ ∞ F z)
    (h1 : F p = 1) (ho : ∀ z ∈ s, (F z)ᵀ * F z = 1) (h : separated F s)
    (hin : Function.Injective (fderiv ℝ F p))
    (hon : ∀ Z : Mat 8, Zᵀ = -Z → ∃ v, dir F v p = Z)
    (ha : 0 < a) (hb : 0 < b) : False := by
  let L := fderiv ℝ F p
  let P (X : Mat 8) := ∃ v : ((Coordinates a × Coordinates b)), v.2 = 0 ∧ L v = X
  let Q (X : Mat 8) := ∃ v : ((Coordinates a × Coordinates b)), v.1 = 0 ∧ L v = X
  have hU : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ F z := by filter_upwards [hs.mem_nhds hp] with z hz using hf z hz
  have hO : ∀ᶠ z in 𝓝 p, (F z)ᵀ * F z = 1 := by filter_upwards [hs.mem_nhds hp] with z hz using ho z hz
  have hsk (v : ((Coordinates a × Coordinates b))) : (L v)ᵀ = -L v := by
    have ht := dir_orth (hf p hp) hO v
    rw [h1,transpose_one,one_mul,mul_one] at ht
    exact eq_neg_of_add_eq_zero_right ht
  have hor (x y : ((Coordinates a × Coordinates b))) (hx : x.2 = 0) (hy : y.1 = 0) : frob (L x) (L y) = 0 := by
    obtain ⟨g₁,g₂,hg⟩ := h
    change frob (dir F x p) (dir F y p) = 0
    rw [hg p hp,hx,hy]
    simp
  have hd (Z : Mat 8) (hz : Zᵀ = -Z) : ∃ A B, P A ∧ Q B ∧ A+B = Z := by
    obtain ⟨v,hv⟩ := hon Z hz
    refine ⟨L (v.1,0),L (0,v.2),⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,?_⟩
    rw [← map_add,show (v.1,0)+(0,v.2) = v by simp]
    exact hv
  have hm := mixed_normal (hs.mem_nhds hp) (hf p hp) h
  let B (x y : ((Coordinates a × Coordinates b))) := dir (dir F x) y p
  let T (x y : ((Coordinates a × Coordinates b))) := B x y - (B x y)ᵀ
  have ht (x y : ((Coordinates a × Coordinates b))) : (T x y)ᵀ = -T x y := by
    unfold T; rw [transpose_sub,transpose_transpose,neg_sub]
  have he (x y z : ((Coordinates a × Coordinates b))) (h₁ : x.1 = 0 ∨ y.1 = 0 ∨ z.1 = 0) (h₂ : x.2 = 0 ∨ y.2 = 0 ∨ z.2 = 0) :
      frob (T x y) (L z) = 0 := star_perp (hsk z) (hm x y z h₁ h₂)
  refine simple_sk P Q ?_ ?_ ?_ ?_ hd ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact hsk x
  · rintro _ ⟨x,hx,rfl⟩
    exact hsk x
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact hor x y hx hy
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have h₂ := dir_orth₂ hU hO h1
    refine gauss (hsk x) (hsk y) (h₂ x x) (h₂ y y) (h₂ x y) ?_ ?_ (flat hs hp hf h x y hx hy)
    · obtain ⟨_,_,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,huv⟩ := hd _ (ht x x)
      have hv0 : L v = 0 := by
        have h₀ := he x x v (by tauto) (by tauto)
        rw [← huv,fadd,hor u v hu hv,zero_add] at h₀
        exact fzero h₀
      rw [hv0,add_zero] at huv
      change frob (T x x) (T y y) = 0
      rw [← huv,fsymm]
      exact he y y u (by tauto) (by tauto)
    · obtain ⟨v,hv⟩ := hon _ (ht x y)
      have hh := he x y v (by tauto) (by tauto)
      change L v = T x y at hv
      rw [hv] at hh
      exact hh
  · let _ : NeZero a := ⟨ha.ne'⟩
    obtain ⟨x,hx⟩ := exists_ne (0 : Coordinates a)
    exact ⟨L (x,0),⟨_,rfl,rfl⟩,fun hz => hx (congrArg Prod.fst (hin (hz.trans (map_zero L).symm)))⟩
  · let _ : NeZero b := ⟨hb.ne'⟩
    obtain ⟨y,hy⟩ := exists_ne (0 : Coordinates b)
    exact ⟨L (0,y),⟨_,rfl,rfl⟩,fun hz => hy (congrArg Prod.snd (hin (hz.trans (map_zero L).symm)))⟩
end FlatCommute
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator
section NoLocal
variable {a b n : ℕ}

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem deriv_prod (f : ((Coordinates a × Coordinates b)) → Mat 8) (p v : ((Coordinates a × Coordinates b))) :
    dir f v p = mfderiv ((𝓡 a).prod (𝓡 b)) 𝓘(ℝ,Mat 8) f p v := by
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod,mfderiv_eq_fderiv]
  rfl

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem cd_prod (f : ((Coordinates a × Coordinates b)) → Mat 8) {p : ((Coordinates a × Coordinates b))} (h : ContMDiffAt ((𝓡 a).prod (𝓡 b)) 𝓘(ℝ,Mat 8) ∞ f p) :
    ContDiffAt ℝ ∞ f p := by
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at h
  exact h.contDiffAt

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem surj_sk {L : ((Coordinates a × Coordinates b)) →L[ℝ] Mat 8} (hl : Function.Injective L)
    (hd : Module.finrank ℝ ((Coordinates a × Coordinates b)) = num 8) (h : ∀ v, (L v)ᵀ = -L v) :
    ∀ Z : Mat 8, Zᵀ = -Z → ∃ v, L v = Z := by
  let T : ((Coordinates a × Coordinates b)) →ₗ[ℝ] Sk 8 := L.toLinearMap.codRestrict _ (fun v => isSk (h v))
  have hi : Function.Injective T := fun _ _ he => hl (congrArg Subtype.val he)
  have hm : Module.finrank ℝ ((Coordinates a × Coordinates b)) = Module.finrank ℝ (Sk 8) := hd.trans (sk_finrank 8).symm
  intro Z hZ
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hm).mp hi
    (⟨Z,isSk hZ⟩ : Sk 8)
  exact ⟨v,congrArg Subtype.val hv⟩

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem no_local [ChartedSpace (Coordinates n) (SO.{u} 8)] [LieGroup (𝓡 n) ∞ (SO.{u} 8)]
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Mat 8) ∞ (@mat.{u} 8)) (hd : num 8 = n) :
    ¬HasLocalProduct (standard hf) := by
  rintro ⟨a,b,U,V,e,g₁,g₂,ha,hb,hU,hV,hs,he,he',hg⟩
  obtain ⟨p,hp⟩ : e.source.Nonempty := hs.symm ▸ hU.prod hV
  let Q := mat (e p)
  let A := ContinuousLinearMap.mul ℝ (Mat 8) Qᵀ
  let F (z : Coordinates a × Coordinates b) := A (mat (e z))
  have hu : e.MDifferentiable ((𝓡 a).prod (𝓡 b)) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp),he'.mdifferentiableOn (by simp)⟩
  let D (z : Coordinates a × Coordinates b) : (Coordinates a × Coordinates b) →L[ℝ] Coordinates n :=
    mfderiv ((𝓡 a).prod (𝓡 b)) (𝓡 n) e z
  have hq : Qᵀ * Q = 1 := mat_left _
  have hq' : Q * Qᵀ = 1 := mat_right _
  have h1 : F p = 1 := hq
  have horth (z) : (F z)ᵀ * F z = 1 := by
    change (Qᵀ * mat (e z))ᵀ * (Qᵀ * mat (e z)) = 1
    rw [transpose_mul,transpose_transpose,mul_assoc,← mul_assoc Q,hq',one_mul,mat_left]
  have hreg (z) (hz : z ∈ e.source) : ContDiffAt ℝ ∞ F z :=
    cd_prod F (A.contMDiff.contMDiffAt.comp z
      ((hf (e z)).comp z (he.contMDiffAt (e.open_source.mem_nhds hz))))
  have hd' (z) (hz : z ∈ e.source) (x : Coordinates a × Coordinates b) :
      dir F x z = A (diff (@mat.{u} 8) (e z) (D z x)) := by
    rw [deriv_prod]
    have h := mfderiv_comp z (hf.mdifferentiableAt (x := e z) (by simp)) (hu.mdifferentiableAt hz)
    have h' := mfderiv_comp z A.mdifferentiableAt
      ((hf.mdifferentiableAt (x := e z) (by simp)).comp z (hu.mdifferentiableAt hz))
    rw [A.mfderiv_eq,h] at h'
    exact DFunLike.congr_fun h' x
  have hin : Function.Injective (fderiv ℝ F p) := by
    intro x y hh
    change dir F x p = dir F y p at hh
    rw [hd' p hp,hd' p hp] at hh
    have hi : Function.Injective A := by
      intro X Y heq
      have h := congrArg (fun Z => Q * Z) heq
      change Q * (Qᵀ * X) = Q * (Qᵀ * Y) at h
      simpa only [← mul_assoc,hq',one_mul] using h
    exact hu.mfderiv_injective hp (mat_injective hf (e p) (hi hh))
  have hdim : Module.finrank ℝ (Coordinates a × Coordinates b) = num 8 := by
    have h : Function.Bijective (D p).toLinearMap := hu.mfderiv_bijective hp
    rw [(LinearEquiv.ofBijective (D p).toLinearMap h).finrank_eq,hd]
    simp [Coordinates]
  have hsk (v : Coordinates a × Coordinates b) : (fderiv ℝ F p v)ᵀ = -fderiv ℝ F p v := by
    have h := dir_orth (hreg p hp) (Eventually.of_forall horth) v
    rw [h1,transpose_one,one_mul,mul_one] at h
    exact eq_neg_of_add_eq_zero_right h
  apply no_product_surface e.open_source hp hreg h1 (fun z _ => horth z) _ hin
    (surj_sk hin hdim hsk) ha hb
  refine ⟨g₁,g₂,?_⟩
  intro z hz x y
  rw [hd' z hz,hd' z hz]
  rw [show ∀ B C, frob (A B) (A C) = frob B C from fleft (Q := Qᵀ) (by rwa [transpose_transpose])]
  exact hg z hz x y
end NoLocal
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def P : Mat 8 := Matrix.single 0 0 1

-- 矩阵第一列给出八元数的坐标。其左乘矩阵把第一个标准基向量送到这一列。
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def octRaw (X : Mat 8) : Mat 8 :=
  !![X 0 0, -X 1 0, -X 2 0, -X 3 0, -X 4 0, -X 5 0, -X 6 0, -X 7 0;
     X 1 0, X 0 0, -X 3 0, X 2 0, -X 5 0, X 4 0, X 7 0, -X 6 0;
     X 2 0, X 3 0, X 0 0, -X 1 0, -X 6 0, -X 7 0, X 4 0, X 5 0;
     X 3 0, -X 2 0, X 1 0, X 0 0, -X 7 0, X 6 0, -X 5 0, X 4 0;
     X 4 0, X 5 0, X 6 0, X 7 0, X 0 0, -X 1 0, -X 2 0, -X 3 0;
     X 5 0, -X 4 0, X 7 0, -X 6 0, X 1 0, X 0 0, X 3 0, -X 2 0;
     X 6 0, -X 7 0, -X 4 0, X 5 0, X 2 0, -X 3 0, X 0 0, X 1 0;
     X 7 0, X 6 0, -X 5 0, -X 4 0, X 3 0, X 2 0, -X 1 0, X 0 0]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def oct : Mat 8 →L[ℝ] Mat 8 :=
  LinearMap.toContinuousLinearMap
    { toFun := octRaw
      map_add' := by
        intro X Y
        ext i j
        fin_cases i <;> fin_cases j <;> simp [octRaw,add_comm]
      map_smul' := by
        intro s X
        ext i j
        fin_cases i <;> fin_cases j <;> simp [octRaw] }

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem octP (X : Mat 8) : oct (X*P) = oct X := by
  change octRaw (X * P) = octRaw X
  simp only [octRaw,P,mul_single_apply_same,mul_one]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem oct_col (X : Mat 8) : oct X * P = X * P := by
  have h (i : Fin 8) : oct X i 0 = X i 0 := by fin_cases i <;> rfl
  ext i j
  by_cases hj : j = 0
  · subst j; simp [P,h]
  · simp [P,mul_single_apply_of_ne,hj]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem oct_one : oct 1 = 1 := by
  change octRaw 1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [octRaw,Matrix.one_apply] <;> decide

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem oct_dot0 (X : Mat 8) (j : Fin 8) :
    ((oct X)ᵀ * oct X) 0 j = if (0 : Fin 8) = j then (Xᵀ*X) 0 0 else 0 := by
  simp only [mul_apply,Fin.sum_univ_eight,transpose_apply]
  fin_cases j
  · change (X 0 0) * (X 0 0) + (X 1 0) * (X 1 0) + (X 2 0) * (X 2 0) + (X 3 0) * (X 3 0) + (X 4 0) * (X 4 0) + (X 5 0) * (X 5 0) + (X 6 0) * (X 6 0) + (X 7 0) * (X 7 0) = X 0 0 * X 0 0 + X 1 0 * X 1 0 + X 2 0 * X 2 0 + X 3 0 * X 3 0 + X 4 0 * X 4 0 + X 5 0 * X 5 0 + X 6 0 * X 6 0 + X 7 0 * X 7 0
    ring
  · change (X 0 0) * (-X 1 0) + (X 1 0) * (X 0 0) + (X 2 0) * (X 3 0) + (X 3 0) * (-X 2 0) + (X 4 0) * (X 5 0) + (X 5 0) * (-X 4 0) + (X 6 0) * (-X 7 0) + (X 7 0) * (X 6 0) = 0
    ring
  · change (X 0 0) * (-X 2 0) + (X 1 0) * (-X 3 0) + (X 2 0) * (X 0 0) + (X 3 0) * (X 1 0) + (X 4 0) * (X 6 0) + (X 5 0) * (X 7 0) + (X 6 0) * (-X 4 0) + (X 7 0) * (-X 5 0) = 0
    ring
  · change (X 0 0) * (-X 3 0) + (X 1 0) * (X 2 0) + (X 2 0) * (-X 1 0) + (X 3 0) * (X 0 0) + (X 4 0) * (X 7 0) + (X 5 0) * (-X 6 0) + (X 6 0) * (X 5 0) + (X 7 0) * (-X 4 0) = 0
    ring
  · change (X 0 0) * (-X 4 0) + (X 1 0) * (-X 5 0) + (X 2 0) * (-X 6 0) + (X 3 0) * (-X 7 0) + (X 4 0) * (X 0 0) + (X 5 0) * (X 1 0) + (X 6 0) * (X 2 0) + (X 7 0) * (X 3 0) = 0
    ring
  · change (X 0 0) * (-X 5 0) + (X 1 0) * (X 4 0) + (X 2 0) * (-X 7 0) + (X 3 0) * (X 6 0) + (X 4 0) * (-X 1 0) + (X 5 0) * (X 0 0) + (X 6 0) * (-X 3 0) + (X 7 0) * (X 2 0) = 0
    ring
  · change (X 0 0) * (-X 6 0) + (X 1 0) * (X 7 0) + (X 2 0) * (X 4 0) + (X 3 0) * (-X 5 0) + (X 4 0) * (-X 2 0) + (X 5 0) * (X 3 0) + (X 6 0) * (X 0 0) + (X 7 0) * (-X 1 0) = 0
    ring
  · change (X 0 0) * (-X 7 0) + (X 1 0) * (-X 6 0) + (X 2 0) * (X 5 0) + (X 3 0) * (X 4 0) + (X 4 0) * (-X 3 0) + (X 5 0) * (-X 2 0) + (X 6 0) * (X 1 0) + (X 7 0) * (X 0 0) = 0
    ring
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem oct_dot1 (X : Mat 8) (j : Fin 8) :
    ((oct X)ᵀ * oct X) 1 j = if (1 : Fin 8) = j then (Xᵀ*X) 0 0 else 0 := by
  simp only [mul_apply,Fin.sum_univ_eight,transpose_apply]
  fin_cases j
  · change (-X 1 0) * (X 0 0) + (X 0 0) * (X 1 0) + (X 3 0) * (X 2 0) + (-X 2 0) * (X 3 0) + (X 5 0) * (X 4 0) + (-X 4 0) * (X 5 0) + (-X 7 0) * (X 6 0) + (X 6 0) * (X 7 0) = 0
    ring
  · change (-X 1 0) * (-X 1 0) + (X 0 0) * (X 0 0) + (X 3 0) * (X 3 0) + (-X 2 0) * (-X 2 0) + (X 5 0) * (X 5 0) + (-X 4 0) * (-X 4 0) + (-X 7 0) * (-X 7 0) + (X 6 0) * (X 6 0) = X 0 0 * X 0 0 + X 1 0 * X 1 0 + X 2 0 * X 2 0 + X 3 0 * X 3 0 + X 4 0 * X 4 0 + X 5 0 * X 5 0 + X 6 0 * X 6 0 + X 7 0 * X 7 0
    ring
  · change (-X 1 0) * (-X 2 0) + (X 0 0) * (-X 3 0) + (X 3 0) * (X 0 0) + (-X 2 0) * (X 1 0) + (X 5 0) * (X 6 0) + (-X 4 0) * (X 7 0) + (-X 7 0) * (-X 4 0) + (X 6 0) * (-X 5 0) = 0
    ring
  · change (-X 1 0) * (-X 3 0) + (X 0 0) * (X 2 0) + (X 3 0) * (-X 1 0) + (-X 2 0) * (X 0 0) + (X 5 0) * (X 7 0) + (-X 4 0) * (-X 6 0) + (-X 7 0) * (X 5 0) + (X 6 0) * (-X 4 0) = 0
    ring
  · change (-X 1 0) * (-X 4 0) + (X 0 0) * (-X 5 0) + (X 3 0) * (-X 6 0) + (-X 2 0) * (-X 7 0) + (X 5 0) * (X 0 0) + (-X 4 0) * (X 1 0) + (-X 7 0) * (X 2 0) + (X 6 0) * (X 3 0) = 0
    ring
  · change (-X 1 0) * (-X 5 0) + (X 0 0) * (X 4 0) + (X 3 0) * (-X 7 0) + (-X 2 0) * (X 6 0) + (X 5 0) * (-X 1 0) + (-X 4 0) * (X 0 0) + (-X 7 0) * (-X 3 0) + (X 6 0) * (X 2 0) = 0
    ring
  · change (-X 1 0) * (-X 6 0) + (X 0 0) * (X 7 0) + (X 3 0) * (X 4 0) + (-X 2 0) * (-X 5 0) + (X 5 0) * (-X 2 0) + (-X 4 0) * (X 3 0) + (-X 7 0) * (X 0 0) + (X 6 0) * (-X 1 0) = 0
    ring
  · change (-X 1 0) * (-X 7 0) + (X 0 0) * (-X 6 0) + (X 3 0) * (X 5 0) + (-X 2 0) * (X 4 0) + (X 5 0) * (-X 3 0) + (-X 4 0) * (-X 2 0) + (-X 7 0) * (X 1 0) + (X 6 0) * (X 0 0) = 0
    ring
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem oct_dot2 (X : Mat 8) (j : Fin 8) :
    ((oct X)ᵀ * oct X) 2 j = if (2 : Fin 8) = j then (Xᵀ*X) 0 0 else 0 := by
  simp only [mul_apply,Fin.sum_univ_eight,transpose_apply]
  fin_cases j
  · change (-X 2 0) * (X 0 0) + (-X 3 0) * (X 1 0) + (X 0 0) * (X 2 0) + (X 1 0) * (X 3 0) + (X 6 0) * (X 4 0) + (X 7 0) * (X 5 0) + (-X 4 0) * (X 6 0) + (-X 5 0) * (X 7 0) = 0
    ring
  · change (-X 2 0) * (-X 1 0) + (-X 3 0) * (X 0 0) + (X 0 0) * (X 3 0) + (X 1 0) * (-X 2 0) + (X 6 0) * (X 5 0) + (X 7 0) * (-X 4 0) + (-X 4 0) * (-X 7 0) + (-X 5 0) * (X 6 0) = 0
    ring
  · change (-X 2 0) * (-X 2 0) + (-X 3 0) * (-X 3 0) + (X 0 0) * (X 0 0) + (X 1 0) * (X 1 0) + (X 6 0) * (X 6 0) + (X 7 0) * (X 7 0) + (-X 4 0) * (-X 4 0) + (-X 5 0) * (-X 5 0) = X 0 0 * X 0 0 + X 1 0 * X 1 0 + X 2 0 * X 2 0 + X 3 0 * X 3 0 + X 4 0 * X 4 0 + X 5 0 * X 5 0 + X 6 0 * X 6 0 + X 7 0 * X 7 0
    ring
  · change (-X 2 0) * (-X 3 0) + (-X 3 0) * (X 2 0) + (X 0 0) * (-X 1 0) + (X 1 0) * (X 0 0) + (X 6 0) * (X 7 0) + (X 7 0) * (-X 6 0) + (-X 4 0) * (X 5 0) + (-X 5 0) * (-X 4 0) = 0
    ring
  · change (-X 2 0) * (-X 4 0) + (-X 3 0) * (-X 5 0) + (X 0 0) * (-X 6 0) + (X 1 0) * (-X 7 0) + (X 6 0) * (X 0 0) + (X 7 0) * (X 1 0) + (-X 4 0) * (X 2 0) + (-X 5 0) * (X 3 0) = 0
    ring
  · change (-X 2 0) * (-X 5 0) + (-X 3 0) * (X 4 0) + (X 0 0) * (-X 7 0) + (X 1 0) * (X 6 0) + (X 6 0) * (-X 1 0) + (X 7 0) * (X 0 0) + (-X 4 0) * (-X 3 0) + (-X 5 0) * (X 2 0) = 0
    ring
  · change (-X 2 0) * (-X 6 0) + (-X 3 0) * (X 7 0) + (X 0 0) * (X 4 0) + (X 1 0) * (-X 5 0) + (X 6 0) * (-X 2 0) + (X 7 0) * (X 3 0) + (-X 4 0) * (X 0 0) + (-X 5 0) * (-X 1 0) = 0
    ring
  · change (-X 2 0) * (-X 7 0) + (-X 3 0) * (-X 6 0) + (X 0 0) * (X 5 0) + (X 1 0) * (X 4 0) + (X 6 0) * (-X 3 0) + (X 7 0) * (-X 2 0) + (-X 4 0) * (X 1 0) + (-X 5 0) * (X 0 0) = 0
    ring
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem oct_dot3 (X : Mat 8) (j : Fin 8) :
    ((oct X)ᵀ * oct X) 3 j = if (3 : Fin 8) = j then (Xᵀ*X) 0 0 else 0 := by
  simp only [mul_apply,Fin.sum_univ_eight,transpose_apply]
  fin_cases j
  · change (-X 3 0) * (X 0 0) + (X 2 0) * (X 1 0) + (-X 1 0) * (X 2 0) + (X 0 0) * (X 3 0) + (X 7 0) * (X 4 0) + (-X 6 0) * (X 5 0) + (X 5 0) * (X 6 0) + (-X 4 0) * (X 7 0) = 0
    ring
  · change (-X 3 0) * (-X 1 0) + (X 2 0) * (X 0 0) + (-X 1 0) * (X 3 0) + (X 0 0) * (-X 2 0) + (X 7 0) * (X 5 0) + (-X 6 0) * (-X 4 0) + (X 5 0) * (-X 7 0) + (-X 4 0) * (X 6 0) = 0
    ring
  · change (-X 3 0) * (-X 2 0) + (X 2 0) * (-X 3 0) + (-X 1 0) * (X 0 0) + (X 0 0) * (X 1 0) + (X 7 0) * (X 6 0) + (-X 6 0) * (X 7 0) + (X 5 0) * (-X 4 0) + (-X 4 0) * (-X 5 0) = 0
    ring
  · change (-X 3 0) * (-X 3 0) + (X 2 0) * (X 2 0) + (-X 1 0) * (-X 1 0) + (X 0 0) * (X 0 0) + (X 7 0) * (X 7 0) + (-X 6 0) * (-X 6 0) + (X 5 0) * (X 5 0) + (-X 4 0) * (-X 4 0) = X 0 0 * X 0 0 + X 1 0 * X 1 0 + X 2 0 * X 2 0 + X 3 0 * X 3 0 + X 4 0 * X 4 0 + X 5 0 * X 5 0 + X 6 0 * X 6 0 + X 7 0 * X 7 0
    ring
  · change (-X 3 0) * (-X 4 0) + (X 2 0) * (-X 5 0) + (-X 1 0) * (-X 6 0) + (X 0 0) * (-X 7 0) + (X 7 0) * (X 0 0) + (-X 6 0) * (X 1 0) + (X 5 0) * (X 2 0) + (-X 4 0) * (X 3 0) = 0
    ring
  · change (-X 3 0) * (-X 5 0) + (X 2 0) * (X 4 0) + (-X 1 0) * (-X 7 0) + (X 0 0) * (X 6 0) + (X 7 0) * (-X 1 0) + (-X 6 0) * (X 0 0) + (X 5 0) * (-X 3 0) + (-X 4 0) * (X 2 0) = 0
    ring
  · change (-X 3 0) * (-X 6 0) + (X 2 0) * (X 7 0) + (-X 1 0) * (X 4 0) + (X 0 0) * (-X 5 0) + (X 7 0) * (-X 2 0) + (-X 6 0) * (X 3 0) + (X 5 0) * (X 0 0) + (-X 4 0) * (-X 1 0) = 0
    ring
  · change (-X 3 0) * (-X 7 0) + (X 2 0) * (-X 6 0) + (-X 1 0) * (X 5 0) + (X 0 0) * (X 4 0) + (X 7 0) * (-X 3 0) + (-X 6 0) * (-X 2 0) + (X 5 0) * (X 1 0) + (-X 4 0) * (X 0 0) = 0
    ring
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem oct_dot4 (X : Mat 8) (j : Fin 8) :
    ((oct X)ᵀ * oct X) 4 j = if (4 : Fin 8) = j then (Xᵀ*X) 0 0 else 0 := by
  simp only [mul_apply,Fin.sum_univ_eight,transpose_apply]
  fin_cases j
  · change (-X 4 0) * (X 0 0) + (-X 5 0) * (X 1 0) + (-X 6 0) * (X 2 0) + (-X 7 0) * (X 3 0) + (X 0 0) * (X 4 0) + (X 1 0) * (X 5 0) + (X 2 0) * (X 6 0) + (X 3 0) * (X 7 0) = 0
    ring
  · change (-X 4 0) * (-X 1 0) + (-X 5 0) * (X 0 0) + (-X 6 0) * (X 3 0) + (-X 7 0) * (-X 2 0) + (X 0 0) * (X 5 0) + (X 1 0) * (-X 4 0) + (X 2 0) * (-X 7 0) + (X 3 0) * (X 6 0) = 0
    ring
  · change (-X 4 0) * (-X 2 0) + (-X 5 0) * (-X 3 0) + (-X 6 0) * (X 0 0) + (-X 7 0) * (X 1 0) + (X 0 0) * (X 6 0) + (X 1 0) * (X 7 0) + (X 2 0) * (-X 4 0) + (X 3 0) * (-X 5 0) = 0
    ring
  · change (-X 4 0) * (-X 3 0) + (-X 5 0) * (X 2 0) + (-X 6 0) * (-X 1 0) + (-X 7 0) * (X 0 0) + (X 0 0) * (X 7 0) + (X 1 0) * (-X 6 0) + (X 2 0) * (X 5 0) + (X 3 0) * (-X 4 0) = 0
    ring
  · change (-X 4 0) * (-X 4 0) + (-X 5 0) * (-X 5 0) + (-X 6 0) * (-X 6 0) + (-X 7 0) * (-X 7 0) + (X 0 0) * (X 0 0) + (X 1 0) * (X 1 0) + (X 2 0) * (X 2 0) + (X 3 0) * (X 3 0) = X 0 0 * X 0 0 + X 1 0 * X 1 0 + X 2 0 * X 2 0 + X 3 0 * X 3 0 + X 4 0 * X 4 0 + X 5 0 * X 5 0 + X 6 0 * X 6 0 + X 7 0 * X 7 0
    ring
  · change (-X 4 0) * (-X 5 0) + (-X 5 0) * (X 4 0) + (-X 6 0) * (-X 7 0) + (-X 7 0) * (X 6 0) + (X 0 0) * (-X 1 0) + (X 1 0) * (X 0 0) + (X 2 0) * (-X 3 0) + (X 3 0) * (X 2 0) = 0
    ring
  · change (-X 4 0) * (-X 6 0) + (-X 5 0) * (X 7 0) + (-X 6 0) * (X 4 0) + (-X 7 0) * (-X 5 0) + (X 0 0) * (-X 2 0) + (X 1 0) * (X 3 0) + (X 2 0) * (X 0 0) + (X 3 0) * (-X 1 0) = 0
    ring
  · change (-X 4 0) * (-X 7 0) + (-X 5 0) * (-X 6 0) + (-X 6 0) * (X 5 0) + (-X 7 0) * (X 4 0) + (X 0 0) * (-X 3 0) + (X 1 0) * (-X 2 0) + (X 2 0) * (X 1 0) + (X 3 0) * (X 0 0) = 0
    ring
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem oct_dot5 (X : Mat 8) (j : Fin 8) :
    ((oct X)ᵀ * oct X) 5 j = if (5 : Fin 8) = j then (Xᵀ*X) 0 0 else 0 := by
  simp only [mul_apply,Fin.sum_univ_eight,transpose_apply]
  fin_cases j
  · change (-X 5 0) * (X 0 0) + (X 4 0) * (X 1 0) + (-X 7 0) * (X 2 0) + (X 6 0) * (X 3 0) + (-X 1 0) * (X 4 0) + (X 0 0) * (X 5 0) + (-X 3 0) * (X 6 0) + (X 2 0) * (X 7 0) = 0
    ring
  · change (-X 5 0) * (-X 1 0) + (X 4 0) * (X 0 0) + (-X 7 0) * (X 3 0) + (X 6 0) * (-X 2 0) + (-X 1 0) * (X 5 0) + (X 0 0) * (-X 4 0) + (-X 3 0) * (-X 7 0) + (X 2 0) * (X 6 0) = 0
    ring
  · change (-X 5 0) * (-X 2 0) + (X 4 0) * (-X 3 0) + (-X 7 0) * (X 0 0) + (X 6 0) * (X 1 0) + (-X 1 0) * (X 6 0) + (X 0 0) * (X 7 0) + (-X 3 0) * (-X 4 0) + (X 2 0) * (-X 5 0) = 0
    ring
  · change (-X 5 0) * (-X 3 0) + (X 4 0) * (X 2 0) + (-X 7 0) * (-X 1 0) + (X 6 0) * (X 0 0) + (-X 1 0) * (X 7 0) + (X 0 0) * (-X 6 0) + (-X 3 0) * (X 5 0) + (X 2 0) * (-X 4 0) = 0
    ring
  · change (-X 5 0) * (-X 4 0) + (X 4 0) * (-X 5 0) + (-X 7 0) * (-X 6 0) + (X 6 0) * (-X 7 0) + (-X 1 0) * (X 0 0) + (X 0 0) * (X 1 0) + (-X 3 0) * (X 2 0) + (X 2 0) * (X 3 0) = 0
    ring
  · change (-X 5 0) * (-X 5 0) + (X 4 0) * (X 4 0) + (-X 7 0) * (-X 7 0) + (X 6 0) * (X 6 0) + (-X 1 0) * (-X 1 0) + (X 0 0) * (X 0 0) + (-X 3 0) * (-X 3 0) + (X 2 0) * (X 2 0) = X 0 0 * X 0 0 + X 1 0 * X 1 0 + X 2 0 * X 2 0 + X 3 0 * X 3 0 + X 4 0 * X 4 0 + X 5 0 * X 5 0 + X 6 0 * X 6 0 + X 7 0 * X 7 0
    ring
  · change (-X 5 0) * (-X 6 0) + (X 4 0) * (X 7 0) + (-X 7 0) * (X 4 0) + (X 6 0) * (-X 5 0) + (-X 1 0) * (-X 2 0) + (X 0 0) * (X 3 0) + (-X 3 0) * (X 0 0) + (X 2 0) * (-X 1 0) = 0
    ring
  · change (-X 5 0) * (-X 7 0) + (X 4 0) * (-X 6 0) + (-X 7 0) * (X 5 0) + (X 6 0) * (X 4 0) + (-X 1 0) * (-X 3 0) + (X 0 0) * (-X 2 0) + (-X 3 0) * (X 1 0) + (X 2 0) * (X 0 0) = 0
    ring
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem oct_dot6 (X : Mat 8) (j : Fin 8) :
    ((oct X)ᵀ * oct X) 6 j = if (6 : Fin 8) = j then (Xᵀ*X) 0 0 else 0 := by
  simp only [mul_apply,Fin.sum_univ_eight,transpose_apply]
  fin_cases j
  · change (-X 6 0) * (X 0 0) + (X 7 0) * (X 1 0) + (X 4 0) * (X 2 0) + (-X 5 0) * (X 3 0) + (-X 2 0) * (X 4 0) + (X 3 0) * (X 5 0) + (X 0 0) * (X 6 0) + (-X 1 0) * (X 7 0) = 0
    ring
  · change (-X 6 0) * (-X 1 0) + (X 7 0) * (X 0 0) + (X 4 0) * (X 3 0) + (-X 5 0) * (-X 2 0) + (-X 2 0) * (X 5 0) + (X 3 0) * (-X 4 0) + (X 0 0) * (-X 7 0) + (-X 1 0) * (X 6 0) = 0
    ring
  · change (-X 6 0) * (-X 2 0) + (X 7 0) * (-X 3 0) + (X 4 0) * (X 0 0) + (-X 5 0) * (X 1 0) + (-X 2 0) * (X 6 0) + (X 3 0) * (X 7 0) + (X 0 0) * (-X 4 0) + (-X 1 0) * (-X 5 0) = 0
    ring
  · change (-X 6 0) * (-X 3 0) + (X 7 0) * (X 2 0) + (X 4 0) * (-X 1 0) + (-X 5 0) * (X 0 0) + (-X 2 0) * (X 7 0) + (X 3 0) * (-X 6 0) + (X 0 0) * (X 5 0) + (-X 1 0) * (-X 4 0) = 0
    ring
  · change (-X 6 0) * (-X 4 0) + (X 7 0) * (-X 5 0) + (X 4 0) * (-X 6 0) + (-X 5 0) * (-X 7 0) + (-X 2 0) * (X 0 0) + (X 3 0) * (X 1 0) + (X 0 0) * (X 2 0) + (-X 1 0) * (X 3 0) = 0
    ring
  · change (-X 6 0) * (-X 5 0) + (X 7 0) * (X 4 0) + (X 4 0) * (-X 7 0) + (-X 5 0) * (X 6 0) + (-X 2 0) * (-X 1 0) + (X 3 0) * (X 0 0) + (X 0 0) * (-X 3 0) + (-X 1 0) * (X 2 0) = 0
    ring
  · change (-X 6 0) * (-X 6 0) + (X 7 0) * (X 7 0) + (X 4 0) * (X 4 0) + (-X 5 0) * (-X 5 0) + (-X 2 0) * (-X 2 0) + (X 3 0) * (X 3 0) + (X 0 0) * (X 0 0) + (-X 1 0) * (-X 1 0) = X 0 0 * X 0 0 + X 1 0 * X 1 0 + X 2 0 * X 2 0 + X 3 0 * X 3 0 + X 4 0 * X 4 0 + X 5 0 * X 5 0 + X 6 0 * X 6 0 + X 7 0 * X 7 0
    ring
  · change (-X 6 0) * (-X 7 0) + (X 7 0) * (-X 6 0) + (X 4 0) * (X 5 0) + (-X 5 0) * (X 4 0) + (-X 2 0) * (-X 3 0) + (X 3 0) * (-X 2 0) + (X 0 0) * (X 1 0) + (-X 1 0) * (X 0 0) = 0
    ring
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem oct_dot7 (X : Mat 8) (j : Fin 8) :
    ((oct X)ᵀ * oct X) 7 j = if (7 : Fin 8) = j then (Xᵀ*X) 0 0 else 0 := by
  simp only [mul_apply,Fin.sum_univ_eight,transpose_apply]
  fin_cases j
  · change (-X 7 0) * (X 0 0) + (-X 6 0) * (X 1 0) + (X 5 0) * (X 2 0) + (X 4 0) * (X 3 0) + (-X 3 0) * (X 4 0) + (-X 2 0) * (X 5 0) + (X 1 0) * (X 6 0) + (X 0 0) * (X 7 0) = 0
    ring
  · change (-X 7 0) * (-X 1 0) + (-X 6 0) * (X 0 0) + (X 5 0) * (X 3 0) + (X 4 0) * (-X 2 0) + (-X 3 0) * (X 5 0) + (-X 2 0) * (-X 4 0) + (X 1 0) * (-X 7 0) + (X 0 0) * (X 6 0) = 0
    ring
  · change (-X 7 0) * (-X 2 0) + (-X 6 0) * (-X 3 0) + (X 5 0) * (X 0 0) + (X 4 0) * (X 1 0) + (-X 3 0) * (X 6 0) + (-X 2 0) * (X 7 0) + (X 1 0) * (-X 4 0) + (X 0 0) * (-X 5 0) = 0
    ring
  · change (-X 7 0) * (-X 3 0) + (-X 6 0) * (X 2 0) + (X 5 0) * (-X 1 0) + (X 4 0) * (X 0 0) + (-X 3 0) * (X 7 0) + (-X 2 0) * (-X 6 0) + (X 1 0) * (X 5 0) + (X 0 0) * (-X 4 0) = 0
    ring
  · change (-X 7 0) * (-X 4 0) + (-X 6 0) * (-X 5 0) + (X 5 0) * (-X 6 0) + (X 4 0) * (-X 7 0) + (-X 3 0) * (X 0 0) + (-X 2 0) * (X 1 0) + (X 1 0) * (X 2 0) + (X 0 0) * (X 3 0) = 0
    ring
  · change (-X 7 0) * (-X 5 0) + (-X 6 0) * (X 4 0) + (X 5 0) * (-X 7 0) + (X 4 0) * (X 6 0) + (-X 3 0) * (-X 1 0) + (-X 2 0) * (X 0 0) + (X 1 0) * (-X 3 0) + (X 0 0) * (X 2 0) = 0
    ring
  · change (-X 7 0) * (-X 6 0) + (-X 6 0) * (X 7 0) + (X 5 0) * (X 4 0) + (X 4 0) * (-X 5 0) + (-X 3 0) * (-X 2 0) + (-X 2 0) * (X 3 0) + (X 1 0) * (X 0 0) + (X 0 0) * (-X 1 0) = 0
    ring
  · change (-X 7 0) * (-X 7 0) + (-X 6 0) * (-X 6 0) + (X 5 0) * (X 5 0) + (X 4 0) * (X 4 0) + (-X 3 0) * (-X 3 0) + (-X 2 0) * (-X 2 0) + (X 1 0) * (X 1 0) + (X 0 0) * (X 0 0) = X 0 0 * X 0 0 + X 1 0 * X 1 0 + X 2 0 * X 2 0 + X 3 0 * X 3 0 + X 4 0 * X 4 0 + X 5 0 * X 5 0 + X 6 0 * X 6 0 + X 7 0 * X 7 0
    ring

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem oct_orth (X : Mat 8) (h : Xᵀ * X = 1) : (oct X)ᵀ * oct X = 1 := by
  ext i j
  rw [Matrix.one_apply,← show (Xᵀ*X) 0 0 = 1 by rw [h,Matrix.one_apply_eq]]
  fin_cases i
  · exact oct_dot0 X j
  · exact oct_dot1 X j
  · exact oct_dot2 X j
  · exact oct_dot3 X j
  · exact oct_dot4 X j
  · exact oct_dot5 X j
  · exact oct_dot6 X j
  · exact oct_dot7 X j
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator
variable {r : ℕ}

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def block1 (A : Mat r) : Mat (r+1) := Matrix.of (Fin.cases
    (Fin.cases (1 : ℝ) (fun _ => 0))
    (fun i => Fin.cases (0 : ℝ) (fun j => A i j)))

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
@[simp] theorem b00 (A : Mat r) : block1 A 0 0 = 1 := rfl
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
@[simp] theorem b0s (A : Mat r) (j : Fin r) : block1 A 0 j.succ = 0 := rfl
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
@[simp] theorem bs0 (A : Mat r) (i : Fin r) : block1 A i.succ 0 = 0 := rfl
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
@[simp] theorem bss (A : Mat r) (i j : Fin r) : block1 A i.succ j.succ = A i j := rfl

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem block1_inj : Function.Injective (@block1 r) :=
  fun _ _ h => Matrix.ext fun i j => congrArg (fun X : Mat (r+1) => X i.succ j.succ) h

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
@[simp] theorem zero_ne_next (i : Fin r) : (0 : Fin (r+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
@[simp] theorem blk_one : block1 (1 : Mat r) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.one_apply]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem blk_mul (A B : Mat r) : block1 (A*B) = block1 A * block1 B := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [mul_apply,Fin.sum_univ_succ]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem blk_tr (A : Mat r) : (block1 A)ᵀ = block1 Aᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem blk_orth {A : Mat r} (h : Aᵀ * A = 1) : (block1 A)ᵀ * block1 A = 1 := by
  rw [blk_tr,← blk_mul,h,blk_one]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem sm_block {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {f : N → Mat r}
    (hf : ContMDiff I 𝓘(ℝ,Mat r) ∞ f) : ContMDiff I 𝓘(ℝ,Mat (r+1)) ∞ (fun p => block1 (f p)) := by
  apply sm_entries
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact contMDiff_const
  · exact contMDiff_const
  · exact contMDiff_const
  · exact sm_entry hf _ _

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem blk_fix (A : Mat r) :
    block1 A * Matrix.single 0 0 1 = (Matrix.single 0 0 1 : Mat (r+1)) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [mul_single_apply_of_ne]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
abbrev Big := SO.{u} 8 × SO.{u} 7 × SO.{u} 6
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def rotC (g : Big.{u}) := mat g.1
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def rotD (g : Big.{u}) := block1 (mat g.2.1)
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def rotE (g : Big.{u}) := block1 (block1 (mat g.2.2))

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
@[simp] theorem rotC_one : rotC.{u} 1 = 1 := rfl
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
@[simp] theorem rotD_one : rotD.{u} 1 = 1 := blk_one
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
@[simp] theorem rotE_one : rotE.{u} 1 = 1 := by change block1 (block1 (1 : Mat 6)) = 1; rw [blk_one,blk_one]
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rotC_mul (a b : Big.{u}) : rotC (a*b) = rotC a * rotC b := rfl
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rotD_mul (a b : Big.{u}) : rotD (a*b) = rotD a * rotD b := blk_mul _ _
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rotE_mul (a b : Big.{u}) : rotE (a*b) = rotE a * rotE b := by
  change block1 (block1 (mat a.2.2 * mat b.2.2)) = _
  rw [blk_mul,blk_mul]
  rfl
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rotC_orth (g : Big.{u}) : (rotC g)ᵀ * rotC g = 1 := mat_left _
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rotD_orth (g : Big.{u}) : (rotD g)ᵀ * rotD g = 1 := blk_orth (mat_left _)
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rotE_orth (g : Big.{u}) : (rotE g)ᵀ * rotE g = 1 := blk_orth (blk_orth (mat_left _))
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def residual (X : Mat 8) := (oct X)ᵀ * X

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def rotate (g : Big.{u}) (X : Mat 8) : Mat 8 :=
  oct (rotC g * X) * (rotD g * residual X * (rotE g)ᵀ)

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem orth_mul {X Y : Mat 8} (hx : Xᵀ * X = 1) (hy : Yᵀ * Y = 1) :
    (X*Y)ᵀ * (X*Y) = 1 := by
  rw [transpose_mul,mul_assoc,← mul_assoc Xᵀ,hx,one_mul,hy]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem orth_inv {X : Mat 8} (h : Xᵀ * X = 1) : (Xᵀ)ᵀ * Xᵀ = 1 := by
  rw [transpose_transpose,mul_eq_one_comm.mpr h]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem restore {X : Mat 8} (h : Xᵀ * X = 1) : oct X * residual X = X := by
  rw [residual,← mul_assoc,mul_eq_one_comm.mp (oct_orth X h),one_mul]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rotate_one {X : Mat 8} (h : Xᵀ * X = 1) : rotate.{u} 1 X = X := by
  rw [rotate,rotC_one,rotD_one,rotE_one,transpose_one,one_mul,one_mul,mul_one,restore h]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rotate_orth (g : Big.{u}) {X : Mat 8} (h : Xᵀ * X = 1) :
    (rotate g X)ᵀ * rotate g X = 1 :=
  orth_mul (oct_orth _ (orth_mul (rotC_orth _) h))
    (orth_mul (orth_mul (rotD_orth _) (orth_mul (orth_inv (oct_orth _ h)) h))
      (orth_inv (rotE_orth _)))

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rotate_col (g : Big.{u}) {X : Mat 8} (h : Xᵀ * X = 1) :
    rotate g X * P = rotC g * (X*P) := by
  have hd : rotD g * P = P := blk_fix _
  have he : (rotE g)ᵀ * P = P := by unfold rotE; rw [blk_tr]; exact blk_fix _
  have hr : residual X * P = P := by
    rw [residual,mul_assoc,← oct_col X,← mul_assoc,oct_orth X h,one_mul]
  rw [rotate,mul_assoc,mul_assoc _ (rotE g)ᵀ,he,mul_assoc _ (residual X),hr,hd,oct_col,mul_assoc]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rotate_res (g : Big.{u}) {X : Mat 8} (h : Xᵀ * X = 1) :
    residual (rotate g X) = rotD g * residual X * (rotE g)ᵀ := by
  have he : oct (rotate g X) = oct (rotC g * X) := by
    rw [← octP (rotate g X),rotate_col g h,← mul_assoc,octP]
  rw [residual,he,rotate,← mul_assoc,oct_orth _ (orth_mul (rotC_orth g) h),one_mul]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rotate_mul (g k : Big.{u}) {X : Mat 8} (h : Xᵀ * X = 1) :
    rotate (g*k) X = rotate g (rotate k X) := by
  have he : oct (rotC g * rotate k X) = oct (rotC (g*k) * X) := by
    rw [← octP (rotC g * _),mul_assoc,rotate_col k h,← mul_assoc,← mul_assoc,octP,rotC_mul]
  conv_rhs => rw [rotate,he,rotate_res k h]
  conv_lhs => rw [rotate,rotD_mul,rotE_mul,transpose_mul]
  simp only [mul_assoc]

section SmoothRotation
variable {E H : Type} {N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem sm_res {f : N → Mat 8} (hf : ContMDiff I 𝓘(ℝ,Mat 8) ∞ f) :
    ContMDiff I 𝓘(ℝ,Mat 8) ∞ (fun p => residual (f p)) :=
  sm_mul (sm_tr (oct.contMDiff.comp hf)) hf

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem sm_rotation {d n : ℕ} [ChartedSpace (Coordinates d) Big.{u}] [ChartedSpace (Coordinates n) (SO.{u} 8)]
    (hc : ContMDiff (𝓡 d) 𝓘(ℝ,Mat 8) ∞ rotC) (hd : ContMDiff (𝓡 d) 𝓘(ℝ,Mat 8) ∞ rotD)
    (he : ContMDiff (𝓡 d) 𝓘(ℝ,Mat 8) ∞ rotE) (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Mat 8) ∞ (@mat.{u} 8)) :
    ContMDiff ((𝓡 d).prod (𝓡 n)) 𝓘(ℝ,Mat 8) ∞
      (fun p : Big.{u} × SO.{u} 8 => rotate p.1 (mat p.2)) :=
  sm_mul (oct.contMDiff.comp (sm_mul (hc.comp contMDiff_fst) (hf.comp contMDiff_snd)))
    (sm_mul (sm_mul (hd.comp contMDiff_fst) (sm_res (hf.comp contMDiff_snd)))
      (sm_tr (he.comp contMDiff_fst)))
end SmoothRotation
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
instance bigSMul [A : MulAction Big.{u} (SO.{u} 8)] : SMul Big.{u} (SO.{u} 8) := A.toSMul

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem lift_rotation {n d : ℕ} [ChartedSpace (Coordinates d) Big.{u}] [ChartedSpace (Coordinates n) (SO.{u} 8)]
    (hc : ContMDiff (𝓡 d) 𝓘(ℝ,Mat 8) ∞ rotC) (hd : ContMDiff (𝓡 d) 𝓘(ℝ,Mat 8) ∞ rotD)
    (he : ContMDiff (𝓡 d) 𝓘(ℝ,Mat 8) ∞ rotE) (hf : Detect.{u} n 8) :
    ∃ (_ : MulAction Big.{u} (SO.{u} 8)),
      ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 n) ∞ (fun p : Big.{u} × SO.{u} 8 => p.1 • p.2) ∧
      ∀ (g : Big.{u}) (x : SO.{u} 8), mat (g • x) = rotate g (mat x) := by
  let f (p : Big.{u} × SO.{u} 8) := rotate p.1 (mat p.2)
  have h : ContMDiff ((𝓡 d).prod (𝓡 n)) 𝓘(ℝ,Mat 8) ∞ f := sm_rotation hc hd he hf.smooth
  let k (p : Big.{u} × SO.{u} 8) : ULift.{u} (O 8) :=
    ULift.up ⟨f p,(Matrix.mem_orthogonalGroup_iff' _ ℝ).mpr (rotate_orth p.1 (mat_left p.2))⟩
  have hk : Continuous k := continuous_uliftUp.comp (h.continuous.subtype_mk _)
  have h1 : k 1 = 1 := ULift.ext _ _ (Subtype.ext (rotate_one.{u} (mat_left (1 : SO.{u} 8))))
  have hm (p : Big.{u} × SO.{u} 8) : k p ∈ connectedComponent (1 : ULift.{u} (O 8)) :=
    (isPreconnected_range hk).subset_connectedComponent ⟨1,h1⟩ (mem_range_self p)
  let t (g : Big.{u}) (x : SO.{u} 8) : SO.{u} 8 := ⟨k (g,x),hm (g,x)⟩
  let _ : MulAction Big.{u} (SO.{u} 8) := {
    smul := t
    one_smul := fun x => mat_inj (rotate_one.{u} (mat_left x))
    mul_smul := fun g b x => mat_inj (rotate_mul g b (mat_left x)) }
  refine ⟨inferInstance,?_,fun _ _ => rfl⟩
  exact (hf (fun p : Big.{u} × SO.{u} 8 => t p.1 p.2)).mpr h
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def col (i : Fin 8) : Mat 8 := Matrix.single i 0 1
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem cols_one (X : Mat 8) (h : ∀ i, X * col i = col i) : X = 1 := by
  ext i j
  have hh := congrArg (fun A : Mat 8 => A i 0) (h j)
  change (X * (Matrix.single j 0 1 : Mat 8)) i 0 = (Matrix.single j 0 (1:ℝ) : Mat 8) i 0 at hh
  rw [mul_single_apply_same,mul_one] at hh
  rw [hh]
  simp [Matrix.single_apply,Matrix.one_apply,eq_comm]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem blade_col {i j : Fin 8} (h : i ≠ j) : blade i j * col j = col i := by
  simp [blade,col,sub_mul,single_mul_single_of_ne,h]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem blade_P {i j : Fin 8} (hi : i ≠ 0) (hj : j ≠ 0) : blade i j * P = 0 := by
  simp [blade,P,sub_mul,single_mul_single_of_ne,hi,hj]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem rotE_fix (g : Big.{u}) : rotE g * col 1 = col 1 := by
  let A := mat g.2.2
  change block1 (block1 A) * Matrix.single (0 : Fin 7).succ 0 1 = Matrix.single (0 : Fin 7).succ 0 1
  ext i j
  by_cases hj : j = 0
  · subst j
    rw [mul_single_apply_same,mul_one]
    cases i using Fin.cases
    · rw [b0s,Matrix.single_apply,if_neg (fun h => (Fin.succ_ne_zero _) h.1)]
    · rename_i i
      rw [bss,Matrix.single_apply]
      cases i using Fin.cases
      · rw [b00,if_pos ⟨rfl,rfl⟩]
      · rw [bs0,if_neg (fun h => zero_ne_next _ (Fin.succ_inj.mp h.1))]
  · simp [mul_single_apply_of_ne,hj,Ne.symm hj]

section Kernel
variable {n : ℕ} [ChartedSpace (Coordinates n) (SO.{u} 8)] [LieGroup (𝓡 n) ∞ (SO.{u} 8)]
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Mat 8) ∞ (@mat.{u} 8)) (hd : num 8 = n)

include hf in
omit [LieGroup (𝓡 n) ∞ (SO.{u} 8)] in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem dres {x : Coordinates n} (hx : diff (@mat.{u} 8) 1 x * P = 0) :
    diff (fun q : SO.{u} 8 => residual (mat q)) 1 x = diff (@mat.{u} 8) 1 x := by
  have hz : oct (diff (@mat.{u} 8) 1 x) = 0 := by rw [← octP, hx,map_zero]
  unfold residual
  erw [dmul (sm_tr (oct.contMDiff.comp hf)) hf,dtr (oct.contMDiff.comp hf),
    show diff (oct ∘ (@mat.{u} 8)) 1 x = oct (diff (@mat.{u} 8) 1 x) from diff_linear oct hf 1 x,
    hz,Function.comp_apply,mat_one,oct_one,transpose_one,transpose_zero,zero_mul,one_mul,add_zero]

include hf hd in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem trivial_kernel (g : Big.{u}) (h : ∀ q : SO.{u} 8, rotate g (mat q) = mat q) : g = 1 := by
  have h1 (q : SO.{u} 8) : rotC g * (mat q * P) = mat q * P := by
    rw [← rotate_col g (mat_left q),h]
  have h2 (q : SO.{u} 8) : rotD g * residual (mat q) * (rotE g)ᵀ = residual (mat q) := by
    rw [← rotate_res g (mat_left q),h]
  have hC : rotC g = 1 := by
    apply cols_one
    intro i
    by_cases hi : i = 0
    · subst i
      have hh := h1 1
      rw [mat_one,one_mul] at hh
      exact hh
    obtain ⟨x,hx⟩ := infinitesimal_surj hf hd (blade_skew i 0)
    have hh := dmul (contMDiff_const (c := rotC g)) (sm_mul hf (contMDiff_const (c := P))) 1 x
    rw [show (fun q : SO.{u} 8 => rotC g * (mat q * P)) = (fun q => mat q * P) from funext h1,
      dmul hf (contMDiff_const (c := P)),dconst,dconst,hx,mul_zero,zero_add,zero_mul,add_zero] at hh
    change blade i 0 * col 0 = rotC g * (blade i 0 * col 0) at hh
    rwa [blade_col hi,eq_comm] at hh
  have hDE : rotD g = rotE g := by
    have hh := h2 1
    simp only [mat_one,residual,oct_one,transpose_one,mul_one] at hh
    calc
      _ = rotD g * (rotE g)ᵀ * rotE g := by rw [mul_assoc,rotE_orth,mul_one]
      _ = _ := by rw [hh,one_mul]
  have hD : rotD g = 1 := by
    have he (q : SO.{u} 8) : rotD g * residual (mat q) = residual (mat q) * rotD g := by
      calc
        _ = rotD g * residual (mat q) * (rotE g)ᵀ * rotE g := by
          rw [mul_assoc _ (rotE g)ᵀ,rotE_orth,mul_one]
        _ = _ := by rw [h2,hDE]
    apply cols_one
    intro i
    by_cases hi : i = 0
    · subst i; exact blk_fix _
    by_cases hi' : i = 1
    · subst i; rw [hDE]; exact rotE_fix g
    obtain ⟨x,hx⟩ := infinitesimal_surj hf hd (blade_skew i 1)
    have hz := dres hf (x := x) (by rw [hx]; exact blade_P hi one_ne_zero)
    have hh := dmul (contMDiff_const (c := rotD g)) (sm_res hf) 1 x
    rw [show (fun q : SO.{u} 8 => rotD g * residual (mat q)) = fun q => residual (mat q) * rotD g from funext he,
      dmul (sm_res hf) (contMDiff_const (c := rotD g)),dconst,hz,hx,mul_zero,zero_add,
      zero_mul,add_zero] at hh
    rw [← blade_col hi',← mul_assoc,← hh,mul_assoc,show rotD g * col 1 = col 1 by
      rw [hDE,rotE_fix]]
  rw [hD] at hDE
  apply Prod.ext
  · exact mat_inj hC
  apply Prod.ext
  · exact mat_inj (block1_inj (hD.trans blk_one.symm))
  · have he : rotE g = rotE.{u} 1 := hDE.symm.trans rotE_one.symm
    exact mat_inj (block1_inj (block1_inj he))

include hf hd in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem faithful_rotate [MulAction Big.{u} (SO.{u} 8)] (h : ∀ g : Big.{u}, ∀ x : SO.{u} 8, mat (g • x) = rotate g (mat x)) :
    FaithfulSMul Big.{u} (SO.{u} 8) := by
  constructor
  intro a b he
  apply inv_mul_eq_one.mp
  apply trivial_kernel hf hd
  intro x
  rw [← h,mul_smul,← he x,inv_smul_smul]
end Kernel
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
abbrev Space := Mat 8 × Mat 8

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def factorForm : bil Space :=
  pullB (frobL 8) (ContinuousLinearMap.fst ℝ _ _) +
  pullB (frobL 8) (ContinuousLinearMap.snd ℝ _ _)

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem factor_eval (x y : Space) : factorForm x y = frob x.1 y.1 + frob x.2 y.2 := rfl

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem factor_sym (x y : Space) : factorForm x y = factorForm y x := by
  rw [factor_eval,factor_eval,fsymm x.1,fsymm x.2]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem factor_pos (x : Space) (h : x ≠ 0) : 0 < factorForm x x := by
  rw [factor_eval]
  have hn (A : Mat 8) : 0 ≤ frob A A := by
    by_cases ha : A = 0
    · simp [ha,frob]
    exact (fpos ha).le
  by_cases h1 : x.1 = 0
  · exact add_pos_of_nonneg_of_pos (hn _) (fpos (fun h2 => h (Prod.ext h1 h2)))
  exact add_pos_of_pos_of_nonneg (fpos h1) (hn _)

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def pack (p : SO.{u} 8) : Space := (mat p * P,residual (mat p))
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def unpack (x : Space) := oct x.1 * x.2

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem unpack_pack (p : SO.{u} 8) : unpack (pack p) = mat p := by
  change oct (mat p * P) * residual (mat p) = _
  rw [octP,restore (mat_left p)]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def transL (g : Big.{u}) : Space →L[ℝ] Space :=
  let L := ContinuousLinearMap.mul ℝ (Mat 8)
  ((L (rotC g)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((L.flip (rotE g)ᵀ).comp ((L (rotD g)).comp (ContinuousLinearMap.snd ℝ _ _)))

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem trans_inner (g : Big.{u}) (x y : Space) : factorForm (transL g x) (transL g y) = factorForm x y := by
  change frob (rotC g * x.1) (rotC g * y.1) +
    frob (rotD g * x.2 * (rotE g)ᵀ) (rotD g * y.2 * (rotE g)ᵀ) = _
  rw [fleft (rotC_orth g),fright (Q := (rotE g)ᵀ) (by rw [transpose_transpose,rotE_orth]),
    fleft (rotD_orth g),factor_eval]

-- 将正交矩阵分解成第一列和固定第一个基向量的剩余旋转，拉回两个 Frobenius 度量之和。
section Packed
variable {n : ℕ} [ChartedSpace (Coordinates n) (SO.{u} 8)] [LieGroup (𝓡 n) ∞ (SO.{u} 8)]
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Mat 8) ∞ (@mat.{u} 8))
include hf

omit [LieGroup (𝓡 n) ∞ (SO.{u} 8)] in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem smooth_pack : ContMDiff (𝓡 n) 𝓘(ℝ,Space) ∞ pack :=
  (contMDiff_prod_module_iff pack).mpr ⟨sm_mul hf contMDiff_const,sm_res hf⟩

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem pack_inj (p : SO.{u} 8) : Function.Injective (diff (d := n) pack p) := by
  have hu : ContMDiff 𝓘(ℝ,Space) 𝓘(ℝ,Mat 8) ∞ unpack :=
    sm_mul (oct.contMDiff.comp (ContinuousLinearMap.fst ℝ (Mat 8) (Mat 8)).contMDiff)
      (ContinuousLinearMap.snd ℝ (Mat 8) (Mat 8)).contMDiff
  have h := mfderiv_comp p (hu.mdifferentiableAt (by simp))
    ((smooth_pack hf).mdifferentiableAt (by simp))
  rw [mfderiv_congr (show unpack ∘ pack = @mat.{u} 8 from funext unpack_pack)] at h
  intro v w hv
  apply mat_injective hf p
  unfold diff
  rw [h]
  exact congrArg (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Mat 8) unpack (pack p)) hv

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
def productMetric (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Mat 8) ∞ (@mat.{u} 8)) : SmoothMetric n (SO.{u} 8) :=
  inducedMetric factorForm factor_sym factor_pos (smooth_pack hf) (pack_inj hf)

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem product_isometry [MulAction Big.{u} (SO.{u} 8)]
    (hr : ∀ g : Big.{u}, ∀ x : SO.{u} 8, mat (g • x) = rotate g (mat x))
    (g : Big.{u}) (hs : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun p : SO.{u} 8 => g • p)) :
    IsScaledPullback (productMetric hf) (productMetric hf) (fun p : SO.{u} 8 => g • p) 1 := by
  have he : (fun p : SO.{u} 8 => pack (g • p)) = fun p => transL g (pack p) := by
    funext p
    apply Prod.ext
    · change mat (g • p) * P = rotC g * (mat p * P)
      rw [hr,rotate_col g (mat_left p)]
    · change residual (mat (g • p)) = rotD g * residual (mat p) * (rotE g)ᵀ
      rw [hr,rotate_res g (mat_left p)]
  intro p v w
  dsimp only
  let D := mfderiv (𝓡 n) (𝓡 n) (fun p : SO.{u} 8 => g • p) p
  have h (z : Coordinates n) : diff (d := n) pack (g • p) (D z) = transL g (diff pack p z) := by
    have ht := mfderiv_comp p ((smooth_pack hf).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
    have hd : diff (d := n) (fun q : SO.{u} 8 => pack (g • q)) p z = diff (d := n) pack (g • p) (D z) :=
      DFunLike.congr_fun ht z
    rw [← hd,he,diff_linear _ (smooth_pack hf)]
  rw [one_mul]
  have ht (x y : Coordinates n) :
      factorForm (diff (d := n) pack p x) (diff (d := n) pack p y) =
      factorForm (diff (d := n) pack (g • p) (D x)) (diff (d := n) pack (g • p) (D y)) := by
    rw [h x,h y,trans_inner]
  exact ht v w
end Packed
end Rot
namespace Rot
open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem num6 : num 6 = 15 := by decide

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem admits_big [ChartedSpace (Coordinates 28) (SO.{u} 8)] [LieGroup (𝓡 28) ∞ (SO.{u} 8)]
    (hf : Detect.{u} 28 8) : AdmitsIsometryAction.{u,u} (productMetric hf.smooth) 64 := by
  obtain ⟨c₇,l₇,h₇⟩ := rot_atlas.{u} num7
  obtain ⟨c₆,l₆,h₆⟩ := rot_atlas.{u} num6
  obtain ⟨c₇₆,l₇₆,h₁,h₂⟩ := prod_lie (a := 21) (b := 15) (SO.{u} 7) (SO.{u} 6)
  obtain ⟨cb,lb,h₀,h₁₂⟩ := prod_lie (a := 28) (b := 36) (SO.{u} 8) (SO.{u} 7 × SO.{u} 6)
  have hc : ContMDiff (𝓡 64) 𝓘(ℝ,Mat 8) ∞ rotC := hf.smooth.comp h₀
  have hd : ContMDiff (𝓡 64) 𝓘(ℝ,Mat 8) ∞ rotD := sm_block (h₇.smooth.comp (h₁.comp h₁₂))
  have he : ContMDiff (𝓡 64) 𝓘(ℝ,Mat 8) ∞ rotE := sm_block (sm_block (h₆.smooth.comp (h₂.comp h₁₂)))
  obtain ⟨act,hs,hr⟩ := lift_rotation hc hd he hf
  refine ⟨Big.{u},inferInstance,inferInstance,inferInstance,inferInstance,cb,inferInstance,lb,act,
    faithful_rotate hf.smooth num8 hr,hs,?_⟩
  intro a
  exact product_isometry hf.smooth hr a (hs.comp (contMDiff_const.prodMk contMDiff_id))

end Rot
end Symmetry
end
open Symmetry Symmetry.Rot
universe w
-- 标准度量满足对称性与局部不可分性。另一个度量允许 64 维忠实等距作用，而流形维数仅为 28。
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 512 in
theorem counterexample_rot : ¬ (type_of% @OMA.S_mo_433914.main.{w}) := by
  obtain ⟨ch,lie,h⟩ := rot_atlas.{w} num8
  obtain ⟨x,y,z,hxy,hyz,hzx,hp⟩ := cart_period h.smooth num8 0 1 2
    (by decide) (by decide) (by decide)
  exact disprove_group (cart_alt h.smooth) (cart_cocycle h.smooth) hxy hyz hzx hp
    (standard h.smooth) (standard_sym h.smooth) (no_local h.smooth num8) (by decide)
    (e := 64) (by decide) (productMetric h.smooth) (admits_big h)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433914.main) := counterexample_rot
