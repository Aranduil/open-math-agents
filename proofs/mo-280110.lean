import OMAStatements.S_mo_280110
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Perfect
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.UnitInterval

open MeasureTheory Set
open scoped ENNReal Topology
open OMA.S_mo_280110

/-!
由局部四点比较推出全局中点比较，取双曲模型的尺度为 k。
对边界的任一开闭子集，最近点与距离给出柱面上的坐标，法向估计控制其逆映射。
再对这些选择取紧性极限，得到单个连通分支的面积估计。

几何部分归结到 Sector.IntervalLink。用测地线的初始夹角构造紧致方向空间，
在其中证明最长弧至多有一条互补弧。区间情形用绕数和距离球面上的切点刻画边界，
圆周情形则把坐标带拼成平面邻域。
-/

namespace BoundaryEstimate

variable {X : Type} [MetricSpace X]

theorem closed_boundary : IsClosed (surfaceBoundary X) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨U, V, hU, hxu, hV, e⟩ := not_not.mp (show ¬ x ∈ surfaceBoundary X from hx)
  exact ⟨U, fun y hy h => h ⟨U, V, hU, hy, hV, e⟩, hU, hxu⟩

theorem uniform_pos {Z : Type*} [TopologicalSpace Z] {s : Set Z} (hs : IsCompact s)
    (P : Z → ℝ → Prop) (hm : ∀ z, Antitone (P z))
    (hl : ∀ z ∈ s, ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 z, P y c) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ s, P z c := by
  refine hs.induction_on (p := fun t => ∃ c : ℝ, 0 < c ∧ ∀ z ∈ t, P z c)
    ⟨1, zero_lt_one, by simp⟩ ?_ ?_ ?_
  · rintro t u h ⟨c, hc, hu⟩
    exact ⟨c, hc, fun z hz => hu z (h hz)⟩
  · rintro t u ⟨a, ha, ht⟩ ⟨b, hb, hu⟩
    refine ⟨min a b, lt_min ha hb, ?_⟩
    rintro z (hz | hz)
    · exact hm z (min_le_left _ _) (ht z hz)
    · exact hm z (min_le_right _ _) (hu z hz)
  · intro z hz
    obtain ⟨c, hc, h⟩ := hl z hz
    exact ⟨{y | P y c}, mem_nhdsWithin_of_mem_nhds h, c, hc, fun _ hy => hy⟩

open Real

def MidpointComparison (k : ℝ) (X : Type) [MetricSpace X] : Prop :=
  ∀ o x m : X, dist o m = dist o x / 2 → dist m x = dist o x / 2 →
    ∀ y : X, cosh (k * dist o y) + cosh (k * dist x y) ≤
      2 * cosh (k * dist o m) * cosh (k * dist m y)

private theorem double_cosh (x : ℝ) : cosh (2*x) = 2 * cosh x ^ 2 - 1 := by
  rw [cosh_two_mul, sinh_sq]
  ring

private theorem sinh_bound {x : ℝ} (_hx : 0 ≤ x) : sinh x ≤ x * exp x := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-x-x)) (exp_pos x).le
  rw [← exp_add, show x + (-x-x) = -x by ring] at h
  linarith [cosh_sub_sinh x, cosh_add_sinh x]

private theorem radial_pair {k D a b u v : ℝ} (hk : 0 < k) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hvD : v ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) (haD : a ≤ D) (hbD : b ≤ D)
    (h : cosh (k * u) - 1 ≤
      4 * cosh (k*a) * cosh (k*b) * (cosh (k*v) - 1)) :
    u ≤ 2 * cosh (k*D) * exp (k*D) * v := by
  have hid (x : ℝ) : cosh x - 1 = 2 * sinh (x/2) ^ 2 := by
    have hh := cosh_two_mul (x/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), cosh_sq] at hh
    linarith
  rw [hid, hid] at h
  have hcosh {x : ℝ} (h0 : 0 ≤ x) (hl : x ≤ D) : cosh (k*x) ≤ cosh (k*D) :=
    cosh_strictMonoOn.monotoneOn (mul_nonneg hk.le h0)
      (mul_nonneg hk.le (h0.trans hl)) (mul_le_mul_of_nonneg_left hl hk.le)
  have ha' := hcosh ha haD
  have hb' := hcosh hb hbD
  have hstep : sinh (k*u/2) ≤ 2 * cosh (k*D) * sinh (k*v/2) := by
    have hs := sinh_nonneg_iff.mpr (by positivity : 0 ≤ k*v/2)
    have hc := cosh_pos (k*D)
    apply le_of_sq_le_sq _ (by positivity)
    have hl : cosh (k*a) * cosh (k*b) ≤ cosh (k*D) * cosh (k*D) :=
      mul_le_mul ha' hb' (cosh_pos _).le hc.le
    linarith only [h, mul_le_mul_of_nonneg_right hl (sq_nonneg (sinh (k*v/2)))]
  have hku := self_le_sinh_iff.mpr (by positivity : 0 ≤ k*u/2)
  have hkv : sinh (k*v/2) ≤ k*v/2 * exp (k*D) := by
    apply (sinh_bound (by positivity : 0 ≤ k*v/2)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (by nlinarith)
  apply le_of_mul_le_mul_left _ hk
  linarith only [hku, hstep, mul_le_mul_of_nonneg_left hkv (cosh_pos (k*D)).le]

theorem midpoint_map {D k : ℝ} (hk : 0 < k) (hg : geodesicSpace X)
    (hd : ∀ x y : X, dist x y ≤ D) (hm : MidpointComparison k X) (o : X) :
    ∃ f : X → X, (∀ x, dist o (f x) = dist o x / 2) ∧
      ∀ x y, dist x y ≤ 2 * cosh (k*D) * exp (k*D) * dist (f x) (f y) := by
  have mid (x : X) : ∃ m, dist o m = dist o x / 2 ∧ dist m x = dist o x / 2 := by
    obtain ⟨γ, ho, hx, hi⟩ := hg o x
    have hp : 0 ≤ dist o x := dist_nonneg
    have ht : dist o x / 2 ∈ Icc 0 (dist o x) := ⟨by linarith, by linarith⟩
    refine ⟨γ (dist o x / 2), ?_, ?_⟩
    · have h := hi 0 ⟨le_rfl, hp⟩ _ ht
      rwa [ho, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
    · have h := hi _ ht _ ⟨hp, le_rfl⟩
      rw [hx, abs_of_nonpos (sub_nonpos.mpr ht.2)] at h
      linarith
  choose f hf hf' using mid
  refine ⟨f, hf, ?_⟩
  intro x y
  apply radial_pair hk dist_nonneg dist_nonneg (hd _ _) dist_nonneg dist_nonneg
    (hd o (f x)) (hd o (f y))
  have h₁ := hm o x _ (hf x) (hf' x) y
  have h₂ := hm o y _ (hf y) (hf' y) (f x)
  rw [dist_comm y, dist_comm (f y)] at h₂
  have hy : cosh (k * dist o y) = 2 * cosh (k * dist o (f y)) ^ 2 - 1 := by
    rw [← double_cosh, hf]
    congr 1
    ring
  rw [hy] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (cosh_pos (k * dist o (f x))).le,
    sq_nonneg (cosh (k * dist o (f x)) - cosh (k * dist o (f y)))]

end BoundaryEstimate

namespace BoundaryEstimate
open Metric Filter Real

variable {X : Type} [MetricSpace X]

private theorem cylinder_cover {D K : ℝ} (hD : 0 < D) (hK : 0 < K)
    (f : X → X) (t : X → ℝ) (ht : ∀ x, t x ∈ Icc 0 D)
    (hsep : ∀ x y r, 0 ≤ r → r ≤ D → dist (f x) (f y) ≤ r →
      |t x - t y| ≤ r → dist x y ≤ K * r)
    (μ : OuterMeasure X) {r : ℝ} (hr : 0 < r) (hrD : r ≤ D)
    (hm : ∀ U : Set X, ediam U ≤ ENNReal.ofReal (K*r) → μ U ≤ ediam U ^ (2:ℕ))
    (V : Set X) (hV : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ r) :
    μ (f ⁻¹' V) ≤ ENNReal.ofReal (2 * D * K^2 * r) := by
  let N : ℕ := ⌊D / r⌋₊ + 1
  let U : ℕ → Set X := fun i => {x | f x ∈ V ∧ t x ∈ Icc (i*r) ((i+1)*r)}
  have hcov : f ⁻¹' V ⊆ ⋃ i ∈ Finset.range N, U i := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨⌊t x / r⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), hx, ?_, ?_⟩
    · exact Nat.floor_mono (div_le_div_of_nonneg_right (ht x).2 hr.le)
    · exact (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (ht x).1 hr.le))
    · exact ((div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (t x / r))).le
  have hU (i : ℕ) : μ (U i) ≤ ENNReal.ofReal ((K*r)^2) := by
    have he : ediam (U i) ≤ ENNReal.ofReal (K*r) := by
      apply ediam_le_of_forall_dist_le
      rintro x ⟨hx, hxl, hxr⟩ y ⟨hy, hyl, hyr⟩
      exact hsep x y r hr.le hrD (hV _ hx _ hy) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [ENNReal.ofReal_pow (mul_nonneg hK.le hr.le)]
    exact (hm _ he).trans (pow_le_pow_left' he 2)
  have hN : (N : ℝ) * r ≤ 2 * D := by
    unfold N
    push_cast
    linarith [(le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hD.le hr.le))]
  calc
    μ (f ⁻¹' V) ≤ μ (⋃ i ∈ Finset.range N, U i) := measure_mono hcov
    _ ≤ ∑ i ∈ Finset.range N, μ (U i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, ENNReal.ofReal ((K*r)^2) :=
      Finset.sum_le_sum (fun i _ => hU i)
    _ = ENNReal.ofReal ((N:ℝ) * (K*r)^2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      linarith only [mul_le_mul_of_nonneg_right hN (mul_nonneg (sq_nonneg K) hr.le)])
end BoundaryEstimate


namespace BoundaryEstimate
open Metric Filter Real
variable {X : Type} [MetricSpace X]

theorem cylinder_area {D K : ℝ} (hD : 0 < D) (hK : 0 < K)
    {S : Set X} (f : X → X) (hf : ∀ x, f x ∈ S)
    (t : X → ℝ) (ht : ∀ x, t x ∈ Icc 0 D)
    (hsep : ∀ x y r, 0 ≤ r → r ≤ D → dist (f x) (f y) ≤ r →
      |t x - t y| ≤ r → dist x y ≤ K * r) :
    area X ≤ ENNReal.ofReal (π / 4 * (2 * D * K^2)) * length S := by
  borelize X
  have hC : 0 < 2 * D * K^2 := by positivity
  rw [area, ENNReal.ofReal_mul (by positivity : 0 ≤ π / 4), mul_assoc]
  apply mul_le_mul_right
  rw [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric,
    OuterMeasure.mkMetric, OuterMeasure.mkMetric']
  simp only [OuterMeasure.iSup_apply]
  refine iSup₂_le fun ε hε => ?_
  let μ : OuterMeasure X := OuterMeasure.mkMetric'.pre (fun U => ediam U ^ (2:ℝ)) ε
  obtain ⟨b, _, hb, hbε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  let a := min D (b / K)
  have ha : 0 < a := lt_min hD (div_pos (ENNReal.ofReal_pos.mp hb) hK)
  have hpre (V : Set X) (hV : ediam V ≤ ENNReal.ofReal (a/2)) :
      μ (f ⁻¹' V) ≤ ENNReal.ofReal (2 * D * K^2) * ediam V := by
    have hv := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
    have hd : diam V ≤ a / 2 :=
      (ENNReal.le_ofReal_iff_toReal_le hv (by positivity)).mp hV
    conv_rhs => rw [← ENNReal.ofReal_toReal hv, ← ENNReal.ofReal_mul hC.le]
    change μ (f ⁻¹' V) ≤ ENNReal.ofReal (2 * D * K^2 * diam V)
    apply ge_of_tendsto (f := fun r : ℝ => ENNReal.ofReal (2 * D * K^2 * r))
      (x := 𝓝[>] (diam V))
      (ENNReal.tendsto_ofReal (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show diam V < a by linarith))] with r hr hra
    change diam V < r at hr
    obtain ⟨hrD, hrb⟩ := lt_min_iff.mp (show r < min D (b / K) from hra)
    apply cylinder_cover hD hK f t ht hsep μ (diam_nonneg.trans_lt hr) hrD.le _ V
    · intro x hx y hy
      exact (dist_le_diam_of_mem' hv hx hy).trans hr.le
    · intro U hu
      have hε' : ediam U ≤ ε :=
        hu.trans ((ENNReal.ofReal_le_ofReal ((lt_div_iff₀' hK).mp hrb).le).trans hbε.le)
      rw [← ENNReal.rpow_two]
      exact OuterMeasure.mkMetric'.pre_le (m := fun U : Set X => ediam U ^ (2:ℝ)) hε'
  let C := ENNReal.ofReal (2 * D * K^2)
  have hC₀ : C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  have hC₁ : C ≠ ∞ := ENNReal.ofReal_ne_top
  rw [length, Measure.hausdorffMeasure_apply]
  apply le_trans _ (mul_le_mul_right (le_iSup₂_of_le (ENNReal.ofReal (a/2))
    (ENNReal.ofReal_pos.mpr (half_pos ha)) le_rfl) C)
  rw [ENNReal.mul_iInf_of_ne hC₀ hC₁]
  refine le_iInf fun U => ?_
  rw [ENNReal.mul_iInf_of_ne hC₀ hC₁]
  refine le_iInf fun hU => ?_
  rw [ENNReal.mul_iInf_of_ne hC₀ hC₁]
  refine le_iInf fun hdiam => ?_
  rw [← ENNReal.tsum_mul_left]
  have hcov : (univ : Set X) ⊆ ⋃ i, f ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hU (hf x))
    exact mem_iUnion.mpr ⟨i, hi⟩
  refine (measure_mono (μ := μ) hcov).trans ((measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum fun i => ?_))
  rcases (U i).eq_empty_or_nonempty with hi | hi
  · simp [hi]
  · simpa [hi] using hpre (U i) (hdiam i)

end BoundaryEstimate


namespace BoundaryEstimate.Globalization

open Real Metric
variable {X : Type} [MetricSpace X]

noncomputable def c (k t : ℝ) := cosh (k*t)

private theorem c_both (k t r : ℝ) :
    c k (t-r) + c k (t+r) = 2 * c k r * c k t := by
  unfold c
  rw [mul_sub, mul_add, cosh_sub, cosh_add]
  ring

private theorem cm {k : ℝ} (hk : 0 < k) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    c k s ≤ c k t :=
  cosh_strictMonoOn.monotoneOn (mul_nonneg hk.le hs) (mul_nonneg hk.le (hs.trans h))
    (mul_le_mul_of_nonneg_left h hk.le)

private theorem clt {k : ℝ} (hk : 0 < k) {s t : ℝ} (hs : 0 ≤ s) (h : s < t) :
    c k s < c k t :=
  cosh_strictMonoOn (mul_nonneg hk.le hs) (mul_nonneg hk.le (hs.trans h.le))
    (mul_lt_mul_of_pos_left h hk)

private theorem c_drop {k h T : ℝ} (hk : 0 < k) (hh : 0 < h) (ht : 2*h ≤ T) :
    c k h * c k (T-h) + sinh (k*h)^2 ≤ c k T := by
  have h₁ : sinh (k*h) ≤ sinh (k*(T-h)) :=
    sinh_strictMono.monotone (mul_le_mul_of_nonneg_left (by linarith) hk.le)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sinh_nonneg_iff.mpr (mul_pos hk hh).le)
  have h₃ := cosh_add (k*h) (k*(T-h))
  rw [show k*h + k*(T-h) = k*T by ring] at h₃
  unfold c
  linarith only [h₂,h₃]

/-- Minimum principle for a hyperbolic midpoint inequality on an interval. -/
private theorem min_principle {F : ℝ → ℝ} {k h b : ℝ}
    (hk : 0 < k) (hh : 0 < h) (hb : 0 ≤ b)
    (hF : ContinuousOn F (Icc 0 b)) (h₀ : F 0 = 0) (hb' : F b ≤ 0)
    (hc : ∀ t r : ℝ, 0 ≤ t-r → t+r ≤ b → 0 < r → r ≤ h →
      F (t-r) + F (t+r) ≤ 2 * c k r * F t) :
    ∀ t ∈ Icc 0 b, F b ≤ F t := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb) hF
  intro t ht
  have hxt : F x ≤ F t := hmin ht
  by_contra! hbad
  have hx₀ : 0 < x := hx.1.lt_of_ne (by rintro rfl; linarith)
  have hxb : x < b := hx.2.lt_of_ne (by rintro rfl; linarith)
  let r := min h (min x (b-x))
  have hr : 0 < r := lt_min hh (lt_min hx₀ (sub_pos.mpr hxb))
  obtain ⟨hrh, hrx, hrb⟩ := (show r ≤ h ∧ r ≤ x ∧ r ≤ b - x by
    simp only [← le_min_iff]; exact le_rfl)
  have hm : F x ≤ F (x-r) := hmin (show x-r ∈ Icc 0 b from ⟨by linarith, by linarith⟩)
  have hp : F x ≤ F (x+r) := hmin (show x+r ∈ Icc 0 b from ⟨by linarith, by linarith⟩)
  have hs : 1 < c k r := one_lt_cosh.mpr (mul_pos hk hr).ne'
  have hn := mul_lt_mul_of_neg_right hs (show F x < 0 by linarith)
  linarith [hc x r (by linarith) (by linarith) hr hrh]

noncomputable def err (k : ℝ) (x y m p : X) :=
  c k (dist x p) + c k (dist y p) - 2 * c k (dist x m) * c k (dist m p)

def Good (k h B : ℝ) (X : Type) [MetricSpace X] : Prop :=
  ∀ x y m p : X, dist x m = dist y m → dist x y = 2 * dist x m →
    dist x m ≤ h → c k (dist m p) ≤ B → err k x y m p ≤ 0

private theorem least_bad [CompactSpace X] {k h B e : ℝ} (hk : 0 < k) {x y m p : X}
    (h₁ : dist x m = dist y m) (h₂ : dist x y = 2 * dist x m)
    (hu : dist x m ≤ h) (hB : c k (dist m p) ≤ B) (he : e ≤ err k x y m p) :
    ∃ a b w q : X, dist a w = dist b w ∧ dist a b = 2 * dist a w ∧
      dist a w ≤ h ∧ c k (dist w q) ≤ B ∧ e ≤ err k a b w q ∧
      ∀ i j l z : X, dist i l = dist j l → dist i j = 2 * dist i l →
        dist i l ≤ h → dist l z < dist w q → err k i j l z < e := by
  let S : Set (X × X × X × X) := {v |
    dist v.1 v.2.2.1 = dist v.2.1 v.2.2.1 ∧ dist v.1 v.2.1 = 2 * dist v.1 v.2.2.1 ∧
    dist v.1 v.2.2.1 ≤ h ∧ c k (dist v.2.2.1 v.2.2.2) ≤ B ∧
    e ≤ err k v.1 v.2.1 v.2.2.1 v.2.2.2}
  have hclosed : IsClosed S := by
    simp only [S, err, c, Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨⟨a,b,w,q⟩, ⟨ha,hb,hw,hq,he'⟩, hmin⟩ := hclosed.isCompact.exists_isMinOn
    (f := fun v => dist v.2.2.1 v.2.2.2) ⟨(x,y,m,p), h₁, h₂, hu, hB, he⟩ (by fun_prop)
  refine ⟨a,b,w,q,ha,hb,hw,hq,he',?_⟩
  intro i j l z h₃ h₄ hl hz
  by_contra! hbad
  apply hz.not_ge
  apply hmin (show (i,j,l,z) ∈ S from ⟨h₃,h₄,hl,?_,hbad⟩)
  exact (cm hk dist_nonneg hz.le).trans hq

end BoundaryEstimate.Globalization


namespace BoundaryEstimate.Globalization
open Real Metric
variable {X : Type} [MetricSpace X]

private theorem bridge {F : ℝ → ℝ} {k h T : ℝ}
    (hk : 0 < k) (hh : 0 < h) (hT : 3*h ≤ T)
    (hF : ContinuousOn F (Icc 0 T)) (h₀ : F 0 = 0)
    (h₂ : F (T-2*h) ≤ 0)
    (hc : ∀ t r : ℝ, 0 ≤ t-r → t+r ≤ T → t ≤ T-2*h → 0 < r → r ≤ h →
      F (t-r) + F (t+r) ≤ 2 * c k r * F t) :
    2 * c k h * F (T-h) ≤ F (T-2*h) := by
  have h₃ : F (T-2*h) ≤ F (T-2*h-h) := by
    apply min_principle hk hh (by linarith) (hF.mono (Icc_subset_Icc_right (by linarith)))
      h₀ h₂ (fun t r hl hu hr => hc t r hl (by linarith) (by linarith) hr)
    exact ⟨by linarith, by linarith⟩
  have h₁ := hc (T-2*h) h (by linarith) (by linarith) le_rfl hh le_rfl
  rw [show T-2*h+h = T-h by ring] at h₁
  have hc₁ : 1 ≤ c k h := one_le_cosh _
  have hx : F (T-h) ≤ F (T-2*h) := by
    linarith only [h₁, h₃, mul_le_mul_of_nonpos_right hc₁ h₂]
  linarith only [hx, h₂, mul_le_mul_of_nonpos_right hc₁ (hx.trans h₂)]

private theorem roll {k h B T : ℝ} (hk : 0 < k) (hh : 0 < h) (hT : 3*h ≤ T)
    (hg : Good k h B X) (hb : c k (T-h) ≤ B)
    {x y m : X} (hxy : dist x m = dist y m) (hxy' : dist x y = 2 * dist x m)
    (hx : dist x m ≤ h) {γ : ℝ → X} (h0 : γ 0 = m)
    (hγ : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (γ s) (γ t) = |s-t|) :
    err k x y m (γ T) ≤
      err k (γ (T-2*h)) (γ T) (γ (T-h)) x + err k (γ (T-2*h)) (γ T) (γ (T-h)) y := by
  have hm (t : ℝ) (ht : t ∈ Icc 0 T) : dist m (γ t) = t := by
    rw [← h0, hγ 0 ⟨le_rfl, by linarith⟩ _ ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  let F := fun t => c k (dist x (γ t)) + c k (dist y (γ t)) - 2 * c k (dist x m) * c k t
  have hcont : ContinuousOn γ (Icc 0 T) := by
    apply LipschitzOnWith.continuousOn (K := 1)
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simp [hγ _ hs _ ht, Real.dist_eq]
  have hc : ContinuousOn F (Icc 0 T) := by unfold F c; fun_prop
  have hf₀ : F 0 = 0 := by
    simp only [F,h0,← hxy,c,mul_zero,cosh_zero]
    ring
  have hf₂ : F (T-2*h) ≤ 0 := by
    have he := hg x y m (γ (T-2*h)) hxy hxy' hx
      (by rw [hm _ ⟨by linarith, by linarith⟩]
          exact (cm hk (by linarith) (by linarith)).trans hb)
    unfold err at he
    rw [hm _ ⟨by linarith, by linarith⟩] at he
    exact he
  have hcomp (t r : ℝ) (hl : 0 ≤ t-r) (hu : t+r ≤ T) (ht : t ≤ T-2*h)
      (hr : 0 < r) (hr' : r ≤ h) :
      F (t-r) + F (t+r) ≤ 2 * c k r * F t := by
    have i₁ : t-r ∈ Icc 0 T := ⟨hl, by linarith⟩
    have i₂ : t+r ∈ Icc 0 T := ⟨by linarith, hu⟩
    have i₃ : t ∈ Icc 0 T := ⟨by linarith, by linarith⟩
    have ha : dist (γ (t-r)) (γ t) = r := by
      rw [hγ _ i₁ _ i₃, abs_of_nonpos (by linarith)]; ring
    have hd (z : X) (hz : dist z m ≤ h) :
        c k (dist z (γ (t-r))) + c k (dist z (γ (t+r))) ≤ 2 * c k r * c k (dist z (γ t)) := by
      have hdz : dist (γ t) z ≤ T-h := by
        rw [dist_comm]
        linarith only [dist_triangle z m (γ t), hm t i₃, ht, hz]
      have he := hg (γ (t-r)) (γ (t+r)) (γ t) z
        (by rw [ha, hγ _ i₂ _ i₃, abs_of_nonneg (by linarith)]; ring)
        (by rw [ha, hγ _ i₁ _ i₂, abs_of_nonpos (by linarith)]; ring)
        (ha.trans_le hr') ((cm hk dist_nonneg hdz).trans hb)
      unfold err at he
      rw [ha,dist_comm _ z,dist_comm (γ (t+r)) z,dist_comm (γ t) z] at he
      exact sub_nonpos.mp he
    unfold F
    linarith only [hd x hx, hd y (hxy ▸ hx),
      congrArg (fun a => 2 * c k (dist x m) * a) (c_both k t r)]
  have hbr := bridge hk hh hT hc hf₀ hf₂ hcomp
  have hd : dist (γ (T-2*h)) (γ (T-h)) = h := by
    rw [hγ _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩, abs_of_nonpos (by linarith)]
    ring
  have he := c_both k (T-h) h
  rw [show T-h-h = T-2*h by ring, sub_add_cancel] at he
  unfold F at hbr
  unfold err
  rw [hm _ ⟨by linarith, le_rfl⟩, hd, dist_comm (γ (T-2*h)) x, dist_comm (γ T) x,
    dist_comm (γ (T-h)) x, dist_comm (γ (T-2*h)) y, dist_comm (γ T) y, dist_comm (γ (T-h)) y]
  linarith only [hbr, congrArg (fun a => 2 * c k (dist x m) * a) he]

end BoundaryEstimate.Globalization


namespace BoundaryEstimate.Globalization
open Real Metric
variable {X : Type} [MetricSpace X]

private theorem improve [CompactSpace X] {k h B : ℝ} (hk : 0 < k) (hh : 0 < h)
    (hg : geodesicSpace X) (hb : c k (3*h) ≤ B) (hgood : Good k h B X) :
    Good k h (B + sinh (k*h)^2) X := by
  intro x y m p h₁ h₂ hu hB
  by_contra! hpos
  let e := err k x y m p
  obtain ⟨a,b,w,q,hab,hw,ha,hq,he,hmin⟩ := least_bad hk h₁ h₂ hu hB (le_refl e)
  have he₀ : 0 < e := hpos
  let T := dist w q
  have ht : 3*h ≤ T := by
    by_contra! hn
    exact he₀.not_ge (he.trans (hgood _ _ _ _ hab hw ha
      ((cm hk dist_nonneg hn.le).trans hb)))
  have hd : c k h * c k (T-h) ≤ B := by
    have hd' := c_drop hk hh (show 2*h ≤ T by linarith)
    exact le_of_add_le_add_right (hd'.trans hq)
  have hd' : c k (T-h) ≤ B := by
    have hc : 1 ≤ c k h := one_le_cosh _
    have hp : 0 ≤ c k (T-h) := (cosh_pos _).le
    linarith only [hd, mul_le_mul_of_nonneg_right hc hp]
  obtain ⟨γ,h₀,hT,hγ⟩ := hg w q
  change γ T = q at hT
  change ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (γ s) (γ t) = |s-t| at hγ
  have hroll := roll hk hh ht hgood hd' hab hw ha h₀ hγ
  let u := γ (T-h)
  let v := γ (T-2*h)
  have hi : T-h ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have hj : T-2*h ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have hwu : dist w u = T-h := by
    change dist w (γ (T-h)) = T-h
    rw [← h₀, hγ 0 ⟨le_rfl, by linarith⟩ _ hi, zero_sub, abs_neg, abs_of_nonneg hi.1]
  have hwv : dist w v = T-2*h := by
    change dist w (γ (T-2*h)) = T-2*h
    rw [← h₀, hγ 0 ⟨le_rfl, by linarith⟩ _ hj, zero_sub, abs_neg, abs_of_nonneg hj.1]
  have hvu : dist v u = h := by
    unfold u v
    rw [hγ _ hj _ hi, abs_of_nonpos (by linarith)]; ring
  have hqu : dist q u = h := by
    unfold u
    rw [← hT, hγ _ ⟨by linarith, le_rfl⟩ _ hi, abs_of_nonneg (by linarith)]; ring
  have hvq : dist v q = 2 * h := by
    unfold v
    rw [← hT, hγ _ hj _ ⟨by linarith, le_rfl⟩, abs_of_nonpos (by linarith)]; ring
  rw [hT] at hroll
  change err k a b w q ≤ err k v q u a + err k v q u b at hroll
  have hv₁ : dist v u = dist q u := hvu.trans hqu.symm
  have hv₂ : dist v q = 2 * dist v u := by rw [hvu, hvq]
  have hstrict (z : X) (hz : dist z w ≤ h) : err k v q u z < e := by
    have hz' : dist u z ≤ T := by
      rw [dist_comm]
      linarith only [dist_triangle z w u, hwu, hz]
    rcases hz'.eq_or_lt with heq | hlt
    · apply lt_of_le_of_lt _ he₀
      have hvz : dist v z ≤ T-h := by
        rw [dist_comm]
        linarith only [dist_triangle z w v, hwv, hz]
      have hqz : dist q z ≤ T+h := by
        rw [dist_comm]
        exact (dist_triangle z w q).trans (by change dist z w + T ≤ _; linarith)
      unfold err
      rw [heq, hvu, ← c_both]
      exact sub_nonpos.mpr (add_le_add (cm hk dist_nonneg hvz) (cm hk dist_nonneg hqz))
    · exact hmin _ _ _ _ hv₁ hv₂ hvu.le hlt
  have ha' := hstrict a ha
  have hb' := hstrict b (hab ▸ ha)
  have hsum : c k (dist u a) + c k (dist u b) ≤ 2 * B := by
    have hs := hgood a b w u hab hw ha (hwu ▸ hd' : c k (dist w u) ≤ B)
    unfold err at hs
    rw [hwu, dist_comm a u, dist_comm b u] at hs
    have hc : 0 ≤ c k (T-h) := (cosh_pos _).le
    linarith only [hs, hd, mul_le_mul_of_nonneg_right (cm hk dist_nonneg ha) hc]
  by_cases haB : c k (dist u a) ≤ B
  · linarith only [he, hroll, hb', hgood v q u a hv₁ hv₂ hvu.le haB]
  · have hbB : c k (dist u b) ≤ B := by linarith
    linarith only [he, hroll, ha', hgood v q u b hv₁ hv₂ hvu.le hbB]

theorem extend_pole [CompactSpace X] {k h : ℝ} (hk : 0 < k) (hh : 0 < h)
    (hg : geodesicSpace X) (hs : Good k h (c k (3*h)) X) :
    ∀ x y m p : X, dist x m = dist y m → dist x y = 2 * dist x m →
      dist x m ≤ h → err k x y m p ≤ 0 := by
  have ht : 0 < sinh (k*h)^2 := pow_pos (sinh_pos_iff.mpr (mul_pos hk hh)) 2
  have hn (n : ℕ) : Good k h (c k (3*h) + n * sinh (k*h)^2) X := by
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact improve hk hh hg (le_add_of_nonneg_right (by positivity)) ih
  intro x y m p h₁ h₂ h₃
  obtain ⟨n,hn'⟩ := exists_nat_gt (c k (dist m p) / sinh (k*h)^2)
  exact hn n _ _ _ _ h₁ h₂ h₃ (((div_lt_iff₀ ht).mp hn').le.trans
    (le_add_of_nonneg_left (cosh_pos _).le))

end BoundaryEstimate.Globalization


namespace BoundaryEstimate.Globalization
open Real Metric
variable {X : Type} [MetricSpace X]

private theorem mid {x y : X} (hg : geodesicSpace X) :
    ∃ z : X, dist x z = dist x y / 2 ∧ dist y z = dist x y / 2 := by
  obtain ⟨γ, h₀, hd, hγ⟩ := hg x y
  have hp : 0 ≤ dist x y := dist_nonneg
  have ht : dist x y / 2 ∈ Icc 0 (dist x y) := ⟨by linarith, by linarith⟩
  refine ⟨γ (dist x y / 2), ?_, ?_⟩
  · have h := hγ 0 ⟨le_rfl, hp⟩ _ ht
    rwa [h₀, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
  · have h := hγ _ ⟨hp, le_rfl⟩ _ ht
    rw [hd, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
    linarith

def Short (k h : ℝ) (X : Type) [MetricSpace X] : Prop :=
  ∀ x y m p : X, dist x m = dist y m → dist x y = 2 * dist x m →
      dist x m ≤ h → err k x y m p ≤ 0

private theorem grow {k h : ℝ} (hg : geodesicSpace X) (hs : Short k h X) :
    Short k (2*h) X := by
  intro x y m p hxy hd hx
  obtain ⟨a,hxa,hma⟩ := mid (x := x) (y := m) hg
  obtain ⟨b,hyb,hmb⟩ := mid (x := y) (y := m) hg
  rw [← hxy] at hyb hmb
  have hab : dist a b = dist x m := by
    have h₁ := dist_triangle a m b
    rw [dist_comm a m] at h₁
    have h₂ := dist_triangle a b y
    rw [dist_comm b y] at h₂
    linarith [dist_triangle x a y]
  have h₁ := hs x m a p (by linarith) (by linarith) (by linarith)
  have h₂ := hs y m b p (by linarith) (by linarith) (by linarith)
  have h₃ := hs a b m p (by rw [dist_comm a, dist_comm b, hma, hmb])
    (by rw [hab, dist_comm a, hma]; ring)
    (by rw [dist_comm a, hma]; linarith)
  unfold err at *
  rw [hxa] at h₁
  rw [hyb] at h₂
  rw [dist_comm a m, hma] at h₃
  have h₄ : c k (dist x m) = 2 * c k (dist x m / 2)^2 - 1 := by
    unfold c
    rw [← double_cosh]
    congr 1
    ring
  rw [h₄]
  have hc : 0 < c k (dist x m / 2) := cosh_pos _
  linarith only [h₁, h₂, mul_nonpos_of_nonneg_of_nonpos hc.le h₃]

theorem globalize [CompactSpace X] {k h : ℝ} (hk : 0 < k) (hh : 0 < h)
    (hg : geodesicSpace X) (hs : Good k h (c k (3*h)) X) :
    MidpointComparison k X := by
  have hshort : Short k h X := extend_pole hk hh hg hs
  have hn (n : ℕ) : Short k ((n+1 : ℝ) * h) X := by
    induction n with
    | zero => simpa using hshort
    | succ n ih =>
      intro x y m p he hd hu
      apply grow hg ih x y m p he hd
      push_cast at hu
      nlinarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg _]
  intro x y m hx hy p
  rw [dist_comm m y] at hy
  obtain ⟨n, hlt⟩ := exists_nat_gt (dist x m / h)
  have hd : dist x m ≤ (n+1 : ℝ) * h := by linarith [(div_lt_iff₀ hh).mp hlt]
  have he := hn n x y m p (by linarith) (by linarith) hd
  exact sub_nonpos.mp he

end BoundaryEstimate.Globalization


namespace BoundaryEstimate.Globalization
open Real Metric
variable {X : Type} [MetricSpace X]

/-- Choose a strictly negative model, including when the given curvature is nonnegative. -/
noncomputable def model (κ : ℝ) := if κ < 0 then √(-κ) else 1

theorem model_pos (κ : ℝ) : 0 < model κ := by
  unfold model
  split
  · exact sqrt_pos.mpr (by linarith)
  · exact zero_lt_one

private theorem sin_ratio {l u a : ℝ} (hl : 0 < l) (hu : 0 ≤ u) (ha : 0 < a)
    (hua : u ≤ a) (hla : l*a < π) : u/a * sin (l*a) ≤ sin (l*u) := by
  have h₁ := div_nonneg hu ha.le
  have h₂ := sub_nonneg.mpr ((div_le_one ha).mpr hua)
  have he := strictConcaveOn_sin_Icc.concaveOn.2
    (show l*a ∈ Icc 0 π from ⟨mul_pos hl ha |>.le, hla.le⟩)
    (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩) h₁ h₂ (by ring)
  simp only [smul_eq_mul, mul_zero, sin_zero, add_zero] at he
  rwa [show u/a*(l*a) = l*u by field_simp] at he

private theorem sinh_ratio {l u a : ℝ} (hl : 0 < l) (hu : 0 ≤ u) (ha : 0 < a)
    (hua : u ≤ a) : sinh (l*u) ≤ u/a * sinh (l*a) := by
  have hcv : ConvexOn ℝ (Ici 0) sinh := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ici _) continuous_sinh.continuousOn
      differentiable_sinh.differentiableOn
    rw [Real.deriv_sinh]
    exact cosh_strictMonoOn.monotoneOn.mono interior_subset
  have he := hcv.2 (show l*a ∈ Ici 0 from (mul_pos hl ha).le)
    (show (0:ℝ) ∈ Ici 0 from self_mem_Ici) (div_nonneg hu ha.le)
    (sub_nonneg.mpr ((div_le_one ha).mpr hua)) (by ring)
  simp only [smul_eq_mul, mul_zero, sinh_zero, add_zero] at he
  rwa [show u/a*(l*a) = l*u by field_simp] at he

noncomputable def ratio (k a b d : ℝ) :=
  (cosh (k*a) * cosh (k*b) - cosh (k*d)) / (sinh (k*a) * sinh (k*b))

private theorem ratio_lower {k a b d : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hd' : d ≤ a+b) : -1 ≤ ratio k a b d := by
  have h : c k d ≤ c k (a+b) := cm hk hd hd'
  unfold c at h
  rw [mul_add, cosh_add] at h
  unfold ratio
  apply (le_div_iff₀ (mul_pos (sinh_pos_iff.mpr (mul_pos hk ha))
    (sinh_pos_iff.mpr (mul_pos hk hb)))).mpr
  linarith only [h]

private theorem compare_angle {κ a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : a ≤ b+d) (h₂ : b ≤ a+d) (h₃ : d ≤ a+b)
    (hla : 0 < κ → √κ*a < π) (hlb : 0 < κ → √κ*b < π) :
    arccos (ratio (model κ) a b d) ≤ comparisonAngle κ a b d := by
  by_cases hk : κ < 0
  · simp [model, comparisonAngle, hk, hk.not_gt, hk.ne, ratio]
  let u := (a+d-b)/2
  let v := (b+d-a)/2
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have hua : u ≤ a := by unfold u; linarith
  have hvb : v ≤ b := by unfold v; linarith
  have hdiff : a-b = u-v := by unfold u v; ring
  have hadd : d = u+v := by unfold u v; ring
  have hp : 0 ≤ u/a * sinh a := mul_nonneg (div_nonneg hu ha.le) (sinh_pos_iff.mpr ha).le
  have h₄ : 1 - 2 * (u/a) * (v/b) ≤ ratio (model κ) a b d := by
    have ht := mul_le_mul (sinh_ratio (l := 1) zero_lt_one hu ha hua)
      (sinh_ratio (l := 1) zero_lt_one hv hb hvb) (sinh_nonneg_iff.mpr (by simpa using hv)) (by simpa using hp)
    simp only [one_mul] at ht
    have he := congrArg cosh hdiff
    rw [cosh_sub, cosh_sub] at he
    simp only [ratio, model, if_neg hk, one_mul]
    apply (le_div_iff₀ (mul_pos (sinh_pos_iff.mpr ha) (sinh_pos_iff.mpr hb))).mpr
    rw [hadd, cosh_add]
    linarith only [he,ht]
  apply (arccos_le_arccos h₄).trans
  rcases (not_lt.mp hk).eq_or_lt with h | h
  · subst κ
    simp only [comparisonAngle, lt_self_iff_false, if_false, if_true]
    apply arccos_le_arccos
    apply (div_le_iff₀ (by positivity : 0 < 2*a*b)).mpr
    unfold u v
    exact le_of_eq (by field_simp; ring)
  · have hl := sqrt_pos.mpr h
    have sa := sin_pos_of_pos_of_lt_pi (mul_pos hl ha) (hla h)
    have sb := sin_pos_of_pos_of_lt_pi (mul_pos hl hb) (hlb h)
    have ht := mul_le_mul (sin_ratio hl hu ha hua (hla h)) (sin_ratio hl hv hb hvb (hlb h))
      (mul_nonneg (div_nonneg hv hb.le) sb.le)
      (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hl.le hu)
        ((mul_le_mul_of_nonneg_left hua hl.le).trans (hla h).le))
    have he := congrArg (fun t => cos (√κ*t)) hdiff
    rw [mul_sub,mul_sub,cos_sub,cos_sub] at he
    simp only [comparisonAngle, if_pos h]
    apply arccos_le_arccos
    apply (div_le_iff₀ (mul_pos sa sb)).mpr
    rw [hadd, mul_add,cos_add]
    linarith only [he,ht]

end BoundaryEstimate.Globalization


namespace BoundaryEstimate.Globalization
open Real Metric
variable {X : Type} [MetricSpace X]

private theorem pair_cos {u v : ℝ} (hu : -1 ≤ u) (hv : -1 ≤ v)
    (h : arccos u + arccos v ≤ π) : 0 ≤ u + v := by
  have hcos (a : ℝ) (ha : -1 ≤ a) : cos (arccos a) ≤ a := by
    rcases le_total a 1 with h₁ | h₁
    · exact (cos_arccos ha h₁).le
    exact (cos_le_one _).trans h₁
  have ht := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg u)
    (sub_le_self π (arccos_nonneg v)) (le_sub_iff_add_le.mpr h)
  rw [cos_pi_sub] at ht
  linarith only [ht, hcos u hu, hcos v hv]

def AtScale (k : ℝ) (m : X) (r : ℝ) : Prop :=
  ∀ x y p : X, dist x m = dist y m → dist x y = 2 * dist x m →
    dist x m ≤ r → dist m p ≤ r → err k x y m p ≤ 0

def Local (k : ℝ) (X : Type) [MetricSpace X] : Prop :=
  ∀ m : X, ∃ r : ℝ, 0 < r ∧ ∀ᶠ m' in 𝓝 m, AtScale k m' r

theorem local_of_lower {κ : ℝ} (hl : lowerCurvature κ X) :
    Local (model κ) X := by
  intro o
  obtain ⟨r, hr, hrκ, hcomp⟩ := hl o
  let k := model κ
  have hk : 0 < k := model_pos κ
  refine ⟨r/2, half_pos hr, ?_⟩
  filter_upwards [ball_mem_nhds o (half_pos hr)] with m hm
  intro x y p hxy hd hx hp
  have hmo : dist m o < r/2 := mem_ball.mp hm
  have hmo' : m ∈ ball o r := mem_ball.mpr (by linarith)
  have hxo : x ∈ ball o r := mem_ball.mpr (by linarith [dist_triangle x m o])
  have hyo : y ∈ ball o r := mem_ball.mpr (by linarith [dist_triangle y m o])
  have hpo : p ∈ ball o r := mem_ball.mpr (by
    linarith [dist_triangle p m o, dist_comm p m])
  by_cases hxm : x = m
  · have hxy' : x = y := dist_eq_zero.mp (by rw [hd, hxm, dist_self, mul_zero])
    subst y; subst x
    simp only [err,c,dist_self,mul_zero,cosh_zero]
    linarith
  by_cases hpm : m = p
  · subst p
    simp only [err,c,dist_self,mul_zero,cosh_zero,hxy]
    linarith
  have ha := dist_pos.mpr hxm
  have hb := dist_pos.mpr hpm
  have hym : m ≠ y := (dist_pos.mp (hxy ▸ ha : 0 < dist y m)).symm
  have hangle (a b : X) (hma : 0 < dist m a) (hmb : 0 < dist m b)
      (ha' : dist m a ≤ r/2) (hb' : dist m b ≤ r/2) :
      arccos (ratio k (dist m a) (dist m b) (dist a b)) ≤
        comparisonAngle κ (dist m a) (dist m b) (dist a b) := by
    have hπ (t : ℝ) (ht : t ≤ r/2) (hκ : 0 < κ) : √κ*t < π := by
      have h₁ := (lt_div_iff₀ (by positivity : 0 < 4 * √κ)).mp (hrκ hκ)
      have h₂ := mul_lt_mul_of_pos_left (show t < r*4 by linarith) (sqrt_pos.mpr hκ)
      linarith
    exact compare_angle hma hmb
      (by linarith [dist_triangle m b a, dist_comm a b]) (dist_triangle m a b)
      (by linarith [dist_triangle a m b, dist_comm a m]) (hπ _ ha') (hπ _ hb')
  have h₁ := hangle x y (by rwa [dist_comm]) (dist_pos.mpr hym)
    (by rwa [dist_comm]) (by rwa [dist_comm, ← hxy])
  have h₂ := hangle y p (dist_pos.mpr hym) hb (by rwa [dist_comm, ← hxy]) hp
  have h₃ := hangle p x hb (by rwa [dist_comm]) hp (by rwa [dist_comm])
  have h := hcomp m hmo' x hxo y hyo p hpo (Ne.symm hxm) hym hpm
  have htot := (add_le_add (add_le_add h₁ h₂) h₃).trans h
  rw [dist_comm m x, dist_comm m y, ← hxy, dist_comm p x, hd] at htot
  have hr₁ : ratio k (dist x m) (dist x m) (2 * dist x m) = -1 := by
    have hs := sinh_pos_iff.mpr (mul_pos hk ha)
    unfold ratio
    rw [show k*(2*dist x m) = k*dist x m+k*dist x m by ring, cosh_add]
    apply (div_eq_iff (mul_pos hs hs).ne').mpr
    ring
  have hr₂ : ratio k (dist m p) (dist x m) (dist x p) =
      ratio k (dist x m) (dist m p) (dist x p) := by
    unfold ratio
    rw [mul_comm (cosh _), mul_comm (sinh _)]
  rw [hr₁, arccos_neg_one, hr₂] at htot
  have hc := pair_cos
    (ratio_lower hk ha hb (dist_nonneg (x := y) (y := p)) (hxy.symm ▸ dist_triangle y m p :
      dist y p ≤ dist x m + dist m p))
    (ratio_lower hk ha hb dist_nonneg (dist_triangle x m p)) (by linarith only [htot])
  unfold ratio at hc
  rw [← add_div] at hc
  have hs := mul_pos (sinh_pos_iff.mpr (mul_pos hk ha)) (sinh_pos_iff.mpr (mul_pos hk hb))
  have hnn := (le_div_iff₀ hs).mp hc
  change err k x y m p ≤ 0
  unfold err c
  linarith only [hnn]

theorem local_to_global [CompactSpace X] {k : ℝ} (hk : 0 < k)
    (hg : geodesicSpace X) (hl : Local k X) : MidpointComparison k X := by
  have hm (m : X) : Antitone (AtScale k m) :=
    fun _ _ hab hb x y p h₁ h₂ h₃ h₄ => hb x y p h₁ h₂ (h₃.trans hab) (h₄.trans hab)
  obtain ⟨r, hr, hs⟩ := uniform_pos isCompact_univ (AtScale k) hm (fun m _ => hl m)
  apply globalize hk (show 0 < r/3 by positivity) hg
  intro x y m p h₁ h₂ h₃ h₄
  apply hs m trivial x y p h₁ h₂ (by linarith)
  by_contra! hn
  exact h₄.not_gt (clt hk (by positivity) (by linarith))

theorem comparison [CompactSpace X] {κ : ℝ} (hg : geodesicSpace X)
    (hl : lowerCurvature κ X) : MidpointComparison (model κ) X :=
  local_to_global (model_pos κ) hg (local_of_lower hl)

end BoundaryEstimate.Globalization


namespace BoundaryEstimate.Projection
open Metric Real Globalization
variable {X : Type} [MetricSpace X]

/-- A closed condition on the space of all choices of boundary points.
No compatibility of nearest-point choices at cut points is needed. -/
def Controls (K : ℝ) (f : X → X) :=
  ∀ x y, dist x y ≤ K * max (dist (f x) (f y)) |dist x (f x) - dist y (f y)|

private theorem compact_choice [CompactSpace X] {B : Set X} (hb : IsCompact B)
    {K : ℝ} {x : X} (hx : x ∈ B)
    (h : ∀ S : Set X, S ⊆ B → x ∈ S → IsCompact S → IsClosed (B \ S) →
      ∃ f : X → X, (∀ y, f y ∈ S) ∧ Controls K f) :
    ∃ f : X → X, (∀ y, f y ∈ connectedComponentIn B x) ∧ Controls K f := by
  let _ := isCompact_iff_compactSpace.mp hb
  let I := {U : Set B // IsClopen U ∧ (⟨x,hx⟩ : B) ∈ U}
  let _ : Nonempty I := ⟨⟨univ,isClopen_univ,mem_univ _⟩⟩
  let A (i : I) := (Subtype.val : B → X) '' i.val
  have ha (i : I) : IsCompact (A i) :=
    i.property.1.isClosed.isCompact.image continuous_subtype_val
  have hd (i : I) : IsClosed (B \ A i) := by
    have he : B \ A i = (Subtype.val : B → X) '' (i.val)ᶜ := by
      ext y
      constructor
      · rintro ⟨hy,h⟩
        exact ⟨⟨y,hy⟩, fun hi => h ⟨_,hi,rfl⟩,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        refine ⟨y.property, ?_⟩
        rintro ⟨z,hz,he⟩
        exact hy ((Subtype.ext he : z = y) ▸ hz)
    rw [he]
    exact (i.property.1.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  let C (i : I) := { f : X → X | (∀ y, f y ∈ A i) ∧ Controls K f }
  have hc (i : I) : IsClosed (C i) := by
    simp only [C, Controls, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun y => ?_) (isClosed_iInter fun y =>
      isClosed_iInter fun z => ?_)
    · exact (ha i).isClosed.preimage (continuous_apply y)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have hn (i : I) : (C i).Nonempty :=
    h (A i) (by rintro _ ⟨z,hz,rfl⟩; exact z.property)
      ⟨⟨x,hx⟩, i.property.2,rfl⟩ (ha i) (hd i)
  have hdir : Directed (· ⊇ ·) C := by
    intro i j
    let k : I := ⟨i.val ∩ j.val, i.property.1.inter j.property.1, i.property.2, j.property.2⟩
    refine ⟨k, ?_, ?_⟩
    · exact fun _ hf => ⟨fun y => image_mono (inter_subset_left (s := i.val) (t := j.val))
        (hf.1 y), hf.2⟩
    · exact fun _ hf => ⟨fun y => image_mono (inter_subset_right (s := i.val) (t := j.val))
        (hf.1 y), hf.2⟩
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hdir hn (fun i => (hc i).isCompact) hc
  have hfi (i : I) : (∀ y, f y ∈ A i) ∧ Controls K f := mem_iInter.mp hf i
  refine ⟨f, ?_, (hfi (Classical.arbitrary I)).2⟩
  intro y
  obtain ⟨z,_,hz⟩ := (hfi (Classical.arbitrary I)).1 y
  rw [connectedComponentIn_eq_image hx, connectedComponent_eq_iInter_isClopen]
  refine ⟨z, mem_iInter.mpr fun i => ?_, hz⟩
  obtain ⟨w,hw,he⟩ := (hfi i).1 y
  exact (Subtype.ext (he.trans hz.symm) : w = z) ▸ hw

theorem area_from_normals [CompactSpace X] {k D : ℝ} (hD : 0 < D)
    (hd : ∀ x y : X, dist x y ≤ D) {B : Set X} (hb : IsCompact B)
    (hest : ∀ A : Set X, A ⊆ B → A.Nonempty → IsCompact A → IsClosed (B \ A) →
      ∀ {u v a b : X}, a ∈ A → b ∈ A →
      (∀ z ∈ A, dist u a ≤ dist u z) → (∀ z ∈ A, dist v b ≤ dist v z) →
      ∀ {r : ℝ}, 0 ≤ r → r ≤ D → dist a b ≤ r → |dist u a - dist v b| ≤ r →
      dist u v ≤ 2 * cosh (k*D) * exp (k*D) * r) {x : X} (hx : x ∈ B) :
    area X ≤ ENNReal.ofReal (π / 4 * (2 * D * (2 * cosh (k*D) * exp (k*D))^2)) *
      length (connectedComponentIn B x) := by
  let K := 2 * cosh (k*D) * exp (k*D)
  have hc := cosh_pos (k*D)
  have hK : 0 < K := by unfold K; positivity
  have hc' : ∃ f : X → X, (∀ y, f y ∈ connectedComponentIn B x) ∧ Controls K f := by
    apply compact_choice hb hx
    intro S hs hxS hS ht
    have h (p : X) : ∃ z ∈ S, ∀ w ∈ S, dist p z ≤ dist p w := by
      obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn ⟨x,hxS⟩
        (f := fun w => dist p w) (by fun_prop)
      exact ⟨z,hz,fun w hw => hmin hw⟩
    choose f hf hf' using h
    refine ⟨f,hf,?_⟩
    intro u v
    apply hest S hs ⟨x,hxS⟩ hS ht (hf u) (hf v) (hf' u) (hf' v)
      (le_max_of_le_left dist_nonneg) _ (le_max_left _ _) (le_max_right _ _)
    refine max_le (hd _ _) (abs_le.mpr ⟨?_,?_⟩)
    · linarith [hd v (f v), dist_nonneg (x := u) (y := f u)]
    · linarith [hd u (f u), dist_nonneg (x := v) (y := f v)]
  obtain ⟨f,hf,hsep⟩ := hc'
  apply cylinder_area hD hK f hf (fun y => dist y (f y)) (fun y => ⟨dist_nonneg,hd _ _⟩)
  exact fun u v r _ _ h₁ h₂ => (hsep u v).trans (mul_le_mul_of_nonneg_left
    (max_le h₁ h₂) hK.le)

end BoundaryEstimate.Projection


namespace BoundaryEstimate.Sector
open Metric Real Projection Globalization
variable {X : Type} [MetricSpace X]

noncomputable def C (k : ℝ) (x y : X) := cosh (k * dist x y)
noncomputable def S (k : ℝ) (x y : X) := sinh (k * dist x y)

theorem sn {k : ℝ} (hk : 0 < k) (x y : X) : 0 ≤ S k x y :=
  sinh_nonneg_iff.mpr (mul_nonneg hk.le dist_nonneg)

theorem sc (k : ℝ) (x y : X) : S k x y ^ 2 = C k x y ^ 2 - 1 := sinh_sq _

def Support (k : ℝ) (B : Set X) (p y : X) (q : ℝ) :=
  ∀ᶠ z in 𝓝 p, z ∈ B → C k p y - q * S k p z ≤ C k z y

/-- The two radial vectors in a half-plane, with the absolute values of
their horizontal projections bounded by descent rates along the boundary. -/
def SectorBound (k : ℝ) (B : Set X) :=
  ∀ p ∈ B, ∀ x y : X, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    Support k B p x a → Support k B p y b →
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ S k p x ^ 2 ≤ a^2 + u^2 ∧ S k p y ^ 2 ≤ b^2 + v^2 ∧
        C k x y ≤ C k p x * C k p y + a*b - u*v

private theorem restrict {k : ℝ} {B A : Set X} (hb : SectorBound k B) (hs : A ⊆ B)
    (ht : IsClosed (B \ A)) : SectorBound k A := by
  intro p hp x y a b ha hb' hx hy
  have h₁ {z : X} {q : ℝ} (h : Support k A p z q) : Support k B p z q := by
    have hn : p ∈ (B \ A)ᶜ := fun h => h.2 hp
    filter_upwards [ht.isOpen_compl.mem_nhds hn,h] with w hw hs'
    intro hwB
    exact hs' (by by_contra! hn'; exact hw ⟨hwB,hn'⟩)
  exact hb p (hs hp) x y a b ha hb' (h₁ hx) (h₁ hy)

private theorem mirror_slope {k : ℝ} (hk : 0 < k) {B : Set X} (hb : SectorBound k B)
    {p : X} (hp : p ∈ B) {y : X} {b : ℝ} (hb' : 0 ≤ b) (hy : Support k B p y b) (x : X) :
    C k x y ≤ C k p x * C k p y + S k p x * b := by
  have hx : Support k B p x (S k p x) := by
    apply Filter.Eventually.of_forall
    intro z _
    have h₁ : C k p x ≤ C k p x * cosh (k * dist p z) :=
      le_mul_of_one_le_right (cosh_pos _).le (one_le_cosh _)
    have h₂ : cosh (k * dist p x - k * dist p z) ≤ C k z x := by
      apply cosh_le_cosh.mpr
      rw [← mul_sub,abs_mul,abs_of_pos hk,abs_of_nonneg (mul_nonneg hk.le dist_nonneg)]
      apply mul_le_mul_of_nonneg_left _ hk.le
      rw [dist_comm z x, dist_comm p x, dist_comm p z]
      exact abs_dist_sub_le x z p
    rw [cosh_sub] at h₂
    unfold C S at *
    linarith only [h₁,h₂]
  obtain ⟨u,v,hu,hv,_,_,he⟩ := hb p hp x y _ _ (sn hk _ _) hb' hx hy
  linarith only [he,mul_nonneg hu hv]

/-- Lower support on the boundary from a global minimum.
Compare the distance to y with the translate of a hyperbolic cosine. -/
private theorem barrier {k : ℝ} (hk : 0 < k) {B : Set X} (hc : IsCompact B)
    (hb : SectorBound k B) {p y : X} (hp : p ∈ B)
    {M R : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (hy : ∀ w ∈ B, M ≤ C k w y)
    (he : C k p y = M * cosh R) :
    Support k B p y (M * sinh R) := by
  let r := fun z => k * dist p z
  let H := fun z => C k z y - M * cosh (max (R - r z) 0)
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn ⟨p,hp⟩ (f := H) (by unfold H r C; fun_prop)
  have hn : 0 ≤ H z := by
    by_contra! hbad
    have ht : r z < R := by
      by_contra! hn'
      unfold H at hbad
      rw [max_eq_right (by linarith : R - r z ≤ 0), cosh_zero,mul_one] at hbad
      exact (hy z hz).not_gt (sub_neg.mp hbad)
    let t := R - r z
    have ht₀ : 0 ≤ t := sub_nonneg.mpr ht.le
    have he' : C k z y < M * cosh t := by
      unfold H at hbad
      rw [max_eq_left ht₀] at hbad
      exact sub_neg.mp hbad
    have hs : Support k B z y (M * sinh t) := by
      apply Filter.Eventually.of_forall
      intro w hw
      have hw' : H z ≤ H w := hmin hw
      unfold H at hw'
      rw [max_eq_left ht₀] at hw'
      have hbound : cosh t - sinh t * sinh (k * dist z w) ≤ cosh (max (R-r w) 0) := by
        by_cases htw : k * dist z w ≤ t
        · have hsub : t - k * dist z w ≤ R-r w := by
            unfold t r
            linarith only [mul_le_mul_of_nonneg_left (dist_triangle p z w) hk.le]
          have hh := cosh_strictMonoOn.monotoneOn
            (show t - k * dist z w ∈ Ici 0 from sub_nonneg.mpr htw)
            (show max (R - r w) 0 ∈ Ici 0 from le_max_right (R-r w) 0) (hsub.trans (le_max_left _ _))
          rw [cosh_sub] at hh
          linarith only [hh, le_mul_of_one_le_right (cosh_pos t).le (one_le_cosh (k * dist z w))]
        · have hh := sinh_strictMono.monotone (not_le.mp htw).le
          have hg := mul_le_mul_of_nonneg_left hh (sinh_nonneg_iff.mpr ht₀)
          nlinarith only [hg,sinh_sq t,one_le_cosh t,one_le_cosh (max (R-r w) 0)]
      change C k z y - M * cosh t ≤ _ at hw'
      unfold S
      linarith only [hw', mul_le_mul_of_nonneg_left hbound hM.le]
    have he₁ := mirror_slope hk hb hz (mul_nonneg hM.le (sinh_nonneg_iff.mpr ht₀)) hs p
    rw [he] at he₁
    have hid : cosh R = C k z p * cosh t + S k z p * sinh t := by
      unfold C S
      rw [dist_comm z p, ← cosh_add]
      congr 1
      unfold t r
      ring
    rw [hid] at he₁
    have hpos : 0 < C k z p := cosh_pos _
    linarith only [he₁,mul_lt_mul_of_pos_left he' hpos]
  apply Filter.Eventually.of_forall
  intro w hw
  have hw' : 0 ≤ H w := hn.trans (hmin hw)
  have hh : cosh R - sinh R * sinh (r w) ≤ cosh (max (R-r w) 0) := by
    rcases le_total (r w) R with ht | ht
    · rw [max_eq_left (sub_nonneg.mpr ht),cosh_sub]
      linarith only [le_mul_of_one_le_right (cosh_pos R).le (one_le_cosh (r w))]
    · have hg := mul_le_mul_of_nonneg_left (sinh_strictMono.monotone ht)
        (sinh_nonneg_iff.mpr hR)
      nlinarith only [hg,sinh_sq R,one_le_cosh R,one_le_cosh (max (R-r w) 0)]
  unfold H at hw'
  rw [he]
  change M * cosh R - M * sinh R * sinh (r w) ≤ C k w y
  linarith only [hw',mul_le_mul_of_nonneg_left hh hM.le]

end BoundaryEstimate.Sector


namespace BoundaryEstimate.Sector
open Metric Real Projection Globalization
variable {X : Type} [MetricSpace X]

private theorem support_foot {k : ℝ} (hk : 0 < k) {B : Set X} {p y : X}
    (h : ∀ z ∈ B, dist y p ≤ dist y z) : Support k B p y 0 := by
  apply Filter.Eventually.of_forall
  intro z hz
  rw [zero_mul,sub_zero]
  exact cm hk dist_nonneg (by rw [dist_comm p y, dist_comm z y]; exact h z hz)

theorem normal_cosine {k : ℝ} (hk : 0 < k) {B : Set X} (hc : IsCompact B)
    (hb : SectorBound k B) {x y p q : X} (hp : p ∈ B) (hq : q ∈ B)
    (hx : ∀ z ∈ B, dist x p ≤ dist x z) (hy : ∀ z ∈ B, dist y q ≤ dist y z) :
    C k x y ≤ C k p x * C k q y * C k p q - S k p x * S k q y := by
  have hq' : ∀ z ∈ B, C k q y ≤ C k z y := by
    intro z hz
    exact cm hk dist_nonneg (by rw [dist_comm q y, dist_comm z y]; exact hy z hz)
  let M := C k q y
  have hM : 0 < M := cosh_pos _
  let R := arcosh (C k p y / M)
  have h₁ : 1 ≤ C k p y / M := (one_le_div hM).mpr (hq' p hp)
  have hR : 0 ≤ R := arcosh_nonneg h₁
  have he : C k p y = M * cosh R := by
    rw [show cosh R = _ from cosh_arcosh h₁, mul_div_cancel₀ _ hM.ne']
  have hb' := barrier hk hc hb hp hM hR hq' he
  obtain ⟨u,v,hu,hv,hxu,hyv,hxy⟩ := hb p hp x y _ _ le_rfl
    (mul_nonneg hM.le (sinh_nonneg_iff.mpr hR)) (support_foot hk hx) hb'
  have h₃ : S k p x ≤ u := le_of_sq_le_sq (by simpa using hxu) hu
  have h₄ : S k q y ≤ v := by
    apply le_of_sq_le_sq _ hv
    rw [sc] at hyv ⊢
    rw [he,mul_pow,mul_pow,sinh_sq] at hyv
    change M^2 - 1 ≤ v^2
    linarith only [hyv]
  have h₅ := mirror_slope hk hb hq le_rfl (support_foot hk hy) p
  have h₆ : C k q p = C k p q := by unfold C; rw [dist_comm]
  rw [h₆,mul_zero,add_zero] at h₅
  have hp₁ : 0 < C k p x := cosh_pos _
  linarith only [hxy,mul_le_mul_of_nonneg_left h₅ hp₁.le,
    mul_le_mul h₃ h₄ (sn hk _ _) hu]

theorem normal_dist {k D : ℝ} (hk : 0 < k) (hd : ∀ x y : X, dist x y ≤ D)
    {B : Set X} (hc : IsCompact B) (hb : SectorBound k B) {x y p q : X}
    (hp : p ∈ B) (hq : q ∈ B)
    (hx : ∀ z ∈ B, dist x p ≤ dist x z) (hy : ∀ z ∈ B, dist y q ≤ dist y z)
    {r : ℝ} (hr : 0 ≤ r) (hrD : r ≤ D) (hpq : dist p q ≤ r)
    (hlevel : |dist x p - dist y q| ≤ r) :
    dist x y ≤ 2 * cosh (k*D) * exp (k*D) * r := by
  have h₁ := normal_cosine hk hc hb hp hq hx hy
  unfold C S at h₁
  rw [dist_comm p x,dist_comm q y] at h₁
  have h₂ : cosh (k * dist x p - k * dist y q) ≤ cosh (k * r) := by
    apply cosh_le_cosh.mpr
    rw [← mul_sub,abs_mul,abs_of_pos hk,abs_of_nonneg (mul_nonneg hk.le hr)]
    exact mul_le_mul_of_nonneg_left hlevel hk.le
  rw [cosh_sub] at h₂
  have h₃ : 1 ≤ cosh (k * dist x p) * cosh (k * dist y q) :=
    one_le_mul_of_one_le_of_one_le (one_le_cosh _) (one_le_cosh _)
  have h₄ : cosh (k * dist p q) ≤ cosh (k*r) := cm hk dist_nonneg hpq
  apply radial_pair hk dist_nonneg hr hrD dist_nonneg dist_nonneg (hd x p) (hd y q)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans h₃),
    mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr (one_le_cosh (k*r))),
    one_le_cosh (k*r)]

theorem of_sector (hsec : ∀ (κ : ℝ) (X : Type) [MetricSpace X] [CompactSpace X],
    geodesicSpace X → lowerCurvature κ X → dimH (univ : Set X) = 2 →
    SectorBound (model κ) (surfaceBoundary X)) : type_of% @OMA.S_mo_280110.main := by
  intro κ D A hD hA
  let k := model κ
  have hk : 0 < k := model_pos κ
  let M := π / 4 * (2 * D * (2 * cosh (k*D) * exp (k*D))^2)
  have hc := cosh_pos (k*D)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨A / M, div_pos hA hM, ?_⟩
  intro X m c hg hl hdim hd ha _ x hx
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hM).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hM.le, mul_div_cancel₀ _ hM.ne']
  refine ha.trans (area_from_normals (k := k) hD hd closed_boundary.isCompact ?_ hx)
  intro U hs _ hU ht u v a b
  have hc' := restrict (hsec κ X hg hl hdim) hs ht
  exact fun ha hb hu hv _ => normal_dist hk hd hU hc' ha hb hu hv

end BoundaryEstimate.Sector


namespace BoundaryEstimate.Sector
open Metric Real Filter Globalization
variable {X : Type} [MetricSpace X]

def Hinge (k : ℝ) (p x y : X) (u : ℝ) :=
  C k x y ≤ C k p x * C k p y - S k p x * S k p y * u

private theorem flip_hinge {k u : ℝ} {p x y : X} (h : Hinge k p x y u) :
    Hinge k p y x u := by
  unfold Hinge at *
  rw [show C k y x = C k x y by unfold C; rw [dist_comm],
    mul_comm (C k p y), mul_comm (S k p y)]
  exact h

private theorem extend_hinge {k u : ℝ} (hm : MidpointComparison k X) {p x y z : X}
    (hp : dist p z = dist p x / 2) (hx : dist z x = dist p x / 2)
    (h : Hinge k p z y u) : Hinge k p x y u := by
  have h₁ := hm p x z hp hx y
  have he : k * dist p x = 2 * (k * dist p z) := by rw [hp]; ring
  unfold Hinge C S at *
  rw [he,double_cosh,sinh_two_mul]
  linarith only [h₁,mul_le_mul_of_nonneg_left h (cosh_pos (k*dist p z)).le]

/-- At a boundary point, represent the initial directions of chosen segments
in an interval. Both endpoints are limits of directions to boundary points. -/
def IntervalLink (k : ℝ) (B : Set X) (p : X) : Prop :=
  ∃ (L : ℝ) (θ : X → ℝ) (w : ℕ → X → X),
    L ≤ π ∧ (∀ x, θ x ∈ Icc 0 L) ∧
    (∀ x, w 0 x = x) ∧
    (∀ n x, dist p (w (n+1) x) = dist p (w n x) / 2 ∧
      dist (w (n+1) x) (w n x) = dist p (w n x) / 2) ∧
    (∀ x y t, t < cos (θ x - θ y) → ∃ n, Hinge k p (w n x) (w n y) t) ∧
    (p, (0:ℝ)) ∈ closure ((fun z => (z, θ z)) '' (B \ {p})) ∧
    (p, L) ∈ closure ((fun z => (z, θ z)) '' (B \ {p}))

private theorem endpoint {k : ℝ} (hk : 0 < k) {p x : X} {B : Set X} {θ : X → ℝ}
    {t q : ℝ} (hlim : (p,t) ∈ closure ((fun z => (z,θ z)) '' (B \ {p})))
    (hh : ∀ z, Hinge k p x z (cos (θ x - θ z))) (hs : Support k B p x q) :
    S k p x * cos (θ x - t) ≤ q := by
  by_contra! hbad
  let U := {w : X × ℝ | q + C k p x * S k p w.1 < S k p x * cos (θ x - w.2)}
  have ho : IsOpen U := by unfold U S; exact isOpen_lt (by fun_prop) (by fun_prop)
  have hu : (p,t) ∈ U := by simpa [U,S] using hbad
  have hv : ∀ᶠ w : X × ℝ in 𝓝 (p,t), w.1 ∈ B →
      C k p x - q * S k p w.1 ≤ C k w.1 x :=
    (continuous_fst.tendsto (p,t)).eventually hs
  obtain ⟨_, ⟨h₁,h₂⟩, z, ⟨hz,hn⟩, rfl⟩ := mem_closure_iff_nhds.mp hlim _
    (inter_mem (ho.mem_nhds hu) hv)
  change q + C k p x * S k p z < S k p x * cos (θ x - θ z) at h₁
  have h₃ : C k p x - q * S k p z ≤ C k z x := h₂ hz
  have h₄ := hh z
  unfold Hinge at h₄
  rw [show C k z x = C k x z by unfold C; rw [dist_comm]] at h₃
  have hz' : 0 < S k p z :=
    sinh_pos_iff.mpr (mul_pos hk (dist_pos.mpr (Ne.symm (show z ≠ p from hn))))
  have h₅ : C k p z - 1 ≤ S k p z ^ 2 := by
    rw [sc]
    have hcz : 1 ≤ C k p z := one_le_cosh _
    nlinarith
  have hpx : 0 < C k p x := cosh_pos _
  linarith only [h₃,h₄,mul_lt_mul_of_pos_right h₁ hz',mul_le_mul_of_nonneg_left h₅ hpx.le]

theorem sector_of_links {k : ℝ} (hk : 0 < k) (hm : MidpointComparison k X)
    {B : Set X} (h : ∀ p ∈ B, IntervalLink k B p) : SectorBound k B := by
  intro p hp x y a b ha hb hx hy
  obtain ⟨L,θ,w,hL,hθ,h₀,hw,hhi,hl,hr⟩ := h p hp
  have hh (v z : X) : Hinge k p v z (cos (θ v - θ z)) := by
    have hstep (t : ℝ) (n : ℕ) : Hinge k p (w n v) (w n z) t → Hinge k p v z t := by
      induction n with
      | zero => simpa only [h₀] using (id : Hinge k p v z t → Hinge k p v z t)
      | succ n ih =>
        intro ht
        have h₁ := extend_hinge hm (hw n v).1 (hw n v).2 ht
        exact ih (flip_hinge (extend_hinge hm (hw n z).1 (hw n z).2 (flip_hinge h₁)))
    let f := fun t => C k p v * C k p z - S k p v * S k p z * t
    have hf : Continuous f := by unfold f; fun_prop
    unfold Hinge
    apply ge_of_tendsto (hf.continuousWithinAt (s := Iio (cos (θ v - θ z))) (x := cos (θ v - θ z)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨n,hn⟩ := hhi v z t ht
    exact hstep t n hn
  have hproj (z : X) (q : ℝ) (hs : Support k B p z q) :
      |S k p z * cos (θ z)| ≤ q := by
    have h₁ := endpoint hk hl (hh z) hs
    have h₂ := endpoint hk hr (hh z) hs
    rw [sub_zero] at h₁
    apply abs_le.mpr
    refine ⟨?_,h₁⟩
    have h₃ := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr (hθ z).2)
      (sub_le_self π (hθ z).1) (show L - θ z ≤ π - θ z by linarith)
    rw [cos_pi_sub,← cos_neg (L - θ z),neg_sub] at h₃
    linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (sn hk p z)]
  have hsq (z : X) (q : ℝ) (hs : Support k B p z q) :
      S k p z ^ 2 ≤ q^2 + (S k p z * sin (θ z))^2 := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hproj z q hs) 2
    rw [sq_abs,mul_pow] at h₁
    rw [mul_pow]
    linarith only [h₁,congrArg (fun t => S k p z ^ 2 * t) (sin_sq_add_cos_sq (θ z))]
  have hn (z : X) : 0 ≤ S k p z * sin (θ z) := mul_nonneg (sn hk p z)
    (sin_nonneg_of_nonneg_of_le_pi (hθ z).1 ((hθ z).2.trans hL))
  refine ⟨_,_,hn x,hn y,hsq x a hx,hsq y b hy,?_⟩
  have h₁ := hh x y
  unfold Hinge at h₁
  rw [cos_sub] at h₁
  have h₂ := mul_le_mul (hproj x a hx) (hproj y b hy) (abs_nonneg _) ha
  rw [← abs_mul] at h₂
  linarith only [h₁, (neg_le_abs _).trans h₂]

end BoundaryEstimate.Sector


namespace BoundaryEstimate.Sector
open Globalization

theorem of_interval_links
    (links : ∀ (κ : ℝ) (X : Type) [MetricSpace X] [CompactSpace X],
      geodesicSpace X → lowerCurvature κ X → dimH (univ : Set X) = 2 →
      ∀ p ∈ surfaceBoundary X, IntervalLink (model κ) (surfaceBoundary X) p) :
    type_of% @OMA.S_mo_280110.main := by
  apply of_sector
  intro κ X m c hg hl hd
  exact sector_of_links (model_pos κ) (comparison hg hl) (links κ X hg hl hd)

end BoundaryEstimate.Sector


namespace BoundaryEstimate.Coordinates

open Filter Metric Real Globalization Sector
variable {X : Type} [MetricSpace X] {k : ℝ} {U : Set X}

noncomputable def ang (k : ℝ) (p a b : X) :=
  arccos (ratio k (dist p a) (dist p b) (dist a b))

def Triple (k : ℝ) (U : Set X) :=
  ∀ p ∈ U, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, p ≠ a → p ≠ b → p ≠ c →
    ang k p a b + ang k p b c + ang k p c a ≤ 2 * π

theorem triple_nhds {κ : ℝ} (hl : lowerCurvature κ X) (o : X) :
    ∃ U ∈ 𝓝 o, IsOpen U ∧ Triple (model κ) U := by
  obtain ⟨r,hr,hrκ,h⟩ := hl o
  refine ⟨ball o r, ball_mem_nhds o hr, isOpen_ball, ?_⟩
  intro p hp a ha b hb c hc hpa hpb hpc
  have less {x : X} (hx : x ∈ ball o r) (hk : 0 < κ) : √κ * dist p x < π := by
    have hr' := (lt_div_iff₀ (by positivity : 0 < 4 * √κ)).mp (hrκ hk)
    have hd : dist p x < r*4 := by
      linarith [mem_ball.mp hp, mem_ball.mp hx, dist_triangle_right p x o]
    linarith [mul_lt_mul_of_pos_left hd (sqrt_pos.mpr hk)]
  have comp {x y : X} (hx : x ∈ ball o r) (hy : y ∈ ball o r) (hpx : p ≠ x) (hpy : p ≠ y) :
      ang (model κ) p x y ≤ comparisonAngle κ (dist p x) (dist p y) (dist x y) :=
    compare_angle (dist_pos.mpr hpx) (dist_pos.mpr hpy) (dist_triangle_right p x y)
      (dist_triangle p x y) (dist_triangle_left x y p) (less hx) (less hy)
  exact (add_le_add (add_le_add (comp ha hb hpa hpb) (comp hb hc hpb hpc))
    (comp hc ha hpc hpa)).trans (h p hp a ha b hb c hc hpa hpb hpc)

theorem ang_comm (k : ℝ) (p a b : X) : ang k p a b = ang k p b a := by
  unfold ang ratio
  rw [dist_comm a b, mul_comm (cosh _), mul_comm (sinh _)]

theorem sp (hk : 0 < k) {p a : X} (h : p ≠ a) : 0 < S k p a :=
  sinh_pos_iff.mpr (mul_pos hk (dist_pos.mpr h))

theorem ang_cont (hk : 0 < k) {p a b : X} (ha : p ≠ a) (hb : p ≠ b) :
    ContinuousAt (fun z => ang k z a b) p := by
  unfold ang ratio
  have hn : S k p a * S k p b ≠ 0 := (mul_pos (sp hk ha) (sp hk hb)).ne'
  exact ContinuousAt.arccos (ContinuousAt.div (by fun_prop) (by fun_prop) hn)

theorem cosine_eq (hk : 0 < k) {p a b : X} (ha : p ≠ a) (hb : p ≠ b) :
    C k a b = C k p a * C k p b - S k p a * S k p b * cos (ang k p a b) := by
  have hl := ratio_lower hk (dist_pos.mpr ha) (dist_pos.mpr hb)
    dist_nonneg (dist_triangle_left a b p)
  have hp := mul_pos (sp hk ha) (sp hk hb)
  have hu : ratio k (dist p a) (dist p b) (dist a b) ≤ 1 := by
    unfold ratio
    refine (div_le_iff₀ hp).mpr ?_
    have h : cosh (k * dist p a - k * dist p b) ≤ C k a b := by
      apply cosh_le_cosh.mpr
      rw [← mul_sub, abs_mul, abs_of_pos hk, abs_of_nonneg (mul_nonneg hk.le dist_nonneg)]
      rw [dist_comm p a,dist_comm p b]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le a b p) hk.le
    rw [cosh_sub] at h
    unfold C at h
    unfold S
    linarith
  unfold ang
  rw [cos_arccos hl hu]
  change C k a b = C k p a * C k p b - S k p a * S k p b *
    ((C k p a * C k p b - C k a b) / (S k p a * S k p b))
  rw [mul_div_cancel₀ _ hp.ne', sub_sub_cancel]

theorem toward (hk : 0 < k) (hg : geodesicSpace X) (hm : MidpointComparison k X)
    {p a : X} (ha : p ≠ a) :
    ∃ᶠ w in 𝓝 p, p ≠ w ∧ dist p w + dist w a = dist p a ∧
      ∀ b : X, p ≠ b → ang k p a b ≤ ang k p w b := by
  have step (n : ℕ) : ∃ w, dist p w = dist p a * (1/2:ℝ)^n ∧
      dist p w + dist w a = dist p a ∧
      ∀ b t, Hinge k p w b t → Hinge k p a b t := by
    induction n with
    | zero => exact ⟨a, by simp, by simp, fun _ _ h => h⟩
    | succ n ih =>
      obtain ⟨w,h₁,h₂,h₃⟩ := ih
      obtain ⟨z,hz,hw⟩ := mid (x := p) (y := w) hg
      rw [dist_comm w z] at hw
      refine ⟨z, by rw [hz,h₁,pow_succ]; ring, ?_,
        fun b t h => h₃ b t (extend_hinge hm hz hw h)⟩
      linarith [dist_triangle p z a,dist_triangle z w a]
  choose w hw using step
  have hlim : Tendsto w atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [dist_comm _ p, fun n => (hw n).1]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).const_mul (dist p a)
  intro h
  obtain ⟨n,hn'⟩ := (hlim.eventually h).exists
  apply hn'
  have hn : p ≠ w n := dist_pos.mp (by rw [(hw n).1]; exact mul_pos (dist_pos.mpr ha) (by positivity))
  refine ⟨hn,(hw n).2.1,fun b hb => ?_⟩
  have h := (hw n).2.2 b _ (cosine_eq hk hn hb).le
  unfold Hinge at h
  rw [cosine_eq hk ha hb] at h
  apply (strictAntiOn_cos.le_iff_ge ⟨arccos_nonneg _,arccos_le_pi _⟩
    ⟨arccos_nonneg _,arccos_le_pi _⟩).mp
  unfold ang at h
  exact le_of_mul_le_mul_left (by linarith only [h]) (mul_pos (sp hk ha) (sp hk hb))

end BoundaryEstimate.Coordinates


namespace BoundaryEstimate.Coordinates
open Filter Metric Real Globalization Sector
variable {X : Type} [MetricSpace X] {k : ℝ} {U : Set X} {n : ℕ}

noncomputable def eps : ℝ := (π/2 - arccos (1/16)) / 3

theorem eps_pos : 0 < eps := by
  have h := arccos_lt_pi_div_two.mpr (by norm_num : (0:ℝ) < 1/16)
  unfold eps
  linarith

theorem small_cos {x : ℝ} (h : π/2 - 2*eps ≤ x) (h' : x ≤ π) :
    cos x ≤ 1/16 := by
  have hl : arccos (1/16) ≤ x := by
    unfold eps at h
    linarith [arccos_lt_pi_div_two.mpr (by norm_num : (0:ℝ) < 1/16)]
  have ht := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) h' hl
  rwa [cos_arccos (by norm_num) (by norm_num)] at ht

theorem near_pi {x : ℝ} (h : π - eps ≤ x) (h' : x ≤ π) : cos x ≤ -3/4 := by
  have h₁ : arccos (-(3/4)) ≤ x := by
    rw [arccos_neg]
    have h₃ : π/6 ≤ arccos (3/4) := by
      rw [← arccos_cos (by positivity : (0:ℝ) ≤ π/6) (by linarith [pi_pos] : π/6 ≤ π)]
      apply arccos_le_arccos
      rw [cos_pi_div_six]
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg (3:ℝ)]
    unfold eps at h
    linarith [arccos_nonneg (1/16)]
  have ht := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) h' h₁
  rw [cos_arccos (by norm_num) (by norm_num)] at ht
  linarith

structure Frame (k : ℝ) (U : Set X) (p : X) (a b : Fin n → X) : Prop where
  mem : p ∈ U
  left : ∀ i, a i ∈ U
  right : ∀ i, b i ∈ U
  neL : ∀ i, p ≠ a i
  neR : ∀ i, p ≠ b i
  opp : ∀ i, π - eps < ang k p (a i) (b i)
  cross : ∀ i j, i ≠ j → ∀ u ∈ ({a i,b i} : Set X), ∀ v ∈ ({a j,b j} : Set X),
    π/2 - eps < ang k p u v

variable {p : X} {a b : Fin n → X}

theorem Frame.near (f : Frame k U p a b) (hk : 0 < k) (hu : IsOpen U) :
    ∀ᶠ z in 𝓝 p, Frame k U z a b := by
  have h₁ := eventually_all.mpr fun i => (isOpen_ne_fun continuous_id
    (continuous_const (y := a i))).mem_nhds (show p ≠ a i from f.neL i)
  have h₂ := eventually_all.mpr fun i => (isOpen_ne_fun continuous_id
    (continuous_const (y := b i))).mem_nhds (show p ≠ b i from f.neR i)
  have h₃ := eventually_all.mpr fun i =>
    (ang_cont hk (f.neL i) (f.neR i)).eventually (lt_mem_nhds (f.opp i))
  have h₄ : ∀ᶠ z in 𝓝 p, ∀ i j, i ≠ j → ∀ u ∈ ({a i,b i} : Set X),
      ∀ v ∈ ({a j,b j} : Set X), π/2 - eps < ang k z u v := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => False.elim (h hij)
    have hn (i) (u : X) (h : u ∈ ({a i,b i} : Set X)) : p ≠ u := by
      rcases h with h | h
      · exact (show u = a i from h) ▸ f.neL i
      · exact (show u = b i from h) ▸ f.neR i
    simp only [hij, ne_eq, not_false_eq_true, true_implies]
    refine ((finite_singleton _).insert _).eventually_all.mpr fun u hu =>
      ((finite_singleton _).insert _).eventually_all.mpr fun v hv => ?_
    exact (ang_cont hk (hn i u hu) (hn j v hv)).eventually (lt_mem_nhds (f.cross i j hij u hu v hv))
  filter_upwards [hu.mem_nhds f.mem,h₁,h₂,h₃,h₄] with z hz h₁ h₂ h₃ h₄
  exact ⟨hz,f.left,f.right,h₁,h₂,h₃,h₄⟩

theorem Frame.transverse (f : Frame k U p a b) (ht : Triple k U) {i j : Fin n} (hij : i ≠ j)
    {u w : X} (hu : u ∈ ({a i,b i} : Set X)) (hw : w ∈ U) (hn : p ≠ w)
    (hs : ∀ v, p ≠ v → ang k p u v ≤ ang k p w v) :
    |cos (ang k p w (a j))| ≤ 1/16 := by
  have h₁ := (f.cross i j hij u hu _ (mem_insert _ _)).le.trans (hs _ (f.neL j))
  have h₂ := (f.cross i j hij u hu _ (by simp : b j ∈ ({a j,b j} : Set X))).le.trans
    (hs _ (f.neR j))
  have h₃ := ht p f.mem w hw _ (f.left j) _ (f.right j) hn (f.neL j) (f.neR j)
  rw [ang_comm k p (b j) w] at h₃
  refine abs_le.mpr ⟨?_,small_cos (by linarith [eps_pos]) (arccos_le_pi _)⟩
  have h₄ := small_cos (show π/2 - 2*eps ≤ π - ang k p w (a j) by linarith [f.opp j])
    (sub_le_self _ (show 0 ≤ ang k p w (a j) from arccos_nonneg _))
  rw [cos_pi_sub] at h₄
  linarith

end BoundaryEstimate.Coordinates


namespace BoundaryEstimate.Coordinates
open Metric Real Sector Filter
variable {X : Type} [MetricSpace X] {k : ℝ} {U : Set X} {n : ℕ}
variable {p : X} {a b : Fin n → X}

private theorem cosh_error (hk : 0 < k) (p a w : X) {T : ℝ}
    (h : S k p w * C k p a < T/16) :
    0 ≤ (C k p w - 1) * C k p a ∧
    (C k p w - 1) * C k p a ≤ T/16 * S k p w := by
  have h₁ : 1 ≤ C k p w := one_le_cosh _
  have h₂ : 0 < C k p a := cosh_pos _
  have h₃ : C k p w - 1 ≤ S k p w ^ 2 := by rw [sc]; nlinarith
  refine ⟨mul_nonneg (sub_nonneg.mpr h₁) h₂.le,?_⟩
  have hn : 0 ≤ S k p w := sinh_nonneg_iff.mpr (mul_nonneg hk.le dist_nonneg)
  linarith only [mul_le_mul_of_nonneg_right h₃ h₂.le, mul_le_mul_of_nonneg_right h.le hn]

theorem Frame.improve (f : Frame k U p a b) (hk : 0 < k) (hu : IsOpen U) (ht : Triple k U)
    (hg : geodesicSpace X) (hm : MidpointComparison k X)
    {T : Fin n → ℝ} (hT : ∀ i, 0 < T i)
    (hw : ∀ i, 3/4 * T i < S k p (a i) ∧ S k p (a i) < 5/4 * T i)
    {y : Fin n → ℝ} {i : Fin n} (hi : C k p (a i) ≠ y i) :
    ∃ᶠ w in 𝓝 p, p ≠ w ∧
      |C k w (a i) - y i| / T i + S k p w/2 ≤ |C k p (a i) - y i| / T i ∧
      ∀ j, i ≠ j → |C k w (a j) - y j| / T j ≤ |C k p (a j) - y j| / T j + S k p w/6 := by
  let u := if C k p (a i) < y i then b i else a i
  have hpu : p ≠ u := by unfold u; split; exact f.neR i; exact f.neL i
  have hmem : u ∈ ({a i,b i} : Set X) := by unfold u; split <;> simp
  have hsmall : ∀ᶠ w in 𝓝 p, ∀ j, S k p w * C k p (a j) < T j/16 := by
    refine eventually_all.mpr fun j => ?_
    apply (isOpen_lt (f := fun w => S k p w * C k p (a j))
      (by unfold S; fun_prop) continuous_const).mem_nhds
    simp [S, hT j]
  have hsign : ∀ᶠ w in 𝓝 p, (C k p (a i) < y i → C k w (a i) < y i) ∧
      (y i < C k p (a i) → y i < C k w (a i)) := by
    have h : Continuous (fun w => C k w (a i)) := by unfold C; fun_prop
    rcases hi.lt_or_gt with h₁ | h₁
    · filter_upwards [h.continuousAt.eventually (gt_mem_nhds h₁)] with w hw
      exact ⟨fun _ => hw, fun h => False.elim (h.not_ge h₁.le)⟩
    · filter_upwards [h.continuousAt.eventually (lt_mem_nhds h₁)] with w hw
      exact ⟨fun h => False.elim (h.not_ge h₁.le), fun _ => hw⟩
  have hu₁ : ∀ᶠ w in 𝓝 p, w ∈ U := hu.mem_nhds f.mem
  refine ((toward hk hg hm hpu).and_eventually (hu₁.and (hsmall.and hsign))).mono ?_
  rintro w ⟨⟨hn,he,hang⟩,hwu,hs,hy⟩
  have hpos := sp hk hn
  refine ⟨hn,?_,?_⟩
  · have herr := cosh_error hk p (a i) w (hs i)
    have hb := mul_le_mul_of_nonneg_right (hw i).1.le hpos.le
    rcases hi.lt_or_gt with h₁ | h₁
    · have hang' := hang (a i) (f.neL i)
      rw [show u = b i by simp [u,h₁], ang_comm k p (b i)] at hang'
      have hc := near_pi ((f.opp i).le.trans hang') (arccos_le_pi _)
      rw [abs_of_neg (sub_neg.mpr (hy.1 h₁)),abs_of_neg (sub_neg.mpr h₁)]
      rw [cosine_eq hk hn (f.neL i)]
      have ht' := hT i
      field_simp
      linarith only [herr.1,hb,mul_le_mul_of_nonneg_left hc
        (mul_pos hpos (sp hk (f.neL i))).le,mul_pos (hT i) hpos]
    · rw [show u = a i by simp [u,h₁.not_gt]] at he
      have hc : C k w (a i) = C k p w * C k p (a i) - S k p w * S k p (a i) := by
        unfold C S
        rw [mul_comm (cosh _),mul_comm (sinh _),← cosh_sub,← mul_sub,
          show dist p (a i) - dist p w = dist w (a i) by linarith only [he]]
      rw [abs_of_pos (sub_pos.mpr (hy.2 h₁)),abs_of_pos (sub_pos.mpr h₁),hc]
      have ht' := hT i
      field_simp
      linarith only [herr.2,hb,mul_pos (hT i) hpos]
  · intro j hij
    have herr := cosh_error hk p (a j) w (hs j)
    have hc := abs_le.mp (f.transverse ht hij hmem hwu hn hang)
    have hp' := (mul_pos hpos (sp hk (f.neL j))).le
    have hl : |C k w (a j) - C k p (a j)| ≤ S k p w/6 * T j := by
      rw [cosine_eq hk hn (f.neL j)]
      apply abs_le.mpr
      constructor <;> linarith only [herr.1,herr.2,mul_le_mul_of_nonneg_left hc.1 hp',
        mul_le_mul_of_nonneg_left hc.2 hp',mul_le_mul_of_nonneg_left (hw j).2.le hpos.le,
        mul_pos (hT j) hpos]
    have hf := abs_sub_le (C k w (a j)) (C k p (a j)) (y j)
    have ht' := hT j
    field_simp
    linarith only [hf,hl]

end BoundaryEstimate.Coordinates


namespace BoundaryEstimate.Coordinates
open Metric Real Sector Filter
variable {X : Type} [MetricSpace X] {k : ℝ} {U : Set X} {n : ℕ}
variable {p : X} {a b : Fin n → X}

noncomputable def coords (k : ℝ) (a : Fin n → X) (p : X) (i : Fin n) := C k p (a i)

private theorem sum_improve {v u : Fin n → ℝ} {t : ℝ} (hn : n ≤ 3) (ht : 0 < t)
    {i : Fin n} (hi : v i + t/2 ≤ u i) (h : ∀ j, i ≠ j → v j ≤ u j + t/6) :
    (∑ j, v j) + t/12 < ∑ j, u j := by
  have hh : ∑ j, v j ≤ ∑ j, (u j + t/6 - if j = i then 2*t/3 else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : j = i
    · subst j
      simp only [if_true]
      linarith
    · simpa [hij] using h j (Ne.symm hij)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hh
  simp at hh
  have hn' : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right hn' ht.le]

theorem Frame.open_at [CompactSpace X] (f : Frame k U p a b) (hn : n ≤ 3)
    (hk : 0 < k) (hu : IsOpen U) (ht : Triple k U)
    (hg : geodesicSpace X) (hm : MidpointComparison k X) {W : Set X} (hW : W ∈ 𝓝 p) :
    coords k a '' W ∈ 𝓝 (coords k a p) := by
  let T := fun i => S k p (a i)
  have hT : ∀ i, 0 < T i := fun i => sp hk (f.neL i)
  let g := fun (y : Fin n → ℝ) (z : X) (i : Fin n) => |C k z (a i) - y i| / T i
  let H := fun (y : Fin n → ℝ) (z : X) => (∑ i, g y z i) + k * dist p z/12
  have hl : ∀ᶠ z in 𝓝 p, ∀ i, 3/4 * T i < S k z (a i) ∧ S k z (a i) < 5/4 * T i := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun z => S k z (a i)) := by unfold S; fun_prop
    exact (hc.tendsto p).eventually ((lt_mem_nhds (show 3/4 * T i < T i by linarith [hT i])).and
      (gt_mem_nhds (show T i < 5/4 * T i by linarith [hT i])))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hW ((f.near hk hu).and hl))
  have hc : Continuous (fun y => H y p) := by unfold H g; fun_prop
  have h₀ : H (coords k a p) p < k*r/12 := by
    simp [H,g,coords]
    positivity
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with y hy
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn ⟨p,mem_univ _⟩
    (f := H y) (by unfold H g C; fun_prop)
  have hzr : z ∈ ball p r := by
    have hz' : H y z < k*r/12 := (hz (mem_univ p)).trans_lt hy
    have hnn : 0 ≤ ∑ i, g y z i := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hT i).le
    unfold H at hz'
    rw [mem_ball,dist_comm]
    apply lt_of_mul_lt_mul_left _ hk.le
    linarith only [hz',hnn]
  obtain ⟨hzW,hf,hw⟩ := hs hzr
  refine ⟨z,hzW,?_⟩
  ext i
  change C k z (a i) = y i
  by_contra hi
  obtain ⟨w,hwz,hwi,hwj⟩ := (hf.improve hk hu ht hg hm hT hw hi).exists
  have hsum := sum_improve (v := g y w) (u := g y z) hn (sp hk hwz) hwi hwj
  have hst : k * dist z w ≤ S k z w := self_le_sinh_iff.mpr (mul_nonneg hk.le dist_nonneg)
  have hle : H y z ≤ H y w := hz (mem_univ w)
  unfold H at hle
  linarith only [hle,hsum,hst,mul_le_mul_of_nonneg_left (dist_triangle p z w) hk.le]

theorem no_three [CompactSpace X] (hk : 0 < k) (hu : IsOpen U) (ht : Triple k U)
    (hg : geodesicSpace X) (hm : MidpointComparison k X)
    (hd : dimH (univ : Set X) = 2) {a b : Fin 3 → X} (f : Frame k U p a b) : False := by
  have h := f.open_at le_rfl hk hu ht hg hm univ_mem
  rw [image_univ] at h
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  let D := diam (univ : Set X)
  have hc : ContDiff ℝ 1 (fun x : ℝ => cosh (k * x)) := by fun_prop
  obtain ⟨L,hL⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0:ℝ) D) isCompact_Icc
  have hmem (x y : X) : dist x y ∈ Icc 0 D :=
    ⟨dist_nonneg,dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)⟩
  have hl : LipschitzWith L (coords k a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (mul_nonneg L.2 dist_nonneg)).mpr
    intro i
    exact (hL.dist_le_mul _ (hmem x (a i)) _ (hmem y (a i))).trans
      (mul_le_mul_of_nonneg_left (dist_dist_dist_le_left _ _ _) L.2)
  have hbad := (dimH_mono hs).trans hl.dimH_range_le
  rw [hd, Real.dimH_ball_pi_fin _ hr] at hbad
  norm_num at hbad

end BoundaryEstimate.Coordinates


namespace BoundaryEstimate.Coordinates
open Metric Real Sector Filter
variable {X : Type} [MetricSpace X] {k : ℝ} {U : Set X} {p a b x y z : X} {δ : ℝ}

theorem cos_bend {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : 0 ≤ δ) (h : u + v ≤ π + δ) : -δ ≤ cos u + cos v := by
  rcases le_total u (π-v) with he | he
  · have hc := cos_le_cos_of_nonneg_of_le_pi hu
      (show π - v ≤ π by linarith) he
    rw [cos_pi_sub] at hc
    linarith
  · have hc := abs_le.mp (abs_cos_sub_cos_le u (π-v))
    rw [abs_of_nonneg (by linarith : 0 ≤ u - (π-v)), cos_pi_sub] at hc
    linarith

theorem opposite (ht : Triple k U) (hp : p ∈ U) (ha : a ∈ U) (hb : b ∈ U)
    (hx : x ∈ U) (hna : p ≠ a) (hnb : p ≠ b) (hnx : p ≠ x)
    (hd : 0 ≤ δ) (ho : π - δ < ang k p a b) :
    -δ ≤ cos (ang k p x a) + cos (ang k p x b) := by
  have h := ht p hp x hx a ha b hb hnx hna hnb
  rw [ang_comm k p b x] at h
  exact cos_bend (arccos_nonneg _) (arccos_nonneg _) hd (by linarith)

def ShortSide (k δ : ℝ) (a x y : X) :=
  S k x y * (C k x a + C k y a) + |S k x a - S k y a| < δ * S k x a

theorem short_eventually (hk : 0 < k) (hd : 0 < δ) (h : p ≠ a) :
    ∀ᶠ w : X × X in 𝓝 (p,p), ShortSide k δ a w.1 w.2 := by
  unfold ShortSide
  apply (isOpen_lt (by unfold C S; fun_prop) (by unfold S; fun_prop)).mem_nhds
  simpa [S] using mul_pos hd (sp hk h)

theorem ShortSide.reverse (h : ShortSide k δ a x y) (hk : 0 < k)
    (hx : x ≠ a) (hy : y ≠ a) (hn : x ≠ y) :
    cos (ang k x y a) + cos (ang k y x a) < δ := by
  have ht := cosine_eq hk hn hx
  have ht' := cosine_eq hk (Ne.symm hn) hy
  rw [show C k y x = C k x y by unfold C; rw [dist_comm],
    show S k y x = S k x y by unfold S; rw [dist_comm]] at ht'
  have hc : 1 ≤ C k x y := one_le_cosh _
  have he : C k x y - 1 ≤ S k x y ^ 2 := by rw [sc]; nlinarith
  have hp : 0 ≤ C k x a + C k y a := add_nonneg (cosh_pos _).le (cosh_pos _).le
  have ha : (S k x a - S k y a) * cos (ang k y x a) ≤ |S k x a - S k y a| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  unfold ShortSide at h
  apply lt_of_mul_lt_mul_left _ (mul_pos (sp hk hn) (sp hk hx)).le
  linarith only [ht,ht',mul_le_mul_of_nonneg_right he hp,
    mul_le_mul_of_nonneg_left ha (sp hk hn).le,mul_lt_mul_of_pos_left h (sp hk hn)]

theorem equal_cos_nonneg (hk : 0 < k) (hx : x ≠ a) (hn : x ≠ y) (h : C k x a = C k y a) :
    0 ≤ cos (ang k x y a) := by
  have he := cosine_eq hk hn hx
  have hc : 1 ≤ C k x y := one_le_cosh _
  have hp : 0 < C k x a := cosh_pos _
  apply nonneg_of_mul_nonneg_right _ (mul_pos (sp hk hn) (sp hk hx))
  linarith only [he,h, mul_le_mul_of_nonneg_right hc hp.le]

theorem mid_cos (hk : 0 < k) (hm : MidpointComparison k X)
    (hz : dist x z = dist x y/2) (hy : dist z y = dist x y/2)
    (h : x ≠ a) (hn : x ≠ y) : cos (ang k x z a) ≤ cos (ang k x y a) := by
  have hxz : x ≠ z := dist_pos.mp (by rw [hz]; exact half_pos (dist_pos.mpr hn))
  have h₁ : Hinge k x z a (cos (ang k x z a)) := (cosine_eq hk hxz h).le
  have h₂ := extend_hinge hm hz hy h₁
  unfold Hinge at h₂
  rw [cosine_eq hk hn h] at h₂
  exact le_of_mul_le_mul_left (by linarith only [h₂]) (mul_pos (sp hk hn) (sp hk h))

end BoundaryEstimate.Coordinates


namespace BoundaryEstimate.Coordinates
open Metric Real Sector Filter Globalization
variable {X : Type} [MetricSpace X] {k : ℝ} {U : Set X} {p a b x y z : X} {δ : ℝ}

noncomputable def tol := cos (π/2-eps)/8

theorem tol_pos : 0 < tol := by
  have h := eps_pos
  unfold tol
  apply div_pos _ (by norm_num)
  apply cos_pos_of_mem_Ioo
  refine ⟨?_,by linarith⟩
  unfold eps
  linarith [arccos_nonneg (1/16),pi_pos]

theorem transverse_of_cos {x : ℝ} (hx : 0 ≤ x) (h : cos x ≤ 6 * tol) :
    π / 2 - eps < x := by
  by_contra! hn
  have hc := cos_le_cos_of_nonneg_of_le_pi hx (by linarith [eps_pos, pi_pos]) hn
  have ht := tol_pos
  unfold tol at *
  linarith

def Axis (k : ℝ) (U : Set X) (a b x : X) :=
  x ∈ U ∧ x ≠ a ∧ x ≠ b ∧ π - tol < ang k x a b

theorem axis_mid_slope (hk : 0 < k) (hm : MidpointComparison k X) (ht : Triple k U)
    (ha : a ∈ U) (hb : b ∈ U) (hx : Axis k U a b x) (hy : Axis k U a b y)
    (hz : Axis k U a b z) (hn : x ≠ y)
    (hr : -tol ≤ cos (ang k x y a)) (hl : -tol ≤ cos (ang k y x a))
    (hxz : dist x z = dist x y / 2) (hzy : dist z y = dist x y / 2)
    (h₁ : ShortSide k tol a x y) (h₂ : ShortSide k tol b x y)
    (h₃ : ShortSide k tol a z x) (h₄ : ShortSide k tol b z x) :
    ∀ v ∈ ({a,b} : Set X), π/2 - eps < ang k z x v := by
  obtain ⟨hxu,hxa,hxb,hxo⟩ := hx
  obtain ⟨hyu,hya,hyb,hyo⟩ := hy
  obtain ⟨hzu,hza,hzb,_⟩ := hz
  have hxz' : x ≠ z := dist_pos.mp (by rw [hxz]; exact half_pos (dist_pos.mpr hn))
  have h₅ := h₁.reverse hk hxa hya hn
  have h₆ := h₂.reverse hk hxb hyb hn
  have h₇ := opposite ht hyu ha hb hxu hya hyb (Ne.symm hn) tol_pos.le hyo
  have h₈ := opposite ht hxu ha hb hzu hxa hxb hxz' tol_pos.le hxo
  have hu := mid_cos hk hm hxz hzy hxa hn
  have hv := mid_cos hk hm hxz hzy hxb hn
  intro v h
  apply transverse_of_cos (x := ang k z x v) (arccos_nonneg _)
  rcases h with h | h
  · rw [show v = a from h]
    linarith only [h₃.reverse hk hza hxa (Ne.symm hxz'), h₅,h₆,h₇,h₈,hr,hv,tol_pos]
  · rw [show v = b from h]
    linarith only [h₄.reverse hk hzb hxb (Ne.symm hxz'),h₅,h₈,hl,hu,tol_pos]

theorem axis_mid (hk : 0 < k) (hm : MidpointComparison k X) (ht : Triple k U)
    (ha : a ∈ U) (hb : b ∈ U) (hx : Axis k U a b x) (hy : Axis k U a b y)
    (hz : Axis k U a b z) (hn : x ≠ y)
    (he : C k x a = C k y a)
    (hxz : dist x z = dist x y / 2) (hzy : dist z y = dist x y / 2)
    (h₁ : ShortSide k tol a x y) (h₂ : ShortSide k tol b x y)
    (h₃ : ShortSide k tol a z x) (h₄ : ShortSide k tol b z x) :
    ∀ v ∈ ({a,b} : Set X), π/2 - eps < ang k z x v := by
  exact axis_mid_slope hk hm ht ha hb hx hy hz hn
    ((neg_nonpos.mpr tol_pos.le).trans (equal_cos_nonneg hk hx.2.1 hn he))
    ((neg_nonpos.mpr tol_pos.le).trans (equal_cos_nonneg hk hy.2.1 (Ne.symm hn) he.symm))
    hxz hzy h₁ h₂ h₃ h₄

theorem straight (hk : 0 < k) (h : dist z x + dist z y = dist x y)
    (hx : z ≠ x) (hy : z ≠ y) : ang k z x y = π := by
  unfold ang ratio
  rw [← h,mul_add,cosh_add]
  have hp := mul_pos (sp hk hx) (sp hk hy)
  unfold S at hp
  rw [show (cosh (k * dist z x) * cosh (k * dist z y) -
      (cosh (k * dist z x) * cosh (k * dist z y) +
        sinh (k * dist z x) * sinh (k * dist z y))) /
      (sinh (k * dist z x) * sinh (k * dist z y)) = -1 from
        (div_eq_iff hp.ne').mpr (by ring),arccos_neg_one]

variable {n : ℕ} {A B : Fin n → X}

theorem Frame.add_pair (f : Frame k U z A B) (hx : x ∈ U) (hy : y ∈ U)
    (hnx : z ≠ x) (hny : z ≠ y) (ho : π - eps < ang k z x y)
    (hc : ∀ i, ∀ u ∈ ({x,y} : Set X), ∀ v ∈ ({A i,B i} : Set X),
      π/2 - eps < ang k z u v) :
    Frame k U z (Fin.cons x A : Fin (n+1) → X) (Fin.cons y B : Fin (n+1) → X) := by
  refine ⟨f.mem,?_,?_,?_,?_,?_,?_⟩
  · exact Fin.cases hx (fun i => by simpa using f.left i)
  · exact Fin.cases hy (fun i => by simpa using f.right i)
  · exact Fin.cases hnx (fun i => by simpa using f.neL i)
  · exact Fin.cases hny (fun i => by simpa using f.neR i)
  · exact Fin.cases ho (fun i => by simpa using f.opp i)
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun h => (h rfl).elim
    · rename_i j
      intro _
      simpa using hc j
    · rename_i i
      intro _ u hu v hv
      rw [ang_comm]
      exact hc i v (by simpa using hv) u (by simpa using hu)
    · rename_i i j
      intro hij
      simpa using f.cross i j (fun he => hij (congrArg Fin.succ he))

end BoundaryEstimate.Coordinates


namespace BoundaryEstimate.Coordinates
open Metric Real Sector Filter Globalization Topology
variable {X : Type} [MetricSpace X] {k : ℝ} {U : Set X} {p : X} {A B : Fin 2 → X}

private theorem slope_lower {x y a : X} (hk : 0 < k) (hn : x ≠ y) (hxa : x ≠ a)
    (hs : S k p a / 2 ≤ S k x a)
    (h : -(tol * S k x y * (S k p a / 2)) ≤ C k x a - C k y a) :
    -tol ≤ cos (ang k x y a) := by
  apply le_of_mul_le_mul_left _ (mul_pos (sp hk hn) (sp hk hxa))
  have hc : 1 ≤ C k x y := one_le_cosh _
  have hp : 0 < C k x a := cosh_pos _
  rw [cosine_eq hk hn hxa] at h
  linarith only [h,mul_le_mul_of_nonneg_right hc hp.le,
    mul_le_mul_of_nonneg_left hs (mul_pos tol_pos (sp hk hn)).le]

def Small (k : ℝ) (A B : Fin 2 → X) (x y : X) :=
  ∀ i, ShortSide k tol (A i) x y ∧ ShortSide k tol (B i) x y

theorem Frame.boundPair [CompactSpace X] {x y z : X}
    (fz : Frame k U z A B) (hk : 0 < k) (hu : IsOpen U) (ht : Triple k U)
    (hg : geodesicSpace X) (hm : MidpointComparison k X) (hd : dimH (univ : Set X) = 2)
    (hn : x ≠ y) (hxz : dist x z = dist x y / 2) (hyz : dist y z = dist x y / 2)
    (hsx : ∀ i, Axis k U (A i) (B i) x) (hsy : ∀ i, Axis k U (A i) (B i) y)
    (hsz : ∀ i, Axis k U (A i) (B i) z)
    (sx : ∀ i, S k p (A i)/2 ≤ S k x (A i)) (sy : ∀ i, S k p (A i)/2 ≤ S k y (A i))
    (hxy : Small k A B x y) (hyx : Small k A B y x)
    (hzx₀ : Small k A B z x) (hzy₀ : Small k A B z y) :
    ∃ i, tol * S k x y * (S k p (A i) / 2) ≤ |C k x (A i) - C k y (A i)| := by
  have hzx : z ≠ x := Ne.symm (dist_pos.mp (by rw [hxz]; exact half_pos (dist_pos.mpr hn)))
  have hzy : z ≠ y := Ne.symm (dist_pos.mp (by rw [hyz]; exact half_pos (dist_pos.mpr hn)))
  have hang : π - eps < ang k z x y := by
    rw [straight hk (by rw [dist_comm z x,dist_comm z y,hxz,hyz];ring) hzx hzy]
    linarith [eps_pos]
  by_contra! he
  apply no_three hk hu ht hg hm hd
    (fz.add_pair (hsx 0).1 (hsy 0).1 hzx hzy hang ?_)
  intro i u huv
  have he' := abs_lt.mp (he i)
  have h1 := slope_lower hk hn (hsx i).2.1 (sx i)
  have h2 := slope_lower hk (Ne.symm hn) (hsy i).2.1 (sy i)
  have e₁ := h1 he'.1.le
  have e₂ := h2 (by rw [show S k y x = S k x y by unfold S; rw [dist_comm]]; linarith only [he'.2])
  rcases huv with h | h
  · rw [show u = x from h]
    exact axis_mid_slope hk hm ht (fz.left i) (fz.right i) (hsx i) (hsy i) (hsz i) hn e₁ e₂
      hxz (by rw [dist_comm z y]; exact hyz) (hxy i).1 (hxy i).2
      (hzx₀ i).1 (hzx₀ i).2
  · rw [show u = y from h]
    exact axis_mid_slope hk hm ht (fz.left i) (fz.right i) (hsy i) (hsx i) (hsz i) (Ne.symm hn)
      e₂ e₁ (by rw [dist_comm y x]; exact hyz) (by rw [dist_comm z x,dist_comm y x]; exact hxz)
      (hyx i).1 (hyx i).2 (hzy₀ i).1 (hzy₀ i).2

theorem Frame.bounds [CompactSpace X] (f : Frame k U p A B)
    (fo : ∀ i, π - tol < ang k p (A i) (B i)) (hk : 0 < k)
    (hu : IsOpen U) (ht : Triple k U) (hg : geodesicSpace X)
    (hm : MidpointComparison k X) (hd : dimH (univ : Set X) = 2) :
    ∃ R : Set X, IsOpen R ∧ p ∈ R ∧ (∀ x ∈ R, Frame k U x A B) ∧
      ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∃ i,
        tol * S k x y * (S k p (A i) / 2) ≤ |C k x (A i) - C k y (A i)| := by
  have hp : ∀ᶠ x in 𝓝 p, Frame k U x A B ∧ ∀ i, Axis k U (A i) (B i) x := by
    have h₁ := eventually_all.mpr fun i =>
      (ang_cont hk (f.neL i) (f.neR i)).eventually (lt_mem_nhds (fo i))
    filter_upwards [f.near hk hu,h₁] with x hx h
    exact ⟨hx,fun i => ⟨hx.mem,hx.neL i,hx.neR i,h i⟩⟩
  have hh : ∀ᶠ w : X × X in 𝓝 (p,p), ∀ i,
      ShortSide k tol (A i) w.1 w.2 ∧ ShortSide k tol (B i) w.1 w.2 :=
    eventually_all.mpr fun i => (short_eventually hk tol_pos (f.neL i)).and
      (short_eventually hk tol_pos (f.neR i))
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp hh
  have hnear : ∀ᶠ z in 𝓝 p, ∀ i, S k p (A i)/2 ≤ S k z (A i) := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun z => S k z (A i)) := by unfold S; fun_prop
    exact (hc.tendsto p).eventually (le_mem_nhds (half_lt_self (sp hk (f.neL i))))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hp (inter_mem hV (inter_mem hW hnear)))
  let R := ball p (r/3)
  have hsub : R ⊆ ball p r := ball_subset_ball (by linarith)
  refine ⟨R,isOpen_ball,mem_ball_self (by positivity),fun x hx => (hs (hsub hx)).1.1,?_⟩
  intro x hx y hy hn
  obtain ⟨z,hxz,hyz⟩ := mid (x := x) (y := y) hg
  have hz : z ∈ ball p r := mem_ball.mpr (by
    linarith only [hr,mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y p,hxz,
      dist_triangle_left z p x])
  obtain ⟨⟨_,hsx⟩,vx,wx,sx⟩ := hs (hsub hx)
  obtain ⟨⟨_,hsy⟩,vy,wy,sy⟩ := hs (hsub hy)
  obtain ⟨⟨fz,hsz⟩,vz,_⟩ := hs hz
  have hv : ∀ x ∈ V, ∀ y ∈ W, Small k A B x y :=
    fun x hx y hy => hVW (show (x,y) ∈ V ×ˢ W from ⟨hx,hy⟩)
  exact fz.boundPair hk hu ht hg hm hd hn hxz hyz hsx hsy hsz sx sy
    (hv x vx y wy) (hv y vy x wx) (hv z vz x wx) (hv z vz y wy)

theorem Frame.chart [CompactSpace X] (f : Frame k U p A B)
    (fo : ∀ i, π - tol < ang k p (A i) (B i)) (hk : 0 < k)
    (hu : IsOpen U) (ht : Triple k U) (hg : geodesicSpace X)
    (hm : MidpointComparison k X) (hd : dimH (univ : Set X) = 2) :
    p ∉ surfaceBoundary X := by
  obtain ⟨R,hr,hp,hf,hl⟩ := f.bounds fo hk hu ht hg hm hd
  let g : R → Fin 2 → ℝ := fun x => coords k A x
  have hopen : IsOpenMap g := by
    intro s h
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    have he : g '' s = coords k A '' (Subtype.val '' s) := by rw [image_image]
    rw [he]
    exact (hf x x.property).open_at (by decide) hk hu ht hg hm
      ((hr.isOpenMap_subtype_val s h).mem_nhds (mem_image_of_mem _ hx))
  have hinj : Function.Injective g := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ he
    apply Subtype.ext
    change x = y
    by_contra hn
    obtain ⟨i,hi⟩ := hl x hx y hy hn
    have heq : C k x (A i) = C k y (A i) := congrFun he i
    rw [heq,sub_self,abs_zero] at hi
    exact (mul_pos (mul_pos tol_pos (sp hk hn)) (half_pos (sp hk (f.neL i)))).not_ge hi
  have hc : Continuous g := continuous_pi fun i => by unfold g coords C; fun_prop
  have hEmb := IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj hopen
  let e : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ := Homeomorph.finTwoArrow
  intro h
  exact h ⟨R,e '' range g,hr,hp,
    e.isOpenMap _ hEmb.isOpen_range,⟨hEmb.toIsEmbedding.toHomeomorph.trans (e.image _)⟩⟩

end BoundaryEstimate.Coordinates


namespace BoundaryEstimate.Coordinates
open Metric Real Sector Filter Globalization
open scoped NNReal
variable {X : Type} [MetricSpace X] [CompactSpace X] {k : ℝ} {U : Set X} {p : X}

theorem local_dimension (hk : 0 < k) (hg : geodesicSpace X)
    (hm : MidpointComparison k X) (p : X) {r : ℝ} (hr : 0 < r) :
    dimH (ball p r) = dimH (univ : Set X) := by
  let D := diam (univ : Set X)
  have hd (x y : X) : dist x y ≤ D :=
    dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
  obtain ⟨f,hf,hl⟩ := midpoint_map hk hg hd hm p
  let K : ℝ≥0 := ⟨2*cosh (k*D)*exp (k*D),by positivity⟩
  have hK : AntilipschitzWith K f := AntilipschitzWith.of_le_mul_dist hl
  have hle (n : ℕ) : dimH (univ : Set X) ≤ dimH (closedBall p (D * (1/2:ℝ)^n)) := by
    induction n with
    | zero =>
      simp only [pow_zero,mul_one]
      exact dimH_mono fun x _ => mem_closedBall.mpr (hd x p)
    | succ n ih =>
      refine ih.trans ((hK.le_dimH_image _).trans (dimH_mono ?_))
      rintro _ ⟨x,hx,rfl⟩
      rw [mem_closedBall,dist_comm,hf,pow_succ]
      rw [mem_closedBall,dist_comm] at hx
      linarith
  have hlim : Tendsto (fun n : ℕ => D * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).const_mul D
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hr)).exists
  exact le_antisymm (dimH_mono (subset_univ _))
    ((hle n).trans (dimH_mono (closedBall_subset_ball hn)))

theorem nonradial (hk : 0 < k) (hg : geodesicSpace X) (hm : MidpointComparison k X)
    (hd : dimH (univ : Set X) = 2) {q : X} (hn : p ≠ q)
    (hmid : ∃ b : X, dist p q + dist q b = dist p b ∧ q ≠ b) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ ball q r, ∃ y ∈ ball q r, x ≠ y ∧ dist p x = dist p y := by
  obtain ⟨b,he,hb⟩ := hmid
  obtain ⟨γ,h₀,h₁,hγ⟩ := hg q b
  let t := min r (min (dist q b) (dist p q))
  have ht : 0 < t := lt_min hr (lt_min (dist_pos.mpr hb) (dist_pos.mpr hn))
  let δ := t/4
  have hδ : 0 < δ := by unfold δ; positivity
  have ht₁ : t ≤ r := min_le_left _ _
  have ht₂ : t ≤ dist q b := (min_le_right _ _).trans (min_le_left _ _)
  have ht₃ : t ≤ dist p q := (min_le_right _ _).trans (min_le_right _ _)
  have hγ₁ (s : ℝ) (hs : s ∈ Icc 0 (dist q b)) :
      dist (γ s) q = s ∧ dist p (γ s) = dist p q + s := by
    have h := hγ s hs 0 ⟨le_rfl,dist_nonneg⟩
    rw [h₀,sub_zero,abs_of_nonneg hs.1] at h
    have h' := hγ _ ⟨dist_nonneg,le_rfl⟩ s hs
    rw [h₁,abs_of_nonneg (sub_nonneg.mpr hs.2)] at h'
    exact ⟨h,by linarith [dist_triangle_right p b (γ s),dist_triangle_right p (γ s) q]⟩
  have h₂ := hγ₁ (t/2) ⟨by linarith,by linarith⟩
  by_contra! H
  have hs : ball (γ (t/2)) δ ⊆ γ '' Icc 0 (dist q b) := by
    intro x hx
    have hx' := mem_ball.mp hx
    have h₃ := abs_le.mp (abs_dist_sub_le x (γ (t/2)) p)
    rw [dist_comm x p,dist_comm (γ _) p,h₂.2] at h₃
    unfold δ at hx'
    have hs : dist p x - dist p q ∈ Icc 0 (dist q b) := ⟨by linarith,by linarith⟩
    have h₄ := hγ₁ _ hs
    refine ⟨dist p x - dist p q,hs,?_⟩
    by_contra hne
    exact H (γ (dist p x - dist p q)) (mem_ball.mpr (by rw [h₄.1]; linarith)) x
      (mem_ball.mpr (by linarith [dist_triangle x (γ (t/2)) q])) hne (by rw [h₄.2];ring)
  have hl : LipschitzOnWith 1 γ (Icc 0 (dist q b)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp [hγ _ hx _ hy,Real.dist_eq]
  have hbad := (dimH_mono hs).trans (hl.dimH_image_le.trans (dimH_mono (subset_univ _)))
  rw [local_dimension hk hg hm _ hδ,hd,Real.dimH_univ] at hbad
  norm_num at hbad

theorem tol_le_eps : tol ≤ eps := by
  have h := abs_le.mp (abs_cos_sub_cos_le (π/2-eps) (π/2))
  rw [cos_pi_div_two,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos eps_pos] at h
  unfold tol
  linarith [eps_pos]

end BoundaryEstimate.Coordinates


namespace BoundaryEstimate.Coordinates
open Metric Real Sector Filter Globalization
variable {X : Type} [MetricSpace X] [CompactSpace X] {k : ℝ} {U : Set X} {p : X}

theorem dense_frames (hk : 0 < k) (hg : geodesicSpace X) (hm : MidpointComparison k X)
    (hd : dimH (univ : Set X) = 2) (ht : Triple k U) (hu : U ∈ 𝓝 p) :
    ∃ z ∈ U, ∃ A B : Fin 2 → X, Frame k U z A B ∧ ∀ i, π - tol < ang k z (A i) (B i) := by
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hu
  have hb : ∃ b ∈ ball p r, p ≠ b := by
    by_contra! h
    have hs : (ball p r).Subsingleton := fun x hx y hy => (h x hx).symm.trans (h y hy)
    have h' := dimH_subsingleton hs
    rw [local_dimension hk hg hm p hr,hd] at h'
    norm_num at h'
  obtain ⟨b,hb,hpb⟩ := hb
  obtain ⟨q,hpq,hbq⟩ := mid (x := p) (y := b) hg
  have hq : q ∈ ball p r := by
    rw [mem_ball,dist_comm,hpq]
    linarith [mem_ball.mp hb,dist_comm p b]
  have hqu := mem_of_superset (isOpen_ball.mem_nhds hq) hrU
  have hqp : q ≠ p := Ne.symm (dist_pos.mp (by rw [hpq]; exact half_pos (dist_pos.mpr hpb)))
  have hqb : q ≠ b := Ne.symm (dist_pos.mp (by rw [hbq]; exact half_pos (dist_pos.mpr hpb)))
  have ho : π - tol < ang k q p b := by
    rw [straight hk (by rw [dist_comm q p,dist_comm q b,hpq,hbq];ring) hqp hqb]
    linarith [tol_pos]
  have hax : ∀ᶠ x in 𝓝 q, Axis k U p b x := by
    filter_upwards [hqu,eventually_ne_nhds hqp,eventually_ne_nhds hqb,
      (ang_cont hk hqp hqb).eventually (lt_mem_nhds ho)] with x hx hl hr hθ
    exact ⟨hx,hl,hr,hθ⟩
  have hh := (short_eventually hk tol_pos hqp).and (short_eventually hk tol_pos hqb)
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp (inter_mem hax (inter_mem hV hW))
  obtain ⟨x,hx,y,hy,hn,he⟩ := nonradial hk hg hm hd (Ne.symm hqp)
    ⟨b,by rw [dist_comm q b,hpq,hbq];ring,hqb⟩ (show 0 < s/3 by positivity)
  obtain ⟨z,hxz,hyz⟩ := mid (x := x) (y := y) hg
  have hz : z ∈ ball q s := mem_ball.mpr (by
    linarith only [hs,mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y q,hxz,
      dist_triangle_left z q x])
  have sub : ball q (s/3) ⊆ ball q s := ball_subset_ball (by linarith)
  obtain ⟨ax,vx,wx⟩ := hs' (sub hx)
  obtain ⟨ay,vy,wy⟩ := hs' (sub hy)
  obtain ⟨az,vz,_⟩ := hs' hz
  have hzx : z ≠ x := Ne.symm (dist_pos.mp (by rw [hxz]; exact half_pos (dist_pos.mpr hn)))
  have hzy : z ≠ y := Ne.symm (dist_pos.mp (by rw [hyz]; exact half_pos (dist_pos.mpr hn)))
  have hang : π - tol < ang k z x y := by
    rw [straight hk (by rw [dist_comm z x,dist_comm z y,hxz,hyz];ring) hzx hzy]
    linarith [tol_pos]
  have hv : ∀ x ∈ V, ∀ y ∈ W, ShortSide k tol p x y ∧ ShortSide k tol b x y :=
    fun x hx y hy => hVW (show (x,y) ∈ V ×ˢ W from ⟨hx,hy⟩)
  have hbU := hrU hb
  have hpU := mem_of_mem_nhds hu
  have hf : Frame k U z (fun _ : Fin 1 => p) (fun _ => b) :=
    ⟨az.1,fun _ => hpU,fun _ => hbU,fun _ => az.2.1,fun _ => az.2.2.1,
      fun _ => (sub_le_sub_left tol_le_eps _).trans_lt az.2.2.2,
      fun i j h => False.elim (h (Subsingleton.elim i j))⟩
  refine ⟨z,az.1,_,_,hf.add_pair ax.1 ay.1 hzx hzy
    ((sub_le_sub_left tol_le_eps _).trans_lt hang) ?_,?_⟩
  · intro i u huv
    have eq : C k x p = C k y p := by unfold C; rw [dist_comm x p,dist_comm y p,he]
    rcases huv with h | h
    · rw [show u = x from h]
      exact axis_mid hk hm ht hpU hbU ax ay az hn eq hxz (by rw [dist_comm z y]; exact hyz)
        (hv x vx y wy).1 (hv x vx y wy).2 (hv z vz x wx).1 (hv z vz x wx).2
    · rw [show u = y from h]
      exact axis_mid hk hm ht hpU hbU ay ax az (Ne.symm hn) eq.symm
        (by rw [dist_comm y x]; exact hyz) (by rw [dist_comm z x,dist_comm y x]; exact hxz)
        (hv y vy x wx).1 (hv y vy x wx).2 (hv z vz y wy).1 (hv z vz y wy).2
  · exact Fin.cases hang fun _ => az.2.2.2

theorem dense_plane (hg : geodesicSpace X) {κ : ℝ} (hl : lowerCurvature κ X)
    (hd : dimH (univ : Set X) = 2) : Dense (surfaceBoundary X)ᶜ := by
  intro p
  rw [_root_.mem_closure_iff]
  intro V hV hpV
  obtain ⟨U,hu,ho,ht⟩ := triple_nhds hl p
  have ht' : Triple (model κ) (U ∩ V) :=
    fun x hx a ha b hb c hc => ht x hx.1 a ha.1 b hb.1 c hc.1
  obtain ⟨z,hz,A,B,f,h⟩ := dense_frames (model_pos κ) hg (comparison hg hl) hd ht'
    (inter_mem hu (hV.mem_nhds hpV))
  exact ⟨z,hz.2,f.chart h (model_pos κ) (ho.inter hV) ht' hg (comparison hg hl) hd⟩

end BoundaryEstimate.Coordinates


namespace BoundaryEstimate.Coordinates
open Metric Real Sector Filter Globalization
variable {X : Type} [MetricSpace X] {k : ℝ} {p x y : X} {s t : ℝ}

noncomputable def ray (hg : geodesicSpace X) (p x : X) := (hg p x).choose

theorem ray_zero (hg : geodesicSpace X) (p x : X) : ray hg p x 0 = p :=
  (hg p x).choose_spec.1

theorem ray_end (hg : geodesicSpace X) (p x : X) : ray hg p x (dist p x) = x :=
  (hg p x).choose_spec.2.1

theorem ray_dist (hg : geodesicSpace X) (hs : s ∈ Icc 0 (dist p x))
    (ht : t ∈ Icc 0 (dist p x)) : dist (ray hg p x s) (ray hg p x t) = |s-t| :=
  (hg p x).choose_spec.2.2 _ hs _ ht

theorem ray_rad (hg : geodesicSpace X) (ht : t ∈ Icc 0 (dist p x)) :
    dist p (ray hg p x t) = t := by
  have he := ray_dist hg (show 0 ∈ Icc 0 (dist p x) from ⟨le_rfl,dist_nonneg⟩) ht
  rwa [ray_zero,zero_sub,abs_neg,abs_of_nonneg ht.1] at he

theorem ray_cont (hg : geodesicSpace X) (p x : X) :
    ContinuousOn (ray hg p x) (Icc 0 (dist p x)) := by
  apply LipschitzOnWith.continuousOn (K := 1)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  simp [ray_dist hg hs ht, Real.dist_eq]

theorem ray_ang (hk : 0 < k) (hg : geodesicSpace X) (hm : MidpointComparison k X)
    (hy : p ≠ y) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ dist p x) :
    ang k p (ray hg p x t) y ≤ ang k p (ray hg p x s) y := by
  let γ := ray hg p x
  have h₀ : 0 < t := hs.trans_le hst
  have hγ : ContinuousOn γ (Icc 0 t) := (ray_cont hg p x).mono (Icc_subset_Icc_right ht)
  have ht' : dist p (γ t) = t := ray_rad hg ⟨h₀.le,ht⟩
  have hs' : dist p (γ s) = s := ray_rad hg ⟨hs.le,hst.trans ht⟩
  let B := S k p y * cos (ang k p (γ t) y)
  let F := fun u => C k (γ u) y - (cosh (k*u) * C k p y - sinh (k*u) * B)
  have hc : ContinuousOn F (Icc 0 t) := by unfold F C; fun_prop
  have hf₀ : F 0 = 0 := by simp [F,γ,ray_zero]
  have hft : F t = 0 := by
    unfold F B
    rw [cosine_eq hk (dist_pos.mp (by rw [ht'];exact h₀ : 0 < dist p (γ t))) hy]
    unfold C S
    rw [ht']
    ring
  have hcomp (u r : ℝ) (hl : 0 ≤ u-r) (hu : u+r ≤ t) (hr : 0 < r) (_ : r ≤ t) :
      F (u-r) + F (u+r) ≤ 2 * c k r * F u := by
    have i₁ : u-r ∈ Icc 0 (dist p x) := ⟨hl, by linarith⟩
    have i₂ : u+r ∈ Icc 0 (dist p x) := ⟨by linarith,hu.trans ht⟩
    have i₃ : u ∈ Icc 0 (dist p x) := ⟨by linarith,by linarith⟩
    have ha : dist (γ (u-r)) (γ u) = r := by
      rw [ray_dist hg i₁ i₃,abs_of_nonpos (by linarith)]; ring
    have hd : dist (γ (u-r)) (γ (u+r)) = 2*r := by
      rw [ray_dist hg i₁ i₂,abs_of_nonpos (by linarith)]; ring
    have hb : dist (γ u) (γ (u+r)) = r := by
      rw [ray_dist hg i₃ i₂,abs_of_nonpos (by linarith)]; ring
    have he := hm (γ (u-r)) (γ (u+r)) (γ u) (by rw [ha,hd];ring) (by rw [hb,hd];ring) y
    rw [ha] at he
    unfold F C c
    rw [mul_sub k u r,mul_add k u r,cosh_sub,cosh_add,sinh_sub,sinh_add]
    linarith only [he]
  have he := min_principle hk h₀ h₀.le hc hf₀ hft.le hcomp s ⟨hs.le,hst⟩
  rw [hft] at he
  have hn : p ≠ γ s := dist_pos.mp (by rw [hs'];exact hs)
  unfold F B at he
  rw [cosine_eq hk hn hy,show cosh (k*s) = C k p (γ s) by unfold C;rw [hs'],
      show sinh (k*s) = S k p (γ s) by unfold S;rw [hs']] at he
  have hle : cos (ang k p (γ s) y) ≤ cos (ang k p (γ t) y) :=
    le_of_mul_le_mul_left (by linarith only [he]) (mul_pos (sp hk hn) (sp hk hy))
  exact (strictAntiOn_cos.le_iff_ge ⟨arccos_nonneg _,arccos_le_pi _⟩
    ⟨arccos_nonneg _,arccos_le_pi _⟩).mp hle

theorem shrink (hk : 0 < k) (hg : geodesicSpace X) (hm : MidpointComparison k X)
    (ht : 0 < t) (hx : t ≤ dist p x) (hy : t ≤ dist p y) :
    ang k p x y ≤ ang k p (ray hg p x t) (ray hg p y t) := by
  have h₁ := ray_ang hk hg hm (dist_pos.mp (ht.trans_le hy)) ht hx le_rfl
  rw [ray_end] at h₁
  have hn : p ≠ ray hg p x t := dist_pos.mp (by rw [ray_rad hg ⟨ht.le,hx⟩]; exact ht)
  have h₂ := ray_ang hk hg hm hn ht hy le_rfl
  rw [ray_end,ang_comm,ang_comm k p (ray hg p y t)] at h₂
  exact h₁.trans h₂

end BoundaryEstimate.Coordinates


namespace BoundaryEstimate.Coordinates
open Metric Real Sector Filter Globalization
variable {X : Type} [MetricSpace X] {k : ℝ} {p x y : X} {d : ℝ}

private theorem pack_square {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ f : Fin n → Fin 2 → ℝ, (∀ i j, |f i j| ≤ 1) →
      (∀ i j, i ≠ j → ∃ l, r ≤ |f i l - f j l|) → n ≤ N := by
  obtain ⟨t,_,ht,hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Fin 2 → ℝ) 1) (half_pos hr)
  let := ht.fintype
  refine ⟨Fintype.card t,fun n f hf hs => ?_⟩
  have he (i) : ∃ j : t, dist (f i) j.val < r/2 := by
    have hm : f i ∈ closedBall 0 1 := by
      rw [mem_closedBall,dist_pi_le_iff zero_le_one]
      intro j
      simpa [Real.dist_eq] using hf i j
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (hcov hm)
    exact ⟨⟨j,hj⟩,mem_ball.mp h⟩
  choose g hg using he
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hn
    obtain ⟨l,hl⟩ := hs i j hn
    have hi := hg i
    rw [hij] at hi
    have hh := dist_le_pi_dist (f i) (f j) l
    rw [Real.dist_eq] at hh
    linarith [dist_triangle_right (f i) (f j) (g j).val,hg j]
  simpa using Fintype.card_le_of_injective g hinj

theorem radial_separation (hk : 0 < k) (hx : p ≠ x) (hy : p ≠ y)
    (he : dist p x = dist p y) (hd : 0 < d) (h : d < ang k p x y) :
    √(1-cos d) * S k p x ≤ S k x y := by
  have hc := cos_le_cos_of_nonneg_of_le_pi hd.le (show ang k p x y ≤ π from arccos_le_pi _) h.le
  have hid := cosine_eq hk hx hy
  rw [show C k p y = C k p x by unfold C;rw [he],
      show S k p y = S k p x by unfold S;rw [he]] at hid
  apply le_of_sq_le_sq _ (sn hk _ _)
  rw [mul_pow,sq_sqrt (sub_nonneg.mpr (cos_le_one _)),sc k x y]
  have h₁ : 1 ≤ C k x y := one_le_cosh _
  have h₂ : C k x y ≤ C k x y ^ 2 := by nlinarith
  linarith only [h₂,sc k p x,hid,mul_le_mul_of_nonneg_left hc (sq_nonneg (S k p x))]

theorem angular_packing [CompactSpace X] (hg : geodesicSpace X)
    {κ : ℝ} (hl : lowerCurvature κ X) (hdim : dimH (univ : Set X) = 2)
    (hd : 0 < d) (hd' : d < π) :
    ∃ N : ℕ, ∀ (p : X) (n : ℕ) (a : Fin n → X), (∀ i, p ≠ a i) →
      (∀ i j, i ≠ j → d < ang (model κ) p (a i) (a j)) → n ≤ N := by
  let k := model κ
  have hk : 0 < k := model_pos κ
  have hm := comparison hg hl
  have hc : cos d < 1 := by
    simpa using strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      (show d ∈ Icc 0 π from ⟨hd.le,hd'.le⟩) hd
  have hs : 0 < √(1-cos d) := sqrt_pos.mpr (by linarith)
  obtain ⟨N,hN⟩ := pack_square (half_pos (mul_pos tol_pos hs))
  refine ⟨N,fun p n a ha hpos => ?_⟩
  have hv : ∀ᶠ q in 𝓝 p, (∀ i, q ≠ a i) ∧
      (∀ i j, i ≠ j → d < ang k q (a i) (a j)) := by
    refine (eventually_all.mpr fun i => eventually_ne_nhds (ha i)).and
      (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    exact ((ang_cont hk (ha i) (ha j)).eventually (lt_mem_nhds (hpos i j hij))).mono
      fun _ h _ => h
  obtain ⟨U,hu,ho,hu'⟩ := triple_nhds hl p
  obtain ⟨V,hV,hVo,hVp⟩ := _root_.mem_nhds_iff.mp (inter_mem hu hv)
  have ht : Triple k V := fun x hx a ha b hb c hc =>
    hu' x (hV hx).1 a (hV ha).1 b (hV hb).1 c (hV hc).1
  obtain ⟨q,hq,A,B,f,fo⟩ := dense_frames hk hg hm hdim ht (hVo.mem_nhds hVp)
  obtain ⟨R,hR,hqR,_,hb⟩ := f.bounds fo hk hVo ht hg hm hdim
  obtain ⟨r,hr,hrR⟩ := Metric.mem_nhds_iff.mp (hR.mem_nhds hqR)
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < r ∧ ∀ i, t < dist q (a i) :=
    (eventually_mem_nhdsWithin).and ((gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds |>.and
      (eventually_all.mpr fun i =>
        (gt_mem_nhds (dist_pos.mpr ((hV hq).2.1 i))).filter_mono nhdsWithin_le_nhds))
  obtain ⟨t,ht₀,htr,htd⟩ := he.exists
  let w := fun i => ray hg q (a i) t
  have hw (i) : dist q (w i) = t := ray_rad hg ⟨ht₀.le,(htd i).le⟩
  have hn (i) : q ≠ w i := dist_pos.mp (by rw [hw];exact ht₀)
  have hwR (i) : w i ∈ R := hrR (mem_ball.mpr (by rw [dist_comm,hw];exact htr))
  apply hN n (fun i j => cos (ang k q (w i) (A j))) (fun _ _ => abs_cos_le_one _)
  intro i j hij
  have ha' : d < ang k q (w i) (w j) := ((hV hq).2.2 i j hij).trans_le
    (shrink hk hg hm ht₀ (htd i).le (htd j).le)
  have hr' := radial_separation hk (hn i) (hn j) ((hw i).trans (hw j).symm) hd ha'
  have hne : w i ≠ w j := by
    intro heq
    have hpos' := (mul_pos hs (sp hk (hn i))).trans_le hr'
    simp [S,heq] at hpos'
  obtain ⟨l,hl'⟩ := hb _ (hwR i) _ (hwR j) hne
  refine ⟨l,?_⟩
  rw [cosine_eq hk (hn i) (f.neL l),cosine_eq hk (hn j) (f.neL l),
    show C k q (w j) = C k q (w i) by unfold C;rw [hw,hw],
    show S k q (w j) = S k q (w i) by unfold S;rw [hw,hw],sub_sub_sub_cancel_left,
    ← mul_sub,abs_mul,abs_of_pos (mul_pos (sp hk (hn i)) (sp hk (f.neL l))),abs_sub_comm] at hl'
  apply le_of_mul_le_mul_left _ (mul_pos (sp hk (hn i)) (sp hk (f.neL l)))
  linarith only [hl', mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' tol_pos.le)
    (sp hk (f.neL l)).le]

end BoundaryEstimate.Coordinates


/-! 初始夹角、方向空间的完备化及缩放距离的极限。 -/

namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates
variable {X : Type} [MetricSpace X] {k : ℝ} {p x y : X} {s t u v : ℝ}
variable {hg : geodesicSpace X}

noncomputable def angles (k : ℝ) (hg : geodesicSpace X) (p x y : X) : Set ℝ :=
  {a | ∃ s ∈ Ioc 0 (dist p x), ∃ t ∈ Ioc 0 (dist p y),
    ang k p (ray hg p x s) (ray hg p y t) = a}

noncomputable def angle (k : ℝ) (hg : geodesicSpace X) (p x y : X) :=
  sSup (angles k hg p x y)

theorem ang_mem (k : ℝ) (hg : geodesicSpace X) (hx : p ≠ x) (hy : p ≠ y) :
    ang k p x y ∈ angles k hg p x y :=
  ⟨_,⟨dist_pos.mpr hx,le_rfl⟩,_,⟨dist_pos.mpr hy,le_rfl⟩,by rw [ray_end,ray_end]⟩

theorem ang_bdd (k : ℝ) (hg : geodesicSpace X) (p x y : X) :
    ∀ a ∈ angles k hg p x y, a ≤ π := by
  rintro _ ⟨_,_,_,_,rfl⟩
  exact arccos_le_pi _

theorem ang_le (k : ℝ) (hg : geodesicSpace X) (hx : p ≠ x) (hy : p ≠ y) :
    ang k p x y ≤ angle k hg p x y :=
  le_csSup ⟨π,ang_bdd k hg p x y⟩ (ang_mem k hg hx hy)

theorem bounds (k : ℝ) (hg : geodesicSpace X) (hx : p ≠ x) (hy : p ≠ y) :
    angle k hg p x y ∈ Icc 0 π :=
  ⟨(arccos_nonneg _).trans (ang_le k hg hx hy),
    csSup_le ⟨_,ang_mem k hg hx hy⟩ (ang_bdd k hg p x y)⟩

theorem symm (k : ℝ) (hg : geodesicSpace X) (p x y : X) :
    angle k hg p x y = angle k hg p y x := by
  have sub (x y : X) : angles k hg p x y ⊆ angles k hg p y x := by
    rintro _ ⟨s,hs,t,ht,rfl⟩
    exact ⟨t,ht,s,hs,ang_comm _ _ _ _⟩
  exact congrArg sSup (Subset.antisymm (sub x y) (sub y x))

theorem ne_ray (hg : geodesicSpace X) (h : s ∈ Ioc 0 (dist p x)) : p ≠ ray hg p x s :=
  dist_pos.mp (by rw [ray_rad hg ⟨h.1.le,h.2⟩];exact h.1)

theorem smaller (hk : 0 < k) (hg : geodesicSpace X) (hm : MidpointComparison k X)
    (hs : s ∈ Ioc 0 (dist p x)) (ht : t ∈ Ioc 0 (dist p y))
    (hu : u ∈ Ioc 0 s) (hv : v ∈ Ioc 0 t) :
    ang k p (ray hg p x s) (ray hg p y t) ≤ ang k p (ray hg p x u) (ray hg p y v) := by
  apply (ray_ang hk hg hm (ne_ray hg ht) hu.1 hu.2 hs.2).trans
  rw [ang_comm,ang_comm k p (ray hg p x u)]
  exact ray_ang hk hg hm (ne_ray hg ⟨hu.1,hu.2.trans hs.2⟩) hv.1 hv.2 ht.2

theorem ev_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), a*t ∈ Ioc 0 b := by
  have h : Tendsto (fun t => a*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! ((continuous_const (y := a)).mul continuous_id |>.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds hb)] with t ht ht'
  exact ⟨mul_pos ha ht,ht'.le⟩

theorem tendsto_angle (hk : 0 < k) (hg : geodesicSpace X) (hm : MidpointComparison k X)
    (hx : p ≠ x) (hy : p ≠ y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t => ang k p (ray hg p x (a*t)) (ray hg p y (b*t)))
      (𝓝[>] (0:ℝ)) (𝓝 (angle k hg p x y)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨_,⟨s,hs,t,ht,rfl⟩,h⟩ := exists_lt_of_lt_csSup
      (show (angles k hg p x y).Nonempty from ⟨_,ang_mem k hg hx hy⟩) hc
    filter_upwards [ev_mul ha hs.1,ev_mul hb ht.1] with w hw hw'
    exact h.trans_le (smaller hk hg hm hs ht hw hw')
  · intro c hc
    filter_upwards [ev_mul ha (dist_pos.mpr hx),ev_mul hb (dist_pos.mpr hy)] with w hw hw'
    exact lt_of_le_of_lt (le_csSup ⟨π,ang_bdd k hg p x y⟩ ⟨_,hw,_,hw',rfl⟩) hc

theorem zero (hk : 0 < k) (hg : geodesicSpace X) (hm : MidpointComparison k X)
    (hx : p ≠ x) : angle k hg p x x = 0 := by
  apply tendsto_nhds_unique (tendsto_angle hk hg hm hx hx zero_lt_one zero_lt_one)
  apply tendsto_const_nhds.congr'
  filter_upwards [ev_mul zero_lt_one (dist_pos.mpr hx)] with t ht
  let w := ray hg p x (1*t)
  have hn : p ≠ w := ne_ray hg ht
  have he := cosine_eq hk hn hn
  rw [show C k w w = 1 by simp [C]] at he
  have hcos : cos (ang k p w w) = 1 := by
    apply mul_left_cancel₀ (mul_pos (sp hk hn) (sp hk hn)).ne'
    linarith only [he, sc k p w]
  exact strictAntiOn_cos.injOn (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    (show ang k p w w ∈ Icc 0 π from ⟨arccos_nonneg _,arccos_le_pi _⟩)
    (cos_zero.trans hcos.symm)

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates
variable {X : Type} [MetricSpace X] {k : ℝ} {p x y z : X}

noncomputable def Q (a b θ : ℝ) := a^2 + b^2 - 2*a*b*cos θ

noncomputable def sh (t : ℝ) : ℝ := if t = 0 then 1 else sinh t / t

theorem sh_lim : Tendsto sh (𝓝 0) (𝓝 1) := by
  have h := (hasDerivAt_sinh 0).tendsto_slope_zero
  simp only [zero_add,sinh_zero,sub_zero,smul_eq_mul,cosh_zero] at h
  have hc : ContinuousAt sh 0 := by
    rw [continuousAt_iff_punctured_nhds]
    rw [show sh 0 = 1 by simp [sh]]
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [sh,show x ≠ 0 from hx,div_eq_inv_mul]
  simpa [show sh 0 = 1 by simp [sh]] using hc.tendsto

theorem sh_eq (x : ℝ) : sinh x = x * sh x := by
  by_cases h : x = 0
  · simp [h]
  · rw [sh,if_neg h,mul_div_cancel₀ _ h]

theorem ch_eq (x : ℝ) : 2*(cosh x - 1) = (x * sh (x/2))^2 := by
  have hid : x * sh (x/2) = 2 * sinh (x/2) := by rw [sh_eq];ring
  rw [hid]
  have h := cosh_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cosh_sq] at h
  linarith only [h]

theorem qid (hk : 0 < k) (hx : p ≠ x) (hy : p ≠ y) {r : ℝ} (hr : 0 < r) :
    (dist x y/r)^2 =
      (((dist p x/r - dist p y/r) * sh (k*(dist p x-dist p y)/2))^2 +
       2*((dist p x/r)*sh (k*dist p x))*((dist p y/r)*sh (k*dist p y))*
         (1-cos (ang k p x y))) / (sh (k*dist x y/2))^2 := by
  have hpos : 0 < sh (k*dist x y/2) := by
    by_cases hh : x = y
    · simp [hh,sh]
    · have ht : 0 < k * dist x y/2 := half_pos (mul_pos hk (dist_pos.mpr hh))
      rw [sh,if_neg ht.ne']
      exact div_pos (sinh_pos_iff.mpr ht) ht
  have h := cosine_eq hk hx hy
  unfold C S at h
  have h₁ := ch_eq (k*dist x y)
  have h₂ := ch_eq (k*(dist p x - dist p y))
  rw [show k*(dist p x - dist p y) = k*dist p x - k*dist p y by ring,cosh_sub] at h₂
  rw [← mul_sub] at h₂
  rw [sh_eq (k*dist p x),sh_eq (k*dist p y)] at h h₂
  rw [eq_div_iff (sq_pos_of_pos hpos).ne']
  field_simp
  apply mul_left_cancel₀ (sq_pos_of_pos hk).ne'
  rw [mul_comm (dist x y) k]
  linarith only [h,h₁,h₂]

theorem qlim {ι : Type*} {l : Filter ι} {r : ι → ℝ} {x y : ι → X} {a b θ : ℝ}
    (hk : 0 < k) (hr : Tendsto r l (𝓝 0)) (hr' : ∀ᶠ i in l, 0 < r i)
    (hx : ∀ᶠ i in l, p ≠ x i) (hy : ∀ᶠ i in l, p ≠ y i)
    (ha : Tendsto (fun i => dist p (x i)/r i) l (𝓝 a))
    (hb : Tendsto (fun i => dist p (y i)/r i) l (𝓝 b))
    (hc : Tendsto (fun i => ang k p (x i) (y i)) l (𝓝 θ)) :
    Tendsto (fun i => (dist (x i) (y i)/r i)^2) l (𝓝 (Q a b θ)) := by
  have ht {f : ι → ℝ} {u : ℝ} (h : Tendsto (fun i => f i/r i) l (𝓝 u)) :
      Tendsto f l (𝓝 0) := by
    have h₁ := h.mul hr
    rw [mul_zero] at h₁
    apply h₁.congr'
    filter_upwards [hr'] with i hi using div_mul_cancel₀ _ hi.ne'
  have h₁ := ht (f := fun i => dist p (x i)) ha
  have h₂ := ht (f := fun i => dist p (y i)) hb
  have h₃ : Tendsto (fun i => dist (x i) (y i)) l (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun i => dist_triangle_left _ _ p)
      (by simpa using h₁.add h₂)
  have t₁ := sh_lim.comp (show Tendsto (fun i => k*dist p (x i)) l (𝓝 0) by
    simpa using h₁.const_mul k)
  have t₂ := sh_lim.comp (show Tendsto (fun i => k*dist p (y i)) l (𝓝 0) by
    simpa using h₂.const_mul k)
  have t₃ := sh_lim.comp (show Tendsto (fun i => k*(dist p (x i) - dist p (y i))/2) l (𝓝 0) by
    simpa using ((h₁.sub h₂).const_mul k).div_const 2)
  have t₄ := sh_lim.comp (show Tendsto (fun i => k*dist (x i) (y i)/2) l (𝓝 0) by
    simpa using (h₃.const_mul k).div_const 2)
  have h := ((((ha.sub hb).mul t₃).pow 2).add
    ((((ha.mul t₁).const_mul 2).mul (hb.mul t₂)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub ((continuous_cos.tendsto θ).comp hc)))).div
      (t₄.pow 2) (by norm_num)
  rw [show ((a-b)*1)^2 + 2*(a*1)*(b*1)*(1-cos θ) = Q a b θ by unfold Q;ring,
    one_pow,div_one] at h
  refine h.congr' ?_
  filter_upwards [hr',hx,hy] with i hi hxi hyi using (qid hk hxi hyi hi).symm

theorem ray_qlim (hk : 0 < k) (hg : geodesicSpace X) (hm : MidpointComparison k X)
    (hx : p ≠ x) (hy : p ≠ y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t => (dist (ray hg p x (a*t)) (ray hg p y (b*t))/t)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (Q a b (angle k hg p x y))) := by
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have h {x : X} (hx : p ≠ x) {a : ℝ} (ha : 0 < a) :
      Tendsto (fun t => dist p (ray hg p x (a*t))/t) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [ev_mul ha (dist_pos.mpr hx),hr] with t ht h₀
    rw [ray_rad hg ⟨ht.1.le,ht.2⟩,mul_div_cancel_right₀ _ h₀.ne']
  exact qlim hk nhdsWithin_le_nhds hr ((ev_mul ha (dist_pos.mpr hx)).mono
      (fun _ h => ne_ray hg h)) ((ev_mul hb (dist_pos.mpr hy)).mono (fun _ h => ne_ray hg h))
    (h hx ha) (h hy hb) (tendsto_angle hk hg hm hx hy ha hb)

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates
variable {X : Type} [MetricSpace X] {k : ℝ} {p x y z : X}

private theorem angle_arith (A B D : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : D ≤ π)
    (h : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → Q a b D ≤ 2*Q a c A + 2*Q c b B) :
    D ≤ A + B := by
  by_contra! hbad
  let u := A + (D-A-B)/4
  let v := B + (D-A-B)/4
  have hu : 0 < u := by unfold u; linarith
  have hv : 0 < v := by unfold v; linarith
  have hd' : u+v < D := by unfold u v;linarith
  have hu' := sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hv' := sin_pos_of_pos_of_lt_pi hv (by linarith)
  have hw := sin_pos_of_pos_of_lt_pi (add_pos hu hv) (hd'.trans_le hd)
  have hs := h (sin v) (sin u) (sin (u+v)/2) hv' hu' (half_pos hw)
  have h₁ := cos_le_cos_of_nonneg_of_le_pi ha (show u ≤ π by linarith) (by unfold u;linarith)
  have h₂ := cos_le_cos_of_nonneg_of_le_pi hb (show v ≤ π by linarith) (by unfold v;linarith)
  have h₃ := strictAntiOn_cos (show u+v ∈ Icc 0 π from ⟨(add_pos hu hv).le,hd'.le.trans hd⟩)
    (show D ∈ Icc 0 π from ⟨by linarith,hd⟩) hd'
  have a₁ := mul_le_mul_of_nonneg_left h₁ (mul_pos hv' hw).le
  have a₂ := mul_le_mul_of_nonneg_left h₂ (mul_pos hu' hw).le
  have a₃ := mul_lt_mul_of_pos_left h₃ (mul_pos hu' hv')
  unfold Q at hs
  rw [sin_add u v] at hs a₁ a₂
  rw [cos_add] at a₃
  linarith only [hs,a₁,a₂,a₃,congrArg (fun x => sin v ^ 2 * x) (sin_sq_add_cos_sq u),
    congrArg (fun x => sin u ^ 2 * x) (sin_sq_add_cos_sq v)]

theorem triangle (hk : 0 < k) (hg : geodesicSpace X) (hm : MidpointComparison k X)
    (hx : p ≠ x) (hy : p ≠ y) (hz : p ≠ z) :
    angle k hg p x z ≤ angle k hg p x y + angle k hg p y z := by
  apply angle_arith _ _ _ (bounds k hg hx hy).1 (bounds k hg hy hz).1 (bounds k hg hx hz).2
  intro a b c ha hb hc
  refine le_of_tendsto_of_tendsto (ray_qlim hk hg hm hx hz ha hb)
    (((ray_qlim hk hg hm hx hy ha hc).const_mul 2).add
      ((ray_qlim hk hg hm hy hz hc hb).const_mul 2)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  let i := ray hg p x (a*t)
  let j := ray hg p y (c*t)
  let l := ray hg p z (b*t)
  have hs := pow_le_pow_left₀ (div_nonneg dist_nonneg ht'.le)
    (div_le_div_of_nonneg_right (dist_triangle i j l) ht'.le) 2
  rw [add_div] at hs
  change (dist i l/t)^2 ≤ 2*(dist i j/t)^2 + 2*(dist j l/t)^2
  linarith only [hs,sq_nonneg (dist i j/t - dist j l/t)]

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates UniformSpace
variable {X : Type} [MetricSpace X] {k : ℝ} {p : X}

structure Endpt (p : X) (hk : 0 < k) (hg : geodesicSpace X)
    (hm : MidpointComparison k X) where
  point : X
  ne : p ≠ point

variable {hk : 0 < k} {hg : geodesicSpace X} {hm : MidpointComparison k X}

noncomputable instance : PseudoMetricSpace (Endpt p hk hg hm) where
  dist u v := angle k hg p u.point v.point
  dist_self u := zero hk hg hm u.ne
  dist_comm u v := symm k hg p u.point v.point
  dist_triangle u v w := triangle hk hg hm u.ne v.ne w.ne

abbrev Link (p : X) (hk : 0 < k) (hg : geodesicSpace X) (hm : MidpointComparison k X) :=
  Completion (Endpt p hk hg hm)

theorem link_le_pi (u v : Link p hk hg hm) : dist u v ≤ π := by
  refine Completion.induction_on₂ u v (isClosed_le (by fun_prop) continuous_const) ?_
  intro x y
  rw [Completion.dist_eq]
  exact (bounds k hg x.ne y.ne).2

theorem totally_bounded_of_pack {Y : Type} [PseudoMetricSpace Y]
    (h : ∀ d : ℝ, 0 < d → d < π → ∃ N : ℕ, ∀ (n : ℕ) (f : Fin n → Y),
      (∀ i j, i ≠ j → d < dist (f i) (f j)) → n ≤ N) : TotallyBounded (univ : Set Y) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  by_contra! hbad
  let d := min (ε/2) (π/2)
  obtain ⟨N,hN⟩ := h d (lt_min (half_pos hε) (half_pos pi_pos))
    ((min_le_right _ _).trans_lt (half_lt_self pi_pos))
  have aux (n : ℕ) : ∃ f : Fin n → Y, ∀ i j, i ≠ j → d < dist (f i) (f j) := by
    induction n with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨f,hf⟩ := ih
      obtain ⟨y,_,hy⟩ := not_subset.mp (hbad (range f) (finite_range f))
      have hdist (i) : d < dist y (f i) := by
        apply lt_of_lt_of_le ((min_le_left _ _).trans_lt (half_lt_self hε))
        exact le_of_not_gt fun hlt => hy (mem_iUnion₂.mpr ⟨_,mem_range_self i,mem_ball.mpr hlt⟩)
      refine ⟨Fin.cons y f,?_⟩
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun hn => (hn rfl).elim
      · rename_i j
        exact fun _ => hdist j
      · rename_i i
        intro _
        simpa [dist_comm] using hdist i
      · rename_i i j
        exact fun hij => hf i j (fun he => hij (congrArg Fin.succ he))
  obtain ⟨f,hf⟩ := aux (N+1)
  exact (Nat.not_succ_le_self _) (hN _ f hf)

theorem link_compact [CompactSpace X] {κ : ℝ}
    (hg : geodesicSpace X) (hl : lowerCurvature κ X) (hd : dimH (univ : Set X) = 2) (p : X) :
    CompactSpace (Link p (model_pos κ) hg (comparison hg hl)) := by
  let E := Endpt p (model_pos κ) hg (comparison hg hl)
  have htb : TotallyBounded (univ : Set E) := by
    refine totally_bounded_of_pack fun d hd' hup => ?_
    obtain ⟨N,hN⟩ := angular_packing hg hl hd hd' hup
    refine ⟨N,fun n f hf => ?_⟩
    have h₁ (i : Fin n) := ev_mul zero_lt_one (dist_pos.mpr (f i).ne)
    have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → d <
        ang (model κ) p (ray hg p (f i).point (1*t)) (ray hg p (f j).point (1*t)) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      have h₃ := tendsto_angle (model_pos κ) hg (comparison hg hl) (f i).ne (f j).ne
        zero_lt_one zero_lt_one
      exact (h₃.eventually (lt_mem_nhds (hf i j hij))).mono fun _ h _ => h
    obtain ⟨t,ht₁,ht₂⟩ := ((eventually_all.mpr h₁).and h₂).exists
    exact hN p n (fun i => ray hg p (f i).point (1*t)) (fun i => ne_ray hg (ht₁ i)) ht₂
  have hh := htb.image (Completion.coe_isometry (α := E)).uniformContinuous
  rw [image_univ] at hh
  have hcl := hh.closure
  rw [Completion.denseRange_coe.closure_range] at hcl
  exact ⟨isCompact_iff_totallyBounded_isComplete.mpr ⟨hcl,isComplete_univ⟩⟩

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates UniformSpace
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {p x y : X}
    {hg : geodesicSpace X}

/-- The completed set of directions seen from a fixed point. -/
structure Polar (k : ℝ) (hg : geodesicSpace X) (p : X) (L : Type) [MetricSpace L] where
  pos : 0 < k
  mid : MidpointComparison k X
  dir : X → L
  realizes : ∀ x y, p ≠ x → p ≠ y → dist (dir x) (dir y) = angle k hg p x y
  dense : DenseRange (fun x : {x : X // p ≠ x} => dir x.val)
  diam : ∀ u v : L, dist u v ≤ π

theorem polar_exists [CompactSpace X] (hg : geodesicSpace X)
    {κ : ℝ} (hl : lowerCurvature κ X) (hd : dimH (univ : Set X) = 2) (p : X) :
    ∃ (L : Type) (_ : MetricSpace L) (_ : CompactSpace L),
      Nonempty (Polar (model κ) hg p L) := by
  classical
  have hex : ∃ x, p ≠ x := by
    by_contra! h
    have hs : (univ : Set X).Subsingleton := fun x _ y _ => (h x).symm.trans (h y)
    have h₀ := dimH_subsingleton hs
    rw [hd] at h₀
    norm_num at h₀
  obtain ⟨x,hx⟩ := hex
  let E := Endpt p (model_pos κ) hg (comparison hg hl)
  let g : X → E := fun y => if h : p ≠ y then ⟨y,h⟩ else ⟨x,hx⟩
  let d : X → Completion E := fun y => (g y : Completion E)
  refine ⟨Completion E, inferInstance, link_compact hg hl hd p,
    ⟨⟨model_pos κ,comparison hg hl,d,?_,?_,link_le_pi⟩⟩⟩
  · intro a b ha hb
    unfold d
    rw [Completion.dist_eq]
    change angle _ _ _ (g a).point (g b).point = _
    simp [g,ha,hb]
  · apply (Completion.denseRange_coe (α := E)).mono
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨y.point,y.ne⟩,by simp [d,g,y.ne];rfl⟩

theorem angle_on_ray (hk : 0 < k) (hg : geodesicSpace X) (hm : MidpointComparison k X)
    {U : Set X} (ht : Triple k U) {r t : ℝ} (hu : ball p r ⊆ U) (h : 0 < t)
    (hr : 2*t < r) (hx : 2*t ≤ dist p x) :
    angle k hg p x (ray hg p x t) = 0 := by
  let w := ray hg p x t
  let b := ray hg p x (2*t)
  have ht₀ : t ∈ Icc 0 (dist p x) := ⟨h.le,by linarith⟩
  have hb : 2*t ∈ Icc 0 (dist p x) := ⟨by linarith,hx⟩
  have hpw : dist p w = t := ray_rad hg ht₀
  have hpb : dist p b = 2*t := ray_rad hg hb
  have hwb : dist w b = t := by
    rw [ray_dist hg ht₀ hb,abs_of_nonpos (by linarith)];ring
  have hwu := hu (show w ∈ ball p r by rw [mem_ball,dist_comm,hpw];linarith)
  have hbu := hu (show b ∈ ball p r by rw [mem_ball,dist_comm,hpb];linarith)
  have hne : w ≠ b := dist_pos.mp (by rw [hwb];exact h)
  have hfr : ∀ᶠ s in 𝓝[>] (0:ℝ), ray hg p x s = ray hg p w s := by
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds h).filter_mono nhdsWithin_le_nhds]
      with s hs hs'
    have hs₀ : 0 < s := hs
    have hi : s ∈ Icc 0 (dist p x) := ⟨hs₀.le,hs'.le.trans ht₀.2⟩
    have hj : s ∈ Icc 0 (dist p w) := ⟨hs₀.le,hpw.symm ▸ hs'.le⟩
    let u := ray hg p x s
    let v := ray hg p w s
    have hu' : dist p u = s := ray_rad hg hi
    have hv' : dist p v = s := ray_rad hg hj
    have hux : dist w u = t-s := by rw [ray_dist hg ht₀ hi,abs_of_pos (sub_pos.mpr hs')]
    have hvx : dist w v = t-s := by
      have hh := ray_dist hg (show dist p w ∈ Icc 0 (dist p w) from ⟨dist_nonneg,le_rfl⟩) hj
      rwa [ray_end,hpw,abs_of_pos (sub_pos.mpr hs')] at hh
    have hnu : w ≠ u := dist_pos.mp (by rw [hux];linarith)
    have hnv : w ≠ v := dist_pos.mp (by rw [hvx];linarith)
    have hh := ht w hwu u (hu (mem_ball.mpr (by rw [dist_comm,hu'];linarith))) v
      (hu (mem_ball.mpr (by rw [dist_comm,hv'];linarith))) b hbu hnu hnv hne
    rw [straight hk (by linarith [dist_triangle_left v b w,dist_triangle p v b]) hnv hne,
        straight hk (by linarith [dist_triangle_left b u w,dist_triangle_right p b u]) hne hnu] at hh
    have ht' : ang k w u v = 0 := le_antisymm (by linarith only [hh]) (arccos_nonneg _)
    have hh' := cosine_eq hk hnu hnv
    rw [ht',cos_zero,show C k w u = C k w v by unfold C;rw [hux,hvx],
        show S k w u = S k w v by unfold S;rw [hux,hvx]] at hh'
    by_contra hneq
    have hg' : 1 < C k u v := one_lt_cosh.mpr (mul_pos hk (dist_pos.mpr hneq)).ne'
    linarith only [hg',hh',sc k w v]
  have hx' : p ≠ x := dist_pos.mp (by linarith)
  have hw' : p ≠ w := dist_pos.mp (by linarith)
  have he := tendsto_angle hk hg hm hx' hw' zero_lt_one zero_lt_one
  have he' := tendsto_angle hk hg hm hx' hx' zero_lt_one zero_lt_one
  rw [zero hk hg hm hx'] at he'
  apply tendsto_nhds_unique he
  apply he'.congr'
  filter_upwards [hfr] with s hs
  simp only [one_mul,hs]

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {p : X}
    {hg : geodesicSpace X} {ι : Type*} {l : Filter ι}

theorem ultra_exists {Y : Type*} [TopologicalSpace Y] (F : Ultrafilter ι) {s : Set Y}
    (hs : IsCompact s) (f : ι → Y) (hf : ∀ᶠ i in (F : Filter ι), f i ∈ s) :
    ∃ y ∈ s, Tendsto f F (𝓝 y) :=
  hs.ultrafilter_le_nhds' (F.map f) hf

theorem ultra_compact {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (F : Ultrafilter ι)
    (f : ι → Y) : ∃ y, Tendsto f F (𝓝 y) :=
  ⟨(F.map f).lim,(F.map f).le_nhds_lim⟩

structure Scale (l : Filter ι) where
  r : ι → ℝ
  small : Tendsto r l (𝓝 0)
  pos : ∀ᶠ i in l, 0 < r i

theorem Scale.right (s : Scale l) : Tendsto s.r l (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨s.small,s.pos⟩

def Scale.atFilter (s : Scale l) {g : Filter ι} (h : g ≤ l) : Scale g :=
  ⟨s.r,s.small.mono_left h,s.pos.filter_mono h⟩

structure At (P : Polar k hg p L) (s : Scale l) (x : ι → X) (a : ℝ) (u : L) : Prop where
  positive : 0 < a
  radial : Tendsto (fun i => dist p (x i)/s.r i) l (𝓝 a)
  direction : Tendsto (fun i => P.dir (x i)) l (𝓝 u)

variable {P : Polar k hg p L} {s : Scale l} {x y : ι → X} {a b : ℝ} {u v : L}

theorem At.mono (h : At P s x a u) {g : Filter ι} (hle : g ≤ l) :
    At P (s.atFilter hle) x a u :=
  ⟨h.positive,h.radial.mono_left hle,h.direction.mono_left hle⟩

theorem At.ne (h : At P s x a u) : ∀ᶠ i in l, p ≠ x i := by
  filter_upwards [h.radial.eventually (lt_mem_nhds h.positive)] with i hi
  intro he
  simp [he] at hi

theorem At.tends (h : At P s x a u) : Tendsto x l (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h' := h.radial.mul s.small
  rw [mul_zero] at h'
  apply h'.congr'
  filter_upwards [s.pos] with i hi
  rw [dist_comm,div_mul_cancel₀ _ hi.ne']

noncomputable def chord (a b θ : ℝ) := √(Q a b θ)

theorem chord_self (a : ℝ) : chord a a 0 = 0 := by
  unfold chord Q
  rw [cos_zero,show a^2 + a^2 - 2*a*a*1 = 0 by ring,sqrt_zero]

theorem chord_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (θ : ℝ) : chord a b θ ^ 2 = Q a b θ := by
  unfold chord Q
  apply sq_sqrt
  linarith only [sq_nonneg (a-b),mul_le_mul_of_nonneg_left (cos_le_one θ) (mul_nonneg ha hb)]

theorem chord_mono (ha : 0 < a) (hb : 0 < b) {θ φ : ℝ} (ht : 0 ≤ θ) (hp : φ ≤ π)
    (h : θ ≤ φ) : chord a b θ ≤ chord a b φ := by
  apply sqrt_le_sqrt
  unfold Q
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi ht hp h)
    (by positivity)) _

theorem of_sq_tendsto (s : Scale l) {x y : ι → X} {q : ℝ}
    (h : Tendsto (fun i => (dist (x i) (y i)/s.r i)^2) l (𝓝 q)) :
    Tendsto (fun i => dist (x i) (y i)/s.r i) l (𝓝 (√q)) := by
  apply h.sqrt.congr'
  filter_upwards [s.pos] with i hi using sqrt_sq (div_nonneg dist_nonneg hi.le)

theorem At.ultra_upper {F : Ultrafilter ι} {s : Scale (F : Filter ι)}
    (hx : At P s x a u) (hy : At P s y b v) :
    ∃ d ≤ chord a b (dist u v), Tendsto (fun i => dist (x i) (y i)/s.r i) F (𝓝 d) := by
  obtain ⟨θ,hθ,h⟩ := ultra_exists F (isCompact_Icc (a := (0:ℝ)) (b := π))
    (fun i => ang k p (x i) (y i)) (Eventually.of_forall fun _ => ⟨arccos_nonneg _,arccos_le_pi _⟩)
  have hle : θ ≤ dist u v := by
    apply le_of_tendsto_of_tendsto h (hx.direction.dist hy.direction)
    filter_upwards [hx.ne,hy.ne] with i hi hj
    rw [P.realizes _ _ hi hj]
    exact ang_le k hg hi hj
  exact ⟨chord a b θ,chord_mono hx.positive hy.positive hθ.1 (P.diam u v) hle,
    of_sq_tendsto s (qlim P.pos s.small s.pos hx.ne hy.ne hx.radial hy.radial h)⟩

theorem Polar.along (P : Polar k hg p L) (s : Scale l) {U : Set X} (ht : Triple k U)
    (hu : U ∈ 𝓝 p) {x : X} (hx : p ≠ x) (ha : 0 < a) :
    At P s (fun i => ray hg p x (a*s.r i)) a (P.dir x) := by
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hu
  have he := s.right.eventually (ev_mul ha (dist_pos.mpr hx))
  refine ⟨ha,tendsto_const_nhds.congr' ?_,tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [he,s.pos] with i hi hi'
    rw [ray_rad hg ⟨hi.1.le,hi.2⟩,mul_div_cancel_right₀ _ hi'.ne']
  · have hh : Tendsto (fun i => 2*(a*s.r i)) l (𝓝 0) := by
      simpa using (s.small.const_mul a).const_mul 2
    filter_upwards [he,hh.eventually (gt_mem_nhds hr),hh.eventually
      (gt_mem_nhds (dist_pos.mpr hx))] with i hi hi' hi''
    exact dist_eq_zero.mp ((P.realizes x _ hx (ne_ray hg hi)).trans
      (angle_on_ray P.pos hg P.mid ht hrU hi.1 hi' hi''.le))

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {p : X}
    {hg : geodesicSpace X} {ι : Type*} {l : Filter ι}
    {P : Polar k hg p L} {s : Scale l} {x y : ι → X} {a b : ℝ} {u v : L} {U : Set X}

theorem At.ultra_chord {F : Ultrafilter ι} {s : Scale (F : Filter ι)}
    (hx : At P s x a u) (hy : At P s y b v) (ht : Triple k U) (hu : U ∈ 𝓝 p) :
    Tendsto (fun i => dist (x i) (y i)/s.r i) F (𝓝 (chord a b (dist u v))) := by
  obtain ⟨d,hd,h⟩ := hx.ultra_upper hy
  have hlow (w z : L) : chord a b (dist w z) ≤
      chord a a (dist u w) + d + chord b b (dist v z) := by
    refine P.dense.induction_on₂ (p := fun w z => chord a b (dist w z) ≤
      chord a a (dist u w) + d + chord b b (dist v z))
      (isClosed_le (by unfold chord Q; fun_prop) (by unfold chord Q; fun_prop)) ?_ w z
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    let W := fun m => ray hg p i (a*s.r m)
    let Z := fun m => ray hg p j (b*s.r m)
    have ht₁ : At P s W a (P.dir i) := P.along s ht hu hi hx.positive
    have ht₂ : At P s Z b (P.dir j) := P.along s ht hu hj hy.positive
    obtain ⟨r,hr,hr'⟩ := hx.ultra_upper ht₁
    obtain ⟨t,ht₃,ht'⟩ := hy.ultra_upper ht₂
    have h₁ : Tendsto (fun m => dist (W m) (Z m)/s.r m) F
        (𝓝 (chord a b (dist (P.dir i) (P.dir j)))) := by
      rw [P.realizes _ _ hi hj]
      exact of_sq_tendsto s ((ray_qlim P.pos hg P.mid hi hj hx.positive hy.positive).comp s.right)
    have h₂ : chord a b (dist (P.dir i) (P.dir j)) ≤ r + d + t := by
      apply le_of_tendsto_of_tendsto h₁ ((hr'.add h).add ht')
      filter_upwards [s.pos] with m hm
      rw [← add_div,← add_div]
      apply div_le_div_of_nonneg_right _ hm.le
      linarith only [dist_triangle_left (W m) (y m) (x m),dist_triangle (W m) (y m) (Z m)]
    exact h₂.trans (add_le_add (add_le_add_left hr _) ht₃)
  have h' := hlow u v
  rw [dist_self,dist_self,chord_self,chord_self,zero_add,add_zero] at h'
  rwa [← le_antisymm hd h']

theorem At.chord_limit (hx : At P s x a u) (hy : At P s y b v)
    (ht : Triple k U) (hu : U ∈ 𝓝 p) :
    Tendsto (fun i => dist (x i) (y i)/s.r i) l (𝓝 (chord a b (dist u v))) := by
  rw [tendsto_iff_ultrafilter]
  exact fun _ h => (hx.mono h).ultra_chord (hy.mono h) ht hu

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {p : X}
    {hg : geodesicSpace X} {ι : Type*} {l : Filter ι} {a : ℝ} {U : Set X}

theorem Polar.realize (P : Polar k hg p L) (s : Scale l)
    (ht : Triple k U) (hu : U ∈ 𝓝 p) (ha : 0 < a) (u : L) :
    ∃ x, At P s x a u ∧ ∀ᶠ i in l, dist p (x i) = a * s.r i := by
  classical
  let D := fun i => (fun y => dist (P.dir y) u) '' {y | dist p y = a*s.r i}
  have he (i) : ∃ y : X, (D i).Nonempty → 0 < s.r i →
      dist p y = a*s.r i ∧ dist (P.dir y) u < sInf (D i) + s.r i := by
    by_cases h : (D i).Nonempty ∧ 0 < s.r i
    · obtain ⟨_,⟨y,hy,rfl⟩,hd⟩ := exists_lt_of_csInf_lt h.1 (lt_add_of_pos_right (sInf (D i)) h.2)
      exact ⟨y,fun _ _ => ⟨hy,hd⟩⟩
    · exact ⟨p,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose w hw using he
  have happrox (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l,
      dist p (w i) = a*s.r i ∧ dist (P.dir (w i)) u < ε := by
    obtain ⟨_,⟨⟨y,hy⟩,rfl⟩,h⟩ := Metric.mem_closure_iff.mp (P.dense u) (ε/2) (half_pos hε)
    have h₁ : dist (P.dir y) u < ε/2 := by rwa [dist_comm]
    have h₂ := (P.along s ht hu hy ha).direction
    have h₃ := h₂.dist (tendsto_const_nhds (x := u))
    filter_upwards [h₃.eventually (gt_mem_nhds h₁),s.small.eventually (gt_mem_nhds (half_pos hε)),
      s.right.eventually (ev_mul ha (dist_pos.mpr hy)),s.pos] with i hi hr hi' hpos
    have hm : dist (P.dir (ray hg p y (a*s.r i))) u ∈ D i :=
      ⟨_,ray_rad hg ⟨hi'.1.le,hi'.2⟩,rfl⟩
    have hb : BddBelow (D i) := by
      refine ⟨0,?_⟩
      rintro _ ⟨_,_,rfl⟩
      exact dist_nonneg
    obtain ⟨hw₁,hw₂⟩ := hw i ⟨_,hm⟩ hpos
    exact ⟨hw₁,hw₂.trans (by linarith only [(csInf_le hb hm).trans_lt hi,hr])⟩
  have hdist := (happrox 1 zero_lt_one).mono fun _ h => h.1
  refine ⟨w,⟨ha,tendsto_const_nhds.congr' ?_,Metric.tendsto_nhds.mpr ?_⟩,hdist⟩
  · filter_upwards [hdist,s.pos] with i hi hpos
    rw [hi,mul_div_cancel_right₀ _ hpos.ne']
  · exact fun ε hε => (happrox ε hε).mono fun _ h => h.2

theorem chord_unit_lt {θ : ℝ} (hl : 0 ≤ θ) (hu : θ < π) : chord 1 1 θ < 2 := by
  have h : -1 < cos θ := by
    simpa using strictAntiOn_cos (show θ ∈ Icc 0 π from ⟨hl,hu.le⟩)
      (show π ∈ Icc 0 π from ⟨pi_pos.le,le_rfl⟩) hu
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [chord_sq zero_le_one zero_le_one]
  unfold Q
  linarith

theorem mid_chord {d t c : ℝ} (hd₀ : 0 ≤ d) (hd : d < π)
    (ht : t ≤ π) (hlt : d/2 ≤ t) (hc : 0 < c)
    (he : chord 1 c t = chord 1 1 d/2) : t = d/2 := by
  apply le_antisymm _ hlt
  by_contra! h
  have hcos := strictAntiOn_cos (show d/2 ∈ Icc 0 π from ⟨by linarith,by linarith⟩)
    (show t ∈ Icc 0 π from ⟨by linarith,ht⟩) h
  have hh := congrArg (fun x : ℝ => x^2) he
  simp only [div_pow,chord_sq zero_le_one hc.le,chord_sq zero_le_one zero_le_one,Q] at hh
  have h₂ := cos_two_mul (d/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₂
  linarith only [hh,h₂,sq_nonneg (c-cos (d/2)),mul_lt_mul_of_pos_left hcos hc]

noncomputable def zoom : Scale (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ) :=
  ⟨id, tendsto_id.mono_left ((Ultrafilter.of_le (𝓝[>] (0:ℝ))).trans nhdsWithin_le_nhds),
    Ultrafilter.of_le (𝓝[>] (0:ℝ)) self_mem_nhdsWithin⟩

theorem Polar.midpoint [CompactSpace L] (P : Polar k hg p L) (ht : Triple k U) (hu : U ∈ 𝓝 p)
    (u v : L) (hd : dist u v < π) :
    ∃ w : L, dist u w = dist u v/2 ∧ dist v w = dist u v/2 := by
  let F := Ultrafilter.of (𝓝[>] (0:ℝ))
  obtain ⟨x,hx,hx'⟩ := P.realize zoom ht hu zero_lt_one u
  obtain ⟨y,hy,hy'⟩ := P.realize zoom ht hu zero_lt_one v
  choose z hz hz' using fun i => Globalization.mid (x := x i) (y := y i) hg
  have hxz : Tendsto (fun i => dist (x i) (z i)/zoom.r i) F (𝓝 (chord 1 1 (dist u v)/2)) := by
    apply ((hx.chord_limit hy ht hu).div_const 2).congr
    intro i
    simp only [hz]
    ring
  have hyz : Tendsto (fun i => dist (y i) (z i)/zoom.r i) F (𝓝 (chord 1 1 (dist u v)/2)) := by
    simpa only [hz,hz'] using hxz
  have hd' : chord 1 1 (dist u v)/2 < 1 := by linarith [chord_unit_lt dist_nonneg hd]
  have hr : ∀ᶠ i in (F : Filter ℝ), dist p (z i)/zoom.r i ∈ Icc 0 2 := by
    filter_upwards [zoom.pos,hx',hxz.eventually (gt_mem_nhds hd')] with i hi h h'
    refine ⟨div_nonneg dist_nonneg hi.le,(div_le_iff₀ hi).mpr ?_⟩
    linarith only [h,(div_lt_iff₀ hi).mp h',dist_triangle p (x i) (z i)]
  obtain ⟨c,_,hc⟩ := ultra_exists F isCompact_Icc _ hr
  obtain ⟨w,hw⟩ := ultra_compact F (fun i => P.dir (z i))
  have hc₀ : 0 < c := by
    have h : (1:ℝ) ≤ c + chord 1 1 (dist u v)/2 := by
      apply le_of_tendsto_of_tendsto hx.radial (hc.add hxz)
      filter_upwards [zoom.pos] with i hi
      rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle_right _ _ _) hi.le
    linarith
  have hat : At P zoom z c w := ⟨hc₀,hc,hw⟩
  have h₁ := tendsto_nhds_unique (hx.chord_limit hat ht hu) hxz
  have h₂ := tendsto_nhds_unique (hy.chord_limit hat ht hu) hyz
  have he : dist u w = dist v w := by
    have h := congrArg (fun x : ℝ => x^2) (h₁.trans h₂.symm)
    simp only [chord_sq zero_le_one hc₀.le,Q] at h
    apply strictAntiOn_cos.injOn ⟨dist_nonneg,P.diam _ _⟩ ⟨dist_nonneg,P.diam _ _⟩
    exact mul_left_cancel₀ hc₀.ne' (by linarith only [h])
  have hm := mid_chord dist_nonneg hd (P.diam u w) (by linarith [dist_triangle_right u v w]) hc₀ h₁
  exact ⟨w,hm,he.symm.trans hm⟩

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {p : X}
    {hg : geodesicSpace X} {ι : Type*} {l : Filter ι}
    {P : Polar k hg p L} {s : Scale l} {x y z : ι → X} {a b c : ℝ}

def Dlim (s : Scale l) (x y : ι → X) (a : ℝ) :=
  Tendsto (fun i => dist (x i) (y i)/s.r i) l (𝓝 a)

theorem Dlim.symm (h : Dlim s x y a) : Dlim s y x a := by
  unfold Dlim at *
  simpa only [dist_comm] using h

theorem Dlim.ne (h : Dlim s x y a) (ha : 0 < a) :
    ∀ᶠ i in l, x i ≠ y i := by
  filter_upwards [h.eventually (lt_mem_nhds ha)] with i hi
  intro he
  simp [he] at hi

theorem Dlim.small (h : Dlim s x y a) : Tendsto (fun i => dist (x i) (y i)) l (𝓝 0) := by
  have hh := h.mul s.small
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [s.pos] with i hi using div_mul_cancel₀ _ hi.ne'

theorem Dlim.move (h : Dlim s x y a) (hx : Dlim s z x 0) : Dlim s z y a := by
  unfold Dlim at *
  have h₁ := h.sub hx
  have h₂ := hx.add h
  rw [sub_zero] at h₁
  rw [zero_add] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [s.pos] with i hi
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr (dist_triangle_left _ _ _)) hi.le
  · filter_upwards [s.pos] with i hi
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hi.le

theorem Dlim.scaledS (h : Dlim s x y a) (hk : 0 < k) :
    Tendsto (fun i => S k (x i) (y i)/(k*s.r i)) l (𝓝 a) := by
  have h₀ := h.small.const_mul k
  rw [mul_zero] at h₀
  have h₁ := h.mul (sh_lim.comp h₀)
  rw [mul_one] at h₁
  apply h₁.congr'
  filter_upwards [s.pos] with i hi
  simp only [Function.comp_apply,S]
  rw [sh_eq]
  field_simp

theorem Dlim.cosh (h : Dlim s x y a) (k : ℝ) :
    Tendsto (fun i => C k (x i) (y i)) l (𝓝 1) := by
  simpa using! ((continuous_cosh.tendsto _).comp (h.small.const_mul k))

theorem Dlim.scaledC (h : Dlim s x y a) (hk : 0 < k) :
    Tendsto (fun i => 2*(C k (x i) (y i)-1)/(k*s.r i)^2) l (𝓝 (a^2)) := by
  have h₀ := (h.small.const_mul k).div_const 2
  rw [mul_zero,zero_div] at h₀
  have h₁ := (h.mul (sh_lim.comp h₀)).pow 2
  rw [mul_one] at h₁
  apply h₁.congr'
  filter_upwards [s.pos] with i hi
  simp only [Function.comp_apply,C]
  rw [ch_eq]
  field_simp

theorem Dlim.short (hk : 0 < k) (hx : Dlim s x z a) (hy : Dlim s y z a)
    (h : Dlim s x y 0) (ha : 0 < a) :
    ∀ᶠ i in l, ShortSide k tol (z i) (x i) (y i) := by
  have h₁ := ((h.scaledS hk).mul ((hx.cosh k).add (hy.cosh k))).add
    ((hx.scaledS hk).sub (hy.scaledS hk)).abs
  have h₂ := (hx.scaledS hk).const_mul tol
  filter_upwards [s.pos,h₁.eventually_lt h₂ (by simpa using mul_pos tol_pos ha)] with i hi hlt
  have hr := mul_pos hk hi
  rw [← sub_div,abs_div,abs_of_pos hr,div_mul_eq_mul_div,← add_div,← mul_div_assoc] at hlt
  exact (div_lt_div_iff_of_pos_right hr).mp hlt

theorem Dlim.angle (hk : 0 < k) (hx : Dlim s x y a) (hy : Dlim s x z b)
    (hz : Dlim s y z c) (ha : 0 < a) (hb : 0 < b) {θ : ℝ}
    (ht : θ ∈ Icc 0 π) (he : c^2 = Q a b θ) :
    Tendsto (fun i => ang k (x i) (y i) (z i)) l (𝓝 θ) := by
  have h₁ := (((hx.scaledC hk).mul (hy.cosh k)).add (hy.scaledC hk)).sub (hz.scaledC hk)
  have h₂ := ((hx.scaledS hk).mul (hy.scaledS hk)).const_mul 2
  have h₃ := (continuous_arccos.tendsto _).comp (h₁.div h₂ (by positivity))
  rw [show (a^2*1 + b^2 - c^2)/(2*(a*b)) = cos θ by rw [he];unfold Q;field_simp;ring,
    arccos_cos ht.1 ht.2] at h₃
  apply h₃.congr'
  filter_upwards [s.pos,hx.ne ha,hy.ne hb] with i hi hi₁ hi₂
  simp only [Function.comp_apply,Pi.div_apply,ang,ratio,C,S]
  congr 1
  have h₄ := sp hk hi₁
  have h₅ := sp hk hi₂
  unfold S at h₄ h₅
  field_simp
  ring

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {p : X}
    {hg : geodesicSpace X} {ι : Type*} {l : Filter ι}
    {P : Polar k hg p L} {s : Scale l} {x y z : ι → X}
    {A B : Fin 2 → ι → X} {T : Fin 2 → ℝ} {U : Set X}

structure Axes (s : Scale l) (x : ι → X) (A B : Fin 2 → ι → X) (T : Fin 2 → ℝ) : Prop where
  pos : ∀ j, 0 < T j
  left : ∀ j, Dlim s x (A j) (T j)
  right : ∀ j, Dlim s x (B j) (T j)
  opp : ∀ j, Dlim s (A j) (B j) (2*T j)
  cross : ∀ i j, i ≠ j → ∀ a ∈ ({A i,B i} : Set (ι → X)), ∀ b ∈ ({A j,B j} : Set (ι → X)),
    Dlim s a b (√((T i)^2 + (T j)^2))

theorem Axes.move (h : Axes s x A B T) (hy : Dlim s y x 0) : Axes s y A B T :=
  ⟨h.pos,fun i => (h.left i).move hy,fun i => (h.right i).move hy,h.opp,h.cross⟩

theorem Axes.both (h : Axes s x A B T) (i : Fin 2) (a : ι → X) (ha : a ∈ ({A i,B i} : Set (ι → X))) :
    Dlim s x a (T i) := by
  rcases ha with ha | ha
  · rw [show a = A i from ha];exact h.left i
  · rw [show a = B i from ha];exact h.right i

theorem Axes.frame (h : Axes s x A B T) (hk : 0 < k) (hu : U ∈ 𝓝 p) (hx : Tendsto x l (𝓝 p)) :
    ∀ᶠ t in l, Frame k U (x t) (fun j => A j t) (fun j => B j t) ∧
      ∀ i, Axis k U (A i t) (B i t) (x t) := by
  have hm {a : ι → X} {b : ℝ} (hb : Dlim s x a b) : ∀ᶠ i in l, a i ∈ U := by
    have h' : Tendsto a l (𝓝 p) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun i => dist_nonneg) (fun i => dist_triangle _ (x i) _) ?_
      simpa using hb.symm.small.add (tendsto_iff_dist_tendsto_zero.mp hx)
    exact h' hu
  have hop : ∀ᶠ t in l, ∀ i, π-tol < ang k (x t) (A i t) (B i t) := by
    refine eventually_all.mpr fun i => ?_
    have h₁ := Dlim.angle hk (h.left i) (h.right i) (h.opp i) (h.pos i) (h.pos i)
      (show π ∈ Icc 0 π from ⟨pi_pos.le,le_rfl⟩) (by unfold Q;rw [cos_pi];ring)
    exact h₁.eventually (lt_mem_nhds (by linarith [tol_pos]))
  have hcross : ∀ᶠ t in l, ∀ i j, i ≠ j → ∀ a ∈ ({A i,B i} : Set (ι → X)),
      ∀ b ∈ ({A j,B j} : Set (ι → X)), π/2-eps < ang k (x t) (a t) (b t) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    simp only [hij,ne_eq,not_false_eq_true,true_implies]
    refine ((finite_singleton _).insert _).eventually_all.mpr fun a ha =>
      ((finite_singleton _).insert _).eventually_all.mpr fun b hb => ?_
    have h₁ := Dlim.angle hk (h.both i a ha) (h.both j b hb) (h.cross i j hij a ha b hb)
      (h.pos i) (h.pos j) (show π/2 ∈ Icc 0 π from ⟨by positivity,by linarith [pi_pos]⟩)
      (by unfold Q;rw [cos_pi_div_two,sq_sqrt (by positivity)];ring)
    exact h₁.eventually (lt_mem_nhds (by linarith [eps_pos]))
  have hmem : ∀ᶠ i in l, x i ∈ U := hx hu
  filter_upwards [hmem,eventually_all.mpr (fun i => hm (h.left i)),
    eventually_all.mpr (fun i => hm (h.right i)),
    eventually_all.mpr (fun i => (h.left i).ne (h.pos i)),
    eventually_all.mpr (fun i => (h.right i).ne (h.pos i)),hop,hcross]
    with t ht hl hr hn hn' ho hc
  refine ⟨⟨ht,hl,hr,hn,hn',fun i => (sub_le_sub_left tol_le_eps _).trans_lt (ho i),?_⟩,
    fun i => ⟨ht,hn i,hn' i,ho i⟩⟩
  have aux (i : Fin 2) {v : X} (hv : v ∈ ({A i t,B i t} : Set X)) :
      ∃ a ∈ ({A i,B i} : Set (ι → X)), a t = v := by
    rcases hv with h₁ | h₁
    · exact ⟨A i,by simp,(show v = A i t from h₁).symm⟩
    · exact ⟨B i,by simp,(show v = B i t from h₁).symm⟩
  intro i j hij a ha b hb
  obtain ⟨a₁,ha₁,rfl⟩ := aux i ha
  obtain ⟨b₁,hb₁,rfl⟩ := aux j hb
  exact hc i j hij a₁ ha₁ b₁ hb₁

theorem Axes.small (h : Axes s x A B T) (hk : 0 < k) (hy : Dlim s y x 0) :
    ∀ᶠ t in l, Small k (fun j => A j t) (fun j => B j t) (x t) (y t) :=
  eventually_all.mpr fun i =>
    (Dlim.short hk (h.left i) ((h.move hy).left i) hy.symm (h.pos i)).and
      (Dlim.short hk (h.right i) ((h.move hy).right i) hy.symm (h.pos i))

theorem Axes.separate [CompactSpace X] (h : Axes s x A B T)
    (hk : 0 < k) (hu : U ∈ 𝓝 p) (ho : IsOpen U) (ht : Triple k U)
    (hg : geodesicSpace X) (hm : MidpointComparison k X) (hd : dimH (univ : Set X) = 2)
    (hx : Tendsto x l (𝓝 p)) (hy : Dlim s y x 0) :
    ∀ᶠ t in l, x t ≠ y t → ∃ i, tol * S k (x t) (y t) * (S k (x t) (A i t) / 2) ≤
      |C k (x t) (A i t) - C k (y t) (A i t)| := by
  choose z hz hz' using fun i => Globalization.mid (x := x i) (y := y i) hg
  have hzx : Dlim s z x 0 := by
    have h₁ := hy.symm.div_const 2
    rw [zero_div] at h₁
    apply h₁.congr
    intro i
    rw [dist_comm (z i), hz]
    ring
  have hzy : Dlim s z y 0 := by
    unfold Dlim at *
    simpa only [dist_comm (z _) _,hz,hz'] using hzx
  have hconv {v : ι → X} (hv : Dlim s v x 0) : Tendsto v l (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => dist_triangle _ (x i) _) ?_
    simpa using hv.small.add (tendsto_iff_dist_tendsto_zero.mp hx)
  have hs : ∀ᶠ t in l, ∀ i, S k (x t) (A i t)/2 ≤ S k (y t) (A i t) := by
    refine eventually_all.mpr fun i => ?_
    have hh := (((h.left i).scaledS hk).div_const 2).eventually_lt
      (((h.move hy).left i).scaledS hk) (half_lt_self (h.pos i))
    filter_upwards [s.pos,hh] with t ht' hh'
    rw [div_right_comm] at hh'
    exact ((div_lt_div_iff_of_pos_right (mul_pos hk ht')).mp hh').le
  filter_upwards [h.frame hk hu hx,(h.move hy).frame hk hu (hconv hy),
    (h.move hzx).frame hk hu (hconv hzx),h.small hk hy,(h.move hy).small hk hy.symm,
    (h.move hzx).small hk hzx.symm,(h.move hzx).small hk hzy.symm,hs]
    with t hx' hy' hz₁ hxy hyx hzx' hzy' hs' hn
  exact hz₁.1.boundPair hk ho ht hg hm hd hn (hz t) (hz' t) hx'.2 hy'.2 hz₁.2
    (fun _ => half_le_self (sn hk _ _)) hs' hxy hyx hzx' hzy'

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {p : X}
    {hg : geodesicSpace X} {ι : Type*} {l : Filter ι}
    {P : Polar k hg p L} {s : Scale l} {x y z w : ι → X}
    {u v b : L} {U : Set X} {d : ℝ}

structure Across (u v b : L) (d : ℝ) : Prop where
  pos : 0 < d
  small : d < π/2
  left : dist u v = d
  right : dist u b = d
  span : dist v b = 2*d

def two {α : Type*} (a b : α) : Fin 2 → α := Fin.cons a (fun _ => b)

theorem axes_of_six {q c : ℝ} (h₀ : 0 < q) (he : c = √(1 ^ 2 + q ^ 2))
    {a b f g : ι → X} (h₁ : Dlim s x a 1) (h₂ : Dlim s x b 1)
    (h₃ : Dlim s x f q) (h₄ : Dlim s x g q)
    (hab : Dlim s a b 2) (hfg : Dlim s f g (2*q))
    (haf : Dlim s a f c) (hag : Dlim s a g c)
    (hbf : Dlim s b f c) (hbg : Dlim s b g c) :
    Axes s x (two a f) (two b g) (two 1 q) := by
  refine ⟨Fin.cases zero_lt_one (fun _ => h₀), Fin.cases h₁ (fun _ => h₃),
    Fin.cases h₂ (fun _ => h₄), Fin.cases (by simpa [two] using hab) (fun _ => hfg),?_⟩
  have h (u : ι → X) (hu : u ∈ ({a,b} : Set (ι → X))) (v : ι → X)
      (hv : v ∈ ({f,g} : Set (ι → X))) : Dlim s u v c := by
    simp only [mem_insert_iff,mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [haf,hag,hbf,hbg]
  intro i j hij u hu v hv
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hij rfl).elim
  · rw [he] at h
    exact h u hu v hv
  · change Dlim s u v (√(q^2 + 1^2))
    rw [add_comm,← he]
    exact (h v hv u hu).symm
  · exact (hij (congrArg Fin.succ (Subsingleton.elim _ _))).elim

theorem Across.cos_pos (h : Across u v b d) : 0 < cos d :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.pos,pi_pos],h.small⟩

theorem Across.tan_pos (h : Across u v b d) : 0 < tan d := by
  rw [tan_eq_sin_div_cos]
  exact div_pos (sin_pos_of_pos_of_lt_pi h.pos (by linarith [h.small,pi_pos])) h.cos_pos

theorem Across.axes (h : Across u v b d) (ht : Triple k U) (hu : U ∈ 𝓝 p)
    (hx : At P s x 1 u) (hy : At P s y 2 u)
    (hz : At P s z (1/cos d) v) (hw : At P s w (1/cos d) b) :
    Axes s x (two (fun _ => p) z) (two y w) (two 1 (tan d)) := by
  have hc := h.cos_pos
  have qpos := h.tan_pos
  have hh : (1/cos d)^2 = 1^2 + tan d^2 := by
    rw [tan_eq_sin_div_cos]
    field_simp
    linarith [sin_sq_add_cos_sq d]
  have he : 1/cos d = √(1^2 + tan d^2) := by rw [← hh,sqrt_sq (by positivity)]
  have c₁ : chord 1 2 0 = 1 := by
    unfold chord Q
    rw [cos_zero]
    norm_num
  have c₂ : chord 1 (1/cos d) d = tan d := by
    unfold chord Q
    rw [show 1^2 + (1/cos d)^2 - 2*1*(1/cos d)*cos d = tan d ^ 2 by
      rw [hh,show 2*1*(1/cos d)*cos d = 2 by field_simp];ring,sqrt_sq qpos.le]
  have c₃ : chord 2 (1/cos d) d = 1/cos d := by
    unfold chord Q
    rw [show 2^2 + (1/cos d)^2 - 2*2*(1/cos d)*cos d = (1/cos d)^2 by field_simp;ring,
      sqrt_sq (by positivity)]
  have c₄ : chord (1/cos d) (1/cos d) (2*d) = 2*tan d := by
    unfold chord Q
    rw [cos_two_mul,show (1/cos d)^2+(1/cos d)^2-2*(1/cos d)*(1/cos d)*(2*cos d^2-1)
      = (2*tan d)^2 by rw [tan_eq_sin_div_cos]; field_simp;linarith [sin_sq_add_cos_sq d],
      sqrt_sq (by positivity)]
  have hxy : Dlim s x y (chord 1 2 (dist u u)) := hx.chord_limit hy ht hu
  have hxz : Dlim s x z (chord 1 (1/cos d) (dist u v)) := hx.chord_limit hz ht hu
  have hxw : Dlim s x w (chord 1 (1/cos d) (dist u b)) := hx.chord_limit hw ht hu
  have hyz : Dlim s y z (chord 2 (1/cos d) (dist u v)) := hy.chord_limit hz ht hu
  have hyw : Dlim s y w (chord 2 (1/cos d) (dist u b)) := hy.chord_limit hw ht hu
  have hzw : Dlim s z w (chord (1/cos d) (1/cos d) (dist v b)) := hz.chord_limit hw ht hu
  rw [dist_self,c₁] at hxy
  rw [h.left,c₂] at hxz
  rw [h.right,c₂] at hxw
  rw [h.left,c₃] at hyz
  rw [h.right,c₃] at hyw
  rw [h.span,c₄] at hzw
  exact axes_of_six h.tan_pos he (Dlim.symm (x := fun _ => p) hx.radial)
    hxy hxz hxw hy.radial hzw hz.radial hw.radial hyz hyw

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {p : X}
    {hg : geodesicSpace X} {ι : Type*} {l : Filter ι}
    {P : Polar k hg p L} {s : Scale l} {x y z : ι → X}
    {a b : ℝ} {u v w : L} {U : Set X} {d : ℝ}

theorem Dlim.collide (hk : 0 < k) (h : Dlim s x y a) (ha : 0 < a)
    (hx : Dlim s x z b) (hy : Dlim s y z b) (hb : 0 < b) :
    ∀ᶠ i in l, |C k (x i) (z i) - C k (y i) (z i)| <
      tol * S k (x i) (y i) * (S k (x i) (z i)/2) := by
  have h₁ := ((hx.scaledC hk).sub (hy.scaledC hk)).abs
  have h₂ := ((h.scaledS hk).const_mul tol).mul (hx.scaledS hk)
  have hlt : |b^2 - b^2| < tol*a*b := by simpa using mul_pos (mul_pos tol_pos ha) hb
  filter_upwards [s.pos,h₁.eventually_lt h₂ hlt] with i hi he
  rw [← sub_div,← mul_sub,sub_sub_sub_cancel_right,abs_div,abs_of_pos (by positivity :
    0 < (k * s.r i)^2),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  field_simp at he
  linarith only [he]

theorem chord_pos {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hd' : d ≤ π) :
    0 < chord a b d := by
  have h : cos d < 1 := by
    simpa using strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      (show d ∈ Icc 0 π from ⟨hd.le,hd'⟩) hd
  apply sqrt_pos.mpr
  unfold Q
  linarith only [sq_nonneg (a-b),mul_lt_mul_of_pos_left h (mul_pos ha hb)]

theorem Scale.curry_right {β : Type*} (s : Scale l) (m : Filter β) :
    Tendsto (fun i : β × ι => s.r i.2) (m.curry l) (𝓝 0) :=
  s.small.comp (tendsto_snd.mono_left curry_le_prod)

def Scale.lift {β : Type*} (s : Scale l) (m : Filter β) : Scale (m.curry l) :=
  ⟨fun i => s.r i.2,s.curry_right m,eventually_curry_iff.mpr (Eventually.of_forall fun _ => s.pos)⟩

theorem At.curry {β : Type*} {m : Filter β} {v : β → L} {f : β → ι → X}
    (ha : 0 < a) (h : ∀ i, At P s (f i) a (v i)) (hv : Tendsto v m (𝓝 u)) :
    At P (s.lift m) (fun i => f i.1 i.2) a u := by
  refine ⟨ha,?_,?_⟩
  · exact Tendsto.curry (f := fun i t => dist p (f i t)/s.r t)
      (Eventually.of_forall fun i => (h i).radial)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    rw [eventually_curry_iff]
    filter_upwards [Metric.tendsto_nhds.mp hv _ (half_pos hε)] with i hi
    filter_upwards [Metric.tendsto_nhds.mp (h i).direction _ (half_pos hε)] with t ht
    exact lt_of_le_of_lt (dist_triangle _ (v i) _) (by linarith)

theorem Across.local_inj [CompactSpace X] (h : Across u v w d)
    (P : Polar k hg p L) (hu : U ∈ 𝓝 p) (ho : IsOpen U) (ht : Triple k U)
    (hd : dimH (univ : Set X) = 2) :
    ∀ᶠ q : L × L in 𝓝 (u,u), dist q.1 v = dist q.2 v → q.1 = q.2 := by
  let m := 𝓝 (u,u)
  have hp := P.pos
  have hs : 0 < 1 / cos d := one_div_pos.mpr h.cos_pos
  choose f hf hf' using fun v : L => P.realize zoom ht hu zero_lt_one v
  obtain ⟨g,hg',_⟩ := P.realize (zoom.lift m) ht hu (by norm_num : (0:ℝ) < 2) u
  obtain ⟨a,ha,_⟩ := P.realize zoom ht hu hs v
  obtain ⟨b,hb,_⟩ := P.realize (zoom.lift m) ht hu hs w
  have hx := At.curry (m := m) (v := Prod.fst) (f := fun i => f i.1) zero_lt_one
    (fun i => hf i.1) (continuous_fst.tendsto (u,u))
  have hy := At.curry (m := m) (v := Prod.snd) (f := fun i => f i.2) zero_lt_one
    (fun i => hf i.2) (continuous_snd.tendsto (u,u))
  have ha' := At.curry (m := m) (v := fun _ => v) (f := fun _ => a) hs
    (fun _ => ha) tendsto_const_nhds
  have hsep := (h.axes ht hu hx hg' ha' hb).separate hp hu ho ht hg P.mid hd hx.tends
    (by simpa [Dlim,chord_self] using hy.chord_limit hx ht hu)
  rw [eventually_curry_iff] at hsep
  filter_upwards [hsep] with q hq he
  by_contra hn
  have hxy : Dlim zoom (f q.1) (f q.2) (chord 1 1 (dist q.1 q.2)) :=
    (hf q.1).chord_limit (hf q.2) ht hu
  have hpos := chord_pos zero_lt_one zero_lt_one (dist_pos.mpr hn) (P.diam _ _)
  have h₁ := Dlim.collide hp hxy hpos (Dlim.symm (x := fun _ => p) (hf q.1).radial)
    (Dlim.symm (x := fun _ => p) (hf q.2).radial) zero_lt_one
  have he' : q.1 ≠ v := by
    intro he'
    rw [he',dist_self] at he
    exact hn (he'.trans (dist_eq_zero.mp he.symm).symm)
  have hx' : Dlim zoom (f q.1) a (chord 1 (1/cos d) (dist q.1 v)) :=
    (hf q.1).chord_limit ha ht hu
  have hy' : Dlim zoom (f q.2) a (chord 1 (1/cos d) (dist q.1 v)) := by
    rw [he]; exact (hf q.2).chord_limit ha ht hu
  have h₂ := Dlim.collide hp hxy hpos hx' hy'
    (chord_pos zero_lt_one hs (dist_pos.mpr he') (P.diam _ _))
  obtain ⟨t,h₃,h₄,h₅,h₆⟩ := (hq.and ((hxy.ne hpos).and (h₁.and h₂))).exists
  obtain ⟨i,hi⟩ := h₃ h₄
  cases i using Fin.cases
  · exact h₅.not_ge hi
  · exact h₆.not_ge hi

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {p : X}
    {hg : geodesicSpace X} {U : Set X}

theorem Polar.perimeter (P : Polar k hg p L) (ht : Triple k U) (hu : U ∈ 𝓝 p)
    (a b c : L) : dist a b + dist b c + dist c a ≤ 2*π := by
  refine P.dense.induction_on₃ (p := fun a b c =>
    dist a b + dist b c + dist c a ≤ 2*π) (isClosed_le (by fun_prop) continuous_const)
    ?_ a b c
  rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
  change dist (P.dir x) (P.dir y) + dist (P.dir y) (P.dir z) + dist (P.dir z) (P.dir x) ≤ _
  rw [P.realizes _ _ hx hy,P.realizes _ _ hy hz,P.realizes _ _ hz hx]
  have he (x : X) (hx : p ≠ x) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      ray hg p x (1*t) ∈ U ∧ p ≠ ray hg p x (1*t) := by
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hu
    filter_upwards [ev_mul zero_lt_one (dist_pos.mpr hx),
      (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds] with t ht hr'
    exact ⟨hs (mem_ball.mpr (by rw [dist_comm,ray_rad hg ⟨ht.1.le,ht.2⟩,one_mul];exact hr')),
      ne_ray hg ht⟩
  apply le_of_tendsto (((tendsto_angle P.pos hg P.mid hx hy zero_lt_one zero_lt_one).add
    (tendsto_angle P.pos hg P.mid hy hz zero_lt_one zero_lt_one)).add
    (tendsto_angle P.pos hg P.mid hz hx zero_lt_one zero_lt_one))
  filter_upwards [he x hx,he y hy,he z hz] with t h₁ h₂ h₃
  exact ht p (mem_of_mem_nhds hu) _ h₁.1 _ h₂.1 _ h₃.1 h₁.2 h₂.2 h₃.2

theorem Polar.same (P : Polar k hg p L) {x y : X} (h : P.dir x = P.dir y) :
    dist x y = |dist p x - dist p y| := by
  by_cases hx : p = x
  · subst x; simp [abs_of_nonneg (dist_nonneg : 0 ≤ dist p y)]
  by_cases hy : p = y
  · subst y; simp [abs_of_nonneg (dist_nonneg : 0 ≤ dist p x),dist_comm]
  have hn := ang_le k hg hx hy
  rw [← P.realizes _ _ hx hy,h,dist_self] at hn
  have hc := cosine_eq P.pos hx hy
  rw [le_antisymm hn (arccos_nonneg _),cos_zero,mul_one] at hc
  unfold C S at hc
  rw [← cosh_sub,← mul_sub] at hc
  have he := le_antisymm (cosh_le_cosh.mp hc.le) (cosh_le_cosh.mp hc.ge)
  rw [abs_of_nonneg (mul_nonneg P.pos.le dist_nonneg),abs_mul,abs_of_pos P.pos] at he
  exact mul_left_cancel₀ P.pos.ne' he

theorem Polar.third (P : Polar k hg p L)
    (hd : dimH (univ : Set X) = 2) (a b : L) : ∃ c : L, c ≠ a ∧ c ≠ b := by
  by_contra! h
  classical
  let f := fun x : X => if P.dir x = a then dist p x else -dist p x
  have hf : AntilipschitzWith 1 f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [Real.dist_eq]
    simp only [f,NNReal.coe_one,one_mul]
    split <;> rename_i h₁ <;> split <;> rename_i h₂
    · exact (P.same (h₁.trans h₂.symm)).le
    · rw [sub_neg_eq_add,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      exact dist_triangle_left x y p
    · rw [show -dist p x - dist p y = -(dist p x + dist p y) by ring,abs_neg,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      exact dist_triangle_left x y p
    · rw [neg_sub_neg,abs_sub_comm]
      exact (P.same ((h _ h₁).trans (h _ h₂).symm)).le
  have hh := (hf.le_dimH_image univ).trans (dimH_mono (subset_univ _))
  rw [hd,Real.dimH_univ] at hh
  norm_num at hh


end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Sector Filter Globalization Coordinates
variable {L : Type} [MetricSpace L]

structure Arc (a b : L) (S : Set L) : Prop where
  start : a ∈ S
  finish : b ∈ S
  extent : ∀ x ∈ S, dist a x ≤ dist a b
  line : ∀ x ∈ S, ∀ y ∈ S, dist x y = |dist a x - dist a y|
  full : ∀ t ∈ Icc 0 (dist a b), ∃ x ∈ S, dist a x = t

structure Track (L : Type) [MetricSpace L] : Prop where
  diam : ∀ x y : L, dist x y ≤ π
  perim : ∀ x y z : L, dist x y + dist y z + dist z x ≤ 2*π
  third : ∀ x y : L, ∃ z, z ≠ x ∧ z ≠ y
  mid : ∀ x y : L, dist x y < π → ∃ z, dist x z = dist x y / 2 ∧ dist y z = dist x y / 2
  unique : ∀ u v w : L, ∀ d, Across u v w d →
    ∀ᶠ q : L × L in 𝓝 (u,u), dist q.1 v = dist q.2 v → q.1 = q.2

theorem Polar.track {X : Type} [MetricSpace X] [CompactSpace X] [CompactSpace L] {k : ℝ}
    {hg : geodesicSpace X} {p : X} {U : Set X} (P : Polar k hg p L)
    (hu : U ∈ 𝓝 p) (ho : IsOpen U) (ht : Triple k U) (hd : dimH (univ : Set X) = 2) :
    Track L :=
  ⟨P.diam,P.perimeter ht hu,P.third hd,P.midpoint ht hu,
    fun _ _ _ _ h => h.local_inj P hu ho ht hd⟩

variable {a b : L} {S : Set L}

private theorem max_line (a b c : L) (hc : dist a c + dist b c = dist a b) :
    ∃ S : Set L, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ IsClosed S ∧
      (∀ x ∈ S, ∀ y ∈ S, dist x y = |dist a x - dist a y|) ∧
      ∀ x, (∀ y ∈ S, dist x y = |dist a x - dist a y|) → x ∈ S := by
  let R := fun x y : L => dist x y = |dist a x - dist a y|
  have ra (x) : R a x := by simp [R,abs_of_nonneg dist_nonneg]
  have rc : R b c := by
    unfold R
    rw [show dist a b - dist a c = dist b c by linarith,abs_of_nonneg dist_nonneg]
  have h : IsChain R ({a,b,c} : Set L) := by
    apply IsChain.insert _ (fun x _ _ => Or.inl (ra x))
    exact IsChain.pair rc
  obtain ⟨S,hm,hs⟩ := h.exists_maxChain
  have hl : ∀ x ∈ S, ∀ y ∈ S, R x y := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hn
    · simp [R]
    rcases hm.1 hx hy hn with h' | h'
    · exact h'
    · unfold R at *
      rwa [dist_comm x y,abs_sub_comm]
  have hmax (x : L) (hx : ∀ y ∈ S, R x y) : x ∈ S := by
    have he := hm.2 (hm.1.insert (a := x) (fun y hy _ => Or.inl (hx y hy))) (subset_insert _ _)
    exact he.symm ▸ mem_insert _ _
  refine ⟨S,hs (by simp),hs (by simp),hs (by simp),?_,hl,hmax⟩
  apply isClosed_of_closure_subset
  intro x hx
  apply hmax
  intro y hy
  have hcl : IsClosed {z | R z y} := by unfold R; exact isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (fun z hz => hl z hz y hy) hcl hx

theorem Track.arc [CompactSpace L] (g : Track L) (a b : L) : ∃ S, Arc a b S := by
  obtain ⟨c,hc,hca,hcb⟩ : ∃ c, dist a c + dist b c = dist a b ∧
      dist a c < π ∧ dist b c < π := by
    rcases (g.diam a b).lt_or_eq with h | h
    · exact ⟨a,by simp [dist_comm],by simp [pi_pos],by rwa [dist_comm]⟩
    obtain ⟨c,hc,hc'⟩ := g.third a b
    have h₁ := g.perim a b c
    rw [dist_comm c a] at h₁
    refine ⟨c,?_,?_,?_⟩ <;> linarith [dist_triangle_right a b c,dist_pos.mpr (Ne.symm hc),
      dist_pos.mpr (Ne.symm hc')]
  obtain ⟨S,ha,hb,hc',hsc,hl,hmax⟩ := max_line a b c hc
  refine ⟨S ∩ closedBall a (dist a b),⟨ha,mem_closedBall_self dist_nonneg⟩,
    ⟨hb,mem_closedBall.mpr (dist_comm b a).le⟩,fun x hx => (dist_comm a x).le.trans hx.2,
    fun x hx y hy => hl x hx.1 y hy.1,?_⟩
  intro t ht
  suffices ∃ z ∈ S, dist a z = t by
    obtain ⟨z,hz,he⟩ := this
    exact ⟨z,⟨hz,mem_closedBall.mpr (by rw [dist_comm,he];exact ht.2)⟩,he⟩
  by_contra! he
  obtain ⟨x,⟨hx,hx'⟩,hmax'⟩ := (hsc.isCompact.inter_right
    (isClosed_le (f := dist a) (g := fun _ => t) (by fun_prop) continuous_const)).exists_isMaxOn
    ⟨a,ha,show dist a a ≤ t by rw [dist_self];exact ht.1⟩ (f := dist a) (by fun_prop)
  obtain ⟨y,⟨hy,hy'⟩,hmin⟩ := (hsc.isCompact.inter_right
    (isClosed_le (f := fun _ => t) (g := dist a) continuous_const (by fun_prop))).exists_isMinOn
    ⟨b,hb,ht.2⟩ (f := dist a) (by fun_prop)
  have hxt : dist a x < t := lt_of_le_of_ne hx' (he x hx)
  have hty : t < dist a y := lt_of_le_of_ne hy' (Ne.symm (he y hy))
  have hgap (w) (hw : w ∈ S) : dist a w ≤ dist a x ∨ dist a y ≤ dist a w :=
    (le_total (dist a w) t).imp (fun h => hmax' ⟨hw,h⟩) (fun h => hmin ⟨hw,h⟩)
  have hd := hl x hx y hy
  rw [abs_of_neg (sub_neg.mpr (hxt.trans hty))] at hd
  have hlt : dist x y < π := by
    have hh : dist a y ≤ dist a b := hmin ⟨hb,ht.2⟩
    rcases hgap c hc' with h | h <;> linarith [dist_nonneg (x := a) (y := x)]
  obtain ⟨z,hxz,hyz⟩ := g.mid x y hlt
  have hz : dist a z = (dist a x + dist a y)/2 := by
    linarith [dist_triangle a x z,dist_triangle_right a y z]
  have hzs : z ∈ S := by
    apply hmax
    intro w hw
    apply le_antisymm _ (by rw [dist_comm a z,dist_comm a w]; exact abs_dist_sub_le _ _ _)
    rcases hgap w hw with h | h
    · have hh := hl x hx w hw
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh
      rw [abs_of_nonneg (by linarith)]
      linarith [dist_triangle_left z w x]
    · have hh := hl y hy w hw
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
      rw [abs_of_nonpos (by linarith)]
      linarith [dist_triangle_left z w y]
  rcases hgap z hzs with h | h <;> linarith

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Filter
variable {L : Type} [MetricSpace L] {a b x y : L} {S T : Set L}

theorem Arc.sum (h : Arc a b S) (hx : x ∈ S) : dist a x + dist b x = dist a b := by
  rw [h.line b h.finish x hx,abs_of_nonneg (sub_nonneg.mpr (h.extent x hx))]
  ring

theorem Arc.inject (h : Arc a b S) (hx : x ∈ S) (hy : y ∈ S)
    (he : dist a x = dist a y) : x = y := dist_eq_zero.mp (by rw [h.line x hx y hy,he,sub_self,abs_zero])

theorem Arc.line_le (h : Arc a b S) (hx : x ∈ S) (hy : y ∈ S) (he : dist a x ≤ dist a y) :
    dist x y = dist a y - dist a x := by rw [h.line x hx y hy,abs_of_nonpos (by linarith)];ring

theorem Arc.reverse (h : Arc a b S) : Arc b a S := by
  refine ⟨h.finish,h.start,?_,?_,?_⟩
  · intro x hx
    linarith [h.sum hx,dist_comm b a,dist_nonneg (x := a) (y := x)]
  · intro x hx y hy
    rw [h.line x hx y hy,abs_sub_comm (dist b x)]
    congr 1
    linarith [h.sum hx,h.sum hy]
  · intro t ht
    obtain ⟨x,hx,he⟩ := h.full (dist a b-t) ⟨by linarith [ht.2,dist_comm a b],by linarith [ht.1]⟩
    exact ⟨x,hx,by linarith [h.sum hx]⟩

theorem Arc.topology (h : Arc a b S) : IsClosed S ∧ IsPreconnected S := by
  classical
  have : Nonempty L := ⟨a⟩
  choose! f hf he using h.full
  have him : f '' Icc 0 (dist a b) = S := by
    refine Subset.antisymm (image_subset_iff.mpr hf) fun x hx => ?_
    have ht : dist a x ∈ Icc 0 (dist a b) := ⟨dist_nonneg,h.extent _ hx⟩
    exact ⟨_,ht,h.inject (hf _ ht) hx (he _ ht)⟩
  have hc : ContinuousOn f (Icc 0 (dist a b)) := by
    apply LipschitzOnWith.continuousOn (K := 1)
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [h.line _ (hf s hs) _ (hf t ht),he s hs,he t ht,Real.dist_eq]
    simp
  rw [← him]
  exact ⟨(isCompact_Icc.image_of_continuousOn hc).isClosed,isPreconnected_Icc.image f hc⟩

theorem Arc.inner (h : Arc a b S) (g : Track L) (hx : x ∈ S) (ha : x ≠ a) (hb : x ≠ b) :
    S ∈ 𝓝 x := by
  let d := min (dist a x) (min (dist b x) (π/4))
  have hpos : 0 < d := lt_min (dist_pos.mpr ha.symm) (lt_min (dist_pos.mpr hb.symm) (by positivity))
  have hd₁ : d ≤ dist a x := min_le_left _ _
  have hd₂ : d ≤ dist b x := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : d ≤ π/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨v,hv,he⟩ := h.full (dist a x - d) ⟨by linarith,by linarith [h.extent x hx]⟩
  obtain ⟨w,hw,he'⟩ := h.full (dist a x + d) ⟨by linarith,by linarith [h.sum hx]⟩
  have he₁ : dist x v = d := by rw [dist_comm,h.line_le hv hx (by linarith)]; linarith
  have he₂ : dist x w = d := by rw [h.line_le hx hw (by linarith)]; linarith
  have he₃ : dist v w = 2*d := by rw [h.line_le hv hw (by linarith)];linarith
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (g.unique x v w d
    ⟨hpos,by linarith [pi_pos],he₁,he₂,he₃⟩)
  apply mem_of_superset (ball_mem_nhds x (lt_min hr hpos))
  intro z hz
  obtain ⟨hzr,hzd⟩ := lt_min_iff.mp (mem_ball.mp hz)
  have hle : |dist z v - d| ≤ dist z x := he₁ ▸ abs_dist_sub_le z x v
  obtain ⟨u,hu,heu⟩ := h.full (dist a v + dist z v)
    ⟨add_nonneg dist_nonneg dist_nonneg,by linarith [(abs_le.mp hle).2,h.sum hx]⟩
  have hux : dist u x < r := by
    rw [h.line u hu x hx,heu,he,show dist a x - d + dist z v - dist a x = dist z v - d by ring]
    exact hle.trans_lt hzr
  have hzt : (z,u) ∈ ball (x,x) r := mem_ball.mpr (by rw [Prod.dist_eq];exact max_lt hzr hux)
  have heq : z = u := hr' hzt (show dist z v = dist u v by
    rw [dist_comm u,h.line_le hv hu (by linarith [dist_nonneg (x := z) (y := v)])];linarith)
  exact heq.symm ▸ hu

theorem Arc.gate [CompactSpace L] (h : Arc a b S) (g : Track L) (hx : x ∉ S) (hy : y ∈ S) :
    dist x y = min (dist x a + dist a y) (dist x b + dist b y) := by
  obtain ⟨T,hT⟩ := g.arc x y
  have hs : IsClosed (interior S)ᶜ := isOpen_interior.isClosed_compl
  obtain ⟨z,hz,hzS,hn⟩ := isPreconnected_closed_iff.mp hT.topology.2 S (interior S)ᶜ
    h.topology.1 hs (fun z _ => or_iff_not_imp_left.mpr fun h' hi => h' (interior_subset hi))
    ⟨y,hT.finish,hy⟩ ⟨x,hT.start,fun hi => hx (interior_subset hi)⟩
  apply le_antisymm (le_min (dist_triangle _ _ _) (dist_triangle _ _ _))
  have he := hT.sum hz
  rw [dist_comm y z] at he
  by_cases ha : z = a
  · subst z
    exact (min_le_left _ _).trans he.le
  by_cases hb : z = b
  · subst z
    exact (min_le_right _ _).trans he.le
  exact (hn (mem_interior_iff_mem_nhds.mpr (h.inner g hzS ha hb))).elim

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Filter
variable {L : Type} [MetricSpace L] {a b c x y : L} {S T : Set L}

theorem Arc.join (h : Arc a b S) (g : Arc b c T)
    (he : dist a b + dist b c = dist a c) : Arc a c (S ∪ T) := by
  have h₁ (x) (hx : x ∈ T) : dist a x = dist a b + dist b x := by
    linarith [g.sum hx,dist_triangle a b x,dist_triangle_right a c x]
  have h₂ (x) (hx : x ∈ S) (y) (hy : y ∈ T) :
      dist x y = |dist a x - dist a y| := by
    have hxy : dist a x ≤ dist a y := by
      linarith [h.extent x hx,h₁ _ hy,dist_nonneg (x := b) (y := y)]
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith [h.sum hx,h₁ _ hy,dist_triangle_left x y b,dist_triangle a x y]
  refine ⟨Or.inl h.start,Or.inr g.finish,?_,?_,?_⟩
  · rintro x (hx | hx)
    · linarith [h.extent x hx,dist_nonneg (x := b) (y := c)]
    · linarith [h₁ x hx,g.extent x hx]
  · rintro x (hx | hx) y (hy | hy)
    · exact h.line x hx y hy
    · exact h₂ x hx y hy
    · rw [dist_comm x y,abs_sub_comm]
      exact h₂ y hy x hx
    · rw [h₁ x hx,h₁ y hy,add_sub_add_left_eq_sub]
      exact g.line x hx y hy
  · intro t ht
    rcases le_total t (dist a b) with h₃ | h₃
    · obtain ⟨x,hx,he'⟩ := h.full t ⟨ht.1,h₃⟩
      exact ⟨x,Or.inl hx,he'⟩
    · obtain ⟨x,hx,he'⟩ := g.full (t-dist a b) ⟨by linarith,by linarith [ht.2]⟩
      exact ⟨x,Or.inr hx,by linarith [h₁ x hx]⟩

variable [CompactSpace L]

theorem Arc.diam_sum (h : Arc a b S) (g : Track L) (hd : ∀ x y : L, dist x y ≤ dist a b)
    (x : L) : dist a x + dist b x = dist a b := by
  by_cases hx : x ∈ S
  · exact h.sum hx
  let t := (dist b x + dist a b - dist a x)/2
  have ht : t ∈ Icc 0 (dist a b) := by
    unfold t
    constructor <;> linarith [hd a x,hd b x,dist_nonneg (x := a) (y := x),
      dist_nonneg (x := b) (y := x)]
  obtain ⟨y,hy,he⟩ := h.full _ ht
  have hh := h.gate g hx hy
  rw [dist_comm x a,dist_comm x b,min_eq_left
      (by unfold t at he;linarith [h.sum hy] : dist a x + dist a y ≤ dist b x + dist b y)] at hh
  unfold t at he
  linarith [hd x y,dist_triangle_right a b x]

theorem Arc.separate (h : Arc a b S) (g : Track L) (hT : Arc a b T)
    (hx : x ∈ T) (hn : x ∉ S) (hy : y ∈ T) (ha : y ≠ a) (hb : y ≠ b) : y ∉ S := by
  intro hy'
  have h₁ := h.gate g hn hy'
  have hxa : x ≠ a := fun e => hn (e.symm ▸ h.start)
  have hxb : x ≠ b := fun e => hn (e.symm ▸ h.finish)
  have h₂ := hT.line x hx y hy
  rw [dist_comm x a,dist_comm x b] at h₁
  have h₃ : dist x y < min (dist a x + dist a y) (dist b x + dist b y) := by
    rw [h₂]
    apply lt_min <;> apply abs_lt.mpr <;> constructor <;>
      linarith [dist_pos.mpr hxa.symm,dist_pos.mpr hxb.symm,dist_pos.mpr ha.symm,
        dist_pos.mpr hb.symm,hT.sum hx,hT.sum hy]
  exact h₃.ne h₁

theorem Arc.cover (h : Arc a b S) (g : Track L) (hd : ∀ x y : L, dist x y ≤ dist a b)
    (hT : Arc a b T) (hx : x ∈ T) (hn : x ∉ S) : S ∪ T = univ := by
  apply eq_univ_of_forall
  intro y
  by_contra hbad
  obtain ⟨hy,hy'⟩ := not_or.mp hbad
  obtain ⟨V,hV⟩ := g.arc a y
  obtain ⟨W,hW⟩ := g.arc y b
  have hVW := hV.join hW (by rw [dist_comm y b];exact h.diam_sum g hd y)
  have hyVW : y ∈ V ∪ W := Or.inl hV.finish
  have ha : dist a b > 0 := (dist_pos.mpr (show a ≠ y from fun e => hy (e ▸ h.start))).trans_le
    (hd _ _)
  let d := dist a b/3
  have hd₁ : 0 < d := by unfold d;positivity
  have hd₂ : 2*d < dist a b := by unfold d;linarith
  have hd₃ : d < π/2 := by linarith [g.diam a b]
  have hne {z : L} (h₁ : 0 < dist a z) (h₂ : dist a z < dist a b) : z ≠ a ∧ z ≠ b :=
    ⟨(dist_pos.mp h₁).symm,fun e => h₂.ne (by rw [e])⟩
  obtain ⟨v,hv,hev⟩ := h.full d ⟨hd₁.le,by linarith⟩
  obtain ⟨w,hw,hew⟩ := hT.full d ⟨hd₁.le,by linarith⟩
  have hwn := hne (z := w) (by linarith) (by linarith)
  have hgw := h.gate g (h.separate g hT hx hn hw hwn.1 hwn.2) hv
  rw [dist_comm w a,dist_comm w b,min_eq_left (by linarith [h.sum hv,hT.sum hw])] at hgw
  have hu := g.unique a v w d ⟨hd₁,hd₃,hev,hew,by linarith [dist_comm v w]⟩
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hu
  let t := min (r/2) d
  have h₁ : 0 < t := lt_min (half_pos hr) hd₁
  have h₂ : t ≤ d := min_le_right _ _
  have h₃ : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  obtain ⟨z,hz,hez⟩ := hT.full t ⟨h₁.le,by linarith⟩
  obtain ⟨q,hq,heq⟩ := hVW.full t ⟨h₁.le,by linarith⟩
  have hzn := hne (z := z) (by linarith) (by linarith)
  have hqn := hne (z := q) (by linarith) (by linarith)
  have hz' := h.separate g hT hx hn hz hzn.1 hzn.2
  have hq' := h.separate g hVW hyVW hy hq hqn.1 hqn.2
  have hq'' := hT.separate g hVW hyVW hy' hq hqn.1 hqn.2
  have hzq : (z,q) ∈ ball (a,a) r := by
    rw [mem_ball,Prod.dist_eq,dist_comm z a,dist_comm q a,hez,heq,max_self]
    exact h₃
  have he : dist z v = dist q v := by
    rw [h.gate g hz' hv,h.gate g hq' hv,dist_comm z a,dist_comm q a,dist_comm z b,dist_comm q b,
      show dist b z = dist b q by linarith [hT.sum hz,hVW.sum hq],hez,heq]
  exact hq'' ((show z = q from hr' hzq he) ▸ hz)

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Filter
variable {L : Type} [MetricSpace L] {a b x y : L} {S T : Set L}

structure Loop (a b : L) (S T : Set L) : Prop where
  pos : 0 < dist a b
  first : Arc a b S
  second : Arc a b T
  covers : ∀ x, x ∈ S ∨ x ∈ T
  cross : ∀ x ∈ S, ∀ y ∈ T, dist x y =
    min (dist a x + dist a y) (2*dist a b - (dist a x + dist a y))

theorem Track.cases [CompactSpace L] [Nonempty L] (g : Track L) :
    ∃ a b : L, 0 < dist a b ∧
      (Arc a b univ ∨ ∃ S T, Loop a b S T) := by
  obtain ⟨⟨a,b⟩,_,hd⟩ := (isCompact_univ (X := L × L)).exists_isMaxOn univ_nonempty
    (continuous_fst.dist continuous_snd).continuousOn
  have hd' (x y : L) : dist x y ≤ dist a b := hd (mem_univ (x,y))
  obtain ⟨z,hz,_⟩ := g.third a b
  have hp := (dist_pos.mpr hz.symm).trans_le (hd' a z)
  refine ⟨a,b,hp,?_⟩
  obtain ⟨S,hS⟩ := g.arc a b
  by_cases hh : ∀ x, x ∈ S
  · rw [← eq_univ_of_forall hh]
    exact Or.inl hS
  obtain ⟨x,hx⟩ := not_forall.mp hh
  obtain ⟨V,hV⟩ := g.arc a x
  obtain ⟨W,hW⟩ := g.arc x b
  have hT := hV.join hW (by rw [dist_comm x b];exact hS.diam_sum g hd' x)
  have hxt : x ∈ V ∪ W := Or.inl hV.finish
  refine Or.inr ⟨S,_,hp,hS,hT,fun u => ?_,?_⟩
  · change u ∈ S ∪ (V ∪ W)
    rw [hS.cover g hd' hT hxt hx]
    exact mem_univ _
  intro u hu v hv
  by_cases ha : v = a
  · subst v
    rw [dist_self,add_zero,dist_comm u a,min_eq_left (by linarith [hS.extent u hu])]
  by_cases hb : v = b
  · subst v
    rw [dist_comm u b,min_eq_right (by linarith [dist_nonneg (x := a) (y := u)])]
    linarith [hS.sum hu]
  rw [dist_comm u v,hS.gate g (hS.separate g hT hxt hx hv ha hb) hu,dist_comm v a,dist_comm v b,
    add_comm (dist a v),show dist b v + dist b u = 2 * dist a b - (dist a u + dist a v)
      by linarith [hS.sum hu,hT.sum hv]]

theorem Loop.swap (h : Loop a b S T) : Loop a b T S := by
  refine ⟨h.pos,h.second,h.first,fun u => (h.covers u).symm,?_⟩
  intro u hu v hv
  rw [dist_comm,h.cross v hv u hu,add_comm (dist a v)]

theorem Loop.rev (h : Loop a b S T) : Loop b a S T := by
  refine ⟨by rw [dist_comm];exact h.pos,h.first.reverse,h.second.reverse,h.covers,?_⟩
  intro u hu v hv
  rw [h.cross u hu v hv,dist_comm b a,min_comm]
  congr 1 <;> linarith [h.first.sum hu,h.second.sum hv]

theorem Arc.pick (h : Arc a b S) (t : ℝ) (h₁ : 0 ≤ t) (h₂ : t ≤ dist a b) :
    ∃ x ∈ S, dist a x = t := h.full _ ⟨h₁,h₂⟩

theorem Loop.quadrants_aux (h : Loop a b S T) (hx : x ∈ S) (ht : dist a x ≤ dist a b/2) :
    ∃ v w, (dist x v = dist a b/2 ∧ dist x w = dist a b/2 ∧ dist v w = dist a b) := by
  obtain ⟨v,hv,hev⟩ := h.first.pick (dist a x + dist a b/2)
    (by linarith [h.pos,dist_nonneg (x := a) (y := x)]) (by linarith)
  obtain ⟨w,hw,hew⟩ := h.second.pick (dist a b/2 - dist a x)
    (by linarith) (by linarith [h.pos,dist_nonneg (x := a) (y := x)])
  refine ⟨v,w,?_,?_,?_⟩
  · rw [h.first.line_le hx hv (by linarith [h.pos])]
    linarith
  · rw [h.cross x hx w hw,min_eq_left (by linarith [h.pos])]
    linarith
  · rw [h.cross v hv w hw,min_eq_left (by linarith)]
    linarith

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Filter Globalization Coordinates Sector Topology
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {U : Set X}
  {p x z : X} {hg : geodesicSpace X} {u v w : L} {d : ℝ}

theorem Loop.quadrants {S T : Set L} (h : Loop u v S T) (x : L) :
    ∃ a b, dist x a = dist u v/2 ∧ dist x b = dist u v/2 ∧ dist a b = dist u v := by
  have aux {V W} (g : Loop u v V W) (hx : x ∈ V) :
      ∃ a b, dist x a = dist u v/2 ∧ dist x b = dist u v/2 ∧ dist a b = dist u v := by
    rcases le_total (dist u x) (dist u v/2) with h₁ | h₁
    · exact g.quadrants_aux hx h₁
    rw [dist_comm u v]
    exact g.rev.quadrants_aux hx (by rw [dist_comm v u];linarith [g.first.sum hx])
  exact (h.covers x).elim (aux h) (aux h.swap)

structure LocalData (k : ℝ) (hg : geodesicSpace X) (p : X) (U : Set X) : Prop where
  near : U ∈ 𝓝 p
  op : IsOpen U
  triple : Triple k U
  pos : 0 < k
  mid : MidpointComparison k X
  dim : dimH (univ : Set X) = 2

def Grid (k : ℝ) (U : Set X) (x p z : X) :=
  ∃ B : Fin 2 → X, Frame k U x (two p z) B ∧ ∀ i, π-tol < ang k x (two p z i) (B i)

def Patch (p z x : X) :=
  ∃ R ∈ 𝓝 x, IsOpen R ∧ InjOn (fun y => (dist p y,dist y z)) R ∧
    ∀ y ∈ R, ∀ W ∈ 𝓝 y, (fun q => (dist p q,dist q z)) '' W ∈ 𝓝 (dist p y,dist y z)

theorem Grid.patch [CompactSpace X] (h : Grid k U x p z) (D : LocalData k hg p U) :
    Patch p z x := by
  obtain ⟨B,f,fo⟩ := h
  obtain ⟨R,hr,hx,hf,hl⟩ := f.bounds fo D.pos D.op D.triple hg D.mid D.dim
  refine ⟨R,hr.mem_nhds hx,hr,?_,?_⟩
  · intro a ha b hb he
    have h₁ : dist p a = dist p b := congrArg Prod.fst he
    have h₂ : dist a z = dist b z := congrArg Prod.snd he
    by_contra hn
    obtain ⟨i,hi⟩ := hl a ha b hb hn
    have heq : C k a (two p z i) = C k b (two p z i) := by
      cases i using Fin.cases
      · change C k a p = C k b p
        unfold C
        rw [dist_comm a p,dist_comm b p,h₁]
      · change C k a z = C k b z
        unfold C
        rw [h₂]
    rw [heq,sub_self,abs_zero] at hi
    exact (mul_pos (mul_pos tol_pos (sp D.pos hn)) (half_pos (sp D.pos (f.neL i)))).not_ge hi
  intro y hy W hW
  have hh := (hf y hy).open_at (by decide) D.pos D.op D.triple hg D.mid hW
  let F : ℝ × ℝ → Fin 2 → ℝ := fun r => two (cosh (k*r.1)) (cosh (k*r.2))
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    cases i using Fin.cases
    · change Continuous fun q : ℝ × ℝ => cosh (k*q.1)
      fun_prop
    · change Continuous fun q : ℝ × ℝ => cosh (k*q.2)
      fun_prop
  have he : F (dist p y,dist y z) = coords k (two p z) y := by
    funext i
    cases i using Fin.cases
    · change cosh (k*dist p y) = cosh (k*dist y p)
      rw [dist_comm]
    · rfl
  have hp : 0 < dist p y := dist_pos.mpr (Ne.symm ((hf y hy).neL 0))
  have hz : 0 < dist y z := dist_pos.mpr ((hf y hy).neL 1)
  rw [← he] at hh
  have h₁ := (hc.tendsto (dist p y,dist y z)) hh
  have h₂ := (continuous_fst.tendsto (dist p y,dist y z)).eventually (lt_mem_nhds hp)
  have h₃ := (continuous_snd.tendsto (dist p y,dist y z)).eventually (lt_mem_nhds hz)
  have hinj {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : cosh (k*a) = cosh (k*b)) :
      a = b := mul_left_cancel₀ D.pos.ne' (cosh_strictMonoOn.injOn
      (mul_nonneg D.pos.le ha) (mul_nonneg D.pos.le hb) hab)
  filter_upwards [h₁,h₂,h₃] with q hq hq₁ hq₂
  obtain ⟨a,ha,ha'⟩ := hq
  refine ⟨a,ha,Prod.ext ?_ ?_⟩
  · change dist p a = q.1
    rw [dist_comm p a]
    exact hinj dist_nonneg hq₁.le (congrFun ha' 0)
  · exact hinj dist_nonneg hq₂.le (congrFun ha' 1)

variable [CompactSpace X] [CompactSpace L] {P : Polar k hg p L}

omit [CompactSpace L] in
theorem Across.grid {ι : Type*} {l : Filter ι} {s : Scale l} {a b c : ι → X}
    (h : Across u v w d) (D : LocalData k hg p U) (ha : At P s a 1 u)
    (hb : At P s b 1 u) (hc : At P s c (1/cos d) v) :
    ∀ᶠ i in l, Grid k U (a i) p (c i) ∧
      (dist p (a i) = dist p (b i) → dist (a i) (c i) = dist (b i) (c i) → a i = b i) := by
  obtain ⟨y,hy,_⟩ := P.realize s D.triple D.near (by norm_num : (0:ℝ) < 2) u
  obtain ⟨z,hz,_⟩ := P.realize s D.triple D.near (one_div_pos.mpr h.cos_pos) w
  have hf := h.axes D.triple D.near ha hy hc hz
  have hs := hf.separate D.pos D.near D.op D.triple hg D.mid D.dim ha.tends
    (show Dlim s b a 0 by simpa [Dlim,chord_self] using hb.chord_limit ha D.triple D.near)
  filter_upwards [hf.frame D.pos D.near ha.tends,hs] with i hi hi'
  let B := fun j => two y z j i
  have he : (fun j => two (fun _ => p) c j i) = two p (c i) := by
    funext j
    cases j using Fin.cases <;> rfl
  have ff : Frame k U (a i) (two p (c i)) B := he ▸ hi.1
  refine ⟨⟨B,ff,fun j => by rw [← he];exact (hi.2 j).2.2.2⟩,?_⟩
  intro h₁ h₂
  by_contra hn
  obtain ⟨j,hj⟩ := hi' hn
  have hne := hi.1.neL j
  have eq : C k (a i) (two (fun _ => p) c j i) = C k (b i) (two (fun _ => p) c j i) := by
    cases j using Fin.cases
    · change C k (a i) p = C k (b i) p
      unfold C
      rw [dist_comm (a i) p,dist_comm (b i) p,h₁]
    · change C k (a i) (c i) = C k (b i) (c i)
      unfold C
      rw [h₂]
  rw [eq,sub_self,abs_zero] at hj
  exact (mul_pos (mul_pos tol_pos (sp D.pos hn)) (half_pos (sp D.pos hne))).not_ge hj

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Filter Globalization Coordinates Sector Topology
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {U : Set X}
  {p x : X} {hg : geodesicSpace X} {u v : L} {d : ℝ} {ι : Type*} {l : Filter ι}

theorem chord_strict {a t b : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hb : b ≤ π) (h : t < b) :
    chord 1 a t < chord 1 a b := by
  have hh : cos b < cos t := cos_lt_cos_of_nonneg_of_le_pi ht hb h
  have hh' : chord 1 a t ^ 2 < chord 1 a b ^ 2 := by
    rw [chord_sq zero_le_one ha.le,chord_sq zero_le_one ha.le]
    unfold Q
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left hh (by positivity)) _
  exact lt_of_pow_lt_pow_left₀ 2 (sqrt_nonneg _) hh'

abbrev Probe (p : X) := {x : X // p ≠ x} × {a : ℝ // 0 < a}

noncomputable def point (hg : geodesicSpace X) (z : Probe p) (r : ℝ) :=
  ray hg p z.1.val (min (z.2.val*r) (dist p z.1.val))

theorem point_cont (hg : geodesicSpace X) (z : Probe p) :
    ContinuousOn (point hg z) (Ici 0) := by
  refine (ray_cont hg p z.1.val).comp (f := fun r => min (z.2.val*r) (dist p z.1.val))
    (by fun_prop) ?_
  exact fun _ hr => ⟨le_min (mul_nonneg z.2.property.le hr) dist_nonneg,min_le_right _ _⟩

namespace Polar
variable (P : Polar k hg p L)

noncomputable def data (hg : geodesicSpace X) (p x : X) (z : Probe p) :=
  dist x (point hg z (dist p x)) / dist p x

noncomputable def ideal (u : L) (z : Probe p) := chord 1 z.2.val (dist u (P.dir z.1.val))

/-- 在中心处保留方向，用对各探测点的归一化距离描述收敛。 -/
abbrev Space : Type := {q : X × (Probe p → ℝ) //
  (q.1 ≠ p ∧ q.2 = data hg p q.1) ∨ (q.1 = p ∧ q.2 ∈ range P.ideal)}

noncomputable def rim (u : L) : P.Space := ⟨(p,P.ideal u),Or.inr ⟨rfl,mem_range_self _⟩⟩
noncomputable def base (q : P.Space) : X := q.val.1
noncomputable def level (q : P.Space) := dist p (P.base q)
noncomputable def read (z : Probe p) (q : P.Space) := q.val.2 z

noncomputable def lift (x : X) : P.Space := by
  classical
  exact if h : p = x then P.rim (P.dir x) else ⟨(x,data hg p x),Or.inl ⟨Ne.symm h,rfl⟩⟩

theorem lift_val (hx : p ≠ x) : (P.lift x).val = (x,data hg p x) := by simp [lift,hx]
@[simp] theorem base_lift (x : X) : P.base (P.lift x) = x := by
  by_cases h : p = x
  · rw [← h]
    simp [base,lift,rim]
  · unfold base;rw [P.lift_val h]

@[simp] theorem level_lift (x : X) : P.level (P.lift x) = dist p x := by simp [level]
@[simp] theorem level_rim (u : L) : P.level (P.rim u) = 0 := dist_self p
@[simp] theorem read_rim (z : Probe p) (u : L) :
    P.read z (P.rim u) = chord 1 z.2.val (dist u (P.dir z.1.val)) := rfl
theorem read_lift (z : Probe p) (hx : p ≠ x) :
    P.read z (P.lift x) = data hg p x z := by unfold read;rw [P.lift_val hx]

theorem base_cont : Continuous P.base := continuous_subtype_val.fst
theorem level_cont : Continuous P.level := continuous_const.dist P.base_cont
theorem read_cont (z : Probe p) : Continuous (P.read z) :=
  (continuous_apply z).comp continuous_subtype_val.snd

theorem rim_cont : Continuous P.rim := by
  apply Continuous.subtype_mk
  exact continuous_const.prodMk (continuous_pi fun z => by unfold ideal chord Q;fun_prop)

theorem rim_inj : Function.Injective P.rim := by
  intro u v he
  by_contra hn
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp (P.dense u) _ (half_pos (dist_pos.mpr hn))
  change dist u (P.dir x.val) < dist u v/2 at hx
  have he' := congrArg (P.read (x,⟨1,zero_lt_one⟩)) he
  exact (chord_strict zero_lt_one dist_nonneg (P.diam v (P.dir x.val))
    (by linarith [dist_triangle_right u v (P.dir x.val)] : dist u (P.dir x.val) < _)).ne he'

theorem lift_cont (hx : p ≠ x) : ContinuousAt P.lift x := by
  rw [ContinuousAt,tendsto_subtype_rng,P.lift_val hx]
  have hr : Continuous fun y => dist p y := continuous_const.dist continuous_id
  have hc (z : Probe p) : ContinuousAt (fun y => data hg p y z) x := by
    have hp := (point_cont hg z).comp_continuous hr (fun _ => dist_nonneg)
    exact (continuousAt_id.dist hp.continuousAt).div hr.continuousAt (dist_pos.mpr hx).ne'
  refine (tendsto_id.prodMk_nhds (tendsto_pi_nhds.mpr (fun z => hc z))).congr' ?_
  filter_upwards [hr.continuousAt.eventually (lt_mem_nhds (dist_pos.mpr hx))] with y hy
  exact (P.lift_val (dist_pos.mp hy)).symm

theorem zero_level {q : P.Space} (h : P.level q = 0) : ∃ u, P.rim u = q := by
  have e : p = q.val.1 := dist_eq_zero.mp h
  obtain ⟨u,hu⟩ := (q.property.resolve_left (fun b => b.1 e.symm)).2
  exact ⟨u,Subtype.ext (Prod.ext e hu)⟩

theorem lift_base {q : P.Space} (hq : 0 < P.level q) : P.lift (P.base q) = q := by
  have hn : p ≠ q.val.1 := dist_pos.mp hq
  exact Subtype.ext ((P.lift_val hn).trans (Prod.ext rfl
    (q.property.resolve_right (fun b => hn b.1.symm)).2.symm))

variable {P}
theorem lift_lim {s : Scale l} {f : ι → X} (h : At P s f 1 u)
    (D : LocalData k hg p U) : Tendsto (fun i => P.lift (f i)) l (𝓝 (P.rim u)) := by
  rw [tendsto_subtype_rng]
  let t : Scale l := ⟨fun i => dist p (f i),by
    simpa only [dist_comm p] using tendsto_iff_dist_tendsto_zero.mp h.tends,
    h.ne.mono (fun _ hi => dist_pos.mpr hi)⟩
  have ht : At P t f 1 u := ⟨zero_lt_one,tendsto_const_nhds.congr'
    (t.pos.mono fun _ hi => (div_self hi.ne').symm),h.direction⟩
  have hc (z : Probe p) : Tendsto (fun i => data hg p (f i) z) l (𝓝 (P.ideal u z)) := by
    have hh := ht.chord_limit (P.along t D.triple D.near z.1.property z.2.property)
      D.triple D.near
    apply hh.congr'
    filter_upwards [t.right.eventually (ev_mul z.2.property (dist_pos.mpr z.1.property))] with i hi
    unfold data point
    rw [min_eq_left hi.2]
  refine (h.tends.prodMk_nhds (tendsto_pi_nhds.mpr hc)).congr' ?_
  filter_upwards [h.ne] with i hi
  exact (P.lift_val hi).symm

end Polar
end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions.Polar
open Metric Real Filter Globalization Coordinates Sector Topology
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {U : Set X}
  {p x : X} {hg : geodesicSpace X} {u v : L} {d : ℝ}
  {ι : Type*} {l : Filter ι} {P : Polar k hg p L}

theorem at_base {f : ι → P.Space} {s : Scale l}
    (he : ∀ᶠ i in l, P.level (f i) = s.r i)
    (h : Tendsto (fun i => P.dir (P.base (f i))) l (𝓝 u)) :
    At P s (fun i => P.base (f i)) 1 u := by
  refine ⟨zero_lt_one,tendsto_const_nhds.congr' ?_,h⟩
  filter_upwards [s.pos,he] with i hi he'
  change 1 = P.level (f i) / s.r i
  rw [he',div_self hi.ne']

theorem base_lim {f : ι → P.Space} (D : LocalData k hg p U) {s : Scale l}
    (he : ∀ᶠ i in l, P.level (f i) = s.r i)
    (h : Tendsto (fun i => P.dir (P.base (f i))) l (𝓝 u)) :
    Tendsto f l (𝓝 (P.rim u)) := by
  apply (lift_lim (at_base he h) D).congr'
  filter_upwards [s.pos,he] with i hi he'
  exact P.lift_base (he'.symm ▸ hi)

theorem compact [CompactSpace X] [CompactSpace L] (P : Polar k hg p L) (D : LocalData k hg p U) :
    CompactSpace P.Space := by
  apply isCompact_univ_iff.mp
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro F _
  rcases F.em (fun q => 0 < P.level q) with hs | hs
  · obtain ⟨x,hx⟩ := ultra_compact F P.base
    by_cases h : p = x
    · subst x
      obtain ⟨u,hu⟩ := ultra_compact F (fun q => P.dir (P.base q))
      have ht : Tendsto P.level F (𝓝 0) := by
        simpa only [dist_self] using! (tendsto_const_nhds (x := p)).dist hx
      let s : Scale (F : Filter P.Space) := ⟨P.level,ht,hs⟩
      exact ⟨P.rim u,mem_univ _,tendsto_id'.mp (base_lim (f := id) (s := s) D
        (Eventually.of_forall fun _ => rfl) hu)⟩
    · refine ⟨P.lift x,mem_univ _,tendsto_id'.mp (((P.lift_cont h).tendsto.comp hx).congr' ?_)⟩
      filter_upwards [hs] with q hq
      exact P.lift_base hq
  · have hh : ∀ᶠ q in (F : Filter P.Space), q ∈ range P.rim := by
      filter_upwards [hs] with q hq
      exact P.zero_level (le_antisymm (not_lt.mp hq) dist_nonneg)
    obtain ⟨q,_,hq⟩ := (isCompact_range P.rim_cont).ultrafilter_le_nhds' F hh
    exact ⟨q,mem_univ _,hq⟩

theorem at_rim [CompactSpace L] {f : ι → P.Space} (D : LocalData k hg p U)
    (h : Tendsto f l (𝓝 (P.rim u))) {s : Scale l}
    (he : ∀ᶠ i in l, P.level (f i) = s.r i) :
    At P s (fun i => P.base (f i)) 1 u := by
  apply at_base he
  rw [tendsto_iff_ultrafilter]
  intro F hF
  obtain ⟨v,hv⟩ := ultra_compact F (fun i => P.dir (P.base (f i)))
  have heq := P.rim_inj (tendsto_nhds_unique (base_lim (s := s.atFilter hF) D
    (he.filter_mono hF) hv) (h.mono_left hF))
  exact heq ▸ hv

end BoundaryEstimate.Directions.Polar


namespace BoundaryEstimate.Directions
open Metric Real Filter Globalization Coordinates Sector Topology
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {U : Set X}
  {p x : X} {hg : geodesicSpace X} {u v w : L} {d : ℝ} {P : Polar k hg p L}

def SliceOpen {Y : Type*} [TopologicalSpace Y] (R A : Y → ℝ) (q : Y) :=
  ∀ V ∈ 𝓝 q, A '' (V ∩ {y | R y = R q}) ∈ 𝓝 (A q)

theorem Polar.read_eq (P : Polar k hg p L) (z : Probe p) {q : P.Space}
    (hp : 0 < P.level q) :
    P.read z q = dist (P.base q) (point hg z (P.level q)) / P.level q := by
  conv => lhs; rw [← P.lift_base hp,P.read_lift z (dist_pos.mp hp)]
  rfl

theorem Polar.slice_open (P : Polar k hg p L) (z : Probe p) {q : P.Space}
    (hp : 0 < P.level q) (h : Patch p (point hg z (P.level q)) (P.base q)) :
    SliceOpen P.level (P.read z) q := by
  obtain ⟨W,hW,_,_,hh⟩ := h
  intro V hV
  have hn : p ≠ P.base q := dist_pos.mp hp
  have hl := P.lift_cont hn
  rw [ContinuousAt,P.lift_base hp] at hl
  have he := hh _ (mem_of_mem_nhds hW) _ (hl hV)
  let f := fun a : ℝ => (P.level q,a * P.level q)
  have hf : Continuous f := by unfold f;fun_prop
  have heq : f (P.read z q) = (dist p (P.base q),dist (P.base q) (point hg z (P.level q))) := by
    unfold f
    rw [P.read_eq z hp,div_mul_cancel₀ _ hp.ne']
    rfl
  rw [← heq] at he
  filter_upwards [(hf.tendsto _) he] with b hb
  obtain ⟨y,hy,hy'⟩ := hb
  have h₁ : dist p y = P.level q := congrArg Prod.fst hy'
  have h₂ : dist y (point hg z (P.level q)) = b*P.level q := congrArg Prod.snd hy'
  refine ⟨P.lift y,⟨hy,(P.level_lift y).trans h₁⟩,?_⟩
  rw [P.read_lift z (dist_pos.mp (h₁.symm ▸ hp))]
  unfold Polar.data
  rw [h₁,h₂,mul_div_cancel_right₀ _ hp.ne']

structure Window {Y : Type*} [TopologicalSpace Y] (R A : Y → ℝ) (q : Y) : Prop where
  cont : Continuous A
  chart : ∃ V ∈ 𝓝 q, InjOn (fun y => (R y,A y)) V ∧
    ∀ y ∈ V, 0 < R y → SliceOpen R A y

variable [CompactSpace X] [CompactSpace L]

theorem Across.window (D : LocalData k hg p U) {z : Probe p}
    (h : Across u (P.dir z.1.val) w d) (he : z.2.val = 1/cos d) :
    Window P.level (P.read z) (P.rim u) := by
  have hh : ∀ᶠ q : P.Space × P.Space in 𝓝 (P.rim u,P.rim u), P.level q.1 = P.level q.2 →
      (0 < P.level q.1 → SliceOpen P.level (P.read z) q.1) ∧
      (P.read z q.1 = P.read z q.2 → q.1 = q.2) := by
    apply mem_iff_ultrafilter.mpr
    intro F hF
    have h₁ := (continuous_fst.tendsto (P.rim u,P.rim u)).mono_left hF
    have h₂ := (continuous_snd.tendsto (P.rim u,P.rim u)).mono_left hF
    apply Ultrafilter.eventually_imp.mpr
    intro hl
    rcases F.em (fun q => 0 < P.level q.1) with hp | hp
    · have hs := (P.level_cont.tendsto _).comp h₁
      rw [P.level_rim] at hs
      let s : Scale (F : Filter (P.Space × P.Space)) := ⟨_,hs,hp⟩
      have ha := Polar.at_rim D h₁ (s := s) (Eventually.of_forall fun _ => rfl)
      have hb := Polar.at_rim D h₂ (s := s) (hl.mono fun _ e => e.symm)
      have hc : At P s (fun i => point hg z (s.r i)) (1/cos d) (P.dir z.1.val) := by
        rw [← he]
        have ht := P.along s D.triple D.near z.1.property z.2.property
        refine ⟨ht.positive,ht.radial.congr' ?_,ht.direction.congr' ?_⟩ <;>
          filter_upwards [s.right.eventually (ev_mul z.2.property (dist_pos.mpr z.1.property))]
          with i hi <;> unfold point <;> rw [min_eq_left hi.2]
      filter_upwards [h.grid D ha hb hc,hp,hl] with q hq hp' hl'
      have hp₂ : 0 < P.level q.2 := hl' ▸ hp'
      refine ⟨fun _ => P.slice_open z hp' (hq.1.patch D),?_⟩
      intro hr
      rw [P.read_eq z hp',P.read_eq z hp₂,← hl'] at hr
      have eq := hq.2 hl' ((div_left_inj' hp'.ne').mp hr)
      exact (P.lift_base hp').symm.trans ((congrArg P.lift eq).trans (P.lift_base hp₂))
    · obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp
        (h.local_inj P D.near D.op D.triple D.dim)
      have emb := (P.rim_cont.isClosedEmbedding P.rim_inj).isEmbedding
      obtain ⟨A,hA,ha⟩ := (emb.isInducing.nhds_eq_comap u ▸ (show V ∈ 𝓝 u from hV) :
        V ∈ comap P.rim (𝓝 (P.rim u)))
      obtain ⟨B,hB,hb⟩ := (emb.isInducing.nhds_eq_comap u ▸ (show W ∈ 𝓝 u from hW) :
        W ∈ comap P.rim (𝓝 (P.rim u)))
      filter_upwards [h₁ hA,h₂ hB,hp,hl] with q hq₁ hq₂ hn hl'
      refine ⟨fun h' => (hn h').elim,?_⟩
      have hz : P.level q.1 = 0 := le_antisymm (not_lt.mp hn) dist_nonneg
      obtain ⟨a,ea⟩ := P.zero_level hz
      obtain ⟨b,eb⟩ := P.zero_level (hl'.symm.trans hz)
      rw [← ea,← eb,P.read_rim,P.read_rim]
      intro hc
      have e : dist a (P.dir z.1.val) = dist b (P.dir z.1.val) := by
        rcases lt_trichotomy (dist a (P.dir z.1.val)) (dist b (P.dir z.1.val)) with h' | h' | h'
        · exact ((chord_strict z.2.property dist_nonneg (P.diam _ _) h').ne hc).elim
        · exact h'
        · exact ((chord_strict z.2.property dist_nonneg (P.diam _ _) h').ne hc.symm).elim
      have e' : a = b := hVW (show (a,b) ∈ V ×ˢ W from
        ⟨ha (show P.rim a ∈ A by rw [ea];exact hq₁),hb (show P.rim b ∈ B by rw [eb];exact hq₂)⟩) e
      exact congrArg _ e'
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp hh
  exact ⟨P.read_cont z,V ∩ W,inter_mem hV hW,
    fun a ha b hb e => (hVW (show (a,b) ∈ V ×ˢ W from ⟨ha.1,hb.2⟩) (congrArg Prod.fst e)).2
      (congrArg Prod.snd e),
    fun a ha => (hVW (show (a,a) ∈ V ×ˢ W from ha) rfl).1⟩
end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Filter Topology
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {R A : Y → ℝ} {q : Y}

def Approaches (R : Y → ℝ) (q : Y) :=
  ∃ f : ℝ → Y, Tendsto f (𝓝[>] 0) (𝓝 q) ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), R (f r) = r

theorem Window.box (h : Window R A q) (hr : Continuous R) (hq : R q = 0)
    (ha : Approaches R q) :
    ∃ K ∈ 𝓝 q, IsClosed K ∧ InjOn (fun y => (R y,A y)) K ∧
      ∃ J ∈ 𝓝 (A q), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ b ∈ J, ∃ y ∈ K, R y = r ∧ A y = b := by
  obtain ⟨V,hV,hi,ho⟩ := h.chart
  obtain ⟨K,hK,hkc,hkv⟩ := exists_mem_nhds_isClosed_subset hV
  have hk := hi.mono hkv
  refine ⟨K,hK,hkc,hk,?_⟩
  let B := (fun y => (R y,A y)) '' (K \ interior K)
  have hc : IsClosed B := ((hkc.inter isOpen_interior.isClosed_compl).isCompact.image (hr.prodMk h.cont)).isClosed
  have hn : (0,A q) ∉ B := by
    rintro ⟨x,⟨hx,hx'⟩,he⟩
    exact hx' ((hk hx (mem_of_mem_nhds hK) (he.trans (Prod.ext hq.symm rfl))).symm ▸
      mem_interior_iff_mem_nhds.mpr hK)
  obtain ⟨W,hW,T,hT,hs⟩ := mem_nhds_prod_iff.mp (hc.isOpen_compl.mem_nhds hn)
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hT
  let J := ball (A q) d
  have hj : J ∈ 𝓝 (A q) := ball_mem_nhds _ hd
  refine ⟨J,hj,?_⟩
  obtain ⟨f,hf,he⟩ := ha
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hW,he,hf hK,
    ((h.cont.tendsto q).comp hf) hj] with r hr' hw her hfr hb
  let C := A '' (K ∩ {y | R y = r})
  have hcl : IsClosed C :=
    ((hkc.inter (isClosed_eq hr continuous_const)).isCompact.image h.cont).isClosed
  have he' : J ⊆ interior C ∪ Cᶜ := by
    intro b hb'
    by_cases hc' : b ∈ C
    · left
      obtain ⟨y,⟨hy,hy'⟩,rfl⟩ := hc'
      have hy₁ : R y = r := hy'
      have h₀ : y ∈ interior K := by
        by_contra hn'
        exact hs (show (r,A y) ∈ W ×ˢ T from ⟨hw,hd' hb'⟩)
          ⟨y,⟨hy,hn'⟩,Prod.ext hy₁ rfl⟩
      have hh := ho y (hkv hy) (by rw [hy₁];exact hr') K
        (mem_interior_iff_mem_nhds.mp h₀)
      rw [hy₁] at hh
      exact mem_interior_iff_mem_nhds.mpr hh
    · exact Or.inr hc'
  have hm : A (f r) ∈ C := ⟨f r,⟨hfr,her⟩,rfl⟩
  have hsub := (convex_ball (A q) d).isPreconnected.subset_left_of_subset_union isOpen_interior
    hcl.isOpen_compl (disjoint_left.mpr fun _ hi' hc' => hc' (interior_subset hi'))
    he' ⟨_,hb,(he' hb).resolve_right (fun hn' => hn' hm)⟩
  intro b hb'
  obtain ⟨y,⟨hy,hy'⟩,heq⟩ := interior_subset (hsub hb')
  exact ⟨y,hy,hy',heq⟩

variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {U : Set X}
  {p : X} {hg : geodesicSpace X}

theorem Polar.approaches (P : Polar k hg p L) (D : LocalData k hg p U) (u : L) :
    Approaches P.level (P.rim u) := by
  let s : Scale (𝓝[>] (0:ℝ)) := ⟨id,tendsto_id.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
  obtain ⟨f,hf,he⟩ := P.realize s D.triple D.near zero_lt_one u
  refine ⟨_,Polar.lift_lim hf D,?_⟩
  filter_upwards [he] with r hr
  rw [P.level_lift,hr,one_mul]
  rfl

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Metric Real Filter Globalization Coordinates Sector Topology
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {U : Set X}
  {p : X} {hg : geodesicSpace X} {u v w a b : L} {d : ℝ} {P : Polar k hg p L}

theorem Arc.interval (h : Arc a b univ) (x : L) :
    dist a x ∈ Icc 0 (dist a b) := ⟨dist_nonneg,h.extent _ trivial⟩

theorem Arc.length_pos (h : Arc a b univ) (g : Track L) : 0 < dist a b := by
  obtain ⟨x,hx,_⟩ := g.third a b
  exact (dist_pos.mpr hx.symm).trans_le (h.interval x).2

theorem Arc.cut (h : Arc a b univ) (P : Polar k hg p L) (g : Track L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (z : Probe p) (u w : L) (d : ℝ), Across u (P.dir z.1.val) w d ∧
      z.2.val = 1/cos d ∧
      (∀ v, P.read z (P.rim v) ≤ P.read z (P.rim u) → dist a v < ε) ∧
      (∀ v, P.read z (P.rim v) = P.read z (P.rim u) → v = u) := by
  let d := min ε (dist a b)/4
  have hd : 0 < d := by unfold d;exact div_pos (lt_min hε (h.length_pos g)) (by norm_num)
  have hd₁ : 4*d ≤ dist a b := by unfold d;linarith [min_le_right ε (dist a b)]
  have hd₂ : 4*d ≤ ε := by unfold d;linarith [min_le_left ε (dist a b)]
  have hd₃ : d < π/2 := by linarith [P.diam a b]
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp (P.dense a) d hd
  let v := P.dir x.val
  change dist a v < d at hx
  obtain ⟨u,hu,eu⟩ := h.pick (dist a v+d) (by linarith [dist_nonneg (x := a) (y := v)]) (by linarith)
  obtain ⟨w,hw,ew⟩ := h.pick (dist a v+2*d) (by linarith [dist_nonneg (x := a) (y := v)]) (by linarith)
  have hac : Across u v w d := by
    refine ⟨hd,hd₃,?_,?_,?_⟩
    · rw [dist_comm,h.line_le (mem_univ v) hu (by linarith)]
      linarith
    · rw [h.line_le hu hw (by linarith)]
      linarith
    · rw [h.line_le (mem_univ v) hw (by linarith)]
      linarith
  let z : Probe p := (x,⟨1/cos d,one_div_pos.mpr hac.cos_pos⟩)
  have hh (t s : L) (he : P.read z (P.rim t) ≤ P.read z (P.rim s)) : dist t v ≤ dist s v := by
    by_contra! h'
    exact he.not_gt (chord_strict z.2.property dist_nonneg (P.diam _ _) h')
  refine ⟨z,u,w,d,hac,rfl,?_,?_⟩
  · intro t ht
    linarith [hh _ _ ht,hac.left,dist_triangle_right a t v]
  · intro t ht
    have he := le_antisymm (hh _ _ ht.le) (hh _ _ ht.ge)
    rw [hac.left,h.line _ (mem_univ t) v (mem_univ v)] at he
    apply h.inject (mem_univ _) hu
    rcases le_total (dist a v) (dist a t) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at he;linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at he
      linarith [dist_nonneg (x := a) (y := t)]

theorem Polar.near_zero [CompactSpace X] [CompactSpace L] (P : Polar k hg p L)
    (D : LocalData k hg p U) {C V : Set P.Space} (hc : IsClosed C) (hv : IsOpen V)
    (h : ∀ u, P.rim u ∈ C → P.rim u ∈ V) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ q ∈ C, P.level q = r → q ∈ V := by
  let _ := P.compact D
  have hh := ((hc.inter hv.isClosed_compl).isCompact.image P.level_cont).isClosed
  have hn : 0 ∉ P.level '' (C ∩ Vᶜ) := by
    rintro ⟨q,⟨hq,hq'⟩,he⟩
    obtain ⟨u,rfl⟩ := P.zero_level he
    exact hq' (h u hq)
  filter_upwards [hh.isOpen_compl.mem_nhds hn] with r hr q hq he
  exact by_contradiction fun h' => hr ⟨q,⟨hq,h'⟩,he⟩

theorem Polar.unique_cut [CompactSpace X] [CompactSpace L] (P : Polar k hg p L)
    (D : LocalData k hg p U) {z : Probe p}
    (h : Across u (P.dir z.1.val) w d) (he : z.2.val = 1/cos d)
    (hi : ∀ v, P.read z (P.rim v) = P.read z (P.rim u) → v = u) :
    ∃ J ∈ 𝓝 (P.read z (P.rim u)), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ J,
      ∃! q, P.level q = r ∧ P.read z q = t := by
  let _ := P.compact D
  obtain ⟨K,hK,hc,hj,J,hJ,hj'⟩ := (h.window D he).box P.level_cont
    (P.level_rim u) (P.approaches D u)
  have h₀ := ((isOpen_interior (s := K)).isClosed_compl.isCompact.image
    (P.level_cont.prodMk (P.read_cont z))).isClosed
  have hn : (0,P.read z (P.rim u)) ∉ (fun q => (P.level q,P.read z q)) '' (interior K)ᶜ := by
    rintro ⟨q,hq,heq⟩
    obtain ⟨v,rfl⟩ := P.zero_level (q := q) (congrArg Prod.fst heq)
    rw [hi v (congrArg Prod.snd heq)] at hq
    exact hq (mem_interior_iff_mem_nhds.mpr hK)
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp (h₀.isOpen_compl.mem_nhds hn)
  refine ⟨J ∩ W,inter_mem hJ hW,?_⟩
  filter_upwards [hj',mem_nhdsWithin_of_mem_nhds hV] with r hr hr' t ht
  obtain ⟨q,hq,eq,eq'⟩ := hr t ht.1
  refine ⟨q,⟨eq,eq'⟩,?_⟩
  rintro y ⟨ey,ey'⟩
  have hy : y ∈ interior K := by
    by_contra h'
    exact hVW (show (r,t) ∈ V ×ˢ W from ⟨hr',ht.2⟩) ⟨y,h',Prod.ext ey ey'⟩
  exact hj (interior_subset hy) hq (Prod.ext (ey.trans eq.symm) (ey'.trans eq'.symm))

end BoundaryEstimate.Directions


/-! 平面中的唯一零点若有连续局部逆，则外圈的像不能完全落在右半平面。 -/

namespace BoundaryEstimate.Plane
open Metric Filter Topology Complex

private theorem lift_agree {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h)
    (he : ∀ t, exp (g t) = exp (h t)) (t₀ : ℝ) (ht : g t₀ = h t₀) : g = h := by
  let f : C(ℝ,ℂ) := ⟨fun t => exp (g t),continuous_exp.comp hg⟩
  have hu := isCoveringMapOn_exp.existsUnique_continuousMap_lifts f (a₀ := t₀)
    (e₀ := g t₀) rfl (fun _ => exp_ne_zero _)
  have eq := hu.unique (y₁ := (⟨g,hg⟩ : C(ℝ,ℂ))) (y₂ := (⟨h,hh⟩ : C(ℝ,ℂ)))
    ⟨rfl,rfl⟩ ⟨ht.symm,funext fun t => (he t).symm⟩
  exact congrArg DFunLike.coe eq

private theorem winding {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hn : ∀ x, f x ≠ 0)
    (hp : ∀ s, f (s,2*Real.pi) = f (s,0))
    (ho : ∀ t, 0 < (f (1,t)).re)
    (he : ∀ t : ℝ, f (0,t) = f (0,0) * exp (t*I)) : False := by
  let F : C(ℝ × ℝ,ℂ) := ⟨f,hf⟩
  obtain ⟨k,⟨_,hk⟩,_⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := (0,0)) (exp_log (hn (0,0))) hn
  have e (s t : ℝ) : exp (k (s,t)) = f (s,t) := congrFun hk (s,t)
  let g : ℝ → ℂ := fun t => log (f (1,t)) - log (f (1,0)) + k (1,0)
  have cg : Continuous g := by
    have hh : Continuous fun t : ℝ => log (f (1,t)) :=
      (show Continuous fun t : ℝ => f (1,t) by fun_prop).clog (fun t => Or.inl (ho t))
    exact (hh.sub continuous_const).add continuous_const
  have hg : (fun t : ℝ => k (1,t)) = g := by
    refine lift_agree (by fun_prop) cg (fun t => ?_) 0 (by simp [g])
    unfold g
    rw [e,exp_add,exp_sub,exp_log (hn _),exp_log (hn _),e,div_mul_cancel₀ _ (hn _)]
  have hpi : k (1,2*Real.pi) = k (1,0) := by
    change (fun t : ℝ => k (1,t)) (2*Real.pi) = (fun t : ℝ => k (1,t)) 0
    rw [hg]
    simp [g,hp]
  have hc := lift_agree (g := fun s : ℝ => k (s,2*Real.pi)) (h := fun s : ℝ => k (s,0))
    (by fun_prop) (by fun_prop) (fun s => by rw [e,e,hp]) 1 hpi
  have h₀ := lift_agree (g := fun t : ℝ => k (0,t)) (h := fun t : ℝ => k (0,0) + t*I)
    (by fun_prop) (by fun_prop) (fun t => by rw [e,he,exp_add,e]) 0 (by simp)
  have h₁ : k (0,0) + (↑(2*Real.pi : ℝ) : ℂ)*I = k (0,0) :=
    (congrFun h₀ (2*Real.pi)).symm.trans (congrFun hc 0)
  exact (mul_ne_zero (ofReal_ne_zero.mpr (by positivity : (2*Real.pi : ℝ) ≠ 0))
    I_ne_zero) (add_left_cancel (h₁.trans (add_zero _).symm))

theorem disk {c : ℂ} {R : ℝ} {F : ℂ → ℂ} (hr : 0 < R)
    (hf : ContinuousOn F (closedBall c R)) (hc : F c = 0)
    (hn : ∀ z ∈ closedBall c R, F z = 0 → z = c)
    (ho : ∀ z, dist z c = R → 0 < (F z).re)
    {a : ℝ} (ha : 0 < a) {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 a))
    (he : ∀ z ∈ closedBall 0 a, g z ∈ closedBall c R ∧ F (g z) = z) : False := by
  let e : ℝ → ℂ := fun t => a*exp (t*I)
  have ce : Continuous e := by unfold e;fun_prop
  have he' (t) : ‖e t‖ = a := by simp [e,Complex.norm_exp,abs_of_pos ha]
  have hmem (t) : e t ∈ closedBall 0 a := by rw [mem_closedBall,dist_zero_right,he']
  let v : ℝ → ℂ := fun t => g (e t) - c
  have cv : Continuous v := (hg.comp_continuous ce hmem).sub continuous_const
  have hv (t) : 0 < ‖v t‖ := by
    apply norm_pos_iff.mpr
    intro h
    have h₁ := (he _ (hmem t)).2
    rw [show g (e t) = c from sub_eq_zero.mp h,hc] at h₁
    exact ha.ne (by rw [← he' t,← h₁,norm_zero])
  have hv' (t) : ‖v t‖ ≤ R := by
    rw [show ‖v t‖ = dist (g (e t)) c from (dist_eq_norm _ _).symm]
    exact mem_closedBall.mp (he _ (hmem t)).1
  let b := fun q : ℝ × ℝ => min R (‖v q.2‖ + |q.1| * R)
  have hb (q : ℝ × ℝ) : 0 < b q :=
    lt_min hr (add_pos_of_pos_of_nonneg (hv _) (by positivity))
  let w := fun q : ℝ × ℝ => c + (b q / ‖v q.2‖) • v q.2
  have cw : Continuous w := by
    have cb : Continuous b := by unfold b;fun_prop
    exact continuous_const.add ((cb.div (cv.comp continuous_snd).norm
      (fun q => (hv q.2).ne')).smul (cv.comp continuous_snd))
  have hw (q : ℝ × ℝ) : dist (w q) c = b q := by
    unfold w
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos (hb q) (hv _)),div_mul_cancel₀ _ (hv _).ne']
  have hw' (q) : w q ∈ closedBall c R := mem_closedBall.mpr ((hw q).le.trans (min_le_left _ _))
  have h₀ (t : ℝ) : F (w (0,t)) = e t := by
    have hb' : b (0,t) = ‖v t‖ := by simp [b,min_eq_right (hv' t)]
    unfold w
    dsimp only
    rw [hb',div_self (hv t).ne',one_smul,show c + v t = g (e t) by unfold v;abel]
    exact (he _ (hmem t)).2
  apply winding (f := fun q => F (w q)) (hf.comp_continuous cw hw')
  · intro q h'
    exact (dist_pos.mp ((hw q).symm ▸ hb q)) (hn _ (hw' q) h')
  · intro s
    have hp : v (2*Real.pi) = v 0 := by simp [v,e,exp_two_pi_mul_I]
    simp only [w,b,hp]
  · intro t
    apply ho
    rw [hw]
    simp [b]
  · intro t
    rw [h₀,h₀]
    simp [e]

end BoundaryEstimate.Plane


namespace BoundaryEstimate.Directions
open Metric Filter Topology
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]

theorem compactInverse {K : Set Y} (hk : IsCompact K) (hne : K.Nonempty)
    {f : Y → Z} (hc : ContinuousOn f K) {S : Set Z}
    (h : ∀ b ∈ S, ∃! q, q ∈ K ∧ f q = b) :
    ∃ g : Z → Y, ContinuousOn g S ∧ ∀ b ∈ S, g b ∈ K ∧ f (g b) = b := by
  classical
  let g := fun b => if hb : b ∈ S then (h b hb).choose else hne.choose
  have hg (b) (hb : b ∈ S) : g b ∈ K ∧ f (g b) = b := by
    simp only [g,dif_pos hb]
    exact (h b hb).choose_spec.1
  refine ⟨g,?_,hg⟩
  intro b hb
  rw [ContinuousWithinAt,tendsto_iff_ultrafilter]
  intro F hF
  have hs := (show ∀ᶠ z in (F : Filter Z), z ∈ S from hF self_mem_nhdsWithin)
  have ht := hs.mono fun z hz => hg z hz
  obtain ⟨y,hy,hy'⟩ := ultra_exists F hk g (ht.mono fun _ hz => hz.1)
  have he := (hc y hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hy',ht.mono fun _ hz => hz.1⟩)
  have h₀ : Tendsto (f ∘ g) (F : Filter Z) (𝓝 b) :=
    (tendsto_id.mono_left (hF.trans nhdsWithin_le_nhds)).congr' (ht.mono fun _ hz => hz.2.symm)
  have e := (h b hb).unique ⟨hy,tendsto_nhds_unique he h₀⟩ (hg b hb)
  rwa [← e]

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Plane
open Filter Metric Topology Directions
variable {X : Type} [MetricSpace X] {p : X}

theorem plane_chart (hp : p ∉ surfaceBoundary X) :
    ∃ (V : Set ℂ) (f : ℂ → X) (w : ℂ), V ∈ 𝓝 w ∧ f w = p ∧ ContinuousOn f V ∧
      InjOn f V ∧ ∀ W ∈ 𝓝 w, f '' (V ∩ W) ∈ 𝓝 p := by
  classical
  obtain ⟨U,V,hU,hp',hV,⟨e⟩⟩ := not_not.mp hp
  let H := Complex.equivRealProdCLM.toHomeomorph.symm
  let E := e.trans (H.image V)
  let f := fun z => if h : z ∈ H '' V then (E.symm ⟨z,h⟩).val else p
  have hf (z : H '' V) : f z.val = (E.symm z).val := by simp only [f,dif_pos z.property]
  let w := E ⟨p,hp'⟩
  have hw : f w.val = p := by rw [hf];simp [w]
  refine ⟨H '' V,f,w.val,(H.isOpenMap _ hV).mem_nhds w.property,hw,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have he : (H '' V).domRestrict f = fun z => (E.symm z).val := funext hf
    rw [he]
    exact continuous_subtype_val.comp E.symm.continuous
  · intro x hx y hy he
    have he' := (hf ⟨x,hx⟩).symm.trans (he.trans (hf ⟨y,hy⟩))
    exact congrArg Subtype.val (E.symm.injective (Subtype.ext he'))
  intro W hW
  obtain ⟨A,hA,ha,hw'⟩ := _root_.mem_nhds_iff.mp hW
  have ho := hU.isOpenMap_subtype_val _ ((continuous_subtype_val.comp E.continuous).isOpen_preimage
    A ha)
  apply mem_of_superset (ho.mem_nhds (mem_image_of_mem _ (show (⟨p,hp'⟩ : U) ∈
    (Subtype.val ∘ E) ⁻¹' A from hw')))
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨(E x).val,⟨(E x).property,hA hx⟩,by rw [hf,E.symm_apply_apply]⟩

end BoundaryEstimate.Plane


namespace BoundaryEstimate.Plane
open Filter Metric Topology Directions
variable {X : Type} [MetricSpace X] {p : X}

theorem obstruct {G : X → ℝ} (hG : Continuous G) {t : ℝ} {J : Set ℝ} (hJ : J ∈ 𝓝 t)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ b ∈ J, ∃! x : X, dist p x = r ∧ G x = b*r) :
    p ∈ surfaceBoundary X := by
  by_contra hp
  obtain ⟨V,f,w,hV,hw,hf,hi,hW⟩ := plane_chart hp
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (hW _ (ball_mem_nhds _ (show 0 < R/5 by positivity)))
  have ha (x) (hx : dist p x < d) : ∃ z ∈ V, dist z w < R/5 ∧ f z = x := by
    obtain ⟨z,⟨hz,hz'⟩,he⟩ := hs (mem_ball.mpr (by rw [dist_comm];exact hx))
    exact ⟨z,hz,hz',he⟩
  obtain ⟨r,hr₁,hr₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨s,hs₁,hs₂⟩ := exists_between (lt_min hr₁ hd)
  obtain ⟨hsr,hsd⟩ := lt_min_iff.mp hs₂
  have H := hr₂ (show s ∈ Ioo 0 r from ⟨hs₁,hsr⟩) t (mem_of_mem_nhds hJ)
  obtain ⟨x,hx⟩ := H.exists
  obtain ⟨c,hc,hcw,hfc⟩ := ha x (hx.1.trans_lt hsd)
  let K := closedBall c (R/2)
  have hk : K ⊆ V := fun z hz => hr (mem_ball.mpr
    (by linarith [mem_closedBall.mp hz,dist_triangle z c w]))
  let F : ℂ → ℂ := fun z => Complex.equivRealProdCLM.symm
    (dist p (f z) - s,G (f z) - t*dist p (f z))
  have hf' := hf.mono hk
  have hF : ContinuousOn F K := Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    ((((continuous_const.dist continuous_id).comp_continuousOn hf').sub continuousOn_const).prodMk
      ((hG.comp_continuousOn hf').sub (continuousOn_const.mul ((continuous_const.dist continuous_id).comp_continuousOn hf'))))
  have h₀ : F c = 0 := by
    unfold F
    rw [hfc,hx.1,hx.2]
    simp
  have hu : ∀ᶠ b : ℂ in 𝓝 0, ∃! z, z ∈ K ∧ F z = b := by
    have h₁ : Tendsto (fun b : ℂ => b.re+s) (𝓝 0) (𝓝 s) := by
      simpa using (Complex.continuous_re.tendsto 0).add_const s
    have h₂ : Tendsto (fun b : ℂ => b.im/(b.re+s)+t) (𝓝 0) (𝓝 t) := by
      simpa using ((Complex.continuous_im.tendsto 0).div h₁ hs₁.ne').add_const t
    filter_upwards [h₁ (Ioo_mem_nhds hs₁ hs₂),h₂ hJ] with b hb hb'
    have hp' : 0 < b.re+s := hb.1
    have ht := hr₂ (show b.re+s ∈ Ioo 0 r from ⟨hp',(lt_min_iff.mp hb.2).1⟩) _ hb'
    have eq (z) : F z = b ↔ dist p (f z) = b.re+s ∧ G (f z) = (b.im/(b.re+s)+t)*(b.re+s) := by
      rw [add_mul,div_mul_cancel₀ _ hp'.ne']
      change Complex.equivRealProdCLM.symm _ = b ↔ _
      rw [ContinuousLinearEquiv.symm_apply_eq]
      change (_,_) = (b.re,b.im) ↔ _
      rw [Prod.mk.injEq]
      constructor
      · rintro ⟨e₁,e₂⟩
        rw [sub_eq_iff_eq_add.mp e₁] at e₂ ⊢
        exact ⟨rfl,sub_eq_iff_eq_add.mp e₂⟩
      · rintro ⟨e₁,e₂⟩
        rw [e₁,e₂,add_sub_cancel_right,add_sub_cancel_right]
        exact ⟨rfl,rfl⟩
    obtain ⟨y,hy⟩ := ht.exists
    obtain ⟨z,hz,hzw,ez⟩ := ha y (hy.1.trans_lt (lt_min_iff.mp hb.2).2)
    have hzk : z ∈ K := mem_closedBall.mpr (by linarith [dist_triangle_right z c w])
    refine ⟨z,⟨hzk,(eq z).mpr (by rw [ez];exact hy)⟩,?_⟩
    rintro q ⟨hq,he⟩
    exact hi (hk hq) hz ((ht.unique ((eq q).mp he) hy).trans ez.symm)
  obtain ⟨a,ha',ha''⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  have hm : c ∈ K := mem_closedBall_self (by positivity)
  obtain ⟨g,hg,he⟩ := compactInverse (isCompact_closedBall c (R/2)) ⟨c,hm⟩ hF
    (S := closedBall 0 a) (fun _ h' => ha'' h')
  refine disk (by positivity : 0 < R/2) hF h₀ ?_ ?_ ha' hg he
  · intro z hz hz'
    exact (mem_of_mem_nhds hu).unique ⟨hz,hz'⟩ ⟨hm,h₀⟩
  · intro z hz
    change 0 < dist p (f z) - s
    by_contra! h'
    obtain ⟨y,hy,hyw,ey⟩ := ha (f z) (by linarith)
    have e := hi hy (hk (mem_closedBall.mpr hz.le)) ey
    subst y
    linarith [dist_triangle_right z c w]

end BoundaryEstimate.Plane


namespace BoundaryEstimate.Directions
open Metric Real Filter Globalization Coordinates Sector Topology
variable {X L : Type} [MetricSpace X] [MetricSpace L] [CompactSpace X] [CompactSpace L]
  {k : ℝ} {U : Set X} {p : X} {hg : geodesicSpace X} {a b : L}

theorem Arc.boundary (h : Arc a b univ) (P : Polar k hg p L) (D : LocalData k hg p U) :
    p ∈ surfaceBoundary X := by
  obtain ⟨z,u,w,d,hac,he,_,hi⟩ := h.cut P (P.track D.near D.op D.triple D.dim) zero_lt_one
  obtain ⟨J,hJ,h'⟩ := P.unique_cut D hac he hi
  let G := fun x => dist x (point hg z (dist p x))
  have hc : Continuous G := continuous_id.dist ((point_cont hg z).comp_continuous
    (continuous_const.dist continuous_id) (fun _ => dist_nonneg))
  apply Plane.obstruct hc hJ
  filter_upwards [self_mem_nhdsWithin,h'] with r hr hr' t ht
  have hp : 0 < r := hr
  obtain ⟨q,⟨hq,htq⟩,hu⟩ := hr' t ht
  have hq' : 0 < P.level q := hq.symm ▸ hp
  rw [P.read_eq z hq'] at htq
  refine ⟨P.base q,⟨hq,?_⟩,?_⟩
  · rw [← hq]
    exact (div_eq_iff hq'.ne').mp htq
  · rintro y ⟨hy,hy'⟩
    have heq : P.lift y = q := by
      apply hu
      refine ⟨(P.level_lift y).trans hy,?_⟩
      rw [P.read_lift z (dist_pos.mp (hy.symm ▸ hp))]
      exact (div_eq_iff (hy.trans_ne hp.ne')).mpr (hy.symm ▸ hy' : G y = t * dist p y)
    exact (P.base_lift y).symm.trans (congrArg P.base heq)

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Filter Metric Real Globalization Coordinates Sector
variable {X L : Type} [MetricSpace X] [MetricSpace L] {k : ℝ} {U : Set X}
  {p x y : X} {hg : geodesicSpace X} {a b : L} {S T : Set L}

theorem Loop.maximal (h : Loop a b S T) (x y : L) : dist x y ≤ dist a b := by
  have aux {S T : Set L} (g : Loop a b S T) (hx : x ∈ S) : dist x y ≤ dist a b := by
    rcases g.covers y with hy | hy
    · rw [g.first.line _ hx _ hy,abs_le]
      constructor <;> linarith [g.first.extent _ hx,g.first.extent _ hy,
        dist_nonneg (x := a) (y := x),dist_nonneg (x := a) (y := y)]
    · rw [g.cross _ hx _ hy]
      exact min_le_iff.mpr (or_iff_not_imp_left.mpr fun hn => by linarith)
  exact (h.covers x).elim (aux h) (aux h.swap)

theorem Polar.transverse (P : Polar k hg x L) (D : LocalData k hg x U)
    (hp : p ∈ U) (hy : y ∈ U) (hn : x ≠ p) (hn' : x ≠ y)
    (h : π-tol < ang k x p y) {v : L} {f : ℝ → X} (hf : At P zoom f 1 v)
    (hv : dist v (P.dir p) < π/2 + tol) (hv' : dist v (P.dir y) < π/2 + tol) :
    ∀ᶠ i in (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ), ∀ t ∈ ({p,y} : Set X),
      π/2 - eps < ang k x t (f i) := by
  have low {z : X} (hz : x ≠ z) (h₁ : dist v (P.dir z) < π/2 + tol) :
      ∀ᶠ i in (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ), -tol ≤ cos (ang k x (f i) z) := by
    filter_upwards [hf.ne,(hf.direction.dist (tendsto_const_nhds (x := P.dir z))).eventually
      (gt_mem_nhds h₁)] with i hi hi'
    rw [P.realizes _ _ hi hz] at hi'
    have h₂ := cos_bend (arccos_nonneg (ratio k (dist x (f i)) (dist x z) (dist (f i) z)))
      (by positivity : 0 ≤ π/2) tol_pos.le (by
        change ang k x (f i) z + _ ≤ _
        linarith [ang_le k hg hi hz])
    rwa [cos_pi_div_two,add_zero] at h₂
  have hh := (tendsto_const_nhds (x := x)).prodMk_nhds hf.tends
  filter_upwards [hf.ne,hf.tends D.near,hf.tends.eventually
    ((ang_cont D.pos hn hn').eventually (lt_mem_nhds h)),
    hf.tends.eventually (eventually_ne_nhds hn),hf.tends.eventually (eventually_ne_nhds hn'),
    hh.eventually (short_eventually D.pos tol_pos hn),
    hh.eventually (short_eventually D.pos tol_pos hn'),low hn hv,low hn' hv']
    with i hi hi' ho h₁ h₂ ha hb hl hl' t ht
  have e₁ := ha.reverse D.pos hn h₁ hi
  have e₂ := hb.reverse D.pos hn' h₂ hi
  have e₃ := opposite D.triple hi' hp hy (mem_of_mem_nhds D.near) h₁ h₂ hi.symm tol_pos.le ho
  rw [ang_comm]
  apply transverse_of_cos (x := ang k x (f i) t) (arccos_nonneg _)
  rcases ht with rfl | ht
  · linarith only [e₁,e₂,e₃,hl',tol_pos]
  · rw [show t = y from ht]
    linarith only [e₁,e₂,e₃,hl,tol_pos]

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Filter Metric Real Globalization Coordinates Sector
variable {X L : Type} [MetricSpace X] [MetricSpace L] [CompactSpace X] [CompactSpace L]
  {k : ℝ} {U : Set X} {p x y : X} {hg : geodesicSpace X} {a b : L} {S T : Set L}

omit [CompactSpace X] [CompactSpace L] in
theorem Loop.radial (h : Loop a b S T) (P : Polar k hg x L) (D : LocalData k hg x U)
    (hp : p ∈ U) (hy : y ∈ U) (hn : x ≠ p) (hn' : x ≠ y)
    (ho : π-tol/4 < ang k x p y) : ∃ z, Grid k U x p z := by
  have ht := tol_pos
  have hi : π-tol/4 < dist (P.dir p) (P.dir y) := ho.trans_le
    ((ang_le k hg hn hn').trans_eq (P.realizes _ _ hn hn').symm)
  have he := hi.trans_le (h.maximal _ _)
  obtain ⟨v,w,hv,hw,he'⟩ := h.quadrants (P.dir p)
  obtain ⟨f,hf,_⟩ := P.realize zoom D.triple D.near zero_lt_one v
  obtain ⟨g,hg',_⟩ := P.realize zoom D.triple D.near zero_lt_one w
  have hh : π-tol < ang k x p y := by linarith
  have ht' {v : L} (h₁ : dist (P.dir p) v = dist a b / 2) :
      dist v (P.dir p) < π/2 + tol ∧ dist v (P.dir y) < π/2 + tol := by
    have h₂ := P.perimeter D.triple D.near (P.dir p) (P.dir y) v
    rw [dist_comm (P.dir y) v,dist_comm v (P.dir p)] at h₂
    rw [dist_comm v (P.dir p)]
    constructor <;> linarith [P.diam a b]
  have ha := P.transverse D hp hy hn hn' hh hf (ht' hv).1 (ht' hv).2
  have hb := P.transverse D hp hy hn hn' hh hg' (ht' hw).1 (ht' hw).2
  have hθ := Dlim.angle (s := zoom) (x := fun _ => x) (y := f) (z := g) D.pos
    hf.radial hg'.radial (hf.chord_limit hg' D.triple D.near) zero_lt_one zero_lt_one
    (show dist v w ∈ Icc 0 π from ⟨dist_nonneg,P.diam _ _⟩)
    (chord_sq zero_le_one zero_le_one _)
  obtain ⟨i,⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨h₅,h₆⟩,h₇⟩ := ((ha.and hb).and ((hf.ne.and hg'.ne).and
    (((hf.tends.eventually D.near).and (hg'.tends.eventually D.near)).and
      (hθ.eventually (lt_mem_nhds (by linarith : π-tol < dist v w)))))).exists
  have ff : Frame k U x (fun _ : Fin 1 => f i) (fun _ => g i) :=
    ⟨mem_of_mem_nhds D.near,fun _ => h₅,fun _ => h₆,fun _ => h₃,fun _ => h₄,
      fun _ => (sub_le_sub_left tol_le_eps _).trans_lt h₇,
      fun i j h' => False.elim (h' (Subsingleton.elim i j))⟩
  refine ⟨f i,two y (g i),ff.add_pair hp hy hn hn'
    ((sub_le_sub_left tol_le_eps _).trans_lt hh) ?_,?_⟩
  · intro j t ht' r hr
    rcases hr with hr | hr
    · rw [show r = f i from hr];exact h₁ t ht'
    · rw [show r = g i from hr];exact h₂ t ht'
  · intro j
    cases j using Fin.cases
    · exact hh
    · exact h₇

end BoundaryEstimate.Directions


/-! 若紧致空间的一侧只有一个切点，则这一侧不可能处处有开区间坐标。 -/

namespace BoundaryEstimate.Slices
open Filter Topology Directions
variable {Y : Type*} [TopologicalSpace Y] {x : Y} {S W : Set Y}

structure Cut (S : Set Y) (x : Y) : Prop where
  op : IsOpen S
  left : x ∈ closure S
  right : x ∈ closure (closure S)ᶜ
  only : ∀ y ∈ closure S, y ∉ S → y = x

theorem Cut.out (h : Cut S x) : x ∉ S := by
  intro hx
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp h.right S (h.op.mem_nhds hx)
  exact hz' (subset_closure hz)

structure Bar (W : Set Y) : Prop where
  op : IsOpen W
  interval : ∃ (f : ℝ → Y) (a b : ℝ), a < b ∧ ContinuousOn f (Icc a b) ∧
    InjOn f (Icc a b) ∧ W = f '' Ioo a b ∧ f a ∈ closure (closure W)ᶜ ∧
    f b ∈ closure (closure W)ᶜ

theorem side_closure {A : Y → ℝ} (ho : ∀ V ∈ 𝓝 x, A '' V ∈ 𝓝 (A x))
    {B : Set ℝ} (hb : A x ∈ closure B) : x ∈ closure (A ⁻¹' B) := by
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := mem_closure_iff_nhds.mp hb _ (ho V hV)
  exact ⟨y,hy,h⟩

def Street (x : Y) :=
  ∃ (A : Y → ℝ), Continuous A ∧ (∃ V ∈ 𝓝 x, InjOn A V) ∧
    ∀ᶠ y in 𝓝 x, ∀ V ∈ 𝓝 y, A '' V ∈ 𝓝 (A y)

theorem Street.bar [T2Space Y] [CompactSpace Y] (h : Street x) : ∃ W ∈ 𝓝 x, Bar W := by
  obtain ⟨A,hA,⟨V,hV,hi⟩,ho⟩ := h
  obtain ⟨K,hk,hc,hs⟩ := exists_mem_nhds_isClosed_subset (inter_mem hV ho)
  have hin := hi.mono (show K ⊆ V from fun _ h' => (hs h').1)
  obtain ⟨a,b,hmid,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.self_of_nhds _ (interior_mem_nhds.mpr hk))
  have ha := hmid.1
  have hb := hmid.2
  obtain ⟨l,hal,hl⟩ := exists_between ha
  obtain ⟨r,hr,hrb⟩ := exists_between hb
  have hlr := hl.trans hr
  have hu (t) (ht : t ∈ Icc l r) : ∃! y, y ∈ K ∧ A y = t := by
    obtain ⟨y,hy,he⟩ := hab (show t ∈ Ioo a b from
      ⟨hal.trans_le ht.1,ht.2.trans_lt hrb⟩)
    exact ⟨y,⟨interior_subset hy,he⟩,fun z hz => hin hz.1 (interior_subset hy) (hz.2.trans he.symm)⟩
  obtain ⟨f,hf,hf'⟩ := compactInverse hc.isCompact ⟨x,mem_of_mem_nhds hk⟩ hA.continuousOn hu
  let W := interior K ∩ A ⁻¹' Ioo l r
  have hw : W = f '' Ioo l r := by
    ext y
    constructor
    · rintro ⟨hy,ht⟩
      have h' := hf' _ (Ioo_subset_Icc_self ht)
      exact ⟨A y,ht,hin h'.1 (interior_subset hy) h'.2⟩
    · rintro ⟨t,ht,rfl⟩
      have h' := hf' t (Ioo_subset_Icc_self ht)
      obtain ⟨z,hz,he⟩ := hab (show t ∈ Ioo a b from ⟨hal.trans ht.1,ht.2.trans hrb⟩)
      exact ⟨(hin (interior_subset hz) h'.1 (he.trans h'.2.symm)) ▸ hz,by
        change A (f t) ∈ Ioo l r;rw [h'.2];exact ht⟩
  have hw' : closure W ⊆ A ⁻¹' Icc l r :=
    closure_minimal (fun _ hy => Ioo_subset_Icc_self hy.2) (isClosed_Icc.preimage hA)
  have h₁ := hf' l (left_mem_Icc.mpr hlr.le)
  have h₂ := hf' r (right_mem_Icc.mpr hlr.le)
  refine ⟨W,inter_mem (interior_mem_nhds.mpr hk)
    (hA.continuousAt (Ioo_mem_nhds hl hr)),isOpen_interior.inter (isOpen_Ioo.preimage hA),
    f,l,r,hlr,hf,?_,hw,?_,?_⟩
  · intro t ht s hs' he
    exact (hf' _ ht).2.symm.trans ((congrArg A he).trans (hf' _ hs').2)
  · have hh : A (f l) ∈ closure (Iio l) := by simp [closure_Iio,h₁.2]
    exact closure_mono (show A ⁻¹' Iio l ⊆ (closure W)ᶜ from
      fun _ hy h' => (not_lt.mpr (hw' h').1) hy) (side_closure (hs h₁.1).2 hh)
  · have hh : A (f r) ∈ closure (Ioi r) := by simp [closure_Ioi,h₂.2]
    exact closure_mono (show A ⁻¹' Ioi r ⊆ (closure W)ᶜ from
      fun _ hy h' => (not_lt.mpr (hw' h').2) hy) (side_closure (hs h₂.1).2 hh)

end BoundaryEstimate.Slices


namespace BoundaryEstimate.Slices
open Filter Topology Directions
variable {Y : Type*} [TopologicalSpace Y] {x : Y} {S W : Set Y}

theorem Cut.step {l r : Y} (h : Cut S x) (hw : IsOpen W) (hx : x ∈ W)
    (hl : l ∈ S) (hr : r ∉ closure S) (hr' : r ∈ closure (closure W)ᶜ)
    (hm : r ∈ closure W) (hs : ∀ y ∈ closure W, y ∉ W → y = l ∨ y = r) : Cut (S ∪ W) r := by
  refine ⟨h.op.union hw,closure_mono subset_union_right hm,?_,?_⟩
  · rw [closure_union,mem_closure_iff_nhds]
    intro V hV
    obtain ⟨y,⟨hy,hy'⟩,hz⟩ := mem_closure_iff_nhds.mp hr' _
      (inter_mem hV (isClosed_closure.isOpen_compl.mem_nhds hr))
    exact ⟨y,hy,fun hh => hh.elim hy' hz⟩
  · intro y hy hn
    rw [closure_union] at hy
    rcases hy with hy | hy
    · exact (hn (Or.inr ((h.only y hy (fun a => hn (Or.inl a))).symm ▸ hx))).elim
    · exact (hs _ hy (fun a => hn (Or.inr a))).resolve_left fun he =>
        hn (Or.inl (he.symm ▸ hl))

theorem Bar.move [T2Space Y] (hw : Bar W) (h : Cut S x) (hx : x ∈ W) :
    ∃ y, Cut (S ∪ W) y := by
  obtain ⟨f,a,b,hab,hf,hi,he,ha,hb⟩ := hw.interval
  obtain ⟨t,ht,et⟩ := (he ▸ hx : x ∈ f '' Ioo a b)
  have ht' := Ioo_subset_Icc_self ht
  have hh : closure W = f '' Icc a b := by
    rw [he]
    apply Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn hf).isClosed)
    have h' : ContinuousOn f (closure (Ioo a b)) := by rwa [closure_Ioo hab.ne]
    simpa only [closure_Ioo hab.ne] using h'.image_closure
  have hs (y) (hy : y ∈ closure W) (hn : y ∉ W) : y = f a ∨ y = f b := by
    rw [hh] at hy
    obtain ⟨s,hs,rfl⟩ := hy
    by_cases ha' : s = a
    · exact Or.inl (congrArg f ha')
    by_cases hb' : s = b
    · exact Or.inr (congrArg f hb')
    exact (hn (he.symm ▸ mem_image_of_mem f (show s ∈ Ioo a b from
      ⟨lt_of_le_of_ne hs.1 (Ne.symm ha'),lt_of_le_of_ne hs.2 hb'⟩))).elim
  have hl : f a ∈ closure W := hh.symm ▸ mem_image_of_mem _ (left_mem_Icc.mpr hab.le)
  have hr : f b ∈ closure W := hh.symm ▸ mem_image_of_mem _ (right_mem_Icc.mpr hab.le)
  have aux {A : Set ℝ} (hA : IsPreconnected A) (has : A ⊆ Icc a b) (hn : t ∉ A) :
      f '' A ⊆ S ∨ f '' A ⊆ (closure S)ᶜ := by
    apply (hA.image f (hf.mono has)).subset_or_subset h.op isClosed_closure.isOpen_compl
      (disjoint_left.mpr fun _ hy hy' => hy' (subset_closure hy))
    rintro _ ⟨s,hs',rfl⟩
    by_cases hh' : f s ∈ closure S
    · left
      by_contra hn'
      exact hn (hi (has hs') ht' ((h.only _ hh' hn').trans et.symm) ▸ hs')
    · exact Or.inr hh'
  have left := aux (A := Ico a t) isPreconnected_Ico
    (fun _ h' => ⟨h'.1,(h'.2.trans ht.2).le⟩) (fun h' => lt_irrefl _ h'.2)
  have right := aux (A := Ioc t b) isPreconnected_Ioc
    (fun _ h' => ⟨(ht.1.trans h'.1).le,h'.2⟩) (fun h' => lt_irrefl _ h'.1)
  have bad {B : Set Y} (h₁ : f '' Ico a t ⊆ B) (h₂ : f '' Ioc t b ⊆ B)
      (T : Set Y) (hxT : x ∈ closure T) (hT : x ∉ T) (hd : Disjoint T B) : False := by
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hxT _ (hw.op.mem_nhds hx)
    rw [he] at hy
    obtain ⟨s,hs',rfl⟩ := hy
    apply disjoint_left.mp hd hy'
    rcases lt_trichotomy s t with h₃ | h₃ | h₃
    · exact h₁ (mem_image_of_mem _ ⟨hs'.1.le,h₃⟩)
    · exact (hT ((congrArg f h₃).trans et ▸ hy')).elim
    · exact h₂ (mem_image_of_mem _ ⟨h₃,hs'.2.le⟩)
  have hd : Disjoint S (closure S)ᶜ := disjoint_left.mpr fun _ h₁ h₂ => h₂ (subset_closure h₁)
  have h₁ := mem_image_of_mem f (show a ∈ Ico a t from ⟨le_rfl,ht.1⟩)
  have h₂ := mem_image_of_mem f (show b ∈ Ioc t b from ⟨ht.2,le_rfl⟩)
  rcases left with left | left <;> rcases right with right | right
  · exact (bad left right _ h.right (fun hh' => hh' h.left) hd.symm).elim
  · exact ⟨_,h.step hw.op hx (left h₁) (right h₂) hb hr hs⟩
  · exact ⟨_,h.step hw.op hx (right h₂) (left h₁) ha hl (fun y hy hn => (hs y hy hn).symm)⟩
  · exact (bad left right _ h.left h.out hd).elim

theorem Cut.stop [CompactSpace Y] [T2Space Y] (h : Cut S x) (hs : ∀ y ∉ S, Street y) : False := by
  let P := fun V : Set Y => ∀ (T : Set Y) (t : Y), S ⊆ T → Cut T t →
    ∃ (U : Set Y) (u : Y), T ⊆ U ∧ Cut U u ∧
      ∀ (W : Set Y) (w : Y), U ⊆ W → Cut W w → w ∉ V
  have hh : P Sᶜ := by
    refine h.op.isClosed_compl.isCompact.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact fun T t _ ht => ⟨T,t,Subset.rfl,ht,fun _ _ _ _ => notMem_empty _⟩
    · exact fun _ _ h₁ h₂ T t ht hc => by
        obtain ⟨U,u,hu,hu',hu''⟩ := h₂ T t ht hc
        exact ⟨U,u,hu,hu',fun W w hw hw' hw'' => hu'' W w hw hw' (h₁ hw'')⟩
    · intro A B ha hb T t ht hc
      obtain ⟨U,u,hu,hu',hu''⟩ := ha T t ht hc
      obtain ⟨V,v,hv,hv',hv''⟩ := hb U u (ht.trans hu) hu'
      exact ⟨V,v,hu.trans hv,hv',fun W w hw hw' hw'' =>
        hw''.elim (hu'' W w (hv.trans hw) hw') (hv'' W w hw hw')⟩
    · intro y hy
      obtain ⟨V,hV,hb⟩ := (hs y hy).bar
      refine ⟨V,mem_nhdsWithin_of_mem_nhds hV,?_⟩
      intro T t ht hc
      by_cases e : ∃ W w, T ⊆ W ∧ Cut W w ∧ w ∈ V
      · obtain ⟨W,w,hw,hw',hm⟩ := e
        obtain ⟨u,hu⟩ := hb.move hw' hm
        exact ⟨_,u,hw.trans subset_union_left,hu,fun B b h₁ h₂ h₃ => h₂.out (h₁ (Or.inr h₃))⟩
      · exact ⟨T,t,Subset.rfl,hc,fun W w h₁ h₂ h₃ => e ⟨W,w,h₁,h₂,h₃⟩⟩
  obtain ⟨U,u,hu,hu',hu''⟩ := hh S x Subset.rfl h
  exact hu'' U u Subset.rfl hu' (fun hu₁ => hu'.out (hu hu₁))

end BoundaryEstimate.Slices


namespace BoundaryEstimate.Slices
open Filter Topology Directions
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {x : Y}

theorem endpoint {A : Y → ℝ} (hc : Continuous A) (hu : ∀ y, A y = A x → y = x)
    (ho : ∀ V ∈ 𝓝 x, A '' V ∈ 𝓝 (A x)) :
    ∃ y, A y ≤ A x ∧ ¬ Street y := by
  let S := A ⁻¹' Ioi (A x)
  have hh : closure S ⊆ A ⁻¹' Ici (A x) :=
    closure_minimal (fun y hy => (show A x < A y from hy).le) (isClosed_Ici.preimage hc)
  have hm : Cut S x := by
    refine ⟨isOpen_Ioi.preimage hc,side_closure ho (by simp [closure_Ioi]),?_,?_⟩
    · have h₀ := side_closure ho (show A x ∈ closure (Iio (A x)) by simp [closure_Iio])
      exact closure_mono (show A ⁻¹' Iio (A x) ⊆ (closure S)ᶜ from
        fun y hy h' => (not_lt.mpr (show A x ≤ A y from hh h')) hy) h₀
    · intro y hy hn
      exact hu _ (le_antisymm (not_lt.mp hn) (hh hy))
  by_contra! h
  exact hm.stop fun y hy => h y (not_lt.mp hy)

end BoundaryEstimate.Slices

namespace BoundaryEstimate.Directions
open Filter Metric Real Coordinates Sector Globalization Topology Slices
variable {X : Type} [MetricSpace X] {p x z : X} {r : ℝ}

abbrev RingAt (p : X) (r : ℝ) := {y : X // dist p y = r}

theorem Patch.street {x : RingAt p r} (h : Patch p z x.val) : Street x := by
  obtain ⟨R,hR,ho,hi,hh⟩ := h
  let f := fun y : RingAt p r => dist y.val z
  have hm : ∀ᶠ y : RingAt p r in 𝓝 x, y.val ∈ R := continuous_subtype_val.continuousAt hR
  refine ⟨f,continuous_subtype_val.dist continuous_const,⟨_,hm,?_⟩,?_⟩
  · intro a ha b hb he
    exact Subtype.ext (hi ha hb (Prod.ext (a.property.trans b.property.symm) he))
  filter_upwards [hm] with y hy V hV
  obtain ⟨W,hW,hWV⟩ := (mem_nhds_subtype {q | dist p q = r} y V).mp hV
  have h' := hh y.val hy W hW
  rw [y.property] at h'
  have H : Continuous (fun a : ℝ => (r,a)) := by fun_prop
  filter_upwards [(H.tendsto (f y)) h'] with t ht
  obtain ⟨q,hq,hq'⟩ := ht
  exact ⟨⟨q,congrArg Prod.fst hq'⟩,hWV hq,congrArg Prod.snd hq'⟩

variable [CompactSpace X] {L : Type} [MetricSpace L] [CompactSpace L]
  {κ : ℝ} {U : Set X} {hg : geodesicSpace X}

omit [CompactSpace X] in
theorem Polar.strainer (P : Polar (model κ) hg p L) (D : LocalData (model κ) hg p U) :
    ∀ᶠ x in 𝓝[≠] p, ∃ y ∈ U, x ≠ y ∧ π-tol/4 < ang (model κ) x p y := by
  apply mem_iff_ultrafilter.mpr
  intro F hF
  have hx : Tendsto id (F : Filter X) (𝓝 p) := tendsto_id.mono_left (hF.trans nhdsWithin_le_nhds)
  have hn : ∀ᶠ x in (F : Filter X), x ≠ p := hF self_mem_nhdsWithin
  let s : Scale (F : Filter X) := ⟨fun x => dist p x,
    by simpa using (tendsto_const_nhds (x := p)).dist hx,hn.mono fun _ h => dist_pos.mpr h.symm⟩
  obtain ⟨u,hu⟩ := ultra_compact F P.dir
  have ha : At P s id 1 u := ⟨zero_lt_one,tendsto_const_nhds.congr'
    (s.pos.mono fun _ h => (div_self h.ne').symm),hu⟩
  obtain ⟨y,hy,_⟩ := P.realize s D.triple D.near (by norm_num : (0:ℝ) < 2) u
  have hh : Dlim s id y 1 := by
    have he : chord 1 2 0 = 1 := by norm_num [chord,Q]
    simpa only [Dlim,dist_self,he] using ha.chord_limit hy D.triple D.near
  have h₁ := Dlim.angle (s := s) (x := id) (y := fun _ => p) (z := y) D.pos
    (Dlim.symm (x := fun _ => p) (y := id) ha.radial) hh hy.radial zero_lt_one zero_lt_one
    (show π ∈ Icc 0 π from ⟨pi_pos.le,le_rfl⟩) (by norm_num [Q])
  filter_upwards [hy.tends D.near,hh.ne zero_lt_one,
    h₁.eventually (lt_mem_nhds (by linarith [tol_pos] : π-tol/4 < π))] with x hx hne hθ
  exact ⟨y x,hx,hne,hθ⟩

theorem Polar.regular_levels (P : Polar (model κ) hg p L) (D : LocalData (model κ) hg p U)
    (hl : lowerCurvature κ X) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x : RingAt p r, x.val ∉ surfaceBoundary X → Street x := by
  have h : ∀ᶠ x in 𝓝 p, x ≠ p → x ∉ surfaceBoundary X → ∃ z, Patch p z x := by
    have hs := P.strainer D
    rw [eventually_nhdsWithin_iff] at hs
    filter_upwards [D.near,hs] with x hx hs' hn hb
    obtain ⟨y,hy,hne,hθ⟩ := hs' hn
    obtain ⟨M,m,c,⟨Q⟩⟩ := polar_exists hg hl D.dim x
    let _ : Nonempty M := ⟨Q.dir x⟩
    have D' : LocalData (model κ) hg x U :=
      ⟨D.op.mem_nhds hx,D.op,D.triple,D.pos,D.mid,D.dim⟩
    obtain ⟨a,b,_,ha | ⟨V,W,hw⟩⟩ := (Q.track D'.near D.op D.triple D.dim).cases
    · exact (hb (ha.boundary Q D')).elim
    obtain ⟨z,hz⟩ := hw.radial Q D' (mem_of_mem_nhds D.near) hy hn hne hθ
    exact ⟨z,hz.patch D⟩
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r hr hr'
  intro x hx
  have h₁ : x.val ∈ ball p d := mem_ball.mpr (by rw [dist_comm,x.property];exact hr')
  have h₂ : p ≠ x.val := dist_pos.mp (by rw [x.property];exact hr)
  obtain ⟨z,hz⟩ := hd' h₁ h₂.symm hx
  exact hz.street

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Filter Metric Real Globalization Coordinates Sector Topology Slices
variable {X L : Type} [MetricSpace X] [MetricSpace L] [CompactSpace X] [CompactSpace L]
  {κ : ℝ} {U : Set X} {p : X} {hg : geodesicSpace X} {a b : L}

theorem Polar.cap (P : Polar (model κ) hg p L) (D : LocalData (model κ) hg p U)
    (hl : lowerCurvature κ X) {z : Probe p} {t : ℝ} {J : Set ℝ} (hJ : J ∈ 𝓝 t)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ v ∈ J, ∃! q, P.level q = r ∧ P.read z q = v) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ y ∈ surfaceBoundary X,
      dist p y = r ∧ P.read z (P.lift y) ≤ t := by
  filter_upwards [self_mem_nhdsWithin,h,P.regular_levels D hl] with r hr hr' hs
  have hr₀ : 0 < r := hr
  have hpos (x : RingAt p r) : p ≠ x.val := dist_pos.mp (by rw [x.property];exact hr₀)
  let _ : CompactSpace (RingAt p r) :=
    isCompact_iff_compactSpace.mp (isClosed_eq (continuous_const.dist continuous_id)
      (continuous_const (y := r))).isCompact
  let A := fun x : RingAt p r => P.read z (P.lift x.val)
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun x =>
    (P.read_cont z).continuousAt.comp ((P.lift_cont (hpos x)).comp continuous_subtype_val.continuousAt)
  have hu (v) (hv : v ∈ J) : ∃! x : RingAt p r, x ∈ univ ∧ A x = v := by
    obtain ⟨q,⟨hq,hq'⟩,hu⟩ := hr' v hv
    have he := P.lift_base (q := q) (hq.symm ▸ hr₀)
    refine ⟨⟨P.base q,hq⟩,⟨trivial,?_⟩,?_⟩
    · exact (congrArg (P.read z) he).trans hq'
    intro x hx
    have e := hu (P.lift x.val) ⟨(P.level_lift _).trans x.property,hx.2⟩
    exact Subtype.ext ((P.base_lift _).symm.trans (congrArg P.base e))
  have ht := mem_of_mem_nhds hJ
  obtain ⟨x,hx⟩ := (hu t ht).exists
  obtain ⟨g,hg',hg''⟩ := compactInverse isCompact_univ ⟨x,trivial⟩ hA.continuousOn hu
  have hgt := hg'.continuousAt hJ
  rw [ContinuousAt,(hu t ht).unique (hg'' _ ht) hx] at hgt
  have hh : ∀ V ∈ 𝓝 x, A '' V ∈ 𝓝 (A x) := by
    intro V hV
    rw [hx.2]
    filter_upwards [hJ,hgt hV] with v hv hv'
    exact ⟨g v,hv',(hg'' v hv).2⟩
  obtain ⟨y,hy,hy'⟩ := Slices.endpoint hA (fun y e =>
    (hu t ht).unique ⟨trivial,e.trans hx.2⟩ hx) hh
  exact ⟨y.val,by_contradiction (fun h' => hy' (hs y h')),y.property,hy.trans_eq hx.2⟩

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Directions
open Filter Metric Real Globalization Coordinates Sector Topology
variable {X L : Type} [MetricSpace X] [MetricSpace L] [CompactSpace X] [CompactSpace L]
  {κ : ℝ} {U : Set X} {p : X} {hg : geodesicSpace X} {a b : L}

theorem Arc.approach (h : Arc a b univ) (P : Polar (model κ) hg p L)
    (D : LocalData (model κ) hg p U) (hl : lowerCurvature κ X) :
    (p,a) ∈ closure ((fun z => (z,P.dir z)) '' (surfaceBoundary X \ {p})) := by
  classical
  let _ : Nonempty X := ⟨p⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z,u,w,d,hac,he,hcap,hi⟩ := h.cut P (P.track D.near D.op D.triple D.dim) hε
  obtain ⟨J,hJ,h'⟩ := P.unique_cut D hac he hi
  let H := fun r y => y ∈ surfaceBoundary X ∧ dist p y = r ∧
    P.read z (P.lift y) ≤ P.read z (P.rim u)
  let f := fun r => Classical.epsilon (H r)
  have hf : ∀ᶠ i in (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ), H i (f i) := by
    filter_upwards [zoom.right.eventually (P.cap D hl hJ h')] with i hh
    exact Classical.epsilon_spec hh
  obtain ⟨v,hv⟩ := ultra_compact (Ultrafilter.of (𝓝[>] (0:ℝ))) (fun i => P.dir (f i))
  have ha : At P zoom f 1 v := by
    refine ⟨zero_lt_one,tendsto_const_nhds.congr' ?_,hv⟩
    filter_upwards [zoom.pos,hf] with i hi hh
    rw [hh.2.1]
    exact (div_self hi.ne').symm
  have hle := le_of_tendsto ((P.read_cont z).continuousAt.tendsto.comp (Polar.lift_lim ha D))
    (hf.mono fun _ e => e.2.2)
  have hv' := (tendsto_const_nhds (x := a)).dist hv
  obtain ⟨i,hi,hh,hi',hh'⟩ := (zoom.pos.and (hf.and
    ((zoom.small.eventually (gt_mem_nhds hε)).and (hv'.eventually
      (gt_mem_nhds (hcap v hle)))))).exists
  have hne : p ≠ f i := dist_pos.mp (hh.2.1.symm ▸ hi)
  refine ⟨_,⟨f i,⟨hh.1,hne.symm⟩,rfl⟩,?_⟩
  rw [Prod.dist_eq]
  exact max_lt (hh.2.1.trans_lt hi') hh'

theorem Arc.link (h : Arc a b univ) (P : Polar (model κ) hg p L)
    (D : LocalData (model κ) hg p U) (hl : lowerCurvature κ X) :
    IntervalLink (model κ) (surfaceBoundary X) p := by
  let θ := fun x => dist a (P.dir x)
  let t := fun n : ℕ => (1/2:ℝ)^n
  let w := fun n x => ray hg p x (dist p x * t n)
  have ht (n) : 0 < t n := by unfold t;positivity
  have hw (n) (x) : dist p x * t n ∈ Icc 0 (dist p x) :=
    ⟨mul_nonneg dist_nonneg (ht _).le,mul_le_of_le_one_right dist_nonneg
      (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have h₀ (x) : w 0 x = x := by simp [w,t,ray_end]
  have hh (v : L) (hv : (p,v) ∈ closure ((fun z => (z,P.dir z)) '' (surfaceBoundary X \ {p}))) :
      (p,dist a v) ∈ closure ((fun z => (z,θ z)) '' (surfaceBoundary X \ {p})) := by
    let F := fun q : X × L => (q.1,dist a q.2)
    have hc : Continuous F := by unfold F;fun_prop
    have he := hc.continuousOn.image_closure (mem_image_of_mem F hv)
    rw [image_image] at he
    exact he
  refine ⟨dist a b,θ,w,P.diam _ _,fun x => h.interval _,h₀,?_,?_,?_,
    hh b (h.reverse.approach P D hl)⟩
  · intro n x
    unfold w
    rw [ray_rad hg (hw (n+1) x),ray_rad hg (hw n x),ray_dist hg (hw (n+1) x) (hw n x)]
    have he : t (n+1) = t n / 2 := by unfold t;rw [pow_succ];ring
    rw [he,abs_of_nonpos (by nlinarith [mul_nonneg (dist_nonneg (x := p) (y := x)) (ht n).le] :
      dist p x * (t n / 2) - dist p x * t n ≤ 0)]
    constructor <;> ring
  · intro x y b hb
    by_cases hx : p = x
    · exact ⟨0,by simp [Hinge,h₀,← hx,C,S]⟩
    by_cases hy : p = y
    · exact ⟨0,by simp [Hinge,h₀,← hy,C,S,dist_comm x p]⟩
    have he : cos (θ x - θ y) = cos (angle (model κ) hg p x y) := by
      rw [← P.realizes _ _ hx hy,h.line _ trivial _ trivial,cos_abs]
    rw [he] at hb
    have ht' : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),Eventually.of_forall ht⟩
    have hh' := continuous_cos.continuousAt.tendsto.comp
      ((tendsto_angle D.pos hg D.mid hx hy (dist_pos.mpr hx) (dist_pos.mpr hy)).comp ht')
    obtain ⟨n,hn⟩ := (hh'.eventually (lt_mem_nhds hb)).exists
    have hn₁ : p ≠ w n x := ne_ray hg ⟨mul_pos (dist_pos.mpr hx) (ht _),(hw _ _).2⟩
    have hn₂ : p ≠ w n y := ne_ray hg ⟨mul_pos (dist_pos.mpr hy) (ht _),(hw _ _).2⟩
    refine ⟨n,?_⟩
    unfold Hinge
    rw [cosine_eq D.pos hn₁ hn₂]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (le_of_lt hn)
      (mul_nonneg (sn D.pos _ _) (sn D.pos _ _))) _
  · simpa only [dist_self] using hh a (h.approach P D hl)

end BoundaryEstimate.Directions


/-! 在方向层上构造局部坐标带，沿公共截线拼接，最后将零半径的圆周缩为一点。 -/

namespace BoundaryEstimate.Collars
open Filter Topology Metric Directions
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {R A : Y → ℝ} {q : Y}

structure Box (R : Y → ℝ) (q : Y) (A : Y → ℝ) (K : Set Y) (d : ℝ) (J : Set ℝ)
    (g : ℝ × ℝ → Y) : Prop where
  coord : Continuous A
  near : K ∈ 𝓝 q
  pos : 0 < d
  inner : J ∈ 𝓝 (A q)
  inj : InjOn (fun y => (R y,A y)) K
  cont : ContinuousOn g (Icc 0 d ×ˢ J)
  inv : ∀ r ∈ Icc 0 d, ∀ t ∈ J, g (r,t) ∈ K ∧ R (g (r,t)) = r ∧ A (g (r,t)) = t

def Regular (R : Y → ℝ) (q : Y) := R q = 0 ∧ Approaches R q ∧ ∃ A, Window R A q

theorem Regular.box (h : Regular R q) (hr : Continuous R) :
    ∃ A K d J g, Box R q A K d J g := by
  obtain ⟨hq,ha,A,hw⟩ := h
  obtain ⟨K,hK,hc,hi,J,hJ,hh⟩ := hw.box hr hq ha
  obtain ⟨d,hd,hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  let f := fun y => (R y,A y)
  have hf : Continuous f := hr.prodMk hw.cont
  have hs (t) (ht : t ∈ J) : Icc 0 d ⊆ (fun r => (r,t)) ⁻¹' (f '' K) := by
    rw [← closure_Ioo hd.ne]
    apply closure_minimal _ ((hc.isCompact.image hf).isClosed.preimage (by fun_prop))
    intro r hr'
    obtain ⟨y,hy,he,he'⟩ := hd' hr' t ht
    exact ⟨y,hy,Prod.ext he he'⟩
  have hu (z : ℝ × ℝ) (hz : z ∈ Icc 0 d ×ˢ J) : ∃! y, y ∈ K ∧ f y = z := by
    obtain ⟨y,hy,he⟩ := hs z.2 hz.2 hz.1
    exact ⟨y,⟨hy,he⟩,fun a h => hi h.1 hy (h.2.trans he.symm)⟩
  obtain ⟨g,hg,hg'⟩ := compactInverse hc.isCompact ⟨q,mem_of_mem_nhds hK⟩ hf.continuousOn hu
  refine ⟨A,K,d,J,g,hw.cont,hK,hd,hJ,hi,hg,?_⟩
  intro r hr' t ht
  have e := hg' (r,t) ⟨hr',ht⟩
  exact ⟨e.1,congrArg Prod.fst e.2,congrArg Prod.snd e.2⟩

def SectionAt (R : Y → ℝ) (q : Y) (f : ℝ → Y) :=
  f 0 = q ∧ ∃ d > 0, ContinuousOn f (Icc 0 d) ∧ ∀ r ∈ Icc 0 d, R (f r) = r

theorem Regular.sectionAt (h : Regular R q) (hr : Continuous R) :
    ∃ f, SectionAt R q f := by
  obtain ⟨A,K,d,J,g,b⟩ := h.box hr
  let f := fun r => g (r,A q)
  have hi (r) (h' : r ∈ Icc 0 d) := b.inv r h' _ (mem_of_mem_nhds b.inner)
  have he := hi 0 (left_mem_Icc.mpr b.pos.le)
  refine ⟨f,b.inj he.1 (mem_of_mem_nhds b.near) (Prod.ext (he.2.1.trans h.1.symm) he.2.2),
    d,b.pos,?_,fun _ h' => (hi _ h').2.1⟩
  exact b.cont.comp (f := fun r => (r,A q)) (by fun_prop) (fun _ h' =>
    ⟨h',mem_of_mem_nhds b.inner⟩)

theorem sections (R : Y → ℝ) (hr : Continuous R) (h : ∀ y, R y = 0 → Regular R y) :
    ∃ σ : Y → ℝ → Y, ∀ y, R y = 0 → SectionAt R y (σ y) := by
  classical
  have he (y : Y) : ∃ f, R y = 0 → SectionAt R y f := by
    by_cases hy : R y = 0
    · obtain ⟨f,hf⟩ := (h y hy).sectionAt hr
      exact ⟨f,fun _ => hf⟩
    · exact ⟨fun _ => y,fun e => (hy e).elim⟩
  choose f hf using he
  exact ⟨f,hf⟩

variable {a b c d : ℝ} {F : ℝ × ℝ → Y} {α : ℝ → Y} {σ : Y → ℝ → Y}

structure Band (R : Y → ℝ) (σ : Y → ℝ → Y) (α : ℝ → Y)
    (a b d : ℝ) (F : ℝ × ℝ → Y) : Prop where
  pos : 0 < d
  cont : ContinuousOn F (Icc 0 d ×ˢ Icc a b)
  center : ∀ t ∈ Icc a b, F (0,t) = α t
  rad : ∀ r ∈ Icc 0 d, ∀ t ∈ Icc a b, R (F (r,t)) = r
  left : ∀ r ∈ Icc 0 d, F (r,a) = σ (α a) r
  right : ∀ r ∈ Icc 0 d, F (r,b) = σ (α b) r
  inj : ∀ r ∈ Icc 0 d, InjOn (fun t => F (r,t)) (Icc a b)

def Built (R : Y → ℝ) (σ : Y → ℝ → Y) (α : ℝ → Y) (a b : ℝ) :=
  ∃ d F, Band R σ α a b d F

theorem thin {T : Type*} [TopologicalSpace T] {K : Set T} (hk : IsCompact K)
    (P : ℝ → T → Prop)
    (h : ∀ (F : Ultrafilter ℝ), Tendsto id (F : Filter ℝ) (𝓝[>] 0) →
      ∀ (x : ℝ → T) (t : T), t ∈ K → Tendsto x F (𝓝 t) → (∀ᶠ i in (F : Filter ℝ), x i ∈ K) →
        ∀ᶠ i in (F : Filter ℝ), P i (x i)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ K, P r t := by
  classical
  apply mem_iff_ultrafilter.mpr
  intro F hF
  by_contra hn
  have hh := Ultrafilter.eventually_not.mpr hn
  change ∀ᶠ i in (F : Filter ℝ), ¬∀ t ∈ K, P i t at hh
  push Not at hh
  obtain ⟨_,y,_⟩ := hh.exists
  let _ : Nonempty T := ⟨y⟩
  let x := fun i => Classical.epsilon (fun t => t ∈ K ∧ ¬P i t)
  have hx : ∀ᶠ i in (F : Filter ℝ), x i ∈ K ∧ ¬P i (x i) :=
    hh.mono fun _ e => Classical.epsilon_spec e
  have hm := hx.mono fun _ e => e.1
  obtain ⟨t,ht,he⟩ := ultra_exists F hk x hm
  obtain ⟨i,h₁,h₂⟩ := (hx.and (h F (tendsto_id'.mpr hF) x t ht he hm)).exists
  exact h₁.2 h₂

theorem shrink {P : ℝ → Prop} (hp : P 0) (h : ∀ᶠ r in 𝓝[>] (0:ℝ), P r) :
    ∃ d > 0, ∀ r ∈ Icc 0 d, P r := by
  obtain ⟨d,hd,hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨d/2,half_pos hd,fun r hr => ?_⟩
  rcases hr.1.eq_or_lt with e | h'
  · exact e ▸ hp
  · exact hd' ⟨h',hr.2.trans_lt (half_lt_self hd)⟩

end BoundaryEstimate.Collars


namespace BoundaryEstimate.Collars
open Filter Topology Metric Directions
variable {Y : Type} [TopologicalSpace Y] {R A : Y → ℝ} {q : Y}
  {K : Set Y} {J : Set ℝ} {g : ℝ × ℝ → Y}
  {a b c d : ℝ} {F : ℝ × ℝ → Y} {α : ℝ → Y} {σ : Y → ℝ → Y}

theorem ev_range (hd : 0 < d) : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Icc 0 d := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r hr hr'
  exact ⟨le_of_lt hr,le_of_lt hr'⟩

theorem Box.build (B : Box R q A K d J g) (hab : a < b)
    (hc : ContinuousOn α (Icc a b)) (hi : InjOn α (Icc a b))
    (h₀ : ∀ t ∈ Icc a b, R (α t) = 0)
    (hs : ∀ y, R y = 0 → SectionAt R y (σ y))
    (hm : ∀ t ∈ Icc a b, α t ∈ interior K ∧ A (α t) ∈ interior J) :
    Built R σ α a b := by
  let f := σ (α a)
  let h := σ (α b)
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  obtain ⟨hf₀,u,hu,hf,hfr⟩ := hs (α a) (h₀ a ha)
  obtain ⟨hh₀,v,hv,hh,hhr⟩ := hs (α b) (h₀ b hb)
  have hi' {s t} (h₁ : s ∈ Icc a b) (h₂ : t ∈ Icc a b) (e : A (α s) = A (α t)) : s = t :=
    hi h₁ h₂ (B.inj (interior_subset (hm _ h₁).1) (interior_subset (hm _ h₂).1)
      (Prod.ext ((h₀ _ h₁).trans (h₀ _ h₂).symm) e))
  have hn : A (α b) - A (α a) ≠ 0 :=
    sub_ne_zero.mpr fun e => hab.ne' (hi' hb ha e)
  let D := fun r => (A (h r)-A (f r))/(A (α b)-A (α a))
  let M := fun r t => A (f r) + D r * (A (α t) - A (α a))
  have hd₀ : D 0 = 1 := by unfold D h f;rw [hh₀,hf₀,div_self hn]
  have hm₀ (t) : M 0 t = A (α t) := by unfold M f;rw [hd₀,hf₀];ring
  have hc' : ContinuousOn (fun y : ℝ × ℝ => M y.1 y.2) (Icc 0 (min u v) ×ˢ Icc a b) := by
    have h₁ := B.coord.comp_continuousOn (hf.comp
      (continuous_fst.continuousOn (s := Icc 0 (min u v) ×ˢ Icc a b))
      (fun _ hy => ⟨hy.1.1,hy.1.2.trans (min_le_left _ _)⟩))
    have h₂ := B.coord.comp_continuousOn (hh.comp
      (continuous_fst.continuousOn (s := Icc 0 (min u v) ×ˢ Icc a b))
      (fun _ hy => ⟨hy.1.1,hy.1.2.trans (min_le_right _ _)⟩))
    have h₃ := B.coord.comp_continuousOn (hc.comp
      (continuous_snd.continuousOn (s := Icc 0 (min u v) ×ˢ Icc a b)) (fun _ hy => hy.2))
    exact h₁.add (((h₂.sub h₁).div_const _).mul (h₃.sub continuousOn_const))
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Icc a b, M r t ∈ J := by
    refine thin isCompact_Icc (fun r t => M r t ∈ J) ?_
    intro L hL x t ht hxt hmx
    have hl := (hL.mono_right nhdsWithin_le_nhds).prodMk_nhds hxt
    have hd := lt_min hu hv
    have hw := hc'.continuousWithinAt (x := (0,t)) ⟨left_mem_Icc.mpr hd.le,ht⟩
    have ht' : J ∈ 𝓝 (M 0 t) := by rw [hm₀];exact mem_interior_iff_mem_nhds.mp (hm _ ht).2
    exact (hw.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hl,(hL.eventually (ev_range hd)).and hmx⟩)) ht'
  let P := fun r => r ∈ Icc 0 d ∧ r ∈ Icc 0 (min u v) ∧ f r ∈ K ∧ h r ∈ K ∧
    D r ≠ 0 ∧ ∀ t ∈ Icc a b, M r t ∈ J
  have hP : P 0 := by
    refine ⟨⟨le_rfl,B.pos.le⟩,⟨le_rfl,le_min hu.le hv.le⟩,?_,?_,hd₀.trans_ne one_ne_zero,?_⟩
    · unfold f;rw [hf₀];exact interior_subset (hm _ ha).1
    · unfold h;rw [hh₀];exact interior_subset (hm _ hb).1
    · intro t ht;rw [hm₀];exact interior_subset (hm _ ht).2
  have hP' : ∀ᶠ r in 𝓝[>] (0:ℝ), P r := by
    have e₁ : Tendsto f (𝓝[>] 0) (𝓝 (α a)) := by
      have e := (hf _ (left_mem_Icc.mpr hu.le)).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (ev_range hu)))
      rwa [hf₀] at e
    have e₂ : Tendsto h (𝓝[>] 0) (𝓝 (α b)) := by
      have e := (hh _ (left_mem_Icc.mpr hv.le)).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (ev_range hv)))
      rwa [hh₀] at e
    have e₃ : Tendsto D (𝓝[>] 0) (𝓝 1) := by
      have hh' := (((B.coord.tendsto _).comp e₂).sub ((B.coord.tendsto _).comp e₁)).div_const
        (A (α b) - A (α a))
      rw [div_self hn] at hh'
      exact hh'
    exact (ev_range B.pos).and ((ev_range (lt_min hu hv)).and
      ((e₁.eventually (mem_interior_iff_mem_nhds.mp (hm _ ha).1)).and
        ((e₂.eventually (mem_interior_iff_mem_nhds.mp (hm _ hb).1)).and
          ((e₃.eventually (eventually_ne_nhds one_ne_zero)).and he))))
  obtain ⟨s,hs',hps⟩ := shrink hP hP'
  let F := fun y : ℝ × ℝ => g (y.1,M y.1 y.2)
  have H (r) (hr : r ∈ Icc 0 s) (t) (ht : t ∈ Icc a b) :=
    B.inv r (hps _ hr).1 _ ((hps _ hr).2.2.2.2.2 t ht)
  refine ⟨s,F,hs',?_,?_,fun r hr t ht => (H _ hr _ ht).2.1,?_,?_,?_⟩
  · exact B.cont.comp (f := fun y : ℝ × ℝ => (y.1,M y.1 y.2))
      (continuous_fst.continuousOn.prodMk (hc'.mono fun _ hy => ⟨(hps _ hy.1).2.1,hy.2⟩))
      (fun _ hy => ⟨(hps _ hy.1).1,(hps _ hy.1).2.2.2.2.2 _ hy.2⟩)
  · intro t ht
    have h' := H 0 (left_mem_Icc.mpr hs'.le) _ ht
    exact B.inj h'.1 (interior_subset (hm _ ht).1)
      (Prod.ext (h'.2.1.trans (h₀ _ ht).symm) (h'.2.2.trans (hm₀ t)))
  · intro r hr
    have h' := H r hr _ ha
    exact B.inj h'.1 (hps _ hr).2.2.1 (Prod.ext (h'.2.1.trans
      (hfr _ ⟨hr.1,(hps _ hr).2.1.2.trans (min_le_left _ _)⟩).symm)
      (h'.2.2.trans (by simp [M,f])))
  · intro r hr
    have h' := H r hr _ hb
    apply B.inj h'.1 (hps _ hr).2.2.2.1
    refine Prod.ext (h'.2.1.trans
      (hhr _ ⟨hr.1,(hps _ hr).2.1.2.trans (min_le_right _ _)⟩).symm) (h'.2.2.trans ?_)
    unfold M D
    rw [div_mul_cancel₀ _ hn,add_sub_cancel]
  · intro r hr t ht t' ht' e
    have heq : M r t = M r t' := (H _ hr _ ht).2.2.symm.trans
      ((congrArg A e).trans (H _ hr _ ht').2.2)
    exact hi' ht ht' (sub_left_inj.mp (mul_left_cancel₀ (hps _ hr).2.2.2.2.1
      (add_left_cancel heq)))

end BoundaryEstimate.Collars


namespace BoundaryEstimate.Collars
open Filter Topology Metric Directions
variable {Y : Type} [TopologicalSpace Y] {R A : Y → ℝ} {q : Y}
  {K : Set Y} {a b c d e : ℝ} {F G : ℝ × ℝ → Y} {α : ℝ → Y} {σ : Y → ℝ → Y}

structure Arm (R : Y → ℝ) (d : ℝ) (F : ℝ × ℝ → Y) : Prop where
  pos : 0 < d
  cont : ContinuousOn F (Icc 0 d ×ˢ Icc 0 d)
  rad : ∀ r ∈ Icc 0 d, ∀ t ∈ Icc 0 d, R (F (r,t)) = r
  inj : ∀ r ∈ Icc 0 d, InjOn (fun t => F (r,t)) (Icc 0 d)

theorem Band.plus (h : Band R σ α a b d F) (ha : a ≤ c) (hb : c < b) :
    Arm R (min d (b-c)) (fun z => F (z.1,c+z.2)) := by
  have h₁ : Icc 0 (min d (b-c)) ⊆ Icc 0 d := Icc_subset_Icc_right (min_le_left _ _)
  have h₂ {t} (ht : t ∈ Icc 0 (min d (b-c))) : c+t ∈ Icc a b :=
    ⟨by linarith [ht.1],by linarith [ht.2.trans (min_le_right _ _)]⟩
  refine ⟨lt_min h.pos (sub_pos.mpr hb),h.cont.comp (f := fun z : ℝ × ℝ => (z.1,c+z.2))
    (by fun_prop) (fun _ hz => ⟨h₁ hz.1,h₂ hz.2⟩),
    fun _ hr _ ht => h.rad _ (h₁ hr) _ (h₂ ht),?_⟩
  intro r hr t ht u hu he
  exact add_left_cancel (h.inj _ (h₁ hr) (h₂ ht) (h₂ hu) he)

theorem Band.minus (h : Band R σ α a b d F) (ha : a < c) (hb : c ≤ b) :
    Arm R (min d (c-a)) (fun z => F (z.1,c-z.2)) := by
  have h₁ : Icc 0 (min d (c-a)) ⊆ Icc 0 d := Icc_subset_Icc_right (min_le_left _ _)
  have h₂ {t} (ht : t ∈ Icc 0 (min d (c-a))) : c-t ∈ Icc a b :=
    ⟨by linarith [ht.2.trans (min_le_right _ _)],by linarith [ht.1]⟩
  refine ⟨lt_min h.pos (sub_pos.mpr ha),h.cont.comp (f := fun z : ℝ × ℝ => (z.1,c-z.2))
    (by fun_prop) (fun _ hz => ⟨h₁ hz.1,h₂ hz.2⟩),
    fun _ hr _ ht => h.rad _ (h₁ hr) _ (h₂ ht),?_⟩
  intro r hr t ht u hu he
  exact sub_right_inj.mp (h.inj _ (h₁ hr) (h₂ ht) (h₂ hu) he)

theorem Arm.small (h : Arm R d F) (hk : K ∈ 𝓝 (F (0,0))) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), s ≤ d ∧ ∀ r ∈ Icc 0 s, ∀ t ∈ Icc 0 s, F (r,t) ∈ K := by
  have hh := h.cont (0,0) ⟨⟨le_rfl,h.pos.le⟩,⟨le_rfl,h.pos.le⟩⟩
  obtain ⟨δ,hδ,hh'⟩ := Metric.mem_nhdsWithin_iff.mp (hh hk)
  filter_upwards [ev_range h.pos,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with s hs hs'
  refine ⟨hs.2,?_⟩
  intro r hr t ht
  apply hh' (show (r,t) ∈ ball ((0:ℝ),(0:ℝ)) δ ∩ (Icc 0 d ×ˢ Icc 0 d) from ?_)
  refine ⟨mem_ball.mpr ?_,⟨hr.1,hr.2.trans hs.2⟩,ht.1,ht.2.trans hs.2⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg hr.1,abs_of_nonneg ht.1]
  exact (max_le hr.2 ht.2).trans_lt hs'

end BoundaryEstimate.Collars


namespace BoundaryEstimate.Collars
open Filter Topology Metric Directions
variable {Y : Type} [TopologicalSpace Y] {R A : Y → ℝ}
  {K : Set Y} {a b c d e s : ℝ} {F G : ℝ × ℝ → Y}

def Fork (R : Y → ℝ) (F G : ℝ × ℝ → Y) (s : ℝ) (V : Set Y) (r : ℝ) :=
  (∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 s, F (r,t) = G (r,u) → t = 0 ∧ u = 0) ∧
  ∀ y ∈ V, R y = r → ∃ t ∈ Icc 0 s, F (r,t) = y ∨ G (r,t) = y

omit [TopologicalSpace Y] in
theorem Fork.swap {V : Set Y} {r : ℝ} (h : Fork R F G s V r) : Fork R G F s V r := by
  refine ⟨fun t ht u hu he => (h.1 u hu t ht he.symm).symm,?_⟩
  intro y hy he
  obtain ⟨t,ht,hh⟩ := h.2 y hy he
  exact ⟨t,ht,hh.symm⟩

structure Side (R A : Y → ℝ) (K : Set Y) (F : ℝ × ℝ → Y) (s : ℝ) : Prop where
  cont : ContinuousOn (fun z => A (F z)) (Icc 0 s ×ˢ Icc 0 s)
  mem : ∀ r ∈ Icc 0 s, ∀ t ∈ Icc 0 s, F (r,t) ∈ K
  rad : ∀ r ∈ Icc 0 s, ∀ t ∈ Icc 0 s, R (F (r,t)) = r
  inj : ∀ r ∈ Icc 0 s, InjOn (fun t => A (F (r,t))) (Icc 0 s)

theorem Arm.side (h : Arm R d F) (ha : Continuous A)
    (hi : InjOn (fun y => (R y,A y)) K) (hs : s ≤ d)
    (hh : ∀ r ∈ Icc 0 s, ∀ t ∈ Icc 0 s, F (r,t) ∈ K) : Side R A K F s := by
  have ht : Icc 0 s ⊆ Icc 0 d := Icc_subset_Icc_right hs
  refine ⟨ha.comp_continuousOn (h.cont.mono (prod_mono ht ht)),hh,
    fun _ hr _ hu => h.rad _ (ht hr) _ (ht hu),?_⟩
  intro r hr t ht' u hu e
  exact h.inj _ (ht hr) (ht ht') (ht hu) (hi (hh _ hr _ ht') (hh _ hr _ hu)
    (Prod.ext ((h.rad _ (ht hr) _ (ht ht')).trans (h.rad _ (ht hr) _ (ht hu)).symm) e))

omit [TopologicalSpace Y] in
theorem Side.slice (h : Side R A K F s) {r} (hr : r ∈ Icc 0 s) :
    ContinuousOn (fun t => A (F (r,t))) (Icc 0 s) :=
  h.cont.comp (f := fun t => (r,t)) (by fun_prop) (fun _ ht => ⟨hr,ht⟩)

omit [TopologicalSpace Y] in
theorem Side.limit (h : Side R A K F s) (hs : 0 < s) (t) (ht : t ∈ Icc 0 s) :
    Tendsto (fun r => A (F (r,t))) (𝓝[>] 0) (𝓝 (A (F (0,t)))) := by
  have hh := h.cont.comp (f := fun r => (r,t)) (s := Icc 0 s) (by fun_prop) (fun _ hr => ⟨hr,ht⟩)
  exact (hh 0 ⟨le_rfl,hs.le⟩).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (ev_range hs)))

theorem Side.ordered (hf : Side R A K F s) (hg : Side R A K G s) (hs : 0 < s)
    (ha : Continuous A) (hk : K ∈ 𝓝 (F (0,0))) (hi : InjOn (fun y => (R y,A y)) K)
    (h₀ : F (0,0) = G (0,0)) (he : ∀ᶠ r in 𝓝[>] (0:ℝ), F (r,0) = G (r,0))
    (hn : ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 s, F (0,t) = G (0,u) → t = 0 ∧ u = 0)
    (hlt : A (F (0,s)) ≤ A (G (0,s))) :
    ∃ V ∈ 𝓝 (F (0,0)), ∀ᶠ r in 𝓝[>] (0:ℝ), Fork R F G s V r := by
  have h₁ := left_mem_Icc.mpr hs.le
  have h₂ := right_mem_Icc.mpr hs.le
  have hh (t) (ht : t ∈ Icc 0 s) (u) (hu : u ∈ Icc 0 s) (e : A (F (0,t)) = A (G (0,u))) :=
    hn _ ht _ hu (hi (hf.mem _ h₁ _ ht) (hg.mem _ h₁ _ hu)
      (Prod.ext ((hf.rad _ h₁ _ ht).trans (hg.rad _ h₁ _ hu).symm) e))
  have hL : A (F (0,s)) < A (F (0,0)) := by
    by_contra! h
    obtain ⟨u,hu,eu⟩ := intermediate_value_Icc hs.le (hg.slice h₁)
      (show A (F (0,s)) ∈ Icc (A (G (0,0))) (A (G (0,s))) from ⟨h₀ ▸ h,hlt⟩)
    exact hs.ne' (hh s h₂ u hu eu.symm).1
  have hR : A (F (0,0)) < A (G (0,s)) := by
    by_contra! h
    obtain ⟨u,hu,eu⟩ := intermediate_value_Icc' hs.le (hf.slice h₁)
      (show A (G (0,s)) ∈ Icc (A (F (0,s))) (A (F (0,0))) from ⟨hlt,h⟩)
    exact hs.ne' (hh u hu s h₂ eu).2
  obtain ⟨l,hl,hl'⟩ := exists_between hL
  obtain ⟨r,hr,hr'⟩ := exists_between hR
  refine ⟨K ∩ A ⁻¹' Ioo l r,inter_mem hk (ha.continuousAt (Ioo_mem_nhds hl' hr)),?_⟩
  filter_upwards [ev_range hs,he,(hf.limit hs s h₂).eventually (gt_mem_nhds hl),
    (hg.limit hs s h₂).eventually (lt_mem_nhds hr'),(hf.limit hs 0 h₁)
      (Ioo_mem_nhds hl' hr)] with z hz ez hzl hzr hzm
  have h₃ : A (F (z,s)) ≤ A (F (z,0)) := (hzl.trans hzm.1).le
  have h₄ : A (G (z,0)) ≤ A (G (z,s)) := by rw [← ez];exact (hzm.2.trans hzr).le
  constructor
  · intro t ht u hu e
    have h₅ := (hf.slice hz).strictAntiOn_of_injOn_Icc hs.le h₃ (hf.inj _ hz)
    have h₆ := (hg.slice hz).strictMonoOn_of_injOn_Icc hs.le h₄ (hg.inj _ hz)
    have h₇ : A (F (z,t)) = A (F (z,0)) := le_antisymm
      (h₅.antitoneOn h₁ ht ht.1) (by rw [e,ez];exact h₆.monotoneOn h₁ hu hu.1)
    exact ⟨hf.inj _ hz ht h₁ h₇,hg.inj _ hz hu h₁ (by rw [e,ez] at h₇;exact h₇)⟩
  · rintro y ⟨hy,hy'⟩ ey
    change A y ∈ Ioo l r at hy'
    rcases le_total (A y) (A (F (z,0))) with h | h
    · obtain ⟨t,ht,et⟩ := intermediate_value_Icc' hs.le (hf.slice hz)
        (show A y ∈ Icc (A (F (z,s))) (A (F (z,0))) from ⟨(hzl.trans hy'.1).le,h⟩)
      exact ⟨t,ht,Or.inl (hi (hf.mem _ hz _ ht) hy
        (Prod.ext ((hf.rad _ hz _ ht).trans ey.symm) et))⟩
    · rw [ez] at h
      obtain ⟨t,ht,et⟩ := intermediate_value_Icc hs.le (hg.slice hz)
        (show A y ∈ Icc (A (G (z,0))) (A (G (z,s))) from ⟨h,(hy'.2.trans hzr).le⟩)
      exact ⟨t,ht,Or.inr (hi (hg.mem _ hz _ ht) hy
        (Prod.ext ((hg.rad _ hz _ ht).trans ey.symm) et))⟩

end BoundaryEstimate.Collars


namespace BoundaryEstimate.Collars
open Filter Topology Metric Directions
variable {Y : Type} [TopologicalSpace Y] {R : Y → ℝ}
  {a b c d e : ℝ} {F G : ℝ × ℝ → Y} {α : ℝ → Y} {σ : Y → ℝ → Y}

theorem Arm.fork (hf : Arm R d F) (hg : Arm R e G) (hr : Regular R (F (0,0)))
    (h₀ : F (0,0) = G (0,0)) (he : ∀ᶠ r in 𝓝[>] (0:ℝ), F (r,0) = G (r,0))
    (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 s,
      F (0,t) = G (0,u) → t = 0 ∧ u = 0) :
    ∃ s > 0, s ≤ d ∧ s ≤ e ∧ ∃ V ∈ 𝓝 (F (0,0)), ∀ᶠ r in 𝓝[>] (0:ℝ), Fork R F G s V r := by
  obtain ⟨_,_,A,ha,⟨K,hK,hi,_⟩⟩ := hr
  have hK' : K ∈ 𝓝 (G (0,0)) := h₀ ▸ hK
  obtain ⟨s,hs,hs',⟨h₁,h₂⟩,h₃,h₄⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from
    self_mem_nhdsWithin).and (hn.and ((hf.small hK).and (hg.small hK')))).exists
  have f := hf.side ha hi h₁ h₂
  have g := hg.side ha hi h₃ h₄
  refine ⟨s,hs,h₁,h₃,?_⟩
  rcases le_total (A (F (0,s))) (A (G (0,s))) with h | h
  · exact f.ordered g hs ha hK hi h₀ he hs' h
  · obtain ⟨V,hV,hV'⟩ := g.ordered f hs ha hK' hi h₀.symm (he.mono fun _ e => e.symm)
      (fun t ht u hu e => (hs' u hu t ht e.symm).symm) h
    exact ⟨V,by rw [h₀];exact hV,hV'.mono fun _ h => h.swap⟩

end BoundaryEstimate.Collars


namespace BoundaryEstimate.Collars
open Filter Topology Metric Directions
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {R : Y → ℝ}
  {a b c d e l u : ℝ} {F G : ℝ × ℝ → Y} {α β : ℝ → Y} {σ : Y → ℝ → Y}

theorem Band.cross (hf : Band R σ α a b d F) (hg : Band R σ β l u e G) (P : ℝ → ℝ → Prop)
    (h : ∀ t ∈ Icc a b, ∀ z ∈ Icc l u, α t = β z →
      ∃ V ∈ 𝓝 (t,z), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i ∈ Icc a b, ∀ j ∈ Icc l u,
        (i,j) ∈ V → F (r,i) = G (r,j) → P i j) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Icc a b, ∀ z ∈ Icc l u, F (r,t) = G (r,z) → P t z := by
  suffices ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ q ∈ Icc a b ×ˢ Icc l u, F (r,q.1) = G (r,q.2) → P q.1 q.2 by
    filter_upwards [this] with r hr i hi j hj
    exact hr (i,j) ⟨hi,hj⟩
  refine thin (isCompact_Icc.prod isCompact_Icc) (fun r q => F (r,q.1) = G (r,q.2) → P q.1 q.2) ?_
  rintro L hL x ⟨t,z⟩ htz hx hm
  apply Ultrafilter.eventually_imp.mpr
  intro he
  have hr := hL.mono_right nhdsWithin_le_nhds
  have h₁ := (hf.cont (0,t) ⟨⟨le_rfl,hf.pos.le⟩,htz.1⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hr.prodMk_nhds ((continuous_fst.tendsto _).comp hx),(hL.eventually (ev_range hf.pos)).and
      (hm.mono fun _ hy => hy.1)⟩)
  have h₂ := (hg.cont (0,z) ⟨⟨le_rfl,hg.pos.le⟩,htz.2⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hr.prodMk_nhds ((continuous_snd.tendsto _).comp hx),(hL.eventually (ev_range hg.pos)).and
      (hm.mono fun _ hy => hy.2)⟩)
  have h₃ : F (0,t) = G (0,z) := tendsto_nhds_unique (h₁.congr' he) h₂
  rw [hf.center t htz.1,hg.center z htz.2] at h₃
  obtain ⟨V,hV,hV'⟩ := h t htz.1 z htz.2 h₃
  filter_upwards [hm,hx hV,hL.eventually hV',he] with r hm' hv hv' he'
  exact hv' _ hm'.1 _ hm'.2 hv he'

omit [T2Space Y] in
theorem Band.seam (hf : Band R σ α a b d F) (hg : Band R σ β b c e G)
    (hab : a < b) (hbc : b < c) (h : Regular R (α b)) (he : α b = β b)
    (hi : ∀ t ∈ Icc a b, ∀ z ∈ Icc b c, α t = β z → t = b ∧ z = b) :
    ∃ s > 0, s ≤ min d (b-a) ∧ s ≤ min e (c-b) ∧ ∃ V ∈ 𝓝 (α b),
      ∀ᶠ r in 𝓝[>] (0:ℝ), Fork R (fun q => F (q.1,b-q.2)) (fun q => G (q.1,b+q.2)) s V r := by
  have e₁ : F (0,b-0) = α b := by rw [sub_zero,hf.center _ (right_mem_Icc.mpr hab.le)]
  have e₂ : G (0,b+0) = β b := by rw [add_zero,hg.center _ (left_mem_Icc.mpr hbc.le)]
  rw [← e₁] at h ⊢
  refine (hf.minus hab le_rfl).fork (hg.plus le_rfl hbc) h (e₁.trans (he.trans e₂.symm)) ?_ ?_
  · filter_upwards [ev_range hf.pos,ev_range hg.pos] with r hr hr'
    rw [sub_zero,add_zero,hf.right _ hr,hg.left _ hr',he]
  filter_upwards [ev_range (sub_pos.mpr hab),ev_range (sub_pos.mpr hbc)]
    with s hs hs' t ht z hz h'
  have ht' : b-t ∈ Icc a b := ⟨by linarith [ht.2,hs.2],by linarith [ht.1]⟩
  have hz' : b+z ∈ Icc b c := ⟨by linarith [hz.1],by linarith [hz.2,hs'.2]⟩
  rw [hf.center _ ht',hg.center _ hz'] at h'
  obtain ⟨h₁,h₂⟩ := hi _ ht' _ hz' h'
  constructor <;> linarith

end BoundaryEstimate.Collars


namespace BoundaryEstimate.Collars
open Filter Topology Metric Directions
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {R : Y → ℝ}
  {a b c d e : ℝ} {F G : ℝ × ℝ → Y} {α : ℝ → Y} {σ : Y → ℝ → Y}

theorem Built.join (hf : Built R σ α a b) (hg : Built R σ α b c)
    (hab : a < b) (hbc : b < c) (hi : InjOn α (Icc a c)) (h : Regular R (α b)) :
    Built R σ α a c := by
  obtain ⟨d,F,f⟩ := hf
  obtain ⟨e,G,g⟩ := hg
  have ht : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc.le
  have hu : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab.le
  have hh (t) (ht' : t ∈ Icc a b) (z) (hz : z ∈ Icc b c) (he : α t = α z) :
      t = b ∧ z = b := by
    have e := hi (ht ht') (hu hz) he
    constructor <;> linarith [ht'.2,hz.1]
  obtain ⟨s,hs,_,_,V,_,hV⟩ := f.seam g hab hbc h rfl hh
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Icc a b, ∀ z ∈ Icc b c, F (r,t) = G (r,z) → t = z := by
    apply f.cross g (· = ·)
    intro t h₁ z h₂ e
    obtain ⟨et,ez⟩ := hh t h₁ z h₂ e
    subst t z
    refine ⟨Ioi (b-s) ×ˢ Iio (b+s),prod_mem_nhds (lt_mem_nhds (by linarith))
      (gt_mem_nhds (by linarith)),?_⟩
    filter_upwards [hV] with r hr x hx y hy hp heq
    have hp₁ : b-s < x := hp.1
    have hp₂ : y < b+s := hp.2
    have h₃ := hr.1 (b-x) ⟨by linarith [hx.2],by linarith⟩ (y-b)
      ⟨by linarith [hy.1],by linarith⟩ (by dsimp only;rw [sub_sub_cancel,add_sub_cancel];exact heq)
    linarith [h₃.1,h₃.2]
  have hz : ∀ x ∈ Icc a b, ∀ y ∈ Icc b c, F (0,x) = G (0,y) → x = y := by
    intro x hx y hy h'
    rw [f.center _ hx,g.center _ hy] at h'
    exact hi (ht hx) (hu hy) h'
  let Q : ℝ → Prop := fun r => r ∈ Icc 0 d ∧ r ∈ Icc 0 e ∧
    ∀ t ∈ Icc a b, ∀ z ∈ Icc b c, F (r,t) = G (r,z) → t = z
  have hq₀ : Q 0 := ⟨⟨le_rfl,f.pos.le⟩,⟨le_rfl,g.pos.le⟩,hz⟩
  have hq : ∀ᶠ r in 𝓝[>] (0:ℝ), Q r := (ev_range f.pos).and ((ev_range g.pos).and he)
  obtain ⟨l,hl,hl'⟩ := shrink (P := Q) hq₀ hq
  let H := fun q : ℝ × ℝ => if q.2 ≤ b then F q else G q
  have h₁ {r t} (ht : t ∈ Icc a b) : H (r,t) = F (r,t) := if_pos ht.2
  have h₂ {r t} (hr : r ∈ Icc 0 l) (ht : t ∈ Icc b c) : H (r,t) = G (r,t) := by
    rcases ht.1.eq_or_lt with e | e
    · subst t
      rw [h₁ (right_mem_Icc.mpr hab.le),f.right _ (hl' _ hr).1,g.left _ (hl' _ hr).2.1]
    · exact if_neg e.not_ge
  have hcov : Icc a c = Icc a b ∪ Icc b c := (Icc_union_Icc_eq_Icc hab.le hbc.le).symm
  refine ⟨l,H,hl,?_,?_,?_,?_,?_,?_⟩
  · rw [hcov,prod_union]
    apply ContinuousOn.union_of_isClosed _ _ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · exact (f.cont.mono (fun _ hy => ⟨(hl' _ hy.1).1,hy.2⟩)).congr fun _ hy => h₁ hy.2
    · exact (g.cont.mono (fun _ hy => ⟨(hl' _ hy.1).2.1,hy.2⟩)).congr fun _ hy => h₂ hy.1 hy.2
  · intro t ht'
    rw [hcov] at ht'
    rcases ht' with h' | h'
    · exact (h₁ h').trans (f.center t h')
    · exact (h₂ ⟨le_rfl,hl.le⟩ h').trans (g.center t h')
  · intro r hr t ht'
    rw [hcov] at ht'
    rcases ht' with h' | h'
    · rw [h₁ h'];exact f.rad _ (hl' _ hr).1 _ h'
    · rw [h₂ hr h'];exact g.rad _ (hl' _ hr).2.1 _ h'
  · exact fun r hr => (h₁ (left_mem_Icc.mpr hab.le)).trans (f.left _ (hl' _ hr).1)
  · exact fun r hr => (h₂ hr (right_mem_Icc.mpr hbc.le)).trans (g.right _ (hl' _ hr).2.1)
  · intro r hr
    rw [hcov]
    rintro x (hx | hx) y (hy | hy) h' <;> dsimp only at h'
    · rw [h₁ hx,h₁ hy] at h';exact f.inj _ (hl' _ hr).1 hx hy h'
    · rw [h₁ hx,h₂ hr hy] at h';exact (hl' _ hr).2.2 _ hx _ hy h'
    · rw [h₂ hr hx,h₁ hy] at h';exact ((hl' _ hr).2.2 _ hy _ hx h'.symm).symm
    · rw [h₂ hr hx,h₂ hr hy] at h';exact g.inj _ (hl' _ hr).2.1 hx hy h'

end BoundaryEstimate.Collars


namespace BoundaryEstimate.Collars
open Filter Topology Metric Directions
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {R : Y → ℝ}
  {a b : ℝ} {α : ℝ → Y} {σ : Y → ℝ → Y}

theorem build (hr : Continuous R) (h : ∀ y, R y = 0 → Regular R y)
    (hs : ∀ y, R y = 0 → SectionAt R y (σ y))
    (hab : a < b) (hc : ContinuousOn α (Icc a b)) (hi : InjOn α (Icc a b))
    (h₀ : ∀ t ∈ Icc a b, R (α t) = 0) : Built R σ α a b := by
  choose A K d J g B using fun t : Icc a b => (h _ (h₀ _ t.property)).box hr
  let f := (Icc a b).domRestrict α
  have hf : Continuous f := hc.domRestrict
  let V := fun t => f ⁻¹' (interior (K t) ∩ A t ⁻¹' interior (J t))
  have ho (t) : IsOpen (V t) :=
    (isOpen_interior.inter (isOpen_interior.preimage (B t).coord)).preimage hf
  have hu : univ ⊆ ⋃ t, V t := fun t _ => mem_iUnion.mpr
    ⟨t,mem_interior_iff_mem_nhds.mpr (B t).near,mem_interior_iff_mem_nhds.mpr (B t).inner⟩
  obtain ⟨t,h₁,h₂,⟨m,h₃⟩,h₄⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab.le ho hu
  have ht (n) (hn : a < (t n).val) : Built R σ α a (t n).val := by
    induction n with
    | zero => exact (hn.ne h₁.symm).elim
    | succ n ih =>
      have hl : (t n).val ≤ (t (n+1)).val := h₂ (Nat.le_succ n)
      rcases hl.eq_or_lt with e | hlt
      · rw [← e] at hn ⊢;exact ih hn
      obtain ⟨i,hi'⟩ := h₄ n
      have hsub := Icc_subset_Icc (t n).property.1 (t (n+1)).property.2
      have hb := (B i).build hlt (hc.mono hsub) (hi.mono hsub)
        (fun z hz => h₀ _ (hsub hz)) hs (fun z hz => hi'
          (show (⟨z,hsub hz⟩ : Icc a b) ∈ Icc (t n) (t (n+1)) from ⟨hz.1,hz.2⟩))
      rcases (t n).property.1.eq_or_lt with e | hlt'
      · exact (congrArg (fun w => Built R σ α w (t (n+1)).val) e).mpr hb
      exact (ih hlt').join hb hlt' hlt (hi.mono (Icc_subset_Icc_right (t (n+1)).property.2))
        (h _ (h₀ _ (t n).property))
  have e := h₃ m le_rfl
  rw [← e]
  exact ht _ (by rwa [e])

end BoundaryEstimate.Collars


namespace BoundaryEstimate.Collars
open Filter Topology Metric Directions
variable {Y : Type} [TopologicalSpace Y] {R : Y → ℝ} {b d e : ℝ}
  {F G : ℝ × ℝ → Y} {α β : ℝ → Y} {σ : Y → ℝ → Y}

def Meets (b t z : ℝ) := (t = 0 ∧ z = 0) ∨ (t = b ∧ z = b)

def Covered (R : Y → ℝ) (F G : ℝ × ℝ → Y) (b : ℝ) (y : Y) :=
  ∃ t ∈ Icc 0 b, F (R y,t) = y ∨ G (R y,t) = y

theorem Fork.near {s : ℝ} {V : Set Y} {x : Y} {v w : ℝ → ℝ}
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ),
      Fork R (fun q => F (q.1,v q.2)) (fun q => G (q.1,w q.2)) s V r)
    (hV : V ∈ 𝓝 x) (hv : MapsTo v (Icc 0 s) (Icc 0 b)) (hw : MapsTo w (Icc 0 s) (Icc 0 b))
    (hr : Continuous R) (hx : R x = 0) :
    ∀ᶠ y in 𝓝 x, 0 < R y → Covered R F G b y := by
  rw [eventually_nhdsWithin_iff] at h
  have h' := hr.tendsto x
  rw [hx] at h'
  filter_upwards [hV,h'.eventually h] with y hy hh hp
  obtain ⟨t,ht,he | he⟩ := (hh hp).2 _ hy rfl
  · exact ⟨_,hv ht,Or.inl he⟩
  · exact ⟨_,hw ht,Or.inr he⟩

theorem Band.inside (f : Band R σ α 0 b d F) {t : ℝ} (ht : t ∈ Ioo 0 b)
    (hr : Continuous R) (h : Regular R (α t)) (G : ℝ × ℝ → Y) :
    ∀ᶠ y in 𝓝 (α t), 0 < R y → Covered R F G b y := by
  have h₁ : F (0,t-0) = α t := by rw [sub_zero,f.center t (Ioo_subset_Icc_self ht)]
  have H : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i ∈ Icc 0 s, ∀ j ∈ Icc 0 s,
      F (0,t-i) = F (0,t+j) → i = 0 ∧ j = 0 := by
    filter_upwards [ev_range ht.1,ev_range (sub_pos.mpr ht.2)] with s hs hs' i hi j hj he
    have h₂ : t-i ∈ Icc 0 b := ⟨by linarith [hi.2,hs.2],by linarith [ht.2,hi.1]⟩
    have h₃ : t+j ∈ Icc 0 b := ⟨by linarith [ht.1,hj.1],by linarith [hj.2,hs'.2]⟩
    have e := f.inj 0 ⟨le_rfl,f.pos.le⟩ h₂ h₃ he
    constructor <;> linarith [hi.1,hj.1]
  obtain ⟨s,hs,ha,hb,V,hV,h'⟩ := (f.minus ht.1 ht.2.le).fork (f.plus ht.1.le ht.2)
    (h₁.symm ▸ h) (by simp) (Eventually.of_forall fun _ => by simp) H
  change V ∈ 𝓝 (F (0,t-0)) at hV
  rw [h₁] at hV
  have hv : MapsTo (fun r => t-r) (Icc 0 s) (Icc 0 b) := fun r hr =>
    ⟨by dsimp;linarith [hr.2,ha.trans (min_le_right _ _)],by dsimp;linarith [hr.1,ht.2]⟩
  have hw : MapsTo (fun r => t+r) (Icc 0 s) (Icc 0 b) := fun r hr =>
    ⟨by dsimp;linarith [hr.1,ht.1],by dsimp;linarith [hr.2,hb.trans (min_le_right _ _)]⟩
  filter_upwards [Fork.near h' hV hv hw hr h.1] with y hy hp
  obtain ⟨r,hr',he⟩ := hy hp
  exact ⟨r,hr',Or.inl (he.elim id id)⟩

theorem Band.ends (f : Band R σ α 0 b d F) (g : Band R σ β 0 b e G) (h : 0 < b)
    (hr : Continuous R) (reg : ∀ y, R y = 0 → Regular R y)
    (ha : α 0 = β 0) (hb : α b = β b)
    (hm : ∀ t ∈ Icc 0 b, ∀ z ∈ Icc 0 b, α t = β z → Meets b t z) :
    (∀ t ∈ ({0,b} : Set ℝ), ∀ᶠ y in 𝓝 (α t), 0 < R y → Covered R F G b y) ∧
    ∀ t z, Meets b t z → ∃ V ∈ 𝓝 (t,z), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ i ∈ Icc 0 b, ∀ j ∈ Icc 0 b, (i,j) ∈ V → F (r,i) = G (r,j) → Meets b i j := by
  have hl := left_mem_Icc.mpr h.le
  have hu := right_mem_Icc.mpr h.le
  have h₁ : F (0,0+0) = α 0 := by rw [add_zero,f.center _ hl]
  have h₂ : F (0,b-0) = α b := by rw [sub_zero,f.center _ hu]
  have h₃ : R (α 0) = 0 := (congrArg R (f.center 0 hl).symm).trans
    (f.rad 0 ⟨le_rfl,f.pos.le⟩ _ hl)
  have h₄ : R (α b) = 0 := (congrArg R (f.center b hu).symm).trans
    (f.rad 0 ⟨le_rfl,f.pos.le⟩ _ hu)
  have H : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i ∈ Icc 0 s, ∀ j ∈ Icc 0 s,
      F (0,0+i) = G (0,0+j) → i = 0 ∧ j = 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with s hs i hi j hj he
    have hi' := Icc_subset_Icc_right (le_of_lt hs) hi
    have hj' := Icc_subset_Icc_right (le_of_lt hs) hj
    rw [zero_add,zero_add,f.center _ hi',g.center _ hj'] at he
    exact (hm i hi' j hj' he).resolve_right fun e => (hi.2.trans_lt hs).ne e.1
  have H' : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i ∈ Icc 0 s, ∀ j ∈ Icc 0 s,
      F (0,b-i) = G (0,b-j) → i = 0 ∧ j = 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with s hs i hi j hj he
    have hi' : b-i ∈ Icc 0 b := ⟨(sub_pos.mpr (hi.2.trans_lt hs)).le,sub_le_self _ hi.1⟩
    have hj' : b-j ∈ Icc 0 b := ⟨(sub_pos.mpr (hj.2.trans_lt hs)).le,sub_le_self _ hj.1⟩
    rw [f.center _ hi',g.center _ hj'] at he
    have he' := (hm _ hi' _ hj' he).resolve_left fun e => (sub_pos.mpr (hi.2.trans_lt hs)).ne' e.1
    constructor <;> linarith [he'.1,he'.2]

  obtain ⟨s,hs,hs',_,V,hV,hv⟩ := (f.plus le_rfl h).fork (g.plus le_rfl h)
    (h₁.symm ▸ reg _ h₃) (by simp [f.center _ hl,g.center _ hl,ha])
    (by filter_upwards [ev_range f.pos,ev_range g.pos] with r hf hg
        simp [f.left r hf,g.left r hg,ha]) H
  obtain ⟨l,hl',hl'',_,W,hW,hw⟩ := (f.minus h le_rfl).fork (g.minus h le_rfl)
    (h₂.symm ▸ reg _ h₄) (by simp [f.center _ hu,g.center _ hu,hb])
    (by filter_upwards [ev_range f.pos,ev_range g.pos] with r hf hg
        simp [f.right r hf,g.right r hg,hb]) H'
  change V ∈ 𝓝 (F (0,0+0)) at hV
  change W ∈ 𝓝 (F (0,b-0)) at hW
  rw [h₁] at hV
  rw [h₂] at hW
  constructor
  · have m₁ : MapsTo (fun r => 0+r) (Icc 0 s) (Icc 0 b) := by
      intro r hr'
      dsimp only
      rw [zero_add]
      exact Icc_subset_Icc_right (by linarith [hs'.trans (min_le_right _ _)]) hr'
    have m₂ : MapsTo (fun r => b-r) (Icc 0 l) (Icc 0 b) := by
      intro r hr'
      exact ⟨by dsimp;linarith [hr'.2,hl''.trans (min_le_right _ _)],sub_le_self _ hr'.1⟩
    intro t ht
    rcases ht with ht | ht
    · rw [show t = 0 from ht];exact Fork.near hv hV m₁ m₁ hr h₃
    · rw [show t = b from ht];exact Fork.near hw hW m₂ m₂ hr h₄
  · rintro t z (⟨ht,hz⟩ | ⟨ht,hz⟩) <;> subst t z
    · refine ⟨Iio s ×ˢ Iio s,prod_mem_nhds (gt_mem_nhds hs) (gt_mem_nhds hs),?_⟩
      filter_upwards [hv] with r hr' i hi j hj h' e
      exact Or.inl (hr'.1 i ⟨hi.1,le_of_lt h'.1⟩ j ⟨hj.1,le_of_lt h'.2⟩ (by simpa using e))
    · refine ⟨Ioi (b-l) ×ˢ Ioi (b-l),prod_mem_nhds (lt_mem_nhds (by linarith))
        (lt_mem_nhds (by linarith)),?_⟩
      filter_upwards [hw] with r hr' i hi j hj h' e
      have hi' : b-l < i := h'.1
      have hj' : b-l < j := h'.2
      have h₅ := hr'.1 (b-i) ⟨by linarith [hi.2],by linarith⟩ (b-j)
        ⟨by linarith [hj.2],by linarith⟩ (by simpa using e)
      exact Or.inr ⟨by linarith [h₅.1],by linarith [h₅.2]⟩

end BoundaryEstimate.Collars


namespace BoundaryEstimate.Directions
open Filter Topology Real Metric Coordinates Sector Globalization Collars
variable {X L : Type} [MetricSpace X] [MetricSpace L] [CompactSpace X] [CompactSpace L]
  {k : ℝ} {U : Set X} {p : X} {hg : geodesicSpace X} {a b : L} {S T : Set L}

theorem Loop.regular (h : Loop a b S T) (P : Polar k hg p L) (D : LocalData k hg p U)
    (u : L) : Regular P.level (P.rim u) := by
  have g := P.track D.near D.op D.triple D.dim
  obtain ⟨v,w,hv,hw,hvw⟩ := h.quadrants u
  obtain ⟨V,hV⟩ := g.arc u v
  obtain ⟨W,hW⟩ := g.arc u w
  have hv' : 0 < dist u v := hv.symm ▸ half_pos h.pos
  obtain ⟨q,hq,he⟩ := hV.pick (dist u v/2) (by linarith) (by linarith)
  have h₁ : q ≠ u := (dist_pos.mp (by rw [he];linarith : 0 < dist u q)).symm
  have h₂ : q ≠ v := by intro e;rw [e] at he;linarith
  have hn := inter_mem (hV.inner g hq h₁ h₂)
    (inter_mem (eventually_ne_nhds h₁) (eventually_ne_nhds h₂))
  obtain ⟨_,⟨hx,hxu,hxv⟩,⟨x,rfl⟩⟩ := mem_closure_iff_nhds.mp (P.dense q) _ hn
  let t := P.dir x.val
  have htu : t ≠ u := hxu
  have htv : t ≠ v := hxv
  let d := dist u t
  have hd : 0 < d := dist_pos.mpr htu.symm
  have ht : dist u t + dist v t = dist u v := hV.sum hx
  have hlt : d < dist u v := by unfold d;linarith [dist_pos.mpr htv.symm]
  obtain ⟨z,hz,ez⟩ := hW.pick d hd.le (by linarith)
  have hac : Across u t z d := by
    refine ⟨hd,by linarith [P.diam a b],rfl,ez,?_⟩
    unfold d at *
    linarith [hW.sum hz,dist_triangle v t w,dist_triangle_right t w z,
      dist_triangle_left t z u]
  let Z : Probe p := (x,⟨1/cos d,one_div_pos.mpr hac.cos_pos⟩)
  exact ⟨P.level_rim u,P.approaches D u,_,Across.window (P := P) (z := Z) D hac rfl⟩

omit [CompactSpace L] in
theorem Arc.param (h : Arc a b S) :
    ∃ f : ℝ → L, ContinuousOn f (Icc 0 (dist a b)) ∧ InjOn f (Icc 0 (dist a b)) ∧
      f 0 = a ∧ f (dist a b) = b ∧ (∀ t ∈ Icc 0 (dist a b), f t ∈ S ∧ dist a (f t) = t) ∧
      ∀ x ∈ S, f (dist a x) = x := by
  let _ : Nonempty L := ⟨a⟩
  choose! f hf he using h.full
  have hin : InjOn f (Icc 0 (dist a b)) := fun t ht s hs e =>
    (he t ht).symm.trans ((congrArg (dist a) e).trans (he s hs))
  have hi (x) (hx : x ∈ S) : f (dist a x) = x :=
    h.inject (hf _ ⟨dist_nonneg,h.extent _ hx⟩) hx (he _ ⟨dist_nonneg,h.extent _ hx⟩)
  have hc : LipschitzOnWith 1 f (Icc 0 (dist a b)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    simp [h.line _ (hf _ ht) _ (hf _ hs),he _ ht,he _ hs,Real.dist_eq]
  exact ⟨f,hc.continuousOn,hin,by simpa using hi a h.start,hi b h.finish,
    fun _ ht => ⟨hf _ ht,he _ ht⟩,hi⟩

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Collars
open Topology Filter Directions
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {R : Y → ℝ} {b d e : ℝ}
  {F G : ℝ × ℝ → Y} {α β : ℝ → Y} {σ : Y → ℝ → Y}

theorem Band.pair (f : Band R σ α 0 b d F) (g : Band R σ β 0 b e G) (h : 0 < b)
    (hr : Continuous R) (reg : ∀ y, R y = 0 → Regular R y)
    (ha : α 0 = β 0) (hb : α b = β b)
    (hm : ∀ t ∈ Icc 0 b, ∀ z ∈ Icc 0 b, α t = β z → Meets b t z)
    (hc : ∀ y, R y = 0 → ∃ t ∈ Icc 0 b, α t = y ∨ β t = y) :
    (∀ y, R y = 0 → ∀ᶠ x in 𝓝 y, 0 < R x → Covered R F G b x) ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i ∈ Icc 0 b, ∀ j ∈ Icc 0 b, F (r,i) = G (r,j) ↔ Meets b i j := by
  obtain ⟨h₁,h₂⟩ := f.ends g h hr reg ha hb hm
  constructor
  · intro y hy
    obtain ⟨t,ht,ht'⟩ := hc y hy
    by_cases hs : t ∈ ({0,b} : Set ℝ)
    · have eq : α t = β t := by
        rcases hs with ht | ht
        · rw [show t = 0 from ht];exact ha
        · rw [show t = b from ht];exact hb
      have he : α t = y := ht'.elim id (eq.trans ·)
      rw [← he]
      exact h₁ t hs
    have ht'' : t ∈ Ioo 0 b := ⟨lt_of_le_of_ne ht.1 (fun e => hs (Or.inl e.symm)),
      lt_of_le_of_ne ht.2 (fun e => hs (Or.inr e))⟩
    rcases ht' with rfl | rfl
    · exact f.inside ht'' hr (reg _ hy) _
    · filter_upwards [g.inside ht'' hr (reg _ hy) F] with z hz hp
      obtain ⟨t,ht,he⟩ := hz hp
      exact ⟨t,ht,he.symm⟩
  · have hh := f.cross g (Meets b) fun t ht z hz he => h₂ _ _ (hm _ ht _ hz he)
    filter_upwards [hh,ev_range f.pos,ev_range g.pos] with r hh' hf hg i hi j hj
    refine ⟨hh' i hi j hj,?_⟩
    rintro (⟨e₁,e₂⟩ | ⟨e₁,e₂⟩)
    · rw [e₁,e₂,f.left _ hf,g.left _ hg,ha]
    · rw [e₁,e₂,f.right _ hf,g.right _ hg,hb]

end BoundaryEstimate.Collars


namespace BoundaryEstimate.Collars
open Filter Topology Metric Directions
variable {X : Type} [MetricSpace X]

structure Half (p : X) (b d : ℝ) (F : ℝ × ℝ → X) : Prop where
  cont : ContinuousOn F (Icc 0 d ×ˢ Icc 0 b)
  rad : ∀ r ∈ Icc 0 d, ∀ t ∈ Icc 0 b, dist p (F (r,t)) = r
  inj : ∀ r ∈ Ioc 0 d, InjOn (fun t => F (r,t)) (Icc 0 b)

structure Disc (p : X) (b d : ℝ) (F G : ℝ × ℝ → X) : Prop where
  width : 0 < b
  pos : 0 < d
  top : Half p b d F
  bot : Half p b d G
  cross : ∀ r ∈ Ioc 0 d, ∀ t ∈ Icc 0 b, ∀ z ∈ Icc 0 b, F (r,t) = G (r,z) ↔ Meets b t z
  covers : ∀ x : X, dist p x ≤ d → ∃ t ∈ Icc 0 b,
    F (dist p x,t) = x ∨ G (dist p x,t) = x

end BoundaryEstimate.Collars

namespace BoundaryEstimate.Directions
open Filter Topology Real Metric Coordinates Sector Globalization Collars
variable {X L : Type} [MetricSpace X] [MetricSpace L] [CompactSpace X] [CompactSpace L]
  {k : ℝ} {U : Set X} {p : X} {hg : geodesicSpace X} {a b : L} {S T : Set L}

omit [CompactSpace X] [CompactSpace L] in
theorem Polar.base_eq (P : Polar k hg p L) {x y : P.Space} (hx : 0 < P.level x)
    (hy : 0 < P.level y) : P.base x = P.base y ↔ x = y :=
  ⟨fun he => (P.lift_base hx).symm.trans ((congrArg P.lift he).trans (P.lift_base hy)),
    congrArg P.base⟩

omit [CompactSpace X] [CompactSpace L] in
theorem Polar.half (P : Polar k hg p L) {b d s : ℝ} {F : ℝ × ℝ → P.Space}
    {α : ℝ → P.Space} {σ : P.Space → ℝ → P.Space}
    (h : Band P.level σ α 0 b d F) (hs : s ≤ d) : Half p b s (P.base ∘ F) := by
  have hm : Icc 0 s ⊆ Icc 0 d := Icc_subset_Icc_right hs
  refine ⟨P.base_cont.comp_continuousOn (h.cont.mono (prod_mono hm Subset.rfl)),
    fun r hr t ht => h.rad r (hm hr) t ht,?_⟩
  intro r hr t ht z hz he
  have h₁ := hm (Ioc_subset_Icc_self hr)
  exact h.inj _ h₁ ht hz ((P.base_eq (x := F (r,t)) (y := F (r,z))
    (by rw [h.rad _ h₁ _ ht];exact hr.1) (by rw [h.rad _ h₁ _ hz];exact hr.1)).mp he)

theorem Loop.disc (h : Loop a b S T) (P : Polar k hg p L) (D : LocalData k hg p U) :
    ∃ s F G, Disc p (dist a b) s F G := by
  let _ := P.compact D
  have hr (y) (hy : P.level y = 0) : Regular P.level y := by
    obtain ⟨u,rfl⟩ := P.zero_level hy
    exact h.regular P D u
  obtain ⟨σ,hσ⟩ := sections _ P.level_cont hr
  obtain ⟨f,hf,hfi,hf₀,hf₁,fh,ef⟩ := h.first.param
  obtain ⟨g,hg',hgi,hg₀,hg₁,gh,eg⟩ := h.second.param
  let l := dist a b
  obtain ⟨d,F,hF⟩ := build P.level_cont hr hσ h.pos
    (P.rim_cont.comp_continuousOn hf) (P.rim_inj.comp_injOn hfi) (fun _ _ => P.level_rim _)
  obtain ⟨e,G,hG⟩ := build P.level_cont hr hσ h.pos
    (P.rim_cont.comp_continuousOn hg') (P.rim_inj.comp_injOn hgi) (fun _ _ => P.level_rim _)
  have he₀ : (P.rim ∘ f) 0 = (P.rim ∘ g) 0 := by simp [hf₀,hg₀]
  have he₁ : (P.rim ∘ f) l = (P.rim ∘ g) l := by simp [l,hf₁,hg₁]
  have hm (t) (ht : t ∈ Icc 0 l) (z) (hz : z ∈ Icc 0 l)
      (he : (P.rim ∘ f) t = (P.rim ∘ g) z) : Meets l t z := by
    have hh := h.cross _ (fh _ ht).1 _ (gh _ hz).1
    have he' : f t = g z := P.rim_inj he
    have ht' : t = z := (fh _ ht).2.symm.trans ((congrArg (dist a) he').trans (gh _ hz).2)
    rw [(fh _ ht).2,(gh _ hz).2,he',dist_self] at hh
    unfold Meets l
    rcases le_total (t+z) (2*dist a b-(t+z)) with hl | hl
    · rw [min_eq_left hl] at hh
      left;constructor <;> linarith
    · rw [min_eq_right hl] at hh
      right;constructor <;> linarith
  have hc (y) (hy : P.level y = 0) :
      ∃ t ∈ Icc 0 l, (P.rim ∘ f) t = y ∨ (P.rim ∘ g) t = y := by
    obtain ⟨u,rfl⟩ := P.zero_level hy
    refine ⟨dist a u,⟨dist_nonneg,h.maximal _ _⟩,?_⟩
    exact (h.covers u).imp (fun hu => congrArg P.rim (ef _ hu)) (fun hu => congrArg P.rim (eg _ hu))
  obtain ⟨hcover,hpair⟩ := hF.pair hG h.pos P.level_cont hr he₀ he₁ hm hc
  let V := {y | 0 < P.level y → Covered P.level F G l y}
  have hv := P.near_zero D isClosed_univ (isOpen_interior (s := V)) (fun u _ =>
    mem_interior_iff_mem_nhds.mpr (hcover _ (P.level_rim u)))
  obtain ⟨s,hs,hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((ev_range hF.pos).and (ev_range hG.pos)).and
      (hpair.and (mem_nhdsWithin_of_mem_nhds hv)))
  have hde := (hs' (show s/2 ∈ Ioo 0 s from ⟨half_pos hs,half_lt_self hs⟩)).1
  have hpos {r} (hr : r ∈ Ioc 0 (s/2)) : r ∈ Ioo 0 s :=
    ⟨hr.1,hr.2.trans_lt (half_lt_self hs)⟩
  refine ⟨s/2,_,_,h.pos,half_pos hs,P.half hF hde.1.2,P.half hG hde.2.2,?_,?_⟩
  · intro r hr t ht z hz
    obtain ⟨⟨hrF,hrG⟩,h',_⟩ := hs' (hpos hr)
    exact (P.base_eq (x := F (r,t)) (y := G (r,z)) (by rw [hF.rad _ hrF _ ht];exact hr.1)
      (by rw [hG.rad _ hrG _ hz];exact hr.1)).trans (h' _ ht _ hz)
  · intro x hx
    rcases eq_or_ne p x with h₀ | hn
    · subst x
      have hl := left_mem_Icc.mpr h.pos.le
      refine ⟨0,hl,Or.inl ?_⟩
      rw [dist_self]
      exact (dist_eq_zero.mp (hF.rad 0 ⟨le_rfl,hF.pos.le⟩ 0 hl)).symm
    have h' := (hs' (hpos ⟨dist_pos.mpr hn,hx⟩)).2.2 (P.lift x) trivial (P.level_lift _)
    obtain ⟨t,ht,he⟩ := (show 0 < P.level (P.lift x) → Covered P.level F G l (P.lift x)
      from interior_subset h') (by rw [P.level_lift];exact dist_pos.mpr hn)
    rw [P.level_lift] at he
    exact ⟨t,ht,he.imp (fun e => (congrArg P.base e).trans (P.base_lift _))
      (fun e => (congrArg P.base e).trans (P.base_lift _))⟩

end BoundaryEstimate.Directions


namespace BoundaryEstimate.Collars
open Topology Metric Filter

noncomputable def tax (v : ℝ × ℝ) := |v.1| + |v.2|
noncomputable def diamond (b : ℝ) (i : Bool) (r t : ℝ) : ℝ × ℝ :=
  (r*(2*t-b),if i then r*b - |r*(2*t-b)| else -(r*b - |r*(2*t-b)|))

variable {b d r t z : ℝ} {i j : Bool}

theorem diamond_cont (b : ℝ) (i : Bool) : Continuous fun q : ℝ × ℝ => diamond b i q.1 q.2 := by
  cases i <;> simp only [diamond,Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem tax_diamond (i : Bool) (hr : 0 ≤ r) (ht : t ∈ Icc 0 b) :
    tax (diamond b i r t) = r*b := by
  have h : |r*(2*t-b)| ≤ r*b := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩) hr
  cases i <;> simp only [tax,diamond,Bool.false_eq_true,if_false,if_true,abs_neg,
    abs_of_nonneg (sub_nonneg.mpr h)] <;> ring

theorem diamond_zero (i : Bool) (b t : ℝ) : diamond b i 0 t = 0 := by simp [diamond]

theorem diamond_eq (hb : 0 < b) (hr : 0 < r) :
    diamond b i r t = diamond b j r z ↔ t = z ∧ (i = j ∨ t = 0 ∨ t = b) := by
  constructor
  · intro he
    have h₁ : r*(2*t-b) = r*(2*z-b) := congrArg Prod.fst he
    have h₂ : t = z := by linarith [mul_left_cancel₀ hr.ne' h₁]
    subst z
    refine ⟨rfl,?_⟩
    by_cases h : i = j
    · exact Or.inl h
    right
    have h₃ := congrArg Prod.snd he
    have hh : |r*(2*t-b)| = r*b := by
      rw [abs_mul]
      cases i <;> cases j <;> simp [diamond] at h h₃ <;> linarith
    rw [abs_mul,abs_of_pos hr] at hh
    have h₄ := mul_left_cancel₀ hr.ne' hh
    rcases le_total 0 (2*t-b) with h₅ | h₅
    · rw [abs_of_nonneg h₅] at h₄;right;linarith
    · rw [abs_of_nonpos h₅] at h₄;left;linarith
  · rintro ⟨ht,he⟩
    subst z
    rcases he with h | h | h
    · rw [h]
    · rw [h]
      simp [diamond,abs_mul,abs_of_pos hr,abs_of_pos hb]
    · rw [h]
      have hb' : 0 ≤ b := by linarith
      simp [diamond,show 2*b-b = b by ring,abs_mul,abs_of_pos hr,abs_of_nonneg hb']

theorem diamond_full (hb : 0 < b) (hd : 0 < d) (v : ℝ × ℝ) (hv : tax v < d*b) :
    ∃ i r t, r ∈ Icc 0 d ∧ t ∈ Icc 0 b ∧ diamond b i r t = v := by
  rcases v with ⟨x,y⟩
  change |x| + |y| < d*b at hv
  let r := (|x| + |y|)/b
  have he : r*b = |x| + |y| := div_mul_cancel₀ _ hb.ne'
  have hr : r < d := (div_lt_iff₀ hb).mpr hv
  rcases (show 0 ≤ r by unfold r;positivity).eq_or_lt with h | h
  · rw [← h,zero_mul] at he
    have hx : x = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x,abs_nonneg y])
    have hy : y = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x,abs_nonneg y])
    exact ⟨true,0,0,⟨le_rfl,hd.le⟩,⟨le_rfl,hb.le⟩,by rw [hx,hy,diamond_zero];rfl⟩
  let t := (x/r+b)/2
  have ht : r*(2*t-b) = x := by unfold t;field_simp;ring
  have h₁ : t ∈ Icc 0 b := by
    have h₂ : -b ≤ x/r := (le_div_iff₀ h).mpr (by linarith [neg_le_abs x,abs_nonneg y])
    have h₃ : x/r ≤ b := (div_le_iff₀ h).mpr (by linarith [le_abs_self x,abs_nonneg y])
    unfold t
    constructor <;> linarith
  rcases le_total 0 y with hy | hy
  · exact ⟨true,r,t,⟨h.le,hr.le⟩,h₁,by simp [diamond,ht,he,abs_of_nonneg hy]⟩
  · exact ⟨false,r,t,⟨h.le,hr.le⟩,h₁,by simp [diamond,ht,he,abs_of_nonpos hy]⟩

end BoundaryEstimate.Collars


namespace BoundaryEstimate.Collars
open Topology Metric Filter
variable {X : Type} [MetricSpace X] {b d : ℝ} {F G : ℝ × ℝ → X} {p : X}

def branch (F G : ℝ × ℝ → X) (i : Bool) := if i then F else G

theorem Disc.part (h : Disc p b d F G) (i : Bool) : Half p b d (branch F G i) := by
  cases i
  · exact h.bot
  · exact h.top

theorem Disc.eq (h : Disc p b d F G) (i j : Bool) {r t z : ℝ}
    (hr : r ∈ Icc 0 d) (ht : t ∈ Icc 0 b) (hz : z ∈ Icc 0 b) :
    branch F G i (r,t) = branch F G j (r,z) ↔ diamond b i r t = diamond b j r z := by
  rcases hr.1.eq_or_lt with e | he
  · subst r
    rw [← dist_eq_zero.mp ((h.part i).rad _ hr _ ht),← dist_eq_zero.mp ((h.part j).rad _ hr _ hz),
      diamond_zero,diamond_zero]
    simp
  rw [diamond_eq h.width he]
  have hr' : r ∈ Ioc 0 d := ⟨he,hr.2⟩
  by_cases h' : i = j
  · subst j
    simp only [eq_self,true_or,and_true]
    exact ⟨(h.part i).inj _ hr' ht hz,fun e => by rw [e]⟩
  have hh : branch F G i (r,t) = branch F G j (r,z) ↔ Meets b t z := by
    cases i <;> cases j
    · exact (h' rfl).elim
    · change G (r,t) = F (r,z) ↔ _
      rw [eq_comm,h.cross _ hr' _ hz _ ht]
      unfold Meets
      exact or_congr and_comm and_comm
    · exact h.cross _ hr' _ ht _ hz
    · exact (h' rfl).elim
  rw [hh]
  unfold Meets
  constructor
  · rintro (⟨ht',hz'⟩ | ⟨ht',hz'⟩)
    · exact ⟨ht'.trans hz'.symm,Or.inr (Or.inl ht')⟩
    · exact ⟨ht'.trans hz'.symm,Or.inr (Or.inr ht')⟩
  · rintro ⟨rfl,hij | hh' | hh'⟩
    · exact (h' hij).elim
    · exact Or.inl ⟨hh',hh'⟩
    · exact Or.inr ⟨hh',hh'⟩

noncomputable def pairs (F G : ℝ × ℝ → X) (b d : ℝ) : Set (X × (ℝ × ℝ)) :=
  ⋃ i : Bool, (fun q : ℝ × ℝ => (branch F G i q,diamond b i q.1 q.2)) '' (Icc 0 d ×ˢ Icc 0 b)

theorem Disc.compact (h : Disc p b d F G) : IsCompact (pairs F G b d) := by
  apply isCompact_iUnion
  intro i
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    ((h.part i).cont.prodMk (diamond_cont b i).continuousOn)

theorem Disc.metric (h : Disc p b d F G) (v : pairs F G b d) :
    tax v.val.2 = dist p v.val.1 * b := by
  obtain ⟨⟨x,y⟩,hv⟩ := v
  obtain ⟨i,⟨r,t⟩,⟨hr,ht⟩,eq⟩ := mem_iUnion.mp hv
  change (branch F G i (r,t),diamond b i r t) = (x,y) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  change tax (diamond b i r t) = dist p (branch F G i (r,t)) * b
  rw [tax_diamond _ hr.1 ht,(h.part i).rad _ hr _ ht]

theorem Disc.graph (h : Disc p b d F G) (v w : pairs F G b d) :
    v.val.1 = w.val.1 ↔ v.val.2 = w.val.2 := by
  have h₀ : dist p v.val.1 = dist p w.val.1 ↔ tax v.val.2 = tax w.val.2 := by
    rw [h.metric v,h.metric w,mul_left_inj' h.width.ne']
  by_cases he : dist p v.val.1 = dist p w.val.1
  · obtain ⟨_,hv⟩ := v
    obtain ⟨_,hw⟩ := w
    obtain ⟨i,⟨r,t⟩,⟨hr,ht⟩,rfl⟩ := mem_iUnion.mp hv
    obtain ⟨j,⟨s,z⟩,⟨hs,hz⟩,rfl⟩ := mem_iUnion.mp hw
    change dist p (branch F G i (r,t)) = dist p (branch F G j (s,z)) at he
    rw [(h.part i).rad _ hr _ ht,(h.part j).rad _ hs _ hz] at he
    change r = s at he
    subst s
    exact h.eq i j hr ht hz
  · exact ⟨fun e => (he (congrArg (dist p) e)).elim,fun e => (he (h₀.mpr (congrArg tax e))).elim⟩

theorem Disc.plane (h : Disc p b d F G) : p ∉ surfaceBoundary X := by
  let K := pairs F G b d
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp h.compact
  let f : K → X := fun q => q.val.1
  let g : K → ℝ × ℝ := fun q => q.val.2
  have hf : IsEmbedding f := (Continuous.isClosedEmbedding continuous_subtype_val.fst
    (show Function.Injective f from fun v w e => Subtype.ext (Prod.ext e ((h.graph v w).mp e)))).isEmbedding
  have hg : IsEmbedding g := (Continuous.isClosedEmbedding continuous_subtype_val.snd
    (show Function.Injective g from fun v w e => Subtype.ext (Prod.ext ((h.graph v w).mpr e) e))).isEmbedding
  let M := {z : K | dist p (f z) < d}
  let l : M → X := f ∘ Subtype.val
  let u : M → ℝ × ℝ := g ∘ Subtype.val
  have he₁ : range l = ball p d := by
    ext x
    rw [mem_ball,dist_comm]
    constructor
    · rintro ⟨q,rfl⟩
      exact q.property
    intro hx
    obtain ⟨t,ht,he⟩ := h.covers x hx.le
    obtain ⟨i,hi⟩ : ∃ i, branch F G i (dist p x,t) = x :=
      he.elim (fun e => ⟨true,e⟩) (fun e => ⟨false,e⟩)
    have hm : (x,diamond b i (dist p x) t) ∈ K := mem_iUnion.mpr
      ⟨i,(dist p x,t),⟨⟨dist_nonneg,hx.le⟩,ht⟩,Prod.ext hi rfl⟩
    exact ⟨⟨⟨_,hm⟩,hx⟩,rfl⟩
  have he₂ : range u = {y | tax y < d*b} := by
    ext y
    constructor
    · rintro ⟨q,rfl⟩
      change tax q.val.val.2 < d*b
      rw [h.metric q.val]
      exact mul_lt_mul_of_pos_right q.property h.width
    intro hy
    obtain ⟨i,r,t,hr,ht,he⟩ := diamond_full h.width h.pos y hy
    have hm : (branch F G i (r,t),y) ∈ K := mem_iUnion.mpr
      ⟨i,(r,t),⟨hr,ht⟩,Prod.ext rfl he⟩
    let v : K := ⟨_,hm⟩
    have h₀ : tax v.val.2 < d*b := hy
    rw [h.metric v] at h₀
    exact ⟨⟨v,(mul_lt_mul_iff_left₀ h.width).mp h₀⟩,rfl⟩
  have hl : IsEmbedding l := hf.comp IsEmbedding.subtypeVal
  have hu : IsEmbedding u := hg.comp IsEmbedding.subtypeVal
  intro hp
  refine hp ⟨range l,range u,by rw [he₁];exact isOpen_ball,
    by rw [he₁];exact mem_ball_self h.pos,?_,⟨hl.toHomeomorph.symm.trans hu.toHomeomorph⟩⟩
  rw [he₂]
  exact isOpen_lt (by unfold tax;fun_prop) continuous_const

end BoundaryEstimate.Collars


open BoundaryEstimate BoundaryEstimate.Directions BoundaryEstimate.Globalization
  BoundaryEstimate.Coordinates in
theorem OMA.solution : type_of% @OMA.S_mo_280110.main := by
  apply Sector.of_interval_links
  intro κ X m c hg hl hd p hp
  obtain ⟨U,hu,ho,ht⟩ := triple_nhds hl p
  have D : LocalData (model κ) hg p U := ⟨hu,ho,ht,model_pos κ,comparison hg hl,hd⟩
  obtain ⟨L,ml,cl,⟨P⟩⟩ := polar_exists hg hl hd p
  let _ : Nonempty L := ⟨P.dir p⟩
  obtain ⟨a,b,_,h | ⟨S,T,h⟩⟩ := (P.track hu ho ht hd).cases
  · exact h.link P D hl
  · obtain ⟨r,F,G,h'⟩ := h.disc P D
    exact (h'.plane hp).elim

