import OMAStatements.S_mo_485585
import Mathlib

-- Credit: @Qwert-ly

/-!
# Failure of eventual heat-mass monotonicity

We use one cylinder with metric a(x) times the flat metric. The function a is
the coefficient defined below. At arbitrarily large radii the same pole has
a gain of more than 1/20 between times t and 1000000 * t.

The proof first reduces the gain to two bounds on exponential time averages.
It then constructs a heat kernel for every pole by finite-dimensional spectral
approximation and Fourier summation. The last sections construct the metric,
identify its Hausdorff measure in coordinates and verify the weak formulation.
-/

noncomputable section

namespace CylinderRebound

open Real Filter Set MeasureTheory
open scoped ContDiff Topology

def Q : ℝ := 10000000000000000
def scale (n : ℕ) := Q ^ n

lemma big : 1 < Q := by norm_num [Q]
lemma scale_one (n : ℕ) : 1 ≤ scale n := one_le_pow₀ big.le
lemma sp (n : ℕ) : 0 < scale n := zero_lt_one.trans_le (scale_one n)

lemma apart {j n : ℕ} (h : j < n) : scale j * Q ≤ scale n := by
  unfold scale
  rw [← pow_succ]
  exact pow_le_pow_right₀ big.le h

def rise (x : ℝ) := smoothTransition (1000000000000000000 * x)

lemma rise0 {x : ℝ} (h : x ≤ 0) : rise x = 0 :=
  smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h)

lemma rise1 {x : ℝ} (h : 1 / 1000000000000000000 ≤ x) : rise x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

def bumpPrim (x : ℝ) :=
  10000000000000 * (rise (x + 1/2) - 1) + 10000000 * rise (x - 2)

lemma bpSmooth : ContDiff ℝ ∞ bumpPrim := by
  unfold bumpPrim rise
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  fun_prop

lemma bpMono : Monotone bumpPrim := by
  have hm : Monotone rise := fun _ _ h =>
    smoothTransition.monotone (mul_le_mul_of_nonneg_left h (by norm_num))
  intro x y h
  unfold bumpPrim
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub
    (hm (add_le_add h le_rfl)) le_rfl) (by norm_num))
    (mul_le_mul_of_nonneg_left (hm (sub_le_sub h le_rfl)) (by norm_num))

lemma bpLeft {x : ℝ} (h : x ≤ -1/2) : bumpPrim x = -10000000000000 := by
  rw [bumpPrim, rise0 (by linarith), rise0 (by linarith)]
  norm_num

lemma bpMid {x : ℝ} (h : -1/2 + 1/1000000000000000000 ≤ x) (h' : x ≤ 2) :
    bumpPrim x = 0 := by
  rw [bumpPrim, rise1 (by linarith), rise0 (by linarith)]
  norm_num

lemma bpRight {x : ℝ} (h : 21/10 ≤ x) : bumpPrim x = 10000000 := by
  rw [bumpPrim, rise1 (by linarith), rise1 (by linarith)]
  norm_num

def primitive (x : ℝ) := x + ∑' j, scale j * bumpPrim (x / scale j)
def coeff := deriv primitive
def old (n : ℕ) := ∑ j ∈ Finset.range n, scale j

lemma oldBounds (n : ℕ) : 0 ≤ old n ∧ old n * (Q - 1) ≤ scale n := by
  constructor
  · exact Finset.sum_nonneg fun j _ => (sp j).le
  · unfold old scale
    rw [geom_sum_mul]
    linarith

lemma trunc {x : ℝ} {n : ℕ} (h : |x| < scale n * Q / 4) :
    primitive x = x + ((∑ j ∈ Finset.range n, scale j * bumpPrim (x / scale j)) +
      scale n * bumpPrim (x / scale n)) := by
  unfold primitive
  rw [tsum_eq_sum (s := Finset.range (n+1)), Finset.sum_range_succ]
  intro j hj
  have ha := apart (show n < j by simpa using hj)
  have hx : |x / scale j| < 1/4 := by
    rw [abs_div, abs_of_pos (sp j), div_lt_iff₀ (sp j)]
    linarith
  obtain ⟨hl, hr⟩ := abs_lt.mp hx
  rw [bpMid (by linarith) (by linarith), mul_zero]

lemma localForm {x : ℝ} {n : ℕ} {c : ℝ} (h : |x| < scale n * Q / 4)
    (hs : ∀ j < n, bumpPrim (x / scale j) = c) :
    primitive x = x + (old n * c + scale n * bumpPrim (x / scale n)) := by
  rw [trunc h, old, Finset.sum_mul]
  congr 2
  exact Finset.sum_congr rfl fun j hj => by rw [hs j (Finset.mem_range.mp hj)]

lemma cover (x : ℝ) : ∃ n : ℕ, ∃ c : ℝ, |x| < scale n * Q / 4 ∧ primitive =ᶠ[𝓝 x]
    fun y => y + (old n * c + scale n * bumpPrim (y / scale n)) := by
  have ex : ∃ n : ℕ, |x| < scale n * Q / 4 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x| big
    refine ⟨n, hn.trans ?_⟩
    change scale n < _
    have hp := sp n
    unfold Q
    linarith
  let n := Nat.find ex
  have hu : |x| < scale n * Q / 4 := Nat.find_spec ex
  have hu' : ∀ᶠ y in 𝓝 x, |y| < scale n * Q / 4 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds hu)
  have hlo : ∀ j < n, 3 * scale j < |x| := by
    intro j hj
    have hb : scale j * Q / 4 ≤ |x| := le_of_not_gt (Nat.find_min ex hj)
    unfold Q at hb
    linarith [sp j]
  have hev : ∀ᶠ y in 𝓝 x, ∀ j < n, 3 * scale j < |y| := by
    apply (eventually_all_finite (finite_Iio n) (p := fun j (y : ℝ) => 3 * scale j < |y|)).mpr
    exact fun j hj => continuous_abs.continuousAt.eventually (lt_mem_nhds (hlo j hj))
  rcases lt_trichotomy x 0 with hx | hx | hx
  · refine ⟨n, -10000000000000, hu, ?_⟩
    filter_upwards [hu', hev, gt_mem_nhds hx] with y hy hb hy'
    apply localForm hy
    intro j hj
    have hh := hb j hj
    rw [abs_of_neg hy'] at hh
    exact bpLeft ((div_le_iff₀ (sp j)).mpr (by linarith [sp j]))
  · refine ⟨n, 0, hu, ?_⟩
    filter_upwards [hu'] with y hy
    apply localForm hy
    intro j hj
    have hh := hlo j hj
    rw [hx, abs_zero] at hh
    linarith [sp j]
  · refine ⟨n, 10000000, hu, ?_⟩
    filter_upwards [hu', hev, lt_mem_nhds hx] with y hy hb hy'
    apply localForm hy
    intro j hj
    have hh := hb j hj
    rw [abs_of_pos hy'] at hh
    exact bpRight ((le_div_iff₀ (sp j)).mpr (by linarith [sp j]))

def model (x : ℝ) := 1 + deriv bumpPrim x

lemma modelSmooth : ContDiff ℝ ∞ model :=
  contDiff_const.add (contDiff_infty_iff_deriv.mp bpSmooth).2

lemma oneChart (n : ℕ) (c x : ℝ) :
    HasDerivAt (fun y => y + (old n * c + scale n * bumpPrim (y / scale n)))
      (model ((scale n)⁻¹ * x)) x := by
  have h := ((contDiff_infty_iff_deriv.mp bpSmooth).1 (x / scale n)).hasDerivAt
  have d := h.comp_of_eq x ((hasDerivAt_id' x).div_const (scale n)) rfl
  have e := (hasDerivAt_id' x).add ((d.const_mul (scale n)).const_add (old n * c))
  rw [show model ((scale n)⁻¹ * x) = 1 + scale n *
      (deriv bumpPrim (x / scale n) * (1 / scale n)) by
    unfold model
    rw [mul_comm (scale n)⁻¹, ← div_eq_mul_inv]
    have := sp n
    field_simp]
  exact e

lemma coeffLocal (x : ℝ) : ∃ n : ℕ, |(scale n)⁻¹ * x| ≤ Q ∧
    coeff =ᶠ[𝓝 x] fun y => model ((scale n)⁻¹ * y) := by
  obtain ⟨n, c, hx, he⟩ := cover x
  refine ⟨n, ?_, ?_⟩
  · rw [mul_comm, ← div_eq_mul_inv, abs_div, abs_of_pos (sp n), div_le_iff₀ (sp n)]
    nlinarith [abs_nonneg x]
  · exact he.deriv.trans (Eventually.of_forall fun y => (oneChart n c y).deriv)

lemma coeffSmooth : ContDiff ℝ ∞ coeff := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨n, _, he⟩ := coeffLocal x
  apply ContDiffAt.congr_of_eventuallyEq _ he
  exact modelSmooth.contDiffAt.comp x (contDiffAt_const.mul contDiffAt_id)

lemma coeffLower (x : ℝ) : 1 ≤ coeff x := by
  obtain ⟨n, _, he⟩ := coeffLocal x
  rw [he.eq_of_nhds, model]
  exact le_add_of_nonneg_right bpMono.deriv_nonneg

lemma coeffBound (k : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedDeriv k coeff x‖ ≤ C := by
  have h : ContDiff ℝ k model := modelSmooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -Q) (b := Q)).exists_bound_of_continuousOn
    (h.continuous_iteratedDeriv' k).continuousOn
  refine ⟨C, fun x => ?_⟩
  obtain ⟨n, hn, he⟩ := coeffLocal x
  rw [he.iteratedDeriv_eq k, iteratedDeriv_comp_const_mul h, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hC _ (abs_le.mp hn))
  rw [norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sp n))]
  exact pow_le_one₀ (inv_pos.mpr (sp n)).le (inv_le_one_of_one_le₀ (scale_one n))

lemma primDeriv (x : ℝ) : HasDerivAt primitive (coeff x) x := by
  obtain ⟨n, c, _, he⟩ := cover x
  exact ((oneChart n c x).congr_of_eventuallyEq he).differentiableAt.hasDerivAt

def A (n : ℕ) (z : ℝ) := primitive (scale n * z) / scale n

lemma dA (n : ℕ) (z : ℝ) : HasDerivAt (A n) (coeff (scale n * z)) z := by
  have h := (primDeriv (scale n * z)).comp_of_eq z
    ((hasDerivAt_id' z).const_mul (scale n)) rfl
  have hd := h.div_const (scale n)
  rw [mul_one, mul_div_cancel_right₀ _ (sp n).ne'] at hd
  exact hd

lemma value (n : ℕ) {z c : ℝ} (hz : |z| ≤ 100)
    (hs : ∀ j < n, bumpPrim (scale n * z / scale j) = c) :
    A n z = z + old n / scale n * c + bumpPrim z := by
  have hu : |scale n * z| < scale n * Q / 4 := by
    rw [abs_mul, abs_of_pos (sp n)]
    unfold Q
    linarith [mul_le_mul_of_nonneg_left hz (sp n).le, sp n]
  rw [A, localForm hu hs, mul_div_cancel_left₀ _ (sp n).ne']
  have := sp n
  field_simp
  ring

lemma leftValue (n : ℕ) {z : ℝ} (hl : -100 ≤ z) (hr : z ≤ -2/5) :
    A n z = z + old n / scale n * (-10000000000000) + bumpPrim z := by
  apply value n (abs_le.mpr ⟨hl, by linarith⟩)
  intro j hj
  apply bpLeft
  rw [div_le_iff₀ (sp j)]
  have h := apart hj
  unfold Q at h
  linarith [mul_le_mul_of_nonneg_left hr (sp n).le, sp j]

lemma rightValue (n : ℕ) {z : ℝ} (hl : 19/10 ≤ z) (hr : z ≤ 100) :
    A n z = z + old n / scale n * 10000000 + bumpPrim z := by
  apply value n (abs_le.mpr ⟨by linarith, hr⟩)
  intro j hj
  apply bpRight
  rw [le_div_iff₀ (sp j)]
  have h := apart hj
  unfold Q at h
  linarith [mul_le_mul_of_nonneg_left hl (sp n).le, sp j]

lemma oldSmall (n : ℕ) : old n / scale n ≤ 1 / 9000000000000000 := by
  rw [div_le_iff₀ (sp n)]
  obtain ⟨h, h'⟩ := oldBounds n
  unfold Q at h'
  linarith

lemma leftVol (n : ℕ) : 10000000000000 ≤ A n (-2/5) - A n (-3/5) := by
  rw [leftValue n (by norm_num) (by norm_num), leftValue n (by norm_num) (by norm_num),
    bpMid (by norm_num) (by norm_num), bpLeft (by norm_num)]
  linarith

lemma rightVol (n : ℕ) : A n (21/10) - A n (19/10) = 10000000 + 1/5 := by
  rw [rightValue n (by norm_num) (by norm_num), rightValue n (by norm_num) (by norm_num),
    bpRight (by norm_num), bpMid (by norm_num) (by norm_num)]
  ring

lemma background (n : ℕ) :
    (A n (-3/5) - A n (-100)) + (A n (19/10) - A n (-2/5)) +
    (A n 100 - A n (21/10)) ≤ 201 := by
  have h₁ := leftValue n (z := -2/5) (by norm_num) (by norm_num)
  rw [bpMid (by norm_num) (by norm_num)] at h₁
  rw [h₁, leftValue n (by norm_num) (by norm_num), leftValue n (by norm_num) (by norm_num),
    rightValue n (by norm_num) (by norm_num), rightValue n (by norm_num) (by norm_num),
    rightValue n (by norm_num) (by norm_num), bpLeft (by norm_num), bpLeft (by norm_num),
    bpMid (by norm_num) (by norm_num), bpRight (by norm_num), bpRight (by norm_num)]
  linarith [oldSmall n]

lemma primZero : primitive 0 = 0 := by
  simp [primitive, bpMid (x := 0) (by norm_num) (by norm_num)]

lemma coeffZero : coeff 0 = 1 := by
  have h : primitive =ᶠ[𝓝 0] id := by
    filter_upwards [Ioo_mem_nhds (show (-1:ℝ)/4 < 0 by norm_num)
      (show (0:ℝ) < 1/4 by norm_num)] with y hy
    have ht : |y| < scale 0 * Q / 4 := by
      rw [abs_lt]
      norm_num [scale, Q]
      constructor <;> linarith [hy.1, hy.2]
    rw [trunc ht]
    simp [scale, bpMid (x := y) (by linarith [hy.1]) (by linarith [hy.2])]
  exact h.deriv_eq.trans (deriv_id _)

def speed (n : ℕ) (z : ℝ) := √(coeff (scale n * z))

lemma coeffCont (n : ℕ) : Continuous fun z => coeff (scale n * z) :=
  coeffSmooth.continuous.comp (continuous_const.mul continuous_id)

lemma speedInt (n : ℕ) (x y : ℝ) : IntervalIntegrable (speed n) volume x y :=
  (coeffCont n).sqrt.intervalIntegrable x y

lemma lengthBound (n : ℕ) {x y c : ℝ} (h : x ≤ y) (hc : 0 < c) :
    (∫ z in x..y, speed n z) ≤ c/2 * (y - x) + (1/(2*c)) * (A n y - A n x) := by
  have hi := (coeffCont n).intervalIntegrable x y (μ := volume)
  have hg : IntervalIntegrable (fun z => 1/(2*c) * coeff (scale n * z)) volume x y :=
    (continuous_const (y := 1/(2*c)) |>.mul (coeffCont n)).intervalIntegrable
    x y (μ := volume)
  have hf := (continuous_const (y := c/2)).intervalIntegrable x y (μ := volume)
  have hm := intervalIntegral.integral_mono_on h (speedInt n x y) (hf.add hg)
    (by
      intro z _
      change speed n z ≤ c/2 + (1/(2*c)) * coeff (scale n * z)
      have hs : speed n z ^ 2 = coeff (scale n * z) :=
        sq_sqrt (zero_le_one.trans (coeffLower _))
      field_simp
      nlinarith [sq_nonneg (speed n z - c)])

  rw [intervalIntegral.integral_add hf hg, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => dA n t) hi, smul_eq_mul, mul_comm (y - x)] at hm
  exact hm

lemma axialCost (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-3/5 : ℝ) (-2/5)) :
    (∫ z in x..0, speed n z) < 65/100 := by
  let a : ℝ := -1/2
  let b : ℝ := -1/2 + 1/1000000000000000000
  have h₁ := lengthBound n (x := -3/5) (y := a) (c := 1) (by norm_num [a]) one_pos
  have h₂ := lengthBound n (x := a) (y := b) (c := 3000000000000000)
    (by norm_num [a,b]) (by norm_num)
  have h₃ := lengthBound n (x := b) (y := 0) (c := 1) (by norm_num [b]) one_pos
  have ea := leftValue n (z := a) (by norm_num [a]) (by norm_num [a])
  have eb := leftValue n (z := b) (by norm_num [b]) (by norm_num [b])
  have ec := leftValue n (z := -3/5) (by norm_num) (by norm_num)
  rw [bpLeft (by norm_num [a])] at ea
  rw [bpMid (by norm_num [b]) (by norm_num [b])] at eb
  rw [bpLeft (by norm_num)] at ec
  have ez : A n 0 = 0 := by simp [A, primZero]
  refine lt_of_le_of_lt (intervalIntegral.integral_mono_interval hx.1
    (show x ≤ 0 by linarith [hx.2]) le_rfl (Eventually.of_forall fun _ => sqrt_nonneg _)
    (speedInt n _ _)) ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (speedInt n (-3/5) a)
    (speedInt n a 0), ← intervalIntegral.integral_add_adjacent_intervals
      (speedInt n a b) (speedInt n b 0)]
  unfold a b at *
  linarith only [h₁, h₂, h₃, ea, eb, ec, ez, oldSmall n]

end CylinderRebound

/-!
Quantitative part of the cylinder counterexample.
Coordinates are rescaled by the ball radius. F is the cumulative distribution
of the axial coordinate at an exponential time of scaled mean T. The potential
u has a derivative jump of minus one at the pole. A is a primitive of the
rescaled conformal factor a. B is the exponential average of ball mass.
-/

namespace CylinderRebound

open MeasureTheory Set

structure Profile (T B : ℝ) where
  a : ℝ → ℝ
  A : ℝ → ℝ
  F : ℝ → ℝ
  u : ℝ → ℝ
  pos : ∀ x, 0 < a x
  prim : ∀ x, HasDerivAt A (a x) x
  lo : ∀ x, 0 ≤ F x
  hi : ∀ x, F x ≤ 1
  mono : Monotone F
  density : ∀ x, HasDerivAt (fun z => T * F z) (a x * u x) x
  nonneg : ∀ x, 0 ≤ u x
  cont : Continuous u
  negSide : ∀ x, x < 0 → HasDerivAt u (F x) x
  posSide : ∀ x, 0 < x → HasDerivAt u (F x - 1) x
  leftVol : 10000000000000 ≤ A (-2/5) - A (-3/5)
  rightVol : 10000000 ≤ A (21/10) - A (19/10)
  rightCap : A (21/10) - A (19/10) ≤ 20000000
  background : (A (-3/5) - A (-100)) + (A (19/10) - A (-2/5)) +
    (A 100 - A (21/10)) ≤ 201
  inside : F (-2/5) - F (-3/5) ≤ B
  outside : B ≤ 1 - (F (21/10) - F (19/10))

namespace Profile

variable {T B : ℝ} (p : Profile T B)

lemma leftSlope {x : ℝ} (hx : x < 0) :
    (-x) * p.F x ≤ p.u 0 - p.u x ∧ p.u 0 - p.u x ≤ -x := by
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope p.u p.F hx
    p.cont.continuousOn (fun z hz => p.negSide z hz.2)
  rw [eq_div_iff (sub_ne_zero.mpr hx.ne')] at he
  rw [← he, zero_sub, mul_comm (p.F z)]
  constructor
  · exact mul_le_mul_of_nonneg_left (p.mono hz.1.le) (neg_nonneg.mpr hx.le)
  · exact mul_le_of_le_one_right (neg_nonneg.mpr hx.le) (p.hi z)

lemma rightSlope {x : ℝ} (hx : 0 < x) :
    x * (1 - p.F x) ≤ p.u 0 - p.u x ∧ p.u 0 - p.u x ≤ x * (1 - p.F 0) := by
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope p.u (fun t => p.F t - 1) hx
    p.cont.continuousOn (fun z hz => p.posSide z hz.1)
  rw [eq_div_iff (sub_ne_zero.mpr hx.ne')] at he
  have he' : p.u 0 - p.u x = x * (1 - p.F z) := by linear_combination he
  rw [he']
  constructor
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (p.mono hz.2.le) 1) hx.le
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (p.mono hz.1.le) 1) hx.le

lemma maximum (x : ℝ) : p.u x ≤ p.u 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exact sub_nonneg.mp ((mul_nonneg (neg_nonneg.mpr hx.le) (p.lo x)).trans
      (p.leftSlope hx).1)
  · exact le_of_eq (congrArg p.u hx)
  · exact sub_nonneg.mp ((mul_nonneg hx.le (sub_nonneg.mpr (p.hi x))).trans
      (p.rightSlope hx).1)

lemma sample {x y : ℝ} (h : x < y) :
    ∃ z ∈ Ioo x y, T * (p.F y - p.F x) = (p.A y - p.A x) * p.u z := by
  have hc : Continuous (fun z => T * p.F z) :=
    continuous_iff_continuousAt.mpr fun z => (p.density z).continuousAt
  have ha : Continuous p.A :=
    continuous_iff_continuousAt.mpr fun z => (p.prim z).continuousAt
  obtain ⟨z, hz, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun z => T * p.F z) (fun z => p.a z * p.u z) h hc.continuousOn
    (fun z _ => p.density z) p.A p.a ha.continuousOn (fun z _ => p.prim z)
  refine ⟨z, hz, mul_right_cancel₀ (p.pos z).ne' ?_⟩
  linear_combination -he

lemma peak (ht : 0 < T) (ht' : T ≤ 10000000000) : p.u 0 ≤ 1 := by
  obtain ⟨z, ⟨hz, hz'⟩, he⟩ := p.sample (x := -3/5) (y := -2/5) (by norm_num)
  have hm : p.F (-2/5) - p.F (-3/5) ≤ 1 := by
    linarith only [p.hi (-2/5), p.lo (-3/5)]
  have hu : p.u z ≤ 1/1000 := by
    linarith only [he, mul_le_mul_of_nonneg_left hm ht.le, ht',
      mul_le_mul_of_nonneg_right p.leftVol (p.nonneg z)]
  linarith only [hu, hz, (p.leftSlope (x := z) (by linarith only [hz'])).2]

lemma intervalBound (hu : p.u 0 ≤ 1) {x y : ℝ} (h : x < y) :
    T * (p.F y - p.F x) ≤ p.A y - p.A x := by
  obtain ⟨z, _, he⟩ := p.sample h
  obtain ⟨w, _, hw⟩ := exists_hasDerivAt_eq_slope p.A p.a h
    (continuous_iff_continuousAt.mpr (fun z => (p.prim z).continuousAt)).continuousOn
    (fun z _ => p.prim z)
  rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at hw
  have ha : 0 ≤ p.A y - p.A x := by
    rw [← hw]
    exact mul_nonneg (p.pos w).le (sub_nonneg.mpr h.le)
  rw [he]
  exact mul_le_of_le_one_right ha ((p.maximum z).trans hu)

lemma concentration (ht : 10000 ≤ T) (ht' : T ≤ 10000000000) :
    959/1000 ≤ (p.F (-2/5) - p.F (-3/5)) + (p.F (21/10) - p.F (19/10)) := by
  have hu := p.peak (by linarith) ht'
  have hl := (p.leftSlope (x := -100) (by norm_num)).1
  have hr := (p.rightSlope (x := 100) (by norm_num)).1
  have gap (x y : ℝ) (h : x < y) :
      10000 * (p.F y - p.F x) ≤ p.A y - p.A x :=
    (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (p.mono h.le))).trans
      (p.intervalBound hu h)
  linarith only [hu, hl, hr, p.nonneg (-100), p.nonneg 100, p.background,
    gap (-100) (-3/5) (by norm_num), gap (-2/5) (19/10) (by norm_num),
    gap (21/10) 100 (by norm_num)]

lemma early (q : Profile 10000 B) : B < 9/10 := by
  obtain ⟨z, ⟨hz, hz'⟩, he⟩ := q.sample (x := 19/10) (y := 21/10) (by norm_num)
  have hu : q.u z ≤ 1/1000 := by
    linarith only [he, q.hi (21/10), q.lo (19/10),
      mul_le_mul_of_nonneg_right q.rightVol (q.nonneg z)]
  have h₁ := (q.leftSlope (x := -2/5) (by norm_num)).1
  have h₂ := (q.rightSlope (x := z) (by linarith only [hz])).2
  have h₃ := mul_le_mul_of_nonneg_right hz'.le (sub_nonneg.mpr (q.hi 0))
  have h₄ : q.F (-2/5) ≤ q.F 0 := q.mono (by norm_num)
  linarith only [hu, h₁, h₂, h₃, h₄, q.nonneg (-2/5), q.lo (-3/5),
    q.concentration (by norm_num) (by norm_num), q.outside]

lemma late (q : Profile 10000000000 B) : 95/100 < B := by
  have h := q.intervalBound (q.peak (by norm_num) (by norm_num))
    (x := 19/10) (y := 21/10) (by norm_num)
  linarith only [h, q.rightCap, q.concentration (by norm_num) (by norm_num), q.inside]

end Profile

noncomputable def average (f : ℝ → ℝ) (r T : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Real.exp (-s) * f (T * r ^ 2 * s)

theorem rebound (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hi : ∀ T : ℝ, 0 < T →
      IntegrableOn (fun s => Real.exp (-s) * f (T * r ^ 2 * s)) (Ioi 0))
    (early : Profile 10000 (average f r 10000))
    (late : Profile 10000000000 (average f r 10000000000)) :
    ¬ AntitoneOn f (Ioi 0) := by
  intro h
  have hle : average f r 10000000000 ≤ average f r 10000 := by
    apply setIntegral_mono_on (hi 10000000000 (by norm_num)) (hi 10000 (by norm_num))
      measurableSet_Ioi
    intro s hs
    change 0 < s at hs
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply h
    · apply Set.mem_Ioi.mpr
      positivity
    · apply Set.mem_Ioi.mpr
      positivity
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg r)) hs.le
  linarith only [hle, early.early, late.late]

end CylinderRebound

namespace CylinderRebound
open MeasureTheory Set Filter
open scoped ContDiff Topology

lemma primitiveTest {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (hz : (∫ x, g x) = 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ deriv f = g := by
  obtain ⟨l, hl⟩ := hk.isCompact.bddBelow
  obtain ⟨r, hr⟩ := hk.isCompact.bddAbove
  let f (x : ℝ) := ∫ t in (l-1)..x, g t
  have hd (x : ℝ) : HasDerivAt f (g x) x :=
    (hg.continuous.integral_hasStrictDerivAt (l-1) x).hasDerivAt
  have he : deriv f = g := funext fun x => (hd x).deriv
  refine ⟨f, contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,
    he.symm ▸ hg⟩, ?_, he⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := l-1) (b := r)) ?_
  intro x hx
  change f x ≠ 0 at hx
  constructor
  · by_contra! h
    apply hx
    have heq : EqOn g (fun _ => (0:ℝ)) (uIcc (l-1) x) := by
      rw [uIcc_of_ge h.le]
      intro t ht
      by_contra hh
      have ht' : l ≤ t := hl (subset_tsupport g hh)
      linarith [ht.2]
    unfold f
    rw [intervalIntegral.integral_congr heq]
    simp
  · by_contra! h
    apply hx
    unfold f
    rw [intervalIntegral.integral_eq_integral_of_support_subset, hz]
    intro t ht
    have hm := subset_tsupport g ht
    exact ⟨by linarith [show l ≤ t from hl hm], (hr hm).trans h.le⟩

def unitTest : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
def η : ℝ → ℝ := unitTest.normed volume
lemma smoothη : ContDiff ℝ ∞ η := unitTest.contDiff_normed
lemma compactη : HasCompactSupport η := unitTest.hasCompactSupport_normed
lemma totalη : ∫ x, η x = 1 := unitTest.integral_normed

lemma centered {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      deriv f = fun x => g x - (∫ t, g t) * η x := by
  apply primitiveTest (hg.sub (contDiff_const.mul smoothη))
  · exact hk.sub (show HasCompactSupport ((fun _ : ℝ => ∫ t, g t) * η) from compactη.mul_left)
  · rw [integral_sub (hg.continuous.integrable_of_hasCompactSupport hk)
        ((smoothη.continuous.integrable_of_hasCompactSupport compactη).const_mul _),
      integral_const_mul, totalη, mul_one, sub_self]

lemma testInt {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    {H : ℝ → ℝ} (hc : Continuous H) : Integrable (fun x => g x * H x) :=
  (hg.continuous.mul hc).integrable_of_hasCompactSupport hk.mul_right

lemma testSub {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    {H : ℝ → ℝ} (hc : Continuous H) (a : ℝ) :
    (∫ x, (g x - a * η x) * H x) = (∫ x, g x * H x) - a * ∫ x, η x * H x := by
  simp_rw [sub_mul, mul_assoc]
  rw [integral_sub (testInt hg hk hc) ((testInt smoothη compactη hc).const_mul _),
    integral_const_mul]

lemma constOfWeak {H : ℝ → ℝ} (hc : Continuous H)
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, deriv g x * H x) = 0) : ∃ b : ℝ, ∀ x, H x = b := by
  let b := ∫ x, η x * H x
  refine ⟨b, congrFun (Measure.eq_of_ae_eq (μ := volume) ?_ hc (continuous_const (y := b)))⟩
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable continuous_const.locallyIntegrable
  intro g hg hk
  obtain ⟨f, hf, hfk, he⟩ := centered hg hk
  have hz := h f hf hfk
  rw [he, testSub hg hk hc] at hz
  simp only [smul_eq_mul, integral_mul_const]
  exact sub_eq_zero.mp hz

lemma derivLinear (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    (∫ x, deriv g x * x) = -(∫ x, g x) := by
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hg
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := g) (v := fun x : ℝ => x) (u' := deriv g) (v' := fun _ => 1)
    (fun x _ => (hd x).hasDerivAt) (fun x _ => hasDerivAt_id' x)
    (testInt hg hk continuous_const) (testInt hd' hk.deriv continuous_id')
    (testInt hg hk continuous_id')
  simp only [mul_one] at hi
  linarith

lemma affineOfWeak {H : ℝ → ℝ} (hc : Continuous H)
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, deriv (deriv g) x * H x) = 0) :
    ∃ a b : ℝ, ∀ x, H x = a*x + b := by
  let K := ∫ x, deriv η x * H x
  have hw (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
      (∫ x, deriv g x * (H x + K*x)) = 0 := by
    obtain ⟨f, hf, hfk, he⟩ := centered hg hk
    have hz := h f hf hfk
    have hd := contDiff_infty_iff_deriv.mp hg
    have he' := contDiff_infty_iff_deriv.mp smoothη
    have heq : deriv (deriv f) = fun x => deriv g x - (∫ t, g t) * deriv η x := by
      rw [he]
      exact funext fun x =>
        ((hd.1 x).hasDerivAt.sub ((he'.1 x).hasDerivAt.const_mul _)).deriv
    rw [heq] at hz
    simp_rw [sub_mul, mul_assoc] at hz
    rw [integral_sub (testInt hd.2 hk.deriv hc)
      ((testInt he'.2 compactη.deriv hc).const_mul _), integral_const_mul] at hz
    simp_rw [mul_add, mul_left_comm (deriv g _) K]
    rw [integral_add (testInt hd.2 hk.deriv hc)
      ((testInt hd.2 hk.deriv continuous_id').const_mul K), integral_const_mul,
      derivLinear g hg hk]
    unfold K
    linarith
  obtain ⟨b, hb⟩ := constOfWeak (hc.add (continuous_const.mul continuous_id')) hw
  exact ⟨-K, b, fun x => by have hh : H x + K*x = b := hb x; linarith⟩

lemma zeroAtTop {g : ℝ → ℝ} (hk : HasCompactSupport g) : Tendsto g atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := hk.isCompact.bddAbove
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop r] with x hx
  exact Eq.symm (by
    by_contra h
    exact hx.not_ge (hr (subset_tsupport g h)))

lemma kink (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    (∫ x, deriv (deriv g) x * max x 0) = g 0 := by
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hg
  obtain ⟨hdd, hdd'⟩ := contDiff_infty_iff_deriv.mp hd'
  have h₀ := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    hg.continuous.continuousWithinAt (fun x _ => (hd x).hasDerivAt)
    (hd'.continuous.integrable_of_hasCompactSupport hk.deriv).integrableOn (zeroAtTop hk)
  have h₁ := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0)
    (u := deriv g) (v := fun x : ℝ => x) (u' := deriv (deriv g)) (v' := fun _ => 1)
    (fun x _ => (hdd x).hasDerivAt) (fun x _ => hasDerivAt_id' x)
    (testInt hd' hk.deriv continuous_const).integrableOn
    (testInt hdd' hk.deriv.deriv continuous_id').integrableOn
    (hd'.continuous.mul continuous_id').continuousWithinAt
    (zeroAtTop hk.deriv.mul_right)
  simp only [Pi.mul_apply, mul_zero, mul_one] at h₁
  have he : (fun x => deriv (deriv g) x * max x 0) =
      (Ioi (0 : ℝ)).indicator (fun x => deriv (deriv g) x * x) := by
    ext x
    by_cases h : 0 < x
    · rw [indicator_of_mem (mem_Ioi.mpr h), max_eq_left h.le]
    · rw [indicator_of_notMem (mt mem_Ioi.mp h), max_eq_right (le_of_not_gt h), mul_zero]
  rw [he, integral_indicator measurableSet_Ioi]
  linarith

def antider (F : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, F t

lemma antiderD {F : ℝ → ℝ} (hc : Continuous F) (x : ℝ) :
    HasDerivAt (antider F) (F x) x :=
  (hc.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma parts {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    {F ρ : ℝ → ℝ} (hd : ∀ x, HasDerivAt F (ρ x) x) (hc : Continuous ρ) :
    (∫ x, deriv g x * F x) = -(∫ x, g x * ρ x) := by
  have hF := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨h, hd'⟩ := contDiff_infty_iff_deriv.mp hg
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (v := F)
    (fun x _ => (h x).hasDerivAt) (fun x _ => hd x)
    (testInt hg hk hc) (testInt hd' hk.deriv hF) (testInt hg hk hF)
  linarith

def WeakEquation (u ρ : ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    (∫ x, deriv (deriv g) x * u x) = (∫ x, g x * ρ x) - g 0

lemma integrateTwice {F ρ u : ℝ → ℝ} (hd : ∀ x, HasDerivAt F (ρ x) x)
    (hc : Continuous ρ) (hu : Continuous u) (hw : WeakEquation u ρ) :
    ∃ a b : ℝ, ∀ x, u x = antider F x - max x 0 + (a*x + b) := by
  have hF := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hA := continuous_iff_continuousAt.mpr fun x => (antiderD hF x).continuousAt
  have hm : Continuous fun x : ℝ => max x 0 := continuous_id'.max continuous_const
  have hh : Continuous fun x => u x - antider F x + max x 0 := (hu.sub hA).add hm
  suffices ∃ a b : ℝ, ∀ x, u x - antider F x + max x 0 = a*x + b by
    obtain ⟨a, b, h⟩ := this
    exact ⟨a, b, fun x => by linarith [h x]⟩
  apply affineOfWeak hh
  intro g hg hk
  have hg' := (contDiff_infty_iff_deriv.mp hg).2
  have hg'' := (contDiff_infty_iff_deriv.mp hg').2
  have hi {H : ℝ → ℝ} (h : Continuous H) := testInt hg'' hk.deriv.deriv h
  simp_rw [mul_add, mul_sub]
  have his : Integrable (fun x => deriv (deriv g) x * u x -
      deriv (deriv g) x * antider F x) := (hi hu).sub (hi hA)
  rw [integral_add his (hi hm),
    integral_sub (hi hu) (hi hA), kink g hg hk, hw g hg hk,
    parts hg' hk.deriv (antiderD hF) hF, parts hg hk hd hc]
  ring

structure Law (n : ℕ) (T : ℝ) where
  F : ℝ → ℝ
  u : ℝ → ℝ
  cont : Continuous u
  pos : ∀ x, 0 ≤ u x
  density : ∀ x, HasDerivAt F (coeff (scale n * x) * u x / T) x
  mass : ∀ x y, x ≤ y → F y - F x ≤ 1
  weak : WeakEquation u (fun x => coeff (scale n * x) * u x / T)

namespace Law
variable {n : ℕ} {T : ℝ} (p : Law n T)

lemma continuousF : Continuous p.F :=
  continuous_iff_continuousAt.mpr fun x => (p.density x).continuousAt

lemma mono (ht : 0 < T) : Monotone p.F := by
  apply monotone_of_deriv_nonneg (fun x => (p.density x).differentiableAt)
  intro x
  rw [(p.density x).deriv]
  exact div_nonneg (mul_nonneg (zero_le_one.trans (coeffLower _)) (p.pos x)) ht.le

lemma unitSample (ht : 0 < T) (x : ℝ) : ∃ z ∈ Ioo x (x+1), p.u z ≤ T := by
  have h : x < x+1 := by linarith
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope p.F _ h p.continuousF.continuousOn
    (fun z _ => p.density z)
  rw [add_sub_cancel_left, div_one, div_eq_iff ht.ne'] at he
  refine ⟨z, hz, ?_⟩
  linarith [mul_le_mul_of_nonneg_right (coeffLower (scale n * z)) (p.pos z),
    mul_le_mul_of_nonneg_right (p.mass x _ h.le) ht.le]

lemma integrated : ∃ a b : ℝ, ∀ x, p.u x = antider p.F x - max x 0 + (a*x + b) :=
  integrateTwice p.density (((coeffCont n).mul p.cont).div_const _) p.cont p.weak

lemma chord {a b : ℝ} (he : ∀ x, p.u x = antider p.F x - max x 0 + (a*x + b))
    {x y : ℝ} (h : x < y) :
    ∃ z ∈ Ioo x y, p.u y - p.u x =
      (p.F z + a) * (y - x) - (max y 0 - max x 0) := by
  have hd := antiderD p.continuousF
  obtain ⟨z, hz, hh⟩ := exists_hasDerivAt_eq_slope _ _ h
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    (fun z _ => hd z)
  rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at hh
  refine ⟨z, hz, ?_⟩
  rw [he, he x]
  linear_combination -hh

lemma range (ht : 0 < T) {a b : ℝ}
    (he : ∀ x, p.u x = antider p.F x - max x 0 + (a*x + b)) (x : ℝ) :
    0 ≤ p.F x + a ∧ p.F x + a ≤ 1 := by
  constructor
  · by_contra! hx
    obtain ⟨d, hd, hd'⟩ : ∃ d : ℝ, 0 < d ∧ T < -(p.F x + a) * d := by
      exact ⟨(T+1) / -(p.F x + a), by have := neg_pos.mpr hx; positivity,
        by rw [mul_div_cancel₀ _ (neg_pos.mpr hx).ne']; linarith⟩
    obtain ⟨y, hy, hyt⟩ := p.unitSample ht (x - d - 1)
    have h : y < x := by linarith [hy.2]
    obtain ⟨z, hz, hh⟩ := p.chord he h
    have hm := mul_le_mul_of_nonneg_right (p.mono ht hz.2.le) (sub_nonneg.mpr h.le)
    have hk := mul_le_mul_of_nonpos_left (show d ≤ x - y by linarith [hy.2]) hx.le
    linarith [p.pos x, max_le_max h.le (le_refl (0:ℝ))]
  · by_contra! hx
    obtain ⟨d, hd, hd'⟩ : ∃ d : ℝ, 0 < d ∧ T < (p.F x + a - 1) * d := by
      exact ⟨(T+1) / (p.F x + a - 1), by have := sub_pos.mpr hx; positivity,
        by rw [mul_div_cancel₀ _ (sub_pos.mpr hx).ne']; linarith⟩
    obtain ⟨y, hy, hyt⟩ := p.unitSample ht (x + d)
    have h : x < y := by linarith [hy.1]
    obtain ⟨z, hz, hh⟩ := p.chord he h
    have hm := mul_le_mul_of_nonneg_right (p.mono ht hz.1.le) (sub_nonneg.mpr h.le)
    have hk := mul_le_mul_of_nonneg_left (show d ≤ y - x by linarith [hy.1])
      (sub_nonneg.mpr hx.le)
    have hm' : max y 0 - max x 0 ≤ y - x := by
      rw [sub_le_iff_le_add]
      exact max_le (by linarith [le_max_left x (0:ℝ)]) (by linarith [le_max_right x (0:ℝ)])
    linarith [p.pos x]

def leftMass := p.F (-2/5) - p.F (-3/5)
def rightMass := p.F (21/10) - p.F (19/10)

lemma profile (ht : 0 < T) {B : ℝ} (hl : p.leftMass ≤ B) (hr : B ≤ 1-p.rightMass) :
    Nonempty (Profile T B) := by
  obtain ⟨a, b, he⟩ := p.integrated
  refine ⟨{
    a := fun x => coeff (scale n * x)
    A := A n
    F := fun x => p.F x + a
    u := p.u
    pos := fun x => zero_lt_one.trans_le (coeffLower _)
    prim := dA n
    lo := fun x => (p.range ht he x).1
    hi := fun x => (p.range ht he x).2
    mono := fun _ _ h => add_le_add (p.mono ht h) le_rfl
    density := ?_
    nonneg := p.pos
    cont := p.cont
    negSide := ?_
    posSide := ?_
    leftVol := leftVol n
    rightVol := by rw [rightVol]; norm_num
    rightCap := by rw [rightVol]; norm_num
    background := background n
    inside := by rw [add_sub_add_right_eq_sub]; exact hl
    outside := by rw [add_sub_add_right_eq_sub]; exact hr
  }⟩
  · intro x
    have hd := ((p.density x).add_const a).const_mul T
    rw [mul_div_cancel₀ _ ht.ne'] at hd
    exact hd
  · intro x hx
    have hd := (antiderD p.continuousF x).add
      (((hasDerivAt_id' x).const_mul a).add_const b)
    rw [mul_one] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with t ht'
    rw [he, max_eq_right ht'.le, sub_zero]
    rfl
  · intro x hx
    have hd := ((antiderD p.continuousF x).sub (hasDerivAt_id' x)).add
      (((hasDerivAt_id' x).const_mul a).add_const b)
    rw [mul_one, show p.F x - 1 + a = p.F x + a - 1 by ring] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with t ht'
    rw [he, max_eq_left ht'.le]
    rfl

lemma separated (ht : 0 < T) : p.leftMass ≤ 1 - p.rightMass := by
  unfold leftMass rightMass
  have hh : p.F (-2/5) ≤ p.F (19/10) := p.mono ht (by norm_num)
  linarith [p.mass (-3/5) (21/10) (by norm_num)]

lemma gain (q : Law n 10000) (s : Law n 10000000000) :
    1 + 1/20 < q.rightMass + s.leftMass := by
  obtain ⟨e⟩ := q.profile (by norm_num) (q.separated (by norm_num)) le_rfl
  obtain ⟨l⟩ := s.profile (by norm_num) le_rfl (s.separated (by norm_num))
  linarith [e.early, l.late]

end Law
end CylinderRebound

namespace CylinderRebound

open Real Filter MeasureTheory Set Bundle OMA.S_mo_485585
open scoped Topology ContDiff Bundle Manifold

def mix (c : ℝ) (f : ℝ → ℝ) (s : ℝ) := exp (-s) * f (c*s)

lemma laplace {c l : ℝ} {f g : ℝ → ℝ} (hc : 0 < c)
    (h₀ : Tendsto f (𝓝[>] 0) (𝓝 l)) (hd : ∀ t > 0, HasDerivAt f (g t) t)
    (hf : IntegrableOn (mix c f) (Ioi 0)) (hg : IntegrableOn (mix c g) (Ioi 0)) :
    c * (∫ s in Ioi (0:ℝ), mix c g s) = (∫ s in Ioi (0:ℝ), mix c f s) - l := by
  have hscale : Tendsto (fun s : ℝ => c*s) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [ContinuousWithinAt, Pi.mul_def] using ((continuous_const (y := c)).mul continuous_id').continuousWithinAt
        (x := 0) (s := Ioi 0)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mem_Ioi.mpr (mul_pos hc hs)
  have hlim : Tendsto (mix c f) (𝓝[>] 0) (𝓝 l) := by
    have h₁ : Tendsto (fun s : ℝ => exp (-s)) (𝓝[>] 0) (𝓝 1) := by
      simpa [ContinuousWithinAt, Pi.mul_def] using (continuous_id'.neg.rexp).continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)
    exact one_mul l ▸ h₁.mul (h₀.comp hscale)
  let D := fun s => c * mix c g s - mix c f s
  have hi : IntegrableOn D (Ioi 0) := (hg.const_mul c).sub hf
  have hD (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : HasDerivAt (mix c f) (D s) s := by
    have h := (hd _ (mul_pos hc hs)).comp_of_eq s ((hasDerivAt_id' s).const_mul c) rfl
    have he := ((hasDerivAt_id' s).neg.exp).mul h
    convert he using 1 <;> try rfl
    unfold D mix
    simp only [Function.comp_apply, Pi.neg_apply]
    ring
  have htop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hD hi hf
  let U := Function.update (mix c f) 0 l
  have hU : ContinuousWithinAt U (Ici 0) 0 := by
    apply continuousWithinAt_update_same.mpr
    rwa [Ici_sdiff_left]
  have hUd (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : HasDerivAt U (D s) s := by
    apply (hD s hs).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds (mem_Ioi.mp hs).ne'] with y hy
    exact Function.update_of_ne hy _ _
  have hUt : Tendsto U atTop (𝓝 0) := by
    apply htop.congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with y hy
    exact (Function.update_of_ne hy _ _).symm
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hU hUd hi hUt
  unfold D U at he
  rw [integral_sub (hg.const_mul _) hf, integral_const_mul, Function.update_self] at he
  linarith

variable {M : Type} [MetricSpace M] [ChartedSpace (Space 2) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, Space 2)) x)]
  [MeasurableSpace M] [BorelSpace M]

def mass (p : ℝ → M → M → ℝ) (y : M) (S : Set M) (t : ℝ) :=
  ∫ x in S, p t y x ∂(volumeMeasure (d := 2))

def expectation (p : ℝ → M → M → ℝ) (y : M) (φ : M → ℝ) (t : ℝ) :=
  ∫ x, φ x * p t y x ∂(volumeMeasure (d := 2))

def rate (p : ℝ → M → M → ℝ) (y : M) (φ : M → ℝ) (t : ℝ) :=
  -(∫ x, inner ℝ (riemannianGradient (d := 2) φ x)
    (riemannianGradient (d := 2) (p t y) x) ∂(volumeMeasure (d := 2)))

def slab (X : M → ℝ) (n : ℕ) (a b : ℝ) :=
  {x | X x / scale n ∈ Icc a b}

def timeScale (n : ℕ) (T : ℝ) := T * scale n ^ 2

def slabAvg (p : ℝ → M → M → ℝ) (y : M) (X : M → ℝ) (n : ℕ) (T a b : ℝ) :=
  ∫ s in Ioi (0:ℝ), mix (timeScale n T) (mass p y (slab X n a b)) s

lemma massMono {p : ℝ → M → M → ℝ} (hp : isHeatKernel (d := 2) p)
    (y : M) {t : ℝ} (ht : 0 < t) {S U : Set M} (hs : S ⊆ U) :
    mass p y S t ≤ mass p y U t := by
  obtain ⟨_, hn, hi, _⟩ := hp.1 t ht y
  exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall hn)
    (Eventually.of_forall fun _ h => hs h)

lemma massTotal {p : ℝ → M → M → ℝ} (hp : isHeatKernel (d := 2) p)
    (y : M) {t : ℝ} (ht : 0 < t) (S : Set M) : mass p y S t ≤ 1 := by
  obtain ⟨_, hn, hi, he⟩ := hp.1 t ht y
  exact (setIntegral_le_integral hi (Eventually.of_forall hn)).trans_eq he

lemma massAvg {p : ℝ → M → M → ℝ} (hp : isHeatKernel (d := 2) p)
    (y : M) {c : ℝ} (hc : 0 < c) (S : Set M) :
    (∫ s in Ioi (0:ℝ), mix c (mass p y S) s) ≤ 1 := by
  by_cases h : IntegrableOn (mix c (mass p y S)) (Ioi 0)
  · rw [← integral_exp_neg_Ioi_zero]
    apply setIntegral_mono_on h (integrableOn_exp_neg_Ioi 0) measurableSet_Ioi
    intro s hs
    exact mul_le_of_le_one_right (exp_pos _).le (massTotal hp y (mul_pos hc hs) S)
  · rw [integral_undef h]
    norm_num

structure Projection (p : ℝ → M → M → ℝ) (y : M) (X : M → ℝ) (n : ℕ) (T : ℝ) where
  F : ℝ → ℝ
  u : ℝ → ℝ
  cont : Continuous u
  pos : ∀ x, 0 ≤ u x
  density : ∀ x, HasDerivAt F (coeff (scale n * x) * u x / T) x
  slabs : ∀ x z, x ≤ z → F z - F x = slabAvg p y X n T x z
  tests : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    let φ := fun x => g (X x / scale n)
    let c := timeScale n T
    ContMDiff 𝓘(ℝ, Space 2) 𝓘(ℝ, ℝ) ∞ φ ∧ IsCompact (tsupport φ) ∧
    IntegrableOn (mix c (expectation p y φ)) (Ioi 0) ∧
    IntegrableOn (mix c (rate p y φ)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), mix c (expectation p y φ) s) =
      (∫ z, g z * (coeff (scale n * z) * u z / T)) ∧
    c * (∫ s in Ioi (0:ℝ), mix c (rate p y φ) s) =
      ∫ z, deriv (deriv g) z * u z

lemma timePos (n : ℕ) {T : ℝ} (ht : 0 < T) : 0 < timeScale n T :=
  mul_pos ht (pow_pos (sp n) _)

variable {p : ℝ → M → M → ℝ} {y : M} {X : M → ℝ} {n : ℕ} {T : ℝ}

def Projection.law (q : Projection p y X n T) (hp : isHeatKernel (d := 2) p)
    (hy : X y = 0) (ht : 0 < T) : Law n T where
  F := q.F
  u := q.u
  cont := q.cont
  pos := q.pos
  density := q.density
  mass x z h := (q.slabs x z h).le.trans (massAvg hp y (timePos n ht) _)
  weak := by
    intro g hg hk
    obtain ⟨hs, hc, hi, hi', he, he'⟩ := q.tests g hg hk
    obtain ⟨h₀, hd⟩ := hp.2 y _ hs hc
    rw [← he', ← he]
    have h := laplace (timePos n ht) (f := expectation p y (fun x => g (X x / scale n)))
      (g := rate p y (fun x => g (X x / scale n))) h₀ hd hi hi'
    rw [hy, zero_div] at h
    exact h

lemma massGain (hp : isHeatKernel (d := 2) p) (hy : X y = 0)
    (e : Projection p y X n 10000) (l : Projection p y X n 10000000000) :
    1 + 1/20 < slabAvg p y X n 10000 (19/10) (21/10) +
      slabAvg p y X n 10000000000 (-3/5) (-2/5) := by
  rw [← e.slabs _ _ (by norm_num), ← l.slabs _ _ (by norm_num)]
  exact Law.gain (e.law hp hy (by norm_num)) (l.law hp hy (by norm_num))

lemma compareMix {f g : ℝ → ℝ} (hf : (∫ s in Ioi (0:ℝ), f s) ≤ 1)
    (hg : (∫ s in Ioi (0:ℝ), g s) ≤ 1)
    (hs : 1 + 1/20 < (∫ s in Ioi (0:ℝ), f s) + ∫ s in Ioi (0:ℝ), g s) :
    ∃ s : ℝ, 0 < s ∧ exp (-s) * (1+1/20) < f s + g s := by
  have hi : IntegrableOn f (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at hs
    linarith
  have hj : IntegrableOn g (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at hs
    linarith
  by_contra! h
  have hm := setIntegral_mono_on (hi.add hj)
    ((integrableOn_exp_neg_Ioi 0).mul_const (1+1/20)) measurableSet_Ioi
    (fun x hx => h x hx)
  simp only [Pi.add_apply] at hm
  rw [integral_add hi hj, integral_mul_const, integral_exp_neg_Ioi_zero] at hm
  linarith

lemma reboundAt (hp : isHeatKernel (d := 2) p) (hy : X y = 0)
    (e : Projection p y X n 10000) (l : Projection p y X n 10000000000)
    (hL : slab X n (-3/5) (-2/5) ⊆ Metric.ball y (scale n))
    (hR : slab X n (19/10) (21/10) ⊆ (Metric.ball y (scale n))ᶜ) :
    ∃ t : ℝ, 0 < t ∧ mass p y (Metric.ball y (scale n)) t + 1/20 <
      mass p y (Metric.ball y (scale n)) (1000000*t) := by
  have h₁ := timePos n (show (0:ℝ) < 10000 by norm_num)
  have h₂ := timePos n (show (0:ℝ) < 10000000000 by norm_num)
  obtain ⟨s, hs, h⟩ := compareMix (massAvg hp y h₁ _) (massAvg hp y h₂ _)
    (massGain hp hy e l)
  unfold mix at h
  rw [← mul_add] at h
  have hh := lt_of_mul_lt_mul_left h (exp_pos _).le
  have hL' := massMono hp y (mul_pos h₂ hs) hL
  have hR' := massMono hp y (mul_pos h₁ hs) hR
  let t := timeScale n 10000 * s
  have ht : 0 < t := mul_pos h₁ hs
  obtain ⟨_, _, hi, he⟩ := hp.1 t ht y
  have hsum : mass p y (Metric.ball y (scale n)) t +
      mass p y (Metric.ball y (scale n))ᶜ t = 1 :=
    (integral_add_compl measurableSet_ball hi).trans he
  refine ⟨t, ht, ?_⟩
  rw [show 1000000*t = timeScale n 10000000000 * s by unfold t timeScale; ring]
  change mass p y _ t ≤ mass p y _ t at hR'
  unfold t at *
  linarith only [hh, hL', hR', hsum]

end CylinderRebound

namespace CylinderRebound

open Real Filter MeasureTheory Set Bundle OMA.S_mo_485585
open scoped Topology ContDiff Bundle Manifold

variable {M : Type} [MetricSpace M] [ChartedSpace (Space 2) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, Space 2)) x)]
  [MeasurableSpace M] [BorelSpace M]

def axialLap (n : ℕ) (g : ℝ → ℝ) (z : ℝ) :=
  deriv (deriv g) z / (scale n ^ 2 * coeff (scale n * z))

lemma cp (x : ℝ) : 0 < coeff x := zero_lt_one.trans_le (coeffLower _)

lemma lapTest (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    ContDiff ℝ ∞ (axialLap n g) ∧ HasCompactSupport (axialLap n g) := by
  constructor
  · have hd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hg).2).2
    exact hd.div (contDiff_const.mul (coeffSmooth.comp (contDiff_const.mul contDiff_id)))
      fun z => (mul_pos (pow_pos (sp n) 2) (cp (scale n * z))).ne'
  · unfold axialLap
    simp only [div_eq_mul_inv]
    exact hk.deriv.deriv.mul_right

/-- Spatial integration by parts on lifted one-dimensional tests. -/
def SpatialIdentity (p : ℝ → M → M → ℝ) (y : M) (X : M → ℝ) : Prop :=
  ∀ (n : ℕ) (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
    let φ := fun x => g (X x / scale n)
    ContMDiff 𝓘(ℝ, Space 2) 𝓘(ℝ, ℝ) ∞ φ ∧ IsCompact (tsupport φ) ∧
    ∀ t > 0, rate p y φ t = expectation p y (fun x => axialLap n g (X x / scale n)) t

/-- A continuous density for the axial projection of the exponentially mixed law. -/
structure AxialDensity (p : ℝ → M → M → ℝ) (y : M) (X : M → ℝ) (n : ℕ) (T : ℝ) where
  ρ : ℝ → ℝ
  cont : Continuous ρ
  pos : ∀ x, 0 ≤ ρ x
  slabs : ∀ x z, x ≤ z → (∫ w in x..z, ρ w) = slabAvg p y X n T x z
  tests : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    let f := mix (timeScale n T) (expectation p y (fun x => g (X x / scale n)))
    IntegrableOn f (Ioi 0) ∧ (∫ s in Ioi (0:ℝ), f s) = ∫ z, g z * ρ z

variable {p : ℝ → M → M → ℝ} {y : M} {X : M → ℝ} {n : ℕ} {T : ℝ}

def AxialDensity.projection (d : AxialDensity p y X n T) (h : SpatialIdentity p y X)
    (ht : 0 < T) : Projection p y X n T := by
  let u := fun z => T * d.ρ z / coeff (scale n * z)
  have he (z : ℝ) : coeff (scale n * z) * u z / T = d.ρ z := by
    unfold u
    have := cp (scale n * z)
    field_simp
  refine {
    F := antider d.ρ
    u := u
    cont := (continuous_const.mul d.cont).div (coeffCont n) fun _ => (cp _).ne'
    pos := fun x => div_nonneg (mul_nonneg ht.le (d.pos x)) (cp _).le
    density := fun x => by rw [he]; exact antiderD d.cont x
    slabs := ?_
    tests := ?_
  }
  · intro x z hx
    unfold antider
    rw [← d.slabs x z hx, ← intervalIntegral.integral_add_adjacent_intervals
      (d.cont.intervalIntegrable 0 x) (d.cont.intervalIntegrable x z)]
    ring
  · intro g hg hk
    obtain ⟨hs, hc, hr⟩ := h n g hg hk
    obtain ⟨hi, hi'⟩ := d.tests g hg hk
    obtain ⟨hl, hl'⟩ := lapTest n hg hk
    obtain ⟨hj, hj'⟩ := d.tests _ hl hl'
    let c := timeScale n T
    let φ := fun x => g (X x / scale n)
    let ψ := fun x => axialLap n g (X x / scale n)
    have hrate : mix c (rate p y φ) =ᵐ[volume.restrict (Ioi (0:ℝ))]
        mix c (expectation p y ψ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
      unfold mix
      rw [hr _ (mul_pos (timePos n ht) hs')]
    refine ⟨hs, hc, hi, hj.congr hrate.symm, ?_, ?_⟩
    · simp_rw [he]
      exact hi'
    · rw [integral_congr_ae hrate, hj', ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      unfold axialLap timeScale u
      have := cp (scale n * z)
      have := sp n
      field_simp

def DistanceBounds (y : M) (X : M → ℝ) : Prop :=
  (∀ x, |X x| ≤ dist x y) ∧
  ∀ (n : ℕ) (x : M), X x / scale n ∈ Icc (-3/5 : ℝ) (-2/5) →
    dist x y ≤ 1/2 + scale n * (∫ z in (X x / scale n)..0, speed n z)

omit [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, Space 2)) x)]
  [MeasurableSpace M] [BorelSpace M] [ChartedSpace (Space 2) M] in
lemma slabGeometry (h : DistanceBounds y X) (hn : 0 < n) :
    slab X n (-3/5) (-2/5) ⊆ Metric.ball y (scale n) ∧
    slab X n (19/10) (21/10) ⊆ (Metric.ball y (scale n))ᶜ := by
  constructor
  · intro x hx
    apply Metric.mem_ball.mpr
    have hb := apart (j := 0) hn
    norm_num [scale, Q] at hb
    change (10000000000000000:ℝ) ≤ scale n at hb
    exact (h.2 n x hx).trans_lt (by
      linarith [mul_lt_mul_of_pos_left (axialCost n hx) (sp n)])
  · intro x hx he
    have hl : 19/10 ≤ X x / scale n := hx.1
    linarith [(le_div_iff₀ (sp n)).mp hl, le_abs_self (X x), h.1 x,
      Metric.mem_ball.mp he, sp n]

theorem largeBallGain (hp : isHeatKernel (d := 2) p) (hd : DistanceBounds y X)
    (hi : SpatialIdentity p y X)
    (he : ∀ j : ℕ, 0 < j → Nonempty (AxialDensity p y X j 10000))
    (hl : ∀ j : ℕ, 0 < j → Nonempty (AxialDensity p y X j 10000000000))
    (R : ℝ) :
    ∃ r : ℝ, R < r ∧ ∃ t : ℝ, 0 < t ∧ mass p y (Metric.ball y r) t + 1/20 <
      mass p y (Metric.ball y r) (1000000*t) := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max R 1) big
  have hj' : 0 < j := Nat.pos_of_ne_zero fun hz => by
    rw [hz, pow_zero] at hj
    exact (le_max_right _ _).not_gt hj
  obtain ⟨e⟩ := he j hj'
  obtain ⟨l⟩ := hl j hj'
  have hy : X y = 0 := by
    have h := hd.1 y
    simpa using h
  obtain ⟨hL, hR⟩ := slabGeometry hd hj'
  exact ⟨scale j, (le_max_left _ _).trans_lt hj, reboundAt hp hy
    (e.projection hi (by norm_num)) (l.projection hi (by norm_num)) hL hR⟩

theorem disproof_of_cylinder [CompleteSpace M] [SecondCountableTopology M] [ConnectedSpace M]
    [IsManifold (𝓘(ℝ, Space 2)) ∞ M]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Space 2)) ∞ (Space 2)
      (fun x : M => TangentSpace (𝓘(ℝ, Space 2)) x)]
    [IsRiemannianManifold (𝓘(ℝ, Space 2)) M]
    (hn : ¬ IsCompact (univ : Set M)) (hb : boundedGeometry (d := 2) (M := M))
    (hp : isHeatKernel (d := 2) p) (hd : DistanceBounds y X)
    (hi : SpatialIdentity p y X)
    (he : ∀ j : ℕ, 0 < j → Nonempty (AxialDensity p y X j 10000))
    (hl : ∀ j : ℕ, 0 < j → Nonempty (AxialDensity p y X j 10000000000)) :
    ¬ (type_of% @OMA.S_mo_485585.main) := by
  intro h
  obtain ⟨R, _, hR⟩ := h 2 (by norm_num) M hn hb p hp y
  obtain ⟨r, hr, t, ht, hgain⟩ := largeBallGain hp hd hi he hl R
  have ht' : 0 < 1000000*t := by positivity
  have hm : mass p y (Metric.ball y r) (1000000*t) ≤ mass p y (Metric.ball y r) t :=
    hR r hr.le (mem_Ioi.mpr ht) (mem_Ioi.mpr ht') (by linarith)
  linarith

end CylinderRebound

end

/-!
### Finite spectral approximations

Fix a squared angular frequency q. On spans of axial tests we diagonalize
the form with energy ∫ (f'² + q f²) relative to ∫ a f². Point evaluation and
oscillation have bounds independent of the dimension of the span.
-/

noncomputable section

namespace CylinderRebound
open Real Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Heat

/-- The compactly supported smooth axial tests. -/
abbrev tests : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun r f hf =>
    ⟨contDiff_const.mul hf.1, show HasCompactSupport ((fun _ => r) * f) from hf.2.mul_left⟩

variable {f g h : ℝ → ℝ} {q : ℝ}

lemma smooth (hf : f ∈ tests) : ContDiff ℝ ∞ f := hf.1
lemma cc (hf : f ∈ tests) : HasCompactSupport f := hf.2
lemma dt (hf : f ∈ tests) : deriv f ∈ tests :=
  ⟨(contDiff_infty_iff_deriv.mp (smooth hf)).2, (cc hf).deriv⟩
lemma hd (hf : f ∈ tests) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  ((contDiff_infty_iff_deriv.mp (smooth hf)).1 x).hasDerivAt
lemma ct (hf : f ∈ tests) : Continuous f := (smooth hf).continuous

lemma ti (hf : f ∈ tests) (hg : Continuous g) : Integrable (fun x => f x * g x) :=
  testInt (smooth hf) (cc hf) hg

def W (f : ℝ → ℝ) := fun x => f x * coeff x
def J (q : ℝ) (f : ℝ → ℝ) := fun x => q * f x - deriv (deriv f) x
def pair (f g : ℝ → ℝ) := ∫ x, f x * g x

lemma wt (hf : f ∈ tests) : W f ∈ tests :=
  ⟨(smooth hf).mul coeffSmooth, (cc hf).mul_right⟩
lemma jt (q : ℝ) (hf : f ∈ tests) : J q f ∈ tests :=
  tests.sub_mem (tests.smul_mem q hf) (dt (dt hf))

lemma pair_comm (f g : ℝ → ℝ) : pair f g = pair g f := by
  simp only [pair, mul_comm]

lemma pair_add (hf : f ∈ tests) (hg : g ∈ tests) (hh : Continuous h) :
    pair (f+g) h = pair f h + pair g h := by
  simp only [pair, Pi.add_apply, add_mul]
  exact integral_add (ti hf hh) (ti hg hh)

lemma pair_smul (c : ℝ) (f g : ℝ → ℝ) : pair (c • f) g = c * pair f g := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

lemma Wsymm (f g : ℝ → ℝ) : pair (W f) g = pair (W g) f := by
  unfold pair W
  congr 1
  ext x
  ring

lemma Jform (q : ℝ) (hf : f ∈ tests) (hg : g ∈ tests) :
    pair (J q f) g = q * pair f g + pair (deriv f) (deriv g) := by
  have e := parts (smooth (dt hf)) (cc (dt hf)) (hd hg) (ct (dt hg))
  unfold pair J
  simp only [sub_mul, mul_assoc]
  rw [integral_sub ((ti hf (ct hg)).const_mul _) (ti (dt (dt hf)) (ct hg)),
    integral_const_mul, e, sub_neg_eq_add]

lemma Jsymm (q : ℝ) (hf : f ∈ tests) (hg : g ∈ tests) :
    pair (J q f) g = pair (J q g) f := by
  rw [Jform q hf hg, Jform q hg hf, pair_comm f, pair_comm (deriv f)]

lemma Wpos (hf : f ∈ tests) (h : f ≠ 0) : 0 < pair (W f) f := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  change f x ≠ 0 at hx
  apply integral_pos_of_integrable_nonneg_nonzero ((ct (wt hf)).mul (ct hf))
    (ti (wt hf) (ct hf)) _ (x := x) (mul_ne_zero (mul_ne_zero hx (cp x).ne') hx)
  intro t
  change 0 ≤ f t * coeff t * f t
  nlinarith [mul_nonneg (sq_nonneg (f t)) (cp t).le]

def cap : ℝ := (coeffBound 0).choose
lemma coeffCap (x : ℝ) : coeff x ≤ cap := by
  have h := (coeffBound 0).choose_spec x
  simpa [Real.norm_eq_abs, abs_of_pos (cp x), cap] using h

lemma capOne : 1 ≤ cap := (coeffLower 0).trans (coeffCap 0)
lemma capPos : 0 < cap := zero_lt_one.trans_le capOne

lemma pair_nonneg (f : ℝ → ℝ) : 0 ≤ pair f f :=
  integral_nonneg fun _ => mul_self_nonneg _

lemma compareW (hf : f ∈ tests) :
    pair f f ≤ pair (W f) f ∧ pair (W f) f ≤ cap * pair f f := by
  have h := ti hf (ct hf)
  have h' := ti (wt hf) (ct hf)
  constructor
  · apply integral_mono h h'
    intro x
    change f x * f x ≤ f x * coeff x * f x
    nlinarith [mul_le_mul_of_nonneg_right (coeffLower x) (sq_nonneg (f x))]
  · unfold pair
    rw [← integral_const_mul]
    apply integral_mono h' (h.const_mul _)
    intro x
    change f x * coeff x * f x ≤ cap * (f x * f x)
    nlinarith [mul_le_mul_of_nonneg_right (coeffCap x) (sq_nonneg (f x))]

lemma eval_bd (hf : f ∈ tests) (x d : ℝ) :
    d * f x ^ 2 ≤ pair f f + d^2 * pair (deriv f) (deriv f) := by
  obtain ⟨b, hb⟩ := (cc hf).isCompact.bddBelow
  let r := min b x - 1
  have hr : r ≤ x := by unfold r; linarith [min_le_right b x]
  have hz : f r = 0 := by
    by_contra h
    have h' : b ≤ r := hb (subset_tsupport f h)
    unfold r at h'
    linarith [min_le_left b x]
  let u := fun t => f t * f t + d^2 * (deriv f t * deriv f t)
  have hi : Integrable u := (ti hf (ct hf)).add ((ti (dt hf) (ct (dt hf))).const_mul _)
  have hc : Continuous fun t => deriv f t * f t + f t * deriv f t :=
    ((ct (dt hf)).mul (ct hf)).add ((ct hf).mul (ct (dt hf)))
  have hm := intervalIntegral.integral_mono_on hr
    ((hc.intervalIntegrable r x).const_mul d) hi.intervalIntegrable (by
      intro t _
      unfold u
      nlinarith [sq_nonneg (f t - d*deriv f t)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hd hf t).mul (hd hf t)) (hc.intervalIntegrable r x),
    Pi.mul_apply, Pi.mul_apply, hz, zero_mul, sub_zero, intervalIntegral.integral_of_le hr] at hm
  have h := setIntegral_le_integral (s := Ioc r x) hi
    (Eventually.of_forall fun t => add_nonneg (mul_self_nonneg _) (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)))
  unfold u at h
  rw [integral_add (ti hf (ct hf)) ((ti (dt hf) (ct (dt hf))).const_mul _), integral_const_mul] at h
  rw [sq]
  exact hm.trans h

lemma osc_bd (hf : f ∈ tests) (x y : ℝ) :
    (f x - f y)^2 ≤ |x-y| * pair (deriv f) (deriv f) := by
  suffices ∀ a b : ℝ, a < b →
      (f b - f a)^2 ≤ (b-a) * pair (deriv f) (deriv f) by
    rcases lt_trichotomy x y with h | h | h
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h), sub_sq_comm]
      exact this _ _ h
    · simp [h]
    · rw [abs_of_pos (sub_pos.mpr h)]
      exact this _ _ h
  intro a b hab
  let d := f b - f a
  let l := b-a
  have hl : 0 < l := sub_pos.mpr hab
  have hi := ti (dt hf) (ct (dt hf))
  have hdi := (ct (dt hf)).intervalIntegrable a b (μ := volume)
  have hc := intervalIntegrable_const (μ := volume) (a := a) (b := b) (c := d^2)
  have hm := intervalIntegral.integral_mono_on hab.le
    (hdi.const_mul (2*d*l)) (hc.add (hi.intervalIntegrable.const_mul (l^2))) (by
      intro t _
      change 2*d*l * deriv f t ≤ d^2 + l^2 * (deriv f t * deriv f t)
      nlinarith [sq_nonneg (d-l*deriv f t)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd hf t) hdi, intervalIntegral.integral_add hc
    (hi.intervalIntegrable.const_mul _), intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab.le] at hm
  apply le_of_mul_le_mul_left _ hl
  have h := setIntegral_le_integral (s := Ioc a b) hi
    (Eventually.of_forall fun t => mul_self_nonneg _)
  unfold pair
  dsimp [l, d] at *
  nlinarith only [hm, mul_le_mul_of_nonneg_left h (sq_nonneg (b-a))]

/-- A finite Ritz system. The last two estimates are independent of its dimension. -/
structure Ritz (q : ℝ) (s : Finset tests) where
  n : ℕ
  e : Fin n → ℝ → ℝ
  a : Fin n → ℝ
  good : ∀ i, e i ∈ tests
  lower : ∀ i, q / cap ≤ a i
  expand : ∀ g ∈ s, ∀ x, ∑ i, pair (W g.val) (e i) * e i x = g.val x
  eqn : ∀ g ∈ s, ∀ i, pair (J q g.val) (e i) = a i * pair (W g.val) (e i)
  point : ∀ (v : Fin n → ℝ) (x d : ℝ),
    d * (∑ i, v i * e i x)^2 ≤ ∑ i, (1+d^2*a i) * (v i)^2
  osc : ∀ (v : Fin n → ℝ) (x y : ℝ), ((∑ i, v i * e i x) -
    ∑ i, v i * e i y)^2 ≤ |x-y| * ∑ i, (1+a i) * (v i)^2

section
variable (V : Submodule ℝ (ℝ → ℝ)) (hv : V ≤ tests)

abbrev core (hV : V ≤ tests) : InnerProductSpace.Core ℝ V where
  inner f g := pair (W f) g
  conj_inner_symm f g := Wsymm g f
  re_inner_nonneg f := (pair_nonneg f).trans (compareW (hV f.property)).1
  add_left f g h := by
    change pair (W (f.val + g.val)) h.val = _
    rw [show W (f.val + g.val) = W f + W g by ext x; simp [W, add_mul]]
    exact pair_add (wt (hV f.property)) (wt (hV g.property)) (ct (hV h.property))
  smul_left f g c := by
    change pair (W (c • f.val)) g.val = c * _
    rw [show W (c • f.val) = c • W f by ext x; simp [W, mul_assoc]]
    exact pair_smul c _ _
  definite f he := by
    apply Subtype.ext
    exact of_not_not fun hn => (Wpos (hV f.property) hn).ne' he

def form (q : ℝ) (hV : V ≤ tests) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => pair (J q f.val) g.val)
    (fun f g h => by
      rw [Jsymm q (hV (f+g).property) (hV h.property),
        Jsymm q (hV f.property) (hV h.property), Jsymm q (hV g.property) (hV h.property),
        pair_comm, pair_comm (J q h) f, pair_comm (J q h) g]
      exact pair_add (hV f.property) (hV g.property) (ct (jt q (hV h.property))))
    (fun c f g => by
      rw [Jsymm q (hV (c • f).property) (hV g.property),
        Jsymm q (hV f.property) (hV g.property), pair_comm, pair_comm (J q g) f]
      exact pair_smul _ _ _)
    (fun f g h => by
      rw [pair_comm, pair_comm (J q f) g, pair_comm (J q f) h]
      exact pair_add (hV g.property) (hV h.property) (ct (jt q (hV f.property))))
    (fun c f g => by
      rw [pair_comm, pair_comm (J q f) g]
      exact pair_smul _ _ _)
end

lemma diagonalize {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hs : ∀ f g, B f g = B g f) :
    ∃ (n : ℕ) (e : Fin n → E) (a : Fin n → ℝ),
      (∀ i, inner ℝ (e i) (e i) = 1) ∧
      (∀ i f, B (e i) f = a i * inner ℝ (e i) f) ∧
      (∀ f, ∑ i, inner ℝ (e i) f • e i = f) ∧
      ∀ (v : Fin n → ℝ) (d : ℝ), let u := ∑ i, v i • e i; inner ℝ u u + d^2 * B u u = ∑ i, (1+d^2*a i) * (v i)^2 := by
  let := FiniteDimensional.complete ℝ E
  let T : E →ₗ[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B)
  have he (x y : E) : inner ℝ (T x) y = B x y :=
    InnerProductSpace.toDual_symm_apply
  have ht : T.IsSymmetric := by
    intro x y
    rw [he, real_inner_comm, he, hs]
  let e := ht.eigenvectorBasis rfl
  let a := ht.eigenvalues rfl
  have eig (i) (f : E) : B (e i) f = a i * inner ℝ (e i) f := by
    rw [← he, show T (e i) = a i • e i from ht.apply_eigenvectorBasis rfl i,
      real_inner_smul_left]
  refine ⟨_, e, a, fun i => by rw [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one i,
    one_pow], eig, e.sum_repr', ?_⟩
  intro v d
  dsimp only
  rw [sum_inner, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left, hs _ (v i • e i), map_smul, LinearMap.smul_apply, smul_eq_mul,
    eig, e.orthonormal.inner_right_fintype]
  ring

lemma ritz_exists (hq : 0 ≤ q) (s : Finset tests) : Nonempty (Ritz q s) := by
  let V := Submodule.span ℝ (Subtype.val '' (s : Set tests))
  have hv : V ≤ tests := Submodule.span_le.mpr (by rintro _ ⟨u, _, rfl⟩; exact u.property)
  have hs (f : tests) (h : f ∈ s) : f.val ∈ V :=
    Submodule.subset_span ⟨f, h, rfl⟩
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (s.finite_toSet.image _)
  let := core V hv
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore _
  obtain ⟨n, e, a, unit, eig, rep, en⟩ := diagonalize (form V q hv)
    (fun f g => Jsymm q (hv f.property) (hv g.property))
  have ip (f g : V) : inner ℝ f g = pair (W f) g := rfl
  have fq (f g : V) : form V q hv f g = pair (J q f) g := rfl
  let u (v : Fin n → ℝ) : V := ∑ i, v i • e i
  have uv (v : Fin n → ℝ) (x : ℝ) : ∑ i, v i * (e i).val x = (u v).val x := by
    simp [u]
  have bound (v : Fin n → ℝ) (d : ℝ) :
      pair (u v) (u v) + d^2 * pair (deriv (u v).val) (deriv (u v).val) ≤
      ∑ i, (1+d^2*a i) * (v i)^2 := by
    have hh := hv (u v).property
    have he := en v d
    change inner ℝ (u v) (u v) + d^2 * form V q hv (u v) (u v) = _ at he
    rw [ip, fq, Jform q hh hh] at he
    linarith only [he, (compareW hh).1, mul_nonneg (sq_nonneg d) (mul_nonneg hq (pair_nonneg (u v)))]
  refine ⟨⟨n, fun i => (e i).val, a, fun i => hv (e i).property, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    have hh := hv (e i).property
    have he := eig i (e i)
    rw [unit, mul_one, fq, Jform q hh hh] at he
    have hb := (compareW hh).2
    rw [← ip, unit] at hb
    rw [div_le_iff₀ capPos]
    nlinarith only [mul_le_mul_of_nonneg_left hb hq,
      mul_nonneg capPos.le (pair_nonneg (deriv (e i).val)),
      congrArg (fun t => t * cap) he]
  · intro f hf x
    let z : V := ⟨_, hs f hf⟩
    have hrep := congrArg (fun b : V => b.val x) (rep z)
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul, ip, Wsymm (e _) z, z] using hrep
  · intro f hf i
    let z : V := ⟨_, hs f hf⟩
    rw [Jsymm q f.property (hv (e i).property), Wsymm]
    exact eig i z
  · intro v x d
    rw [uv]
    exact (eval_bd (hv (u v).property) x d).trans (bound v d)
  · intro v x y
    rw [uv, uv]
    have hb := bound v 1
    simp only [one_pow, one_mul] at hb
    exact (osc_bd (hv (u v).property) x y).trans
      (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (pair_nonneg _)).trans
        hb) (abs_nonneg _))

namespace Ritz

variable {s : Finset tests} (P : Ritz q s)

def op (w : ℝ → ℝ) (y x : ℝ) := ∑ i, w (P.a i) * P.e i y * P.e i x

lemma pos (hq : 0 ≤ q) (i) : 0 ≤ P.a i :=
  (div_nonneg hq capPos.le).trans (P.lower i)

lemma bessel (hq : 0 ≤ q) (y : ℝ) :
    ∑ i, (P.e i y)^2 / (1+P.a i) ≤ 1 := by
  let v := fun i => P.e i y / (1+P.a i)
  have h := P.point v y 1
  simp only [one_pow, one_mul] at h
  have h₁ (i) : v i * P.e i y = (P.e i y)^2 / (1+P.a i) := by
    unfold v
    ring
  have h₂ (i) : (1+P.a i) * (v i)^2 = (P.e i y)^2 / (1+P.a i) := by
    have hp : 0 < 1 + P.a i := by linarith [P.pos hq i]
    unfold v
    field_simp
  simp_rw [h₁, h₂] at h
  nlinarith

lemma bound (hq : 0 ≤ q) {w : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hw : ∀ a, q/cap ≤ a → |w a| * (1+a) ≤ M) (y x : ℝ) :
    |P.op w y x| ≤ M ∧ ∀ z, (P.op w y x - P.op w y z)^2 ≤ |x-z| * M^2 := by
  let v := fun i => w (P.a i) * P.e i y
  have h : ∑ i, (1+P.a i) * (v i)^2 ≤ M^2 := by
    refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg M) (P.bessel hq y))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hp : 0 < 1 + P.a i := by linarith [P.pos hq i]
    rw [← mul_div_assoc, le_div_iff₀ hp]
    have hu := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hp.le)
      (hw _ (P.lower i)) 2
    rw [mul_pow, sq_abs] at hu
    unfold v
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (P.e i y))]
  constructor
  · exact le_of_sq_le_sq (by rw [sq_abs]; have hh := P.point v x 1; simp only [one_pow, one_mul] at hh; exact hh.trans h) hm
  · intro z
    exact (P.osc v x z).trans (mul_le_mul_of_nonneg_left h (abs_nonneg _))

lemma cont (w : ℝ → ℝ) (y : ℝ) : Continuous (P.op w y) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (ct (P.good i)))

lemma test (w : ℝ → ℝ) (y : ℝ) (hf : f ∈ tests) :
    pair f (P.op w y) = ∑ i, w (P.a i) * P.e i y * pair f (P.e i) := by
  simp only [pair, op, Finset.mul_sum, mul_left_comm (f _) (_ * P.e _ y)]
  rw [integral_finsetSum _ (fun i _ => (ti hf (ct (P.good i))).const_mul _)]
  simp only [integral_const_mul]

end Ritz

end Heat

end CylinderRebound

end

/-!
### Passing to all tests

Use one ultrafilter refining inclusion of finite sets of tests. Each individual
tested identity then holds eventually. Uniform bounds allow the limit to pass
through integrals against compactly supported functions.
-/

noncomputable section

namespace CylinderRebound
open Real Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Heat

variable {q : ℝ} {f g : ℝ → ℝ}

def U : Ultrafilter (Finset tests) := Ultrafilter.of atTop
abbrev L : Filter (Finset tests) := U
lemma eventually_mem (f : tests) : ∀ᶠ s in L, f ∈ s := by
  classical
  refine ((eventually_ge_atTop ({f} : Finset tests)).filter_mono (Ultrafilter.of_le _)).mono ?_
  intro s hs
  exact hs (Finset.mem_singleton_self _)

def grid (hq : 0 ≤ q) (s : Finset tests) := (ritz_exists hq s).some
def K (hq : 0 ≤ q) (w : ℝ → ℝ) (y x : ℝ) :=
  limUnder L (fun s => (grid hq s).op w y x)

structure Bd (q : ℝ) (w : ℝ → ℝ) (M : ℝ) : Prop where
  pos : 0 ≤ M
  bound : ∀ a, q / cap ≤ a → |w a| * (1+a) ≤ M

variable {M : ℝ} {w : ℝ → ℝ}

lemma limK (hq : 0 ≤ q) (hw : Bd q w M) (y x : ℝ) :
    Tendsto (fun s => (grid hq s).op w y x) L (𝓝 (K hq w y x)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨z, _, hz⟩ := (isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds'
    (U.map fun s => (grid hq s).op w y x) (by
      change ∀ᶠ s in L, (grid hq s).op w y x ∈ Icc (-M) M
      exact Eventually.of_forall fun s =>
        abs_le.mp ((grid hq s).bound hq hw.pos hw.bound y x).1)
  exact ⟨z, hz⟩

lemma Kbd (hq : 0 ≤ q) (hw : Bd q w M) (y x : ℝ) : |K hq w y x| ≤ M :=
  le_of_tendsto ((limK hq hw y x).abs)
    (Eventually.of_forall fun s => ((grid hq s).bound hq hw.pos hw.bound y x).1)

lemma Kosc (hq : 0 ≤ q) (hw : Bd q w M) (y x z : ℝ) :
    (K hq w y x - K hq w y z)^2 ≤ |x-z| * M^2 :=
  le_of_tendsto (((limK hq hw y x).sub (limK hq hw y z)).pow 2)
    (Eventually.of_forall fun s => ((grid hq s).bound hq hw.pos hw.bound y x).2 z)

lemma symmK (hq : 0 ≤ q) (w : ℝ → ℝ) (y x : ℝ) : K hq w y x = K hq w x y := by
  unfold K Ritz.op
  simp_rw [mul_assoc, mul_comm ((grid hq _).e _ y)]

lemma small {a x z ε : ℝ} (he : 0 < ε)
    (hd : dist x z < ε^2/(M^2+1)) (ha : a^2 ≤ |x-z| * M^2) : |a| < ε := by
  rw [Real.dist_eq, lt_div_iff₀ (by positivity : 0 < M^2+1)] at hd
  by_contra! hh
  nlinarith only [hd, ha, abs_nonneg (x-z), sq_abs a, pow_le_pow_left₀ he.le hh 2]

lemma Kcont (hq : 0 ≤ q) (hw : Bd q w M) (y : ℝ) : Continuous (K hq w y) := by
  apply Metric.continuous_iff.mpr
  intro x ε he
  exact ⟨ε^2/(M^2+1), by positivity, fun z hz => by
    rw [Real.dist_eq]
    exact small he hz (Kosc hq hw y z x)⟩

lemma limPair (hq : 0 ≤ q) (hw : Bd q w M) (y : ℝ) (hf : f ∈ tests) :
    Tendsto (fun s => pair f ((grid hq s).op w y)) L (𝓝 (pair f (K hq w y))) := by
  have hi := ((ct hf).integrable_of_hasCompactSupport (cc hf) (μ := volume)).abs
  let A := ∫ x, |f x|
  have ha : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε / (3 * (A+1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨S, _, hs, hc⟩ := Metric.finite_approx_of_totallyBounded
    (cc hf).isCompact.totallyBounded (δ^2/(M^2+1)) (by positivity)
  have hu : ∀ᶠ s in L, ∀ z ∈ S, dist ((grid hq s).op w y z) (K hq w y z) < δ :=
    (eventually_all_finite hs).mpr fun z _ =>
      (Metric.tendsto_nhds.mp (limK hq hw y z)) δ hd
  filter_upwards [hu] with s h
  rw [dist_eq_norm, pair, pair, ← integral_sub (ti hf ((grid hq s).cont w y))
    (ti hf (Kcont hq hw y))]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.mul_const (3*δ)) ?_) ?_
  · apply Eventually.of_forall
    intro x
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx : f x = 0
    · simp [hx]
    obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.mp (hc (subset_tsupport f hx))
    have h₁ := small hd (Metric.mem_ball.mp hz')
      (((grid hq s).bound hq hw.pos hw.bound y x).2 z)
    have h₂ := small hd (Metric.mem_ball.mp hz') (Kosc hq hw y x z)
    have h₃ := h z hz
    rw [Real.dist_eq] at h₃
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [abs_lt.mp h₁, abs_lt.mp h₂, abs_lt.mp h₃]
  · rw [integral_mul_const]
    change A*(3*δ) < ε
    unfold δ
    field_simp
    linarith

lemma Kpair (hq : 0 ≤ q) (hw : Bd q w M) (y : ℝ) (hf : f ∈ tests)
    {u : ℝ → ℝ} {N : ℝ} (hu : Bd q u N) (he : ∀ a, q/cap ≤ a → w a * a = u a) :
    pair (J q f) (K hq w y) = pair (W f) (K hq u y) := by
  apply tendsto_nhds_unique_of_eventuallyEq (limPair hq hw y (jt q hf))
    (limPair hq hu y (wt hf))
  filter_upwards [eventually_mem ⟨f,hf⟩] with s hs
  let P := grid hq s
  rw [P.test w y (jt q hf), P.test u y (wt hf)]
  apply Finset.sum_congr rfl
  intro i _
  rw [P.eqn ⟨f,hf⟩ hs i, ← he _ (P.lower i)]
  ring

def raiseTest (q : ℝ) (f : ℝ → ℝ) := fun x => f x + J q f x / coeff x

lemma raised (q : ℝ) (hf : f ∈ tests) : raiseTest q f ∈ tests := by
  change f + (fun x => J q f x / coeff x) ∈ tests
  apply tests.add_mem hf
  simp only [div_eq_mul_inv]
  exact ⟨(smooth (jt q hf)).mul (coeffSmooth.inv fun x => (cp x).ne'), (cc (jt q hf)).mul_right⟩

lemma raisedW (q : ℝ) (f : ℝ → ℝ) : W (raiseTest q f) = W f + J q f := by
  ext x
  simp only [W, raiseTest, Pi.add_apply, add_mul, div_mul_cancel₀ _ (cp x).ne']

lemma Ksmall (hq : 0 ≤ q) (hw : Bd q w M) (y : ℝ) (hf : f ∈ tests)
    {R : ℝ} (hr : 0 ≤ R) (he : ∀ a, q/cap ≤ a → |w a - 1| ≤ R * (1+a)) :
    |pair (W f) (K hq w y) - f y| ≤ R * ∫ x, |(W (raiseTest q f) + J q (raiseTest q f)) x| := by
  apply le_of_tendsto (((limPair hq hw y (wt hf)).sub_const (f y)).abs)
  have hu := raised q hf
  filter_upwards [eventually_mem ⟨f,hf⟩, eventually_mem ⟨_,hu⟩] with s hs hs'
  let P := grid hq s
  let v := fun a => (w a - 1) / (1+a) / (1+a)
  have hv : Bd q v R := by
    refine ⟨hr, fun a ha => ?_⟩
    have h : 0 < 1+a := by linarith [div_nonneg hq capPos.le]
    unfold v
    rw [abs_div, abs_of_pos h, div_mul_cancel₀ _ h.ne', abs_div, abs_of_pos h, div_le_iff₀ h]
    exact he a ha
  have hf' := tests.add_mem (wt hu) (jt q hu)
  have heq : pair (W f) (P.op w y) - f y = pair (W (raiseTest q f) + J q (raiseTest q f)) (P.op v y) := by
    rw [P.test w y (wt hf), P.test v y hf']
    have hex := P.expand ⟨f,hf⟩ hs y
    change ∑ i, pair (W f) (P.e i) * P.e i y = f y at hex
    rw [← hex, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pair_add (wt hu) (jt q hu) (ct (P.good i)),
      P.eqn ⟨_,hu⟩ hs' i, raisedW, pair_add (wt hf) (jt q hf) (ct (P.good i)), P.eqn ⟨f,hf⟩ hs i]
    have hi : 0 < 1+P.a i := by linarith [P.pos hq i]
    unfold v
    field_simp
  rw [heq, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le
    (((ct hf').integrable_of_hasCompactSupport (cc hf')).abs.const_mul _)
  apply Eventually.of_forall
  intro x
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (P.bound hq hr hv.bound y x).1 (abs_nonneg _)

def heat (m : ℕ) (t a : ℝ) := a^m * exp (-t*a)

lemma root_bound (hq : 0 ≤ q) (s : Finset tests) {t : ℝ} (ht : 0 < t)
    (y x : ℝ) : |(grid hq s).op (heat 0 t) y x| ≤ (√t)⁻¹ := by
  let P := grid hq s
  let v (i : Fin P.n) := heat 0 t (P.a i) * P.e i y
  have h (z : ℝ) : √t * (P.op (heat 0 t) y z)^2 ≤ P.op (heat 0 t) y y := by
    refine (P.point v z (√t)).trans ?_
    apply Finset.sum_le_sum
    intro i _
    simp only [v, heat, pow_zero, one_mul, sq_sqrt ht.le]
    have hex : (1 + t * P.a i) * exp (-t * P.a i) ≤ 1 := by
      rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul, add_comm]
      exact add_one_le_exp _
    have h' := mul_le_mul_of_nonneg_right hex (mul_nonneg
      (exp_pos (-t*P.a i)).le (sq_nonneg (P.e i y)))
    linarith only [h']
  have hp := sqrt_pos.mpr ht
  have hd : P.op (heat 0 t) y y ≤ (√t)⁻¹ := by
    by_contra! hn
    have hu : 1 < P.op (heat 0 t) y y * √t := (inv_lt_iff_one_lt_mul₀ hp).mp hn
    have hz := (inv_pos.mpr hp).trans hn
    nlinarith only [h y, mul_lt_mul_of_pos_right hu hz]
  apply le_of_sq_le_sq _ (inv_pos.mpr hp).le
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ hp
  rw [sq ((√t)⁻¹), ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  exact (h x).trans hd

end Heat

end CylinderRebound

end

/-!
### Heat evolution in one angular mode

The spectral weights are powers of the eigenvalue times its heat exponential.
Changing the power controls a time derivative. The tested equation recovers
two spatial derivatives and gives the classical equation for each mode.
-/

noncomputable section

namespace CylinderRebound
open Real Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Heat

variable {q a b t : ℝ} {w f g : ℝ → ℝ}

def H (m : ℕ) (b : ℝ) : ℝ := (m.factorial : ℝ) / b^m
def maj (m : ℕ) (b q : ℝ) := (H m b + H (m+1) b) * exp (-b * (q/cap))

lemma Hb (m : ℕ) (hb : 0 < b) (ha : 0 ≤ a) : a^m * exp (-b*a) ≤ H m b := by
  have h := pow_div_factorial_le_exp _ (mul_nonneg hb.le ha) m
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  unfold H
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith only [h]

lemma heatBd (hq : 0 ≤ q) (m : ℕ) (hb : 0 < b) (ht : 2*b ≤ t) :
    Bd q (heat m t) (maj m b q) := by
  refine ⟨by unfold maj H; positivity, ?_⟩
  intro a ha
  have hp := (div_nonneg hq capPos.le).trans ha
  have he : exp (-t*a) ≤ exp (-b*a) * exp (-b*(q/cap)) := by
    rw [← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right ht hp, mul_le_mul_of_nonneg_left ha hb.le]
  unfold heat maj
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ a^m * (exp (-b*a) * exp (-b*(q/cap))) * (1+a) := by gcongr
    _ = (a^m * exp (-b*a) + a^(m+1) * exp (-b*a)) * exp (-b*(q/cap)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add (Hb m hb hp) (Hb _ hb hp)) (exp_pos _).le

lemma hb' (hq : 0 ≤ q) (m : ℕ) (ht : 0 < t) :
    Bd q (heat m t) (maj m (t/2) q) := heatBd hq m (by positivity) (by linarith)

def k (hq : 0 ≤ q) (m : ℕ) (t y x : ℝ) := K hq (heat m t) y x

lemma kc (hq : 0 ≤ q) (m : ℕ) (ht : 0 < t) (y : ℝ) : Continuous (k hq m t y) :=
  Kcont hq (hb' hq m ht) y

lemma kb (hq : 0 ≤ q) (m : ℕ) (hb : 0 < b) (ht : 2*b ≤ t) (y x : ℝ) :
    |k hq m t y x| ≤ maj m b q :=
  Kbd hq (heatBd hq m hb ht) y x

lemma kr (hq : 0 ≤ q) (ht : 0 < t) (y x : ℝ) :
    |k hq 0 t y x| ≤ (√t)⁻¹ :=
  le_of_tendsto (limK hq (hb' hq 0 ht) y x).abs (Eventually.of_forall fun s =>
    root_bound hq s ht y x)

lemma kw (hq : 0 ≤ q) (m : ℕ) (ht : 0 < t) (y : ℝ) (hf : f ∈ tests) :
    pair (J q f) (k hq m t y) = pair (W f) (k hq (m+1) t y) :=
  Kpair hq (hb' hq m ht) y hf (hb' hq (m+1) ht) fun _ _ => by unfold heat; ring

def errorSize (q : ℝ) (f : ℝ → ℝ) :=
  ∫ x, |(W (raiseTest q f) + J q (raiseTest q f)) x|

lemma k0 (hq : 0 ≤ q) (ht : 0 < t) (y : ℝ) (hf : f ∈ tests) :
    |pair (W f) (k hq 0 t y) - f y| ≤ t * errorSize q f := by
  apply Ksmall hq (hb' hq 0 ht) y hf ht.le
  intro a ha
  have h := (div_nonneg hq capPos.le).trans ha
  rw [heat, pow_zero, one_mul, abs_of_nonpos (sub_nonpos.mpr
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) h)))]
  linarith [add_one_le_exp (-t*a)]

lemma heatD (m : ℕ) (t a : ℝ) :
    HasDerivAt (fun s => heat m s a) (-heat (m+1) t a) t := by
  have h := (((hasDerivAt_id' t).neg.mul_const a).exp).const_mul (a^m)
  convert h using 1 <;> try rfl
  unfold heat
  simp only [Pi.neg_apply]
  ring

lemma gridD (hq : 0 ≤ q) (s : Finset tests) (m : ℕ) (t y x : ℝ) :
    HasDerivAt (fun u => (grid hq s).op (heat m u) y x)
      (-(grid hq s).op (heat (m+1) t) y x) t := by
  unfold Ritz.op
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [neg_mul] using
    (((heatD m t ((grid hq s).a i)).mul_const ((grid hq s).e i y)).mul_const ((grid hq s).e i x))

lemma limitDeriv {ι : Type} {l : Filter ι} [l.NeBot]
    {u v : ι → ℝ → ℝ} {F G : ℝ → ℝ}
    (hd : ∀ i t, HasDerivAt (u i) (v i t) t)
    (hu : ∀ t > 0, Tendsto (fun i => u i t) l (𝓝 (F t)))
    (hv : ∀ t > 0, Tendsto (fun i => v i t) l (𝓝 (G t)))
    {C : ℝ} (hc : 0 ≤ C) (hb : 0 < b)
    (hl : ∀ i s, b ≤ s → ∀ r, b ≤ r → dist (v i s) (v i r) ≤ C * dist s r)
    (ht : b < t) :
    HasDerivAt F (G t) t := by
  apply hasDerivAt_of_tendstoUniformlyOnFilter (f := u) (f' := v) (l := l)
    (g' := G) _ (Eventually.of_forall fun z => hd z.1 z.2)
    (eventually_of_mem (lt_mem_nhds (hb.trans ht)) hu)
  apply Metric.tendstoUniformlyOnFilter_iff.mpr
  intro ε he
  refine eventually_prod_iff.mpr ⟨_, Metric.tendsto_nhds.mp (hv t (hb.trans ht))
    (ε/3) (by positivity), _, inter_mem (lt_mem_nhds ht)
    (Metric.ball_mem_nhds t (show 0 < ε/(3*(C+1)) by positivity)), ?_⟩
  intro i hi z hz
  have hs : b < z := hz.1
  have hh : dist z t < ε/(3*(C+1)) := Metric.mem_ball.mp hz.2
  rw [lt_div_iff₀ (by positivity)] at hh
  have h₀ := le_of_tendsto ((hv z (hb.trans hs)).dist (hv t (hb.trans ht)))
    (Eventually.of_forall fun i => hl i z hs.le t ht.le)
  have h₁ := hl i z hs.le t ht.le
  have hi' : dist (v i t) (G t) < ε/3 := hi
  refine lt_of_le_of_lt (dist_triangle _ (G t) _) ?_
  rw [dist_comm (G t)]
  linarith [dist_triangle (v i z) (v i t) (G t), dist_nonneg (x := z) (y := t)]

lemma kt (hq : 0 ≤ q) (m : ℕ) (ht : 0 < t) (y x : ℝ) :
    HasDerivAt (fun s => k hq m s y x) (-k hq (m+1) t y x) t := by
  let b := t/2
  have hb : 0 < b := by unfold b; positivity
  have hv := heatBd hq (m+2) (b := b/2) (t := b) (by positivity) (by linarith)
  refine limitDeriv (l := L) (G := fun u => -k hq (m+1) u y x)
    (u := fun s u => (grid hq s).op (heat m u) y x)
    (v := fun s u => -(grid hq s).op (heat (m+1) u) y x)
    (fun s u => gridD hq s m u y x)
    (fun u hu => limK hq (hb' hq m hu) y x)
    (fun u hu => (limK hq (hb' hq (m+1) hu) y x).neg)
    hv.pos hb ?_ (by unfold b; linarith)
  intro s u hu r hr
  rw [dist_eq_norm, dist_eq_norm]
  apply (convex_Ici b).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (gridD hq s (m+1) z y x).neg.differentiableAt) _ hr hu
  intro z hz
  have hw := heatBd hq (m+2) (b := b/2) (t := z) (by positivity)
    (by linarith [mem_Ici.mp hz])
  rw [((gridD hq s (m+1) z y x).neg).deriv, neg_neg, Real.norm_eq_abs]
  exact ((grid hq s).bound hq hw.pos hw.bound y x).1

lemma klim {ι : Type} {l : Filter ι} {T Y X : ι → ℝ} {x y : ℝ}
    (hq : 0 ≤ q) (m : ℕ) (ht : 0 < t) (ht' : Tendsto T l (𝓝 t))
    (hy : Tendsto Y l (𝓝 y)) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => k hq m (T i) (Y i) (X i)) l (𝓝 (k hq m t y x)) := by
  have hh := ((kt hq m ht y x).continuousAt.tendsto.comp ht')
  have hb : 0 < t/4 := by positivity
  let C := maj m (t/4) q
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let d := (ε/3)^2 / (C^2+1)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [Metric.tendsto_nhds.mp hh (ε/3) (by positivity),
    ht'.eventually (lt_mem_nhds (show 2*(t/4) < t by linarith)),
    Metric.tendsto_nhds.mp hy d hd, Metric.tendsto_nhds.mp hx d hd] with i hi hi' h₁ h₂
  have hw := heatBd hq m hb hi'.le
  have hu := small (show 0 < ε/3 by positivity) h₂ (Kosc hq hw (Y i) (X i) x)
  have hv := small (show 0 < ε/3 by positivity) h₁ (Kosc hq hw x (Y i) y)
  rw [symmK hq _ x (Y i), symmK hq _ x y] at hv
  change dist (k hq m (T i) y x) _ < _ at hi
  rw [Real.dist_eq] at hi ⊢
  unfold k at *
  rw [abs_lt]
  constructor <;> linarith only [abs_lt.mp hi, abs_lt.mp hu, abs_lt.mp hv]

lemma kxy (hq : 0 ≤ q) (m : ℕ) (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ => k hq m t p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact klim hq m ht tendsto_const_nhds continuousAt_fst continuousAt_snd

variable {q t : ℝ} {f g : ℝ → ℝ}

/-- Recover the classical second derivative from the tested equation. -/
lemma classicalD (hf : Continuous f) (hg : Continuous g)
    (hw : ∀ v ∈ tests, pair (deriv (deriv v)) f = pair v g) :
    (∀ x, HasDerivAt f (deriv f x) x) ∧ ∀ x, HasDerivAt (deriv f) (g x) x := by
  have hi := antiderD hg
  have hc := continuous_iff_continuousAt.mpr fun x => (hi x).continuousAt
  have hj := antiderD hc
  have hc' := continuous_iff_continuousAt.mpr fun x => (hj x).continuousAt
  have hz (v : ℝ → ℝ) (h : ContDiff ℝ ∞ v) (h' : HasCompactSupport v) :
      (∫ x, deriv (deriv v) x * (f x - antider (antider g) x)) = 0 := by
    have hv : v ∈ tests := ⟨h, h'⟩
    simp_rw [mul_sub]
    rw [integral_sub (ti (dt (dt hv)) hf) (ti (dt (dt hv)) hc'),
      parts (smooth (dt hv)) (cc (dt hv)) hj hc, parts h h' hi hg, neg_neg]
    exact sub_eq_zero.mpr (hw v hv)
  obtain ⟨a,b,he⟩ := affineOfWeak (hf.sub hc') hz
  simp only [Pi.sub_apply] at he
  have he' : f = fun x => antider (antider g) x + (a*x+b) :=
    funext fun x => by linarith [he x]
  have hh (x : ℝ) : HasDerivAt f (antider g x + a) x := by
    rw [he']
    simpa only [mul_one] using! (hj x).add (((hasDerivAt_id' x).const_mul a).add_const b)
  have heq : deriv f = fun x => antider g x + a := funext fun x => (hh x).deriv
  rw [heq]
  exact ⟨hh, fun x => (hi x).add_const a⟩

lemma modeD (q : ℝ) (hf : Continuous f) (hg : Continuous g)
    (hw : ∀ v ∈ tests, pair (J q v) f = pair (W v) g) :
    (∀ x, HasDerivAt f (deriv f x) x) ∧
    ∀ x, HasDerivAt (deriv f) (q * f x - coeff x * g x) x := by
  apply classicalD (g := fun x => q * f x - coeff x * g x) hf ((continuous_const.mul hf).sub (coeffSmooth.continuous.mul hg))
  intro v hv
  have h := hw v hv
  unfold pair J W at *
  simp only [sub_mul, mul_assoc] at h
  rw [integral_sub ((ti hv hf).const_mul q) (ti (dt (dt hv)) hf), integral_const_mul] at h
  simp only [mul_sub, mul_left_comm (v _) q]
  rw [integral_sub ((ti hv hf).const_mul q) (ti (g := fun x => coeff x * g x) hv (coeffSmooth.continuous.mul hg)),
    integral_const_mul]
  linarith only [h]

lemma kx (hq : 0 ≤ q) (m : ℕ) (ht : 0 < t) (y : ℝ) :
    (∀ x, HasDerivAt (k hq m t y) (deriv (k hq m t y) x) x) ∧
    ∀ x, HasDerivAt (deriv (k hq m t y))
      (q * k hq m t y x - coeff x * k hq (m+1) t y x) x :=
  modeD q (kc hq m ht y) (kc hq (m+1) ht y) fun _ h => kw hq m ht y h

def act (hq : 0 ≤ q) (f : ℝ → ℝ) (m : ℕ) (t y : ℝ) :=
  pair f (k hq m t y)

lemma actSwap (hq : 0 ≤ q) (hf : f ∈ tests) (hg : g ∈ tests) (m : ℕ) (ht : 0 < t) :
    pair g (act hq f m t) = pair f (act hq g m t) := by
  unfold act pair
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap_of_hasCompactSupport
    (f := fun x y => g x * (f y * k hq m t x y))]
  · apply integral_congr_ae
    filter_upwards with y
    apply integral_congr_ae
    filter_upwards with x
    rw [mul_left_comm]
    unfold k
    rw [symmK hq _ x y]
  · exact ((ct hg).comp continuous_fst).mul
      (((ct hf).comp continuous_snd).mul (kxy hq m ht))
  · apply HasCompactSupport.of_support_subset_isCompact ((cc hg).isCompact.prod (cc hf).isCompact)
    intro z hz
    change g z.1 * (f z.2 * k hq m t z.1 z.2) ≠ 0 at hz
    exact ⟨subset_tsupport g (left_ne_zero_of_mul hz),
      subset_tsupport f (left_ne_zero_of_mul (right_ne_zero_of_mul hz))⟩

lemma actCont (hq : 0 ≤ q) (hf : f ∈ tests) (m : ℕ) (ht : 0 < t) :
    Continuous (act hq f m t) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  apply continuousAt_of_dominated (F := fun z x => f x * k hq m t z x)
    (bound := fun x => |f x| * maj m (t/2) q)
  · exact Eventually.of_forall fun z => (ti hf (kc hq m ht z)).aestronglyMeasurable
  · exact Eventually.of_forall fun z => Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Kbd hq (hb' hq m ht) z x) (abs_nonneg _)
  · exact ((ct hf).integrable_of_hasCompactSupport (cc hf)).abs.mul_const _
  · exact Eventually.of_forall fun x => continuousAt_const.mul
      (klim hq m ht tendsto_const_nhds tendsto_id tendsto_const_nhds)

lemma actD (hq : 0 ≤ q) (hf : f ∈ tests) (m : ℕ) (ht : 0 < t) :
    (∀ x, HasDerivAt (act hq f m t) (deriv (act hq f m t) x) x) ∧
    ∀ x, HasDerivAt (deriv (act hq f m t))
      (q * act hq f m t x - coeff x * act hq f (m+1) t x) x := by
  apply modeD q (actCont hq hf m ht) (actCont hq hf (m+1) ht)
  intro v h
  rw [actSwap hq hf (jt q h) m ht, actSwap hq hf (wt h) (m+1) ht]
  exact congrArg (pair f) (funext fun y => kw hq m ht y h)

lemma actT (hq : 0 ≤ q) (hf : f ∈ tests) (m : ℕ) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun s => act hq f m s y) (-act hq f (m+1) t y) t := by
  unfold act pair
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => f x * k hq m s y x)
    (F' := fun s x => -(f x * k hq (m+1) s y x))
    (lt_mem_nhds (show t/2 < t by linarith)) ?_ (ti hf (kc hq m ht y))
    (ti hf (kc hq (m+1) ht y)).neg.aestronglyMeasurable ?_
    (((ct hf).integrable_of_hasCompactSupport (cc hf)).abs.mul_const
      (maj (m+1) (t/4) q)) ?_).2
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact (ti hf (kc hq m hs y)).aestronglyMeasurable
  · filter_upwards with x s hs
    rw [norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (kb hq _ (by positivity) (by linarith) _ _)
      (abs_nonneg _)
  · filter_upwards with x s hs
    simpa only [mul_neg] using
      (kt hq m (show 0 < s by linarith) y x).const_mul (f x)

end Heat

end CylinderRebound

end

/-!
### A maximum principle on the covering plane

Add a growing quadratic barrier before taking a minimum. This gives positivity
for the finite angular evolutions on the whole noncompact plane.
-/

noncomputable section

namespace CylinderRebound
open Real Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Heat

/-- One-variable classical second derivative, with global first derivative. -/
def Twice (f : ℝ → ℝ) (v x : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ s, HasDerivAt f (g s) s) ∧ HasDerivAt g v x

variable {f g : ℝ → ℝ} {x a b c : ℝ}

lemma Twice.const (c x : ℝ) : Twice (fun _ => c) 0 x :=
  ⟨_, fun z => hasDerivAt_const z c, hasDerivAt_const x 0⟩

lemma Twice.add (h : Twice f a x) (h' : Twice g b x) :
    Twice (fun s => f s + g s) (a+b) x := by
  obtain ⟨u,hu,hv⟩ := h
  obtain ⟨w,hw,hz⟩ := h'
  exact ⟨fun s => u s + w s, fun z => (hu z).add (hw z), hv.add hz⟩

lemma Twice.sub (h : Twice f a x) (h' : Twice g b x) :
    Twice (fun s => f s - g s) (a-b) x := by
  obtain ⟨u,hu,hv⟩ := h
  obtain ⟨w,hw,hz⟩ := h'
  exact ⟨fun s => u s - w s, fun z => (hu z).sub (hw z), hv.sub hz⟩

lemma Twice.mul (h : Twice f a x) (c : ℝ) :
    Twice (fun s => c * f s) (c*a) x := by
  obtain ⟨u,hu,hv⟩ := h
  exact ⟨fun s => c * u s, fun z => (hu z).const_mul c, hv.const_mul c⟩

lemma Twice.sum {ι : Type} {s : Finset ι} {F : ι → ℝ → ℝ} {v : ι → ℝ}
    (h : ∀ i, Twice (F i) (v i) x) :
    Twice (fun r => ∑ i ∈ s, F i r) (∑ i ∈ s, v i) x := by
  unfold Twice at h
  choose G hg hd using h
  exact ⟨fun r => ∑ i ∈ s, G i r, fun z => HasDerivAt.fun_sum fun i _ => hg i z,
    HasDerivAt.fun_sum fun i _ => hd i⟩

lemma Twice.nonneg (h : Twice f a x) (hm : ∀ y, f x ≤ f y) : 0 ≤ a := by
  obtain ⟨g,hg,ha⟩ := h
  have hx : IsLocalMin f x := Eventually.of_forall hm
  have hz := hx.hasDerivAt_eq_zero (hg x)
  by_contra! hn
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp ha).2
  obtain ⟨u,hu,h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp (ht (gt_mem_nhds hn)))
  obtain ⟨y,hy,hy'⟩ := exists_between (mem_Ioi.mp hu)
  obtain ⟨z,hz',he⟩ := exists_hasDerivAt_eq_slope f g hy
    (continuous_iff_continuousAt.mpr fun r => (hg r).continuousAt).continuousOn
    (fun r _ => hg r)
  have hg' : slope g x z < 0 := h ⟨hz'.1, hz'.2.trans hy'⟩
  rw [slope_def_field, hz, sub_zero] at hg'
  exact (not_lt_of_ge (div_nonneg (he.symm ▸
    div_nonneg (sub_nonneg.mpr (hm y)) (sub_pos.mpr hy).le : 0 ≤ g z)
    (sub_pos.mpr hz'.1).le)) hg'

lemma left_d (h : HasDerivAt f a x) (hx : 0 < x)
    (hm : ∀ y, 0 < y → y ≤ x → f x ≤ f y) : a ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)] with y hy hy'
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm y hy' (mem_Iio.mp hy).le))
    (sub_nonpos.mpr (mem_Iio.mp hy).le)

def Super (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, ∀ x z, ∃ a b c : ℝ, HasDerivAt (fun r => u r x z) a t ∧
    Twice (fun r => u t r z) b x ∧ Twice (u t x) c z ∧ b+c ≤ coeff x * a

lemma barrier (t x z d : ℝ) : Twice (fun r => d * (1+r^2+z^2+5*t)) (d*2) x ∧
    Twice (fun r => d * (1+x^2+r^2+5*t)) (d*2) z := by
  have hp (y : ℝ) : Twice (fun r => r^2) 2 y := by
    refine ⟨fun r => 2*r, fun r => ?_, ?_⟩
    · simpa using! (hasDerivAt_id' r).pow 2
    · simpa using! (hasDerivAt_id' y).const_mul 2
  constructor
  · simpa only [zero_add, add_zero] using
      (((((Twice.const 1 x).add (hp x)).add (Twice.const (z^2) x)).add
        (Twice.const (5*t) x)).mul d)
  · simpa only [zero_add, add_zero] using
      ((((Twice.const (1+x^2) z).add (hp z)).add (Twice.const (5*t) z)).mul d)

lemma noMin {u : ℝ → ℝ → ℝ → ℝ} (h : Super u)
    {t x z d : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hm : ∀ r, 0 < r → r ≤ t → ∀ y w, u t x z + d*(1+x^2+z^2+5*t) ≤
      u r y w + d*(1+y^2+w^2+5*r)) : False := by
  obtain ⟨a,b,c,ha,hb,hc,hs⟩ := h t ht x z
  obtain ⟨h₁,h₂⟩ := barrier t x z d
  have hi := (hb.add h₁).nonneg (fun y => hm t ht le_rfl y z)
  have hj := (hc.add h₂).nonneg (fun w => hm t ht le_rfl x w)
  have hl := left_d (ha.add ((((hasDerivAt_id' t).const_mul 5).const_add
    (1+x^2+z^2)).const_mul d)) ht fun r hr hr' => hm r hr hr' x z
  linarith only [hi, hj, hs, hd, mul_le_mul_of_nonneg_left hl (cp x).le,
    mul_le_mul_of_nonneg_left (coeffLower x) hd.le]

def Reg (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → ContinuousAt (fun z : ℝ × ℝ × ℝ =>
    u z.1 z.2.1 z.2.2) p

def Growth (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ t > 0, ∀ x z, -(t*C) ≤ u t x z

theorem positive {u : ℝ → ℝ → ℝ → ℝ} (h : Super u) (hc : Reg u) (hg : Growth u)
    {t : ℝ} (ht : 0 < t) (x z : ℝ) : 0 ≤ u t x z := by
  by_contra! hn
  obtain ⟨C,hC⟩ := hg
  let d := -u t x z / (2*(1+x^2+z^2+5*t))
  have hd : 0 < d := by unfold d; have := neg_pos.mpr hn; positivity
  let v := fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2 + d*(1+p.2.1^2+p.2.2^2+5*p.1)
  have hv : v (t,x,z) < 0 := by
    change u t x z + d*(1+x^2+z^2+5*t) < 0
    unfold d
    field_simp
    linarith
  let a := d / (|C|+1)
  have ha : 0 < a := by unfold a; positivity
  let R := √(t * (|C|+1) / d)
  let D := Icc a t ×ˢ Icc (-R) R ×ˢ Icc (-R) R
  have inside (r : ℝ) (hr : 0 < r) (hr' : r ≤ t) (y w : ℝ) (hy : v (r,y,w) < 0) :
      (r,y,w) ∈ D := by
    change u r y w + d*(1+y^2+w^2+5*r) < 0 at hy
    have hb : d*(1+y^2+w^2+5*r) < r * (|C|+1) := by
      linarith only [hy, hC r hr y w, mul_le_mul_of_nonneg_left (le_abs_self C) hr.le, hr]
    have h₀ : 1+y^2+w^2+5*r < t * (|C|+1) / d := by
      rw [lt_div_iff₀ hd, mul_comm]
      exact hb.trans_le (mul_le_mul_of_nonneg_right hr' (by positivity))
    have h₁ : a ≤ r := by
      unfold a
      rw [div_le_iff₀ (by positivity : 0 < |C|+1)]
      nlinarith [mul_nonneg hd.le (sq_nonneg y), mul_nonneg hd.le (sq_nonneg w)]
    have bd (b : ℝ) (h : b^2 ≤ t * (|C|+1) / d) : b ∈ Icc (-R) R := by
      have := sqrt_le_sqrt h
      rw [sqrt_sq_eq_abs] at this
      exact abs_le.mp this
    exact ⟨⟨h₁,hr'⟩, bd y (by nlinarith), bd w (by nlinarith)⟩
  have hD : IsCompact D := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hct : ContinuousOn v D := by
    intro p hp
    have hu := hc p (ha.trans_le hp.1.1)
    apply ContinuousAt.continuousWithinAt
    unfold v
    exact hu.add (by fun_prop)
  have hm := inside t ht le_rfl x z hv
  obtain ⟨⟨r,y,w⟩,hr,hmin⟩ := hD.exists_isMinOn ⟨_,hm⟩ hct
  have hneg : v (r,y,w) < 0 := (hmin hm).trans_lt hv
  apply noMin (x := y) (z := w) h (ha.trans_le hr.1.1) hd
  intro s hs hs' i j
  by_cases hj : v (s,i,j) < 0
  · exact hmin (inside s hs (hs'.trans hr.1.2) i j hj)
  · exact hneg.le.trans (le_of_not_gt hj)

structure Supersolution (u : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  smoothTime : Reg u
  super : Super u
  init : ∃ C : ℝ, ∀ t > 0, ∀ x z, f x z - t*C ≤ u t x z

namespace Supersolution

variable {u v : ℝ → ℝ → ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

lemma add (h : Supersolution u f) (j : Supersolution v g) :
    Supersolution (fun t x z => u t x z + v t x z) (fun x z => f x z + g x z) := by
  refine ⟨fun p hp => (h.smoothTime p hp).add (j.smoothTime p hp), ?_, ?_⟩
  · intro t ht x z
    obtain ⟨a,b,c,ha,hb,hc,hs⟩ := h.super t ht x z
    obtain ⟨r,s,w,hr,hs',hw,hv⟩ := j.super t ht x z
    exact ⟨_,_,_,ha.add hr, hb.add hs', hc.add hw, by linarith⟩
  · obtain ⟨A,hA⟩ := h.init
    obtain ⟨B,hB⟩ := j.init
    exact ⟨A+B, fun t ht x z => by linarith [hA t ht x z, hB t ht x z]⟩

lemma sum {ι : Type} (s : Finset ι) {u : ι → ℝ → ℝ → ℝ → ℝ} {f : ι → ℝ → ℝ → ℝ}
    (h : ∀ i, Supersolution (u i) (f i)) :
    Supersolution (fun t x z => ∑ i ∈ s, u i t x z) (fun x z => ∑ i ∈ s, f i x z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ _ => continuousAt_const, ?_, ⟨0, by simp⟩⟩
    exact fun t _ x z => ⟨_,_,_,hasDerivAt_const t 0, Twice.const 0 x, Twice.const 0 z, by simp⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

lemma nonneg (h : Supersolution u f) (hf : ∀ x z, 0 ≤ f x z) {t : ℝ} (ht : 0 < t)
    (x z : ℝ) : 0 ≤ u t x z := by
  obtain ⟨C,hC⟩ := h.init
  exact positive h.super h.smoothTime
    ⟨C, fun r hr y w => by linarith [hf y w, hC r hr y w]⟩ ht x z

end Supersolution

variable {q t : ℝ} {f : ℝ → ℝ}

def nu (n : ℕ) := (n:ℝ) * (2*π)
def freq (n : ℕ) := nu n ^ 2
lemma freq0 (n : ℕ) : 0 ≤ freq n := sq_nonneg _

def mult (n : ℕ) : ℝ := if n = 0 then 1 else 2
def wave (n : ℕ) (z : ℝ) := mult n * cos (nu n * z)

lemma waveBd (n : ℕ) (z : ℝ) : |wave n z| ≤ 2 := by
  rw [wave, abs_mul]
  have hm : |mult n| ≤ 2 := by unfold mult; split <;> norm_num
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hm

lemma waveD (n : ℕ) (z : ℝ) : Twice (wave n) (-freq n * wave n z) z := by
  have hd (x : ℝ) : HasDerivAt (fun s => nu n * s) (nu n) x := by
    simpa using! (hasDerivAt_id' x).const_mul (nu n)
  refine ⟨fun x => mult n * (-sin (nu n*x) * nu n),
    fun x => ((hd x).cos.const_mul _), ?_⟩
  have h := ((hd z).sin.neg.mul_const (nu n)).const_mul (mult n)
  convert h using 1 <;> try rfl
  unfold wave freq
  ring

def action (n : ℕ) (f : ℝ → ℝ) (t x : ℝ) := act (freq0 n) (W f) 0 t x

lemma actReg (hq : 0 ≤ q) (hf : f ∈ tests) :
    Reg (fun t x _ => act hq f 0 t x) := by
  intro p hp
  apply continuousAt_of_dominated
    (F := fun z : ℝ × ℝ × ℝ => fun y => f y * k hq 0 z.1 z.2.1 y)
    (bound := fun y => |f y| * maj 0 (p.1/4) q)
  · filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with z hz
    exact (ti hf (kc hq 0 hz z.2.1)).aestronglyMeasurable
  · filter_upwards [continuousAt_fst.eventually
      (lt_mem_nhds (show 2*(p.1/4) < p.1 by linarith))] with z hz
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (kb hq _ (by positivity) hz.le _ _) (abs_nonneg _)
  · exact ((ct hf).integrable_of_hasCompactSupport (cc hf)).abs.mul_const _
  · exact Eventually.of_forall fun y => continuousAt_const.mul
      (klim hq 0 hp continuousAt_fst (continuousAt_snd.fst) tendsto_const_nhds)

lemma waveSol (hf : f ∈ tests) (n : ℕ) :
    Supersolution (fun t x z => wave n z * action n f t x) (fun x z => wave n z * f x) := by
  constructor
  · intro p hp
    have hw : Continuous (wave n) := by unfold wave; fun_prop
    exact (hw.continuousAt.comp continuousAt_snd.snd).mul
      (actReg (freq0 n) (wt hf) p hp)
  · intro t ht x z
    have ht' := actT (freq0 n) (wt hf) 0 ht x
    obtain ⟨hd,hd'⟩ := actD (freq0 n) (wt hf) 0 ht
    have h₂ : Twice (action n f t) _ x := ⟨_, hd, hd' x⟩
    have hz := (waveD n z).mul (action n f t x)
    rw [show (fun s => action n f t x * wave n s) = fun s => wave n s * action n f t x
      by ext; ring] at hz
    refine ⟨_,_,_, ht'.const_mul (wave n z), h₂.mul (wave n z), hz, ?_⟩
    unfold action
    exact le_of_eq (by ring)
  · refine ⟨2 * errorSize (freq n) f, fun t ht x z => ?_⟩
    have h := k0 (freq0 n) ht x hf
    have hb := mul_le_mul (waveBd n z) h (abs_nonneg _) (by norm_num)
    rw [← abs_mul, abs_le] at hb
    unfold action act
    linarith only [hb.1]

end Heat

end CylinderRebound

end

/-!
### Positivity via Fejér means

Start with nonnegative axial tests times a Fejér kernel in the angle. Pass
from their evolutions to pointwise positivity, then take the Cesàro limit.
-/

noncomputable section

namespace CylinderRebound
open Real Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Heat

variable {q t : ℝ} {f : ℝ → ℝ}

lemma testPositive (hc : Continuous f)
    (h : ∀ g ∈ tests, (∀ x, 0 ≤ g x) → 0 ≤ pair (W g) f) (x : ℝ) : 0 ≤ f x := by
  by_contra! hx
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt (gt_mem_nhds hx))
  let g : ContDiffBump x := ⟨r/2,r,by positivity, by linarith⟩
  have hg : (g : ℝ → ℝ) ∈ tests := ⟨g.contDiff, g.hasCompactSupport⟩
  have hn : 0 ≤ fun y => -(W g y * f y) := by
    intro y
    change 0 ≤ -(g y * coeff y * f y)
    by_cases hz : g y = 0
    · simp [hz]
    have hs : y ∈ Function.support g := hz
    rw [g.support_eq] at hs
    have ha : f y < 0 := he hs
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg g.nonneg (cp y).le) ha.le)
  have ho : -(W g x * f x) ≠ 0 := by
    have hz : g x = 1 := g.one_of_mem_closedBall (Metric.mem_closedBall_self g.rIn_pos.le)
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by rw [hz]; norm_num) (cp x).ne') hx.ne)
  have hi := integral_pos_of_integrable_nonneg_nonzero
    ((ct (wt hg)).mul hc).neg (ti (wt hg) hc).neg hn ho
  simp only [Pi.neg_apply, Pi.mul_apply, integral_neg] at hi
  exact (neg_pos.mp hi).not_ge (h _ hg g.nonneg')

lemma fejer (N : ℕ) (z : ℝ) :
    0 ≤ ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n+1), wave j z := by
  let C := fun n => cos (nu n * z)
  let S := fun n => sin (nu n * z)
  have he (n : ℕ) : (∑ j ∈ Finset.range (n+1), wave j z) =
      1 + 2 * ((∑ j ∈ Finset.range n, C j) * C n + (∑ j ∈ Finset.range n, S j) * S n) := by
    rw [Finset.sum_range_succ', Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum, add_comm]
    have hzero : wave 0 z = 1 := by simp [wave, mult, nu]
    rw [hzero, ← Finset.sum_range_reflect (fun i => wave (i+1) z)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hu : nu (n-1-j+1) * z = nu n * z - nu j * z := by
      rw [show n-1-j+1 = n-j by omega]
      unfold nu
      rw [Nat.cast_sub hj'.le]
      ring
    rw [wave, hu, cos_sub]
    simp only [mult, Nat.succ_ne_zero, if_false, C, S]
    ring
  suffices (∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n+1), wave j z) =
      (∑ j ∈ Finset.range N, C j)^2 + (∑ j ∈ Finset.range N, S j)^2 by
    rw [this]
    positivity
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, he n, Finset.sum_range_succ, Finset.sum_range_succ]
    have h : (S n)^2 + (C n)^2 = 1 := sin_sq_add_cos_sq _
    linarith only [h]

def term (m : ℕ) (t y x z : ℝ) (n : ℕ) :=
  wave n z * k (freq0 n) m t y x

lemma partial_pos (ht : 0 < t) (N : ℕ) (y x z : ℝ) :
    0 ≤ ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n+1), term 0 t y x z j := by
  apply testPositive (f := fun x => ∑ n ∈ Finset.range N,
    ∑ j ∈ Finset.range (n+1), term 0 t y x z j)
  · exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (kc _ _ ht y)
  intro g hg hpos
  have h := Supersolution.sum (Finset.range N)
    (fun n => Supersolution.sum (Finset.range (n+1)) (waveSol hg))
  have he := h.nonneg (fun x w => by
    simp_rw [← Finset.sum_mul]
    exact mul_nonneg (fejer N w) (hpos x)) ht y z
  have hi (j : ℕ) : Integrable (fun x => W g x * term 0 t y x z j) :=
    ti (wt hg) (continuous_const.mul (kc _ _ ht y))
  unfold pair
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun n _ =>
    integrable_finsetSum _ (fun j _ => hi j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi j)]
  simp only [term, mul_left_comm (W g _) (wave _ _), integral_const_mul]
  exact he

def kernel (m : ℕ) (t y x z : ℝ) := ∑' n, term m t y x z n

lemma kernel_pos_of_summable (ht : 0 < t) (y x z : ℝ) (hs : Summable (term 0 t y x z)) :
    0 ≤ kernel 0 t y x z := by
  have h := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply ge_of_tendsto h.cesaro
  exact Eventually.of_forall fun n => mul_nonneg (by positivity) (partial_pos ht n y x z)

end Heat

end CylinderRebound

end

/-!
### Convergence and regularity

Gaussian decay in the angular frequency absorbs every fixed power. Sum the
spatial derivatives using the mode equation for the second axial derivative.
The same bounds away from time zero justify time differentiation.
-/

noncomputable section

namespace CylinderRebound
open Real Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Heat

variable {q b t : ℝ}

def trig (j n : ℕ) (z : ℝ) :=
  mult n * nu n ^ j * cos (nu n * z + j * (π/2))

lemma trig0 (n : ℕ) : trig 0 n = wave n := by
  ext z
  simp [trig, wave]

lemma trigS (j n : ℕ) (z : ℝ) :
    trig (j+1) n z = mult n * nu n^(j+1) * (-sin (nu n * z + j*(π/2))) := by
  unfold trig
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, cos_add_pi_div_two]

lemma trigSS (j n : ℕ) (z : ℝ) : trig (j+2) n z = -(freq n * trig j n z) := by
  unfold trig freq
  rw [Nat.cast_add, Nat.cast_ofNat, add_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ← add_assoc, cos_add_pi, pow_add]
  ring

lemma trigD (j n : ℕ) (z : ℝ) : HasDerivAt (trig j n) (trig (j+1) n z) z := by
  rw [trigS]
  have h := ((((hasDerivAt_id' z).const_mul (nu n)).add_const ((j:ℝ)*(π/2))).cos).const_mul
    (mult n * nu n ^ j)
  convert h using 1 <;> try rfl
  simp only [mul_one, pow_succ]
  ring

lemma nu_ge (n : ℕ) : (n:ℝ) ≤ nu n :=
  le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [pi_gt_three] : 1 ≤ 2*π)

lemma freq_ge (n : ℕ) : (n:ℝ) ≤ freq n := by
  by_cases h : n = 0
  · simp [h, freq, nu]
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  unfold freq
  nlinarith [nu_ge n]

def major (m j : ℕ) (b : ℝ) (n : ℕ) := 2 * nu n^j * maj m b (freq n)

lemma majorSummable (m j : ℕ) (hb : 0 < b) : Summable (major m j b) := by
  have hp := capPos
  apply ((summable_pow_mul_exp_neg_nat_mul j (div_pos hb hp)).mul_left
    (2 * (2*π)^j * (H m b + H (m+1) b))).of_nonneg_of_le
  · intro n
    unfold major nu maj H
    positivity
  intro n
  have h : exp (-b*(freq n/cap)) ≤ exp (-(b/cap)*n) := by
    rw [exp_le_exp]
    field_simp
    linarith [freq_ge n]
  unfold major maj nu
  rw [mul_pow]
  have hc : 0 ≤ 2 * ((n:ℝ)^j * (2*π)^j) * (H m b + H (m+1) b) := by
    unfold H
    positivity
  linarith only [mul_le_mul_of_nonneg_left h hc]

abbrev Plane := ℝ × ℝ

def part (m j : ℕ) (t y : ℝ) (n : ℕ) (p : Plane) :=
  trig j n p.2 * k (freq0 n) m t y p.1

def flux (m j : ℕ) (t y : ℝ) (n : ℕ) (p : Plane) :=
  trig j n p.2 * deriv (k (freq0 n) m t y) p.1

def second (m j : ℕ) (t y : ℝ) (n : ℕ) (p : Plane) :=
  -(part m (j+2) t y n p) - coeff p.1 * part (m+1) j t y n p

def normalSum (F : ℕ → Plane → ℝ) : Prop :=
  ∃ u : ℕ → ℝ, Summable u ∧ ∀ n p, |F n p| ≤ u n

lemma normalSum.atPoint {F : ℕ → Plane → ℝ} (h : normalSum F) (p : Plane) :
    Summable (fun n => F n p) := by
  obtain ⟨u,hu,he⟩ := h
  exact .of_norm_bounded hu fun n => by rw [Real.norm_eq_abs]; exact he n p

lemma partBd (m j : ℕ) (hb : 0 < b) (ht : 2*b ≤ t) (y : ℝ) (n : ℕ) (p : Plane) :
    |part m j t y n p| ≤ major m j b n := by
  have hp := (Nat.cast_nonneg (α := ℝ) n).trans (nu_ge n)
  have hc : |mult n| ≤ 2 := by unfold mult; split <;> norm_num
  rw [part, abs_mul]
  apply mul_le_mul _ (kb _ m hb ht _ _) (abs_nonneg _) (by positivity : 0 ≤ 2 * nu n ^ j)
  rw [trig, abs_mul, abs_mul, abs_pow, abs_of_nonneg hp]
  exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))

lemma partSum (m j : ℕ) (ht : 0 < t) (y : ℝ) : normalSum (part m j t y) :=
  ⟨_, majorSummable m j (half_pos ht), partBd m j (half_pos ht) (by linarith) y⟩

lemma termSum (m : ℕ) (ht : 0 < t) (y x z : ℝ) : Summable (term m t y x z) := by
  simpa only [part, trig0] using! (partSum m 0 ht y).atPoint (x,z)

lemma kernelPos (ht : 0 < t) (y x z : ℝ) : 0 ≤ kernel 0 t y x z :=
  kernel_pos_of_summable ht y x z (termSum 0 ht y x z)

lemma secondSum (m j : ℕ) (ht : 0 < t) (y : ℝ) : normalSum (second m j t y) := by
  obtain ⟨u,hu,hu'⟩ := partSum m (j+2) ht y
  obtain ⟨v,hv,hv'⟩ := partSum (m+1) j ht y
  refine ⟨_, hu.add (hv.mul_left cap), fun n p => ?_⟩
  unfold second
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_pos (cp _)]
  exact add_le_add (hu' _ _) (mul_le_mul (coeffCap _) (hv' _ _) (abs_nonneg _) capPos.le)

lemma secondEq (m j : ℕ) (t y : ℝ) (n : ℕ) (p : Plane) :
    second m j t y n p = trig j n p.2 *
      (freq n * k (freq0 n) m t y p.1 - coeff p.1 * k (freq0 n) (m+1) t y p.1) := by
  unfold second part
  rw [trigSS]
  ring

lemma slopeBd {f g h : ℝ → ℝ} {A B : ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hd' : ∀ x, HasDerivAt g (h x) x)
    (hf : ∀ x, |f x| ≤ A) (hh : ∀ x, |h x| ≤ B) (x : ℝ) :
    |g x| ≤ 2*A + B := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g (show x < x+1 by linarith)
    (continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt).continuousOn
    (fun r _ => hd r)
  rw [add_sub_cancel_left, div_one] at he
  have h₁ : |g z| ≤ A+A := by rw [he]; exact (abs_sub _ _).trans (add_le_add (hf _) (hf _))
  have h₂ := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (hd' r).differentiableAt) (C := B)
    (fun r _ => by rw [(hd' r).deriv, Real.norm_eq_abs]; exact hh r)
    (mem_univ z) (mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm x z, abs_of_pos (sub_pos.mpr hz.1)] at h₂
  have hb := (abs_nonneg _).trans (hh x)
  rw [abs_le]
  constructor <;> nlinarith [abs_le.mp h₁, abs_le.mp h₂, hz.2]

lemma fluxSum (m j : ℕ) (ht : 0 < t) (y : ℝ) : normalSum (flux m j t y) := by
  obtain ⟨u,hu,hu'⟩ := partSum m j ht y
  obtain ⟨v,hv,hv'⟩ := secondSum m j ht y
  refine ⟨_, (hu.mul_left 2).add hv, fun n p => ?_⟩
  obtain ⟨hd,hd'⟩ := kx (freq0 n) m ht y
  apply slopeBd (f := fun x => part m j t y n (x,p.2)) (g := fun x => flux m j t y n (x,p.2))
    (h := fun x => second m j t y n (x,p.2)) _ _ (fun x => hu' n _) (fun x => hv' n _)
  · exact fun x => (hd x).const_mul (trig j n p.2)
  · intro x
    rw [secondEq]
    exact (hd' x).const_mul (trig j n p.2)

def row (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma row_apply (a b : ℝ) (p : Plane) : row a b p = a*p.1+b*p.2 := rfl

lemma row_bd (a b : ℝ) : ‖row a b‖ ≤ |a| + |b| := by
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
    (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ..))

lemma row_product {f g : ℝ → ℝ} {a b : ℝ} (p : Plane)
    (hf : HasDerivAt f a p.1) (hg : HasDerivAt g b p.2) :
    HasFDerivAt (fun z : Plane => g z.2 * f z.1) (row (g p.2 * a) (b * f p.1)) p := by
  have h := (hg.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).mul
    (hf.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p)))
  simpa only [row, Function.comp_apply, smul_smul, mul_comm b (f p.1)] using! h

def series (F : ℕ → Plane → ℝ) (p : Plane) := ∑' n, F n p

lemma row_sum {F G H : ℕ → Plane → ℝ}
    (hf : normalSum F) (hg : normalSum G) (hh : normalSum H)
    (hd : ∀ n p, HasFDerivAt (F n) (row (G n p) (H n p)) p) (p : Plane) :
    HasFDerivAt (series F) (row (series G p) (series H p)) p := by
  have hs := (((hg.atPoint p).hasSum.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    ((hh.atPoint p).hasSum.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).tsum_eq
  unfold row series
  rw [← hs]
  obtain ⟨u,hu,hu'⟩ := hg
  obtain ⟨v,hv,hv'⟩ := hh
  exact hasFDerivAt_tsum (hu.add hv) (f' := fun n z => row (G n z) (H n z)) hd
    (fun n z => (row_bd _ _).trans (add_le_add (hu' n z) (hv' n z))) (hf.atPoint p) p

def P (m j : ℕ) (t y : ℝ) := series (part m j t y)
def D (m j : ℕ) (t y : ℝ) := series (flux m j t y)

lemma Pd (m j : ℕ) (ht : 0 < t) (y : ℝ) (p : Plane) :
    HasFDerivAt (P m j t y) (row (D m j t y p) (P m (j+1) t y p)) p := by
  apply row_sum (partSum m j ht y) (fluxSum m j ht y) (partSum m (j+1) ht y) _ p
  intro n z
  exact row_product z ((kx (freq0 n) m ht y).1 z.1) (trigD j n z.2)

lemma Dd (m j : ℕ) (ht : 0 < t) (y : ℝ) (p : Plane) :
    HasFDerivAt (D m j t y)
      (row (-P m (j+2) t y p - coeff p.1 * P (m+1) j t y p) (D m (j+1) t y p)) p := by
  have he : series (second m j t y) p = -P m (j+2) t y p - coeff p.1 * P (m+1) j t y p :=
    (((partSum m (j+2) ht y).atPoint p).hasSum.neg.sub
      (((partSum (m+1) j ht y).atPoint p).hasSum.mul_left (coeff p.1))).tsum_eq
  rw [← he]
  apply row_sum (fluxSum m j ht y) (secondSum m j ht y) (fluxSum m (j+1) ht y) _ p
  intro n z
  rw [secondEq]
  exact row_product z ((kx (freq0 n) m ht y).2 z.1) (trigD j n z.2)

lemma rowStep {f g h : Plane → ℝ} {l : ℕ}
    (hd : ∀ p, HasFDerivAt f (row (g p) (h p)) p)
    (hg : ContDiff ℝ l g) (hh : ContDiff ℝ l h) : ContDiff ℝ (l+1 : ℕ) f := by
  rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
  refine ⟨fun p => (hd p).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ f = fun p => row (g p) (h p) from funext fun p => (hd p).fderiv]
  exact (hg.smul contDiff_const).add (hh.smul contDiff_const)

lemma smoothJet (ht : 0 < t) (y : ℝ) (l m j : ℕ) :
    ContDiff ℝ l (P m j t y) ∧ ContDiff ℝ l (D m j t y) := by
  induction l generalizing m j with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    exact ⟨fun p => (Pd m j ht y p).continuousAt, fun p => (Dd m j ht y p).continuousAt⟩
  | succ l ih =>
    refine ⟨rowStep (Pd m j ht y) (ih _ _).2 (ih _ _).1, ?_⟩
    exact rowStep (Dd m j ht y) ((ih m (j+2)).1.neg.sub
      (((contDiff_infty.mp coeffSmooth l).comp contDiff_fst).mul (ih (m+1) j).1)) (ih _ _).2

lemma kernelEq (m : ℕ) (t y x z : ℝ) : kernel m t y x z = P m 0 t y (x,z) := by
  simp only [P, series, part, trig0, kernel, term]

lemma kernelSmooth (m : ℕ) (ht : 0 < t) (y : ℝ) :
    ContDiff ℝ ∞ (fun p : Plane => kernel m t y p.1 p.2) := by
  simp_rw [kernelEq]
  exact contDiff_infty.mpr fun l => (smoothJet ht y l m 0).1

lemma kernelT (m : ℕ) (ht : 0 < t) (y x z : ℝ) :
    HasDerivAt (fun r => kernel m r y x z) (-kernel (m+1) t y x z) t := by
  let b := t/4
  have hb : 0 < b := by unfold b; positivity
  have ht' : 2*b < t := by unfold b; linarith
  unfold kernel
  rw [← tsum_neg]
  apply hasDerivAt_tsum_of_isPreconnected (g := fun n s => term m s y x z n)
    (g' := fun n s => -term (m+1) s y x z n)
    (majorSummable (m+1) 0 hb) isOpen_Ioi isPreconnected_Ioi _ _ (mem_Ioi.mpr ht')
    (termSum m ht y x z) (mem_Ioi.mpr ht')
  · intro n s hs
    have hp : 0 < s := by linarith [mem_Ioi.mp hs]
    simpa only [term, mul_neg] using (kt (freq0 n) m hp y x).const_mul (wave n z)
  · intro n s hs
    rw [norm_neg, Real.norm_eq_abs]
    simpa only [term, part, trig0] using
      partBd (m+1) 0 hb (mem_Ioi.mp hs).le y n (x,z)

end Heat

end CylinderRebound

end

/-!
### Total mass of the zero mode

Test against cutoffs with growing support. Their second derivatives tend
uniformly to zero, giving both inequalities for the conserved mass.
-/

noncomputable section

namespace CylinderRebound
open Real Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Heat

variable {f : ℝ → ℝ} {t : ℝ}

lemma freqZero : freq 0 = 0 := by simp [freq, nu]
lemma waveZero (z : ℝ) : wave 0 z = 1 := by simp [wave, mult, nu]

def marginal (t y x : ℝ) := coeff x * k (freq0 0) 0 t y x

lemma margCont (ht : 0 < t) (y : ℝ) : Continuous (marginal t y) :=
  coeffSmooth.continuous.mul (kc (freq0 0) 0 ht y)

lemma margPos (ht : 0 < t) (y x : ℝ) : 0 ≤ marginal t y x := by
  apply mul_nonneg (cp x).le
  apply testPositive (kc _ _ ht _)
  intro g hg hg'
  have h := (waveSol hg 0).nonneg (fun u v => by rw [waveZero, one_mul]; exact hg' _) ht y 0
  rw [waveZero, one_mul] at h
  exact h

lemma margTest (t y : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x * marginal t y x) = action 0 f t y := by
  simp only [action, act, pair, W, marginal, mul_assoc]

lemma margUpper (ht : 0 < t) (y : ℝ) (hf : f ∈ tests) (hu : ∀ x, f x ≤ 1) :
    (∫ x, f x * marginal t y x) ≤ 1 := by
  rw [margTest, ← sub_nonneg]
  apply positive (u := fun r x _ => 1 - action 0 f r x) _ _ _ ht y 0
  · intro r hr x z
    have ht' := actT (freq0 0) (wt hf) 0 hr x
    obtain ⟨h,h'⟩ := actD (freq0 0) (wt hf) 0 hr
    have hh : Twice (action 0 f r) _ x := ⟨_,h,h' x⟩
    refine ⟨_,_,_,(hasDerivAt_const r (1:ℝ)).sub ht', (Twice.const 1 x).sub hh,
      Twice.const _ z, ?_⟩
    have hz : freq 0 * act (freq0 0) (W f) 0 r x = 0 :=
      mul_eq_zero_of_left freqZero _
    rw [hz]
    linarith
  · exact fun p hp => continuousAt_const.sub (actReg (freq0 0) (wt hf) p hp)
  · refine ⟨errorSize (freq 0) f, fun r hr x _ => ?_⟩
    unfold action act
    linarith only [(abs_le.mp (k0 (freq0 0) hr x hf)).2, hu x]

lemma margLower (ht : 0 < t) (y : ℝ) (hf : f ∈ tests) {C : ℝ} (hc : 0 ≤ C)
    (hu : ∀ x, -C ≤ deriv (deriv f) x) :
    f y - t*C ≤ ∫ x, f x * marginal t y x := by
  rw [margTest]
  suffices 0 ≤ action 0 f t y - f y + t*C by linarith
  apply positive (u := fun r x _ => action 0 f r x - f x + r*C) _ _ _ ht y 0
  · intro r hr x z
    have ht' := actT (freq0 0) (wt hf) 0 hr x
    obtain ⟨h,h'⟩ := actD (freq0 0) (wt hf) 0 hr
    have hh : Twice (action 0 f r) _ x := ⟨_,h,h' x⟩
    have hh' : Twice f (deriv (deriv f) x) x := ⟨_,hd hf,hd (dt hf) x⟩
    refine ⟨_,_,_,(ht'.sub_const (f x)).add ((hasDerivAt_id' r).mul_const C),
      (hh.sub hh').add (Twice.const (r*C) x), Twice.const _ z, ?_⟩
    have hz : freq 0 * act (freq0 0) (W f) 0 r x = 0 :=
      mul_eq_zero_of_left freqZero _
    rw [hz]
    linarith only [hu x, mul_le_mul_of_nonneg_right (coeffLower x) hc]
  · intro p hp
    exact ((actReg (freq0 0) (wt hf) p hp).sub
      ((ct hf).continuousAt.comp continuousAt_snd.fst)).add (continuousAt_fst.mul continuousAt_const)
  · refine ⟨errorSize (freq 0) f, fun r hr x _ => ?_⟩
    unfold action act
    linarith only [(abs_le.mp (k0 (freq0 0) hr x hf)).1, mul_nonneg hr.le hc]

def zoom (r : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x/r)

lemma zoomGood (hf : f ∈ tests) {r : ℝ} (hr : 0 < r) : zoom r f ∈ tests := by
  refine ⟨(smooth hf).comp (contDiff_id.div_const _), ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    ((cc hf).isCompact.image (continuous_const (y := r) |>.mul continuous_id'))
  intro x hx
  exact ⟨x/r, subset_tsupport _ hx, mul_div_cancel₀ _ hr.ne'⟩

lemma zoomD (hf : f ∈ tests) (r x : ℝ) :
    HasDerivAt (zoom r f) (deriv f (x/r)/r) x := by
  have he := (hd hf (x/r)).comp_of_eq x ((hasDerivAt_id' x).div_const r) rfl
  rw [mul_one_div] at he
  exact he

lemma zoomDD (hf : f ∈ tests) (r x : ℝ) :
    deriv (deriv (zoom r f)) x = deriv (deriv f) (x/r) / r^2 := by
  rw [show deriv (zoom r f) = fun z => deriv f (z/r)/r from
    funext fun z => (zoomD hf r z).deriv]
  have he := ((zoomD (dt hf) r x).div_const r).deriv
  change deriv (fun z => zoom r (deriv f) z / r) x = _
  rw [he]
  ring

lemma cutTest : (unitTest : ℝ → ℝ) ∈ tests :=
  ⟨unitTest.contDiff, unitTest.hasCompactSupport⟩

lemma cutOne {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ r) : zoom r unitTest x = 1 := by
  apply unitTest.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hr]
  exact (div_le_one hr).mpr hx

lemma cutBound : ∃ C ≥ (0:ℝ), ∀ x, -C ≤ deriv (deriv (unitTest : ℝ → ℝ)) x := by
  let u := deriv (deriv (unitTest : ℝ → ℝ))
  have hu : u ∈ tests := dt (dt cutTest)
  obtain ⟨C,hC⟩ := (cc hu).isCompact.exists_bound_of_continuousOn (ct hu).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  change -max C 0 ≤ u x
  by_cases hx : u x = 0
  · rw [hx]
    simp
  have hb := hC x (subset_tsupport _ hx)
  rw [Real.norm_eq_abs] at hb
  exact (abs_le.mp (hb.trans (le_max_left C 0))).1

lemma conserved (ht : 0 < t) (y : ℝ) :
    Integrable (marginal t y) ∧ ∫ x, marginal t y x = 1 := by
  have hc := margCont ht y
  have hp := margPos ht y
  have hcov : AECover (volume : Measure ℝ) atTop (fun r : ℝ => Icc (-r) r) :=
    aecover_Icc tendsto_neg_atTop_atBot tendsto_id
  have hb : ∀ᶠ r : ℝ in atTop, (∫ x in Icc (-r) r, marginal t y x) ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have hg := zoomGood cutTest hr
    refine le_trans ?_ (margUpper ht y hg (fun _ => unitTest.le_one))
    have hi := ti hg hc
    refine le_trans ?_ (setIntegral_le_integral (s := Icc (-r) r) hi
      (Eventually.of_forall fun x => mul_nonneg unitTest.nonneg (hp x)))
    exact le_of_eq (setIntegral_congr_fun measurableSet_Icc fun x hx => by
      rw [cutOne hr (abs_le.mpr hx), one_mul])
  have hi := hcov.integrable_of_integral_bounded_of_nonneg_ae 1
    (fun _ => hc.integrableOn_Icc) (Eventually.of_forall hp) hb
  refine ⟨hi, le_antisymm
    (le_of_tendsto (hcov.integral_tendsto_of_countably_generated hi) hb) ?_⟩
  obtain ⟨C,hC,hd⟩ := cutBound
  have hlim : Tendsto (fun r : ℝ => 1 - t*(C/r^2)) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := t)).mul
      ((tendsto_const_nhds (x := C)).div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop |y|] with r hr hy
  have hg := zoomGood cutTest hr
  rw [← cutOne hr hy]
  refine (margLower ht y hg (by positivity : 0 ≤ C/r^2) ?_).trans
    (integral_mono (ti hg hc) hi fun x => mul_le_of_le_one_left (hp x) unitTest.le_one)
  intro x
  rw [zoomDD cutTest, ← neg_div]
  exact div_le_div_of_nonneg_right (hd _) (sq_nonneg _)

end Heat

end CylinderRebound

end

/-!
### Moments on a fundamental strip and the initial value

Orthogonality recovers the axial marginal. A bounded test combining the
zeroth and first angular moments detects concentration at the pole.
-/

noncomputable section

namespace CylinderRebound
open Real Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Heat

def interval := Ioc (-1/2 : ℝ) (1/2)
def angle : Measure ℝ := volume.restrict interval

instance : IsFiniteMeasure angle := by
  constructor
  simp [angle, interval]

abbrev strip : Measure Plane := volume.prod angle

lemma angleInt {f : ℝ → ℝ} (hf : Continuous f) : Integrable f angle :=
  (hf.integrableOn_Icc (a := -1/2) (b := 1/2)).mono_set Ioc_subset_Icc_self

lemma angleIV (f : ℝ → ℝ) : (∫ z, f z ∂angle) = ∫ z in (-1/2 : ℝ)..(1/2), f z :=
  (intervalIntegral.integral_of_le (by norm_num)).symm

lemma angleCos (n : ℤ) :
    (∫ z, cos (n * (2 * π) * z) ∂angle) = if n = 0 then 1 else 0 := by
  rw [angleIV]
  split
  · rename_i h
    norm_num [h]
  rename_i h
  have hp : (n:ℝ) * (2*π) ≠ 0 := mul_ne_zero (by exact_mod_cast h) two_pi_pos.ne'
  let a : ℝ := n * (2*π)
  have hd (z : ℝ) : HasDerivAt (fun x => sin (a*x) / a) (cos (a*z)) z := by
    have hu := (((hasDerivAt_id' z).const_mul a).sin).div_const a
    rw [mul_one, mul_div_cancel_right₀ _ hp] at hu
    exact hu
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    ((show Continuous (fun z => cos (a*z)) by fun_prop).intervalIntegrable _ _)]
  rw [show a * (1/2) = n * π by unfold a; ring,
    show a * (-1/2) = -(n * π) by unfold a; ring, sin_neg, sin_int_mul_pi]
  ring

def tone (j : ℕ) (z : ℝ) := cos (nu j * z)

lemma ortho (j n : ℕ) :
    (∫ z, tone j z * wave n z ∂angle) = if n = j then 1 else 0 := by
  let f := fun m : ℤ => fun z : ℝ => cos (m * (2 * π) * z)
  have hc (m : ℤ) : Integrable (f m) angle := angleInt (by unfold f; fun_prop)
  have he (z : ℝ) : tone j z * wave n z =
      (mult n / 2) * (f (n+j) z + f (n-j) z) := by
    unfold f tone wave nu
    push_cast
    rw [add_mul, add_mul, sub_mul, sub_mul, cos_add, cos_sub]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_add (hc _) (hc _)]
  unfold f
  rw [angleCos, angleCos, mult]
  split_ifs <;> norm_num <;> omega

variable {t : ℝ}

lemma moment (m j : ℕ) (ht : 0 < t) (y x : ℝ) :
    (∫ z, tone j z * kernel m t y x z ∂angle) = k (freq0 j) m t y x := by
  let F (n : ℕ) (z : ℝ) := tone j z * term m t y x z n
  have hs (z : ℝ) : HasSum (fun n => F n z) (tone j z * kernel m t y x z) :=
    (termSum m ht y x z).hasSum.mul_left _
  have hm (n : ℕ) : AEStronglyMeasurable (F n) angle := by
    apply Continuous.aestronglyMeasurable
    unfold F tone term wave
    fun_prop
  have hb (n : ℕ) (z : ℝ) : ‖F n z‖ ≤ major m 0 (t/2) n := by
    unfold F
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans ?_
    simpa only [part, trig0] using! partBd m 0 (half_pos ht) (by linarith) y n (x,z)
  have hl := hasSum_integral_of_dominated_convergence (μ := angle)
    (fun n _ => major m 0 (t/2) n) hm (fun n => Eventually.of_forall (hb n))
    (Eventually.of_forall fun _ => majorSummable _ _ (half_pos ht))
    (integrable_const _) (Eventually.of_forall hs)
  rw [← hl.tsum_eq, tsum_eq_single j]
  · simp only [F, term, ← mul_assoc, integral_mul_const, ortho, if_true, one_mul]
  · intro n hn
    simp only [F, term, ← mul_assoc, integral_mul_const, ortho, if_neg hn, zero_mul]

lemma mean (m : ℕ) (ht : 0 < t) (y x : ℝ) :
    (∫ z, kernel m t y x z ∂angle) = k (freq0 0) m t y x := by
  simpa [tone, nu] using moment m 0 ht y x

def lawD (t y : ℝ) (p : Plane) := coeff p.1 * kernel 0 t y p.1 p.2

lemma lawPos (ht : 0 < t) (y : ℝ) (p : Plane) : 0 ≤ lawD t y p :=
  mul_nonneg (cp _).le (kernelPos ht _ _ _)

lemma lawCont (ht : 0 < t) (y : ℝ) : Continuous (lawD t y) :=
  (coeffSmooth.continuous.comp continuous_fst).mul (kernelSmooth _ ht y).continuous

lemma lawMean (ht : 0 < t) (y x : ℝ) :
    (∫ z, lawD t y (x,z) ∂angle) = marginal t y x := by
  simp only [lawD, integral_const_mul, mean 0 ht, marginal]

lemma lawInt (ht : 0 < t) (y : ℝ) : Integrable (lawD t y) strip := by
  apply (integrable_prod_iff (lawCont ht y).aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall fun x => angleInt ((lawCont ht y).comp
      (continuous_const.prodMk continuous_id'))
  · simp_rw [Real.norm_of_nonneg (lawPos ht y _), lawMean ht y]
    exact (conserved ht y).1

lemma lawMass (ht : 0 < t) (y : ℝ) : (∫ p, lawD t y p ∂strip) = 1 := by
  rw [integral_prod _ (lawInt ht y)]
  simp_rw [lawMean ht]
  exact (conserved ht y).2

lemma stripMean (ht : 0 < t) (y : ℝ) (f : ℝ → ℝ)
    (h : Integrable (fun p => f p.1 * lawD t y p) strip) :
    (∫ p, f p.1 * lawD t y p ∂strip) = ∫ x, f x * marginal t y x := by
  rw [integral_prod _ h]
  simp_rw [integral_const_mul, lawMean ht]

def sensor (g : ℝ → ℝ) (p : Plane) := g p.1 * tone 1 p.2

lemma sensorCont {g : ℝ → ℝ} (hg : g ∈ tests) : Continuous (sensor g) :=
  ((ct hg).comp continuous_fst).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_snd))

lemma sensorBound {g : ℝ → ℝ} (hb : ∀ x, g x ∈ Icc (0:ℝ) 1) (p : Plane) :
    |sensor g p| ≤ 1 := by
  rw [sensor, abs_mul, abs_of_nonneg (hb p.1).1]
  exact (mul_le_of_le_one_right (hb p.1).1 (abs_cos_le_one _)).trans (hb p.1).2

lemma sensorMoment {g : ℝ → ℝ} (hg : g ∈ tests) (hb : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (ht : 0 < t) (y : ℝ) :
    Integrable (fun p => sensor g p * lawD t y p) strip ∧
    (∫ p, sensor g p * lawD t y p ∂strip) = action 1 g t y := by
  have hi := (lawInt ht y).bdd_mul (sensorCont hg).aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact sensorBound hb p)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ z, g x * tone 1 z * (coeff x * kernel 0 t y x z) ∂angle) =
    g x * coeff x * k (freq0 1) 0 t y x
  simp_rw [mul_mul_mul_comm (g x) _ (coeff x), integral_const_mul, moment 0 1 ht]

lemma sensorLimit {g : ℝ → ℝ} (hg : g ∈ tests) (hb : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (y : ℝ) :
    Tendsto (fun t => ∫ p, sensor g p * lawD t y p ∂strip) (𝓝[>] 0) (𝓝 (g y)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Tendsto (fun t : ℝ => t * errorSize (freq 1) g) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (continuousAt_id.mul continuousAt_const : ContinuousAt (fun t => t * errorSize (freq 1) g) 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.dist_eq, (sensorMoment hg hb hs y).2]
  exact k0 (freq0 1) hs y hg

lemma aeStrip : ∀ᵐ p ∂strip, |p.2| ≤ 1/2 := by
  have ha : ∀ᵐ z ∂angle, |z| ≤ 1/2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact abs_le.mpr ⟨by linarith [hz.1],hz.2⟩
  exact Measure.quasiMeasurePreserving_snd.ae ha

lemma sensorSmall {F : Plane → ℝ} (y : ℝ) (hf : Continuous F)
    {B ε : ℝ} (hB : ∀ p, |F p| ≤ B) (he : 0 < ε) :
    ∃ g ∈ tests, g y = 1 ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
      ∃ C : ℝ, ∀ᵐ p ∂strip, |F p - F (y,0)| ≤ ε + C*(1 - sensor g p) := by
  obtain ⟨r,hr,hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := (y,0))) ε he
  let d := min r (1/2)
  have hp : 0 < d := lt_min hr (by norm_num)
  have hd' : d ≤ 1/2 := min_le_right _ _
  let g : ContDiffBump y := ⟨d/2, d, by positivity, by linarith⟩
  let c := max 0 (cos (2*π*d))
  have hc : c < 1 := by
    apply max_lt zero_lt_one
    exact (strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      ⟨by positivity, by nlinarith [pi_pos]⟩ (by positivity : 0 < 2*π*d)).trans_eq cos_zero
  have hpos := sub_pos.mpr hc
  have hnn := (abs_nonneg _).trans (hB (y,0))
  have hb (x : ℝ) : g x ∈ Icc (0:ℝ) 1 := ⟨g.nonneg, g.le_one⟩
  refine ⟨g, ⟨g.contDiff,g.hasCompactSupport⟩, g.one_of_mem_closedBall
    (Metric.mem_closedBall_self g.rIn_pos.le), hb, 2*B/(1-c), ?_⟩
  filter_upwards [aeStrip] with p hz
  by_cases hm : sensor g p ≤ c
  · have hu := mul_le_mul_of_nonneg_left (sub_le_sub_left hm 1)
      (show 0 ≤ 2*B/(1-c) by positivity)
    rw [div_mul_cancel₀ _ hpos.ne'] at hu
    linarith [abs_sub (F p) (F (y,0)), hB p, hB (y,0)]
  have hx : dist p.1 y < d := by
    by_contra! h
    apply hm
    rw [sensor, g.zero_of_le_dist h, zero_mul]
    exact le_max_left _ _
  have hz' : |p.2| < d := by
    by_contra! h
    apply hm
    have hcos : tone 1 p.2 ≤ c := by
      simp only [tone, nu, Nat.cast_one, one_mul]
      rw [← cos_abs, abs_mul, abs_of_pos two_pi_pos]
      exact (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
        (mul_le_mul_of_nonneg_left h two_pi_pos.le)).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left hcos g.nonneg).trans
      (mul_le_of_le_one_left (le_max_left _ _) g.le_one)
  have hh := hd (show dist p (y,0) < r by
    rw [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs]
    exact (max_lt hx hz').trans_le (min_le_left _ _))
  rw [Real.dist_eq] at hh
  exact hh.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (sub_nonneg.mpr ((le_abs_self _).trans (sensorBound hb p)))))

lemma initial {F : Plane → ℝ} (y : ℝ) (hf : Continuous F)
    {B : ℝ} (hB : ∀ p, |F p| ≤ B) :
    Tendsto (fun t => ∫ p, F p * lawD t y p ∂strip) (𝓝[>] 0) (𝓝 (F (y,0))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨g,hg,hy,hb,C,hC⟩ := sensorSmall y hf hB (half_pos he)
  have hh := (tendsto_const_nhds (x := ε/2)).add
    ((tendsto_const_nhds (x := C)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub (sensorLimit hg hb y)))
  have hh' : ε/2 + C*(1-g y) < ε := by rw [hy]; linarith
  filter_upwards [self_mem_nhdsWithin, hh.eventually (gt_mem_nhds hh')] with t ht h
  have ht' := mem_Ioi.mp ht
  have hi := lawInt ht' y
  have hfi := hi.bdd_mul hf.aestronglyMeasurable
    (c := B) (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hB p)
  have hs := (sensorMoment hg hb ht' y).1
  have hm : dist (∫ p, F p * lawD t y p ∂strip) (F (y,0)) =
      ‖∫ p, F p * lawD t y p - F (y,0) * lawD t y p ∂strip‖ := by
    rw [dist_eq_norm, integral_sub hfi (hi.const_mul _), integral_const_mul, lawMass ht', mul_one]
  rw [hm]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    ((hi.const_mul (ε/2)).add ((hi.sub hs).const_mul C)) ?_) ?_
  · filter_upwards [hC] with p hp
    simp only [Pi.add_apply, Pi.sub_apply, ← sub_mul, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (lawPos ht' _ _)]
    linarith only [mul_le_mul_of_nonneg_right hp (lawPos ht' y p)]
  · simp only [Pi.add_apply]
    rw [integral_add (hi.const_mul _) ((hi.sub hs).const_mul _), integral_const_mul,
      integral_const_mul]
    simp only [Pi.sub_apply]
    rw [integral_sub hi hs, lawMass ht', mul_one]
    exact h

end Heat

end CylinderRebound

end

/-!
### The weak equation on the strip

Integration by parts in the periodic direction cancels the endpoint terms.
The axial tests have compact support in the other direction. The factor a in
the density cancels the reciprocal factor in the heat operator.
-/

noncomputable section

namespace CylinderRebound
open Real Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Heat

def diff (v : Plane) (F : Plane → ℝ) (p : Plane) := fderiv ℝ F p v
abbrev Xd := diff (1,0)
abbrev Zd := diff (0,1)

def Period (F : Plane → ℝ) := ∀ x, Function.Periodic (fun z => F (x,z)) 1
def Banded (F : Plane → ℝ) := ∃ S : Set ℝ, IsCompact S ∧ ∀ p, p.1 ∉ S → F p = 0

structure Test2 (F : Plane → ℝ) : Prop where
  sm : ContDiff ℝ ∞ F
  per : Period F
  band : Banded F

variable {F G : Plane → ℝ} {t : ℝ}

lemma diffSmooth (hf : ContDiff ℝ ∞ F) (v : Plane) : ContDiff ℝ ∞ (diff v F) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

lemma xdAt (hf : ContDiff ℝ ∞ F) (x z : ℝ) :
    HasDerivAt (fun s => F (s,z)) (Xd F (x,z)) x :=
  ((hf.differentiable (by simp) (x,z)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x z))

lemma zdAt (hf : ContDiff ℝ ∞ F) (x z : ℝ) :
    HasDerivAt (fun s => F (x,s)) (Zd F (x,z)) z :=
  ((hf.differentiable (by simp) (x,z)).hasFDerivAt).comp_hasDerivAt z
    ((hasDerivAt_const z x).prodMk (hasDerivAt_id' z))

lemma zdPeriod (h : Period F) (hf : ContDiff ℝ ∞ F) : Period (Zd F) := by
  intro x z
  have hd := (zdAt hf x (z+1)).comp_of_eq z ((hasDerivAt_id' z).add_const 1) rfl
  rw [mul_one] at hd
  apply HasDerivAt.unique _ (zdAt hf x z)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (h x s).symm)

lemma Banded.diff (h : Banded F) (v : Plane) : Banded (diff v F) := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,fun p hp => ?_⟩
  have he : F =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [continuousAt_fst.eventually
      (hS.isClosed.isOpen_compl.mem_nhds hp)] with q hq
    exact hs q hq
  rw [Heat.diff, he.fderiv_eq, fderiv_const_apply]
  rfl

lemma Banded.mul (h : Banded F) (G : Plane → ℝ) : Banded (fun p => F p * G p) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun p hp => by simp only [hs p hp, zero_mul]⟩

lemma Banded.int (h : Banded F) (hf : Continuous F) : Integrable F strip := by
  obtain ⟨S,hS,hs⟩ := h
  let V := S ×ˢ Icc (-1/2 : ℝ) (1/2)
  have hV : IsCompact V := hS.prod isCompact_Icc
  have : IsLocallyFiniteMeasure strip := by unfold strip; infer_instance
  have hb : Integrable (V.indicator F) strip :=
    (hf.continuousOn.integrableOn_compact hV).integrable_indicator hV.measurableSet
  apply hb.congr
  filter_upwards [aeStrip] with p hp
  by_cases hx : p.1 ∈ S
  · exact indicator_of_mem (show p ∈ V from ⟨hx,by simpa [neg_div] using abs_le.mp hp⟩) _
  · rw [indicator_of_notMem (show p ∉ V from fun h => hx h.1), hs p hx]

lemma Banded.slice (h : Banded F) (hf : ContDiff ℝ ∞ F) (z : ℝ) :
    (fun x => F (x,z)) ∈ tests := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨hf.comp (contDiff_id.prodMk contDiff_const),
    HasCompactSupport.of_support_subset_isCompact hS ?_⟩
  exact fun x hx => Classical.byContradiction fun h => hx (hs (x,z) h)

def energy (F G : Plane → ℝ) (p : Plane) :=
  Xd F p * Xd G p + Zd F p * Zd G p

lemma xParts (hf : ContDiff ℝ ∞ F) (hb : Banded F) (hg : ContDiff ℝ ∞ G) :
    (∫ p, Xd F p * G p ∂strip) = -(∫ p, F p * Xd G p ∂strip) := by
  have hi := ((hb.diff (1,0)).mul G).int
    ((diffSmooth hf _).continuous.mul hg.continuous)
  have hj := (hb.mul (Xd G)).int (hf.continuous.mul (diffSmooth hg _).continuous)
  rw [integral_prod_symm _ hi, integral_prod_symm _ hj, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  have he : deriv (fun x => F (x,z)) = fun x => Xd F (x,z) :=
    funext fun x => (xdAt hf x z).deriv
  have h := hb.slice hf z
  have hi' := parts (F := fun x => G (x,z)) (ρ := fun x => Xd G (x,z)) (smooth h) (cc h) (fun x => xdAt hg x z)
    ((diffSmooth hg _).continuous.comp (continuous_id'.prodMk continuous_const))
  rw [he] at hi'
  exact hi'

lemma zParts (hf : Test2 F) (hg : ContDiff ℝ ∞ G) (hp : Period G) :
    (∫ p, Zd F p * G p ∂strip) = -(∫ p, F p * Zd G p ∂strip) := by
  have hi := ((hf.band.diff (0,1)).mul G).int
    ((diffSmooth hf.sm _).continuous.mul hg.continuous)
  have hj := (hf.band.mul (Zd G)).int (hf.sm.continuous.mul (diffSmooth hg _).continuous)
  rw [integral_prod _ hi, integral_prod _ hj, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [angleIV, angleIV]
  have h₁ : Continuous fun z => Zd F (x,z) :=
    (diffSmooth hf.sm _).continuous.comp (continuous_const.prodMk continuous_id')
  have h₂ : Continuous fun z => Zd G (x,z) :=
    (diffSmooth hg _).continuous.comp (continuous_const.prodMk continuous_id')
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (-1/2 : ℝ)) (b := 1/2)
    (u := fun z => F (x,z)) (v := fun z => G (x,z))
    (u' := fun z => Zd F (x,z)) (v' := fun z => Zd G (x,z))
    (hf.sm.continuous.comp (continuous_const.prodMk continuous_id')).continuousOn
    (hg.continuous.comp (continuous_const.prodMk continuous_id')).continuousOn
    (fun z _ => zdAt hf.sm x z) (fun z _ => zdAt hg x z)
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
  have hx : F (x,1/2) = F (x,-1/2) := by
    convert hf.per x (-1/2) using 2
    norm_num
  have hy : G (x,1/2) = G (x,-1/2) := by
    convert hp x (-1/2) using 2
    norm_num
  rw [hx, hy, sub_self, zero_sub] at he
  have he' := (congrArg Neg.neg he).symm
  rw [neg_neg] at he'
  exact he'

def pk (m : ℕ) (t y : ℝ) (p : Plane) := kernel m t y p.1 p.2

lemma perPK (m : ℕ) (t y : ℝ) : Period (pk m t y) := by
  intro x z
  unfold pk kernel
  apply tsum_congr
  intro n
  simp only [term, wave, nu, mul_add, mul_one, cos_add_nat_mul_two_pi]

lemma lapPK (ht : 0 < t) (y : ℝ) (p : Plane) :
    Xd (Xd (pk 0 t y)) p + Zd (Zd (pk 0 t y)) p = -coeff p.1 * pk 1 t y p := by
  have h (m : ℕ) : pk m t y = P m 0 t y := funext fun z => kernelEq _ _ _ _ _
  have h₁ : Xd (P 0 0 t y) = D 0 0 t y := by
    ext z
    simp only [Xd, diff, (Pd 0 0 ht y z).fderiv, row_apply, mul_one, mul_zero, add_zero]
  have h₂ (j : ℕ) : Zd (P 0 j t y) = P 0 (j+1) t y := by
    ext z
    simp only [Zd, diff, (Pd _ _ ht y z).fderiv, row_apply, mul_zero, mul_one, zero_add]
  rw [h 0, h 1, h₁, h₂, h₂]
  simp only [Xd, diff, (Dd 0 0 ht y p).fderiv, row_apply, mul_one, mul_zero, add_zero]
  ring

lemma energyInt (hf : Test2 F) (hg : ContDiff ℝ ∞ G) :
    Integrable (energy F G) strip :=
  (((hf.band.diff (1,0)).mul (Xd G)).int ((diffSmooth hf.sm _).continuous.mul
    (diffSmooth hg _).continuous)).add (((hf.band.diff (0,1)).mul (Zd G)).int
      ((diffSmooth hf.sm _).continuous.mul (diffSmooth hg _).continuous))

lemma energySplit (hf : Test2 F) (hg : ContDiff ℝ ∞ G) :
    (∫ p, energy F G p ∂strip) = (∫ p, Xd F p * Xd G p ∂strip) +
      (∫ p, Zd F p * Zd G p ∂strip) :=
  integral_add (((hf.band.diff (1,0)).mul (Xd G)).int ((diffSmooth hf.sm _).continuous.mul
    (diffSmooth hg _).continuous)) (((hf.band.diff (0,1)).mul (Zd G)).int
      ((diffSmooth hf.sm _).continuous.mul (diffSmooth hg _).continuous))

lemma green (hf : Test2 F) (ht : 0 < t) (y : ℝ) :
    -(∫ p, energy F (pk 0 t y) p ∂strip) = ∫ p, -(F p * coeff p.1 * pk 1 t y p) ∂strip := by
  have hg : ContDiff ℝ ∞ (pk 0 t y) := kernelSmooth _ ht y
  have hx : ContDiff ℝ ∞ (Xd (pk 0 t y)) := diffSmooth hg _
  have hz : ContDiff ℝ ∞ (Zd (pk 0 t y)) := diffSmooth hg _
  rw [energySplit hf hg, xParts hf.sm hf.band hx, zParts hf hz (zdPeriod (perPK _ _ _) hg),
    neg_add, neg_neg, neg_neg]
  have hi : Integrable (fun p => F p * Xd (Xd (pk 0 t y)) p) strip :=
    (hf.band.mul _).int (hf.sm.continuous.mul (diffSmooth hx _).continuous)
  have hj : Integrable (fun p => F p * Zd (Zd (pk 0 t y)) p) strip :=
    (hf.band.mul _).int (hf.sm.continuous.mul (diffSmooth hz _).continuous)
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with p
  rw [← mul_add, lapPK ht]
  ring

lemma kernelBound (m : ℕ) {b : ℝ} (hb : 0 < b) (ht : 2*b ≤ t) (y : ℝ) (p : Plane) :
    |pk m t y p| ≤ ∑' n, major m 0 b n := by
  have ht' : 0 < t := by linarith
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (termSum m ht' y p.1 p.2).norm).trans ?_
  apply (termSum m ht' y p.1 p.2).norm.tsum_le_tsum _ (majorSummable _ _ hb)
  intro n
  rw [Real.norm_eq_abs]
  simpa only [part, trig0] using! partBd m 0 hb ht y n p

lemma flatHeat (hf : Test2 F) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun r => ∫ p, F p * lawD r y p ∂strip)
      (-(∫ p, energy F (pk 0 t y) p ∂strip)) t := by
  let G (p : Plane) := F p * coeff p.1
  have hG : Continuous G := hf.sm.continuous.mul (coeffSmooth.continuous.comp continuous_fst)
  have hB : Banded G := hf.band.mul _
  have hi (m : ℕ) (s : ℝ) (hs : 0 < s) :
      Integrable (fun p => G p * pk m s y p) strip :=
    (hB.mul _).int (hG.mul (kernelSmooth m hs y).continuous)
  have he : (fun r => ∫ p, F p * lawD r y p ∂strip) =
      fun r => ∫ p, G p * pk 0 r y p ∂strip := by
    simp only [lawD, pk, G, mul_assoc]
  rw [he, green hf ht]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s p => G p * pk 0 s y p)
    (F' := fun s p => -(G p * pk 1 s y p))
    (lt_mem_nhds (show t/2 < t by linarith)) ?_ (hi 0 t ht)
    (hi 1 t ht).neg.aestronglyMeasurable ?_
    ((hB.int hG).abs.mul_const (∑' n, major 1 0 (t/4) n)) ?_).2
  · filter_upwards [lt_mem_nhds ht] with r hr
    exact (hi 0 r hr).aestronglyMeasurable
  · filter_upwards with p s hs
    rw [norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (kernelBound 1 (by positivity) (by linarith) y p)
      (abs_nonneg _)
  · filter_upwards with p s hs
    simpa only [mul_neg] using! (kernelT 0 (show 0 < s by linarith) y p.1 p.2).const_mul (G p)

def axis (g : ℝ → ℝ) (p : Plane) := g p.1

lemma axisTest {g : ℝ → ℝ} (h : g ∈ tests) : Test2 (axis g) := by
  refine ⟨(smooth h).comp contDiff_fst, fun _ _ => rfl, tsupport g, cc h, ?_⟩
  intro p hp
  change g p.1 = 0
  exact image_eq_zero_of_notMem_tsupport hp

lemma xdAxis {g : ℝ → ℝ} (h : g ∈ tests) : Xd (axis g) = axis (deriv g) := by
  funext p
  exact (xdAt (axisTest h).sm p.1 p.2).unique (hd h p.1)

lemma zdAxis {g : ℝ → ℝ} (h : g ∈ tests) : Zd (axis g) = 0 := by
  funext p
  exact (zdAt (axisTest h).sm p.1 p.2).unique (hasDerivAt_const p.2 (g p.1))

lemma axialGreen {g : ℝ → ℝ} (h : g ∈ tests) (n : ℕ) (ht : 0 < t) (y : ℝ) :
    -(∫ p, energy (axis (zoom (scale n) g)) (pk 0 t y) p ∂strip) =
      ∫ p, axialLap n g (p.1/scale n) * lawD t y p ∂strip := by
  have hg := zoomGood h (sp n)
  have ha := axisTest (dt hg)
  simp only [energy, zdAxis hg, Pi.zero_apply, zero_mul, add_zero, xdAxis hg]
  rw [← xParts ha.sm ha.band (show ContDiff ℝ ∞ (pk 0 t y) from kernelSmooth 0 ht y),
    xdAxis (dt hg)]
  apply integral_congr_ae
  filter_upwards with p
  unfold axis pk axialLap lawD
  rw [zoomDD h, mul_div_cancel₀ _ (sp n).ne']
  have hc := (cp p.1).ne'
  have hs := (sp n).ne'
  field_simp

end Heat

end CylinderRebound

end

/-!
### Projected densities

The zero mode has an integrable inverse-square-root bound after exponential
mixing. This gives continuous densities and identifies their integrals for
both interval indicators and rescaled smooth tests.
-/

noncomputable section

namespace CylinderRebound
open Real Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Heat

variable {c r : ℝ}

def weight (c r s z : ℝ) := exp (-s) * (r * marginal (c*s) 0 (r*z))
def density (c r z : ℝ) := ∫ s in Ioi (0:ℝ), weight c r s z

lemma wcont (hc : 0 < c) (r : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => weight c r p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have hs : 0 < p.1 := hp.1
  apply ContinuousAt.continuousWithinAt
  have hx : ContinuousAt (fun q : ℝ × ℝ => r*q.2) p :=
    continuousAt_const.mul continuousAt_snd
  have ht : ContinuousAt (fun q : ℝ × ℝ => c*q.1) p :=
    continuousAt_const.mul continuousAt_fst
  exact continuousAt_fst.neg.rexp.mul (continuousAt_const.mul
    ((coeffSmooth.continuous.continuousAt.comp hx).mul
      (klim (freq0 0) 0 (mul_pos hc hs) ht tendsto_const_nhds hx)))

def envelope (c r s : ℝ) := exp (-s) * (r * (cap * (√(c*s))⁻¹))

lemma envelopeInt (hc : 0 < c) (r : ℝ) : IntegrableOn (envelope c r) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_rpow (s := -1/2) (p := 1)
    (by norm_num) (by norm_num)
  apply (h.const_mul (r * cap * (√c)⁻¹)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [show (-1/2:ℝ) = -(1/2) by ring, rpow_neg (mem_Ioi.mp hs).le, ← sqrt_eq_rpow,
    rpow_one, envelope, sqrt_mul hc.le, mul_inv_rev]
  ring

lemma weightBd (hc : 0 < c) (hr : 0 < r) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    0 ≤ weight c r s z ∧ ‖weight c r s z‖ ≤ envelope c r s := by
  have ht := mul_pos hc hs
  have h : 0 ≤ weight c r s z := mul_nonneg (exp_pos _).le
    (mul_nonneg hr.le (margPos ht _ _))
  refine ⟨h, ?_⟩
  rw [Real.norm_of_nonneg h]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ hr.le
  have hk := kr (freq0 0) ht 0 (r*z)
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk) (cp _).le).trans
    (mul_le_mul_of_nonneg_right (coeffCap _) (by positivity))

lemma densityPos (hc : 0 < c) (hr : 0 < r) (z : ℝ) : 0 ≤ density c r z :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs => (weightBd hc hr hs z).1

lemma densityCont (hc : 0 < c) (hr : 0 < r) : Continuous (density c r) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  refine continuousAt_of_dominated (F := fun x s => weight c r s x)
    (bound := envelope c r) ?_ ?_ (envelopeInt hc r) ?_
  · apply Eventually.of_forall
    intro x
    have hh : ContinuousOn (fun s => weight c r s x) (Ioi 0) :=
      (wcont hc r).comp (continuous_id'.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, mem_univ _⟩)
    exact hh.aestronglyMeasurable measurableSet_Ioi
  · exact Eventually.of_forall fun x => (ae_restrict_mem measurableSet_Ioi).mono
      (fun _ hs => (weightBd hc hr hs x).2)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (continuous_const (y := exp (-s))).continuousAt.mul (continuousAt_const.mul
      ((margCont (mul_pos hc hs) 0).continuousAt.comp (continuousAt_const.mul continuousAt_id)))

lemma weightsInt (hc : 0 < c) (hr : 0 < r) {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun p : ℝ × ℝ => g p.2 * weight c r p.1 p.2)
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  apply ((envelopeInt hc r).mul_prod hg.abs).mono'
  · apply AEStronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (wcont hc r).aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ))))] with p hp
    rw [norm_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (weightBd hc hr hp _).2 (abs_nonneg _)

lemma densityFormula (hc : 0 < c) (hr : 0 < r) {g F : ℝ → ℝ} (hg : Integrable g)
    (he : ∀ t > 0, F t = ∫ x, g (x/r) * marginal t 0 x) :
    IntegrableOn (mix c F) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), mix c F s) = ∫ z, g z * density c r z := by
  have hi := weightsInt hc hr hg
  have h : mix c F =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun s => ∫ z, g z * weight c r s z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hu := Measure.integral_comp_mul_left
      (fun x => g (x/r) * marginal (c*s) 0 x) r
    simp only [mul_div_cancel_left₀ _ hr.ne', abs_of_pos (inv_pos.mpr hr), smul_eq_mul] at hu
    unfold mix weight
    rw [he _ (mul_pos hc hs)]
    simp_rw [mul_left_comm (g _) (exp _), mul_left_comm (g _) r, integral_const_mul, hu,
      mul_inv_cancel_left₀ hr.ne']
  refine ⟨hi.integral_prod_left.congr h.symm, ?_⟩
  rw [integral_congr_ae h, ← integral_prod _ hi, integral_prod_symm _ hi]
  simp only [density, integral_const_mul]

open Bundle OMA.S_mo_485585
open scoped Manifold Bundle

variable {M : Type} [MetricSpace M] [ChartedSpace (Space 2) M]
  [MeasurableSpace M] [BorelSpace M]
  {p : ℝ → M → M → ℝ} {y : M} {X : M → ℝ}

def HasMarginal (p : ℝ → M → M → ℝ) (y : M) (X : M → ℝ) : Prop :=
  Measurable X ∧ ∀ (g : ℝ → ℝ), Measurable g → (∃ B : ℝ, ∀ x, |g x| ≤ B) →
    ∀ t > 0, expectation p y (fun x => g (X x)) t = ∫ x, g x * marginal t 0 x

lemma testBound {g : ℝ → ℝ} (h : g ∈ tests) : ∃ B : ℝ, ∀ x, |g x| ≤ B := by
  obtain ⟨B,hB⟩ := (cc h).isCompact.exists_bound_of_continuousOn (ct h).continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hx : g x = 0
  · simp [hx]
  rw [← Real.norm_eq_abs]
  exact (hB x (subset_tsupport g hx)).trans (le_max_left _ _)

def project (h : HasMarginal p y X) (n : ℕ) {T : ℝ} (ht : 0 < T) :
    AxialDensity p y X n T := by
  let r := scale n
  let c := timeScale n T
  have hr : 0 < r := sp n
  have hc : 0 < c := timePos n ht
  refine ⟨density c r, densityCont hc hr, densityPos hc hr, ?_, ?_⟩
  · intro a b hab
    let g := (Icc a b).indicator (fun _ => (1:ℝ))
    have hg : Integrable g :=
      (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hm : Measurable g := measurable_const.indicator measurableSet_Icc
    have hu (x) : |g x| ≤ 1 := by simp [g, indicator]; split <;> norm_num
    have hh := h.2 (fun x => g (x/r)) (hm.comp (measurable_id.div_const _))
      ⟨1, fun _ => hu _⟩
    have he (t : ℝ) (ht' : 0 < t) : mass p y (slab X n a b) t =
        ∫ x, g (x/r) * marginal t 0 x := by
      rw [← hh t ht']
      have hs : MeasurableSet (slab X n a b) :=
        measurableSet_Icc.preimage (h.1.div_const _)
      rw [mass, ← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards with x
      change (slab X n a b).indicator (p t y) x = g (X x/r) * p t y x
      by_cases hx : X x/r ∈ Icc a b
      · rw [indicator_of_mem (show x ∈ slab X n a b from hx), show g (X x/r) = 1 from
          indicator_of_mem hx _, one_mul]
      · rw [indicator_of_notMem (show x ∉ slab X n a b from hx),
          show g (X x/r) = 0 from indicator_of_notMem hx _, zero_mul]
    have hw := (densityFormula hc hr hg he).2
    rw [slabAvg, hw, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    simp [g, indicator]
  · intro g hg hk
    have hh : g ∈ tests := ⟨hg,hk⟩
    exact densityFormula hc hr (hg.continuous.integrable_of_hasCompactSupport hk)
      (h.2 (zoom r g) (ct (zoomGood hh hr)).measurable (testBound (zoomGood hh hr)))

end Heat

end CylinderRebound

end

/-!
### The conformal cylinder

The covering map gives uniform charts. Chart changes are locally translations,
so a tangent vector has the same Euclidean coordinates in every such chart.
We use the path metric of the conformal inner product on this bundle.
-/

noncomputable section

namespace CylinderRebound.Cyl
open Manifold Real Filter Set MeasureTheory Bundle OMA.S_mo_485585
open scoped Topology ContDiff Manifold Bundle ENNReal NNReal

abbrev V := Space 2
abbrev T := AddCircle (1:ℝ)
abbrev C := ℝ × T
abbrev I := 𝓘(ℝ, V)

def xy : V ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => (z 0,z 1)
    invFun := fun p => WithLp.toLp 2 ![p.1,p.2]
    left_inv := by
      intro z
      ext i
      fin_cases i <;> rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

lemma xy_apply (v : V) : xy v = (v 0,v 1) := rfl
lemma xy_0 (p : ℝ × ℝ) : xy.symm p 0 = p.1 := rfl
lemma xy_1 (p : ℝ × ℝ) : xy.symm p 1 = p.2 := rfl

lemma inner2 (v w : V) : inner ℝ v w = v 0*w 0 + v 1*w 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

lemma norm2 (v : V) : ‖v‖^2 = (v 0)^2 + (v 1)^2 := by
  rw [← real_inner_self_eq_norm_sq, inner2]
  ring

lemma coord0 (v : V) : |v 0| ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, norm2]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma coord1 (v : V) : |v 1| ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, norm2]
  exact le_add_of_nonneg_left (sq_nonneg _)

def roll (p : ℝ × ℝ) : C := (p.1, p.2)
def πc : V →+ C where
  toFun := fun z => roll (xy z)
  map_zero' := by simp [roll]
  map_add' := by
    intro v w
    simp [roll, Prod.mk_add_mk]

lemma proj (v : V) : πc v = (v 0,(v 1 : T)) := rfl

lemma rollCont : Continuous roll :=
  continuous_fst.prodMk ((AddCircle.continuous_mk' 1).comp continuous_snd)

lemma projCont : Continuous πc := rollCont.comp xy.continuous

lemma projOpen : IsOpenMap πc :=
  ((IsOpenMap.id (X := ℝ)).prodMap (AddCircle.isLocalHomeomorph_coe (1:ℝ)).isOpenMap).comp
    xy.toHomeomorph.isOpenMap

def rep (x : T) : ℝ := AddCircle.equivIoc (1:ℝ) (-1/2) x

lemma repInt (x : T) : rep x ∈ Ioc (-1/2 : ℝ) (1/2) := by
  have h := (AddCircle.equivIoc (1:ℝ) (-1/2) x).property
  unfold rep
  norm_num at h ⊢
  exact h

lemma repCo (x : T) : (rep x : T) = x := AddCircle.coe_equivIoc

lemma coRep {x : ℝ} (hx : x ∈ Ioc (-1/2 : ℝ) (1/2)) : rep x = x := by
  exact AddCircle.equivIoc_coe_of_mem (by norm_num at hx ⊢; exact hx)

def up (x : C) := xy.symm (x.1, rep x.2)

lemma down_up (x : C) : πc (up x) = x := by
  rw [proj, up, xy_0, xy_1, repCo]

lemma up_down {v : V} (hv : v ∈ Metric.ball (0:V) (1/4)) : up (πc v) = v := by
  rw [Metric.mem_ball, dist_zero_right] at hv
  have h := abs_lt.mp ((coord1 v).trans_lt hv)
  rw [proj, up]
  change xy.symm (v 0,rep (v 1)) = v
  rw [coRep (show v 1 ∈ Ioc (-1/2 : ℝ) (1/2) from ⟨by linarith,by linarith⟩)]
  exact xy.symm_apply_apply v

def atBase (x : C) (z : V) := x + πc z

lemma baseCont (x : C) : Continuous (atBase x) := continuous_const.add projCont
lemma baseOpen (x : C) : IsOpenMap (atBase x) := (isOpenMap_add_left x).comp projOpen
lemma baseZero (x : C) : atBase x 0 = x := by simp [atBase]

def patch (x : C) : PartialEquiv V C where
  toFun := atBase x
  invFun := fun y => up (y-x)
  source := Metric.ball 0 (1/4)
  target := atBase x '' Metric.ball 0 (1/4)
  map_source' := fun z hz => mem_image_of_mem _ hz
  map_target' := by
    rintro _ ⟨v,hv,rfl⟩
    simpa only [atBase, add_sub_cancel_left, up_down hv] using hv
  left_inv' := fun z hz => by rw [atBase, add_sub_cancel_left, up_down hz]
  right_inv' := fun y _ => by rw [atBase, down_up, add_sub_cancel]

def chart (x : C) : OpenPartialHomeomorph C V :=
  (OpenPartialHomeomorph.ofContinuousOpen (patch x) (baseCont x).continuousOn (baseOpen x)
    Metric.isOpen_ball).symm

lemma chartTarget (x : C) : (chart x).target = Metric.ball 0 (1/4) := rfl
lemma chartSymm (x : C) : (chart x).symm = atBase x := rfl
lemma zeroTarget (x : C) : (0:V) ∈ (chart x).target :=
  Metric.mem_ball_self (by norm_num)

lemma center (x : C) : chart x x = 0 := by
  simpa only [chartSymm, baseZero] using (chart x).right_inv (zeroTarget x)

scoped instance charts : ChartedSpace V C where
  atlas := range chart
  chartAt := chart
  mem_chart_source x := by
    simpa only [chartSymm, baseZero] using (chart x).map_target (zeroTarget x)
  chart_mem_atlas x := mem_range_self x

lemma transition (x y : C) (v : V) (hv : atBase y v ∈ (chart x).source) :
    (chart x ∘ atBase y) =ᶠ[𝓝 v] fun w => chart x (atBase y v) + (w-v) := by
  have h : (fun w => chart x (atBase y v) + (w-v)) v ∈ (chart x).target := by
    simpa using (chart x).map_source hv
  have hc : Continuous (fun w => chart x (atBase y v) + (w-v)) := by fun_prop
  filter_upwards [hc.continuousAt.eventually ((chart x).open_target.mem_nhds h)] with w hw
  refine Eq.trans (congrArg (chart x) ?_) ((chart x).right_inv hw)
  change y + πc w = x + πc (chart x (atBase y v) + (w-v))
  rw [map_add, ← add_assoc, map_sub]
  have hh : x + πc (chart x (atBase y v)) = atBase y v := (chart x).left_inv hv
  rw [hh]
  unfold atBase
  abel

scoped instance manifold : IsManifold I ∞ C := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨y,rfl⟩ ⟨x,rfl⟩ v hv
  have he := transition x y v hv.1.2
  apply ContDiffAt.contDiffWithinAt
  exact ContDiffAt.congr_of_eventuallyEq
    (contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const)) he

lemma rangeI : range I = univ := Set.range_id

lemma localTrans (x y : C) (v : V) (hv : atBase y v ∈ (chart x).source) :
    HasFDerivAt (chart x ∘ atBase y) (ContinuousLinearMap.id ℝ V) v :=
  (((hasFDerivAt_id v).sub_const v).const_add (chart x (atBase y v))).congr_of_eventuallyEq
    (transition x y v hv)

lemma changeId (x y p : C) (hx : p ∈ (chart x).source) (hy : p ∈ (chart y).source) :
    tangentCoordChange I x y p = ContinuousLinearMap.id ℝ V := by
  rw [tangentCoordChange_def, rangeI, fderivWithin_univ]
  have he : atBase x (chart x p) = p := (chart x).left_inv hx
  exact (localTrans y x (chart x p) (by rw [he]; exact hy)).fderiv

lemma baseSmooth (y : C) : ContMDiff I I ∞ (atBase y) := by
  intro v
  rw [contMDiffAt_iff_target]
  refine ⟨(baseCont y).continuousAt, ?_⟩
  rw [contMDiffAt_iff_contDiffAt]
  have he := transition (atBase y v) y v (mem_chart_source V _)
  exact ContDiffAt.congr_of_eventuallyEq
    (contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const)) he

def vec {x : C} (v : TangentSpace I x) : V := v

def eucForm : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ

def projX : V →L[ℝ] ℝ := EuclideanSpace.proj 0

lemma baseD (y : C) (v w : V) :
    vec (mfderiv I I (atBase y) v w) = w := by
  rw [((baseSmooth y).mdifferentiable (by simp) v).mfderiv, rangeI, fderivWithin_univ]
  have h := (localTrans (atBase y v) y v (mem_chart_source V _)).fderiv
  exact DFunLike.congr_fun h w

lemma chartD (x p : C) (hp : p ∈ (chart x).source) (v : TangentSpace I p) :
    (mfderiv I I (chart x) p v : V) = vec v := by
  have h := mfderiv_chartAt_eq_tangentCoordChange (I := I) (x := p) (y := x) hp
  exact DFunLike.congr_fun (h.trans (changeId p x p (mem_chart_source _ _) hp)) v

lemma fromCoords {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : C → F}
    (h : ∀ x : C, ContDiff ℝ ∞ (f ∘ atBase x)) :
    ContMDiff I 𝓘(ℝ,F) ∞ f := by
  intro x
  rw [contMDiffAt_iff_source, rangeI, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  exact (h x).contDiffAt

lemma smoothX : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x : C => x.1) := by
  apply fromCoords
  intro x
  change ContDiff ℝ ∞ (fun z : V => x.1 + z 0)
  exact contDiff_const.add projX.contDiff

lemma smoothA : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x : C => coeff x.1) :=
  (contMDiff_iff_contDiff.mpr coeffSmooth).comp smoothX

def metricForm (x : C) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (coeff x.1 • eucForm : V →L[ℝ] V →L[ℝ] ℝ)

lemma formApply (x : C) (v w : TangentSpace I x) :
    metricForm x v w = coeff x.1 * inner ℝ (vec v) (vec w) := rfl

lemma symmTriv (x p : C) (hp : p ∈ (chart x).source) (v : V) :
    vec ((trivializationAt V (TangentSpace I) x).symm p v) = v := by
  have h := TangentBundle.symmL_trivializationAt_eq_core (I := I) (b₀ := x) (b := p) hp
  have hv := DFunLike.congr_fun (h.trans (changeId x p p hp (mem_chart_source _ _))) v
  rw [Trivialization.symmL_apply _ (show p ∈ (trivializationAt V (TangentSpace I) x).baseSet from hp)] at hv
  exact hv

def geom : ContMDiffRiemannianMetric I ∞ V (fun x : C => TangentSpace I x) where
  inner := metricForm
  symm x v w := by rw [formApply, formApply, real_inner_comm]
  pos x v hv := by
    rw [formApply]
    exact mul_pos (cp _) (real_inner_self_pos.mpr (show vec v ≠ 0 from hv))
  isVonNBounded x := by
    change Bornology.IsVonNBounded ℝ {v : V | coeff x.1 * inner ℝ v v < 1}
    refine Bornology.IsVonNBounded.subset ?_ (NormedSpace.isVonNBounded_ball ℝ V 1)
    intro v hv
    change coeff x.1 * inner ℝ v v < 1 at hv
    rw [Metric.mem_ball, dist_zero_right]
    rw [real_inner_self_eq_norm_sq] at hv
    nlinarith [mul_le_mul_of_nonneg_right (coeffLower x.1) (sq_nonneg ‖v‖)]
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    have hf : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) ∞
        (fun p : C => coeff p.1 • eucForm) x :=
      (smoothA x).smul contMDiffAt_const
    apply hf.congr_of_eventuallyEq
    filter_upwards [(chart x).open_source.mem_nhds (mem_chart_source V x)] with p hp
    simp only [hom_trivializationAt_apply]
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    have ht : p ∈ (trivializationAt V (TangentSpace I) x).baseSet := hp
    rw [inCoordinates_apply_eq₂ ht ht (mem_univ _)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    rw [formApply, symmTriv x p hp, symmTriv x p hp]
    rfl

scoped instance bundle : RiemannianBundle (fun x : C => TangentSpace I x) :=
  ⟨geom.toRiemannianMetric⟩

scoped instance bundleDiff :
    IsContMDiffRiemannianBundle I ∞ V (fun x : C => TangentSpace I x) :=
  ⟨geom.inner, geom.contMDiff, fun _ _ _ => rfl⟩

scoped instance bundleCont :
    IsContinuousRiemannianBundle V (fun x : C => TangentSpace I x) :=
  ⟨geom.inner, geom.contMDiff.continuous, fun _ _ _ => rfl⟩

lemma innerG (x : C) (v w : TangentSpace I x) :
    inner ℝ v w = coeff x.1 * inner ℝ (vec v) (vec w) := rfl

def factor (x : C) := √(coeff x.1)

lemma normG (x : C) (v : TangentSpace I x) : ‖v‖ = factor x * ‖vec v‖ := by
  rw [norm_eq_sqrt_real_inner, innerG, real_inner_self_eq_norm_sq, sqrt_mul (cp _).le,
    sqrt_sq (norm_nonneg _)]
  rfl

lemma facCont : Continuous factor := smoothA.continuous.sqrt
lemma facPos (x : C) : 0 < factor x := Real.sqrt_pos_of_pos (cp _)
lemma facOne (x : C) : 1 ≤ factor x := Real.one_le_sqrt.mpr (coeffLower _)
lemma facSq (x : C) : factor x ^ 2 = coeff x.1 := Real.sq_sqrt (cp _).le

lemma lengthLift (p : C) (f : ℝ → V) (h : ContDiff ℝ 1 f) (a b : ℝ) :
    pathELength I (atBase p ∘ f) a b =
    ∫⁻ t in Icc a b, ENNReal.ofReal (factor (atBase p (f t)) * ‖deriv f t‖) := by
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  rw [mfderiv_comp t ((baseSmooth p).mdifferentiable (by simp) (f t))
    (mdifferentiableAt_iff_differentiableAt.mpr (h.differentiable one_ne_zero t)),
    ContinuousLinearMap.comp_apply, ← ofReal_norm, normG, mfderiv_eq_fderiv]
  exact congrArg (fun v : V => ENNReal.ofReal (factor (atBase p (f t)) * ‖v‖))
    (baseD p (f t) (deriv f t))

lemma straight (p : C) (v w : V) {a b : ℝ} (hab : a ≤ b) :
    riemannianEDist I (atBase p (v+a • w)) (atBase p (v+b • w)) ≤
      ENNReal.ofReal (‖w‖ * ∫ t in a..b, factor (atBase p (v+t • w))) := by
  let f := fun t : ℝ => v+t • w
  have h : ContDiff ℝ 1 f := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 (atBase p ∘ f) :=
    ((baseSmooth p).of_le (by simp)).comp (contMDiff_iff_contDiff.mpr h)
  apply (riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl hab).trans
  have hc : Continuous fun t : ℝ => factor (atBase p (v + t • w)) :=
    facCont.comp ((baseCont p).comp h.continuous)
  have hd (t : ℝ) : deriv f t = w := by
    have he := (((hasDerivAt_id' t).smul_const w).const_add v).deriv
    simpa only [one_smul] using he
  rw [lengthLift p f h, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((hc.continuousOn.integrableOn_compact isCompact_Icc).const_mul ‖w‖)
      (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (facPos _).le)]
  apply le_of_eq
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  rw [hd, mul_comm]

lemma finiteDist (p q : C) : riemannianEDist I p q ≠ ⊤ := by
  have h := straight p 0 (up (q-p)) zero_le_one
  rw [zero_smul, zero_add, zero_add, one_smul, baseZero, atBase, down_up,
    add_sub_cancel] at h
  exact ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top)

scoped instance (priority := high) cylMetric : MetricSpace C :=
  letI : EMetricSpace C := EMetricSpace.ofRiemannianMetric I C
  EMetricSpace.toMetricSpace finiteDist

scoped instance (priority := high) cylPM : PseudoMetricSpace C := cylMetric.toPseudoMetricSpace
scoped instance (priority := high) cylPE : PseudoEMetricSpace C := cylPM.toPseudoEMetricSpace
scoped instance (priority := high) cylEM : EMetricSpace C := cylMetric.toEMetricSpace
scoped instance (priority := high) cylUniform : UniformSpace C := cylPM.toUniformSpace

lemma cylinderEDist (x y : C) : edist x y = riemannianEDist I x y := rfl

scoped instance isRiem : IsRiemannianManifold I C := ⟨cylinderEDist⟩

lemma lineBound (p : C) (v w : V) {a b : ℝ} (hab : a ≤ b) :
    dist (atBase p (v+a • w)) (atBase p (v+b • w)) ≤
      ‖w‖ * ∫ t in a..b, factor (atBase p (v+t • w)) := by
  have h := straight p v w hab
  rw [← cylinderEDist, edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg hab fun t _ => (facPos _).le))).mp h

def bounds (k : ℕ) := (coeffBound k).choose * ‖projX‖ ^ k

lemma boundIter (k : ℕ) (s a : ℝ) (ha : |a| ≤ 1) (z : V) :
    ‖iteratedFDeriv ℝ k (fun q : V => coeff (s + q 0) * a) z‖ ≤ bounds k := by
  let f := fun t : ℝ => coeff (s+t)
  have hf : ContDiff ℝ ∞ f := coeffSmooth.comp (contDiff_const.add contDiff_id)
  have hd : ContDiff ℝ (k : ℕ∞ω) (f ∘ projX) := (hf.comp projX.contDiff).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
  have he : (fun q : V => coeff (s + q 0) * a) = a • (f ∘ projX) :=
    funext fun q => mul_comm _ _
  rw [he, iteratedFDeriv_const_smul_apply hd.contDiffAt, norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans ?_
  rw [projX.iteratedFDeriv_comp_right hf _ (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, bounds]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
  unfold f
  rw [iteratedFDeriv_comp_add_left, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (coeffBound k).choose_spec _

lemma metricExpr (x : C) (z v w : V) :
    chartMetric (M := C) (d := 2) (chart x) z v w = coeff (x.1 + z 0) * inner ℝ v w := by
  unfold chartMetric
  rw [chartSymm]
  dsimp only
  rw [innerG, baseD, baseD]
  rfl

lemma geomBounds : boundedGeometry (d := 2) (M := C) := by
  refine ⟨1/4, Heat.cap, bounds, by norm_num, Heat.capOne, fun x =>
    ⟨chart x, mem_chart_source V x, center x, chartTarget x, ?_,
      (baseSmooth x).contMDiffOn, ?_, ?_⟩⟩
  · exact contMDiffOn_chart (I := I) (x := x)
  · intro z _ v
    rw [metricExpr, real_inner_self_eq_norm_sq]
    exact ⟨mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ Heat.capOne).trans (coeffLower _))
      (sq_nonneg _), mul_le_mul_of_nonneg_right (Heat.coeffCap _) (sq_nonneg _)⟩
  · intro k v w hv hw z hz
    rw [iteratedFDerivWithin_of_isOpen _ (chart x).open_target hz]
    simp only [metricExpr]
    exact boundIter k _ _ ((abs_real_inner_le_norm v w).trans
      (mul_le_one₀ hv (norm_nonneg _) hw)) z

def outVec {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : E}
    (v : TangentSpace 𝓘(ℝ,E) x) : E := v

lemma outNorm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : E}
    (v : TangentSpace 𝓘(ℝ,E) x) : ‖v‖ₑ = ENNReal.ofReal ‖outVec v‖ := by
  rw [ofReal_norm]
  exact enorm_tangentSpace_vectorSpace

lemma lowerDist {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : C} {L b : ℝ} (hL : 0 ≤ L) (hb : dist x y < b)
    (f : C → E)
    (hf : ∀ z, dist x z < b → ContMDiffAt I 𝓘(ℝ,E) 1 f z)
    (hd : ∀ z, dist x z < b → ∀ v : TangentSpace I z,
      L * ‖outVec (mfderiv I 𝓘(ℝ,E) f z v)‖ ≤ ‖v‖) :
    L * dist (f x) (f y) ≤ dist x y := by
  by_contra! h
  let r := min b (L * dist (f x) (f y))
  have hr : dist x y < r := lt_min hb h
  have he : riemannianEDist I x y < ENNReal.ofReal r := by
    rw [← cylinderEDist, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr hr
  obtain ⟨γ,hx,hy,hγ,hg,-⟩ := exists_lt_locally_constant_of_riemannianEDist_lt he zero_lt_one
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dist x (γ t) < b := by
    have hi := (riemannianEDist_le_pathELength hγ.contMDiffOn hx rfl ht.1).trans_lt
      ((pathELength_mono le_rfl ht.2).trans_lt hg)
    rw [← cylinderEDist, edist_dist] at hi
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp hi).trans_le (min_le_left _ _)
  have hF : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 (f ∘ γ) (Icc 0 1) :=
    fun t ht => ((hf _ (hs t ht)).comp t (hγ t)).contMDiffWithinAt
  have hl : edist (f x) (f y) ≤ pathELength 𝓘(ℝ,E) (f ∘ γ) 0 1 := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ,E))]
    exact riemannianEDist_le_pathELength hF (congrArg f hx) (congrArg f hy) zero_le_one
  have hi : ENNReal.ofReal L * pathELength 𝓘(ℝ,E) (f ∘ γ) 0 1 ≤ pathELength I γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    rw [mfderiv_comp t ((hf _ (hs t ht)).mdifferentiableAt one_ne_zero)
      (hγ.mdifferentiable one_ne_zero t), ContinuousLinearMap.comp_apply,
      outNorm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal (hd _ (hs t ht) _)
  have hi' := ((mul_le_mul_right hl (ENNReal.ofReal L)).trans hi).trans_lt hg
  rw [edist_dist, ← ENNReal.ofReal_mul hL] at hi'
  exact (not_lt_of_ge (min_le_right b _)) ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hL dist_nonneg)).mp hi')

lemma axialD (p : C) (v : TangentSpace I p) :
    outVec (mfderiv I 𝓘(ℝ,ℝ) (fun x : C => x.1) p v) = vec v 0 := by
  have h : (fun x : C => x.1) =ᶠ[𝓝 p] fun x => p.1 + projX (chart p x) := by
    filter_upwards [(chart p).open_source.mem_nhds (mem_chart_source V p)] with x hx
    exact (congrArg Prod.fst ((chart p).left_inv hx)).symm
  have he := (contMDiffOn_chart (I := I) (n := ∞) (x := p)).contMDiffAt
    ((chart p).open_source.mem_nhds (mem_chart_source V p))
  let f : V → ℝ := fun z => p.1 + projX z
  have hd : HasFDerivAt f projX (chart p p) := projX.hasFDerivAt.const_add _
  have hh : (fun x : C => x.1) =ᶠ[𝓝 p] (f ∘ chart p) := h
  rw [hh.mfderiv_eq, mfderiv_comp p (mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt)
    (he.mdifferentiableAt (by simp))]
  erw [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, hd.fderiv]
  exact congrArg projX (chartD p p (mem_chart_source V p) v)

lemma axisLe (p q : C) : |p.1-q.1| ≤ dist p q := by
  have h := lowerDist zero_le_one (lt_add_one (dist p q)) (fun x : C => x.1)
    (fun z _ => (smoothX z).of_le (by simp)) (by
      intro z _ v
      rw [axialD, normG, one_mul, Real.norm_eq_abs]
      exact (coord0 _).trans (le_mul_of_one_le_left (norm_nonneg _) (facOne z)))
  rwa [one_mul, Real.dist_eq] at h

scoped instance proper : ProperSpace C where
  isCompact_closedBall x r := by
    have h : IsCompact (Icc (x.1-r) (x.1+r) ×ˢ (univ : Set T)) :=
      isCompact_Icc.prod isCompact_univ
    apply h.of_isClosed_subset Metric.isClosed_closedBall
    intro y hy
    have hb := abs_le.mp ((axisLe y x).trans (Metric.mem_closedBall.mp hy))
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩

lemma notCompact : ¬ IsCompact (univ : Set C) := by
  intro h
  obtain ⟨R,hR⟩ := h.exists_bound_of_continuousOn (continuous_fst (X := ℝ) (Y := T)).continuousOn
  have hi : ‖R+1‖ ≤ R := hR (R+1,0) (mem_univ _)
  rw [Real.norm_eq_abs] at hi
  linarith [le_abs_self (R+1)]

lemma atExpr (p : C) (v : V) : atBase p v = (p.1 + v 0,p.2 + (v 1 : T)) := rfl

lemma lengthBound (p : C) (v w : V) {U : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, factor (atBase p (v + t • (w-v))) ≤ U) :
    dist (atBase p v) (atBase p w) ≤ U * dist v w := by
  have hc : Continuous fun t : ℝ => factor (atBase p (v + t • (w-v))) :=
    facCont.comp ((baseCont p).comp (continuous_const.add (continuous_id'.smul continuous_const)))
  have he := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) h
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at he
  have hl := lineBound p v (w-v) zero_le_one
  rw [zero_smul, add_zero, one_smul, add_sub_cancel] at hl
  rw [dist_comm v w, dist_eq_norm, mul_comm U]
  exact hl.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))

lemma normAx (s : ℝ) : ‖xy.symm (s,0)‖ = |s| := by
  rw [← sqrt_sq (norm_nonneg _), norm2, xy_0, xy_1, zero_pow (by decide : 2 ≠ 0), add_zero, sqrt_sq_eq_abs]

lemma normAng (s : ℝ) : ‖xy.symm (0,s)‖ = |s| := by
  rw [← sqrt_sq (norm_nonneg _), norm2, xy_0, xy_1, zero_pow (by decide : 2 ≠ 0),
    zero_add, sqrt_sq_eq_abs]

lemma rotationLe (θ : T) : dist ((0,θ) : C) 0 ≤ 1/2 := by
  let w := xy.symm (0,rep θ)
  have h : ∀ t ∈ Icc (0:ℝ) 1, factor (atBase 0 (0+t • (w-0))) ≤ 1 := by
    intro t _
    simp [factor, atExpr, w, xy_0, coeffZero]
  have hb := lengthBound 0 0 w h
  rw [baseZero, atExpr, Prod.fst_zero, Prod.snd_zero, zero_add, zero_add,
    show w 0 = 0 from rfl, show w 1 = rep θ from rfl, repCo, one_mul,
    dist_zero_left w, normAng] at hb
  rw [dist_comm]
  exact hb.trans (abs_le.mpr ⟨by linarith [(repInt θ).1], (repInt θ).2⟩)

lemma distances : DistanceBounds (0 : C) (fun x => x.1) := by
  constructor
  · intro x
    simpa only [Prod.fst_zero, sub_zero] using axisLe x 0
  intro n x hx
  let q : C := (0,x.2)
  let w := xy.symm (scale n,0)
  have ha : x.1 / scale n ≤ 0 := by linarith [hx.2]
  have he (t : ℝ) : atBase q (0+t • w) = (scale n * t,x.2) := by
    rw [zero_add, atExpr]
    simp [q, w, xy_0, xy_1, mul_comm]
  have hl := lineBound q 0 w ha
  simp only [he, mul_zero, mul_div_cancel₀ _ (sp n).ne', Prod.mk.eta, w, normAx,
    abs_of_pos (sp n)] at hl
  apply (dist_triangle x q 0).trans
  rw [add_comm (1/2:ℝ)]
  exact add_le_add hl (rotationLe _)

lemma localBounds (p : C) (v : V) {L U : ℝ}
    (hL : 0 < L) (h₁ : L < factor (atBase p v)) (h₂ : factor (atBase p v) < U) :
    ∃ ε > 0, ∀ w ∈ Metric.ball v ε,
      (L ≤ factor (atBase p w) ∧ factor (atBase p w) ≤ U) ∧
        ∀ z ∈ Metric.ball v ε, L * dist w z ≤ dist (atBase p w) (atBase p z) ∧
          dist (atBase p w) (atBase p z) ≤ U * dist w z := by
  let q := atBase p v
  have hn : (chart q).source ∩ factor ⁻¹' Ioo L U ∈ 𝓝 q :=
    inter_mem ((chart q).open_source.mem_nhds (mem_chart_source V q))
      (facCont.continuousAt (Ioo_mem_nhds h₁ h₂))
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp hn
  have hv : atBase p ⁻¹' Metric.ball q (δ/4) ∈ 𝓝 v :=
    (baseCont p).continuousAt (Metric.ball_mem_nhds q (by linarith))
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hv (Metric.ball_mem_nhds v (by norm_num : (0:ℝ) < 1/4)))
  have hnear (w) (hw : w ∈ Metric.ball v ε) : dist (atBase p w) q < δ/4 :=
    Metric.mem_ball.mp (hBall hw).1
  have hfac (w) (hw : w ∈ Metric.ball v ε) : factor (atBase p w) ∈ Ioo L U :=
    (hB (Metric.mem_ball.mpr ((hnear w hw).trans (by linarith)))).2
  have hChart (w) (hw : w ∈ Metric.ball v ε) : chart q (atBase p w) = w-v := by
    have ht : w-v ∈ (chart q).target := by
      rw [chartTarget, Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
      exact Metric.mem_ball.mp (hBall hw).2
    have he : atBase q (w-v) = atBase p w := by
      unfold q atBase
      rw [map_sub]
      abel
    exact (congrArg (chart q) he.symm).trans ((chart q).right_inv ht)
  refine ⟨ε,hε,fun w hw => ⟨⟨(hfac w hw).1.le, (hfac w hw).2.le⟩,fun z hz => ⟨?_,?_⟩⟩⟩
  · have hd : dist (atBase p w) (atBase p z) < δ/2 := by
      apply lt_of_le_of_lt (dist_triangle _ q _)
      rw [dist_comm q]
      linarith [hnear w hw, hnear z hz]
    have hsmall (x : C) (hx : dist (atBase p w) x < δ/2) :
        x ∈ (chart q).source ∩ factor ⁻¹' Ioo L U := by
      apply hB
      rw [Metric.mem_ball]
      apply lt_of_le_of_lt (dist_triangle _ (atBase p w) _)
      rw [dist_comm x]
      linarith [hnear w hw]
    have he := lowerDist hL.le hd (chart q) (by
      intro x hx
      exact (contMDiffOn_chart (I := I) (n := 1) (x := q)).contMDiffAt
        ((chart q).open_source.mem_nhds (hsmall x hx).1)) (by
      intro x hx u
      have he : outVec (mfderiv I I (chart q) x u) = vec u :=
        chartD _ _ (hsmall x hx).1 _
      rw [he, normG]
      exact mul_le_mul_of_nonneg_right (hsmall x hx).2.1.le (norm_nonneg _))
    rwa [hChart w hw, hChart z hz, dist_sub_right] at he
  · apply lengthBound
    intro t ht
    suffices h : w+t • (z-w) ∈ Metric.ball v ε from (hfac _ h).2.le
    rw [show w+t • (z-w) = (1-t) • w + t • z by module]
    exact (convex_ball v ε) hw hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

end CylinderRebound.Cyl

end

/-!
### Hausdorff measure in strip coordinates

Euclidean Hausdorff measure is a fixed positive Haar multiple of Lebesgue
measure. Compare the two metrics on small balls, partition a countable cover
and send the distortion to one. This determines the density even at the cut
of the chosen angular representatives.
-/

noncomputable section

namespace CylinderRebound.Cyl
open Real Filter Set MeasureTheory Bundle OMA.S_mo_485585
open scoped Topology ContDiff Manifold Bundle ENNReal NNReal

open Heat Manifold Measure

def wrap (θ : T) (p : Plane) := atBase (0,θ) (xy.symm p)
def unwrap (θ : T) (x : C) : Plane := (x.1,rep (x.2-θ))

lemma wrapExpr (θ : T) (p : Plane) : wrap θ p = (p.1,θ+(p.2 : T)) := by
  rw [wrap, atExpr, xy_0, xy_1, zero_add]

lemma wrapCont (θ : T) : Continuous (wrap θ) := (baseCont _).comp xy.symm.continuous

lemma repMeas : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1:ℝ) (-1/2)).measurable

lemma unwrapMeas (θ : T) : Measurable (unwrap θ) :=
  measurable_fst.prodMk (repMeas.comp (measurable_snd.sub_const θ))

def band : Set Plane := univ ×ˢ interval

lemma bandMeas : MeasurableSet band := MeasurableSet.univ.prod measurableSet_Ioc

lemma wrapUnwrap (θ : T) (x : C) : wrap θ (unwrap θ x) = x := by
  rw [wrapExpr, unwrap]
  simp only [repCo, add_sub_cancel, Prod.mk.eta]

lemma unwrapWrap (θ : T) {p : Plane} (hp : p ∈ band) : unwrap θ (wrap θ p) = p := by
  rw [wrapExpr, unwrap]
  simp only [add_sub_cancel_left, coRep hp.2, Prod.mk.eta]

lemma stripRestrict : strip = (volume : Measure Plane).restrict band := by
  rw [Measure.volume_eq_prod, band, ← Measure.prod_restrict, Measure.restrict_univ]
  rfl

def H (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] : Measure X :=
  Measure.hausdorffMeasure (2:ℝ)

instance haar : IsAddHaarMeasure (H V) := by
  have he : (2 : ℝ) = (Module.finrank ℝ V : ℝ) := by simp [V, Space]
  rw [H, he]
  infer_instance

instance haarXY : IsAddHaarMeasure ((H V).map xy) := xy.isAddHaarMeasure_map _

def κ : ℝ := (addHaarScalarFactor ((H V).map xy) volume : ℝ≥0)

lemma kPos : 0 < κ := by
  exact_mod_cast addHaarScalarFactor_pos_of_isAddHaarMeasure ((H V).map xy) volume

lemma eucVol (s : Set Plane) (hs : MeasurableSet s) :
    H V (xy ⁻¹' (s ∩ band)) = ENNReal.ofReal κ * strip s := by
  have he : (H V).map xy = ENNReal.ofReal κ • (volume : Measure Plane) := by
    rw [κ, ENNReal.ofReal_coe_nnreal]
    exact isAddLeftInvariant_eq_smul _ _
  rw [← Measure.map_apply xy.continuous.measurable (hs.inter bandMeas), he,
    stripRestrict, Measure.restrict_apply hs, Measure.smul_apply, smul_eq_mul]

def cylVol (θ : T) : Measure Plane := (H C).map (unwrap θ)

lemma cylVolSet (θ : T) (s : Set Plane) (hs : MeasurableSet s) :
    cylVol θ s = H C (atBase (0,θ) '' (xy ⁻¹' (s ∩ band))) := by
  rw [cylVol, Measure.map_apply (unwrapMeas θ) hs]
  congr 1
  ext x
  constructor
  · intro hx
    refine ⟨xy.symm (unwrap θ x), ?_, wrapUnwrap θ x⟩
    rw [mem_preimage, xy.apply_symm_apply]
    exact ⟨hx, mem_univ _, repInt _⟩
  · rintro ⟨v,hv,rfl⟩
    change xy v ∈ s ∩ band at hv
    have h := unwrapWrap θ hv.2
    rw [wrap, xy.symm_apply_apply] at h
    exact show unwrap θ (atBase (0,θ) v) ∈ s by rw [h]; exact hv.1

lemma volumeUpper {X Y : Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] {s : Set X} {f : X → Y}
    {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y) :
    H Y (f '' s) ≤ ENNReal.ofReal (K^2) * H X s := by
  have hl : LipschitzOnWith ⟨K,hk⟩ f s := LipschitzOnWith.of_dist_le_mul h
  have he := hl.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2)
  rw [ENNReal.rpow_two] at he
  rw [ENNReal.ofReal_pow hk, ENNReal.ofReal_eq_coe_nnreal hk]
  exact he

lemma volumeLower {X Y : Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [Nonempty X]
    {s : Set X} {f : X → Y} {K : ℝ} (hk : 0 < K)
    (h : ∀ x ∈ s, ∀ y ∈ s, K * dist x y ≤ dist (f x) (f y)) :
    ENNReal.ofReal (K^2) * H X s ≤ H Y (f '' s) := by
  have hi : InjOn f s := by
    intro x hx y hy he
    by_contra hn
    have hb := h x hx y hy
    rw [he, dist_self] at hb
    exact (mul_pos hk (dist_pos.mpr hn)).not_ge hb
  let g := Function.invFunOn f s
  have hg : LeftInvOn g f s := hi.leftInvOn_invFunOn
  have hu : H X (g '' (f '' s)) ≤ ENNReal.ofReal (K⁻¹^2) * H Y (f '' s) := by
    apply volumeUpper (inv_nonneg.mpr hk.le)
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hg hx, hg hy, le_inv_mul_iff₀ hk]
    exact h _ hx _ hy
  rw [hg.image_image] at hu
  apply (mul_le_mul_right hu (ENNReal.ofReal (K^2))).trans
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg K), ← mul_pow, mul_inv_cancel₀ hk.ne',
    one_pow, ENNReal.ofReal_one, one_mul]

def wtC (p : Plane) : ℝ := κ * coeff p.1

lemma wtCont : Continuous wtC := continuous_const.mul (coeffSmooth.continuous.comp continuous_fst)

lemma wtPos (p : Plane) : 0 < wtC p := mul_pos kPos (cp _)

def stripVol : Measure Plane := strip.withDensity fun p => ENNReal.ofReal (wtC p)

lemma stripVolSet {s : Set Plane} (hs : MeasurableSet s) {L U : ℝ}
    (h : ∀ p ∈ s, L^2 ≤ coeff p.1 ∧ coeff p.1 ≤ U^2) :
    ENNReal.ofReal (L^2) * H V (xy ⁻¹' (s ∩ band)) ≤ stripVol s ∧
    stripVol s ≤ ENNReal.ofReal (U^2) * H V (xy ⁻¹' (s ∩ band)) := by
  rw [eucVol _ hs, stripVol, withDensity_apply _ hs, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg L), ← ENNReal.ofReal_mul (sq_nonneg U),
    ← setLIntegral_const, ← setLIntegral_const]
  constructor
  · apply setLIntegral_mono' hs
    intro p hp
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h p hp).1 kPos.le
  · apply setLIntegral_mono' hs
    intro p hp
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm (U^2)]
    exact mul_le_mul_of_nonneg_left (h p hp).2 kPos.le

lemma ratioBound {a r : ℝ} (hr : 1 < r) {m x y : ℝ≥0∞}
    (hx : x ≤ ENNReal.ofReal ((a*r)^2) * m)
    (hy : ENNReal.ofReal ((a/r)^2) * m ≤ y) :
    x ≤ ENNReal.ofReal (r^4) * y := by
  have h : 0 < r := zero_lt_one.trans hr
  have he : (a*r)^2 = r^4 * (a/r)^2 := by field_simp
  apply hx.trans
  rw [he, ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact mul_le_mul_right hy _

lemma localVolume (θ : T) {r : ℝ} (hr : 1 < r) (p : Plane) :
    ∃ W : Set Plane, IsOpen W ∧ p ∈ W ∧ ∀ s ⊆ W, MeasurableSet s →
      cylVol θ s ≤ ENNReal.ofReal (r^4) * stripVol s ∧
      stripVol s ≤ ENNReal.ofReal (r^4) * cylVol θ s := by
  let q : C := (0,θ)
  let v := xy.symm p
  let a := factor (atBase q v)
  have ha : 0 < a := facPos _
  have h₀ := zero_lt_one.trans hr
  have hL := div_pos ha h₀
  have hU := mul_pos ha h₀
  obtain ⟨ε,hε,h⟩ := localBounds q v (U := a*r) hL
    (div_lt_self ha hr) (lt_mul_of_one_lt_right ha hr)
  refine ⟨xy.symm ⁻¹' Metric.ball v ε, Metric.isOpen_ball.preimage xy.symm.continuous,
    Metric.mem_ball_self hε, ?_⟩
  intro s hs hms
  have hs' (x : V) (hx : x ∈ xy ⁻¹' (s ∩ band)) : x ∈ Metric.ball v ε := by
    have hx' : xy.symm (xy x) ∈ Metric.ball v ε := hs hx.1
    rwa [xy.symm_apply_apply] at hx'
  have hS := stripVolSet (L := a/r) (U := a*r) hms (by
    intro z hz
    have hb := (h _ (hs hz)).1
    have he : (factor (atBase q (xy.symm z)))^2 = coeff z.1 := by
      change factor (wrap θ z) ^ 2 = _
      rw [facSq, wrapExpr]
    rw [← he]
    exact ⟨pow_le_pow_left₀ hL.le hb.1 2, pow_le_pow_left₀ (facPos _).le hb.2 2⟩)
  rw [cylVolSet θ _ hms]
  constructor
  · apply ratioBound hr _ hS.1
    exact volumeUpper hU.le fun x hx y hy => ((h x (hs' x hx)).2 y (hs' y hy)).2
  · apply ratioBound hr hS.2
    exact volumeLower hL fun x hx y hy => ((h x (hs' x hx)).2 y (hs' y hy)).1

lemma localToGlobal (μ ν : Measure Plane) (c : ℝ≥0∞)
    (h : ∀ p : Plane, ∃ W : Set Plane, IsOpen W ∧ p ∈ W ∧
      ∀ s ⊆ W, MeasurableSet s → μ s ≤ c * ν s)
    (s : Set Plane) (hs : MeasurableSet s) : μ s ≤ c * ν s := by
  choose W ho hw hW using h
  obtain ⟨u,hu,hU⟩ := countable_cover_nhds (fun p => (ho p).mem_nhds (hw p))
  have hne : u.Nonempty := by
    obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (hU.symm ▸ mem_univ (0:Plane) :
      (0:Plane) ∈ ⋃ x ∈ u, W x)
    exact ⟨x,hx⟩
  obtain ⟨e,rfl⟩ := hu.exists_eq_range hne
  let S := fun n => s ∩ W (e n)
  have he : s = ⋃ n, disjointed S n := by
    rw [iUnion_disjointed]
    simp only [S, ← inter_iUnion]
    rw [biUnion_range] at hU
    rw [hU, inter_univ]
  have hm := MeasurableSet.disjointed (f := S) fun n => hs.inter (ho _).measurableSet
  rw [he, measure_iUnion (disjoint_disjointed _) hm, measure_iUnion (disjoint_disjointed _) hm,
    ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun n => hW (e n) _ ((disjointed_subset S n).trans inter_subset_right)
    (hm _)

lemma tightBound {x y : ℝ≥0∞} (h : ∀ r : ℝ, 1 < r → x ≤ ENNReal.ofReal (r^4) * y) :
    x ≤ y := by
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (r^4)) (𝓝[>] 1) (𝓝 1) := by
    have hc : Continuous fun r : ℝ => ENNReal.ofReal (r^4) :=
      ENNReal.continuous_ofReal.comp (continuous_id'.pow 4)
    simpa using (hc.continuousWithinAt (x := 1) (s := Ioi 1)).tendsto
  have ht' : Tendsto (fun r : ℝ => ENNReal.ofReal (r^4) * y) (𝓝[>] 1) (𝓝 y) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const (b := y) ht (Or.inl one_ne_zero)
  exact ge_of_tendsto ht' (mem_of_superset self_mem_nhdsWithin fun r hr => h r hr)

lemma volumeLaw (θ : T) : cylVol θ = stripVol := by
  ext s hs
  apply le_antisymm
  · apply tightBound
    intro r hr
    apply localToGlobal _ _ _ _ s hs
    intro p
    obtain ⟨W,ho,hp,hw⟩ := localVolume θ hr p
    exact ⟨W,ho,hp,fun t h ht => (hw t h ht).1⟩
  · apply tightBound
    intro r hr
    apply localToGlobal _ _ _ _ s hs
    intro p
    obtain ⟨W,ho,hp,hw⟩ := localVolume θ hr p
    exact ⟨W,ho,hp,fun t h ht => (hw t h ht).2⟩

abbrev μC : Measure C := volumeMeasure (d := 2)

lemma transfer (θ : T) {f : C → ℝ} {g : Plane → ℝ} (hg : Measurable g)
    (h : ∀ p, f (wrap θ p) * wtC p = g p) :
    (Integrable f μC ↔ Integrable g strip) ∧ (∫ x, f x ∂μC) = ∫ p, g p ∂strip := by
  let u : Plane → ℝ := fun p => g p / wtC p
  let ρ : Plane → ℝ≥0∞ := fun p => ENNReal.ofReal (wtC p)
  have hu : Measurable u := hg.div wtCont.measurable
  have hm : Measurable ρ := wtCont.measurable.ennreal_ofReal
  have ht : ∀ᵐ p ∂strip, ρ p < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : f = u ∘ unwrap θ := by
    funext x
    rw [Function.comp_apply, show u (unwrap θ x) = g (unwrap θ x) / wtC (unwrap θ x) from rfl, ← h, wrapUnwrap,
      mul_div_cancel_right₀ _ (wtPos _).ne']
  have he' : (fun p => u p * (ρ p).toReal) = g := by
    funext p
    rw [show ρ p = ENNReal.ofReal (wtC p) from rfl, ENNReal.toReal_ofReal (wtPos _).le]
    exact div_mul_cancel₀ _ (wtPos p).ne'
  have hV : μC.map (unwrap θ) = strip.withDensity ρ := by
    have hi : μC = H C := by norm_num [μC,volumeMeasure,H]
    rw [hi]
    exact volumeLaw θ
  have hi : (∫ x, (u ∘ unwrap θ) x ∂μC) = ∫ p, u p ∂μC.map (unwrap θ) :=
    (integral_map (unwrapMeas θ).aemeasurable hu.aestronglyMeasurable).symm
  rw [he, ← integrable_map_measure hu.aestronglyMeasurable (unwrapMeas θ).aemeasurable,
    hi, hV,
    integrable_withDensity_iff hm ht, he', integral_withDensity_eq_integral_toReal_smul hm ht]
  refine ⟨Iff.rfl, ?_⟩
  apply integral_congr_ae
  exact Eventually.of_forall fun p =>
    (mul_comm _ _).trans (congrFun he' p)

end CylinderRebound.Cyl

end

noncomputable section

namespace CylinderRebound.Cyl
open Real Filter Set MeasureTheory Bundle OMA.S_mo_485585
open scoped Topology ContDiff Manifold Bundle ENNReal NNReal

open Heat Manifold
/-!
### The conservative heat kernel and the counterexample

Descend the periodic kernel and divide by the Haar constant. The coordinate
gradient identity converts its weak equation to the specified intrinsic one.
Finally the zero mode and the axial integration formula give the hypotheses
of the exponential-time argument.
-/

abbrev J := 𝓘(ℝ,ℝ)

def heat (t : ℝ) (y x : C) :=
  (perPK 0 t y.1 x.1).lift (x.2-y.2) / κ

lemma heatWrap (t : ℝ) (y : C) (p : Plane) :
    heat t y (wrap y.2 p) = pk 0 t y.1 p / κ := by
  rw [wrapExpr, heat]
  simp only [add_sub_cancel_left]
  rfl

lemma wrapBase (θ : T) (x : C) (v : V) :
    wrap θ (unwrap θ x + xy v) = atBase x v := by
  unfold wrap
  rw [map_add, xy.symm_apply_apply, atBase, map_add, ← add_assoc]
  exact congrArg (· + πc v) (wrapUnwrap θ x)

lemma descend {f : C → ℝ} {θ : T} (h : ContDiff ℝ ∞ (f ∘ wrap θ)) :
    ContMDiff I J ∞ f := by
  apply fromCoords
  intro x
  have he : f ∘ atBase x = (f ∘ wrap θ) ∘ (fun v => unwrap θ x + xy v) := by
    funext v
    simp only [Function.comp_apply, wrapBase]
  rw [he]
  exact h.comp (contDiff_const.add xy.contDiff)

lemma heatSmooth {t : ℝ} (ht : 0 < t) (y : C) : ContMDiff I J ∞ (heat t y) := by
  apply descend (θ := y.2)
  rw [show heat t y ∘ wrap y.2 = fun p => pk 0 t y.1 p / κ from funext (heatWrap t y)]
  exact (kernelSmooth 0 ht y.1).div_const _

lemma heatPos {t : ℝ} (ht : 0 < t) (y x : C) : 0 ≤ heat t y x := by
  rw [← wrapUnwrap y.2 x, heatWrap]
  exact div_nonneg (kernelPos ht _ _ _) kPos.le

lemma heatLaw (t : ℝ) (y : C) (p : Plane) :
    heat t y (wrap y.2 p) * wtC p = lawD t y.1 p := by
  rw [heatWrap, wtC, lawD, pk]
  have hk := kPos.ne'
  field_simp

lemma heatMean {t : ℝ} (ht : 0 < t) (y : C) {φ : C → ℝ} (hφ : Measurable φ) :
    expectation heat y φ t = ∫ p, φ (wrap y.2 p) * lawD t y.1 p ∂strip := by
  apply (transfer y.2 ((hφ.comp (wrapCont y.2).measurable).mul (lawCont ht y.1).measurable)
    _).2
  intro p
  rw [mul_assoc, heatLaw]
  rfl

lemma pullSmooth {φ : C → ℝ} (hφ : ContMDiff I J ∞ φ) (θ : T) :
    ContDiff ℝ ∞ (φ ∘ wrap θ) :=
  (contMDiff_iff_contDiff.mp ((hφ.comp (baseSmooth (0,θ))))).comp xy.symm.contDiff

lemma pullTest {φ : C → ℝ} (hφ : ContMDiff I J ∞ φ) (hc : IsCompact (tsupport φ)) (θ : T) :
    Test2 (φ ∘ wrap θ) := by
  refine ⟨pullSmooth hφ θ, ?_, Prod.fst '' tsupport φ, hc.image continuous_fst, ?_⟩
  · intro x z
    simp only [Function.comp_apply, wrapExpr, AddCircle.coe_add_period]
  · intro p hp
    change φ (wrap θ p) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hp ⟨wrap θ p, h, by rw [wrapExpr]⟩

abbrev grad (φ : C → ℝ) (x : C) := riemannianGradient (d := 2) φ x

lemma gradPair (φ : C → ℝ) (x : C) (v : TangentSpace I x) :
    coeff x.1 * inner ℝ (vec (grad φ x)) (vec v) =
      outVec (mfderiv I J φ x v) := by
  rw [← innerG]
  let : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ V)
  let := FiniteDimensional.complete ℝ (TangentSpace I x)
  have h : inner ℝ ((InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (mfderiv I J φ x)) v = outVec (mfderiv I J φ x v) :=
    InnerProductSpace.toDual_symm_apply
  exact h

def push (θ : T) (p v : Plane) : TangentSpace I (wrap θ p) :=
  mfderiv I I (atBase (0,θ)) (xy.symm p) (xy.symm v)

lemma pushVec (θ : T) (p v : Plane) : vec (push θ p v) = xy.symm v :=
  baseD _ _ _

lemma pullD {φ : C → ℝ} (hφ : ContMDiff I J ∞ φ) (θ : T) (p v : Plane) :
    fderiv ℝ (φ ∘ wrap θ) p v =
      coeff p.1 * inner ℝ (vec (grad φ (wrap θ p))) (xy.symm v) := by
  have he := gradPair φ (wrap θ p) (push θ p v)
  rw [pushVec, show (wrap θ p).1 = p.1 by rw [wrapExpr]] at he
  rw [he]
  let b := atBase (0,θ)
  have hc : Differentiable ℝ (φ ∘ b) :=
    (contMDiff_iff_contDiff.mp (hφ.comp (baseSmooth (0,θ)))).differentiable (by simp)
  change fderiv ℝ ((φ ∘ b) ∘ xy.symm) p v = _
  rw [fderiv_comp p (hc _) xy.symm.differentiableAt, ContinuousLinearMap.comp_apply,
    xy.symm.hasFDerivAt.fderiv]
  have hm := mfderiv_comp (xy.symm p) (hφ.mdifferentiable (by simp) (b (xy.symm p)))
    ((baseSmooth (0,θ)).mdifferentiable (by simp) (xy.symm p))
  rw [mfderiv_eq_fderiv] at hm
  exact DFunLike.congr_fun hm (xy.symm v)

lemma energyPair {φ ψ : C → ℝ} (hφ : ContMDiff I J ∞ φ) (hψ : ContMDiff I J ∞ ψ)
    (θ : T) (p : Plane) :
    inner ℝ (grad φ (wrap θ p)) (grad ψ (wrap θ p)) * coeff p.1 =
      energy (φ ∘ wrap θ) (ψ ∘ wrap θ) p := by
  unfold energy Xd Zd diff
  rw [innerG, show (wrap θ p).1 = p.1 by rw [wrapExpr],
    pullD hφ, pullD hψ, pullD hφ, pullD hψ]
  simp only [inner2, xy_0, xy_1]
  ring

lemma energyQuot {G : Plane → ℝ} (hG : ContDiff ℝ ∞ G)
    (F : Plane → ℝ) (p : Plane) :
    energy F (fun z => G z / κ) p * κ = energy F G p := by
  have hd := hG.div_const κ
  have hx : Xd (fun z => G z / κ) p = Xd G p / κ :=
    (xdAt hd p.1 p.2).unique ((xdAt hG p.1 p.2).div_const κ)
  have hz : Zd (fun z => G z / κ) p = Zd G p / κ :=
    (zdAt hd p.1 p.2).unique ((zdAt hG p.1 p.2).div_const κ)
  rw [energy, energy, hx, hz]
  have h := kPos.ne'
  field_simp

lemma energyCont {F G : Plane → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    Continuous (energy F G) :=
  ((diffSmooth hF _).continuous.mul (diffSmooth hG _).continuous).add
    ((diffSmooth hF _).continuous.mul (diffSmooth hG _).continuous)

lemma rateEq {φ : C → ℝ} (hφ : ContMDiff I J ∞ φ)
    {t : ℝ} (ht : 0 < t) (y : C) :
    rate heat y φ t = -(∫ p, energy (φ ∘ wrap y.2) (pk 0 t y.1) p ∂strip) := by
  have hG : ContDiff ℝ ∞ (pk 0 t y.1) := kernelSmooth 0 ht y.1
  unfold rate
  apply congrArg Neg.neg
  refine (transfer y.2 (energyCont (pullSmooth hφ y.2) hG).measurable ?_).2
  intro p
  rw [wtC, mul_comm κ, ← mul_assoc, energyPair hφ (heatSmooth ht y)]
  rw [show heat t y ∘ wrap y.2 = fun z => pk 0 t y.1 z / κ from funext (heatWrap t y)]
  exact energyQuot hG _ _

theorem heatKernel : isHeatKernel (d := 2) heat := by
  constructor
  · intro t ht y
    have he := transfer y.2 (lawCont ht y.1).measurable (heatLaw t y)
    exact ⟨heatSmooth ht y, heatPos ht y, he.1.mpr (lawInt ht y.1), he.2.trans (lawMass ht y.1)⟩
  intro y φ hφ hc
  have hf := pullTest hφ hc y.2
  have hm := hφ.continuous.measurable
  change Tendsto (expectation heat y φ) (𝓝[>] 0) (𝓝 (φ y)) ∧
    ∀ t > 0, HasDerivAt (expectation heat y φ) (rate heat y φ t) t
  constructor
  · obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hφ.continuous.continuousOn
    have hb : ∀ p, |(φ ∘ wrap y.2) p| ≤ max B 0 := by
      intro p
      by_cases hp : φ (wrap y.2 p) = 0
      · simp [hp]
      rw [← Real.norm_eq_abs]
      exact (hB _ (subset_tsupport φ hp)).trans (le_max_left _ _)
    have he : (φ ∘ wrap y.2) (y.1,0) = φ y := by simp [wrapExpr]
    have hi := initial y.1 hf.sm.continuous hb
    rw [he] at hi
    apply hi.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (heatMean ht y hm).symm
  · intro t ht
    rw [rateEq hφ ht]
    apply (flatHeat hf ht y.1).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact heatMean hs y hm

lemma axialIdentity : SpatialIdentity heat 0 (fun x => x.1) := by
  intro n g hg hc
  let f := zoom (scale n) g
  have hg' : g ∈ tests := ⟨hg, hc⟩
  have hf : f ∈ tests := zoomGood hg' (sp n)
  have hφ : ContMDiff I J ∞ (fun x : C => f x.1) :=
    (contMDiff_iff_contDiff.mpr (smooth hf)).comp smoothX
  refine ⟨hφ, ?_, ?_⟩
  · change IsCompact (tsupport (fun x : C => f x.1))
    have hh : HasCompactSupport (fun x : C => f x.1) :=
      HasCompactSupport.of_support_subset_isCompact
        ((cc hf).isCompact.prod (isCompact_univ (X := T)))
        (fun x hx => ⟨subset_tsupport f hx,mem_univ _⟩)
    exact hh.isCompact
  intro t ht
  have hψ : Measurable fun x : C => axialLap n g (x.1 / scale n) :=
    (lapTest n hg hc).1.continuous.measurable.comp (measurable_fst.div_const _)
  have he : (fun x : C => f x.1) ∘ wrap (0:C).2 = axis f := by
    funext p
    simp only [Function.comp_apply, wrapExpr, axis]
  change rate heat 0 (fun x : C => f x.1) t = _
  rw [rateEq hφ ht, he, heatMean ht 0 hψ, axialGreen hg' n ht]
  simp only [wrapExpr]

lemma marginalLaw : HasMarginal heat 0 (fun x => x.1) := by
  refine ⟨measurable_fst, ?_⟩
  rintro g hg ⟨B,hB⟩ t ht
  have he : Measurable fun x : C => g x.1 := hg.comp measurable_fst
  rw [heatMean ht _ he]
  simp only [wrapExpr,Prod.fst_zero]
  apply stripMean ht 0 g
  exact (lawInt ht 0).bdd_mul (hg.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hB p.1))

end CylinderRebound.Cyl

end

open CylinderRebound CylinderRebound.Cyl in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485585.main) :=
  disproof_of_cylinder notCompact geomBounds heatKernel distances axialIdentity
    (fun n _ => ⟨Heat.project marginalLaw n (by norm_num)⟩)
    (fun n _ => ⟨Heat.project marginalLaw n (by norm_num)⟩)
