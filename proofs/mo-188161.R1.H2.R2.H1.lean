import OMAReductions.R_mo_188161_R1_H2_R2
import Mathlib

-- Credit: @Qwert-ly

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real
namespace MeanOverlap

/-
We prove a trilinear integral bound for the maps x, y, (3/4) • (x - y).
This scaling lets us use the same radius-three ball for all three inputs.

On the line, transport each normalized input to the density exp (-π x²).
The three transported coordinates give a map into the plane via proj.
The Gaussian factors are bounded by the plane density, and weighted AM-GM
bounds the derivative factors by 4√5/9 times the Jacobian. We round this
constant up to 199/200 before tensorizing.

Continuous nonnegative inputs of compact support suffice throughout.
We pass to open sets by inner regularity in the last step.
-/
structure Good {E : Type} [TopologicalSpace E] (f : E → ℝ) : Prop where
  cont : Continuous f
  cpt : HasCompactSupport f
  nn : ∀ x, 0 ≤ f x

lemma Good.int {E : Type} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {f : E → ℝ} (hf : Good f) : Integrable f μ :=
  hf.cont.integrable_of_hasCompactSupport hf.cpt

def gauss (x : ℝ) : ℝ := Real.exp (-π * x ^ 2)

lemma gauss_pos (x : ℝ) : 0 < gauss x := Real.exp_pos _

lemma gauss_int : Integrable gauss := integrable_exp_neg_mul_sq Real.pi_pos

lemma gauss_mass : (∫ x, gauss x) = 1 := by
  unfold gauss
  rw [integral_gaussian, div_self Real.pi_pos.ne', Real.sqrt_one]

def cum (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Iic x, f t

lemma cum_diff {f : ℝ → ℝ} (hc : Continuous f) (hi : Integrable f) (x : ℝ) :
    HasDerivAt (cum f) (f x) x := by
  have he : cum f = fun u => (∫ t in x..u, f t) + cum f x := by
    funext u
    exact (sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      (hi.integrableOn (s := Iic x)) (hi.integrableOn (s := Iic u))))
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

lemma cum_lt {f : ℝ → ℝ} (hf : Good f) {a b : ℝ} (hab : a < b)
    {z : ℝ} (hz : z ∈ Icc a b) (hp : 0 < f z) : cum f a < cum f b := by
  rw [← sub_pos, cum, cum, intervalIntegral.integral_Iic_sub_Iic
    hf.int.integrableOn hf.int.integrableOn]
  exact intervalIntegral.integral_pos hab hf.cont.continuousOn (fun t _ => hf.nn t)
    ⟨z, hz, hp⟩

lemma cum_bounds {f : ℝ → ℝ} (hf : Good f) {x : ℝ} (hx : 0 < f x) :
    0 < cum f x ∧ cum f x < ∫ t, f t := by
  have hl : x - 1 < x := by linarith
  have hr : x < x + 1 := by linarith
  exact ⟨lt_of_le_of_lt (integral_nonneg hf.nn)
    (cum_lt hf hl (right_mem_Icc.mpr hl.le) hx),
    lt_of_lt_of_le (cum_lt hf hr (left_mem_Icc.mpr hr.le) hx)
      (setIntegral_le_integral hf.int (Eventually.of_forall hf.nn))⟩

lemma gauss_cum_diff (x : ℝ) : HasDerivAt (cum gauss) (gauss x) x :=
  cum_diff (by unfold gauss; fun_prop) gauss_int x

lemma gauss_cum_mono : StrictMono (cum gauss) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(gauss_cum_diff x).deriv]
  exact gauss_pos x

lemma gauss_cum_range {t : ℝ} (ht : 0 < t) (ht' : t < 1) : t ∈ range (cum gauss) := by
  have hl : Tendsto (cum gauss) atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id
  have hr : Tendsto (cum gauss) atTop (𝓝 1) := by
    rw [← gauss_mass]
    exact (aecover_Iic tendsto_id).integral_tendsto_of_countably_generated gauss_int
  exact mem_range_of_exists_le_of_exists_ge
    (continuous_iff_continuousAt.mpr fun x => (gauss_cum_diff x).continuousAt)
    (hl.eventually (ge_mem_nhds ht)).exists (hr.eventually (le_mem_nhds ht')).exists

/-- The quantile map is only used on the open set where the input is positive. -/
def tr (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Function.invFun (cum gauss) (cum f x / (∫ t, f t))

lemma tr_eq {f : ℝ → ℝ} (hf : Good f) {x : ℝ} (hx : 0 < f x) :
    cum gauss (tr f x) = cum f x / (∫ t, f t) := by
  obtain ⟨h, h'⟩ := cum_bounds hf hx
  exact Function.invFun_eq (gauss_cum_range (div_pos h (h.trans h'))
    ((div_lt_one (h.trans h')).mpr h'))

lemma tr_mono {f : ℝ → ℝ} (hf : Good f) : StrictMonoOn (tr f) {x | 0 < f x} := by
  intro x hx y hy hxy
  obtain ⟨h, h'⟩ := cum_bounds hf hx
  apply gauss_cum_mono.lt_iff_lt.mp
  rw [tr_eq hf hx, tr_eq hf hy]
  exact div_lt_div_of_pos_right (cum_lt hf hxy (left_mem_Icc.mpr hxy.le) hx) (h.trans h')

lemma tr_diff {f : ℝ → ℝ} (hf : Good f) {x : ℝ} (hx : 0 < f x) :
    HasDerivAt (tr f) (f x / (∫ t, f t) / gauss (tr f x)) x := by
  have he : cum gauss ∘ tr f =ᶠ[𝓝 x] fun u => cum f u / (∫ t, f t) := by
    filter_upwards [hf.cont.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact tr_eq hf hy
  have hd := (cum_diff hf.cont hf.int x).div_const (∫ t, f t)
  have hc : ContinuousAt (cum gauss ∘ tr f) x :=
    hd.continuousAt.congr he.symm
  have ht : ContinuousAt (tr f) x := by
    refine tendsto_order.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
    · filter_upwards [hc.eventually (lt_mem_nhds (gauss_cum_mono hy))] with z hz
      exact gauss_cum_mono.lt_iff_lt.mp hz
    · filter_upwards [hc.eventually (gt_mem_nhds (gauss_cum_mono hy))] with z hz
      exact gauss_cum_mono.lt_iff_lt.mp hz
  exact HasDerivAt.of_comp_left ht (gauss_cum_diff _) hd (gauss_pos _).ne' he

lemma tr_spec {f : ℝ → ℝ} (hf : Good f) {x : ℝ} (hx : 0 < f x) :
    0 < deriv (tr f) x ∧ f x = (∫ t, f t) * deriv (tr f) x * gauss (tr f x) := by
  obtain ⟨h, h'⟩ := cum_bounds hf hx
  have hm := h.trans h'
  have hg := gauss_pos (tr f x)
  rw [(tr_diff hf hx).deriv]
  exact ⟨div_pos (div_pos hx hm) hg, by field_simp⟩

/-- The exponents are reciprocal Young exponents. -/
def tri (a b c : ℝ) : ℝ :=
  a ^ (9 / 10 : ℝ) * b ^ (9 / 10 : ℝ) * c ^ (1 / 5 : ℝ)

lemma tri_nn {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ tri a b c := by
  unfold tri
  positivity

lemma tri_mul {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    tri (a * d) (b * e) (c * f) = tri a b c * tri d e f := by
  unfold tri
  rw [Real.mul_rpow ha hd, Real.mul_rpow hb he, Real.mul_rpow hc hf]
  ac_rfl

lemma tri_self {a : ℝ} (ha : 0 ≤ a) : tri a a a = a ^ 2 := by
  unfold tri
  rw [← Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num),
    ← Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num),
    show (9 / 10 + 9 / 10 + 1 / 5 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]

lemma tri_zero {a b c : ℝ} (h : a = 0 ∨ b = 0 ∨ c = 0) : tri a b c = 0 := by
  rcases h with rfl | rfl | rfl <;>
    simp [tri, Real.zero_rpow (by norm_num : (9 / 10 : ℝ) ≠ 0)]

lemma tri_cont {X : Type} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => tri (f x) (g x) (h x)) :=
  ((hf.rpow_const fun _ => .inr (by norm_num)).mul
    (hg.rpow_const fun _ => .inr (by norm_num))).mul
      (hh.rpow_const fun _ => .inr (by norm_num))

/-- The two rows are orthonormal for the inner product with diagonal
entries 10/9, 10/9, 5. -/
def proj (u v w : ℝ) : ℝ × ℝ :=
  (3 / 5 * (u - v) + 1 / 5 * w, 3 * √5 / 10 * (u + v))

def plane (p : ℝ × ℝ) : ℝ := gauss p.1 * gauss p.2

/-- Squared norm lost by the projection is a single square. -/
lemma proj_norm (u v w : ℝ) :
    (proj u v w).1 ^ 2 + (proj u v w).2 ^ 2 ≤
      u ^ 2 * (9 / 10) + v ^ 2 * (9 / 10) + w ^ 2 * (1 / 5) := by
  change (3 / 5 * (u - v) + 1 / 5 * w) ^ 2 + (3 * √5 / 10 * (u + v)) ^ 2 ≤ _
  rw [mul_pow (3 * √5 / 10), div_pow, mul_pow 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  linarith only [sq_nonneg (3 * (u - v) - 4 * w)]

lemma proj_gauss (u v w : ℝ) :
    tri (gauss u) (gauss v) (gauss w) ≤ plane (proj u v w) := by
  unfold tri plane gauss
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (proj_norm u v w) Real.pi_pos.le]

def jac (a b c : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![3 / 5 * a + 3 / 20 * c, -(3 / 5 * b + 3 / 20 * c);
      3 * √5 / 10 * a, 3 * √5 / 10 * b]).toContinuousLinearMap

lemma jac_det (a b c : ℝ) :
    (jac a b c).det = 9 * √5 / 20 *
      (4 / 5 * (a * b) + 1 / 10 * (a * c) + 1 / 10 * (b * c)) := by
  unfold jac
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

lemma amgm {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tri a b c ≤ 4 / 5 * (a * b) + 1 / 10 * (a * c) + 1 / 10 * (b * c) := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (mul_pos ha hb).le (mul_pos ha hc).le
    (mul_pos hb hc).le (by norm_num)
  apply le_trans (le_of_eq _) h
  unfold tri
  rw [Real.mul_rpow ha.le hb.le, Real.mul_rpow ha.le hc.le, Real.mul_rpow hb.le hc.le,
    show (9 / 10 : ℝ) = 4 / 5 + 1 / 10 by norm_num, show (1 / 5 : ℝ) = 1 / 10 + 1 / 10 by norm_num,
    Real.rpow_add ha, Real.rpow_add hb, Real.rpow_add hc]
  ac_rfl

lemma numeric : (1 : ℝ) ≤ 199 / 200 * (9 * √5 / 20) := by
  have hs : (4000 : ℝ) / 1791 ≤ √5 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    (by norm_num)
  linarith

lemma jac_bound {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tri a b c ≤ 199 / 200 * |(jac a b c).det| := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  rw [jac_det, ← mul_assoc]
  exact (amgm ha hb hc).trans (le_mul_of_one_le_left (by positivity) numeric)

section Kernel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def delta (p : E × E) : E := (3 / 4 : ℝ) • (p.1 - p.2)

def kernel (f g h : E → ℝ) (p : E × E) : ℝ := tri (f p.1) (g p.2) (h (delta p))

lemma kernel_good {f g h : E → ℝ} (hf : Good f) (hg : Good g) (hh : Good h) :
    Good (kernel f g h) := by
  refine ⟨tri_cont (hf.cont.comp continuous_fst) (hg.cont.comp continuous_snd)
    (hh.cont.comp (show Continuous (delta (E := E)) by unfold delta; fun_prop)), ?_,
    fun p => tri_nn (hf.nn p.1) (hg.nn p.2) (hh.nn _)⟩
  refine HasCompactSupport.intro (IsCompact.prod hf.cpt hg.cpt) ?_
  intro p hp
  apply tri_zero
  by_cases hx : p.1 ∈ tsupport f
  · exact .inr (.inl (image_eq_zero_of_notMem_tsupport (fun hy => hp ⟨hx, hy⟩)))
  · exact .inl (image_eq_zero_of_notMem_tsupport hx)

end Kernel

def domain (f g h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < f p.1 ∧ 0 < g p.2 ∧ 0 < h (delta p)}

def shift (f g h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  proj (tr f p.1) (tr g p.2) (tr h (delta p))

def diff (f g h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  jac (deriv (tr f) p.1) (deriv (tr g) p.2) (deriv (tr h) (delta p))

section Shift

variable {f g h : ℝ → ℝ} (hf : Good f) (hg : Good g) (hh : Good h)

include hf hg hh

lemma domain_meas : MeasurableSet (domain f g h) := by
  have hd : Continuous (delta (E := ℝ)) := by unfold delta; fun_prop
  exact ((isOpen_lt continuous_const (hf.cont.comp continuous_fst)).inter
    ((isOpen_lt continuous_const (hg.cont.comp continuous_snd)).inter
      (isOpen_lt continuous_const (hh.cont.comp hd)))).measurableSet

lemma off_domain (p : ℝ × ℝ) (hp : p ∉ domain f g h) : kernel f g h p = 0 := by
  apply tri_zero
  by_contra! hn
  exact hp ⟨lt_of_le_of_ne (hf.nn _) (Ne.symm hn.1),
    lt_of_le_of_ne (hg.nn _) (Ne.symm hn.2.1), lt_of_le_of_ne (hh.nn _) (Ne.symm hn.2.2)⟩

lemma shift_diff (p : ℝ × ℝ) (hp : p ∈ domain f g h) :
    HasFDerivAt (shift f g h) (diff f g h p) p := by
  have a := (tr_diff hf hp.1).differentiableAt.hasDerivAt.comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜 := ℝ))
  have b := (tr_diff hg hp.2.1).differentiableAt.hasDerivAt.comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜 := ℝ))
  have c := (tr_diff hh hp.2.2).differentiableAt.hasDerivAt.comp_hasFDerivAt p
    (((hasFDerivAt_fst (𝕜 := ℝ)).sub hasFDerivAt_snd).const_mul (3 / 4 : ℝ))
  unfold diff jac
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! (((a.sub b).const_mul (3 / 5 : ℝ)).add (c.const_mul (1 / 5 : ℝ))).prodMk
    ((a.add b).const_mul (3 * √5 / 10)) using 1
  ext <;> simp [delta] <;> ring

/-- At a fixed second output coordinate, increasing the first input forces
the second input to decrease. Then the first output strictly increases. -/
lemma shift_fst_le {p q : ℝ × ℝ} (hp : p ∈ domain f g h) (hq : q ∈ domain f g h)
    (he : shift f g h p = shift f g h q) : p.1 ≤ q.1 := by
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  simp only [shift, proj] at he₁ he₂
  have hs := mul_left_cancel₀ (by positivity : (3 * √5 / 10 : ℝ) ≠ 0) he₂
  by_contra! ht
  have hx : tr f q.1 < tr f p.1 := tr_mono hf hq.1 hp.1 ht
  have hy : tr g p.2 < tr g q.2 := by linarith only [hx, hs]
  have hy' := ((tr_mono hg).lt_iff_lt hp.2.1 hq.2.1).mp hy
  have hz : delta q < delta p := by
    simp only [delta, smul_eq_mul]
    linarith only [ht, hy']
  have hw : tr h (delta q) < tr h (delta p) := tr_mono hh hq.2.2 hp.2.2 hz
  linarith only [he₁, hx, hy, hw]

lemma shift_inj : InjOn (shift f g h) (domain f g h) := by
  intro p hp q hq he
  have hx := le_antisymm (shift_fst_le hf hg hh hp hq he) (shift_fst_le hf hg hh hq hp he.symm)
  apply Prod.ext hx
  apply (tr_mono hg).injOn hp.2.1 hq.2.1
  have he₂ := congrArg Prod.snd he
  simp only [shift, proj, hx] at he₂
  exact add_left_cancel (mul_left_cancel₀ (by positivity : (3 * √5 / 10 : ℝ) ≠ 0) he₂)

lemma shift_bound (p : ℝ × ℝ) (hp : p ∈ domain f g h) :
    kernel f g h p ≤
      (199 / 200 * tri (∫ t, f t) (∫ t, g t) (∫ t, h t)) *
      (|(diff f g h p).det| • plane (shift f g h p)) := by
  obtain ⟨ha, ea⟩ := tr_spec hf hp.1
  obtain ⟨hb, eb⟩ := tr_spec hg hp.2.1
  obtain ⟨hc, ec⟩ := tr_spec hh hp.2.2
  have fa := integral_nonneg (μ := volume) (f := f) hf.nn
  have gb := integral_nonneg (μ := volume) (f := g) hg.nn
  have hc' := integral_nonneg (μ := volume) (f := h) hh.nn
  have hm := tri_nn fa gb hc'
  unfold kernel
  rw [ea, eb, ec, tri_mul (mul_nonneg fa ha.le) (mul_nonneg gb hb.le) (mul_nonneg hc' hc.le)
    (gauss_pos _).le (gauss_pos _).le (gauss_pos _).le,
    tri_mul fa gb hc' ha.le hb.le hc.le, smul_eq_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (jac_bound ha hb hc) hm)
    (proj_gauss _ _ _) (tri_nn (gauss_pos _).le (gauss_pos _).le (gauss_pos _).le)
    (by positivity)).trans_eq ?_
  unfold diff shift
  ring

lemma line_bound :
    (∫ p, kernel f g h p) ≤ 199 / 200 * tri (∫ t, f t) (∫ t, g t) (∫ t, h t) := by
  let C := 199 / 200 * tri (∫ t, f t) (∫ t, g t) (∫ t, h t)
  have hC : 0 ≤ C := mul_nonneg (by norm_num)
    (tri_nn (integral_nonneg hf.nn) (integral_nonneg hg.nn) (integral_nonneg hh.nn))
  have hi : Integrable plane := gauss_int.mul_prod gauss_int
  have hm : (∫ p, plane p) = 1 := by
    change (∫ p : ℝ × ℝ, gauss p.1 * gauss p.2 ∂volume.prod volume) = 1
    rw [integral_prod_mul, gauss_mass, one_mul]
  have hs := domain_meas hf hg hh
  have hin := shift_inj hf hg hh
  have hd : ∀ p ∈ domain f g h, HasFDerivWithinAt (shift f g h) (diff f g h p)
      (domain f g h) p := fun p hp => (shift_diff hf hg hh p hp).hasFDerivWithinAt
  have hj := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume hs hd hin plane).mp hi.integrableOn
  calc
    _ = ∫ p in domain f g h, kernel f g h p :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (off_domain hf hg hh)).symm
    _ ≤ ∫ p in domain f g h, C * (|(diff f g h p).det| • plane (shift f g h p)) :=
      setIntegral_mono_on (kernel_good hf hg hh).int.integrableOn
        (hj.const_mul C) hs (shift_bound hf hg hh)
    _ = C * ∫ p in shift f g h '' domain f g h, plane p := by
      rw [integral_const_mul, integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hin]
    _ ≤ C * ∫ p, plane p :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
        (Eventually.of_forall fun p => mul_nonneg (gauss_pos p.1).le (gauss_pos p.2).le)) hC
    _ = _ := by rw [hm, mul_one]

end Shift

/- Tensorization. The inner bound has exactly the three marginal
integrals as its inputs to the outer bound. -/
def Estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (d : ℕ) : Prop :=
  ∀ ⦃f g h : E → ℝ⦄, Good f → Good g → Good h →
    (∫ p, kernel f g h p ∂μ.prod μ) ≤
      (199 / 200 : ℝ) ^ d * tri (∫ x, f x ∂μ) (∫ x, g x ∂μ) (∫ x, h x ∂μ)

lemma line_estimate : Estimate (volume : Measure ℝ) 1 := by
  intro f g h hf hg hh
  rw [pow_one]
  exact line_bound hf hg hh

section Rearrange

variable {E F : Type} [MeasurableSpace E] [MeasurableSpace F]

lemma integral_preserving {μ : Measure E} {ν : Measure F} {e : E → F} {f : F → ℝ}
    (he : MeasurePreserving e μ ν) (hi : Integrable f ν) :
    (∫ y, f y ∂ν) = ∫ x, f (e x) ∂μ := by
  rw [← he.map_eq] at hi ⊢
  exact integral_map he.aemeasurable hi.aestronglyMeasurable

/-- Group the variables by input point after integrating by coordinate. -/
def weave (z : (E × E) × (F × F)) : (E × F) × (E × F) :=
  ((z.1.1, z.2.1), (z.1.2, z.2.2))

lemma weave_preserving (μ : Measure E) (ν : Measure F) [SFinite μ] [SFinite ν] :
    MeasurePreserving weave ((μ.prod μ).prod (ν.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  have h₁ := measurePreserving_prodAssoc μ μ (ν.prod ν)
  have h₂ := (measurePreserving_prodAssoc μ ν ν).symm MeasurableEquiv.prodAssoc
  have h₃ : MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) := Measure.measurePreserving_swap
  have h₄ := (measurePreserving_prodAssoc ν μ ν).comp
    ((h₃.prod (MeasurePreserving.id ν)).comp h₂)
  have h₅ := (measurePreserving_prodAssoc μ ν (μ.prod ν)).symm MeasurableEquiv.prodAssoc
  exact h₅.comp (((MeasurePreserving.id μ).prod h₄).comp h₁)

lemma weave_integral {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]
    {K : (E × F) × (E × F) → ℝ} (hK : Integrable K ((μ.prod ν).prod (μ.prod ν))) :
    (∫ z, K z ∂(μ.prod ν).prod (μ.prod ν)) =
      ∫ p, ∫ q, K (weave (p, q)) ∂ν.prod ν ∂μ.prod μ := by
  have hw := weave_preserving μ ν
  rw [integral_preserving hw hK]
  exact integral_prod _ (hw.integrable_comp_of_integrable hK)

end Rearrange

section Marginals

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma Good.slice {f : E × F → ℝ} (hf : Good f) (x : E) : Good (fun y => f (x, y)) := by
  refine ⟨hf.cont.comp (continuous_const.prodMk continuous_id), ?_, fun y => hf.nn (x, y)⟩
  refine HasCompactSupport.intro (IsCompact.image hf.cpt continuous_snd) ?_
  intro y hy
  exact image_eq_zero_of_notMem_tsupport (fun h => hy ⟨(x, y), h, rfl⟩)

variable [MeasurableSpace F]

def marg (ν : Measure F) (f : E × F → ℝ) (x : E) : ℝ := ∫ y, f (x, y) ∂ν

lemma Good.marg [ProperSpace E] [OpensMeasurableSpace F]
    (ν : Measure F) [IsLocallyFiniteMeasure ν] {f : E × F → ℝ} (hf : Good f) :
    Good (MeanOverlap.marg ν f) := by
  refine ⟨?_, ?_, fun x => integral_nonneg (fun y => hf.nn (x, y))⟩
  · let s := Prod.snd '' tsupport f
    have he : MeanOverlap.marg ν f = fun x => ∫ y in s, f (x, y) ∂ν := by
      funext x
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) (f := fun y => f (x, y))
        (fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy ⟨(x, y), h, rfl⟩))).symm
    rw [he]
    exact continuous_parametric_integral_of_continuous (f := fun x y => f (x, y))
      hf.cont (IsCompact.image hf.cpt continuous_snd)
  · refine HasCompactSupport.intro (IsCompact.image hf.cpt continuous_fst) ?_
    intro x hx
    have he : ∀ y, f (x, y) = 0 := fun y =>
      image_eq_zero_of_notMem_tsupport (fun h => hx ⟨(x, y), h, rfl⟩)
    simp [MeanOverlap.marg, he]

lemma marg_mass [MeasurableSpace E] [OpensMeasurableSpace E] [OpensMeasurableSpace F]
    [SecondCountableTopology E] (μ : Measure E) (ν : Measure F)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] [SFinite ν]
    {f : E × F → ℝ} (hf : Good f) :
    (∫ x, marg ν f x ∂μ) = ∫ p, f p ∂μ.prod ν :=
  (integral_prod f hf.int).symm

end Marginals

lemma Estimate.prod {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace E] [ProperSpace F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} {ν : Measure F} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    {m n : ℕ} (hμ : Estimate μ m) (hν : Estimate ν n) : Estimate (μ.prod ν) (m + n) := by
  intro f g h hf hg hh
  have hk : Integrable (kernel f g h) ((μ.prod ν).prod (μ.prod ν)) :=
    (kernel_good hf hg hh).int
  let M := kernel (marg ν f) (marg ν g) (marg ν h)
  have hi : Integrable M (μ.prod μ) := (kernel_good (hf.marg ν) (hg.marg ν) (hh.marg ν)).int
  have hb := hμ (hf.marg ν) (hg.marg ν) (hh.marg ν)
  rw [marg_mass μ ν hf, marg_mass μ ν hg, marg_mass μ ν hh] at hb
  calc
    _ = ∫ p, ∫ q, kernel f g h (weave (p, q)) ∂ν.prod ν ∂μ.prod μ := weave_integral hk
    _ ≤ ∫ p, (199 / 200 : ℝ) ^ n * M p ∂μ.prod μ := by
      have hw := weave_preserving μ ν
      refine integral_mono (hw.integrable_comp_of_integrable hk).integral_prod_left
        (hi.const_mul _) ?_
      intro p
      exact hν (hf.slice p.1) (hg.slice p.2) (hh.slice (delta p))
    _ = (199 / 200 : ℝ) ^ n * ∫ p, M p ∂μ.prod μ := integral_const_mul _ _
    _ ≤ _ := by
      rw [pow_add, mul_comm ((199 / 200 : ℝ) ^ m), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (by positivity)

section Space

open scoped NNReal

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Good.pull {f : E → ℝ} (hf : Good f) (e : F ≃L[ℝ] E) : Good (f ∘ e) :=
  ⟨hf.cont.comp e.continuous, hf.cpt.comp_homeomorph e.toHomeomorph, fun x => hf.nn (e x)⟩

variable [MeasurableSpace E]

lemma Estimate.smul {μ : Measure E} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    {d : ℕ} (hμ : Estimate μ d) (c : ℝ≥0) : Estimate (c • μ) d := by
  intro f g h hf hg hh
  rw [Measure.prod_smul_right, Measure.prod_smul_left]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  rw [tri_mul c.coe_nonneg c.coe_nonneg c.coe_nonneg
    (integral_nonneg hf.nn) (integral_nonneg hg.nn) (integral_nonneg hh.nn),
    tri_self c.coe_nonneg]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hμ hf hg hh) c.coe_nonneg) c.coe_nonneg) ?_
  exact le_of_eq (by ring)

lemma Estimate.zero (μ : Measure E) [SFinite μ]
    [Subsingleton E] : Estimate μ 0 := by
  let : Unique E := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  let : Unique (E × E) := ⟨⟨(default, default)⟩, fun _ => Subsingleton.elim _ _⟩
  intro f g h hf hg hh
  have hu : (μ.prod μ).real univ = μ.real univ * μ.real univ := by
    simpa only [univ_prod_univ] using
      (measureReal_prod_prod (μ := μ) (ν := μ) univ univ)
  simp only [integral_unique, smul_eq_mul, pow_zero, one_mul, hu, kernel]
  rw [tri_mul measureReal_nonneg measureReal_nonneg measureReal_nonneg
    (hf.nn _) (hg.nn _) (hh.nn _), tri_self measureReal_nonneg, sq,
    Subsingleton.elim (delta (default : E × E)) (default : E)]
  exact le_rfl

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- Transfer along a linear change of coordinates. Both sides scale quadratically
under a change of Haar normalization. -/
lemma Estimate.transfer [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    {ν : Measure F} [ν.IsAddHaarMeasure] {d : ℕ} (hν : Estimate ν d)
    (e : E ≃L[ℝ] F) (μ : Measure E) [μ.IsAddHaarMeasure] : Estimate μ d := by
  have he : MeasurePreserving e μ (μ.map e) := ⟨e.continuous.measurable, rfl⟩
  have hm : Estimate (μ.map e) d := by
    rw [Measure.isAddLeftInvariant_eq_smul (μ.map e) ν]
    exact hν.smul _
  intro f g h hf hg hh
  have h₁ := hf.pull e.symm
  have h₂ := hg.pull e.symm
  have h₃ := hh.pull e.symm
  have hb := hm h₁ h₂ h₃
  rw [integral_preserving (he.prod he) (kernel_good h₁ h₂ h₃).int,
    integral_preserving he h₁.int, integral_preserving he h₂.int,
    integral_preserving he h₃.int] at hb
  simpa only [kernel, delta, Prod.map_fst, Prod.map_snd, Function.comp_apply, map_smul, map_sub,
    ContinuousLinearEquiv.symm_apply_apply] using hb

lemma space_bound (μ : Measure E) [μ.IsAddHaarMeasure] (d : ℕ)
    (hd : Module.finrank ℝ E = d) : Estimate μ d := by
  induction d generalizing E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.mp hd
    exact Estimate.zero μ
  | succ d ih =>
    have hs : Module.finrank ℝ (Fin d → ℝ) = d := by simp
    have hs' : Module.finrank ℝ E = Module.finrank ℝ ((Fin d → ℝ) × ℝ) := by
      rw [hd, Module.finrank_prod, hs, CommSemiring.finrank_self]
    let e := (LinearEquiv.ofFinrankEq _ _ hs').toContinuousLinearEquiv
    exact ((ih volume hs).prod line_estimate).transfer e μ

end Space

section Sets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def triples (s : Set E) : Set (E × E) :=
  {p | p.1 ∈ s ∧ p.2 ∈ s ∧ delta p ∈ s}

/-- One cutoff suffices because all three images of K lie in the same open set. -/
lemma cutoff [ProperSpace E] {s : Set E} (hs : IsOpen s)
    {K : Set (E × E)} (hK : IsCompact K) (hKs : K ⊆ triples s) :
    ∃ f : E → ℝ, Good f ∧ (∀ x, f x ≤ 1) ∧ (∀ x ∉ s, f x = 0) ∧
      ∀ p ∈ K, kernel f f f p = 1 := by
  have hd : Continuous (delta (E := E)) := by unfold delta; fun_prop
  let L := (Prod.fst '' K ∪ Prod.snd '' K) ∪ delta '' K
  have hL : IsCompact L :=
    ((hK.image continuous_fst).union (hK.image continuous_snd)).union (hK.image hd)
  have hLs : L ⊆ s := by
    refine union_subset (union_subset ?_ ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact (hKs hp).1
    · rintro _ ⟨p, hp, rfl⟩
      exact (hKs hp).2.1
    · rintro _ ⟨p, hp, rfl⟩
      exact (hKs hp).2.2
  obtain ⟨f, h₁, h₀, hc, hb⟩ := exists_continuous_one_zero_of_isCompact
    hL hs.isClosed_compl (disjoint_compl_right_iff_subset.mpr hLs)
  refine ⟨f, ⟨f.continuous, hc, fun x => (hb x).1⟩, fun x => (hb x).2,
    fun _ hx => h₀ hx, ?_⟩
  intro p hp
  have ha : f p.1 = 1 := h₁ (.inl (.inl (mem_image_of_mem _ hp)))
  have hb' : f p.2 = 1 := h₁ (.inl (.inr (mem_image_of_mem _ hp)))
  have hc' : f (delta p) = 1 := h₁ (.inr (mem_image_of_mem _ hp))
  simp [kernel, ha, hb', hc', tri]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

lemma compact_bound {s : Set E} (hs : IsOpen s) (hsf : μ s ≠ ⊤)
    {K : Set (E × E)} (hK : IsCompact K) (hKs : K ⊆ triples s) :
    (μ.prod μ).real K ≤ (199 / 200 : ℝ) ^ Module.finrank ℝ E * (μ.real s) ^ 2 := by
  obtain ⟨f, hf, hb, hz, hk⟩ := cutoff hs hK hKs
  have hm : (∫ x, f x ∂μ) ≤ μ.real s := by
    calc
      _ = ∫ x in s, f x ∂μ := (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
      _ ≤ ∫ _ in s, (1 : ℝ) ∂μ :=
        setIntegral_mono_on hf.int.integrableOn (integrableOn_const hsf)
          hs.measurableSet (fun x _ => hb x)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hi := kernel_good hf hf hf
  have hn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf.nn
  calc
    _ = ∫ _ in K, (1 : ℝ) ∂μ.prod μ := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ p in K, kernel f f f p ∂μ.prod μ :=
      setIntegral_congr_fun hK.measurableSet (fun p hp => (hk p hp).symm)
    _ ≤ ∫ p, kernel f f f p ∂μ.prod μ :=
      setIntegral_le_integral hi.int (Eventually.of_forall hi.nn)
    _ ≤ _ := by
      refine (space_bound μ _ rfl hf hf hf).trans ?_
      rw [tri_self hn]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hm 2) (by positivity)

/-- Compact approximation only takes place after tensorization. -/
lemma open_bound {s : Set E} (hs : IsOpen s) (hsf : μ s ≠ ⊤) :
    (μ.prod μ).real (triples s) ≤ (199 / 200 : ℝ) ^ Module.finrank ℝ E * (μ.real s) ^ 2 := by
  have hd : Continuous (delta (E := E)) := by unfold delta; fun_prop
  have ho : IsOpen (triples s) :=
    (hs.preimage continuous_fst).inter ((hs.preimage continuous_snd).inter (hs.preimage hd))
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [ho.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK => ?_
  exact (ENNReal.le_ofReal_iff_toReal_le hK.measure_ne_top (by positivity)).mpr
    (compact_bound μ hs hsf hK hKs)

lemma ball_bound :
    (μ.prod μ).real {p : E × E | p.1 ∈ ball 0 3 ∧ p.2 ∈ ball 0 3 ∧ dist p.1 p.2 < 4} ≤
      (199 / 200 : ℝ) ^ Module.finrank ℝ E * (μ.real (ball 0 3)) ^ 2 := by
  have hd (p : E × E) : dist p.1 p.2 < 4 ↔ delta p ∈ ball 0 3 := by
    rw [mem_ball, dist_zero_right, delta, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), dist_eq_norm]
    constructor <;> intro h <;> linarith
  simp_rw [hd]
  exact open_bound μ isOpen_ball measure_ball_ne_top

end Sets

end MeanOverlap
end

theorem OMA.solution : OMA.R_mo_188161_R1_H2_R2.H1 := by
  intro m S _ _ μ _
  exact MeanOverlap.ball_bound μ
