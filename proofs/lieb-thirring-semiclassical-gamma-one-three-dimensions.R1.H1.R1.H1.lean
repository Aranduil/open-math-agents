import OMAReductions.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H1_R1

-- Step lieb-thirring-semiclassical-gamma-one-three-dimensions.R1.H1.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (conditional quantiles, diagonal Jacobian and verification)
-- Credit: @nlhoahiep (statement), @bigdog69-lab (first reduction)
-- Credit: @Qwert-ly (triangular coordinates and the formulation of the three identities)
-- Credit: L. Schimmer (kinetic duality reference in R1)
-- Source: https://arxiv.org/abs/2203.06051
-- Source: https://lefttosolve.com/p/lieb-thirring-semiclassical-gamma-one-three-dimensions
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404005
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/419141
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad9f34db09d0f27e7e04347751f30bc203c71c7b/reductions/lieb-thirring-semiclassical-gamma-one-three-dimensions.R1.H1.R1.lean

/-!
Build the conditional quantiles successively. Extend each target weight
by a positive floor so its primitive has a differentiable inverse even
at the endpoints. Normalize a zero fiber using totalized division. Its
cumulative integral and its derivative both vanish identically.

The earlier quantiles are constant along each subsequent fiber. Their
radial factors therefore pass through the one-variable derivative, and
the three marginal densities cancel in the product.
-/

open OMA.S_lieb_thirring_semiclassical_gamma_one_three_dimensions
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace FiberQuantiles

private def mass (w : ℝ → ℝ) := ∫ t in (-(9/10:ℝ))..(9/10), w t

private def band := Icc (-(9/10:ℝ)) (9/10)

private structure Quantile (w : ℝ → ℝ) where
  q : ℝ → ℝ
  cont : Continuous q
  pos : 0 < mass w
  mem : ∀ t ∈ Icc (0:ℝ) 1, q t ∈ band
  deriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt q ((w (q t))⁻¹ * mass w) t

private lemma exists_quantile {w : ℝ → ℝ} (hw : Continuous w)
    (hp : ∀ t ∈ band, 0 < w t) : Nonempty (Quantile w) := by
  let l : ℝ := -(9/10)
  let r : ℝ := 9/10
  have hle : l < r := by norm_num [l,r]
  obtain ⟨a, ha, amin⟩ := (isCompact_Icc (a := l) (b := r)).exists_isMinOn
    (nonempty_Icc.mpr hle.le) hw.continuousOn
  let c := w a
  have hc : 0 < c := hp a ha
  let v (s : ℝ) := max c (w s)
  have vc : Continuous v := continuous_const.max hw
  have vl (s) : c ≤ v s := le_max_left _ _
  have vw (s) (hs : s ∈ band) : v s = w s := max_eq_right (amin hs)
  let F (x : ℝ) := ∫ s in l..x, v s
  have df (x) : HasDerivAt F (v x) x :=
    intervalIntegral.integral_hasDerivAt_right (vc.intervalIntegrable _ _)
      vc.stronglyMeasurable.stronglyMeasurableAtFilter vc.continuousAt
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have sm : StrictMono F := strictMono_of_deriv_pos fun x => by
    rw [(df x).deriv]
    exact hc.trans_le (vl x)
  have lower (x y : ℝ) (h : x ≤ y) : (y-x)*c ≤ F y - F x := by
    have hi := intervalIntegral.integral_mono_on (μ := volume) h
      (intervalIntegrable_const (c := c)) (vc.intervalIntegrable _ _) (fun s _ => vl s)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    dsimp only [F]
    rw [sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
      (vc.intervalIntegrable l x) (vc.intervalIntegrable x y)).symm]
    exact hi
  have fl : F l = 0 := by simp [F]
  have fr : F r = mass w := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hle.le]
    exact fun s hs => vw s hs
  have jm : 0 < mass w := by rw [← fr, ← fl]; exact sm hle
  have onto : Function.Surjective F := by
    intro t
    have he : |t| / c * c = |t| := div_mul_cancel₀ _ hc.ne'
    have ht : 0 ≤ |t| / c := by positivity
    apply intermediate_value_univ (l - |t| / c) (l + |t| / c) cf
    constructor
    · have hi := lower (l - |t| / c) l (by linarith)
      rw [show l - (l - |t| / c) = |t| / c by ring, he, fl] at hi
      linarith [neg_le_abs t]
    · have hi := lower l (l + |t| / c) (by linarith)
      rw [add_sub_cancel_left, he, fl] at hi
      linarith [le_abs_self t]
  let e : ℝ ≃o ℝ := sm.orderIsoOfSurjective F onto
  let q (t : ℝ) := e.symm (mass w * t)
  have eq (t) : F (q t) = mass w * t := e.apply_symm_apply _
  have mem (t) (ht : t ∈ Icc (0:ℝ) 1) : q t ∈ band := by
    change l ≤ q t ∧ q t ≤ r
    rw [← sm.le_iff_le, ← sm.le_iff_le (a := q t) (b := r), fl, fr, eq]
    exact ⟨mul_nonneg jm.le ht.1, mul_le_of_le_one_right jm.le ht.2⟩
  refine ⟨⟨q, e.symm.continuous.comp (continuous_const.mul continuous_id), jm, mem, ?_⟩⟩
  intro t ht
  have dg : HasDerivAt e.symm (w (q t))⁻¹ (mass w * t) := by
    rw [← vw _ (mem t ht)]
    exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
      (df (q t)) (hc.trans_le (vl _)).ne' (Eventually.of_forall fun y => e.apply_symm_apply y)
  simpa only [Function.comp_def, id_eq, mul_one] using
    dg.comp t ((hasDerivAt_id t).const_mul (mass w))

private def total (f : ℝ → ℝ) := ∫ t, f t
private def fraction (f : ℝ → ℝ) (s : ℝ) := (∫ t in Iic s, f t) / total f

private lemma fraction_mem {f : ℝ → ℝ} (hi : Integrable f) (hp : ∀ t, 0 ≤ f t) (x : ℝ) :
    fraction f x ∈ Icc (0:ℝ) 1 := by
  have hn : 0 ≤ total f := integral_nonneg hp
  refine ⟨div_nonneg (integral_nonneg hp) hn, ?_⟩
  rcases hn.eq_or_lt with h | h
  · simp [fraction, ← h]
  · exact (div_le_one h).mpr (setIntegral_le_integral hi (Eventually.of_forall hp))

private lemma fraction_deriv {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f) (x : ℝ) :
    HasDerivAt (fraction f) (f x / total f) x := by
  have h : (fun s => ∫ t in Iic s, f t) =
      fun s => (∫ t in x..s, f t) + ∫ t in Iic x, f t := by
    ext s
    exact sub_eq_iff_eq_add.mp
      (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)
  have d : HasDerivAt (fun s => ∫ t in Iic s, f t) (f x) x := by
    rw [h]
    exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).add_const _
  exact d.div_const _

private def coords : E3 ≃ᵐ (ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
      (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow).trans
        MeasurableEquiv.prodAssoc.symm)

private lemma coord_apply (x : E3) : coords x = ((x 0,x 1),x 2) := rfl

private lemma vol_coords : MeasurePreserving coords := by
  have h : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)) :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    (h.trans volume_preserving_prodAssoc.symm)

private def coordHomeo : E3 ≃ₜ (ℝ × ℝ) × ℝ where
  toEquiv := coords.toEquiv
  continuous_toFun := by
    change Continuous fun x : E3 => ((x 0,x 1),x 2)
    fun_prop
  continuous_invFun := by
    change Continuous fun z : (ℝ × ℝ) × ℝ => coords.symm z
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    refine continuous_pi fun i => ?_
    have he (z : (ℝ × ℝ) × ℝ) := coords.apply_symm_apply z
    simp only [coord_apply] at he
    fin_cases i
    · exact (continuous_fst.fst).congr (fun z => (congrArg (fun p => p.1.1) (he z)).symm)
    · exact (continuous_fst.snd).congr (fun z => (congrArg (fun p => p.1.2) (he z)).symm)
    · exact continuous_snd.congr (fun z => (congrArg Prod.snd (he z)).symm)

private structure Density {X : Type} [TopologicalSpace X] (f : X → ℝ) : Prop where
  cont : Continuous f
  supp : HasCompactSupport f
  nn : ∀ x, 0 ≤ f x

private def marginal {X : Type} (f : X × ℝ → ℝ) (x : X) : ℝ := ∫ t, f (x,t)

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [FirstCountableTopology X]
    {f : X × ℝ → ℝ}

omit [T2Space X] [FirstCountableTopology X] in
private lemma slice (hf : Density f) (x : X) : Density (fun t => f (x,t)) := by
  refine ⟨hf.cont.comp (continuous_const.prodMk continuous_id), ?_, fun t => hf.nn _⟩
  apply HasCompactSupport.intro (hf.supp.image continuous_snd)
  intro t ht
  exact image_eq_zero_of_notMem_tsupport (fun h => ht ⟨(x,t),h,rfl⟩)

private lemma marginal_density (hf : Density f) : Density (marginal f) := by
  refine ⟨?_, ?_, fun x => integral_nonneg (fun t => hf.nn _)⟩
  · obtain ⟨C, hC⟩ := hf.supp.exists_bound_of_continuous hf.cont
    let K := Prod.snd '' tsupport f
    have hk : IsCompact K := hf.supp.image continuous_snd
    apply continuous_of_dominated (bound := K.indicator (fun _ => C))
    · exact fun x => (slice hf x).cont.aestronglyMeasurable
    · intro x
      refine Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ K
      · rw [Set.indicator_of_mem ht]
        exact hC _
      · have hz : f (x,t) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => ht ⟨(x,t),h,rfl⟩)
        rw [Set.indicator_of_notMem ht, hz, norm_zero]
    · exact (integrable_indicator_iff hk.measurableSet).mpr
        (continuousOn_const.integrableOn_compact hk)
    · exact Eventually.of_forall fun t => hf.cont.comp (continuous_id.prodMk continuous_const)
  · apply HasCompactSupport.intro (hf.supp.image continuous_fst)
    intro x hx
    have ze (t : ℝ) : f (x,t) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx ⟨(x,t),h,rfl⟩)
    simp [marginal, ze]
end

private lemma dint {f : ℝ → ℝ} (h : Density f) : Integrable f :=
  h.cont.integrable_of_hasCompactSupport h.supp

private lemma marginal_pos {X : Type} [TopologicalSpace X]
    {f : X × ℝ → ℝ} (hf : Density f) {x : X} {t : ℝ} (ht : 0 < f (x,t)) :
    0 < marginal f x :=
  (slice hf x).cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (slice hf x).supp (slice hf x).nn (x := t) ht.ne'

private lemma total_one {f : (ℝ × ℝ) × ℝ → ℝ}
    (hf : Density f) (h : (∫ x, f x) = 1) :
    total (marginal (marginal f)) = 1 := by
  have h2 := marginal_density hf
  have h3i := hf.cont.integrable_of_hasCompactSupport (μ := volume.prod volume) hf.supp
  have h2i := h2.cont.integrable_of_hasCompactSupport (μ := volume.prod volume) h2.supp
  exact (integral_prod (marginal f) h2i).symm.trans ((integral_prod f h3i).symm.trans h)

private def r (t : ℝ) := Real.sqrt (1 - t^2)

private lemma gap {t : ℝ} (ht : t ∈ band) : 1/100 ≤ 1 - t^2 := by
  obtain ⟨hl, hr⟩ := ht
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]

private lemma rsq {t : ℝ} (ht : t ∈ band) : r t ^ 2 = 1 - t^2 :=
  Real.sq_sqrt (le_trans (by norm_num) (gap ht))

private lemma r_bound {t : ℝ} (ht : t ∈ band) : 1/10 ≤ r t := by
  have h : 0 ≤ r t := Real.sqrt_nonneg _
  nlinarith [rsq ht, gap ht]

private lemma rpos {t : ℝ} (ht : t ∈ band) : 0 < r t :=
  lt_of_lt_of_le (by norm_num) (r_bound ht)

private lemma dr {t : ℝ} (ht : t ∈ band) :
    HasDerivAt (fun y : ℝ => y / r y) (1 / r t ^ 3) t := by
  have h : 0 < 1 - t^2 := lt_of_lt_of_le (by norm_num) (gap ht)
  have h' : HasDerivAt (fun y : ℝ => 1 - y^2) (-(2*t)) t := by
    simpa using ((hasDerivAt_id' t).pow 2).const_sub (1:ℝ)
  have hr := rpos ht
  have h'' : HasDerivAt r (-(2*t) / (2*r t)) t := h'.sqrt h.ne'
  rw [show 1 / r t ^ 3 = (1 * r t - t * (-(2*t) / (2*r t))) / r t ^ 2 by
    field_simp
    nlinarith [rsq ht]]
  exact (hasDerivAt_id' t).div h'' hr.ne'

private lemma rcont : Continuous r := by unfold r; fun_prop

private lemma projcont (i : Fin 3) : Continuous fun x : E3 => x i :=
  PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

private def line (i : Fin 3) (x : E3) (s : ℝ) : E3 :=
  x + s • EuclideanSpace.single i 1

private lemma online (i : Fin 3) (x : E3) (s : ℝ) : line i x s i = x i + s := by
  simp [line]

private lemma offline {i j : Fin 3} (h : i ≠ j) (x : E3) (s : ℝ) :
    line i x s j = x j := by
  simp [line, Ne.symm h]

private structure Fiber (i : Fin 3) (f : E3 → ℝ → ℝ) : Prop where
  dense : ∀ x, Density (f x)
  cont : Continuous (Function.uncurry f)
  fixed : ∀ x s, f (line i x s) = f x

private def A {w : ℝ → ℝ} (Q : Quantile w) (i : Fin 3) (f : E3 → ℝ → ℝ) (x : E3) :=
  Q.q (fraction (f x) (x i))

private def V {w : ℝ → ℝ} (Q : Quantile w) (i : Fin 3) (f : E3 → ℝ → ℝ)
    (K : E3 → ℝ) (x : E3) := K x * (A Q i f x / r (A Q i f x))

private def D {w : ℝ → ℝ} (Q : Quantile w) (i : Fin 3) (f : E3 → ℝ → ℝ)
    (K : E3 → ℝ) (x : E3) :=
  K x * (((w (A Q i f x))⁻¹ * mass w) * (f x (x i) / total (f x)) / r (A Q i f x)^3)

section
variable {i : Fin 3} {f : E3 → ℝ → ℝ} {w : ℝ → ℝ}

private lemma a_mem (Q : Quantile w) (hf : Fiber i f) (x) : A Q i f x ∈ band :=
  Q.mem _ (fraction_mem (dint (hf.dense x)) (hf.dense x).nn _)

private lemma total_meas (hf : Fiber i f) : Measurable (fun x => total (f x)) :=
  (hf.cont.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

private lemma a_meas (Q : Quantile w) (hf : Fiber i f) : Measurable (A Q i f) := by
  have hm : Measurable (fun z : E3 × ℝ => if z.2 ≤ z.1 i then f z.1 z.2 else 0) :=
    Measurable.ite (measurableSet_le measurable_snd ((projcont i).measurable.comp measurable_fst))
      hf.cont.measurable measurable_const
  have he (x : E3) : (∫ t in Iic (x i), f x t) = ∫ t, if t ≤ x i then f x t else 0 := by
    rw [← integral_indicator measurableSet_Iic]
    simp [Set.indicator]
  unfold A fraction
  simp_rw [he]
  exact Q.cont.measurable.comp
    ((hm.stronglyMeasurable.integral_prod_right (ν := volume)).measurable.div (total_meas hf))

private lemma along (Q : Quantile w) (hf : Fiber i f) (x : E3) :
    HasDerivAt (fun s => A Q i f (line i x s))
      ((w (A Q i f x))⁻¹ * mass w * (f x (x i) / total (f x))) 0 := by
  have he := fraction_mem (dint (hf.dense x)) (hf.dense x).nn (x i + 0)
  have ht := (fraction_deriv (hf.dense x).cont (dint (hf.dense x)) (x i + 0)).comp
    0 ((hasDerivAt_id' (0 : ℝ)).const_add (x i))
  have h := (Q.deriv _ he).comp 0 ht
  simpa only [A, hf.fixed, online, Function.comp_def, add_zero, mul_one] using h

private def Regular (i : Fin 3) (Y d : E3 → ℝ) :=
  Measurable Y ∧ Measurable d ∧
  (∃ B : ℝ, ∀ x, |Y x| ≤ B) ∧ (∀ x, 0 ≤ d x) ∧
  ∀ x, Continuous (fun s => d (line i x s)) ∧
    HasDerivAt (fun s => Y (line i x s)) (d x) 0

private lemma normal_bound {t : ℝ} (h : t ∈ band) : |t / r t| ≤ 10 := by
  rw [abs_div, abs_of_pos (rpos h), div_le_iff₀ (rpos h)]
  have hb := r_bound h
  obtain ⟨hl,hr⟩ := h
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 1200000 in
private lemma regular (Q : Quantile w) (hw : Continuous w) (hp : ∀ t ∈ band, 0 < w t)
    (hf : Fiber i f) {K : E3 → ℝ} (hk : Measurable K)
    (kb : ∀ x, K x ∈ Icc (0:ℝ) 100) (kf : ∀ x s, K (line i x s) = K x) :
    Regular i (V Q i f K) (D Q i f K) := by
  have am := a_meas Q hf
  have rm := rcont.measurable.comp am
  refine ⟨hk.mul (am.div rm), ?_, ⟨1000, ?_⟩, ?_, ?_⟩
  · have fm : Measurable (fun x : E3 => f x (x i)) :=
      hf.cont.measurable.comp (measurable_id.prodMk (projcont i).measurable)
    exact hk.mul ((((hw.measurable.comp am).inv.mul measurable_const).mul
      (fm.div (total_meas hf))).div (rm.pow_const 3))
  · intro x
    unfold V
    rw [abs_mul, abs_of_nonneg (kb x).1]
    exact (mul_le_mul (kb x).2 (normal_bound (a_mem Q hf x)) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  · intro x
    have ht : 0 ≤ total (f x) := integral_nonneg (hf.dense x).nn
    exact mul_nonneg (kb x).1 (div_nonneg (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (hp _ (a_mem Q hf x)).le) Q.pos.le)
      (div_nonneg ((hf.dense x).nn _) ht)) (pow_nonneg (rpos (a_mem Q hf x)).le _))
  intro x
  have ha : Continuous (fun s => A Q i f (line i x s)) := by
    have hc : Continuous (fraction (f x)) := continuous_iff_continuousAt.mpr fun t =>
      (fraction_deriv (hf.dense x).cont (dint (hf.dense x)) t).continuousAt
    simp only [A, hf.fixed, online]
    exact Q.cont.comp (hc.comp (continuous_const.add continuous_id))
  have hh : line i x 0 = x := by simp [line]
  constructor
  · have hnum : Continuous (fun s => f (line i x s) (line i x s i) / total (f (line i x s))) := by
      simp only [hf.fixed, online]
      exact ((hf.dense x).cont.comp (continuous_const.add continuous_id)).div_const _
    unfold D
    simp_rw [kf]
    exact continuous_const.mul (((((hw.comp ha).inv₀ (fun s =>
      (hp _ (a_mem Q hf (line i x s))).ne')).mul continuous_const).mul hnum).div
      ((rcont.comp ha).pow 3) (fun s => pow_ne_zero _ (rpos (a_mem Q hf (line i x s))).ne'))
  · have hd := ((dr (a_mem Q hf (line i x 0))).comp 0 (along Q hf x)).const_mul (K x)
    simp only [hh, Function.comp_def] at hd
    unfold V D
    simp_rw [kf]
    convert hd using 1 <;> first | rfl | ring
end

private lemma scale1 {a : ℝ} (ha : a ∈ band) : 1 / r a ∈ Icc (0:ℝ) 10 := by
  refine ⟨div_nonneg zero_le_one (rpos ha).le, (div_le_iff₀ (rpos ha)).mpr ?_⟩
  linarith [r_bound ha]

private lemma scale2 {a b : ℝ} (ha : a ∈ band) (hb : b ∈ band) :
    1 / r a / r b ∈ Icc (0:ℝ) 100 := by
  refine ⟨div_nonneg (scale1 ha).1 (rpos hb).le, (div_le_iff₀ (rpos hb)).mpr ?_⟩
  linarith [(scale1 ha).2, r_bound hb]

private lemma radial {a b c : ℝ} (ha : a ∈ band) (hb : b ∈ band) (hc : c ∈ band) :
    (1 + ((1 * (a / r a))^2 + (1 / r a * (b / r b))^2 +
      (1 / r a / r b * (c / r c))^2)) * ((1-a^2)*(1-b^2)*(1-c^2)) = 1 := by
  have pa := rpos ha
  have pb := rpos hb
  have pc := rpos hc
  rw [← rsq ha, ← rsq hb, ← rsq hc]
  field_simp
  rw [rsq ha, rsq hb, rsq hc]
  ring

private lemma jacobian {a b c u v w p q : ℝ} (m n l z : ℝ)
    (ha : a ∈ band) (hb : b ∈ band) (hc : c ∈ band)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hp : 0 < p) (hq : 0 < q) :
    ((1 * ((u⁻¹ * m) * (p / 1) / r a ^ 3)) *
      (1 / r a * ((v⁻¹ * n) * (q / p) / r b ^ 3)) *
      (1 / r a / r b * ((w⁻¹ * l) * (z / q) / r c ^ 3)))^2 *
      (u*v*w)^2 * ((1-a^2)^5 * (1-b^2)^4 * (1-c^2)^3) = (m*n*l*z)^2 := by
  have pa := rpos ha
  have pb := rpos hb
  have pc := rpos hc
  rw [← rsq ha, ← rsq hb, ← rsq hc]
  field_simp

private def f0 (F : (ℝ × ℝ) × ℝ → ℝ) (_ : E3) := marginal (marginal F)
private def f1 (F : (ℝ × ℝ) × ℝ → ℝ) (x : E3) (t : ℝ) := marginal F (x 0, t)
private def f2 (F : (ℝ × ℝ) × ℝ → ℝ) (x : E3) (t : ℝ) := F ((x 0,x 1), t)

private lemma first {F : (ℝ × ℝ) × ℝ → ℝ} (hF : Density F) : Fiber 0 (f0 F) :=
  ⟨fun _ => marginal_density (marginal_density hF),
    (marginal_density (marginal_density hF)).cont.comp continuous_snd, fun _ _ => rfl⟩

private lemma second {F : (ℝ × ℝ) × ℝ → ℝ} (hF : Density F) : Fiber 1 (f1 F) := by
  refine ⟨fun x => slice (marginal_density hF) (x 0),
    (marginal_density hF).cont.comp (((projcont 0).comp continuous_fst).prodMk continuous_snd),
    fun x s => ?_⟩
  unfold f1
  rw [offline (by decide : (1:Fin 3) ≠ 0)]

private lemma third {F : (ℝ × ℝ) × ℝ → ℝ} (hF : Density F) : Fiber 2 (f2 F) := by
  refine ⟨fun x => slice hF (x 0,x 1),
    hF.cont.comp ((((projcont 0).prodMk (projcont 1)).comp continuous_fst).prodMk continuous_snd),
    fun x s => ?_⟩
  unfold f2
  rw [offline (by decide : (2:Fin 3) ≠ 0), offline (by decide : (2:Fin 3) ≠ 1)]

end FiberQuantiles
end
open FiberQuantiles

set_option maxHeartbeats 3000000 in
theorem OMA.solution :
    OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H1_R1.H1 := by
  intro ρ hρ hs hn hm w hw hp
  let F := ρ ∘ coordHomeo.symm
  have hF : Density F :=
    ⟨hρ.comp coordHomeo.symm.continuous, hs.comp_homeomorph _, fun _ => hn _⟩
  have hmass : (∫ z, F z) = 1 := (vol_coords.symm.integral_comp' ρ).trans hm
  have he (x : E3) : F ((x 0,x 1),x 2) = ρ x := by
    change ρ (coords.symm (coords x)) = ρ x
    rw [coords.symm_apply_apply]
  let Q : ∀ i, Quantile (w i) := fun i =>
    Classical.choice (exists_quantile (hw i) (hp i))
  let a := A (Q 0) 0 (f0 F)
  let b := A (Q 1) 1 (f1 F)
  let c := A (Q 2) 2 (f2 F)
  have ha : ∀ x, a x ∈ band := a_mem (Q 0) (first hF)
  have hb : ∀ x, b x ∈ band := a_mem (Q 1) (second hF)
  have hc : ∀ x, c x ∈ band := a_mem (Q 2) (third hF)
  let U := fun _ : E3 => (1:ℝ)
  let B := fun x => 1 / r (a x)
  let C := fun x => 1 / r (a x) / r (b x)
  have mb : Measurable B :=
    measurable_const.div (rcont.measurable.comp (a_meas (Q 0) (first hF)))
  have mc : Measurable C :=
    mb.div (rcont.measurable.comp (a_meas (Q 1) (second hF)))
  let Y := ![V (Q 0) 0 (f0 F) U, V (Q 1) 1 (f1 F) B, V (Q 2) 2 (f2 F) C]
  let d := ![D (Q 0) 0 (f0 F) U, D (Q 1) 1 (f1 F) B, D (Q 2) 2 (f2 F) C]
  refine ⟨Y,d,?_,?_⟩
  · intro i
    fin_cases i
    · exact regular (Q 0) (hw 0) (hp 0) (first hF) (K := U)
        measurable_const (fun _ => by norm_num [U]) (fun _ _ => rfl)
    · refine regular (Q 1) (hw 1) (hp 1) (second hF) mb
        (fun x => ⟨(scale1 (ha x)).1, (scale1 (ha x)).2.trans (by norm_num)⟩) ?_
      intro x s
      unfold B a A f0
      rw [offline (by decide : (1:Fin 3) ≠ 0)]
    · refine regular (Q 2) (hw 2) (hp 2) (third hF) mc (fun x => scale2 (ha x) (hb x)) ?_
      intro x s
      unfold C a b A f0 f1
      rw [offline (by decide : (2:Fin 3) ≠ 0), offline (by decide : (2:Fin 3) ≠ 1)]
  intro x hx
  refine ⟨a x,b x,c x,ha x,hb x,hc x,?_,?_⟩
  · rw [Fin.sum_univ_three]
    exact radial (ha x) (hb x) (hc x)
  · have hz : 0 < F ((x 0,x 1),x 2) := (he x).symm ▸ hx
    have hq := marginal_pos hF hz
    have hpp := marginal_pos (marginal_density hF) hq
    have hj := jacobian (mass (w 0)) (mass (w 1)) (mass (w 2)) (F ((x 0,x 1),x 2))
      (ha x) (hb x) (hc x) (hp 0 _ (ha x)) (hp 1 _ (hb x)) (hp 2 _ (hc x)) hpp hq
    change (D (Q 0) 0 (f0 F) U x * D (Q 1) 1 (f1 F) B x * D (Q 2) 2 (f2 F) C x)^2 *
        (w 0 (a x) * w 1 (b x) * w 2 (c x))^2 *
        ((1-a x^2)^5 * (1-b x^2)^4 * (1-c x^2)^3) = ((∏ i, mass (w i)) * ρ x)^2
    rw [Fin.prod_univ_three, ← he x]
    unfold D
    rw [show total (f0 F x) = 1 from total_one hF hmass]
    exact hj
