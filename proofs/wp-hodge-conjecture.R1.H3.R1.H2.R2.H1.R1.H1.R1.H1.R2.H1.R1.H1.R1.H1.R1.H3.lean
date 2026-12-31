import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

-- Step wp-hodge-conjecture.R3.H2.R1.H2.R1.H3
-- Credit: @PythonProgrammer77

noncomputable section
open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Classical BigOperators Topology ContDiff


namespace StokesHelpers
open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace ConeChart
open OMA.S_wp_hodge_conjecture
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

end ConeChart

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Smooth lifts and the coordinate Cauchy argument of @tharunekam.
-- W863SmoothChartLift
/- Higher regularity of a continuous lift through an immersion. The projected
chart is locally invertible by the ordinary inverse function theorem on the
chart parameter space. The intrinsic coordinate map of a registered chart is
only assumed continuous. -/

namespace W863SmoothChartLift

open OMA.S_wp_hodge_conjecture
open Filter Set
open scoped Topology ContDiff BigOperators



/-- The registered homogeneous-coordinate projector is real smooth at every
nonzero vector. This coordinate formula holds in all ambient dimensions. -/
theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (ConeChart.normSum_ne_zero' hz))

theorem projected_chart {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {p : HChartSpace d} (hp : p ∈ U) {r : ℕ∞ω} (hz : ContDiffAt ℝ r z p) :
    ContDiffAt ℝ r (fun t => projPt (z t)) p :=
  (contDiffAt_projPt (hl.2.2 p hp).1 r).comp p hz

end W863SmoothChartLift

-- W863CoordinateCauchy
/- A single Cauchy circle computes all coordinate derivatives at all nearby
centers. The integrals take values in a complete complex normed space. -/

namespace W863CoordinateCauchy

open Set Metric Complex
open scoped Real

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem line_derivative (y v : A) (t : ℂ) :
    HasDerivAt (fun w : ℂ => y + w • v) v t := by
  have linear : HasDerivAt (fun w : ℂ => w • v) v t := by
    have asFun : (⇑(ContinuousLinearMap.toSpanSingleton ℂ v) : ℂ → A) =
        (fun w : ℂ => w • v) := by
      funext w
      exact ContinuousLinearMap.toSpanSingleton_apply ℂ v w
    have deriv : HasDerivAt (ContinuousLinearMap.toSpanSingleton ℂ v) v t := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (ContinuousLinearMap.toSpanSingleton ℂ v).hasDerivAt (x := t)
    rw [asFun] at deriv
    exact deriv
  exact linear.const_add y

/-- One-variable Cauchy applied to a complex line in an open domain. -/
theorem directional {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
      (2 * π * I) • fderiv ℂ f y v := by
  have hy : y ∈ U := by simpa using inside 0 (mem_closedBall_self hR.le)
  have slice : DifferentiableOn ℂ (fun t : ℂ => f (y + t • v)) (closedBall 0 R) :=
    hf.comp (fun t _ => (line_derivative y v t).differentiableAt.differentiableWithinAt) inside
  have hfy : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
    simpa using (hf.differentiableAt (ho.mem_nhds hy)).hasFDerivAt
  have derivative : HasDerivAt (fun t : ℂ => f (y + t • v)) (fderiv ℂ f y v) 0 :=
    hfy.comp_hasDerivAt 0 (line_derivative y v 0)
  simpa only [sub_zero, derivative.deriv] using
    (DifferentiableOn.deriv_eq_smul_circleIntegral hR slice)

/-- The same radius works uniformly over all nearby centers and all vectors
in the closed unit ball, in any complex normed source. -/
theorem uniform_ball {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ v : A, ‖v‖ ≤ 1 →
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
        (2 * π * I) • fderiv ℂ f y v := by
  obtain ⟨b, hb, hball⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨b/2, half_pos hb, ?_⟩
  intro y hy v hv
  have inside (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) (b/2)) : y + t • v ∈ U := by
    have ht' : ‖t‖ ≤ b/2 := by simpa only [mem_closedBall, dist_zero_right] using ht
    have hy' : ‖y-x‖ < b/2 := by simpa only [mem_ball, dist_eq_norm] using hy
    have htv : ‖t • v‖ ≤ b/2 := calc
      ‖t • v‖ ≤ ‖t‖ * ‖v‖ := norm_smul_le _ _
      _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ b/2 := by rwa [mul_one]
    apply hball
    rw [mem_ball, dist_eq_norm, show y + t • v - x = (y-x) + t • v by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨inside, directional ho hf y v (half_pos hb) inside⟩

/-- In a finite product the coordinate vectors have norm one for the actual
Pi supremum norm. Both the center and index may vary with a single radius. -/
theorem coordinates {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) {x : Fin d → ℂ} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ i : Fin d,
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • Pi.single i (1 : ℂ) ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • Pi.single i (1 : ℂ))) =
        (2 * π * I) • fderiv ℂ f y (Pi.single i (1 : ℂ)) := by
  obtain ⟨R, hR, h⟩ := uniform_ball ho hf hx
  exact ⟨R, hR, fun y hy i => h y hy _ (by simp [Pi.norm_single])⟩

/-- Normalization used when differentiating the circle expression in the
center. The circle never passes through zero. -/
theorem normalized {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    fderiv ℂ f y v = (2 * π * I)⁻¹ •
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) := by
  rw [directional ho hf y v hR inside, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]

end W863CoordinateCauchy

-- W863HolomorphicC1
/- Local continuity of the first complex derivatives without a prior C¹
hypothesis. On a fixed circle the angular integrand is jointly continuous in
the center and the angle. The fixed-interval parameter integral is continuous. -/

namespace W863HolomorphicC1

open Set Metric Complex MeasureTheory
open scoped Real ContDiff Topology BigOperators

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Joint continuity under the angular integral for the actual Cauchy kernel. -/
theorem continuous_circle {U B : Set A} {f : A → F} (hf : ContinuousOn f U)
    (v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ y ∈ B, ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    ContinuousOn (fun y => ∮ t in C(0, R), (1 / t^2) • f (y + t • v)) B := by
  let z : B × ℝ → ℂ := fun p => circleMap 0 R p.2
  let S : B × ℝ → A := fun p => p.1.val + z p • v
  have cz : Continuous z := (continuous_circleMap 0 R).comp continuous_snd
  have cs : Continuous S := (continuous_subtype_val.comp continuous_fst).add
    (cz.smul continuous_const)
  have image (p : B × ℝ) : S p ∈ U := inside p.1 p.1.property _
    (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le p.2))
  have cf : Continuous (fun p : B × ℝ => f (S p)) := hf.comp_continuous cs image
  have cn (p : B × ℝ) : z p ≠ 0 := circleMap_ne_center hR.ne'
  have ck : Continuous (fun p : B × ℝ => (1 : ℂ) / (z p)^2) :=
    continuous_const.div (cz.pow 2) (fun p => pow_ne_zero _ (cn p))
  let I₀ := fun (y : B) (t : ℝ) =>
    (z (y,t) * I) • (((1 : ℂ) / (z (y,t))^2) • f (S (y,t)))
  have ci : Continuous I₀.uncurry :=
    (cz.mul continuous_const).smul (ck.smul cf)
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun y : B => ∫ t : ℝ in 0..2*π,
    deriv (circleMap 0 R) t • ((1 / (circleMap 0 R t)^2) • f (y.val + circleMap 0 R t • v)))
  simp only [deriv_circleMap]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ci 0 (2*π)

/-- Each fixed direction of norm at most one has a continuous directional
derivative on the entire open domain. -/
theorem continuousAt_direction {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) (v : A) (hv : ‖v‖ ≤ 1) :
    ContinuousAt (fun y => fderiv ℂ f y v) x := by
  obtain ⟨R, hR, h⟩ := W863CoordinateCauchy.uniform_ball ho hf hx
  have disks (y : A) (hy : y ∈ ball x R) := (h y hy v hv).1
  have circ := continuous_circle hf.continuousOn v hR disks
  have hcont : ContinuousOn (fun y => fderiv ℂ f y v) (ball x R) :=
    (continuousOn_const.smul circ).congr fun y hy =>
      W863CoordinateCauchy.normalized ho hf y v hR (disks y hy)
  exact hcont.continuousAt (ball_mem_nhds _ hR)

omit [CompleteSpace F] in
/-- Expand an arbitrary direction in the standard basis of the finite product. -/
theorem expand {d : ℕ} (T : (Fin d → ℂ) →L[ℂ] F) (v : Fin d → ℂ) :
    T v = ∑ i, v i • T (Pi.single i (1 : ℂ)) := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    T v = T (∑ i, v i • Pi.single i (1 : ℂ)) := congrArg T hv
    _ = _ := by simp

theorem continuousOn_direction {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (v : Fin d → ℂ) :
    ContinuousOn (fun y => fderiv ℂ f y v) U := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hc (i : Fin d) : ContinuousAt (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    continuousAt_direction ho hf hx _ (by simp [Pi.norm_single])
  have sum : ContinuousAt (fun y => ∑ i : Fin d, v i • fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    tendsto_finsetSum _ fun i _ => continuousAt_const.smul (hc i)
  exact sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => expand (fderiv ℂ f y) v)

/-- Complex differentiability on the open domain implies C¹ in arbitrary finite
complex dimension. No smoothness of the derivative was assumed. -/
theorem contDiffOn_one {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ 1 f U := by
  change ContDiffOn ℂ ((0 : ℕ∞ω) + 1) f U
  apply contDiffOn_succ_of_fderiv_apply hf (by simp)
  intro v
  rw [contDiffOn_zero]
  exact (continuousOn_direction ho hf v).congr fun x hx => by
    rw [fderivWithin_of_isOpen ho hx]

end W863HolomorphicC1

-- W863HolomorphicDerivative
/- Holomorphicity of the first coordinate derivative. Differentiate one fixed
Cauchy circle with respect to its complex center. A compact product of a
smaller closed center ball and the closed angular interval bounds all of
the operator-valued derivatives by one integrable constant. -/

namespace W863HolomorphicDerivative

open Set Metric Complex MeasureTheory Filter
open scoped Real Interval ContDiff Topology BigOperators

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [ProperSpace A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem differentiableAt_circle {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (hD : ContinuousOn (fderiv ℂ f) U)
    (x v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ y ∈ ball x R, ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    DifferentiableAt ℂ (fun y => ∮ t in C(0, R), (1 / t^2) • f (y + t • v)) x := by
  let z := circleMap 0 R
  let k : ℝ → ℂ := fun t => (z t * I) * (1 / (z t)^2)
  let F₀ : A → ℝ → F := fun y t => k t • f (y + z t • v)
  let F₁ : A → ℝ → A →L[ℂ] F := fun y t => k t • fderiv ℂ f (y + z t • v)
  have cz : Continuous z := continuous_circleMap 0 R
  have nz (t : ℝ) : z t ≠ 0 := circleMap_ne_center hR.ne'
  have ck : Continuous k := (cz.mul continuous_const).mul
    (continuous_const.div (cz.pow 2) (fun t => pow_ne_zero _ (nz t)))
  have inz (y : A) (hy : y ∈ ball x R) (t : ℝ) : y + z t • v ∈ U :=
    inside y hy _ (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le t))
  have c₀ (y : A) (hy : y ∈ ball x R) : Continuous (F₀ y) :=
    ck.smul (hf.continuousOn.comp_continuous
      (continuous_const.add (cz.smul continuous_const)) (inz y hy))
  have c₁ (y : A) (hy : y ∈ ball x R) : Continuous (F₁ y) :=
    ck.smul (hD.comp_continuous (continuous_const.add (cz.smul continuous_const)) (inz y hy))
  let K : Set (A × ℝ) := closedBall x (R/2) ×ˢ uIcc 0 (2*π)
  have compact : IsCompact K := (isCompact_closedBall x (R/2)).prod isCompact_uIcc
  have image : MapsTo (fun p : A × ℝ => p.1 + z p.2 • v) K U := by
    intro p hp
    exact inz p.1 ((mem_closedBall.mp hp.1).trans_lt (half_lt_self hR)) p.2
  have cprod : ContinuousOn (fun p : A × ℝ => F₁ p.1 p.2) K :=
    (ck.comp continuous_snd).continuousOn.smul (hD.comp
      (continuous_fst.add ((cz.comp continuous_snd).smul continuous_const)).continuousOn image)
  obtain ⟨M, hM⟩ := compact.exists_bound_of_continuousOn cprod
  have deriv_center (y : A) (hy : y ∈ ball x R) (t : ℝ) :
      HasFDerivAt (fun w => F₀ w t) (F₁ y t) y := by
    have trans : HasFDerivAt (fun w : A => w + z t • v) (ContinuousLinearMap.id ℂ A) y :=
      (hasFDerivAt_id y).add_const _
    have df := (hf.differentiableAt (ho.mem_nhds (inz y hy t))).hasFDerivAt
    simpa [F₀, F₁, Function.comp_def, Pi.smul_def] using (df.comp y trans).const_smul (k t)
  have smaller : ball x (R/2) ⊆ ball x R :=
    ball_subset_ball (half_le_self hR.le)
  have H : HasFDerivAt (fun y => ∫ t : ℝ in 0..2*π, F₀ y t)
      (∫ t : ℝ in 0..2*π, F₁ x t) x := by
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F₀) (F' := F₁) (μ := volume) (bound := fun _ => M) (ball_mem_nhds x (half_pos hR))
    · filter_upwards [ball_mem_nhds x (half_pos hR)] with y hy
      exact (c₀ y (smaller hy)).aestronglyMeasurable
    · exact (c₀ x (mem_ball_self hR)).intervalIntegrable _ _
    · exact (c₁ x (mem_ball_self hR)).aestronglyMeasurable
    · exact Eventually.of_forall fun t ht y hy =>
        hM (y,t) ⟨ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ y hy => deriv_center y (smaller hy) t
  change DifferentiableAt ℂ (fun y => ∫ t : ℝ in 0..2*π,
    deriv (circleMap 0 R) t •
      ((1 / (circleMap 0 R t)^2) • f (y + circleMap 0 R t • v))) x
  simp only [deriv_circleMap, smul_smul]
  exact H.differentiableAt

/-- The class of holomorphic maps on any open finite complex product is closed
under taking a first coordinate derivative. -/
theorem coordinate {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (i : Fin d) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) U := by
  have hD := (W863HolomorphicC1.contDiffOn_one ho hf).continuousOn_fderiv_of_isOpen ho le_rfl
  intro x hx
  obtain ⟨R, hR, h⟩ := W863CoordinateCauchy.coordinates ho hf hx
  let v : Fin d → ℂ := Pi.single i 1
  have disks (y : Fin d → ℂ) (hy : y ∈ ball x R) := (h y hy i).1
  have dc := differentiableAt_circle ho hf hD x v hR disks
  have H := dc.const_smul ((2 * π * I)⁻¹)
  apply DifferentiableAt.differentiableWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x hR] with y hy
  exact W863CoordinateCauchy.normalized ho hf y v hR (disks y hy)

end W863HolomorphicDerivative

-- W863HolomorphicCharts
/- All finite regularities for holomorphic maps on finite products of complex
lines. The only analytic induction step is closedness under a first coordinate
derivative. In particular the actual registered chart parametrizations are
smooth as real maps in every complex dimension. -/

namespace W863HolomorphicCharts

open OMA.S_wp_hodge_conjecture Set Filter
open scoped ContDiff Topology BigOperators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem finite_order {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (r : ℕ) :
    ContDiffOn ℂ r f U := by
  induction r generalizing f with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ r ih =>
    rw [Nat.cast_succ]
    apply contDiffOn_succ_of_fderiv_apply hf (by simp)
    intro v
    have each (i : Fin d) :
        ContDiffOn ℂ r (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ))) U :=
      ih (f := fun x => fderiv ℂ f x (Pi.single i (1 : ℂ)))
        (W863HolomorphicDerivative.coordinate ho hf i)
    have total : ContDiffOn ℂ r
        (fun x => ∑ i : Fin d, v i • fderiv ℂ f x (Pi.single i (1 : ℂ))) U :=
      ContDiffOn.sum fun i _ => contDiffOn_const.smul (each i)
    exact total.congr fun x hx => by
      rw [fderivWithin_of_isOpen ho hx]
      exact W863HolomorphicC1.expand (fderiv ℂ f x) v

theorem complex_smooth {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U :=
  contDiffOn_infty.mpr fun r => finite_order ho hf r

/-- Every registered holomorphic chart, including its real-projector
normalization, is smooth on its full open chart domain. -/
theorem projected {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z) :
    ContDiffOn ℝ ∞ (fun p => projPt (z p)) U := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply W863SmoothChartLift.projected_chart hl hp
  exact (((complex_smooth hl.1 hl.2.1).restrict_scalars ℝ) p hp).contDiffAt (hl.1.mem_nhds hp)

end W863HolomorphicCharts

namespace ConeChart
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

variable {n m k d : ℕ}

end ConeChart

namespace PlotRank
variable {n d k : ℕ} {X Y : Set (HSpace n)}
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- The closed simplex and the restored zeroth coordinate use @tharunekam's W863 lemmas.
theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

lemma convex_domain : Convex ℝ (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex n), x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

end PlotRank

end StokesHelpers

section TubularRetraction

open StokesHelpers

/-- Projective algebraic subsets of `HSpace n` are compact. -/
private lemma projAlg_isCompact {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) :=
    {z | (∑ j : Fin (n + 1), ‖z j‖ ^ 2) = 1 ∧ ∀ f ∈ eqs, MvPolynomial.eval z f = 0}
  have hS_sub : S ⊆ Metric.closedBall (0 : Fin (n + 1) → ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : ‖z i‖ ^ 2 ≤ 1 := by
      rw [← hz.1]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (‖z j‖)) (Finset.mem_univ i)
    nlinarith [norm_nonneg (z i)]
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {z : Fin (n + 1) → ℂ | (∑ j : Fin (n + 1), ‖z j‖ ^ 2) = 1} :=
      isClosed_eq (continuous_finsetSum _ fun j _ => ((continuous_apply j).norm).pow 2) continuous_const
    have h2 : IsClosed {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} := by
      have : {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} =
          ⋂ f ∈ eqs, {z | MvPolynomial.eval z f = 0} := by ext z; simp
      rw [this]
      exact isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const
    exact h1.inter h2
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : Fin (n + 1) → ℂ) 1).of_isClosed_subset hS_closed hS_sub
  have hS_ne : ∀ z ∈ S, z ≠ 0 := by
    intro z hz h0
    have := hz.1
    simp [h0] at this
  have hcont : ContinuousOn (projPt (n := n)) S := fun z hz =>
    (W863SmoothChartLift.contDiffAt_projPt (hS_ne z hz) 0).continuousAt.continuousWithinAt
  have himg : projPt '' S = X := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmem (projPt z)).mpr ⟨z, hS_ne z hz, rfl, hz.2⟩
    · intro hx
      obtain ⟨z, hz0, hzx, hzeq⟩ := (hmem x).mp hx
      have hpos : 0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
        obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
          by_contra! hall; exact hz0 (funext hall)
        exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
      let r : ℝ := Real.sqrt (∑ j : Fin (n + 1), ‖z j‖ ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hpos
      let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
      have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hr.ne')
      refine ⟨c • z, ⟨?_, ?_⟩, ?_⟩
      · have hnorm : ∀ j : Fin (n + 1), ‖(c • z) j‖ ^ 2 = (r ^ 2)⁻¹ * ‖z j‖ ^ 2 := fun j => by
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, c, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
          ring
        simp_rw [hnorm, ← Finset.mul_sum]
        have hr2 : r ^ 2 = ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := Real.sq_sqrt hpos.le
        rw [← hr2]
        exact inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')
      · intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        rw [ConeChart.eval_smul he, hzeq f hf, mul_zero]
      · rw [ConeChart.projPt_smul z hc, hzx]
  rw [← himg]
  exact hS_compact.image_of_continuousOn hcont

/-- Real Frobenius inner product on `HSpace n`. -/
private def hip {n : ℕ} (x y : HSpace n) : ℝ :=
  ∑ ij : (Fin (n + 1) × Fin (n + 1)), ((x ij).re * (y ij).re + (x ij).im * (y ij).im)

private def hnsq {n : ℕ} (x : HSpace n) : ℝ := hip x x

private lemma hip_add_right {n : ℕ} (x y z : HSpace n) : hip x (y + z) = hip x y + hip x z := by
  simp only [hip, Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => by ring

private lemma hnsq_nonneg {n : ℕ} (x : HSpace n) : 0 ≤ hnsq x :=
  Finset.sum_nonneg fun _ij _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma hnsq_sub {n : ℕ} (x y : HSpace n) :
    hnsq (x - y) = hnsq x - 2 * hip x y + hnsq y := by
  simp only [hnsq, hip, Pi.sub_apply, Complex.sub_re, Complex.sub_im,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => by ring

private lemma hnsq_smul_sub {n : ℕ} (a b : ℝ) (x y : HSpace n) :
    hnsq (a • x - b • y) = a ^ 2 * hnsq x - 2 * a * b * hip x y + b ^ 2 * hnsq y := by
  simp only [hnsq, hip, Pi.sub_apply, Pi.smul_apply, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => by ring

private lemma cauchy_schwarz_hnsq {n : ℕ} (x y : HSpace n) :
    |hip x y| ≤ Real.sqrt (hnsq x) * Real.sqrt (hnsq y) := by
  set sx := Real.sqrt (hnsq x)
  set sy := Real.sqrt (hnsq y)
  have hsx : sx ^ 2 = hnsq x := Real.sq_sqrt (hnsq_nonneg x)
  have hsy : sy ^ 2 = hnsq y := Real.sq_sqrt (hnsq_nonneg y)
  have h1 : 0 ≤ hnsq (sy • x - sx • y) := hnsq_nonneg _
  have h2 : 0 ≤ hnsq (sy • x - (-sx) • y) := hnsq_nonneg _
  rw [hnsq_smul_sub, ← hsx, ← hsy] at h1
  rw [hnsq_smul_sub, neg_sq, ← hsx, ← hsy] at h2
  have h3 : sy ^ 2 * sx ^ 2 - 2 * sy * sx * hip x y + sx ^ 2 * sy ^ 2 ≥ 0 := by linarith
  have h4 : sy ^ 2 * sx ^ 2 + 2 * sy * sx * hip x y + sx ^ 2 * sy ^ 2 ≥ 0 := by linarith
  by_cases h0 : sx * sy = 0
  · rcases mul_eq_zero.mp h0 with hx0 | hy0
    · have hnx : hnsq x = 0 := by rw [← hsx, hx0]; ring
      have hx : x = 0 := by
        funext ij
        have hle : (x ij).re * (x ij).re + (x ij).im * (x ij).im ≤ 0 := by
          rw [← hnx]
          exact Finset.single_le_sum (f := fun kl : (Fin (n + 1) × Fin (n + 1)) =>
            (x kl).re * (x kl).re + (x kl).im * (x kl).im)
            (fun kl _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Finset.mem_univ ij)
        have hre : (x ij).re = 0 := by nlinarith [mul_self_nonneg (x ij).re, mul_self_nonneg (x ij).im]
        have him : (x ij).im = 0 := by nlinarith [mul_self_nonneg (x ij).re, mul_self_nonneg (x ij).im]
        exact Complex.ext hre him
      simp [hx, hip, h0]
    · have hny : hnsq y = 0 := by rw [← hsy, hy0]; ring
      have hy : y = 0 := by
        funext ij
        have hle : (y ij).re * (y ij).re + (y ij).im * (y ij).im ≤ 0 := by
          rw [← hny]
          exact Finset.single_le_sum (f := fun kl : (Fin (n + 1) × Fin (n + 1)) =>
            (y kl).re * (y kl).re + (y kl).im * (y kl).im)
            (fun kl _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Finset.mem_univ ij)
        have hre : (y ij).re = 0 := by nlinarith [mul_self_nonneg (y ij).re, mul_self_nonneg (y ij).im]
        have him : (y ij).im = 0 := by nlinarith [mul_self_nonneg (y ij).re, mul_self_nonneg (y ij).im]
        exact Complex.ext hre him
      simp [hy, hip, h0]
  · have hpos : 0 < sx * sy := lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm h0)
    rw [abs_le]
    constructor <;> nlinarith

private lemma norm_sq_le_hnsq {n : ℕ} (x : HSpace n) : ‖x‖ ^ 2 ≤ hnsq x := by
  have h1 : ‖x‖ ≤ Real.sqrt (hnsq x) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro ij
    have hsq : ‖x ij‖ ^ 2 ≤ hnsq x := by
      have hc : ‖x ij‖ ^ 2 = (x ij).re * (x ij).re + (x ij).im * (x ij).im := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      rw [hc]
      exact Finset.single_le_sum (f := fun kl : (Fin (n + 1) × Fin (n + 1)) =>
        (x kl).re * (x kl).re + (x kl).im * (x kl).im)
        (fun kl _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Finset.mem_univ ij)
    exact (Real.le_sqrt (norm_nonneg _) (hnsq_nonneg x)).mpr hsq
  calc ‖x‖ ^ 2 ≤ (Real.sqrt (hnsq x)) ^ 2 := by nlinarith [norm_nonneg x, Real.sqrt_nonneg (hnsq x)]
    _ = hnsq x := Real.sq_sqrt (hnsq_nonneg x)

private lemma hnsq_le_mul_norm_sq {n : ℕ} (x : HSpace n) :
    hnsq x ≤ ((n + 1) * (n + 1) : ℝ) * ‖x‖ ^ 2 := by
  have hterm : ∀ ij : (Fin (n + 1) × Fin (n + 1)),
      (x ij).re * (x ij).re + (x ij).im * (x ij).im ≤ ‖x‖ ^ 2 := fun ij => by
    have hc : (x ij).re * (x ij).re + (x ij).im * (x ij).im = ‖x ij‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hc]
    have hle : ‖x ij‖ ≤ ‖x‖ := norm_le_pi_norm x ij
    nlinarith [norm_nonneg (x ij), norm_nonneg x]
  calc hnsq x ≤ ∑ _ij : (Fin (n + 1) × Fin (n + 1)), ‖x‖ ^ 2 := Finset.sum_le_sum fun ij _ => hterm ij
    _ = ((Fintype.card (Fin (n + 1) × Fin (n + 1)) : ℕ) : ℝ) * ‖x‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ((n + 1) * (n + 1) : ℝ) * ‖x‖ ^ 2 := by
        simp [Fintype.card_prod, Nat.cast_mul]

private lemma continuous_hnsq {n : ℕ} : Continuous (hnsq (n := n)) :=
  continuous_finsetSum Finset.univ fun ij _ =>
    ((Complex.continuous_re.comp (continuous_apply ij)).mul
      (Complex.continuous_re.comp (continuous_apply ij))).add
    ((Complex.continuous_im.comp (continuous_apply ij)).mul
      (Complex.continuous_im.comp (continuous_apply ij)))

private lemma hasDerivAt_hnsq_sub {n d : ℕ} {φ : HChartSpace d → HSpace n}
    {u v : HChartSpace d} {D : HChartSpace d →L[ℝ] HSpace n}
    (hD : HasFDerivAt φ D u) (y : HSpace n) :
    HasDerivAt (fun s : ℝ => hnsq (y - φ (u + s • v))) (-2 * hip (y - φ u) (D v)) 0 := by
  have hline : HasDerivAt (fun s : ℝ => u + s • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hD0 : HasFDerivAt φ D (u + (0 : ℝ) • v) := by simpa using hD
  have hφ : HasDerivAt (fun s : ℝ => φ (u + s • v)) (D v) (0 : ℝ) :=
    hD0.comp_hasDerivAt (0 : ℝ) hline
  have hsub : HasDerivAt (fun s : ℝ => y - φ (u + s • v)) (-(D v)) (0 : ℝ) :=
    hφ.const_sub y
  have hterm : ∀ ij : (Fin (n + 1) × Fin (n + 1)),
      HasDerivAt (fun s : ℝ =>
        ((y - φ (u + s • v)) ij).re * ((y - φ (u + s • v)) ij).re +
        ((y - φ (u + s • v)) ij).im * ((y - φ (u + s • v)) ij).im)
        (-2 * (((y - φ u) ij).re * (D v ij).re + ((y - φ u) ij).im * (D v ij).im)) (0 : ℝ) := by
    intro ij
    let proj : HSpace n →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) ij
    have hre : HasDerivAt (fun s : ℝ => ((y - φ (u + s • v)) ij).re) (-(D v ij).re) (0 : ℝ) := by
      have h : HasDerivAt (fun s : ℝ => ((y - φ (u + s • v)) ij).re)
          ((Complex.reCLM.comp proj) (-(D v))) (0 : ℝ) :=
        (Complex.reCLM.comp proj).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsub
      simpa only [proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        map_neg, Complex.reCLM_apply] using h
    have him : HasDerivAt (fun s : ℝ => ((y - φ (u + s • v)) ij).im) (-(D v ij).im) (0 : ℝ) := by
      have h : HasDerivAt (fun s : ℝ => ((y - φ (u + s • v)) ij).im)
          ((Complex.imCLM.comp proj) (-(D v))) (0 : ℝ) :=
        (Complex.imCLM.comp proj).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsub
      simpa only [proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        map_neg, Complex.imCLM_apply] using h
    have hadd := (hre.mul hre).add (him.mul him)
    have hderiv_eq : (-(D v ij).re * ((y - φ (u + (0 : ℝ) • v)) ij).re +
        ((y - φ (u + (0 : ℝ) • v)) ij).re * -(D v ij).re +
        (-(D v ij).im * ((y - φ (u + (0 : ℝ) • v)) ij).im +
        ((y - φ (u + (0 : ℝ) • v)) ij).im * -(D v ij).im)) =
        -2 * (((y - φ u) ij).re * (D v ij).re + ((y - φ u) ij).im * (D v ij).im) := by
      simp only [zero_smul, add_zero]; ring
    rw [hderiv_eq] at hadd
    exact hadd
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))))
    fun ij _ => hterm ij
  have hmul : ∑ ij : (Fin (n + 1) × Fin (n + 1)),
      -2 * (((y - φ u) ij).re * (D v ij).re + ((y - φ u) ij).im * (D v ij).im) =
      -2 * hip (y - φ u) (D v) := by
    rw [hip, Finset.mul_sum]
  rw [hmul] at hsum
  exact hsum

private lemma injective_clm_lower_bound {d n : ℕ} (D : HChartSpace d →L[ℝ] HSpace n)
    (hinj : Function.Injective D) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : HChartSpace d, c * ‖v‖ ≤ ‖D v‖ := by
  by_cases hd : d = 0
  · refine ⟨1, zero_lt_one, fun v => ?_⟩
    have hv : v = 0 := by funext i; exact (Nat.not_lt_zero i.val (hd ▸ i.isLt)).elim
    simp [hv]
  · have hne : (Metric.sphere (0 : HChartSpace d) 1).Nonempty := by
      refine ⟨Pi.single (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d) (1 : ℂ), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      simp [Pi.norm_single]
    have hcomp : IsCompact (Metric.sphere (0 : HChartSpace d) 1) := isCompact_sphere 0 1
    obtain ⟨v₀, hv₀, hmin⟩ := hcomp.exists_isMinOn hne (D.continuous.norm.continuousOn)
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀
    have hc : 0 < ‖D v₀‖ := by
      rw [norm_pos_iff]
      intro h0
      have hv0 : v₀ = 0 := hinj (by rw [h0, map_zero])
      rw [hv0, norm_zero] at hv₀_norm
      norm_num at hv₀_norm
    refine ⟨‖D v₀‖, hc, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hw : w ∈ Metric.sphere (0 : HChartSpace d) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
      have hle : ‖D v₀‖ ≤ ‖D w‖ := hmin hw
      have hDw : ‖D w‖ = ‖v‖⁻¹ * ‖D v‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn)]
      rw [hDw] at hle
      have := mul_le_mul_of_nonneg_right hle hvn.le
      have hcancel : ‖v‖⁻¹ * ‖D v‖ * ‖v‖ = ‖D v‖ := by
        rw [mul_right_comm, inv_mul_cancel₀ hvn.ne', one_mul]
      linarith

private lemma local_chart_quad_bound {n d : ℕ} {U : Set (HChartSpace d)}
    {φ : HChartSpace d → HSpace n} {u₀ : HChartSpace d}
    (hU : IsOpen U) (hu₀ : u₀ ∈ U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hinj : Function.Injective (fderiv ℝ φ u₀)) :
    ∃ (r₀ c M : ℝ), 0 < r₀ ∧ 0 < c ∧ 0 < M ∧
      Metric.closedBall u₀ r₀ ⊆ U ∧
      (∀ u ∈ Metric.closedBall u₀ r₀, ∀ u' ∈ Metric.closedBall u₀ r₀,
        ‖φ u' - φ u - fderiv ℝ φ u (u' - u)‖ ≤ M * ‖u' - u‖ ^ 2 ∧
        (c / 2) * ‖u' - u‖ ≤ ‖φ u' - φ u‖) := by
  obtain ⟨c, hc, hclow⟩ := injective_clm_lower_bound (fderiv ℝ φ u₀) hinj
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (WithTop.coe_le_coe.mpr le_top)
  have hf1_at : ContDiffAt ℝ 1 (fderiv ℝ φ) u₀ := (hf1 u₀ hu₀).contDiffAt (hU.mem_nhds hu₀)
  let L := fderiv ℝ (fderiv ℝ φ) u₀
  have hL : HasStrictFDerivAt (fderiv ℝ φ) L u₀ := hf1_at.hasStrictFDerivAt one_ne_zero
  let M : ℝ := ‖L‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨r₁, hr₁, hballU⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  have hbound_ev : ∀ᶠ p : HChartSpace d × HChartSpace d in 𝓝 (u₀, u₀),
      ‖fderiv ℝ φ p.1 - fderiv ℝ φ p.2 - L (p.1 - p.2)‖ ≤ 1 * ‖p.1 - p.2‖ :=
    hL.isLittleO.bound zero_lt_one
  obtain ⟨r₂, hr₂, hballM⟩ := Metric.eventually_nhds_iff_ball.mp hbound_ev
  let r₀ : ℝ := min (min (r₁ / 2) (r₂ / 2)) (c / (6 * M))
  have hr₀ : 0 < r₀ := by positivity
  have hsub : Metric.closedBall u₀ r₀ ⊆ U := by
    intro u hu
    apply hballU
    rw [Metric.mem_ball]
    have h1 : dist u u₀ ≤ r₀ := Metric.mem_closedBall.mp hu
    have h2 : r₀ ≤ r₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hdiff_φ : ∀ u ∈ Metric.closedBall u₀ r₀, DifferentiableAt ℝ φ u := fun u hu =>
    ((hφ u (hsub hu)).contDiffAt (hU.mem_nhds (hsub hu))).differentiableAt (by simp)
  have hlip : ∀ u ∈ Metric.closedBall u₀ r₀, ∀ t ∈ Metric.closedBall u₀ r₀,
      ‖fderiv ℝ φ t - fderiv ℝ φ u‖ ≤ M * ‖t - u‖ := by
    intro u hu t ht
    have htu_ball : (t, u) ∈ Metric.ball (u₀, u₀) r₂ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      have h2 : r₀ ≤ r₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      have htu : dist t u₀ < r₂ := by linarith [Metric.mem_closedBall.mp ht]
      have huu : dist u u₀ < r₂ := by linarith [Metric.mem_closedBall.mp hu]
      exact max_lt htu huu
    have hrem := hballM (t, u) htu_ball
    have hLle : ‖L (t - u)‖ ≤ ‖L‖ * ‖t - u‖ := ContinuousLinearMap.le_opNorm L (t - u)
    have htri : ‖fderiv ℝ φ t - fderiv ℝ φ u‖ ≤
        ‖fderiv ℝ φ t - fderiv ℝ φ u - L (t - u)‖ + ‖L (t - u)‖ := by
      have hdecomp : fderiv ℝ φ t - fderiv ℝ φ u =
          (fderiv ℝ φ t - fderiv ℝ φ u - L (t - u)) + L (t - u) := by abel
      conv_lhs => rw [hdecomp]
      exact norm_add_le _ _
    dsimp only [M]
    linarith
  refine ⟨r₀, c, M, hr₀, hc, hM, hsub, fun u hu u' hu' => ?_⟩
  have hquad : ‖φ u' - φ u - fderiv ℝ φ u (u' - u)‖ ≤ M * ‖u' - u‖ ^ 2 := by
    let ψ : HChartSpace d → HSpace n := fun t => φ t - fderiv ℝ φ u (t - u)
    let S : Set (HChartSpace d) := Metric.closedBall u₀ r₀ ∩ Metric.closedBall u ‖u' - u‖
    have hSconv : Convex ℝ S := (convex_closedBall u₀ r₀).inter (convex_closedBall u ‖u' - u‖)
    have huS : u ∈ S := ⟨hu, Metric.mem_closedBall_self (norm_nonneg _)⟩
    have hu'S : u' ∈ S := ⟨hu', by rw [Metric.mem_closedBall, dist_eq_norm]⟩
    have hψ_diff : ∀ t ∈ S, DifferentiableAt ℝ ψ t := fun t ht => by
      have h1 := hdiff_φ t ht.1
      have h2 : DifferentiableAt ℝ (fun t => fderiv ℝ φ u (t - u)) t :=
        (fderiv ℝ φ u).differentiableAt.comp t (differentiableAt_id.sub (differentiableAt_const u))
      exact h1.sub h2
    have hψ_fderiv : ∀ t ∈ S, fderiv ℝ ψ t = fderiv ℝ φ t - fderiv ℝ φ u := fun t ht => by
      have h1 : HasFDerivAt φ (fderiv ℝ φ t) t := (hdiff_φ t ht.1).hasFDerivAt
      have h2 : HasFDerivAt (fun s => fderiv ℝ φ u (s - u)) (fderiv ℝ φ u) t := by
        have := (fderiv ℝ φ u).hasFDerivAt.comp t ((hasFDerivAt_id t).sub (hasFDerivAt_const u t))
        simpa using this
      exact (h1.sub h2).fderiv
    have hψ_bound : ∀ t ∈ S, ‖fderiv ℝ ψ t‖ ≤ M * ‖u' - u‖ := fun t ht => by
      rw [hψ_fderiv t ht]
      calc ‖fderiv ℝ φ t - fderiv ℝ φ u‖ ≤ M * ‖t - u‖ := hlip u hu t ht.1
        _ ≤ M * ‖u' - u‖ := mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_eq_norm] using ht.2) hM.le
    have hbound := Convex.norm_image_sub_le_of_norm_fderiv_le hψ_diff hψ_bound hSconv huS hu'S
    have heval : ψ u' - ψ u = φ u' - φ u - fderiv ℝ φ u (u' - u) := by
      dsimp only [ψ]
      rw [sub_self, map_zero, sub_zero]
      abel
    rw [heval] at hbound
    calc ‖φ u' - φ u - fderiv ℝ φ u (u' - u)‖ ≤ M * ‖u' - u‖ * ‖u' - u‖ := hbound
      _ = M * ‖u' - u‖ ^ 2 := by ring
  refine ⟨hquad, ?_⟩
  have hr0_le : r₀ ≤ c / (6 * M) := min_le_right _ _
  have h3Mr : 3 * M * r₀ ≤ c / 2 := by
    have := mul_le_mul_of_nonneg_left hr0_le (show 0 ≤ 3 * M by positivity)
    calc 3 * M * r₀ ≤ 3 * M * (c / (6 * M)) := this
      _ = c / 2 := by field_simp; ring
  have hdu : ‖u - u₀‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hdu' : ‖u' - u₀‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu'
  have hdiff_le : ‖u' - u‖ ≤ 2 * r₀ := by
    calc ‖u' - u‖ = ‖(u' - u₀) - (u - u₀)‖ := by abel_nf
      _ ≤ ‖u' - u₀‖ + ‖u - u₀‖ := norm_sub_le _ _
      _ ≤ 2 * r₀ := by linarith
  have hD0 := hclow (u' - u)
  have hsplit : fderiv ℝ φ u₀ (u' - u) =
      (φ u' - φ u) - (φ u' - φ u - fderiv ℝ φ u (u' - u)) -
      (fderiv ℝ φ u - fderiv ℝ φ u₀) (u' - u) := by
    simp only [sub_apply]
    abel
  have htri : ‖fderiv ℝ φ u₀ (u' - u)‖ ≤
      ‖φ u' - φ u‖ + ‖φ u' - φ u - fderiv ℝ φ u (u' - u)‖ +
      ‖(fderiv ℝ φ u - fderiv ℝ φ u₀) (u' - u)‖ := by
    rw [hsplit]
    calc ‖(φ u' - φ u) - (φ u' - φ u - fderiv ℝ φ u (u' - u)) - (fderiv ℝ φ u - fderiv ℝ φ u₀) (u' - u)‖
        ≤ ‖(φ u' - φ u) - (φ u' - φ u - fderiv ℝ φ u (u' - u))‖ + ‖(fderiv ℝ φ u - fderiv ℝ φ u₀) (u' - u)‖ := norm_sub_le _ _
      _ ≤ ‖φ u' - φ u‖ + ‖φ u' - φ u - fderiv ℝ φ u (u' - u)‖ + ‖(fderiv ℝ φ u - fderiv ℝ φ u₀) (u' - u)‖ := by
          linarith [norm_sub_le (φ u' - φ u) (φ u' - φ u - fderiv ℝ φ u (u' - u))]
  have hlip0 : ‖(fderiv ℝ φ u - fderiv ℝ φ u₀) (u' - u)‖ ≤ M * r₀ * ‖u' - u‖ := by
    calc ‖(fderiv ℝ φ u - fderiv ℝ φ u₀) (u' - u)‖
        ≤ ‖fderiv ℝ φ u - fderiv ℝ φ u₀‖ * ‖u' - u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖u - u₀‖) * ‖u' - u‖ := mul_le_mul_of_nonneg_right (hlip u₀ (Metric.mem_closedBall_self hr₀.le) u hu) (norm_nonneg _)
      _ ≤ M * r₀ * ‖u' - u‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdu hM.le) (norm_nonneg _)
  have hq2 : M * ‖u' - u‖ ^ 2 ≤ 2 * M * r₀ * ‖u' - u‖ := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_le (show 0 ≤ M * ‖u' - u‖ by positivity)
    linarith only [hmul]
  have hcomb : 3 * M * r₀ * ‖u' - u‖ ≤ (c / 2) * ‖u' - u‖ :=
    mul_le_mul_of_nonneg_right h3Mr (norm_nonneg _)
  linarith only [hD0, htri, hquad, hlip0, hq2, hcomb]

private lemma exists_tubular_retraction {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) :
    ∃ (ρ : ℝ) (ret : HSpace n → HSpace n),
      0 < ρ ∧
      (∀ y, ret y ∈ X) ∧
      (∀ y, IsMinOn (fun z => hnsq (y - z)) X (ret y)) ∧
      (∀ x ∈ X, ret x = x) ∧
      ContinuousOn ret {y | ∃ x ∈ X, dist y x < ρ} := by
  have hX_comp : IsCompact X := projAlg_isCompact hX.1
  have hX_ne : X.Nonempty := hX.2.1.1
  let K : ℝ := ((n + 1) * (n + 1) : ℝ)
  have hK_pos : 0 < K := by positivity
  have hloc : ∀ x ∈ X, ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Metric.ball x δ, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
        IsMinOn (fun z => hnsq (y - z)) X x₁ →
        IsMinOn (fun z => hnsq (y - z)) X x₂ → x₁ = x₂ := by
    intro x hx
    obtain ⟨U, V, g, h, hhol, hV, hxV, himg, hhcont, hhinv, hinj⟩ := hX.2.2 x hx
    let φ : HChartSpace d → HSpace n := fun u => projPt (g u)
    have hφ_smooth : ContDiffOn ℝ ∞ φ U := W863HolomorphicCharts.projected hhol
    have hx_img : x ∈ φ '' U := by rw [himg]; exact ⟨hx, hxV⟩
    obtain ⟨u₀, hu₀, hφu₀⟩ := hx_img
    have hhu₀ : h x = u₀ := by rw [← hφu₀]; exact hhinv u₀ hu₀
    obtain ⟨r₀, c, M, hr₀, hc, hM, hsubU, hquad⟩ :=
      local_chart_quad_bound hhol.1 hu₀ hφ_smooth (hinj u₀ hu₀)
    obtain ⟨rV, hrV, hballV⟩ := Metric.isOpen_iff.mp hV x hxV
    have hh_at : ContinuousWithinAt h (X ∩ V) x := hhcont x ⟨hx, hxV⟩
    obtain ⟨rH, hrH, hballH⟩ := Metric.continuousWithinAt_iff.mp hh_at (r₀ / 2) (by positivity)
    let scale : ℝ := Real.sqrt K + 1
    have hscale : 0 < scale := by positivity
    let δ : ℝ := min (min (rV / scale) (rH / scale)) (c ^ 2 / (16 * K * M))
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun y hy x₁ hx₁ x₂ hx₂ hmin₁ hmin₂ => ?_⟩
    have hyx : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hmin_in_ball : ∀ z ∈ X, IsMinOn (fun w => hnsq (y - w)) X z →
        ∃ u ∈ Metric.ball u₀ (r₀ / 2), φ u = z := by
      intro z hz hminz
      have hle : hnsq (y - z) ≤ hnsq (y - x) := hminz hx
      have hnyx : hnsq (y - x) ≤ K * ‖y - x‖ ^ 2 := hnsq_le_mul_norm_sq (y - x)
      have hnyz : ‖y - z‖ ^ 2 ≤ K * ‖y - x‖ ^ 2 := le_trans (norm_sq_le_hnsq (y - z)) (le_trans hle hnyx)
      have hnyz_lt : ‖y - z‖ < Real.sqrt K * δ := by
        have hsq : ‖y - z‖ ^ 2 < (Real.sqrt K * δ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hK_pos.le]
          have hxy2 : ‖y - x‖ ^ 2 < δ ^ 2 := by nlinarith [norm_nonneg (y - x), hyx]
          nlinarith [hK_pos, hnyz, hxy2]
        have hrhs : 0 ≤ Real.sqrt K * δ := by positivity
        nlinarith [norm_nonneg (y - z), hrhs, hsq]
      have hzx : dist z x < scale * δ := by
        rw [dist_eq_norm]
        have htri : ‖z - x‖ ≤ ‖y - z‖ + ‖y - x‖ := by
          have : z - x = (y - x) - (y - z) := by abel
          rw [this]
          linarith [norm_sub_le (y - x) (y - z)]
        dsimp only [scale]; linarith
      have hzV : z ∈ V := by
        apply hballV
        rw [Metric.mem_ball]
        have h1 : δ ≤ rV / scale := le_trans (min_le_left _ _) (min_le_left _ _)
        have h2 : scale * δ ≤ rV := (le_div_iff₀' hscale).mp h1
        linarith
      have hhz : dist (h z) u₀ < r₀ / 2 := by
        rw [← hhu₀]
        apply hballH ⟨hz, hzV⟩
        have h1 : δ ≤ rH / scale := le_trans (min_le_left _ _) (min_le_right _ _)
        have h2 : scale * δ ≤ rH := (le_div_iff₀' hscale).mp h1
        linarith
      have hz_img : z ∈ φ '' U := by rw [himg]; exact ⟨hz, hzV⟩
      obtain ⟨u, huU, hφu⟩ := hz_img
      have hhu : h z = u := by rw [← hφu]; exact hhinv u huU
      exact ⟨u, by rwa [← hhu], hφu⟩
    obtain ⟨u₁, hu₁, hφu₁⟩ := hmin_in_ball x₁ hx₁ hmin₁
    obtain ⟨u₂, hu₂, hφu₂⟩ := hmin_in_ball x₂ hx₂ hmin₂
    have hu₁_cb : u₁ ∈ Metric.closedBall u₀ r₀ :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu₁)
    have hu₂_cb : u₂ ∈ Metric.closedBall u₀ r₀ :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu₂)
    have hu₁U : u₁ ∈ U := hsubU hu₁_cb
    have hdiff₁ : HasFDerivAt φ (fderiv ℝ φ u₁) u₁ :=
      (((hφ_smooth u₁ hu₁U).contDiffAt (hhol.1.mem_nhds hu₁U)).differentiableAt (by simp)).hasFDerivAt
    have hderiv0 : HasDerivAt (fun s : ℝ => hnsq (y - φ (u₁ + s • (u₂ - u₁))))
        (-2 * hip (y - φ u₁) (fderiv ℝ φ u₁ (u₂ - u₁))) 0 :=
      hasDerivAt_hnsq_sub hdiff₁ y
    have hlocmin : IsLocalMin (fun s : ℝ => hnsq (y - φ (u₁ + s • (u₂ - u₁)))) 0 := by
      have hcont_line : ContinuousAt (fun s : ℝ => u₁ + s • (u₂ - u₁)) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), u₁ + s • (u₂ - u₁) ∈ U :=
        hcont_line.preimage_mem_nhds (by simpa using hhol.1.mem_nhds hu₁U)
      filter_upwards [hev] with s hs
      have hmemX : φ (u₁ + s • (u₂ - u₁)) ∈ X := (hhol.2.2 _ hs).2
      simpa [hφu₁] using hmin₁ hmemX
    have horth : hip (y - φ u₁) (fderiv ℝ φ u₁ (u₂ - u₁)) = 0 := by
      have h0 := hlocmin.hasDerivAt_eq_zero hderiv0
      linarith
    obtain ⟨hrem, hlow⟩ := hquad u₁ hu₁_cb u₂ hu₂_cb
    set R := φ u₂ - φ u₁ - fderiv ℝ φ u₁ (u₂ - u₁)
    have hsplit : φ u₂ - φ u₁ = fderiv ℝ φ u₁ (u₂ - u₁) + R := by dsimp [R]; abel
    have hhip_eq : hip (y - φ u₁) (φ u₂ - φ u₁) = hip (y - φ u₁) R := by
      rw [hsplit, hip_add_right, horth, zero_add]
    have hcs : |hip (y - φ u₁) R| ≤ Real.sqrt (hnsq (y - φ u₁)) * Real.sqrt (hnsq R) :=
      cauchy_schwarz_hnsq _ _
    have hny1 : Real.sqrt (hnsq (y - φ u₁)) ≤ Real.sqrt K * δ := by
      have h1 : hnsq (y - φ u₁) ≤ K * δ ^ 2 := by
        rw [hφu₁]
        have hsq : ‖y - x‖ ^ 2 ≤ δ ^ 2 := by nlinarith [norm_nonneg (y - x), hyx]
        calc hnsq (y - x₁) ≤ hnsq (y - x) := hmin₁ hx
          _ ≤ K * ‖y - x‖ ^ 2 := hnsq_le_mul_norm_sq (y - x)
          _ ≤ K * δ ^ 2 := mul_le_mul_of_nonneg_left hsq hK_pos.le
      calc Real.sqrt (hnsq (y - φ u₁)) ≤ Real.sqrt (K * δ ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt K * δ := by rw [Real.sqrt_mul hK_pos.le, Real.sqrt_sq hδ.le]
    have hnR : Real.sqrt (hnsq R) ≤ Real.sqrt K * (M * ‖u₂ - u₁‖ ^ 2) := by
      have h1 : hnsq R ≤ K * (M * ‖u₂ - u₁‖ ^ 2) ^ 2 := by
        have h3 : ‖R‖ ^ 2 ≤ (M * ‖u₂ - u₁‖ ^ 2) ^ 2 := by nlinarith [norm_nonneg R, hrem]
        calc hnsq R ≤ K * ‖R‖ ^ 2 := hnsq_le_mul_norm_sq R
          _ ≤ K * (M * ‖u₂ - u₁‖ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h3 hK_pos.le
      calc Real.sqrt (hnsq R) ≤ Real.sqrt (K * (M * ‖u₂ - u₁‖ ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt K * (M * ‖u₂ - u₁‖ ^ 2) := by
            rw [Real.sqrt_mul hK_pos.le, Real.sqrt_sq (by positivity)]
    have hhip_le : hip (y - φ u₁) R ≤ K * M * δ * ‖u₂ - u₁‖ ^ 2 := by
      have h1 : hip (y - φ u₁) R ≤ |hip (y - φ u₁) R| := le_abs_self _
      have h2 : Real.sqrt (hnsq (y - φ u₁)) * Real.sqrt (hnsq R) ≤
          (Real.sqrt K * δ) * (Real.sqrt K * (M * ‖u₂ - u₁‖ ^ 2)) :=
        mul_le_mul hny1 hnR (Real.sqrt_nonneg _) (by positivity)
      have h3 : (Real.sqrt K * δ) * (Real.sqrt K * (M * ‖u₂ - u₁‖ ^ 2)) =
          K * M * δ * ‖u₂ - u₁‖ ^ 2 := by
        have : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK_pos.le
        calc (Real.sqrt K * δ) * (Real.sqrt K * (M * ‖u₂ - u₁‖ ^ 2))
            = (Real.sqrt K * Real.sqrt K) * M * δ * ‖u₂ - u₁‖ ^ 2 := by ring
          _ = K * M * δ * ‖u₂ - u₁‖ ^ 2 := by rw [this]
      linarith
    have hdiff_sq : (c ^ 2 / 4) * ‖u₂ - u₁‖ ^ 2 ≤ hnsq (φ u₂ - φ u₁) := by
      have h1 := norm_sq_le_hnsq (φ u₂ - φ u₁)
      have hnn : 0 ≤ (c / 2) * ‖u₂ - u₁‖ := by positivity
      have h2 : ((c / 2) * ‖u₂ - u₁‖) ^ 2 ≤ ‖φ u₂ - φ u₁‖ ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self hnn hlow
      have h3 : ((c / 2) * ‖u₂ - u₁‖) ^ 2 = (c ^ 2 / 4) * ‖u₂ - u₁‖ ^ 2 := by ring
      linarith only [h1, h2, h3]
    have hexpand : hnsq (y - φ u₂) =
        hnsq (y - φ u₁) - 2 * hip (y - φ u₁) (φ u₂ - φ u₁) + hnsq (φ u₂ - φ u₁) := by
      have : y - φ u₂ = (y - φ u₁) - (φ u₂ - φ u₁) := by abel
      rw [this, hnsq_sub]
    have hle21 : hnsq (y - φ u₂) ≤ hnsq (y - φ u₁) := by rw [hφu₁, hφu₂]; exact hmin₂ hx₁
    have hδ_le : δ ≤ c ^ 2 / (16 * K * M) := min_le_right _ _
    have hKMδ : 2 * K * M * δ ≤ c ^ 2 / 8 := by
      have := mul_le_mul_of_nonneg_left hδ_le (show 0 ≤ 2 * K * M by positivity)
      calc 2 * K * M * δ ≤ 2 * K * M * (c ^ 2 / (16 * K * M)) := this
        _ = c ^ 2 / 8 := by field_simp; ring
    have hnorm0 : ‖u₂ - u₁‖ = 0 := by
      by_contra hne0
      have hpos_sq : 0 < ‖u₂ - u₁‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0))
      have hcoeff : 0 < c ^ 2 / 4 - 2 * K * M * δ := by linarith only [sq_pos_of_pos hc, hKMδ]
      have hprod : 0 < (c ^ 2 / 4 - 2 * K * M * δ) * ‖u₂ - u₁‖ ^ 2 := mul_pos hcoeff hpos_sq
      have hgap : (c ^ 2 / 4 - 2 * K * M * δ) * ‖u₂ - u₁‖ ^ 2 ≤
          hnsq (φ u₂ - φ u₁) - 2 * hip (y - φ u₁) R := by
        have hlin : (c ^ 2 / 4 - 2 * K * M * δ) * ‖u₂ - u₁‖ ^ 2 =
            (c ^ 2 / 4) * ‖u₂ - u₁‖ ^ 2 - 2 * (K * M * δ * ‖u₂ - u₁‖ ^ 2) := by ring
        linarith only [hlin, hdiff_sq, hhip_le]
      linarith only [hexpand, hhip_eq, hle21, hprod, hgap]
    have hu_eq : u₂ = u₁ := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    rw [← hφu₁, ← hφu₂, hu_eq]
  have hcov_fn : ∀ x : X, ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Metric.ball x.1 δ, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
        IsMinOn (fun z => hnsq (y - z)) X x₁ →
        IsMinOn (fun z => hnsq (y - z)) X x₂ → x₁ = x₂ := fun x => hloc x.1 x.2
  choose rad hrad_pos hrad_uniq using hcov_fn
  obtain ⟨F, hFcov⟩ := hX_comp.elim_finite_subcover
    (fun x : X => Metric.ball x.1 (rad x / 2)) (fun _ => Metric.isOpen_ball)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hrad_pos ⟨z, hz⟩))⟩)
  have hFne : F.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hX_ne
    obtain ⟨x, hxF, _⟩ := Set.mem_iUnion₂.mp (hFcov hx₀)
    exact ⟨x, hxF⟩
  let ρ : ℝ := F.inf' hFne (fun x => rad x / 2)
  have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hFne).mpr fun x _ => by have := hrad_pos x; positivity
  let W : Set (HSpace n) := {y | ∃ x ∈ X, dist y x < ρ}
  have hex_min : ∀ y : HSpace n, ∃ x ∈ X, IsMinOn (fun z => hnsq (y - z)) X x := fun y =>
    hX_comp.exists_isMinOn hX_ne ((continuous_hnsq.comp (continuous_const.sub continuous_id)).continuousOn)
  have huniq : ∀ y ∈ W, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      IsMinOn (fun z => hnsq (y - z)) X x₁ →
      IsMinOn (fun z => hnsq (y - z)) X x₂ → x₁ = x₂ := by
    rintro y ⟨x, hxX, hdyx⟩ x₁ hx₁ x₂ hx₂ hm₁ hm₂
    obtain ⟨xk, hxkF, hxxk⟩ := Set.mem_iUnion₂.mp (hFcov hxX)
    have hρle : ρ ≤ rad xk / 2 := Finset.inf'_le (fun x => rad x / 2) hxkF
    have hyxk : y ∈ Metric.ball xk.1 (rad xk) := by
      rw [Metric.mem_ball] at hxxk ⊢
      calc dist y xk.1 ≤ dist y x + dist x xk.1 := dist_triangle y x xk.1
        _ < ρ + rad xk / 2 := add_lt_add hdyx hxxk
        _ ≤ rad xk := by linarith
    exact hrad_uniq xk y hyxk x₁ hx₁ x₂ hx₂ hm₁ hm₂
  let ret : HSpace n → HSpace n := fun y => Classical.choose (hex_min y)
  have hret_mem : ∀ y, ret y ∈ X := fun y => (Classical.choose_spec (hex_min y)).1
  have hret_min : ∀ y, IsMinOn (fun z => hnsq (y - z)) X (ret y) := fun y =>
    (Classical.choose_spec (hex_min y)).2
  have hret_self : ∀ x ∈ X, ret x = x := by
    intro x hx
    have hxW : x ∈ W := ⟨x, hx, by simpa using hρ_pos⟩
    have hminx : IsMinOn (fun z => hnsq (x - z)) X x := by
      intro z _
      change hnsq (x - x) ≤ hnsq (x - z)
      rw [sub_self]
      have h0 : hnsq (0 : HSpace n) = 0 := by simp [hnsq, hip]
      rw [h0]
      exact hnsq_nonneg _
    exact huniq x hxW (ret x) (hret_mem x) x hx (hret_min x) hminx
  have hret_cont : ContinuousOn ret W := by
    intro y hyW
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hseq : ∀ k : ℕ, ∃ yk ∈ W, dist yk y < (1 : ℝ) / ((k : ℝ) + 1) ∧ ε ≤ dist (ret yk) (ret y) := fun k =>
      hnot ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
    choose seq hseqW hseq_dist hseq_far using hseq
    have hseq_tend : Tendsto seq atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun k hk => ?_⟩
      have hk1 : (1 : ℝ) / δ < (k : ℝ) + 1 := by
        have : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
        linarith
      have hlt : (1 : ℝ) / ((k : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hδ).mp hk1
        linarith
      exact lt_trans (hseq_dist k) hlt
    obtain ⟨x', hx'X, φ, hφ_mono, hφ_tend⟩ := hX_comp.tendsto_subseq (fun k => hret_mem (seq k))
    have hseqφ_tend : Tendsto (fun k => seq (φ k)) atTop (𝓝 y) := hseq_tend.comp hφ_mono.tendsto_atTop
    have hretφ_tend : Tendsto (fun k => ret (seq (φ k))) atTop (𝓝 x') := hφ_tend
    have hmin_x' : IsMinOn (fun z => hnsq (y - z)) X x' := by
      intro z hz
      have h1 : Tendsto (fun k => hnsq (seq (φ k) - ret (seq (φ k)))) atTop (𝓝 (hnsq (y - x'))) :=
        (continuous_hnsq.tendsto (y - x')).comp (hseqφ_tend.sub hretφ_tend)
      have h2 : Tendsto (fun k => hnsq (seq (φ k) - z)) atTop (𝓝 (hnsq (y - z))) :=
        (continuous_hnsq.tendsto (y - z)).comp (hseqφ_tend.sub tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => hret_min (seq (φ k)) hz)
    have hxeq : x' = ret y := huniq y hyW x' hx'X (ret y) (hret_mem y) hmin_x' (hret_min y)
    have hfar_tend : Tendsto (fun k => dist (ret (seq (φ k))) (ret y)) atTop (𝓝 (dist x' (ret y))) :=
      (continuous_id.dist continuous_const).tendsto x' |>.comp hretφ_tend
    have hge : ε ≤ dist x' (ret y) :=
      ge_of_tendsto hfar_tend (Eventually.of_forall fun k => hseq_far (φ k))
    rw [hxeq, dist_self] at hge
    linarith
  exact ⟨ρ, ret, hρ_pos, hret_mem, hret_min, hret_self, hret_cont⟩

end TubularRetraction

section BarycentricSubdivision

private lemma stdSimplex_map_val_apply {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (x : ↥(_root_.stdSimplex ℝ X)) (l : Y) :
    (_root_.stdSimplex.map f x).val l = ∑ j : X, if f j = l then x.val j else 0 := by
  change (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm x.val)) l = _
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Finsupp.single_apply]

private lemma skip_val {m : ℕ} (a : Fin (m + 1)) (u : Fin m) :
    (a.succAbove u).val = if u.val < a.val then u.val else u.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split <;> rfl

/-- Standard vertices of `BarySimplex k`. -/
private def idVerts (k : ℕ) : Fin (k + 1) → BarySimplex k :=
  fun i => ⟨Pi.single i (1 : ℝ),
    ⟨fun j => by by_cases h : j = i <;> simp [h],
     by simp [Pi.single_apply]⟩⟩

/-- Affine map determined by a tuple of vertices in `BarySimplex d`. -/
private def affFun {k d : ℕ} (v : Fin (k + 1) → BarySimplex d) (t : BarySimplex k) :
    BarySimplex d :=
  ⟨fun j => ∑ i : Fin (k + 1), t.val i * (v i).val j,
    ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 i) ((v i).property.1 j),
     by
       rw [Finset.sum_comm]
       have h1 : ∀ i : Fin (k + 1), (∑ j : Fin (d + 1), t.val i * (v i).val j) = t.val i := fun i => by
         rw [← Finset.mul_sum, (v i).property.2, mul_one]
       simp_rw [h1]
       exact t.property.2⟩⟩

private def affSimp {k d : ℕ} (v : Fin (k + 1) → BarySimplex d) : Simplex k (BarySimplex d) :=
  ⟨affFun v, Continuous.subtype_mk
    (continuous_pi fun _j => continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const) _⟩

private lemma affFun_idVerts {k : ℕ} (t : BarySimplex k) : affFun (idVerts k) t = t := by
  apply Subtype.ext; funext j
  change (∑ i : Fin (k + 1), t.val i * Pi.single (M := fun _ : Fin (k + 1) => ℝ) i (1 : ℝ) j) = t.val j
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_same]
  · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma affSimp_idVerts (k : ℕ) : affSimp (idVerts k) = ContinuousMap.id _ := by
  ext t j; exact congrArg (fun x : BarySimplex k => x.val j) (affFun_idVerts t)

private lemma affFun_vertex {k d : ℕ} (v : Fin (k + 1) → BarySimplex d) (i : Fin (k + 1)) :
    affFun v (idVerts k i) = v i := by
  apply Subtype.ext; funext j
  change (∑ r : Fin (k + 1), Pi.single (M := fun _ : Fin (k + 1) => ℝ) i (1 : ℝ) r * (v r).val j) = (v i).val j
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro r _ hri; simp [Pi.single_eq_of_ne hri]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma simplexFace_affSimp {k d : ℕ} (v : Fin (k + 2) → BarySimplex d) (a : Fin (k + 2)) :
    simplexFace (affSimp v) a = affSimp (v ∘ a.succAbove) := by
  ext t j
  change (∑ l : Fin (k + 2), (_root_.stdSimplex.map a.succAbove t).val l * (v l).val j) =
    ∑ r : Fin (k + 1), t.val r * (v (a.succAbove r)).val j
  simp_rw [stdSimplex_map_val_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (a.succAbove r)]
  · simp
  · intro l _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- An affine map between standard simplices commutes with finite convex combinations. -/
private def IsAffSimpMap {d₁ d₂ : ℕ} (φ : BarySimplex d₁ → BarySimplex d₂) : Prop :=
  ∀ {k : ℕ} (v : Fin (k + 1) → BarySimplex d₁) (t : BarySimplex k),
    φ (affFun v t) = affFun (φ ∘ v) t

private lemma isAffSimpMap_affFun {k d : ℕ} (u : Fin (k + 1) → BarySimplex d) :
    IsAffSimpMap (affFun u) := by
  intro m v t
  apply Subtype.ext; funext j
  change (∑ r : Fin (k + 1), (∑ i : Fin (m + 1), t.val i * (v i).val r) * (u r).val j) =
    ∑ i : Fin (m + 1), t.val i * (∑ r : Fin (k + 1), (v i).val r * (u r).val j)
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma isAffSimpMap_stdSimplexMap {d₁ d₂ : ℕ} (f : Fin (d₁ + 1) → Fin (d₂ + 1)) :
    IsAffSimpMap (_root_.stdSimplex.map f) := by
  intro k v t
  apply Subtype.ext; funext j
  rw [stdSimplex_map_val_apply]
  trans (∑ l : Fin (d₁ + 1), ∑ i : Fin (k + 1), t.val i * (if f l = j then (v i).val l else 0))
  · refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : f l = j
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Function.comp_apply]
    rw [← Finset.mul_sum, stdSimplex_map_val_apply]
    refine congrArg (t.val i * ·) (Finset.sum_congr rfl fun l _ => by split_ifs <;> rfl)

/-- Barycenter of a vertex tuple in `BarySimplex d`. -/
private def bary {k d : ℕ} (v : Fin (k + 1) → BarySimplex d) : BarySimplex d :=
  affFun v ⟨fun _ => (1 : ℝ) / (k + 1 : ℝ),
    ⟨fun _ => by positivity,
     by
       rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
       have hpos : (k + 1 : ℝ) ≠ 0 := by positivity
       push_cast; field_simp⟩⟩

private lemma isAffSimpMap_bary {d₁ d₂ : ℕ} {φ : BarySimplex d₁ → BarySimplex d₂}
    (hφ : IsAffSimpMap φ) {k : ℕ} (v : Fin (k + 1) → BarySimplex d₁) :
    φ (bary v) = bary (φ ∘ v) :=
  hφ v _

/-- Formal affine chains in `BarySimplex d`. -/
private abbrev AffChain (k d : ℕ) := (Fin (k + 1) → BarySimplex d) →₀ ℚ

private def affBoundary (k d : ℕ) : AffChain (k + 1) d →ₗ[ℚ] AffChain k d :=
  Finsupp.linearCombination ℚ fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)

private def affAug (d : ℕ) : AffChain 0 d →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun _ => (1 : ℚ)

private def affCone {d : ℕ} (p : BarySimplex d) (k : ℕ) : AffChain k d →ₗ[ℚ] AffChain (k + 1) d :=
  Finsupp.linearCombination ℚ fun v => Finsupp.single (Fin.cons p v) 1

private def affMap {k d₁ d₂ : ℕ} (φ : BarySimplex d₁ → BarySimplex d₂) :
    AffChain k d₁ →ₗ[ℚ] AffChain k d₂ :=
  Finsupp.lmapDomain ℚ ℚ fun v => φ ∘ v

private def realize (k d : ℕ) : AffChain k d →ₗ[ℚ] Chain k (BarySimplex d) :=
  Finsupp.lmapDomain ℚ ℚ affSimp

private def mapChain {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.lmapDomain ℚ ℚ fun s => f.comp s

private lemma mapChain_comp {k : ℕ} {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (g : C(F, G)) (f : C(E, F)) (c : Chain k E) :
    mapChain g (mapChain f c) = mapChain (g.comp f) c := by
  simp only [mapChain, Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  rfl

private lemma mapChain_id {k : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain k E) :
    mapChain (ContinuousMap.id E) c = c := by
  simp only [mapChain, Finsupp.lmapDomain_apply]
  have hfn : (fun s : Simplex k E => (ContinuousMap.id E).comp s) = id := by
    funext s; ext t; rfl
  rw [hfn, Finsupp.mapDomain_id]

private lemma mapChain_boundary {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) (c : Chain (k + 1) E) :
    boundary k (mapChain f c) = mapChain f (boundary k c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun s q => ?_)
  have hsing : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    ext r; by_cases h : r = s <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul]
  congr 1
  simp only [mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, boundary,
    Finsupp.linearCombination_single, one_smul, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

private lemma mapChain_chainIn {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set F} (f : C(E, F)) (hf : ∀ x, f x ∈ X) (c : Chain k E) :
    ChainIn X (mapChain f c) := by
  have hc : c = ∑ s ∈ c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
  intro τ hτ
  by_contra hnot
  apply hτ
  rw [hc, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hne : f.comp s ≠ τ := fun heq => hnot fun w => by rw [← heq]; exact hf _
  rw [Finsupp.single_eq_of_ne hne.symm]

private lemma realize_affBoundary (k d : ℕ) (c : AffChain (k + 1) d) :
    realize k d (affBoundary k d c) = boundary k (realize (k + 1) d c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul]
  congr 1
  simp only [realize, affBoundary, boundary, Finsupp.lmapDomain_apply,
    Finsupp.linearCombination_single, one_smul, Finsupp.mapDomain_single,
    Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [simplexFace_affSimp]

private lemma realize_affMap {k d₁ d₂ : ℕ} (φ : C(BarySimplex d₁, BarySimplex d₂))
    (hφ : IsAffSimpMap φ) (c : AffChain k d₁) :
    realize k d₂ (affMap φ c) = mapChain φ (realize k d₁ c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  simp only [realize, affMap, mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 1
  ext t j
  exact congrArg (fun x : BarySimplex d₂ => x.val j) (hφ v t).symm

private lemma affMap_affBoundary {k d₁ d₂ : ℕ} (φ : BarySimplex d₁ → BarySimplex d₂)
    (c : AffChain (k + 1) d₁) :
    affMap φ (affBoundary k d₁ c) = affBoundary k d₂ (affMap φ c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul]
  congr 1
  simp only [affMap, affBoundary, Finsupp.lmapDomain_apply, Finsupp.linearCombination_single,
    one_smul, Finsupp.mapDomain_single, Finsupp.mapDomain_finsetSum]
  rfl

private lemma affMap_affCone {k d₁ d₂ : ℕ} (φ : BarySimplex d₁ → BarySimplex d₂)
    (p : BarySimplex d₁) (c : AffChain k d₁) :
    affMap φ (affCone p k c) = affCone (φ p) k (affMap φ c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul]
  congr 1
  simp only [affMap, affCone, Finsupp.lmapDomain_apply, Finsupp.linearCombination_single,
    one_smul, Finsupp.mapDomain_single]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp

private lemma affAug_affBoundary (d : ℕ) (c : AffChain 1 d) :
    affAug d (affBoundary 0 d c) = 0 := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul]
  simp only [affBoundary, affAug, Finsupp.linearCombination_single, one_smul, map_sum]
  rw [Fin.sum_univ_two]
  simp

private lemma affBoundary_affBoundary (k d : ℕ) (c : AffChain (k + 2) d) :
    affBoundary k d (affBoundary (k + 1) d c) = 0 := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul]
  suffices h0 : affBoundary k d (affBoundary (k + 1) d (Finsupp.single v 1)) = 0 by
    rw [h0, smul_zero]
  have hstep1 : affBoundary (k + 1) d (Finsupp.single v 1) =
      ∑ i : Fin (k + 3), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
    simp only [affBoundary, Finsupp.linearCombination_single, one_smul]
  rw [hstep1, map_sum]
  have hterm : ∀ i : Fin (k + 3),
      affBoundary k d (Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)) =
      ∑ j : Fin (k + 2), Finsupp.single (v ∘ i.succAbove ∘ j.succAbove) ((-1 : ℚ) ^ (i.val + j.val)) := by
    intro i
    simp only [affBoundary, Finsupp.linearCombination_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, ← pow_add]
    rfl
  simp_rw [hterm]
  let f (i : Fin (k + 3)) (j : Fin (k + 2)) : AffChain k d :=
    Finsupp.single (v ∘ i.succAbove ∘ j.succAbove) ((-1 : ℚ) ^ (i.val + j.val))
  have hsplit : (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), f i j) =
      (∑ i : Fin (k + 3), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => j.val < i.val), f i j) +
      (∑ i : Fin (k + 3), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.val ≤ j.val), f i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : ∀ j : Fin (k + 2),
        f i j = (if j.val < i.val then f i j else 0) + (if i.val ≤ j.val then f i j else 0) := fun j => by
      by_cases h : j.val < i.val
      · have h2 : ¬ i.val ≤ j.val := by omega
        simp [h, h2]
      · have h2 : i.val ≤ j.val := by omega
        simp [h, h2]
    conv_lhs => arg 2; ext j; rw [hd j]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  change (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), f i j) = 0
  rw [hsplit]
  suffices hneg : (∑ i : Fin (k + 3), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => j.val < i.val), f i j) =
      - ∑ i : Fin (k + 3), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.val ≤ j.val), f i j by
    rw [hneg, neg_add_cancel]
  simp_rw [← Finset.sum_neg_distrib]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun a ha => ⟨⟨a.2.val, by omega⟩,
      ⟨a.1.val - 1, by have := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2; omega⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ ha
    have hji : j.val < i.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
    omega
  · rintro ⟨i₁, j₁⟩ ha₁ ⟨i₂, j₂⟩ ha₂ heq
    have h1 : j₁.val < i₁.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha₁).2).2
    have h2 : j₂.val < i₂.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha₂).2).2
    have hj_eq : j₁.val = j₂.val := congrArg (fun p => p.1.val) heq
    have hi_eq : i₁.val - 1 = i₂.val - 1 := congrArg (fun p => p.2.val) heq
    have hi : i₁ = i₂ := Fin.ext (by omega)
    have hj : j₁ = j₂ := Fin.ext hj_eq
    subst hi; subst hj; rfl
  · rintro ⟨i', j'⟩ hmem
    have hij : i'.val ≤ j'.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
    refine ⟨⟨⟨j'.val + 1, by omega⟩, ⟨i'.val, by omega⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]; omega
    · ext <;> simp
  · rintro ⟨i, j⟩ ha
    have hji : j.val < i.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
    dsimp only [f]
    rw [← Finsupp.single_neg]
    have hcomp : (v ∘ i.succAbove ∘ j.succAbove) =
        (v ∘ (⟨j.val, by omega⟩ : Fin (k + 3)).succAbove ∘ (⟨i.val - 1, by omega⟩ : Fin (k + 2)).succAbove) := by
      congr 1
      funext u
      apply Fin.ext
      simp only [Function.comp_apply, skip_val]
      split_ifs <;> omega
    rw [hcomp]
    congr 1
    have hexp : i.val + j.val = (j.val + (i.val - 1)) + 1 := by omega
    rw [hexp, pow_succ]
    ring

private lemma affBoundary_affCone_zero {d : ℕ} (p : BarySimplex d) (c : AffChain 0 d) :
    affBoundary 0 d (affCone p 0 c) = c - affAug d c • Finsupp.single (fun _ : Fin 1 => p) 1 := by
  refine Finsupp.induction_linear c (by simp)
    (fun a b ha hb => by simp only [map_add, ha, hb, add_smul]; abel) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, smul_assoc]
  rw [← smul_sub]
  congr 1
  simp only [affCone, affBoundary, affAug, Finsupp.linearCombination_single, one_smul]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have h0 : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by
    funext u; fin_cases u; rfl
  have h1 : Fin.cons p v ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 => p := by
    funext u; fin_cases u; rfl
  rw [h0, h1, Finsupp.single_neg, sub_eq_add_neg]

private lemma affBoundary_affCone_succ {d : ℕ} (p : BarySimplex d) (k : ℕ) (c : AffChain (k + 1) d) :
    affBoundary (k + 1) d (affCone p (k + 1) c) = c - affCone p k (affBoundary k d c) := by
  refine Finsupp.induction_linear c (by simp)
    (fun a b ha hb => by simp only [map_add, ha, hb]; abel) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
  congr 1
  have hL : affBoundary (k + 1) d (affCone p (k + 1) (Finsupp.single v 1)) =
      ∑ i : Fin (k + 3), Finsupp.single (Fin.cons p v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
    simp only [affCone, affBoundary, Finsupp.linearCombination_single, one_smul]
  have hR : affCone p k (affBoundary k d (Finsupp.single v 1)) =
      ∑ x : Fin (k + 2), affCone p k (Finsupp.single (v ∘ x.succAbove) ((-1 : ℚ) ^ x.val)) := by
    simp only [affBoundary, Finsupp.linearCombination_single, one_smul, map_sum]
  rw [hL, hR, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero]
  have h0 : Fin.cons p v ∘ (0 : Fin (k + 3)).succAbove = v := by
    funext u
    have : (0 : Fin (k + 3)).succAbove u = u.succ := by apply Fin.ext; simp
    rw [Function.comp_apply, this, Fin.cons_succ]
  rw [h0]
  have hrest : (∑ x : Fin (k + 2),
      Finsupp.single (Fin.cons p v ∘ x.succ.succAbove) ((-1 : ℚ) ^ (x.val + 1))) =
      - ∑ x : Fin (k + 2), affCone p k (Finsupp.single (v ∘ x.succAbove) ((-1 : ℚ) ^ x.val)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [affCone, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one,
      ← Finsupp.single_neg, pow_succ]
    have hx : Fin.cons p v ∘ x.succ.succAbove = Fin.cons p (v ∘ x.succAbove) := by
      funext u
      refine Fin.cases ?_ ?_ u
      · have h0' : x.succ.succAbove 0 = 0 := by apply Fin.ext; simp
        rw [Function.comp_apply, h0', Fin.cons_zero, Fin.cons_zero]
      · intro r
        have hr' : x.succ.succAbove r.succ = (x.succAbove r).succ := by
          apply Fin.ext; simp only [skip_val, Fin.val_succ]; split_ifs <;> omega
        rw [Function.comp_apply, hr', Fin.cons_succ, Fin.cons_succ, Function.comp_apply]
    rw [hx]
    congr 1; ring
  rw [hrest, sub_eq_add_neg]

/-- Affine barycentric subdivision `affSd k d`. -/
private def affSd : (k d : ℕ) → AffChain k d →ₗ[ℚ] AffChain k d
  | 0, _ => LinearMap.id
  | k + 1, d => Finsupp.linearCombination ℚ fun v =>
      affCone (bary v) k (affSd k d (affBoundary k d (Finsupp.single v 1)))

private lemma affSd_succ_single (k d : ℕ) (v : Fin (k + 2) → BarySimplex d) :
    affSd (k + 1) d (Finsupp.single v 1) =
      affCone (bary v) k (affSd k d (affBoundary k d (Finsupp.single v 1))) := by
  simp only [affSd, Finsupp.linearCombination_single, one_smul]

private lemma affMap_affSd {k d₁ d₂ : ℕ} {φ : BarySimplex d₁ → BarySimplex d₂}
    (hφ : IsAffSimpMap φ) (c : AffChain k d₁) :
    affMap φ (affSd k d₁ c) = affSd k d₂ (affMap φ c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
    have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      ext r; by_cases h : r = v <;> simp [h]
    rw [hsing, map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hmap1 : affMap φ (Finsupp.single v (1 : ℚ)) = Finsupp.single (φ ∘ v) 1 := by
      simp only [affMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hmap1, affSd_succ_single, affSd_succ_single, affMap_affCone, isAffSimpMap_bary hφ v, ih,
      affMap_affBoundary, hmap1]

private lemma affBoundary_affSd (k d : ℕ) (c : AffChain (k + 1) d) :
    affBoundary k d (affSd (k + 1) d c) = affSd k d (affBoundary k d c) := by
  induction k with
  | zero =>
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
    have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      ext r; by_cases h : r = v <;> simp [h]
    rw [hsing, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [affSd_succ_single]
    simp only [affSd, LinearMap.id_apply]
    rw [affBoundary_affCone_zero, affAug_affBoundary, zero_smul, sub_zero]
  | succ k ih =>
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
    have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      ext r; by_cases h : r = v <;> simp [h]
    rw [hsing, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [affSd_succ_single, affBoundary_affCone_succ, ih, affBoundary_affBoundary, map_zero, map_zero,
      sub_zero]

/-- Affine chain homotopy `affHom k d` between `id` and `affSd k d`. -/
private def affHom : (k d : ℕ) → AffChain k d →ₗ[ℚ] AffChain (k + 1) d
  | 0, _ => 0
  | k + 1, d => Finsupp.linearCombination ℚ fun v =>
      affCone (bary v) (k + 1)
        (Finsupp.single v 1 - affSd (k + 1) d (Finsupp.single v 1) -
          affHom k d (affBoundary k d (Finsupp.single v 1)))

private lemma affHom_succ_single (k d : ℕ) (v : Fin (k + 2) → BarySimplex d) :
    affHom (k + 1) d (Finsupp.single v 1) =
      affCone (bary v) (k + 1)
        (Finsupp.single v 1 - affSd (k + 1) d (Finsupp.single v 1) -
          affHom k d (affBoundary k d (Finsupp.single v 1))) := by
  simp only [affHom, Finsupp.linearCombination_single, one_smul]

private lemma affMap_affHom {k d₁ d₂ : ℕ} {φ : BarySimplex d₁ → BarySimplex d₂}
    (hφ : IsAffSimpMap φ) (c : AffChain k d₁) :
    affMap φ (affHom k d₁ c) = affHom k d₂ (affMap φ c) := by
  induction k with
  | zero => simp [affHom]
  | succ k ih =>
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
    have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      ext r; by_cases h : r = v <;> simp [h]
    rw [hsing, map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hmap1 : affMap φ (Finsupp.single v (1 : ℚ)) = Finsupp.single (φ ∘ v) 1 := by
      simp only [affMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hmap1, affHom_succ_single, affHom_succ_single, affMap_affCone, isAffSimpMap_bary hφ v]
    congr 1
    rw [map_sub, map_sub, hmap1, affMap_affSd hφ, hmap1, ih, affMap_affBoundary, hmap1]

private lemma affBoundary_affHom (k d : ℕ) (c : AffChain (k + 1) d) :
    affBoundary (k + 1) d (affHom (k + 1) d c) + affHom k d (affBoundary k d c) =
      c - affSd (k + 1) d c := by
  induction k with
  | zero =>
    refine Finsupp.induction_linear c (by simp)
      (fun a b ha hb => by simp only [map_add]; rw [add_add_add_comm, ha, hb]; abel) (fun v q => ?_)
    have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      ext r; by_cases h : r = v <;> simp [h]
    rw [hsing, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    rw [affHom_succ_single]
    simp only [affHom, LinearMap.zero_apply, sub_zero, add_zero]
    rw [affBoundary_affCone_succ, map_sub, affBoundary_affSd]
    simp [affSd]
  | succ k ih =>
    refine Finsupp.induction_linear c (by simp)
      (fun a b ha hb => by simp only [map_add]; rw [add_add_add_comm, ha, hb]; abel) (fun v q => ?_)
    have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      ext r; by_cases h : r = v <;> simp [h]
    rw [hsing, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    rw [affHom_succ_single, affBoundary_affCone_succ]
    have harg : affBoundary (k + 1) d
        (Finsupp.single v 1 - affSd (k + 1 + 1) d (Finsupp.single v 1) -
          affHom (k + 1) d (affBoundary (k + 1) d (Finsupp.single v 1))) = 0 := by
      rw [map_sub, map_sub, affBoundary_affSd]
      have hih := ih (affBoundary (k + 1) d (Finsupp.single v 1))
      rw [affBoundary_affBoundary, map_zero, add_zero] at hih
      rw [hih]
      abel
    rw [harg, map_zero, sub_zero]
    abel

/-- Mesh contraction of `affSd`: every simplex in the support of `affSd k d (single v 1)`
has all vertices inside the convex hull of `v` and pairwise distances scaled by `k / (k + 1)`. -/
private lemma affFun_dist_le {k d : ℕ} (v : Fin (k + 1) → BarySimplex d) (p : BarySimplex d)
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ i, dist p (v i) ≤ M) (t : BarySimplex k) :
    dist p (affFun v t) ≤ M := by
  rw [Subtype.dist_eq, dist_pi_le_iff hM]
  intro j
  rw [Real.dist_eq]
  have hdiff : p.val j - (affFun v t).val j =
      ∑ i : Fin (k + 1), t.val i * (p.val j - (v i).val j) := by
    have h1 : p.val j = ∑ i : Fin (k + 1), t.val i * p.val j := by
      rw [← Finset.sum_mul, t.property.2, one_mul]
    conv_lhs => rw [h1]
    change (∑ i, t.val i * p.val j) - ∑ i, t.val i * (v i).val j = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), t.val i * (p.val j - (v i).val j)|
      ≤ ∑ i : Fin (k + 1), |t.val i * (p.val j - (v i).val j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (k + 1), t.val i * |p.val j - (v i).val j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (t.property.1 i)]
    _ ≤ ∑ i : Fin (k + 1), t.val i * M := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (t.property.1 i)
        have hdi := hv i
        rw [Subtype.dist_eq, dist_pi_le_iff hM] at hdi
        simpa [Real.dist_eq] using hdi j
    _ = M := by rw [← Finset.sum_mul, t.property.2, one_mul]

private lemma dist_bary_vertex {k d : ℕ} (v : Fin (k + 1) → BarySimplex d) (a : Fin (k + 1))
    {D : ℝ} (hD : 0 ≤ D) (hmesh : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (bary v) (v a) ≤ (k : ℝ) / (k + 1 : ℝ) * D := by
  have hM : 0 ≤ (k : ℝ) / (k + 1 : ℝ) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hM]
  intro j
  rw [Real.dist_eq]
  have hpos : (0 : ℝ) < k + 1 := by positivity
  have hdiff : (bary v).val j - (v a).val j =
      (1 / (k + 1 : ℝ)) * ∑ i ∈ Finset.univ.erase a, ((v i).val j - (v a).val j) := by
    have hsum : (∑ i : Fin (k + 1), ((v i).val j - (v a).val j)) =
        ∑ i ∈ Finset.univ.erase a, ((v i).val j - (v a).val j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, zero_add]
    rw [← hsum]
    change (∑ i : Fin (k + 1), (1 / (k + 1 : ℝ)) * (v i).val j) - (v a).val j = _
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / (k + 1 : ℝ)) * |∑ i ∈ Finset.univ.erase a, ((v i).val j - (v a).val j)|
      ≤ (1 / (k + 1 : ℝ)) * ∑ i ∈ Finset.univ.erase a, |(v i).val j - (v a).val j| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (k + 1 : ℝ)) * ∑ _i ∈ Finset.univ.erase a, D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        have hdi := hmesh i a
        rw [Subtype.dist_eq, dist_pi_le_iff hD] at hdi
        simpa [Real.dist_eq] using hdi j
    _ = (k : ℝ) / (k + 1 : ℝ) * D := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

private lemma affSd_support_mesh (k d : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∀ (v : Fin (k + 1) → BarySimplex d), (∀ i j, dist (v i) (v j) ≤ D) →
    ∀ w ∈ (affSd k d (Finsupp.single v 1)).support,
      (∀ a, ∃ t : BarySimplex k, w a = affFun v t) ∧
      ∀ a b, dist (w a) (w b) ≤ (k : ℝ) / (k + 1 : ℝ) * D := by
  induction k with
  | zero =>
    intro v _hmesh w hw
    have hweq : w = v := by
      simp only [affSd, LinearMap.id_apply, Finsupp.mem_support_iff] at hw
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    rw [hweq]
    refine ⟨fun a => ⟨idVerts 0 a, (affFun_vertex v a).symm⟩, fun a b => ?_⟩
    fin_cases a; fin_cases b; simp
  | succ k ih =>
    intro v hmesh w hw
    -- w is in support of affCone (bary v) k (affSd k d (affBoundary k d (single v 1)))
    have hmem : ∃ i : Fin (k + 2), ∃ w' ∈ (affSd k d (Finsupp.single (v ∘ i.succAbove) 1)).support,
        w = Fin.cons (bary v) w' := by
      by_contra hno
      push Not at hno
      apply Finsupp.mem_support_iff.mp hw
      rw [affSd_succ_single]
      simp only [affBoundary, Finsupp.linearCombination_single, one_smul, map_sum,
        Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hsing : Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) =
          ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) 1 := by
        ext r; by_cases h : r = v ∘ i.succAbove <;> simp [h]
      rw [hsing, map_smul, map_smul, Finsupp.smul_apply]
      set c := affSd k d (Finsupp.single (v ∘ i.succAbove) 1)
      have hc_eq : c = ∑ w' ∈ c.support, Finsupp.single w' (c w') := (Finsupp.sum_single c).symm
      rw [hc_eq, map_sum, Finsupp.finsetSum_apply]
      have hzero : (∑ w' ∈ c.support, (affCone (bary v) k (Finsupp.single w' (c w'))) w) = 0 := by
        refine Finset.sum_eq_zero fun w' hw' => ?_
        have h1 : Finsupp.single w' (c w') = c w' • Finsupp.single w' 1 := by
          ext r; by_cases h : r = w' <;> simp [h]
        rw [h1, map_smul, Finsupp.smul_apply]
        simp only [affCone, Finsupp.linearCombination_single, one_smul]
        rw [Finsupp.single_eq_of_ne (hno i w' hw'), smul_zero]
      rw [hzero, smul_zero]
    obtain ⟨i, w', hw', rfl⟩ := hmem
    obtain ⟨hcvx', hmesh'⟩ := ih (v ∘ i.succAbove) (fun a b => hmesh (i.succAbove a) (i.succAbove b)) w' hw'
    have hcvx : ∀ a : Fin (k + 2), ∃ t : BarySimplex (k + 1),
        (Fin.cons (bary v) w' : Fin (k + 2) → BarySimplex d) a = affFun v t := by
      intro a
      refine Fin.cases ?_ ?_ a
      · exact ⟨⟨fun _ => (1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ), ⟨fun _ => by positivity, by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : ((k + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
          push_cast; field_simp⟩⟩, rfl⟩
      · intro r
        obtain ⟨t', ht'⟩ := hcvx' r
        refine ⟨_root_.stdSimplex.map i.succAbove t', ?_⟩
        simp only [Fin.cons_succ, ht']
        exact (congrFun (congrArg DFunLike.coe (simplexFace_affSimp v i)) t').symm
    have hmono : (k : ℝ) / (k + 1 : ℝ) * D ≤ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) * D := by
      refine mul_le_mul_of_nonneg_right ?_ hD
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
    refine ⟨hcvx, fun a b => ?_⟩
    refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
    · simp only [Fin.cons_zero, dist_self]; positivity
    · intro r
      simp only [Fin.cons_zero, Fin.cons_succ]
      obtain ⟨t, ht⟩ := hcvx r.succ
      simp only [Fin.cons_succ] at ht
      rw [ht]
      exact affFun_dist_le v (bary v) (by positivity) (fun l => dist_bary_vertex v l hD hmesh) t
    · intro r
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [dist_comm]
      obtain ⟨t, ht⟩ := hcvx r.succ
      simp only [Fin.cons_succ] at ht
      rw [ht]
      exact affFun_dist_le v (bary v) (by positivity) (fun l => dist_bary_vertex v l hD hmesh) t
    · intro r₁ r₂
      simp only [Fin.cons_succ]
      exact (hmesh' r₂ r₁).trans hmono

private lemma affSd_iter_mesh (k d N : ℕ) (v : Fin (k + 1) → BarySimplex d)
    {D : ℝ} (hD : 0 ≤ D) (hmesh : ∀ i j, dist (v i) (v j) ≤ D) :
    ∀ w ∈ ((affSd k d)^[N] (Finsupp.single v 1)).support,
      ∀ a b, dist (w a) (w b) ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ N * D := by
  induction N with
  | zero =>
    intro w hw a b
    simp only [Function.iterate_zero, id_eq, Finsupp.mem_support_iff] at hw
    have hweq : w = v := by
      by_contra hne; exact hw (Finsupp.single_eq_of_ne hne)
    subst hweq
    simpa using hmesh a b
  | succ N ih =>
    intro w hw a b
    rw [Function.iterate_succ_apply'] at hw
    set c := (affSd k d)^[N] (Finsupp.single v 1)
    have hmem : ∃ u ∈ c.support, w ∈ (affSd k d (Finsupp.single u 1)).support := by
      by_contra hno
      push Not at hno
      apply Finsupp.mem_support_iff.mp hw
      have hc : c = ∑ u ∈ c.support, c u • Finsupp.single u (1 : ℚ) := by
        conv_lhs => rw [← Finsupp.sum_single c]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        ext r; by_cases h : r = u <;> simp [h]
      rw [hc, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [map_smul, Finsupp.smul_apply]
      have h0 : (affSd k d (Finsupp.single u 1)) w = 0 := by
        by_contra hne; exact hno u hu (Finsupp.mem_support_iff.mpr hne)
      rw [h0, smul_zero]
    obtain ⟨u, hu, hw'⟩ := hmem
    have hu_mesh := ih u hu
    have hbound := (affSd_support_mesh k d (by positivity) u hu_mesh w hw').2 a b
    calc dist (w a) (w b)
        ≤ (k : ℝ) / (k + 1 : ℝ) * (((k : ℝ) / (k + 1 : ℝ)) ^ N * D) := hbound
      _ = ((k : ℝ) / (k + 1 : ℝ)) ^ (N + 1) * D := by rw [pow_succ']; ring

/-- Singular barycentric subdivision operator and chain homotopy on any topological space `E`. -/
private def sd (k : ℕ) {E : Type*} [TopologicalSpace E] : Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ fun s : Simplex k E =>
    mapChain s (realize k k (affSd k k (Finsupp.single (idVerts k) 1)))

private def homOp (k : ℕ) {E : Type*} [TopologicalSpace E] : Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ fun s : Simplex k E =>
    mapChain s (realize (k + 1) k (affHom k k (Finsupp.single (idVerts k) 1)))

private lemma sd_chainIn {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (hc : ChainIn X c) : ChainIn X (sd k c) := by
  have hc_eq : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext r; by_cases h : r = s <;> simp [h]
  intro τ hτ
  by_contra hnot
  apply hτ
  rw [hc_eq, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [map_smul, Finsupp.smul_apply]
  simp only [sd, Finsupp.linearCombination_single, one_smul]
  have hsX : ∀ x, s x ∈ X := hc s (Finsupp.mem_support_iff.mp hs)
  have h0 : (mapChain s (realize k k (affSd k k (Finsupp.single (idVerts k) 1)))) τ = 0 := by
    by_contra hne
    exact hnot (mapChain_chainIn s hsX _ τ hne)
  rw [h0, smul_zero]

private lemma homOp_chainIn {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (hc : ChainIn X c) : ChainIn X (homOp k c) := by
  have hc_eq : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext r; by_cases h : r = s <;> simp [h]
  intro τ hτ
  by_contra hnot
  apply hτ
  rw [hc_eq, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [map_smul, Finsupp.smul_apply]
  simp only [homOp, Finsupp.linearCombination_single, one_smul]
  have hsX : ∀ x, s x ∈ X := hc s (Finsupp.mem_support_iff.mp hs)
  have h0 : (mapChain s (realize (k + 1) k (affHom k k (Finsupp.single (idVerts k) 1)))) τ = 0 := by
    by_contra hne
    exact hnot (mapChain_chainIn s hsX _ τ hne)
  rw [h0, smul_zero]

private lemma stdSimplexMap_comp_idVerts {k : ℕ} (i : Fin (k + 2)) :
    _root_.stdSimplex.map i.succAbove ∘ idVerts k = idVerts (k + 1) ∘ i.succAbove := by
  funext r
  apply Subtype.ext; funext l
  rw [Function.comp_apply, stdSimplex_map_val_apply]
  trans (∑ j : Fin (k + 1), if j = r then (if i.succAbove r = l then (1 : ℝ) else 0) else 0)
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjr : j = r
    · subst hjr; simp only [idVerts, Pi.single_eq_same, ↓reduceIte]; split_ifs <;> rfl
    · simp [idVerts, hjr]
  · simp [idVerts, Pi.single_apply, eq_comm]

private lemma boundary_sd (k : ℕ) {E : Type*} [TopologicalSpace E] (c : Chain (k + 1) E) :
    boundary k (sd (k + 1) c) = sd k (boundary k c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun s q => ?_)
  have hsing : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    ext r; by_cases h : r = s <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul]
  congr 1
  have hL : sd (k + 1) (Finsupp.single s 1) =
      mapChain s (realize (k + 1) (k + 1) (affSd (k + 1) (k + 1) (Finsupp.single (idVerts (k + 1)) 1))) := by
    simp only [sd, Finsupp.linearCombination_single, one_smul]
  rw [hL, mapChain_boundary, ← realize_affBoundary, affBoundary_affSd]
  simp only [boundary, affBoundary, Finsupp.linearCombination_single, one_smul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : Finsupp.single (idVerts (k + 1) ∘ i.succAbove) ((-1 : ℚ) ^ i.val) =
      ((-1 : ℚ) ^ i.val) • Finsupp.single (idVerts (k + 1) ∘ i.succAbove) 1 := by
    ext r; by_cases h : r = idVerts (k + 1) ∘ i.succAbove <;> simp [h]
  have h2 : Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) =
      ((-1 : ℚ) ^ i.val) • Finsupp.single (simplexFace s i) 1 := by
    ext r; by_cases h : r = simplexFace s i <;> simp [h]
  rw [h1, h2, map_smul, map_smul, map_smul, map_smul]
  simp only [sd, Finsupp.linearCombination_single, one_smul]
  congr 1
  let φ : C(BarySimplex k, BarySimplex (k + 1)) :=
    ⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩
  have hφ : IsAffSimpMap φ := isAffSimpMap_stdSimplexMap i.succAbove
  have hv : Finsupp.single (idVerts (k + 1) ∘ i.succAbove) (1 : ℚ) =
      affMap φ (Finsupp.single (idVerts k) 1) := by
    simp only [affMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    exact (stdSimplexMap_comp_idVerts i).symm
  rw [hv, ← affMap_affSd hφ, realize_affMap φ hφ, mapChain_comp]
  rfl

private lemma boundary_homOp (k : ℕ) {E : Type*} [TopologicalSpace E] (c : Chain (k + 1) E) :
    boundary (k + 1) (homOp (k + 1) c) + homOp k (boundary k c) = c - sd (k + 1) c := by
  refine Finsupp.induction_linear c (by simp)
    (fun a b ha hb => by simp only [map_add]; rw [add_add_add_comm, ha, hb]; abel) (fun s q => ?_)
  have hsing : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    ext r; by_cases h : r = s <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
  congr 1
  have h1 : boundary (k + 1) (homOp (k + 1) (Finsupp.single s 1)) =
      mapChain s (realize (k + 1) (k + 1)
        (affBoundary (k + 1) (k + 1) (affHom (k + 1) (k + 1) (Finsupp.single (idVerts (k + 1)) 1)))) := by
    simp only [homOp, Finsupp.linearCombination_single, one_smul]
    rw [mapChain_boundary, ← realize_affBoundary]
  have h2 : homOp k (boundary k (Finsupp.single s 1)) =
      mapChain s (realize (k + 1) (k + 1)
        (affHom k (k + 1) (affBoundary k (k + 1) (Finsupp.single (idVerts (k + 1)) 1)))) := by
    simp only [boundary, affBoundary, Finsupp.linearCombination_single, one_smul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha : Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) =
        ((-1 : ℚ) ^ i.val) • Finsupp.single (simplexFace s i) 1 := by
      ext r; by_cases h : r = simplexFace s i <;> simp [h]
    have hb : Finsupp.single (idVerts (k + 1) ∘ i.succAbove) ((-1 : ℚ) ^ i.val) =
        ((-1 : ℚ) ^ i.val) • Finsupp.single (idVerts (k + 1) ∘ i.succAbove) 1 := by
      ext r; by_cases h : r = idVerts (k + 1) ∘ i.succAbove <;> simp [h]
    rw [ha, hb, map_smul, map_smul, map_smul, map_smul]
    simp only [homOp, Finsupp.linearCombination_single, one_smul]
    congr 1
    let φ : C(BarySimplex k, BarySimplex (k + 1)) :=
      ⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩
    have hφ : IsAffSimpMap φ := isAffSimpMap_stdSimplexMap i.succAbove
    have hv : Finsupp.single (idVerts (k + 1) ∘ i.succAbove) (1 : ℚ) =
        affMap φ (Finsupp.single (idVerts k) 1) := by
      simp only [affMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      congr 1
      exact (stdSimplexMap_comp_idVerts i).symm
    rw [hv, ← affMap_affHom hφ, realize_affMap φ hφ, mapChain_comp]
    rfl
  rw [h1, h2, ← map_add, ← map_add, affBoundary_affHom, map_sub, map_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · simp only [realize, mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, affSimp_idVerts]
    rfl
  · simp only [sd, Finsupp.linearCombination_single, one_smul]

private lemma sd_mapChain_realize {k d : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex d E) (c : AffChain k d) :
    sd k (mapChain s (realize k d c)) = mapChain s (realize k d (affSd k d c)) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun v q => ?_)
  have hsing : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
    ext r; by_cases h : r = v <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul]
  congr 1
  have h1 : mapChain s (realize k d (Finsupp.single v 1)) = Finsupp.single (s.comp (affSimp v)) 1 := by
    simp only [realize, mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [h1]
  simp only [sd, Finsupp.linearCombination_single, one_smul]
  have hφ : IsAffSimpMap (affSimp v) := isAffSimpMap_affFun v
  have hv : Finsupp.single v (1 : ℚ) = affMap (affSimp v) (Finsupp.single (idVerts k) 1) := by
    simp only [affMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    funext i
    exact (affFun_vertex v i).symm
  rw [hv, ← affMap_affSd hφ, realize_affMap (affSimp v) hφ, mapChain_comp]

private lemma sd_iter_single (k N : ℕ) {E : Type*} [TopologicalSpace E] (s : Simplex k E) :
    (sd k)^[N] (Finsupp.single s 1) =
      mapChain s (realize k k ((affSd k k)^[N] (Finsupp.single (idVerts k) 1))) := by
  induction N with
  | zero =>
    simp only [Function.iterate_zero, id_eq, realize, mapChain, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, affSimp_idVerts]
    rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sd_mapChain_realize]

private lemma boundary_sd_iter (k N : ℕ) {E : Type*} [TopologicalSpace E] (c : Chain (k + 1) E) :
    boundary k ((sd (k + 1))^[N] c) = (sd k)^[N] (boundary k c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', boundary_sd, ih]

end BarycentricSubdivision

section LinearizationAndPrism

/-- Affine linearization of a singular simplex in `HSpace n`. -/
private def linSimp {j n : ℕ} (s : Simplex j (HSpace n)) : Simplex j (HSpace n) :=
  ⟨fun t => ∑ i : Fin (j + 1), (t.val i) • s (idVerts j i),
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

private lemma simplexFace_linSimp {j n : ℕ} (s : Simplex (j + 1) (HSpace n)) (i : Fin (j + 2)) :
    simplexFace (linSimp s) i = linSimp (simplexFace s i) := by
  apply ContinuousMap.ext; intro t
  change (∑ l : Fin (j + 2), (_root_.stdSimplex.map i.succAbove t).val l • s (idVerts (j + 1) l)) =
    ∑ r : Fin (j + 1), t.val r • s (_root_.stdSimplex.map i.succAbove (idVerts j r))
  have h1 : ∀ l : Fin (j + 2),
      (_root_.stdSimplex.map i.succAbove t).val l • s (idVerts (j + 1) l) =
      ∑ r : Fin (j + 1), if i.succAbove r = l then t.val r • s (idVerts (j + 1) l) else 0 := by
    intro l
    rw [stdSimplex_map_val_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (i.succAbove r)]
  · simp only [↓reduceIte]
    have hv := congrFun (stdSimplexMap_comp_idVerts i) r
    simp only [Function.comp_apply] at hv
    rw [hv]
  · intro l _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma isSmoothSimplex_comp_linSimp {j n : ℕ} {F : HSpace n → HSpace n}
    (hF : ContDiff ℝ ∞ F) (s : Simplex j (HSpace n)) :
    IsSmoothSimplex ((⟨F, hF.continuous⟩ : C(HSpace n, HSpace n)).comp (linSimp s)) := by
  let g : Param j → HSpace n := fun u =>
    F ((1 - ∑ i : Fin j, u i) • s (idVerts j 0) + ∑ i : Fin j, u i • s (idVerts j i.succ))
  refine ⟨g, fun r => ?_, fun t => ?_⟩
  · have hlin : ContDiff ℝ (r : ℕ∞ω) (fun u : Param j =>
        (1 - ∑ i : Fin j, u i) • s (idVerts j 0) + ∑ i : Fin j, u i • s (idVerts j i.succ)) := by
      refine (ContDiff.smul (contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i))
        contDiff_const).add (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const)
    exact (hF.of_le (WithTop.coe_le_coe.mpr le_top)).comp hlin
  · change F ((1 - ∑ i : Fin j, t.val i.succ) • s (idVerts j 0) +
        ∑ i : Fin j, t.val i.succ • s (idVerts j i.succ)) =
      F (∑ i : Fin (j + 1), t.val i • s (idVerts j i))
    congr 1
    rw [Fin.sum_univ_succ]
    have h0 : 1 - ∑ i : Fin j, t.val i.succ = t.val 0 := by
      have hsum := t.property.2
      rw [Fin.sum_univ_succ] at hsum
      linarith
    rw [h0]

private lemma dist_linSimp_lt {j n : ℕ} {s : Simplex j (HSpace n)} {ε : ℝ}
    (hdiam : ∀ t₁ t₂ : BarySimplex j, dist (s t₁) (s t₂) < ε) (t₀ t : BarySimplex j) :
    dist (linSimp s t) (s t₀) < ε := by
  rw [dist_eq_norm]
  have hsum1 : ∑ i : Fin (j + 1), t.val i = 1 := t.property.2
  have hdiff : linSimp s t - s t₀ = ∑ i : Fin (j + 1), t.val i • (s (idVerts j i) - s t₀) := by
    change (∑ i : Fin (j + 1), t.val i • s (idVerts j i)) - s t₀ = _
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
  rw [hdiff]
  have hle : ‖∑ i : Fin (j + 1), t.val i • (s (idVerts j i) - s t₀)‖ ≤
      ∑ i : Fin (j + 1), t.val i * ‖s (idVerts j i) - s t₀‖ := by
    calc ‖∑ i : Fin (j + 1), t.val i • (s (idVerts j i) - s t₀)‖
        ≤ ∑ i : Fin (j + 1), ‖t.val i • (s (idVerts j i) - s t₀)‖ := norm_sum_le _ _
      _ = ∑ i : Fin (j + 1), t.val i * ‖s (idVerts j i) - s t₀‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.property.1 i)]
  have hlt : ∑ i : Fin (j + 1), t.val i * ‖s (idVerts j i) - s t₀‖ < ∑ i : Fin (j + 1), t.val i * ε := by
    have hpos_ex : ∃ i : Fin (j + 1), 0 < t.val i := by
      by_contra! hall
      have h0 : ∑ i : Fin (j + 1), t.val i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      linarith
    obtain ⟨i₀, hi₀⟩ := hpos_ex
    exact Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (by simpa [dist_eq_norm] using hdiam (idVerts j i) t₀)) (t.property.1 i))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hdiam (idVerts j i₀) t₀) hi₀⟩
  rw [← Finset.sum_mul, hsum1, one_mul] at hlt
  exact lt_of_le_of_lt hle hlt

private def pushLin {n : ℕ} (F : C(HSpace n, HSpace n)) (j : ℕ) :
    Chain j (HSpace n) →ₗ[ℚ] Chain j (HSpace n) :=
  Finsupp.linearCombination ℚ fun s : Simplex j (HSpace n) =>
    Finsupp.single (F.comp (linSimp s)) 1

private lemma boundary_pushLin {n : ℕ} (F : C(HSpace n, HSpace n)) (j : ℕ)
    (c : Chain (j + 1) (HSpace n)) :
    boundary j (pushLin F (j + 1) c) = pushLin F j (boundary j c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun s q => ?_)
  have hsing : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    ext r; by_cases h : r = s <;> simp [h]
  rw [hsing, map_smul, map_smul, map_smul, map_smul]
  congr 1
  simp only [pushLin, boundary, Finsupp.linearCombination_single, one_smul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  congr 1
  change F.comp (simplexFace (linSimp s) i) = F.comp (linSimp (simplexFace s i))
  rw [simplexFace_linSimp]

/-- Natural simplicial prism operator for a simplex-indexed homotopy. -/
private def projIdx {m : ℕ} (j : Fin (m + 1)) (l : Fin (m + 2)) : Fin (m + 1) :=
  if h : l.val ≤ j.val then ⟨l.val, by omega⟩ else ⟨l.val - 1, by omega⟩

private lemma projIdx_val {m : ℕ} (j : Fin (m + 1)) (l : Fin (m + 2)) :
    (projIdx j l).val = if l.val ≤ j.val then l.val else l.val - 1 := by
  simp only [projIdx]; split_ifs <;> rfl

private def tauCoord {m : ℕ} (j : Fin (m + 1)) (w : BarySimplex (m + 1)) : ℝ :=
  ∑ l : Fin (m + 2), if j.val < l.val then w.val l else 0

private lemma continuous_tauCoord {m : ℕ} (j : Fin (m + 1)) : Continuous (tauCoord j) := by
  refine continuous_finsetSum Finset.univ fun l _ => ?_
  by_cases h : j.val < l.val
  · simp only [h, ↓reduceIte]; exact (continuous_apply l).comp continuous_subtype_val
  · simp only [h, ↓reduceIte]; exact continuous_const

private lemma tauCoord_face {m : ℕ} (j : Fin (m + 1)) (i : Fin (m + 2)) (w : BarySimplex m) :
    tauCoord j (_root_.stdSimplex.map i.succAbove w) =
      ∑ r : Fin (m + 1), if j.val < (i.succAbove r).val then w.val r else 0 := by
  simp only [tauCoord]
  have h1 : ∀ l : Fin (m + 2),
      (if j.val < l.val then (_root_.stdSimplex.map i.succAbove w).val l else 0) =
      ∑ r : Fin (m + 1), if i.succAbove r = l then (if j.val < l.val then w.val r else 0) else 0 := by
    intro l
    rw [stdSimplex_map_val_apply]
    by_cases hjl : j.val < l.val
    · simp only [hjl, ↓reduceIte]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> rfl
    · simp only [hjl, ↓reduceIte, ite_self, Finset.sum_const_zero]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (i.succAbove r)]
  · simp
  · intro l _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private def prismSimpNat {E : Type} [TopologicalSpace E]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, E))
    {m : ℕ} (s : Simplex m E) (j : Fin (m + 1)) : Simplex (m + 1) E :=
  ⟨fun w => H s (tauCoord j w, _root_.stdSimplex.map (projIdx j) w),
    (H s).continuous.comp ((continuous_tauCoord j).prodMk
      (_root_.stdSimplex.continuous_map (projIdx j)))⟩

private def prismOpNat {E : Type} [TopologicalSpace E]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, E)) (m : ℕ) :
    Chain m E →ₗ[ℚ] Chain (m + 1) E :=
  Finsupp.linearCombination ℚ fun s : Simplex m E =>
    ∑ j : Fin (m + 1), Finsupp.single (prismSimpNat H s j) ((-1 : ℚ) ^ j.val)

private lemma prismSimpNat_face_zero {E : Type} [TopologicalSpace E]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, E))
    {m : ℕ} (s : Simplex m E) (G : Simplex m E) (hG : ∀ w, H s (1, w) = G w) :
    simplexFace (prismSimpNat H s 0) 0 = G := by
  ext w
  change H s (tauCoord 0 (_root_.stdSimplex.map (0 : Fin (m + 2)).succAbove w),
    _root_.stdSimplex.map (projIdx 0) (_root_.stdSimplex.map (0 : Fin (m + 2)).succAbove w)) = G w
  have htau : tauCoord (0 : Fin (m + 1)) (_root_.stdSimplex.map (0 : Fin (m + 2)).succAbove w) = 1 := by
    rw [tauCoord_face]
    have hall : ∀ r : Fin (m + 1), (0 : Fin (m + 1)).val < ((0 : Fin (m + 2)).succAbove r).val := fun r => by
      rw [skip_val]; simp
    simp only [hall, ↓reduceIte]
    exact w.property.2
  have hmap : _root_.stdSimplex.map (projIdx 0) (_root_.stdSimplex.map (0 : Fin (m + 2)).succAbove w) = w := by
    rw [_root_.stdSimplex.map_comp_apply]
    have hid : projIdx (0 : Fin (m + 1)) ∘ (0 : Fin (m + 2)).succAbove = id := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, projIdx_val, skip_val, Fin.val_zero, id_eq,
        Nat.not_lt_zero, ↓reduceIte]
      split_ifs <;> omega
    rw [hid, _root_.stdSimplex.map_id_apply]
  rw [htau, hmap, hG]

private lemma prismSimpNat_face_last {E : Type} [TopologicalSpace E]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, E))
    {m : ℕ} (s : Simplex m E) (F : Simplex m E) (hF : ∀ w, H s (0, w) = F w) :
    simplexFace (prismSimpNat H s (Fin.last m)) (Fin.last (m + 1)) = F := by
  ext w
  change H s (tauCoord (Fin.last m) (_root_.stdSimplex.map (Fin.last (m + 1)).succAbove w),
    _root_.stdSimplex.map (projIdx (Fin.last m)) (_root_.stdSimplex.map (Fin.last (m + 1)).succAbove w)) = F w
  have htau : tauCoord (Fin.last m) (_root_.stdSimplex.map (Fin.last (m + 1)).succAbove w) = 0 := by
    rw [tauCoord_face]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hnot : ¬ (Fin.last m).val < ((Fin.last (m + 1)).succAbove r).val := by
      rw [skip_val]; simp only [Fin.val_last]; split_ifs <;> omega
    rw [if_neg hnot]
  have hmap : _root_.stdSimplex.map (projIdx (Fin.last m))
      (_root_.stdSimplex.map (Fin.last (m + 1)).succAbove w) = w := by
    rw [_root_.stdSimplex.map_comp_apply]
    have hid : projIdx (Fin.last m) ∘ (Fin.last (m + 1)).succAbove = id := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, projIdx_val, skip_val, Fin.val_last, id_eq]
      split_ifs <;> omega
    rw [hid, _root_.stdSimplex.map_id_apply]
  rw [htau, hmap, hF]

private lemma prismSimpNat_face_glue {E : Type} [TopologicalSpace E]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, E))
    {m : ℕ} (s : Simplex m E) (j : Fin m) :
    simplexFace (prismSimpNat H s j.castSucc) j.succ.castSucc =
      simplexFace (prismSimpNat H s j.succ) j.succ.castSucc := by
  ext w
  change H s (tauCoord j.castSucc (_root_.stdSimplex.map j.succ.castSucc.succAbove w),
    _root_.stdSimplex.map (projIdx j.castSucc) (_root_.stdSimplex.map j.succ.castSucc.succAbove w)) =
    H s (tauCoord j.succ (_root_.stdSimplex.map j.succ.castSucc.succAbove w),
    _root_.stdSimplex.map (projIdx j.succ) (_root_.stdSimplex.map j.succ.castSucc.succAbove w))
  have htau : tauCoord j.castSucc (_root_.stdSimplex.map j.succ.castSucc.succAbove w) =
      tauCoord j.succ (_root_.stdSimplex.map j.succ.castSucc.succAbove w) := by
    rw [tauCoord_face, tauCoord_face]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : j.castSucc.val < (j.succ.castSucc.succAbove r).val ↔
        j.succ.val < (j.succ.castSucc.succAbove r).val := by
      rw [skip_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
    simp only [hiff]
  have hmap : _root_.stdSimplex.map (projIdx j.castSucc) (_root_.stdSimplex.map j.succ.castSucc.succAbove w) =
      _root_.stdSimplex.map (projIdx j.succ) (_root_.stdSimplex.map j.succ.castSucc.succAbove w) := by
    rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
    have hfn : projIdx j.castSucc ∘ j.succ.castSucc.succAbove = projIdx j.succ ∘ j.succ.castSucc.succAbove := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, projIdx_val, skip_val, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    rw [hfn]
  rw [htau, hmap]

private lemma prismSimpNat_face_lt {E : Type} [TopologicalSpace E]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, E))
    {q : ℕ} (s : Simplex (q + 1) E)
    (hnat : ∀ (a : Fin (q + 2)) (τ : ℝ) (w : BarySimplex q),
      H (simplexFace s a) (τ, w) = H s (τ, _root_.stdSimplex.map a.succAbove w))
    (j : Fin (q + 2)) (i : Fin (q + 3)) (hij : i.val < j.val) :
    simplexFace (prismSimpNat H s j) i =
      prismSimpNat H (simplexFace s ⟨i.val, by omega⟩) ⟨j.val - 1, by omega⟩ := by
  ext w
  change H s (tauCoord j (_root_.stdSimplex.map i.succAbove w),
    _root_.stdSimplex.map (projIdx j) (_root_.stdSimplex.map i.succAbove w)) =
    H (simplexFace s ⟨i.val, by omega⟩) (tauCoord ⟨j.val - 1, by omega⟩ w,
      _root_.stdSimplex.map (projIdx ⟨j.val - 1, by omega⟩) w)
  rw [hnat]
  have htau : tauCoord j (_root_.stdSimplex.map i.succAbove w) = tauCoord ⟨j.val - 1, by omega⟩ w := by
    rw [tauCoord_face]; simp only [tauCoord]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : j.val < (i.succAbove r).val ↔ j.val - 1 < r.val := by
      rw [skip_val]; split_ifs <;> omega
    simp only [hiff]
  have hmap : _root_.stdSimplex.map (projIdx j) (_root_.stdSimplex.map i.succAbove w) =
      _root_.stdSimplex.map (⟨i.val, by omega⟩ : Fin (q + 2)).succAbove
        (_root_.stdSimplex.map (projIdx ⟨j.val - 1, by omega⟩) w) := by
    rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
    have hfn : projIdx j ∘ i.succAbove =
        (⟨i.val, by omega⟩ : Fin (q + 2)).succAbove ∘ projIdx ⟨j.val - 1, by omega⟩ := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, projIdx_val, skip_val]
      split_ifs <;> omega
    rw [hfn]
  rw [htau, hmap]

private lemma prismSimpNat_face_gt {E : Type} [TopologicalSpace E]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, E))
    {q : ℕ} (s : Simplex (q + 1) E)
    (hnat : ∀ (a : Fin (q + 2)) (τ : ℝ) (w : BarySimplex q),
      H (simplexFace s a) (τ, w) = H s (τ, _root_.stdSimplex.map a.succAbove w))
    (j : Fin (q + 2)) (i : Fin (q + 3)) (hji : j.val + 1 < i.val) :
    simplexFace (prismSimpNat H s j) i =
      prismSimpNat H (simplexFace s ⟨i.val - 1, by omega⟩) ⟨j.val, by omega⟩ := by
  ext w
  change H s (tauCoord j (_root_.stdSimplex.map i.succAbove w),
    _root_.stdSimplex.map (projIdx j) (_root_.stdSimplex.map i.succAbove w)) =
    H (simplexFace s ⟨i.val - 1, by omega⟩) (tauCoord ⟨j.val, by omega⟩ w,
      _root_.stdSimplex.map (projIdx ⟨j.val, by omega⟩) w)
  rw [hnat]
  have htau : tauCoord j (_root_.stdSimplex.map i.succAbove w) = tauCoord ⟨j.val, by omega⟩ w := by
    rw [tauCoord_face]; simp only [tauCoord]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : j.val < (i.succAbove r).val ↔ j.val < r.val := by
      rw [skip_val]; split_ifs <;> omega
    simp only [hiff]
  have hmap : _root_.stdSimplex.map (projIdx j) (_root_.stdSimplex.map i.succAbove w) =
      _root_.stdSimplex.map (⟨i.val - 1, by omega⟩ : Fin (q + 2)).succAbove
        (_root_.stdSimplex.map (projIdx ⟨j.val, by omega⟩) w) := by
    rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
    have hfn : projIdx j ∘ i.succAbove =
        (⟨i.val - 1, by omega⟩ : Fin (q + 2)).succAbove ∘ projIdx ⟨j.val, by omega⟩ := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, projIdx_val, skip_val]
      split_ifs <;> omega
    rw [hfn]
  rw [htau, hmap]

private lemma prismNat_boundary_zero {E : Type} [TopologicalSpace E]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, E))
    (s F G : Simplex 0 E) (hF : ∀ w, H s (0, w) = F w) (hG : ∀ w, H s (1, w) = G w) :
    boundary 0 (prismOpNat H 0 (Finsupp.single s 1)) =
      Finsupp.single G 1 - Finsupp.single F 1 := by
  have hp : prismOpNat H 0 (Finsupp.single s 1) = Finsupp.single (prismSimpNat H s 0) 1 := by
    simp [prismOpNat]
  rw [hp, boundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have h0 : simplexFace (prismSimpNat H s 0) 0 = G := prismSimpNat_face_zero H s G hG
  have h1 : simplexFace (prismSimpNat H s 0) 1 = F := prismSimpNat_face_last H s F hF
  rw [h0, h1, Finsupp.single_neg, sub_eq_add_neg]

private lemma prismNat_boundary_succ {E : Type} [TopologicalSpace E]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, E))
    {q : ℕ} (s F G : Simplex (q + 1) E)
    (hF : ∀ w, H s (0, w) = F w) (hG : ∀ w, H s (1, w) = G w)
    (hnat : ∀ (a : Fin (q + 2)) (τ : ℝ) (w : BarySimplex q),
      H (simplexFace s a) (τ, w) = H s (τ, _root_.stdSimplex.map a.succAbove w)) :
    boundary (q + 1) (prismOpNat H (q + 1) (Finsupp.single s 1)) +
      prismOpNat H q (boundary q (Finsupp.single s 1)) =
      Finsupp.single G 1 - Finsupp.single F 1 := by
  have hL : boundary (q + 1) (prismOpNat H (q + 1) (Finsupp.single s 1)) =
      ∑ j : Fin (q + 2), ∑ i : Fin (q + 3),
        Finsupp.single (simplexFace (prismSimpNat H s j) i) ((-1 : ℚ) ^ (j.val + i.val)) := by
    simp only [prismOpNat, boundary, Finsupp.linearCombination_single, one_smul, map_sum, pow_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finsupp.smul_single, smul_eq_mul]
  have hR : prismOpNat H q (boundary q (Finsupp.single s 1)) =
      ∑ i' : Fin (q + 2), ∑ j' : Fin (q + 1),
        Finsupp.single (prismSimpNat H (simplexFace s i') j') ((-1 : ℚ) ^ (i'.val + j'.val)) := by
    simp only [prismOpNat, boundary, Finsupp.linearCombination_single, one_smul, map_sum, pow_add]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [Finsupp.smul_single, smul_eq_mul]
  rw [hL, hR]
  let term (j : Fin (q + 2)) (i : Fin (q + 3)) : Chain (q + 1) E :=
    Finsupp.single (simplexFace (prismSimpNat H s j) i) ((-1 : ℚ) ^ (j.val + i.val))
  have hsplit_i : ∀ j : Fin (q + 2), (∑ i : Fin (q + 3), term j i) =
      (term j j.castSucc + term j j.succ) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (q + 3) => i.val < j.val), term j i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (q + 3) => j.val + 1 < i.val), term j i) := by
    intro j
    have hdisj : ∀ i : Fin (q + 3),
        term j i =
        (if i = j.castSucc then term j i else 0) +
        (if i = j.succ then term j i else 0) +
        (if i.val < j.val then term j i else 0) +
        (if j.val + 1 < i.val then term j i else 0) := by
      intro i
      by_cases h1 : i = j.castSucc
      · subst h1
        have hne : j.castSucc ≠ j.succ := fun h => by have := congrArg Fin.val h; simp at this
        simp [hne, Fin.val_castSucc]
      · by_cases h2 : i = j.succ
        · subst h2; simp [Fin.val_succ, h1]
        · have hne1 : i.val ≠ j.val := fun h => h1 (Fin.ext h)
          have hne2 : i.val ≠ j.val + 1 := fun h => h2 (Fin.ext h)
          by_cases h3 : i.val < j.val
          · have h4 : ¬ j.val + 1 < i.val := by omega
            simp [h1, h2, h3, h4]
          · have h4 : j.val + 1 < i.val := by omega
            simp [h1, h2, h3, h4]
    conv_lhs => arg 2; ext i; rw [hdisj i]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_filter]
  have hdiag : (∑ j : Fin (q + 2), (term j j.castSucc + term j j.succ)) =
      Finsupp.single G 1 - Finsupp.single F 1 := by
    have hsq : ∀ k : ℕ, (-1 : ℚ) ^ (k + k) = 1 := fun k => by rw [← two_mul, pow_mul]; norm_num
    have hodd : ∀ k : ℕ, (-1 : ℚ) ^ (k + (k + 1)) = -1 := fun k => by
      rw [← add_assoc, pow_succ, hsq]; norm_num
    have hterm_diag : ∀ j : Fin (q + 2),
        term j j.castSucc = Finsupp.single (simplexFace (prismSimpNat H s j) j.castSucc) 1 ∧
        term j j.succ = - Finsupp.single (simplexFace (prismSimpNat H s j) j.succ) 1 := fun j =>
      ⟨by simp only [term, Fin.val_castSucc, hsq],
       by simp only [term, Fin.val_succ, hodd, ← Finsupp.single_neg]⟩
    simp_rw [fun j => (hterm_diag j).1, fun j => (hterm_diag j).2]
    rw [Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ (f := fun j : Fin (q + 2) => Finsupp.single (simplexFace (prismSimpNat H s j) j.castSucc) 1)]
    rw [Fin.sum_univ_castSucc (f := fun j : Fin (q + 2) => - Finsupp.single (simplexFace (prismSimpNat H s j) j.succ) 1)]
    have hglue : ∀ j : Fin (q + 1),
        Finsupp.single (simplexFace (prismSimpNat H s j.succ) j.succ.castSucc) (1 : ℚ) =
        Finsupp.single (simplexFace (prismSimpNat H s j.castSucc) j.castSucc.succ) 1 := fun j => by
      have hsucc : j.castSucc.succ = j.succ.castSucc := by apply Fin.ext; simp
      rw [hsucc, prismSimpNat_face_glue H s j]
    simp_rw [hglue]
    rw [Finset.sum_neg_distrib]
    have h0 : simplexFace (prismSimpNat H s 0) (0 : Fin (q + 2)).castSucc = G :=
      prismSimpNat_face_zero H s G hG
    have hlast : simplexFace (prismSimpNat H s (Fin.last (q + 1))) (Fin.last (q + 1)).succ = F :=
      prismSimpNat_face_last H s F hF
    rw [h0, hlast]; abel
  let rterm (i' : Fin (q + 2)) (j' : Fin (q + 1)) : Chain (q + 1) E :=
    Finsupp.single (prismSimpNat H (simplexFace s i') j') ((-1 : ℚ) ^ (i'.val + j'.val))
  have hlt_eq : (∑ j : Fin (q + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 3) => i.val < j.val), term j i) =
      - ∑ i' : Fin (q + 2), ∑ j' ∈ Finset.univ.filter (fun j' : Fin (q + 1) => i'.val ≤ j'.val), rterm i' j' := by
    simp_rw [← Finset.sum_neg_distrib]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun a ha => ⟨⟨a.2.val, by have := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2; omega⟩,
        ⟨a.1.val - 1, by have := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2; omega⟩⟩) ?_ ?_ ?_ ?_
    · rintro ⟨j, i⟩ ha
      have hij : i.val < j.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]; omega
    · rintro ⟨j₁, i₁⟩ ha₁ ⟨j₂, i₂⟩ ha₂ heq
      have h1 : i₁.val < j₁.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha₁).2).2
      have h2 : i₂.val < j₂.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha₂).2).2
      have hi_eq : i₁.val = i₂.val := congrArg (fun p => p.1.val) heq
      have hj_eq : j₁.val - 1 = j₂.val - 1 := congrArg (fun p => p.2.val) heq
      have hj : j₁ = j₂ := Fin.ext (by omega)
      have hi : i₁ = i₂ := Fin.ext hi_eq
      subst hj; subst hi; rfl
    · rintro ⟨i', j'⟩ hmem
      have hij : i'.val ≤ j'.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
      refine ⟨⟨⟨j'.val + 1, by omega⟩, ⟨i'.val, by omega⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]; omega
      · ext <;> simp
    · rintro ⟨j, i⟩ ha
      have hij : i.val < j.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
      dsimp only [term, rterm]
      rw [prismSimpNat_face_lt H s hnat j i hij, ← Finsupp.single_neg]
      congr 1
      have hexp : j.val + i.val = (i.val + (j.val - 1)) + 1 := by omega
      rw [hexp, pow_succ]; ring
  have hgt_eq : (∑ j : Fin (q + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 3) => j.val + 1 < i.val), term j i) =
      - ∑ i' : Fin (q + 2), ∑ j' ∈ Finset.univ.filter (fun j' : Fin (q + 1) => j'.val < i'.val), rterm i' j' := by
    simp_rw [← Finset.sum_neg_distrib]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun a ha => ⟨⟨a.2.val - 1, by have := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2; omega⟩,
        ⟨a.1.val, by have := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2; omega⟩⟩) ?_ ?_ ?_ ?_
    · rintro ⟨j, i⟩ ha
      have hji : j.val + 1 < i.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]; omega
    · rintro ⟨j₁, i₁⟩ ha₁ ⟨j₂, i₂⟩ ha₂ heq
      have h1 : j₁.val + 1 < i₁.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha₁).2).2
      have h2 : j₂.val + 1 < i₂.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha₂).2).2
      have hi_eq : i₁.val - 1 = i₂.val - 1 := congrArg (fun p => p.1.val) heq
      have hj_eq : j₁.val = j₂.val := congrArg (fun p => p.2.val) heq
      have hj : j₁ = j₂ := Fin.ext hj_eq
      have hi : i₁ = i₂ := Fin.ext (by omega)
      subst hj; subst hi; rfl
    · rintro ⟨i', j'⟩ hmem
      have hji : j'.val < i'.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
      refine ⟨⟨⟨j'.val, by omega⟩, ⟨i'.val + 1, by omega⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]; omega
      · ext <;> simp
    · rintro ⟨j, i⟩ ha
      have hji : j.val + 1 < i.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
      dsimp only [term, rterm]
      rw [prismSimpNat_face_gt H s hnat j i hji, ← Finsupp.single_neg]
      congr 1
      have hexp : j.val + i.val = ((i.val - 1) + j.val) + 1 := by omega
      rw [hexp, pow_succ]; ring
  have hR_split : (∑ i' : Fin (q + 2), ∑ j' : Fin (q + 1), rterm i' j') =
      (∑ i' : Fin (q + 2), ∑ j' ∈ Finset.univ.filter (fun j' : Fin (q + 1) => i'.val ≤ j'.val), rterm i' j') +
      (∑ i' : Fin (q + 2), ∑ j' ∈ Finset.univ.filter (fun j' : Fin (q + 1) => j'.val < i'.val), rterm i' j') := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    have hdisj : ∀ j' : Fin (q + 1),
        rterm i' j' = (if i'.val ≤ j'.val then rterm i' j' else 0) + (if j'.val < i'.val then rterm i' j' else 0) := by
      intro j'
      by_cases hle : i'.val ≤ j'.val
      · have hgt : ¬ j'.val < i'.val := by omega
        simp [hle, hgt]
      · have hgt : j'.val < i'.val := by omega
        simp [hle, hgt]
    conv_lhs => arg 2; ext j'; rw [hdisj j']
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hL_full : (∑ j : Fin (q + 2), ∑ i : Fin (q + 3), term j i) =
      (Finsupp.single G 1 - Finsupp.single F 1) -
      (∑ i' : Fin (q + 2), ∑ j' : Fin (q + 1), rterm i' j') := by
    simp_rw [hsplit_i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hdiag, hlt_eq, hgt_eq, hR_split]
    abel
  change (∑ j : Fin (q + 2), ∑ i : Fin (q + 3), term j i) +
    (∑ i' : Fin (q + 2), ∑ j' : Fin (q + 1), rterm i' j') = _
  rw [hL_full]; abel

private lemma compact_open_ball_radius {E : Type*} [MetricSpace E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, Metric.ball x ε ⊆ U := by
  have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 (2 * r) ⊆ U := fun x => by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x.1 (hKU x.2)
    refine ⟨r / 2, by positivity, ?_⟩
    have : 2 * (r / 2) = r := by ring
    rwa [this]
  choose rad hrad_pos hrad_sub using hrad
  obtain ⟨F, hFcov⟩ := hK.elim_finite_subcover
    (fun x : K => Metric.ball x.1 (rad x)) (fun _ => Metric.isOpen_ball)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hrad_pos ⟨z, hz⟩)⟩)
  by_cases hFe : F.Nonempty
  · let ε : ℝ := F.inf' hFe rad
    have hε : 0 < ε := (Finset.lt_inf'_iff hFe).mpr fun x _ => hrad_pos x
    refine ⟨ε, hε, fun x hxK y hy => ?_⟩
    obtain ⟨xk, hxkF, hxxk⟩ := Set.mem_iUnion₂.mp (hFcov hxK)
    apply hrad_sub xk
    rw [Metric.mem_ball] at hxxk hy ⊢
    have hle : ε ≤ rad xk := Finset.inf'_le rad hxkF
    calc dist y xk.1 ≤ dist y x + dist x xk.1 := dist_triangle y x xk.1
      _ < ε + rad xk := add_lt_add hy hxxk
      _ ≤ 2 * rad xk := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hFe
    refine ⟨1, zero_lt_one, fun x hxK => ?_⟩
    have := hFcov hxK
    simp [hFe] at this

private def clamp01 (τ : ℝ) : ℝ := max 0 (min 1 τ)

private lemma clamp01_bounds (τ : ℝ) : 0 ≤ clamp01 τ ∧ clamp01 τ ≤ 1 := by
  dsimp [clamp01]
  constructor
  · exact le_max_left _ _
  · exact max_le zero_le_one (min_le_left _ _)

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

end LinearizationAndPrism

section SmoothTubularRetraction

open StokesHelpers

private lemma hip_comm {n : ℕ} (x y : HSpace n) : hip x y = hip y x := by
  simp only [hip]; refine Finset.sum_congr rfl fun _ _ => by ring

private lemma hip_neg_left {n : ℕ} (x y : HSpace n) : hip (-x) y = -hip x y := by
  simp only [hip, Pi.neg_apply, Complex.neg_re, Complex.neg_im, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma hip_smul_right {n : ℕ} (c : ℝ) (x y : HSpace n) : hip x (c • y) = c * hip x y := by
  simp only [hip, Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma hip_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (x : HSpace n) (f : ι → HSpace n) :
    hip x (∑ i ∈ s, f i) = ∑ i ∈ s, hip x (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [hip]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hip_add_right, ih]

private lemma hnsq_eq_zero_iff {n : ℕ} {x : HSpace n} : hnsq x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    funext ij
    have hle : (x ij).re * (x ij).re + (x ij).im * (x ij).im ≤ 0 := by
      rw [← h0]
      exact Finset.single_le_sum (f := fun kl : (Fin (n + 1) × Fin (n + 1)) =>
        (x kl).re * (x kl).re + (x kl).im * (x kl).im)
        (fun kl _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Finset.mem_univ ij)
    have hre : (x ij).re = 0 := by nlinarith [mul_self_nonneg (x ij).re, mul_self_nonneg (x ij).im]
    have him : (x ij).im = 0 := by nlinarith [mul_self_nonneg (x ij).re, mul_self_nonneg (x ij).im]
    exact Complex.ext hre him
  · rintro rfl; simp [hnsq, hip]

private def hipCLM {n : ℕ} (w : HSpace n) : HSpace n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => hip x w
      map_add' := fun x y => by rw [hip_comm, hip_add_right, hip_comm w x, hip_comm w y]
      map_smul' := fun c x => by simp [hip_comm, hip_smul_right] }

private lemma contDiffAt_hip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f g : E → HSpace n} {a : E} {r : ℕ∞ω}
    (hf : ContDiffAt ℝ r f a) (hg : ContDiffAt ℝ r g a) :
    ContDiffAt ℝ r (fun t => hip (f t) (g t)) a := by
  refine ContDiffAt.sum fun ij _ => ?_
  let proj : HSpace n →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) ij
  have hfr : ContDiffAt ℝ r (fun t => (f t ij).re) a :=
    (Complex.reCLM.comp proj).contDiff.contDiffAt.comp a hf
  have hgr : ContDiffAt ℝ r (fun t => (g t ij).re) a :=
    (Complex.reCLM.comp proj).contDiff.contDiffAt.comp a hg
  have hfi : ContDiffAt ℝ r (fun t => (f t ij).im) a :=
    (Complex.imCLM.comp proj).contDiff.contDiffAt.comp a hf
  have hgi : ContDiffAt ℝ r (fun t => (g t ij).im) a :=
    (Complex.imCLM.comp proj).contDiff.contDiffAt.comp a hg
  exact (hfr.mul hgr).add (hfi.mul hgi)

private lemma hasFDerivAt_hip_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f g : E → HSpace n} {df dg : E →L[ℝ] HSpace n} {a : E}
    (hf : HasFDerivAt f df a) (hg : HasFDerivAt g dg a) (hf0 : f a = 0) :
    HasFDerivAt (fun t => hip (f t) (g t)) ((hipCLM (g a)).comp df) a := by
  have hterm : ∀ ij : (Fin (n + 1) × Fin (n + 1)),
      HasFDerivAt (fun t => (f t ij).re * (g t ij).re + (f t ij).im * (g t ij).im)
        ((g a ij).re • ((Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) ij)).comp df) +
         (g a ij).im • ((Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) ij)).comp df)) a := by
    intro ij
    let proj : HSpace n →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) ij
    have hfr : HasFDerivAt (fun t => (f t ij).re) ((Complex.reCLM.comp proj).comp df) a :=
      (Complex.reCLM.comp proj).hasFDerivAt.comp a hf
    have hgr : HasFDerivAt (fun t => (g t ij).re) ((Complex.reCLM.comp proj).comp dg) a :=
      (Complex.reCLM.comp proj).hasFDerivAt.comp a hg
    have hfi : HasFDerivAt (fun t => (f t ij).im) ((Complex.imCLM.comp proj).comp df) a :=
      (Complex.imCLM.comp proj).hasFDerivAt.comp a hf
    have hgi : HasFDerivAt (fun t => (g t ij).im) ((Complex.imCLM.comp proj).comp dg) a :=
      (Complex.imCLM.comp proj).hasFDerivAt.comp a hg
    have h1 := hfr.mul hgr
    have h2 := hfi.mul hgi
    have hfr0 : (f a ij).re = 0 := by simp [hf0]
    have hfi0 : (f a ij).im = 0 := by simp [hf0]
    rw [hfr0, zero_smul, zero_add] at h1
    rw [hfi0, zero_smul, zero_add] at h2
    exact h1.add h2
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))))
    fun ij _ => hterm ij
  have heq : (∑ ij : (Fin (n + 1) × Fin (n + 1)),
      ((g a ij).re • ((Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) ij)).comp df) +
       (g a ij).im • ((Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) ij)).comp df))) =
      (hipCLM (g a)).comp df := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, hipCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, hip]
    refine Finset.sum_congr rfl fun ij _ => by ring
  rwa [heq] at hsum

private lemma exists_smooth_tubular_retraction {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) :
    ∃ (W : Set (HSpace n)) (ret : HSpace n → HSpace n),
      IsOpen W ∧ X ⊆ W ∧
      (∀ y ∈ W, ret y ∈ X) ∧
      (∀ x ∈ X, ret x = x) ∧
      (∀ y ∈ W, ContDiffAt ℝ 2 ret y) ∧
      (∀ y ∈ W, ∃ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n + 1) → ℂ) (u : HSpace n → HChartSpace d),
        HolLiftInto X U z ∧ u y ∈ U ∧ ContDiffAt ℝ 2 u y ∧
        ret =ᶠ[𝓝 y] fun t => projPt (z (u t))) := by
  obtain ⟨ρ, ret, hρ_pos, hret_mem, hret_min, hret_self, hret_cont⟩ := exists_tubular_retraction hX
  let W₀ : Set (HSpace n) := {y | ∃ x ∈ X, dist y x < ρ}
  have hW₀_open : IsOpen W₀ := by
    have : W₀ = ⋃ x ∈ X, Metric.ball x ρ := by
      ext y; simp [W₀, Metric.mem_ball]
    rw [this]; exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hloc : ∀ x₀ : X, ∃ r : ℝ, 0 < r ∧ Metric.ball x₀.1 r ⊆ W₀ ∧
      ∀ y ∈ Metric.ball x₀.1 r,
        ContDiffAt ℝ 2 ret y ∧
        ∃ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n + 1) → ℂ) (u : HSpace n → HChartSpace d),
          HolLiftInto X U z ∧ u y ∈ U ∧ ContDiffAt ℝ 2 u y ∧
          ret =ᶠ[𝓝 y] fun t => projPt (z (u t)) := by
    rintro ⟨x₀, hx₀⟩
    obtain ⟨U, V, g, h, hhol, hV, hx₀V, himg, hhcont, hhinv, hinj⟩ := hX.2.2 x₀ hx₀
    let φ : HChartSpace d → HSpace n := fun u => projPt (g u)
    have hφ_smooth : ContDiffOn ℝ ∞ φ U := W863HolomorphicCharts.projected hhol
    have hx₀_img : x₀ ∈ φ '' U := by rw [himg]; exact ⟨hx₀, hx₀V⟩
    obtain ⟨u₀, hu₀, hφu₀⟩ := hx₀_img
    have hhu₀ : h x₀ = u₀ := by rw [← hφu₀]; exact hhinv u₀ hu₀
    let eR (k : Fin d) : HChartSpace d := Pi.single k (1 : ℂ)
    let eI (k : Fin d) : HChartSpace d := Pi.single k Complex.I
    let F : HSpace n × HChartSpace d → HChartSpace d := fun p k =>
      ((hip (p.1 - φ p.2) (fderiv ℝ φ p.2 (eR k)) : ℝ) : ℂ) +
      ((hip (p.1 - φ p.2) (fderiv ℝ φ p.2 (eI k)) : ℝ) : ℂ) * Complex.I
    let G : HSpace n × HChartSpace d → HSpace n × HChartSpace d := fun p => (p.1, F p)
    have hφ_at : ContDiffAt ℝ ∞ φ u₀ := (hφ_smooth u₀ hu₀).contDiffAt (hhol.1.mem_nhds hu₀)
    have hdφ_on : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hφ_smooth.fderiv_of_isOpen hhol.1 (by simp)
    have hdφ_at : ContDiffAt ℝ ∞ (fderiv ℝ φ) u₀ := (hdφ_on u₀ hu₀).contDiffAt (hhol.1.mem_nhds hu₀)
    have hdiff_sub : ContDiffAt ℝ ∞ (fun p : HSpace n × HChartSpace d => p.1 - φ p.2) (x₀, u₀) :=
      contDiffAt_fst.sub (hφ_at.comp (x₀, u₀) contDiffAt_snd)
    have hF_smooth : ContDiffAt ℝ ∞ F (x₀, u₀) := by
      apply contDiffAt_pi.mpr
      intro k
      have hdR : ContDiffAt ℝ ∞ (fun p : HSpace n × HChartSpace d => fderiv ℝ φ p.2 (eR k)) (x₀, u₀) :=
        ((ContinuousLinearMap.apply ℝ (HSpace n) (eR k)).contDiff.contDiffAt.comp u₀ hdφ_at).comp (x₀, u₀) contDiffAt_snd
      have hdI : ContDiffAt ℝ ∞ (fun p : HSpace n × HChartSpace d => fderiv ℝ φ p.2 (eI k)) (x₀, u₀) :=
        ((ContinuousLinearMap.apply ℝ (HSpace n) (eI k)).contDiff.contDiffAt.comp u₀ hdφ_at).comp (x₀, u₀) contDiffAt_snd
      have hre := contDiffAt_hip hdiff_sub hdR
      have him := contDiffAt_hip hdiff_sub hdI
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hre).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ him).mul contDiffAt_const)
    have hG_smooth : ContDiffAt ℝ ∞ G (x₀, u₀) := contDiffAt_fst.prodMk hF_smooth
    let D₀ : HChartSpace d →L[ℝ] HSpace n := fderiv ℝ φ u₀
    let DF_lin : (HSpace n × HChartSpace d) →ₗ[ℝ] HChartSpace d :=
      { toFun := fun dp k =>
          ((hip (dp.1 - D₀ dp.2) (D₀ (eR k)) : ℝ) : ℂ) +
          ((hip (dp.1 - D₀ dp.2) (D₀ (eI k)) : ℝ) : ℂ) * Complex.I
        map_add' := fun a b => by
          funext k
          have hsub : (a.1 + b.1) - D₀ (a.2 + b.2) = (a.1 - D₀ a.2) + (b.1 - D₀ b.2) := by
            rw [map_add]; abel
          apply Complex.ext
          · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.add_re, Complex.ofReal_re,
              Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
            rw [hsub, hip_comm, hip_add_right, hip_comm (D₀ (eR k)), hip_comm (D₀ (eR k))]
          · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.add_im, Complex.ofReal_im,
              Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, zero_add, add_zero]
            rw [hsub, hip_comm, hip_add_right, hip_comm (D₀ (eI k)), hip_comm (D₀ (eI k))]
        map_smul' := fun c a => by
          funext k
          have hsub : (c • a.1) - D₀ (c • a.2) = c • (a.1 - D₀ a.2) := by
            rw [map_smul, smul_sub]
          apply Complex.ext
          · simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul,
              Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              mul_zero, zero_mul, sub_zero, add_zero]
            rw [hsub, hip_comm, hip_smul_right, hip_comm (D₀ (eR k))]
          · simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul,
              Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              mul_zero, zero_mul, mul_one, zero_add, add_zero]
            rw [hsub, hip_comm, hip_smul_right, hip_comm (D₀ (eI k))] }
    let DF : (HSpace n × HChartSpace d) →L[ℝ] HChartSpace d := LinearMap.toContinuousLinearMap DF_lin
    let DG_lin : (HSpace n × HChartSpace d) →ₗ[ℝ] (HSpace n × HChartSpace d) :=
      (LinearMap.fst ℝ (HSpace n) (HChartSpace d)).prod DF_lin
    have hDG_inj : Function.Injective DG_lin := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨dy, du⟩ h0
      have hdy : dy = 0 := congrArg Prod.fst h0
      subst hdy
      have hdu_k : ∀ k : Fin d, hip (-(D₀ du)) (D₀ (eR k)) = 0 ∧ hip (-(D₀ du)) (D₀ (eI k)) = 0 := by
        intro k
        have hk := congrFun (congrArg Prod.snd h0) k
        have hre := congrArg Complex.re hk
        have him := congrArg Complex.im hk
        simpa [DG_lin, DF_lin] using And.intro hre him
      have hdu_expand : du = ∑ k : Fin d, ((du k).re • eR k + (du k).im • eI k) := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp only [Pi.add_apply, Pi.smul_apply, eR, eI, Pi.single_eq_same, Complex.real_smul, mul_one]
          exact (Complex.re_add_im (du j)).symm
        · intro k _ hkj; simp [eR, eI, Pi.single_eq_of_ne (Ne.symm hkj)]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hD0_sq : hnsq (D₀ du) = 0 := by
        have h1 : hip (D₀ du) (D₀ du) = ∑ k : Fin d,
            ((du k).re * hip (D₀ du) (D₀ (eR k)) + (du k).im * hip (D₀ du) (D₀ (eI k))) := by
          conv_lhs => arg 2; rw [hdu_expand, map_sum]
          rw [hip_sum_right]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_add, map_smul, map_smul, hip_add_right, hip_smul_right, hip_smul_right]
        change hip (D₀ du) (D₀ du) = 0
        rw [h1]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hR : hip (D₀ du) (D₀ (eR k)) = 0 := by have := (hdu_k k).1; rw [hip_neg_left] at this; linarith
        have hI : hip (D₀ du) (D₀ (eI k)) = 0 := by have := (hdu_k k).2; rw [hip_neg_left] at this; linarith
        rw [hR, hI]; ring
      have hdu0 : du = 0 := hinj u₀ hu₀ (by rw [hnsq_eq_zero_iff.mp hD0_sq, map_zero])
      exact Prod.ext rfl hdu0
    have hDG_bij : Function.Bijective DG_lin :=
      ⟨hDG_inj, LinearMap.injective_iff_surjective.mp hDG_inj⟩
    let DG_equiv : (HSpace n × HChartSpace d) ≃L[ℝ] (HSpace n × HChartSpace d) :=
      (LinearEquiv.ofBijective DG_lin hDG_bij).toContinuousLinearEquiv
    have hsub_fderiv : HasFDerivAt (fun p : HSpace n × HChartSpace d => p.1 - φ p.2)
        ((ContinuousLinearMap.fst ℝ (HSpace n) (HChartSpace d)) -
         D₀.comp (ContinuousLinearMap.snd ℝ (HSpace n) (HChartSpace d))) (x₀, u₀) := by
      have h1 : HasFDerivAt (fun p : HSpace n × HChartSpace d => p.1)
          (ContinuousLinearMap.fst ℝ (HSpace n) (HChartSpace d)) (x₀, u₀) := hasFDerivAt_fst
      have h2s : HasFDerivAt (fun p : HSpace n × HChartSpace d => p.2)
          (ContinuousLinearMap.snd ℝ (HSpace n) (HChartSpace d)) (x₀, u₀) := hasFDerivAt_snd
      have hφ_fd : HasFDerivAt φ D₀ u₀ := (hφ_at.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun p : HSpace n × HChartSpace d => φ p.2)
          (D₀.comp (ContinuousLinearMap.snd ℝ (HSpace n) (HChartSpace d))) (x₀, u₀) := by
        change HasFDerivAt (φ ∘ fun p : HSpace n × HChartSpace d => p.2) _ (x₀, u₀)
        exact hφ_fd.comp (x₀, u₀) h2s
      exact h1.sub h2
    have hF_fderiv : HasFDerivAt F DF (x₀, u₀) := by
      have hDF_pi : DF = ContinuousLinearMap.pi
          (fun k => (ContinuousLinearMap.proj (R := ℝ) k).comp DF) := by
        apply ContinuousLinearMap.ext; intro dp; funext k; rfl
      rw [hDF_pi, hasFDerivAt_pi]
      intro k
      have hdR_diff : DifferentiableAt ℝ (fun p : HSpace n × HChartSpace d => fderiv ℝ φ p.2 (eR k)) (x₀, u₀) :=
        (((ContinuousLinearMap.apply ℝ (HSpace n) (eR k)).contDiff.contDiffAt.comp u₀ hdφ_at).comp
          (x₀, u₀) contDiffAt_snd).differentiableAt (by simp)
      have hdI_diff : DifferentiableAt ℝ (fun p : HSpace n × HChartSpace d => fderiv ℝ φ p.2 (eI k)) (x₀, u₀) :=
        (((ContinuousLinearMap.apply ℝ (HSpace n) (eI k)).contDiff.contDiffAt.comp u₀ hdφ_at).comp
          (x₀, u₀) contDiffAt_snd).differentiableAt (by simp)
      have hre := hasFDerivAt_hip_of_zero hsub_fderiv hdR_diff.hasFDerivAt (by simp [hφu₀])
      have him := hasFDerivAt_hip_of_zero hsub_fderiv hdI_diff.hasFDerivAt (by simp [hφu₀])
      have hcomb := (Complex.ofRealCLM.hasFDerivAt.comp (x₀, u₀) hre).add
        ((Complex.ofRealCLM.hasFDerivAt.comp (x₀, u₀) him).mul_const Complex.I)
      have hclm_eq : (ContinuousLinearMap.proj (R := ℝ) k).comp DF =
          Complex.ofRealCLM.comp
            ((hipCLM (fderiv ℝ φ u₀ (eR k))).comp
              (ContinuousLinearMap.fst ℝ (HSpace n) (HChartSpace d) -
               D₀.comp (ContinuousLinearMap.snd ℝ (HSpace n) (HChartSpace d)))) +
          Complex.I • (Complex.ofRealCLM.comp
            ((hipCLM (fderiv ℝ φ u₀ (eI k))).comp
              (ContinuousLinearMap.fst ℝ (HSpace n) (HChartSpace d) -
               D₀.comp (ContinuousLinearMap.snd ℝ (HSpace n) (HChartSpace d))))) := by
        apply ContinuousLinearMap.ext; intro dp
        have hhip_sub : ∀ v : HSpace n, hip (dp.1 - D₀ dp.2) v = hip dp.1 v - hip (D₀ dp.2) v := fun v => by
          rw [sub_eq_add_neg, hip_comm, hip_add_right, hip_comm, hip_comm v (-D₀ dp.2), hip_neg_left]; ring
        apply Complex.ext
        · simp [DF, DF_lin, hipCLM, D₀, hhip_sub]
        · simp [DF, DF_lin, hipCLM, D₀, hhip_sub]
      rw [hclm_eq]
      exact hcomb.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hG_fderiv : HasFDerivAt G (DG_equiv : (HSpace n × HChartSpace d) →L[ℝ] (HSpace n × HChartSpace d)) (x₀, u₀) := by
      have heq : (DG_equiv : (HSpace n × HChartSpace d) →L[ℝ] (HSpace n × HChartSpace d)) =
          (ContinuousLinearMap.fst ℝ (HSpace n) (HChartSpace d)).prod DF := by
        apply ContinuousLinearMap.ext; intro p; rfl
      rw [heq]
      exact hasFDerivAt_fst.prodMk hF_fderiv
    let invG := hG_smooth.localInverse hG_fderiv (by simp)
    have hinvG_smooth : ContDiffAt ℝ ∞ invG (x₀, 0) := by
      have hG0 : G (x₀, u₀) = (x₀, 0) := Prod.ext rfl (by
        funext k; apply Complex.ext <;> simp [G, F, hφu₀, hip])
      rw [← hG0]
      exact hG_smooth.to_localInverse hG_fderiv (by simp)
    have hinvG_left : ∀ᶠ p in 𝓝 (x₀, u₀), invG (G p) = p :=
      (hG_smooth.hasStrictFDerivAt' hG_fderiv (by simp)).eventually_left_inverse
    have hinvG_ev_smooth : ∀ᶠ q in 𝓝 (x₀, (0 : HChartSpace d)), ContDiffAt ℝ 2 invG q :=
      (hinvG_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)
    let uMap : HSpace n → HChartSpace d := fun y => (invG (y, 0)).2
    have hx₀W₀ : x₀ ∈ W₀ := ⟨x₀, hx₀, by simpa using hρ_pos⟩
    have hret_at : ContinuousAt ret x₀ := (hret_cont x₀ hx₀W₀).continuousAt (hW₀_open.mem_nhds hx₀W₀)
    have hret_in_V : ∀ᶠ y in 𝓝 x₀, ret y ∈ V :=
      hret_at (by rw [hret_self x₀ hx₀]; exact hV.mem_nhds hx₀V)
    have hu_cont : ContinuousAt (fun y => h (ret y)) x₀ := by
      have h1 : ContinuousWithinAt h (X ∩ V) (ret x₀) := by rw [hret_self x₀ hx₀]; exact hhcont x₀ ⟨hx₀, hx₀V⟩
      have h2 : Filter.Tendsto ret (𝓝 x₀) (𝓝[X ∩ V] (ret x₀)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hret_at.tendsto, ?_⟩
        filter_upwards [hret_in_V] with y hyV
        exact ⟨hret_mem y, hyV⟩
      exact h1.tendsto.comp h2
    have hpair_tend : Filter.Tendsto (fun y => (y, h (ret y))) (𝓝 x₀) (𝓝 (x₀, u₀)) := by
      rw [nhds_prod_eq]
      exact tendsto_id.prodMk (by simpa [hret_self x₀ hx₀, hhu₀] using hu_cont.tendsto)
    have hpair0_tend : Filter.Tendsto (fun y => (y, (0 : HChartSpace d))) (𝓝 x₀) (𝓝 (x₀, 0)) := by
      rw [nhds_prod_eq]
      exact tendsto_id.prodMk tendsto_const_nhds
    have hev_all : ∀ᶠ y in 𝓝 x₀,
        y ∈ W₀ ∧ ret y ∈ V ∧ h (ret y) ∈ U ∧
        invG (G (y, h (ret y))) = (y, h (ret y)) ∧
        ContDiffAt ℝ 2 invG (y, 0) := by
      have h1 : ∀ᶠ y in 𝓝 x₀, y ∈ W₀ := hW₀_open.mem_nhds hx₀W₀
      have h3 : ∀ᶠ y in 𝓝 x₀, h (ret y) ∈ U :=
        hu_cont (by dsimp only; rw [hret_self x₀ hx₀, hhu₀]; exact hhol.1.mem_nhds hu₀)
      have h4 : ∀ᶠ y in 𝓝 x₀, invG (G (y, h (ret y))) = (y, h (ret y)) := hpair_tend hinvG_left
      have h5 : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 invG (y, 0) := hpair0_tend hinvG_ev_smooth
      exact h1.and (hret_in_V.and (h3.and (h4.and h5)))
    obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
    refine ⟨r, hr_pos, fun y hy => (hball y hy).1, fun y hy => ?_⟩
    have hball_eq : ∀ z ∈ Metric.ball x₀ r, uMap z = h (ret z) ∧ φ (uMap z) = ret z := by
      intro z hz
      obtain ⟨_, hzV, hzuU, hinv_eq, _⟩ := hball z hz
      have hz_img : ret z ∈ φ '' U := by rw [himg]; exact ⟨hret_mem z, hzV⟩
      obtain ⟨uz, huzU, hφuz⟩ := hz_img
      have hhz : h (ret z) = uz := by rw [← hφuz]; exact hhinv uz huzU
      have hφhz : φ (h (ret z)) = ret z := by rw [hhz, hφuz]
      have horth : ∀ v : HChartSpace d, hip (z - φ (h (ret z))) (fderiv ℝ φ (h (ret z)) v) = 0 := by
        intro v
        have hdiff_z : HasFDerivAt φ (fderiv ℝ φ (h (ret z))) (h (ret z)) :=
          (((hφ_smooth _ hzuU).contDiffAt (hhol.1.mem_nhds hzuU)).differentiableAt (by simp)).hasFDerivAt
        have hd0 := hasDerivAt_hnsq_sub hdiff_z z (v := v)
        have hlocmin : IsLocalMin (fun s : ℝ => hnsq (z - φ (h (ret z) + s • v))) 0 := by
          have hc : ContinuousAt (fun s : ℝ => h (ret z) + s • v) 0 :=
            (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
          have hevU : ∀ᶠ s in 𝓝 (0 : ℝ), h (ret z) + s • v ∈ U :=
            hc.preimage_mem_nhds (by simpa using hhol.1.mem_nhds hzuU)
          filter_upwards [hevU] with s hs
          simpa [hφhz] using hret_min z (hhol.2.2 _ hs).2
        have h0 := hlocmin.hasDerivAt_eq_zero hd0
        linarith
      have hFz : F (z, h (ret z)) = 0 := by
        funext k; apply Complex.ext <;> simp [F, horth]
      have hGz : G (z, h (ret z)) = (z, 0) := Prod.ext rfl hFz
      have hu_eq : uMap z = h (ret z) := by
        dsimp only [uMap]
        rw [← hGz, hinv_eq]
      exact ⟨hu_eq, by rw [hu_eq, hφhz]⟩
    have huMap_inU : uMap y ∈ U := by rw [(hball_eq y hy).1]; exact (hball y hy).2.2.1
    have huMap_smooth : ContDiffAt ℝ 2 uMap y :=
      contDiffAt_snd.comp y
        ((hball y hy).2.2.2.2.comp y (contDiffAt_id.prodMk contDiffAt_const))
    have hret_ev : ret =ᶠ[𝓝 y] fun t => φ (uMap t) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact (hball_eq z hz).2.symm
    have hret_sm : ContDiffAt ℝ 2 ret y :=
      (((hφ_smooth _ huMap_inU).contDiffAt (hhol.1.mem_nhds huMap_inU)).of_le
        (WithTop.coe_le_coe.mpr le_top) |>.comp y huMap_smooth).congr_of_eventuallyEq hret_ev
    exact ⟨hret_sm, U, g, uMap, hhol, huMap_inU, huMap_smooth, hret_ev⟩
  choose rad hrad_pos hrad_sub hrad_prop using hloc
  let W : Set (HSpace n) := ⋃ x₀ : X, Metric.ball x₀.1 (rad x₀)
  have hW_open : IsOpen W := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hXW : X ⊆ W := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad_pos ⟨x, hx⟩)⟩
  refine ⟨W, ret, hW_open, hXW, fun y _ => hret_mem y, hret_self, ?_, ?_⟩
  · intro y hy
    obtain ⟨x₀, hx₀⟩ := Set.mem_iUnion.mp hy
    exact (hrad_prop x₀ y hx₀).1
  · intro y hy
    obtain ⟨x₀, hx₀⟩ := Set.mem_iUnion.mp hy
    exact (hrad_prop x₀ y hx₀).2

end SmoothTubularRetraction

section SimplexStokes

open StokesHelpers

/-- Simplex period only depends on a smooth extension agreeing on `BarySimplex j`. -/
private lemma simplexPeriod_eq_of_eqOn {n j : ℕ} (ωf : AmbientForm (HSpace n) j)
    {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s) {g : Param j → HSpace n}
    (heq : ∀ t : BarySimplex j, g (fun i => t.val i.succ) = s t) :
    simplexPeriod ωf s = ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex j, ωf (g x) (fun i => fderiv ℝ g x (Pi.single i (1 : ℝ))) := by
  unfold simplexPeriod
  refine setIntegral_congr_ae (PlotRank.closed_domain j).measurableSet ?_
  have hinside : ∀ᵐ x ∂volume, x ∈ OMA.S_wp_hodge_conjecture.stdSimplex j →
      x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j) :=
    (ae_restrict_iff' (PlotRank.closed_domain j).measurableSet).mp PlotRank.inside_ae
  filter_upwards [hinside] with x hxin hxmem
  have hx : x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j) := hxin hxmem
  have hev : simplexExtension s =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    have hys : y ∈ OMA.S_wp_hodge_conjecture.stdSimplex j := interior_subset hy
    let t : BarySimplex j :=
      ⟨Fin.cons (1 - ∑ i : Fin j, y i) y,
        ⟨fun i => by
          refine Fin.cases ?_ ?_ i
          · simp only [Fin.cons_zero]; linarith [hys.2]
          · intro r; simp only [Fin.cons_succ]; exact hys.1 r,
         by rw [Fin.sum_univ_succ]; simp⟩⟩
    have hy_eq : (fun i : Fin j => t.val i.succ) = y := by funext i; simp [t]
    have h1 : simplexExtension s y = s t := by
      have hspec := Classical.choose_spec hs
      have hdef : simplexExtension s = Classical.choose hs := dif_pos hs
      rw [hdef, ← hy_eq]; exact hspec.2 t
    have h2 : g y = s t := by rw [← hy_eq]; exact heq t
    rw [h1, h2]
  rw [hev.eq_of_nhds, hev.fderiv_eq]

/-- Pulling back `η` by the smooth retraction `ret` preserves periods of smooth simplices in `X`. -/
private lemma simplexPeriod_pullback_ret {n j : ℕ} {X W : Set (HSpace n)}
    {ret : HSpace n → HSpace n} (hXW : X ⊆ W)
    (hret_self : ∀ x ∈ X, ret x = x) (hret_sm : ∀ y ∈ W, ContDiffAt ℝ 2 ret y)
    (η : AmbientForm (HSpace n) j) {s : Simplex j (HSpace n)}
    (hsX : ∀ t, s t ∈ X) (hs : IsSmoothSimplex s) :
    simplexPeriod (fun y => (η (ret y)).compContinuousLinearMap (fderiv ℝ ret y)) s =
      simplexPeriod η s := by
  unfold simplexPeriod
  refine setIntegral_congr_ae (PlotRank.closed_domain j).measurableSet ?_
  have hinside : ∀ᵐ x ∂volume, x ∈ OMA.S_wp_hodge_conjecture.stdSimplex j →
      x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j) :=
    (ae_restrict_iff' (PlotRank.closed_domain j).measurableSet).mp PlotRank.inside_ae
  filter_upwards [hinside] with x hxin hxmem
  have hx : x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j) := hxin hxmem
  have hspec := Classical.choose_spec hs
  have hdef : simplexExtension s = Classical.choose hs := dif_pos hs
  have hmem : ∀ y ∈ OMA.S_wp_hodge_conjecture.stdSimplex j, simplexExtension s y ∈ X := by
    intro y hy
    let t : BarySimplex j :=
      ⟨Fin.cons (1 - ∑ i : Fin j, y i) y,
        ⟨fun i => by
          refine Fin.cases ?_ ?_ i
          · simp only [Fin.cons_zero]; linarith [hy.2]
          · intro r; simp only [Fin.cons_succ]; exact hy.1 r,
         by rw [Fin.sum_univ_succ]; simp⟩⟩
    have hy_eq : (fun i : Fin j => t.val i.succ) = y := by funext i; simp [t]
    rw [hdef, ← hy_eq, hspec.2 t]
    exact hsX t
  have hxX : simplexExtension s x ∈ X := hmem x (interior_subset hx)
  have hev : (fun y => ret (simplexExtension s y)) =ᶠ[𝓝 x] simplexExtension s := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact hret_self _ (hmem y (interior_subset hy))
  have hdiff_g : DifferentiableAt ℝ (simplexExtension s) x := by
    rw [hdef]; exact (hspec.1 1).differentiable (by simp) x
  have hdiff_ret : DifferentiableAt ℝ ret (simplexExtension s x) :=
    (hret_sm _ (hXW hxX)).differentiableAt (by simp)
  have hfderiv_eq : (fderiv ℝ ret (simplexExtension s x)).comp (fderiv ℝ (simplexExtension s) x) =
      fderiv ℝ (simplexExtension s) x := by
    rw [← fderiv_comp x hdiff_ret hdiff_g]
    exact hev.fderiv_eq
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hret_self _ hxX]
  congr 1
  funext i
  exact congrFun (congrArg DFunLike.coe hfderiv_eq) (Pi.single i (1 : ℝ))

/-- Multilinear alternation identity for face 0 of `stdSimplex (j + 1)`. -/
private lemma alt_face0_identity {j : ℕ} (A : Param (j + 1) [⋀^Fin j]→L[ℝ] ℂ) :
    A (fun r : Fin j => Pi.single r.succ (1 : ℝ) - Pi.single 0 (1 : ℝ)) =
      ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.val • A (fun r : Fin j => Pi.single (k.succAbove r) (1 : ℝ)) := by
  let e (i : Fin (j + 1)) : Param (j + 1) := Pi.single i (1 : ℝ)
  change A (fun r : Fin j => e r.succ - e 0) =
    ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.val • A (fun r : Fin j => e (k.succAbove r))
  have hexp : (fun r : Fin j => e r.succ - e 0) =
      fun r : Fin j => ∑ b : Bool, if b = true then e r.succ else -(e 0) := by
    funext r; simp [sub_eq_add_neg]
  rw [hexp]
  have hms := A.toAlternatingMap.toMultilinearMap.map_sum_finset
    (fun r (b : Bool) => if b = true then e r.succ else -(e 0)) (fun _ => Finset.univ)
  change A.toAlternatingMap.toMultilinearMap
      (fun r => ∑ b ∈ Finset.univ, if b = true then e r.succ else -(e 0)) = _
  rw [hms]
  have hpi : Fintype.piFinset (fun _ : Fin j => (Finset.univ : Finset Bool)) = Finset.univ := by
    ext f; simp
  rw [hpi]
  let idxFn (k : Fin (j + 1)) : Fin j → Bool :=
    Fin.cases (fun _ => true) (fun p r => decide (r ≠ p)) k
  have hidx_inj : Function.Injective idxFn := by
    intro k₁ k₂
    refine Fin.cases ?_ ?_ k₁ <;> refine Fin.cases ?_ ?_ k₂
    · intro _; rfl
    · intro p₂ heq'
      have := congrFun heq' p₂; simp [idxFn] at this
    · intro p₁ heq'
      have := congrFun heq' p₁; simp [idxFn] at this
    · intro p₁ p₂ heq'
      congr 1
      have := congrFun heq' p₂
      simp [idxFn] at this
      exact this
  -- Rewrite sum over Finset.univ (Fin j → Bool) as sum over range of idxFn
  have hsum_eq : (∑ f : Fin j → Bool, A.toAlternatingMap.toMultilinearMap (fun r => if f r then e r.succ else -(e 0))) =
      ∑ k : Fin (j + 1), A.toAlternatingMap (fun r => if idxFn k r then e r.succ else -(e 0)) := by
    rw [← Finset.sum_image (f := fun f => A.toAlternatingMap (fun r => if f r then e r.succ else -(e 0)))
      (g := idxFn) (s := Finset.univ) (fun a _ b _ h => hidx_inj h)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun f _ hnot => ?_
    have hnot0 : f ≠ fun _ => true := fun h => hnot (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h.symm⟩)
    have hnot1 : ∀ p : Fin j, f ≠ fun r => decide (r ≠ p) := fun p h =>
      hnot (Finset.mem_image.mpr ⟨p.succ, Finset.mem_univ _, h.symm⟩)
    have hex1 : ∃ p₁ : Fin j, f p₁ = false := by
      by_contra! hall; apply hnot0; funext r
      cases h : f r
      · exact (hall r h).elim
      · rfl
    obtain ⟨p₁, hp₁⟩ := hex1
    have hex2 : ∃ p₂ : Fin j, p₂ ≠ p₁ ∧ f p₂ = false := by
      by_contra! hall; apply hnot1 p₁; funext r
      by_cases hr : r = p₁
      · subst hr; simp [hp₁]
      · cases h : f r
        · exact (hall r hr h).elim
        · simp [hr]
    obtain ⟨p₂, hne, hp₂⟩ := hex2
    exact A.toAlternatingMap.map_eq_zero_of_eq _ (i := p₁) (j := p₂) (by simp [hp₁, hp₂]) hne.symm
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Fin.cases ?_ ?_ k
  · simp [idxFn]
  · intro p
    let v : Fin j → Param (j + 1) := Function.update (fun r => e r.succ) p (e 0)
    have hupd : (fun r => if idxFn p.succ r then e r.succ else -(e 0)) =
        Function.update v p (-(v p)) := by
      funext r
      by_cases hr : r = p
      · subst hr; simp [idxFn, v]
      · simp [idxFn, v, hr]
    rw [hupd, A.toAlternatingMap.map_update_neg]
    -- Slide e 0 from slot 0 to slot p via adjacent swaps
    let u (m : ℕ) (r : Fin j) : Param (j + 1) :=
      if r.val < m then e r.succ
      else if r.val = m then e 0
      else if r.val ≤ p.val then e r.castSucc
      else e r.succ
    have hu_step : ∀ m : ℕ, m < p.val →
        A.toAlternatingMap (u (m + 1)) = - A.toAlternatingMap (u m) := by
      intro m hmp
      let i₁ : Fin j := ⟨m, by omega⟩
      let i₂ : Fin j := ⟨m + 1, by omega⟩
      have hne : i₁ ≠ i₂ := fun h => by have := congrArg Fin.val h; simp [i₁, i₂] at this
      have hsw : u (m + 1) = (u m) ∘ Equiv.swap i₁ i₂ := by
        funext r
        by_cases h1 : r = i₁
        · subst h1
          simp only [Function.comp_apply, Equiv.swap_apply_left, u, i₁, i₂]
          have hc1 : m < m + 1 := by omega
          have hc2 : ¬ m + 1 < m := by omega
          have hc3 : m + 1 ≠ m := by omega
          have hc4 : m + 1 ≤ p.val := by omega
          simp only [hc1, hc2, hc3, hc4, ↓reduceIte]
          rfl
        · by_cases h2 : r = i₂
          · subst h2
            simp only [Function.comp_apply, Equiv.swap_apply_right, u, i₁, i₂]
            have hc1 : ¬ m + 1 < m + 1 := by omega
            have hc2 : ¬ m < m := by omega
            simp only [hc1, hc2, ↓reduceIte]
          · have h1v : r.val ≠ m := fun h => h1 (Fin.ext h)
            have h2v : r.val ≠ m + 1 := fun h => h2 (Fin.ext h)
            simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, u]
            by_cases hlt : r.val < m
            · have hlt' : r.val < m + 1 := by omega
              simp [hlt, hlt']
            · have hlt' : ¬ r.val < m + 1 := by omega
              simp [hlt, hlt', h1v, h2v]
      rw [hsw, A.toAlternatingMap.map_swap (u m) hne]
    have hu_ind : ∀ m : ℕ, m ≤ p.val →
        A.toAlternatingMap (u m) = (-1 : ℝ) ^ m • A.toAlternatingMap (u 0) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [hu_step m (by omega), ih (by omega), pow_succ]
        rw [mul_comm, mul_smul, neg_one_smul]
    have hu_top : u p.val = v := by
      funext r
      by_cases hr : r = p
      · subst hr; simp [u, v]
      · have hrv : r.val ≠ p.val := fun h => hr (Fin.ext h)
        by_cases hlt : r.val < p.val
        · simp [u, v, hr, hlt]
        · have hgt : ¬ r ≤ p := by rw [Fin.le_def]; omega
          simp [u, v, hr, hlt, hrv, hgt]
    have hu_bot : u 0 = fun r : Fin j => e (p.succ.succAbove r) := by
      funext r
      by_cases h0 : r.val = 0
      · have hr0 : r = ⟨0, by omega⟩ := Fin.ext h0
        have hsa : p.succ.succAbove r = 0 := by
          apply Fin.ext; rw [skip_val]; simp only [Fin.val_succ, Fin.val_zero]; split_ifs <;> omega
        simp [u, h0, hsa]
      · by_cases hle : r ≤ p
        · have hsa : p.succ.succAbove r = r.castSucc := by
            have hlev : r.val ≤ p.val := hle
            apply Fin.ext; rw [skip_val]; simp only [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
          simp [u, h0, hle, hsa]
        · have hsa : p.succ.succAbove r = r.succ := by
            have hlev : ¬ r.val ≤ p.val := hle
            apply Fin.ext; rw [skip_val]; simp only [Fin.val_succ]; split_ifs <;> omega
          simp [u, h0, hle, hsa]
    rw [Function.update_eq_self, ← hu_top, hu_ind p.val le_rfl, hu_bot, Fin.val_succ, pow_succ]
    change -((-1 : ℝ) ^ p.val • A (fun r => e (p.succ.succAbove r))) =
      ((-1 : ℝ) ^ p.val * -1) • A (fun r => e (p.succ.succAbove r))
    rw [mul_comm, mul_smul, neg_one_smul]

/-- Standard simplex membership splits cleanly under `Fin.insertNth`. -/
private lemma mem_stdSimplex_insertNth_iff {j : ℕ} (k : Fin (j + 1)) (r : ℝ) (u : Param j) :
    k.insertNth (α := fun _ => ℝ) r u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (j + 1) ↔
      u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j ∧ r ∈ Set.Icc 0 (1 - ∑ i : Fin j, u i) := by
  have hsum : ∑ i : Fin (j + 1), k.insertNth (α := fun _ => ℝ) r u i = r + ∑ i : Fin j, u i := by
    rw [Fin.sum_univ_succAbove _ k, Fin.insertNth_apply_same]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Fin.insertNth_apply_succAbove (α := fun _ => ℝ) k r u i
  constructor
  · intro ⟨hnn, hle⟩
    have hr0 : 0 ≤ r := by simpa using hnn k
    have hu0 : ∀ i : Fin j, 0 ≤ u i := fun i => by
      simpa [Fin.insertNth_apply_succAbove] using hnn (k.succAbove i)
    rw [hsum] at hle
    exact ⟨⟨hu0, by linarith⟩, ⟨hr0, by linarith⟩⟩
  · rintro ⟨⟨hu0, _⟩, ⟨hr0, hr1⟩⟩
    refine ⟨fun i => ?_, by rw [hsum]; linarith⟩
    refine k.succAboveCases ?_ ?_ i
    · simpa using hr0
    · intro l; simpa [Fin.insertNth_apply_succAbove] using hu0 l

/-- Volume-preserving reflection on `stdSimplex (m + 1)` exchanging coordinate 0 with `1 - ∑ u`. -/
private lemma setIntegral_stdSimplex_reflect {m : ℕ} (F : Param (m + 1) → ℂ)
    (hF : ContinuousOn F (OMA.S_wp_hodge_conjecture.stdSimplex (m + 1))) :
    ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex (m + 1), F (Function.update u 0 (1 - ∑ i : Fin (m + 1), u i)) =
      ∫ v in OMA.S_wp_hodge_conjecture.stdSimplex (m + 1), F v := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hsymm : MeasurePreserving e.symm volume volume := hmp.symm
  have hpre : e.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (m + 1) =
      {p : ℝ × Param m | p.2 ∈ OMA.S_wp_hodge_conjecture.stdSimplex m ∧ p.1 ∈ Set.Icc 0 (1 - ∑ i : Fin m, p.2 i)} := by
    ext ⟨r, w⟩
    exact mem_stdSimplex_insertNth_iff (0 : Fin (m + 1)) r w
  have hcomp_std : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) := by
    refine (isCompact_closedBall (0 : Param (m + 1)) 1).of_isClosed_subset (PlotRank.closed_domain (m + 1)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
    calc x i ≤ ∑ r : Fin (m + 1), x r := Finset.single_le_sum (fun r _ => hx.1 r) (Finset.mem_univ i)
      _ ≤ 1 := hx.2
  have hT_maps : MapsTo (fun u : Param (m + 1) => Function.update u 0 (1 - ∑ i : Fin (m + 1), u i))
      (OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) (OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) := by
    intro u hu
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi; simp only [Function.update_self]; linarith [hu.2]
      · simp only [Function.update_of_ne hi]; exact hu.1 i
    · have hsum : ∑ i : Fin (m + 1), Function.update u 0 (1 - ∑ r : Fin (m + 1), u r) i = 1 - u 0 := by
        rw [Fin.sum_univ_succ, Function.update_self]
        have htail : ∑ i : Fin m, Function.update u 0 (1 - ∑ r : Fin (m + 1), u r) i.succ =
            ∑ i : Fin m, u i.succ := Finset.sum_congr rfl fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ _
        rw [htail]
        have hfull := Fin.sum_univ_succ (f := u)
        linarith
      rw [hsum]; linarith [hu.1 0]
  have hT_cont : Continuous (fun u : Param (m + 1) => Function.update u 0 (1 - ∑ i : Fin (m + 1), u i)) := by
    apply continuous_pi; intro i
    by_cases hi : i = 0
    · subst hi; simp only [Function.update_self]
      exact continuous_const.sub (continuous_finsetSum _ fun r _ => continuous_apply r)
    · simp only [Function.update_of_ne hi]; exact continuous_apply i
  have hFT_cont : ContinuousOn (fun u => F (Function.update u 0 (1 - ∑ i : Fin (m + 1), u i)))
      (OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) := hF.comp hT_cont.continuousOn hT_maps
  have hint_gen : ∀ G : Param (m + 1) → ℂ, ContinuousOn G (OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) →
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex (m + 1), G u =
        ∫ w in OMA.S_wp_hodge_conjecture.stdSimplex m, ∫ r in (0 : ℝ)..(1 - ∑ i : Fin m, w i),
          G ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) r w) := by
    intro G hG
    rw [← hsymm.setIntegral_preimage_emb e.symm.measurableEmbedding G (OMA.S_wp_hodge_conjecture.stdSimplex (m + 1))]
    rw [← integral_indicator ((PlotRank.closed_domain (m + 1)).measurableSet.preimage e.symm.measurable)]
    have hintG : Integrable (Set.indicator (e.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) (fun x => G (e.symm x))) volume := by
      rw [integrable_indicator_iff ((PlotRank.closed_domain (m + 1)).measurableSet.preimage e.symm.measurable)]
      have hGint : IntegrableOn G (OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) volume := hG.integrableOn_compact hcomp_std
      exact (hsymm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hGint
    have hswap_mp : MeasurePreserving (⇑(MeasurableEquiv.prodComm : ℝ × Param m ≃ᵐ Param m × ℝ)) volume volume :=
      Measure.measurePreserving_swap
    have hcomp_sw := hswap_mp.integral_comp'
      (g := fun q : Param m × ℝ => Set.indicator (e.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) (fun x => G (e.symm x)) (q.2, q.1))
    have hswap_eq : (fun x : ℝ × Param m => Set.indicator (e.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) (fun x => G (e.symm x))
        ((MeasurableEquiv.prodComm x).2, (MeasurableEquiv.prodComm x).1)) =
        Set.indicator (e.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) (fun x => G (e.symm x)) := by
      funext ⟨r, w⟩; rfl
    rw [hswap_eq] at hcomp_sw
    rw [hcomp_sw]
    have hint_sw : Integrable (fun q : Param m × ℝ =>
        Set.indicator (e.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) (fun x => G (e.symm x)) (q.2, q.1)) volume := by
      exact (hswap_mp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp hintG
    rw [Measure.volume_eq_prod, integral_prod _ hint_sw]
    rw [← integral_indicator (PlotRank.closed_domain m).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ OMA.S_wp_hodge_conjecture.stdSimplex m
    · simp only [Set.indicator_of_mem hw]
      have hslice : ∀ r : ℝ,
          Set.indicator (e.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) (fun x => G (e.symm x)) (r, w) =
          Set.indicator (Set.Icc 0 (1 - ∑ i : Fin m, w i)) (fun r => G ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) r w)) r := by
        intro r
        by_cases hr : r ∈ Set.Icc 0 (1 - ∑ i : Fin m, w i)
        · have hm : (r, w) ∈ e.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (m + 1) := by
            rw [hpre]; exact ⟨hw, hr⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hr]; rfl
        · have hm : (r, w) ∉ e.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (m + 1) := by
            rw [hpre]; exact fun h => hr h.2
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hr]
      simp_rw [hslice]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hw.2])]
    · simp only [Set.indicator_of_notMem hw]
      have hzero : ∀ r : ℝ, Set.indicator (e.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) (fun x => G (e.symm x)) (r, w) = 0 := by
        intro r; rw [hpre]; simp [hw]
      simp [hzero]
  rw [hint_gen _ hFT_cont, hint_gen _ hF]
  refine setIntegral_congr_fun (PlotRank.closed_domain m).measurableSet fun w hw => ?_
  have heq_r : ∀ r : ℝ,
      Function.update ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) r w) 0
        (1 - ∑ i : Fin (m + 1), (0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) r w i) =
      (0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) ((1 - ∑ i : Fin m, w i) - r) w := by
    intro r
    have hsum : ∑ i : Fin (m + 1), (0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) r w i = r + ∑ i : Fin m, w i := by
      rw [Fin.sum_univ_succ, Fin.insertNth_apply_same]
      congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Function.update_self, Fin.insertNth_apply_same, hsum]; ring
    · intro l
      rw [Function.update_of_ne (Fin.succ_ne_zero l)]
      change ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) r w) ((0 : Fin (m + 1)).succAbove l) =
        ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) ((1 - ∑ i : Fin m, w i) - r) w) ((0 : Fin (m + 1)).succAbove l)
      simp only [Fin.insertNth_apply_succAbove]
  simp_rw [heq_r]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun r => F ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) r w)) (1 - ∑ i : Fin m, w i)
    (a := (0 : ℝ)) (b := 1 - ∑ i : Fin m, w i)
  simpa using hsub

/-- Change of variables identifying every hypotenuse boundary integral with face 0. -/
private lemma setIntegral_hypotenuse_eq_face0 {j : ℕ} (k : Fin (j + 1))
    (F : Param (j + 1) → ℂ) (hF : ContinuousOn F (OMA.S_wp_hodge_conjecture.stdSimplex (j + 1))) :
    ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex j, F (k.insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin j, u i) u) =
      ∫ v in OMA.S_wp_hodge_conjecture.stdSimplex j, F ((0 : Fin (j + 1)).insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin j, v i) v) := by
  refine Fin.cases ?_ ?_ k
  · rfl
  · intro p
    cases j with
    | zero => exact p.elim0
    | succ m =>
      -- Define permutation ep : Fin (m + 1) ≃ Fin (m + 1) sending p ↦ 0, r < p ↦ r + 1, r > p ↦ r
      let epFun (r : Fin (m + 1)) : Fin (m + 1) :=
        if h1 : r.val = p.val then 0
        else if h2 : r.val < p.val then ⟨r.val + 1, by omega⟩
        else r
      let epInv (r : Fin (m + 1)) : Fin (m + 1) :=
        if h1 : r.val = 0 then p
        else if h2 : r.val ≤ p.val then ⟨r.val - 1, by omega⟩
        else r
      let ep : Fin (m + 1) ≃ Fin (m + 1) :=
        { toFun := epFun
          invFun := epInv
          left_inv := fun r => by
            apply Fin.ext; dsimp [epFun, epInv]
            split_ifs <;> (simp_all; try omega)
          right_inv := fun r => by
            apply Fin.ext; dsimp [epFun, epInv]
            split_ifs <;> (simp_all; try omega) }
      let permMap : Param (m + 1) → Param (m + 1) := fun w r => w (ep r)
      have hperm_eq : permMap = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) ep.symm) := by
        funext w r
        have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) => ℝ) ep.symm w (ep r)
        simpa [permMap, MeasurableEquiv.piCongrLeft] using h.symm
      have hmp_perm : MeasurePreserving permMap volume volume := by
        rw [hperm_eq]
        exact volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ℝ) ep.symm
      have hpre_perm : permMap ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (m + 1) =
          OMA.S_wp_hodge_conjecture.stdSimplex (m + 1) := by
        ext w
        have hsum_w : ∑ i : Fin (m + 1), w (ep i) = ∑ i : Fin (m + 1), w i :=
          Equiv.sum_comp ep w
        constructor
        · intro ⟨hnn, hle⟩
          refine ⟨fun i => ?_, by rw [← hsum_w]; exact hle⟩
          have := hnn (ep.symm i); simpa [permMap] using this
        · intro ⟨hnn, hle⟩
          exact ⟨fun i => hnn (ep i), by dsimp [permMap]; rw [hsum_w]; exact hle⟩
      have hphi_eq : ∀ u : Param (m + 1),
          p.succ.insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin (m + 1), u i) u =
          (0 : Fin (m + 2)).insertNth (α := fun _ => ℝ)
            (1 - ∑ i : Fin (m + 1), permMap (Function.update u 0 (1 - ∑ r : Fin (m + 1), u r)) i)
            (permMap (Function.update u 0 (1 - ∑ r : Fin (m + 1), u r))) := by
        intro u
        let w : Param (m + 1) := Function.update u 0 (1 - ∑ r : Fin (m + 1), u r)
        have hsum_w : ∑ i : Fin (m + 1), w i = 1 - u 0 := by
          rw [Fin.sum_univ_succ]
          have h0 : w 0 = 1 - ∑ r : Fin (m + 1), u r := Function.update_self 0 _ u
          have htail : ∑ i : Fin m, w i.succ = ∑ i : Fin m, u i.succ :=
            Finset.sum_congr rfl fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ u
          rw [h0, htail, Fin.sum_univ_succ]; ring
        have hsum_pw : ∑ i : Fin (m + 1), permMap w i = 1 - u 0 := by
          dsimp [permMap]; rw [Equiv.sum_comp ep w, hsum_w]
        funext i
        refine Fin.cases ?_ ?_ i
        · rw [Fin.insertNth_apply_same, hsum_pw]
          have h0 : (0 : Fin (m + 2)) = p.succ.succAbove 0 := by
            apply Fin.ext; rw [skip_val]; simp
          rw [h0, Fin.insertNth_apply_succAbove]; ring
        · intro r
          have h1 : r.succ = (0 : Fin (m + 2)).succAbove r := rfl
          rw [h1, Fin.insertNth_apply_succAbove]
          by_cases hrp : r = p
          · subst hrp
            change r.succ.insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin (m + 1), u i) u r.succ = _
            rw [Fin.insertNth_apply_same]
            have hep : ep r = 0 := by simp [ep, epFun]
            simp [permMap, hep]
          · have hrv : r.val ≠ p.val := fun h => hrp (Fin.ext h)
            by_cases hlt : r < p
            · have hltv : r.val < p.val := hlt
              have hep : ep r = ⟨r.val + 1, by omega⟩ := by
                apply Fin.ext; simp [ep, epFun, hrv, hlt]
              have hne0 : ep r ≠ 0 := by rw [hep]; intro h; have := congrArg Fin.val h; simp at this
              have hsa : (0 : Fin (m + 2)).succAbove r = p.succ.succAbove ⟨r.val + 1, by omega⟩ := by
                apply Fin.ext; rw [Fin.succAbove_zero, skip_val]; simp only [Fin.val_succ]; split_ifs <;> omega
              rw [hsa, Fin.insertNth_apply_succAbove]
              simp only [permMap, Function.update_of_ne hne0, hep]
            · have hltv : ¬ r.val < p.val := hlt
              have hep : ep r = r := by
                apply Fin.ext; simp [ep, epFun, hrv, hlt]
              have hne0 : r ≠ 0 := by intro h; subst h; simp at hrv hltv; omega
              have hsa : (0 : Fin (m + 2)).succAbove r = p.succ.succAbove r := by
                apply Fin.ext; rw [Fin.succAbove_zero, skip_val]; simp only [Fin.val_succ]; split_ifs <;> omega
              rw [hsa, Fin.insertNth_apply_succAbove]
              simp only [permMap, hep, Function.update_of_ne hne0]
      simp_rw [hphi_eq]
      let G : Param (m + 1) → ℂ := fun v => F ((0 : Fin (m + 2)).insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin (m + 1), v i) v)
      have hΦ0_cont : Continuous (fun v : Param (m + 1) =>
          (0 : Fin (m + 2)).insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin (m + 1), v i) v) := by
        apply continuous_pi; intro i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.insertNth_apply_same]
          exact continuous_const.sub (continuous_finsetSum _ fun r _ => continuous_apply r)
        · intro r
          change Continuous (fun v : Param (m + 1) =>
            ((0 : Fin (m + 2)).insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin (m + 1), v i) v) ((0 : Fin (m + 2)).succAbove r))
          simp only [Fin.insertNth_apply_succAbove]
          exact continuous_apply r
      have hΦ0_maps : MapsTo (fun v : Param (m + 1) =>
          (0 : Fin (m + 2)).insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin (m + 1), v i) v)
          (OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) (OMA.S_wp_hodge_conjecture.stdSimplex (m + 2)) := by
        intro v hv
        rw [mem_stdSimplex_insertNth_iff]
        exact ⟨hv, ⟨by linarith [hv.2], le_rfl⟩⟩
      have hG_cont : ContinuousOn G (OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) := hF.comp hΦ0_cont.continuousOn hΦ0_maps
      have hGperm_cont : ContinuousOn (fun w => G (permMap w)) (OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)) := by
        have hpc : Continuous permMap := by
          apply continuous_pi; intro r; exact continuous_apply (ep r)
        refine hG_cont.comp hpc.continuousOn fun w hw => ?_
        rwa [← hpre_perm] at hw
      change ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex (m + 1),
          G (permMap (Function.update u 0 (1 - ∑ r : Fin (m + 1), u r))) =
        ∫ v in OMA.S_wp_hodge_conjecture.stdSimplex (m + 1), G v
      rw [setIntegral_stdSimplex_reflect (fun w => G (permMap w)) hGperm_cont]
      have hemb : MeasurableEmbedding permMap := by
        rw [hperm_eq]
        exact (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) ep.symm).measurableEmbedding
      have hch := hmp_perm.setIntegral_preimage_emb hemb G (OMA.S_wp_hodge_conjecture.stdSimplex (m + 1))
      rwa [hpre_perm] at hch

private lemma continuousAt_alt_eval {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {f : X → E [⋀^Fin m]→L[ℝ] F} {g : X → (Fin m → E)} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun t => f t (g t)) x := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Filter.Tendsto (fun t => ‖f t - f x‖ * ∏ i : Fin m, ‖g t i‖) (𝓝 x) (𝓝 0) := by
    have hfa : Filter.Tendsto (fun t => ‖f t - f x‖) (𝓝 x) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hf.tendsto
    have hga : Filter.Tendsto (fun t => ∏ i : Fin m, ‖g t i‖) (𝓝 x) (𝓝 (∏ i : Fin m, ‖g x i‖)) :=
      tendsto_finsetProd _ fun i _ => ((continuous_apply i).continuousAt.comp hg).norm.tendsto
    simpa using hfa.mul hga
  have h2 : Filter.Tendsto (fun t => ‖f x (g t) - f x (g x)‖) (𝓝 x) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((ContinuousMapClass.map_continuous (f x)).continuousAt.comp hg).tendsto
  have hsum : Filter.Tendsto
      (fun t => ‖f t - f x‖ * ∏ i : Fin m, ‖g t i‖ + ‖f x (g t) - f x (g x)‖) (𝓝 x) (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hsum
  have hsplit : f t (g t) - f x (g x) = (f t - f x) (g t) + (f x (g t) - f x (g x)) := by
    rw [ContinuousAlternatingMap.sub_apply]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add ((f t - f x).le_opNorm (g t)) le_rfl)

/-- Stokes theorem on `stdSimplex (j + 1)` for a smooth simplex in an open neighborhood `W`
where the pullback of `η` along the smooth retraction `ret` is closed. -/
private lemma stokes_smooth_simplex {n d j : ℕ} {X W : Set (HSpace n)}
    {ret : HSpace n → HSpace n} (_hW : IsOpen W)
    (hret_sm : ∀ y ∈ W, ContDiffAt ℝ 2 ret y)
    (hret_chart : ∀ y ∈ W, ∃ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n + 1) → ℂ)
      (u : HSpace n → HChartSpace d), HolLiftInto X U z ∧ u y ∈ U ∧ ContDiffAt ℝ 2 u y ∧
      ret =ᶠ[𝓝 y] fun t => projPt (z (u t)))
    {η : AmbientForm (HSpace n) j} (hη : ContDiff ℝ 1 η)
    (hclosed : ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n + 1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, ∀ v : Fin (j + 1) → HChartSpace d,
        extDeriv η (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) = 0)
    {s : Simplex (j + 1) (HSpace n)} (hsW : ∀ t, s t ∈ W) (hs : IsSmoothSimplex s) :
    period (fun y => (η (ret y)).compContinuousLinearMap (fderiv ℝ ret y))
      (boundary j (Finsupp.single s 1)) = 0 := by
  let ωf : AmbientForm (HSpace n) j := fun y => (η (ret y)).compContinuousLinearMap (fderiv ℝ ret y)
  let g : Param (j + 1) → HSpace n := simplexExtension s
  have hg_sm : ∀ r : ℕ, ContDiff ℝ r g := by
    have hdef : g = Classical.choose hs := dif_pos hs
    rw [hdef]; exact (Classical.choose_spec hs).1
  have hg_eq : ∀ t : BarySimplex (j + 1), g (fun i => t.val i.succ) = s t := by
    have hdef : g = Classical.choose hs := dif_pos hs
    rw [hdef]; exact (Classical.choose_spec hs).2
  have hg_inW : ∀ x ∈ OMA.S_wp_hodge_conjecture.stdSimplex (j + 1), g x ∈ W := by
    intro x hx
    let t : BarySimplex (j + 1) :=
      ⟨Fin.cons (1 - ∑ i : Fin (j + 1), x i) x,
        ⟨fun i => by
          refine Fin.cases ?_ ?_ i
          · simp only [Fin.cons_zero]; linarith [hx.2]
          · intro r; simp only [Fin.cons_succ]; exact hx.1 r,
         by rw [Fin.sum_univ_succ]; simp⟩⟩
    have hx_eq : (fun i : Fin (j + 1) => t.val i.succ) = x := by funext i; simp [t]
    rw [← hx_eq, hg_eq t]; exact hsW t
  let f : Param (j + 1) → HSpace n := fun x => ret (g x)
  have hf_sm : ∀ x ∈ OMA.S_wp_hodge_conjecture.stdSimplex (j + 1), ContDiffAt ℝ 2 f x := fun x hx =>
    (hret_sm (g x) (hg_inW x hx)).comp x ((hg_sm 2).contDiffAt)
  let α : AmbientForm (Param (j + 1)) j := fun x => (η (f x)).compContinuousLinearMap (fderiv ℝ f x)
  have hα_eq : ∀ x ∈ OMA.S_wp_hodge_conjecture.stdSimplex (j + 1),
      α x = (ωf (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
    intro x hx
    have hdiff_ret : DifferentiableAt ℝ ret (g x) := (hret_sm (g x) (hg_inW x hx)).differentiableAt (by simp)
    have hdiff_g : DifferentiableAt ℝ g x := (hg_sm 1).differentiable (by simp) x
    ext v
    simp only [α, ωf, f, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext i
    have hcomp := fderiv_comp x hdiff_ret hdiff_g
    exact congrFun (congrArg DFunLike.coe hcomp) (v i)
  have hα_diff : ∀ x ∈ OMA.S_wp_hodge_conjecture.stdSimplex (j + 1), DifferentiableAt ℝ α x := by
    intro x hx
    have h1 : DifferentiableAt ℝ (fun t => η (f t)) x :=
      (hη.differentiable (by simp) (f x)).comp x ((hf_sm x hx).differentiableAt (by simp))
    have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf_sm x hx).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
    exact h1.continuousAlternatingMapCompContinuousLinearMap h2
  have hα_cont : ContinuousOn α (OMA.S_wp_hodge_conjecture.stdSimplex (j + 1)) := fun x hx =>
    (hα_diff x hx).continuousAt.continuousWithinAt
  have hα_closed : ∀ x ∈ OMA.S_wp_hodge_conjecture.stdSimplex (j + 1), extDeriv α x = 0 := by
    intro x hx
    have hp := extDeriv_pullback (hη.differentiable (by simp) (f x)) (hf_sm x hx)
      (by simp : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω))
    change extDeriv α x = 0
    rw [hp]
    obtain ⟨U, z, u, hhol, huy, husm, hret_ev⟩ := hret_chart (g x) (hg_inW x hx)
    have hg_cont : ContinuousAt g x := (hg_sm 0).continuous.continuousAt
    have hf_ev : f =ᶠ[𝓝 x] fun t => projPt (z (u (g t))) := hg_cont.eventually hret_ev
    have hφ_sm : ContDiffAt ℝ ∞ (fun p => projPt (z p)) (u (g x)) :=
      (W863HolomorphicCharts.projected hhol _ huy).contDiffAt (hhol.1.mem_nhds huy)
    have hug_sm : ContDiffAt ℝ 2 (fun t => u (g t)) x :=
      husm.comp x ((hg_sm 2).contDiffAt)
    have hf_val : f x = projPt (z (u (g x))) := hf_ev.eq_of_nhds
    have hf_der : fderiv ℝ f x =
        (fderiv ℝ (fun p => projPt (z p)) (u (g x))).comp (fderiv ℝ (fun t => u (g t)) x) := by
      rw [hf_ev.fderiv_eq]
      exact fderiv_comp x (hφ_sm.differentiableAt (by simp)) (hug_sm.differentiableAt (by simp))
    ext v
    change ((extDeriv η (f x)).compContinuousLinearMap (fderiv ℝ f x)) v = 0
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hf_val, hf_der]
    exact hclosed U z hhol (u (g x)) huy (fun i => fderiv ℝ (fun t => u (g t)) x (v i))
  -- Apply extDeriv_apply at standard basis vectors e_i = Pi.single i 1
  let e (i : Fin (j + 1)) : Param (j + 1) := Pi.single i (1 : ℝ)
  let Fk (k : Fin (j + 1)) (x : Param (j + 1)) : ℂ := α x (k.removeNth e)
  have hFk_cont : ∀ k : Fin (j + 1), ContinuousOn (Fk k) (OMA.S_wp_hodge_conjecture.stdSimplex (j + 1)) := fun k => by
    have hev_cont : Continuous (fun A : Param (j + 1) [⋀^Fin j]→L[ℝ] ℂ => A (k.removeNth e)) :=
      (ContinuousAlternatingMap.apply ℝ (Param (j + 1)) ℂ (k.removeNth e)).continuous
    exact hev_cont.comp_continuousOn hα_cont
  have hFk_deriv_cont : ∀ k : Fin (j + 1),
      ContinuousOn (fun x => fderiv ℝ (Fk k) x (e k)) (OMA.S_wp_hodge_conjecture.stdSimplex (j + 1)) := by
    intro k x hx
    have hf_ev_sm : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 f t := (hf_sm x hx).eventually (by simp)
    have hη_c1 : ContinuousAt (fderiv ℝ η) (f x) := (hη.continuous_fderiv one_ne_zero).continuousAt
    have hf_c1 : ContinuousAt f x := (hf_sm x hx).continuousAt
    have hdf_c1 : ContinuousAt (fderiv ℝ f) x :=
      ((hf_sm x hx).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt
    have hd2f_c1 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x :=
      (((hf_sm x hx).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).fderiv_right
        (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt
    have hFk_eq_fderiv : (fun t => fderiv ℝ (Fk k) t (e k)) =ᶠ[𝓝 x] (fun t =>
          (fderiv ℝ η (f t) (fderiv ℝ f t (e k))) (fun r => fderiv ℝ f t (k.removeNth e r)) +
          ∑ r : Fin j, η (f t) (Function.update (fun l => fderiv ℝ f t (k.removeNth e l)) r
            ((fderiv ℝ (fderiv ℝ f) t (e k)) (k.removeNth e r)))) := by
      filter_upwards [hf_ev_sm] with t ht
      have h1 : DifferentiableAt ℝ (fun y => η (f y)) t :=
        (hη.differentiable (by simp) (f t)).comp t (ht.differentiableAt (by simp))
      have h2 : DifferentiableAt ℝ (fderiv ℝ f) t :=
        (ht.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
      have hα_t : DifferentiableAt ℝ α t := h1.continuousAlternatingMapCompContinuousLinearMap h2
      have hclm_eval : HasFDerivAt (fun y => α y (k.removeNth e))
          ((ContinuousAlternatingMap.apply ℝ (Param (j + 1)) ℂ (k.removeNth e)).comp (fderiv ℝ α t)) t :=
        (ContinuousAlternatingMap.apply ℝ (Param (j + 1)) ℂ (k.removeNth e)).hasFDerivAt.comp t hα_t.hasFDerivAt
      rw [hclm_eval.fderiv]
      change (fderiv ℝ α t (e k)) (k.removeNth e) = _
      have hfd := fderiv_continuousAlternatingMapCompContinuousLinearMap h1 h2
      change fderiv ℝ α t = _ at hfd
      rw [hfd]
      have hcomp_η : fderiv ℝ (fun y => η (f y)) t = (fderiv ℝ η (f t)).comp (fderiv ℝ f t) :=
        fderiv_comp t (hη.differentiable (by simp) (f t)) (ht.differentiableAt (by simp))
      rw [hcomp_η]
      simp [ContinuousLinearMap.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun r _ => congrArg (η (f t)) (funext fun l => ?_)
      by_cases hl : l = r <;> simp [hl]
    have hcont_rhs : ContinuousAt (fun t =>
        (fderiv ℝ η (f t) (fderiv ℝ f t (e k))) (fun r => fderiv ℝ f t (k.removeNth e r)) +
        ∑ r : Fin j, η (f t) (Function.update (fun l => fderiv ℝ f t (k.removeNth e l)) r
          ((fderiv ℝ (fderiv ℝ f) t (e k)) (k.removeNth e r)))) x := by
      have hc1 : ContinuousAt (fun t => fderiv ℝ η (f t)) x := hη_c1.comp hf_c1
      have hc2 : ContinuousAt (fun t => fderiv ℝ f t (e k)) x :=
        (ContinuousLinearMap.apply ℝ (HSpace n) (e k)).continuous.continuousAt.comp hdf_c1
      have hc3 : ContinuousAt (fun t => fderiv ℝ η (f t) (fderiv ℝ f t (e k))) x :=
        hc1.clm_apply hc2
      have hc4 : ContinuousAt (fun t => fun r : Fin j => fderiv ℝ f t (k.removeNth e r)) x :=
        continuousAt_pi.mpr fun r =>
          (ContinuousLinearMap.apply ℝ (HSpace n) (k.removeNth e r)).continuous.continuousAt.comp hdf_c1
      have hterm1 : ContinuousAt (fun t => (fderiv ℝ η (f t) (fderiv ℝ f t (e k)))
          (fun r => fderiv ℝ f t (k.removeNth e r))) x :=
        continuousAt_alt_eval hc3 hc4
      have hterm2 : ContinuousAt (fun t => ∑ r : Fin j, η (f t) (Function.update (fun l => fderiv ℝ f t (k.removeNth e l)) r
          ((fderiv ℝ (fderiv ℝ f) t (e k)) (k.removeNth e r)))) x := by
        rw [ContinuousAt]
        refine tendsto_finsetSum Finset.univ fun r _ => ?_
        have hηt : ContinuousAt (fun t => η (f t)) x := (hη.continuous.continuousAt).comp hf_c1
        have hd2k : ContinuousAt (fun t => (fderiv ℝ (fderiv ℝ f) t (e k)) (k.removeNth e r)) x :=
          ((ContinuousLinearMap.apply ℝ (HSpace n) (k.removeNth e r)).continuous.continuousAt.comp
            ((ContinuousLinearMap.apply ℝ (Param (j + 1) →L[ℝ] HSpace n) (e k)).continuous.continuousAt.comp hd2f_c1))
        have hvec : ContinuousAt (fun t => Function.update (fun l => fderiv ℝ f t (k.removeNth e l)) r
            ((fderiv ℝ (fderiv ℝ f) t (e k)) (k.removeNth e r))) x :=
          continuousAt_pi.mpr fun l => by
            by_cases hl : l = r
            · subst hl
              have heq : (fun t => Function.update (fun l => fderiv ℝ f t (k.removeNth e l)) l
                  ((fderiv ℝ (fderiv ℝ f) t (e k)) (k.removeNth e l)) l) =
                  (fun t => (fderiv ℝ (fderiv ℝ f) t (e k)) (k.removeNth e l)) :=
                funext fun t => Function.update_self l _ _
              rw [heq]; exact hd2k
            · have heq : (fun t => Function.update (fun l => fderiv ℝ f t (k.removeNth e l)) r
                  ((fderiv ℝ (fderiv ℝ f) t (e k)) (k.removeNth e r)) l) =
                  (fun t => fderiv ℝ f t (k.removeNth e l)) :=
                funext fun t => Function.update_of_ne hl _ _
              rw [heq]
              exact (ContinuousLinearMap.apply ℝ (HSpace n) (k.removeNth e l)).continuous.continuousAt.comp hdf_c1
        exact (continuousAt_alt_eval hηt hvec).tendsto
      exact hterm1.add hterm2
    exact (hcont_rhs.congr hFk_eq_fderiv.symm).continuousWithinAt
  have hcomp_std : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex (j + 1)) := by
    refine (isCompact_closedBall (0 : Param (j + 1)) 1).of_isClosed_subset (PlotRank.closed_domain (j + 1)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
    calc x i ≤ ∑ r : Fin (j + 1), x r := Finset.single_le_sum (fun r _ => hx.1 r) (Finset.mem_univ i)
      _ ≤ 1 := hx.2
  have hdiv0 : ∀ x ∈ OMA.S_wp_hodge_conjecture.stdSimplex (j + 1),
      ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.val • (fderiv ℝ (Fk k) x (e k)) = 0 := by
    intro x hx
    have h0 : extDeriv α x e = 0 := by rw [hα_closed x hx]; rfl
    rw [extDeriv_apply (hα_diff x hx) e] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (-1 : ℝ) ^ k.val • (fderiv ℝ (Fk k) x (e k)) = (-1 : ℤ) ^ k.val • (fderiv ℝ (Fk k) x (e k))
    simp [zsmul_eq_mul, Complex.real_smul]
  have hint_zero : ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.val •
      ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex (j + 1), fderiv ℝ (Fk k) x (e k) = 0 := by
    have hsum_int : ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.val •
        ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex (j + 1), fderiv ℝ (Fk k) x (e k) =
        ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex (j + 1),
          ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.val • fderiv ℝ (Fk k) x (e k) := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => (integral_smul _ _).symm
      · intro k _
        have hck : ContinuousOn (fun x => (-1 : ℝ) ^ k.val • fderiv ℝ (Fk k) x (e k))
            (OMA.S_wp_hodge_conjecture.stdSimplex (j + 1)) := fun x hx =>
          (continuous_const_smul ((-1 : ℝ) ^ k.val)).continuousAt.comp_continuousWithinAt (hFk_deriv_cont k x hx)
        exact hck.integrableOn_compact hcomp_std
    rw [hsum_int]
    rw [setIntegral_congr_fun (PlotRank.closed_domain (j + 1)).measurableSet hdiv0]
    simp
  -- Evaluate each partial-derivative integral via Fubini + 1D FTC
  have hftc_k : ∀ k : Fin (j + 1),
      ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex (j + 1), fderiv ℝ (Fk k) x (e k) =
        (∫ u in OMA.S_wp_hodge_conjecture.stdSimplex j, Fk k (k.insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin j, u i) u)) -
        (∫ u in OMA.S_wp_hodge_conjecture.stdSimplex j, Fk k (k.insertNth (α := fun _ => ℝ) 0 u)) := by
    intro k
    let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) k
    have hmp : MeasurePreserving ek volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) k
    have hsymm : MeasurePreserving ek.symm volume volume := hmp.symm
    have hpre : ek.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (j + 1) =
        {p : ℝ × Param j | p.2 ∈ OMA.S_wp_hodge_conjecture.stdSimplex j ∧ p.1 ∈ Set.Icc 0 (1 - ∑ i : Fin j, p.2 i)} := by
      ext ⟨r, u⟩; exact mem_stdSimplex_insertNth_iff k r u
    let Dk : Param (j + 1) → ℂ := fun x => fderiv ℝ (Fk k) x (e k)
    rw [← hsymm.setIntegral_preimage_emb ek.symm.measurableEmbedding Dk (OMA.S_wp_hodge_conjecture.stdSimplex (j + 1))]
    rw [← integral_indicator ((PlotRank.closed_domain (j + 1)).measurableSet.preimage ek.symm.measurable)]
    have hintDk : Integrable (Set.indicator (ek.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (j + 1)) (fun x => Dk (ek.symm x))) volume := by
      rw [integrable_indicator_iff ((PlotRank.closed_domain (j + 1)).measurableSet.preimage ek.symm.measurable)]
      exact (hsymm.integrableOn_comp_preimage ek.symm.measurableEmbedding).mpr
        ((hFk_deriv_cont k).integrableOn_compact hcomp_std)
    have hswap_mp : MeasurePreserving (⇑(MeasurableEquiv.prodComm : ℝ × Param j ≃ᵐ Param j × ℝ)) volume volume :=
      Measure.measurePreserving_swap
    have hcomp_sw := hswap_mp.integral_comp'
      (g := fun q : Param j × ℝ => Set.indicator (ek.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (j + 1)) (fun x => Dk (ek.symm x)) (q.2, q.1))
    have hswap_eq : (fun x : ℝ × Param j => Set.indicator (ek.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (j + 1)) (fun x => Dk (ek.symm x))
        ((MeasurableEquiv.prodComm x).2, (MeasurableEquiv.prodComm x).1)) =
        Set.indicator (ek.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (j + 1)) (fun x => Dk (ek.symm x)) := by
      funext ⟨r, u⟩; rfl
    rw [hswap_eq] at hcomp_sw
    rw [hcomp_sw]
    have hint_sw : Integrable (fun q : Param j × ℝ =>
        Set.indicator (ek.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (j + 1)) (fun x => Dk (ek.symm x)) (q.2, q.1)) volume :=
      (hswap_mp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp hintDk
    rw [Measure.volume_eq_prod, integral_prod _ hint_sw]
    have hcomp_std_j : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
      refine (isCompact_closedBall (0 : Param j) 1).of_isClosed_subset (PlotRank.closed_domain j) ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
      calc x i ≤ ∑ r : Fin j, x r := Finset.single_le_sum (fun r _ => hx.1 r) (Finset.mem_univ i)
        _ ≤ 1 := hx.2
    have hcont_top : ContinuousOn (fun u => Fk k (k.insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin j, u i) u))
        (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
      refine (hFk_cont k).comp ?_ (fun u hu => (mem_stdSimplex_insertNth_iff k _ u).mpr ⟨hu, ⟨by linarith [hu.2], le_rfl⟩⟩)
      apply Continuous.continuousOn; apply continuous_pi; intro i
      refine k.succAboveCases ?_ ?_ i
      · simp only [Fin.insertNth_apply_same]
        exact continuous_const.sub (continuous_finsetSum _ fun r _ => continuous_apply r)
      · intro l; simp only [Fin.insertNth_apply_succAbove]; exact continuous_apply l
    have hcont_bot : ContinuousOn (fun u => Fk k (k.insertNth (α := fun _ => ℝ) 0 u))
        (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
      refine (hFk_cont k).comp ?_ (fun u hu => (mem_stdSimplex_insertNth_iff k 0 u).mpr ⟨hu, ⟨le_rfl, by linarith [hu.2]⟩⟩)
      apply Continuous.continuousOn; apply continuous_pi; intro i
      refine k.succAboveCases ?_ ?_ i
      · simp only [Fin.insertNth_apply_same]; exact continuous_const
      · intro l; simp only [Fin.insertNth_apply_succAbove]; exact continuous_apply l
    rw [← integral_sub (hcont_top.integrableOn_compact hcomp_std_j) (hcont_bot.integrableOn_compact hcomp_std_j)]
    rw [← integral_indicator (PlotRank.closed_domain j).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j
    · simp only [Set.indicator_of_mem hu]
      have hslice : ∀ r : ℝ,
          Set.indicator (ek.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (j + 1)) (fun x => Dk (ek.symm x)) (r, u) =
          Set.indicator (Set.Icc 0 (1 - ∑ i : Fin j, u i)) (fun r => Dk (k.insertNth (α := fun _ => ℝ) r u)) r := by
        intro r
        by_cases hr : r ∈ Set.Icc 0 (1 - ∑ i : Fin j, u i)
        · have hm : (r, u) ∈ ek.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (j + 1) := by
            rw [hpre]; exact ⟨hu, hr⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hr]; rfl
        · have hm : (r, u) ∉ ek.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (j + 1) := by
            rw [hpre]; exact fun h => hr h.2
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hr]
      simp_rw [hslice]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hu.2])]
      -- 1D FTC on r ↦ Fk k (k.insertNth r u) over [0, 1 - ∑ u]
      have hline_deriv : ∀ r : ℝ, HasDerivAt (fun t : ℝ => k.insertNth (α := fun _ => ℝ) t u) (e k) r := by
        intro r
        have hlin_eq : (fun t : ℝ => k.insertNth (α := fun _ => ℝ) t u) =
            fun t : ℝ => k.insertNth (α := fun _ => ℝ) 0 u + t • e k := by
          funext t i
          refine k.succAboveCases ?_ ?_ i
          · simp [e]
          · intro l; simp [e]
        rw [hlin_eq]
        simpa using (hasDerivAt_id r).smul_const (e k)
      have hdiff_line : ∀ r ∈ Set.uIcc (0 : ℝ) (1 - ∑ i : Fin j, u i),
          HasDerivAt (fun t : ℝ => Fk k (k.insertNth (α := fun _ => ℝ) t u)) (Dk (k.insertNth (α := fun _ => ℝ) r u)) r := by
        intro r hr
        rw [Set.uIcc_of_le (by linarith [hu.2])] at hr
        have hmem : k.insertNth (α := fun _ => ℝ) r u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (j + 1) :=
          (mem_stdSimplex_insertNth_iff k r u).mpr ⟨hu, hr⟩
        have hFk_diff : DifferentiableAt ℝ (Fk k) (k.insertNth (α := fun _ => ℝ) r u) :=
          (ContinuousAlternatingMap.apply ℝ (Param (j + 1)) ℂ (k.removeNth e)).differentiableAt.comp _ (hα_diff _ hmem)
        exact hFk_diff.hasFDerivAt.comp_hasDerivAt r (hline_deriv r)
      have hderiv_eq : ∀ r ∈ Set.uIcc (0 : ℝ) (1 - ∑ i : Fin j, u i),
          deriv (fun t : ℝ => Fk k (k.insertNth (α := fun _ => ℝ) t u)) r = Dk (k.insertNth (α := fun _ => ℝ) r u) := fun r hr =>
        (hdiff_line r hr).deriv
      have hint_ivl : IntervalIntegrable (fun r => Dk (k.insertNth (α := fun _ => ℝ) r u)) volume 0 (1 - ∑ i : Fin j, u i) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (by linarith [hu.2])]
        refine (hFk_deriv_cont k).comp ?_ (fun r hr => (mem_stdSimplex_insertNth_iff k r u).mpr ⟨hu, hr⟩)
        exact (Continuous.continuousOn (continuous_pi fun i => by
          refine k.succAboveCases ?_ ?_ i
          · simp only [Fin.insertNth_apply_same]; exact continuous_id
          · intro l; simp only [Fin.insertNth_apply_succAbove]; exact continuous_const))
      have hftc := intervalIntegral.integral_deriv_eq_sub (a := (0 : ℝ)) (b := 1 - ∑ i : Fin j, u i)
        (f := fun t => Fk k (k.insertNth (α := fun _ => ℝ) t u))
        (fun r hr => (hdiff_line r hr).differentiableAt)
        (hint_ivl.congr (fun r hr => by
          have hr' : r ∈ Set.Ioc (0 : ℝ) (1 - ∑ i : Fin j, u i) := by
            rwa [Set.uIoc_of_le (by linarith [hu.2])] at hr
          have hr'' : r ∈ Set.uIcc (0 : ℝ) (1 - ∑ i : Fin j, u i) := by
            rw [Set.uIcc_of_le (by linarith [hu.2])]
            exact Set.Ioc_subset_Icc_self hr'
          exact (hderiv_eq r hr'').symm))
      rw [← intervalIntegral.integral_congr (fun r hr => hderiv_eq r hr), hftc]
    · simp only [Set.indicator_of_notMem hu]
      have hzero : ∀ r : ℝ, Set.indicator (ek.symm ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex (j + 1)) (fun x => Dk (ek.symm x)) (r, u) = 0 := by
        intro r; rw [hpre]; simp [hu]
      simp [hzero]
  -- Match the boundary integrals with simplexPeriod ωf (simplexFace s i)!
  have hface_succ : ∀ k : Fin (j + 1),
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex j, Fk k (k.insertNth (α := fun _ => ℝ) 0 u) = simplexPeriod ωf (simplexFace s k.succ) := by
    intro k
    let Φ : Param j → Param (j + 1) := fun u => k.insertNth (α := fun _ => ℝ) 0 u
    have hΦ_sm : ∀ r : ℕ, ContDiff ℝ r Φ := fun r =>
      contDiff_pi.mpr fun i => by
        refine k.succAboveCases ?_ ?_ i
        · simp_rw [Φ, Fin.insertNth_apply_same]; exact contDiff_const
        · intro l; simp_rw [Φ, Fin.insertNth_apply_succAbove]; exact contDiff_apply ℝ ℝ l
    have hΦ_eq : ∀ t : BarySimplex j, (g ∘ Φ) (fun i => t.val i.succ) = simplexFace s k.succ t := by
      intro t
      change g (Φ (fun i => t.val i.succ)) = s (_root_.stdSimplex.map k.succ.succAbove t)
      rw [← hg_eq]
      congr 1; funext i
      rw [stdSimplex_map_val_apply]
      refine k.succAboveCases ?_ ?_ i
      · simp only [Φ, Fin.insertNth_apply_same]
        symm; refine Finset.sum_eq_zero fun l _ => ?_
        rw [if_neg (Fin.succAbove_ne k.succ l)]
      · intro r
        simp only [Φ, Fin.insertNth_apply_succAbove]
        symm; rw [Finset.sum_eq_single r.succ]
        · have heq : k.succ.succAbove r.succ = (k.succAbove r).succ := by
            apply Fin.ext; simp only [Fin.val_succ]; rw [skip_val, skip_val]; simp only [Fin.val_succ]; split_ifs <;> omega
          simp [heq]
        · intro l _ hne
          have hne' : k.succ.succAbove l ≠ (k.succAbove r).succ := by
            have heq : k.succ.succAbove r.succ = (k.succAbove r).succ := by
              apply Fin.ext; simp only [Fin.val_succ]; rw [skip_val, skip_val]; simp only [Fin.val_succ]; split_ifs <;> omega
            rw [← heq]
            exact fun h => hne (Fin.succAbove_right_injective h)
          rw [if_neg hne']
        · intro h; exact absurd (Finset.mem_univ _) h
    have hsm_face : IsSmoothSimplex (simplexFace s k.succ) :=
      ⟨g ∘ Φ, fun r => (hg_sm r).comp (hΦ_sm r), hΦ_eq⟩
    rw [simplexPeriod_eq_of_eqOn ωf hsm_face hΦ_eq]
    refine setIntegral_congr_fun (PlotRank.closed_domain j).measurableSet fun u hu => ?_
    have hmem : Φ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (j + 1) :=
      (mem_stdSimplex_insertNth_iff k 0 u).mpr ⟨hu, ⟨le_rfl, by linarith [hu.2]⟩⟩
    change α (Φ u) (k.removeNth e) = ωf (g (Φ u)) (fun r => fderiv ℝ (g ∘ Φ) u (Pi.single r (1 : ℝ)))
    rw [hα_eq (Φ u) hmem]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext r
    have hdg : DifferentiableAt ℝ g (Φ u) := (hg_sm 1).differentiable (by simp) (Φ u)
    have hdΦ : DifferentiableAt ℝ Φ u := (hΦ_sm 1).differentiable (by simp) u
    rw [fderiv_comp u hdg hdΦ, ContinuousLinearMap.comp_apply]
    have hΦ_fderiv : fderiv ℝ Φ u (Pi.single r (1 : ℝ)) = Pi.single (k.succAbove r) (1 : ℝ) := by
      let LΦ : Param j →L[ℝ] Param (j + 1) := LinearMap.toContinuousLinearMap
        { toFun := fun v => k.insertNth (α := fun _ => ℝ) 0 v
          map_add' := fun a b => by
            funext i
            refine k.succAboveCases ?_ ?_ i
            · simp
            · intro l; simp [Fin.insertNth_apply_succAbove]
          map_smul' := fun c a => by
            funext i
            refine k.succAboveCases ?_ ?_ i
            · simp [Pi.smul_apply]
            · intro l; simp [Pi.smul_apply, Fin.insertNth_apply_succAbove] }
      have hlin : HasFDerivAt Φ LΦ u := LΦ.hasFDerivAt
      rw [hlin.fderiv]
      change k.insertNth (α := fun _ => ℝ) 0 (Pi.single r (1 : ℝ)) = Pi.single (k.succAbove r) (1 : ℝ)
      funext i
      refine k.succAboveCases ?_ ?_ i
      · simp
      · intro l
        rw [Fin.insertNth_apply_succAbove]
        by_cases hlr : l = r
        · subst hlr; simp
        · simp [Pi.single_eq_of_ne hlr, Pi.single_eq_of_ne (fun h => hlr (Fin.succAbove_right_injective h))]
    exact congrArg (fderiv ℝ g (Φ u)) hΦ_fderiv.symm
  have hface_zero : ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.val •
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex j, Fk k (k.insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin j, u i) u) =
      simplexPeriod ωf (simplexFace s 0) := by
    let Φ₀ : Param j → Param (j + 1) := fun u => (0 : Fin (j + 1)).insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin j, u i) u
    have hΦ₀_sm : ∀ r : ℕ, ContDiff ℝ r Φ₀ := fun r =>
      contDiff_pi.mpr fun i => by
        refine Fin.cases ?_ ?_ i
        · simp only [Φ₀, Fin.insertNth_apply_same]
          exact contDiff_const.sub (ContDiff.sum fun l _ => contDiff_apply ℝ ℝ l)
        · intro l
          change ContDiff ℝ r fun u : Param j => Φ₀ u ((0 : Fin (j + 1)).succAbove l)
          simp only [Φ₀, Fin.insertNth_apply_succAbove]
          exact contDiff_apply ℝ ℝ l
    have hΦ₀_eq : ∀ t : BarySimplex j, (g ∘ Φ₀) (fun i => t.val i.succ) = simplexFace s 0 t := by
      intro t
      change g (Φ₀ (fun i => t.val i.succ)) = s (_root_.stdSimplex.map (0 : Fin (j + 2)).succAbove t)
      rw [← hg_eq]
      congr 1; funext i
      rw [stdSimplex_map_val_apply]
      refine Fin.cases ?_ ?_ i
      · simp only [Φ₀, Fin.insertNth_apply_same]
        symm; rw [Finset.sum_eq_single (0 : Fin (j + 1))]
        · simp only [Fin.succAbove_zero, ↓reduceIte]
          have hsum := t.property.2
          rw [Fin.sum_univ_succ] at hsum; linarith
        · intro l _ hne
          have hne' : (0 : Fin (j + 2)).succAbove l ≠ (0 : Fin (j + 1)).succ := by
            rw [Fin.succAbove_zero]
            exact fun h => hne (Fin.succ_inj.mp h)
          rw [if_neg hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r
        change Φ₀ (fun l => t.val l.succ) ((0 : Fin (j + 1)).succAbove r) = _
        simp only [Φ₀, Fin.insertNth_apply_succAbove]
        symm; rw [Finset.sum_eq_single r.succ]
        · rw [Fin.succAbove_zero, if_pos rfl]
        · intro l _ hne
          have hne' : (0 : Fin (j + 2)).succAbove l ≠ r.succ.succ := by
            rw [Fin.succAbove_zero]
            exact fun h => hne (Fin.succ_inj.mp h)
          rw [if_neg hne']
        · intro h; exact absurd (Finset.mem_univ _) h
    have hsm_face0 : IsSmoothSimplex (simplexFace s 0) :=
      ⟨g ∘ Φ₀, fun r => (hg_sm r).comp (hΦ₀_sm r), hΦ₀_eq⟩
    rw [simplexPeriod_eq_of_eqOn ωf hsm_face0 hΦ₀_eq]
    have hch : ∀ k : Fin (j + 1),
        ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex j, Fk k (k.insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin j, u i) u) =
        ∫ v in OMA.S_wp_hodge_conjecture.stdSimplex j, Fk k (Φ₀ v) := fun k =>
      setIntegral_hypotenuse_eq_face0 k (Fk k) (hFk_cont k)
    simp_rw [hch]
    have hcomp_std_j : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
      refine (isCompact_closedBall (0 : Param j) 1).of_isClosed_subset (PlotRank.closed_domain j) ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
      calc x i ≤ ∑ r : Fin j, x r := Finset.single_le_sum (fun r _ => hx.1 r) (Finset.mem_univ i)
        _ ≤ 1 := hx.2
    have hΦ₀_maps : MapsTo Φ₀ (OMA.S_wp_hodge_conjecture.stdSimplex j) (OMA.S_wp_hodge_conjecture.stdSimplex (j + 1)) := fun v hv =>
      (mem_stdSimplex_insertNth_iff 0 _ v).mpr ⟨hv, ⟨by linarith [hv.2], le_rfl⟩⟩
    have hsum_int : ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.val • ∫ v in OMA.S_wp_hodge_conjecture.stdSimplex j, Fk k (Φ₀ v) =
        ∫ v in OMA.S_wp_hodge_conjecture.stdSimplex j, ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.val • Fk k (Φ₀ v) := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => (integral_smul _ _).symm
      · intro k _
        have hck : ContinuousOn (fun v => (-1 : ℝ) ^ k.val • Fk k (Φ₀ v))
            (OMA.S_wp_hodge_conjecture.stdSimplex j) := fun v hv =>
          (continuous_const_smul ((-1 : ℝ) ^ k.val)).continuousAt.comp_continuousWithinAt
            (((hFk_cont k).comp (hΦ₀_sm 0).continuous.continuousOn hΦ₀_maps) v hv)
        exact hck.integrableOn_compact hcomp_std_j
    rw [hsum_int]
    refine setIntegral_congr_fun (PlotRank.closed_domain j).measurableSet fun v hv => ?_
    have hmem : Φ₀ v ∈ OMA.S_wp_hodge_conjecture.stdSimplex (j + 1) := hΦ₀_maps hv
    have halt := (alt_face0_identity (α (Φ₀ v))).symm
    change ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.val • α (Φ₀ v) (k.removeNth e) =
      ωf (g (Φ₀ v)) (fun r => fderiv ℝ (g ∘ Φ₀) v (Pi.single r (1 : ℝ)))
    have hrem_eq : ∀ k : Fin (j + 1), k.removeNth e = fun r : Fin j => Pi.single (k.succAbove r) (1 : ℝ) := fun k => rfl
    simp_rw [hrem_eq]
    rw [halt, hα_eq (Φ₀ v) hmem]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext r
    have hdg : DifferentiableAt ℝ g (Φ₀ v) := (hg_sm 1).differentiable (by simp) (Φ₀ v)
    have hdΦ₀ : DifferentiableAt ℝ Φ₀ v := (hΦ₀_sm 1).differentiable (by simp) v
    rw [fderiv_comp v hdg hdΦ₀, ContinuousLinearMap.comp_apply]
    -- fderiv ℝ Φ₀ v (Pi.single r 1) = Pi.single r.succ 1 - Pi.single 0 1
    let L₀ : Param j →L[ℝ] Param (j + 1) := LinearMap.toContinuousLinearMap
      { toFun := fun w => (0 : Fin (j + 1)).insertNth (α := fun _ => ℝ) (- ∑ i : Fin j, w i) w
        map_add' := fun a b => by
          funext i; refine Fin.cases ?_ ?_ i
          · simp only [Fin.insertNth_apply_same, Pi.add_apply, Finset.sum_add_distrib]; ring
          · intro l
            change ((0 : Fin (j + 1)).insertNth (α := fun _ => ℝ) _ (a + b)) ((0 : Fin (j + 1)).succAbove l) =
              ((0 : Fin (j + 1)).insertNth (α := fun _ => ℝ) _ a) ((0 : Fin (j + 1)).succAbove l) +
              ((0 : Fin (j + 1)).insertNth (α := fun _ => ℝ) _ b) ((0 : Fin (j + 1)).succAbove l)
            simp
        map_smul' := fun c a => by
          funext i; refine Fin.cases ?_ ?_ i
          · simp only [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring
          · intro l
            change ((0 : Fin (j + 1)).insertNth (α := fun _ => ℝ) _ (c • a)) ((0 : Fin (j + 1)).succAbove l) =
              c • ((0 : Fin (j + 1)).insertNth (α := fun _ => ℝ) _ a) ((0 : Fin (j + 1)).succAbove l)
            simp }
    have hΦ₀_aff : Φ₀ = fun w => (0 : Fin (j + 1)).insertNth (α := fun _ => ℝ) 1 0 + L₀ w := by
      funext w i; refine Fin.cases ?_ ?_ i
      · simp [Φ₀, L₀, sub_eq_add_neg]
      · intro l
        change Φ₀ w ((0 : Fin (j + 1)).succAbove l) =
          ((0 : Fin (j + 1)).insertNth (α := fun _ => ℝ) 1 0) ((0 : Fin (j + 1)).succAbove l) +
          (L₀ w) ((0 : Fin (j + 1)).succAbove l)
        simp [Φ₀, L₀]
    have hhas : HasFDerivAt Φ₀ L₀ v := by
      rw [hΦ₀_aff]
      simpa using (hasFDerivAt_const ((0 : Fin (j + 1)).insertNth (α := fun _ => ℝ) 1 0) v).add L₀.hasFDerivAt
    have hΦ₀_der : fderiv ℝ Φ₀ v (Pi.single r (1 : ℝ)) = Pi.single r.succ (1 : ℝ) - Pi.single 0 (1 : ℝ) := by
      rw [hhas.fderiv]
      funext i; refine Fin.cases ?_ ?_ i
      · simp [L₀, Pi.single_apply]
      · intro l
        change (L₀ (Pi.single r (1 : ℝ))) ((0 : Fin (j + 1)).succAbove l) =
          ((Pi.single r.succ (1 : ℝ) : Param (j + 1)) - (Pi.single (0 : Fin (j + 1)) (1 : ℝ) : Param (j + 1))) l.succ
        simp only [L₀, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Fin.insertNth_apply_succAbove, Pi.sub_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero l), sub_zero]
        by_cases hlr : l = r
        · subst hlr; simp
        · simp [Pi.single_eq_of_ne hlr, Pi.single_eq_of_ne (fun h => hlr (Fin.succ_inj.mp h))]
    exact congrArg (fderiv ℝ g (Φ₀ v)) hΦ₀_der.symm
  -- Combine into period ωf (boundary j (Finsupp.single s 1)) = 0!
  have hcomb : simplexPeriod ωf (simplexFace s 0) -
      ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.val • simplexPeriod ωf (simplexFace s k.succ) = 0 := by
    rw [← hface_zero]
    simp_rw [← hface_succ]
    rw [← Finset.sum_sub_distrib]
    have hsmul_sub : ∀ k : Fin (j + 1),
        ((-1 : ℝ) ^ k.val • ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex j, Fk k (k.insertNth (α := fun _ => ℝ) (1 - ∑ i : Fin j, u i) u)) -
        ((-1 : ℝ) ^ k.val • ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex j, Fk k (k.insertNth (α := fun _ => ℝ) 0 u)) =
        (-1 : ℝ) ^ k.val • ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex (j + 1), fderiv ℝ (Fk k) x (e k) := fun k => by
      rw [hftc_k k, smul_sub]
    simp_rw [hsmul_sub]
    exact hint_zero
  -- Evaluate period ωf (boundary j (Finsupp.single s 1))
  let P : Chain j (HSpace n) →ₗ[ℚ] ℂ := Finsupp.linearCombination ℚ (simplexPeriod ωf)
  have hP : ∀ c : Chain j (HSpace n), P c = period ωf c := fun c => by
    simp only [P, Finsupp.linearCombination_apply, period, Rat.smul_def]
  rw [← hP, boundary, Finsupp.linearCombination_single, one_smul, map_sum]
  rw [Fin.sum_univ_succ]
  simp only [P, Finsupp.linearCombination_single, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, pow_succ, Rat.smul_def, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  have hreal_smul : ∀ (k : Fin (j + 1)) (z : ℂ),
      ((-1 : ℂ) ^ k.val * -1) * z = - ((-1 : ℝ) ^ k.val • z) := fun k z => by
    rw [Complex.real_smul]
    push_cast; ring
  simp_rw [hreal_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  exact hcomb

end SimplexStokes

section LinearExtension

open StokesHelpers

/-- Precomposing a smooth simplex with an affine simplex map `affSimp v` stays smooth. -/
private lemma isSmoothSimplex_comp_affSimp {k d n : ℕ} {s : Simplex d (HSpace n)}
    (hs : IsSmoothSimplex s) (v : Fin (k + 1) → BarySimplex d) :
    IsSmoothSimplex (s.comp (affSimp v)) := by
  obtain ⟨gs, hgs_sm, hgs_eq⟩ := hs
  let φ : Param k → Param d := fun u j =>
    (1 - ∑ i : Fin k, u i) * (v 0).val j.succ + ∑ i : Fin k, u i * (v i.succ).val j.succ
  refine ⟨gs ∘ φ, fun r => (hgs_sm r).comp ?_, fun t => ?_⟩
  · apply contDiff_pi.mpr; intro j
    exact ((contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)).mul contDiff_const).add
      (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const)
  · change gs (φ (fun i => t.val i.succ)) = s (affSimp v t)
    rw [← hgs_eq (affSimp v t)]
    congr 1; funext j
    change (1 - ∑ i : Fin k, t.val i.succ) * (v 0).val j.succ +
        ∑ i : Fin k, t.val i.succ * (v i.succ).val j.succ =
      ∑ i : Fin (k + 1), t.val i * (v i).val j.succ
    rw [Fin.sum_univ_succ]
    have h0 : 1 - ∑ i : Fin k, t.val i.succ = t.val 0 := by
      have hsum := t.property.2; rw [Fin.sum_univ_succ] at hsum; linarith
    rw [h0]

private lemma isSmoothChain_mapChain_realize {k d n : ℕ} {s : Simplex d (HSpace n)}
    (hs : IsSmoothSimplex s) (c : AffChain k d) :
    IsSmoothChain (mapChain s (realize k d c)) := by
  intro σ hσ
  by_contra hnot
  apply hσ
  have hc_eq : c = ∑ v ∈ c.support, c v • Finsupp.single v (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ext r; by_cases h : r = v <;> simp [h]
  rw [hc_eq, map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [map_smul, map_smul, Finsupp.smul_apply]
  simp only [realize, mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hne : σ ≠ s.comp (affSimp v) := fun heq => hnot (heq ▸ isSmoothSimplex_comp_affSimp hs v)
  rw [Finsupp.single_eq_of_ne hne, smul_zero]

private lemma isSmoothChain_sd {k n : ℕ} {c : Chain k (HSpace n)} (hc : IsSmoothChain c) :
    IsSmoothChain (sd k c) := by
  intro σ hσ
  by_contra hnot
  apply hσ
  have hc_eq : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext r; by_cases h : r = s <;> simp [h]
  rw [hc_eq, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [map_smul, Finsupp.smul_apply]
  simp only [sd, Finsupp.linearCombination_single, one_smul]
  have h0 : mapChain s (realize k k (affSd k k (Finsupp.single (idVerts k) 1))) σ = 0 := by
    by_contra hne
    exact hnot (isSmoothChain_mapChain_realize (hc s (Finsupp.mem_support_iff.mp hs)) _ σ hne)
  rw [h0, smul_zero]

private lemma isSmoothChain_homOp {k n : ℕ} {c : Chain k (HSpace n)} (hc : IsSmoothChain c) :
    IsSmoothChain (homOp k c) := by
  intro σ hσ
  by_contra hnot
  apply hσ
  have hc_eq : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext r; by_cases h : r = s <;> simp [h]
  rw [hc_eq, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [map_smul, Finsupp.smul_apply]
  simp only [homOp, Finsupp.linearCombination_single, one_smul]
  have h0 : mapChain s (realize (k + 1) k (affHom k k (Finsupp.single (idVerts k) 1))) σ = 0 := by
    by_contra hne
    exact hnot (isSmoothChain_mapChain_realize (hc s (Finsupp.mem_support_iff.mp hs)) _ σ hne)
  rw [h0, smul_zero]

/-- Straight-line prism homotopy between a smooth simplex `s` and `linSimp s` is smooth. -/
private def straightHomotopy {n : ℕ} :
    ∀ {m : ℕ}, Simplex m (HSpace n) → C(ℝ × BarySimplex m, HSpace n) := fun s =>
  ⟨fun p => (1 - p.1) • s p.2 + p.1 • linSimp s p.2,
    ((continuous_const.sub continuous_fst).smul (s.continuous.comp continuous_snd)).add
      (continuous_fst.smul ((linSimp s).continuous.comp continuous_snd))⟩

private lemma isSmoothSimplex_straightPrism {m n : ℕ} {s : Simplex m (HSpace n)}
    (hs : IsSmoothSimplex s) (k : Fin (m + 1)) :
    IsSmoothSimplex (prismSimpNat (straightHomotopy (n := n)) s k) := by
  obtain ⟨gs, hgs_sm, hgs_eq⟩ := hs
  let τExt : Param (m + 1) → ℝ := fun u =>
    ∑ l : Fin (m + 1), if k.val < l.succ.val then u l else 0
  let pExt : Param (m + 1) → Param m := fun u r =>
    ∑ l : Fin (m + 1), if projIdx k l.succ = r.succ then u l else 0
  let lExt : Param m → HSpace n := fun w =>
    (1 - ∑ i : Fin m, w i) • s (idVerts m 0) + ∑ i : Fin m, w i • s (idVerts m i.succ)
  let G : Param (m + 1) → HSpace n := fun u =>
    (1 - τExt u) • gs (pExt u) + τExt u • lExt (pExt u)
  have hτ_sm : ∀ r : ℕ, ContDiff ℝ r τExt := fun r =>
    ContDiff.sum fun l _ => by
      by_cases h : k.val < l.succ.val
      · simp only [h, ↓reduceIte]; exact contDiff_apply ℝ ℝ l
      · simp only [h, ↓reduceIte]; exact contDiff_const
  have hp_sm : ∀ r : ℕ, ContDiff ℝ r pExt := fun r =>
    contDiff_pi.mpr fun j => ContDiff.sum fun l _ => by
      by_cases h : projIdx k l.succ = j.succ
      · simp only [h, ↓reduceIte]; exact contDiff_apply ℝ ℝ l
      · simp only [h, ↓reduceIte]; exact contDiff_const
  have hl_sm : ∀ r : ℕ, ContDiff ℝ r lExt := fun r =>
    ((contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)).smul contDiff_const).add
      (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const)
  refine ⟨G, fun r => ((contDiff_const.sub (hτ_sm r)).smul ((hgs_sm r).comp (hp_sm r))).add
      ((hτ_sm r).smul ((hl_sm r).comp (hp_sm r))), fun w => ?_⟩
  have hτ_eq : τExt (fun i => w.val i.succ) = tauCoord k w := by
    simp only [τExt, tauCoord]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp
  have hp_eq : pExt (fun i => w.val i.succ) =
      fun r : Fin m => (_root_.stdSimplex.map (projIdx k) w).val r.succ := by
    funext r
    simp only [pExt, stdSimplex_map_val_apply]
    conv_rhs => rw [Fin.sum_univ_succ]
    have h0 : projIdx k 0 ≠ r.succ := by
      intro h; have := congrArg Fin.val h; simp [projIdx_val] at this
    rw [if_neg h0, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  have hl_eq : ∀ t : BarySimplex m, lExt (fun i => t.val i.succ) = linSimp s t := fun t => by
    change (1 - ∑ i : Fin m, t.val i.succ) • s (idVerts m 0) +
        ∑ i : Fin m, t.val i.succ • s (idVerts m i.succ) =
      ∑ i : Fin (m + 1), t.val i • s (idVerts m i)
    rw [Fin.sum_univ_succ]
    have h0 : 1 - ∑ i : Fin m, t.val i.succ = t.val 0 := by
      have hsum := t.property.2; rw [Fin.sum_univ_succ] at hsum; linarith
    rw [h0]
  change (1 - τExt (fun i => w.val i.succ)) • gs (pExt (fun i => w.val i.succ)) +
      τExt (fun i => w.val i.succ) • lExt (pExt (fun i => w.val i.succ)) =
    (1 - tauCoord k w) • s (_root_.stdSimplex.map (projIdx k) w) +
      tauCoord k w • linSimp s (_root_.stdSimplex.map (projIdx k) w)
  rw [hτ_eq, hp_eq, hgs_eq, hl_eq]

private lemma tauCoord_bounds {m : ℕ} (k : Fin (m + 1)) (w : BarySimplex (m + 1)) :
    0 ≤ tauCoord k w ∧ tauCoord k w ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun l _ => by split_ifs <;> [exact w.property.1 l; exact le_rfl]
  · calc tauCoord k w ≤ ∑ l : Fin (m + 2), w.val l :=
          Finset.sum_le_sum fun l _ => by split_ifs <;> [exact le_rfl; exact w.property.1 l]
      _ = 1 := w.property.2

private lemma stokes_smooth_chain {n d j : ℕ} {X W : Set (HSpace n)}
    {ret : HSpace n → HSpace n} (hW : IsOpen W)
    (hret_sm : ∀ y ∈ W, ContDiffAt ℝ 2 ret y)
    (hret_chart : ∀ y ∈ W, ∃ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n + 1) → ℂ)
      (u : HSpace n → HChartSpace d), HolLiftInto X U z ∧ u y ∈ U ∧ ContDiffAt ℝ 2 u y ∧
      ret =ᶠ[𝓝 y] fun t => projPt (z (u t)))
    {η : AmbientForm (HSpace n) j} (hη : ContDiff ℝ 1 η)
    (hclosed : ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n + 1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, ∀ v : Fin (j + 1) → HChartSpace d,
        extDeriv η (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) = 0)
    {b : Chain (j + 1) (HSpace n)} (hbW : ChainIn W b) (hbs : IsSmoothChain b) :
    period (fun y => (η (ret y)).compContinuousLinearMap (fderiv ℝ ret y)) (boundary j b) = 0 := by
  let ωf : AmbientForm (HSpace n) j := fun y => (η (ret y)).compContinuousLinearMap (fderiv ℝ ret y)
  let P : Chain j (HSpace n) →ₗ[ℚ] ℂ := Finsupp.linearCombination ℚ (simplexPeriod ωf)
  have hP : ∀ c : Chain j (HSpace n), P c = period ωf c := fun c => by
    simp only [P, Finsupp.linearCombination_apply, period, Rat.smul_def]
  rw [← hP]
  have hb_eq : b = ∑ s ∈ b.support, b s • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single b]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext r; by_cases h : r = s <;> simp [h]
  rw [hb_eq, map_sum, map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [map_smul, map_smul, hP]
  have h0 := stokes_smooth_simplex hW hret_sm hret_chart hη hclosed
    (hbW s (Finsupp.mem_support_iff.mp hs)) (hbs s (Finsupp.mem_support_iff.mp hs))
  rw [h0, smul_zero]

end LinearExtension

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H3 := by
  intro n d j X hX η hη hclosed
  obtain ⟨W, ret, hW_open, hXW, hret_mem, hret_self, hret_sm, hret_chart⟩ :=
    exists_smooth_tubular_retraction hX
  let ωf : AmbientForm (HSpace n) j := fun y => (η (ret y)).compContinuousLinearMap (fderiv ℝ ret y)
  let Pη : Chain j (HSpace n) →ₗ[ℚ] ℂ := Finsupp.linearCombination ℚ (simplexPeriod η)
  let Pω : Chain j (HSpace n) →ₗ[ℚ] ℂ := Finsupp.linearCombination ℚ (simplexPeriod ωf)
  have hPη : ∀ c, Pη c = period η c := fun c => by simp only [Pη, Finsupp.linearCombination_apply, period, Rat.smul_def]
  have hPω : ∀ c, Pω c = period ωf c := fun c => by simp only [Pω, Finsupp.linearCombination_apply, period, Rat.smul_def]
  have hP_agree : ∀ c : Chain j (HSpace n), ChainIn X c → IsSmoothChain c → Pω c = Pη c := by
    intro c hcX hcs
    have hc_eq : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ) := by
      conv_lhs => rw [← Finsupp.sum_single c]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ext r; by_cases h : r = s <;> simp [h]
    rw [hc_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [map_smul, map_smul]
    simp only [Pω, Pη, Finsupp.linearCombination_single, one_smul]
    congr 1
    exact simplexPeriod_pullback_ret hXW hret_self hret_sm η
      (hcX s (Finsupp.mem_support_iff.mp hs)) (hcs s (Finsupp.mem_support_iff.mp hs))
  have hX_comp : IsCompact X := projAlg_isCompact hX.1
  obtain ⟨ε, hε_pos, hε_ball⟩ := compact_open_ball_radius hX_comp hW_open hXW
  -- Key vanishing lemma: any smooth cycle in X which is a continuous boundary in X has zero period!
  have hvanish : ∀ (c : Chain j (HSpace n)), ChainIn X c → IsSmoothChain c → IsCycle c →
      (∃ b : Chain (j + 1) (HSpace n), ChainIn X b ∧ boundary j b = c) → Pη c = 0 := by
    intro c hcX hcs hcyc ⟨b, hbX, hbc⟩
    rw [← hP_agree c hcX hcs]
    -- Choose common uniform continuity modulus for all simplices in b.support and c.support
    have huc_b : ∀ s : Simplex (j + 1) (HSpace n), ∃ η₁ : ℝ, 0 < η₁ ∧
        ∀ t₁ t₂ : BarySimplex (j + 1), dist t₁ t₂ < η₁ → dist (s t₁) (s t₂) < ε := fun s =>
      Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous s.continuous) ε hε_pos
    choose ηb hηb_pos hηb_uc using huc_b
    have huc_c : ∀ s : Simplex j (HSpace n), ∃ η₁ : ℝ, 0 < η₁ ∧
        ∀ t₁ t₂ : BarySimplex j, dist t₁ t₂ < η₁ → dist (s t₁) (s t₂) < ε := fun s =>
      Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous s.continuous) ε hε_pos
    choose ηc hηc_pos hηc_uc using huc_c
    let η_min_b : ℝ := if h : b.support.Nonempty then b.support.inf' h ηb else 1
    let η_min_c : ℝ := if h : c.support.Nonempty then c.support.inf' h ηc else 1
    have hηb_m : 0 < η_min_b := by
      dsimp only [η_min_b]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun s _ => hηb_pos s
      · exact zero_lt_one
    have hηc_m : 0 < η_min_c := by
      dsimp only [η_min_c]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun s _ => hηc_pos s
      · exact zero_lt_one
    let η₀ : ℝ := min η_min_b η_min_c
    have hη₀_pos : 0 < η₀ := by positivity
    have hratio_lt : ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < η₀ / 2 by positivity) hratio_lt
    -- Helper: mesh of (sd k)^[N] chain
    have hsd_diam : ∀ (k : ℕ) (hk : k ≤ j + 1) (a : Chain k (HSpace n))
        (ηf : Simplex k (HSpace n) → ℝ)
        (hηf_le : ∀ s ∈ a.support, η₀ ≤ ηf s)
        (hηf_uc : ∀ s : Simplex k (HSpace n), ∀ t₁ t₂, dist t₁ t₂ < ηf s → dist (s t₁) (s t₂) < ε),
        ∀ σ ∈ ((sd k)^[N] a).support, ∀ t₁ t₂ : BarySimplex k, dist (σ t₁) (σ t₂) < ε := by
      intro k hk a ηf hηf_le hηf_uc σ hσ t₁ t₂
      have hfrom : ∃ s ∈ a.support, ∃ v ∈ ((affSd k k)^[N] (Finsupp.single (idVerts k) 1)).support,
          σ = s.comp (affSimp v) := by
        by_contra hno
        push Not at hno
        apply Finsupp.mem_support_iff.mp hσ
        have hiter_lin : ∀ (r : ℕ) (u : Chain k (HSpace n)),
            (sd k)^[r] u = ∑ s ∈ u.support, u s • (sd k)^[r] (Finsupp.single s 1) := by
          intro r u
          induction r with
          | zero =>
            conv_lhs => rw [← Finsupp.sum_single u]
            rw [Finsupp.sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            ext q; by_cases h : q = s <;> simp [h]
          | succ r ih =>
            rw [Function.iterate_succ_apply', ih, map_sum]
            refine Finset.sum_congr rfl fun s _ => by rw [map_smul, Function.iterate_succ_apply']
        rw [hiter_lin N a, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [Finsupp.smul_apply, sd_iter_single]
        set ac := (affSd k k)^[N] (Finsupp.single (idVerts k) 1)
        have hac_eq : ac = ∑ v ∈ ac.support, ac v • Finsupp.single v (1 : ℚ) := by
          conv_lhs => rw [← Finsupp.sum_single ac]
          rw [Finsupp.sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          ext q; by_cases h : q = v <;> simp [h]
        have h0 : mapChain s (realize k k ac) σ = 0 := by
          rw [hac_eq, map_sum, map_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun v hv => ?_
          rw [map_smul, map_smul, Finsupp.smul_apply]
          simp only [realize, mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          rw [Finsupp.single_eq_of_ne (hno s hs v hv), smul_zero]
        rw [h0, smul_zero]
      obtain ⟨s, hs, v, hv, rfl⟩ := hfrom
      have hD_id : ∀ a₁ b₁ : Fin (k + 1), dist (idVerts k a₁) (idVerts k b₁) ≤ 2 := by
        intro a₁ b₁
        change dist ((idVerts k a₁).val) ((idVerts k b₁).val) ≤ 2
        rw [dist_eq_norm]
        have hnorm1 : ∀ x : BarySimplex k, ‖x.val‖ ≤ 1 := fun x => by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro i; rw [Real.norm_eq_abs, abs_of_nonneg (x.property.1 i)]
          calc x.val i ≤ ∑ r : Fin (k + 1), x.val r :=
                Finset.single_le_sum (fun r _ => x.property.1 r) (Finset.mem_univ i)
            _ = 1 := x.property.2
        calc ‖(idVerts k a₁).val - (idVerts k b₁).val‖
            ≤ ‖(idVerts k a₁).val‖ + ‖(idVerts k b₁).val‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hnorm1 _) (hnorm1 _)
          _ = 2 := by norm_num
      let M : ℝ := ((k : ℝ) / ((k : ℝ) + 1 : ℝ)) ^ N * 2
      have hM_nn : 0 ≤ M := by positivity
      have hratio_le : (k : ℝ) / ((k : ℝ) + 1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) + 1 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hk' : (k : ℝ) ≤ (j + 1 : ℕ) := Nat.cast_le.mpr hk
        nlinarith
      have hpow_le : ((k : ℝ) / ((k : ℝ) + 1 : ℝ)) ^ N ≤ (((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) + 1 : ℝ)) ^ N :=
        pow_le_pow_left₀ (by positivity) hratio_le N
      have hM_lt : M < η₀ := by dsimp only [M]; linarith
      have hv_le : ∀ a₁ b₁ : Fin (k + 1), dist (v a₁) (v b₁) ≤ M := fun a₁ b₁ =>
        affSd_iter_mesh k k N (idVerts k) (by norm_num : (0 : ℝ) ≤ 2) hD_id v hv a₁ b₁
      have h1 : ∀ a₁ : Fin (k + 1), dist (v a₁) (affFun v t₂) ≤ M := fun a₁ =>
        affFun_dist_le v (v a₁) hM_nn (fun b₁ => hv_le a₁ b₁) t₂
      have h2 : dist (affFun v t₂) (affFun v t₁) ≤ M :=
        affFun_dist_le v (affFun v t₂) hM_nn (fun a₁ => by rw [dist_comm]; exact h1 a₁) t₁
      rw [dist_comm] at h2
      exact hηf_uc s _ _ (lt_of_le_of_lt h2 (lt_of_lt_of_le hM_lt (hηf_le s hs)))
    let b' : Chain (j + 1) (HSpace n) := (sd (j + 1))^[N] b
    let c' : Chain j (HSpace n) := (sd j)^[N] c
    have hb'_in : ChainIn X b' := by
      have hiter : ∀ r, ChainIn X ((sd (j + 1))^[r] b) := fun r => by
        induction r with
        | zero => exact hbX
        | succ r ih => rw [Function.iterate_succ_apply']; exact sd_chainIn ih
      exact hiter N
    have hc'_in : ChainIn X c' := by
      have hiter : ∀ r, ChainIn X ((sd j)^[r] c) := fun r => by
        induction r with
        | zero => exact hcX
        | succ r ih => rw [Function.iterate_succ_apply']; exact sd_chainIn ih
      exact hiter N
    have hc'_sm : IsSmoothChain c' := by
      have hiter : ∀ r, IsSmoothChain ((sd j)^[r] c) := fun r => by
        induction r with
        | zero => exact hcs
        | succ r ih => rw [Function.iterate_succ_apply']; exact isSmoothChain_sd ih
      exact hiter N
    have hbd' : boundary j b' = c' := by
      change boundary j ((sd (j + 1))^[N] b) = (sd j)^[N] c
      rw [boundary_sd_iter, hbc]
    have hb'_diam : ∀ σ ∈ b'.support, ∀ t₁ t₂, dist (σ t₁) (σ t₂) < ε :=
      hsd_diam (j + 1) le_rfl b ηb
        (fun s hs => le_trans (min_le_left _ _) (by
          dsimp only [η_min_b]; rw [dif_pos ⟨s, hs⟩]; exact Finset.inf'_le ηb hs)) hηb_uc
    have hc'_diam : ∀ σ ∈ c'.support, ∀ t₁ t₂, dist (σ t₁) (σ t₂) < ε :=
      hsd_diam j (Nat.le_succ j) c ηc
        (fun s hs => le_trans (min_le_right _ _) (by
          dsimp only [η_min_c]; rw [dif_pos ⟨s, hs⟩]; exact Finset.inf'_le ηc hs)) hηc_uc
    -- Step 1: Pω (linC) = 0 since linC = boundary j linB where linB is smooth in W!
    let idC : C(HSpace n, HSpace n) := ContinuousMap.id _
    let linB : Chain (j + 1) (HSpace n) := pushLin idC (j + 1) b'
    let linC : Chain j (HSpace n) := pushLin idC j c'
    have hlinB_W : ChainIn W linB := by
      intro τ hτ
      by_contra hnot; apply hτ
      have hb'_eq : b' = ∑ s ∈ b'.support, b' s • Finsupp.single s (1 : ℚ) := by
        conv_lhs => rw [← Finsupp.sum_single b']
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ext r; by_cases h : r = s <;> simp [h]
      rw [show linB = pushLin idC (j + 1) b' from rfl, hb'_eq, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [map_smul, Finsupp.smul_apply]
      simp only [pushLin, Finsupp.linearCombination_single, one_smul]
      have hne : τ ≠ idC.comp (linSimp s) := fun heq => hnot fun t => by
        rw [heq]; change linSimp s t ∈ W
        exact hε_ball (s (idVerts (j + 1) 0)) (hb'_in s (Finsupp.mem_support_iff.mp hs) _)
          (Metric.mem_ball.mpr (dist_linSimp_lt (hb'_diam s hs) (idVerts (j + 1) 0) t))
      rw [Finsupp.single_eq_of_ne hne, smul_zero]
    have hlinB_sm : IsSmoothChain linB := by
      intro τ hτ
      by_contra hnot; apply hτ
      have hb'_eq : b' = ∑ s ∈ b'.support, b' s • Finsupp.single s (1 : ℚ) := by
        conv_lhs => rw [← Finsupp.sum_single b']
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ext r; by_cases h : r = s <;> simp [h]
      rw [show linB = pushLin idC (j + 1) b' from rfl, hb'_eq, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [map_smul, Finsupp.smul_apply]
      simp only [pushLin, Finsupp.linearCombination_single, one_smul]
      have hne : τ ≠ idC.comp (linSimp s) := fun heq => hnot (heq ▸ isSmoothSimplex_comp_linSimp contDiff_id s)
      rw [Finsupp.single_eq_of_ne hne, smul_zero]
    have hlinC_zero : Pω linC = 0 := by
      have hbd_lin : boundary j linB = linC := by
        change boundary j (pushLin idC (j + 1) b') = pushLin idC j c'
        rw [boundary_pushLin, hbd']
      rw [← hbd_lin, hPω]
      exact stokes_smooth_chain hW_open hret_sm hret_chart hη hclosed hlinB_W hlinB_sm
    -- Step 2: Pω c' = Pω linC via smooth straight-line prism p₂ in W!
    let p₂ : Chain (j + 1) (HSpace n) := - prismOpNat (straightHomotopy (n := n)) j c'
    have hp₂_W : ChainIn W p₂ := by
      intro τ hτ
      by_contra hnot; apply hτ
      have hc'_eq : c' = ∑ s ∈ c'.support, c' s • Finsupp.single s (1 : ℚ) := by
        conv_lhs => rw [← Finsupp.sum_single c']
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ext r; by_cases h : r = s <;> simp [h]
      rw [show p₂ = - prismOpNat (straightHomotopy (n := n)) j c' from rfl,
        Finsupp.neg_apply, neg_eq_zero, hc'_eq, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [map_smul, Finsupp.smul_apply]
      simp only [prismOpNat, Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply]
      have h0 : ∑ k : Fin (j + 1), (Finsupp.single (prismSimpNat (straightHomotopy (n := n)) s k) ((-1 : ℚ) ^ k.val)) τ = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : τ ≠ prismSimpNat (straightHomotopy (n := n)) s k := fun heq => hnot fun w => by
          rw [heq]
          set u := _root_.stdSimplex.map (projIdx k) w
          set τv := tauCoord k w
          have htb := tauCoord_bounds k w
          change (1 - τv) • s u + τv • linSimp s u ∈ W
          apply hε_ball (s u) (hc'_in s (Finsupp.mem_support_iff.mp hs) u)
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : (1 - τv) • s u + τv • linSimp s u - s u = τv • (linSimp s u - s u) := by module
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg htb.1]
          have hd : ‖linSimp s u - s u‖ < ε := by
            simpa [dist_eq_norm] using dist_linSimp_lt (hc'_diam s hs) u u
          calc τv * ‖linSimp s u - s u‖ ≤ 1 * ‖linSimp s u - s u‖ :=
                mul_le_mul_of_nonneg_right htb.2 (norm_nonneg _)
            _ < ε := by linarith
        exact Finsupp.single_eq_of_ne hne
      rw [h0, smul_zero]
    have hp₂_sm : IsSmoothChain p₂ := by
      intro τ hτ
      by_contra hnot; apply hτ
      have hc'_eq : c' = ∑ s ∈ c'.support, c' s • Finsupp.single s (1 : ℚ) := by
        conv_lhs => rw [← Finsupp.sum_single c']
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ext r; by_cases h : r = s <;> simp [h]
      rw [show p₂ = - prismOpNat (straightHomotopy (n := n)) j c' from rfl,
        Finsupp.neg_apply, neg_eq_zero, hc'_eq, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [map_smul, Finsupp.smul_apply]
      simp only [prismOpNat, Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply]
      have h0 : ∑ k : Fin (j + 1), (Finsupp.single (prismSimpNat (straightHomotopy (n := n)) s k) ((-1 : ℚ) ^ k.val)) τ = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : τ ≠ prismSimpNat (straightHomotopy (n := n)) s k := fun heq => hnot
          (heq ▸ isSmoothSimplex_straightPrism (hc'_sm s (Finsupp.mem_support_iff.mp hs)) k)
        exact Finsupp.single_eq_of_ne hne
      rw [h0, smul_zero]
    have hbd_p₂ : boundary j p₂ = c' - linC := by
      have hc'_eq : c' = ∑ s ∈ c'.support, c' s • Finsupp.single s (1 : ℚ) := by
        conv_lhs => rw [← Finsupp.sum_single c']
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ext r; by_cases h : r = s <;> simp [h]
      have hH0 : ∀ {m} (s : Simplex m (HSpace n)) (w : BarySimplex m),
          straightHomotopy s (0, w) = s w := fun s w => by simp [straightHomotopy]
      have hH1 : ∀ {m} (s : Simplex m (HSpace n)) (w : BarySimplex m),
          straightHomotopy s (1, w) = (idC.comp (linSimp s)) w := fun s w => by simp [straightHomotopy, idC]
      have hHnat : ∀ {m} (s : Simplex (m + 1) (HSpace n)) (a : Fin (m + 2)) (τ : ℝ) (w : BarySimplex m),
          straightHomotopy (simplexFace s a) (τ, w) = straightHomotopy s (τ, _root_.stdSimplex.map a.succAbove w) := by
        intro m s a τ w
        change (1 - τ) • (simplexFace s a w) + τ • (linSimp (simplexFace s a) w) =
          (1 - τ) • s (_root_.stdSimplex.map a.succAbove w) + τ • linSimp s (_root_.stdSimplex.map a.succAbove w)
        have hlin : linSimp (simplexFace s a) w = linSimp s (_root_.stdSimplex.map a.succAbove w) := by
          rw [← simplexFace_linSimp]; rfl
        rw [hlin]; rfl
      have hneg : boundary j p₂ = - boundary j (prismOpNat (straightHomotopy (n := n)) j c') := map_neg _ _
      rw [hneg]
      cases j with
      | zero =>
        have hsum : boundary 0 (prismOpNat (straightHomotopy (n := n)) 0 c') = linC - c' := by
          have hlin_eq : linC = ∑ s ∈ c'.support, c' s • Finsupp.single (idC.comp (linSimp s)) (1 : ℚ) := by
            conv_lhs => rw [show linC = pushLin idC 0 c' from rfl, hc'_eq]
            rw [map_sum]; refine Finset.sum_congr rfl fun s _ => by rw [map_smul]; simp [pushLin]
          rw [hlin_eq]
          conv_lhs => rw [hc'_eq]
          conv_rhs => arg 2; rw [hc'_eq]
          rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_smul, map_smul, ← smul_sub]
          congr 1
          exact prismNat_boundary_zero (straightHomotopy (n := n)) s s (idC.comp (linSimp s)) (hH0 s) (hH1 s)
        rw [hsum]; abel
      | succ m =>
        have hsd_zero : ∀ k : ℕ, (sd m)^[k] (0 : Chain m (HSpace n)) = 0 := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
        have hc'_cyc : boundary m c' = 0 := by
          change boundary m ((sd (m + 1))^[N] c) = 0
          rw [boundary_sd_iter, hcyc, hsd_zero]
        have hsum : boundary (m + 1) (prismOpNat (straightHomotopy (n := n)) (m + 1) c') +
            prismOpNat (straightHomotopy (n := n)) m (boundary m c') = linC - c' := by
          have hlin_eq : linC = ∑ s ∈ c'.support, c' s • Finsupp.single (idC.comp (linSimp s)) (1 : ℚ) := by
            conv_lhs => rw [show linC = pushLin idC (m + 1) c' from rfl, hc'_eq]
            rw [map_sum]; refine Finset.sum_congr rfl fun s _ => by rw [map_smul]; simp [pushLin]
          rw [hlin_eq]
          conv_lhs => rw [hc'_eq]
          conv_rhs => arg 2; rw [hc'_eq]
          rw [map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
          congr 1
          exact prismNat_boundary_succ (straightHomotopy (n := n)) s s (idC.comp (linSimp s))
            (hH0 s) (hH1 s) (hHnat s)
        rw [hc'_cyc, map_zero, add_zero] at hsum
        rw [hsum]; abel
    have hc'_zero : Pω c' = 0 := by
      have h0 : Pω (c' - linC) = 0 := by
        rw [← hbd_p₂, hPω]
        exact stokes_smooth_chain hW_open hret_sm hret_chart hη hclosed hp₂_W hp₂_sm
      rw [map_sub, hlinC_zero, sub_zero] at h0
      exact h0
    -- Step 3: Pω c = Pω c' via smooth subdivision homotopy p₁ in X ⊆ W!
    cases j with
    | zero =>
      have hsd0 : ∀ r : ℕ, (sd 0)^[r] c = c := fun r => by
        induction r with
        | zero => rfl
        | succ r ih =>
          rw [Function.iterate_succ_apply', ih]
          refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) (fun s q => ?_)
          have hsing : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
            ext u; by_cases h : u = s <;> simp [h]
          rw [hsing, map_smul]
          congr 1
          simp only [sd, affSd, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply,
            realize, mapChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, affSimp_idVerts]
          rfl
      rw [show c' = c from hsd0 N] at hc'_zero
      exact hc'_zero
    | succ m =>
      have hsd_zero : ∀ k : ℕ, (sd m)^[k] (0 : Chain m (HSpace n)) = 0 := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
      have hp₁_ex : ∃ p₁ : Chain (m + 2) (HSpace n),
          ChainIn W p₁ ∧ IsSmoothChain p₁ ∧ boundary (m + 1) p₁ = c - c' := by
        have hstep : ∀ k : ℕ, ∃ p : Chain (m + 2) (HSpace n),
            ChainIn W p ∧ IsSmoothChain p ∧ boundary (m + 1) p = c - (sd (m + 1))^[k] c := by
          intro k
          induction k with
          | zero => exact ⟨0, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, by simp⟩
          | succ k ih =>
            obtain ⟨p, hpW, hps, hbd⟩ := ih
            let ck := (sd (m + 1))^[k] c
            have hck_W : ChainIn W ck := by
              have hiter : ∀ r, ChainIn W ((sd (m + 1))^[r] c) := fun r => by
                induction r with
                | zero => exact fun s hs t => hXW (hcX s hs t)
                | succ r ihr => rw [Function.iterate_succ_apply']; exact sd_chainIn ihr
              exact hiter k
            have hck_sm : IsSmoothChain ck := by
              have hiter : ∀ r, IsSmoothChain ((sd (m + 1))^[r] c) := fun r => by
                induction r with
                | zero => exact hcs
                | succ r ihr => rw [Function.iterate_succ_apply']; exact isSmoothChain_sd ihr
              exact hiter k
            have hck_cyc : boundary m ck = 0 := by
              change boundary m ((sd (m + 1))^[k] c) = 0
              rw [boundary_sd_iter, hcyc, hsd_zero]
            refine ⟨p + homOp (m + 1) ck, ?_, ?_, ?_⟩
            · intro s hs t
              by_cases h1 : p s ≠ 0
              · exact hpW s h1 t
              · push Not at h1
                have h2 : homOp (m + 1) ck s ≠ 0 := by intro h2; apply hs; simp [h1, h2]
                exact homOp_chainIn hck_W s h2 t
            · intro s hs
              by_cases h1 : p s ≠ 0
              · exact hps s h1
              · push Not at h1
                have h2 : homOp (m + 1) ck s ≠ 0 := by intro h2; apply hs; simp [h1, h2]
                exact isSmoothChain_homOp hck_sm s h2
            · rw [map_add, hbd, Function.iterate_succ_apply']
              have hh := boundary_homOp m ck
              rw [hck_cyc, map_zero, add_zero] at hh
              rw [hh]; abel
        exact hstep N
      obtain ⟨p₁, hp₁W, hp₁s, hp₁_bd⟩ := hp₁_ex
      have h0 : Pω (c - c') = 0 := by
        rw [← hp₁_bd, hPω]
        exact stokes_smooth_chain hW_open hret_sm hret_chart hη hclosed hp₁W hp₁s
      rw [map_sub, hc'_zero, sub_zero] at h0
      exact h0
  -- Build Q-linear extension L vanishing on B and agreeing with Pη on S!
  let B : Submodule ℚ (Chain j (HSpace n)) :=
    Submodule.span ℚ {c : Chain j (HSpace n) | ∃ b : Chain (j + 1) (HSpace n), ChainIn X b ∧ boundary j b = c}
  let S : Submodule ℚ (Chain j (HSpace n)) :=
    Submodule.span ℚ {c : Chain j (HSpace n) | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  have hB_mem : ∀ c ∈ B, ∃ b : Chain (j + 1) (HSpace n), ChainIn X b ∧ boundary j b = c := by
    intro c hc
    refine Submodule.span_induction (p := fun c _ => ∃ b, ChainIn X b ∧ boundary j b = c)
      (fun _ h => h)
      ⟨0, fun _ h => (h rfl).elim, map_zero _⟩
      (fun _ _ _ _ ⟨b₁, h1, e1⟩ ⟨b₂, h2, e2⟩ =>
        ⟨b₁ + b₂, fun s hs t => by
          by_cases h : b₁ s ≠ 0
          · exact h1 s h t
          · push Not at h
            have h' : b₂ s ≠ 0 := by intro h'; apply hs; simp [h, h']
            exact h2 s h' t,
         by rw [map_add, e1, e2]⟩)
      (fun q _ _ ⟨b, hb, eb⟩ =>
        ⟨q • b, fun s hs t => hb s (fun h => hs (by simp [h])) t, by rw [map_smul, eb]⟩) hc
  have hS_mem : ∀ c ∈ S, ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c := by
    intro c hc
    refine Submodule.span_induction (p := fun c _ => ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c)
      (fun _ h => h)
      ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, by cases j <;> simp [IsCycle]⟩
      (fun c₁ c₂ _ _ ⟨h1X, h1s, h1c⟩ ⟨h2X, h2s, h2c⟩ =>
        ⟨fun s hs t => by
          by_cases h : c₁ s ≠ 0
          · exact h1X s h t
          · push Not at h; exact h2X s (fun h' => hs (by simp [h, h'])) t,
         fun s hs => by
          by_cases h : c₁ s ≠ 0
          · exact h1s s h
          · push Not at h; exact h2s s (fun h' => hs (by simp [h, h'])) ,
         by cases j with
           | zero => trivial
           | succ m => change boundary m (c₁ + c₂) = 0; rw [map_add, h1c, h2c, add_zero]⟩)
      (fun q _ _ ⟨hX', hs', hc'⟩ =>
        ⟨fun s hs t => hX' s (fun h => hs (by simp [h])) t,
         fun s hs => hs' s (fun h => hs (by simp [h])),
         by cases j with
           | zero => trivial
           | succ m => change boundary m (q • _) = 0; rw [map_smul, hc', smul_zero]⟩) hc
  let π : Chain j (HSpace n) →ₗ[ℚ] (Chain j (HSpace n) ⧸ B) := B.mkQ
  let S' : Submodule ℚ (Chain j (HSpace n) ⧸ B) := S.map π
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S'
  let projS' : (Chain j (HSpace n) ⧸ B) →ₗ[ℚ] S' := S'.projectionOnto T hT
  -- Define L₀ : S' →ₗ[ℚ] ℂ by descending Pη on S through π|_S
  let πS : S →ₗ[ℚ] S' :=
    { toFun := fun x => ⟨π x.1, Submodule.mem_map_of_mem x.2⟩
      map_add' := fun x y => by ext; exact map_add π x.1 y.1
      map_smul' := fun q x => by ext; exact map_smul π q x.1 }
  have hπS_surj : Function.Surjective πS := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hxS, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hxS⟩, rfl⟩
  let L₀_fun : S' → ℂ := fun y => Pη (Classical.choose (hπS_surj y)).1
  have hL₀_eq : ∀ x : S, L₀_fun (πS x) = Pη x.1 := by
    intro x
    let x' : S := Classical.choose (hπS_surj (πS x))
    have hx' : πS x' = πS x := Classical.choose_spec (hπS_surj (πS x))
    have hdiffB : x'.1 - x.1 ∈ B := by
      have h0 : π (x'.1 - x.1) = 0 := by
        rw [map_sub]
        have := congrArg Subtype.val hx'
        exact sub_eq_zero.mpr this
      exact (Submodule.Quotient.mk_eq_zero B).mp h0
    have hdiffS : x'.1 - x.1 ∈ S := S.sub_mem x'.2 x.2
    obtain ⟨h1, h2, h3⟩ := hS_mem _ hdiffS
    have h0 := hvanish _ h1 h2 h3 (hB_mem _ hdiffB)
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  let L₀ : S' →ₗ[ℚ] ℂ :=
    { toFun := L₀_fun
      map_add' := fun y₁ y₂ => by
        obtain ⟨x₁, rfl⟩ := hπS_surj y₁
        obtain ⟨x₂, rfl⟩ := hπS_surj y₂
        rw [← map_add, hL₀_eq, hL₀_eq, hL₀_eq]
        exact map_add Pη x₁.1 x₂.1
      map_smul' := fun q y => by
        obtain ⟨x, rfl⟩ := hπS_surj y
        rw [← map_smul, hL₀_eq, hL₀_eq]
        exact map_smul Pη q x.1 }
  let L : Chain j (HSpace n) →ₗ[ℚ] ℂ := (L₀.comp projS').comp π
  refine ⟨L, ?_, ?_⟩
  · intro b hbX
    have hmem : boundary j b ∈ B := Submodule.subset_span ⟨b, hbX, rfl⟩
    have hπ0 : π (boundary j b) = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hmem
    simp [L, hπ0]
  · intro c hcX hcs hcyc
    have hmem : c ∈ S := Submodule.subset_span ⟨hcX, hcs, hcyc⟩
    have hproj : projS' (π c) = πS ⟨c, hmem⟩ := by
      have hp := Submodule.projectionOnto_apply_left hT ⟨π c, Submodule.mem_map_of_mem hmem⟩
      exact hp
    change L₀ (projS' (π c)) = period η c
    rw [hproj, ← hPη]
    exact hL₀_eq ⟨c, hmem⟩

end
