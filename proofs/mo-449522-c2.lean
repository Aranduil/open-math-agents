import OMAStatements.S_mo_449522_c2
import Mathlib

namespace MirrorEscape

open OMA.S_mo_449522_c2 MeasureTheory Filter
open scoped Topology InnerProductSpace

noncomputable section

abbrev Dir := AddCircle (1 : ℝ)
abbrev Beam := Plane → Dir → ℝ

def circleLaw : Measure Dir := AddCircle.haarAddCircle

def velocity (t : Dir) : Plane :=
  (fourier 1 t).re • EuclideanSpace.single 0 1 +
  (fourier 1 t).im • EuclideanSpace.single 1 1

variable {m : ℕ} (a b : Fin m → Plane) (p : Plane)

def free : Set Plane := {x | ∀ i, x ∉ segment ℝ (a i) (b i)}

structure Setup : Prop where
  length : ∀ i, a i ≠ b i
  apart : ∀ i j, i ≠ j → Disjoint (segment ℝ (a i) (b i)) (segment ℝ (a j) (b j))
  source : p ∈ free a b

def scale (n : ℕ) : ℝ := (4 : ℝ)⁻¹ ^ n

def collar (R : ℝ) : Set Plane := {x | R ≤ dist x p ∧ dist x p ≤ 2 * R}

def dxBeam (f : Beam) (x : Plane) (t : Dir) := fderiv ℝ (fun y => f y t) x

def drift (f : Beam) : Beam := fun x t => dxBeam f x t (velocity t)

def meanBeam (f : Beam) (x : Plane) := ∫ t, f x t ∂circleLaw

def sizeSq (R : ℝ) (f : Beam) : ℝ :=
  ∫ x in collar p R, ∫ t, |f x t| ^ 2 ∂circleLaw

def gradSq (R : ℝ) (f : Beam) : ℝ :=
  ∫ x in collar p R, ∫ t, ‖dxBeam f x t‖ ^ 2 ∂circleLaw

def pairedEnergy (g h : Plane → ℝ) : ℝ :=
  ∫ x in free a b, ∑ i : Fin 2,
    fderiv ℝ g x (EuclideanSpace.single i 1) * fderiv ℝ h x (EuclideanSpace.single i 1)

def matchSides (f : Beam) : Prop :=
  ∀ i, ∃ α : Dir, b i - a i = ‖b i - a i‖ • velocity α ∧
    ∀ q ∈ openSegment ℝ (a i) (b i), ∀ t,
      Tendsto (fun x => f x t - f x (α + α - t)) (𝓝[free a b] q) (𝓝 0)

structure Fields (R C : ℝ) (u : ℕ → Beam) : Prop where
  radius : 0 < R
  covers : ∀ i, segment ℝ (a i) (b i) ⊆ Metric.ball p R
  positive : 0 < C
  borel : ∀ n, Measurable (Function.uncurry (u n))
  smooth : ∀ n t, ContDiffOn ℝ 2 (fun x => u n x t) (free a b)
  zero : ∀ n x t, 2 * R ≤ dist x p → u n x t = 0
  value : ∀ n t, u n p t = 1
  bounded : ∀ n x t, |u n x t| ≤ 1
  first : ∀ n x, x ∈ free a b → ∀ t, ‖dxBeam (u n) x t‖ ≤ C / scale n
  second : ∀ n x, x ∈ free a b → ∀ t,
    ‖fderiv ℝ (fun y => dxBeam (u n) y t) x‖ ≤ C / scale n ^ 2
  trace : ∀ n, matchSides a b (u n)
  transport : ∀ n x, x ∈ free a b → dist x p < R → ∀ t, drift (u n) x t = 0

def smallExterior (R : ℝ) (u : ℕ → Beam) (e : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
  ∀ n, sizeSq p R (u n) + sizeSq p R (drift (u n)) ≤ (e n) ^ 2 * scale n ∧
    gradSq p R (u n) + gradSq p R (drift (u n)) ≤ (e n) ^ 2 / scale n

def correlations (u : ℕ → Beam) (i j : ℕ) : ℝ :=
  pairedEnergy a b (meanBeam (u i)) (meanBeam (u j))

def normalized (M : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, M i j

def decay (i j : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (i - j + (j - i))

def walk (q : Plane) : Prop :=
  Relation.ReflTransGen (fun x y => segment ℝ x y ⊆ free a b) p q

theorem closedPiece (x y : Plane) : IsClosed (segment ℝ x y) := by
  rw [segment_eq_image' ℝ]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

theorem openFree : IsOpen (free a b) := by
  have h : free a b = (⋃ i, segment ℝ (a i) (b i))ᶜ := by
    ext x
    simp [free]
  rw [h]
  exact (isClosed_iUnion_of_finite fun _ => closedPiece _ _).isOpen_compl

theorem walkOpen (s : Setup a b p) : IsOpen {q | walk a b p q} := by
  apply Metric.isOpen_iff.mpr
  intro q hq
  change Relation.ReflTransGen _ _ _ at hq
  have hf : q ∈ free a b := by
    rcases hq.cases_tail with rfl | ⟨z, _, hz⟩
    · exact s.source
    · exact hz (right_mem_segment ℝ z q)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (openFree a b) q hf
  refine ⟨r, hr, fun z hz => hq.tail ?_⟩
  exact ((convex_ball q r).segment_subset (Metric.mem_ball_self hr) hz).trans hsub

theorem localLine (s : Setup a b p) (x : Plane) :
    ∃ (q v : Plane) (r : ℝ), v ≠ 0 ∧ 0 < r ∧
      ∀ z ∈ Metric.ball x r, z ∉ free a b → z ∈ Set.range (fun t : ℝ => q + t • v) := by
  classical
  by_cases h : x ∈ free a b
  · obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp (openFree a b) x h
    obtain ⟨v, hv⟩ := exists_ne (0 : Plane)
    exact ⟨x, v, r, hv, hr, fun _ hz hn => (hn (hr' hz)).elim⟩
  change ¬ ∀ i, x ∉ segment ℝ (a i) (b i) at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  let S := ⋃ j : {j : Fin m // i ≠ j}, segment ℝ (a j) (b j)
  have hc : IsClosed S := isClosed_iUnion_of_finite fun _ => closedPiece _ _
  have hx : x ∈ Sᶜ := by
    intro hm
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
    exact Set.disjoint_left.mp (s.apart i j j.property) hi hj
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x hx
  refine ⟨a i, b i - a i, r, sub_ne_zero.mpr (s.length i).symm, hr, ?_⟩
  intro z hz hn
  change ¬ ∀ j, z ∉ segment ℝ (a j) (b j) at hn
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  by_cases he : i = j
  · subst j
    rw [segment_eq_image' ℝ] at hj
    obtain ⟨t, _, ht⟩ := hj
    exact ⟨t, ht⟩
  · exact (hs hz (Set.mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)).elim

theorem longerShift (x v : Plane) (hv : v ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∃ t : ℝ, x + t • v ∈ Metric.ball x r ∧ ‖x‖ ^ 2 < ‖x + t • v‖ ^ 2 := by
  let t := (r / 2) / ‖v‖
  have hn := norm_pos_iff.mpr hv
  have ht : 0 < t := by unfold t; positivity
  have he : ‖t • v‖ = r / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le]
    exact div_mul_cancel₀ _ hn.ne'
  have hs : ‖x‖ ^ 2 < ‖x + t • v‖ ^ 2 ∨ ‖x‖ ^ 2 < ‖x - t • v‖ ^ 2 := by
    have h := parallelogram_law_with_norm ℝ x (t • v)
    rw [he] at h
    by_contra! hbad
    nlinarith [hbad.1, hbad.2]
  rcases hs with h | h
  · refine ⟨t, ?_, h⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, he]
    linarith
  · refine ⟨-t, ?_, by simpa [sub_eq_add_neg] using h⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, neg_smul, norm_neg, he]
    linarith

theorem walkFar (s : Setup a b p) (R : ℝ) :
    ∃ q : Plane, walk a b p q ∧ R < dist q p := by
  let U := {q | walk a b p q}
  have hu : IsOpen U := walkOpen a b p s
  by_contra! h
  have sub : closure U ⊆ Metric.closedBall p R :=
    closure_minimal (fun y hy => Metric.mem_closedBall.mpr (h y hy)) Metric.isClosed_closedBall
  have hc := (isCompact_closedBall p R).of_isClosed_subset isClosed_closure sub
  have hp : p ∈ U := Relation.ReflTransGen.refl
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn ⟨p, subset_closure hp⟩
    (show ContinuousOn (fun y : Plane => ‖y‖ ^ 2) (closure U) from by fun_prop)
  obtain ⟨q, v, r, hv, hr, hline⟩ := localLine a b p s x
  obtain ⟨t, ht, hlt⟩ := longerShift x v hv r hr
  let V := Metric.ball x r ∩ ((fun y : Plane => y + t • v) ⁻¹' Metric.ball x r) ∩
    {y : Plane | ‖x‖ ^ 2 < ‖y + t • v‖ ^ 2}
  have ho : IsOpen V := (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage
    (by fun_prop))).inter (isOpen_lt continuous_const (by fun_prop))
  have hne := mem_closure_iff.mp hx V ho ⟨⟨Metric.mem_ball_self hr, ht⟩, hlt⟩
  have hd : Dense (Set.range (fun t : ℝ => q + t • v))ᶜ := by
    apply ContDiff.dense_compl_range_of_finrank_lt_finrank (by fun_prop)
    simp [Plane]
  obtain ⟨y, ⟨⟨⟨hy, hy'⟩, hylt⟩, hyu⟩, hyq⟩ := hd.inter_open_nonempty _ (ho.inter hu) hne
  have step : segment ℝ y (y + t • v) ⊆ free a b := by
    intro z hz
    by_contra hn
    have hball := (convex_ball x r).segment_subset hy hy' hz
    obtain ⟨c, hc'⟩ := hline z hball hn
    rw [segment_eq_image' ℝ] at hz
    obtain ⟨d, _, hd'⟩ := hz
    refine hyq ⟨c - d * t, ?_⟩
    dsimp only at hc' hd' ⊢
    rw [add_sub_cancel_left, smul_smul] at hd'
    rw [sub_smul, ← add_sub_assoc, hc', ← hd', add_sub_cancel_right]
  have hreach : y + t • v ∈ U := Relation.ReflTransGen.tail hyu step
  exact (not_lt_of_ge (isMaxOn_iff.mp hmax _ (subset_closure hreach))) hylt

def column (f : Beam) (k : ℕ) (x : Plane) (d : Fin 2) : ℂ :=
  fourierCoeff (fun t => (dxBeam f x t (EuclideanSpace.single d 1) : ℂ)) (2 * k : ℕ)

def modePair (f g : Beam) (k : ℕ) : ℝ :=
  ∫ x in free a b, ∑ d : Fin 2, ⟪column f k x d, column g k x d⟫_ℝ

def lowerOp (f : Beam) (k : ℕ) (x : Plane) : ℂ :=
  column f k x 0 - Complex.I * column f k x 1

def upperOp (f : Beam) (k : ℕ) (x : Plane) : ℂ :=
  column f (k+1) x 0 + Complex.I * column f (k+1) x 1

def oddFlux (f : Beam) (k : ℕ) (x : Plane) : ℂ :=
  fourierCoeff (fun t => (drift f x t : ℂ)) (2 * k + 1 : ℕ)

def errorPair (f g : Beam) (k : ℕ) : ℝ :=
  ∫ x in free a b, ⟪oddFlux f k x, lowerOp g k x - upperOp g k x⟫_ℝ

section
variable {a b p} {R C : ℝ} {u : ℕ → Beam} (F : Fields a b p R C u)

include F

theorem atDeriv (n : ℕ) (x : Plane) (hx : x ∈ free a b) (t : Dir) :
    HasFDerivAt (fun y => u n y t) (dxBeam (u n) x t) x :=
  (((F.smooth n t).differentiableOn (by norm_num)).differentiableAt
    ((openFree a b).mem_nhds hx)).hasFDerivAt

theorem beamMeas (n : ℕ) (x : Plane) : Measurable (u n x) :=
  (F.borel n).comp measurable_prodMk_left

theorem measVariation (n : ℕ) (x : Plane) (hx : x ∈ free a b) (v : Plane) :
    Measurable (fun t => dxBeam (u n) x t v) := by
  let g (h : ℝ) (t : Dir) := h⁻¹ • (u n (x + h • v) t - u n x t)
  apply measurable_of_tendsto_metrizable' (f := g) (𝓝[≠] (0 : ℝ))
  · intro h
    exact (show Measurable (fun _ : Dir => h⁻¹) from measurable_const).smul
      ((beamMeas F n (x + h • v)).sub (beamMeas F n x))
  · exact tendsto_pi_nhds.mpr fun t => ((atDeriv F n x hx t).hasLineDerivAt v).tendsto_slope_zero

theorem derivativeMeas (n : ℕ) (x : Plane) (hx : x ∈ free a b) :
    Measurable (dxBeam (u n) x) := by
  let coord (L : Plane →L[ℝ] ℝ) (i : Fin 2) := L (EuclideanSpace.single i 1)
  have hm : Measurable coord := measurable_pi_lambda _ fun _ =>
    ContinuousLinearMap.measurable_apply _
  have hi : Function.Injective coord := by
    intro L M h
    apply ContinuousLinearMap.ext
    intro v
    have he : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
        v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    have heq (i : Fin 2) : L (EuclideanSpace.single i 1) =
        M (EuclideanSpace.single i 1) := congrFun h i
    rw [he, map_add, map_add, map_smul, map_smul, map_smul, map_smul, heq, heq]
  apply (hm.measurableEmbedding hi).measurable_comp_iff.mp
  exact measurable_pi_lambda _ fun i => measVariation F n x hx _

theorem integrableDeriv (n : ℕ) (x : Plane) (hx : x ∈ free a b) :
    Integrable (dxBeam (u n) x) circleLaw := by
  unfold circleLaw
  exact Integrable.of_bound (derivativeMeas F n x hx).aestronglyMeasurable
    (C / scale n) (ae_of_all _ (F.first n x hx))

theorem meanDeriv (n : ℕ) (x : Plane) (hx : x ∈ free a b) :
    HasFDerivAt (meanBeam (u n)) (∫ t, dxBeam (u n) x t ∂circleLaw) x := by
  have hfin : IsFiniteMeasure circleLaw := by unfold circleLaw; infer_instance
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := u n) (F' := dxBeam (u n)) (bound := fun _ => C / scale n)
    ((openFree a b).mem_nhds hx)
    (Eventually.of_forall fun y => (beamMeas F n y).aestronglyMeasurable)
    (Integrable.of_bound (beamMeas F n x).aestronglyMeasurable 1
      (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using F.bounded n x t))
    (derivativeMeas F n x hx).aestronglyMeasurable
    (ae_of_all _ fun t y hy => F.first n y hy t) (integrable_const _)
    (ae_of_all _ fun t y hy => atDeriv F n y hy t)

theorem columnZero (n : ℕ) (x : Plane) (hx : x ∈ free a b) (d : Fin 2) :
    column (u n) 0 x d =
      (fderiv ℝ (meanBeam (u n)) x (EuclideanSpace.single d 1) : ℂ) := by
  rw [(meanDeriv F n x hx).fderiv, ContinuousLinearMap.integral_apply (integrableDeriv F n x hx)]
  simp [column, fourierCoeff, circleLaw, integral_complex_ofReal]

end

theorem meanPair (_s : Setup a b p) {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) (i j : ℕ) :
    correlations a b u i j = modePair a b (u i) (u j) 0 := by
  apply setIntegral_congr_fun (openFree a b).measurableSet
  intro x hx
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [columnZero F i x hx, columnZero F j x hx]
  simp [real_inner_eq_re_inner ℂ, mul_comm]

open scoped ComplexConjugate

theorem expandDirection (z w : ℂ) (x y : ℝ) :
    2 * (w * (↑(z.re * x + z.im * y) : ℂ)) =
    (w * z * x - Complex.I * (w * z * y)) +
    (w * conj z * x + Complex.I * (w * conj z * y)) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 600000 in
theorem modeShift {a b : Fin m → Plane} {p : Plane}
    {R C : ℝ} {u : ℕ → Beam} (F : Fields a b p R C u) (n k : ℕ)
    (x : Plane) (hx : x ∈ free a b) :
    2 * oddFlux (u n) k x = lowerOp (u n) k x + upperOp (u n) k x := by
  let L := dxBeam (u n) x
  let v (d : Fin 2) : Plane := EuclideanSpace.single d 1
  let g (j : ℕ) (d : Fin 2) (t : Dir) :=
    fourier (-((2*j : ℕ) : ℤ)) t • (L t (v d) : ℂ)
  have hi (j : ℕ) (d : Fin 2) : Integrable (g j d) AddCircle.haarAddCircle := by
    have hu : Integrable (fun t => L t (v d)) AddCircle.haarAddCircle :=
      (ContinuousLinearMap.apply ℝ ℝ (v d)).integrable_comp (integrableDeriv F n x hx)
    exact (hu.ofReal (𝕜 := ℂ)).fourier_smul _
  let h (j : ℕ) (d : Fin 2) := ∫ t, g j d t ∂AddCircle.haarAddCircle
  change 2 * oddFlux (u n) k x =
    h k 0 - Complex.I * h k 1 + (h (k+1) 0 + Complex.I * h (k+1) 1)
  have hl : Integrable (fun t => g k 0 t - Complex.I * g k 1 t) AddCircle.haarAddCircle :=
    (hi k 0).sub ((hi k 1).const_mul Complex.I)
  have hr : Integrable (fun t => g (k+1) 0 t + Complex.I * g (k+1) 1 t) AddCircle.haarAddCircle :=
    (hi (k+1) 0).add ((hi (k+1) 1).const_mul Complex.I)
  unfold h oddFlux fourierCoeff
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hi k 0) ((hi k 1).const_mul _),
    ← integral_add (hi (k+1) 0) ((hi (k+1) 1).const_mul _),
    ← integral_add hl hr]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  let l : ℤ := -((2*k+1 : ℕ) : ℤ)
  have h₁ : fourier (-((2*k : ℕ) : ℤ)) t = fourier l t * fourier 1 t := by
    rw [show -((2*k : ℕ) : ℤ) = l + 1 by unfold l; omega, fourier_add]
  have h₂ : fourier (-((2*(k+1) : ℕ) : ℤ)) t = fourier l t * conj (fourier 1 t) := by
    rw [show -((2*(k+1) : ℕ) : ℤ) = l + (-1) by unfold l; omega, fourier_add, fourier_neg (n := 1)]
  dsimp only [g, drift, velocity]
  rw [map_add, map_smul, map_smul, h₁, h₂]
  exact expandDirection (fourier 1 t) (fourier l t) (L t (v 0)) (L t (v 1))

theorem realFluxIdentity (x y a₀ a₁ b₀ b₁ : ℂ)
    (hx : 2 * x = a₀ + a₁) (hy : 2 * y = b₀ + b₁) :
    ⟪a₀, b₀⟫_ℝ - ⟪a₁, b₁⟫_ℝ =
      ⟪x, b₀ - b₁⟫_ℝ + ⟪y, a₀ - a₁⟫_ℝ := by
  have h₁ := congrArg (fun z => ⟪z, b₀ - b₁⟫_ℝ) hx
  have h₂ := congrArg (fun z => ⟪z, a₀ - a₁⟫_ℝ) hy
  simp only [two_mul, inner_add_left, inner_sub_right] at h₁ h₂
  rw [real_inner_comm b₀ a₀, real_inner_comm b₀ a₁, real_inner_comm b₁ a₀,
    real_inner_comm b₁ a₁] at h₁
  rw [inner_sub_right, inner_sub_right, real_inner_comm b₀ a₀, real_inner_comm b₁ a₁]
  linarith only [h₁, h₂]

theorem angularParseval {f : Dir → ℂ} (hf : MemLp f 2 AddCircle.haarAddCircle) :
    HasSum (fun k => ‖fourierCoeff f k‖ ^ 2)
      (∫ t, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  have h : ∀ k, fourierCoeff (hf.toLp f) k = fourierCoeff f k := by
    intro k
    unfold fourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht]
  have he : (∫ t, ‖hf.toLp f t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      (∫ t, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle) := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht]
  have H := hasSum_sq_fourierCoeff (hf.toLp f)
  simp_rw [h, he] at H
  exact H

section
variable {a b p} {R C : ℝ} {u : ℕ → Beam} (F : Fields a b p R C u)

def angularPart (f : Beam) (x : Plane) (d : Fin 2) (t : Dir) : ℂ :=
  dxBeam f x t (EuclideanSpace.single d 1)

include F

theorem partBound (n : ℕ) (x : Plane) (hx : x ∈ free a b) (d : Fin 2) (t : Dir) :
    ‖angularPart (u n) x d t‖ ≤ C / scale n := by
  unfold angularPart
  rw [Complex.norm_real]
  exact ((dxBeam (u n) x t).unit_le_opNorm _ (by simp)).trans (F.first n x hx t)

theorem partInt (n : ℕ) (x : Plane) (hx : x ∈ free a b) (d : Fin 2) :
    Integrable (angularPart (u n) x d) AddCircle.haarAddCircle := by
  exact Integrable.of_bound
    (Complex.continuous_ofReal.measurable.comp
      (measVariation F n x hx (EuclideanSpace.single d 1))).aestronglyMeasurable
    _ (ae_of_all _ (partBound F n x hx d))

theorem columnTail (n : ℕ) (x : Plane) (hx : x ∈ free a b) (d : Fin 2) :
    Tendsto (fun k => column (u n) k x d) atTop (𝓝 0) := by
  have hl : MemLp (angularPart (u n) x d) 2 AddCircle.haarAddCircle :=
    MemLp.of_bound (partInt F n x hx d).aestronglyMeasurable (C / scale n)
      (ae_of_all _ (partBound F n x hx d))
  have hinj : Function.Injective (fun k : ℕ => ((2 * k : ℕ) : ℤ)) := by
    intro i j h
    dsimp at h
    omega
  have ht : Tendsto (fun k => ‖column (u n) k x d‖ ^ 2) atTop (𝓝 0) :=
    ((angularParseval hl).summable.comp_injective hinj).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

theorem columnBound (n k : ℕ) (x : Plane) (hx : x ∈ free a b) (d : Fin 2) :
    ‖column (u n) k x d‖ ≤ C / scale n := by
  unfold column fourierCoeff
  apply le_trans (norm_integral_le_of_norm_le_const (C := C / scale n) ?_) (by simp)
  refine ae_of_all _ fun t => ?_
  rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  exact partBound F n x hx d t

theorem continuousColumn (n k : ℕ) (d : Fin 2) :
    ContinuousOn (fun x => column (u n) k x d) (free a b) := by
  let h (x : Plane) (t : Dir) := fourier (-((2*k : ℕ) : ℤ)) t • angularPart (u n) x d t
  change ContinuousOn (fun x => ∫ t, h x t ∂AddCircle.haarAddCircle) (free a b)
  apply continuousOn_of_dominated (F := h) (bound := fun _ => C / scale n)
  · exact fun x hx => ((partInt F n x hx d).fourier_smul _).aestronglyMeasurable
  · refine fun x hx => ae_of_all _ fun t => ?_
    unfold h
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact partBound F n x hx d t
  · exact integrable_const _
  · refine ae_of_all _ fun t => ?_
    have hc : ContinuousOn (fun x => dxBeam (u n) x t) (free a b) :=
      (F.smooth n t).continuousOn_fderiv_of_isOpen (openFree a b) (by norm_num)
    exact (continuousOn_const (c := fourier (-((2*k : ℕ) : ℤ)) t)).smul
      (Complex.continuous_ofReal.comp_continuousOn
        (hc.clm_apply (continuousOn_const (c := (EuclideanSpace.single d 1 : Plane)))))

theorem columnOutside (n k : ℕ) (x : Plane) (hx : 2 * R < dist x p) (d : Fin 2) :
    column (u n) k x d = 0 := by
  have hd (t : Dir) : dxBeam (u n) x t = 0 := by
    have he : (fun y => u n y t) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const (by fun_prop :
        Continuous (fun y : Plane => dist y p))).mem_nhds hx] with y hy
      exact F.zero n y t (le_of_lt hy)
    exact he.fderiv_eq.trans (fderiv_const_apply _)
  simp [column, fourierCoeff, hd]

end

theorem pairTail (_s : Setup a b p) {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) (i j : ℕ) :
    Tendsto (modePair a b (u i) (u j)) atTop (𝓝 0) := by
  let M (k : ℕ) (x : Plane) (d : Fin 2) := ⟪column (u i) k x d, column (u j) k x d⟫_ℝ
  let G (k : ℕ) (x : Plane) := ∑ d, M k x d
  let B := Metric.closedBall p (2*R)
  let D := C / scale i * (C / scale j)
  let H := B.indicator (fun _ => D + D)
  have hi : Integrable H (volume : Measure Plane) := by
    apply (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
    exact integrableOn_const (isCompact_closedBall p (2*R)).measure_lt_top.ne
  have hm (k : ℕ) : ContinuousOn (G k) (free a b) := by
    have h (d : Fin 2) : ContinuousOn (fun x => M k x d) (free a b) :=
      (continuousColumn F i k d).inner (𝕜 := ℝ) (continuousColumn F j k d)
    simp only [G, Fin.sum_univ_two]
    exact (h 0).add (h 1)
  have hb (k : ℕ) (x : Plane) (hx : x ∈ free a b) : ‖G k x‖ ≤ H x := by
    by_cases h : x ∈ B
    · have hd (d : Fin 2) : ‖M k x d‖ ≤ D := by
        have hc := F.positive
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul (columnBound F i k x hx d) (columnBound F j k x hx d)
            (norm_nonneg _) (by unfold scale; positivity))
      unfold G H
      rw [Set.indicator_of_mem h, Fin.sum_univ_two]
      exact (norm_add_le _ _).trans (add_le_add (hd 0) (hd 1))
    · have ho : 2 * R < dist x p := lt_of_not_ge h
      simp [G, M, H, h, columnOutside F i k x ho]
  have ht (x : Plane) (hx : x ∈ free a b) : Tendsto (fun k => G k x) atTop (𝓝 0) := by
    have h (d : Fin 2) : Tendsto (fun k => M k x d) atTop (𝓝 0) := by
      simpa [M] using (columnTail F i x hx d).inner (𝕜 := ℝ) (columnTail F j x hx d)
    simpa only [G, Fin.sum_univ_two, add_zero] using (h 0).add (h 1)
  have hset := (openFree a b).measurableSet
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (free a b))
    (F := G) (f := fun _ => (0 : ℝ)) H (fun k => (hm k).aestronglyMeasurable hset)
    hi.restrict (fun k => (ae_restrict_mem hset).mono (hb k)) ((ae_restrict_mem hset).mono ht)
  rw [integral_zero] at h
  exact h

structure RegularMode (R : ℝ) (f : Plane → ℂ) : Prop where
  cont : ContinuousOn f (free a b)
  bound : ∃ M : ℝ, ∀ x ∈ free a b, ‖f x‖ ≤ M
  vanishes : ∀ x, 2 * R < dist x p → f x = 0

section
variable {a b p} {R : ℝ} {f g : Plane → ℂ}

theorem RegularMode.add (hf : RegularMode a b p R f) (hg : RegularMode a b p R g) :
    RegularMode a b p R (fun x => f x + g x) := by
  obtain ⟨M, hM⟩ := hf.bound
  obtain ⟨N, hN⟩ := hg.bound
  exact ⟨hf.cont.add hg.cont, ⟨M+N, fun x hx =>
    (norm_add_le _ _).trans (add_le_add (hM x hx) (hN x hx))⟩,
    fun x hx => by rw [hf.vanishes x hx, hg.vanishes x hx, add_zero]⟩

theorem RegularMode.sub (hf : RegularMode a b p R f) (hg : RegularMode a b p R g) :
    RegularMode a b p R (fun x => f x - g x) := by
  obtain ⟨M, hM⟩ := hf.bound
  obtain ⟨N, hN⟩ := hg.bound
  exact ⟨hf.cont.sub hg.cont, ⟨M+N, fun x hx =>
    (norm_sub_le _ _).trans (add_le_add (hM x hx) (hN x hx))⟩,
    fun x hx => by rw [hf.vanishes x hx, hg.vanishes x hx, sub_zero]⟩

theorem RegularMode.times (hf : RegularMode a b p R f) (c : ℂ) :
    RegularMode a b p R (fun x => c * f x) := by
  obtain ⟨M, hM⟩ := hf.bound
  refine ⟨hf.cont.const_mul c, ⟨‖c‖ * M, fun x hx => ?_⟩,
    fun x hx => by rw [hf.vanishes x hx, mul_zero]⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)

theorem RegularMode.integrableInner (hf : RegularMode a b p R f) (hg : RegularMode a b p R g) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) (volume.restrict (free a b)) := by
  obtain ⟨M, hM⟩ := hf.bound
  obtain ⟨N, hN⟩ := hg.bound
  let B := Metric.closedBall p (2*R)
  have hi : Integrable (B.indicator (fun _ => M * N)) (volume : Measure Plane) := by
    apply (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
    exact integrableOn_const (isCompact_closedBall p (2*R)).measure_lt_top.ne
  have hm := (openFree a b).measurableSet
  refine hi.restrict.mono' ((hf.cont.inner (𝕜 := ℝ) hg.cont).aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  by_cases h : x ∈ B
  · rw [Set.indicator_of_mem h]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hM x hx) (hN x hx)
      (norm_nonneg _) ((norm_nonneg _).trans (hM x hx)))
  · have ho : 2 * R < dist x p := lt_of_not_ge h
    simp [h, hf.vanishes x ho]

variable {C : ℝ} {u : ℕ → Beam} (F : Fields a b p R C u)

include F

theorem regularColumn (n k : ℕ) (d : Fin 2) :
    RegularMode a b p R (fun x => column (u n) k x d) :=
  ⟨continuousColumn F n k d, ⟨C / scale n, fun x hx => columnBound F n k x hx d⟩,
    fun x hx => columnOutside F n k x hx d⟩

theorem regularLower (n k : ℕ) : RegularMode a b p R (lowerOp (u n) k) :=
  (regularColumn F n k 0).sub ((regularColumn F n k 1).times Complex.I)

theorem regularUpper (n k : ℕ) : RegularMode a b p R (upperOp (u n) k) :=
  (regularColumn F n (k+1) 0).add ((regularColumn F n (k+1) 1).times Complex.I)

theorem regularOdd (n k : ℕ) : RegularMode a b p R (oddFlux (u n) k) := by
  have h := ((regularLower F n k).add (regularUpper F n k)).times (2 : ℂ)⁻¹
  have he (x : Plane) (hx : x ∈ free a b) : oddFlux (u n) k x =
      (2 : ℂ)⁻¹ * (lowerOp (u n) k x + upperOp (u n) k x) := by
    rw [← modeShift F n k x hx, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  obtain ⟨M, hM⟩ := h.bound
  refine ⟨h.cont.congr (fun x hx => he x hx), ⟨M, fun x hx => ?_⟩, ?_⟩
  · rw [he x hx]
    exact hM x hx
  · intro x hx
    have hf : x ∈ free a b := by
      intro i hi
      have hh := Metric.mem_ball.mp (F.covers i hi)
      linarith [F.radius]
    rw [he x hf]
    exact h.vanishes x hx

theorem integratedStep (i j k : ℕ)
    (hl : (∫ x in free a b, ⟪lowerOp (u i) k x, lowerOp (u j) k x⟫_ℝ) =
      modePair a b (u i) (u j) k)
    (hu : (∫ x in free a b, ⟪upperOp (u i) k x, upperOp (u j) k x⟫_ℝ) =
      modePair a b (u i) (u j) (k+1)) :
    modePair a b (u i) (u j) k - modePair a b (u i) (u j) (k+1) =
      errorPair a b (u i) (u j) k + errorPair a b (u j) (u i) k := by
  unfold errorPair
  rw [← hl, ← hu,
    ← integral_sub ((regularLower F i k).integrableInner (regularLower F j k))
      ((regularUpper F i k).integrableInner (regularUpper F j k)),
    ← integral_add ((regularOdd F i k).integrableInner ((regularLower F j k).sub (regularUpper F j k)))
      ((regularOdd F j k).integrableInner ((regularLower F i k).sub (regularUpper F i k)))]
  apply setIntegral_congr_fun (openFree a b).measurableSet
  exact fun x hx => realFluxIdentity _ _ _ _ _ _ (modeShift F i k x hx) (modeShift F j k x hx)

end

theorem finiteBessel {f : Dir → ℂ} (hf : MemLp f 2 AddCircle.haarAddCircle)
    (l : ℕ → ℤ) (hl : Function.Injective l) (L : ℕ) :
    (∑ k ∈ Finset.range L, ‖fourierCoeff f (l k)‖ ^ 2) ≤
      ∫ t, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  have h := angularParseval hf
  have hle := h.summable.sum_le_tsum ((Finset.range L).image l) (fun _ _ => sq_nonneg _)
  rw [h.tsum_eq, Finset.sum_image hl.injOn] at hle
  exact hle

theorem fourSquares (a₁ a₂ a₃ a₄ : ℂ) :
    ‖a₁ - Complex.I * a₂ - (a₃ + Complex.I * a₄)‖ ^ 2 ≤
      4 * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2 + ‖a₄‖ ^ 2) := by
  have h (x y : ℂ) := parallelogram_law_with_norm ℝ x y
  have h₁ := h a₁ (Complex.I * a₂)
  have h₂ := h a₃ (Complex.I * a₄)
  rw [Complex.norm_mul, Complex.norm_I, one_mul] at h₁ h₂
  have h₃ := h (a₁ - Complex.I * a₂) (a₃ + Complex.I * a₄)
  linarith only [h₁, h₂, h₃, sq_nonneg ‖a₁ + Complex.I * a₂‖,
    sq_nonneg ‖a₃ - Complex.I * a₄‖, sq_nonneg ‖a₁ - Complex.I * a₂ + (a₃ + Complex.I * a₄)‖]

section
variable {a b p} {R C : ℝ} {u : ℕ → Beam} (F : Fields a b p R C u)
include F

theorem columnEnergy (n L : ℕ) (x : Plane) (hx : x ∈ free a b)
    (d : Fin 2) (j : ℕ) :
    (∑ k ∈ Finset.range L, ‖column (u n) (k+j) x d‖ ^ 2) ≤
      ∫ t, ‖dxBeam (u n) x t‖ ^ 2 ∂circleLaw := by
  have hp : MemLp (angularPart (u n) x d) 2 AddCircle.haarAddCircle :=
    MemLp.of_bound (partInt F n x hx d).aestronglyMeasurable (C / scale n)
      (ae_of_all _ (partBound F n x hx d))
  have hd : MemLp (dxBeam (u n) x) 2 AddCircle.haarAddCircle :=
    MemLp.of_bound (derivativeMeas F n x hx).aestronglyMeasurable (C / scale n)
      (ae_of_all _ (F.first n x hx))
  refine (finiteBessel hp (fun k => ((2*(k+j) : ℕ) : ℤ)) ?_ L).trans ?_
  · intro k l h
    dsimp at h
    omega
  · apply integral_mono (hp.integrable_norm_pow (p := 2) (by decide))
      (hd.integrable_norm_pow (p := 2) (by decide))
    intro t
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    unfold angularPart
    rw [Complex.norm_real]
    exact (dxBeam (u n) x t).unit_le_opNorm _ (by simp)

theorem evenEnergy (n L : ℕ) (x : Plane) (hx : x ∈ free a b) :
    (∑ k ∈ Finset.range L, ‖lowerOp (u n) k x - upperOp (u n) k x‖ ^ 2) ≤
      16 * ∫ t, ‖dxBeam (u n) x t‖ ^ 2 ∂circleLaw := by
  let z (k : ℕ) (d : Fin 2) := column (u n) k x d
  have h := Finset.sum_le_sum (s := Finset.range L)
    fun k _ => fourSquares (z k 0) (z k 1) (z (k+1) 0) (z (k+1) 1)
  refine h.trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, z]
  have h₀ := columnEnergy F n L x hx 0 0
  have h₁ := columnEnergy F n L x hx 1 0
  simp only [Nat.add_zero] at h₀ h₁
  linarith only [h₀, h₁, columnEnergy F n L x hx 0 1, columnEnergy F n L x hx 1 1]

end

theorem squareFromTest (W A B : ℝ) (h : ∀ t : ℝ, 2 * t * W ≤ t ^ 2 * A + 16 * B) :
    W ^ 2 ≤ 16 * A * B := by
  have hd : discrim A (-2 * W) (16 * B) ≤ 0 := by
    apply discrim_le_zero
    intro t
    linarith only [h t]
  unfold discrim at hd
  linarith only [hd]

theorem closeScale (i j : ℕ) (h : j ≤ i) (x y W : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : ∀ t : ℝ, 2 * t * W ≤ t ^ 2 * (x ^ 2 * scale i) + 16 * (y ^ 2 / scale j)) :
    |W| ≤ 4 * x * y * decay i j := by
  have hd : decay i j ^ 2 = scale i / scale j := by
    unfold decay scale
    rw [Nat.sub_eq_zero_of_le h, add_zero, ← pow_mul, Nat.mul_comm, pow_mul]
    rw [show ((2 : ℝ)⁻¹)^2 = 4⁻¹ by norm_num, pow_sub₀ _ (by norm_num) h, div_eq_mul_inv]
  apply (sq_le_sq₀ (abs_nonneg W) (by unfold decay; positivity)).mp
  rw [sq_abs, mul_pow, hd]
  refine (squareFromTest _ _ _ ht).trans ?_
  exact le_of_eq (by ring)

theorem compactCollar (R : ℝ) : IsCompact (collar p R) :=
  (isCompact_closedBall p (2*R)).inter_left
    (isClosed_le (continuous_const (y := R)) (by fun_prop : Continuous (fun x => dist x p)))

theorem velocityBound (t : Dir) : ‖velocity t‖ ≤ 2 := by
  have h : ‖fourier 1 t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  unfold velocity
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, show ‖(EuclideanSpace.single 0 1 : Plane)‖ = 1 by simp,
    show ‖(EuclideanSpace.single 1 1 : Plane)‖ = 1 by simp, mul_one, mul_one]
  linarith only [h, Complex.abs_re_le_norm (fourier 1 t), Complex.abs_im_le_norm (fourier 1 t)]

structure Mild (f : Beam) : Prop where
  meas : ∀ x ∈ free a b, Measurable (f x)
  smooth : ∀ t, ContDiffOn ℝ 1 (fun x => f x t) (free a b)
  valBound : ∃ M : ℝ, ∀ x ∈ free a b, ∀ t, ‖f x t‖ ≤ M
  dxBound : ∃ M : ℝ, ∀ x ∈ free a b, ∀ t, ‖dxBeam f x t‖ ≤ M

section
variable {a b p} {R C : ℝ} {u : ℕ → Beam} (F : Fields a b p R C u)

include F

theorem collarFree : collar p R ⊆ free a b := by
  intro x hx i hi
  exact (not_lt_of_ge hx.1) (Metric.mem_ball.mp (F.covers i hi))

theorem mildField (n : ℕ) : Mild a b (u n) :=
  ⟨fun x _ => beamMeas F n x, fun t => (F.smooth n t).of_le (by norm_num),
   ⟨1, fun x _ t => F.bounded n x t⟩, ⟨_, F.first n⟩⟩

theorem driftOff (n : ℕ) (x : Plane) (hx : x ∈ free a b) (ho : x ∉ collar p R) (t : Dir) :
    drift (u n) x t = 0 := by
  by_cases h : dist x p < R
  · exact F.transport n x hx h t
  have hl : 2 * R < dist x p := lt_of_not_ge (fun hh => ho ⟨le_of_not_gt h, hh⟩)
  have he : (fun y => u n y t) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop :
      Continuous (fun y : Plane => dist y p))).mem_nhds hl] with y hy
    exact F.zero n y t (le_of_lt hy)
  have hd : dxBeam (u n) x t = 0 := he.fderiv_eq.trans (fderiv_const_apply _)
  simp [drift, hd]

theorem mildDrift (n : ℕ) : Mild a b (drift (u n)) := by
  have hd (t : Dir) : ContDiffOn ℝ 1 (fun y => dxBeam (u n) y t) (free a b) :=
    (F.smooth n t).fderiv_of_isOpen (openFree a b) (by norm_num)
  have hp := F.positive
  refine ⟨?_, fun t => (hd t).clm_apply contDiffOn_const, ⟨C / scale n * 2, ?_⟩,
    ⟨2 * (C / scale n ^ 2), ?_⟩⟩
  · intro x hx
    have hv : Continuous velocity := by unfold velocity; fun_prop
    have hc : Continuous (fun z : (Plane →L[ℝ] ℝ) × Plane => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.measurable.comp ((derivativeMeas F n x hx).prodMk hv.measurable)
  · intro x hx t
    exact ((dxBeam (u n) x t).le_opNorm _).trans (mul_le_mul (F.first n x hx t)
      (velocityBound t) (norm_nonneg _) (by unfold scale; positivity))
  · intro x hx t
    let D := fderiv ℝ (fun y => dxBeam (u n) y t) x
    let L := ContinuousLinearMap.apply ℝ ℝ (velocity t)
    have hL : ‖L‖ ≤ 2 := by
      apply L.opNorm_le_bound (by norm_num)
      intro z
      rw [mul_comm]
      exact (z.le_opNorm _).trans (mul_le_mul_of_nonneg_left (velocityBound t) (norm_nonneg _))
    have he : dxBeam (drift (u n)) x t = L.comp D := by
      have hx' := ((hd t).differentiableOn (by norm_num)).differentiableAt ((openFree a b).mem_nhds hx)
      exact (L.hasFDerivAt.comp x hx'.hasFDerivAt).fderiv
    rw [he]
    exact (L.opNorm_comp_le D).trans (mul_le_mul hL (F.second n x hx t)
      (norm_nonneg _) (by norm_num))

end

section
variable {a b p} {R : ℝ} {f : Beam} (H : Mild a b f)
include H

theorem Mild.atDx (x : Plane) (hx : x ∈ free a b) (t : Dir) :
    HasFDerivAt (fun y => f y t) (dxBeam f x t) x :=
  (((H.smooth t).differentiableOn (by norm_num)).differentiableAt
    ((openFree a b).mem_nhds hx)).hasFDerivAt

theorem Mild.measVar (x : Plane) (hx : x ∈ free a b) (v : Plane) :
    Measurable (fun t => dxBeam f x t v) := by
  classical
  let g (h : ℝ) (t : Dir) := if x + h • v ∈ free a b then
    h⁻¹ • (f (x + h • v) t - f x t) else 0
  apply measurable_of_tendsto_metrizable' (f := g) (𝓝[≠] (0 : ℝ))
  · intro h
    by_cases hy : x + h • v ∈ free a b
    · simp only [g, if_pos hy]
      exact (show Measurable (fun _ : Dir => h⁻¹) from measurable_const).smul
        ((H.meas _ hy).sub (H.meas _ hx))
    · simp only [g, if_neg hy]
      exact measurable_const
  · apply tendsto_pi_nhds.mpr
    intro t
    have ht : Tendsto (fun h : ℝ => x + h • v) (𝓝[≠] 0) (𝓝 x) := by
      simpa using ((by fun_prop : Continuous (fun h : ℝ => x + h • v)).continuousWithinAt
        (x := 0) (s := {0}ᶜ)).tendsto
    apply ((H.atDx x hx t).hasLineDerivAt v).tendsto_slope_zero.congr'
    filter_upwards [ht.eventually ((openFree a b).mem_nhds hx)] with h hy
    exact (if_pos (show x + h • v ∈ free a b from hy)).symm

theorem Mild.measDx (x : Plane) (hx : x ∈ free a b) :
    Measurable (dxBeam f x) := by
  let coord (L : Plane →L[ℝ] ℝ) (i : Fin 2) := L (EuclideanSpace.single i 1)
  have hm : Measurable coord := measurable_pi_lambda _ fun _ =>
    ContinuousLinearMap.measurable_apply _
  have hi : Function.Injective coord := by
    intro L M h
    apply ContinuousLinearMap.ext
    intro v
    have he : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
        v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    have heq (i : Fin 2) : L (EuclideanSpace.single i 1) =
        M (EuclideanSpace.single i 1) := congrFun h i
    rw [he, map_add, map_add, map_smul, map_smul, map_smul, map_smul, heq, heq]
  apply (hm.measurableEmbedding hi).measurable_comp_iff.mp
  exact measurable_pi_lambda _ fun i => H.measVar x hx _

theorem Mild.dxCont (t : Dir) : ContinuousOn (fun x => dxBeam f x t) (free a b) :=
  (H.smooth t).continuousOn_fderiv_of_isOpen (openFree a b) le_rfl

end

theorem normSqCont {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    {S : Set Plane} {z : Plane → Dir → V}
    (hm : ∀ x ∈ S, Measurable (z x)) (hc : ∀ t, ContinuousOn (fun x => z x t) S)
    (hb : ∃ M : ℝ, ∀ x ∈ S, ∀ t, ‖z x t‖ ≤ M) :
    ContinuousOn (fun x => ∫ t, ‖z x t‖ ^ 2 ∂circleLaw) S := by
  obtain ⟨M,hM⟩ := hb
  unfold circleLaw
  apply continuousOn_of_dominated (F := fun x t => ‖z x t‖ ^ 2) (bound := fun _ => M ^ 2)
  · exact fun x hx => ((hm x hx).norm.pow_const 2).aestronglyMeasurable
  · refine fun x hx => ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM x hx t) _
  · exact integrable_const _
  · exact ae_of_all _ fun t => (hc t).norm.pow 2

theorem sizeSqNonneg (R : ℝ) (f : Beam) : 0 ≤ sizeSq p R f :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

theorem gradSqNonneg (R : ℝ) (f : Beam) : 0 ≤ gradSq p R f :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

def freqVal (f : Beam) (l : ℤ) (x : Plane) : ℂ :=
  fourierCoeff (fun t => (f x t : ℂ)) l

def freqDx (f : Beam) (l : ℤ) (d : Fin 2) (x : Plane) : ℂ :=
  fourierCoeff (angularPart f x d) l

section
variable {a b p} {R : ℝ} {f : Beam} (H : Mild a b f)
include H

theorem Mild.valLp (x : Plane) (hx : x ∈ free a b) :
    MemLp (fun t => (f x t : ℂ)) 2 AddCircle.haarAddCircle := by
  obtain ⟨M,hM⟩ := H.valBound
  refine MemLp.of_bound (Complex.continuous_ofReal.measurable.comp
    (H.meas x hx)).aestronglyMeasurable M (ae_of_all _ fun t => ?_)
  rw [Complex.norm_real]
  exact hM x hx t

theorem Mild.partLp (x : Plane) (hx : x ∈ free a b) (d : Fin 2) :
    MemLp (angularPart f x d) 2 AddCircle.haarAddCircle := by
  obtain ⟨M,hM⟩ := H.dxBound
  refine MemLp.of_bound (Complex.continuous_ofReal.measurable.comp
    (H.measVar x hx (EuclideanSpace.single d 1))).aestronglyMeasurable M (ae_of_all _ fun t => ?_)
  unfold angularPart
  rw [Complex.norm_real]
  exact ((dxBeam f x t).unit_le_opNorm _ (by simp)).trans (hM x hx t)

theorem Mild.valEnergy (l : ℕ → ℤ) (hl : Function.Injective l) (L : ℕ)
    (x : Plane) (hx : x ∈ free a b) :
    (∑ k ∈ Finset.range L, ‖freqVal f (l k) x‖ ^ 2) ≤
      ∫ t, |f x t| ^ 2 ∂circleLaw := by
  simpa only [freqVal, Complex.norm_real, Real.norm_eq_abs, circleLaw] using
    finiteBessel (H.valLp x hx) l hl L

theorem Mild.dxEnergy (l : ℕ → ℤ) (hl : Function.Injective l) (L : ℕ)
    (x : Plane) (hx : x ∈ free a b) (d : Fin 2) :
    (∑ k ∈ Finset.range L, ‖freqDx f (l k) d x‖ ^ 2) ≤
      ∫ t, ‖dxBeam f x t‖ ^ 2 ∂circleLaw := by
  obtain ⟨M,hM⟩ := H.dxBound
  have hd : MemLp (dxBeam f x) 2 AddCircle.haarAddCircle :=
    MemLp.of_bound (H.measDx x hx).aestronglyMeasurable M (ae_of_all _ (hM x hx))
  have hp := H.partLp x hx d
  refine (finiteBessel hp l hl L).trans ?_
  apply integral_mono (hp.integrable_norm_pow (p := 2) (by decide))
    (hd.integrable_norm_pow (p := 2) (by decide))
  intro t
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  unfold angularPart
  rw [Complex.norm_real]
  exact (dxBeam f x t).unit_le_opNorm _ (by simp)

theorem Mild.valCont (l : ℤ) : ContinuousOn (freqVal f l) (free a b) := by
  obtain ⟨M,hM⟩ := H.valBound
  apply continuousOn_of_dominated (μ := AddCircle.haarAddCircle)
    (F := fun x t => fourier (-l) t • (f x t : ℂ)) (bound := fun _ => M)
  · exact fun x hx => (((H.valLp x hx).integrable (by norm_num)).fourier_smul _).aestronglyMeasurable
  · refine fun x hx => ae_of_all _ fun t => ?_
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
    exact hM x hx t
  · exact integrable_const _
  · exact ae_of_all _ fun t => (continuousOn_const (c := fourier (-l) t)).smul
      (Complex.continuous_ofReal.comp_continuousOn (H.smooth t).continuousOn)

theorem Mild.freqDxCont (l : ℤ) (d : Fin 2) : ContinuousOn (freqDx f l d) (free a b) := by
  obtain ⟨M,hM⟩ := H.dxBound
  apply continuousOn_of_dominated (μ := AddCircle.haarAddCircle)
    (F := fun x t => fourier (-l) t • angularPart f x d t) (bound := fun _ => M)
  · exact fun x hx =>
      (((H.partLp x hx d).integrable (by norm_num)).fourier_smul _).aestronglyMeasurable
  · refine fun x hx => ae_of_all _ fun t => ?_
    unfold angularPart
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
    exact ((dxBeam f x t).unit_le_opNorm _ (by simp)).trans (hM x hx t)
  · exact integrable_const _
  · exact ae_of_all _ fun t => (continuousOn_const (c := fourier (-l) t)).smul
      (Complex.continuous_ofReal.comp_continuousOn
        ((H.dxCont t).clm_apply (continuousOn_const (c := (EuclideanSpace.single d 1 : Plane)))))

end

theorem testOnCollar {a b : Fin m → Plane} {p : Plane} {R : ℝ} {f g : Beam}
    (hc : collar p R ⊆ free a b) (hf : Mild a b f) (hg : Mild a b g)
    (Z : ℕ → Plane → ℝ) (hz : ∀ k, ContinuousOn (Z k) (free a b))
    (L : ℕ) (A B D : ℝ)
    (hp : ∀ x ∈ free a b, D * (∑ k ∈ Finset.range L, Z k x) ≤
      A * (∫ t, |f x t| ^ 2 ∂circleLaw) + B * (∫ t, ‖dxBeam g x t‖ ^ 2 ∂circleLaw)) :
    D * (∑ k ∈ Finset.range L, ∫ x in collar p R, Z k x) ≤
      A * sizeSq p R f + B * gradSq p R g := by
  have hcpt := compactCollar p R
  have hi : ∀ k ∈ Finset.range L, Integrable (Z k) (volume.restrict (collar p R)) :=
    fun k _ => ((hz k).mono hc).integrableOn_compact hcpt
  have hv : Integrable (fun x => ∫ t, |f x t| ^ 2 ∂circleLaw)
      (volume.restrict (collar p R)) :=
    ((normSqCont hf.meas (fun t => (hf.smooth t).continuousOn) hf.valBound).mono hc).integrableOn_compact hcpt
  have hd : Integrable (fun x => ∫ t, ‖dxBeam g x t‖ ^ 2 ∂circleLaw)
      (volume.restrict (collar p R)) :=
    ((normSqCont hg.measDx hg.dxCont hg.dxBound).mono hc).integrableOn_compact hcpt
  unfold sizeSq gradSq
  rw [← integral_finsetSum _ hi, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hv.const_mul A) (hd.const_mul B)]
  exact setIntegral_mono_on ((integrable_finsetSum _ hi).const_mul D)
    ((hv.const_mul A).add (hd.const_mul B)) hcpt.measurableSet (fun x hx => hp x (hc hx))

theorem twoYoung (t : ℝ) (z w : ℂ) :
    2 * t * ⟪z, w⟫_ℝ ≤ t ^ 2 * ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  have h := sq_nonneg ‖t • z - w‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  linarith only [h]

def oddIndex (k : ℕ) : ℤ := (2*k+1 : ℕ)
def evenIndex (j k : ℕ) : ℤ := (2*(k+j) : ℕ)

theorem oddInj : Function.Injective oddIndex := by
  intro i j h
  unfold oddIndex at h
  omega

theorem evenInj (j : ℕ) : Function.Injective (evenIndex j) := by
  intro i k h
  unfold evenIndex at h
  omega

section
variable {a b p} {R C : ℝ} {u : ℕ → Beam} (F : Fields a b p R C u)
include F

theorem collarError (i j k : ℕ) :
    errorPair a b (u i) (u j) k = ∫ x in collar p R,
      ⟪oddFlux (u i) k x, lowerOp (u j) k x - upperOp (u j) k x⟫_ℝ := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (openFree a b).measurableSet (collarFree F)
  intro x hx
  simp [oddFlux, fourierCoeff, driftOff F i x hx.1 hx.2]

theorem directPoint (i j L : ℕ) (t : ℝ) (x : Plane) (hx : x ∈ free a b) :
    2 * t * (∑ k ∈ Finset.range L, ⟪oddFlux (u i) k x, lowerOp (u j) k x - upperOp (u j) k x⟫_ℝ) ≤
      t ^ 2 * (∫ v, |drift (u i) x v| ^ 2 ∂circleLaw) +
      16 * (∫ v, ‖dxBeam (u j) x v‖ ^ 2 ∂circleLaw) := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun k _ => twoYoung t (oddFlux (u i) k x)
    (lowerOp (u j) k x - upperOp (u j) k x))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((mildDrift F i).valEnergy oddIndex oddInj L x hx) (sq_nonneg _))
    (evenEnergy F j L x hx)

end

theorem directTest (_s : Setup a b p) {R C : ℝ} {u : ℕ → Beam} {e : ℕ → ℝ}
    (F : Fields a b p R C u) (E : smallExterior p R u e) (i j L : ℕ) (t : ℝ) :
    2 * t * (∑ k ∈ Finset.range L, errorPair a b (u i) (u j) k) ≤
      t ^ 2 * (e i ^ 2 * scale i) + 16 * (e j ^ 2 / scale j) := by
  simp_rw [collarError F i j]
  have h := testOnCollar (collarFree F) (mildDrift F i) (mildField F j)
    (fun k x => ⟪oddFlux (u i) k x, lowerOp (u j) k x - upperOp (u j) k x⟫_ℝ)
    (fun k => (regularOdd F i k).cont.inner (𝕜 := ℝ)
      ((regularLower F j k).sub (regularUpper F j k)).cont)
    L (t^2) 16 (2*t) (directPoint F i j L t)
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  · exact (le_add_of_nonneg_left (sizeSqNonneg p R (u i))).trans (E.2.2 i).1
  · exact (le_add_of_nonneg_right (gradSqNonneg p R (drift (u j)))).trans (E.2.2 j).2

section
variable {a b p} {R : ℝ} {f : Beam} (H : Mild a b f)
include H

set_option maxHeartbeats 600000 in
theorem Mild.freqLine (l : ℤ) (d : Fin 2) (x : Plane) (hx : x ∈ free a b) :
    HasLineDerivAt ℝ (freqVal f l) (freqDx f l d x) x (EuclideanSpace.single d 1) := by
  let v : Plane := EuclideanSpace.single d 1
  let y (r : ℝ) := x + r • v
  have hy : y 0 = x := by simp [y]
  let S := y ⁻¹' free a b
  have hs : S ∈ 𝓝 0 :=
    ((openFree a b).preimage (by unfold y; fun_prop : Continuous y)).mem_nhds
      (show y 0 ∈ free a b by rw [hy]; exact hx)
  have dy (r : ℝ) : HasDerivAt y v r := by
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const v).const_add x
  obtain ⟨M,hM⟩ := H.dxBound
  let z (r : ℝ) (t : Dir) := fourier (-l) t • (f (y r) t : ℂ)
  let w (r : ℝ) (t : Dir) := fourier (-l) t • angularPart f (y r) d t
  have hi (r : ℝ) (hr : r ∈ S) : Integrable (z r) AddCircle.haarAddCircle :=
    ((H.valLp (y r) hr).integrable (by norm_num)).fourier_smul _
  have hw : Integrable (w 0) AddCircle.haarAddCircle :=
    ((H.partLp (y 0) (show 0 ∈ S from mem_of_mem_nhds hs) d).integrable (by norm_num)).fourier_smul _
  have hb : ∀ᵐ t ∂AddCircle.haarAddCircle, ∀ r ∈ S, ‖w r t‖ ≤ M := by
    refine ae_of_all _ fun t r hr => ?_
    unfold w angularPart
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
    exact ((dxBeam f (y r) t).unit_le_opNorm _ (by simp)).trans (hM (y r) hr t)
  have hn : ∀ᵐ t ∂AddCircle.haarAddCircle, ∀ r ∈ S,
      HasDerivAt (fun s => z s t) (w r t) r := by
    refine ae_of_all _ fun t r hr => ?_
    have h := (H.atDx (y r) hr t).comp_hasDerivAt r (dy r)
    exact h.ofReal_comp.const_smul (fourier (-l) t)
  have dh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := z) (F' := w)
    (bound := fun _ => M) hs (Eventually.mono hs fun r hr => (hi r hr).aestronglyMeasurable)
    (hi 0 (mem_of_mem_nhds hs)) hw.aestronglyMeasurable hb (integrable_const _) hn).2
  change HasDerivAt (fun s => ∫ t, z s t ∂AddCircle.haarAddCircle)
    (freqDx f l d x) 0
  change HasDerivAt (fun s => ∫ t, z s t ∂AddCircle.haarAddCircle)
    (freqDx f l d (y 0)) 0 at dh
  rwa [hy] at dh

end

theorem indicatorInner (S : Set Plane) (f g : Plane → ℂ) :
    (fun x => ⟪S.indicator f x, g x⟫_ℝ) = S.indicator (fun x => ⟪f x, g x⟫_ℝ) := by
  funext x
  by_cases hx : x ∈ S <;> simp [hx]

theorem localParts {S U : Set Plane} (hs : IsCompact S) (hu : IsOpen U) (hsu : S ⊆ U)
    {v : Plane} {f g f' g' : Plane → ℂ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hf' : ContinuousOn f' U) (hg' : ContinuousOn g' U)
    (df : ∀ x ∈ U, HasLineDerivAt ℝ f (f' x) x v)
    (dg : ∀ x ∈ U, HasLineDerivAt ℝ g (g' x) x v)
    (hz : ∀ x ∈ U, x ∉ S → f x = 0) :
    (∫ x in S, ⟪f x, g' x⟫_ℝ) = - ∫ x in S, ⟪f' x, g x⟫_ℝ := by
  have hi {l r : Plane → ℂ} (hl : ContinuousOn l U) (hr : ContinuousOn r U) :
      Integrable (fun x => ⟪S.indicator l x, r x⟫_ℝ) (volume : Measure Plane) := by
    rw [indicatorInner, integrable_indicator_iff hs.measurableSet]
    exact (((hl.inner (𝕜 := ℝ) hr).mono hsu).integrableOn_compact hs)
  have hsub : tsupport (S.indicator f) ⊆ S := by
    apply closure_minimal _ hs.isClosed
    intro x hx
    by_contra hn
    exact hx (Set.indicator_of_notMem hn f)
  have dF : ∀ x ∈ tsupport g,
      HasLineDerivAt ℝ (S.indicator f) (S.indicator f' x) x v := by
    intro x _
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      apply (df x (hsu hx)).congr_of_eventuallyEq
      filter_upwards [hu.mem_nhds (hsu hx)] with y hy
      by_cases h : y ∈ S
      · exact Set.indicator_of_mem h f
      · rw [Set.indicator_of_notMem h, hz y hy h]
    · rw [Set.indicator_of_notMem hx]
      have h0 : HasLineDerivAt ℝ (fun _ : Plane => (0 : ℂ)) 0 x v :=
        hasDerivAt_const _ _
      apply h0.congr_of_eventuallyEq
      filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact Set.indicator_of_notMem hy f
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (f := S.indicator f) (f' := S.indicator f') (g := g) (g' := g')
    (v := v) (μ := volume) (hi hf' hg) (hi hf hg') (hi hf hg) dF
    (fun x hx => dg x (hsu (hsub hx)))
  change (∫ x, ⟪S.indicator f x, g' x⟫_ℝ) = - ∫ x, ⟪S.indicator f' x, g x⟫_ℝ at h
  rwa [indicatorInner, indicatorInner, integral_indicator hs.measurableSet,
    integral_indicator hs.measurableSet] at h

section
variable {a b p} {R C : ℝ} {u : ℕ → Beam} (F : Fields a b p R C u)
include F

theorem shiftDerivative (i j : ℕ) (l r : ℤ) (d : Fin 2) (c : ℂ) :
    (∫ x in collar p R, ⟪freqVal (drift (u i)) l x, c * freqDx (u j) r d x⟫_ℝ) =
    - ∫ x in collar p R, ⟪freqDx (drift (u i)) l d x, c * freqVal (u j) r x⟫_ℝ := by
  have ha := mildDrift F i
  have hb := mildField F j
  apply localParts (compactCollar p R) (openFree a b) (collarFree F)
    (ha.valCont l) ((hb.valCont r).const_mul c) (ha.freqDxCont l d)
    ((hb.freqDxCont r d).const_mul c) (ha.freqLine l d)
  · intro x hx
    have h := hb.freqLine r d x hx
    unfold HasLineDerivAt at *
    exact h.const_mul c
  · intro x hx ho
    simp [freqVal, fourierCoeff, driftOff F i x hx ho]

end

theorem scaledYoung (t : ℝ) (z w c : ℂ) (hc : ‖c‖ = 1) :
    -2 * t * ⟪z, c * w⟫_ℝ ≤ t ^ 2 / 4 * ‖w‖ ^ 2 + 4 * ‖z‖ ^ 2 := by
  have h := twoYoung (-t/4) (c * w) z
  rw [real_inner_comm, norm_mul, hc, one_mul] at h
  linarith only [h]

def pieceError (p : Plane) (R : ℝ) (f g : Beam) (r : ℕ) (d : Fin 2) (c : ℂ)
    (k : ℕ) : ℝ :=
  ∫ x in collar p R, ⟪oddFlux f k x, c * column g (k+r) x d⟫_ℝ

section
variable {a b p} {R C : ℝ} {u : ℕ → Beam} (F : Fields a b p R C u)
include F

theorem splitError (i j k : ℕ) :
    errorPair a b (u i) (u j) k =
      pieceError p R (u i) (u j) 0 0 1 k - pieceError p R (u i) (u j) 0 1 Complex.I k -
      (pieceError p R (u i) (u j) 1 0 1 k + pieceError p R (u i) (u j) 1 1 Complex.I k) := by
  have hi {g : Plane → ℂ} (h : RegularMode a b p R g) :
      Integrable (fun x => ⟪oddFlux (u i) k x, g x⟫_ℝ) (volume.restrict (collar p R)) :=
    (((regularOdd F i k).cont.inner (𝕜 := ℝ) h.cont).mono
      (collarFree F)).integrableOn_compact (compactCollar p R)
  rw [collarError F i j k]
  simp only [pieceError, Nat.add_zero, one_mul, lowerOp, upperOp, inner_sub_right, inner_add_right]
  have h₁ := hi (regularColumn F j k 0)
  have h₂ := hi ((regularColumn F j k 1).times Complex.I)
  have h₃ := hi (regularColumn F j (k+1) 0)
  have h₄ := hi ((regularColumn F j (k+1) 1).times Complex.I)
  have hl := h₁.sub h₂
  have hr := h₃.add h₄
  simp only [Pi.sub_def, Pi.add_def] at hl hr
  rw [integral_sub hl hr, integral_sub h₁ h₂, integral_add h₃ h₄]

theorem shiftPoint (i j r L : ℕ) (d : Fin 2) (c : ℂ) (hc : ‖c‖ = 1) (t : ℝ)
    (x : Plane) (hx : x ∈ free a b) :
    -2 * t * (∑ k ∈ Finset.range L,
        ⟪freqDx (drift (u i)) (oddIndex k) d x, c * freqVal (u j) (evenIndex r k) x⟫_ℝ) ≤
      t ^ 2 / 4 * (∫ v, |u j x v| ^ 2 ∂circleLaw) +
      4 * (∫ v, ‖dxBeam (drift (u i)) x v‖ ^ 2 ∂circleLaw) := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun k _ => scaledYoung t
    (freqDx (drift (u i)) (oddIndex k) d x) (freqVal (u j) (evenIndex r k) x) c hc)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((mildField F j).valEnergy _ (evenInj r) L x hx) (by positivity))
    (mul_le_mul_of_nonneg_left ((mildDrift F i).dxEnergy _ oddInj L x hx d) (by norm_num))

theorem pieceBound (i j r L : ℕ) (d : Fin 2) (c : ℂ) (hc : ‖c‖ = 1) (t : ℝ) :
    2 * t * (∑ k ∈ Finset.range L, pieceError p R (u i) (u j) r d c k) ≤
      t ^ 2 / 4 * sizeSq p R (u j) + 4 * gradSq p R (drift (u i)) := by
  let Z (k : ℕ) (x : Plane) :=
    ⟪freqDx (drift (u i)) (oddIndex k) d x, c * freqVal (u j) (evenIndex r k) x⟫_ℝ
  have hz (k : ℕ) : ContinuousOn (Z k) (free a b) :=
    ((mildDrift F i).freqDxCont _ d).inner (𝕜 := ℝ)
      (((mildField F j).valCont _).const_mul c)
  have he (k : ℕ) : pieceError p R (u i) (u j) r d c k = - ∫ x in collar p R, Z k x :=
    shiftDerivative F i j (oddIndex k) (evenIndex r k) d c
  have hb := testOnCollar (collarFree F) (mildField F j) (mildDrift F i)
    Z hz L (t^2/4) 4 (-2*t) (shiftPoint F i j r L d c hc t)
  simp_rw [he]
  rw [Finset.sum_neg_distrib, mul_neg, ← neg_mul, ← neg_mul]
  exact hb

end

theorem transferTest (_s : Setup a b p) {R C : ℝ} {u : ℕ → Beam} {e : ℕ → ℝ}
    (F : Fields a b p R C u) (E : smallExterior p R u e) (i j L : ℕ) (t : ℝ) :
    2 * t * (∑ k ∈ Finset.range L, errorPair a b (u i) (u j) k) ≤
      t ^ 2 * (e j ^ 2 * scale j) + 16 * (e i ^ 2 / scale i) := by
  simp_rw [splitError F i j]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h₁ := pieceBound F i j 0 L 0 1 norm_one t
  have h₂ := pieceBound F i j 0 L 1 Complex.I Complex.norm_I (-t)
  have h₃ := pieceBound F i j 1 L 0 1 norm_one (-t)
  have h₄ := pieceBound F i j 1 L 1 Complex.I Complex.norm_I (-t)
  refine le_trans (b := t ^ 2 * sizeSq p R (u j) + 16 * gradSq p R (drift (u i))) ?_ ?_
  · linarith only [h₁, h₂, h₃, h₄]
  · exact add_le_add (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (sizeSqNonneg p R (drift (u j)))).trans (E.2.2 j).1) (sq_nonneg t))
      (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (gradSqNonneg p R (u i))).trans (E.2.2 i).2) (by norm_num))

theorem shiftedCharacter (l : ℤ) (α t : Dir) :
    fourier l (α - t) = fourier l α * fourier (-l) t := by
  simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, neg_smul,
    AddCircle.toCircle_add, Circle.coe_mul]

theorem reflectedCharacter (l : ℤ) (α t : Dir) :
    fourier l (α - (α + α - t)) = conj (fourier l (α - t)) := by
  rw [← fourier_neg, show α - (α + α - t) = -(α - t) by abel,
    fourier_apply, fourier_apply, smul_neg, neg_smul]

def rayCoeff (h : Dir → ℝ) (l : ℤ) (α : Dir) (t : Dir) : ℂ :=
  fourier l (α - t) * (h t : ℂ)

theorem intRayCoeff (h : Dir → ℝ) (l : ℤ) (α : Dir) :
    (∫ t, rayCoeff h l α t ∂AddCircle.haarAddCircle) =
      fourier l α * fourierCoeff (fun t => (h t : ℂ)) l := by
  unfold fourierCoeff
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [rayCoeff, shiftedCharacter, mul_assoc, smul_eq_mul]

theorem intRayReflected (h : Dir → ℝ) (l : ℤ) (α : Dir) :
    (∫ t, rayCoeff (fun s => h (α + α - s)) l α t ∂AddCircle.haarAddCircle) =
      conj (∫ t, rayCoeff h l α t ∂AddCircle.haarAddCircle) := by
  rw [← integral_conj, ← integral_sub_left_eq_self
    (fun t => conj (rayCoeff h l α t)) AddCircle.haarAddCircle (α + α)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [rayCoeff]
  rw [reflectedCharacter, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

theorem intRayBound (h : Dir → ℝ) (l : ℤ) (α t : Dir) (hh : |h t| ≤ 1) :
    ‖rayCoeff h l α t‖ ≤ 1 := by
  rw [rayCoeff, norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hh

theorem intRayIntegrable (h : Dir → ℝ) (l : ℤ) (α : Dir)
    (hm : Measurable h) (hb : ∀ t, |h t| ≤ 1) :
    Integrable (rayCoeff h l α) AddCircle.haarAddCircle := by
  have hc : Continuous (fun t => fourier l (α - t)) := by fun_prop
  exact Integrable.of_bound (hc.measurable.mul
    (Complex.continuous_ofReal.measurable.comp hm)).aestronglyMeasurable 1
    (ae_of_all _ fun t => intRayBound h l α t (hb t))

theorem modeTrace {a b : Fin m → Plane} {p : Plane} {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) (n : ℕ) (l : ℤ) (α : Dir) (q : Plane)
    (ht : ∀ t, Tendsto (fun x => u n x t - u n x (α + α - t)) (𝓝[free a b] q) (𝓝 0)) :
    Tendsto (fun x => (fourier l α * freqVal (u n) l x).im) (𝓝[free a b] q) (𝓝 0) := by
  let r (x : Plane) (t : Dir) := u n x (α + α - t)
  let Z (x : Plane) (t : Dir) := rayCoeff (u n x) l α t - rayCoeff (r x) l α t
  have ha (x : Plane) := intRayIntegrable _ l α (beamMeas F n x) (F.bounded n x)
  have hb (x : Plane) : Integrable (rayCoeff (r x) l α) AddCircle.haarAddCircle :=
    intRayIntegrable (r x) l α ((beamMeas F n x).comp
      (by fun_prop : Continuous (fun t : Dir => α + α - t)).measurable)
        (fun t => F.bounded n x _)
  have hz (x : Plane) (t : Dir) : ‖Z x t‖ ≤ 2 := by
    have h := (norm_sub_le (rayCoeff (u n x) l α t) (rayCoeff (r x) l α t)).trans
      (add_le_add (intRayBound _ l α t (F.bounded n x t))
        (intRayBound (r x) l α t (F.bounded n x _)))
    simpa only [one_add_one_eq_two] using h
  have lim (t : Dir) : Tendsto (fun x => Z x t) (𝓝[free a b] q) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp (ht t)
    simpa only [Z, rayCoeff, r, Function.comp_def, Complex.ofReal_sub, Complex.ofReal_zero,
      mul_sub, mul_zero] using h.const_mul (fourier l (α - t))
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := AddCircle.haarAddCircle) (F := Z) (f := fun _ => (0 : ℂ)) (fun _ => 2)
    (Eventually.of_forall fun x => ((ha x).sub (hb x)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ (hz x)) (integrable_const _)
    (ae_of_all _ lim)
  rw [integral_zero] at h
  have he (x : Plane) : (∫ t, Z x t ∂AddCircle.haarAddCircle).im / 2 =
      (fourier l α * freqVal (u n) l x).im := by
    unfold Z
    rw [integral_sub (ha x) (hb x)]
    unfold r
    rw [intRayReflected, intRayCoeff, Complex.sub_im, Complex.conj_im, freqVal]
    ring
  have hi := ((Complex.continuous_im.tendsto 0).comp h).div_const 2
  simpa only [Function.comp_def, he, Complex.zero_im, zero_div] using hi

theorem negligibleLine (z v : Plane) :
    volume (Set.range fun t : ℝ => z + t • v) = 0 := by
  classical
  have hlt : Submodule.span ℝ ({v} : Set Plane) ≠ ⊤ := by
    intro h
    have hh := finrank_span_le_card (R := ℝ) ({v} : Set Plane)
    rw [h] at hh
    simp [Plane] at hh
  have h := Measure.addHaar_submodule volume _ hlt
  have hs : (Set.range fun t : ℝ => z + t • v) ⊆
      (fun x => x + -z) ⁻¹' (Submodule.span ℝ ({v} : Set Plane) : Set Plane) := by
    rintro _ ⟨t, rfl⟩
    change z + t • v + -z ∈ Submodule.span ℝ ({v} : Set Plane)
    exact Submodule.mem_span_singleton.mpr ⟨t, by abel⟩
  apply measure_mono_null hs
  rwa [measure_preimage_add_right]

theorem almostFree : ∀ᵐ x ∂(volume : Measure Plane), x ∈ free a b := by
  change ∀ᵐ x ∂(volume : Measure Plane), ∀ i, x ∉ segment ℝ (a i) (b i)
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  apply measure_mono_null _ (negligibleLine (a i) (b i - a i))
  intro x hx
  have hm : x ∈ segment ℝ (a i) (b i) := not_not.mp hx
  rw [segment_eq_image' ℝ] at hm
  exact Set.image_subset_range _ _ hm

theorem avoidTips (v : Plane) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ i, ∀ t : ℝ, a i ≠ x + t • v := by
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  apply measure_mono_null _ (negligibleLine (a i) v)
  intro x hx
  change ¬ ∀ t : ℝ, a i ≠ x + t • v at hx
  push Not at hx
  obtain ⟨t, ht⟩ := hx
  exact ⟨-t, by dsimp only; rw [ht, neg_smul]; abel⟩

theorem lipschitzAcrossZeros (g g' : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hc : Continuous g)
    (hd : ∀ r, g r ≠ 0 → HasDerivAt g (g' r) r ∧ |g' r| ≤ M)
    (s t : ℝ) (hst : s ≤ t) :
    |g t - g s| ≤ M * (t - s) := by
  have step (a b : ℝ) (hab : a ≤ b) (h : ∀ r ∈ Set.Ioo a b, g r ≠ 0) :
      |g b - g a| ≤ M * (b - a) := by
    rcases hab.eq_or_lt with rfl | hab
    · simp
    obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope g g' hab hc.continuousOn
      (fun r hr => (hd r (h r hr)).1)
    have hm := (hd r (h r hr)).2
    rwa [he, abs_div, abs_of_pos (sub_pos.mpr hab), div_le_iff₀ (sub_pos.mpr hab)] at hm
  let K := Set.Icc s t ∩ g ⁻¹' {0}
  by_cases h : K.Nonempty
  · have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
    obtain ⟨a, ha, hmin⟩ := hk.exists_isMinOn h continuousOn_id
    obtain ⟨b, hb, hmax⟩ := hk.exists_isMaxOn h continuousOn_id
    have ha0 : g a = 0 := ha.2
    have hb0 : g b = 0 := hb.2
    have hab : a ≤ b := isMinOn_iff.mp hmin b hb
    have h₁ := step s a ha.1.1 (by
      intro r hr hzero
      exact hr.2.not_ge (isMinOn_iff.mp hmin r ⟨⟨hr.1.le,hr.2.le.trans ha.1.2⟩,hzero⟩))
    have h₂ := step b t hb.1.2 (by
      intro r hr hzero
      exact hr.1.not_ge (isMaxOn_iff.mp hmax r ⟨⟨hb.1.1.trans hr.1.le,hr.2.le⟩,hzero⟩))
    rw [ha0, zero_sub, abs_neg] at h₁
    rw [hb0, sub_zero] at h₂
    exact (abs_sub _ _).trans (by nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left hab hM])
  · apply step _ _ hst
    exact fun r hr he => h ⟨r, ⟨hr.1.le, hr.2.le⟩, he⟩

theorem lineAtTime {W : Plane → ℝ} {d : ℝ} {v x : Plane} {r : ℝ}
    (h : HasLineDerivAt ℝ W d (x + r • v) v) :
    HasDerivAt (fun t : ℝ => W (x + t • v)) d r := by
  unfold HasLineDerivAt at h
  have hh := h.comp_of_eq r ((hasDerivAt_id' r).sub_const r) (by simp)
  simpa only [Function.comp_def, ← add_assoc, sub_smul, mul_one,
    show (fun t : ℝ => W (x + r • v + (t • v - r • v))) =
      (fun t : ℝ => W (x + t • v)) by funext t; congr 1; abel] using hh

theorem slitContinuity {W : Plane → ℝ} (hc : ContinuousOn W (free a b))
    (hz : ∀ x ∉ free a b, W x = 0)
    (ht : ∀ i, ∀ x ∈ openSegment ℝ (a i) (b i),
      Tendsto W (𝓝[free a b] x) (𝓝 0)) (v : Plane) :
    ∀ᵐ x ∂(volume : Measure Plane), Continuous (fun r : ℝ => W (x + r • v)) := by
  filter_upwards [avoidTips a v, avoidTips b v] with x ha hb
  rw [continuous_iff_continuousAt]
  intro r
  have hh : ContinuousAt W (x + r • v) := by
    by_cases h : x + r • v ∈ free a b
    · exact hc.continuousAt ((openFree a b).mem_nhds h)
    · have he := hz _ h
      change ¬ ∀ i, x + r • v ∉ segment ℝ (a i) (b i) at h
      push Not at h
      obtain ⟨i, hi⟩ := h
      rw [ContinuousAt, he]
      exact (tendsto_inf_principal_nhds_iff_of_forall_eq hz).mp
        (ht i _ (mem_openSegment_of_ne_left_right (ha i r) (hb i r) hi))
  exact hh.comp (f := fun t : ℝ => x + t • v) (by fun_prop)

theorem slopeDominated {W D : Plane → ℝ} {v p : Plane} {M R : ℝ} (hv : ‖v‖ = 1)
    (hM : 0 ≤ M) (hz : ∀ x, R < dist x p → W x = 0)
    (hd : ∀ x, W x ≠ 0 → HasLineDerivAt ℝ W (D x) x v ∧ |D x| ≤ M)
    (x : Plane) (hx : Continuous (fun r : ℝ => W (x + r • v)))
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ‖r⁻¹ • (W (x + r • v) - W x)‖ ≤ (Metric.closedBall p (R+1)).indicator (fun _ => M) x := by
  by_cases h : x ∈ Metric.closedBall p (R+1)
  · rw [Set.indicator_of_mem h, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hr,
      inv_mul_le_iff₀ hr, mul_comm r]
    have hh := lipschitzAcrossZeros (fun t : ℝ => W (x + t • v))
      (fun t => D (x + t • v)) hM hx (fun t ht => ⟨lineAtTime (hd _ ht).1, (hd _ ht).2⟩)
      0 r hr.le
    simpa only [zero_smul, add_zero, sub_zero] using hh
  · have hx' : R + 1 < dist x p := lt_of_not_ge h
    have hy : R < dist (x + r • v) p := by
      have hh := dist_triangle x (x + r • v) p
      rw [dist_comm x (x + r • v), dist_eq_norm (x + r • v) x, add_sub_cancel_left, norm_smul, hv, Real.norm_eq_abs,
        abs_of_pos hr] at hh
      linarith only [hh, hx', hr']
    rw [Set.indicator_of_notMem h, hz _ hy, hz x (by linarith only [hx'])]
    simp

theorem integralLineZero {W D : Plane → ℝ} {v p : Plane} {M R : ℝ} (hv : ‖v‖ = 1)
    (hM : 0 ≤ M) (hz : ∀ x, R < dist x p → W x = 0)
    (hd : ∀ x, W x ≠ 0 → HasLineDerivAt ℝ W (D x) x v ∧ |D x| ≤ M)
    (ha : ∀ᵐ x ∂(volume : Measure Plane), HasLineDerivAt ℝ W (D x) x v)
    (hc : ∀ᵐ x ∂(volume : Measure Plane), Continuous (fun r : ℝ => W (x + r • v)))
    (hi : Integrable W volume) : (∫ x, D x) = 0 := by
  let Q (r : ℝ) (x : Plane) := r⁻¹ • (W (x + r • v) - W x)
  let G := (Metric.closedBall p (R+1)).indicator (fun _ => M)
  have hg : Integrable G volume := by
    apply (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
    exact integrableOn_const (isCompact_closedBall p (R+1)).measure_lt_top.ne
  have hq (r : ℝ) : Integrable (Q r) volume :=
    ((hi.comp_add_right (r • v)).sub hi).const_mul r⁻¹
  have he (r : ℝ) : (∫ x, Q r x) = 0 := by
    unfold Q
    rw [integral_smul, integral_sub (hi.comp_add_right (r • v)) hi, integral_add_right_eq_self]
    simp
  have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(volume : Measure Plane), ‖Q r x‖ ≤ G x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with r hr hr'
    exact hc.mono fun x hx => slopeDominated hv hM hz hd x hx r hr hr'
  have hh := tendsto_integral_filter_of_dominated_convergence (F := Q) (f := D) G
    (Eventually.of_forall fun r => (hq r).aestronglyMeasurable) hb hg
    (ha.mono fun x hx => hx.tendsto_slope_zero_right)
  simp_rw [he] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

def axis (d : Fin 2) : Plane := EuclideanSpace.single d 1

structure Jet where
  val : Plane → ℂ
  dx : Fin 2 → Plane → ℂ
  dd : Fin 2 → Fin 2 → Plane → ℂ

structure JetOK (R : ℝ) (f : Jet) : Prop where
  val : RegularMode a b p R f.val
  dx : ∀ d, RegularMode a b p R (f.dx d)
  dd : ∀ d e, RegularMode a b p R (f.dd d e)
  first : ∀ d x, x ∈ free a b → HasLineDerivAt ℝ f.val (f.dx d x) x (axis d)
  second : ∀ d e x, x ∈ free a b → HasLineDerivAt ℝ (f.dx d) (f.dd d e x) x (axis e)
  symm : ∀ d e x, x ∈ free a b → f.dd d e x = f.dd e d x

def glue (f g z : Jet) (d : Fin 2) (x : Plane) : ℂ :=
  (conj (f.val x) - z.val x * f.val x) * g.dx d x +
  (conj (g.val x) - z.val x * g.val x) * f.dx d x -
  f.val x * g.val x * z.dx d x

def changeGlue (f g z : Jet) (d e : Fin 2) (x : Plane) : ℂ :=
  ((conj (f.dx e x) - (z.dx e x * f.val x + z.val x * f.dx e x)) * g.dx d x +
    (conj (f.val x) - z.val x * f.val x) * g.dd d e x) +
  ((conj (g.dx e x) - (z.dx e x * g.val x + z.val x * g.dx e x)) * f.dx d x +
    (conj (g.val x) - z.val x * g.val x) * f.dd d e x) -
  ((f.dx e x * g.val x + f.val x * g.dx e x) * z.dx d x +
    f.val x * g.val x * z.dd d e x)

def defect (f g : Jet) (x : Plane) : ℝ :=
  (conj (f.dx 0 x) * g.dx 1 x - conj (f.dx 1 x) * g.dx 0 x).im

section
variable {a b p} {R : ℝ} {f g : Plane → ℂ}

theorem RegularMode.mul (hf : RegularMode a b p R f) (hg : RegularMode a b p R g) :
    RegularMode a b p R (fun x => f x * g x) := by
  obtain ⟨M,hM⟩ := hf.bound
  obtain ⟨N,hN⟩ := hg.bound
  refine ⟨hf.cont.mul hg.cont, ⟨M*N, fun x hx => ?_⟩,
    fun x hx => by rw [hf.vanishes x hx, zero_mul]⟩
  rw [norm_mul]
  exact mul_le_mul (hM x hx) (hN x hx) (norm_nonneg _) ((norm_nonneg _).trans (hM x hx))

theorem RegularMode.starVal (hf : RegularMode a b p R f) :
    RegularMode a b p R (fun x => conj (f x)) := by
  obtain ⟨M,hM⟩ := hf.bound
  refine ⟨Complex.conjCLE.continuous.comp_continuousOn hf.cont, ⟨M, fun x hx => ?_⟩,
    fun x hx => by rw [hf.vanishes x hx, map_zero]⟩
  rw [Complex.norm_conj]
  exact hM x hx

theorem RegularMode.integrableIm (hf : RegularMode a b p R f) :
    Integrable (fun x => (f x).im) (volume.restrict (free a b)) := by
  obtain ⟨M,hM⟩ := hf.bound
  let B := Metric.closedBall p (2*R)
  have hi : Integrable (B.indicator (fun _ => M)) (volume : Measure Plane) := by
    apply (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
    exact integrableOn_const (isCompact_closedBall p (2*R)).measure_lt_top.ne
  have hm := (openFree a b).measurableSet
  refine hi.restrict.mono'
    ((Complex.continuous_im.comp_continuousOn hf.cont).aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  by_cases h : x ∈ B
  · rw [Set.indicator_of_mem h, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (hM x hx)
  · have ho : 2 * R < dist x p := lt_of_not_ge h
    simp [h, hf.vanishes x ho]

theorem RegularMode.traceMul (hg : RegularMode a b p R g) (q : Plane)
    (hf : Tendsto f (𝓝[free a b] q) (𝓝 0)) :
    Tendsto (fun x => f x * g x) (𝓝[free a b] q) (𝓝 0) := by
  obtain ⟨M,hM⟩ := hg.bound
  apply hf.zero_mul_isBoundedUnder_le
  exact ⟨M, eventually_mem_nhdsWithin.mono hM⟩

end

section
variable {a b p} {R : ℝ} {f g z : Jet}
    (hf : JetOK a b p R f) (hg : JetOK a b p R g) (hz : JetOK a b p R z)
include hf hg hz

theorem regularGlue (d : Fin 2) : RegularMode a b p R (glue f g z d) :=
  ((((hf.val.starVal.sub (hz.val.mul hf.val)).mul (hg.dx d))).add
    ((hg.val.starVal.sub (hz.val.mul hg.val)).mul (hf.dx d))).sub
      ((hf.val.mul hg.val).mul (hz.dx d))

theorem regularChange (d e : Fin 2) : RegularMode a b p R (changeGlue f g z d e) := by
  have step {l r : Jet} (hl : JetOK a b p R l) (hr : JetOK a b p R r) :=
    ((((hl.dx e).starVal.sub (((hz.dx e).mul hl.val).add (hz.val.mul (hl.dx e)))).mul
      (hr.dx d)).add ((hl.val.starVal.sub (hz.val.mul hl.val)).mul (hr.dd d e)))
  exact ((step hf hg).add (step hg hf)).sub
    (((((hf.dx e).mul hg.val).add (hf.val.mul (hg.dx e))).mul (hz.dx d)).add
      ((hf.val.mul hg.val).mul (hz.dd d e)))

theorem deriveGlue (d e : Fin 2) (x : Plane) (hx : x ∈ free a b) :
    HasLineDerivAt ℝ (fun y => (glue f g z d y).im) (changeGlue f g z d e x).im x (axis e) := by
  let y (r : ℝ) := x + r • axis e
  have hy : y 0 = x := by simp [y]
  have val {l : Jet} (h : JetOK a b p R l) :
      HasDerivAt (fun r => l.val (y r)) (l.dx e x) 0 := h.first e x hx
  have dx {l : Jet} (h : JetOK a b p R l) :
      HasDerivAt (fun r => l.dx d (y r)) (l.dd d e x) 0 := h.second d e x hx
  have step {l r : Jet} (hl : JetOK a b p R l) (hr : JetOK a b p R r) :=
    ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (val hl)).sub
      ((val hz).mul (val hl))).mul (dx hr)
  have h := ((step hf hg).add (step hg hf)).sub (((val hf).mul (val hg)).mul (dx hz))
  simp only [hy, Function.comp_apply, Pi.mul_apply, Pi.sub_apply] at h
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h

set_option maxHeartbeats 600000 in
theorem glueCurl (x : Plane) (hx : x ∈ free a b) :
    (changeGlue f g z 1 0 x).im - (changeGlue f g z 0 1 x).im = 2 * defect f g x := by
  have he : changeGlue f g z 1 0 x - changeGlue f g z 0 1 x =
      (conj (f.dx 0 x) * g.dx 1 x - conj (f.dx 1 x) * g.dx 0 x) +
      (conj (g.dx 0 x) * f.dx 1 x - conj (g.dx 1 x) * f.dx 0 x) := by
    unfold changeGlue
    rw [hf.symm 1 0 x hx, hg.symm 1 0 x hx, hz.symm 1 0 x hx]
    ring
  rw [← Complex.sub_im, he]
  simp only [defect, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.conj_im,
    Complex.conj_re]
  ring

end

theorem regularIntegralZero {a b : Fin m → Plane} {p : Plane} {R : ℝ} {f g : Plane → ℂ}
    (hf : RegularMode a b p R f) (hg : RegularMode a b p R g) (d : Fin 2)
    (hd : ∀ x ∈ free a b, HasLineDerivAt ℝ (fun y => (f y).im) (g x).im x (axis d))
    (ht : ∀ i, ∀ x ∈ openSegment ℝ (a i) (b i),
      Tendsto f (𝓝[free a b] x) (𝓝 0)) :
    (∫ x in free a b, (g x).im) = 0 := by
  let W := (free a b).indicator (fun y => (f y).im)
  have ho := openFree a b
  have he (x : Plane) (hx : x ∈ free a b) : W x = (f x).im := Set.indicator_of_mem hx _
  have hn (x : Plane) (hx : x ∉ free a b) : W x = 0 := Set.indicator_of_notMem hx _
  have ha (x : Plane) (hx : x ∈ free a b) : HasLineDerivAt ℝ W (g x).im x (axis d) :=
    (hd x hx).congr_of_eventuallyEq (by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact he y hy)
  have hc : ContinuousOn W (free a b) :=
    (Complex.continuous_im.comp_continuousOn hf.cont).congr he
  have hw : ∀ i, ∀ x ∈ openSegment ℝ (a i) (b i), Tendsto W (𝓝[free a b] x) (𝓝 0) := by
    intro i x hx
    have hh := (Complex.continuous_im.tendsto 0).comp (ht i x hx)
    exact hh.congr' (eventually_mem_nhdsWithin.mono fun y hy => (he y hy).symm)
  obtain ⟨M,hM⟩ := hg.bound
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero
    (f := fun x => (g x).im) ((almostFree a b).mono fun _ h hn' => (hn' h).elim)]
  refine integralLineZero (D := fun x => (g x).im) (W := W) (v := axis d) (p := p)
    (R := 2*R) (M := |M|) (by simp [axis]) (abs_nonneg _) ?_ ?_
    ((almostFree a b).mono ha) (slitContinuity a b hc hn hw _)
    ((integrable_indicator_iff ho.measurableSet).mpr hf.integrableIm)
  · intro x hx
    by_cases h : x ∈ free a b
    · rw [he x h, hf.vanishes x hx, Complex.zero_im]
    · exact hn x h
  · intro x hx
    have h : x ∈ free a b := by by_contra h; exact hx (hn x h)
    exact ⟨ha x h, (Complex.abs_im_le_norm _).trans ((hM x h).trans (le_abs_self _))⟩

def JetTrace (f z : Jet) : Prop :=
  ∀ i, ∀ x ∈ openSegment ℝ (a i) (b i),
    Tendsto (fun y => conj (f.val y) - z.val y * f.val y) (𝓝[free a b] x) (𝓝 0)

def JetFlat (z : Jet) : Prop :=
  ∀ i, ∀ x ∈ openSegment ℝ (a i) (b i), ∀ d, ∀ᶠ y in 𝓝 x, z.dx d y = 0

section
variable {a b p} {R : ℝ} {f g z : Jet}
    (hf : JetOK a b p R f) (hg : JetOK a b p R g) (hz : JetOK a b p R z)
    (tf : JetTrace a b f z) (tg : JetTrace a b g z) (tz : JetFlat a b z)
include hf hg hz tf tg tz

theorem changeZero (d e : Fin 2) :
    (∫ x in free a b, (changeGlue f g z d e x).im) = 0 := by
  apply regularIntegralZero (regularGlue hf hg hz d) (regularChange hf hg hz d e)
    e (deriveGlue hf hg hz d e)
  intro i x hx
  have h := ((hg.dx d).traceMul x (tf i x hx)).add ((hf.dx d).traceMul x (tg i x hx))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (tz i x hx d)] with y hy
  rw [glue, hy, mul_zero, sub_zero]

theorem defectZero : (∫ x in free a b, defect f g x) = 0 := by
  have he : (∫ x in free a b, (changeGlue f g z 1 0 x).im - (changeGlue f g z 0 1 x).im) =
      (∫ x in free a b, 2 * defect f g x) :=
    setIntegral_congr_fun (openFree a b).measurableSet (glueCurl hf hg hz)
  rw [integral_sub (regularChange hf hg hz 1 0).integrableIm
      (regularChange hf hg hz 0 1).integrableIm,
    changeZero hf hg hz tf tg tz, changeZero hf hg hz tf tg tz, integral_const_mul] at he
  linarith only [he]

end

def diffJet (f : Plane → ℂ) : Jet where
  val := f
  dx d x := fderiv ℝ f x (axis d)
  dd d e x := fderiv ℝ (fderiv ℝ f) x (axis e) (axis d)

theorem continuousRegular (f : Plane → ℂ) {R : ℝ} (h : Continuous f)
    (hz : ∀ x, 2 * R < dist x p → f x = 0) : RegularMode a b p R f := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall p (2*R)).exists_bound_of_continuousOn h.continuousOn
  refine ⟨h.continuousOn, ⟨|M|, fun x _ => ?_⟩, hz⟩
  rcases le_or_gt (dist x p) (2*R) with he|he
  · exact (hM x he).trans (le_abs_self _)
  · rw [hz x he, norm_zero]
    exact abs_nonneg _

theorem smoothJet {f : Plane → ℂ} {R : ℝ} (h : ContDiff ℝ 2 f)
    (hz : ∀ x, 2 * R < dist x p → f x = 0) : JetOK a b p R (diffJet f) := by
  have h₁ : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := h₁.fderiv_right (by norm_num)
  have off {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {g : Plane → V} (h₀ : ∀ x, 2*R < dist x p → g x = 0) :
      ∀ x, 2*R < dist x p → fderiv ℝ g x = 0 := by
    intro x hx
    have he : g =ᶠ[𝓝 x] (fun _ => (0 : V)) := by
      filter_upwards [(isOpen_lt continuous_const (by fun_prop :
        Continuous (fun y : Plane => dist y p))).mem_nhds hx] with y hy
      exact h₀ y hy
    exact he.fderiv_eq.trans (fderiv_const_apply _)
  refine ⟨continuousRegular a b p f h.continuous hz, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    exact continuousRegular a b p _ (h₁.continuous.clm_apply (continuous_const (y := axis d)))
      (fun x hx => by simp [diffJet, off hz x hx])
  · intro d e
    exact continuousRegular a b p _
      ((h₂.continuous.clm_apply (continuous_const (y := axis e))).clm_apply
        (continuous_const (y := axis d)))
      (fun x hx => by simp [diffJet, off (off hz) x hx])
  · intro d x _
    exact ((h.differentiable (by norm_num) x).hasFDerivAt).hasLineDerivAt _
  · intro d e x _
    let L := ContinuousLinearMap.apply ℝ ℂ (axis d)
    exact (L.hasFDerivAt.comp x (h₁.differentiable (by norm_num) x).hasFDerivAt).hasLineDerivAt
      (axis e)
  · intro d e x _
    exact (h.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (axis e) (axis d)

def coordBeam (f : Beam) (d : Fin 2) : Beam := fun x t => dxBeam f x t (axis d)

def modeJet (f : Beam) (l : ℤ) : Jet where
  val := freqVal f l
  dx := freqDx f l
  dd d e := freqDx (coordBeam f d) l e

section
variable {a b p} {R C : ℝ} {u : ℕ → Beam} (F : Fields a b p R C u)
include F

theorem evalDxBeam (n : ℕ) (d : Fin 2) (x : Plane) (hx : x ∈ free a b) (t : Dir) :
    dxBeam (coordBeam (u n) d) x t =
    (ContinuousLinearMap.apply ℝ ℝ (axis d)).comp
      (fderiv ℝ (fun y => dxBeam (u n) y t) x) := by
  have h : ContDiffOn ℝ 1 (fun y => dxBeam (u n) y t) (free a b) :=
    (F.smooth n t).fderiv_of_isOpen (openFree a b) (by norm_num)
  have hh := (h.differentiableOn (by norm_num)).differentiableAt ((openFree a b).mem_nhds hx)
  exact ((ContinuousLinearMap.apply ℝ ℝ (axis d)).hasFDerivAt.comp x hh.hasFDerivAt).fderiv

set_option maxHeartbeats 600000 in
theorem mildCoord (n : ℕ) (d : Fin 2) : Mild a b (coordBeam (u n) d) := by
  have hp := F.positive
  refine ⟨fun x hx => measVariation F n x hx (axis d), ?_, ⟨C / scale n, ?_⟩,
    ⟨C / scale n ^ 2, ?_⟩⟩
  · intro t
    have h : ContDiffOn ℝ 1 (fun y => dxBeam (u n) y t) (free a b) :=
      (F.smooth n t).fderiv_of_isOpen (openFree a b) (by norm_num)
    exact h.clm_apply contDiffOn_const
  · intro x hx t
    exact ((dxBeam (u n) x t).unit_le_opNorm _ (by simp [axis])).trans (F.first n x hx t)
  · intro x hx t
    rw [evalDxBeam F n d x hx t]
    refine ContinuousLinearMap.opNorm_le_bound _ (by unfold scale; positivity) ?_
    intro y
    let L := fderiv ℝ (fun z => dxBeam (u n) z t) x
    exact ((L y).unit_le_opNorm (axis d) (by simp [axis])).trans ((L.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (F.second n x hx t) (norm_nonneg _)))

theorem outsideCoord (n : ℕ) (d : Fin 2) (x : Plane) (hx : 2 * R < dist x p) (t : Dir) :
    coordBeam (u n) d x t = 0 := by
  have he : (fun y => u n y t) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop :
      Continuous (fun y : Plane => dist y p))).mem_nhds hx] with y hy
    exact F.zero n y t (le_of_lt hy)
  have hd : dxBeam (u n) x t = 0 := he.fderiv_eq.trans (fderiv_const_apply _)
  simp [coordBeam, hd]

theorem modeJetOK (n : ℕ) (l : ℤ) : JetOK a b p R (modeJet (u n) l) := by
  have reg {f : Beam} (h : Mild a b f) (hz : ∀ x, 2 * R < dist x p → ∀ t, f x t = 0) :
      RegularMode a b p R (freqVal f l) := by
    obtain ⟨M,hM⟩ := h.valBound
    refine ⟨h.valCont l, ⟨M, fun x hx => ?_⟩, fun x hx => ?_⟩
    · unfold freqVal fourierCoeff
      apply le_trans (norm_integral_le_of_norm_le_const (C := M) ?_) (by simp)
      refine ae_of_all _ fun t => ?_
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
      exact hM x hx t
    · simp [freqVal, fourierCoeff, hz x hx]
  refine ⟨reg (mildField F n) (fun x hx t => F.zero n x t hx.le),
    fun d => reg (mildCoord F n d) (outsideCoord F n d), ?_,
    fun d => (mildField F n).freqLine l d,
    fun d e => (mildCoord F n d).freqLine l e, ?_⟩
  · intro d e
    have hd := mildCoord F n d
    obtain ⟨M,hM⟩ := hd.dxBound
    refine ⟨hd.freqDxCont l e, ⟨M, fun x hx => ?_⟩, fun x hx => ?_⟩
    · change ‖freqDx (coordBeam (u n) d) l e x‖ ≤ M
      unfold freqDx fourierCoeff
      apply le_trans (norm_integral_le_of_norm_le_const (C := M) ?_) (by simp)
      refine ae_of_all _ fun t => ?_
      unfold angularPart
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
      exact ((dxBeam (coordBeam (u n) d) x t).unit_le_opNorm _ (by simp)).trans (hM x hx t)
    · have ho (t : Dir) : dxBeam (coordBeam (u n) d) x t = 0 := by
        have he : (fun y => coordBeam (u n) d y t) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isOpen_lt continuous_const (by fun_prop :
            Continuous (fun y : Plane => dist y p))).mem_nhds hx] with y hy
          exact outsideCoord F n d y hy t
        exact he.fderiv_eq.trans (fderiv_const_apply _)
      simp [modeJet, freqDx, fourierCoeff, angularPart, ho]
  · intro d e x hx
    have he : angularPart (coordBeam (u n) d) x e = angularPart (coordBeam (u n) e) x d := by
      funext t
      unfold angularPart
      rw [evalDxBeam F n d x hx, evalDxBeam F n e x hx]
      exact congrArg Complex.ofReal (((F.smooth n t).contDiffAt
        ((openFree a b).mem_nhds hx)).isSymmSndFDerivAt (by simp) (axis e) (axis d))
    exact congrArg (fun z => fourierCoeff z l) he

end

open scoped Manifold in
theorem bankCutoff (s : Setup a b p) {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) (i : Fin m) :
    ∃ h : Plane → ℝ, ContDiff ℝ 2 h ∧
      (∀ x, 2*R < dist x p → h x = 0) ∧
      (∀ j, ∀ x ∈ segment ℝ (a j) (b j), ∀ᶠ y in 𝓝 x, h y = if i = j then 1 else 0) := by
  let S := (Metric.ball p R)ᶜ ∪ ⋃ j : {j : Fin m // i ≠ j}, segment ℝ (a j) (b j)
  have hs : IsClosed S := Metric.isOpen_ball.isClosed_compl.union
    (isClosed_iUnion_of_finite fun _ => closedPiece _ _)
  have hd : Disjoint S (segment ℝ (a i) (b i)) := by
    apply Set.disjoint_left.mpr
    intro x hx hi
    rcases hx with h|h
    · exact h (F.covers i hi)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact Set.disjoint_left.mp (s.apart i j j.property) hi hj
  obtain ⟨h,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, Plane) (n := 2) hs (closedPiece _ _) hd
  have hh := contMDiff_iff_contDiff.mp h.contMDiff
  refine ⟨h, hh.of_le (by norm_num), ?_, ?_⟩
  · intro x hx
    have hxs : x ∈ S := Or.inl (fun h => by linarith [Metric.mem_ball.mp h, F.radius])
    exact (h₀.filter_mono (nhds_le_nhdsSet hxs)).self_of_nhds
  · intro j x hx
    by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      exact h₁.filter_mono (nhds_le_nhdsSet hx)
    · rw [if_neg he]
      have hxs : x ∈ S := Or.inr (Set.mem_iUnion.mpr ⟨⟨j,he⟩,hx⟩)
      exact h₀.filter_mono (nhds_le_nhdsSet hxs)

theorem bankPhase (s : Setup a b p) {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) (w : Fin m → ℂ) :
    ∃ z : Jet, JetOK a b p R z ∧ JetFlat a b z ∧
      ∀ i, ∀ x ∈ openSegment ℝ (a i) (b i), ∀ᶠ y in 𝓝 x, z.val y = w i := by
  choose h hc hz hr using bankCutoff a b p s F
  let g (x : Plane) := ∑ i, h i x • w i
  have hgc : ContDiff ℝ 2 g :=
    ContDiff.sum (fun i _ => (hc i).smul contDiff_const)
  have hgz (x : Plane) (hx : 2*R < dist x p) : g x = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hz i x hx, zero_smul]
  have he (i : Fin m) (x : Plane) (hx : x ∈ openSegment ℝ (a i) (b i)) :
      g =ᶠ[𝓝 x] (fun _ => w i) := by
    have h := eventually_all.mpr (fun j => hr j i x (openSegment_subset_segment ℝ _ _ hx))
    filter_upwards [h] with y hy
    unfold g
    rw [Finset.sum_eq_single i]
    · rw [hy, if_pos rfl, one_smul]
    · intro j _ hj
      rw [hy, if_neg hj, zero_smul]
    · simp
  refine ⟨diffJet g, smoothJet a b p hgc hgz, ?_, he⟩
  intro i x hx d
  filter_upwards [(he i x hx).fderiv (𝕜 := ℝ)] with y hy
  change fderiv ℝ g y (axis d) = 0
  rw [hy, fderiv_const_apply]
  rfl

theorem velocityInj : Function.Injective velocity := by
  intro x y h
  have he : fourier 1 x = fourier 1 y := by
    apply Complex.ext
    · simpa [velocity] using congrArg (fun z : Plane => z 0) h
    · simpa [velocity] using congrArg (fun z : Plane => z 1) h
  rw [fourier_one, fourier_one] at he
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext he)

theorem commonAngles (s : Setup a b p) {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) :
    ∃ α : Fin m → Dir, ∀ n i, ∀ q ∈ openSegment ℝ (a i) (b i), ∀ t,
      Tendsto (fun x => u n x t - u n x (α i + α i - t)) (𝓝[free a b] q) (𝓝 0) := by
  choose α hα _ using F.trace 0
  refine ⟨α, fun n i => ?_⟩
  obtain ⟨β,hβ,ht⟩ := F.trace n i
  have hne : ‖b i - a i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (s.length i).symm)
  have he : α i = β := velocityInj (smul_right_injective Plane hne ((hα i).symm.trans hβ))
  rw [he]
  exact ht

theorem phaseAlgebra (w z : ℂ) (hw : ‖w‖ = 1) :
    conj z - w ^ 2 * z = (-2 * Complex.I * w) * ((w * z).im : ℂ) := by
  have h : w * conj w = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hw]
    norm_num
  calc
    _ = -w * (w*z - conj w * conj z) := by linear_combination -conj z * h
    _ = _ := by
      rw [Complex.im_eq_sub_conj, map_mul]
      field_simp

theorem tracedJet {a b : Fin m → Plane} {p : Plane} {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) (n : ℕ) (l : ℤ) (α : Fin m → Dir) (z : Jet)
    (ht : ∀ i, ∀ q ∈ openSegment ℝ (a i) (b i), ∀ t,
      Tendsto (fun x => u n x t - u n x (α i + α i - t)) (𝓝[free a b] q) (𝓝 0))
    (hz : ∀ i, ∀ x ∈ openSegment ℝ (a i) (b i), ∀ᶠ y in 𝓝 x,
      z.val y = fourier l (α i) ^ 2) :
    JetTrace a b (modeJet (u n) l) z := by
  intro i x hx
  let w := fourier l (α i)
  have hw : ‖w‖ = 1 := by unfold w; rw [fourier_apply, Circle.norm_coe]
  have hh := (Complex.continuous_ofReal.tendsto 0).comp (modeTrace F n l (α i) x (ht i x hx))
  have h := hh.const_mul (-2 * Complex.I * w)
  rw [Complex.ofReal_zero, mul_zero] at h
  apply h.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hz i x hx)] with y hy
  rw [hy]
  exact (phaseAlgebra w _ hw).symm

theorem shiftedProduct (x y z w : ℂ) :
    ⟪x - Complex.I*y, z - Complex.I*w⟫_ℝ =
      (⟪x,z⟫_ℝ + ⟪y,w⟫_ℝ) + (conj x*w - conj y*z).im ∧
    ⟪x + Complex.I*y, z + Complex.I*w⟫_ℝ =
      (⟪x,z⟫_ℝ + ⟪y,w⟫_ℝ) - (conj x*w - conj y*z).im := by
  constructor <;> simp [real_inner_eq_re_inner ℂ, Complex.mul_re, Complex.mul_im] <;> ring

theorem bankBoth (s : Setup a b p) {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) (i j k : ℕ) :
    (∫ x in free a b, ⟪lowerOp (u i) k x, lowerOp (u j) k x⟫_ℝ) =
      modePair a b (u i) (u j) k ∧
    (∫ x in free a b, ⟪column (u i) k x 0 + Complex.I * column (u i) k x 1,
      column (u j) k x 0 + Complex.I * column (u j) k x 1⟫_ℝ) =
      modePair a b (u i) (u j) k := by
  let l : ℤ := (2*k : ℕ)
  let f := modeJet (u i) l
  let g := modeJet (u j) l
  have hf := modeJetOK F i l
  have hg := modeJetOK F j l
  obtain ⟨α,ht⟩ := commonAngles a b p s F
  obtain ⟨z,hz,hflat,htr⟩ := bankPhase a b p s F (fun t => fourier l (α t) ^ 2)
  have he : (∫ x in free a b, defect f g x) = 0 :=
    defectZero hf hg hz (tracedJet F i l α z (ht i) htr) (tracedJet F j l α z (ht j) htr) hflat
  have hd : Integrable (defect f g) (volume.restrict (free a b)) :=
    ((((hf.dx 0).starVal.mul (hg.dx 1)).sub ((hf.dx 1).starVal.mul (hg.dx 0)))).integrableIm
  let Z (x : Plane) := ∑ d : Fin 2, ⟪column (u i) k x d, column (u j) k x d⟫_ℝ
  have hi : Integrable Z (volume.restrict (free a b)) :=
    integrable_finsetSum _ fun d _ =>
      (regularColumn F i k d).integrableInner (regularColumn F j k d)
  constructor
  · refine Eq.trans (b := ∫ x in free a b, Z x + defect f g x) ?_ ?_
    · apply setIntegral_congr_fun (openFree a b).measurableSet
      intro x _
      simp only [Z, Fin.sum_univ_two]
      exact (shiftedProduct (column (u i) k x 0) (column (u i) k x 1)
        (column (u j) k x 0) (column (u j) k x 1)).1
    · rw [integral_add hi hd, he, add_zero]
      rfl
  · refine Eq.trans (b := ∫ x in free a b, Z x - defect f g x) ?_ ?_
    · apply setIntegral_congr_fun (openFree a b).measurableSet
      intro x _
      simp only [Z, Fin.sum_univ_two]
      exact (shiftedProduct (column (u i) k x 0) (column (u i) k x 1)
        (column (u j) k x 0) (column (u j) k x 1)).2
    · rw [integral_sub hi hd, he, sub_zero]
      rfl

theorem bankIdentity (s : Setup a b p) {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) (i j k : ℕ) :
    (∫ x in free a b, ⟪lowerOp (u i) k x, lowerOp (u j) k x⟫_ℝ) =
        modePair a b (u i) (u j) k ∧
    (∫ x in free a b, ⟪upperOp (u i) k x, upperOp (u j) k x⟫_ℝ) =
        modePair a b (u i) (u j) (k+1) :=
  ⟨(bankBoth a b p s F i j k).1, (bankBoth a b p s F i j (k+1)).2⟩

theorem greenStep (s : Setup a b p) {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) (i j k : ℕ) :
    modePair a b (u i) (u j) k - modePair a b (u i) (u j) (k+1) =
      errorPair a b (u i) (u j) k + errorPair a b (u j) (u i) k := by
  obtain ⟨hl, hu⟩ := bankIdentity a b p s F i j k
  exact integratedStep F i j k hl hu

theorem sumFlux (s : Setup a b p) {R C : ℝ} {u : ℕ → Beam} {e : ℕ → ℝ}
    (F : Fields a b p R C u) (E : smallExterior p R u e) (i j L : ℕ) :
    |∑ k ∈ Finset.range L, errorPair a b (u i) (u j) k| ≤ 4 * e i * e j * decay i j := by
  rcases le_total j i with h | h
  · exact closeScale i j h (e i) (e j) _ (E.1 i) (E.1 j) (directTest a b p s F E i j L)
  · have hd : decay i j = decay j i := by unfold decay; rw [add_comm]
    rw [hd, show 4 * e i * e j = 4 * e j * e i by ring]
    exact closeScale j i h (e j) (e i) _ (E.1 j) (E.1 i) (transferTest a b p s F E i j L)

theorem telescopeModes (z x y : ℕ → ℝ) (A : ℝ)
    (ht : Tendsto z atTop (𝓝 0)) (hs : ∀ k, z k - z (k+1) = x k + y k)
    (hx : ∀ L, |∑ k ∈ Finset.range L, x k| ≤ A)
    (hy : ∀ L, |∑ k ∈ Finset.range L, y k| ≤ A) : |z 0| ≤ A + A := by
  have hh : Tendsto (fun L => |z 0 - z L|) atTop (𝓝 |z 0|) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := z 0)).sub ht).abs
  apply le_of_tendsto' hh
  intro L
  rw [← Finset.sum_range_sub' z L]
  simp_rw [hs, Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (hx L) (hy L))

theorem modeEstimate (s : Setup a b p) {R C : ℝ} {u : ℕ → Beam} {e : ℕ → ℝ}
    (F : Fields a b p R C u) (E : smallExterior p R u e) :
    ∃ K : ℝ, 0 < K ∧ ∀ i j,
      |correlations a b u i j| ≤ K * e i * e j * decay i j := by
  refine ⟨8, by norm_num, ?_⟩
  intro i j
  rw [meanPair a b p s F i j]
  have hy (L : ℕ) : |∑ k ∈ Finset.range L, errorPair a b (u j) (u i) k| ≤
      4 * e i * e j * decay i j := by
    have eq : 4 * e i * e j * decay i j = 4 * e j * e i * decay j i := by
      have h : decay i j = decay j i := by unfold decay; rw [add_comm]
      rw [h]
      ring
    rw [eq]
    exact sumFlux a b p s F E j i L
  have h := telescopeModes _ _ _ _ (pairTail a b p s F i j)
    (greenStep a b p s F i j) (sumFlux a b p s F E i j) hy
  linarith only [h]

abbrev Gradient := Plane → Plane →L[ℝ] ℝ

def powerAt (G : Gradient) (x : Plane) : ℝ :=
  ∑ d : Fin 2, (G x (EuclideanSpace.single d 1)) ^ 2

def totalPower (G : Gradient) : ℝ := ∫ x, powerAt G x

structure Potential (g : Plane → ℝ) (G : Gradient) : Prop where
  deriv : ∀ x ∈ free a b, HasFDerivAt g (G x) x
  cont : ContinuousOn G (free a b)
  finite : Integrable (powerAt G) volume

theorem powerPos (G : Gradient) (x : Plane) : 0 ≤ powerAt G x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem totalPos (G : Gradient) : 0 ≤ totalPower G := integral_nonneg (powerPos G)

theorem payStep (G : Gradient) (x v : Plane) :
    -(G x v) ≤ 1/4 + ‖v‖ ^ 2 * powerAt G x := by
  have he : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  let u (d : Fin 2) := G x (EuclideanSpace.single d 1)
  have hh : G x v = v 0 * u 0 + v 1 * u 1 := by
    conv_lhs => rw [he, map_add, map_smul, map_smul]
    rfl
  rw [hh, EuclideanSpace.real_norm_sq_eq, powerAt, Fin.sum_univ_two, Fin.sum_univ_two]
  change _ ≤ 1/4 + _ * (u 0 ^ 2 + u 1 ^ 2)
  nlinarith only [sq_nonneg (v 0 * u 0 + v 1 * u 1 + 1/2),
    sq_nonneg (v 0 * u 1 - v 1 * u 0)]

theorem spatialCost (H : Plane → ℝ) (hi : Integrable H volume) (hn : ∀ x, 0 ≤ H x)
    (z : Plane) {s : ℝ} (hs : 0 < s) {K : ℝ} (hK : 0 ≤ K) (W : Set Plane) :
    (∫ w in W, K * s^2 * H (z + s • w)) ≤ K * ∫ x, H x := by
  have ha : Integrable (fun w => H (z + s • w)) volume :=
    (hi.comp_add_left z).comp_smul hs.ne'
  refine (setIntegral_le_integral (s := W) (ha.const_mul (K * s^2))
    (ae_of_all _ fun w => mul_nonneg (by positivity) (hn _))).trans ?_
  rw [integral_const_mul]
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane)
    (fun x => H (z + x)) s (hR := hs.le)
  rw [integral_add_left_eq_self, smul_eq_mul] at he
  rw [he]
  simp only [Plane, finrank_euclideanSpace, Fintype.card_fin]
  exact le_of_eq (by field_simp)

theorem totalStep {G : Gradient} {W : Set Plane} (hw : IsCompact W)
    (z : Plane) {s : ℝ} (hs : 0 < s) (v : Plane → Plane)
    {K : ℝ} (hK : 0 ≤ K) (hv : ∀ w ∈ W, ‖v w‖ ^ 2 ≤ K * s ^ 2)
    (H : Plane → ℝ) (hi : Integrable H volume) (hn : ∀ x, 0 ≤ H x)
    (he : ∀ w ∈ W, powerAt G (z + s • w) = H (z + s • w))
    (hc : ContinuousOn (fun w => -(G (z + s • w) (v w))) W) :
    (∫ w in W, -(G (z + s • w) (v w))) ≤ volume.real W * (1/4) + K * ∫ x, H x := by
  have h₀ : Integrable (fun _ : Plane => (1/4 : ℝ)) (volume.restrict W) :=
    integrableOn_const hw.measure_lt_top.ne
  have h₁ : Integrable (fun w => K * s^2 * H (z + s • w)) (volume.restrict W) :=
    (((hi.comp_add_left z).comp_smul hs.ne').const_mul (K * s^2)).restrict
  have hb := setIntegral_mono_on (hc.integrableOn_compact hw) (h₀.add h₁) hw.measurableSet
    (fun w h => (payStep G (z + s • w) (v w)).trans
      (add_le_add le_rfl (by rw [he w h]; exact mul_le_mul_of_nonneg_right (hv w h) (hn _))))
  refine hb.trans ?_
  rw [integral_add' h₀ h₁, setIntegral_const, smul_eq_mul]
  exact add_le_add le_rfl (spatialCost H hi hn z hs hK W)

def sample (W : Set Plane) (g : Plane → ℝ) (z : Plane) (s : ℝ) : ℝ :=
  ∫ w in W, g (z + s • w)

theorem tubeTest {a b : Fin m → Plane} {g : Plane → ℝ} {G : Gradient}
    (hg : Potential a b g G) {W : Set Plane} (hw : IsCompact W)
    (z : ℝ → Plane) (s : ℝ → ℝ) (v : Plane → Plane)
    (hz : Continuous z) (hs : Continuous s) (hv : Continuous v)
    (hd : ∀ w t, HasDerivAt (fun r => z r + s r • w) (v w) t)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < s t)
    (hfree : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ W, z t + s t • w ∈ free a b)
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ W, ‖v w‖ ^ 2 ≤ K * s t ^ 2)
    (H : Plane → ℝ) (hi : Integrable H volume) (hn : ∀ x, 0 ≤ H x)
    (he : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ W, powerAt G (z t + s t • w) = H (z t + s t • w)) :
    sample W g (z 0) (s 0) - sample W g (z 1) (s 1) ≤
      volume.real W * (1/4) + K * ∫ x, H x := by
  let I := Set.Icc (0 : ℝ) 1
  let X (w : Plane) (t : ℝ) := z t + s t • w
  let D (w : Plane) (t : ℝ) := -(G (X w t) (v w))
  have hc : ContinuousOn (Function.uncurry D) (W ×ˢ I) := by
    have hx : Continuous (Function.uncurry X) := by unfold X Function.uncurry; fun_prop
    exact ((hg.cont.comp hx.continuousOn (fun y hy => hfree y.2 hy.2 y.1 hy.1)).clm_apply
      (hv.comp continuous_fst).continuousOn).neg
  have hdi : Integrable (Function.uncurry D)
      ((volume.restrict W).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (hw.prod isCompact_Icc)
  have ft (w : Plane) (hw' : w ∈ W) :
      g (X w 0) - g (X w 1) = ∫ t in I, D w t := by
    have cc : ContinuousOn (D w) I :=
      hc.comp (by fun_prop : Continuous (fun t : ℝ => (w,t))).continuousOn
        (fun _ ht => ⟨hw',ht⟩)
    have df (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun r => -g (X w r)) (D w t) t := by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact ((hg.deriv _ (hfree t ht w hw')).comp_hasDerivAt t (hd w t)).neg
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt df
      (cc.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hh
    change g (X w 0) - g (X w 1) = ∫ t in Set.Icc (0 : ℝ) 1, D w t
    rw [hh]
    ring
  have gi (t : ℝ) (ht : t ∈ I) : Integrable (fun w => g (X w t)) (volume.restrict W) := by
    have cg : ContinuousOn g (free a b) :=
      fun x hx => (hg.deriv x hx).continuousAt.continuousWithinAt
    exact (cg.comp (by unfold X; fun_prop : Continuous (fun w => X w t)).continuousOn
      (hfree t ht)).integrableOn_compact hw
  unfold sample
  rw [← integral_sub (gi 0 (by simp [I])) (gi 1 (by simp [I])),
    setIntegral_congr_fun hw.measurableSet ft, integral_integral_swap hdi]
  let B := volume.real W * (1/4) + K * ∫ x, H x
  have ci : Integrable (fun _ => B) (volume.restrict I) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (setIntegral_mono_on hdi.integral_prod_right ci measurableSet_Icc
    (fun t ht => ?_)).trans ?_
  · exact totalStep (G := G) hw (z t) (hpos t ht) v hK (hb t ht) H hi hn (he t ht)
      (hc.comp (by fun_prop : Continuous (fun w : Plane => (w,t))).continuousOn
        (fun _ hw' => ⟨hw',ht⟩))
  · rw [setIntegral_const]
    simp [I, B, Measure.real]

theorem scalePos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scaleSmall (n : ℕ) : scale n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem scaleNext (n : ℕ) : scale (n+1) = scale n / 4 := by
  unfold scale
  rw [pow_succ, div_eq_mul_inv]

def innerBall (ρ : ℝ) (n : ℕ) := Metric.closedBall p (scale n * ρ)

def innerPower (ρ : ℝ) (G : Gradient) (n : ℕ) : ℝ := ∫ x in innerBall p ρ n, powerAt G x

theorem radialStep {a b : Fin m → Plane} {p : Plane} {g : Plane → ℝ} {G : Gradient}
    (hg : Potential a b g G) {W : Set Plane} (hw : IsCompact W)
    {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) (hf : Metric.closedBall p ρ ⊆ free a b)
    (hw' : ∀ w ∈ W, ρ/2 ≤ ‖w‖ ∧ ‖w‖ ≤ ρ) (n : ℕ) :
    sample W g p (scale (n+1)) - sample W g p (scale n) ≤
      volume.real W * (1/4) + 9 * (innerPower p ρ G n - innerPower p ρ G (n+2)) := by
  let s (t : ℝ) := scale n/4 + t * (3 * scale n/4)
  have hn := scalePos n
  have hh (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : scale n/4 ≤ s t ∧ s t ≤ scale n := by
    unfold s
    constructor <;> nlinarith [ht.1,ht.2]
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < s t :=
    lt_of_lt_of_le (by positivity) (hh t ht).1
  let T := innerBall p ρ n \ innerBall p ρ (n+2)
  have hsub : innerBall p ρ (n+2) ⊆ innerBall p ρ n := by
    apply Metric.closedBall_subset_closedBall
    apply mul_le_mul_of_nonneg_right _ hr.le
    rw [scaleNext (n+1), scaleNext]
    linarith
  have hm : MeasurableSet T :=
    Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hs (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : Plane) (h : w ∈ W) :
      p + s t • w ∈ T := by
    have he : dist (p + s t • w) p = s t * ‖w‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hp t ht)]
    unfold T innerBall
    simp only [Set.mem_sdiff, Metric.mem_closedBall, he, not_le]
    refine ⟨mul_le_mul (hh t ht).2 (hw' w h).2 (norm_nonneg _) hn.le, ?_⟩
    rw [scaleNext (n+1), scaleNext]
    exact lt_of_lt_of_le (by nlinarith [mul_pos hn hr] : scale n/4/4*ρ < scale n/4*(ρ/2))
      (mul_le_mul (hh t ht).1 (hw' w h).1 (by positivity) (hp t ht).le)
  let H := T.indicator (powerAt G)
  have he : (∫ x, H x) = innerPower p ρ G n - innerPower p ρ G (n+2) := by
    rw [show H = T.indicator (powerAt G) from rfl, integral_indicator hm]
    exact setIntegral_sdiff Metric.isClosed_closedBall.measurableSet hg.finite.integrableOn hsub
  rw [← he, show scale (n+1) = s 0 by rw [scaleNext]; simp [s],
    show sample W g p (scale n) = sample W g p (s 1) by
      rw [show s 1 = scale n by unfold s; ring]]
  apply tubeTest hg hw (fun _ => p) s (fun w => (3*scale n/4) • w)
    continuous_const (by unfold s; fun_prop) (by fun_prop) _ hp _ (by norm_num) _
    H (hg.finite.indicator hm) (Set.indicator_nonneg (fun x _ => powerPos G x)) _
  · intro w t
    have h : HasDerivAt s (3*scale n/4) t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (3*scale n/4)).const_add (scale n/4))
    exact (h.smul_const w).const_add p
  · intro t ht w h
    apply hf
    have hl : scale n * ρ ≤ ρ := by simpa using mul_le_mul_of_nonneg_right (scaleSmall n) hr.le
    exact Metric.closedBall_subset_closedBall hl (hs t ht w h).1
  · intro t ht w h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3*scale n/4)]
    have hc := mul_le_mul_of_nonneg_left ((hw' w h).2.trans hr') (by positivity : 0 ≤ 3*scale n/4)
    have hb : 3 * scale n / 4 * ‖w‖ ≤ 3 * s t := by linarith [(hh t ht).1]
    exact (pow_le_pow_left₀ (by positivity) hb 2).trans_eq (by ring)
  · intro t ht w h
    exact (Set.indicator_of_mem (hs t ht w h) _).symm

theorem radialCost {a b : Fin m → Plane} {p : Plane} {g : Plane → ℝ} {G : Gradient}
    (hg : Potential a b g G) {W : Set Plane} (hw : IsCompact W)
    {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) (hf : Metric.closedBall p ρ ⊆ free a b)
    (hw' : ∀ w ∈ W, ρ/2 ≤ ‖w‖ ∧ ‖w‖ ≤ ρ) (N : ℕ) :
    sample W g p (scale N) - sample W g p 1 ≤
      N * (volume.real W * (1/4)) + 18 * totalPower G := by
  have h (n : ℕ) : sample W g p (scale n) - sample W g p 1 ≤
      n * (volume.real W * (1/4)) +
      9 * (innerPower p ρ G 0 + innerPower p ρ G 1 - innerPower p ρ G n - innerPower p ρ G (n+1)) := by
    induction n with
    | zero => simp [scale]
    | succ n ih =>
      push_cast
      linarith only [ih, radialStep hg hw hr hr' hf hw' n]
  have hu (n : ℕ) : innerPower p ρ G n ≤ totalPower G :=
    setIntegral_le_integral hg.finite (ae_of_all _ (powerPos G))
  have hl (n : ℕ) : 0 ≤ innerPower p ρ G n := integral_nonneg (powerPos G)
  linarith only [h N, hu 0, hu 1, hl N, hl (N+1)]

theorem chainCost (q : Plane) (hw : walk a b p q) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ (W : Set Plane), IsCompact W →
      (∀ w ∈ W, ‖w‖ ≤ ρ) → ∀ g G, Potential a b g G →
      sample W g p 1 - sample W g q 1 ≤ K * (volume.real W + totalPower G) := by
  change Relation.ReflTransGen _ _ _ at hw
  induction hw with
  | refl => exact ⟨1,0,one_pos,le_rfl,fun _ _ _ _ _ _ => by simp⟩
  | @tail x y _ hxy ih =>
    obtain ⟨r,K,hr,hK,h⟩ := ih
    have hs : IsCompact (segment ℝ x y) := by
      rw [segment_eq_image' ℝ]
      exact isCompact_Icc.image (by fun_prop)
    obtain ⟨d,hd,hδ⟩ := hs.exists_cthickening_subset_open (openFree a b) hxy
    refine ⟨min r d,K + 1 + ‖y-x‖^2,lt_min hr hd,by positivity,?_⟩
    intro W hc hb g G hg
    have h₁ := h W hc (fun w hw => (hb w hw).trans (min_le_left _ _)) g G hg
    let z (t : ℝ) := x + t • (y-x)
    have hz (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : Plane) (hw : w ∈ W) :
        z t + (1 : ℝ) • w ∈ free a b := by
      have hm : z t ∈ segment ℝ x y := by
        rw [segment_eq_image' ℝ]
        exact ⟨t,ht,rfl⟩
      apply hδ
      apply Metric.mem_cthickening_of_dist_le _ _ _ _ hm
      rw [one_smul, dist_eq_norm, add_sub_cancel_left]
      exact (hb w hw).trans (min_le_right _ _)
    have df (w : Plane) (t : ℝ) :
        HasDerivAt (fun r => z r + (1 : ℝ) • w) (y-x) t := by
      simpa only [one_smul] using
        ((((hasDerivAt_id' t).smul_const (y-x)).const_add x).add_const ((1 : ℝ) • w))
    have h₂ := tubeTest hg hc z (fun _ => 1) (fun _ => y-x)
      (by unfold z; fun_prop) continuous_const continuous_const df (fun _ _ => one_pos)
      hz (sq_nonneg ‖y-x‖) (fun _ _ _ _ => by simp)
      (powerAt G) hg.finite (powerPos G) (fun _ _ _ _ => rfl)
    rw [show z 0 = x by simp [z], show z 1 = y by simp [z]] at h₂
    have hn : 0 ≤ volume.real W := measureReal_nonneg
    unfold totalPower at *
    nlinarith only [h₁,h₂,hn,show 0 ≤ ∫ x, powerAt G x from totalPos G,
      mul_nonneg (sq_nonneg ‖y-x‖) hn]

def height (u : ℕ → Beam) (N : ℕ) (x : Plane) :=
  ∑ i ∈ Finset.range N, meanBeam (u i) x

def slopeSum (u : ℕ → Beam) (N : ℕ) : Gradient :=
  fun x => ∑ i ∈ Finset.range N, fderiv ℝ (meanBeam (u i)) x

def energyTerm (u : ℕ → Beam) (i j : ℕ) (x : Plane) :=
  ∑ d : Fin 2, ⟪column (u i) 0 x d, column (u j) 0 x d⟫_ℝ

section
variable {a b p} {R C : ℝ} {u : ℕ → Beam} (F : Fields a b p R C u)
include F

theorem contMeanDx (n : ℕ) : ContinuousOn (fderiv ℝ (meanBeam (u n))) (free a b) := by
  have hc : ContinuousOn (fun x => ∫ t, dxBeam (u n) x t ∂circleLaw) (free a b) := by
    unfold circleLaw
    apply continuousOn_of_dominated (F := dxBeam (u n)) (bound := fun _ => C / scale n)
    · exact fun x hx => (integrableDeriv F n x hx).aestronglyMeasurable
    · exact fun x hx => ae_of_all _ (F.first n x hx)
    · exact integrable_const _
    · exact ae_of_all _ fun t =>
        (F.smooth n t).continuousOn_fderiv_of_isOpen (openFree a b) (by norm_num)
  exact hc.congr fun x hx => (meanDeriv F n x hx).fderiv

theorem energyTermInt (i j : ℕ) :
    Integrable (energyTerm u i j) (volume.restrict (free a b)) :=
  integrable_finsetSum _ fun d _ =>
    (regularColumn F i 0 d).integrableInner (regularColumn F j 0 d)

theorem expandPower (N : ℕ) (x : Plane) (hx : x ∈ free a b) :
    powerAt (slopeSum u N) x =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, energyTerm u i j x := by
  let z (i : ℕ) (d : Fin 2) := fderiv ℝ (meanBeam (u i)) x (EuclideanSpace.single d 1)
  have h (i j : ℕ) (d : Fin 2) :
      ⟪column (u i) 0 x d, column (u j) 0 x d⟫_ℝ = z i d * z j d := by
    rw [columnZero F i x hx, columnZero F j x hx]
    simp [z, real_inner_eq_re_inner ℂ, mul_comm]
  have he (d : Fin 2) :
      slopeSum u N x (EuclideanSpace.single d 1) = ∑ i ∈ Finset.range N, z i d :=
    map_sum (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single d 1 : Plane))
      (fun i => fderiv ℝ (meanBeam (u i)) x) (Finset.range N)
  simp only [powerAt, energyTerm, Fin.sum_univ_two, he, h, Finset.sum_add_distrib,
    sq, Finset.sum_mul, Finset.mul_sum]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

theorem potentialHeight (N : ℕ) : Potential a b (height u N) (slopeSum u N) := by
  refine ⟨?_, continuousOn_finsetSum _ (fun i _ => contMeanDx F i), ?_⟩
  · intro x hx
    exact HasFDerivAt.fun_sum (A := fun i => meanBeam (u i))
      (A' := fun i => fderiv ℝ (meanBeam (u i)) x) (u := Finset.range N)
      (fun i _ => (meanDeriv F i x hx).differentiableAt.hasFDerivAt)
  · have hh : Integrable (fun x => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        energyTerm u i j x) (volume.restrict (free a b)) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => energyTermInt F i j
    apply ((integrable_indicator_iff (openFree a b).measurableSet).mpr hh).congr
    filter_upwards [almostFree a b] with x hx
    rw [Set.indicator_of_mem hx]
    exact (expandPower F N x hx).symm

theorem heightNear (_s : Setup a b p) (N : ℕ) {ρ : ℝ} (hr : 0 < ρ)
    (hC : C * ρ ≤ 1/2) (hf : Metric.closedBall p ρ ⊆ free a b)
    (w : Plane) (hw : ‖w‖ ≤ ρ) :
    (N : ℝ) * (1/2) ≤ height u N (p + scale N • w) := by
  have hc := F.positive
  have ht : p + scale N • w ∈ Metric.closedBall p ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (scalePos N)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (scaleSmall N)).trans hw
  have h (n : ℕ) (hn : n ∈ Finset.range N) : 1/2 ≤ meanBeam (u n) (p + scale N • w) := by
    have hd (x : Plane) (hx : x ∈ Metric.closedBall p ρ) :
        ‖fderiv ℝ (meanBeam (u n)) x‖ ≤ C / scale n := by
      rw [(meanDeriv F n x (hf hx)).fderiv]
      unfold circleLaw
      exact (norm_integral_le_of_norm_le_const (C := C / scale n)
        (ae_of_all _ (F.first n x (hf hx)))).trans (by simp)
    have h₁ := (convex_closedBall p ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (meanDeriv F n x (hf hx)).differentiableAt) hd
      (Metric.mem_closedBall_self hr.le) ht
    have hv : meanBeam (u n) p = 1 := by simp [meanBeam, F.value, circleLaw]
    rw [hv, Real.norm_eq_abs, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (scalePos N)] at h₁
    have h₂ : C / scale n * (scale N * ‖w‖) ≤ 1/2 := by
      have hh : scale N ≤ scale n := pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Finset.mem_range.mp hn).le
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul hh hw (norm_nonneg _) (scalePos n).le)
        (div_nonneg hc.le (scalePos n).le)).trans ?_
      rwa [← mul_assoc, div_mul_cancel₀ _ (scalePos n).ne']
    linarith only [(abs_le.mp (h₁.trans h₂)).1]
  simpa only [height, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_sum h

end

theorem totalHeight (s : Setup a b p) {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) (N : ℕ) :
    totalPower (slopeSum u N) = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      correlations a b u i j := by
  have hi (i : ℕ) : Integrable (fun x => ∑ j ∈ Finset.range N, energyTerm u i j x)
      (volume.restrict (free a b)) :=
    integrable_finsetSum _ fun j _ => energyTermInt F i j
  unfold totalPower
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
    (s := free a b) ((almostFree a b).mono fun _ hx hn => (hn hx).elim)]
  rw [setIntegral_congr_fun (openFree a b).measurableSet (expandPower F N),
    integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => energyTermInt F i j)]
  exact Finset.sum_congr rfl fun j _ => (meanPair a b p s F i j).symm

theorem testingBall {ρ : ℝ} (hr : 0 < ρ) :
    ∃ W : Set Plane, IsCompact W ∧ 0 < volume.real W ∧
      ∀ w ∈ W, ρ/2 ≤ ‖w‖ ∧ ‖w‖ ≤ ρ := by
  let z : Plane := (3*ρ/4) • EuclideanSpace.single 0 1
  have hz : ‖z‖ = 3*ρ/4 := by
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3*ρ/4)]
    simp
  have hc := isCompact_closedBall z (ρ/4)
  refine ⟨_,hc, ENNReal.toReal_pos (Metric.measure_closedBall_pos volume z (by positivity)).ne'
    hc.measure_lt_top.ne, ?_⟩
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have h := (abs_norm_sub_norm_le w z).trans hw
  rw [hz, abs_le] at h
  constructor <;> linarith

theorem initialSample (s : Setup a b p) {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) {ρ : ℝ} (hr : 0 < ρ) (hC : C * ρ ≤ 1/2)
    (hf : Metric.closedBall p ρ ⊆ free a b) {W : Set Plane} (hw : IsCompact W)
    (hW : ∀ w ∈ W, ‖w‖ ≤ ρ) (N : ℕ) :
    volume.real W * (N * (1/2)) ≤ sample W (height u N) p (scale N) := by
  have hc : ContinuousOn (height u N) (free a b) :=
    fun x hx => ((potentialHeight F N).deriv x hx).continuousAt.continuousWithinAt
  have hm : Set.MapsTo (fun w => p + scale N • w) W (free a b) := by
    intro w h
    apply hf
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (scalePos N)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (scaleSmall N)).trans (hW w h)
  have hi := (hc.comp (by fun_prop : Continuous
    (fun w : Plane => p + scale N • w)).continuousOn hm).integrableOn_compact (μ := volume) hw
  have h := setIntegral_mono_on (integrableOn_const (C := (N : ℝ) * (1/2)) hw.measure_lt_top.ne)
    hi hw.measurableSet (fun w h => heightNear F s N hr hC hf w (hW w h))
  rw [setIntegral_const, smul_eq_mul] at h
  exact h

theorem capacityArithmetic {K V N E : ℝ} (hK : 0 ≤ K) (hV : 0 < V) (hN : 0 < N)
    (hL : 8*K ≤ N)
    (h : V * (N * (1/2)) ≤ N * (V * (1/4)) + 18*E + K*(V+E)) :
    V / (8 * (18 + K)) ≤ N⁻¹ * E := by
  rw [le_inv_mul_iff₀ hN, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith only [h,mul_le_mul_of_nonneg_left hL hV.le]

theorem pathCapacity (s : Setup a b p) {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) (q : Plane) (hw : walk a b p q) (hq : 2 * R < dist q p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, c ≤ normalized (correlations a b u) N := by
  obtain ⟨δ,K,hδ,hK,hchain⟩ := chainCost a b p q hw
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (openFree a b) p s.source
  have hp := F.positive
  let ρ := min (min δ (r/2)) (min 1 (min ((1/2)/C) (dist q p - 2*R)))
  have hρ : 0 < ρ := by unfold ρ; have := sub_pos.mpr hq; positivity
  have hle : ρ ≤ δ ∧ ρ ≤ r/2 ∧ ρ ≤ 1 ∧ ρ ≤ (1/2)/C ∧ ρ ≤ dist q p - 2*R := by
    unfold ρ
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨hδ',hr',h₁,hC,hq'⟩ := hle
  have hf : Metric.closedBall p ρ ⊆ free a b := by
    intro x hx
    exact hb (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith)))
  obtain ⟨W,hW,hV,hwh⟩ := testingBall hρ
  refine ⟨volume.real W / (8 * (18 + K)), by positivity, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (8*K),
    eventually_ge_atTop 1] with N hn hn'
  have hmore := initialSample a b p s F hρ
    (by rw [mul_comm]; exact (le_div_iff₀ hp).mp hC) hf hW (fun w h => (hwh w h).2) N
  have hpot := potentialHeight F N
  have hd := radialCost hpot hW hρ h₁ hf hwh N
  have he := hchain W hW (fun w h => (hwh w h).2.trans hδ') _ _ hpot
  have hl : sample W (height u N) q 1 = 0 := by
    unfold sample
    rw [← integral_zero (μ := volume.restrict W) (G := ℝ)]
    apply setIntegral_congr_fun hW.measurableSet
    intro w h
    have hh : 2 * R ≤ dist (q + (1 : ℝ) • w) p := by
      have ht := dist_triangle q (q+w) p
      rw [dist_comm q (q+w), dist_eq_norm (q+w) q, add_sub_cancel_left] at ht
      rw [one_smul]
      linarith [(hwh w h).2]
    rw [one_smul] at hh
    simp [height, meanBeam, fun n t => F.zero n _ t hh]
  unfold normalized
  rw [← totalHeight a b p s F N]
  apply capacityArithmetic hK hV (by exact_mod_cast (Nat.succ_le_iff.mp hn')) hn
  linarith only [hmore, hd, he, hl]

theorem capacity (s : Setup a b p) {R C : ℝ} {u : ℕ → Beam}
    (F : Fields a b p R C u) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, c ≤ normalized (correlations a b u) N := by
  obtain ⟨q, hw, hq⟩ := walkFar a b p s (2 * R)
  exact pathCapacity a b p s F q hw hq

theorem decayRow (i n : ℕ) :
    (∑ j ∈ Finset.range n, decay i j) + (2 : ℝ)⁻¹ ^ i ≤ 3 := by
  induction i generalizing n with
  | zero =>
    simp only [decay, Nat.zero_sub, Nat.sub_zero, zero_add, pow_zero]
    rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
    have hp : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
    rw [div_eq_mul_inv, show ((2 : ℝ)⁻¹ - 1)⁻¹ = -2 by norm_num]
    linarith
  | succ i ih =>
    cases n with
    | zero =>
      have hh := ih 0
      simp only [Finset.range_zero, Finset.sum_empty] at hh ⊢
      rw [pow_succ]
      linarith
    | succ n =>
      rw [Finset.sum_range_succ']
      have hstep (j : ℕ) : decay (i + 1) (j + 1) = decay i j := by
        simp only [decay, Nat.succ_sub_succ_eq_sub]
      have he : decay (i + 1) 0 = (2 : ℝ)⁻¹ ^ (i + 1) := by simp [decay]
      simp_rw [hstep, he, pow_succ]
      linarith [ih n]

theorem decayBound (M : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (K : ℝ) (hK : 0 < K)
    (H : ∀ i j, |M i j| ≤ K * e i * e j * decay i j) (n : ℕ) :
    |normalized M n| ≤ 3 * K * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, e i ^ 2) := by
  let W (i j : ℕ) := K / 2 * e i ^ 2 * decay i j
  have hpair (i j : ℕ) : |M i j| ≤ W i j + W j i := by
    have hsym : decay j i = decay i j := by unfold decay; rw [add_comm]
    have hd : 0 ≤ decay i j := by unfold decay; positivity
    refine (H i j).trans ?_
    unfold W
    rw [hsym]
    linarith only [mul_nonneg (mul_nonneg hK.le hd) (sq_nonneg (e i - e j))]
  have hrow (i : ℕ) : ∑ j ∈ Finset.range n, W i j ≤ 3 * K / 2 * e i ^ 2 := by
    have ht : (∑ j ∈ Finset.range n, decay i j) ≤ 3 := by
      have hpow : 0 ≤ (2 : ℝ)⁻¹ ^ i := by positivity
      linarith [decayRow i n]
    unfold W
    rw [← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ K / 2 * e i ^ 2 by positivity)]
  have hsum := Finset.sum_le_sum (s := Finset.range n) fun i _ => hrow i
  rw [← Finset.mul_sum] at hsum
  unfold normalized
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  have htotal : |∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, M i j| ≤
      3 * K * ∑ i ∈ Finset.range n, e i ^ 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (W i j + W j i) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hpair i j)
      _ ≤ _ := by
        simp_rw [Finset.sum_add_distrib]
        have ht : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, W j i) =
            ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, W i j := Finset.sum_comm
        rw [ht]
        linarith only [hsum]
  linarith only [mul_le_mul_of_nonneg_left htotal (show 0 ≤ (n : ℝ)⁻¹ by positivity)]

theorem almostOrthogonal (M : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (K : ℝ) (hK : 0 < K)
    (he : Tendsto e atTop (𝓝 0))
    (H : ∀ i j, |M i j| ≤ K * e i * e j * decay i j) :
    Tendsto (normalized M) atTop (𝓝 0) := by
  have hsq : Tendsto (fun i => e i ^ 2) atTop (𝓝 0) := by simpa using he.pow 2
  have hu := hsq.cesaro.const_mul (3 * K)
  rw [mul_zero] at hu
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => abs_nonneg _) (decayBound M e K hK H)

section Geometry

open scoped ENNReal

abbrev LineData := Dir × ℝ

def rayLaw : Measure LineData := circleLaw.prod volume

def back (t : Dir) : Dir := t + ↑((1 : ℝ) / 2)

def turn (c t : Dir) : Dir := c + c - t

def across (t : Dir) (x : Plane) : ℝ :=
  velocity t 0 * x 1 - velocity t 1 * x 0

def along (t : Dir) (x : Plane) : ℝ :=
  velocity t 0 * x 0 + velocity t 1 * x 1

def bounce (x : Plane) (c : Dir) (z : LineData) : LineData :=
  (turn c z.1, across (turn c z.1) x + across z.1 x - z.2)

variable (α : Fin m → Dir)

def Aligned : Prop := ∀ i, b i - a i = ‖b i - a i‖ • velocity (α i)

def arrival : List (Fin m) → Dir → Dir
  | [], t => t
  | i :: w, t => turn (α i) (arrival w t)

def travel : List (Fin m) → LineData → LineData
  | [], z => z
  | i :: w, z => bounce (a i) (α i) (travel w z)

def transverse (t : Dir) : Prop := ∀ i, across t (b i - a i) ≠ 0

def launch (x : Plane) (t : Dir) (r : ℝ) : Plane := x + r • velocity t

def Outward : List (Fin m) → Plane → Dir → Prop
  | [], x, t => transverse a b t ∧ ∀ r, 0 < r → launch x t r ∈ free a b
  | i :: w, x, t => transverse a b t ∧ ∃ r, 0 < r ∧
      (∀ d, 0 < d → d < r → launch x t d ∈ free a b) ∧
      launch x t r ∈ openSegment ℝ (a i) (b i) ∧
      Outward w (launch x t r) (turn (α i) t)

def impactSet (i : Fin m) (w : List (Fin m)) : Set LineData :=
  {z | ∃ x ∈ openSegment ℝ (a i) (b i), across z.1 x = z.2 ∧
    Outward a b α w x (back z.1)}

def tipSet (x : Plane) (w : List (Fin m)) : Set Dir :=
  {t | Outward a b α w x (back t)}

def visits (i : Fin m) (w : List (Fin m)) : Set LineData :=
  travel a α w ⁻¹' impactSet a b α i w

def tipVisits (x : Plane) (w : List (Fin m)) : Set Dir :=
  arrival α w ⁻¹' tipSet a b α x w

structure Counts : Prop where
  hitOpen : ∀ i w, IsOpen (visits a b α i w)
  hitSum : ∀ i, ∑' w, rayLaw (visits a b α i w) ≠ ∞
  tipOpen : ∀ i, ∀ x ∈ segment ℝ (a i) (b i), ∀ w, IsOpen (tipVisits a b α x w)
  tipSum : ∀ x, ∑' w, circleLaw (tipVisits a b α x w) ≠ ∞

theorem unitComponents (t : Dir) : velocity t 0 ^ 2 + velocity t 1 ^ 2 = 1 := by
  have h := Complex.sq_norm_sub_sq_re (fourier 1 t)
  rw [show ‖fourier 1 t‖ = 1 by rw [fourier_apply, Circle.norm_coe]] at h
  rw [fourier_one] at h
  simp [velocity]
  linarith

theorem unitVelocity (t : Dir) : ‖velocity t‖ = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (velocity t)
  rw [Fin.sum_univ_two, unitComponents] at h
  nlinarith [norm_nonneg (velocity t)]

theorem existsVelocity (x : Plane) (hx : x ≠ 0) : ∃ t, x = ‖x‖ • velocity t := by
  have hn := norm_pos_iff.mpr hx
  let z : ℂ := ⟨x 0 / ‖x‖, x 1 / ‖x‖⟩
  have hz : ‖z‖ = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_two] at h
    have hs : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [z]
      field_simp
      nlinarith only [h]
    nlinarith [norm_nonneg z]
  let u : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective u
  rw [AddCircle.homeomorphCircle_apply] at ht
  have he : fourier 1 t = z := by rw [fourier_one, ht]
  refine ⟨t, ?_⟩
  ext i
  fin_cases i <;> simp [velocity, he, z] <;> field_simp

theorem existsAligned (s : Setup a b p) : ∃ α, Aligned a b α := by
  choose α h using fun i => existsVelocity (b i - a i) (sub_ne_zero.mpr (s.length i).symm)
  exact ⟨α, h⟩

theorem backVelocity (t : Dir) : velocity (back t) = -velocity t := by
  have h : fourier 1 (back t) = -fourier 1 t := by
    simpa [back] using fourier_add_half_inv_index (n := 1) one_ne_zero
      (T := 1) zero_lt_one t
  simp [velocity, h, add_comm]

theorem backBack (t : Dir) : back (back t) = t := by
  apply velocityInj
  rw [backVelocity, backVelocity, neg_neg]

theorem turnTurn (c t : Dir) : turn c (turn c t) = t := by unfold turn; abel

theorem turnBack (c t : Dir) : turn c (back t) = back (turn c t) := by
  rw [← backBack (turn c (back t))]
  congr 1
  unfold turn back
  abel

theorem alongInner (t : Dir) (x : Plane) : along t x = ⟪velocity t, x⟫_ℝ := by
  simp [along, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem turnVelocity (c t : Dir) :
    velocity (turn c t) = (2 * along t (velocity c)) • velocity c - velocity t := by
  have h : fourier 1 (turn c t) = fourier 1 c * fourier 1 c * conj (fourier 1 t) := by
    rw [turn, shiftedCharacter, fourier_neg]
    simp only [fourier_one,
      AddCircle.toCircle_add, Circle.coe_mul]
  have hc := unitComponents c
  simp [velocity] at hc
  ext i
  fin_cases i
  · simp [velocity, along, h, Complex.mul_re, Complex.mul_im]
    linear_combination -(AddCircle.toCircle t : ℂ).re * hc
  · simp [velocity, along, h, Complex.mul_re, Complex.mul_im]
    linear_combination -(AddCircle.toCircle t : ℂ).im * hc

theorem specular (s : Setup a b p) (ha : Aligned a b α) (i : Fin m) (t : Dir) :
    velocity (turn (α i) t) =
      ((2 * ⟪velocity t, b i - a i⟫_ℝ) / ‖b i - a i‖ ^ 2) • (b i - a i) - velocity t := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (s.length i).symm)
  have hi : ⟪velocity t, b i - a i⟫_ℝ = ‖b i - a i‖ * along t (velocity (α i)) := by
    rw [alongInner, ← real_inner_smul_right, ← ha i]
  rw [turnVelocity, hi]
  congr 1
  calc
    _ = ((2 * (‖b i - a i‖ * along t (velocity (α i)))) / ‖b i - a i‖ ^ 2) •
        (‖b i - a i‖ • velocity (α i)) := by
          rw [smul_smul]
          congr 1
          field_simp
    _ = _ := by rw [← ha i]

theorem turnLaw (c : Dir) : MeasurePreserving (turn c) circleLaw circleLaw := by
  unfold circleLaw
  exact Measure.measurePreserving_sub_left _ (c + c)

theorem backLaw : MeasurePreserving back circleLaw circleLaw := by
  unfold circleLaw
  exact measurePreserving_add_right _ _

theorem bounceLaw (x : Plane) (c : Dir) :
    MeasurePreserving (bounce x c) rayLaw rayLaw := by
  let : IsFiniteMeasure circleLaw := by unfold circleLaw; infer_instance
  refine (turnLaw c).skew_product
    (g := fun t d => across (turn c t) x + across t x - d) ?_ ?_
  · apply Continuous.measurable
    unfold Function.uncurry across turn velocity
    fun_prop
  · exact ae_of_all _ fun t => (Measure.measurePreserving_sub_left volume _).map_eq

theorem arrivalLaw (w : List (Fin m)) :
    MeasurePreserving (arrival α w) circleLaw circleLaw := by
  induction w with
  | nil => exact MeasurePreserving.id _
  | cons i w ih => exact (turnLaw (α i)).comp ih

theorem travelLaw (w : List (Fin m)) :
    MeasurePreserving (travel a α w) rayLaw rayLaw := by
  induction w with
  | nil => exact MeasurePreserving.id _
  | cons i w ih => exact (bounceLaw (a i) (α i)).comp ih

theorem arrivalCont (w : List (Fin m)) : Continuous (arrival α w) := by
  induction w with
  | nil => exact continuous_id
  | cons i w ih =>
    exact continuous_const.sub ih

theorem travelCont (w : List (Fin m)) : Continuous (travel a α w) := by
  induction w with
  | nil => exact continuous_id
  | cons i w ih =>
    have h : Continuous (bounce (a i) (α i)) := by
      unfold bounce turn across velocity
      fun_prop
    exact h.comp ih

theorem travelAngle (w : List (Fin m)) (z : LineData) :
    (travel a α w z).1 = arrival α w z.1 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [travel, bounce, arrival, ih]

theorem travelWidth (w : List (Fin m)) (t : Dir) (r d : ℝ) :
    |(travel a α w (t,r)).2 - (travel a α w (t,d)).2| = |r - d| := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [travel, bounce, travelAngle]
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact ih

theorem acrossAdd (t : Dir) (x y : Plane) (r : ℝ) :
    across t (x + r • y) = across t x + r * across t y := by
  simp [across]
  ring

theorem acrossLaunch (x : Plane) (t : Dir) (r : ℝ) :
    across t (launch x t r) = across t x := by
  rw [launch, acrossAdd, show across t (velocity t) = 0 by unfold across; ring]
  ring

theorem alongLaunch (x : Plane) (t : Dir) (r : ℝ) :
    along t (launch x t r) = along t x + r := by
  simp [along, launch]
  linear_combination r * unitComponents t

theorem launchAlong (x y : Plane) (t : Dir) (h : across t x = across t y) :
    launch x t (along t y - along t x) = y := by
  unfold across at h
  ext i
  fin_cases i
  · simp [along, launch]
    linear_combination (y 0 - x 0) * unitComponents t - velocity t 1 * h
  · simp [along, launch]
    linear_combination (y 1 - x 1) * unitComponents t + velocity t 0 * h

theorem acrossBack (t : Dir) (x : Plane) : across (back t) x = -across t x := by
  rw [across, backVelocity, across]
  simp
  ring

theorem backTransverse (t : Dir) (h : transverse a b (back t)) : transverse a b t := by
  intro i
  simpa only [acrossBack, neg_ne_zero] using h i

def ratioAt (i : Fin m) (t : Dir) (r : ℝ) : ℝ :=
  (r - across t (a i)) / across t (b i - a i)

def pointAt (i : Fin m) (t : Dir) (r : ℝ) : Plane :=
  a i + ratioAt a b i t r • (b i - a i)

def timeAt (i : Fin m) (x : Plane) (t : Dir) : ℝ :=
  along t (pointAt a b i t (across t x)) - along t x

theorem acrossPoint (i : Fin m) (t : Dir) (r : ℝ) (ht : transverse a b t) :
    across t (pointAt a b i t r) = r := by
  rw [pointAt, acrossAdd, ratioAt, div_mul_cancel₀ _ (ht i)]
  ring

theorem ratioEq (i : Fin m) (t : Dir) (d : ℝ) (ht : transverse a b t) :
    ratioAt a b i t (across t (a i + d • (b i - a i))) = d := by
  rw [ratioAt, acrossAdd, add_sub_cancel_left, mul_div_cancel_right₀ _ (ht i)]

theorem pointEq (i : Fin m) (t : Dir) (x : Plane) (ht : transverse a b t)
    (hx : x ∈ segment ℝ (a i) (b i)) : pointAt a b i t (across t x) = x := by
  rw [segment_eq_image' ℝ] at hx
  obtain ⟨r, _, rfl⟩ := hx
  rw [pointAt, ratioEq a b i t r ht]

theorem ratioInterior (i : Fin m) (t : Dir) (x : Plane) (ht : transverse a b t)
    (hx : x ∈ openSegment ℝ (a i) (b i)) :
    ratioAt a b i t (across t x) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [openSegment_eq_image' ℝ] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  rwa [ratioEq a b i t r ht]

theorem pointInterior (i : Fin m) (t : Dir) (r : ℝ)
    (h : ratioAt a b i t r ∈ Set.Ioo (0 : ℝ) 1) :
    pointAt a b i t r ∈ openSegment ℝ (a i) (b i) := by
  rw [openSegment_eq_image' ℝ]
  exact ⟨_, h, rfl⟩

theorem timeEq (i : Fin m) (x : Plane) (t : Dir) (r : ℝ)
    (ht : transverse a b t) (hx : launch x t r ∈ segment ℝ (a i) (b i)) :
    timeAt a b i x t = r := by
  have h := pointEq a b i t _ ht hx
  rw [acrossLaunch] at h
  rw [timeAt, h, alongLaunch, add_sub_cancel_left]

theorem atTime (i : Fin m) (x : Plane) (t : Dir) (ht : transverse a b t) :
    launch x t (timeAt a b i x t) = pointAt a b i t (across t x) :=
  launchAlong _ _ _ (acrossPoint a b i t _ ht).symm

theorem launchZero (x : Plane) (t : Dir) : launch x t 0 = x := by simp [launch]

theorem outwardTrans (w : List (Fin m)) (x : Plane) (t : Dir) (h : Outward a b α w x t) :
    transverse a b t := by
  cases w <;> rw [Outward] at h <;> exact h.1

section Variation

variable {Y : Type*} {l : Filter Y} {X : Y → Plane} {T : Y → Dir} {S : Y → ℝ}
  {x : Plane} {t : Dir} {r : ℝ}

theorem coordLim (hx : Tendsto X l (𝓝 x)) (i : Fin 2) :
    Tendsto (fun y => X y i) l (𝓝 (x i)) := by
  have hc : Continuous (fun z : Plane => z i) := by fun_prop
  exact (hc.tendsto x).comp hx

theorem speedLim (ht : Tendsto T l (𝓝 t)) (i : Fin 2) :
    Tendsto (fun y => velocity (T y) i) l (𝓝 (velocity t i)) := by
  have hc : Continuous (fun u : Dir => velocity u i) := by unfold velocity; fun_prop
  exact (hc.tendsto t).comp ht

theorem acrossLim (ht : Tendsto T l (𝓝 t)) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun y => across (T y) (X y)) l (𝓝 (across t x)) :=
  ((speedLim ht 0).mul (coordLim hx 1)).sub ((speedLim ht 1).mul (coordLim hx 0))

theorem alongLim (ht : Tendsto T l (𝓝 t)) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun y => along (T y) (X y)) l (𝓝 (along t x)) :=
  ((speedLim ht 0).mul (coordLim hx 0)).add ((speedLim ht 1).mul (coordLim hx 1))

theorem launchLim (hx : Tendsto X l (𝓝 x)) (ht : Tendsto T l (𝓝 t))
    (hr : Tendsto S l (𝓝 r)) :
    Tendsto (fun y => launch (X y) (T y) (S y)) l (𝓝 (launch x t r)) := by
  have hc : Continuous velocity := by unfold velocity; fun_prop
  exact hx.add (hr.smul ((hc.tendsto t).comp ht))

theorem transverseNear (ht : Tendsto T l (𝓝 t)) (h : transverse a b t) :
    ∀ᶠ y in l, transverse a b (T y) := by
  unfold transverse
  exact eventually_all.mpr fun i => (acrossLim ht tendsto_const_nhds).eventually_ne (h i)

theorem ratioLim (i : Fin m) (ht : Tendsto T l (𝓝 t)) (hr : Tendsto S l (𝓝 r))
    (h : transverse a b t) :
    Tendsto (fun y => ratioAt a b i (T y) (S y)) l (𝓝 (ratioAt a b i t r)) :=
  (hr.sub (acrossLim ht tendsto_const_nhds)).div (acrossLim ht tendsto_const_nhds) (h i)

theorem pointLim (i : Fin m) (ht : Tendsto T l (𝓝 t)) (hr : Tendsto S l (𝓝 r))
    (h : transverse a b t) :
    Tendsto (fun y => pointAt a b i (T y) (S y)) l (𝓝 (pointAt a b i t r)) :=
  tendsto_const_nhds.add ((ratioLim a b i ht hr h).smul tendsto_const_nhds)

theorem timeLim (i : Fin m) (hx : Tendsto X l (𝓝 x)) (ht : Tendsto T l (𝓝 t))
    (h : transverse a b t) :
    Tendsto (fun y => timeAt a b i (X y) (T y)) l (𝓝 (timeAt a b i x t)) :=
  (alongLim ht (pointLim a b i ht (acrossLim ht hx) h)).sub (alongLim ht hx)

theorem pointNear (i : Fin m) (ht : Tendsto T l (𝓝 t)) (hr : Tendsto S l (𝓝 r))
    (h : transverse a b t) (hm : x ∈ openSegment ℝ (a i) (b i)) (he : across t x = r) :
    ∀ᶠ y in l, pointAt a b i (T y) (S y) ∈ openSegment ℝ (a i) (b i) := by
  subst r
  have hv := (ratioLim a b i ht hr h).eventually
    (isOpen_Ioo.mem_nhds (ratioInterior a b i t x h hm))
  exact hv.mono fun y hy => pointInterior a b i _ _ hy

theorem stableFree (hx : Tendsto X l (𝓝 x)) (ht : Tendsto T l (𝓝 t))
    (h : transverse a b t) (P : Y → ℝ → Prop)
    (block : ∀ i d, launch x t d ∈ segment ℝ (a i) (b i) →
      ∀ᶠ y in l, ¬ P y (timeAt a b i (X y) (T y))) :
    ∀ᶠ y in l, ∀ d, P y d → launch (X y) (T y) d ∈ free a b := by
  have ev : ∀ᶠ y in l, ∀ i, ¬ P y (timeAt a b i (X y) (T y)) ∨
      launch (X y) (T y) (timeAt a b i (X y) (T y)) ∉ segment ℝ (a i) (b i) := by
    apply eventually_all.mpr
    intro i
    by_cases hm : launch x t (timeAt a b i x t) ∈ segment ℝ (a i) (b i)
    · exact (block i _ hm).mono fun y hy => Or.inl hy
    · have hv := (launchLim hx ht (timeLim a b i hx ht h)).eventually
        ((closedPiece _ _).isOpen_compl.mem_nhds hm)
      exact hv.mono fun y hy => Or.inr hy
  filter_upwards [ev, transverseNear a b ht h] with y hy hty
  intro d hd i hi
  have he := hy i
  rw [timeEq a b i _ _ d hty hi] at he
  exact he.elim (fun hn => hn hd) (fun hn => hn hi)

def OnLine (i : Fin m) (q : Plane) : Prop := ∃ r : ℝ, q = a i + r • (b i - a i)

theorem segmentLine (i : Fin m) (q : Plane) (hq : q ∈ segment ℝ (a i) (b i)) : OnLine a b i q := by
  rw [segment_eq_image' ℝ] at hq
  obtain ⟨r,_,hr⟩ := hq
  exact ⟨r,hr.symm⟩

theorem onLinePoint (i : Fin m) (u : Dir) (q : Plane) (ht : transverse a b u)
    (hq : OnLine a b i q) : pointAt a b i u (across u q) = q := by
  obtain ⟨r,rfl⟩ := hq
  rw [pointAt, ratioEq a b i u r ht]

theorem noPositive (hx : Tendsto X l (𝓝 x)) (ht : Tendsto T l (𝓝 t))
    (h : transverse a b t)
    (anchor : ∀ i, x ∈ segment ℝ (a i) (b i) → ∀ᶠ y in l, OnLine a b i (X y))
    (i : Fin m) (d : ℝ) (hm : launch x t d ∈ segment ℝ (a i) (b i)) (hd : d ≤ 0) :
    ∀ᶠ y in l, ¬ 0 < timeAt a b i (X y) (T y) := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [launchZero] at hm
    filter_upwards [anchor i hm, transverseNear a b ht h] with y hy hty
    rw [timeAt, onLinePoint a b i _ _ hty hy, sub_self]
    exact lt_irrefl _
  · have he := timeLim a b i hx ht h
    rw [timeEq a b i _ _ d h hm] at he
    exact (he.eventually_lt_const hd).mono fun _ hy => hy.not_gt

theorem anchorNear (s : Setup a b p) (i : Fin m) (hi : x ∈ segment ℝ (a i) (b i))
    (h : ∀ᶠ y in l, X y ∈ segment ℝ (a i) (b i)) :
    ∀ j, x ∈ segment ℝ (a j) (b j) → ∀ᶠ y in l, OnLine a b j (X y) := by
  intro j hj
  have he : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (s.apart i j hn) hi hj
  subst j
  exact h.mono fun _ hy => segmentLine a b i _ hy

theorem stableLeg (s : Setup a b p) (hx : Tendsto X l (𝓝 x)) (ht : Tendsto T l (𝓝 t))
    (h : transverse a b t)
    (anchor : ∀ i, x ∈ segment ℝ (a i) (b i) → ∀ᶠ y in l, OnLine a b i (X y))
    (i : Fin m) (hr : 0 < r) (hm : launch x t r ∈ openSegment ℝ (a i) (b i))
    (hf : ∀ d, 0 < d → d < r → launch x t d ∈ free a b) :
    ∀ᶠ y in l, 0 < timeAt a b i (X y) (T y) ∧
      (∀ d, 0 < d → d < timeAt a b i (X y) (T y) → launch (X y) (T y) d ∈ free a b) ∧
      launch (X y) (T y) (timeAt a b i (X y) (T y)) ∈ openSegment ℝ (a i) (b i) := by
  have hc := openSegment_subset_segment _ _ _ hm
  have he := timeLim a b i hx ht h
  rw [timeEq a b i x t r h hc] at he
  have hv := pointNear a b i ht (acrossLim ht hx) h hm (acrossLaunch x t r)
  have hl := stableFree a b hx ht h
    (fun y d => 0 < d ∧ d < timeAt a b i (X y) (T y)) (by
      intro j d hj
      rcases le_or_gt d 0 with hd | hd
      · exact (noPositive a b hx ht h anchor j d hj hd).mono fun _ hn ha => hn ha.1
      rcases lt_trichotomy d r with hdr | rfl | hdr
      · exact (hf d hd hdr j hj).elim
      · have hij : i = j := by
          by_contra hn
          exact Set.disjoint_left.mp (s.apart i j hn) hc hj
        subst j
        exact Eventually.of_forall fun _ ha => (lt_irrefl _) ha.2
      · have hj' := timeLim a b j hx ht h
        rw [timeEq a b j x t d h hj] at hj'
        exact (he.eventually_lt hj' hdr).mono fun _ hn ha => hn.not_gt ha.2)
  filter_upwards [he.eventually_const_lt hr, transverseNear a b ht h, hv, hl] with y hy ht' hv' hl'
  exact ⟨hy, fun d hd hd' => hl' d ⟨hd,hd'⟩, by rw [atTime a b i _ _ ht']; exact hv'⟩

theorem stableOutward (s : Setup a b p) (w : List (Fin m)) (hx : Tendsto X l (𝓝 x))
    (ht : Tendsto T l (𝓝 t))
    (anchor : ∀ i, x ∈ segment ℝ (a i) (b i) → ∀ᶠ y in l, OnLine a b i (X y))
    (ho : Outward a b α w x t) :
    ∀ᶠ y in l, Outward a b α w (X y) (T y) := by
  induction w generalizing x t X T with
  | nil =>
    rw [Outward] at ho
    have hf := stableFree a b hx ht ho.1 (fun _ d => 0 < d) (by
      intro i d hi
      exact noPositive a b hx ht ho.1 anchor i d hi (le_of_not_gt fun hd => ho.2 d hd i hi))
    filter_upwards [transverseNear a b ht ho.1, hf] with y hy hf'
    rw [Outward]
    exact ⟨hy, hf'⟩
  | cons i w ih =>
    rw [Outward] at ho
    obtain ⟨h, d, hd, hf, hm, hw⟩ := ho
    have hl := stableLeg a b p s hx ht h anchor i hd hm hf
    have hc := openSegment_subset_segment _ _ _ hm
    have he := timeLim a b i hx ht h
    rw [timeEq a b i x t d h hc] at he
    have ha := anchorNear a b p s i hc (hl.mono fun _ hy => openSegment_subset_segment _ _ _ hy.2.2)
    have hu : Tendsto (fun y => turn (α i) (T y)) l (𝓝 (turn (α i) t)) :=
      tendsto_const_nhds.sub ht
    have hv := ih (launchLim hx ht he) hu ha hw
    filter_upwards [transverseNear a b ht h, hl, hv] with y hy hl' hv'
    rw [Outward]
    exact ⟨hy, _, hl'.1, hl'.2.1, hl'.2.2, hv'⟩

end Variation

theorem openTipSet (s : Setup a b p) (x : Plane) (w : List (Fin m)) :
    IsOpen (tipSet a b α x w) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  have hc : Continuous back := by unfold back; fun_prop
  exact stableOutward a b p α s w tendsto_const_nhds (hc.tendsto t)
    (fun i hi => Eventually.of_forall fun _ => segmentLine a b i _ hi) ht

theorem openImpactSet (s : Setup a b p) (i : Fin m) (w : List (Fin m)) :
    IsOpen (impactSet a b α i w) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨x, hx, he, ho⟩
  have h := backTransverse a b z.1 (outwardTrans a b α w _ _ ho)
  have ht := continuous_fst.tendsto z
  have hr := continuous_snd.tendsto z
  have hi := pointNear a b i ht hr h hx he
  have hm := pointLim a b i ht hr h
  have hc := openSegment_subset_segment _ _ _ hx
  have hz : pointAt a b i z.1 z.2 = x := by
    rw [← he, pointEq a b i _ _ h hc]
  rw [hz] at hm
  have ha := anchorNear a b p s i hc (hi.mono fun _ hy => openSegment_subset_segment _ _ _ hy)
  have hb : Continuous back := by unfold back; fun_prop
  have hv := stableOutward a b p α s w hm ((hb.tendsto _).comp ht) ha ho
  filter_upwards [hi, hv, transverseNear a b ht h] with y hy hv' ht'
  exact ⟨_, hy, acrossPoint a b i _ _ ht', hv'⟩

theorem outwardUnique (s : Setup a b p) (w v : List (Fin m)) (x : Plane) (t : Dir)
    (h : Outward a b α w x t) (g : Outward a b α v x t) : w = v := by
  induction w generalizing v x t with
  | nil =>
    cases v with
    | nil => rfl
    | cons j v =>
      rw [Outward] at h
      rw [Outward] at g
      obtain ⟨_, d, hd, _, hm, _⟩ := g
      exact (h.2 d hd j (openSegment_subset_segment _ _ _ hm)).elim
  | cons i w ih =>
    rw [Outward] at h
    obtain ⟨_, r, hr, hf, hm, hw⟩ := h
    have hc := openSegment_subset_segment _ _ _ hm
    cases v with
    | nil =>
      rw [Outward] at g
      exact (g.2 r hr i hc).elim
    | cons j v =>
      rw [Outward] at g
      obtain ⟨_, d, hd, gf, gm, gv⟩ := g
      have gc := openSegment_subset_segment _ _ _ gm
      rcases lt_trichotomy r d with hl | rfl | hl
      · exact (gf r hr hl i hc).elim
      · have he : i = j := by
          by_contra hn
          exact Set.disjoint_left.mp (s.apart i j hn) hc gc
        subst j
        rw [ih v _ _ hw gv]
      · exact (hf d hd hl j gc).elim

theorem impactUnique (s : Setup a b p) (i : Fin m) (w v : List (Fin m)) (z : LineData)
    (h : z ∈ impactSet a b α i w) (g : z ∈ impactSet a b α i v) : w = v := by
  obtain ⟨x, hx, he, ho⟩ := h
  obtain ⟨y, hy, hy', hu⟩ := g
  have ht := backTransverse a b z.1 (outwardTrans a b α w x _ ho)
  have h₁ := pointEq a b i z.1 x ht (openSegment_subset_segment _ _ _ hx)
  have h₂ := pointEq a b i z.1 y ht (openSegment_subset_segment _ _ _ hy)
  rw [he] at h₁
  rw [hy'] at h₂
  rw [← h₁, h₂] at ho
  exact outwardUnique a b p α s w v _ _ ho hu

theorem finiteImpact (i : Fin m) : rayLaw (⋃ w, impactSet a b α i w) ≠ ∞ := by
  let K := (fun z : Dir × Plane => across z.1 z.2) ''
    (Set.univ ×ˢ segment ℝ (a i) (b i))
  have hc : IsCompact (segment ℝ (a i) (b i)) := by
    rw [segment_eq_image' ℝ]
    exact isCompact_Icc.image (by fun_prop)
  have hk : IsCompact K := (isCompact_univ.prod hc).image (by unfold across velocity; fun_prop)
  have hs : (⋃ w, impactSet a b α i w) ⊆ (Set.univ : Set Dir) ×ˢ K := by
    intro z hz
    obtain ⟨w, x, hx, he, _⟩ := Set.mem_iUnion.mp hz
    exact ⟨Set.mem_univ _, ⟨(z.1, x), ⟨Set.mem_univ _, openSegment_subset_segment _ _ _ hx⟩, he⟩⟩
  apply measure_ne_top_of_subset hs
  unfold rayLaw circleLaw
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) hk.measure_lt_top.ne

theorem pullCount {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Measure Z} {W : Type*} [Countable W] (D : W → Set Z) (F : W → Z → Z)
    (hF : ∀ w, MeasurePreserving (F w) μ μ) (hD : ∀ w, IsOpen (D w))
    (hu : ∀ w v z, z ∈ D w → z ∈ D v → w = v)
    (hc : μ (⋃ w, D w) ≠ ∞) : ∑' w, μ (F w ⁻¹' D w) ≠ ∞ := by
  have he : μ (⋃ w, D w) = ∑' w, μ (D w) :=
    measure_iUnion (fun w v hn => Set.disjoint_left.mpr fun {z} hz hz' =>
      hn (hu w v z hz hz')) (fun w => (hD w).measurableSet)
  have hle := ENNReal.tsum_le_tsum fun w => (hF w).measure_preimage_le (D w)
  rw [← he] at hle
  exact ne_top_of_le_ne_top hc hle

theorem countPaths (s : Setup a b p) (_ha : Aligned a b α) : Counts a b α := by
  refine ⟨fun i w => (openImpactSet a b p α s i w).preimage (travelCont a α w), ?_,
    fun _ x _ w => (openTipSet a b p α s x w).preimage (arrivalCont α w), ?_⟩
  · intro i
    exact pullCount _ _ (travelLaw a α) (openImpactSet a b p α s i)
      (impactUnique a b p α s i) (finiteImpact a b α i)
  · intro x
    exact pullCount _ _ (arrivalLaw α) (openTipSet a b p α s x)
      (fun w v t => outwardUnique a b p α s w v x (back t))
      (by unfold circleLaw; exact measure_ne_top _ _)

structure Raw (R C : ℝ) (f : ℕ → Beam) : Prop where
  radius : 0 < R
  covers : ∀ i, segment ℝ (a i) (b i) ⊆ Metric.ball p R
  positive : 0 < C
  borel : ∀ n, Measurable (Function.uncurry (f n))
  smooth : ∀ n t, ContDiffOn ℝ 2 (fun x => f n x t) (free a b)
  value : ∀ n t, f n p t = 1
  bounded : ∀ n x t, |f n x t| ≤ 1
  first : ∀ n x, x ∈ free a b → ∀ t, ‖dxBeam (f n) x t‖ ≤ C / scale n
  second : ∀ n x, x ∈ free a b → ∀ t,
    ‖fderiv ℝ (fun y => dxBeam (f n) y t) x‖ ≤ C / scale n ^ 2
  trace : ∀ n, matchSides a b (f n)
  transport : ∀ n x, x ∈ free a b → ∀ t, drift (f n) x t = 0
  small : Tendsto (fun n => (sizeSq p R (f n) + scale n ^ 2 * gradSq p R (f n)) /
    scale n) atTop (𝓝 0)

theorem normSecond (f : Plane → ℝ) (x : Plane) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

theorem productSecond {U : Set Plane} (ho : IsOpen U) {g h : Plane → ℝ}
    (hg : ContDiffOn ℝ 2 g U) (hh : ContDiffOn ℝ 2 h U) {x : Plane} (hx : x ∈ U) :
    ‖fderiv ℝ (fderiv ℝ (fun y => g y * h y)) x‖ ≤
      |g x| * ‖fderiv ℝ (fderiv ℝ h) x‖ +
      2 * ‖fderiv ℝ g x‖ * ‖fderiv ℝ h x‖ + ‖fderiv ℝ (fderiv ℝ g) x‖ * |h x| := by
  have H := norm_iteratedFDerivWithin_mul_le hg hh ho.uniqueDiffOn hx (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, iteratedFDerivWithin_of_isOpen _ ho hx, normSecond,
    norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_eq_abs, Nat.choose] at H
  change _ ≤ |g x| * ‖iteratedFDeriv ℝ 2 h x‖ +
    2 * ‖fderiv ℝ g x‖ * ‖iteratedFDeriv ℝ 1 h x‖ +
    ‖fderiv ℝ (fderiv ℝ g) x‖ * ‖iteratedFDeriv ℝ 0 h x‖ at H
  rwa [normSecond h x, norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at H

theorem productFirst {g h : Plane → ℝ} {x : Plane}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    ‖fderiv ℝ (fun y => g y * h y) x‖ ≤
      |g x| * ‖fderiv ℝ h x‖ + |h x| * ‖fderiv ℝ g x‖ := by
  change ‖fderiv ℝ (g * h) x‖ ≤ _
  rw [(hg.hasFDerivAt.mul hh.hasFDerivAt).fderiv]
  exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])

structure Window (R M : ℝ) (g : Plane → ℝ) : Prop where
  one : ∀ x, dist x p < R → g =ᶠ[𝓝 x] (fun _ => 1)
  zero : ∀ x, 2 * R ≤ dist x p → g x = 0
  smooth : ContDiff ℝ 2 g
  bounded : ∀ x, |g x| ≤ 1
  large : 1 ≤ M
  first : ∀ x, ‖fderiv ℝ g x‖ ≤ M
  second : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M

theorem boundDerivative {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : E → V}
    (hc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) :
    ∃ A : ℝ, ∀ x, ‖fderiv ℝ g x‖ ≤ A :=
  (hc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by norm_num))

theorem boundBoth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hc : HasCompactSupport g) (hg : ContDiff ℝ 2 g) :
    ∃ M : ℝ, 1 ≤ M ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ M) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  obtain ⟨A,hA⟩ := boundDerivative hc (hg.of_le (by norm_num))
  obtain ⟨B,hB⟩ := boundDerivative (hc.fderiv ℝ) hd
  refine ⟨max 1 (max A B), le_max_left _ _, ?_, ?_⟩
  · exact fun x => (hA x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun x => (hB x).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem windowBound (R : ℝ) (g : Plane → ℝ) (hg : ContDiff ℝ 2 g)
    (ho : ∀ x, dist x p < R → g =ᶠ[𝓝 x] (fun _ => 1))
    (hz : ∀ x, 2 * R ≤ dist x p → g x = 0)
    (hb : ∀ x, |g x| ≤ 1) : ∃ M, Window p R M g := by
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (2*R))
    intro x hx
    exact Metric.mem_closedBall.mpr (le_of_not_gt fun he => hx (hz x he.le))
  obtain ⟨M,hM,hA,hB⟩ := boundBoth hc hg
  exact ⟨M,ho,hz,hg,hb,hM,hA,hB⟩

open scoped Manifold in
theorem makeWindow (R : ℝ) (hr : 0 < R) : ∃ M g, Window p R M g := by
  have hd : Disjoint (Metric.ball p (2*R))ᶜ (Metric.closedBall p R) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx (Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hy]))
  obtain ⟨g,h₀,h₁,hg⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, Plane) (n := 2) Metric.isOpen_ball.isClosed_compl Metric.isClosed_closedBall hd
  have hc : ContDiff ℝ 2 g := (contMDiff_iff_contDiff.mp g.contMDiff).of_le (by norm_num)
  have ho (x : Plane) (hx : dist x p < R) : (g : Plane → ℝ) =ᶠ[𝓝 x] (fun _ => 1) :=
    h₁.filter_mono (nhds_le_nhdsSet (Metric.mem_closedBall.mpr hx.le))
  have hz (x : Plane) (hx : 2 * R ≤ dist x p) : g x = 0 := by
    have hx' : x ∈ (Metric.ball p (2*R))ᶜ := fun h => hx.not_gt (Metric.mem_ball.mp h)
    exact (h₀.filter_mono (nhds_le_nhdsSet hx')).self_of_nhds
  obtain ⟨M,hM⟩ := windowBound p R g hc ho hz (fun x => by
    rw [abs_of_nonneg (hg x).1]; exact (hg x).2)
  exact ⟨M,g,hM⟩

def trim (g : Plane → ℝ) (f : Beam) : Beam := fun x t => g x * f x t

theorem productScales (M C r : ℝ) (hM : 1 ≤ M) (hC : 0 < C) (hr : 0 < r) (hr' : r ≤ 1) :
    1 * (C / r) + 1 * M ≤ M * (3 * C + 1) / r ∧
    1 * (C / r ^ 2) + 2 * M * (C / r) + M * 1 ≤ M * (3 * C + 1) / r ^ 2 := by
  have hp : 0 ≤ M := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hr' hp
  have h₂ := mul_le_mul_of_nonneg_left (show r ^ 2 ≤ 1 by nlinarith) hp
  have h₃ := mul_le_mul_of_nonneg_left hr' (mul_nonneg hp hC.le)
  have h₄ := mul_le_mul_of_nonneg_right hM hC.le
  constructor <;> field_simp <;> nlinarith

section Trimming

variable {a b p} {R C M : ℝ} {f : ℕ → Beam} {g : Plane → ℝ}
  (hf : Raw a b p R C f) (hg : Window p R M g)

include hf hg

theorem trimDrift (n : ℕ) (x : Plane) (hx : x ∈ free a b) (t : Dir) :
    drift (trim g (f n)) x t = fderiv ℝ g x (velocity t) * f n x t := by
  have hd := ((hf.smooth n t).contDiffAt ((openFree a b).mem_nhds hx)).differentiableAt
    (by norm_num)
  have he := ((hg.smooth.differentiable (by norm_num) x).hasFDerivAt.mul hd.hasFDerivAt).fderiv
  change fderiv ℝ (g * (fun y => f n y t)) x (velocity t) = _
  rw [he]
  change g x * dxBeam (f n) x t (velocity t) + f n x t * fderiv ℝ g x (velocity t) = _
  have hv := hf.transport n x hx t
  unfold drift at hv
  rw [hv, mul_zero, zero_add, mul_comm]

theorem trimmedFields :
    Fields a b p R (M * (3 * C + 1)) (fun n => trim g (f n)) := by
  have hM := hg.large
  have hC := hf.positive
  have hM' : 0 < M := by linarith
  refine ⟨hf.radius, hf.covers, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n => (hg.smooth.continuous.measurable.comp measurable_fst).mul (hf.borel n)
  · exact fun n t => hg.smooth.contDiffOn.mul (hf.smooth n t)
  · intro n x t hx
    simp only [trim, hg.zero x hx, zero_mul]
  · intro n t
    have he : g p = 1 := (hg.one p (by simpa using hf.radius)).self_of_nhds
    simp only [trim, he, hf.value, one_mul]
  · intro n x t
    rw [trim, abs_mul]
    exact mul_le_one₀ (hg.bounded x) (abs_nonneg _) (hf.bounded n x t)
  · intro n x hx t
    have hd := ((hf.smooth n t).contDiffAt ((openFree a b).mem_nhds hx)).differentiableAt
      (by norm_num)
    apply (productFirst (hg.smooth.differentiable (by norm_num) x) hd).trans
    apply le_trans _ (productScales M C _ hM hC (scalePos n) (scaleSmall n)).1
    exact add_le_add (mul_le_mul (hg.bounded x) (hf.first n x hx t) (norm_nonneg _) zero_le_one)
      (mul_le_mul (hf.bounded n x t) (hg.first x) (norm_nonneg _) zero_le_one)
  · intro n x hx t
    apply (productSecond (openFree a b) hg.smooth.contDiffOn (hf.smooth n t) hx).trans
    apply le_trans _ (productScales M C _ hM hC (scalePos n) (scaleSmall n)).2
    exact add_le_add (add_le_add
      (mul_le_mul (hg.bounded x) (hf.second n x hx t)
        (norm_nonneg (fderiv ℝ (fun y => dxBeam (f n) y t) x)) zero_le_one)
      (mul_le_mul (mul_le_mul_of_nonneg_left (hg.first x) (by norm_num))
        (hf.first n x hx t) (norm_nonneg _) (by positivity)))
      (mul_le_mul (hg.second x) (hf.bounded n x t) (abs_nonneg _) hM'.le)
  · intro n i
    obtain ⟨c, hc, ht⟩ := hf.trace n i
    refine ⟨c, hc, fun q hq t => ?_⟩
    have h := (hg.smooth.continuous.continuousWithinAt (x := q) (s := free a b)).tendsto
    simpa only [trim, ← mul_sub, mul_zero] using h.mul (ht q hq t)
  · intro n x hx hr t
    have hz : fderiv ℝ g x = 0 := (hg.one x hr).fderiv_eq.trans (fderiv_const_apply _)
    rw [trimDrift hf hg n x hx, hz]
    simp

end Trimming

def cost (r : ℝ) (f : Beam) (x : Plane) (t : Dir) : ℝ :=
  |f x t| ^ 2 + r ^ 2 * ‖dxBeam f x t‖ ^ 2

def weight (R r : ℝ) (f : Beam) : ℝ := sizeSq p R f + r ^ 2 * gradSq p R f

theorem weightPos (R r : ℝ) (f : Beam) : 0 ≤ weight p R r f :=
  add_nonneg (sizeSqNonneg p R f) (mul_nonneg (sq_nonneg _) (gradSqNonneg p R f))

theorem intSq {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {S : Set Plane} {z : Plane → Dir → V}
    (hm : ∀ x ∈ S, Measurable (z x))
    (hb : ∃ M : ℝ, ∀ x ∈ S, ∀ t, ‖z x t‖ ≤ M) (x : Plane) (hx : x ∈ S) :
    Integrable (fun t => ‖z x t‖ ^ 2) circleLaw := by
  obtain ⟨M,hM⟩ := hb
  unfold circleLaw
  have h : MemLp (z x) 2 AddCircle.haarAddCircle :=
    MemLp.of_bound (hm x hx).aestronglyMeasurable M (ae_of_all _ (hM x hx))
  exact h.integrable_norm_pow (p := 2) (by decide)

theorem costIntegral {a b : Fin m → Plane} {f : Beam} (hf : Mild a b f)
    (r : ℝ) (x : Plane) (hx : x ∈ free a b) :
    Integrable (cost r f x) circleLaw ∧
      (∫ t, cost r f x t ∂circleLaw) = (∫ t, |f x t| ^ 2 ∂circleLaw) +
        r ^ 2 * ∫ t, ‖dxBeam f x t‖ ^ 2 ∂circleLaw := by
  have hv : Integrable (fun t => |f x t| ^ 2) circleLaw := intSq hf.meas hf.valBound x hx
  have hd := (intSq hf.measDx hf.dxBound x hx).const_mul (r ^ 2)
  exact ⟨hv.add hd, by unfold cost; rw [integral_add hv hd, integral_const_mul]⟩

theorem weightIntegral {a b : Fin m → Plane} {p : Plane} {R : ℝ} {f : Beam}
    (hc : collar p R ⊆ free a b) (hf : Mild a b f) (r : ℝ) :
    IntegrableOn (fun x => ∫ t, cost r f x t ∂circleLaw) (collar p R) ∧
      weight p R r f = ∫ x in collar p R, ∫ t, cost r f x t ∂circleLaw := by
  have h := compactCollar p R
  have hv : Integrable (fun x => ∫ t, |f x t| ^ 2 ∂circleLaw)
      (volume.restrict (collar p R)) :=
    ((normSqCont hf.meas (fun t => (hf.smooth t).continuousOn) hf.valBound).mono hc).integrableOn_compact h
  have hd : Integrable (fun x => ∫ t, ‖dxBeam f x t‖ ^ 2 ∂circleLaw)
      (volume.restrict (collar p R)) :=
    ((normSqCont hf.measDx hf.dxCont hf.dxBound).mono hc).integrableOn_compact h
  have he : (fun x => ∫ t, cost r f x t ∂circleLaw) =ᵐ[volume.restrict (collar p R)]
      (fun x => (∫ t, |f x t| ^ 2 ∂circleLaw) + r ^ 2 * ∫ t, ‖dxBeam f x t‖ ^ 2 ∂circleLaw) :=
    (ae_restrict_mem h.measurableSet).mono fun x hx => (costIntegral hf r x (hc hx)).2
  refine ⟨(hv.add (hd.const_mul _)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hv (hd.const_mul _), integral_const_mul]
  rfl

theorem weightMono {a b : Fin m → Plane} {p : Plane} {R r : ℝ} {f h : Beam} (K : ℝ)
    (hc : collar p R ⊆ free a b) (hf : Mild a b f) (hh : Mild a b h)
    (hle : ∀ x ∈ free a b, ∀ t, cost r h x t ≤ K * cost r f x t) :
    weight p R r h ≤ K * weight p R r f := by
  obtain ⟨hi, he⟩ := weightIntegral hc hh r
  obtain ⟨fi, fe⟩ := weightIntegral hc hf r
  rw [he, fe, ← integral_const_mul]
  apply setIntegral_mono_on hi (fi.const_mul _) (compactCollar p R).measurableSet
  intro x hx
  rw [← integral_const_mul]
  exact integral_mono (costIntegral hh r x (hc hx)).1
    ((costIntegral hf r x (hc hx)).1.const_mul K) (hle x (hc hx))

theorem costProduct {f h : Beam} {x : Plane} {t : Dir} {r M : ℝ} (hr : 0 < r) (hs : r ≤ 1)
    (g : Plane → ℝ) (he : (fun y => h y t) =ᶠ[𝓝 x] (fun y => g y * f y t))
    (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ (fun y => f y t) x)
    (hv : |g x| ≤ M) (hd : ‖fderiv ℝ g x‖ ≤ M) :
    cost r h x t ≤ 3 * M ^ 2 * cost r f x t := by
  have h₀ : |h x t| ≤ M * |f x t| := by
    rw [show h x t = g x * f x t from he.self_of_nhds, abs_mul]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have h₁ : ‖dxBeam h x t‖ ≤ M * ‖dxBeam f x t‖ + |f x t| * M := by
    unfold dxBeam
    rw [he.fderiv_eq]
    exact (productFirst hg hf).trans
      (add_le_add (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hd (abs_nonneg _)))
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h₄ : ‖dxBeam h x t‖ ^ 2 ≤
      2 * (M * ‖dxBeam f x t‖) ^ 2 + 2 * (M * |f x t|) ^ 2 := by
    nlinarith only [h₃, sq_nonneg (M * ‖dxBeam f x t‖ - M * |f x t|)]
  have h₅ := mul_le_mul_of_nonneg_left (show r ^ 2 ≤ 1 by nlinarith)
    (sq_nonneg (M * |f x t|))
  unfold cost
  nlinarith only [h₂, mul_le_mul_of_nonneg_left h₄ (sq_nonneg r), h₅,
    sq_nonneg (M * r * ‖dxBeam f x t‖)]

theorem transBack (t : Dir) (h : transverse a b t) : transverse a b (back t) := by
  intro i
  rw [acrossBack]
  exact neg_ne_zero.mpr (h i)

theorem acrossTurn (c t : Dir) :
    across (turn c t) (velocity c) = -across t (velocity c) := by
  unfold across
  rw [turnVelocity]
  simp
  ring

theorem bounceAt (ha : Aligned a b α) (i : Fin m) (t : Dir) (x : Plane)
    (hx : x ∈ segment ℝ (a i) (b i)) :
    bounce (a i) (α i) (t, across t x) = (turn (α i) t, across (turn (α i) t) x) := by
  rw [segment_eq_image' ℝ] at hx
  obtain ⟨d, _, rfl⟩ := hx
  simp only [bounce, acrossAdd, Prod.mk.injEq, true_and]
  have he (u : Dir) : across u (b i - a i) = ‖b i - a i‖ * across u (velocity (α i)) := by
    conv_lhs => rw [ha i]
    simp [across]
    ring
  rw [he, he, acrossTurn]
  ring

theorem launchBack (x : Plane) (t : Dir) (r d : ℝ) :
    launch (launch x t r) (back t) d = launch x t (r - d) := by
  simp only [launch, backVelocity, smul_neg, sub_smul]
  abel

def clearLeg (x : Plane) (t : Dir) (r : ℝ) : Prop :=
  ∀ d, 0 < d → d < r → launch x t d ∈ free a b

def Follow (z : LineData) (w : List (Fin m)) (x : Plane) (t : Dir) : Prop :=
  travel a α w z = (t, across t x) ∧
  ∀ r, 0 < r → clearLeg a b x t r → Outward a b α w (launch x t r) (back t)

theorem firstHit (x : Plane) (t : Dir) (ht : transverse a b t)
    (hn : ¬ Outward a b α [] x t) :
    ∃ i r, 0 < r ∧ clearLeg a b x t r ∧ launch x t r ∈ segment ℝ (a i) (b i) := by
  classical
  let D := fun i => timeAt a b i x t
  let I := Finset.univ.filter fun i => 0 < D i ∧ launch x t (D i) ∈ segment ℝ (a i) (b i)
  have hmem (i : Fin m) (r : ℝ) (hr : 0 < r) (hm : launch x t r ∈ segment ℝ (a i) (b i)) :
      i ∈ I := by
    have he : D i = r := timeEq a b i x t r ht hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he]; exact ⟨hr,hm⟩⟩
  have hi : I.Nonempty := by
    by_contra h
    apply hn
    rw [Outward]
    exact ⟨ht, fun r hr i hm => h ⟨i, hmem i r hr hm⟩⟩
  obtain ⟨i, hi, hl⟩ := I.exists_min_image D hi
  obtain ⟨_, hp, hm⟩ := Finset.mem_filter.mp hi
  refine ⟨i, D i, hp, ?_, hm⟩
  intro d hd hd' j hj
  have he : D j = d := timeEq a b j x t d ht hj
  exact hd'.not_ge ((hl j (hmem j d hd hj)).trans_eq he)

theorem followStart (x : Plane) (t : Dir) (hx : x ∈ free a b)
    (ho : Outward a b α [] x (back t)) : Follow a b α (t, across t x) [] x t := by
  rw [Outward] at ho
  refine ⟨rfl, ?_⟩
  intro r hr hf
  rw [Outward]
  refine ⟨ho.1, ?_⟩
  intro d hd
  rw [launchBack]
  rcases lt_trichotomy d r with h | rfl | h
  · exact hf _ (sub_pos.mpr h) (by linarith)
  · rwa [sub_self, launchZero]
  · have he : launch x t (r - d) = launch x (back t) (d - r) := by
      rw [launch, launch, backVelocity, smul_neg, ← neg_smul, neg_sub]
    rw [he]
    exact ho.2 _ (sub_pos.mpr h)

theorem followNext (ha : Aligned a b α) (z : LineData) (w : List (Fin m)) (x : Plane)
    (t : Dir) (h : Follow a b α z w x t) (i : Fin m) (r : ℝ) (hr : 0 < r)
    (hf : clearLeg a b x t r) (hm : launch x t r ∈ openSegment ℝ (a i) (b i))
    (ht : transverse a b (turn (α i) t)) :
    Follow a b α z (i :: w) (launch x t r) (turn (α i) t) := by
  constructor
  · rw [travel, h.1, ← acrossLaunch x t r, bounceAt a b α ha i t _
      (openSegment_subset_segment _ _ _ hm)]
  intro d hd hd'
  rw [Outward]
  refine ⟨transBack a b _ ht, d, hd, ?_, ?_⟩
  · intro u hu hu'
    rw [launchBack]
    exact hd' _ (sub_pos.mpr hu') (by linarith)
  · rw [launchBack, sub_self, launchZero, turnBack, turnTurn]
    exact ⟨hm, h.2 r hr hf⟩

def Through (z : LineData) (x : Plane) : Prop := across z.1 x = z.2

def CutAt (x : Plane) (z : LineData) : Prop :=
  ∃ w, z.1 ∈ tipVisits a b α x w ∧ Through (travel a α w z) x

def Cut (z : LineData) : Prop :=
  ∃ i, CutAt a b α (a i) z ∨ CutAt a b α (b i) z

def Ordinary (t : Dir) : Prop := ∀ w, transverse a b (arrival α w t)

def FiniteHits (z : LineData) : Prop :=
  ∀ i, {w | z ∈ visits a b α i w}.Finite

def Complete (z : LineData) : Prop :=
  ∀ w x t, Follow a b α z w x t → ∃ v, Outward a b α v x t

theorem followedTip (z : LineData) (w : List (Fin m)) (x : Plane) (t : Dir)
    (h : Follow a b α z w x t) (r : ℝ) (hr : 0 < r) (hf : clearLeg a b x t r) :
    CutAt a b α (launch x t r) z := by
  refine ⟨w, ?_, ?_⟩
  · change Outward a b α w (launch x t r) (back (arrival α w z.1))
    rw [← travelAngle a α w z, h.1]
    exact h.2 r hr hf
  · rw [Through, h.1]
    exact acrossLaunch x t r

theorem regularStep (ha : Aligned a b α) (z : LineData) (ht : Ordinary a b α z.1)
    (hc : ¬ Cut a b α z) (w : List (Fin m)) (x : Plane) (t : Dir)
    (h : Follow a b α z w x t) (hn : ¬ Outward a b α [] x t) :
    ∃ i r, 0 < r ∧ clearLeg a b x t r ∧ launch x t r ∈ openSegment ℝ (a i) (b i) ∧
      z ∈ visits a b α i w ∧ Follow a b α z (i :: w) (launch x t r) (turn (α i) t) := by
  have he : arrival α w z.1 = t := by rw [← travelAngle a α w z, h.1]
  have ht' := ht w
  rw [he] at ht'
  obtain ⟨i, r, hr, hf, hm⟩ := firstHit a b α x t ht' hn
  have htip := followedTip a b α z w x t h r hr hf
  have hu : launch x t r ∈ openSegment ℝ (a i) (b i) := mem_openSegment_of_ne_left_right
    (fun he => hc ⟨i, Or.inl (by rw [he]; exact htip)⟩)
    (fun he => hc ⟨i, Or.inr (by rw [he]; exact htip)⟩) hm
  refine ⟨i, r, hr, hf, hu, ?_, followNext a b α ha z w x t h i r hr hf hu ?_⟩
  · change travel a α w z ∈ impactSet a b α i w
    rw [h.1]
    exact ⟨_, hu, acrossLaunch x t r, h.2 r hr hf⟩
  · have hi := ht (i :: w)
    rwa [arrival, he] at hi

theorem finiteComplete (ha : Aligned a b α) (z : LineData) (ht : Ordinary a b α z.1)
    (hc : ¬ Cut a b α z) (hz : FiniteHits a b α z) : Complete a b α z := by
  have hf : (⋃ i, {w | z ∈ visits a b α i w}).Finite := Set.finite_iUnion hz
  obtain ⟨N, hN⟩ := (hf.image List.length).bddAbove
  suffices ∀ k : ℕ, ∀ w x t, Follow a b α z w x t → N < k + w.length →
      ∃ v, Outward a b α v x t from
    fun w x t h => this (N+1) w x t h (by omega)
  intro k
  induction k with
  | zero =>
    intro w x t h hk
    by_cases hn : Outward a b α [] x t
    · exact ⟨[], hn⟩
    obtain ⟨i, _, _, _, _, hi, _⟩ := regularStep a b α ha z ht hc w x t h hn
    have hl : w.length ≤ N := hN ⟨w, Set.mem_iUnion.mpr ⟨i, hi⟩, rfl⟩
    omega
  | succ k ih =>
    intro w x t h hk
    by_cases hn : Outward a b α [] x t
    · exact ⟨[], hn⟩
    obtain ⟨i, r, hr, hf, hm, _, hi⟩ := regularStep a b α ha z ht hc w x t h hn
    obtain ⟨v, hv⟩ := ih (i :: w) _ _ hi (by simp only [List.length_cons]; omega)
    refine ⟨i :: v, ?_⟩
    rw [Outward]
    refine ⟨?_, r, hr, hf, hm, hv⟩
    have hu := ht w
    rw [← travelAngle a α w z, h.1] at hu
    exact hu

theorem acrossNonzero (x : Plane) (hx : x ≠ 0) : ∀ᵐ t ∂circleLaw, across t x ≠ 0 := by
  obtain ⟨c,hc⟩ := existsVelocity x hx
  have : Nontrivial Dir := by
    refine ⟨c, back c, fun he => ?_⟩
    have h : velocity c = -velocity c := (congrArg velocity he).trans (backVelocity c)
    have hz : velocity c = 0 := by
      have h₁ := congrArg (fun y : Plane => y 0) h
      have h₂ := congrArg (fun y : Plane => y 1) h
      change velocity c 0 = -velocity c 0 at h₁
      change velocity c 1 = -velocity c 1 at h₂
      ext i
      fin_cases i
      · change velocity c 0 = 0
        linarith
      · change velocity c 1 = 0
        linarith
    have hh := unitVelocity c
    rw [hz, norm_zero] at hh
    exact zero_ne_one hh
  unfold circleLaw
  filter_upwards [Measure.ae_ne AddCircle.haarAddCircle c,
    Measure.ae_ne AddCircle.haarAddCircle (back c)] with t ht hb
  intro he
  have hz : across t 0 = across t x := by rw [he]; simp [across]
  have hs := launchAlong 0 x t hz
  have hs' : along t x • velocity t = x := by
    simpa only [launch, show along t 0 = 0 by simp [along], sub_zero, zero_add] using hs
  have hn := congrArg norm hs'
  rw [norm_smul, unitVelocity, mul_one, Real.norm_eq_abs] at hn
  have hp := norm_ne_zero_iff.mpr hx
  rcases le_or_gt 0 (along t x) with h | h
  · rw [abs_of_nonneg h] at hn
    rw [hn] at hs'
    exact ht (velocityInj (smul_right_injective Plane hp (hs'.trans hc)))
  · rw [abs_of_neg h] at hn
    have h' : along t x = -‖x‖ := by linarith
    rw [h', neg_smul] at hs'
    apply hb
    apply velocityInj
    apply smul_right_injective Plane hp
    change ‖x‖ • velocity t = ‖x‖ • velocity (back c)
    rw [backVelocity, smul_neg, ← hc]
    exact neg_eq_iff_eq_neg.mp hs'

theorem aeOrdinary (s : Setup a b p) : ∀ᵐ t ∂circleLaw, Ordinary a b α t := by
  have h : ∀ᵐ t ∂circleLaw, transverse a b t :=
    ae_all_iff.mpr fun i => acrossNonzero _ (sub_ne_zero.mpr (s.length i).symm)
  exact ae_all_iff.mpr fun w => (arrivalLaw α w).quasiMeasurePreserving.ae h

theorem throughUnique (w : List (Fin m)) (t : Dir) (x : Plane) :
    {r : ℝ | Through (travel a α w (t,r)) x}.Subsingleton := by
  intro r hr d hd
  have he := travelWidth a α w t r d
  simp only [Set.mem_ofPred_eq, Through, travelAngle] at hr hd
  rw [← hr, ← hd, sub_self, abs_zero] at he
  exact sub_eq_zero.mp (abs_eq_zero.mp he.symm)

theorem aeMiss (t : Dir) (x : Plane) :
    ∀ᵐ r : ℝ, ¬ CutAt a b α x (t,r) := by
  have h : ∀ᵐ r : ℝ, ∀ w, ¬ Through (travel a α w (t,r)) x := by
    apply ae_all_iff.mpr
    intro w
    rw [ae_iff]
    simpa only [not_not] using (throughUnique a α w t x).measure_zero volume
  filter_upwards [h] with r hr
  rintro ⟨w, _, hw⟩
  exact hr w hw

theorem aeUncut (t : Dir) : ∀ᵐ r : ℝ, ¬ Cut a b α (t,r) := by
  have h : ∀ᵐ r : ℝ, ∀ i, ¬ CutAt a b α (a i) (t,r) ∧ ¬ CutAt a b α (b i) (t,r) :=
    ae_all_iff.mpr fun i => (aeMiss a b α t (a i)).and (aeMiss a b α t (b i))
  filter_upwards [h] with r hr
  rintro ⟨i, hi⟩
  exact hi.elim (hr i).1 (hr i).2

theorem aeScatter (s : Setup a b p) (ha : Aligned a b α) (hc : Counts a b α) :
    ∀ᵐ t ∂circleLaw, ∀ᵐ r : ℝ, Complete a b α (t,r) := by
  have h : ∀ᵐ z ∂rayLaw, FiniteHits a b α z :=
    ae_all_iff.mpr fun i => ae_finite_setOfPred_mem (hc.hitSum i)
  have hv : ∀ᵐ t ∂circleLaw, ∀ᵐ r : ℝ, FiniteHits a b α (t,r) :=
    Measure.ae_ae_of_ae_prod h
  filter_upwards [aeOrdinary a b p α s, hv] with t ht hv'
  filter_upwards [aeUncut a b α t, hv'] with r hr hz
  exact finiteComplete a b α ha _ ht hr hz

theorem finiteAt (hc : Counts a b α) (x : Plane) :
    ∀ᵐ t ∂circleLaw, {r : ℝ | CutAt a b α x (t,r)}.Finite := by
  filter_upwards [ae_finite_setOfPred_mem (hc.tipSum x)] with t ht
  have hf := ht.biUnion (t := fun w => {r : ℝ | Through (travel a α w (t,r)) x})
    (fun w _ => (throughUnique a α w t x).finite)
  apply hf.subset
  rintro r ⟨w, hw, hr⟩
  exact Set.mem_biUnion hw hr

theorem finiteCuts (hc : Counts a b α) :
    ∀ᵐ t ∂circleLaw, {r : ℝ | Cut a b α (t,r)}.Finite := by
  have hv : ∀ᵐ t ∂circleLaw, ∀ i, {r : ℝ | CutAt a b α (a i) (t,r) ∨
      CutAt a b α (b i) (t,r)}.Finite := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [finiteAt a b α hc (a i), finiteAt a b α hc (b i)] with t ha hb
    exact ha.union hb
  filter_upwards [hv] with t ht
  apply (Set.finite_iUnion ht).subset
  rintro r ⟨i, hi⟩
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

def Touch : List (Fin m) → Plane → Dir → Prop
  | [], x, t => ∃ i r, 0 < r ∧ clearLeg a b x t r ∧
      (a i = launch x t r ∨ b i = launch x t r)
  | i :: w, x, t => ∃ r, 0 < r ∧ clearLeg a b x t r ∧
      launch x t r ∈ openSegment ℝ (a i) (b i) ∧
      Touch w (launch x t r) (turn (α i) t)

theorem arrivalAppend (w u : List (Fin m)) (t : Dir) :
    arrival α (w ++ u) t = arrival α w (arrival α u t) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.cons_append, arrival, ih, arrival]

theorem ordinaryTurn (t : Dir) (h : Ordinary a b α t) (i : Fin m) :
    Ordinary a b α (turn (α i) t) := by
  intro w
  have ht := h (w ++ [i])
  rw [arrivalAppend, arrival, arrival] at ht
  exact ht

theorem touchCut (ha : Aligned a b α) (z : LineData) (ht : Ordinary a b α z.1)
    (w u : List (Fin m)) (x : Plane) (t : Dir) (h : Follow a b α z w x t)
    (hu : Touch a b α u x t) : Cut a b α z := by
  induction u generalizing w x t with
  | nil =>
    rw [Touch] at hu
    obtain ⟨i,r,hr,hf,hm⟩ := hu
    have hv := followedTip a b α z w x t h r hr hf
    refine ⟨i, ?_⟩
    rcases hm with hm | hm
    · exact Or.inl (by rw [hm]; exact hv)
    · exact Or.inr (by rw [hm]; exact hv)
  | cons i u ih =>
    rw [Touch] at hu
    obtain ⟨r, hr, hf, hm, hv⟩ := hu
    have hi := ht (i :: w)
    rw [arrival, ← travelAngle a α w z, h.1] at hi
    exact ih _ _ _ (followNext a b α ha z w x t h i r hr hf hm hi) hv

theorem matchLeg (s : Setup a b p) (x : Plane) (t : Dir) (i j : Fin m) (r d : ℝ)
    (hr : 0 < r) (hf : clearLeg a b x t r) (hm : launch x t r ∈ openSegment ℝ (a i) (b i))
    (hd : 0 < d) (hg : clearLeg a b x t d) (hn : launch x t d ∈ openSegment ℝ (a j) (b j)) :
    i = j ∧ r = d := by
  have hi := openSegment_subset_segment _ _ _ hm
  have hj := openSegment_subset_segment _ _ _ hn
  rcases lt_trichotomy r d with h | rfl | h
  · exact (hg r hr h i hi).elim
  · exact ⟨by
      by_contra h
      exact Set.disjoint_left.mp (s.apart i j h) hi hj, rfl⟩
  · exact (hf d hd h j hj).elim

theorem limitOutward (s : Setup a b p) {Y : Type*} {l : Filter Y}
    (w : List (Fin m)) {X : Y → Plane} {T : Y → Dir} {x : Plane} {t : Dir}
    (hx : Tendsto X l (𝓝 x)) (ht : Tendsto T l (𝓝 t))
    (anchor : ∀ i, x ∈ segment ℝ (a i) (b i) → ∀ᶠ y in l, OnLine a b i (X y))
    (ho : Ordinary a b α t) (hn : ∀ u, ¬ Touch a b α u x t)
    (hw : ∃ᶠ y in l, Outward a b α w (X y) (T y)) :
    Outward a b α w x t := by
  induction w generalizing X T x t with
  | nil =>
    by_cases h : Outward a b α [] x t
    · exact h
    have htr : transverse a b t := ho []
    obtain ⟨i,r,hr,hf,hm⟩ := firstHit a b α x t htr h
    have hi : launch x t r ∈ openSegment ℝ (a i) (b i) :=
      mem_openSegment_of_ne_left_right
        (fun he => hn [] (by rw [Touch]; exact ⟨i,r,hr,hf,Or.inl he⟩))
        (fun he => hn [] (by rw [Touch]; exact ⟨i,r,hr,hf,Or.inr he⟩)) hm
    have hl := stableLeg a b p s hx ht htr anchor i hr hi hf
    have hv := hw.and_eventually hl
    obtain ⟨y, hy, hd, _, hmi⟩ := hv.exists
    rw [Outward] at hy
    exact (hy.2 _ hd i (openSegment_subset_segment _ _ _ hmi)).elim
  | cons j w ih =>
    by_cases h : Outward a b α [] x t
    · obtain ⟨y, hy, hy'⟩ := (hw.and_eventually
        (stableOutward a b p α s [] hx ht anchor h)).exists
      have he := outwardUnique a b p α s _ _ _ _ hy hy'
      contradiction
    have htr : transverse a b t := ho []
    obtain ⟨i,r,hr,hf,hm⟩ := firstHit a b α x t htr h
    have hi : launch x t r ∈ openSegment ℝ (a i) (b i) :=
      mem_openSegment_of_ne_left_right
        (fun he => hn [] (by rw [Touch]; exact ⟨i,r,hr,hf,Or.inl he⟩))
        (fun he => hn [] (by rw [Touch]; exact ⟨i,r,hr,hf,Or.inr he⟩)) hm
    have hl := stableLeg a b p s hx ht htr anchor i hr hi hf
    have hv := hw.and_eventually hl
    have he : i = j := by
      obtain ⟨y, hy, hd, hg, hmi⟩ := hv.exists
      rw [Outward] at hy
      obtain ⟨_, d, hd', hg', hm', _⟩ := hy
      exact (matchLeg a b p s _ _ i j _ d hd hg hmi hd' hg' hm').1
    subst j
    rw [Outward]
    refine ⟨htr, r, hr, hf, hi, ?_⟩
    have hm' := timeLim a b i hx ht htr
    rw [timeEq a b i x t r htr hm] at hm'
    have ha := anchorNear a b p s i hm (hl.mono fun _ hy => openSegment_subset_segment _ _ _ hy.2.2)
    have hu : Tendsto (fun y => turn (α i) (T y)) l (𝓝 (turn (α i) t)) :=
      tendsto_const_nhds.sub ht
    apply ih (launchLim hx ht hm') hu ha (ordinaryTurn a b α t ho i)
    · intro u h'
      apply hn (i :: u)
      rw [Touch]
      exact ⟨r, hr, hf, hi, h'⟩
    · refine hv.mono fun y h' => ?_
      obtain ⟨hy, hd, hg, hmi⟩ := h'
      rw [Outward] at hy
      obtain ⟨_, d, hd', hg', hmj, ht'⟩ := hy
      rw [(matchLeg a b p s _ _ i i _ d hd hg hmi hd' hg' hmj).2]
      exact ht'

def transverseUnit (t : Dir) : Plane :=
  -velocity t 1 • EuclideanSpace.single 0 1 + velocity t 0 • EuclideanSpace.single 1 1

def entry (L : ℝ) (t : Dir) (r : ℝ) : Plane :=
  (-L) • velocity t + r • transverseUnit t

theorem entryAcross (L : ℝ) (t : Dir) (r : ℝ) : across t (entry L t r) = r := by
  simp [entry, transverseUnit, across]
  linear_combination r * unitComponents t

theorem entryAlong (L : ℝ) (t : Dir) (r : ℝ) : along t (entry L t r) = -L := by
  simp [entry, transverseUnit, along]
  linear_combination -L * unitComponents t

theorem entryCont (L : ℝ) (t : Dir) : Continuous (entry L t) := by
  unfold entry
  fun_prop

def Encloses (L : ℝ) : Prop := ∀ i, segment ℝ (a i) (b i) ⊆ Metric.ball (0 : Plane) L

theorem enclose : ∃ L, 0 < L ∧ Encloses a b L := by
  have hc : IsCompact (⋃ i, segment ℝ (a i) (b i)) := by
    apply isCompact_iUnion
    intro i
    rw [segment_eq_image' ℝ]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨L,hL,h⟩ := hc.isBounded.subset_ball_lt 0 0
  exact ⟨L,hL,fun i x hx => h (Set.mem_iUnion.mpr ⟨i,hx⟩)⟩

theorem beforeFree {L : ℝ} (hL : Encloses a b L) (x : Plane) (t : Dir)
    (hx : along t x ≤ -L) : x ∈ free a b := by
  intro i hi
  have h : ‖x‖ < L := by simpa only [Metric.mem_ball, dist_zero_right] using hL i hi
  rw [alongInner] at hx
  have ht := abs_real_inner_le_norm (velocity t) x
  rw [unitVelocity, one_mul] at ht
  linarith [(abs_le.mp ht).1]

theorem entryFree {L : ℝ} (hL : Encloses a b L) (t : Dir) (r : ℝ) :
    entry L t r ∈ free a b :=
  beforeFree a b hL _ t (entryAlong L t r).le

theorem entryFollow {L : ℝ} (hL : Encloses a b L) (t : Dir) (ht : transverse a b t) (r : ℝ) :
    Follow a b α (t,r) [] (entry L t r) t := by
  have h : Outward a b α [] (entry L t r) (back t) := by
    rw [Outward]
    refine ⟨transBack a b t ht, ?_⟩
    intro d hd
    apply beforeFree a b hL _ t
    have he : launch (entry L t r) (back t) d = launch (entry L t r) t (-d) := by
      rw [launch, launch, backVelocity, smul_neg, neg_smul]
    rw [he, alongLaunch, entryAlong]
    linarith
  have hf := followStart a b α _ _ (entryFree a b hL t r) h
  rwa [entryAcross] at hf

def strip (L : ℝ) (t : Dir) (w : List (Fin m)) : Set ℝ :=
  {r | Outward a b α w (entry L t r) t}

theorem openStrip (s : Setup a b p) {L : ℝ} (hL : Encloses a b L)
    (t : Dir) (w : List (Fin m)) : IsOpen (strip a b α L t w) := by
  apply isOpen_iff_mem_nhds.mpr
  intro r hr
  exact stableOutward a b p α s w ((entryCont L t).tendsto r) tendsto_const_nhds
    (fun i hi => (entryFree a b hL t r i hi).elim) hr

theorem closedStrip (s : Setup a b p) (ha : Aligned a b α) {L : ℝ} (hL : Encloses a b L)
    (t : Dir) (ht : Ordinary a b α t) (w : List (Fin m)) (r : ℝ)
    (hr : r ∈ closure (strip a b α L t w)) (hc : ¬ Cut a b α (t,r)) :
    r ∈ strip a b α L t w := by
  apply limitOutward a b p α s w ((entryCont L t).tendsto r) tendsto_const_nhds
    (fun i hi => (entryFree a b hL t r i hi).elim) ht _ (mem_closure_iff_frequently.mp hr)
  exact fun u hu => hc (touchCut a b α ha (t,r) ht [] u _ _
    (entryFollow a b α hL t (ht []) r) hu)

theorem commonStrip (s : Setup a b p) (ha : Aligned a b α) {L : ℝ} (hL : Encloses a b L)
    (t : Dir) (ht : Ordinary a b α t) (hf : ∀ᵐ r : ℝ, Complete a b α (t,r))
    {S : Set ℝ} (ho : IsOpen S) (hne : S.Nonempty) (hs : IsPreconnected S)
    (hc : ∀ r ∈ S, ¬ Cut a b α (t,r)) :
    ∃ w, S ⊆ strip a b α L t w := by
  obtain ⟨r,hr,hr'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (ho.measure_pos volume hne).ne'
    (ae_restrict_of_ae hf)
  obtain ⟨w,hw⟩ := hr' [] _ _ (entryFollow a b α hL t (ht []) r)
  exact ⟨w, hs.subset_of_closure_inter_subset (openStrip a b p α s hL t w) ⟨r,hr,hw⟩
    (fun d hd => closedStrip a b p α s ha hL t ht w d hd.1 (hc d hd.2))⟩

def mirrorPoint (q : Plane) (c : Dir) (x : Plane) : Plane :=
  q + ((2 * along c (x - q)) • velocity c - (x - q))

theorem mirrorFix (ha : Aligned a b α) (i : Fin m) (x : Plane)
    (hx : x ∈ segment ℝ (a i) (b i)) : mirrorPoint (a i) (α i) x = x := by
  rw [segment_eq_image' ℝ] at hx
  obtain ⟨r, _, rfl⟩ := hx
  have he : a i + r • (b i - a i) = a i + (r * ‖b i - a i‖) • velocity (α i) := by
    rw [← smul_smul, ← ha i]
  dsimp only
  rw [he, mirrorPoint, add_sub_cancel_left, alongInner, real_inner_smul_right,
    real_inner_self_eq_norm_sq, unitVelocity]
  simp only [one_pow, mul_one, two_mul, add_smul, add_sub_cancel_right]

theorem mirrorLaunch (q : Plane) (c : Dir) (x : Plane) (t : Dir) (r : ℝ) :
    mirrorPoint q c (launch x t r) = launch (mirrorPoint q c x) (turn c t) r := by
  unfold mirrorPoint launch
  rw [turnVelocity, show x + r • velocity t - q = x - q + r • velocity t by abel,
    alongInner, inner_add_right, real_inner_smul_right, ← alongInner, real_inner_comm,
    ← alongInner, mul_add, add_smul, smul_sub, smul_smul,
    show (2 : ℝ) * (r * along t (velocity c)) = r * (2 * along t (velocity c)) by ring]
  abel

def unfolded : List (Fin m) → Plane → Plane
  | [], x => x
  | i :: w, x => mirrorPoint (a i) (α i) (unfolded w x)

theorem unfoldTouch (ha : Aligned a b α) (w : List (Fin m)) (x : Plane) (t : Dir)
    (h : Touch a b α w x t) :
    ∃ i r, 0 < r ∧ (unfolded a α w (a i) = launch x t r ∨
      unfolded a α w (b i) = launch x t r) := by
  induction w generalizing x t with
  | nil =>
    rw [Touch] at h
    obtain ⟨i,r,hr,_,hm⟩ := h
    exact ⟨i,r,hr,hm⟩
  | cons i w ih =>
    rw [Touch] at h
    obtain ⟨r, hr, _, hm, hw⟩ := h
    obtain ⟨j, d, hd, hj⟩ := ih _ _ hw
    have he (q : Plane) (hq : unfolded a α w q = launch (launch x t r) (turn (α i) t) d) :
        unfolded a α (i :: w) q = launch x t (r+d) := by
      rw [unfolded, hq, mirrorLaunch, turnTurn,
        mirrorFix a b α ha i _ (openSegment_subset_segment _ _ _ hm)]
      simp only [launch, add_smul, add_assoc]
    exact ⟨j, r+d, add_pos hr hd, hj.imp (he _) (he _)⟩

theorem aeNoFlight (x y : Plane) : ∀ᵐ t ∂circleLaw, ∀ d : ℝ, 0 < d → y ≠ launch x t d := by
  by_cases h : y - x = 0
  · refine ae_of_all _ fun t d hd he => ?_
    rw [sub_eq_zero.mp h] at he
    have hh := alongLaunch x t d
    rw [← he] at hh
    linarith
  filter_upwards [acrossNonzero _ h] with t ht
  intro d _ he
  apply ht
  rw [he, launch, add_sub_cancel_left]
  simp [across]
  ring

theorem aeNoTouch (ha : Aligned a b α) (x : Plane) :
    ∀ᵐ t ∂circleLaw, ∀ w, ¬ Touch a b α w x t := by
  apply ae_all_iff.mpr
  intro w
  have hv : ∀ᵐ t ∂circleLaw, ∀ i, (∀ d : ℝ, 0 < d → unfolded a α w (a i) ≠ launch x t d) ∧
      (∀ d : ℝ, 0 < d → unfolded a α w (b i) ≠ launch x t d) :=
    ae_all_iff.mpr fun i => (aeNoFlight x _).and (aeNoFlight x _)
  filter_upwards [hv] with t ht
  intro h
  obtain ⟨i, r, hr, he⟩ := unfoldTouch a b α ha w x t h
  exact he.elim ((ht i).1 r hr) ((ht i).2 r hr)

structure Typical (t : Dir) : Prop where
  ordinary : Ordinary a b α t
  complete : ∀ᵐ r : ℝ, Complete a b α (t,r)
  finite : {r : ℝ | Cut a b α (t,r)}.Finite
  left : ∀ i w, ¬ Touch a b α w (a i) t
  right : ∀ i w, ¬ Touch a b α w (b i) t
  normal : ∀ i, along t (velocity (α i)) ≠ 0

structure GoodAngles (G : Set Dir) : Prop where
  meas : MeasurableSet G
  full : ∀ᵐ t ∂circleLaw, t ∈ G
  nice : ∀ t ∈ G, Typical a b α t
  rev : ∀ t ∈ G, back t ∈ G
  refl : ∀ t ∈ G, ∀ i, turn (α i) t ∈ G

theorem aeAlong (c : Dir) : ∀ᵐ t ∂circleLaw, along t (velocity c) ≠ 0 := by
  have h : transverseUnit c ≠ 0 := by
    intro he
    have hx := congrArg (fun x : Plane => x 0) he
    have hy := congrArg (fun x : Plane => x 1) he
    simp [transverseUnit] at hx hy
    have hc := unitComponents c
    rw [hx, hy] at hc
    norm_num at hc
  filter_upwards [acrossNonzero _ h] with t ht
  have he : across t (transverseUnit c) = along t (velocity c) := by
    simp [transverseUnit, across, along]
  rwa [← he]

theorem aeTypical (s : Setup a b p) (ha : Aligned a b α) (hc : Counts a b α) :
    ∀ᵐ t ∂circleLaw, Typical a b α t := by
  have hl : ∀ᵐ t ∂circleLaw, ∀ i w, ¬ Touch a b α w (a i) t :=
    ae_all_iff.mpr fun i => aeNoTouch a b α ha (a i)
  have hr : ∀ᵐ t ∂circleLaw, ∀ i w, ¬ Touch a b α w (b i) t :=
    ae_all_iff.mpr fun i => aeNoTouch a b α ha (b i)
  have hn : ∀ᵐ t ∂circleLaw, ∀ i, along t (velocity (α i)) ≠ 0 :=
    ae_all_iff.mpr fun i => aeAlong (α i)
  filter_upwards [aeOrdinary a b p α s, aeScatter a b p α s ha hc, finiteCuts a b α hc,
    hl, hr, hn] with t ht hf hcut hu hv hw
  exact ⟨ht,hf,hcut,hu,hv,hw⟩

theorem arrivalBack (w : List (Fin m)) (t : Dir) :
    arrival α w (back t) = back (arrival α w t) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [arrival, arrival, ih, turnBack]

theorem fullBorel {P : Dir → Prop} (h : ∀ᵐ t ∂circleLaw, P t) :
    ∃ D : Set Dir, MeasurableSet D ∧ (∀ᵐ t ∂circleLaw, t ∈ D) ∧ ∀ t ∈ D, P t := by
  obtain ⟨D,hd,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨Dᶜ,hm.compl,?_,fun t ht => not_not.mp fun hn => ht (hd hn)⟩
  rw [ae_iff]
  simpa using hz

set_option maxHeartbeats 600000 in
theorem invariantFull (D : Set Dir) (hm : MeasurableSet D) (he : ∀ᵐ t ∂circleLaw, t ∈ D) :
    ∃ G : Set Dir, MeasurableSet G ∧ (∀ᵐ t ∂circleLaw, t ∈ G) ∧ G ⊆ D ∧
      (∀ t ∈ G, back t ∈ G) ∧ ∀ t ∈ G, ∀ i, turn (α i) t ∈ G := by
  let S := D ∩ back ⁻¹' D
  have hs : MeasurableSet S := hm.inter (hm.preimage backLaw.measurable)
  have hf : ∀ᵐ t ∂circleLaw, t ∈ S := he.and (backLaw.quasiMeasurePreserving.ae he)
  let G := ⋂ w, arrival α w ⁻¹' S
  have hG (t : Dir) : t ∈ G ↔ ∀ w, arrival α w t ∈ S := Set.mem_iInter
  refine ⟨G, MeasurableSet.iInter fun w => hs.preimage (arrivalLaw α w).measurable, ?_, ?_, ?_, ?_⟩
  · have h : ∀ᵐ t ∂circleLaw, ∀ w, arrival α w t ∈ S :=
      ae_all_iff.mpr fun w => (arrivalLaw α w).quasiMeasurePreserving.ae hf
    exact h.mono fun t ht => (hG t).mpr ht
  · intro t ht
    have h : t ∈ S := (hG t).mp ht []
    exact h.1
  · intro t ht
    apply (hG _).mpr
    intro w
    have h := (hG t).mp ht w
    rw [arrivalBack]
    exact ⟨h.2, by change back (back (arrival α w t)) ∈ D; rw [backBack]; exact h.1⟩
  · intro t ht i
    apply (hG _).mpr
    intro w
    have h := (hG t).mp ht (w ++ [i])
    rwa [arrivalAppend, arrival, arrival] at h

theorem chooseGood (s : Setup a b p) (ha : Aligned a b α) (hc : Counts a b α) :
    ∃ G, GoodAngles a b α G := by
  obtain ⟨D,hm,he,hd⟩ := fullBorel (aeTypical a b p α s ha hc)
  obtain ⟨G,hg,hf,hsub,hb,ht⟩ := invariantFull α D hm he
  exact ⟨G,hg,hf,fun t h => hd t (hsub h),hb,ht⟩

theorem bounceBounce (q : Plane) (c : Dir) (z : LineData) :
    bounce q c (bounce q c z) = z := by
  rcases z with ⟨t,d⟩
  simp only [bounce, turnTurn, Prod.mk.injEq, true_and]
  ring

theorem unbounceAt (ha : Aligned a b α) (i : Fin m) (t : Dir) (x : Plane)
    (hx : x ∈ segment ℝ (a i) (b i)) (z : LineData)
    (h : bounce (a i) (α i) z = (t, across t x)) :
    z = (turn (α i) t, across (turn (α i) t) x) := by
  rw [← bounceAt a b α ha i t x hx, ← h, bounceBounce]

theorem reverseLeg (x : Plane) (t : Dir) (d : ℝ) (h : clearLeg a b x t d) :
    clearLeg a b (launch x t d) (back t) d := by
  intro r hr hr'
  rw [launchBack]
  exact h _ (sub_pos.mpr hr') (by linarith)

theorem nearHit (s : Setup a b p) (i : Fin m) (x y : Plane) (t : Dir) (v : List (Fin m))
    (ht : transverse a b t) (hx : x ∈ segment ℝ (a i) (b i))
    (d : ℝ) (hd : 0 < d) (hf : clearLeg a b y t d) (he : launch y t d = x) :
    Outward a b α v y t ↔ ∃ u, v = i :: u ∧ x ∈ openSegment ℝ (a i) (b i) ∧
      Outward a b α u x (turn (α i) t) := by
  subst x
  constructor
  · intro ho
    cases v with
    | nil =>
      rw [Outward] at ho
      exact (ho.2 d hd i hx).elim
    | cons j v =>
      rw [Outward] at ho
      obtain ⟨_, r, hr, hg, hm, hw⟩ := ho
      have hc := openSegment_subset_segment _ _ _ hm
      rcases lt_trichotomy r d with h | rfl | h
      · exact (hf r hr h j hc).elim
      · have hij : i = j := by
          by_contra hn
          exact Set.disjoint_left.mp (s.apart i j hn) hx hc
        subst j
        exact ⟨v, rfl, hm, hw⟩
      · exact (hg d hd h i hx).elim
  · rintro ⟨u,rfl,hm,hu⟩
    rw [Outward]
    exact ⟨ht, d, hd, hf, hm, hu⟩

theorem fromEntry {L : ℝ} (hL : Encloses a b L) (i : Fin m) (x : Plane)
    (hx : x ∈ segment ℝ (a i) (b i)) (z : LineData) (hz : Through z x)
    (ho : Outward a b α [] x (back z.1)) :
    ∃ d, 0 < d ∧ clearLeg a b (entry L z.1 z.2) z.1 d ∧ launch (entry L z.1 z.2) z.1 d = x := by
  unfold Through at hz
  let d := along z.1 x - along z.1 (entry L z.1 z.2)
  have hd : 0 < d := by
    apply sub_pos.mpr
    rw [entryAlong]
    exact lt_of_not_ge fun h => beforeFree a b hL x z.1 h i hx
  have he : launch (entry L z.1 z.2) z.1 d = x :=
    launchAlong _ _ _ ((entryAcross L z.1 z.2).trans hz.symm)
  rw [Outward] at ho
  refine ⟨d, hd, ?_, he⟩
  intro r hr hr'
  have h := ho.2 (d-r) (sub_pos.mpr hr')
  rwa [← he, launchBack, sub_sub_cancel] at h

theorem pastJoin (s : Setup a b p) (ha : Aligned a b α) {L : ℝ} (hL : Encloses a b L)
    (z : LineData) (v w : List (Fin m)) (i : Fin m) (x : Plane) (t : Dir)
    (hx : x ∈ segment ℝ (a i) (b i)) (hz : travel a α w z = (t, across t x))
    (ho : Outward a b α w x (back t)) :
    z.2 ∈ strip a b α L z.1 v ↔
      ∃ u, v = w.reverse ++ (i :: u) ∧ x ∈ openSegment ℝ (a i) (b i) ∧
        Outward a b α u x (turn (α i) t) := by
  induction w generalizing i x t with
  | nil =>
    rw [travel] at hz
    subst z
    obtain ⟨d, hd, hf, he⟩ := fromEntry a b α hL i x hx (t, across t x) rfl ho
    have ht := backTransverse a b t (outwardTrans a b α [] _ _ ho)
    exact nearHit a b p α s i x _ t v ht hx d hd hf he
  | cons j w ih =>
    rw [Outward] at ho
    obtain ⟨ht, d, hd, hf, hm, hw⟩ := ho
    rw [turnBack] at hw
    have hj := openSegment_subset_segment _ _ _ hm
    rw [travel] at hz
    have htx : across t x = across t (launch x (back t) d) := by
      have h := acrossLaunch x (back t) d
      rw [acrossBack, acrossBack, neg_inj] at h
      exact h.symm
    rw [htx] at hz
    have hh := unbounceAt a b α ha j t _ hj _ hz
    rw [ih j _ _ hj hh hw, turnTurn]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    have hg := reverseLeg a b x (back t) d hf
    rw [backBack] at hg
    have he : launch (launch x (back t) d) t d = x := by
      have h := launchBack x (back t) d d
      rwa [backBack, sub_self, launchZero] at h
    have hu (u : List (Fin m)) := nearHit a b p α s i x _ t u (backTransverse a b t ht) hx d hd hg he
    constructor
    · rintro ⟨u, hv, _, h'⟩
      obtain ⟨k,rfl,hk,hk'⟩ := (hu u).mp h'
      exact ⟨k,hv,hk,hk'⟩
    · rintro ⟨u, hv, hu', h'⟩
      exact ⟨i :: u,hv,hm,(hu _).mpr ⟨u,rfl,hu',h'⟩⟩

theorem cutInterior (s : Setup a b p) (ha : Aligned a b α) {L : ℝ} (hL : Encloses a b L)
    (z : LineData) (v : List (Fin m)) (hv : z.2 ∈ strip a b α L z.1 v) (i : Fin m)
    (x : Plane) (hx : x ∈ segment ℝ (a i) (b i)) (hc : CutAt a b α x z) :
    x ∈ openSegment ℝ (a i) (b i) := by
  obtain ⟨w,hw,he⟩ := hc
  have hz : travel a α w z = (arrival α w z.1, across (arrival α w z.1) x) := by
    unfold Through at he
    rw [← travelAngle a α w z, he]
  obtain ⟨_,_,hi,_⟩ := (pastJoin a b p α s ha hL z v w i x _ hx hz hw).mp hv
  exact hi

theorem stripUncut (s : Setup a b p) (ha : Aligned a b α) {L : ℝ} (hL : Encloses a b L)
    (t : Dir) (r : ℝ) (v : List (Fin m)) (hv : r ∈ strip a b α L t v) :
    ¬ Cut a b α (t,r) := by
  rintro ⟨i,h | h⟩
  · exact s.length i (left_mem_openSegment_iff.mp
      (cutInterior a b p α s ha hL (t,r) v hv i _ (left_mem_segment _ _ _) h))
  · exact s.length i (right_mem_openSegment_iff.mp
      (cutInterior a b p α s ha hL (t,r) v hv i _ (right_mem_segment _ _ _) h))

theorem uncutIff (s : Setup a b p) (ha : Aligned a b α) {L : ℝ} (hL : Encloses a b L)
    (t : Dir) (ht : Typical a b α t) (r : ℝ) :
    ¬ Cut a b α (t,r) ↔ ∃ v, r ∈ strip a b α L t v := by
  constructor
  · intro hn
    obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp ht.finite.isClosed.isOpen_compl r hn
    obtain ⟨v,hv⟩ := commonStrip a b p α s ha hL t ht.ordinary ht.complete
      Metric.isOpen_ball ⟨r,Metric.mem_ball_self hd⟩ (convex_ball _ _).isPreconnected
      (fun _ hy => hs hy)
    exact ⟨v, hv (Metric.mem_ball_self hd)⟩
  · rintro ⟨v,hv⟩
    exact stripUncut a b p α s ha hL t r v hv

theorem incidentStrips (s : Setup a b p) (ha : Aligned a b α) {L : ℝ} (hL : Encloses a b L)
    (t : Dir) (ht : Typical a b α t) (r : ℝ) :
    ∃ d > 0, ∃ u v, Set.Ioo (r-d) r ⊆ strip a b α L t u ∧
      Set.Ioo r (r+d) ⊆ strip a b α L t v := by
  have h := ht.finite.sdiff (t := ({r} : Set ℝ))
  obtain ⟨d, hd, hs⟩ := Metric.isOpen_iff.mp h.isClosed.isOpen_compl r
    (fun hr => hr.2 rfl)
  have ha' (x : ℝ) (hx : |x-r| < d) (hne : x ≠ r) : ¬ Cut a b α (t,x) :=
    fun hc => hs (show x ∈ Metric.ball r d by rwa [Metric.mem_ball, Real.dist_eq]) ⟨hc,hne⟩
  obtain ⟨u,hu⟩ := commonStrip a b p α s ha hL t ht.ordinary ht.complete
    isOpen_Ioo (Set.nonempty_Ioo.mpr (show r-d < r by linarith)) isPreconnected_Ioo (by
      intro x hx
      exact ha' x (abs_lt.mpr (by constructor <;> linarith [hx.1, hx.2])) hx.2.ne)
  obtain ⟨v,hv⟩ := commonStrip a b p α s ha hL t ht.ordinary ht.complete
    isOpen_Ioo (Set.nonempty_Ioo.mpr (show r < r+d by linarith)) isPreconnected_Ioo (by
      intro x hx
      exact ha' x (abs_lt.mpr (by constructor <;> linarith [hx.1, hx.2])) hx.1.ne')
  exact ⟨d, hd, u, v, hu, hv⟩

structure Strips (G : Set Dir) (L : ℝ) : Prop where
  angles : GoodAngles a b α G
  positive : 0 < L
  covers : Encloses a b L
  clear : ∀ t ∈ G, ∀ r, ¬ Cut a b α (t,r) ↔ ∃ v, r ∈ strip a b α L t v
  uniform : ∀ t ∈ G, ∀ S : Set ℝ, IsOpen S → S.Nonempty → IsPreconnected S →
    (∀ r ∈ S, ¬ Cut a b α (t,r)) → ∃ w, S ⊆ strip a b α L t w
  ends : ∀ t ∈ G, ∀ r, ∃ d > 0, ∃ u v,
    Set.Ioo (r-d) r ⊆ strip a b α L t u ∧ Set.Ioo r (r+d) ⊆ strip a b α L t v

theorem decompose (s : Setup a b p) (ha : Aligned a b α) (hc : Counts a b α) :
    ∃ G L, Strips a b α G L := by
  obtain ⟨L,hl,hL⟩ := enclose a b
  obtain ⟨G,hG⟩ := chooseGood a b p α s ha hc
  refine ⟨G,L,hG,hl,hL,?_,?_,?_⟩
  · exact fun t ht => uncutIff a b p α s ha hL t (hG.nice t ht)
  · intro t ht S
    exact commonStrip a b p α s ha hL t (hG.nice t ht).ordinary (hG.nice t ht).complete
  · exact fun t ht => incidentStrips a b p α s ha hL t (hG.nice t ht)

theorem labelBudget {W : Type*} [Countable W] (D : W → Set Dir)
    (hm : ∀ w, MeasurableSet (D w)) (h : ∑' w, circleLaw (D w) ≠ ∞) :
    ∃ B : Dir → ℝ, Integrable B circleLaw ∧
      ∀ᵐ t ∂circleLaw, {w | t ∈ D w}.Finite ∧ B t = ({w | t ∈ D w}.ncard : ℝ) := by
  classical
  let F : W → Dir → ℝ≥0∞ := fun w => (D w).indicator 1
  have hf (w : W) : Measurable (F w) := measurable_one.indicator (hm w)
  have hi : (∫⁻ t, ∑' w, F w t ∂circleLaw) ≠ ∞ := by
    rw [lintegral_tsum (fun w => (hf w).aemeasurable)]
    simpa only [F, lintegral_indicator_one (hm _)] using h
  refine ⟨_, integrable_toReal_of_lintegral_ne_top (Measurable.tsum hf).aemeasurable hi, ?_⟩
  filter_upwards [ae_finite_setOfPred_mem h] with t ht
  refine ⟨ht, ?_⟩
  change (∑' w, F w t).toReal = _
  have he : (∑' w, F w t) = ∑ _w ∈ ht.toFinset, (1 : ℝ≥0∞) := by
    have hn (w : W) (hw : w ∉ ht.toFinset) : F w t = 0 :=
      Set.indicator_of_notMem (show t ∉ D w from fun h' => hw (ht.mem_toFinset.mpr h')) _
    rw [tsum_eq_sum hn]
    apply Finset.sum_congr rfl
    intro w hw
    exact Set.indicator_of_mem (show t ∈ D w from ht.mem_toFinset.mp hw) _
  rw [he, Set.ncard_eq_toFinset_card _ ht]
  simp

theorem tipBudget (hc : Counts a b α) (i : Fin m) (x : Plane)
    (hx : x ∈ segment ℝ (a i) (b i)) :
    ∃ B : Dir → ℝ, Integrable B circleLaw ∧
      ∀ᵐ t ∂circleLaw, ({r : ℝ | CutAt a b α x (t,r)}.ncard : ℝ) ≤ B t := by
  classical
  obtain ⟨B,hB,h⟩ := labelBudget (tipVisits a b α x)
    (fun w => (hc.tipOpen i x hx w).measurableSet) (hc.tipSum x)
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with t ht
  rw [ht.2]
  apply Nat.cast_le.mpr
  let S := {r : ℝ | CutAt a b α x (t,r)}
  have H : ∀ r ∈ S, ∃ w, t ∈ tipVisits a b α x w ∧ Through (travel a α w (t,r)) x :=
    fun _ hr => hr
  choose! f hf using H
  refine Set.ncard_le_ncard_of_injOn f (fun r hr => (hf r hr).1) ?_ ht.1
  intro r hr d hd he
  have h' := (hf r hr).2
  rw [he] at h'
  exact throughUnique a α (f d) t x h' (hf d hd).2

theorem cutBudget (hc : Counts a b α) :
    ∃ B : Dir → ℝ, Integrable B circleLaw ∧
      ∀ᵐ t ∂circleLaw, ({r : ℝ | Cut a b α (t,r)}.ncard : ℝ) ≤ B t := by
  classical
  choose A hA ha using fun i => tipBudget a b α hc i _ (left_mem_segment _ _ _)
  choose B hB hb using fun i => tipBudget a b α hc i _ (right_mem_segment _ _ _)
  refine ⟨fun t => ∑ i, (A i t + B i t), integrable_finsetSum _ (fun i _ => (hA i).add (hB i)), ?_⟩
  filter_upwards [ae_all_iff.mpr ha, ae_all_iff.mpr hb] with t ht hu
  let X := fun i => {r : ℝ | CutAt a b α (a i) (t,r)}
  let Y := fun i => {r : ℝ | CutAt a b α (b i) (t,r)}
  have he : {r : ℝ | Cut a b α (t,r)} = ⋃ i ∈ Finset.univ, (X i ∪ Y i) := by
    ext r
    simp [Cut, X, Y]
  rw [he]
  apply le_trans (Nat.cast_le.mpr (Finset.set_ncard_biUnion_le _ _))
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (Nat.cast_le.mpr (Set.ncard_union_le (X i) (Y i)))
  rw [Nat.cast_add]
  exact add_le_add (ht i) (hu i)

theorem travelAppend (w u : List (Fin m)) (z : LineData) :
    travel a α (w ++ u) z = travel a α w (travel a α u z) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.cons_append, travel, ih, travel]

theorem travelUndo (w : List (Fin m)) (z : LineData) :
    travel a α w.reverse (travel a α w z) = z := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, travelAppend, travel, travel, travel, bounceBounce, ih]

theorem travelRedo (w : List (Fin m)) (z : LineData) :
    travel a α w (travel a α w.reverse z) = z := by
  simpa only [List.reverse_reverse] using travelUndo a α w.reverse z

def tipOffset (x : Plane) (w : List (Fin m)) (t : Dir) : ℝ :=
  (travel a α w.reverse (arrival α w t, across (arrival α w t) x)).2

theorem throughOffset (x : Plane) (w : List (Fin m)) (t : Dir) (r : ℝ) :
    Through (travel a α w (t,r)) x ↔ r = tipOffset a α x w t := by
  have he : travel a α w.reverse (arrival α w t, across (arrival α w t) x) =
      (t, tipOffset a α x w t) := by
    apply Prod.ext
    · rw [travelAngle]
      have h := congrArg Prod.fst (travelUndo a α w (t,r))
      rw [travelAngle, travelAngle] at h
      exact h
    · rfl
  constructor
  · intro h
    have hz : travel a α w (t,r) = (arrival α w t, across (arrival α w t) x) := by
      unfold Through at h
      rw [← travelAngle a α w (t,r), h]
    rw [← hz, travelUndo] at he
    exact congrArg Prod.snd he
  · intro h
    rw [h, ← he, travelRedo]
    rfl

theorem tipOffsetCont (x : Plane) (w : List (Fin m)) : Continuous (tipOffset a α x w) := by
  have hc : Continuous (fun t => across t x) := by unfold across velocity; fun_prop
  exact ((travelCont a α w.reverse).comp
    ((arrivalCont α w).prodMk (hc.comp (arrivalCont α w)))).snd

theorem goodArrival {G : Set Dir} (hg : GoodAngles a b α G) (w : List (Fin m))
    (t : Dir) (ht : t ∈ G) : arrival α w t ∈ G := by
  induction w with
  | nil => exact ht
  | cons i w ih => exact hg.refl _ ih i

def fromPast (w : List (Fin m)) (t : Dir) (x : Plane) : LineData :=
  travel a α w.reverse (t, across t x)

theorem pastAngle (w : List (Fin m)) (t : Dir) (x : Plane) :
    (fromPast a α w t x).1 = arrival α w.reverse t := travelAngle a α _ _

theorem pastDistance (w : List (Fin m)) (t : Dir) (x y : Plane) :
    |(fromPast a α w t x).2 - (fromPast a α w t y).2| = |across t x - across t y| :=
  travelWidth a α w.reverse t _ _

theorem nearPast {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    (w : List (Fin m)) (t : Dir) (ht : t ∈ G) {Y : Type*} {l : Filter Y} [l.NeBot]
    {X : Y → Plane} {x : Plane} (hx : Tendsto X l (𝓝 x))
    (hn : ∀ᶠ y in l, across t (X y) ≠ across t x) :
    ∃ v, ∃ᶠ y in l, (fromPast a α w t (X y)).2 ∈
      strip a b α L (fromPast a α w t (X y)).1 v := by
  let c := arrival α w.reverse t
  let r := (fromPast a α w t x).2
  let f := fun y => (fromPast a α w t (X y)).2
  obtain ⟨d,hd,u,v,hu,hv⟩ := hs.ends c (goodArrival a b α hs.angles _ _ ht) r
  have hl := (acrossLim (tendsto_const_nhds (x := t)) hx).eventually (Metric.ball_mem_nhds _ hd)
  have he : ∀ᶠ y in l, f y ∈ strip a b α L c u ∨ f y ∈ strip a b α L c v := by
    filter_upwards [hl,hn] with y hy h'
    have h₁ : |f y - r| < d := by
      rw [Real.dist_eq] at hy
      exact (pastDistance a α w t (X y) x).trans_lt hy
    have h₂ : f y ≠ r := by
      intro h
      have h₃ : |f y - r| = |across t (X y) - across t x| := pastDistance a α w t (X y) x
      rw [h, sub_self, abs_zero] at h₃
      exact h' (sub_eq_zero.mp (abs_eq_zero.mp h₃.symm))
    rcases lt_or_gt_of_ne h₂ with h | h
    · exact Or.inl (hu ⟨by linarith [(abs_lt.mp h₁).1],h⟩)
    · exact Or.inr (hv ⟨h,by linarith [(abs_lt.mp h₁).2]⟩)
  simp only [pastAngle]
  rcases frequently_or_distrib.mp he.frequently with h | h
  · exact ⟨u,h⟩
  · exact ⟨v,h⟩

theorem reflectAtTip (s : Setup a b p) (ha : Aligned a b α) {G : Set Dir} {L : ℝ}
    (hs : Strips a b α G L) (i : Fin m) (x : Plane) (hx : x ∈ segment ℝ (a i) (b i))
    (hn : x ∉ openSegment ℝ (a i) (b i)) (w : List (Fin m)) (t : Dir) (ht : t ∈ G)
    (ho : Outward a b α w x (back t)) :
    ∃ u, Outward a b α u x (turn (α i) t) := by
  let l := 𝓝[openSegment ℝ (a i) (b i)] x
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (segment_subset_closure_openSegment hx)
  have hm : ∀ᶠ y in l, y ∈ openSegment ℝ (a i) (b i) := self_mem_nhdsWithin
  have H : Tendsto (fun y => y) l (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he := anchorNear a b p s i hx (hm.mono fun _ hy => openSegment_subset_segment _ _ _ hy)
  have hb := stableOutward a b p α s w H tendsto_const_nhds he ho
  have htr : transverse a b t := (hs.angles.nice t ht).ordinary []
  have hne : ∀ᶠ y in l, across t y ≠ across t x := by
    filter_upwards [hm] with y hy
    intro h
    have h' := pointEq a b i t y htr (openSegment_subset_segment _ _ _ hy)
    rw [h, pointEq a b i t x htr hx] at h'
    exact hn (h'.symm ▸ hy)
  obtain ⟨v,hv⟩ := nearPast a b α hs w t ht H hne
  have hf : ∃ᶠ y in l, ∃ u, v = w.reverse ++ (i :: u) ∧
      Outward a b α u y (turn (α i) t) := by
    refine (hv.and_eventually (hm.and hb)).mono fun y hy => ?_
    have hz := travelRedo a α w (t, across t y)
    obtain ⟨u,hu,_,hu'⟩ := (pastJoin a b p α s ha hs.covers (fromPast a α w t y) v w i y t
      (openSegment_subset_segment _ _ _ hy.2.1) hz hy.2.2).mp hy.1
    exact ⟨u, hu, hu'⟩
  obtain ⟨_,u,hu,_⟩ := hf.exists
  have hc := hs.angles.nice _ (hs.angles.refl t ht i)
  refine ⟨u, limitOutward a b p α s u H tendsto_const_nhds he hc.ordinary ?_ ?_⟩
  · by_cases h : a i = x
    · rw [← h]; exact hc.left i
    have h' : b i = x := by
      by_contra h'
      exact hn (mem_openSegment_of_ne_left_right h h' hx)
    rw [← h']
    exact hc.right i
  · refine hf.mono fun y hy => ?_
    obtain ⟨u',hu',ho'⟩ := hy
    have heq := (List.cons.inj (List.append_cancel_left (hu.symm.trans hu'))).2
    rwa [heq]

theorem launchAdd (x : Plane) (t : Dir) (d r : ℝ) :
    launch (launch x t d) t r = launch x t (d+r) := by
  simp only [launch, add_smul, add_assoc]

theorem shiftLeg (w : List (Fin m)) (x : Plane) (t : Dir) (d : ℝ)
    (hd : 0 < d) (hf : clearLeg a b x t d) (hx : launch x t d ∈ free a b) :
    Outward a b α w x t ↔ Outward a b α w (launch x t d) t := by
  have step (r : ℝ) (hr : 0 < r) (h : d < r → launch (launch x t d) t (r-d) ∈ free a b) :
      launch x t r ∈ free a b := by
    rcases lt_trichotomy r d with hl | rfl | hl
    · exact hf _ hr hl
    · exact hx
    · simpa only [launchAdd, show d+(r-d) = r by ring] using h hl
  cases w with
  | nil =>
    simp only [Outward]
    constructor
    · rintro ⟨ht,h⟩
      refine ⟨ht,fun r hr => ?_⟩
      rw [launchAdd]
      exact h _ (by linarith)
    · rintro ⟨ht,h⟩
      exact ⟨ht, fun r hr => step r hr fun hl => h _ (sub_pos.mpr hl)⟩
  | cons i w =>
    constructor
    · intro h
      rw [Outward] at h
      obtain ⟨ht,r,hr,hg,hm,ho⟩ := h
      have hl : d < r := by
        by_contra hn
        have hy : launch x t r ∈ free a b :=
          step r hr fun h' => (hn h').elim
        exact hy i (openSegment_subset_segment _ _ _ hm)
      rw [Outward]
      refine ⟨ht,r-d,sub_pos.mpr hl,?_,?_⟩
      · intro u hu hu'
        rw [launchAdd]
        exact hg _ (by linarith) (by linarith)
      · rw [launchAdd, show d+(r-d) = r by ring]
        exact ⟨hm,ho⟩
    · intro h
      rw [Outward] at h
      obtain ⟨ht,r,hr,hg,hm,ho⟩ := h
      rw [launchAdd] at hm ho
      rw [Outward]
      refine ⟨ht,d+r,add_pos hd hr,?_,hm,ho⟩
      intro u hu hu'
      exact step u hu fun hl => hg _ (sub_pos.mpr hl) (by linarith)

theorem pastFree (s : Setup a b p) (ha : Aligned a b α) {L : ℝ} (hL : Encloses a b L)
    (z : LineData) (v w : List (Fin m)) (x : Plane) (t : Dir)
    (hx : x ∈ free a b) (hl : -L < along t x)
    (hz : travel a α w z = (t, across t x)) (ho : Outward a b α w x (back t)) :
    z.2 ∈ strip a b α L z.1 v ↔ ∃ u, v = w.reverse ++ u ∧ Outward a b α u x t := by
  cases w with
  | nil =>
    rw [travel] at hz
    subst z
    let y := entry L t (across t x)
    let d := along t x - along t y
    have hd : 0 < d := sub_pos.mpr (by unfold y; rwa [entryAlong])
    have he : launch y t d = x := launchAlong _ _ _ (entryAcross L t _)
    rw [Outward] at ho
    have hf : clearLeg a b y t d := by
      intro r hr hr'
      have h := ho.2 (d-r) (sub_pos.mpr hr')
      rwa [← he, launchBack, sub_sub_cancel] at h
    have hu := shiftLeg a b α v y t d hd hf (by rwa [he])
    rw [he] at hu
    change Outward a b α v y t ↔ ∃ u, v = [] ++ u ∧ Outward a b α u x t
    simpa using hu
  | cons j w =>
    rw [Outward] at ho
    obtain ⟨_,d,hd,hf,hm,hw⟩ := ho
    rw [turnBack] at hw
    have hj := openSegment_subset_segment _ _ _ hm
    rw [travel] at hz
    have htx : across t x = across t (launch x (back t) d) := by
      have h := acrossLaunch x (back t) d
      rw [acrossBack, acrossBack, neg_inj] at h
      exact h.symm
    rw [htx] at hz
    have hh := unbounceAt a b α ha j t _ hj _ hz
    rw [pastJoin a b p α s ha hL z v w j _ _ hj hh hw, turnTurn]
    have hg := reverseLeg a b x (back t) d hf
    rw [backBack] at hg
    have he : launch (launch x (back t) d) t d = x := by
      have h := launchBack x (back t) d d
      rwa [backBack, sub_self, launchZero] at h
    have hu (u : List (Fin m)) : Outward a b α u (launch x (back t) d) t ↔ Outward a b α u x t := by
      have h := shiftLeg a b α u _ _ _ hd hg (by rwa [he])
      rwa [he] at h
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      hu, hm, true_and]

theorem tipApproach (i : Fin m) (x : Plane) (hx : x ∈ segment ℝ (a i) (b i))
    (hn : x ∉ openSegment ℝ (a i) (b i)) :
    ∃ u : ℝ → ℝ, Tendsto (fun r => a i + u r • (b i - a i)) (𝓝[>] 0) (𝓝 x) ∧
      ∀ r, 0 < r → u r ∉ Set.Icc (0 : ℝ) 1 := by
  by_cases h : a i = x
  · subst x
    refine ⟨fun r => -r, ?_, fun r hr h' => by have h₁ : 0 ≤ -r := h'.1; linarith⟩
    have hc : Continuous (fun r : ℝ => a i + (-r) • (b i - a i)) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have h' : b i = x := by
    by_contra h'
    exact hn (mem_openSegment_of_ne_left_right h h' hx)
  subst x
  refine ⟨fun r => 1+r, ?_, fun r hr h' => by have h₁ : 1+r ≤ 1 := h'.2; linarith⟩
  have hc : Continuous (fun r : ℝ => a i + (1+r) • (b i - a i)) := by fun_prop
  have he : a i + (1+(0 : ℝ)) • (b i - a i) = b i := by rw [add_zero,one_smul]; abel
  have ht := (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  change Tendsto (fun r : ℝ => a i + (1+r) • (b i - a i)) (𝓝[>] 0) (𝓝 (a i + (1+(0 : ℝ)) • (b i - a i))) at ht
  rwa [he] at ht

theorem tipBeyond (s : Setup a b p) (i : Fin m) (x : Plane)
    (hx : x ∈ segment ℝ (a i) (b i)) (hn : x ∉ openSegment ℝ (a i) (b i))
    (t : Dir) (ht : transverse a b t) :
    ∃ X : ℝ → Plane, Tendsto X (𝓝[>] 0) (𝓝 x) ∧
      (∀ j, x ∈ segment ℝ (a j) (b j) → ∀ᶠ y in 𝓝[>] 0, OnLine a b j (X y)) ∧
      ∀ᶠ y in 𝓝[>] 0, X y ∈ free a b ∧ across t (X y) ≠ across t x := by
  obtain ⟨u,hu,hout⟩ := tipApproach a b i x hx hn
  let X := fun y => a i + u y • (b i - a i)
  have ha (j : Fin m) (hj : x ∈ segment ℝ (a j) (b j)) : i = j := by
    by_contra he
    exact Set.disjoint_left.mp (s.apart i j he) hx hj
  refine ⟨X,hu,?_,?_⟩
  · intro j hj
    rw [← ha j hj]
    exact Eventually.of_forall fun y => ⟨u y,rfl⟩
  have hf : ∀ᶠ y in 𝓝[>] (0 : ℝ), X y ∈ free a b := by
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · subst j
      filter_upwards [self_mem_nhdsWithin] with y hy
      intro hm
      rw [segment_eq_image' ℝ] at hm
      obtain ⟨r,hr,hr'⟩ := hm
      have h₁ := ratioEq a b i t r ht
      change a i + r • (b i - a i) = a i + u y • (b i - a i) at hr'
      rw [hr'] at h₁
      rw [ratioEq a b i t (u y) ht] at h₁
      exact hout y hy (by rwa [h₁])
    · exact hu.eventually ((closedPiece _ _).isOpen_compl.mem_nhds (fun hj => he (ha j hj)))
  filter_upwards [hf] with y hy
  refine ⟨hy, fun he => ?_⟩
  have hv := onLinePoint a b i t (X y) ht ⟨u y,rfl⟩
  rw [he, pointEq a b i t x ht hx] at hv
  exact hy i (hv ▸ hx)

theorem passAtTip (s : Setup a b p) (ha : Aligned a b α) {G : Set Dir} {L : ℝ}
    (hs : Strips a b α G L) (i : Fin m) (x : Plane) (hx : x ∈ segment ℝ (a i) (b i))
    (hn : x ∉ openSegment ℝ (a i) (b i)) (w : List (Fin m)) (t : Dir) (ht : t ∈ G)
    (ho : Outward a b α w x (back t)) :
    ∃ u, Outward a b α u x t := by
  have hc := hs.angles.nice t ht
  obtain ⟨X,hX,he,hv⟩ := tipBeyond a b p s i x hx hn t (hc.ordinary [])
  have hb := stableOutward a b p α s w hX tendsto_const_nhds he ho
  have h₀ : -L < along t x := lt_of_not_ge fun h => beforeFree a b hs.covers x t h i hx
  have hl := (alongLim (tendsto_const_nhds (x := t)) hX).eventually_const_lt h₀
  obtain ⟨v,hv'⟩ := nearPast a b α hs w t ht hX (hv.mono fun _ h => h.2)
  have hf : ∃ᶠ y in 𝓝[>] (0 : ℝ), ∃ u, v = w.reverse ++ u ∧ Outward a b α u (X y) t := by
    refine (hv'.and_eventually (hv.and (hl.and hb))).mono fun y h => ?_
    exact (pastFree a b p α s ha hs.covers (fromPast a α w t (X y)) v w (X y) t
      h.2.1.1 h.2.2.1 (travelRedo a α w _) h.2.2.2).mp h.1
  obtain ⟨_,u,hu,_⟩ := hf.exists
  refine ⟨u, limitOutward a b p α s u hX tendsto_const_nhds he hc.ordinary ?_ ?_⟩
  · by_cases h : a i = x
    · rw [← h]; exact hc.left i
    have h' : b i = x := by
      by_contra h'
      exact hn (mem_openSegment_of_ne_left_right h h' hx)
    rw [← h']
    exact hc.right i
  · refine hf.mono fun y hy => ?_
    obtain ⟨u',hu',ho'⟩ := hy
    rwa [List.append_cancel_left (hu.symm.trans hu')]

theorem allArms (s : Setup a b p) (ha : Aligned a b α) {G : Set Dir} {L : ℝ}
    (hs : Strips a b α G L) (i : Fin m) (x : Plane) (hx : x ∈ segment ℝ (a i) (b i))
    (hn : x ∉ openSegment ℝ (a i) (b i)) (w : List (Fin m)) (t : Dir) (ht : t ∈ G)
    (ho : Outward a b α w x (back t)) :
    (∃ u, Outward a b α u x t) ∧ (∃ v, Outward a b α v x (turn (α i) t)) ∧
      ∃ k, Outward a b α k x (back (turn (α i) t)) := by
  obtain ⟨u,hu⟩ := passAtTip a b p α s ha hs i x hx hn w t ht ho
  refine ⟨⟨u,hu⟩, reflectAtTip a b p α s ha hs i x hx hn w t ht ho, ?_⟩
  rw [← turnBack]
  exact reflectAtTip a b p α s ha hs i x hx hn u (back t) (hs.angles.rev t ht)
    (by rwa [backBack])

def reverseLine (z : LineData) : LineData := (back z.1, -z.2)

def returnLine (v : List (Fin m)) (z : LineData) : LineData :=
  reverseLine (travel a α v.reverse z)

def CloseCut (r : ℝ) (z : LineData) : Prop :=
  ∃ d, Cut a b α (z.1,d) ∧ d ≠ z.2 ∧ |d - z.2| ≤ r

structure Marking (G : Set Dir) (L : ℝ) (M : ℕ → LineData → Prop) : Prop where
  borel : ∀ n, Measurable (M n)
  cut : ∀ n z, M n z → Cut a b α z
  short : ∀ n z, Cut a b α z → CloseCut a b α (scale n) z → M n z
  vanish : ∀ᵐ t ∂circleLaw, ∀ᶠ n in atTop, ∀ d, ¬ M n (t,d)
  paired : ∀ n z, z.1 ∈ G → ∀ v, z.2 ∈ closure (strip a b α L z.1 v) →
    M n z → M n (returnLine a α v z)

theorem reverseReverse (z : LineData) : reverseLine (reverseLine z) = z := by
  simp [reverseLine, backBack]

theorem reverseTravel (v : List (Fin m)) (z : LineData) :
    reverseLine (travel a α v z) = travel a α v (reverseLine z) := by
  induction v with
  | nil => rfl
  | cons i w ih =>
    rw [travel, travel, ← ih]
    simp only [reverseLine, bounce, turnBack, acrossBack, Prod.mk.injEq, true_and]
    ring

theorem returnReturn (v : List (Fin m)) (z : LineData) :
    returnLine a α v.reverse (returnLine a α v z) = z := by
  rw [returnLine, returnLine, List.reverse_reverse, ← reverseTravel, travelRedo, reverseReverse]

theorem reversePoint (x : Plane) (t : Dir) :
    reverseLine (t, across t x) = (back t, across (back t) x) := by
  rw [acrossBack]; rfl

theorem returnSplit (v w : List (Fin m)) (z : LineData) (x : Plane) (t : Dir)
    (h : travel a α w z = (t, across t x)) :
    returnLine a α (w.reverse ++ v) z = fromPast a α v (back t) x := by
  rw [returnLine, List.reverse_append, List.reverse_reverse, travelAppend, h, reverseTravel,
    reversePoint, fromPast]

theorem returnSplitHit (ha : Aligned a b α) (i : Fin m) (v w : List (Fin m))
    (z : LineData) (x : Plane) (t : Dir) (hx : x ∈ segment ℝ (a i) (b i))
    (h : travel a α w z = (t, across t x)) :
    returnLine a α (w.reverse ++ (i :: v)) z =
      fromPast a α v (back (turn (α i) t)) x := by
  rw [returnSplit a α _ _ _ _ _ h, fromPast, List.reverse_cons, travelAppend, travel,
    travel, bounceAt a b α ha i _ _ hx, turnBack, fromPast]

theorem entryBackward {L : ℝ} (hL : Encloses a b L) (t : Dir)
    (ht : transverse a b t) (r : ℝ) : Outward a b α [] (entry L t r) (back t) := by
  rw [Outward]
  refine ⟨transBack a b t ht, ?_⟩
  intro d hd
  apply beforeFree a b hL _ t
  have he : launch (entry L t r) (back t) d = launch (entry L t r) t (-d) := by
    rw [launch, launch, backVelocity, smul_neg, neg_smul]
  rw [he, alongLaunch, entryAlong]
  linarith

theorem stripReturn (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    (z : LineData) (v : List (Fin m)) (hv : z.2 ∈ strip a b α L z.1 v) :
    (returnLine a α v z).2 ∈ strip a b α L (returnLine a α v z).1 v.reverse := by
  rcases z with ⟨t,r⟩
  change Outward a b α v (entry L t r) t at hv
  have ht := outwardTrans a b α v _ _ hv
  have hb := entryBackward a b α hs.covers _ ht r
  cases v with
  | nil =>
    have hl : -L < along (back t) (entry L t r) := by
      have he : along (back t) (entry L t r) = -along t (entry L t r) := by
        rw [alongInner, backVelocity, inner_neg_left, alongInner]
      rw [he, entryAlong]
      linarith [hs.positive]
    change -r ∈ strip a b α L (back t) []
    exact (pastFree a b p α s ha hs.covers (back t,-r) [] [] _ _ (entryFree a b hs.covers t r)
      hl (by rw [travel, acrossBack, entryAcross]) (by rwa [backBack])).mpr ⟨[],rfl,hb⟩
  | cons i u =>
    rw [Outward] at hv
    obtain ⟨_,d,hd,hf,hm,hu⟩ := hv
    let x := launch (entry L t r) t d
    have hx : x ∈ segment ℝ (a i) (b i) := openSegment_subset_segment _ _ _ hm
    have hz : travel a α [] (t,r) = (t, across t x) := by
      rw [travel, show across t x = r by unfold x; rw [acrossLaunch, entryAcross]]
    have he : returnLine a α (i :: u) (t,r) = fromPast a α u (back (turn (α i) t)) x :=
      returnSplitHit a b α ha i u [] _ _ _ hx hz
    have hb' := (entryFollow a b α hs.covers t ht r).2 d hd hf
    rw [he, List.reverse_cons]
    apply (pastJoin a b p α s ha hs.covers _ _ u i x (back (turn (α i) t)) hx
      (travelRedo a α u _) (by rwa [backBack])).mpr
    exact ⟨[],rfl,hm,by rw [turnBack, turnTurn]; exact hb'⟩

abbrev TipIndex (m : ℕ) := Fin m × Bool

def tip (j : TipIndex m) := if j.2 then b j.1 else a j.1

theorem tipClosed (j : TipIndex m) : tip a b j ∈ segment ℝ (a j.1) (b j.1) := by
  unfold tip
  split
  · exact right_mem_segment _ _ _
  · exact left_mem_segment _ _ _

theorem tipEnd (s : Setup a b p) (j : TipIndex m) :
    tip a b j ∉ openSegment ℝ (a j.1) (b j.1) := by
  unfold tip
  split
  · exact fun h => s.length _ (right_mem_openSegment_iff.mp h)
  · exact fun h => s.length _ (left_mem_openSegment_iff.mp h)

theorem cutLabels (z : LineData) : Cut a b α z ↔
    ∃ j : TipIndex m, ∃ w, z.1 ∈ tipVisits a b α (tip a b j) w ∧
      z.2 = tipOffset a α (tip a b j) w z.1 := by
  rcases z with ⟨t,r⟩
  simp only [Cut, CutAt, throughOffset]
  constructor
  · rintro ⟨i,h|h⟩
    · exact ⟨(i,false),h⟩
    · exact ⟨(i,true),h⟩
  · rintro ⟨⟨i,_|_⟩,h⟩
    · exact ⟨i,Or.inl h⟩
    · exact ⟨i,Or.inr h⟩

theorem closeLabels (r : ℝ) (z : LineData) : CloseCut a b α r z ↔
    ∃ j : TipIndex m, ∃ w, z.1 ∈ tipVisits a b α (tip a b j) w ∧
      tipOffset a α (tip a b j) w z.1 ≠ z.2 ∧
      |tipOffset a α (tip a b j) w z.1 - z.2| ≤ r := by
  constructor
  · rintro ⟨d,h,hn,hl⟩
    obtain ⟨j,w,hw,he⟩ := (cutLabels a b α _).mp h
    exact ⟨j,w,hw,he ▸ hn,he ▸ hl⟩
  · rintro ⟨j,w,hw,hn,hl⟩
    exact ⟨tipOffset a α (tip a b j) w z.1,(cutLabels a b α _).mpr ⟨j,w,hw,rfl⟩,hn,hl⟩

def armTest (r : ℝ) (x : Plane) (t : Dir) : Prop :=
  ∃ w, t ∈ tipSet a b α x w ∧ CloseCut a b α r (fromPast a α w t x)

def tipTest (r : ℝ) (j : TipIndex m) (t : Dir) : Prop :=
  armTest a b α r (tip a b j) t ∨ armTest a b α r (tip a b j) (back t) ∨
    armTest a b α r (tip a b j) (turn (α j.1) t) ∨
    armTest a b α r (tip a b j) (back (turn (α j.1) t))

def marked (n : ℕ) (z : LineData) : Prop :=
  ∃ j : TipIndex m, ∃ w, z.1 ∈ tipVisits a b α (tip a b j) w ∧
    z.2 = tipOffset a α (tip a b j) w z.1 ∧ tipTest a b α (scale n) j (arrival α w z.1)

theorem testBack (r : ℝ) (j : TipIndex m) (t : Dir) :
    tipTest a b α r j (back t) ↔ tipTest a b α r j t := by
  simp only [tipTest, backBack, turnBack]
  tauto

theorem testTurn (r : ℝ) (j : TipIndex m) (t : Dir) :
    tipTest a b α r j (turn (α j.1) t) ↔ tipTest a b α r j t := by
  simp only [tipTest, turnTurn]
  tauto

theorem markedCut (n : ℕ) (z : LineData) (h : marked a b α n z) : Cut a b α z := by
  obtain ⟨j,w,hw,he,_⟩ := h
  exact (cutLabels a b α z).mpr ⟨j,w,hw,he⟩

theorem markShort (n : ℕ) (z : LineData) (h : Cut a b α z) (hd : CloseCut a b α (scale n) z) :
    marked a b α n z := by
  obtain ⟨j,w,hw,he⟩ := (cutLabels a b α z).mp h
  refine ⟨j,w,hw,he,Or.inl ⟨w,hw,?_⟩⟩
  have hz : fromPast a α w (arrival α w z.1) (tip a b j) = z := by
    apply Prod.ext
    · rw [pastAngle, ← travelAngle a α w z, ← travelAngle a α w.reverse (travel a α w z),
        travelUndo]
    · exact he.symm
  rwa [hz]

theorem markPast (n : ℕ) (j : TipIndex m) (w : List (Fin m)) (t : Dir)
    (ho : Outward a b α w (tip a b j) (back t)) (h : tipTest a b α (scale n) j t) :
    marked a b α n (fromPast a α w t (tip a b j)) := by
  have he : arrival α w (fromPast a α w t (tip a b j)).1 = t := by
    rw [← travelAngle, fromPast, travelRedo]
  refine ⟨j,w,?_,?_,by rwa [he]⟩
  · unfold tipVisits
    rw [Set.mem_preimage, he]
    exact ho
  · rw [tipOffset,he]
    rfl

theorem labelMeas (s : Setup a b p) (x : Plane) (w : List (Fin m)) :
    Measurable fun t => t ∈ tipVisits a b α x w :=
  measurableSet_setOfPred.mp ((openTipSet a b p α s x w).preimage (arrivalCont α w)).measurableSet

theorem closeMeas (s : Setup a b p) (r : ℝ) : Measurable (CloseCut a b α r) := by
  change Measurable fun z => CloseCut a b α r z
  simp_rw [closeLabels]
  apply Measurable.exists
  intro j
  apply Measurable.exists
  intro w
  have h := (tipOffsetCont a α (tip a b j) w).measurable.comp
    (measurable_fst : Measurable (@Prod.fst Dir ℝ))
  exact ((labelMeas a b p α s _ w).comp measurable_fst).and
    (((h.eq measurable_snd).not).and
      ((continuous_abs.measurable.comp (h.sub measurable_snd)).le' measurable_const))

theorem pastCont (w : List (Fin m)) :
    Continuous fun y : Plane × Dir => fromPast a α w y.2 y.1 := by
  unfold fromPast
  apply (travelCont a α _).comp
  unfold across velocity
  fun_prop

theorem armMeas (s : Setup a b p) (r : ℝ) (x : Plane) : Measurable (armTest a b α r x) := by
  unfold armTest
  apply Measurable.exists
  intro w
  exact (measurableSet_setOfPred.mp (openTipSet a b p α s x w).measurableSet).and
    ((closeMeas a b p α s r).comp ((pastCont a α w).measurable.comp
      (measurable_const.prodMk measurable_id)))

theorem testMeas (s : Setup a b p) (r : ℝ) (j : TipIndex m) :
    Measurable (tipTest a b α r j) := by
  have h := armMeas a b p α s r (tip a b j)
  have hb := h.comp backLaw.measurable
  have ht := (turnLaw (α j.1)).measurable
  exact h.or (hb.or ((h.comp ht).or (hb.comp ht)))

theorem markedMeas (s : Setup a b p) (n : ℕ) : Measurable (marked a b α n) := by
  unfold marked
  apply Measurable.exists
  intro j
  apply Measurable.exists
  intro w
  exact ((labelMeas a b p α s _ w).comp measurable_fst).and
    ((measurable_snd.eq ((tipOffsetCont a α _ w).measurable.comp measurable_fst)).and
      ((testMeas a b p α s (scale n) j).comp ((arrivalLaw α w).measurable.comp measurable_fst)))

theorem scaleTends : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem noClose {G : Set Dir} (hg : GoodAngles a b α G)
    (z : LineData) (h : z.1 ∈ G) : ∀ᶠ n in atTop, ¬ CloseCut a b α (scale n) z := by
  have hf := (hg.nice _ h).finite.sdiff (t := {z.2})
  obtain ⟨d, hd, he⟩ := Metric.isOpen_iff.mp hf.isClosed.isOpen_compl z.2
    (fun h' => h'.2 rfl)
  filter_upwards [scaleTends.eventually_lt_const hd] with n hn
  rintro ⟨u,hu,hne,hl⟩
  exact he (show u ∈ Metric.ball z.2 d by rw [Metric.mem_ball, Real.dist_eq]; exact hl.trans_lt hn)
    ⟨hu,hne⟩

theorem noArm (s : Setup a b p) {G : Set Dir} (hg : GoodAngles a b α G)
    (x : Plane) (t : Dir) (ht : t ∈ G) :
    ∀ᶠ n in atTop, ¬ armTest a b α (scale n) x t := by
  by_cases h : ∃ w, t ∈ tipSet a b α x w
  · obtain ⟨w,hw⟩ := h
    have he : (fromPast a α w t x).1 ∈ G := by rw [pastAngle]; exact goodArrival a b α hg _ _ ht
    filter_upwards [noClose a b α hg _ he] with n hn
    rintro ⟨v,hv,hl⟩
    rw [outwardUnique a b p α s v w x _ hv hw] at hl
    exact hn hl
  · exact Eventually.of_forall fun _ ⟨w,hw,_⟩ => h ⟨w,hw⟩

theorem noTest (s : Setup a b p) {G : Set Dir} (hg : GoodAngles a b α G)
    (j : TipIndex m) (t : Dir) (ht : t ∈ G) :
    ∀ᶠ n in atTop, ¬ tipTest a b α (scale n) j t := by
  have h := noArm a b p α s hg (tip a b j)
  have hu := hg.refl _ ht j.1
  filter_upwards [h t ht, h _ (hg.rev _ ht), h _ hu, h _ (hg.rev _ hu)] with n h₁ h₂ h₃ h₄
  exact fun hv => hv.elim h₁ fun hv => hv.elim h₂ fun hv => hv.elim h₃ h₄

theorem noMarks (s : Setup a b p) (hc : Counts a b α) {G : Set Dir}
    (hg : GoodAngles a b α G) :
    ∀ᵐ t ∂circleLaw, ∀ᶠ n in atTop, ∀ d, ¬ marked a b α n (t,d) := by
  have hf : ∀ᵐ t ∂circleLaw, ∀ j : TipIndex m,
      {w | t ∈ tipVisits a b α (tip a b j) w}.Finite :=
    ae_all_iff.mpr fun j => ae_finite_setOfPred_mem (hc.tipSum _)
  filter_upwards [hg.full,hf] with t ht hfin
  have he : ∀ᶠ n in atTop, ∀ j : TipIndex m, ∀ w ∈ {w | t ∈ tipVisits a b α (tip a b j) w},
      ¬ tipTest a b α (scale n) j (arrival α w t) :=
    eventually_all.mpr fun j => (eventually_all_finite (hfin j)).mpr fun w _ =>
      noTest a b p α s hg j _ (goodArrival a b α hg _ _ ht)
  filter_upwards [he] with n hn
  rintro d ⟨j,w,hw,_,hu⟩
  exact hn j w hw hu

theorem onlyMirror (s : Setup a b p) (i : Fin m) {Y : Type*} {l : Filter Y}
    {X : Y → Plane} {x : Plane} (hx : Tendsto X l (𝓝 x)) (hi : x ∈ segment ℝ (a i) (b i)) :
    ∀ᶠ y in l, X y ∈ free a b ∨ X y ∈ segment ℝ (a i) (b i) := by
  have h : ∀ᶠ y in l, ∀ j, i ≠ j → X y ∉ segment ℝ (a j) (b j) := by
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hn := Set.disjoint_left.mp (s.apart i j he) hi
    exact (hx.eventually ((closedPiece _ _).isOpen_compl.mem_nhds hn)).mono fun _ hy _ => hy
  filter_upwards [h] with y hy
  by_cases hm : X y ∈ segment ℝ (a i) (b i)
  · exact Or.inr hm
  exact Or.inl fun j hj => hy j (fun he => hm (he.symm ▸ hj)) hj

theorem splitAtTip (s : Setup a b p) (ha : Aligned a b α) {L : ℝ} (hL : Encloses a b L)
    (z : LineData) (v w u k : List (Fin m)) (i : Fin m) (x : Plane) (t : Dir)
    (hi : x ∈ segment ℝ (a i) (b i)) (hz : travel a α w z = (t, across t x))
    (hw : Outward a b α w x (back t)) (hu : Outward a b α u x t)
    (hk : Outward a b α k x (turn (α i) t))
    (hv : z.2 ∈ closure (strip a b α L z.1 v)) :
    v = w.reverse ++ u ∨ v = w.reverse ++ (i :: k) := by
  let D := fun d => (travel a α w (z.1,d)).2
  let X := fun d => pointAt a b i t (D d)
  have ht := outwardTrans a b α u _ _ hu
  have hc : Continuous D := ((travelCont a α w).comp (continuous_const.prodMk continuous_id)).snd
  have hX : Tendsto X (𝓝 z.2) (𝓝 x) := by
    have h := pointLim a b i tendsto_const_nhds (hc.tendsto z.2) ht
    have he : D z.2 = across t x := congrArg Prod.snd hz
    rw [he, pointEq a b i _ _ ht hi] at h
    exact h
  have he (j : Fin m) (hj : x ∈ segment ℝ (a j) (b j)) :
      ∀ᶠ y in 𝓝 z.2, OnLine a b j (X y) := by
    have h : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (s.apart i j hn) hi hj
    subst j
    exact Eventually.of_forall fun y => ⟨_, rfl⟩
  have ho := stableOutward a b p α s w hX tendsto_const_nhds he hw
  have hp := stableOutward a b p α s u hX tendsto_const_nhds he hu
  have hr := stableOutward a b p α s k hX tendsto_const_nhds he hk
  have hl := (alongLim (tendsto_const_nhds (x := t)) hX).eventually_const_lt
    (show -L < along t x from lt_of_not_ge fun h => beforeFree a b hL x t h i hi)
  obtain ⟨d,hd,how,hpu,hrk,hd',hm⟩ := ((mem_closure_iff_frequently.mp hv).and_eventually
    (ho.and (hp.and (hr.and (hl.and (onlyMirror a b p s i hX hi)))))).exists
  have htd : travel a α w (z.1,d) = (t,across t (X d)) := by
    apply Prod.ext
    · rw [travelAngle]
      change arrival α w z.1 = t
      rw [← travelAngle a α w z,hz]
    · exact (acrossPoint a b i t _ ht).symm
  rcases hm with hf | hm
  · obtain ⟨u',h',hu'⟩ := (pastFree a b p α s ha hL (z.1,d) v w _ _ hf hd' htd how).mp hd
    rw [outwardUnique a b p α s u' u _ _ hu' hpu] at h'
    exact Or.inl h'
  · obtain ⟨k',h',_,hk'⟩ := (pastJoin a b p α s ha hL (z.1,d) v w i _ _ hm htd how).mp hd
    rw [outwardUnique a b p α s k' k _ _ hk' hrk] at h'
    exact Or.inr h'

theorem markPair (s : Setup a b p) (ha : Aligned a b α) {G : Set Dir} {L : ℝ}
    (hs : Strips a b α G L) (n : ℕ) (z : LineData) (ht : z.1 ∈ G) (v : List (Fin m))
    (hv : z.2 ∈ closure (strip a b α L z.1 v)) (h : marked a b α n z) :
    marked a b α n (returnLine a α v z) := by
  obtain ⟨j,w,ho,he,hm⟩ := h
  let t := arrival α w z.1
  let x := tip a b j
  have hx := tipClosed a b j
  have hw : Outward a b α w x (back t) := ho
  have hz : travel a α w z = (t, across t x) := by
    have h' := (throughOffset a α x w z.1 z.2).mpr he
    change Through (travel a α w z) x at h'
    unfold Through at h'
    unfold t
    rw [← travelAngle a α w z, h']
  obtain ⟨⟨u,hu⟩,⟨k,hk⟩,_⟩ := allArms a b p α s ha hs j.1 x hx (tipEnd a b p s j) w t
    (goodArrival a b α hs.angles _ _ ht) hw
  rcases splitAtTip a b p α s ha hs.covers z v w u k j.1 x t hx hz hw hu hk hv with h | h
  · rw [h, returnSplit a α _ _ _ _ _ hz]
    exact markPast a b α n j u _ (by rw [backBack]; exact hu) ((testBack a b α _ _ _).mpr hm)
  · rw [h, returnSplitHit a b α ha _ _ _ _ _ _ hx hz]
    exact markPast a b α n j k _ (by rw [backBack]; exact hk)
      ((testBack a b α _ _ _).mpr ((testTurn a b α _ _ _).mpr hm))

theorem makeMarks (s : Setup a b p) (ha : Aligned a b α) (hc : Counts a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L) :
    ∃ M, Marking a b α G L M :=
  ⟨marked a b α, markedMeas a b p α s, markedCut a b α, markShort a b α,
    noMarks a b p α s hc hs.angles, markPair a b p α s ha hs⟩

structure Profiles (G : Set Dir) (L : ℝ) (M : ℕ → LineData → Prop)
    (C : ℝ) (P : ℕ → Dir → ℝ → ℝ) : Prop where
  positive : 0 < C
  borel : ∀ n, Measurable (Function.uncurry (P n))
  bounded : ∀ n t, t ∈ G → ∀ r, |P n t r| ≤ 1
  smooth : ∀ n t, t ∈ G → ContDiff ℝ 2 (P n t)
  first : ∀ n t, t ∈ G → ∀ r, ‖deriv (P n t) r‖ ≤ C / scale n
  second : ∀ n t, t ∈ G → ∀ r, ‖deriv (deriv (P n t)) r‖ ≤ C / scale n ^ 2
  paired : ∀ n t, t ∈ G → ∀ v r, r ∈ strip a b α L t v →
    P n t r = P n (returnLine a α v (t,r)).1 (returnLine a α v (t,r)).2
  support : ∀ n t, t ∈ G → ∀ r, P n t r ≠ 0 → ∃ d, M n (t,d) ∧ |d-r| ≤ scale n
  plateau : ∀ n t, t ∈ G → ∀ r d, M n (t,d) → |d-r| ≤ scale n / 2 → P n t r = 1

def rise (x : ℝ) := Real.smoothTransition (4*x-2)

theorem riseRange (x : ℝ) : 0 ≤ rise x ∧ rise x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem riseMono : Monotone rise := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem riseLow {x : ℝ} (h : x ≤ 1/2) : rise x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem riseHigh {x : ℝ} (h : 1 ≤ x) : rise x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem riseSmooth : ContDiff ℝ 2 rise := by
  unfold rise
  fun_prop

def sideValues (r : ℝ) (S : Set ℝ) (σ x : ℝ) : Set ℝ :=
  insert 1 ((fun d => rise (σ * (d - x) / r)) '' {d ∈ S | 0 ≤ σ * (d - x)})

def sideFactor (r : ℝ) (S : Set ℝ) (σ x : ℝ) := sInf (sideValues r S σ x)

def shape (r : ℝ) (S : Set ℝ) (x : ℝ) :=
  1 - sideFactor r S 1 x * sideFactor r S (-1) x

theorem sideBound (r : ℝ) (S : Set ℝ) (σ x : ℝ) : 0 ∈ lowerBounds (sideValues r S σ x) := by
  rintro y (rfl | ⟨d,_,rfl⟩)
  · exact zero_le_one
  · exact (riseRange _).1

theorem leSide (r : ℝ) (S : Set ℝ) (σ x y : ℝ) :
    y ≤ sideFactor r S σ x ↔ y ≤ 1 ∧
      ∀ d ∈ S, 0 ≤ σ * (d - x) → y ≤ rise (σ * (d - x) / r) := by
  have hb : BddBelow (sideValues r S σ x) := ⟨_,sideBound r S σ x⟩
  constructor
  · intro h
    exact ⟨h.trans (csInf_le hb (Or.inl rfl)),fun d hd hd' =>
      h.trans (csInf_le hb (Or.inr ⟨d,⟨hd,hd'⟩,rfl⟩))⟩
  · rintro ⟨h,hd⟩
    apply le_csInf (show (sideValues r S σ x).Nonempty from ⟨1,Or.inl rfl⟩)
    rintro z (rfl | ⟨d,⟨h₁,h₂⟩,rfl⟩)
    · exact h
    · exact hd d h₁ h₂

theorem sideRange (r : ℝ) (S : Set ℝ) (σ x : ℝ) :
    0 ≤ sideFactor r S σ x ∧ sideFactor r S σ x ≤ 1 :=
  ⟨(leSide _ _ _ _ _).mpr ⟨zero_le_one,fun _ _ _ => (riseRange _).1⟩,
    ((leSide r S σ x _).mp le_rfl).1⟩

theorem sideLe (r : ℝ) (S : Set ℝ) (σ x d : ℝ) (hd : d ∈ S) (h : 0 ≤ σ * (d-x)) :
    sideFactor r S σ x ≤ rise (σ * (d-x) / r) :=
  ((leSide r S σ x _).mp le_rfl).2 d hd h

theorem shapeBound (r : ℝ) (S : Set ℝ) (x : ℝ) : |shape r S x| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := sideRange r S 1 x
  obtain ⟨h₃,h₄⟩ := sideRange r S (-1) x
  have h := mul_le_mul h₂ h₄ h₃ zero_le_one
  unfold shape
  exact abs_le.mpr (by constructor <;> linarith [mul_nonneg h₁ h₃])

theorem sideZero {r : ℝ} (hr : 0 < r) {S : Set ℝ} {x d : ℝ} (hd : d ∈ S)
    (h : |d-x| ≤ r/2) (σ : ℝ) (hs : σ = 1 ∨ σ = -1) (hn : 0 ≤ σ * (d-x)) :
    sideFactor r S σ x = 0 := by
  apply le_antisymm _ (sideRange _ _ _ _).1
  apply (sideLe _ _ _ _ _ hd hn).trans
  apply le_of_eq
  apply riseLow
  rw [div_le_iff₀ hr]
  rcases hs with rfl|rfl <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

theorem shapePlateau {r : ℝ} (hr : 0 < r) {S : Set ℝ} {x d : ℝ}
    (hd : d ∈ S) (h : |d-x| ≤ r/2) : shape r S x = 1 := by
  unfold shape
  rcases le_total x d with h' | h'
  · rw [sideZero hr hd h 1 (Or.inl rfl) (by linarith),zero_mul,sub_zero]
  · rw [sideZero hr hd h (-1) (Or.inr rfl) (by linarith),mul_zero,sub_zero]

theorem shapeSupport {r : ℝ} (hr : 0 < r) (S : Set ℝ) (x : ℝ) (h : shape r S x ≠ 0) :
    ∃ d ∈ S, |d-x| ≤ r := by
  by_contra! hn
  have he (σ : ℝ) (hs : σ = 1 ∨ σ = -1) : sideFactor r S σ x = 1 := by
    apply le_antisymm (sideRange _ _ _ _).2
    refine (leSide _ _ _ _ _).mpr ⟨le_rfl,fun d hd hp => ?_⟩
    have hh : r ≤ σ * (d-x) := by
      have hu := hn d hd
      rcases hs with rfl | rfl
      · rw [abs_of_nonneg (by linarith : 0 ≤ d-x)] at hu
        linarith
      · rw [abs_of_nonpos (by linarith : d-x ≤ 0)] at hu
        linarith
    rw [riseHigh ((one_le_div hr).mpr hh)]
  exact h (by rw [shape,he 1 (Or.inl rfl),he (-1) (Or.inr rfl),one_mul,sub_self])

theorem sideLocal {r : ℝ} (hr : 0 < r) {S : Set ℝ} (hf : S.Finite)
    {x : ℝ} (hx : x ∉ S) {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    sideFactor r S σ =ᶠ[𝓝 x] (fun _ => 1) ∨
    ∃ d : ℝ, sideFactor r S σ =ᶠ[𝓝 x] fun y => rise (σ * (d-y) / r) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ d ∈ S, 0 ≤ σ * (d-y) ↔ 0 ≤ σ * (d-x) := by
    apply (eventually_all_finite hf).mpr
    intro d hd
    have hc : Continuous (fun y => σ * (d-y)) := by fun_prop
    have hn : σ * (d-x) ≠ 0 :=
      mul_ne_zero (by rcases hs with rfl|rfl <;> norm_num) (sub_ne_zero.mpr (fun h => hx (h ▸ hd)))
    rcases lt_or_gt_of_ne hn with h|h
    · filter_upwards [(hc.tendsto x).eventually_lt_const h] with y hy
      exact iff_of_false hy.not_ge h.not_ge
    · filter_upwards [(hc.tendsto x).eventually_const_lt h] with y hy
      exact iff_of_true hy.le h.le
  let T := {d ∈ S | 0 ≤ σ * (d-x)}
  by_cases h : T.Nonempty
  · obtain ⟨d,⟨hd,hp⟩,hmin⟩ := Set.exists_min_image T (fun z => σ * (z-x))
      (hf.subset fun _ hz => hz.1) h
    refine Or.inr ⟨d,?_⟩
    filter_upwards [he] with y hy
    apply le_antisymm (sideLe _ _ _ _ d hd ((hy d hd).mpr hp))
    refine (leSide _ _ _ _ _).mpr ⟨(riseRange _).2,fun z hz h' => riseMono ?_⟩
    apply div_le_div_of_nonneg_right _ hr.le
    have h₁ : σ * (d-x) ≤ σ * (z-x) := hmin z ⟨hz,(hy z hz).mp h'⟩
    linarith
  · left
    filter_upwards [he] with y hy
    apply le_antisymm (sideRange _ _ _ _).2
    exact (leSide _ _ _ _ _).mpr ⟨le_rfl,fun d hd hp => (h ⟨d,hd,(hy d hd).mp hp⟩).elim⟩

structure SmoothBound (A B : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  first : ∀ x, ‖deriv f x‖ ≤ A
  second : ∀ x, ‖deriv (deriv f) x‖ ≤ B

theorem constantSmooth {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    SmoothBound A B (fun _ => 1) := by
  exact ⟨contDiff_const,fun x => by simpa using hA,fun x => by simpa [deriv_const'] using hB⟩

theorem riseEst : ∃ A : ℝ, 1 ≤ A ∧ SmoothBound A A rise := by
  have hd : ContDiff ℝ 1 (deriv rise) := riseSmooth.deriv'
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd.continuous_deriv_one.continuousOn
  let A := max 1 (max B D)
  have hA : 1 ≤ A := le_max_left _ _
  have h (x : ℝ) : ‖deriv rise x‖ ≤ A ∧ ‖deriv (deriv rise) x‖ ≤ A := by
    have hc (y : ℝ) (he : rise =ᶠ[𝓝 x] fun _ => y) :
        ‖deriv rise x‖ ≤ A ∧ ‖deriv (deriv rise) x‖ ≤ A := by
      rw [he.deriv_eq,he.deriv.deriv_eq]
      simp only [deriv_const',norm_zero]
      exact ⟨zero_le_one.trans hA,zero_le_one.trans hA⟩
    by_cases h₀ : x < 0
    · apply hc 0
      filter_upwards [gt_mem_nhds h₀] with y hy
      exact riseLow (by linarith)
    by_cases h₁ : 1 < x
    · apply hc 1
      filter_upwards [lt_mem_nhds h₁] with y hy
      exact riseHigh (le_of_lt hy)
    have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_not_gt h₀,le_of_not_gt h₁⟩
    exact ⟨(hB x hx).trans ((le_max_left B D).trans (le_max_right _ _)),
      (hD x hx).trans ((le_max_right B D).trans (le_max_right _ _))⟩
  exact ⟨A,hA,riseSmooth,fun x => (h x).1, fun x => (h x).2⟩

theorem scaledRise {r A : ℝ} (hr : 0 < r) (h : SmoothBound A A rise)
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1) (d : ℝ) :
    SmoothBound (A/r) (A/r^2) (fun y => rise (σ * (d-y) / r)) := by
  let g := fun y : ℝ => σ * (d-y) / r
  let c := σ * (-1) / r
  have hg (x : ℝ) : HasDerivAt g c x :=
    (((hasDerivAt_id' x).const_sub d).const_mul σ).div_const r
  have hc : ‖c‖ = 1/r := by
    rcases hs with rfl | rfl <;> simp [c, norm_div, Real.norm_eq_abs, abs_of_pos hr]
  have hd : deriv (rise ∘ g) = fun x => deriv rise (g x) * c := by
    funext x
    exact (((h.smooth.differentiable (by norm_num) (g x)).hasDerivAt).comp x (hg x)).deriv
  change SmoothBound (A/r) (A/r^2) (rise ∘ g)
  refine ⟨h.smooth.comp (by unfold g; fun_prop),?_,?_⟩
  · intro x
    rw [hd,norm_mul,hc]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_right (h.first (g x))
      (show 0 ≤ 1/r by positivity)
  · intro x
    have he := ((h.smooth.differentiable_deriv_two (g x)).hasDerivAt.comp x (hg x)).mul_const c
    rw [hd]
    change ‖deriv (fun y => (deriv rise ∘ g) y * c) x‖ ≤ _
    rw [he.deriv,norm_mul,norm_mul,hc]
    calc
      _ ≤ A * (1/r) * (1/r) := by gcongr; exact h.second (g x)
      _ = _ := by ring

theorem productSmooth {A B : ℝ} {f g : ℝ → ℝ} (hf : SmoothBound A B f)
    (hg : SmoothBound A B g) (hu : ∀ x, ‖f x‖ ≤ 1) (hv : ∀ x, ‖g x‖ ≤ 1) :
    SmoothBound (2*A) (2*B+2*A^2) (fun x => 1 - f x * g x) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hf.first 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf.second 0)
  have df (x : ℝ) := (hf.smooth.differentiable (by norm_num) x).hasDerivAt
  have dg (x : ℝ) := (hg.smooth.differentiable (by norm_num) x).hasDerivAt
  have hd : deriv (fun x => 1 - f x * g x) =
      fun x => -(deriv f x * g x + f x * deriv g x) := by
    funext x
    exact (((df x).mul (dg x)).const_sub 1).deriv
  refine ⟨contDiff_const.sub (hf.smooth.mul hg.smooth),?_,?_⟩
  · intro x
    rw [hd,norm_neg]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    calc
      _ ≤ A * 1 + 1 * A := by gcongr <;> first | assumption | apply hu | apply hv | apply hf.first | apply hg.first
      _ = _ := by ring
  · intro x
    have h₁ := (hf.smooth.differentiable_deriv_two x).hasDerivAt.mul (dg x)
    have h₂ := (df x).mul (hg.smooth.differentiable_deriv_two x).hasDerivAt
    have h : deriv (fun y => -(deriv f y * g y + f y * deriv g y)) x =
        -((deriv (deriv f) x * g x + deriv f x * deriv g x) +
          (deriv f x * deriv g x + f x * deriv (deriv g) x)) := (h₁.add h₂).neg.deriv
    rw [hd,h,norm_neg]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
    simp only [norm_mul]
    calc
      _ ≤ B * 1 + A * A + (A * A + 1 * B) := by
        gcongr <;> first | assumption | apply hu | apply hv | apply hf.first | apply hg.first |
          apply hf.second | apply hg.second
      _ = _ := by ring

theorem sideModel {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (h : SmoothBound A A rise)
    {S : Set ℝ} (hf : S.Finite) {x : ℝ} (hx : x ∉ S) {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    ∃ f, sideFactor r S σ =ᶠ[𝓝 x] f ∧ SmoothBound (A/r) (A/r^2) f ∧ ∀ y, ‖f y‖ ≤ 1 := by
  have hp := zero_lt_one.trans_le hA
  rcases sideLocal hr hf hx hs with he | ⟨d,he⟩
  · exact ⟨_,he,constantSmooth (by positivity) (by positivity),by simp⟩
  refine ⟨_,he,scaledRise hr h hs d,fun y => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (riseRange _).1]
  exact (riseRange _).2

theorem shapeModel {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (h : SmoothBound A A rise)
    {S : Set ℝ} (hf : S.Finite) (x : ℝ) :
    ∃ f, shape r S =ᶠ[𝓝 x] f ∧ SmoothBound (2*(A/r)) (2*(A/r^2)+2*(A/r)^2) f := by
  by_cases hx : x ∈ S
  · have hp := zero_lt_one.trans_le hA
    refine ⟨_,?_,constantSmooth (by positivity) (by positivity)⟩
    filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with y hy
    rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm] at hy
    exact shapePlateau hr hx hy.le
  obtain ⟨f,he,hf',hu⟩ := sideModel hr hA h hf hx (σ := 1) (Or.inl rfl)
  obtain ⟨g,he',hg',hv⟩ := sideModel hr hA h hf hx (σ := -1) (Or.inr rfl)
  refine ⟨_,?_,productSmooth hf' hg' hu hv⟩
  filter_upwards [he,he'] with y hy hy'
  rw [shape,hy,hy']

theorem shapeSmooth {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (h : SmoothBound A A rise)
    {S : Set ℝ} (hf : S.Finite) :
    SmoothBound ((2*A+2*A^2)/r) ((2*A+2*A^2)/r^2) (shape r S) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,fun x => ?_,fun x => ?_⟩
  · obtain ⟨f,he,hf'⟩ := shapeModel hr hA h hf x
    exact hf'.smooth.contDiffAt.congr_of_eventuallyEq he
  · obtain ⟨f,he,hf'⟩ := shapeModel hr hA h hf x
    rw [he.deriv_eq]
    apply (hf'.first x).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg A]) hr.le
  · obtain ⟨f,he,hf'⟩ := shapeModel hr hA h hf x
    rw [he.deriv.deriv_eq]
    exact (hf'.second x).trans_eq (by ring)

def markedSet (M : ℕ → LineData → Prop) (n : ℕ) (t : Dir) : Set ℝ :=
  {d | M n (t,d)}

def profilesFor (M : ℕ → LineData → Prop) (n : ℕ) (t : Dir) :=
  shape (scale n) (markedSet M n t)

section
variable {a b α} {G : Set Dir} {L : ℝ} {M : ℕ → LineData → Prop}
    (hm : Marking a b α G L M)
include hm

theorem sideLabels (n : ℕ) (σ y : ℝ) (z : LineData) :
    y ≤ sideFactor (scale n) (markedSet M n z.1) σ z.2 ↔
    y ≤ 1 ∧ ∀ j : TipIndex m, ∀ w : List (Fin m),
      M n (z.1,tipOffset a α (tip a b j) w z.1) →
      0 ≤ σ * (tipOffset a α (tip a b j) w z.1 - z.2) →
      y ≤ rise (σ * (tipOffset a α (tip a b j) w z.1 - z.2) / scale n) := by
  rw [leSide]
  refine and_congr_right fun _ => ⟨fun h j w hd => h _ hd,?_⟩
  intro h d hd
  obtain ⟨j,w,_,he⟩ := (cutLabels a b α _).mp (hm.cut n (z.1,d) hd)
  change d = tipOffset a α (tip a b j) w z.1 at he
  subst d
  exact h j w hd

theorem sideMeas (n : ℕ) (σ : ℝ) :
    Measurable fun z : LineData => sideFactor (scale n) (markedSet M n z.1) σ z.2 := by
  apply measurable_of_Ici
  intro y
  change MeasurableSet {z : LineData | y ≤ sideFactor (scale n) (markedSet M n z.1) σ z.2}
  simp_rw [sideLabels hm]
  apply Measurable.setOf
  refine Measurable.and measurable_const ?_
  apply Measurable.forall
  intro j
  apply Measurable.forall
  intro w
  have hf := (tipOffsetCont a α (tip a b j) w).measurable.comp
    (measurable_fst : Measurable (@Prod.fst Dir ℝ))
  have hg : Measurable fun z : LineData => σ * (tipOffset a α (tip a b j) w z.1 - z.2) :=
    measurable_const.mul (hf.sub measurable_snd)
  exact ((hm.borel n).comp (measurable_fst.prodMk hf)).imp
    ((measurable_const.le' hg).imp
      (measurable_const.le' (riseSmooth.continuous.measurable.comp (hg.div_const _))))

theorem profilesMeas (n : ℕ) : Measurable (Function.uncurry (profilesFor M n)) :=
  measurable_const.sub ((sideMeas hm n 1).mul (sideMeas hm n (-1)))

theorem markedFinite (hs : Strips a b α G L) (n : ℕ) (t : Dir) (ht : t ∈ G) :
    (markedSet M n t).Finite :=
  (hs.angles.nice _ ht).finite.subset fun _ h => hm.cut n _ h

end

theorem stripEnd (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    (t : Dir) (ht : t ∈ G) (x c : ℝ) (v : List (Fin m)) (hx : x ∈ strip a b α L t v)
    (hn : x ≠ c) (hc : ∀ d ∈ Set.uIoo x c, ¬ Cut a b α (t,d)) :
    c ∈ closure (strip a b α L t v) := by
  obtain ⟨w,hw⟩ := hs.uniform t ht (Set.uIoo x c) isOpen_Ioo (Set.nonempty_uIoo.mpr hn)
    isPreconnected_uIoo hc
  have h := closure_mono hw
  rw [closure_uIoo hn] at h
  have hx' := closedStrip a b p α s ha hs.covers t (hs.angles.nice _ ht).ordinary w x
    (h Set.left_mem_uIcc) (stripUncut a b p α s ha hs.covers t x v hx)
  rw [outwardUnique a b p α s v w (entry L t x) t hx hx']
  exact h Set.right_mem_uIcc

theorem betweenSigned {x c σ : ℝ} (hs : σ = 1 ∨ σ = -1) (h : 0 < σ * (c-x))
    {y : ℝ} (hy : y ∈ Set.uIoo x c) : 0 ≤ σ * (y-x) ∧ σ * (y-x) < σ * (c-x) := by
  rcases hs with rfl|rfl
  · rw [Set.uIoo_of_lt (by linarith : x < c)] at hy
    constructor <;> linarith [hy.1,hy.2]
  · rw [Set.uIoo_of_gt (by linarith : c < x)] at hy
    constructor <;> linarith [hy.1,hy.2]

theorem firstMark (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} (hm : Marking a b α G L M)
    (n : ℕ) (t : Dir) (ht : t ∈ G) (x : ℝ) (v : List (Fin m)) (hx : x ∈ strip a b α L t v)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (d : ℝ) (hd : M n (t,d))
    (h₀ : 0 ≤ σ * (d-x)) (h₁ : σ * (d-x) ≤ scale n) :
    ∃ c, M n (returnLine a α v (t,c)) ∧ 0 ≤ σ * (c-x) ∧ σ * (c-x) ≤ σ * (d-x) := by
  let T := {c : ℝ | Cut a b α (t,c) ∧ 0 ≤ σ * (c-x)}
  have hf : T.Finite := (hs.angles.nice _ ht).finite.subset fun _ h => h.1
  have hd' : d ∈ T := ⟨hm.cut n _ hd,h₀⟩
  obtain ⟨c,hc,hmin⟩ := Set.exists_min_image T (fun c => σ * (c-x)) hf ⟨d,hd'⟩
  have hm' : σ * (c-x) ≤ σ * (d-x) := hmin d hd'
  have hn : x ≠ c := fun he => stripUncut a b p α s ha hs.covers t x v hx (he.symm ▸ hc.1)
  have hp : 0 < σ * (c-x) := lt_of_le_of_ne hc.2
    (Ne.symm (mul_ne_zero (by rcases hσ with rfl|rfl <;> norm_num) (sub_ne_zero.mpr hn.symm)))
  have he : c ∈ closure (strip a b α L t v) := by
    apply stripEnd a b p α s ha hs t ht x c v hx hn
    intro y hy hy'
    obtain ⟨h₃,h₄⟩ := betweenSigned hσ hp hy
    exact h₄.not_ge (hmin y ⟨hy',h₃⟩)
  refine ⟨c,hm.paired n (t,c) ht v he ?_,hc.2,hm'⟩
  by_cases h : d = c
  · rwa [← h]
  refine hm.short n _ hc.1 ⟨d,hd'.1,h,?_⟩
  change |d-c| ≤ scale n
  rcases hσ with rfl|rfl <;> apply abs_le.mpr <;> constructor <;> linarith

theorem travelSign (w : List (Fin m)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t x y,
      (travel a α w (t,y)).2 - (travel a α w (t,x)).2 = ε * (y-x) := by
  induction w with
  | nil => exact ⟨1,Or.inl rfl,fun _ _ _ => (one_mul _).symm⟩
  | cons i w ih =>
    obtain ⟨ε,hε,he⟩ := ih
    refine ⟨-ε, by rcases hε with rfl | rfl <;> norm_num, fun t x y => ?_⟩
    simp only [travel,bounce,travelAngle]
    linarith [he t x y]

theorem returnSign (v : List (Fin m)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t x y,
      (returnLine a α v (t,y)).2 - (returnLine a α v (t,x)).2 = ε * (y-x) := by
  obtain ⟨ε,hε,he⟩ := travelSign a α v.reverse
  refine ⟨-ε, by rcases hε with rfl | rfl <;> norm_num, fun t x y => ?_⟩
  simp only [returnLine,reverseLine]
  linarith [he t x y]

theorem returnAngle (v : List (Fin m)) (z : LineData) :
    (returnLine a α v z).1 = back (arrival α v.reverse z.1) := by
  rw [returnLine,reverseLine,travelAngle]

section
variable {a b p α} {G : Set Dir} {L : ℝ} {M : ℕ → LineData → Prop}
    (s : Setup a b p) (ha : Aligned a b α) (hs : Strips a b α G L)
    (hm : Marking a b α G L M)
include s ha hs hm

theorem returnSide (n : ℕ) (t : Dir) (ht : t ∈ G) (x : ℝ) (v : List (Fin m))
    (hx : x ∈ strip a b α L t v) (σ τ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (he : ∀ c, τ * ((returnLine a α v (t,c)).2 - (returnLine a α v (t,x)).2) = σ * (c-x)) :
    sideFactor (scale n) (markedSet M n (returnLine a α v (t,x)).1) τ (returnLine a α v (t,x)).2 ≤
      sideFactor (scale n) (markedSet M n t) σ x := by
  refine (leSide _ _ _ _ _).mpr ⟨(sideRange _ _ _ _).2,?_⟩
  intro d hd h₀
  rcases le_total (scale n) (σ * (d-x)) with h|h
  · rw [riseHigh ((one_le_div (scalePos n)).mpr h)]
    exact (sideRange _ _ _ _).2
  obtain ⟨c,hc,h₁,h₂⟩ := firstMark a b p α s ha hs hm n t ht x v hx σ hσ d hd h₀ h
  have hc' : (returnLine a α v (t,c)).2 ∈ markedSet M n (returnLine a α v (t,x)).1 := by
    change M n (_, _)
    rw [returnAngle, ← returnAngle a α v (t,c)]
    exact hc
  refine (sideLe _ _ _ _ _ hc' (by rw [he]; exact h₁)).trans ?_
  rw [he]
  exact riseMono (div_le_div_of_nonneg_right h₂ (scalePos n).le)

theorem returnLower (n : ℕ) (z : LineData) (ht : z.1 ∈ G) (v : List (Fin m))
    (hx : z.2 ∈ strip a b α L z.1 v) :
    profilesFor M n z.1 z.2 ≤ profilesFor M n (returnLine a α v z).1 (returnLine a α v z).2 := by
  rcases z with ⟨t,x⟩
  have h := returnSide s ha hs hm n t ht x v hx
  obtain ⟨ε,hε,he⟩ := returnSign a α v
  unfold profilesFor shape
  apply sub_le_sub_left
  rcases hε with rfl|rfl
  · exact mul_le_mul (h 1 1 (Or.inl rfl) (by intro c; rw [he]; ring))
      (h (-1) (-1) (Or.inr rfl) (by intro c; rw [he]; ring))
      (sideRange _ _ _ _).1 (sideRange _ _ _ _).1
  · rw [mul_comm]
    exact mul_le_mul (h 1 (-1) (Or.inl rfl) (by intro c; rw [he]; ring))
      (h (-1) 1 (Or.inr rfl) (by intro c; rw [he]; ring))
      (sideRange _ _ _ _).1 (sideRange _ _ _ _).1

theorem returnShape (n : ℕ) (t : Dir) (ht : t ∈ G) (v : List (Fin m)) (x : ℝ)
    (hx : x ∈ strip a b α L t v) :
    profilesFor M n t x =
      profilesFor M n (returnLine a α v (t,x)).1 (returnLine a α v (t,x)).2 := by
  apply le_antisymm (returnLower s ha hs hm n (t,x) ht v hx)
  have hg : (returnLine a α v (t,x)).1 ∈ G := by
    rw [returnAngle]
    exact hs.angles.rev _ (goodArrival a b α hs.angles _ _ ht)
  have h := returnLower s ha hs hm n _ hg _ (stripReturn a b p α s ha hs (t,x) v hx)
  rwa [returnReturn] at h

end

theorem makeProfiles (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} (hm : Marking a b α G L M) :
    ∃ C P, Profiles a b α G L M C P := by
  obtain ⟨A,hA,h⟩ := riseEst
  have hp := zero_lt_one.trans_le hA
  have he (n : ℕ) (t : Dir) (ht : t ∈ G) := shapeSmooth (scalePos n) hA h (markedFinite hm hs n t ht)
  refine ⟨2*A+2*A^2,profilesFor M,by positivity,profilesMeas hm,?_,?_,?_,?_,
    returnShape s ha hs hm,?_,?_⟩
  · exact fun _ _ _ _ => shapeBound _ _ _
  · exact fun n t ht => (he n t ht).smooth
  · exact fun n t ht => (he n t ht).first
  · exact fun n t ht => (he n t ht).second
  · exact fun n _ _ _ => shapeSupport (scalePos n) _ _
  · exact fun n _ _ _ _ hd => shapePlateau (scalePos n) hd

def readProfile (P : ℕ → Dir → ℝ → ℝ) (n : ℕ) (z : LineData) := P n z.1 z.2

structure Lifted (G : Set Dir) (P : ℕ → Dir → ℝ → ℝ) (f : ℕ → Beam) : Prop where
  borel : ∀ n, Measurable (Function.uncurry (f n))
  bounded : ∀ n x t, |f n x t| ≤ 1
  even : ∀ n x t, f n x (back t) = f n x t
  bad : ∀ n x t, t ∉ G → f n x t = 1
  chart : ∀ n x, x ∈ free a b → ∀ t ∈ G, ∀ w, Outward a b α w x (back t) →
    f n x t = readProfile P n (fromPast a α w t x)
  flat : ∀ n x, x ∈ free a b → ∀ t, (∀ w, ¬ Outward a b α w x t) →
    (∀ w, ¬ Outward a b α w x (back t)) → ∀ᶠ y in 𝓝 x, f n y t = 1

def PairAt (w u : List (Fin m)) (t : Dir) : Set Plane :=
  {x | x ∈ free a b ∧ Outward a b α w x (back t) ∧ Outward a b α u x t}

theorem behind {L : ℝ} (hL : Encloses a b L) (t : Dir) (ht : transverse a b t)
    (x : Plane) (hx : along t x ≤ -L) : Outward a b α [] x (back t) := by
  rw [Outward]
  refine ⟨transBack a b t ht, ?_⟩
  intro d hd
  apply beforeFree a b hL _ t
  have he : launch x (back t) d = launch x t (-d) := by
    rw [launch, launch, backVelocity, smul_neg, neg_smul]
  rw [he, alongLaunch]
  linarith

theorem beforeEntry {L : ℝ} (hL : Encloses a b L) (t : Dir) (x : Plane)
    (hx : along t x ≤ -L) (v : List (Fin m)) :
    across t x ∈ strip a b α L t v ↔ Outward a b α v x t := by
  let y := entry L t (across t x)
  let d := along t y - along t x
  have he : launch x t d = y := launchAlong _ _ _ (entryAcross L t _).symm
  change Outward a b α v y t ↔ _
  have hy : along t y = -L := entryAlong _ _ _
  have hd : 0 ≤ d := sub_nonneg.mpr (hx.trans_eq hy.symm)
  rcases hd.eq_or_lt with h|h
  · rw [← he,← h,launchZero]
  have hf : clearLeg a b x t d := by
    intro r _ hr
    apply beforeFree a b hL _ t
    rw [alongLaunch]
    unfold d at hr
    linarith
  have hu := shiftLeg a b α v x t d h hf (by rw [he]; exact entryFree a b hL _ _)
  rw [he] at hu
  exact hu.symm

def InStrip (L : ℝ) (v : List (Fin m)) (z : LineData) :=
  z.2 ∈ strip a b α L z.1 v

theorem pastIff (s : Setup a b p) (ha : Aligned a b α) {L : ℝ} (hL : Encloses a b L)
    (v w : List (Fin m)) (x : Plane) (t : Dir) (hx : x ∈ free a b)
    (ho : Outward a b α w x (back t)) :
    InStrip a b α L v (fromPast a α w t x) ↔ ∃ u, v = w.reverse ++ u ∧ Outward a b α u x t := by
  rcases lt_or_ge (-L) (along t x) with h|h
  · exact pastFree a b p α s ha hL _ v w x t hx h (travelRedo a α w _) ho
  have ht := backTransverse a b t (outwardTrans a b α _ _ _ ho)
  have hw := outwardUnique a b p α s w [] _ _ ho (behind a b α hL _ ht x h)
  subst w
  change across t x ∈ strip a b α L t v ↔ ∃ u, v = [] ++ u ∧ Outward a b α u x t
  simpa using beforeEntry a b α hL t x h v

theorem pastPair (s : Setup a b p) (ha : Aligned a b α) {L : ℝ} (hL : Encloses a b L)
    (w u : List (Fin m)) (x : Plane) (t : Dir) (h : x ∈ PairAt a b α w u t) :
    InStrip a b α L (w.reverse ++ u) (fromPast a α w t x) :=
  (pastIff a b p α s ha hL _ _ _ _ h.1 h.2.1).mpr ⟨u,rfl,h.2.2⟩

theorem pairReturn (w u : List (Fin m)) (x : Plane) (t : Dir) :
    returnLine a α (w.reverse ++ u) (fromPast a α w t x) = fromPast a α u (back t) x :=
  returnSplit a α u w _ x t (travelRedo a α w _)

theorem pairChart (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} (hp : Profiles a b α G L M C P)
    (n : ℕ) (w u : List (Fin m)) (x : Plane) (t : Dir) (ht : t ∈ G)
    (h : x ∈ PairAt a b α w u t) :
    readProfile P n (fromPast a α w t x) = readProfile P n (fromPast a α u (back t) x) := by
  have hg : (fromPast a α w t x).1 ∈ G := by rw [pastAngle]; exact goodArrival a b α hs.angles _ _ ht
  have he := hp.paired n _ hg (w.reverse ++ u) _
    (pastPair a b p α s ha hs.covers w u x t h)
  rw [pairReturn] at he
  exact he

theorem openOut (s : Setup a b p) (w : List (Fin m)) :
    IsOpen {z : Plane × Dir | z.1 ∈ free a b ∧ Outward a b α w z.1 z.2} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z h
  exact ((continuous_fst.tendsto z).eventually ((openFree a b).mem_nhds h.1)).and
    (stableOutward a b p α s w (continuous_fst.tendsto z) (continuous_snd.tendsto z)
      (fun i hi => (h.1 i hi).elim) h.2)

theorem stableFreeOut (s : Setup a b p) (w : List (Fin m)) (x : Plane) (t : Dir)
    (hx : x ∈ free a b) (h : Outward a b α w x t) :
    ∀ᶠ y in 𝓝 x, Outward a b α w y t :=
  stableOutward a b p α s w tendsto_id tendsto_const_nhds (fun i hi => (hx i hi).elim) h

theorem pairOpen (s : Setup a b p) (w u : List (Fin m)) (t : Dir) :
    IsOpen (PairAt a b α w u t) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x h
  filter_upwards [(openFree a b).mem_nhds h.1,stableFreeOut a b p α s w x _ h.1 h.2.1,
    stableFreeOut a b p α s u x _ h.1 h.2.2] with y hy hw hu
  exact ⟨hy,hw,hu⟩

theorem joinClear (x : Plane) (t : Dir) (d r : ℝ) (h : clearLeg a b x t d)
    (hx : launch x t d ∈ free a b) (hf : clearLeg a b (launch x t d) t r) :
    clearLeg a b x t (d+r) := by
  intro c hc hc'
  rcases lt_trichotomy c d with hl | rfl | hl
  · exact h _ hc hl
  · exact hx
  · have hu := hf (c-d) (sub_pos.mpr hl) (by linarith)
    rwa [launchAdd,show d+(c-d) = c by ring] at hu

theorem joinTouch (x : Plane) (t : Dir) (d : ℝ) (hd : 0 < d) (h : clearLeg a b x t d)
    (hx : launch x t d ∈ free a b) (w : List (Fin m)) (hw : Touch a b α w (launch x t d) t) :
    Touch a b α w x t := by
  cases w with
  | nil =>
    rw [Touch] at hw ⊢
    obtain ⟨i,r,hr,hf,hm⟩ := hw
    rw [launchAdd] at hm
    exact ⟨i,d+r,add_pos hd hr,joinClear a b x t d r h hx hf,hm⟩
  | cons i w =>
    rw [Touch] at hw ⊢
    obtain ⟨r,hr,hf,hm,hu⟩ := hw
    rw [launchAdd] at hm hu
    exact ⟨d+r,add_pos hd hr,joinClear a b x t d r h hx hf,hm,hu⟩

def TouchPast (w : List (Fin m)) (x : Plane) (t : Dir) : Prop :=
  ∀ r, 0 < r → clearLeg a b x t r → Touch a b α w (launch x t r) (back t)

theorem touchStep {G : Set Dir} (hg : GoodAngles a b α G) (u w : List (Fin m))
    (x : Plane) (t : Dir) (ht : t ∈ G)
    (h : TouchPast a b α w x t) (hu : Touch a b α u x t) : False := by
  induction u generalizing w x t with
  | nil =>
    rw [Touch] at hu
    obtain ⟨i,r,hr,hf,hm⟩ := hu
    have hw := h r hr hf
    have hh := hg.nice _ (hg.rev _ ht)
    rcases hm with hm|hm
    · rw [← hm] at hw
      exact hh.left i w hw
    · rw [← hm] at hw
      exact hh.right i w hw
  | cons i u ih =>
    rw [Touch] at hu
    obtain ⟨r,hr,hf,hm,hu⟩ := hu
    apply ih (i :: w) _ _ (hg.refl _ ht i) _ hu
    intro d hd hd'
    rw [Touch]
    refine ⟨d,hd,reverseLeg a b _ _ _ hd',?_⟩
    rw [launchBack,sub_self,launchZero,turnBack,turnTurn]
    exact ⟨hm,h r hr hf⟩

theorem noDoubleTouch {G : Set Dir} (hg : GoodAngles a b α G) (u w : List (Fin m))
    (x : Plane) (t : Dir) (hx : x ∈ free a b) (ht : t ∈ G)
    (hu : Touch a b α u x t) (hw : Touch a b α w x (back t)) : False := by
  apply touchStep a b α hg u w x t ht _ hu
  intro d hd hf
  apply joinTouch a b α _ _ d hd (reverseLeg a b _ _ d hf) _ w
  · rwa [launchBack,sub_self,launchZero]
  · rwa [launchBack,sub_self,launchZero]

theorem pairLimit (s : Setup a b p) {G : Set Dir} (hg : GoodAngles a b α G)
    (w u : List (Fin m)) (x : Plane) (t : Dir) (hx : x ∈ free a b) (ht : t ∈ G)
    (h : x ∈ closure (PairAt a b α w u t)) :
    Outward a b α w x (back t) ∨ Outward a b α u x t := by
  have hf := mem_closure_iff_frequently.mp h
  by_cases h' : ∀ v, ¬ Touch a b α v x t
  · exact Or.inr (limitOutward a b p α s u tendsto_id tendsto_const_nhds
      (fun i hi => (hx i hi).elim) (hg.nice t ht).ordinary h' (hf.mono fun _ hy => hy.2.2))
  push Not at h'
  obtain ⟨v,hv⟩ := h'
  exact Or.inl (limitOutward a b p α s w tendsto_id tendsto_const_nhds
    (fun i hi => (hx i hi).elim) (hg.nice _ (hg.rev _ ht)).ordinary
    (fun k => noDoubleTouch a b α hg v k x t hx ht hv) (hf.mono fun _ hy => hy.2.1))

theorem pastContX (w : List (Fin m)) (t : Dir) :
    Continuous (fromPast a α w t) :=
  (pastCont a α w).comp (continuous_id.prodMk continuous_const)

theorem pairClosed (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    (w u : List (Fin m)) (x : Plane) (t : Dir) (hx : x ∈ free a b) (ht : t ∈ G)
    (h : x ∈ closure (PairAt a b α w u t)) (hn : ¬ Cut a b α (fromPast a α w t x)) :
    x ∈ PairAt a b α w u t := by
  have hg := goodArrival a b α hs.angles w.reverse t ht
  have hf : (fromPast a α w t x).2 ∈ closure (strip a b α L (arrival α w.reverse t)
      (w.reverse ++ u)) := by
    apply mem_closure_iff_frequently.mpr
    apply ((pastContX a α w t).snd.tendsto x).frequently
    refine (mem_closure_iff_frequently.mp h).mono fun y hy => ?_
    have h' := pastPair a b p α s ha hs.covers w u y t hy
    rw [InStrip,pastAngle] at h'
    exact h'
  have hv : InStrip a b α L (w.reverse ++ u) (fromPast a α w t x) := by
    have h' : (fromPast a α w t x).1 ∈ G := by rw [pastAngle]; exact hg
    apply closedStrip a b p α s ha hs.covers _ (hs.angles.nice _ h').ordinary _ _ _ hn
    rw [pastAngle]
    exact hf
  rcases pairLimit a b p α s hs.angles w u x t hx ht h with hw|hu
  · obtain ⟨u',he,hu⟩ := (pastIff a b p α s ha hs.covers _ w x t hx hw).mp hv
    exact ⟨hx,hw,by rwa [List.append_cancel_left he]⟩
  · have hr := stripReturn a b p α s ha hs (fromPast a α w t x) _ hv
    rw [pairReturn,List.reverse_append,List.reverse_reverse] at hr
    obtain ⟨w',he,hw⟩ := (pastIff a b p α s ha hs.covers _ u x (back t) hx
      (by rwa [backBack])).mp hr
    exact ⟨hx,by rwa [List.append_cancel_left he],hu⟩

def AvoidProbe (t : Dir) (z y : Plane) : Prop :=
  ∀ w u, z ∈ PairAt a b α w u t → y ∉ closure (PairAt a b α w u t)

theorem avoidNear (s : Setup a b p) {G : Set Dir} (hg : GoodAngles a b α G)
    (x : Plane) (t : Dir) (hx : x ∈ free a b) (ht : t ∈ G)
    (hf : ∀ u, ¬ Outward a b α u x t) (hb : ∀ w, ¬ Outward a b α w x (back t))
    (z : Plane) : ∀ᶠ y in 𝓝 x, AvoidProbe a b α t z y := by
  by_cases h : ∃ w u, z ∈ PairAt a b α w u t
  · obtain ⟨w,u,hz⟩ := h
    have hn : x ∉ closure (PairAt a b α w u t) := fun he =>
      (pairLimit a b p α s hg w u x t hx ht he).elim (hb w) (hf u)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    intro w' u' hz'
    rw [outwardUnique a b p α s w' w _ _ hz'.2.1 hz.2.1,
      outwardUnique a b p α s u' u _ _ hz'.2.2 hz.2.2]
    exact hy
  exact Eventually.of_forall fun _ w u hz => (h ⟨w,u,hz⟩).elim

def approachSet (y z : Plane) : Set Plane :=
  (fun r : ℝ => y + r • (z-y)) '' Set.Ioc 0 1

theorem approachStart (y z : Plane) : y ∈ closure (approachSet y z) := by
  have hc : Continuous (fun r : ℝ => y + r • (z-y)) := by fun_prop
  have h : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  simpa [approachSet] using mem_closure_image (hc.continuousAt) h

theorem approachSide (t : Dir) (y z q : Plane) (hq : q ∈ approachSet y z) :
    (across t y < across t z → across t y < across t q) ∧
    (across t z < across t y → across t q < across t y) := by
  obtain ⟨r,hr,rfl⟩ := hq
  have he : across t (z-y) = across t z - across t y := by simp [across]; ring
  rw [acrossAdd,he]
  constructor
  · intro h
    linarith [mul_pos hr.1 (sub_pos.mpr h)]
  · intro h
    linarith [mul_pos hr.1 (sub_pos.mpr h)]

theorem approachBall {x y z : Plane} {r : ℝ} (hy : y ∈ Metric.ball x r) (hz : z ∈ Metric.ball x r) :
    approachSet y z ⊆ Metric.ball x r := by
  apply Set.Subset.trans _ ((convex_ball x r).segment_subset hy hz)
  rw [segment_eq_image' ℝ]
  rintro _ ⟨d,hd,rfl⟩
  exact ⟨d,⟨hd.1.le,hd.2⟩,rfl⟩

theorem probeCut (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    (t : Dir) (ht : t ∈ G) (w : List (Fin m)) (y z : Plane)
    (hy : y ∈ free a b) (ho : Outward a b α w y (back t))
    (hav : AvoidProbe a b α t z y) (hf : approachSet y z ⊆ free a b) :
    ∃ q ∈ approachSet y z, Cut a b α (fromPast a α w t q) := by
  by_contra! hn
  obtain ⟨q,hq,hq'⟩ := ((mem_closure_iff_frequently.mp (approachStart y z)).and_eventually
    (stableFreeOut a b p α s w y _ hy ho)).exists
  have hg : (fromPast a α w t q).1 ∈ G := by rw [pastAngle]; exact goodArrival a b α hs.angles _ _ ht
  obtain ⟨v,hv⟩ := (hs.clear _ hg _).mp (hn q hq)
  obtain ⟨u,_,hu⟩ := (pastIff a b p α s ha hs.covers v w q t (hf hq) hq').mp hv
  have hc : IsPreconnected (approachSet y z) :=
    isPreconnected_Ioc.image _ (by fun_prop)
  have hsub : approachSet y z ⊆ PairAt a b α w u t :=
    hc.subset_of_closure_inter_subset (pairOpen a b p α s w u t)
      ⟨q,hq,hf hq,hq',hu⟩ (fun x hx =>
        pairClosed a b p α s ha hs w u x t (hf hx.2) ht hx.1 (hn x hx.2))
  have hz : z ∈ approachSet y z := ⟨1,⟨zero_lt_one,le_rfl⟩,by simp only [one_smul]; abel⟩
  exact hav w u (hsub hz) (closure_mono hsub (approachStart y z))

theorem sideProbes (t : Dir) (x : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ Metric.ball x r, ∃ q ∈ Metric.ball x r,
      across t z < across t x ∧ across t x < across t q := by
  let X := fun d : ℝ => x + d • transverseUnit t
  have hc : Continuous X := by unfold X; fun_prop
  have he : ∀ᶠ d in 𝓝 (0 : ℝ), X d ∈ Metric.ball x r :=
    (hc.tendsto 0).eventually (Metric.isOpen_ball.mem_nhds
      (show X 0 ∈ Metric.ball x r by simp [X,hr]))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp he
  let d := δ/2
  have hd := half_pos hδ
  have h₁ : X d ∈ Metric.ball x r := h (show d ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]; linarith)
  have h₂ : X (-d) ∈ Metric.ball x r := h (show -d ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos hd]; linarith)
  have h : across t (transverseUnit t) = 1 := by
    simp [across,transverseUnit]
    linarith [unitComponents t]
  change 0 < d at hd
  exact ⟨_,h₂,_,h₁,by unfold X; rw [acrossAdd,h]; linarith,by unfold X; rw [acrossAdd,h]; linarith⟩

theorem twoProbes (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} (hm : Marking a b α G L M)
    {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} (hp : Profiles a b α G L M C P)
    (n : ℕ) (x : Plane) (t : Dir) (hx : x ∈ free a b) (ht : t ∈ G)
    (hf : ∀ u, ¬ Outward a b α u x t) (hb : ∀ w, ¬ Outward a b α w x (back t)) :
    ∀ᶠ y in 𝓝 x, ∀ w, Outward a b α w y (back t) →
      readProfile P n (fromPast a α w t y) = 1 := by
  have hc : Continuous (across t) := by unfold across; fun_prop
  have he : ∀ᶠ y in 𝓝 x, y ∈ free a b ∧ across t y ∈ Metric.ball (across t x) (scale n / 4) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ free a b from (openFree a b).mem_nhds hx).and
      ((hc.tendsto x).eventually (Metric.ball_mem_nhds _ (by have := scalePos n; positivity)))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he
  have hu : Metric.ball x r ⊆ free a b := fun _ h => (hr' h).1
  have hd (y z : Plane) (hy : y ∈ Metric.ball x r) (hz : z ∈ Metric.ball x r) :
      |across t y - across t z| ≤ scale n / 2 := by
    have h₁ := (hr' hy).2
    have h₂ := (hr' hz).2
    rw [Metric.mem_ball] at h₁ h₂
    rw [← Real.dist_eq]
    linarith [dist_triangle_right (across t y) (across t z) (across t x)]
  obtain ⟨z,hz,q,hq,h₁,h₂⟩ := sideProbes t x hr
  filter_upwards [avoidNear a b p α s hs.angles x t hx ht hf hb z,
    avoidNear a b p α s hs.angles x t hx ht hf hb q,
    (hc.tendsto x).eventually_const_lt h₁,(hc.tendsto x).eventually_lt_const h₂,
    Metric.ball_mem_nhds x hr] with y hy hy' h₃ h₄ h₅
  intro w hw
  have sz := approachBall h₅ hz
  have sq := approachBall h₅ hq
  obtain ⟨l,hl,cl⟩ := probeCut a b p α s ha hs t ht w y z (hu h₅) hw hy (sz.trans hu)
  obtain ⟨u,hu',cu⟩ := probeCut a b p α s ha hs t ht w y q (hu h₅) hw hy' (sq.trans hu)
  let D := fun k => (fromPast a α w t k).2
  have cut (k : Plane) (h : Cut a b α (fromPast a α w t k)) :
      Cut a b α (arrival α w.reverse t,D k) := by
    rw [← pastAngle a α w t k]
    exact h
  have hn : D u ≠ D l := by
    intro h
    have h' : |D u - D l| = |across t u - across t l| := pastDistance a α w t u l
    rw [h,sub_self,abs_zero] at h'
    exact (lt_trans ((approachSide t y z l hl).2 h₃)
      ((approachSide t y q u hu').1 h₄)).ne (sub_eq_zero.mp (abs_eq_zero.mp h'.symm)).symm
  have hm' : M n (arrival α w.reverse t,D l) :=
    hm.short n _ (cut l cl) ⟨D u,cut u cu,hn,(pastDistance a α w t u l).trans_le
      ((hd u l (sq hu') (sz hl)).trans (half_le_self (scalePos n).le))⟩
  rw [readProfile,pastAngle]
  exact hp.plateau n _ (goodArrival a b α hs.angles _ _ ht) _ _ hm'
    ((pastDistance a α w t l y).trans_le (hd l y (sz hl) h₅))

def Active (G : Set Dir) (x : Plane) (t : Dir) (w : List (Fin m)) : Prop :=
  t ∈ G ∧ x ∈ free a b ∧ Outward a b α w x (back t)

def Available (G : Set Dir) (x : Plane) (t : Dir) := ∃ w, Active a b α G x t w

open Classical in
def lookupPast (G : Set Dir) (P : ℕ → Dir → ℝ → ℝ) (n : ℕ) (x : Plane) (t : Dir) :=
  if h : Available a b α G x t then
    readProfile P n (fromPast a α (Classical.choose h) t x)
  else 1

open Classical in
def liftedBeam (G : Set Dir) (P : ℕ → Dir → ℝ → ℝ) (n : ℕ) : Beam := fun x t =>
  if Available a b α G x t then lookupPast a b α G P n x t
  else lookupPast a b α G P n x (back t)

theorem activeMeas (s : Setup a b p) {G : Set Dir} (hg : GoodAngles a b α G)
    (w : List (Fin m)) :
    Measurable fun z : Plane × Dir => Active a b α G z.1 z.2 w := by
  have hb : Measurable fun z : Plane × Dir => (z.1,back z.2) :=
    measurable_fst.prodMk (backLaw.measurable.comp measurable_snd)
  exact (measurableSet_setOfPred.mp (hg.meas.preimage measurable_snd)).and
    (measurableSet_setOfPred.mp ((openOut a b p α s w).measurableSet.preimage hb))

theorem availableMeas (s : Setup a b p) {G : Set Dir} (hg : GoodAngles a b α G) :
    Measurable (Function.uncurry (Available a b α G)) :=
  Measurable.exists (activeMeas a b p α s hg)

theorem lookupEq (s : Setup a b p) {G : Set Dir} (P : ℕ → Dir → ℝ → ℝ)
    (n : ℕ) (x : Plane) (t : Dir) (w : List (Fin m)) (h : Active a b α G x t w) :
    lookupPast a b α G P n x t = readProfile P n (fromPast a α w t x) := by
  have he : Available a b α G x t := ⟨w,h⟩
  have hw : Active a b α G x t (Classical.choose he) := Classical.choose_spec he
  rw [lookupPast,dif_pos he,outwardUnique a b p α s _ w _ _ hw.2.2 h.2.2]

theorem lookupOne {G : Set Dir} (P : ℕ → Dir → ℝ → ℝ)
    (n : ℕ) (x : Plane) (t : Dir) (h : ¬ Available a b α G x t) :
    lookupPast a b α G P n x t = 1 := by rw [lookupPast,dif_neg h]

theorem lookupMeas (s : Setup a b p) {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} (hp : Profiles a b α G L M C P)
    (n : ℕ) : Measurable (Function.uncurry (lookupPast a b α G P n)) := by
  apply measurable_of_Iio
  intro c
  have he (z : Plane × Dir) : lookupPast a b α G P n z.1 z.2 < c ↔
      (¬ Available a b α G z.1 z.2) ∧ 1 < c ∨
      ∃ w, Active a b α G z.1 z.2 w ∧ readProfile P n (fromPast a α w z.2 z.1) < c := by
    constructor
    · intro h
      by_cases h' : Available a b α G z.1 z.2
      · obtain ⟨w,hw⟩ := h'
        exact Or.inr ⟨w,hw,by rwa [← lookupEq a b p α s P n _ _ w hw]⟩
      · exact Or.inl ⟨h',by rwa [lookupOne a b α P n _ _ h'] at h⟩
    · rintro (⟨h,h'⟩ | ⟨w,hw,h'⟩)
      · rwa [lookupOne a b α P n _ _ h]
      · rwa [lookupEq a b p α s P n _ _ w hw]
  change MeasurableSet {z : Plane × Dir | lookupPast a b α G P n z.1 z.2 < c}
  simp_rw [he]
  apply Measurable.setOf
  exact ((availableMeas a b p α s hs.angles).not.and measurable_const).or
    (Measurable.exists fun w => (activeMeas a b p α s hs.angles w).and
      (((hp.borel n).comp (pastCont a α w).measurable).lt measurable_const))

theorem liftedMeas (s : Setup a b p) {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} (hp : Profiles a b α G L M C P)
    (n : ℕ) : Measurable (Function.uncurry (liftedBeam a b α G P n)) := by
  classical
  have h := lookupMeas a b p α s hs hp n
  exact Measurable.ite (availableMeas a b p α s hs.angles).setOf h
    (h.comp (measurable_fst.prodMk (backLaw.measurable.comp measurable_snd)))

theorem lookupBound (s : Setup a b p) {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} (hp : Profiles a b α G L M C P)
    (n : ℕ) (x : Plane) (t : Dir) : |lookupPast a b α G P n x t| ≤ 1 := by
  by_cases h : Available a b α G x t
  · obtain ⟨w,hw⟩ := h
    rw [lookupEq a b p α s P n _ _ w hw,readProfile,pastAngle]
    exact hp.bounded _ _ (goodArrival a b α hs.angles _ _ hw.1) _
  · rw [lookupOne a b α P n _ _ h,abs_one]

theorem liftedEven (s : Setup a b p) (ha : Aligned a b α) {G : Set Dir} {L : ℝ}
    (hs : Strips a b α G L) {M : ℕ → LineData → Prop} {C : ℝ} {P : ℕ → Dir → ℝ → ℝ}
    (hp : Profiles a b α G L M C P) (n : ℕ) (x : Plane) (t : Dir) :
    liftedBeam a b α G P n x (back t) = liftedBeam a b α G P n x t := by
  unfold liftedBeam
  by_cases hf : Available a b α G x t
  · rw [if_pos hf]
    by_cases hb : Available a b α G x (back t)
    · rw [if_pos hb]
      obtain ⟨w,hw⟩ := hf
      obtain ⟨u,hu⟩ := hb
      have h := hu.2.2
      rw [backBack] at h
      rw [lookupEq a b p α s P n _ _ w hw,lookupEq a b p α s P n _ _ u hu]
      exact (pairChart a b p α s ha hs hp n w u x t hw.1 ⟨hw.2.1,hw.2.2,h⟩).symm
    · rw [if_neg hb,backBack]
  · rw [if_neg hf]
    by_cases hb : Available a b α G x (back t)
    · rw [if_pos hb]
    · rw [if_neg hb,backBack,lookupOne a b α P n _ _ hf,lookupOne a b α P n _ _ hb]

theorem liftedBad {G : Set Dir} (hg : GoodAngles a b α G) (P : ℕ → Dir → ℝ → ℝ)
    (n : ℕ) (x : Plane) (t : Dir) (ht : t ∉ G) :
    liftedBeam a b α G P n x t = 1 := by
  have h : ¬ Available a b α G x t := fun ⟨_,hw⟩ => ht hw.1
  have h' : ¬ Available a b α G x (back t) := by
    rintro ⟨_,hw⟩
    have h'' := hg.rev _ hw.1
    rw [backBack] at h''
    exact ht h''
  rw [liftedBeam,if_neg h,lookupOne a b α P n _ _ h']

theorem lookupFlat (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} (hm : Marking a b α G L M)
    {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} (hp : Profiles a b α G L M C P)
    (n : ℕ) (x : Plane) (t : Dir) (hx : x ∈ free a b) (ht : t ∈ G)
    (hf : ∀ u, ¬ Outward a b α u x t) (hb : ∀ w, ¬ Outward a b α w x (back t)) :
    ∀ᶠ y in 𝓝 x, lookupPast a b α G P n y t = 1 := by
  filter_upwards [twoProbes a b p α s ha hs hm hp n x t hx ht hf hb] with y hy
  by_cases h : Available a b α G y t
  · obtain ⟨w,hw⟩ := h
    exact (lookupEq a b p α s P n y t w hw).trans (hy w hw.2.2)
  exact lookupOne a b α P n y t h

theorem makeLift (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} (hm : Marking a b α G L M)
    {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} (hp : Profiles a b α G L M C P) :
    ∃ f, Lifted a b α G P f := by
  refine ⟨liftedBeam a b α G P,liftedMeas a b p α s hs hp,?_,liftedEven a b p α s ha hs hp,
    liftedBad a b α hs.angles P,?_,?_⟩
  · intro n x t
    unfold liftedBeam
    split <;> exact lookupBound a b p α s hs hp _ _ _
  · intro n x hx t ht w hw
    have h : Active a b α G x t w := ⟨ht,hx,hw⟩
    rw [liftedBeam,if_pos (show Available a b α G x t from ⟨w,h⟩)]
    exact lookupEq a b p α s P n x t w h
  · intro n x hx t hf hb
    by_cases ht : t ∈ G
    · have h₁ := lookupFlat a b p α s ha hs hm hp n x t hx ht hf hb
      have h₂ := lookupFlat a b p α s ha hs hm hp n x _ hx (hs.angles.rev _ ht) hb
        (by rwa [backBack])
      filter_upwards [h₁,h₂] with y hy hy'
      rw [liftedBeam,hy,hy',ite_self]
    exact Eventually.of_forall fun y => liftedBad a b α hs.angles P n y t ht

structure SpatialBound (A B : ℝ) (v x : Plane) (f : Plane → ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  first : ‖fderiv ℝ f x‖ ≤ A
  second : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B
  drift : fderiv ℝ f x v = 0

theorem SpatialBound.localize {A B : ℝ} {v x : Plane} {f g : Plane → ℝ}
    (h : SpatialBound A B v x f) (he : g =ᶠ[𝓝 x] f) : SpatialBound A B v x g := by
  refine ⟨h.smooth.congr_of_eventuallyEq he,?_,?_,?_⟩
  · rw [he.fderiv_eq]; exact h.first
  · rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]; exact h.second
  · rw [he.fderiv_eq]; exact h.drift

theorem acrossAxis (t : Dir) :
    ∃ D : Plane →L[ℝ] ℝ, ‖D‖ = 1 ∧ D (velocity t) = 0 ∧ across t = D := by
  have he : across t = ⇑(innerSL ℝ (transverseUnit t)) := by
    funext x
    simp [innerSL_apply_apply,PiLp.inner_apply,across,transverseUnit]
    ring
  refine ⟨_,?_,?_,he⟩
  · rw [innerSL_apply_norm]
    have hh := EuclideanSpace.real_norm_sq_eq (transverseUnit t)
    rw [Fin.sum_univ_two] at hh
    have hh' : ‖transverseUnit t‖ ^ 2 = 1 := by
      rw [hh]
      simp [transverseUnit]
      linarith [unitComponents t]
    nlinarith [norm_nonneg (transverseUnit t)]
  · rw [← he,across]; ring

theorem travelAxis (w : List (Fin m)) (t : Dir) :
    ∃ D : Plane →L[ℝ] ℝ, ‖D‖ = 1 ∧ D (velocity t) = 0 ∧
      ContDiff ℝ 2 (fun x => (travel a α w (t,across t x)).2) ∧
      ∀ x, HasFDerivAt (fun y => (travel a α w (t,across t y)).2) D x := by
  induction w with
  | nil =>
    obtain ⟨D,hd,hv,he⟩ := acrossAxis t
    refine ⟨D,hd,hv,?_,?_⟩
    · change ContDiff ℝ 2 (across t)
      rw [he]
      exact D.contDiff
    · change ∀ x, HasFDerivAt (across t) D x
      rw [he]
      exact fun _ => D.hasFDerivAt
  | cons i w ih =>
    obtain ⟨D,hd,hv,hc,hf⟩ := ih
    refine ⟨-D,by rwa [norm_neg],by simp [hv],?_,?_⟩
    · simp only [travel,bounce,travelAngle]
      exact contDiff_const.sub hc
    · intro x
      simp only [travel,bounce,travelAngle]
      exact (hf x).const_sub _

theorem spatialCompose {A B : ℝ} {v : Plane} {g : ℝ → ℝ} (hg : SmoothBound A B g)
    {f : Plane → ℝ} {D : Plane →L[ℝ] ℝ} (hd : ‖D‖ = 1) (hv : D v = 0)
    (hc : ContDiff ℝ 2 f) (hf : ∀ x, HasFDerivAt f D x) (x : Plane) :
    SpatialBound A B v x (g ∘ f) := by
  have he : fderiv ℝ (g ∘ f) = fun y => deriv g (f y) • D := by
    funext y
    exact ((hg.smooth.differentiable (by norm_num) (f y)).hasDerivAt.comp_hasFDerivAt y
      (hf y)).fderiv
  refine ⟨(hg.smooth.comp hc).contDiffAt,?_,?_,?_⟩
  · rw [he,norm_smul,hd,mul_one]
    exact hg.first _
  · have h := ((hg.smooth.differentiable_deriv_two (f x)).hasDerivAt.comp_hasFDerivAt x
      (hf x)).smul_const D
    rw [he]
    change ‖fderiv ℝ (fun y => (deriv g ∘ f) y • D) x‖ ≤ _
    rw [h.fderiv,ContinuousLinearMap.norm_smulRight_apply,norm_smul,hd,mul_one,mul_one]
    exact hg.second _
  · simp [he,hv]

section
variable {a b p α} {G : Set Dir} {L : ℝ} {M : ℕ → LineData → Prop}
    {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} {f : ℕ → Beam}
    (s : Setup a b p) (hs : Strips a b α G L) (hp : Profiles a b α G L M C P)
    (hf : Lifted a b α G P f)
include s hs hp hf

theorem spatialArm (n : ℕ) (x : Plane) (hx : x ∈ free a b)
    (t : Dir) (ht : t ∈ G) (w : List (Fin m)) (hw : Outward a b α w x (back t)) :
    SpatialBound (C / scale n) (C / scale n ^ 2) (velocity t) x (fun y => f n y t) := by
  obtain ⟨D,hd,hv,hc,h⟩ := travelAxis a α w.reverse t
  have hg := goodArrival a b α hs.angles w.reverse t ht
  have h' : SmoothBound (C / scale n) (C / scale n ^ 2) (P n (arrival α w.reverse t)) :=
    ⟨hp.smooth n _ hg,hp.first n _ hg,hp.second n _ hg⟩
  apply (spatialCompose h' hd hv hc h x).localize
  filter_upwards [(openFree a b).mem_nhds hx,stableFreeOut a b p α s w x _ hx hw] with y hy ho
  rw [hf.chart n y hy t ht w ho,readProfile,pastAngle]
  rfl

theorem spatialAt (n : ℕ) (x : Plane) (hx : x ∈ free a b) (t : Dir) :
    SpatialBound (C / scale n) (C / scale n ^ 2) (velocity t) x (fun y => f n y t) := by
  have hconst : SpatialBound (C / scale n) (C / scale n ^ 2) (velocity t) x (fun _ => 1) := by
    have h₁ := hp.positive
    have h₂ := scalePos n
    obtain ⟨D,hd,hv,_⟩ := acrossAxis t
    have hc : SmoothBound (C / scale n) (C / scale n ^ 2) (fun _ => 1) :=
      constantSmooth (by positivity) (by positivity)
    exact spatialCompose hc hd hv D.contDiff (fun _ => D.hasFDerivAt) x
  by_cases ht : t ∈ G
  · by_cases hb : ∃ w, Outward a b α w x (back t)
    · obtain ⟨w,hw⟩ := hb
      exact spatialArm s hs hp hf n x hx t ht w hw
    by_cases hu : ∃ u, Outward a b α u x t
    · obtain ⟨u,hu⟩ := hu
      have hh := spatialArm s hs hp hf n x hx (back t) (hs.angles.rev _ ht) u (by rwa [backBack])
      have he : (fun y => f n y (back t)) = fun y => f n y t := funext fun y => hf.even n y t
      rw [he,backVelocity] at hh
      exact ⟨hh.smooth,hh.first,hh.second,by simpa only [map_neg,neg_eq_zero] using hh.drift⟩
    exact hconst.localize (hf.flat n x hx t (not_exists.mp hu) (not_exists.mp hb))
  exact hconst.localize (Eventually.of_forall fun y => hf.bad n y t ht)

end

theorem liftSmooth (s : Setup a b p) {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} (hp : Profiles a b α G L M C P)
    {f : ℕ → Beam} (hf : Lifted a b α G P f) :
    (∀ n t, ContDiffOn ℝ 2 (fun x => f n x t) (free a b)) ∧
    (∀ n x, x ∈ free a b → ∀ t, ‖dxBeam (f n) x t‖ ≤ C / scale n) ∧
    (∀ n x, x ∈ free a b → ∀ t, ‖fderiv ℝ (fun y => dxBeam (f n) y t) x‖ ≤ C / scale n ^ 2) ∧
    (∀ n x, x ∈ free a b → ∀ t, drift (f n) x t = 0) := by
  have h := spatialAt s hs hp hf
  exact ⟨fun n t x hx => (h n x hx t).smooth.contDiffWithinAt,
    fun n x hx t => (h n x hx t).first,fun n x hx t => (h n x hx t).second,
    fun n x hx t => (h n x hx t).drift⟩

def BankPoint (q : Plane) (t : Dir) (y : Plane) : Prop :=
  y ∈ free a b ∧ ∃ d, 0 < d ∧ clearLeg a b q t d ∧ launch q t d = y

theorem bankShift (q y : Plane) (t : Dir) (hy : BankPoint a b q t y)
    (w : List (Fin m)) : Outward a b α w q t ↔ Outward a b α w y t := by
  obtain ⟨hf,d,hd,hg,rfl⟩ := hy
  exact shiftLeg a b α w q t d hd hg hf

theorem bankIn (s : Setup a b p) (i : Fin m) (q y : Plane) (t u : Dir)
    (hq : q ∈ openSegment ℝ (a i) (b i)) (hy : BankPoint a b q t y)
    (ht : transverse a b t) (he : turn (α i) (back t) = u) (w : List (Fin m)) :
    Outward a b α w y (back t) ↔ ∃ v, w = i :: v ∧ Outward a b α v q u := by
  obtain ⟨_,d,hd,hg,rfl⟩ := hy
  have h := nearHit a b p α s i q _ (back t) w (transBack a b t ht)
    (openSegment_subset_segment _ _ _ hq) d hd (reverseLeg a b q t d hg)
    (by rw [launchBack,sub_self,launchZero])
  simpa only [he,hq,true_and] using h

theorem bankOffset (q y : Plane) (t : Dir) (hy : BankPoint a b q t y) :
    across t y = across t q := by
  obtain ⟨_,d,_,_,rfl⟩ := hy
  exact acrossLaunch q t d

theorem bankLine (ha : Aligned a b α) (i : Fin m) (q y z : Plane) (t u : Dir)
    (hq : q ∈ openSegment ℝ (a i) (b i)) (hy : BankPoint a b q t y) (hz : BankPoint a b q u z)
    (he : turn (α i) (back t) = u) (w : List (Fin m)) :
    fromPast a α w (back t) y = fromPast a α (i :: w) u z := by
  rw [fromPast,fromPast,List.reverse_cons,travelAppend,travel,travel,bankOffset a b q z u hz,
    bounceAt a b α ha i u q (openSegment_subset_segment _ _ _ hq),← he,turnTurn,
    acrossBack,acrossBack,bankOffset a b q y t hy]

theorem bankExit (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} (hg : GoodAngles a b α G)
    {P : ℕ → Dir → ℝ → ℝ} {f : ℕ → Beam} (hf : Lifted a b α G P f)
    (n : ℕ) (i : Fin m) (q y z : Plane) (t u : Dir)
    (hq : q ∈ openSegment ℝ (a i) (b i)) (hy : BankPoint a b q t y) (hz : BankPoint a b q u z)
    (ht : t ∈ G) (hu : u ∈ G) (he : turn (α i) (back t) = u)
    (w : List (Fin m)) (hw : Outward a b α w q t) :
    f n y t = f n z u := by
  have he' : turn (α i) (back u) = t := by rw [← he,turnBack,turnTurn,backBack]
  have hz' := (bankIn a b p α s i q z u t hq hz ((hg.nice _ hu).ordinary []) he' (i :: w)).mpr
    ⟨w,rfl,hw⟩
  have hy' : Outward a b α w y (back (back t)) := by
    rw [backBack]
    exact (bankShift a b α q y t hy w).mp hw
  rw [← hf.even n y t,hf.chart n y hy.1 _ (hg.rev _ ht) w hy',
    hf.chart n z hz.1 _ hu (i :: w) hz',bankLine a b α ha i q y z t u hq hy hz he w]

theorem bankStuck (s : Setup a b p)
    {G : Set Dir} (hg : GoodAngles a b α G)
    {P : ℕ → Dir → ℝ → ℝ} {f : ℕ → Beam} (hf : Lifted a b α G P f)
    (n : ℕ) (i : Fin m) (q y : Plane) (t u : Dir)
    (hq : q ∈ openSegment ℝ (a i) (b i)) (hy : BankPoint a b q t y)
    (ht : t ∈ G) (he : turn (α i) (back t) = u)
    (h : ¬ ∃ w, Outward a b α w q t) (h' : ¬ ∃ w, Outward a b α w q u) :
    f n y t = 1 := by
  refine (hf.flat n y hy.1 t (fun w hw => h ⟨w,(bankShift a b α q y t hy w).mpr hw⟩) ?_).self_of_nhds
  intro w hw
  obtain ⟨v,_,hv⟩ := (bankIn a b p α s i q y t u hq hy ((hg.nice _ ht).ordinary []) he w).mp hw
  exact h' ⟨v,hv⟩

theorem bankAgree (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} (hg : GoodAngles a b α G)
    {P : ℕ → Dir → ℝ → ℝ} {f : ℕ → Beam} (hf : Lifted a b α G P f)
    (n : ℕ) (i : Fin m) (q y z : Plane) (t u : Dir)
    (hq : q ∈ openSegment ℝ (a i) (b i)) (hy : BankPoint a b q t y) (hz : BankPoint a b q u z)
    (ht : t ∈ G) (hu : u ∈ G) (he : turn (α i) (back t) = u) :
    f n y t = f n z u := by
  have he' : turn (α i) (back u) = t := by rw [← he,turnBack,turnTurn,backBack]
  by_cases h : ∃ w, Outward a b α w q t
  · obtain ⟨w,hw⟩ := h
    exact bankExit a b p α s ha hg hf n i q y z t u hq hy hz ht hu he w hw
  by_cases h' : ∃ w, Outward a b α w q u
  · obtain ⟨w,hw⟩ := h'
    exact (bankExit a b p α s ha hg hf n i q z y u t hq hz hy hu ht he' w hw).symm
  rw [bankStuck a b p α s hg hf n i q y t u hq hy ht he h h',
    bankStuck a b p α s hg hf n i q z u t hq hz hu he' h' h]

theorem normalCoord (ha : Aligned a b α) (i : Fin m) (x : Plane) (t : Dir)
    (ht : transverse a b t) :
    across (α i) x + timeAt a b i x t * across (α i) (velocity t) = across (α i) (a i) := by
  have h := atTime a b i x t ht
  have he := congrArg (across (α i)) h
  rw [launch,acrossAdd,pointAt,acrossAdd,ha i] at he
  have hv : across (α i) (‖b i - a i‖ • velocity (α i)) = 0 := by
    simp [across]
    ring
  rwa [hv,mul_zero,add_zero] at he

theorem normalNe (ha : Aligned a b α) (i : Fin m) (t : Dir) (ht : transverse a b t) :
    across (α i) (velocity t) ≠ 0 := by
  intro h
  apply ht i
  rw [ha i]
  simp [across] at h ⊢
  linear_combination -‖b i - a i‖ * h

theorem sameTime (ha : Aligned a b α) (i : Fin m) (x : Plane) (t u : Dir)
    (ht : transverse a b t) (hu : transverse a b u) (he : turn (α i) (back t) = u) :
    timeAt a b i x u = timeAt a b i x t := by
  have h := normalCoord a b α ha i x u hu
  have hn : across (α i) (velocity u) = across (α i) (velocity t) := by
    rw [← he,turnBack,backVelocity,turnVelocity]
    simp [across]
    ring
  rw [hn] at h
  exact mul_right_cancel₀ (normalNe a b α ha i t ht)
    (add_left_cancel (h.trans (normalCoord a b α ha i x t ht).symm))

theorem backTime (ha : Aligned a b α) (i : Fin m) (x : Plane) (t : Dir)
    (ht : transverse a b t) :
    timeAt a b i x (back t) = -timeAt a b i x t := by
  have h := normalCoord a b α ha i x (back t) (transBack a b _ ht)
  have he : across (α i) (velocity (back t)) = -across (α i) (velocity t) := by
    rw [backVelocity]; simp [across]; ring
  rw [he] at h
  apply mul_right_cancel₀ (normalNe a b α ha i t ht)
  linarith [normalCoord a b α ha i x t ht]

theorem shortBank (s : Setup a b p) (i : Fin m) (q : Plane)
    (hq : q ∈ openSegment ℝ (a i) (b i)) : ∃ r > 0, ∀ y ∈ Metric.ball q r,
      y ∈ openSegment ℝ (a i) (b i) → ∀ t, transverse a b t → ∀ d, 0 < d → d ≤ r →
        BankPoint a b y t (launch y t d) := by
  have h := onlyMirror a b p s i (X := fun x => x) (tendsto_id (x := 𝓝 q))
    (openSegment_subset_segment _ _ _ hq)
  obtain ⟨δ,hδ,h'⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro y hy hm t ht d hd hd'
  have hc (c : ℝ) (hc : 0 < c) (hc' : c ≤ d) : launch y t c ∈ free a b := by
    have he : dist (launch y t c) y = c := by
      rw [dist_eq_norm,launch,add_sub_cancel_left,norm_smul,unitVelocity,Real.norm_eq_abs,
        abs_of_pos hc,mul_one]
    have hb : launch y t c ∈ Metric.ball q δ := by
      rw [Metric.mem_ball] at hy ⊢
      linarith [dist_triangle (launch y t c) y q]
    rcases h' hb with hf|hf
    · exact hf
    · have he' := timeEq a b i y t c ht hf
      rw [timeAt,pointEq a b i _ _ ht (openSegment_subset_segment _ _ _ hm),sub_self] at he'
      exact (hc.ne he').elim
  exact ⟨hc d hd le_rfl,d,hd,fun c h₁ h₂ => hc c h₁ h₂.le,rfl⟩

def foot (i : Fin m) (t : Dir) (x : Plane) := launch x t (timeAt a b i x t)

theorem footNear (i : Fin m) (q : Plane) (hq : q ∈ openSegment ℝ (a i) (b i))
    (t : Dir) (ht : transverse a b t) :
    Tendsto (foot a b i t) (𝓝 q) (𝓝 q) ∧
    (∀ᶠ x in 𝓝 q, foot a b i t x ∈ openSegment ℝ (a i) (b i)) ∧
    Tendsto (fun x => timeAt a b i x t) (𝓝 q) (𝓝 0) := by
  have hx : Tendsto (fun x => x) (𝓝 q) (𝓝 q) := tendsto_id
  have hu := timeLim a b i hx tendsto_const_nhds ht
  rw [show timeAt a b i q t = 0 by rw [timeAt,
    pointEq a b i _ _ ht (openSegment_subset_segment _ _ _ hq),sub_self]] at hu
  have hh := launchLim hx (tendsto_const_nhds (x := t)) hu
  rw [launchZero] at hh
  refine ⟨hh,?_,hu⟩
  have hp := pointNear a b i tendsto_const_nhds (acrossLim (tendsto_const_nhds (x := t)) hx)
    ht hq rfl
  filter_upwards [hp] with x hh'
  rw [foot,atTime a b i _ _ ht]
  exact hh'

def BankSize (i : Fin m) (q : Plane) (r : ℝ) : Prop :=
  ∀ y ∈ Metric.ball q r, y ∈ openSegment ℝ (a i) (b i) →
    ∀ t, transverse a b t → ∀ d, 0 < d → d ≤ r → BankPoint a b y t (launch y t d)

def moved (i : Fin m) (t u : Dir) (r : ℝ) (x : Plane) :=
  launch (foot a b i t x) u r

theorem moveValue (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} (hg : GoodAngles a b α G)
    {P : ℕ → Dir → ℝ → ℝ} {f : ℕ → Beam} (hf : Lifted a b α G P f)
    (n : ℕ) (i : Fin m) (q : Plane) (t u : Dir)
    (hq : q ∈ openSegment ℝ (a i) (b i))
    (ht : t ∈ G) (hu : u ∈ G) (he : turn (α i) (back t) = u)
    {r : ℝ} (hr : 0 < r) (hb : BankSize a b i q r) :
    ∀ᶠ x in 𝓝 q, timeAt a b i x t < 0 → f n x t = f n (moved a b i t u r x) u := by
  have ht' : transverse a b t := (hg.nice _ ht).ordinary []
  obtain ⟨h₁,h₂,h₃⟩ := footNear a b i q hq t ht'
  filter_upwards [h₁.eventually (Metric.ball_mem_nhds _ hr),h₂,
    h₃.eventually_const_lt (neg_lt_zero.mpr hr)] with x hx hm hl
  intro hn
  have hx' : BankPoint a b (foot a b i t x) t x := by
    have h := hb _ hx hm t ht' _ (neg_pos.mpr hn) (by linarith)
    rwa [foot,launchAdd,add_neg_cancel,launchZero] at h
  exact bankAgree a b p α s ha hg hf n i _ _ _ t u hm hx'
    (hb _ hx hm u ((hg.nice _ hu).ordinary []) r hr le_rfl) ht hu he

theorem moveLimit {f : ℕ → Beam} (hd : ∀ n t, ContDiffOn ℝ 2 (fun x => f n x t) (free a b))
    (n : ℕ) (i : Fin m) (q : Plane) (t u : Dir) (hq : q ∈ openSegment ℝ (a i) (b i))
    (ht : transverse a b t) (r : ℝ) (hu : launch q u r ∈ free a b) :
    Tendsto (fun x => f n (moved a b i t u r x) u) (𝓝 q) (𝓝 (f n (launch q u r) u)) := by
  have h := (hd n u).continuousOn.continuousAt ((openFree a b).mem_nhds hu)
  exact h.tendsto.comp (launchLim (footNear a b i q hq t ht).1 tendsto_const_nhds tendsto_const_nhds)

theorem oneBank (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} (hg : GoodAngles a b α G)
    {P : ℕ → Dir → ℝ → ℝ} {f : ℕ → Beam} (hf : Lifted a b α G P f)
    (hd : ∀ n t, ContDiffOn ℝ 2 (fun x => f n x t) (free a b))
    (n : ℕ) (i : Fin m) (q : Plane) (hq : q ∈ openSegment ℝ (a i) (b i))
    (t : Dir) (ht : t ∈ G) (S : Set ℝ) (hS : S ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 q, timeAt a b i x t < 0 → f n x t - f n x (turn (α i) t) ∈ S := by
  let u := back (turn (α i) t)
  have hu := hg.rev _ (hg.refl _ ht i)
  have ht' : transverse a b t := (hg.nice _ ht).ordinary []
  have hu' : transverse a b u := (hg.nice _ hu).ordinary []
  have he : turn (α i) (back t) = u := turnBack _ _
  have he' : turn (α i) (back u) = t := by unfold u; rw [backBack,turnTurn]
  obtain ⟨r,hr,hb⟩ := shortBank a b p s i q hq
  have h₁ := hb q (Metric.mem_ball_self hr) hq t ht' r hr le_rfl
  have h₂ := hb q (Metric.mem_ball_self hr) hq u hu' r hr le_rfl
  have hc := (moveLimit a b hd n i q t u hq ht' r h₂.1).sub
    (moveLimit a b hd n i q u t hq hu' r h₁.1)
  rw [bankAgree a b p α s ha hg hf n i q _ _ t u hq h₁ h₂ ht hu he,sub_self] at hc
  filter_upwards [hc.eventually hS,moveValue a b p α s ha hg hf n i q t u hq ht hu he hr hb,
    moveValue a b p α s ha hg hf n i q u t hq hu ht he' hr hb] with x hx h₃ h₄
  intro hn
  have hn' : timeAt a b i x u < 0 := by rwa [sameTime a b α ha i x t u ht' hu' he]
  rw [← hf.even n x (turn (α i) t),h₃ hn,h₄ hn']
  exact hx

theorem liftTrace (s : Setup a b p) (ha : Aligned a b α)
    {G : Set Dir} (hg : GoodAngles a b α G)
    {P : ℕ → Dir → ℝ → ℝ} {f : ℕ → Beam} (hf : Lifted a b α G P f)
    (hd : ∀ n t, ContDiffOn ℝ 2 (fun x => f n x t) (free a b)) :
    ∀ n, matchSides a b (f n) := by
  intro n i
  refine ⟨α i,ha i,?_⟩
  intro q hq t
  change Tendsto (fun x => f n x t - f n x (turn (α i) t)) _ _
  by_cases ht : t ∈ G
  · have ht' : transverse a b t := (hg.nice _ ht).ordinary []
    apply tendsto_def.mpr
    intro S hS
    have hh := oneBank a b p α s ha hg hf hd n i q hq t ht S hS
    have hh' := oneBank a b p α s ha hg hf hd n i q hq _ (hg.rev _ ht) S hS
    have he := (footNear a b i q hq t ht').2.1
    filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds,
      hh'.filter_mono nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds] with x hx h h' hx'
    rcases lt_trichotomy (timeAt a b i x t) 0 with hn | hn | hn
    · exact h hn
    · rw [foot,hn,launchZero] at hx'
      exact (hx i (openSegment_subset_segment _ _ _ hx')).elim
    · have hu := h' (by rw [backTime a b α ha i x t ht']; exact neg_lt_zero.mpr hn)
      rw [turnBack,hf.even,hf.even] at hu
      exact hu
  have hu : turn (α i) t ∉ G := fun h => ht (by simpa only [turnTurn] using hg.refl _ h i)
  simp only [hf.bad n _ t ht,hf.bad n _ _ hu,sub_self]
  exact tendsto_const_nhds

def band (R : ℝ) (n : ℕ) (t : Dir) (d : ℝ) : Set Plane :=
  collar p R ∩ {x | |across t x - d| ≤ 2 * scale n}

def areaCap (R : ℝ) := volume.real (Metric.closedBall p (2*R+5))

theorem bandMeas (R : ℝ) (n : ℕ) (t : Dir) (d : ℝ) :
    MeasurableSet (band p R n t d) :=
  (compactCollar p R).measurableSet.inter (isClosed_le (by unfold across; fun_prop)
    continuous_const).measurableSet

theorem fourScale (n : ℕ) : ((4^n : ℕ) : ℝ) * scale n = 1 := by
  simp [scale,inv_pow]

theorem translateAcross (t : Dir) (x : Plane) (d : ℝ) :
    across t (x + d • transverseUnit t) = across t x + d := by
  have h : across t (transverseUnit t) = 1 := by
    simp [across,transverseUnit]
    linarith [unitComponents t]
  rw [acrossAdd,h,mul_one]

theorem transverseNorm (t : Dir) : ‖transverseUnit t‖ = 1 := by
  have hh := EuclideanSpace.real_norm_sq_eq (transverseUnit t)
  rw [Fin.sum_univ_two] at hh
  have hh' : ‖transverseUnit t‖ ^ 2 = 1 := by
    rw [hh]
    simp [transverseUnit]
    linarith [unitComponents t]
  nlinarith [norm_nonneg (transverseUnit t)]

set_option maxHeartbeats 600000 in
theorem bandArea (R : ℝ) (n : ℕ) (t : Dir) (d : ℝ) :
    volume.real (band p R n t d) ≤ areaCap p R * scale n := by
  let K := Fin (4^n)
  let v := fun k : K => (5 * (k.val : ℝ) * scale n) • transverseUnit t
  let T := fun k : K => (fun x => x + v k) ⁻¹' band p R n t d
  have hp := scalePos n
  have sub (k : K) : T k ⊆ Metric.closedBall p (2*R+5) := by
    intro x hx
    have hk : (k.val : ℝ) ≤ ((4^n : ℕ) : ℝ) := Nat.cast_le.mpr k.isLt.le
    have h : ‖v k‖ ≤ 5 := by
      unfold v
      rw [norm_smul,transverseNorm,mul_one,Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hk hp.le,fourScale n]
    have hx' : dist (x + v k) p ≤ 2*R := hx.1.2
    have hv : dist x (x + v k) = ‖v k‖ := by rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    rw [Metric.mem_closedBall]
    linarith [dist_triangle x (x + v k) p]
  have hm (k : K) : MeasurableSet (T k) := (bandMeas p R n t d).preimage
    (measurable_id.add measurable_const)
  have hsep (j k : K) (hj : j.val < k.val) (x : Plane) (hx : x ∈ T j) (hy : x ∈ T k) : False := by
    have hl : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hj
    have he (i : K) (h : x ∈ T i) :
        |across t x + 5 * (i.val : ℝ) * scale n - d| ≤ 2*scale n := by
      rw [← translateAcross]
      exact h.2
    linarith [(abs_le.mp (he j hx)).1,(abs_le.mp (he k hy)).2,
      mul_le_mul_of_nonneg_right hl hp.le]
  have hd : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h|h
    · exact hsep i j h x hx hy
    · exact hsep j i h x hy hx
  have hb : volume (Metric.closedBall p (2*R+5)) ≠ ∞ := measure_closedBall_lt_top.ne
  have h : volume.real (⋃ k, T k) ≤ areaCap p R :=
    measureReal_mono (Set.iUnion_subset sub) hb
  have he (k : K) : volume.real (T k) = volume.real (band p R n t d) := by
    unfold T Measure.real
    rw [measure_preimage_add_right]
  rw [measureReal_iUnion_fintype hd hm (fun k => measure_ne_top_of_subset (sub k) hb)] at h
  simp only [he,Finset.sum_const,Finset.card_univ,K,Fintype.card_fin,nsmul_eq_mul] at h
  apply le_trans _ (mul_le_mul_of_nonneg_right h hp.le)
  rw [mul_comm _ (volume.real _),mul_assoc,fourScale,mul_one]

def Halo (M : ℕ → LineData → Prop) (n : ℕ) (x : Plane) (t : Dir) : Prop :=
  ∃ d, M n (t,d) ∧ |across t x - d| ≤ 2 * scale n

open Classical in
def shade (M : ℕ → LineData → Prop) (n : ℕ) : Beam :=
  fun x t => if Halo M n x t then 1 else 0

theorem shadeRange (M : ℕ → LineData → Prop) (n : ℕ) (x : Plane) (t : Dir) :
    0 ≤ shade M n x t ∧ ‖shade M n x t‖ ≤ 1 := by
  unfold shade
  split <;> simp

section
variable {a b α} {G : Set Dir} {L : ℝ} {M : ℕ → LineData → Prop}
    (hm : Marking a b α G L M)
include hm

theorem haloLabels (n : ℕ) (x : Plane) (t : Dir) :
    Halo M n x t ↔ ∃ j : TipIndex m, ∃ w : List (Fin m),
      M n (t,tipOffset a α (tip a b j) w t) ∧
      |across t x - tipOffset a α (tip a b j) w t| ≤ 2 * scale n := by
  constructor
  · rintro ⟨d,hd,h⟩
    obtain ⟨j,w,_,he⟩ := (cutLabels a b α _).mp (hm.cut n (t,d) hd)
    change d = tipOffset a α (tip a b j) w t at he
    subst d
    exact ⟨j,w,hd,h⟩
  · rintro ⟨j,w,hd,h⟩
    exact ⟨_,hd,h⟩

theorem haloMeas (n : ℕ) : Measurable (Function.uncurry (Halo M n)) := by
  change Measurable fun z : Plane × Dir => Halo M n z.1 z.2
  simp_rw [haloLabels hm]
  apply Measurable.exists
  intro j
  apply Measurable.exists
  intro w
  have h := (tipOffsetCont a α (tip a b j) w).measurable.comp
    (measurable_snd : Measurable (@Prod.snd Plane Dir))
  have hc : Continuous (fun z : Plane × Dir => across z.2 z.1) := by
    unfold across velocity
    fun_prop
  exact ((hm.borel n).comp (measurable_snd.prodMk h)).and
    ((continuous_abs.measurable.comp (hc.measurable.sub h)).le' measurable_const)

theorem shadeMeas (n : ℕ) : Measurable (Function.uncurry (shade M n)) := by
  classical
  exact Measurable.ite (haloMeas hm n).setOf measurable_const measurable_const

theorem shadeInt (n : ℕ) (x : Plane) : Integrable (shade M n x) circleLaw := by
  let : IsFiniteMeasure circleLaw := by unfold circleLaw; infer_instance
  exact (integrable_const (μ := circleLaw) (1 : ℝ)).mono'
    ((shadeMeas hm n).comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun t => (shadeRange M n x t).2)

theorem shadeProd (p : Plane) (R : ℝ) (n : ℕ) :
    Integrable (Function.uncurry (shade M n)) ((volume.restrict (collar p R)).prod circleLaw) := by
  let : IsFiniteMeasure circleLaw := by unfold circleLaw; infer_instance
  let : IsFiniteMeasure (volume.restrict (collar p R)) :=
    isFiniteMeasure_restrict.mpr (compactCollar p R).measure_lt_top.ne
  exact (integrable_const (1 : ℝ)).mono' (shadeMeas hm n).aestronglyMeasurable
    (ae_of_all _ fun z => (shadeRange M n z.1 z.2).2)

theorem shadeArea (p : Plane) (R : ℝ) (n : ℕ) (t : Dir)
    (h : {d : ℝ | Cut a b α (t,d)}.Finite) :
    (∫ x in collar p R, shade M n x t) ≤
      ({d : ℝ | Cut a b α (t,d)}.ncard : ℝ) * (areaCap p R * scale n) := by
  let T := {x | Halo M n x t}
  have ht : MeasurableSet T := ((haloMeas hm n).comp measurable_prodMk_right).setOf
  have he : (fun x => shade M n x t) = T.indicator (fun _ => (1 : ℝ)) := by
    classical
    ext x
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx,shade,if_pos (show Halo M n x t from hx)]
    · rw [Set.indicator_of_notMem hx,shade,if_neg (show ¬ Halo M n x t from hx)]
  rw [he,setIntegral_indicator ht,setIntegral_const,smul_eq_mul,mul_one]
  have hs : collar p R ∩ T ⊆ ⋃ d ∈ h.toFinset, band p R n t d := by
    rintro x ⟨hx,d,hd,hx'⟩
    exact Set.mem_biUnion (h.mem_toFinset.mpr (hm.cut n _ hd)) ⟨hx,hx'⟩
  have hc : (⋃ d ∈ h.toFinset, band p R n t d) ⊆ collar p R := by
    intro x hx
    obtain ⟨d,_,hx'⟩ := Set.mem_iUnion₂.mp hx
    exact hx'.1
  have hne : volume (⋃ d ∈ h.toFinset, band p R n t d) ≠ ∞ :=
    measure_ne_top_of_subset hc (compactCollar p R).measure_lt_top.ne
  refine (measureReal_mono hs hne).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _d ∈ h.toFinset, areaCap p R * scale n :=
      Finset.sum_le_sum fun d _ => bandArea p R n t d
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card _ h]

end

def shadeMass (R : ℝ) (M : ℕ → LineData → Prop) (n : ℕ) :=
  ∫ x in collar p R, ∫ t, shade M n x t ∂circleLaw

theorem shadeSmall (hc : Counts a b α) {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} (hm : Marking a b α G L M) (R : ℝ) :
    Tendsto (fun n => shadeMass p R M n / scale n) atTop (𝓝 0) := by
  let : IsFiniteMeasure circleLaw := by unfold circleLaw; infer_instance
  obtain ⟨B,hB,hb⟩ := cutBudget a b α hc
  let F := fun n t => (∫ x in collar p R, shade M n x t) / scale n
  have he (n : ℕ) : shadeMass p R M n / scale n = ∫ t, F n t ∂circleLaw := by
    unfold shadeMass F
    rw [integral_integral_swap (shadeProd hm p R n),integral_div]
  have hi (n : ℕ) : Integrable (F n) circleLaw :=
    (shadeProd hm p R n).integral_prod_right.div_const _
  have hd (n : ℕ) : ∀ᵐ t ∂circleLaw, ‖F n t‖ ≤ B t * areaCap p R := by
    filter_upwards [hs.angles.full,hb] with t ht h
    have hn : 0 ≤ ∫ x in collar p R, shade M n x t :=
      integral_nonneg fun _ => (shadeRange _ _ _ _).1
    have hp := scalePos n
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F n t from div_nonneg hn hp.le)]
    apply (div_le_iff₀ hp).mpr
    rw [mul_assoc]
    exact (shadeArea hm p R n t (hs.angles.nice _ ht).finite).trans
      (mul_le_mul_of_nonneg_right h (mul_nonneg measureReal_nonneg hp.le))
  have hv : ∀ᵐ t ∂circleLaw, Tendsto (fun n => F n t) atTop (𝓝 0) := by
    filter_upwards [hm.vanish] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [ht] with n hn
    have hz (x : Plane) : shade M n x t = 0 := by
      rw [shade,if_neg (show ¬ Halo M n x t from fun ⟨d,hd,_⟩ => hn d hd)]
    simp [F,hz]
  simp_rw [he]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (μ := circleLaw) (F := F) (f := fun _ => (0 : ℝ)) _
    (fun n => (hi n).aestronglyMeasurable) (hB.mul_const (areaCap p R)) hd hv

theorem radialOut {R : ℝ} (hR : ∀ i, segment ℝ (a i) (b i) ⊆ Metric.ball p R)
    (x : Plane) (hx : R ≤ dist x p) (t : Dir) (ht : transverse a b t)
    (h : 0 ≤ ⟪x-p,velocity t⟫_ℝ) : Outward a b α [] x t := by
  rw [Outward]
  refine ⟨ht,?_⟩
  intro d hd i hi
  have he : dist x p ≤ dist (launch x t d) p := by
    rw [dist_eq_norm,dist_eq_norm,launch,show x + d • velocity t - p = x-p + d • velocity t by abel]
    have h' := norm_add_sq_real (x-p) (d • velocity t)
    rw [real_inner_smul_right] at h'
    nlinarith only [h',norm_nonneg (x-p+d • velocity t),mul_nonneg hd.le h,
      sq_nonneg ‖d • velocity t‖]
  exact (Metric.mem_ball.mp (hR i hi)).not_ge (hx.trans he)

theorem exteriorTail {R : ℝ} (hR : ∀ i, segment ℝ (a i) (b i) ⊆ Metric.ball p R)
    (x : Plane) (hx : R ≤ dist x p) (t : Dir) (ht : transverse a b t) :
    Outward a b α [] x (back t) ∨ Outward a b α [] x t := by
  rcases le_total ⟪x-p,velocity t⟫_ℝ 0 with h|h
  · exact Or.inl (radialOut a b p α hR x hx _ (transBack a b _ ht)
      (by rw [backVelocity,inner_neg_right]; exact neg_nonneg.mpr h))
  · exact Or.inr (radialOut a b p α hR x hx t ht h)

theorem uncovered (s : Setup a b p)
    {G : Set Dir} {L : ℝ} {M : ℕ → LineData → Prop}
    {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} (hp : Profiles a b α G L M C P)
    {f : ℕ → Beam} (hf : Lifted a b α G P f)
    (n : ℕ) (x : Plane) (hx : x ∈ free a b) (t : Dir) (ht : t ∈ G)
    (ho : Outward a b α [] x (back t)) (hn : ¬ Halo M n x t) :
    (fun y => f n y t) =ᶠ[𝓝 x] (fun _ => 0) := by
  have hc : Continuous (across t) := by unfold across; fun_prop
  filter_upwards [(openFree a b).mem_nhds hx,stableFreeOut a b p α s [] x _ hx ho,
    (hc.tendsto x).eventually (Metric.ball_mem_nhds _ (scalePos n))] with y hy hy' hd
  rw [hf.chart n y hy t ht [] hy']
  change P n t (across t y) = 0
  by_contra h
  obtain ⟨d,hm,hd'⟩ := hp.support n t ht _ h
  rw [Real.dist_eq] at hd
  exact hn ⟨d,hm,abs_le.mpr (by constructor <;> linarith [(abs_lt.mp hd).1,
    (abs_lt.mp hd).2,(abs_le.mp hd').1,(abs_le.mp hd').2])⟩

theorem costCover (s : Setup a b p) {R : ℝ} (hR : ∀ i, segment ℝ (a i) (b i) ⊆ Metric.ball p R)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L) {M : ℕ → LineData → Prop}
    {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} (hp : Profiles a b α G L M C P)
    {f : ℕ → Beam} (hf : Lifted a b α G P f)
    (hb : ∀ n x, x ∈ free a b → ∀ t, ‖dxBeam (f n) x t‖ ≤ C / scale n)
    (n : ℕ) (x : Plane) (hx : x ∈ collar p R) (t : Dir) (ht : t ∈ G) :
    cost (scale n) (f n) x t ≤ (1+C^2) * (shade M n x t + shade M n x (back t)) := by
  have hxf : x ∈ free a b := fun i hi => (Metric.mem_ball.mp (hR i hi)).not_ge hx.1
  have hu : cost (scale n) (f n) x t ≤ 1+C^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hf.bounded n x t) 2
    have hp := scalePos n
    have he := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hb n x hxf t) 2) (sq_nonneg (scale n))
    rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne')] at he
    unfold cost
    linarith
  have h₁ := (shadeRange M n x t).1
  have h₂ := (shadeRange M n x (back t)).1
  by_cases hh : Halo M n x t ∨ Halo M n x (back t)
  · have h : 1 ≤ shade M n x t + shade M n x (back t) := by
      rcases hh with hh | hh
      · rw [show shade M n x t = 1 by rw [shade,if_pos hh]]
        linarith
      · rw [show shade M n x (back t) = 1 by rw [shade,if_pos hh]]
        linarith
    exact hu.trans (le_mul_of_one_le_right (by positivity) h)
  have hz : (fun y => f n y t) =ᶠ[𝓝 x] (fun _ => 0) := by
    rcases exteriorTail a b p α hR x hx.1 t ((hs.angles.nice _ ht).ordinary []) with ho|ho
    · exact uncovered a b p α s hp hf n x hxf t ht ho (fun h => hh (Or.inl h))
    · have h := uncovered a b p α s hp hf n x hxf _ (hs.angles.rev _ ht)
        (by rwa [backBack]) (fun h => hh (Or.inr h))
      exact h.mono fun y hy => (hf.even n y t).symm.trans hy
  have hd : dxBeam (f n) x t = 0 := hz.fderiv_eq.trans (fderiv_const_apply _)
  simp only [cost,show f n x t = 0 from hz.self_of_nhds,hd,norm_zero,abs_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
  exact mul_nonneg (by positivity) (add_nonneg h₁ h₂)

set_option maxHeartbeats 600000 in
theorem angleCover {g F : Dir → ℝ} {K : ℝ} (hi : Integrable F circleLaw) (hj : Integrable g circleLaw)
    (h : ∀ᵐ t ∂circleLaw, F t ≤ K * (g t + g (back t))) :
    (∫ t, F t ∂circleLaw) ≤ 2*K * ∫ t, g t ∂circleLaw := by
  have hb : Integrable (g ∘ back) circleLaw := backLaw.integrable_comp_of_integrable hj
  have he : MeasurableEmbedding back :=
    backLaw.measurable.measurableEmbedding fun t u h' => by
      simpa only [backBack] using congrArg back h'
  have h' : Integrable (fun t => K * (g t + g (back t))) circleLaw := (hj.add hb).const_mul K
  refine (integral_mono_ae hi h' h).trans_eq ?_
  have hb' : Integrable (fun t => g (back t)) circleLaw := hb
  rw [integral_const_mul,integral_add hj hb',backLaw.integral_comp he g]
  ring

theorem massBound (s : Setup a b p) {R : ℝ} (hR : ∀ i, segment ℝ (a i) (b i) ⊆ Metric.ball p R)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} (hm : Marking a b α G L M)
    {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} (hp : Profiles a b α G L M C P)
    {f : ℕ → Beam} (hf : Lifted a b α G P f)
    (hd : ∀ n t, ContDiffOn ℝ 2 (fun x => f n x t) (free a b))
    (hb : ∀ n x, x ∈ free a b → ∀ t, ‖dxBeam (f n) x t‖ ≤ C / scale n) (n : ℕ) :
    weight p R (scale n) (f n) ≤ 2 * (1+C^2) * shadeMass p R M n := by
  let : IsFiniteMeasure circleLaw := by unfold circleLaw; infer_instance
  have hsub : collar p R ⊆ free a b := fun x hx i hi => (Metric.mem_ball.mp (hR i hi)).not_ge hx.1
  have h : Mild a b (f n) :=
    ⟨fun _ _ => (hf.borel n).comp measurable_prodMk_left,fun t => (hd n t).of_le (by norm_num),
      ⟨1,fun x _ t => hf.bounded n x t⟩,⟨_,hb n⟩⟩
  obtain ⟨hi,he⟩ := weightIntegral hsub h (scale n)
  rw [he,shadeMass,← integral_const_mul]
  refine setIntegral_mono_on hi ((shadeProd hm p R n).integral_prod_left.const_mul _)
    (compactCollar p R).measurableSet ?_
  intro x hx
  exact angleCover (costIntegral h _ _ (hsub hx)).1 (shadeInt hm n x)
    (hs.angles.full.mono fun t ht => costCover a b p α s hR hs hp hf hb n x hx t ht)

theorem liftSmall (s : Setup a b p) (hc : Counts a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} (hm : Marking a b α G L M)
    {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} (hp : Profiles a b α G L M C P)
    {f : ℕ → Beam} (hf : Lifted a b α G P f)
    (hd : ∀ n t, ContDiffOn ℝ 2 (fun x => f n x t) (free a b))
    (hb : ∀ n x, x ∈ free a b → ∀ t, ‖dxBeam (f n) x t‖ ≤ C / scale n) :
    ∃ R, 0 < R ∧ (∀ i, segment ℝ (a i) (b i) ⊆ Metric.ball p R) ∧
    Tendsto (fun n => (sizeSq p R (f n) + scale n ^ 2 * gradSq p R (f n)) /
      scale n) atTop (𝓝 0) := by
  let R := L + ‖p‖ + 1
  have hR : 0 < R := by unfold R; linarith [hs.positive,norm_nonneg p]
  have h : ∀ i, segment ℝ (a i) (b i) ⊆ Metric.ball p R := by
    intro i x hx
    have hy := Metric.mem_ball.mp (hs.covers i hx)
    rw [dist_zero_right] at hy
    rw [Metric.mem_ball,dist_eq_norm]
    unfold R
    linarith [norm_sub_le x p]
  refine ⟨R,hR,h,?_⟩
  have hu := (shadeSmall a b p α hc hs hm R).const_mul (2 * (1+C^2))
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · exact fun n => div_nonneg (weightPos p R _ _) (scalePos n).le
  intro n
  change weight p R (scale n) (f n) / scale n ≤ 2 * (1+C^2) * (shadeMass p R M n / scale n)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (massBound a b p α s h hs hm hp hf hd hb n) (scalePos n).le

theorem liftProfiles (s : Setup a b p) (ha : Aligned a b α) (hc : Counts a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    {M : ℕ → LineData → Prop} (hm : Marking a b α G L M)
    {C : ℝ} {P : ℕ → Dir → ℝ → ℝ} (hp : Profiles a b α G L M C P)
    (hn : ∀ w t, ¬ Outward a b α w p t) : ∃ R D f, Raw a b p R D f := by
  obtain ⟨f,hf⟩ := makeLift a b p α s ha hs hm hp
  obtain ⟨hd,hb,hb',hf'⟩ := liftSmooth a b p α s hs hp hf
  obtain ⟨R,hR,hc',he⟩ := liftSmall a b p α s hc hs hm hp hf hd hb
  refine ⟨R,C,f,hR,hc',hp.positive,hf.borel,hd,?_,hf.bounded,hb,hb',
    liftTrace a b p α s ha hs.angles hf hd,hf',he⟩
  exact fun n t => (hf.flat n p s.source t (fun w => hn w t)
    (fun w => hn w (back t))).self_of_nhds

theorem smoothStrips (s : Setup a b p) (ha : Aligned a b α) (hc : Counts a b α)
    {G : Set Dir} {L : ℝ} (hs : Strips a b α G L)
    (hn : ∀ w t, ¬ Outward a b α w p t) : ∃ R C f, Raw a b p R C f := by
  obtain ⟨M,hm⟩ := makeMarks a b p α s ha hc hs
  obtain ⟨C,P,hp⟩ := makeProfiles a b p α s ha hs hm
  exact liftProfiles a b p α s ha hc hs hm hp hn

theorem rawFields (s : Setup a b p) (ha : Aligned a b α) (hc : Counts a b α)
    (hn : ∀ w t, ¬ Outward a b α w p t) : ∃ R C f, Raw a b p R C f := by
  obtain ⟨G,L,hs⟩ := decompose a b p α s ha hc
  exact smoothStrips a b p α s ha hc hs hn

theorem trimBound {a b : Fin m → Plane} {p : Plane} {R C M : ℝ} {f : ℕ → Beam}
    {g : Plane → ℝ} (hf : Raw a b p R C f) (hg : Window p R M g) (n : ℕ) :
    weight p R (scale n) (trim g (f n)) + weight p R (scale n) (drift (trim g (f n))) ≤
    6 * M ^ 2 * weight p R (scale n) (f n) := by
  have F := trimmedFields hf hg
  have H : Mild a b (f n) :=
    ⟨fun _ _ => (hf.borel n).comp measurable_prodMk_left,
      fun t => (hf.smooth n t).of_le (by norm_num),
      ⟨1, fun x _ t => hf.bounded n x t⟩, ⟨_, hf.first n⟩⟩
  have hM := hg.large
  have hM' : 0 < M := by linarith
  rw [show 6 * M ^ 2 * weight p R (scale n) (f n) =
    3 * M ^ 2 * weight p R (scale n) (f n) + 3 * M ^ 2 * weight p R (scale n) (f n) by ring]
  apply add_le_add
  · apply weightMono _ (collarFree F) H (mildField F n)
    intro x hx t
    exact costProduct (scalePos n) (scaleSmall n) g EventuallyEq.rfl
      (hg.smooth.differentiable (by norm_num) x) (H.atDx x hx t).differentiableAt
      ((hg.bounded x).trans hM) (hg.first x)
  · apply weightMono _ (collarFree F) H (mildDrift F n)
    intro x hx t
    let L := ContinuousLinearMap.apply ℝ ℝ (velocity t)
    have hL : ‖L‖ ≤ 1 := by
      apply L.opNorm_le_bound zero_le_one
      intro z
      change ‖z (velocity t)‖ ≤ 1 * ‖z‖
      simpa only [unitVelocity, mul_one, one_mul] using z.le_opNorm (velocity t)
    have hd : ContDiff ℝ 1 (fderiv ℝ g) := hg.smooth.fderiv_right (by norm_num)
    have he := L.hasFDerivAt.comp x ((hd.differentiable (by norm_num) x).hasFDerivAt)
    apply costProduct (scalePos n) (scaleSmall n) (L ∘ fderiv ℝ g) _
      he.differentiableAt (H.atDx x hx t).differentiableAt
    · exact (L.le_opNorm _).trans ((mul_le_mul hL (hg.first x) (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul]))
    · rw [he.fderiv]
      exact (L.opNorm_comp_le _).trans ((mul_le_mul hL (hg.second x)
        (norm_nonneg (fderiv ℝ (fderiv ℝ g) x)) zero_le_one).trans
        (by rw [one_mul]))
    · filter_upwards [(openFree a b).mem_nhds hx] with y hy
      exact trimDrift hf hg n y hy t

theorem weightSplit (R r E : ℝ) (f h : Beam) (hr : 0 < r)
    (hle : weight p R r f + weight p R r h ≤ E * r) :
    sizeSq p R f + sizeSq p R h ≤ E * r ∧ gradSq p R f + gradSq p R h ≤ E / r := by
  have h₁ := sizeSqNonneg p R f
  have h₂ := sizeSqNonneg p R h
  have h₃ := mul_nonneg (sq_nonneg r) (gradSqNonneg p R f)
  have h₄ := mul_nonneg (sq_nonneg r) (gradSqNonneg p R h)
  unfold weight at hle
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ hr]
  apply le_of_mul_le_mul_right _ hr
  linarith only [h₁, h₂, hle]

theorem cutFields (_s : Setup a b p) {R C : ℝ} {f : ℕ → Beam} (hf : Raw a b p R C f) :
    ∃ D u e, Fields a b p R D u ∧ smallExterior p R u e := by
  obtain ⟨M,g,hg⟩ := makeWindow p R hf.radius
  let e := fun n => Real.sqrt (6 * M ^ 2 * (weight p R (scale n) (f n) / scale n))
  refine ⟨_, _, e, trimmedFields hf hg, fun n => Real.sqrt_nonneg _, ?_, ?_⟩
  · simpa only [e, weight, mul_zero, Real.sqrt_zero] using
      (hf.small.const_mul (6 * M ^ 2)).sqrt
  · intro n
    have hr := scalePos n
    apply weightSplit p R _ _ _ _ hr
    have hw := weightPos p R (scale n) (f n)
    unfold e
    rw [Real.sq_sqrt (by positivity), ← mul_div_assoc, div_mul_cancel₀ _ hr.ne']
    exact trimBound hf hg n

theorem flatRegular (s : Setup a b p) :
    ∃ α w t, Aligned a b α ∧ Outward a b α w p t := by
  obtain ⟨α, ha⟩ := existsAligned a b p s
  by_contra h
  obtain ⟨R, C, f, hf⟩ := rawFields a b p α s ha (countPaths a b p α s ha)
    (fun w t ht => h ⟨α, w, t, ha, ht⟩)
  obtain ⟨D, u, e, F, E⟩ := cutFields a b p s hf
  obtain ⟨K, hK, H⟩ := modeEstimate a b p s F E
  obtain ⟨c, hc, lower⟩ := capacity a b p s F
  have upper := almostOrthogonal (correlations a b u) e K hK E.2.1 H
  obtain ⟨N, hl, hu⟩ := (lower.and (upper.eventually_lt_const hc)).exists
  exact (not_lt_of_ge hl) hu

end Geometry

end

end MirrorEscape

namespace Mixed

open OMA.S_mo_449522_c2 MeasureTheory Filter
open scoped Topology InnerProductSpace

noncomputable section

abbrev XY := ℝ × ℝ

def strip : Set XY := {z | z.1 < z.2 ∧ z.2 < z.1 + 2 * Real.pi}

def orient (rev : Bool) (z : XY) : XY := if rev then z.swap else z

def narrow (q : ℝ) (S : Set XY) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, |z.1 - w.1| ≤ q * |z.2 - w.2|

def tube (r : ℝ) (S : Set XY) : Set XY := {z | ∃ w ∈ S, dist z w ≤ r}

def thin (U : Set XY) (q A : ℝ) (bad : ℝ → Set XY) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset (Set XY),
    (∀ S ∈ F, IsCompact S ∧ narrow q S) ∧
    (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ V : Set XY,
      MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (ε*r) ∧
      ∀ z ∈ U, z ∈ bad r → z ∈ V ∨ ∃ S ∈ F, z ∈ tube (A*r) S

def graphOn (q r : ℝ) (z : XY) (f : ℝ → ℝ) : Prop :=
  f z.2 = z.1 ∧ ∀ u v : ℝ, |u-z.2| ≤ r → |v-z.2| ≤ r →
    |f u - f v| ≤ q * |u-v|

def lineGraph (r : ℝ) (z : XY) (f : ℝ → ℝ) : Set XY :=
  {w | |w.2-z.2| ≤ r ∧ w.1 = f w.2}

def hasLeaf (E P : Set XY) (rev : Bool) (q r : ℝ) (z : XY) : Prop :=
  ∃ f, graphOn q r (orient rev z) f ∧
    ∀ w, orient rev w ∈ lineGraph r (orient rev z) f →
      (z ∈ E → w ∈ (if rev then P else E)) ∧
      (z ∉ E → w ∉ (if rev then E else P))

structure LocalData (E P U : Set XY) (q A : ℝ) (bad : Bool → ℝ → Set XY) : Prop where
  slope : 0 ≤ q
  strict : q < 1
  width : 0 < A
  small : ∀ rev, thin (orient rev '' U) q A (bad rev)
  curves : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ rev, ∀ z ∈ U, orient rev z ∉ bad rev r →
    hasLeaf E P rev q r z

def Charts (E P : Set XY) : Prop :=
  IsOpen E ∧ E ⊆ strip ∧ ∀ z ∈ strip, ∃ l : ℝ, 0 < l ∧
    ∃ q A bad, LocalData E P (Metric.ball z l) q A bad

def full (E : Set XY) : Prop := volume (strip \ E) = 0

def Pencil (S : Set XY) : Prop :=
  ∃ z ∈ strip, ∃ q r : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 < r ∧
    ∃ f, graphOn q r z.swap f ∧ ∀ w : XY, w.swap ∈ lineGraph r z.swap f → w ∈ S

def mismatch (E : Set XY) (v : XY) : Set XY :=
  {z | ¬ (z ∈ E ↔ z + v ∈ E)}

def quiet (E U : Set XY) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v : XY, ‖v‖ ≤ r →
    volume (U ∩ mismatch E v) ≤ ENNReal.ofReal (ε*r)

theorem coordDiff {z w : XY} {r : ℝ} :
    dist z w ≤ r ↔ |z.1-w.1| ≤ r ∧ |z.2-w.2| ≤ r := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]

theorem inWindow {x y r : ℝ} : x ∈ Set.Icc (y-r) (y+r) ↔ |x-y| ≤ r := by
  rw [Set.mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem graphOn.cont {z : XY} {f : ℝ → ℝ} {q r : ℝ} (h : graphOn q r z f)
    (hq : 0 ≤ q) : ContinuousOn f (Set.Icc (z.2-r) (z.2+r)) := by
  have hl : LipschitzOnWith ⟨q,hq⟩ f (Set.Icc (z.2-r) (z.2+r)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact h.2 x y (inWindow.mp hx) (inWindow.mp hy)
  exact hl.continuousOn

theorem graphOn.rangeBound {z : XY} {f : ℝ → ℝ} {q r d y : ℝ}
    (h : graphOn q r z f) (hq : 0 ≤ q) (hd : |z.1-y| + q*r ≤ d)
    (hr : 0 ≤ r) :
    Set.MapsTo f (Set.Icc (z.2-r) (z.2+r)) (Set.Icc (y-d) (y+d)) := by
  intro x hx
  have hx' := inWindow.mp hx
  have h' := h.2 x z.2 hx' (by simpa using hr)
  rw [h.1] at h'
  apply inWindow.mpr
  linarith only [abs_sub_le (f x) z.1 y, h', mul_le_mul_of_nonneg_left hx' hq, hd]

theorem graphMeet {z w : XY} {f g : ℝ → ℝ} {q r : ℝ}
    (hf : graphOn q r z f) (hg : graphOn q r w.swap g)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hd : dist z w + q*r ≤ r) :
    ∃ u : XY, u ∈ lineGraph r z f ∧ u.swap ∈ lineGraph r w.swap g := by
  have h := coordDiff.mp (le_refl (dist z w))
  have h₁ := hf.rangeBound (y := w.1) (d := r) hq (by linarith [h.1]) hr
  have h₂ := hg.rangeBound (y := z.2) (d := r) hq (by
    change |w.2-z.2| + q*r ≤ r
    rw [abs_sub_comm]
    linarith [h.2]) hr
  have ha : z.2-r ≤ z.2+r := by linarith
  have hc : ContinuousOn (fun x => g (f x) - x) (Set.Icc (z.2-r) (z.2+r)) :=
    ((hg.cont hq).comp (hf.cont hq) h₁).sub continuous_id.continuousOn
  have hl := h₂ (h₁ (show z.2-r ∈ Set.Icc (z.2-r) (z.2+r) from ⟨le_rfl,ha⟩))
  have hu := h₂ (h₁ (show z.2+r ∈ Set.Icc (z.2-r) (z.2+r) from ⟨ha,le_rfl⟩))
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc' ha hc
    (show (0 : ℝ) ∈ Set.Icc (g (f (z.2+r)) - (z.2+r)) (g (f (z.2-r)) - (z.2-r))
      from ⟨sub_nonpos.mpr hu.2, sub_nonneg.mpr hl.1⟩)
  exact ⟨(f x,x), ⟨inWindow.mp hx,rfl⟩, ⟨inWindow.mp (h₁ hx),(sub_eq_zero.mp hfx).symm⟩⟩

theorem graphOn.shrink {z w : XY} {f : ℝ → ℝ} {q Q r R : ℝ}
    (h : graphOn q R z f) (hQ : q ≤ Q) (hw : w.1 = f w.2)
    (hd : |w.2-z.2| + r ≤ R) : graphOn Q r w f := by
  refine ⟨hw.symm, fun x y hx hy => ?_⟩
  exact (h.2 x y (by linarith only [hx, hd, abs_sub_le x w.2 z.2])
    (by linarith only [hy, hd, abs_sub_le y w.2 z.2])).trans
      (mul_le_mul_of_nonneg_right hQ (abs_nonneg _))

theorem graphShift {z w u : XY} {f : ℝ → ℝ} {r R : ℝ}
    (hd : |w.2-z.2| + r ≤ R) (hu : u ∈ lineGraph r w f) :
    u ∈ lineGraph R z f :=
  ⟨by linarith only [hu.1, hd, abs_sub_le u.2 w.2 z.2], hu.2⟩

theorem differentLeaves {E P : Set XY} {z w : XY} {q r : ℝ}
    (hf : hasLeaf E P false q r z) (hg : hasLeaf E P true q r w)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hd : dist z w + q*r ≤ r) :
    z ∈ E ↔ w ∈ E := by
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  obtain ⟨u,hu,hu'⟩ := graphMeet (z := z) (w := w) hf hg hq hr hd
  have a := hf' u hu
  have b := hg' u hu'
  constructor
  · intro hz
    by_contra hw
    exact (b.2 hw) (a.1 hz)
  · intro hw
    by_contra hz
    exact (a.2 hz) (b.1 hw)

theorem closeArc {S : Set XY} {q r : ℝ} (hq : 0 ≤ q) (hs : narrow q S)
    {z w : XY} (hz : z ∈ tube r S) (hw : w ∈ tube r S) :
    |z.1-w.1| ≤ q * |z.2-w.2| + 2*(1+q)*r := by
  obtain ⟨a,ha,ha'⟩ := hz
  obtain ⟨b,hb,hb'⟩ := hw
  obtain ⟨ha₁,ha₂⟩ := coordDiff.mp ha'
  obtain ⟨hb₁,hb₂⟩ := coordDiff.mp hb'
  have h : |a.2-b.2| ≤ |z.2-w.2| + 2*r := by
    rw [abs_sub_comm] at ha₂
    linarith only [abs_sub_le a.2 z.2 b.2, abs_sub_le z.2 w.2 b.2, ha₂, hb₂]
  rw [abs_sub_comm] at hb₁
  linarith only [hs a ha b hb, mul_le_mul_of_nonneg_left h hq, ha₁, hb₁,
    abs_sub_le z.1 a.1 w.1, abs_sub_le a.1 b.1 w.1]

theorem twoTubes {S T : Set XY} {q r : ℝ} (hq : 0 ≤ q) (hQ : q < 1)
    (hs : narrow q S) (ht : narrow q T) {z w : XY}
    (hz : z ∈ tube r S) (hw : w ∈ tube r S)
    (hz' : z.swap ∈ tube r T) (hw' : w.swap ∈ tube r T) :
    dist z w ≤ 2*(1+q)*r/(1-q) := by
  have a := closeArc hq hs hz hw
  have b : |z.2-w.2| ≤ q * |z.1-w.1| + 2*(1+q)*r := closeArc hq ht hz' hw'
  rw [le_div_iff₀ (sub_pos.mpr hQ), Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases le_total |z.1-w.1| |z.2-w.2| with h|h
  · rw [max_eq_right h]
    linarith only [b,mul_le_mul_of_nonneg_left h hq]
  · rw [max_eq_left h]
    linarith only [a,mul_le_mul_of_nonneg_left h hq]

def smallArea (B : ℝ → Set XY) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), volume (B r) ≤ ENNReal.ofReal (ε*r)

theorem areaPair {U V : Set XY} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : volume U ≤ ENNReal.ofReal x) (hv : volume V ≤ ENNReal.ofReal y) :
    volume (U ∪ V) ≤ ENNReal.ofReal (x+y) := by
  rw [ENNReal.ofReal_add hx hy]
  exact (measure_union_le _ _).trans (add_le_add hu hv)

theorem smallArea.union {B C : ℝ → Set XY} (hb : smallArea B) (hc : smallArea C) :
    smallArea (fun r => B r ∪ C r) := by
  intro ε he
  filter_upwards [hb _ (half_pos he),hc _ (half_pos he),self_mem_nhdsWithin] with r h₁ h₂ hr
  change 0 < r at hr
  have t := areaPair (by positivity) (by positivity) h₁ h₂
  rwa [show ε/2*r + ε/2*r = ε*r by ring] at t

theorem smallArea.finite {ι : Type} (F : Finset ι) (B : ι → ℝ → Set XY)
    (hb : ∀ i ∈ F, smallArea (B i)) : smallArea (fun r => ⋃ i ∈ F, B i r) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro ε he
    simp
  | @insert i F hi ih =>
    have h := (hb i (by simp)).union (ih fun j hj => hb j (by simp [hj]))
    simpa only [Finset.set_biUnion_insert] using h

theorem squareArea (z : XY) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall z r) = ENNReal.ofReal (4*r^2) := by
  rcases z with ⟨x,y⟩
  rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
    Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity), show 2*r*(2*r) = 4*r^2 by ring]

theorem smallDiameter {B : ℝ → Set XY} (D : ℝ) (hd : 0 ≤ D)
    (h : ∀ r, 0 < r → ∀ z ∈ B r, ∀ w ∈ B r, dist z w ≤ D*r) : smallArea B := by
  intro ε he
  have hp : 0 < 4*D^2+1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos he hp)] with r hr
  obtain ⟨hr,hlt⟩ := hr
  by_cases hn : (B r).Nonempty
  · obtain ⟨w,hw⟩ := hn
    have hs : B r ⊆ Metric.closedBall w (D*r) := fun z hz => h r hr z hz w hw
    refine (measure_mono hs).trans ?_
    rw [squareArea w (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hp).mp hlt).le hr.le
    nlinarith only [hh,sq_nonneg r]
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]

theorem smallCross {S T : Set XY} {q A : ℝ} (hq : 0 ≤ q) (hQ : q < 1)
    (ha : 0 ≤ A) (hs : narrow q S) (ht : narrow q T) :
    smallArea (fun r => {z : XY | z ∈ tube (A*r) S ∧ z.swap ∈ tube (A*r) T}) := by
  have hp : 0 < 1-q := sub_pos.mpr hQ
  apply smallDiameter (2*(1+q)*A/(1-q)) (by positivity)
  intro r hr z hz w hw
  rw [div_mul_eq_mul_div, mul_assoc (2*(1+q))]
  exact twoTubes hq hQ hs ht hz.1 hw.1 hz.2 hw.2

theorem tubeMono {r R : ℝ} {z : XY} {S : Set XY} (h : r ≤ R)
    (hz : z ∈ tube r S) : z ∈ tube R S := by
  obtain ⟨w,hw,hd⟩ := hz
  exact ⟨w,hw,hd.trans h⟩

theorem narrowMono {q Q : ℝ} {S : Set XY} (h : q ≤ Q) (hs : narrow q S) : narrow Q S :=
  fun z hz w hw => (hs z hz w hw).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem graphNarrow {q r : ℝ} {z : XY} {f : ℝ → ℝ} (h : graphOn q r z f) :
    narrow q (lineGraph r z f) := by
  intro x hx y hy
  rw [hx.2,hy.2]
  exact h.2 _ _ hx.1 hy.1

theorem thin.transverse {U T : Set XY} {q A Q : ℝ} {bad : ℝ → Set XY}
    (h : thin U q A bad) (hQ : 0 ≤ Q) (hlt : Q < 1) (hle : q ≤ Q)
    (ht : narrow Q T) :
    smallArea (fun r => {z : XY | z ∈ U ∧ z ∈ bad r ∧ z.swap ∈ tube r T}) := by
  intro ε he
  obtain ⟨F,hF,_,hv⟩ := h _ (half_pos he)
  let M := max A 1
  let W := fun (S : Set XY) (r : ℝ) => {z : XY | z ∈ tube (M*r) S ∧ z.swap ∈ tube (M*r) T}
  have hm : 1 ≤ M := le_max_right _ _
  have hW := smallArea.finite F W (fun S hs => smallCross hQ hlt
    (show 0 ≤ M by linarith) (narrowMono hle (hF S hs).2) ht)
  filter_upwards [hv,hW _ (half_pos he),self_mem_nhdsWithin] with r hvr hw hr
  change 0 < r at hr
  obtain ⟨V,_,hV,hsub⟩ := hvr
  have hp := areaPair (by positivity) (by positivity) hV hw
  rw [show ε/2*r + ε/2*r = ε*r by ring] at hp
  refine (measure_mono ?_).trans hp
  intro z hz
  rcases hsub z hz.1 hz.2.1 with h'|⟨S,hs,hs'⟩
  · exact Or.inl h'
  · refine Or.inr (Set.mem_iUnion₂.mpr ⟨S,hs,?_,?_⟩)
    · exact tubeMono (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le) hs'
    · exact tubeMono (by nlinarith) hz.2.2

theorem bandLower (x : ℝ) (f : ℝ → ℝ) {a r : ℝ} (ha : 0 ≤ a) (V : Set XY)
    (h : ∀ u v : ℝ, |u-x| ≤ a → |v-f u| ≤ r → (u,v) ∈ V) :
    ENNReal.ofReal (4*a*r) ≤ volume V := by
  let U := toMeasurable volume V
  let g := fun u : ℝ => volume (Prod.mk u ⁻¹' U)
  have hl : ∀ u ∈ Metric.closedBall x a, ENNReal.ofReal (2*r) ≤ g u := by
    intro u hu
    rw [← Real.volume_closedBall (f u)]
    exact measure_mono (fun v hv => subset_toMeasurable volume V (h u v hu hv))
  have hp : MeasurableSet U := measurableSet_toMeasurable _ _
  calc
    ENNReal.ofReal (4*a*r) = ∫⁻ _ in Metric.closedBall x a, ENNReal.ofReal (2*r) := by
      rw [setLIntegral_const, Real.volume_closedBall, ← ENNReal.ofReal_mul' (by positivity),
        show 2*r*(2*a) = 4*a*r by ring]
    _ ≤ ∫⁻ u in Metric.closedBall x a, g u :=
      setLIntegral_mono' Metric.isClosed_closedBall.measurableSet hl
    _ ≤ ∫⁻ u, g u := setLIntegral_le_lintegral _ _
    _ = volume U := (Measure.prod_apply hp).symm
    _ = volume V := measure_toMeasurable _

theorem orientTwice (rev : Bool) (z : XY) : orient rev (orient rev z) = z := by
  cases rev <;> rfl

theorem otherAxis (rev : Bool) (z : XY) : orient (!rev) z = (orient rev z).swap := by
  cases rev <;> rfl

theorem orientDist (rev : Bool) (z w : XY) :
    dist (orient rev z) (orient rev w) = dist z w := by
  cases rev
  · rfl
  · exact max_comm _ _

theorem orientAdd (rev : Bool) (z w : XY) :
    orient rev (z+w) = orient rev z + orient rev w := by
  cases rev <;> rfl

theorem leafLabels {E P : Set XY} {z w u : XY} (rev : Bool)
    (a : (z ∈ E → u ∈ (if rev then P else E)) ∧
      (z ∉ E → u ∉ (if rev then E else P)))
    (b : (w ∈ E → u ∈ (if !rev then P else E)) ∧
      (w ∉ E → u ∉ (if !rev then E else P))) :
    z ∈ E ↔ w ∈ E := by
  cases rev <;> constructor
  all_goals
    intro h
    by_contra hn
    first | exact b.2 hn (a.1 h) | exact a.2 hn (b.1 h)

theorem shiftedCross {E P : Set XY} {q r R : ℝ} {z w : XY} {rev : Bool}
    (hf : hasLeaf E P rev q r z) {g : ℝ → ℝ}
    (hg : graphOn q R (orient (!rev) w) g)
    (hg' : ∀ u, orient (!rev) u ∈ lineGraph R (orient (!rev) w) g →
      (w ∈ E → u ∈ (if !rev then P else E)) ∧ (w ∉ E → u ∉ (if !rev then E else P)))
    (x : ℝ) (hx : |x-(orient rev w).1|+r ≤ R)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hd : dist (orient rev z) (x,g x) + q*r ≤ r) :
    z ∈ E ↔ w ∈ E := by
  obtain ⟨f,hf,hf'⟩ := hf
  rw [otherAxis] at hg
  have hg₁ : graphOn q r (g x,x) g := hg.shrink le_rfl rfl hx
  obtain ⟨a,ha,hb⟩ := graphMeet (w := (x,g x)) hf hg₁ hq hr hd
  apply leafLabels (u := orient rev a) rev
  · apply hf'
    rwa [orientTwice]
  · apply hg'
    rw [otherAxis rev (orient rev a), orientTwice,otherAxis]
    exact graphShift (w := (g x,x)) hx hb

def probeVec (D : ℕ) (s : ℝ) (i : ℕ) : XY :=
  (D*s, ((i : ℝ)-D)*s)

def site (z : XY) (rev : Bool) (D : ℕ) (s : ℝ) (i : ℕ) : XY :=
  z + orient rev (probeVec D s i)

theorem siteAxis (z : XY) (rev : Bool) (D : ℕ) (s : ℝ) (i : ℕ) :
    orient rev (site z rev D s i) = ((orient rev z).1 + D*s,
      (orient rev z).2 + ((i : ℝ)-D)*s) := by
  unfold site
  rw [orientAdd,orientTwice]
  rfl

theorem siteBound (z : XY) (rev : Bool) (D : ℕ) {s : ℝ} (hs : 0 < s)
    {i : ℕ} (hi : i ≤ 2*D) : dist (site z rev D s i) z ≤ D*s := by
  rw [← orientDist rev, siteAxis,coordDiff]
  have h : (i : ℝ) ≤ 2*D := by exact_mod_cast hi
  have h' : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  simp only [add_sub_cancel_left]
  constructor
  · exact (abs_of_nonneg (by positivity : 0 ≤ (D : ℝ)*s)).le
  · rw [abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hs.le

theorem siteStep (z : XY) (rev : Bool) (D i : ℕ) {s : ℝ} (hs : 0 < s) :
    dist (site z rev D s i) (site z rev D s (i+1)) ≤ s := by
  rw [← orientDist rev,siteAxis,siteAxis,coordDiff]
  simp only [sub_self,abs_zero,add_sub_add_left_eq_sub,Nat.cast_add,Nat.cast_one]
  refine ⟨hs.le,?_⟩
  rw [show ((i : ℝ)-D)*s - (i+1-D)*s = -s by ring,abs_neg,abs_of_pos hs]

theorem siteApprox {z : XY} {rev : Bool} {D : ℕ} {y s : ℝ} (hs : 0 < s)
    (hy : |y-(orient rev z).2| ≤ D*s) :
    ∃ i ≤ 2*D, dist (orient rev (site z rev D s i)) ((orient rev z).1+D*s,y) ≤ s := by
  let t := (y-(orient rev z).2)/s + D
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  have ht : 0 ≤ t := by
    have h : -(D : ℝ) ≤ (y-(orient rev z).2)/s :=
      (le_div_iff₀ hs).mpr (by linarith)
    unfold t
    linarith
  have ht' : t ≤ ((2*D : ℕ) : ℝ) := by
    have h := (div_le_iff₀ hs).mpr h₂
    unfold t
    push_cast
    linarith
  refine ⟨⌊t⌋₊,Nat.floor_le_of_le ht',?_⟩
  rw [siteAxis,coordDiff]
  refine ⟨by simpa using hs.le,?_⟩
  have h₃ : ((⌊t⌋₊ : ℕ) : ℝ) - D ≤ (y-(orient rev z).2)/s := by
    exact sub_le_iff_le_add.mpr (Nat.floor_le ht)
  have h₄ : (y-(orient rev z).2)/s < (⌊t⌋₊ : ℝ) + 1 - D :=
    lt_sub_iff_add_lt.mpr (Nat.lt_floor_add_one t)
  have he := (le_div_iff₀ hs).mp h₃
  have he' := (div_lt_iff₀ hs).mp h₄
  exact abs_le.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩

theorem siteChain {E P : Set XY} {z : XY} {rev : Bool} {D : ℕ} {s q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 < s) (hfit : s+q*r ≤ r)
    (hall : ∀ i ≤ 2*D, ∀ b, hasLeaf E P b q r (site z rev D s i))
    (i : ℕ) (hi : i ≤ 2*D) :
    site z rev D s 0 ∈ E ↔ site z rev D s i ∈ E := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i ≤ 2*D := by omega
    exact (ih hi').trans (differentLeaves (hall i hi' false) (hall _ hi true) hq hr
      (by linarith only [hfit,siteStep z rev D i hs]))

theorem siteLabel {E P : Set XY} {z w : XY} {rev : Bool} {D : ℕ} {s q r R : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 < s) (hfit : s+q*r ≤ r)
    (hD : q*(D*s+s)+s ≤ D*s) (hR : D*s+s+r ≤ R)
    (hw : dist w z ≤ s)
    (hall : ∀ i ≤ 2*D, ∀ b, hasLeaf E P b q r (site z rev D s i))
    (hleaf : hasLeaf E P (!rev) q R w) :
    site z rev D s 0 ∈ E ↔ w ∈ E := by
  obtain ⟨g,hg,hg'⟩ := hleaf
  have ha := coordDiff.mp ((orientDist rev w z).le.trans hw)
  let x := (orient rev z).1 + D*s
  have hx : |x-(orient rev w).1| ≤ D*s+s := by
    unfold x
    have hp : 0 ≤ (D : ℝ)*s := by positivity
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ha.1).1,(abs_le.mp ha.1).2],
      by linarith [(abs_le.mp ha.1).1,(abs_le.mp ha.1).2]⟩
  have hy : |g x - (orient rev z).2| ≤ D*s := by
    have hg₁ := hg
    rw [otherAxis] at hg₁
    have hh := hg₁.2 x (orient rev w).1 (hx.trans (by linarith))
      (by simp; linarith [abs_nonneg (x-(orient rev w).1)])
    rw [show g (orient rev w).1 = (orient rev w).2 from hg₁.1] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hx hq,ha.2,hD,
      abs_sub_le (g x) (orient rev w).2 (orient rev z).2]
  obtain ⟨i,hi,hi'⟩ := siteApprox hs hy
  refine (siteChain hq hr hs hfit hall i hi).trans ?_
  exact shiftedCross (hall i hi rev) hg hg' x (by linarith only [hx,hR]) hq hr
    ((add_le_add hi' le_rfl).trans hfit)

abbrev Family := Bool → Finset (Set XY)

def nearArc (F : Family) (b : Bool) (r : ℝ) (z : XY) : Prop :=
  ∃ S ∈ F b, orient b z ∈ tube r S

def isolated (F : Family) (r : ℝ) (z : XY) : Prop :=
  ∀ b, ∀ S ∈ F b, ∀ T ∈ F b, orient b z ∈ tube r S → orient b z ∈ tube r T → S = T

def served (F : Family) (q A r : ℝ) (E P : Set XY) (z : XY) : Prop :=
  ∀ b, ¬ nearArc F b (A*r) z → hasLeaf E P b q r z

theorem tubeExtend {z w : XY} {b : Bool} {S : Set XY} {u r R : ℝ}
    (hw : dist w z ≤ u) (ht : orient b w ∈ tube r S) (hu : u + r ≤ R) :
    orient b z ∈ tube R S := by
  obtain ⟨p,hp,hp'⟩ := ht
  refine ⟨p,hp,?_⟩
  have hd := dist_triangle (orient b z) (orient b w) p
  rw [orientDist,dist_comm z w] at hd
  linarith only [hw,hp',hu,hd]

theorem nearExtend {F : Family} {z w : XY} {b : Bool} {u r R : ℝ}
    (hw : dist w z ≤ u) (ht : nearArc F b r w) (hu : u + r ≤ R) :
    nearArc F b R z := by
  obtain ⟨S,hs,hs'⟩ := ht
  exact ⟨S,hs,tubeExtend hw hs' hu⟩

theorem beyondArc {F : Family} {z : XY} {q s r A M : ℝ} {D : ℕ} {rev : Bool}
    (hq : 0 ≤ q) (hs : 0 < s)
    (hsep : q*(D*s)+2*(1+q)*(A*r+s) < D*s)
    (hm : D*s + A*r+s ≤ M)
    (hn : ∀ b, ∀ S ∈ F b, narrow q S)
    (hi : isolated F M z) (hc : nearArc F rev (A*r+s) z)
    {i : ℕ} (hi' : i ≤ 2*D) :
    ¬ nearArc F rev (A*r) (site z rev D s i) := by
  obtain ⟨S,hS,hz⟩ := hc
  rintro ⟨T,hT,ht⟩
  have hd := siteBound z rev D hs hi'
  have hp : 0 ≤ (D : ℝ)*s := by positivity
  have he : S = T := hi rev S hS T hT (tubeMono (by linarith) hz)
    (tubeExtend hd ht (by linarith))
  subst T
  have h := closeArc hq (hn rev S hS) (tubeMono (by linarith : A*r ≤ A*r+s) ht) hz
  have hd' := coordDiff.mp ((orientDist rev _ _).le.trans hd)
  have hx : |(orient rev (site z rev D s i)).1-(orient rev z).1| = D*s := by
    rw [siteAxis]
    exact (congrArg abs (add_sub_cancel_left _ _)).trans (abs_of_nonneg hp)
  rw [hx] at h
  linarith only [h,mul_le_mul_of_nonneg_left hd'.2 hq,hsep]

structure Detour (q A s r R M : ℝ) (D : ℕ) : Prop where
  nonneg : 0 ≤ q
  positive : 0 < s
  radius : 0 ≤ r
  fit : s+q*r ≤ r
  long : D*s+s+r ≤ R
  across : q*(D*s+s)+s ≤ D*s
  gap : q*(D*s)+2*(1+q)*(A*r+s) < D*s
  far : D*s+A*r+s ≤ M
  farLong : s+A*R ≤ M

theorem bypass {E P : Set XY} {F : Family} {z w : XY} {q s r R A M : ℝ} {D : ℕ}
    (h : Detour q A s r R M D) (hw : dist w z ≤ s)
    (hn : ∀ b, ∀ S ∈ F b, narrow q S) (hi : isolated F M z)
    (hz : served F q A R E P z) (hw' : served F q A R E P w)
    (rev : Bool) (hc : nearArc F rev (A*r+s) z) (hf : ¬ nearArc F (!rev) M z)
    (hp : ∀ i ≤ 2*D, served F q A r E P (site z rev D s i)) :
    z ∈ E ↔ w ∈ E := by
  have hs := h.positive
  have hall : ∀ i ≤ 2*D, ∀ b, hasLeaf E P b q r (site z rev D s i) := by
    intro i hi' b
    apply hp i hi'
    by_cases hb : b = rev
    · subst b
      exact beyondArc h.nonneg hs h.gap h.far hn hi hc hi'
    · have he : b = !rev := by cases b <;> cases rev <;> simp_all
      subst b
      intro ha
      exact hf (nearExtend (siteBound z rev D hs hi') ha (by linarith only [hs,h.far]))
  have step : ∀ u, dist u z ≤ s → served F q A R E P u →
      (site z rev D s 0 ∈ E ↔ u ∈ E) := by
    intro u hu hu'
    apply siteLabel h.nonneg h.radius hs h.fit h.across h.long hu hall
    exact hu' _ (fun ha => hf (nearExtend hu ha h.farLong))
  exact (step z (by simpa using hs.le) hz).symm.trans (step w hw hw')

theorem detourLabels {E P : Set XY} {F : Family} {z w : XY} {q s r R A M : ℝ} {D : ℕ}
    (h : Detour q A s r R M D) (hw : dist w z ≤ s)
    (hn : ∀ b, ∀ S ∈ F b, narrow q S) (hi : isolated F M z)
    (hz : served F q A r E P z) (hw' : served F q A r E P w)
    (hzl : served F q A R E P z) (hwl : served F q A R E P w)
    (hc : ¬ (nearArc F false M z ∧ nearArc F true M z))
    (hp : ∀ b, ∀ i ≤ 2*D, served F q A r E P (site z b D s i)) :
    z ∈ E ↔ w ∈ E := by
  have hl : A*r+s ≤ M := by
    have h' : 0 ≤ (D : ℝ)*s := mul_nonneg (Nat.cast_nonneg _) h.positive.le
    linarith only [h',h.far]
  have lift : ∀ b, nearArc F b (A*r+s) z → nearArc F b M z := by
    rintro b ⟨S,hS,hS'⟩
    exact ⟨S,hS,tubeMono hl hS'⟩
  by_cases h₁ : nearArc F false (A*r+s) z
  · exact bypass h hw hn hi hzl hwl false h₁ (fun h₂ => hc ⟨lift _ h₁,h₂⟩) (hp false)
  by_cases h₂ : nearArc F true (A*r+s) z
  · exact bypass h hw hn hi hzl hwl true h₂ (fun h₃ => hc ⟨h₃,lift _ h₂⟩) (hp true)
  have h₁' : ¬ nearArc F false (A*r) z := by
    rintro ⟨S,hS,hS'⟩
    exact h₁ ⟨S,hS,tubeMono (le_add_of_nonneg_right h.positive.le) hS'⟩
  have h₂' : ¬ nearArc F true (A*r) w :=
    fun a => h₂ (nearExtend hw a (add_comm _ _).le)
  exact differentLeaves (hz false h₁') (hw' true h₂') h.nonneg h.radius
    (by rw [dist_comm]; linarith only [hw,h.fit])

def orderly (F : Family) (q : ℝ) : Prop :=
  (∀ b, ∀ S ∈ F b, IsCompact S ∧ narrow q S) ∧
  (∀ b, ∀ S ∈ F b, ∀ T ∈ F b, S ≠ T → Disjoint S T)

def crowded (F : Family) (r : ℝ) : Set XY :=
  {z | nearArc F false r z ∧ nearArc F true r z}

theorem orderly.crossings {F : Family} {q A : ℝ} (hf : orderly F q)
    (hq : 0 ≤ q) (hQ : q < 1) (ha : 0 ≤ A) :
    smallArea (fun s => crowded F (A*s)) := by
  let B := fun S T (r : ℝ) => {z : XY | z ∈ tube (A*r) S ∧ z.swap ∈ tube (A*r) T}
  have h := smallArea.finite (F false)
    (fun S r => ⋃ T ∈ F true, B S T r) (fun S hs =>
      smallArea.finite (F true) (B S) fun T ht =>
        smallCross hq hQ ha (hf.1 false S hs).2 (hf.1 true T ht).2)
  intro ε he
  filter_upwards [h ε he] with s hs
  refine (measure_mono ?_).trans hs
  rintro z ⟨⟨S,hS,hz⟩,⟨T,hT,hw⟩⟩
  exact Set.mem_iUnion₂.mpr ⟨S,hS,Set.mem_iUnion₂.mpr ⟨T,hT,hz,hw⟩⟩

theorem compactGap {X : Type} [MetricSpace X] {S T : Set X} (hs : IsCompact S) (ht : IsCompact T)
    (hd : Disjoint S T) : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S, ∀ y ∈ T, d ≤ dist x y := by
  by_cases h : (S ×ˢ T).Nonempty
  · obtain ⟨⟨a,b⟩,hm,hmin⟩ := (hs.prod ht).exists_isMinOn h
      (show ContinuousOn (fun w : X × X => dist w.1 w.2) (S ×ˢ T) by fun_prop)
    have hab : a ≠ b := by
      intro he
      subst b
      exact Set.disjoint_left.mp hd hm.1 hm.2
    exact ⟨dist a b,dist_pos.mpr hab,fun x hx y hy => hmin
      (show (x,y) ∈ S ×ˢ T from ⟨hx,hy⟩)⟩
  exact ⟨1,one_pos,fun x hx y hy => (h ⟨(x,y),hx,hy⟩).elim⟩

theorem orderly.apart {F : Family} {q M : ℝ} (hf : orderly F q) (hm : 0 < M) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z, isolated F (M*s) z := by
  suffices ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ b, ∀ S ∈ F b, ∀ T ∈ F b, ∀ u,
      u ∈ tube (M*s) S → u ∈ tube (M*s) T → S = T by
    filter_upwards [this] with s hs
    exact fun z b S hS T hT => hs b S hS T hT (orient b z)
  apply eventually_all.mpr
  intro b
  apply (eventually_all_finset (F b)).mpr
  intro S hS
  apply (eventually_all_finset (F b)).mpr
  intro T hT
  by_cases he : S = T
  · exact Eventually.of_forall fun _ _ _ _ => he
  obtain ⟨d,hd,hgap⟩ := compactGap (hf.1 _ _ hS).1 (hf.1 _ _ hT).1 (hf.2 _ _ hS _ hT he)
  have hp : 0 < 2*M := by positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos hd hp)] with s hs
  rintro u ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
  exfalso
  linarith only [hgap x hx y hy, dist_triangle_left x y u, hx', hy',
    (lt_div_iff₀ hp).mp hs.2]

theorem scaleEvent {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), p r)
    {k : ℝ} (hk : 0 < k) : ∀ᶠ r in 𝓝[>] (0 : ℝ), p (k*r) := by
  obtain ⟨a,ha,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  change 0 < a at ha
  filter_upwards [Ioo_mem_nhdsGT (div_pos ha hk)] with r hr
  exact hu (show k*r ∈ Set.Ioo 0 a from ⟨mul_pos hk hr.1,
    by rw [mul_comm]; exact (lt_div_iff₀ hk).mp hr.2⟩)

theorem orientArea (b : Bool) (S : Set XY) : volume (orient b ⁻¹' S) ≤ volume S := by
  cases b
  · exact le_rfl
  · have h : MeasurePreserving (orient true) volume volume :=
      Measure.measurePreserving_swap
    exact h.measure_preimage_le S

def failure (F : Family) (q A r : ℝ) (E P U : Set XY) : Set XY :=
  {z ∈ U | ¬ served F q A r E P z}

theorem LocalData.family {E P U : Set XY} {q A : ℝ} {bad : Bool → ℝ → Set XY}
    (h : LocalData E P U q A bad) {ε : ℝ} (he : 0 < ε) :
    ∃ F, orderly F q ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (failure F q A r E P U) ≤ ENNReal.ofReal (ε*r) := by
  choose F hF hd hV using fun b => h.small b _ (half_pos he)
  refine ⟨F,⟨hF,hd⟩,?_⟩
  filter_upwards [h.curves,eventually_all.mpr hV,self_mem_nhdsWithin] with r hc hv hr
  change 0 < r at hr
  choose V hmeas hv₁ hv₂ using hv
  have hvol : ∀ b, volume (orient b ⁻¹' V b) ≤ ENNReal.ofReal (ε/2*r) :=
    fun b => (orientArea b _).trans (hv₁ b)
  have hpair := areaPair (by positivity) (by positivity) (hvol false) (hvol true)
  rw [show ε/2*r + ε/2*r = ε*r by ring] at hpair
  refine (measure_mono ?_).trans hpair
  rintro z ⟨hz,hn⟩
  by_contra ha
  apply hn
  intro b hn'
  apply hc b z hz
  intro hb
  rcases hv₂ b _ ⟨z,hz,rfl⟩ hb with h'|h'
  · cases b
    · exact ha (Or.inl h')
    · exact ha (Or.inr h')
  · exact hn' h'

theorem manyArea {ι : Type} (I : Finset ι) (V : ι → Set XY) {x : ℝ}
    (hx : 0 ≤ x) (hh : ∀ i ∈ I, volume (V i) ≤ ENNReal.ofReal x) :
    volume (⋃ i ∈ I, V i) ≤ ENNReal.ofReal (I.card*x) := by
  refine (measure_biUnion_finset_le I V).trans ?_
  calc
    _ ≤ ∑ _i ∈ I, ENNReal.ofReal x := Finset.sum_le_sum hh
    _ = ENNReal.ofReal (I.card*x) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hx),Finset.sum_const,nsmul_eq_mul]

def missed (B : Set XY) (D : ℕ) (s : ℝ) (v : XY) : Set XY :=
  B ∪ (fun x => x+v) ⁻¹' B ∪
    (⋃ i ∈ Finset.range (2*D+1), ((fun z => site z false D s i) ⁻¹' B ∪
      (fun z => site z true D s i) ⁻¹' B))

theorem missedBound {B : Set XY} (D : ℕ) (s : ℝ) (v : XY) {x : ℝ}
    (hx : 0 ≤ x) (hb : volume B ≤ ENNReal.ofReal x) :
    volume (missed B D s v) ≤ ENNReal.ofReal ((4*D+4)*x) := by
  have shift : ∀ u : XY, volume ((fun z => z + u) ⁻¹' B) ≤ ENNReal.ofReal x :=
    fun u => (measure_preimage_add_right volume u B).le.trans hb
  let V := fun i => ((fun z => site z false D s i) ⁻¹' B ∪
    (fun z => site z true D s i) ⁻¹' B)
  have hmany := manyArea (Finset.range (2*D+1)) V (add_nonneg hx hx) fun i _ =>
    areaPair hx hx (shift _) (shift _)
  have hpair := areaPair hx hx hb (shift v)
  have hboth := areaPair (add_nonneg hx hx) (by positivity) hpair hmany
  rw [Finset.card_range] at hboth
  push_cast at hboth
  rw [show x+x+(2*(D : ℝ)+1)*(x+x) = (4*D+4)*x by ring] at hboth
  exact hboth

theorem detourConstants {q A : ℝ} (hq : 0 ≤ q) (hlt : q < 1) (ha : 0 < A) :
    ∃ H T M : ℝ, ∃ D : ℕ, 0 < H ∧ 0 < T ∧ 0 < M ∧
      ∀ s : ℝ, 0 < s → Detour q A s (H*s) (T*s) (M*s) D := by
  have h : 0 < 1-q := sub_pos.mpr hlt
  let H := 1/(1-q)
  have hh : 0 < H := div_pos one_pos h
  have hH : 1 + q*H ≤ H := by
    have ht : H*(1-q) = 1 := div_mul_cancel₀ _ h.ne'
    linarith
  obtain ⟨D,hD⟩ := exists_nat_gt ((q+1+2*(1+q)*(A*H+1))/(1-q))
  have hb := (div_lt_iff₀ h).mp hD
  have hpos : 0 < 2*(1+q)*(A*H+1) := by positivity
  have hd₁ : q*(D+1)+1 ≤ (D : ℝ) := by linarith
  have hd₂ : q*D + 2*(1+q)*(A*H+1) < D := by linarith
  let T := (D : ℝ) + 1 + H
  let M := (D : ℝ) + A*H + 1 + A*T
  have ht : 0 < T := by unfold T; positivity
  have hm : 0 < M := by unfold M; positivity
  refine ⟨H,T,M,D,hh,ht,hm,?_⟩
  intro s hs
  refine ⟨hq,hs,(mul_pos hh hs).le,?_,?_,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hH hs.le]
  · unfold T
    exact le_of_eq (by ring)
  · linarith only [mul_le_mul_of_nonneg_right hd₁ hs.le]
  · linarith only [mul_lt_mul_of_pos_right hd₂ hs]
  · unfold M
    linarith only [mul_pos (mul_pos ha ht) hs]
  · unfold M
    have hp : 0 ≤ ((D : ℝ)+A*H)*s := by positivity
    linarith only [hp]

theorem mismatchCover {F : Family} {q A s r R M l : ℝ} {D : ℕ} {x v : XY} {E P : Set XY}
    (h : Detour q A s r R M D) (hv : ‖v‖ ≤ s)
    (hf : orderly F q) (hi : ∀ z, isolated F M z)
    (hfit : ((D : ℝ)+1)*s < l/2) :
    Metric.ball x (l/2) ∩ mismatch E v ⊆ crowded F M ∪
      missed (failure F q A r E P (Metric.ball x l) ∪
        failure F q A R E P (Metric.ball x l)) D s v := by
  intro z hz
  by_contra hn
  have hs := h.positive
  have hl := Metric.mem_ball.mp hz.1
  have hd : 0 ≤ (D : ℝ)*s := by positivity
  have hw : dist (z+v) z ≤ s := by rwa [dist_eq_norm,add_sub_cancel_left]
  have h₁ : z ∈ Metric.ball x l := Metric.mem_ball.mpr (by linarith only [hfit,hl,hs,hd])
  have h₂ : z+v ∈ Metric.ball x l := Metric.mem_ball.mpr
    (by linarith only [dist_triangle (z+v) z x,hw,hfit,hl,hd])
  apply hz.2
  apply detourLabels h hw (fun b S hS => (hf.1 b S hS).2) (hi z)
  · exact Classical.byContradiction fun hb => hn (Or.inr (Or.inl (Or.inl (Or.inl ⟨h₁,hb⟩))))
  · exact Classical.byContradiction fun hb => hn (Or.inr (Or.inl (Or.inr (Or.inl ⟨h₂,hb⟩))))
  · exact Classical.byContradiction fun hb => hn (Or.inr (Or.inl (Or.inl (Or.inr ⟨h₁,hb⟩))))
  · exact Classical.byContradiction fun hb => hn (Or.inr (Or.inl (Or.inr (Or.inr ⟨h₂,hb⟩))))
  · exact fun hb => hn (Or.inl hb)
  · intro b i hi'
    by_contra hb
    have h₃ : site z b D s i ∈ Metric.ball x l := Metric.mem_ball.mpr
      (by linarith only [dist_triangle (site z b D s i) z x, siteBound z b D hs hi',hl,hfit,hs])
    apply hn
    refine Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),?_⟩))
    cases b
    · exact Or.inl (Or.inl ⟨h₃,hb⟩)
    · exact Or.inr (Or.inl ⟨h₃,hb⟩)

theorem translationBound {E P : Set XY} {z : XY} {l q A : ℝ} {bad : Bool → ℝ → Set XY}
    (hl : 0 < l) (h : LocalData E P (Metric.ball z l) q A bad) :
    quiet E (Metric.ball z (l/2)) := by
  obtain ⟨H,T,M,D,hH,hT,hM,hscale⟩ := detourConstants h.slope h.strict h.width
  intro ε he
  let k := (4*(D : ℝ)+4)*(H+T)
  have hk : 0 < k := by unfold k; positivity
  let δ := (ε/2)/k
  have hδ : 0 < δ := div_pos (half_pos he) hk
  obtain ⟨F,hF,hfail⟩ := h.family hδ
  have hc := hF.crossings h.slope h.strict hM.le _ (half_pos he)
  have hd : 0 < (D : ℝ)+1 := by positivity
  filter_upwards [hc,hF.apart hM,scaleEvent hfail hH,scaleEvent hfail hT,
    Ioo_mem_nhdsGT (div_pos (half_pos hl) hd)] with s hs hi h₁ h₂ h₃
  obtain ⟨hs',hfit⟩ := h₃
  intro v hv
  have fit : ((D : ℝ)+1)*s < l/2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hd).mp hfit
  have hsub := mismatchCover (E := E) (P := P) (x := z) (hscale s hs') hv hF hi fit
  have hpair := areaPair (by positivity) (by positivity) h₁ h₂
  have hmany := missedBound D s v (by positivity) hpair
  have hu := (measure_mono hsub).trans (areaPair (by positivity) (by positivity) hs hmany)
  have hδ' : δ*k = ε/2 := div_mul_cancel₀ _ hk.ne'
  have heq : ε/2*s+(4*(D : ℝ)+4)*(δ*(H*s)+δ*(T*s)) = ε*s := by
    unfold k at hδ'
    linarith only [congrArg (fun a => a*s) hδ']
  rwa [heq] at hu

theorem translateVolume (V : Set XY) (v : XY) :
    volume ((fun z => z + v) ⁻¹' V) = volume V :=
  measure_preimage_add_right volume v V

theorem manyShifts {E : Set XY} {z v : XY} {l δ : ℝ} (hδ : 0 ≤ δ)
    (h : volume (Metric.ball z l ∩ mismatch E v) ≤ ENNReal.ofReal δ)
    (n : ℕ) (hn : (n : ℝ)*‖v‖ ≤ l/2) :
    volume (Metric.ball z (l/2) ∩ mismatch E (n • v)) ≤ ENNReal.ofReal (n*δ) := by
  induction n with
  | zero =>
    have he : mismatch E 0 = ∅ := by ext x; simp [mismatch]
    simp [he]
  | succ n ih =>
    have hl : (n : ℝ)*‖v‖ ≤ l/2 := by
      rw [Nat.cast_succ] at hn
      linarith [norm_nonneg v]
    let V := (fun x => x + n • v) ⁻¹' (Metric.ball z l ∩ mismatch E v)
    have hv : volume V ≤ ENNReal.ofReal δ := by
      unfold V
      rwa [translateVolume]
    rw [Nat.cast_succ,add_mul,one_mul]
    refine (measure_mono ?_).trans (areaPair (by positivity) hδ (ih hl) hv)
    intro x hx
    by_cases hc : x ∈ mismatch E (n • v)
    · exact Or.inl ⟨hx.1,hc⟩
    right
    change x + n • v ∈ Metric.ball z l ∩ mismatch E v
    constructor
    · have hd : dist (x + n • v) x = (n : ℝ)*‖v‖ := by
        rw [dist_eq_norm,add_sub_cancel_left,← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
          Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n)]
      have hh := Metric.mem_ball.mp hx.1
      rw [Metric.mem_ball]
      linarith only [dist_triangle (x + n • v) x z,hd,hh,hl]
    · intro he
      apply hx.2
      rw [succ_nsmul,← add_assoc]
      exact (not_not.mp hc).trans he

theorem quiet.zero {E : Set XY} {z v : XY} {l : ℝ}
    (hl : 0 < l) (h : quiet E (Metric.ball z l)) (hv : ‖v‖ ≤ l/2) :
    volume (Metric.ball z (l/2) ∩ mismatch E v) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add ?_) bot_le
  intro ε he _
  have he' : 0 < (ε : ℝ) := he
  let t := (ε : ℝ) / l
  have ht : 0 < t := div_pos he' hl
  obtain ⟨a,ha,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h t ht)
  change 0 < a at ha
  obtain ⟨n,hn⟩ := exists_nat_gt (l/a)
  have hn' : 0 < (n : ℝ) := (div_pos hl ha).trans hn
  let w := (n : ℝ)⁻¹ • v
  have hw : ‖w‖ = (n : ℝ)⁻¹ * ‖v‖ := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn')]
  have hv' : (n : ℝ)*‖w‖ = ‖v‖ := by rw [hw,mul_inv_cancel_left₀ hn'.ne']
  have hr : 0 < l/(n : ℝ) := div_pos hl hn'
  have hr' : l/(n : ℝ) < a := (div_lt_iff₀ hn').mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ ha).mp hn)
  have hw' : ‖w‖ ≤ l/(n : ℝ) := by
    rw [le_div_iff₀ hn',mul_comm,hv']
    linarith
  have hs := hu (show l/(n : ℝ) ∈ Set.Ioo 0 a from ⟨hr,hr'⟩) w hw'
  have hh := manyShifts (mul_pos ht hr).le hs n (by rwa [hv'])
  have hnv : n • w = v := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    unfold w
    rw [smul_smul,mul_inv_cancel₀ hn'.ne',one_smul]
  have heq : (n : ℝ)*(t*(l/(n : ℝ))) = ε := by
    unfold t
    field_simp
  rw [hnv,heq,ENNReal.ofReal_coe_nnreal] at hh
  rwa [zero_add]

theorem stripConvex : Convex ℝ strip := by
  intro x hx y hy a b ha hb hab
  change x.1 < x.2 ∧ x.2 < x.1 + 2*Real.pi at hx
  change y.1 < y.2 ∧ y.2 < y.1 + 2*Real.pi at hy
  change a*x.1 + b*y.1 < a*x.2 + b*y.2 ∧
    a*x.2 + b*y.2 < a*x.1 + b*y.1 + 2*Real.pi
  have aux : ∀ s t u v : ℝ, s < t → u < v → a*s+b*u < a*t+b*v := by
    intro s t u v hst huv
    rcases ha.eq_or_lt with h|h
    · have h' : b = 1 := by linarith
      rw [← h,h']
      simpa using huv
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hst h)
        (mul_le_mul_of_nonneg_left huv.le hb)
  exact ⟨aux _ _ _ _ hx.1 hy.1, by
    linarith only [aux _ _ _ _ hx.2 hy.2,congrArg (fun t => t*(2*Real.pi)) hab]⟩

theorem connectedLabel {E : Set XY} (ho : IsOpen E) (hs : E ⊆ strip)
    (hl : ∀ z ∈ strip, ∃ l : ℝ, 0 < l ∧ quiet E (Metric.ball z l))
    (he : E.Nonempty) : full E := by
  let I := {V : Set XY // IsOpen V ∧ volume (V \ E) = 0}
  let U : I → Set XY := fun V => V.val
  have hop : ∀ i, IsOpen (U i) := fun i => i.property.1
  have hr : strip ⊆ ⋃ i, U i := by
    apply stripConvex.isPreconnected.subset_of_closure_inter_subset (isOpen_iUnion hop)
    · obtain ⟨z,hz⟩ := he
      exact ⟨z,hs hz,Set.mem_iUnion.mpr ⟨⟨E,ho,by simp⟩,hz⟩⟩
    intro z hz
    obtain ⟨l,hl',hq⟩ := hl z hz.2
    obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp hz.1 (Metric.ball z (l/2))
      Metric.isOpen_ball (Metric.mem_ball_self (half_pos hl'))
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx'
    let v := x-z
    have hv : ‖v‖ ≤ l/2 := by
      rw [Metric.mem_ball,dist_eq_norm] at hx
      exact hx.le
    let V := Metric.ball z (l/2) ∩ (fun w => w + v) ⁻¹' U i
    have hV : IsOpen V := Metric.isOpen_ball.inter ((hop i).preimage (by fun_prop))
    have hVz : z ∈ V := ⟨Metric.mem_ball_self (half_pos hl'),by
      change z + (x-z) ∈ U i
      rw [add_comm,sub_add_cancel]
      exact hi⟩
    have hn : volume (V \ E) = 0 := by
      have hn' : volume ((fun w => w + v) ⁻¹' (U i \ E)) = 0 := by
        rw [translateVolume]
        exact i.property.2
      refine measure_mono_null ?_ (measure_union_null (hq.zero hl' hv) hn')
      intro w hw
      by_cases hm : w+v ∈ E
      · exact Or.inl ⟨hw.1.1,fun heq => hw.2 (heq.mpr hm)⟩
      · exact Or.inr ⟨hw.1.2,hm⟩
    exact Set.mem_iUnion.mpr ⟨⟨V,hV,hn⟩,hVz⟩
  obtain ⟨J,hJ,heq⟩ := TopologicalSpace.isOpen_iUnion_countable U hop
  rw [← heq] at hr
  have hn : volume (⋃ i ∈ J, U i \ E) = 0 :=
    (measure_biUnion_null_iff hJ).mpr (fun i _ => i.property.2)
  apply measure_mono_null _ hn
  intro z hz
  obtain ⟨i,hi,hz'⟩ := Set.mem_iUnion₂.mp (hr hz.1)
  exact Set.mem_iUnion₂.mpr ⟨i,hi,hz',hz.2⟩

theorem labelFull {E P : Set XY} (h : Charts E P) (he : E.Nonempty) : full E := by
  apply connectedLabel h.1 h.2.1 _ he
  intro z hz
  obtain ⟨l, hl, q, A, bad, H⟩ := h.2.2 z hz
  exact ⟨l/2, half_pos hl, translationBound hl H⟩

theorem stripOpen : IsOpen strip :=
  (isOpen_lt continuous_fst continuous_snd).inter
    (isOpen_lt continuous_snd (continuous_fst.add continuous_const))

theorem pencilPoint {U E P : Set XY} {q A : ℝ} {bad : Bool → ℝ → Set XY}
    (H : LocalData E P U q A bad) (hf : full E) {z : XY} {R Q : ℝ} {f : ℝ → ℝ}
    (hR : 0 < R) (hQ : 0 ≤ Q) (hQ' : Q < 1) (h : graphOn Q R z.swap f)
    (hu : Metric.ball z R ⊆ U ∩ strip) :
    ∃ w ∈ E, w.swap ∈ lineGraph R z.swap f := by
  let L := max q Q
  have hq : q ≤ L := le_max_left _ _
  have hq' : Q ≤ L := le_max_right _ _
  have hL : 0 ≤ L := hQ.trans hq'
  have hL' : L < 1 := max_lt H.strict hQ'
  let c := 1-L
  have hc : 0 < c := sub_pos.mpr hL'
  let a := R/4
  have ha : 0 < a := by unfold a; positivity
  have huf : orient false '' U = U := Set.image_id U
  have ht := H.small false
  rw [huf] at ht
  let S := lineGraph R z.swap f
  let B := fun r => {w : XY | w ∈ U ∧ w ∈ bad false r ∧ w.swap ∈ tube r S}
  have hb : smallArea B :=
    ht.transverse hL hL' hq (narrowMono hq' (graphNarrow h))
  obtain ⟨r,⟨hr,hr'⟩,hsmall,hcurve⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ha)).and
      ((hb (a*c) (mul_pos ha hc)).and H.curves)).exists
  by_contra hn
  have hlow : ENNReal.ofReal (4*a*(c*r)) ≤ volume (B r ∪ (strip \ E)) := by
    apply bandLower z.1 f ha.le
    intro x y hx hy
    have hxa : |x-z.1| ≤ R := by unfold a at *; linarith
    have hfx : |f x-z.2| ≤ a := by
      have h' := h.2 x z.1 hxa (by simpa using hR.le)
      rw [show f z.1 = z.2 from h.1] at h'
      exact h'.trans ((mul_le_mul_of_nonneg_left hx hQ).trans (by nlinarith))
    have hyr : |y-f x| ≤ r := hy.trans (by unfold c; nlinarith)
    have hyz : |y-z.2| ≤ 2*a := by linarith only [abs_sub_le y (f x) z.2,hyr,hfx,hr']
    have hh : (x,y) ∈ U ∩ strip := by
      apply hu
      rw [Metric.mem_ball,Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      apply max_lt
      · exact hx.trans_lt (by unfold a; linarith)
      · exact hyz.trans_lt (by unfold a; linarith)
    by_cases he : (x,y) ∈ E
    · by_cases hbad : (x,y) ∈ bad false r
      · exact Or.inl ⟨hh.1,hbad, (f x,x),⟨hxa,rfl⟩,
          coordDiff.mpr ⟨hyr,by simpa using hr.le⟩⟩
      obtain ⟨g,hg,hg'⟩ := hcurve false (x,y) hh.1 hbad
      have hgr : graphOn L r (x,y) g :=
        graphOn.shrink (z := (x,y)) hg hq hg.1.symm (by simp)
      have hh' : |x-z.1| + r ≤ R := by unfold a at hx hr'; linarith
      have hfr : graphOn L r (f x,x) f := h.shrink hq' rfl hh'
      have hd : dist (x,y) (x,f x) + L*r ≤ r := by
        rw [dist_prod_same_left, Real.dist_eq]
        unfold c at hy
        linarith
      obtain ⟨w,hw,hw'⟩ := graphMeet (z := (x,y)) (w := (x,f x)) hgr hfr hL hr.le hd
      exact (hn ⟨w,(hg' w hw).1 he,graphShift (w := (f x,x)) hh' hw'⟩).elim
    · exact Or.inr ⟨hh.2,he⟩
  have hupp := hlow.trans ((measure_union_le _ _).trans
    (add_le_add hsmall (le_of_eq hf)))
  rw [add_zero,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hupp
  linarith only [hupp,mul_pos (mul_pos ha hc) hr]

theorem pencilCrossing {E P S : Set XY} (h : Charts E P) (hf : full E)
    (hs : Pencil S) : (E ∩ S).Nonempty := by
  obtain ⟨z,hz,Q,r,hQ,hQ',hr,f,hf',hs'⟩ := hs
  obtain ⟨l,hl,q,A,bad,H⟩ := h.2.2 z hz
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter stripOpen) z
    ⟨Metric.mem_ball_self hl,hz⟩
  let R := min d r
  have hR : 0 < R := lt_min hd hr
  have hr' : |z.swap.2-z.swap.2| + R ≤ r := by simpa only [sub_self,abs_zero,zero_add] using min_le_right d r
  have hg : graphOn Q R z.swap f := hf'.shrink le_rfl hf'.1.symm hr'
  have hu : Metric.ball z R ⊆ Metric.ball z l ∩ strip :=
    (Metric.ball_subset_ball (min_le_left d r)).trans hsub
  obtain ⟨w,hw,hw'⟩ := pencilPoint H hf hR hQ hQ' hg hu
  exact ⟨w,hw,hs' w (graphShift hr' hw')⟩

structure Table where
  k : ℕ
  n : ℕ
  a : Fin k → Plane
  b : Fin k → Plane
  c : Fin n → Plane
  rad : Fin n → ℝ

abbrev Wall (T : Table) := Fin T.k ⊕ Fin T.n

def wall (T : Table) : Wall T → Mirror
  | .inl j => .seg (T.a j) (T.b j)
  | .inr i => .circ (T.c i) (T.rad i)

def solid : Mirror → Set Plane
  | .seg a b => segment ℝ a b
  | .circ c r => Metric.closedBall c r

def clear (T : Table) (x : Plane) : Prop := ∀ i, x ∉ solid (wall T i)

structure Valid (T : Table) : Prop where
  length : ∀ j, T.a j ≠ T.b j
  positive : ∀ i, 0 < T.rad i
  separate : ∀ i j, i ≠ j → Disjoint (solid (wall T i)) (solid (wall T j))

structure Covers {m : ℕ} (T : Table) (M : Fin m → Mirror) : Prop where
  listed : ∀ i, ∃ j, wall T i = M j
  shields : ∀ x, clear T x → ∀ j, x ∉ (M j).reflectingSet

theorem solidConvex (W : Mirror) : Convex ℝ (solid W) := by
  cases W with
  | seg a b => exact convex_segment a b
  | circ c r => exact convex_closedBall c r

theorem edgeConnected (W : Mirror) : IsPreconnected W.closedSet := by
  cases W with
  | seg a b => exact (solidConvex (.seg a b)).isPreconnected
  | circ c r =>
    apply isPreconnected_sphere _ c r
    apply Module.one_lt_rank_of_one_lt_finrank
    simp [Plane]

theorem edgeHull {W : Mirror} (h : W.Nondegenerate) :
    convexHull ℝ W.closedSet = solid W := by
  cases W with
  | seg a b => exact convexHull_eq_self.mpr (solidConvex (.seg a b))
  | circ c r =>
    change 0 < r at h
    exact convexHull_sphere_eq_closedBall c h.le

theorem edgeBetween {S : Set Plane} (h : IsPreconnected S) (W : Mirror)
    {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) (hi : x ∈ solid W) (ho : y ∉ solid W) :
    ∃ z ∈ S, z ∈ W.closedSet := by
  cases W with
  | seg a b => exact ⟨x,hx,hi⟩
  | circ c r =>
    change dist x c ≤ r at hi
    change ¬ dist y c ≤ r at ho
    have hd : ContinuousOn (fun p : Plane => dist p c) S := by fun_prop
    obtain ⟨z,hz,hz'⟩ := h.intermediate_value hx hy hd
      (show r ∈ Set.Icc (dist x c) (dist y c) from ⟨hi,(lt_of_not_ge ho).le⟩)
    exact ⟨z,hz,hz'⟩

theorem nestedSolids {W V : Mirror} (hv : V.Nondegenerate)
    (hd : Disjoint W.closedSet V.closedSet)
    (hwv : ¬ solid W ⊆ solid V) (hvw : ¬ solid V ⊆ solid W) :
    Disjoint (solid W) (solid V) := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hwv
  obtain ⟨z,hz,hz'⟩ := edgeBetween (solidConvex W).isPreconnected V hx hy hx' hy'
  apply hvw
  rw [← edgeHull hv]
  refine convexHull_min ?_ (solidConvex W)
  intro t ht
  by_contra hn
  obtain ⟨u,hu,hu'⟩ := edgeBetween (edgeConnected V) W hz' ht hz hn
  exact Set.disjoint_left.mp hd hu' hu

theorem minimalList {m : ℕ} (M : Fin m → Mirror) :
    ∃ S : Set (Fin m), (∀ j, ∃ i ∈ S, solid (M j) ⊆ solid (M i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ solid (M i) ⊆ solid (M j) := by
  classical
  let C : Set (Set (Fin m)) := {S | ∀ j, ∃ i ∈ S, solid (M j) ⊆ solid (M i)}
  have hc : C.Nonempty := ⟨Set.univ, fun j => ⟨j, Set.mem_univ _, fun _ h => h⟩⟩
  obtain ⟨S,hs,hmin⟩ := C.toFinite.exists_minimal hc
  refine ⟨S,hs,?_⟩
  intro i hi j hj hij hsub
  let U := {k ∈ S | k ≠ i}
  have hu : U ∈ C := by
    intro k
    obtain ⟨l,hl,hkl⟩ := hs k
    by_cases h : l = i
    · subst l
      exact ⟨j,⟨hj,hij.symm⟩,hkl.trans hsub⟩
    exact ⟨l,⟨hl,h⟩,hkl⟩
  have h : S ⊆ U := hmin hu (fun _ hk => hk.1)
  exact (h hi).2 rfl

theorem indexTable {m : ℕ} (M : Fin m → Mirror) (S : Set (Fin m)) :
    ∃ (T : Table) (f : Wall T → Fin m), Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ (∀ j ∈ S, ∃ i, f i = j) ∧ ∀ i, wall T i = M (f i) := by
  classical
  let A := {j : Fin m // j ∈ S ∧ ∃ a b, M j = .seg a b}
  let C := {j : Fin m // j ∈ S ∧ ∃ c r, M j = .circ c r}
  let e := (Fintype.equivFin A).symm
  let g := (Fintype.equivFin C).symm
  choose a b hab using fun i => (e i).property.2
  choose c r hcr using fun i => (g i).property.2
  let T : Table := ⟨Fintype.card A, Fintype.card C, a, b, c, r⟩
  let f : Wall T → Fin m := Sum.elim (fun i => (e i).val) (fun i => (g i).val)
  have hwall : ∀ i, wall T i = M (f i) := by
    rintro (i|i)
    · exact (hab i).symm
    · exact (hcr i).symm
  refine ⟨T,f,?_,?_,?_,hwall⟩
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (e.injective (Subtype.ext h))
    · have h' := (hwall (.inl i)).trans ((congrArg M h).trans (hwall (.inr j)).symm)
      cases h'
    · have h' := (hwall (.inr i)).trans ((congrArg M h).trans (hwall (.inl j)).symm)
      cases h'
    · exact congrArg Sum.inr (g.injective (Subtype.ext h))
  · rintro (i|i)
    · exact (e i).property.1
    · exact (g i).property.1
  · intro j hj
    cases h : M j with
    | seg x y =>
      obtain ⟨i,hi⟩ := e.surjective ⟨j,hj,x,y,h⟩
      exact ⟨.inl i,congrArg Subtype.val hi⟩
    | circ x y =>
      obtain ⟨i,hi⟩ := g.surjective ⟨j,hj,x,y,h⟩
      exact ⟨.inr i,congrArg Subtype.val hi⟩

theorem reflectingSolid (W : Mirror) : W.reflectingSet ⊆ solid W := by
  cases W with
  | seg a b => exact openSegment_subset_segment _ _ _
  | circ c r => exact Metric.sphere_subset_closedBall

theorem leavesSolid {W : Mirror} {p : Plane} (h : W.LeavesOut p) : p ∉ solid W := by
  cases W with
  | seg a b => exact h
  | circ c r => exact not_le.mpr (show r < dist p c from h)

theorem reduceTable {m : ℕ} (M : Fin m → Mirror)
    (hn : ∀ i, (M i).Nondegenerate)
    (hd : ∀ i j, i ≠ j → Disjoint (M i).closedSet (M j).closedSet)
    (p : Plane) (hp : ∀ i, (M i).LeavesOut p) :
    ∃ T, Valid T ∧ Covers T M ∧ clear T p := by
  obtain ⟨S,hcov,hmin⟩ := minimalList M
  obtain ⟨T,f,hf,hs,hs',he⟩ := indexTable M S
  have hw : ∀ i, (wall T i).Nondegenerate := by
    intro i
    rw [he]
    exact hn _
  refine ⟨T,⟨fun j => hw (.inl j), fun i => hw (.inr i), ?_⟩,
    ⟨fun i => ⟨f i,he i⟩,?_⟩,?_⟩
  · intro i j hij
    rw [he,he]
    have h : f i ≠ f j := fun hh => hij (hf hh)
    exact nestedSolids (hn _) (hd _ _ h) (hmin _ (hs i) _ (hs j) h)
      (hmin _ (hs j) _ (hs i) h.symm)
  · intro x hx j hj
    obtain ⟨l,hl,hl'⟩ := hcov j
    obtain ⟨i,hi⟩ := hs' l hl
    apply hx i
    rw [he,hi]
    exact hl' (reflectingSolid _ hj)
  · intro i
    rw [he]
    exact leavesSolid (hp _)

def hit (T : Table) (j : Wall T) (x v : Plane) : Prop :=
  x ∈ (wall T j).reflectingSet ∧
    match j with
    | .inl k => ¬ ∃ t : ℝ, v = t • (T.b k - T.a k)
    | .inr i => ⟪v, x - T.c i⟫_ℝ < 0

def ray (T : Table) : List (Wall T) → Plane → Plane → Prop
  | [], p, v => ∀ t : ℝ, 0 < t → clear T (p + t • v)
  | j :: w, p, v => ∃ t : ℝ, 0 < t ∧
    (∀ s : ℝ, 0 < s → s < t → clear T (p + s • v)) ∧
    hit T j (p+t • v) v ∧ ray T w (p+t • v) ((wall T j).reflect (p+t • v) v)

def exitFrom (T : Table) (p v : Plane) : Prop := ∃ w, ray T w p v

theorem packRay {m : ℕ} {T : Table} {M : Fin m → Mirror} (hc : Covers T M)
    (w : List (Wall T)) (p v : Plane) (h : ray T w p v) :
    ∃ (n : ℕ) (x u : Fin (n + 1) → Plane) (flight : Fin n → ℝ) (mirror : Fin n → Fin m),
    x 0 = p ∧ u 0 = v ∧
    (∀ j : Fin n,
      0 < flight j ∧ x j.succ = x j.castSucc + flight j • u j.castSucc ∧
      (∀ t : ℝ, 0 < t → t < flight j → ∀ i,
        x j.castSucc + t • u j.castSucc ∉ (M i).reflectingSet) ∧
      x j.succ ∈ (M (mirror j)).reflectingSet ∧
      u j.succ = (M (mirror j)).reflect (x j.succ) (u j.castSucc)) ∧
    ∀ t : ℝ, 0 < t → ∀ i,
      x (Fin.last n) + t • u (Fin.last n) ∉ (M i).reflectingSet := by
  induction w generalizing p v with
  | nil =>
    rw [ray] at h
    exact ⟨0, fun _ => p, fun _ => v, Fin.elim0, Fin.elim0, rfl, rfl,
      fun j => Fin.elim0 j, fun r hr => hc.shields _ (h r hr)⟩
  | cons i w ih =>
    rw [ray] at h
    obtain ⟨r,hr,hf,hm,ho⟩ := h
    obtain ⟨n,x,u,d,k,hx,hu,hj,hend⟩ := ih _ _ ho
    obtain ⟨l,hl⟩ := hc.listed i
    refine ⟨n+1, Fin.cons p x, Fin.cons v u, Fin.cons r d, Fin.cons l k,
      Fin.cons_zero .., Fin.cons_zero .., ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        rw [show (0 : Fin (n+1)).castSucc = 0 from rfl]
        simp only [Fin.cons_zero, Fin.cons_succ, hx, hu, ← hl]
        exact ⟨hr,True.intro,fun t ht ht' => hc.shields _ (hf t ht ht'),hm.1,True.intro⟩
      | succ j =>
        rw [show j.succ.castSucc = j.castSucc.succ from rfl]
        simp only [Fin.cons_succ]
        exact hj j
    · rw [show Fin.last (n+1) = (Fin.last n).succ from rfl]
      simp only [Fin.cons_succ]
      exact hend

theorem pack {m : ℕ} {T : Table} {M : Fin m → Mirror} (hc : Covers T M)
    {p v : Plane} (hv : ‖v‖ = 1) (h : exitFrom T p v) : Escapes M p := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨n,x,u,d,k,hx,hu,hj,hend⟩ := packRay hc w p v hw
  exact ⟨n,x,u,d,k,hx,by rw [hu,hv],hj,hend⟩

def vec (t : ℝ) : Plane :=
  Real.cos t • EuclideanSpace.single 0 1 + Real.sin t • EuclideanSpace.single 1 1

def contact (T : Table) (i : Fin T.n) (z : XY) : Plane :=
  T.c i + T.rad i • vec ((z.1 + z.2 - Real.pi)/2)

def escape (T : Table) (i : Fin T.n) : Set XY :=
  {z ∈ strip | exitFrom T (contact T i z) (vec z.1)}

def past (T : Table) (i : Fin T.n) : Set XY :=
  {z ∈ strip | exitFrom T (contact T i z) (-vec z.2)}

def arrive (T : Table) (q u : Plane) : List (Wall T) → Plane → Plane → Prop
  | [], p, v => p = q ∧ v = u
  | j :: w, p, v => ∃ t : ℝ, 0 < t ∧
    (∀ s : ℝ, 0 < s → s < t → clear T (p + s • v)) ∧
    hit T j (p+t • v) v ∧ arrive T q u w (p+t • v) ((wall T j).reflect (p+t • v) v)

def reaches (T : Table) (p v : Plane) (i : Fin T.n) (z : XY) : Prop :=
  z ∈ strip ∧ ∃ w : List (Fin T.k),
    arrive T (contact T i z) (vec z.1) (w.map Sum.inl ++ [Sum.inr i]) p v

theorem attachRay {T : Table} {q u p v : Plane} {w : List (Wall T)}
    (h : arrive T q u w p v) (he : exitFrom T q u) : exitFrom T p v := by
  induction w generalizing p v with
  | nil =>
    rw [arrive] at h
    rwa [h.1,h.2]
  | cons i w ih =>
    rw [arrive] at h
    obtain ⟨t,ht,hs,hh,ha⟩ := h
    obtain ⟨k,hk⟩ := ih ha
    refine ⟨i :: k, ?_⟩
    rw [ray]
    exact ⟨t,ht,hs,hh,hk⟩

theorem joinRay {T : Table} {p v : Plane} {i : Fin T.n} {z : XY}
    (h : reaches T p v i z) (hz : z ∈ escape T i) : exitFrom T p v := by
  obtain ⟨_,_,ha⟩ := h
  exact attachRay ha hz.2

def link (T : Table) (i j : Fin T.n) : Prop :=
  ∃ U : Set XY, IsOpen U ∧ U.Nonempty ∧ U ⊆ strip ∧
    ∀ z ∈ U, ∃ w ∈ strip, reaches T (contact T i w) (vec w.1) j z

def access (T : Table) (i : Fin T.n) : Prop :=
  ∃ j, Relation.ReflTransGen (link T) i j ∧ (escape T j).Nonempty

def sourceImage (T : Table) (p : Plane) (i : Fin T.n) : Set XY :=
  {z | ∃ v : Plane, ‖v‖ = 1 ∧ reaches T p v i z}

def flatPaths (T : Table) : Prop :=
  ∀ p ∈ MirrorEscape.free T.a T.b, ∃ α w t, MirrorEscape.Aligned T.a T.b α ∧
    MirrorEscape.Outward T.a T.b α w p t

theorem useFlat {T : Table} (h : Valid T) : flatPaths T := by
  intro p hp
  apply MirrorEscape.flatRegular
  exact ⟨h.length, fun i j hij =>
    h.separate (.inl i) (.inl j) (fun he => hij (Sum.inl.inj he)), hp⟩

def offset (T : Table) (i : Fin T.n) (z : XY) : ℝ :=
  T.rad i * Real.sin ((z.2-z.1-Real.pi)/2)

def launchAt (T : Table) (i : Fin T.n) (x b : ℝ) : Plane :=
  T.c i + Real.sqrt (T.rad i ^ 2 - b ^ 2) • vec x + b • vec (x+Real.pi/2)

def block (T : Table) (i : Fin T.n) (x b : ℝ) (w : List (Fin T.k)) :
    Option (Fin T.n) → Prop
  | none => ray T (w.map Sum.inl) (launchAt T i x b) (vec x)
  | some j => ∃ u ∈ strip, arrive T (contact T j u) (vec u.1)
      (w.map Sum.inl ++ [Sum.inr j]) (launchAt T i x b) (vec x)

def margin (T : Table) (i : Fin T.n) (z : XY) (r : ℝ) : Prop :=
  ∃ w j, ∀ b : ℝ, |b - offset T i z| ≤ r →
    |b| < T.rad i ∧ block T i z.1 b w j

def reversed (z : XY) : XY := (z.2 + Real.pi,z.1 + 3*Real.pi)

def visit (T : Table) (i : Fin T.n) (z : XY) : ℕ → Fin T.n → XY → Prop
  | 0, j, u => j = i ∧ u = z
  | n+1, j, u => ∃ k w, visit T i z n k w ∧
      reaches T (contact T k w) (vec w.1) j u

def stable (T : Table) (i : Fin T.n) (z : XY) (K ρ r : ℝ) : Prop :=
  ∀ n j u, visit T i z n j u → margin T j u (K*r*ρ^n)

def good (T : Table) (i : Fin T.n) (K ρ : ℝ) (b : Bool) (r : ℝ) : Set XY :=
  {z ∈ strip | (z ∈ escape T i ↔ z ∈ past T i) ∧
    stable T i (if b then reversed z else z) K ρ r}

def defectSet (G : Bool → ℝ → Set XY) (b : Bool) (r : ℝ) : Set XY :=
  {w | orient b w ∉ G b r}

def pointOn (b : Bool) (z : XY) (f : ℝ → ℝ) (s : ℝ) : XY :=
  orient b (f ((orient b z).2+s), (orient b z).2+s)

def slides (E P U : Set XY) (b : Bool) (q r : ℝ) : Prop :=
  ∃ f : XY → ℕ → ℝ → ℝ,
    (∀ z ∈ U, z ∉ E → ∀ n, graphOn q r (orient b z) (f z n)) ∧
    ∀ s : ℝ, |s| ≤ r →
      (∑' n, volume {z ∈ U | z ∉ E ∧ pointOn b z (f z n) s ∈ (if b then E else P)}) ≠ ⊤

structure Bounds (T : Table) (i : Fin T.n) (U : Set XY) (a d R K ρ q : ℝ) : Prop where
  small : 0 < a
  gap : 0 < d
  large : 1 ≤ R
  radii : ∀ j, a ≤ T.rad j ∧ T.rad j ≤ R
  apart : ∀ j k, j ≠ k → ∀ x ∈ solid (wall T j), ∀ y ∈ solid (wall T k), d ≤ dist x y
  region : IsCompact (closure U) ∧ closure U ⊆ strip
  scale : K = 16*(1+R+R^2/a)*(1+R/d)
  ratio : ρ = 1 / Real.sqrt (1+2*d/R)
  slope : q = R/(2*d+R)
  width : ∀ z w, z ∈ U → w ∈ U → |z.1-w.1| < Real.pi ∧ |z.2-w.2| < Real.pi
  validIndex : 0 < T.rad i

theorem compactSolid (m : Mirror) : IsCompact (solid m) := by
  cases m with
  | circ c r => exact isCompact_closedBall c r
  | seg a b =>
    change IsCompact (segment ℝ a b)
    rw [segment_eq_image' ℝ]
    exact isCompact_Icc.image (by fun_prop)

theorem positiveGap {T : Table} (h : Valid T) :
    ∃ d : ℝ, 0 < d ∧ ∀ j k, j ≠ k →
      ∀ x ∈ solid (wall T j), ∀ y ∈ solid (wall T k), d ≤ dist x y := by
  have H : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j k, j ≠ k →
      ∀ x ∈ solid (wall T j), ∀ y ∈ solid (wall T k), d ≤ dist x y := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    by_cases he : j = k
    · exact Eventually.of_forall fun _ hne => (hne he).elim
    obtain ⟨d,hd,hgap⟩ := compactGap (compactSolid _) (compactSolid _) (h.separate j k he)
    filter_upwards [Ioo_mem_nhdsGT hd] with r hr
    exact fun _ x hx y hy => hr.2.le.trans (hgap x hx y hy)
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and H).exists

theorem chartBounds {T : Table} (h : Valid T) (i : Fin T.n) (z : XY) (hz : z ∈ strip) :
    ∃ l : ℝ, 0 < l ∧ ∃ a d R K ρ q, Bounds T i (Metric.ball z l) a d R K ρ q := by
  have hlo : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ j, a ≤ T.rad j := by
    apply eventually_all.mpr
    intro j
    filter_upwards [Ioo_mem_nhdsGT (h.positive j)] with a ha
    exact ha.2.le
  have hhi : ∀ᶠ R in atTop, ∀ j, T.rad j ≤ R :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨a,ha,ha'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and hlo).exists
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop 1).and hhi).exists
  obtain ⟨d,hd,hd'⟩ := positiveGap h
  obtain ⟨u,hu,hu'⟩ := Metric.isOpen_iff.mp stripOpen z hz
  let l := min (u/2) (Real.pi/4)
  have hl : 0 < l := lt_min (half_pos hu) (by positivity)
  have hl' : l < u := (min_le_left _ _).trans_lt (by linarith)
  have hsub : closure (Metric.ball z l) ⊆ Metric.closedBall z l :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  refine ⟨l,hl,a,d,R,16*(1+R+R^2/a)*(1+R/d),1/Real.sqrt (1+2*d/R),R/(2*d+R),
    ha,hd,hR,fun j => ⟨ha' j,hR' j⟩,hd',
    ⟨(isCompact_closedBall z l).of_isClosed_subset isClosed_closure hsub,
      hsub.trans ((Metric.closedBall_subset_ball hl').trans hu')⟩,
    rfl,rfl,rfl,?_,h.positive i⟩
  intro x y hx hy
  have hπ : l ≤ Real.pi/4 := min_le_right _ _
  have hxy : dist x y < Real.pi := by
    linarith only [Real.pi_pos,dist_triangle_right x y z,
      Metric.mem_ball.mp hx,Metric.mem_ball.mp hy,hπ]
  rwa [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at hxy

def wedge (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

theorem wedgeZero {v d : Plane} (hd : d ≠ 0) :
    wedge v d = 0 ↔ ∃ t : ℝ, v = t • d := by
  constructor
  · intro h
    unfold wedge at h
    by_cases h₀ : d 0 = 0
    · have h₁ : d 1 ≠ 0 := by
        intro he
        apply hd
        ext i
        fin_cases i <;> simp [h₀,he]
      refine ⟨v 1 / d 1, ?_⟩
      ext i
      fin_cases i
      · simp [h₀]
        rw [h₀,mul_zero,sub_zero] at h
        exact (mul_eq_zero.mp h).resolve_right h₁
      · simp [div_mul_cancel₀ _ h₁]
    · refine ⟨v 0 / d 0, ?_⟩
      ext i
      fin_cases i
      · simp [div_mul_cancel₀ _ h₀]
      · simp
        field_simp
        linarith
  · rintro ⟨r,rfl⟩
    simp [wedge]
    ring

theorem wedgeLim {Y : Type*} {l : Filter Y} {P V : Y → Plane} {p v : Plane}
    (hp : Tendsto P l (𝓝 p)) (hv : Tendsto V l (𝓝 v)) :
    Tendsto (fun y => wedge (P y) (V y)) l (𝓝 (wedge p v)) := by
  have hc : Continuous (fun z : Plane × Plane => wedge z.1 z.2) := by
    unfold wedge
    fun_prop
  exact (hc.tendsto (p,v)).comp (hp.prodMk_nhds hv)

theorem solveSlit {a d p v : Plane} (h : wedge v d ≠ 0) :
    p + (wedge (a-p) d / wedge v d) • v =
      a + (wedge (a-p) v / wedge v d) • d := by
  unfold wedge at *
  ext i
  have hcase : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hcase with rfl|rfl <;> simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply] <;>
    apply mul_left_cancel₀ h <;>
    rw [mul_add,mul_add (v 0 * d 1 - v 1 * d 0) (a _),← mul_assoc _ (_ / _),
      mul_div_cancel₀ _ h,← mul_assoc _ (_ / _),mul_div_cancel₀ _ h] <;> ring!

theorem slitParameters {a d p v : Plane} {t r : ℝ}
    (h : wedge v d ≠ 0) (he : a + r • d = p + t • v) :
    wedge (a-p) d / wedge v d = t ∧ wedge (a-p) v / wedge v d = r := by
  have e : a-p = t • v - r • d := by rw [← add_sub_cancel_right a (r • d),he]; abel
  rw [e,div_eq_iff h,div_eq_iff h]
  constructor <;> simp [wedge] <;> ring

theorem slitNear {Y : Type*} {l : Filter Y} {P V : Y → Plane} {p v : Plane}
    {T : Table} (h : Valid T) (i : Fin T.k) {t : ℝ}
    (hp : Tendsto P l (𝓝 p)) (hv : Tendsto V l (𝓝 v))
    (hh : hit T (.inl i) (p+t • v) v) :
    ∃ S : Y → ℝ, Tendsto S l (𝓝 t) ∧
      ∀ᶠ y in l, hit T (.inl i) (P y+S y • V y) (V y) := by
  let a := T.a i
  let d := T.b i - T.a i
  have hd : d ≠ 0 := sub_ne_zero.mpr (h.length i).symm
  have hc : wedge v d ≠ 0 := fun he => hh.2 ((wedgeZero hd).mp he)
  have hm : p+t • v ∈ openSegment ℝ (T.a i) (T.b i) := hh.1
  rw [openSegment_eq_image' ℝ] at hm
  obtain ⟨r,hr,her⟩ := hm
  obtain ⟨ht,hr'⟩ := slitParameters (a := a) hc her
  have hc' := wedgeLim hv (tendsto_const_nhds (x := d))
  have hp' := (tendsto_const_nhds (x := a)).sub hp
  have ht' := (wedgeLim hp' (tendsto_const_nhds (x := d))).div hc' hc
  have hu' := (wedgeLim hp' hv).div hc' hc
  rw [ht] at ht'
  rw [hr'] at hu'
  refine ⟨_, ht', ?_⟩
  filter_upwards [hc'.eventually_ne hc,hu'.eventually (isOpen_Ioo.mem_nhds hr)] with y hy hy'
  refine ⟨?_,fun he => hy ((wedgeZero hd).mpr he)⟩
  change P y + (wedge (a-P y) d / wedge (V y) d) • V y ∈ openSegment ℝ (T.a i) (T.b i)
  rw [openSegment_eq_image' ℝ]
  exact ⟨_,hy',(solveSlit hy).symm⟩

def discriminant (p v : Plane) (r : ℝ) : ℝ :=
  ⟪v,p⟫_ℝ ^ 2 - ‖v‖ ^ 2 * (‖p‖ ^ 2 - r ^ 2)

def nearTime (p v : Plane) (r : ℝ) : ℝ :=
  (-⟪v,p⟫_ℝ - Real.sqrt (discriminant p v r)) / ‖v‖ ^ 2

theorem flightSquare (p v : Plane) (s : ℝ) :
    ‖p + s • v‖ ^ 2 = ‖p‖ ^ 2 + 2 * s * ⟪v,p⟫_ℝ + s^2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm v p,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem flightRadial (p v : Plane) (s : ℝ) :
    ⟪v,p+s • v⟫_ℝ = ⟪v,p⟫_ℝ + s * ‖v‖ ^ 2 := by
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]

theorem diskRoot {p v : Plane} {r t : ℝ} (hs : ‖p+t • v‖ = r)
    (hin : ⟪v,p+t • v⟫_ℝ < 0) :
    0 < discriminant p v r ∧ nearTime p v r = t := by
  have hv : v ≠ 0 := by rintro rfl; simp at hin
  have hn : ‖v‖ ^ 2 ≠ 0 := by positivity
  have he : discriminant p v r = (-⟪v,p+t • v⟫_ℝ)^2 := by
    rw [← hs,discriminant,flightSquare,flightRadial]
    ring
  have hp := neg_pos.mpr hin
  refine ⟨he.symm ▸ (sq_pos_of_pos hp), ?_⟩
  rw [nearTime,he,Real.sqrt_sq hp.le,flightRadial,div_eq_iff hn]
  ring

theorem diskRootHit {p v : Plane} {r : ℝ} (hr : 0 < r) (hv : v ≠ 0)
    (hd : 0 < discriminant p v r) :
    ‖p+nearTime p v r • v‖ = r ∧ ⟪v,p+nearTime p v r • v⟫_ℝ < 0 := by
  have hn : ‖v‖ ^ 2 ≠ 0 := by positivity
  have he : ⟪v,p+nearTime p v r • v⟫_ℝ = -Real.sqrt (discriminant p v r) := by
    rw [flightRadial,nearTime,div_mul_cancel₀ _ hn]
    ring
  refine ⟨?_,he.symm ▸ neg_lt_zero.mpr (Real.sqrt_pos.mpr hd)⟩
  apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
  apply mul_left_cancel₀ hn
  have he' := congrArg (fun x : ℝ => x ^ 2) he
  change ⟪v,p+nearTime p v r • v⟫_ℝ ^ 2 = (-Real.sqrt (discriminant p v r)) ^ 2 at he'
  rw [neg_sq,Real.sq_sqrt hd.le,flightRadial] at he'
  rw [flightSquare]
  unfold discriminant at he'
  linear_combination he'

theorem diskNear {Y : Type*} {l : Filter Y} {P V : Y → Plane} {p v : Plane}
    {T : Table} (h : Valid T) (i : Fin T.n) {t : ℝ}
    (hp : Tendsto P l (𝓝 p)) (hv : Tendsto V l (𝓝 v))
    (hh : hit T (.inr i) (p+t • v) v) :
    ∃ S : Y → ℝ, Tendsto S l (𝓝 t) ∧
      ∀ᶠ y in l, hit T (.inr i) (P y+S y • V y) (V y) := by
  have hs : dist (p+t • v) (T.c i) = T.rad i := hh.1
  have hin : ⟪v,p+t • v - T.c i⟫_ℝ < 0 := hh.2
  rw [dist_eq_norm,add_sub_right_comm] at hs
  rw [add_sub_right_comm] at hin
  have hn : v ≠ 0 := by rintro rfl; simp at hin
  obtain ⟨hd,ht⟩ := diskRoot hs hin
  have hp' := hp.sub (tendsto_const_nhds (x := T.c i))
  have hi : Tendsto (fun y => ⟪V y,P y-T.c i⟫_ℝ) l (𝓝 ⟪v,p-T.c i⟫_ℝ) :=
    hv.inner hp'
  have hd' : Tendsto (fun y => discriminant (P y-T.c i) (V y) (T.rad i)) l
      (𝓝 (discriminant (p-T.c i) v (T.rad i))) :=
    (hi.pow 2).sub ((hv.norm.pow 2).mul ((hp'.norm.pow 2).sub tendsto_const_nhds))
  have ht' : Tendsto (fun y => nearTime (P y-T.c i) (V y) (T.rad i)) l (𝓝 t) := by
    rw [← ht]
    exact (hi.neg.sub hd'.sqrt).div (hv.norm.pow 2) (by positivity)
  refine ⟨_,ht',?_⟩
  filter_upwards [hv.eventually_ne hn, hd'.eventually (lt_mem_nhds hd)] with y hy hy'
  obtain ⟨h₁,h₂⟩ := diskRootHit (p := P y - T.c i) (h.positive i) hy hy'
  constructor
  · change dist _ (T.c i) = T.rad i
    rw [dist_eq_norm,add_sub_right_comm]
    exact h₁
  · change ⟪V y,_ - T.c i⟫_ℝ < 0
    rw [add_sub_right_comm]
    exact h₂

theorem hitSolid {T : Table} {j : Wall T} {p v : Plane} (hh : hit T j p v) :
    p ∈ solid (wall T j) := reflectingSolid _ hh.1

theorem hitNe {T : Table} {j : Wall T} {p v : Plane} (hh : hit T j p v) :
    v ≠ 0 := by
  rintro rfl
  cases j with
  | inl i => exact hh.2 ⟨0,by simp⟩
  | inr i =>
    have h : ⟪(0 : Plane),p - T.c i⟫_ℝ < 0 := hh.2
    simp at h

theorem hitBack {T : Table} {j : Wall T} {p v : Plane} (hh : hit T j p v) :
    hit T j p (-((wall T j).reflect p v)) := by
  refine ⟨hh.1,?_⟩
  cases j with
  | inl i =>
    let d := T.b i - T.a i
    let s := (2 * ⟪v,d⟫_ℝ) / ‖d‖ ^ 2
    change ¬ ∃ t : ℝ, -(s • d - v) = t • d
    rintro ⟨t,ht⟩
    apply hh.2
    refine ⟨t+s,?_⟩
    change v = (t+s) • d
    rw [add_smul,← ht]
    abel
  | inr i =>
    let d := p - T.c i
    have hi : ⟪v,d⟫_ℝ < 0 := hh.2
    have hn : d ≠ 0 := by intro he; rw [he,inner_zero_right] at hi; exact lt_irrefl _ hi
    have hd : ‖d‖ ^ 2 ≠ 0 := by positivity
    change ⟪-(v - ((2 * ⟪v,d⟫_ℝ) / ‖d‖ ^ 2) • d),d⟫_ℝ < 0
    rw [inner_neg_left,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hd]
    linarith

theorem hitMiss {T : Table} {j : Wall T} {p v : Plane} (hh : hit T j p v)
    {s : ℝ} (hs : 0 < s) : p + s • (-v) ∉ solid (wall T j) := by
  cases j with
  | inl i =>
    have hp : p ∈ segment ℝ (T.a i) (T.b i) := hitSolid hh
    change p + s • (-v) ∉ segment ℝ (T.a i) (T.b i)
    rw [segment_eq_image' ℝ] at hp ⊢
    obtain ⟨r,_,hr⟩ := hp
    rintro ⟨t,_,ht⟩
    apply hh.2
    refine ⟨(r-t)/s,?_⟩
    have he : (r-t) • (T.b i - T.a i) = s • v := by
      have he := congrArg₂ (fun x y : Plane => x - y) hr ht
      dsimp only at he
      rw [add_sub_add_left_eq_sub,← sub_smul,smul_neg] at he
      rw [he]
      abel
    rw [div_eq_inv_mul,mul_smul,he,inv_smul_smul₀ hs.ne']
  | inr i =>
    have h₁ : dist p (T.c i) = T.rad i := hh.1
    have h₂ : ⟪v,p - T.c i⟫_ℝ < 0 := hh.2
    change ¬ dist (p+s • (-v)) (T.c i) ≤ T.rad i
    rw [← h₁,dist_eq_norm,dist_eq_norm,add_sub_right_comm,not_le,
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),flightSquare,inner_neg_left]
    nlinarith only [mul_pos hs (neg_pos.mpr h₂),mul_nonneg (sq_nonneg s) (sq_nonneg ‖-v‖)]

theorem reflectLim {Y : Type*} {l : Filter Y} {P V : Y → Plane} {p v : Plane}
    {T : Table} {j : Wall T} (hp : Tendsto P l (𝓝 p)) (hv : Tendsto V l (𝓝 v))
    (hh : hit T j p v) :
    Tendsto (fun y => (wall T j).reflect (P y) (V y)) l (𝓝 ((wall T j).reflect p v)) := by
  cases j with
  | inl i =>
    let d := T.b i - T.a i
    have hi : Tendsto (fun y => ⟪V y,d⟫_ℝ) l (𝓝 ⟪v,d⟫_ℝ) := hv.inner tendsto_const_nhds
    exact ((((tendsto_const_nhds (x := (2:ℝ))).mul hi).div_const (‖d‖ ^ 2)).smul
      (tendsto_const_nhds (x := d))).sub hv
  | inr i =>
    have h : ⟪v,p - T.c i⟫_ℝ < 0 := hh.2
    have hn : p - T.c i ≠ 0 := by intro he; rw [he,inner_zero_right] at h; exact lt_irrefl _ h
    have hd : ‖p - T.c i‖ ^ 2 ≠ 0 := by positivity
    have hu := hp.sub (tendsto_const_nhds (x := T.c i))
    have hi : Tendsto (fun y => ⟪V y,P y - T.c i⟫_ℝ) l (𝓝 ⟪v,p-T.c i⟫_ℝ) := hv.inner hu
    exact hv.sub ((((tendsto_const_nhds (x := (2:ℝ))).mul hi).div (hu.norm.pow 2) hd).smul hu)

def starts {Y : Type*} (T : Table) (l : Filter Y) (P V : Y → Plane) (p : Plane) : Prop :=
  ∀ j, p ∈ solid (wall T j) → ∀ᶠ y in l, ∀ s : ℝ, 0 < s →
    P y + s • V y ∉ solid (wall T j)

theorem startsAt {Y : Type*} {l : Filter Y} {P V : Y → Plane} {p : Plane}
    {T : Table} (h : Valid T) {j : Wall T} (hm : p ∈ solid (wall T j))
    (hs : ∀ᶠ y in l, hit T j (P y) (-(V y))) : starts T l P V p := by
  intro k hk
  have he : k = j := by
    by_contra hn
    exact Set.disjoint_left.mp (h.separate k j hn) hk hm
  subst k
  filter_upwards [hs] with y hy
  intro s hpos
  simpa only [neg_neg] using hitMiss hy hpos

theorem compactMiss {Y : Type*} {l : Filter Y} {P V : Y → Plane} {p v : Plane}
    {S : Y → ℝ} {t : ℝ} {K : Set Plane} (hk : IsCompact K)
    (hp : Tendsto P l (𝓝 p)) (hv : Tendsto V l (𝓝 v)) (ht : Tendsto S l (𝓝 t))
    (hn : v ≠ 0) (b : ℝ) (hc : ∀ s : ℝ, 0 ≤ s → b*s ≤ t → p + s • v ∉ K) :
    ∀ᶠ y in l, ∀ s : ℝ, 0 ≤ s → b*s ≤ S y → P y + s • V y ∉ K := by
  let D := Plane × Plane × ℝ
  let u : D := (p,v,t)
  let tau (w : D) (x : Plane) := ‖x-w.1‖ / ‖w.2.1‖
  let safe (w : D) (x : Plane) :=
    w.2.2 < b*tau w x ∨ w.1 + tau w x • w.2.1 ≠ x
  have hu : ∀ᶠ w in 𝓝 u, ∀ x ∈ K, safe w x := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have hid : Tendsto (fun z : D × Plane => z) (𝓝 (u,x)) (𝓝 (u,x)) := tendsto_id
    have hx' := hid.snd_nhds
    have hw := hid.fst_nhds
    have h₁ := hw.fst_nhds
    have h₂ := hw.snd_nhds.fst_nhds
    have h₃ := hw.snd_nhds.snd_nhds
    have ha : Tendsto (fun z : D × Plane => tau z.1 z.2) (𝓝 (u,x)) (𝓝 (tau u x)) :=
      (hx'.sub h₁).norm.div h₂.norm (norm_ne_zero_iff.mpr hn)
    by_cases hs : b*tau u x ≤ t
    · have hne : p + tau u x • v - x ≠ 0 := by
        apply sub_ne_zero.mpr
        intro he
        exact hc _ (by unfold tau; positivity) hs (he.symm ▸ hx)
      filter_upwards [((h₁.add (ha.smul h₂)).sub hx').eventually_ne hne] with z hz
      exact Or.inr (sub_ne_zero.mp hz)
    · filter_upwards [h₃.eventually_lt ((tendsto_const_nhds (x := b)).mul ha)
        (lt_of_not_ge hs)] with z hz
      exact Or.inl hz
  filter_upwards [(hp.prodMk_nhds (hv.prodMk_nhds ht)).eventually hu,
    hv.eventually_ne hn] with y hy hyn
  intro s hs hb hm
  have he : tau (P y,V y,S y) (P y + s • V y) = s := by
    change ‖P y + s • V y - P y‖ / ‖V y‖ = s
    rw [add_sub_cancel_left,norm_smul_of_nonneg hs,mul_div_cancel_right₀ _
      (norm_ne_zero_iff.mpr hyn)]
  have hsafe := hy _ hm
  unfold safe at hsafe
  rw [he] at hsafe
  exact hsafe.elim (not_lt.mpr hb) (fun h => h rfl)

theorem stableTail {Y : Type*} {l : Filter Y} {P V : Y → Plane} {p v : Plane}
    {T : Table} (hp : Tendsto P l (𝓝 p)) (hv : Tendsto V l (𝓝 v)) (hn : v ≠ 0)
    (ha : starts T l P V p) (hc : ∀ s : ℝ, 0 < s → clear T (p+s • v)) :
    ∀ᶠ y in l, ∀ s : ℝ, 0 < s → clear T (P y+s • V y) := by
  have h : ∀ᶠ y in l, ∀ j, ∀ s : ℝ, 0 < s → P y+s • V y ∉ solid (wall T j) := by
    apply eventually_all.mpr
    intro j
    by_cases hm : p ∈ solid (wall T j)
    · exact ha j hm
    have h₁ : ∀ s : ℝ, 0 ≤ s → 0*s ≤ 0 → p+s • v ∉ solid (wall T j) := by
      intro s hs _
      rcases hs.eq_or_lt with e|e
      · subst s
        simpa using hm
      exact hc s e j
    filter_upwards [compactMiss (compactSolid _) hp hv (tendsto_const_nhds (x := (0:ℝ)))
      hn 0 h₁] with y hy
    exact fun s hs => hy s hs.le (by simp)
  exact h.mono fun y hy s hs j => hy j s hs

theorem stableApproach {Y : Type*} {l : Filter Y} {P V : Y → Plane} {p v : Plane}
    {T : Table} (h : Valid T) {j : Wall T} {t : ℝ} {S : Y → ℝ}
    (hp : Tendsto P l (𝓝 p)) (hv : Tendsto V l (𝓝 v)) (ht : Tendsto S l (𝓝 t))
    (ha : starts T l P V p) (hc : ∀ s : ℝ, 0 < s → s < t → clear T (p+s • v))
    (hn : v ≠ 0) (hh : p+t • v ∈ solid (wall T j)) :
    ∀ᶠ y in l, hit T j (P y+S y • V y) (V y) →
      ∀ s : ℝ, 0 < s → s < S y → clear T (P y+s • V y) := by
  have H : ∀ᶠ y in l, ∀ k, hit T j (P y+S y • V y) (V y) → ∀ s : ℝ, 0 < s → s < S y →
      P y+s • V y ∉ solid (wall T k) := by
    apply eventually_all.mpr
    intro k
    by_cases hj : k = j
    · subst k
      apply Eventually.of_forall
      intro y hy s _ hs
      have H := hitMiss hy (sub_pos.mpr hs)
      rw [smul_neg,sub_smul] at H
      rw [show P y + S y • V y + -(S y • V y - s • V y) = P y + s • V y by abel] at H
      exact H
    by_cases hm : p ∈ solid (wall T k)
    · exact (ha k hm).mono fun y hy _ s hs _ => hy s hs
    have h₁ : ∀ s : ℝ, 0 ≤ s → 1*s ≤ t → p+s • v ∉ solid (wall T k) := by
      intro s hs hs'
      rw [one_mul] at hs'
      rcases hs.eq_or_lt with e|e
      · subst s
        simpa using hm
      rcases hs'.eq_or_lt with e'|e'
      · subst s
        exact fun h' => Set.disjoint_left.mp (h.separate k j hj) h' hh
      exact hc s e e' k
    filter_upwards [compactMiss (compactSolid _) hp hv ht hn 1 h₁] with y hy
    exact fun _ s hs hs' => hy s hs.le (by simpa using hs'.le)
  exact H.mono fun y hy he s hs hs' k => hy k he s hs hs'

theorem stableLeg {Y : Type*} {l : Filter Y} {P V : Y → Plane} {p v : Plane}
    {T : Table} (h : Valid T) {j : Wall T} {t : ℝ} {S : Y → ℝ}
    (hp : Tendsto P l (𝓝 p)) (hv : Tendsto V l (𝓝 v)) (ht : Tendsto S l (𝓝 t))
    (ha : starts T l P V p) (hc : ∀ s : ℝ, 0 < s → s < t → clear T (p+s • v))
    (hh : hit T j (p+t • v) v) (he : ∀ᶠ y in l, hit T j (P y+S y • V y) (V y)) :
    ∀ᶠ y in l, ∀ s : ℝ, 0 < s → s < S y → clear T (P y+s • V y) := by
  filter_upwards [stableApproach h hp hv ht ha hc (hitNe hh) (hitSolid hh),he] with y hy hy'
  exact hy hy'

theorem stableRay {Y : Type*} {l : Filter Y} {P V : Y → Plane} {p v : Plane}
    {T : Table} (h : Valid T) {w : List (Wall T)}
    (hp : Tendsto P l (𝓝 p)) (hv : Tendsto V l (𝓝 v)) (hn : v ≠ 0)
    (ha : starts T l P V p) (hr : ray T w p v) :
    ∀ᶠ y in l, ray T w (P y) (V y) := by
  induction w generalizing p v P V with
  | nil =>
    rw [ray] at hr
    exact (stableTail hp hv hn ha hr).mono fun y hy => by rw [ray]; exact hy
  | cons j w ih =>
    rw [ray] at hr
    obtain ⟨t,ht,hc,hh,hr⟩ := hr
    have H : ∃ S : Y → ℝ, Tendsto S l (𝓝 t) ∧
        ∀ᶠ y in l, hit T j (P y+S y • V y) (V y) := by
      cases j with
      | inl i => exact slitNear h i hp hv hh
      | inr i => exact diskNear h i hp hv hh
    obtain ⟨S,hs,he⟩ := H
    have hp' := hp.add (hs.smul hv)
    have hv' := reflectLim hp' hv hh
    have hn' := neg_ne_zero.mp (hitNe (hitBack hh))
    have ha' : starts T l (fun y => P y+S y • V y)
        (fun y => (wall T j).reflect (P y+S y • V y) (V y)) (p+t • v) :=
      startsAt h (hitSolid hh) (he.mono fun y hy => hitBack hy)
    filter_upwards [hs.eventually (lt_mem_nhds ht),stableLeg h hp hv hs ha hc hh he,
      he,ih hp' hv' hn' ha' hr] with y hy h₁ h₂ h₃
    rw [ray]
    exact ⟨S y,hy,h₁,h₂,h₃⟩

theorem vecNorm (x : ℝ) : ‖vec x‖ = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (vec x)
  rw [Fin.sum_univ_two] at h
  change ‖vec x‖ ^ 2 = vec x 0 ^ 2 + vec x 1 ^ 2 at h
  have he : vec x 0 ^ 2 + vec x 1 ^ 2 = 1 := by simp [vec,Real.cos_sq_add_sin_sq]
  rw [he] at h
  nlinarith [norm_nonneg (vec x)]

theorem vecInner (x y : ℝ) : ⟪vec x,vec y⟫_ℝ = Real.cos (x-y) := by
  simp [vec,PiLp.inner_apply,Fin.sum_univ_two,Real.cos_sub,mul_comm]

theorem onDisk {T : Table} (h : Valid T) (i : Fin T.n) (z : XY) :
    dist (contact T i z) (T.c i) = T.rad i := by
  rw [dist_eq_norm,contact,add_sub_cancel_left,norm_smul_of_nonneg (h.positive i).le,
    vecNorm,mul_one]

theorem intoPast {T : Table} (h : Valid T) (i : Fin T.n) {z : XY} (hz : z ∈ strip) :
    hit T (.inr i) (contact T i z) (-vec z.1) := by
  refine ⟨onDisk h i z,?_⟩
  change ⟪-vec z.1,contact T i z - T.c i⟫_ℝ < 0
  rw [contact,add_sub_cancel_left,inner_neg_left,real_inner_smul_right,vecInner,neg_lt_zero]
  apply mul_pos (h.positive i)
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [hz.1,hz.2]

theorem intoFuture {T : Table} (h : Valid T) (i : Fin T.n) {z : XY} (hz : z ∈ strip) :
    hit T (.inr i) (contact T i z) (vec z.2) := by
  refine ⟨onDisk h i z,?_⟩
  change ⟪vec z.2,contact T i z - T.c i⟫_ℝ < 0
  rw [contact,add_sub_cancel_left,real_inner_smul_right,vecInner]
  apply mul_neg_of_pos_of_neg (h.positive i)
  rw [← neg_pos,← Real.cos_sub_pi]
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [hz.1,hz.2]

theorem diskOpen {T : Table} (h : Valid T) (i : Fin T.n) {V : XY → Plane}
    (hv : Continuous V) (hi : ∀ z ∈ strip, hit T (.inr i) (contact T i z) (-(V z))) :
    IsOpen {z ∈ strip | exitFrom T (contact T i z) (V z)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,w,hw⟩
  have hc : Continuous (contact T i) := by unfold contact vec; fun_prop
  have hn := neg_ne_zero.mp (hitNe (hi z hz))
  have hs : ∀ᶠ u in 𝓝 z, u ∈ strip := stripOpen.mem_nhds hz
  have ha : starts T (𝓝 z) (contact T i) V (contact T i z) :=
    startsAt h (hitSolid (hi z hz)) (hs.mono hi)
  apply eventually_mem_set.mp
  filter_upwards [hs,stableRay h (hc.tendsto z) (hv.tendsto z) hn ha hw] with u hu hu'
  exact ⟨hu,w,hu'⟩

theorem openEnds {T : Table} (h : Valid T) (i : Fin T.n) :
    IsOpen (escape T i) ∧ IsOpen (past T i) := by
  constructor
  · exact diskOpen h i (V := fun z => vec z.1) (by unfold vec; fun_prop)
      (fun _ hz => intoPast h i hz)
  · apply diskOpen h i (V := fun z => -vec z.2) (by unfold vec; fun_prop)
    intro z hz
    rw [neg_neg]
    exact intoFuture h i hz

theorem vecDot (y : ℝ) (p : Plane) :
    ⟪vec y,p⟫_ℝ = Real.cos y * p 0 + Real.sin y * p 1 := by
  simp [vec,PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

theorem vecWedge (y : ℝ) (p : Plane) :
    wedge (vec y) p = Real.cos y * p 1 - Real.sin y * p 0 := by
  simp [wedge,vec]

theorem unitAngle {v : Plane} (h : ‖v‖ = 1) : ∃ y : ℝ, v = vec y := by
  let z : ℂ := ⟨v 0,v 1⟩
  have hn : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    have he := EuclideanSpace.real_norm_sq_eq v
    rw [Fin.sum_univ_two,h] at he
    dsimp only [z]
    nlinarith only [he]
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  refine ⟨z.arg,?_⟩
  ext i
  have hr : Real.cos z.arg = v 0 := by rw [Complex.cos_arg hz,hn,div_one]
  have hi : Real.sin z.arg = v 1 := by rw [Complex.sin_arg,hn,div_one]
  fin_cases i <;> simp [vec,hr,hi]

theorem lineComponents (y : ℝ) (p : Plane) :
    ⟪vec y,p⟫_ℝ ^ 2 + wedge (vec y) p ^ 2 = ‖p‖ ^ 2 := by
  rw [vecDot,vecWedge,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  linear_combination (p 0^2+p 1^2) * Real.cos_sq_add_sin_sq y

theorem lineExt {p q : Plane} {y : ℝ} (h : ⟪vec y,p⟫_ℝ = ⟪vec y,q⟫_ℝ)
    (h' : wedge (vec y) p = wedge (vec y) q) : p = q := by
  have he : wedge (vec y) (p-q) = 0 := by
    rw [vecWedge]
    rw [vecWedge,vecWedge] at h'
    simp
    linear_combination h'
  have hd : ⟪vec y,p-q⟫_ℝ = 0 := by rw [inner_sub_right,h,sub_self]
  have hs := lineComponents y (p-q)
  rw [hd,he] at hs
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p-q)]))

theorem wedgeFlight (v p : Plane) (t : ℝ) : wedge v (p+t • v) = wedge v p := by
  simp [wedge]
  ring

theorem wedgeRadial (y φ a : ℝ) :
    wedge (vec y) (a • vec φ) = a * Real.sin (φ-y) := by
  simp [wedge,vec,Real.sin_sub]
  ring

def bend (o : Plane) (a y : ℝ) : ℝ := Real.arcsin (wedge (vec y) o / a)

def newAngle (o : Plane) (a y : ℝ) : ℝ := y-Real.pi-2*bend o a y

def alongTo (o : Plane) (a y : ℝ) : ℝ := -⟪vec y,o⟫_ℝ - a*Real.cos (bend o a y)

theorem bendStrip {o : Plane} {a y : ℝ}
    (hb : wedge (vec y) o / a ∈ Set.Ioo (-1 : ℝ) 1) :
    (newAngle o a y,y) ∈ strip := by
  have lo := Real.neg_pi_div_two_lt_arcsin.mpr hb.1
  have hi := Real.arcsin_lt_pi_div_two.mpr hb.2
  change y-Real.pi-2*bend o a y < y ∧ y < y-Real.pi-2*bend o a y+2*Real.pi
  unfold bend
  constructor <;> linarith

theorem lineToDisk {T : Table} (h : Valid T) (i : Fin T.n) {o : Plane} {y : ℝ}
    (hb : wedge (vec y) o / T.rad i ∈ Set.Ioo (-1 : ℝ) 1) :
    contact T i (newAngle o (T.rad i) y,y) - T.c i =
      o + alongTo o (T.rad i) y • vec y := by
  let a := T.rad i
  let u := bend o a y
  have he : (newAngle o a y+y-Real.pi)/2 = y-u-Real.pi := by
    unfold newAngle
    dsimp [u]
    ring
  have hu : Real.sin u = wedge (vec y) o / a := Real.sin_arcsin hb.1.le hb.2.le
  change T.c i + a • vec ((newAngle o a y+y-Real.pi)/2) - T.c i =
    o + alongTo o a y • vec y
  rw [add_sub_cancel_left,he]
  apply lineExt (y := y)
  · rw [real_inner_smul_right,vecInner,flightRadial,vecNorm,
      show y - (y-u-Real.pi) = u+Real.pi by ring,Real.cos_add_pi]
    change a * -Real.cos u = ⟪vec y,o⟫_ℝ + (-⟪vec y,o⟫_ℝ - a*Real.cos u) * (1:ℝ)^2
    ring
  · rw [wedgeRadial,wedgeFlight,show y-u-Real.pi-y = -u-Real.pi by ring,
      Real.sin_sub_pi,Real.sin_neg,neg_neg,hu,mul_div_cancel₀ _ (h.positive i).ne']

theorem reflectVec (φ y : ℝ) :
    vec y - (2*Real.cos (y-φ)) • vec φ = vec (2*φ+Real.pi-y) := by
  have he : 2*φ+Real.pi-y = (φ-(y-φ))+Real.pi := by ring
  have hv : y = φ+(y-φ) := by ring
  rw [he]
  have hcos : Real.cos y = Real.cos φ * Real.cos (y-φ) - Real.sin φ * Real.sin (y-φ) := by
    rw [← Real.cos_add,← hv]
  have hsin : Real.sin y = Real.sin φ * Real.cos (y-φ) + Real.cos φ * Real.sin (y-φ) := by
    rw [← Real.sin_add,← hv]
  have hc : Real.cos (φ-(y-φ)+Real.pi) = -(Real.cos φ * Real.cos (y-φ) +
      Real.sin φ * Real.sin (y-φ)) := by rw [Real.cos_add_pi,Real.cos_sub φ]
  have hs : Real.sin (φ-(y-φ)+Real.pi) = -(Real.sin φ * Real.cos (y-φ) -
      Real.cos φ * Real.sin (y-φ)) := by rw [Real.sin_add_pi,Real.sin_sub φ]
  ext i
  fin_cases i
  · simp [vec,hc]
    linear_combination hcos
  · simp [vec,hs]
    linear_combination hsin

theorem diskReflect {T : Table} (h : Valid T) (i : Fin T.n) (z : XY) :
    (wall T (.inr i)).reflect (contact T i z) (vec z.2) = vec z.1 := by
  let φ := (z.1+z.2-Real.pi)/2
  have hn : ‖contact T i z - T.c i‖ = T.rad i := by
    rw [← dist_eq_norm]
    exact onDisk h i z
  have he : contact T i z - T.c i = T.rad i • vec φ := add_sub_cancel_left _ _
  have hr := h.positive i
  rw [wall,Mirror.reflect,hn,he,real_inner_smul_right,vecInner,smul_smul]
  rw [show 2 * (T.rad i * Real.cos (z.2-φ)) / T.rad i ^ 2 * T.rad i =
    2 * Real.cos (z.2-φ) by field_simp,reflectVec]
  congr 1
  dsimp [φ]
  ring

theorem offsetDeriv (o : Plane) (y : ℝ) :
    HasStrictDerivAt (fun s => wedge (vec s) o) (-⟪vec y,o⟫_ℝ) y := by
  simp only [vecWedge,vecDot]
  have h := ((Real.hasStrictDerivAt_cos y).mul_const (o 1)).sub
    ((Real.hasStrictDerivAt_sin y).mul_const (o 0))
  rw [show -(Real.cos y * o 0 + Real.sin y * o 1) =
    -Real.sin y * o 1 - Real.cos y * o 0 by ring]
  exact h

theorem expandAngle {o : Plane} {a y : ℝ} (ha : 0 < a)
    (hb : wedge (vec y) o / a ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < alongTo o a y) :
    ∃ d, d < -1 ∧ HasStrictDerivAt (newAngle o a) d y := by
  let u := wedge (vec y) o / a
  have hc : 0 < Real.cos (Real.arcsin u) :=
    Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arcsin.mpr hb.1,
      Real.arcsin_lt_pi_div_two.mpr hb.2⟩
  have hd := (Real.hasStrictDerivAt_arcsin hb.1.ne' hb.2.ne).comp y
    ((offsetDeriv o y).div_const a)
  have hl : HasStrictDerivAt (fun t : ℝ => t-Real.pi) 1 y := by
    have hf := (hasStrictDerivAt_id y).sub (hasStrictDerivAt_const y Real.pi)
    rw [sub_zero] at hf
    exact hf
  refine ⟨_,?_,hl.sub (hd.const_mul 2)⟩
  change 1 - 2 * (1 / Real.sqrt (1 - u ^ 2) * (-⟪vec y,o⟫_ℝ / a)) < -1
  rw [← Real.cos_arcsin]
  change 0 < -⟪vec y,o⟫_ℝ - a * Real.cos (Real.arcsin u) at ht
  have h₁ : 1 < 1 / Real.cos (Real.arcsin u) * (-⟪vec y,o⟫_ℝ / a) := by
    rw [div_mul_eq_mul_div,one_mul,one_lt_div hc,lt_div_iff₀ ha]
    linarith
  linarith

theorem inversePencil {S : Set XY} {f : ℝ → ℝ} {y d : ℝ} (hd : d < -1)
    (hf : HasStrictDerivAt f d y) (hz : (f y,y) ∈ strip)
    (hs : ∀ᶠ t in 𝓝 y, (f t,t) ∈ S) : Pencil S := by
  have hn : d ≠ 0 := by linarith
  let g := hf.localInverse f d y hn
  have hg : HasStrictDerivAt g d⁻¹ (f y) := hf.to_localInverse hn
  have he : g (f y) = y := (hf.eventually_left_inverse hn).self_of_nhds
  have hi : ∀ᶠ x in 𝓝 (f y), f (g x) = x := hf.eventually_right_inverse hn
  have hq : |d⁻¹| < 1 := by
    rw [abs_inv,abs_of_neg (show d < 0 by linarith)]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨q,hq,hq'⟩ := exists_between hq
  have hq₀ := (abs_nonneg _).trans hq.le
  obtain ⟨U,hu,hl⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt
    ⟨q,hq₀⟩ (by
      rw [ContinuousLinearMap.nnnorm_toSpanSingleton]
      change ‖d⁻¹‖ < q
      rwa [Real.norm_eq_abs])
  have ht : Tendsto g (𝓝 (f y)) (𝓝 y) := by
    have H := hg.hasDerivAt.continuousAt.tendsto
    rwa [he] at H
  have H : ∀ᶠ x in 𝓝 (f y), x ∈ U ∧ (x,g x) ∈ S := by
    filter_upwards [hu,hi,ht.eventually hs] with x hx hx' hx''
    exact ⟨hx,by rwa [hx'] at hx''⟩
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp H
  have hi' (x : ℝ) (hx : |x-f y| ≤ r) : x ∈ U ∧ (x,g x) ∈ S :=
    hr' (by rwa [Metric.mem_closedBall,Real.dist_eq])
  refine ⟨(f y,y),hz,q,r,hq₀,hq',hr,g,⟨he,?_⟩,?_⟩
  · intro u v hu hv
    have h := lipschitzOnWith_iff_dist_le_mul.mp hl u (hi' u hu).1 v (hi' v hv).1
    rw [Real.dist_eq,Real.dist_eq] at h
    exact h
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    change t = g x at ht
    subst t
    exact (hi' x hx).2

theorem pencilOfNearby {S : Set XY} {o : Plane} {a y : ℝ} (ha : 0 < a)
    (hb : wedge (vec y) o / a ∈ Set.Icc (-1 : ℝ) 1)
    (ht : 0 < alongTo o a y)
    (hs : ∀ᶠ t in 𝓝 y, wedge (vec t) o / a ∈ Set.Ioo (-1 : ℝ) 1 →
      (newAngle o a t,t) ∈ S) : Pencil S := by
  let b (t : ℝ) := wedge (vec t) o / a
  have hcos := Real.cos_arcsin_nonneg (wedge (vec y) o / a)
  have hp : 0 < -⟪vec y,o⟫_ℝ := by
    unfold alongTo bend at ht
    linarith [mul_nonneg ha.le hcos]
  have hd : HasStrictDerivAt b (-⟪vec y,o⟫_ℝ/a) y := (offsetDeriv o y).div_const a
  have he : map b (𝓝 y) = 𝓝 (b y) := hd.map_nhds_eq (div_pos hp ha).ne'
  have hc : Continuous (alongTo o a) := by unfold alongTo bend wedge vec; fun_prop
  have hgood : ∀ᶠ t in 𝓝 y, 0 < alongTo o a t ∧ (b t ∈ Set.Ioo (-1 : ℝ) 1 →
      (newAngle o a t,t) ∈ S) :=
    ((hc.tendsto y).eventually (lt_mem_nhds ht)).and hs
  by_contra hn
  have hbad : ∀ᶠ t in 𝓝 y, b t ∉ Set.Ioo (-1 : ℝ) 1 := by
    filter_upwards [eventually_eventually_nhds.mpr hgood] with t hu
    intro ht'
    obtain ⟨d,hd',hd''⟩ := expandAngle ha ht' hu.self_of_nhds.1
    apply hn
    apply inversePencil hd' hd'' (bendStrip ht')
    have hbt := ((offsetDeriv o t).div_const a).hasDerivAt.continuousAt.tendsto
    filter_upwards [hu,hbt.eventually (isOpen_Ioo.mem_nhds ht')] with u hu' hb'
    exact hu'.2 hb'
  have hmem : (Set.Ioo (-1 : ℝ) 1)ᶜ ∈ map b (𝓝 y) := hbad
  rw [he] at hmem
  have hcl : b y ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
    exact hb
  exact (mem_closure_iff_frequently.mp hcl) hmem

theorem firstSolid {T : Table} {p v : Plane}
    (hp : ∀ i, p ∉ solid (wall T (.inr i))) {u : ℝ} (hu : 0 < u)
    {i : Fin T.n} (hm : p+u • v ∈ solid (wall T (.inr i))) :
    ∃ t : ℝ, 0 < t ∧ t ≤ u ∧ (∀ s : ℝ, 0 < s → s < t → ∀ j,
      p+s • v ∉ solid (wall T (.inr j))) ∧
      ∃ j, p+t • v ∈ solid (wall T (.inr j)) := by
  let K := ⋃ j, solid (wall T (.inr j))
  let S := Set.Ici (0 : ℝ) ∩ (fun s : ℝ => p+s • v) ⁻¹' K
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j => (compactSolid _).isClosed
  have hS : IsClosed S := isClosed_Ici.inter (hK.preimage (by fun_prop))
  have hm' : u ∈ S := ⟨hu.le,Set.mem_iUnion.mpr ⟨i,hm⟩⟩
  have hl := hS.isLeast_csInf ⟨u,hm'⟩ ⟨0,fun _ h => h.1⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (show p+sInf S • v ∈ K from hl.1.2)
  have hn : 0 < sInf S := by
    refine lt_of_le_of_ne hl.1.1 ?_
    intro he
    rw [← he,zero_smul,add_zero] at hj
    exact hp _ hj
  refine ⟨sInf S,hn,hl.2 hm',?_,j,hj⟩
  intro s hs hst k hk
  exact hst.not_ge (hl.2 ⟨hs.le,Set.mem_iUnion.mpr ⟨k,hk⟩⟩)

theorem weakEntry {p c : Plane} {y t a : ℝ} (ht : 0 < t)
    (hm : dist (p+t • vec y) c ≤ a)
    (hc : ∀ s : ℝ, 0 < s → s < t → ¬ dist (p+s • vec y) c ≤ a) :
    ‖p+t • vec y - c‖ = a ∧ ⟪vec y,p+t • vec y - c⟫_ℝ ≤ 0 := by
  have hn : a ≤ dist (p+t • vec y) c := by
    have hf : Continuous (fun s : ℝ => dist (p+s • vec y) c) := by fun_prop
    apply ge_of_tendsto ((hf.tendsto t).mono_left
      (show 𝓝[<] t ≤ 𝓝 t from nhdsWithin_le_nhds))
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    exact (lt_of_not_ge (hc s hs.1 hs.2)).le
  have he := le_antisymm hm hn
  rw [dist_eq_norm] at he
  refine ⟨he,?_⟩
  by_contra! hpos
  let w := p+t • vec y - c
  let d := min (t/2) ⟪vec y,w⟫_ℝ
  have hd : 0 < d := lt_min (half_pos ht) hpos
  have hd' : d ≤ ⟪vec y,w⟫_ℝ := min_le_right _ _
  have hd'' : d ≤ t/2 := min_le_left _ _
  apply hc (t-d) (by linarith) (by linarith)
  rw [dist_eq_norm,← he,show p+(t-d) • vec y - c = w + (-d) • vec y by
    dsimp [w]; rw [sub_smul,neg_smul]; abel]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [flightSquare,vecNorm]
  change ‖w‖^2 + 2 * -d * ⟪vec y,w⟫_ℝ + (-d)^2 * (1:ℝ)^2 ≤ ‖w‖^2
  nlinarith only [mul_le_mul_of_nonneg_left hd' hd.le,sq_nonneg d]

theorem weakLength {o : Plane} {a y t : ℝ} (ha : 0 < a) (he : ‖o+t • vec y‖ = a)
    (hi : ⟪vec y,o+t • vec y⟫_ℝ ≤ 0) :
    wedge (vec y) o / a ∈ Set.Icc (-1 : ℝ) 1 ∧ alongTo o a y = t := by
  have h := lineComponents y (o+t • vec y)
  rw [wedgeFlight,he] at h
  have hu : |wedge (vec y) o| ≤ a := by
    apply le_of_sq_le_sq _ ha.le
    rw [sq_abs]
    nlinarith only [h,sq_nonneg ⟪vec y,o+t • vec y⟫_ℝ]
  have hb : wedge (vec y) o / a ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc,le_div_iff₀ ha,div_le_iff₀ ha,one_mul,neg_one_mul]
    exact abs_le.mp hu
  have hs : a * Real.sin (bend o a y) = wedge (vec y) o := by
    rw [bend,Real.sin_arcsin hb.1 hb.2,mul_div_cancel₀ _ ha.ne']
  have hcos : a * Real.cos (bend o a y) = -⟪vec y,o+t • vec y⟫_ℝ := by
    apply (sq_eq_sq₀ (mul_nonneg ha.le (Real.cos_arcsin_nonneg _)) (neg_nonneg.mpr hi)).mp
    rw [neg_sq]
    rw [← hs] at h
    change (a * Real.cos (bend o a y)) ^ 2 = _
    linear_combination a^2 * Real.cos_sq_add_sin_sq (bend o a y) - h
  rw [flightRadial,vecNorm] at hcos
  exact ⟨hb,by unfold alongTo; linarith⟩

def lit (T : Table) (p q v : Plane) : Prop :=
  ∃ u : Plane, ‖u‖ = 1 ∧ ∃ w : List (Fin T.k), arrive T q v (w.map Sum.inl) p u

theorem extendArrival {T : Table} {p u q v q' v' : Plane} {w w' : List (Wall T)}
    (ha : arrive T q v w p u) (hb : arrive T q' v' w' q v) :
    arrive T q' v' (w ++ w') p u := by
  induction w generalizing p u with
  | nil =>
    rw [arrive] at ha
    rw [List.nil_append,ha.1,ha.2]
    exact hb
  | cons j w ih =>
    rw [arrive] at ha
    obtain ⟨t,ht,hc,hh,hw⟩ := ha
    rw [List.cons_append,arrive]
    exact ⟨t,ht,hc,hh,ih hw⟩

structure Fan (T : Table) (p q : Plane) (y : ℝ) where
  o : Plane
  D : ℝ → ℝ
  lim : Tendsto D (𝓝 y) (𝓝 (D y))
  pos : 0 ≤ D y
  atCenter : o+D y • vec y = q
  rays : ∀ᶠ s in 𝓝 y, lit T p (o+D s • vec s) (vec s)
  start : starts T (𝓝 y) (fun s => o+D s • vec s) vec q
  outside : ∀ i, q ∉ solid (wall T (.inr i))

def fanPoint {T : Table} {p q : Plane} {y : ℝ} (f : Fan T p q y) (s : ℝ) :=
  f.o+f.D s • vec s

theorem vecCont : Continuous vec := by unfold vec; fun_prop

theorem fanLim {T : Table} {p q : Plane} {y : ℝ} (f : Fan T p q y) :
    Tendsto (fanPoint f) (𝓝 y) (𝓝 q) := by
  have h := (tendsto_const_nhds (x := f.o)).add (f.lim.smul (vecCont.tendsto y))
  rwa [f.atCenter] at h

theorem firstPencil {T : Table} (h : Valid T) {p q : Plane} {y : ℝ} (f : Fan T p q y)
    {t : ℝ} (ht : 0 < t) (hc : ∀ s : ℝ, 0 < s → s < t → clear T (q+s • vec y))
    {i : Fin T.n} (hm : q+t • vec y ∈ solid (wall T (.inr i))) :
    Pencil (sourceImage T p i) := by
  let o := f.o-T.c i
  let a := T.rad i
  let S (s : ℝ) := alongTo o a s - f.D s
  obtain ⟨he,hi⟩ := weakEntry (p := q) (y := y) (c := T.c i) (a := a) ht hm
    (fun s hs hs' => hc s hs hs' (.inr i))
  have hq : q+t • vec y-T.c i = o+(f.D y+t) • vec y := by
    dsimp [o]
    conv_lhs => rw [← f.atCenter]
    rw [add_smul]
    abel
  rw [hq] at he hi
  obtain ⟨hb,hlen⟩ := weakLength (h.positive i) he hi
  have hv : vec y ≠ 0 := norm_ne_zero_iff.mp (by rw [vecNorm]; norm_num)
  have hS : Tendsto S (𝓝 y) (𝓝 t) := by
    have hf : Continuous (alongTo o a) := by unfold alongTo bend wedge vec; fun_prop
    have hlim := (hf.tendsto y).sub f.lim
    rw [hlen,add_sub_cancel_left] at hlim
    exact hlim
  have happ := stableApproach (j := .inr i) h (fanLim f) (vecCont.tendsto y) hS f.start hc hv hm
  apply pencilOfNearby (h.positive i) hb (by rw [hlen]; exact add_pos_of_nonneg_of_pos f.pos ht)
  filter_upwards [happ,hS.eventually (lt_mem_nhds ht),f.rays] with s hs hs' hr
  intro hbs
  let z : XY := (newAngle o a s,s)
  have hz : z ∈ strip := bendStrip hbs
  have hpos : fanPoint f s+S s • vec s = contact T i z := by
    have hline : contact T i z - T.c i = o + alongTo o a s • vec s := lineToDisk h i hbs
    apply sub_left_injective (b := T.c i)
    dsimp only
    rw [hline]
    dsimp only [fanPoint,S,o]
    rw [sub_smul]
    abel
  have hh : hit T (.inr i) (fanPoint f s+S s • vec s) (vec s) := by
    rw [hpos]
    exact intoFuture h i hz
  obtain ⟨u,hu,w,hw⟩ := hr
  refine ⟨u,hu,hz,w,extendArrival hw ?_⟩
  rw [arrive]
  refine ⟨S s,hs',hs hh,hh,?_⟩
  unfold fanPoint at hpos
  rw [arrive,hpos]
  exact ⟨rfl,diskReflect h i z⟩

def flipDir (d x : Plane) : Plane := ((2*⟪x,d⟫_ℝ) / ‖d‖^2) • d - x

def flipOrigin (a d o : Plane) : Plane := a + flipDir d (o-a)

theorem flipLine (a d o v : Plane) (t : ℝ) :
    flipOrigin a d o + t • flipDir d v = flipOrigin a d (o+t • v) := by
  unfold flipOrigin flipDir
  rw [add_sub_right_comm o,inner_add_left,real_inner_smul_left,mul_add,add_div,
    add_smul,smul_sub,smul_smul,show (2 * (t * ⟪v,d⟫_ℝ)) / ‖d‖^2 =
    t * ((2*⟪v,d⟫_ℝ) / ‖d‖^2) by ring]
  abel

theorem flipFixed {a b q : Plane} (hn : a ≠ b) (hq : q ∈ openSegment ℝ a b) :
    flipOrigin a (b-a) q = q := by
  rw [openSegment_eq_image' ℝ] at hq
  obtain ⟨r,_,hr⟩ := hq
  have hd := sub_ne_zero.mpr hn.symm
  have hs : ‖b-a‖^2 ≠ 0 := by positivity
  rw [← hr,flipOrigin,flipDir,add_sub_cancel_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,← mul_assoc,mul_div_cancel_right₀ _ hs,
    two_mul,add_smul,add_sub_cancel_right]

theorem vecPi (x : ℝ) : vec (x+Real.pi) = -vec x := by
  simp [vec,Real.cos_add_pi,Real.sin_add_pi,add_comm]

theorem flipVec {d : Plane} {φ : ℝ} (hn : d ≠ 0) (hd : d = ‖d‖ • vec φ) (s : ℝ) :
    flipDir d (vec s) = vec (2*φ-s) := by
  have hr := norm_pos_iff.mpr hn
  have hi : ⟪vec s,d⟫_ℝ = ‖d‖ * Real.cos (s-φ) := by
    rw [← vecInner,← real_inner_smul_right,← hd]
  have he : (2 * ⟪vec s,d⟫_ℝ / ‖d‖^2) • d = (2 * Real.cos (s-φ)) • vec φ := by
    rw [hi]
    calc
      _ = (2 * (‖d‖ * Real.cos (s-φ)) / ‖d‖^2) • (‖d‖ • vec φ) := by rw [← hd]
      _ = _ := by rw [smul_smul]; congr 1; field_simp
  have hv := reflectVec φ s
  rw [show 2*φ+Real.pi-s = (2*φ-s)+Real.pi by ring,vecPi] at hv
  rw [flipDir,he,← neg_sub, hv,neg_neg]

theorem litAdvance {T : Table} {p q v : Plane} {j : Fin T.k} {t : ℝ} (hf : lit T p q v)
    (ht : 0 < t) (hc : ∀ s : ℝ, 0 < s → s < t → clear T (q+s • v))
    (hh : hit T (.inl j) (q+t • v) v) :
    lit T p (q+t • v) (flipDir (T.b j-T.a j) v) := by
  obtain ⟨u,hu,w,hw⟩ := hf
  refine ⟨u,hu,w ++ [j],?_⟩
  rw [List.map_append,List.map_cons,List.map_nil]
  apply extendArrival hw
  rw [arrive]
  refine ⟨t,ht,hc,hh,?_⟩
  rw [arrive]
  exact ⟨rfl,rfl⟩

theorem fanStep {T : Table} (h : Valid T) {p q : Plane} {y : ℝ} (f : Fan T p q y)
    (j : Fin T.k) {t : ℝ} (ht : 0 < t)
    (hc : ∀ s : ℝ, 0 < s → s < t → clear T (q+s • vec y))
    (hh : hit T (.inl j) (q+t • vec y) (vec y))
    {φ : ℝ} (hd : T.b j-T.a j = ‖T.b j-T.a j‖ • vec φ) :
    Nonempty (Fan T p (q+t • vec y) (2*φ-y)) := by
  let d := T.b j-T.a j
  let o := flipOrigin (T.a j) d f.o
  let B (s : ℝ) := 2*φ-s
  have he (s : ℝ) : B (B s) = s := by dsimp [B]; ring
  have hb : Tendsto B (𝓝 (B y)) (𝓝 y) := by
    have H : Continuous B := by unfold B; fun_prop
    have hn := H.tendsto (B y)
    rwa [he] at hn
  have hn : d ≠ 0 := sub_ne_zero.mpr (h.length j).symm
  have hv (s : ℝ) : flipDir d (vec s) = vec (B s) := flipVec hn hd s
  obtain ⟨S,hS,hH⟩ := slitNear h j (fanLim f) (vecCont.tendsto y) hh
  have ht' := hS.eventually (lt_mem_nhds ht)
  have hc' := stableLeg h (fanLim f) (vecCont.tendsto y) hS f.start hc hh hH
  let D (s : ℝ) := f.D (B s)+S (B s)
  have hD : D (B y) = f.D y + t := by unfold D; rw [he,eq_of_tendsto_nhds hS]
  have hlim : Tendsto D (𝓝 (B y)) (𝓝 (D (B y))) := by
    rw [hD]
    exact (f.lim.add hS).comp hb
  have hpt (s : ℝ) (hy : hit T (.inl j) (fanPoint f (B s)+S (B s) • vec (B s)) (vec (B s))) :
      o + D s • vec s = fanPoint f (B s)+S (B s) • vec (B s) := by
    have hv' := hv (B s)
    rw [he] at hv'
    rw [← hv',show o = flipOrigin (T.a j) d f.o from rfl,flipLine]
    have he' : f.o + D s • vec (B s) = fanPoint f (B s)+S (B s) • vec (B s) := by
      unfold D fanPoint
      rw [add_smul,add_assoc]
    rw [he']
    exact flipFixed (h.length j) hy.1
  have hpos : o+D (B y) • vec (B y) = q+t • vec y := by
    have hh' := hpt (B y) (hb.eventually hH).self_of_nhds
    rw [he,eq_of_tendsto_nhds hS,eq_of_tendsto_nhds (fanLim f)] at hh'
    exact hh'
  refine ⟨⟨o,D,hlim,by rw [hD]; exact add_nonneg f.pos ht.le,hpos,?_,?_,?_⟩⟩
  · filter_upwards [hb.eventually f.rays,hb.eventually ht',hb.eventually hc',
      hb.eventually hH] with s hs hs' hs'' hy
    have hl := litAdvance hs hs' hs'' hy
    change lit T p (fanPoint f (B s)+S (B s) • vec (B s)) (flipDir d (vec (B s))) at hl
    rw [hpt s hy]
    rwa [hv,he] at hl
  · apply startsAt h (hitSolid hh)
    filter_upwards [hb.eventually hH] with s hy
    rw [hpt s hy]
    have hi := hitBack hy
    change hit T (.inl j) (fanPoint f (B s)+S (B s) • vec (B s)) (-flipDir d (vec (B s))) at hi
    rwa [hv,he] at hi
  · intro i hi
    exact Set.disjoint_left.mp (h.separate (.inl j) (.inr i) (by simp)) (hitSolid hh) hi

def sourceGoal (T : Table) (p : Plane) : Prop :=
  (∃ v : Plane, ‖v‖ = 1 ∧ exitFrom T p v) ∨ ∃ i, Pencil (sourceImage T p i)

theorem legTest {T : Table} (h : Valid T) {p q : Plane} {y : ℝ} (f : Fan T p q y)
    {u : ℝ} (hu : 0 < u)
    (hc : ∀ s : ℝ, 0 < s → s < u → q+s • vec y ∈ MirrorEscape.free T.a T.b)
    (hn : ¬ sourceGoal T p) : ∀ i, q+u • vec y ∉ solid (wall T (.inr i)) := by
  intro i hi
  obtain ⟨t,ht,htu,ha,j,hj⟩ := firstSolid f.outside hu hi
  apply hn
  right
  refine ⟨j,firstPencil h f ht ?_ hj⟩
  intro s hs hs' k
  cases k with
  | inl l => exact hc s hs (hs'.trans_le htu) l
  | inr l => exact ha s hs hs' l

theorem litEscape {T : Table} {p q v : Plane} (hl : lit T p q v)
    (hc : ∀ s : ℝ, 0 < s → clear T (q+s • v)) : sourceGoal T p := by
  obtain ⟨u,hu,w,hw⟩ := hl
  exact Or.inl ⟨u,hu,attachRay hw ⟨[],by rw [ray]; exact hc⟩⟩

theorem followFan {T : Table} (h : Valid T) {p q : Plane} {y : ℝ}
    (hfree : p ∈ MirrorEscape.free T.a T.b) (f : Fan T p q y)
    {α : Fin T.k → MirrorEscape.Dir} (ha : MirrorEscape.Aligned T.a T.b α)
    {w : List (Fin T.k)} {u : MirrorEscape.Dir} (hu : MirrorEscape.velocity u = vec y)
    (ho : MirrorEscape.Outward T.a T.b α w q u) : sourceGoal T p := by
  induction w generalizing q y u with
  | nil =>
    rw [MirrorEscape.Outward] at ho
    have hf : ∀ s : ℝ, 0 < s → q+s • vec y ∈ MirrorEscape.free T.a T.b := by
      intro s hs
      rw [← hu]
      exact ho.2 s hs
    by_contra hn
    apply hn
    have hl := f.rays.self_of_nhds
    rw [f.atCenter] at hl
    apply litEscape hl
    intro s hs k
    cases k with
    | inl i => exact hf s hs i
    | inr i => exact legTest h f hs (fun t ht _ => hf t ht) hn i
  | cons j w ih =>
    rw [MirrorEscape.Outward] at ho
    obtain ⟨htr,t,ht,hc,hh,ho⟩ := ho
    unfold MirrorEscape.launch at hc hh ho
    rw [hu] at hc hh ho
    have hitj : hit T (.inl j) (q+t • vec y) (vec y) := by
      refine ⟨hh,?_⟩
      change ¬ ∃ r : ℝ, vec y = r • (T.b j-T.a j)
      intro he
      apply htr j
      change wedge (MirrorEscape.velocity u) (T.b j-T.a j) = 0
      rw [hu]
      exact (wedgeZero (sub_ne_zero.mpr (h.length j).symm)).mpr he
    by_contra hn
    have hclear : ∀ s : ℝ, 0 < s → s < t → clear T (q+s • vec y) := by
      intro s hs hs' k
      cases k with
      | inl i => exact hc s hs hs' i
      | inr i => exact legTest h f hs (fun r hr hr' => hc r hr (hr'.trans hs')) hn i
    obtain ⟨φ,hφ⟩ := unitAngle (MirrorEscape.unitVelocity (α j))
    have hd := ha j
    rw [hφ] at hd
    obtain ⟨f'⟩ := fanStep h f j ht hclear hitj hd
    have hnext : MirrorEscape.velocity (MirrorEscape.turn (α j) u) = vec (2*φ-y) := by
      have hv := flipVec (sub_ne_zero.mpr (h.length j).symm) hd y
      rw [← hv,← hu]
      have hs : MirrorEscape.Setup T.a T.b p := by
        exact ⟨h.length,fun k l hkl => h.separate (.inl k) (.inl l)
          (fun he => hkl (Sum.inl.inj he)),hfree⟩
      exact MirrorEscape.specular T.a T.b p α hs ha j u
    exact hn (ih f' hnext ho)

theorem firstDisk {T : Table} (h : Valid T) (hf : flatPaths T)
    {p : Plane} (hp : clear T p) :
    (∃ v : Plane, ‖v‖ = 1 ∧ exitFrom T p v) ∨ ∃ i, Pencil (sourceImage T p i) := by
  have hfree : p ∈ MirrorEscape.free T.a T.b := fun j => hp (.inl j)
  obtain ⟨α,w,t,ha,ho⟩ := hf p hfree
  obtain ⟨y,hy⟩ := unitAngle (MirrorEscape.unitVelocity t)
  have hf' : Nonempty (Fan T p p y) := by
    refine ⟨⟨p,fun _ => 0,tendsto_const_nhds,le_rfl,by simp,?_,?_,fun i => hp (.inr i)⟩⟩
    · apply Eventually.of_forall
      intro s
      exact ⟨vec s,vecNorm s,[],by simp [arrive]⟩
    · intro j hj
      exact (hp j hj).elim
  obtain ⟨f⟩ := hf'
  exact followFan h hfree f ha hy ho

theorem reverseStrip {z : XY} (hz : z ∈ strip) : reversed z ∈ strip := by
  change z.2 + Real.pi < z.1 + 3 * Real.pi ∧
    z.1 + 3 * Real.pi < z.2 + Real.pi + 2 * Real.pi
  constructor <;> linarith [hz.1,hz.2]

theorem reverseContact (T : Table) (i : Fin T.n) (z : XY) :
    contact T i (reversed z) = contact T i z := by
  have h : ((reversed z).1 + (reversed z).2 - Real.pi)/2 =
      (z.1 + z.2 - Real.pi)/2 + 2*Real.pi := by unfold reversed; dsimp; ring
  simp only [contact,h,vec,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem reverseVector (z : XY) : vec (reversed z).1 = -vec z.2 := vecPi _

theorem incomingChart {T : Table} (h : Valid T) {i : Fin T.n} {p v : Plane}
    (hv : ‖v‖ = 1) (hh : hit T (.inr i) p v) :
    ∃ z ∈ strip, contact T i z = p ∧ vec z.2 = v := by
  obtain ⟨y,rfl⟩ := unitAngle hv
  have hp : dist p (T.c i) = T.rad i := hh.1
  have hn : ⟪vec y,p - T.c i⟫_ℝ < 0 := hh.2
  rw [dist_eq_norm] at hp
  let o := p - T.c i
  have hb : wedge (vec y) o / T.rad i ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hc := lineComponents y (p-T.c i)
    rw [hp] at hc
    have hlt : |wedge (vec y) o| < T.rad i := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (h.positive i).le,sq_abs]
      dsimp only [o]
      nlinarith only [hc,sq_pos_of_pos (neg_pos.mpr hn)]
    rw [Set.mem_Ioo,lt_div_iff₀ (h.positive i),div_lt_iff₀ (h.positive i),one_mul,neg_one_mul]
    exact abs_lt.mp hlt
  have ht : alongTo o (T.rad i) y = 0 :=
    (weakLength (o := o) (y := y) (t := 0) (h.positive i)
      (by simpa [o] using hp) (by simpa [o] using hn.le)).2
  refine ⟨_,bendStrip hb,?_,rfl⟩
  have he := lineToDisk h i hb
  rw [ht,zero_smul,add_zero] at he
  exact sub_left_injective (b := T.c i) he

theorem outgoingChart {T : Table} (h : Valid T) {i : Fin T.n} {p v : Plane}
    (hv : ‖v‖ = 1) (hh : hit T (.inr i) p (-v)) :
    ∃ z ∈ strip, contact T i z = p ∧ vec z.1 = v := by
  obtain ⟨z,hz,he,hu⟩ := incomingChart h (by rw [norm_neg,hv]) hh
  exact ⟨reversed z,reverseStrip hz,(reverseContact T i z).trans he,
    by rw [reverseVector,hu,neg_neg]⟩

def supplied (T : Table) (i : Fin T.n) (p v : Plane) : Prop :=
  ∃ z ∈ strip, ∃ w : List (Fin T.k),
    arrive T p v (w.map Sum.inl) (contact T i z) (vec z.1)

structure Issued (T : Table) (i : Fin T.n) (j : Wall T) (p v : Plane) : Prop where
  previous : hit T j p (-v)
  unit : ‖v‖ = 1
  localSupply : ∀ {Y : Type} {l : Filter Y} {P V : Y → Plane},
    Tendsto P l (𝓝 p) → Tendsto V l (𝓝 v) →
    (∀ᶠ u in l, ‖V u‖ = 1) → (∀ᶠ u in l, hit T j (P u) (-(V u))) →
    ∀ᶠ u in l, supplied T i (P u) (V u)

theorem diskIssued {T : Table} (h : Valid T) {i : Fin T.n} {p v : Plane}
    (hv : ‖v‖ = 1) (hh : hit T (.inr i) p (-v)) : Issued T i (.inr i) p v := by
  refine ⟨hh,hv,?_⟩
  intro Y l P V _ _ hunit hhit
  filter_upwards [hunit,hhit] with y hy hy'
  obtain ⟨z,hz,hp,hv'⟩ := outgoingChart h hy hy'
  exact ⟨z,hz,[],by rw [List.map_nil,arrive]; exact ⟨hp,hv'⟩⟩

theorem Issued.center {T : Table} {i : Fin T.n} {j : Wall T} {p v : Plane}
    (g : Issued T i j p v) : supplied T i p v := by
  have H : ∀ᶠ _ : ℝ in 𝓝 0, supplied T i p v :=
    g.localSupply tendsto_const_nhds tendsto_const_nhds (Eventually.of_forall fun _ => g.unit)
      (Eventually.of_forall fun _ => g.previous)
  exact H.self_of_nhds

theorem Issued.escape {T : Table} {i : Fin T.n} {j : Wall T} {p v : Plane}
    (g : Issued T i j p v) (he : exitFrom T p v) : access T i := by
  obtain ⟨z,hz,w,hw⟩ := g.center
  exact ⟨i,.refl,z,hz,attachRay hw he⟩

theorem backRun {T : Table} {p v : Plane} {t : ℝ}
    (h : ∀ s : ℝ, 0 < s → s < t → clear T (p+s • v)) :
    ∀ s : ℝ, 0 < s → s < t → clear T (p+t • v+s • (-v)) := by
  intro s hs hs'
  rw [show p+t • v+s • (-v) = p+(t-s) • v by rw [sub_smul,smul_neg]; abel]
  exact h _ (sub_pos.mpr hs') (by linarith)

theorem backEnd (p v : Plane) (t : ℝ) : p+t • v+t • (-v) = p := by
  rw [smul_neg]
  abel

def filled (T : Table) (i : Fin T.n) (j : Wall T) (q v : Plane) : Prop :=
  ∃ z ∈ strip, ∃ w : List (Fin T.k),
    arrive T q ((wall T j).reflect q v) (w.map Sum.inl ++ [j]) (contact T i z) (vec z.1)

theorem fillFrom {T : Table} {i : Fin T.n} {j : Wall T} {q v : Plane} {t : ℝ}
    (hs : supplied T i (q+t • (-v)) v) (ht : 0 < t)
    (hc : ∀ s : ℝ, 0 < s → s < t → clear T (q+s • (-v))) (hh : hit T j q v) :
    filled T i j q v := by
  obtain ⟨z,hz,w,hw⟩ := hs
  refine ⟨z,hz,w,extendArrival hw ?_⟩
  have he : q+t • (-v)+t • v = q := by simp
  have h := backRun hc
  simp only [neg_neg] at h
  rw [arrive]
  refine ⟨t,ht,h,?_⟩
  rw [he,arrive]
  exact ⟨hh,rfl,rfl⟩

theorem supplyFlight {T : Table} (h : Valid T) {i : Fin T.n} {j k : Wall T}
    {p v : Plane} {t : ℝ} (g : Issued T i j p v) (ht : 0 < t)
    (hc : ∀ s : ℝ, 0 < s → s < t → clear T (p+s • v)) (hh : hit T k (p+t • v) v)
    {Y : Type} {l : Filter Y} {P V : Y → Plane} (hp : Tendsto P l (𝓝 (p+t • v)))
    (hv : Tendsto V l (𝓝 v)) (hn : ∀ᶠ y in l, ‖V y‖ = 1)
    (he : ∀ᶠ y in l, hit T k (P y) (V y)) :
    ∀ᶠ y in l, filled T i k (P y) (V y) := by
  have ha : starts T l P (fun y => -V y) (p+t • v) :=
    startsAt h (hitSolid hh) (by simpa only [neg_neg] using he)
  have hi : hit T j (p+t • v+t • (-v)) (-v) := by rw [backEnd]; exact g.previous
  have H : ∃ S : Y → ℝ, Tendsto S l (𝓝 t) ∧
      ∀ᶠ y in l, hit T j (P y+S y • (-V y)) (-V y) := by
    cases j with
    | inl a => exact slitNear h a hp hv.neg hi
    | inr a => exact diskNear h a hp hv.neg hi
  obtain ⟨S,hs,hS⟩ := H
  have hc' := stableLeg h hp hv.neg hs ha (backRun hc) hi hS
  have hl := hp.add (hs.smul hv.neg)
  rw [backEnd] at hl
  filter_upwards [g.localSupply hl hv hn hS,hs.eventually (lt_mem_nhds ht),hc',he]
    with y hy h₁ h₂ h₃
  exact fillFrom hy h₁ h₂ h₃

theorem Issued.link {T : Table} (h : Valid T) {i k : Fin T.n} {j : Wall T}
    {p v : Plane} {t : ℝ} (g : Issued T i j p v) (ht : 0 < t)
    (hc : ∀ s : ℝ, 0 < s → s < t → clear T (p+s • v)) (hh : hit T (.inr k) (p+t • v) v) :
    Mixed.link T i k := by
  obtain ⟨z,hz,he,hu⟩ := incomingChart h g.unit hh
  have hs : ∀ᶠ u in 𝓝 z, u ∈ strip := stripOpen.mem_nhds hz
  have hp : Tendsto (contact T k) (𝓝 z) (𝓝 (p+t • v)) := by
    have H : Continuous (contact T k) := by unfold contact vec; fun_prop
    exact he ▸ H.tendsto z
  have hv : Tendsto (fun w : XY => vec w.2) (𝓝 z) (𝓝 v) := by
    have H := (vecCont.comp continuous_snd).tendsto z
    exact hu ▸ H
  have hf := supplyFlight h g ht hc hh hp hv (Eventually.of_forall fun _ => vecNorm _)
    (hs.mono fun _ hu => intoFuture h k hu)
  obtain ⟨U,hU,ho,hz'⟩ := mem_nhds_iff.mp (eventually_mem_set.mp (hs.and hf))
  refine ⟨U,ho,⟨z,hz'⟩,fun _ hu => (hU hu).1,?_⟩
  intro u hu'
  obtain ⟨hs',w,hw,b,hb⟩ := hU hu'
  rw [diskReflect h k] at hb
  exact ⟨w,hw,hs',b,hb⟩

theorem flipUnit {d v : Plane} (hd : d ≠ 0) (hv : ‖v‖ = 1) :
    ‖flipDir d v‖ = 1 ∧ flipDir d (flipDir d v) = v := by
  have hh := norm_pos_iff.mpr hd
  have hn : ‖‖d‖⁻¹ • d‖ = 1 := by
    rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hh.ne']
  obtain ⟨φ,hφ⟩ := unitAngle hn
  have he : d = ‖d‖ • vec φ := by rw [← hφ,smul_inv_smul₀ hh.ne']
  obtain ⟨x,rfl⟩ := unitAngle hv
  rw [flipVec hd he,flipVec hd he,show 2*φ-(2*φ-x) = x by ring]
  exact ⟨vecNorm _,rfl⟩

theorem flipNegative (d v : Plane) : flipDir d (-v) = -flipDir d v := by
  rw [flipDir,flipDir,inner_neg_left,mul_neg,neg_div,neg_smul]
  abel

theorem unflipHit {T : Table} {j : Fin T.k} {p v : Plane}
    (hh : hit T (.inl j) p (-v)) : hit T (.inl j) p (flipDir (T.b j-T.a j) v) := by
  have he := hitBack hh
  change hit T (.inl j) p (-flipDir (T.b j-T.a j) (-v)) at he
  rwa [flipNegative,neg_neg] at he

theorem Issued.slit {T : Table} (h : Valid T) {i : Fin T.n} {j : Wall T}
    {p v : Plane} {t : ℝ} (g : Issued T i j p v) (ht : 0 < t)
    (hc : ∀ s : ℝ, 0 < s → s < t → clear T (p+s • v))
    {k : Fin T.k} (hh : hit T (.inl k) (p+t • v) v) :
    Issued T i (.inl k) (p+t • v) (flipDir (T.b k-T.a k) v) := by
  let d := T.b k - T.a k
  have hd : d ≠ 0 := sub_ne_zero.mpr (h.length k).symm
  refine ⟨hitBack hh,(flipUnit hd g.unit).1,?_⟩
  intro Y l P V hp hv hn he
  have hv' : Tendsto (fun y => flipDir d (V y)) l (𝓝 v) := by
    have hlim : Continuous (flipDir d) := by unfold flipDir; fun_prop
    have H := (hlim.tendsto (flipDir d v)).comp hv
    rw [(flipUnit hd g.unit).2] at H
    exact H
  have hf := supplyFlight h g ht hc hh hp hv' (hn.mono fun _ hy => (flipUnit hd hy).1)
    (he.mono fun _ hy => unflipHit hy)
  filter_upwards [hf,hn] with y hy hy'
  obtain ⟨z,hz,w,hw⟩ := hy
  change arrive T (P y) (flipDir d (flipDir d (V y))) _ _ _ at hw
  rw [(flipUnit hd hy').2] at hw
  refine ⟨z,hz,w ++ [k],?_⟩
  rwa [List.map_append,List.map_cons,List.map_nil]

theorem priorAccess {T : Table} {i j : Fin T.n} (he : link T i j) (ha : access T j) :
    access T i := by
  obtain ⟨k,hk,h⟩ := ha
  exact ⟨k,Relation.ReflTransGen.head he hk,h⟩

section

open MirrorEscape

def offTangent (T : Table) (u : Dir) (b : ℝ) : Prop :=
  ∀ i, (b - across u (T.c i))^2 ≠ T.rad i ^ 2

def cleanWord (T : Table) (α : Fin T.k → Dir) :
    List (Fin T.k) → Dir → ℝ → Prop
  | [],u,b => offTangent T u b
  | j :: w,u,b => offTangent T u b ∧ cleanWord T α w (turn (α j) u)
      (across (turn (α j) u) (T.a j) + across u (T.a j) - b)

theorem missFixed {f : ℝ → ℝ} (hc : Continuous f) (hi : Function.Injective f) (x : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f s ≠ x := by
  by_cases h : f 0 = x
  · rw [← h]
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun he => (show 0 < s from hs).ne' (hi he)
  exact ((hc.tendsto 0).eventually_ne h).filter_mono nhdsWithin_le_nhds

theorem offNear (T : Table) (u : Dir) {f : ℝ → ℝ}
    (hc : Continuous f) (hi : Function.Injective f) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), offTangent T u (f s) := by
  unfold offTangent
  apply eventually_all.mpr
  intro i
  filter_upwards [missFixed hc hi (across u (T.c i)+T.rad i),
    missFixed hc hi (across u (T.c i)-T.rad i)] with s hs hs'
  intro he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact hs (by linarith)
  · exact hs' (by linarith)

theorem cleanNear (T : Table) (α : Fin T.k → Dir) (w : List (Fin T.k)) (u : Dir)
    {f : ℝ → ℝ} (hc : Continuous f) (hi : Function.Injective f) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), cleanWord T α w u (f s) := by
  induction w generalizing u f with
  | nil =>
    simpa only [cleanWord] using offNear T u hc hi
  | cons j w ih =>
    let C := across (turn (α j) u) (T.a j) + across u (T.a j)
    have hn := ih (turn (α j) u) (f := fun s => C-f s) (continuous_const.sub hc)
      (fun _ _ he => hi (by linarith))
    have ho := offNear T u hc hi
    filter_upwards [ho,hn] with s hs hs'
    rw [cleanWord]
    exact ⟨hs,hs'⟩

theorem cleanStart {T : Table} (h : Valid T) (hf : flatPaths T) (i : Fin T.n) :
    ∃ (p : Plane) (α : Fin T.k → Dir) (w : List (Fin T.k)) (u : Dir),
      dist p (T.c i) < T.rad i ∧ Aligned T.a T.b α ∧
      Outward T.a T.b α w p u ∧ cleanWord T α w u (across u p) := by
  have hp : T.c i ∈ free T.a T.b := by
    intro j hj
    exact Set.disjoint_left.mp (h.separate (.inr i) (.inl j) (by simp))
      (Metric.mem_closedBall_self (h.positive i).le) hj
  have hs : Setup T.a T.b (T.c i) :=
    ⟨h.length,fun j k hjk => h.separate (.inl j) (.inl k)
      (fun he => hjk (Sum.inl.inj he)),hp⟩
  obtain ⟨α,w,u,ha,ho⟩ := hf _ hp
  let P (s : ℝ) := T.c i + s • transverseUnit u
  have hP : Tendsto P (𝓝[>] 0) (𝓝 (T.c i)) := by
    have hc : Continuous P := by unfold P; fun_prop
    have he : P 0 = T.c i := by simp [P]
    simpa only [he] using (hc.tendsto 0).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hu : across u (transverseUnit u) = 1 := by
    simpa [entry] using entryAcross 0 u 1
  have he (s : ℝ) : across u (P s) = across u (T.c i) + s := by
    simp only [P,acrossAdd,hu,mul_one]
  have hv := hP.eventually (stableFreeOut T.a T.b (T.c i) α hs w (T.c i) u hp ho)
  have hb := hP.eventually (eventually_mem_set.mpr (Metric.ball_mem_nhds _ (h.positive i)))
  have hm := cleanNear T α w u (f := fun s => across u (T.c i) + s)
    (continuous_const.add continuous_id) (fun _ _ e => add_left_cancel e)
  obtain ⟨s,h₁,h₂,h₃⟩ := (hb.and (hv.and hm)).exists
  exact ⟨P s,α,w,u,h₁,ha,h₂,by rw [he]; exact h₃⟩

theorem transverseBoundary {T : Table} {i : Fin T.n} {p : Plane} {u : Dir}
    (h : offTangent T u (across u p)) {s : ℝ} (hm : ‖p+s • velocity u-T.c i‖ = T.rad i) :
    ⟪velocity u,p+s • velocity u-T.c i⟫_ℝ ≠ 0 := by
  intro he
  apply h i
  obtain ⟨y,hy⟩ := unitAngle (unitVelocity u)
  have H := lineComponents y (p+s • velocity u-T.c i)
  rw [← hy,he,hm,zero_pow (by decide : 2 ≠ 0),zero_add] at H
  have he' : wedge (velocity u) (p+s • velocity u-T.c i) =
      across u p - across u (T.c i) := by
    rw [add_sub_right_comm,wedgeFlight]
    simp [wedge,across]
    ring
  rwa [he'] at H

end

section

open MirrorEscape

def spanFree (T : Table) (p : Plane) (u : Dir) (t : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ t → launch p u s ∈ free T.a T.b

theorem alongJoin (p : Plane) (u : Dir) (s t : ℝ) :
    launch (launch p u s) u t = launch p u (s+t) := by
  rw [launch,launch,launch,add_smul,add_assoc]

theorem slideOut {T : Table} {α : Fin T.k → Dir} {p : Plane} {u : Dir} {t : ℝ}
    {w : List (Fin T.k)} (ht : 0 ≤ t) (hf : spanFree T p u t)
    (ho : Outward T.a T.b α w p u) : Outward T.a T.b α w (launch p u t) u := by
  cases w with
  | nil =>
    rw [Outward] at ho ⊢
    refine ⟨ho.1,?_⟩
    intro s hs
    rw [alongJoin]
    exact ho.2 _ (add_pos_of_nonneg_of_pos ht hs)
  | cons j w =>
    rw [Outward] at ho ⊢
    obtain ⟨htr,s,hs,hc,hm,hw⟩ := ho
    have hlt : t < s := by
      by_contra! h
      exact hf s hs h j (openSegment_subset_segment _ _ _ hm)
    refine ⟨htr,s-t,sub_pos.mpr hlt,?_,?_⟩
    · intro r hr hr'
      rw [alongJoin]
      exact hc _ (add_pos_of_nonneg_of_pos ht hr) (by linarith)
    · rw [alongJoin,show t+(s-t) = s by ring]
      exact ⟨hm,hw⟩

theorem leaveDisk {T : Table} (h : Valid T) {p : Plane} {u : Dir} {i : Fin T.n}
    (ho : offTangent T u (across u p)) (hp : p ∈ solid (wall T (.inr i))) :
    ∃ s : ℝ, 0 ≤ s ∧ spanFree T p u s ∧ hit T (.inr i) (launch p u s) (-velocity u) := by
  let v := -velocity u
  let x := p - T.c i
  let a := T.rad i
  have hv : ‖v‖ = 1 := by rw [show v = -velocity u from rfl,norm_neg,unitVelocity]
  have ha : 0 < a := h.positive i
  have hx : ‖x‖ ≤ a := by
    change dist p (T.c i) ≤ T.rad i at hp
    rwa [dist_eq_norm] at hp
  have hd : 0 < discriminant x v a := by
    rw [discriminant,hv,one_pow,one_mul]
    rcases hx.eq_or_lt with he|he
    · have hn : ⟪v,x⟫_ℝ ≠ 0 := by
        have hi := transverseBoundary (i := i) (s := 0) ho (by simpa [x,a] using he)
        simpa [v,x] using hi
      rw [he,sub_self,sub_zero]
      exact sq_pos_of_ne_zero hn
    · have hs := (sq_lt_sq₀ (norm_nonneg _) ha.le).mpr he
      linarith [sq_nonneg ⟪v,x⟫_ℝ]
  let s := -nearTime x v a
  have hs : 0 ≤ s := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) ha.le).mpr hx
    have hr : -⟪v,x⟫_ℝ ≤ Real.sqrt (discriminant x v a) := by
      apply Real.le_sqrt_of_sq_le
      rw [neg_sq,discriminant,hv]
      linarith
    dsimp only [s,nearTime]
    rw [hv,one_pow,div_one]
    linarith
  obtain ⟨h₁,h₂⟩ := diskRootHit ha (norm_ne_zero_iff.mp (by rw [hv]; norm_num)) hd
  have he : launch p u s - T.c i = x + nearTime x v a • v := by
    change p + -nearTime x v a • velocity u - T.c i =
      p-T.c i + nearTime x v a • (-velocity u)
    rw [neg_smul,smul_neg,add_sub_right_comm]
  have hh : hit T (.inr i) (launch p u s) (-velocity u) := by
    constructor
    · change dist (launch p u s) (T.c i) = T.rad i
      rw [dist_eq_norm,he]
      exact h₁
    · change ⟪-velocity u,launch p u s-T.c i⟫_ℝ < 0
      rw [he]
      exact h₂
  refine ⟨s,hs,?_,hh⟩
  intro t ht hts j hj
  have hs' := ht.trans_le hts
  have hm : launch p u t ∈ segment ℝ p (launch p u s) := by
    rw [segment_eq_image' ℝ]
    refine ⟨t/s,⟨(div_pos ht hs').le,(div_le_one hs').mpr hts⟩,?_⟩
    simp only [launch,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hs'.ne']
  have hi := (solidConvex _).segment_subset hp (hitSolid hh) hm
  exact Set.disjoint_left.mp (h.separate (.inr i) (.inl j) (by simp)) hi hj

def blocked (T : Table) (p : Plane) (u : Dir) : Prop :=
  ∃ i j, ¬access T i ∧ Issued T i j p (velocity u)

theorem blockedDisk {T : Table} (h : Valid T) {p : Plane} {u : Dir} {i : Fin T.n}
    (ho : offTangent T u (across u p)) (hp : p ∈ solid (wall T (.inr i)))
    (hi : ¬access T i) :
    ∃ s : ℝ, 0 ≤ s ∧ spanFree T p u s ∧ blocked T (launch p u s) u ∧
      ∀ t : ℝ, 0 < t → launch (launch p u s) u t ∉ solid (wall T (.inr i)) := by
  obtain ⟨s,hs,hf,hh⟩ := leaveDisk h ho hp
  refine ⟨s,hs,hf,⟨i,.inr i,hi,diskIssued h (unitVelocity u) hh⟩,?_⟩
  intro t ht
  simpa only [neg_neg,launch] using hitMiss hh ht

theorem blockedFirst {T : Table} (h : Valid T) {p : Plane} {u : Dir}
    (g : blocked T p u) (ho : offTangent T u (across u p))
    {t : ℝ} (ht : 0 < t) (hf : spanFree T p u t)
    {i : Fin T.n} (hi : launch p u t ∈ solid (wall T (.inr i))) :
    ∃ j s, 0 < s ∧ s ≤ t ∧ launch p u s ∈ solid (wall T (.inr j)) ∧ ¬access T j := by
  obtain ⟨k,m,hk,H⟩ := g
  have hmiss (j : Fin T.n) (hj : p ∈ solid (wall T (.inr j))) (s : ℝ) (hs : 0 < s) :
      launch p u s ∉ solid (wall T (.inr j)) := by
    have he : m = .inr j := by
      by_contra hn
      exact Set.disjoint_left.mp (h.separate m (.inr j) hn) (hitSolid H.previous) hj
    subst m
    simpa only [neg_neg,launch] using hitMiss H.previous hs
  let K := ⋃ j : {j : Fin T.n // p ∉ solid (wall T (.inr j))}, solid (wall T (.inr j.val))
  let S := Set.Ici (0 : ℝ) ∩ launch p u ⁻¹' K
  have hK : IsClosed K := isClosed_iUnion_of_finite fun _ => (compactSolid _).isClosed
  have hS : IsClosed S := isClosed_Ici.inter (hK.preimage (by unfold launch; fun_prop))
  have hf' (r : ℝ) (hr : 0 < r) (j : Fin T.n) (hj : launch p u r ∈ solid (wall T (.inr j))) :
      r ∈ S := ⟨hr.le,Set.mem_iUnion.mpr ⟨⟨j,fun he => hmiss j he r hr hj⟩,hj⟩⟩
  have hm := hf' t ht i hi
  have hl := hS.isLeast_csInf ⟨t,hm⟩ ⟨0,fun _ h => h.1⟩
  let s := sInf S
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (show launch p u s ∈ K from hl.1.2)
  have hs : 0 < s := by
    refine lt_of_le_of_ne hl.1.1 ?_
    intro he
    rw [← he,launchZero] at hj
    exact j.property hj
  have hst : s ≤ t := hl.2 hm
  have hc : ∀ r : ℝ, 0 < r → r < s → clear T (p+r • velocity u) := by
    intro r hr hrs a
    cases a with
    | inl l => exact hf r hr (hrs.le.trans hst) l
    | inr l => exact fun hh => hrs.not_ge (hl.2 (hf' r hr l hh))
  obtain ⟨y,hy⟩ := unitAngle (unitVelocity u)
  have hitj : hit T (.inr j.val) (p+s • velocity u) (velocity u) := by
    have h₁ : dist (p+s • velocity u) (T.c j.val) ≤ T.rad j.val := hj
    have h₂ : ∀ r : ℝ, 0 < r → r < s → ¬dist (p+r • velocity u) (T.c j.val) ≤ T.rad j.val :=
      fun r hr hrs => hc r hr hrs (.inr j.val)
    rw [hy] at h₁ h₂
    obtain ⟨he,ha⟩ := weakEntry hs h₁ h₂
    rw [← hy] at he ha
    refine ⟨?_,lt_of_le_of_ne ha (transverseBoundary ho he)⟩
    change dist (p+s • velocity u) (T.c j.val) = T.rad j.val
    rwa [dist_eq_norm]
  exact ⟨j.val,s,hs,hst,hj,fun ha => hk (priorAccess (Issued.link h H hs hc hitj) ha)⟩

end

section

open MirrorEscape

def freeUntil (T : Table) (p : Plane) (u : Dir) : Prop :=
  ∀ t : ℝ, 0 < t → spanFree T p u t → clear T (launch p u t)

theorem lastBlocked {T : Table} (h : Valid T) {p : Plane} {u : Dir}
    {α : Fin T.k → Dir} {w : List (Fin T.k)}
    (g : blocked T p u) (ho : offTangent T u (across u p)) (hw : Outward T.a T.b α w p u)
    (I : Finset (Fin T.n)) (hI : ∀ j, ∀ s : ℝ, 0 < s →
      launch p u s ∈ solid (wall T (.inr j)) → j ∈ I) :
    ∃ q, blocked T q u ∧ Outward T.a T.b α w q u ∧ across u q = across u p ∧
      freeUntil T q u := by
  induction I using Finset.strongInductionOn generalizing p with
  | _ I ih =>
    by_cases he : freeUntil T p u
    · exact ⟨p,g,hw,rfl,he⟩
    unfold freeUntil clear at he
    push Not at he
    obtain ⟨t,ht,hf,k,hk⟩ := he
    cases k with
    | inl l => exact (hf t ht le_rfl l hk).elim
    | inr l =>
      obtain ⟨j,s,hs,hst,hj,hj'⟩ := blockedFirst h g ho ht hf hk
      have hJ := hI j s hs hj
      have ho' : offTangent T u (across u (launch p u s)) := by rwa [acrossLaunch]
      obtain ⟨r,hr,hf',hg,hm⟩ := blockedDisk h ho' hj hj'
      have hw' := slideOut hr hf' (slideOut hs.le
        (show spanFree T p u s from fun d hd hd' => hf d hd (hd'.trans hst)) hw)
      have ho'' : offTangent T u (across u (launch (launch p u s) u r)) :=
        by rwa [acrossLaunch]
      have hI' : ∀ a, ∀ d : ℝ, 0 < d →
          launch (launch (launch p u s) u r) u d ∈ solid (wall T (.inr a)) →
          a ∈ I.erase j := by
        intro a d hd hu
        apply Finset.mem_erase.mpr
        refine ⟨?_,?_⟩
        · rintro rfl
          exact hm d hd hu
        · rw [alongJoin,alongJoin] at hu
          exact hI a _ (by positivity) hu
      obtain ⟨q,hq,hq',ha,he'⟩ := ih _ (Finset.erase_ssubset hJ) hg ho'' hw' hI'
      rw [acrossLaunch,acrossLaunch] at ha
      exact ⟨q,hq,hq',ha,he'⟩

theorem extendBlocked {T : Table} (h : Valid T) {α : Fin T.k → Dir}
    (ha : Aligned T.a T.b α) (hs : ∃ x, Setup T.a T.b x)
    {w : List (Fin T.k)} {u : Dir} {p : Plane} (g : blocked T p u)
    (ho : Outward T.a T.b α w p u) (hw : cleanWord T α w u (across u p)) : False := by
  induction w generalizing p u with
  | nil =>
    rw [cleanWord] at hw
    obtain ⟨q,⟨i,j,hn,hi⟩,hq,_,hf⟩ := lastBlocked h g hw ho Finset.univ
      (fun _ _ _ _ => Finset.mem_univ _)
    rw [Outward] at hq
    apply hn
    apply hi.escape
    refine ⟨[],?_⟩
    rw [ray]
    exact fun t ht => hf t ht (fun s hs _ => hq.2 s hs)
  | cons k w ih =>
    rw [cleanWord] at hw
    obtain ⟨q,⟨i,j,hn,hi⟩,hq,he,hf⟩ := lastBlocked h g hw.1 ho Finset.univ
      (fun _ _ _ _ => Finset.mem_univ _)
    rw [Outward] at hq
    obtain ⟨htr,t,ht,hc,hm,hr⟩ := hq
    have hc' : ∀ s : ℝ, 0 < s → s < t → clear T (q+s • velocity u) :=
      fun s h₁ h₂ => hf s h₁ (fun r h₃ h₄ => hc r h₃ (h₄.trans_lt h₂))
    have hh : hit T (.inl k) (q+t • velocity u) (velocity u) := by
      refine ⟨hm,?_⟩
      change ¬ ∃ r : ℝ, velocity u = r • (T.b k-T.a k)
      exact fun h' => htr k ((wedgeZero (sub_ne_zero.mpr (h.length k).symm)).mpr h')
    have hi' := Issued.slit h hi ht hc' hh
    have hnext : blocked T (launch q u t) (turn (α k) u) := by
      obtain ⟨x,hx⟩ := hs
      refine ⟨i,.inl k,hn,?_⟩
      rw [specular T.a T.b x α hx ha]
      exact hi'
    apply ih hnext hr
    have hb := congrArg Prod.snd (bounceAt T.a T.b α ha k u (launch q u t)
      (openSegment_subset_segment _ _ _ hm))
    simp only [bounce,acrossLaunch,he] at hb
    rw [← hb]
    exact hw.2

theorem diskAccess {T : Table} (h : Valid T) (hf : flatPaths T) (i : Fin T.n) :
    access T i := by
  obtain ⟨p,α,w,u,hp,ha,ho,hw⟩ := cleanStart h hf i
  have h₁ : offTangent T u (across u p) := by
    cases w with
    | nil => rwa [cleanWord] at hw
    | cons j w => rw [cleanWord] at hw; exact hw.1
  by_contra hn
  obtain ⟨s,hs,hf',hg,_⟩ := blockedDisk h h₁ hp.le hn
  have hsetup : Setup T.a T.b p := by
    refine ⟨h.length,fun j k hjk => h.separate (.inl j) (.inl k)
      (fun he => hjk (Sum.inl.inj he)),?_⟩
    intro j hj
    exact Set.disjoint_left.mp (h.separate (.inr i) (.inl j) (by simp)) hp.le hj
  exact extendBlocked h ha ⟨p,hsetup⟩ hg (slideOut hs hf' ho) (by rwa [acrossLaunch])

end

def height (a b : ℝ) : ℝ := a * Real.cos (Real.arcsin (b/a))

def sectionLine (T : Table) (i : Fin T.n) (z : XY) : XY := (z.1,offset T i z)

def fromLine (a : ℝ) (p : XY) : XY := (p.1,p.1+Real.pi+2*Real.arcsin (p.2/a))

def cylinder (a : ℝ) : Set XY := {p | |p.2| < a}

theorem vecAdd (x y : ℝ) :
    vec (x+y) = Real.cos y • vec x + Real.sin y • vec (x+Real.pi/2) := by
  ext i
  fin_cases i <;> simp [vec,Real.sin_add,Real.cos_add] <;> ring

theorem launchContact {T : Table} (h : Valid T) (i : Fin T.n) {z : XY} (hz : z ∈ strip) :
    launchAt T i z.1 (offset T i z) = contact T i z := by
  let u := (z.2-z.1-Real.pi)/2
  have hc : 0 < Real.cos u := by
    apply Real.cos_pos_of_mem_Ioo
    unfold u
    constructor <;> linarith [hz.1,hz.2]
  have he : T.rad i ^ 2 - offset T i z ^ 2 = (T.rad i * Real.cos u)^2 := by
    change T.rad i ^ 2 - (T.rad i * Real.sin u)^2 = _
    linear_combination -(T.rad i ^ 2) * Real.cos_sq_add_sin_sq u
  rw [launchAt,he,Real.sqrt_sq (mul_pos (h.positive i) hc).le,contact,
    show (z.1+z.2-Real.pi)/2 = z.1+u by unfold u; ring,vecAdd z.1 u,smul_add,
    smul_smul,smul_smul,← add_assoc]
  rfl

theorem offsetOut (T : Table) (i : Fin T.n) (z : XY) :
    wedge (vec z.1) (contact T i z - T.c i) = offset T i z := by
  rw [contact,add_sub_cancel_left,wedgeRadial,offset]
  congr 2
  ring

theorem offsetIn (T : Table) (i : Fin T.n) (z : XY) :
    wedge (vec z.2) (contact T i z - T.c i) = offset T i z := by
  rw [contact,add_sub_cancel_left,wedgeRadial,offset,
    show (z.1+z.2-Real.pi)/2-z.2 = -((z.2-z.1-Real.pi)/2)-Real.pi by ring,
    Real.sin_sub_pi,Real.sin_neg,neg_neg]

theorem divRadius {a b : ℝ} (ha : 0 < a) (hb : |b| < a) :
    b/a ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [Set.mem_Ioo,lt_div_iff₀ ha,div_lt_iff₀ ha,one_mul,neg_one_mul]
  exact abs_lt.mp hb

theorem heightPos {a b : ℝ} (ha : 0 < a) (hb : |b| < a) : 0 < height a b := by
  have hd := divRadius ha hb
  exact mul_pos ha (Real.cos_pos_of_mem_Ioo
    ⟨Real.neg_pi_div_two_lt_arcsin.mpr hd.1,Real.arcsin_lt_pi_div_two.mpr hd.2⟩)

theorem heightSquare {a b : ℝ} (ha : 0 < a) (hb : |b| < a) :
    height a b ^ 2 + b ^ 2 = a ^ 2 := by
  have hd := divRadius ha hb
  have he : a * Real.sin (Real.arcsin (b/a)) = b := by
    rw [Real.sin_arcsin hd.1.le hd.2.le,mul_div_cancel₀ _ ha.ne']
  unfold height
  linear_combination a^2 * Real.cos_sq_add_sin_sq (Real.arcsin (b/a)) -
    (a * Real.sin (Real.arcsin (b/a))+b) * he

theorem radiusBound {T : Table} (h : Valid T) (i : Fin T.n) {z : XY} (hz : z ∈ strip) :
    |offset T i z| < T.rad i := by
  have hn : ⟪vec z.2,contact T i z - T.c i⟫_ℝ < 0 := (intoFuture h i hz).2
  have he := lineComponents z.2 (contact T i z - T.c i)
  rw [offsetIn,← dist_eq_norm,onDisk h] at he
  rw [← sq_lt_sq₀ (abs_nonneg _) (h.positive i).le,sq_abs]
  nlinarith only [he,sq_pos_of_pos (neg_pos.mpr hn)]

theorem sectionArg {T : Table} (h : Valid T) (i : Fin T.n) {z : XY} (hz : z ∈ strip) :
    Real.arcsin (offset T i z / T.rad i) = (z.2-z.1-Real.pi)/2 := by
  rw [offset,mul_div_cancel_left₀ _ (h.positive i).ne']
  apply Real.arcsin_sin <;> linarith [hz.1,hz.2]

theorem heightOut {T : Table} (h : Valid T) (i : Fin T.n) {z : XY} (hz : z ∈ strip) :
    ⟪vec z.1,contact T i z - T.c i⟫_ℝ = height (T.rad i) (offset T i z) := by
  rw [contact,add_sub_cancel_left,real_inner_smul_right,vecInner,height,sectionArg h i hz,
    show z.1-(z.1+z.2-Real.pi)/2 = -((z.2-z.1-Real.pi)/2) by ring,Real.cos_neg]

theorem heightIn {T : Table} (h : Valid T) (i : Fin T.n) {z : XY} (hz : z ∈ strip) :
    ⟪vec z.2,contact T i z - T.c i⟫_ℝ = -height (T.rad i) (offset T i z) := by
  rw [contact,add_sub_cancel_left,real_inner_smul_right,vecInner,height,sectionArg h i hz,
    show z.2-(z.1+z.2-Real.pi)/2 = (z.2-z.1-Real.pi)/2 + Real.pi by ring,
    Real.cos_add_pi,mul_neg]

theorem lineStrip {a : ℝ} (ha : 0 < a) {p : XY} (hp : p ∈ cylinder a) :
    fromLine a p ∈ strip := by
  have hd := divRadius ha (show |p.2| < a from hp)
  have h₁ := Real.neg_pi_div_two_lt_arcsin.mpr hd.1
  have h₂ := Real.arcsin_lt_pi_div_two.mpr hd.2
  change p.1 < p.1+Real.pi+2*Real.arcsin (p.2/a) ∧
    p.1+Real.pi+2*Real.arcsin (p.2/a) < p.1+2*Real.pi
  constructor <;> linarith

theorem fromSection {T : Table} (h : Valid T) (i : Fin T.n) {z : XY} (hz : z ∈ strip) :
    fromLine (T.rad i) (sectionLine T i z) = z := by
  refine Prod.ext ?_ ?_
  · rfl
  change z.1+Real.pi+2*Real.arcsin (offset T i z / T.rad i) = z.2
  rw [sectionArg h i hz]
  ring

theorem offsetFrom {T : Table} (h : Valid T) (i : Fin T.n) {p : XY}
    (hp : p ∈ cylinder (T.rad i)) : offset T i (fromLine (T.rad i) p) = p.2 := by
  have hd := divRadius (h.positive i) (show |p.2| < T.rad i from hp)
  unfold fromLine offset
  dsimp only
  rw [show (p.1+Real.pi+2*Real.arcsin (p.2/T.rad i)-p.1-Real.pi)/2 =
    Real.arcsin (p.2/T.rad i) by ring,Real.sin_arcsin hd.1.le hd.2.le,
    mul_div_cancel₀ _ (h.positive i).ne']

theorem lineLaunch {T : Table} (h : Valid T) (i : Fin T.n) {p : XY}
    (hp : p ∈ cylinder (T.rad i)) :
    launchAt T i p.1 p.2 = contact T i (fromLine (T.rad i) p) := by
  have he := launchContact h i (lineStrip (h.positive i) hp)
  rw [offsetFrom h i hp] at he
  exact he

theorem lineChart {T : Table} (h : Valid T) (i : Fin T.n) :
    Set.BijOn (sectionLine T i) strip (cylinder (T.rad i)) := by
  refine ⟨fun _ hz => radiusBound h i hz,?_,?_⟩
  · intro z hz u hu he
    have H := congrArg (fromLine (T.rad i)) he
    rwa [fromSection h i hz,fromSection h i hu] at H
  · intro p hp
    exact ⟨_,lineStrip (h.positive i) hp,Prod.ext rfl (offsetFrom h i hp)⟩

open scoped Classical in
def slant (d : Plane) : ℝ :=
  if h : ∃ x, d = ‖d‖ • vec x then Classical.choose h else 0

def wordImage (T : Table) : List (Fin T.k) → Plane → Plane
  | [], p => p
  | j :: w, p => wordImage T w (flipOrigin (T.a j) (T.b j-T.a j) p)

def wordAngle (T : Table) : List (Fin T.k) → ℝ → ℝ
  | [], x => x
  | j :: w, x => wordAngle T w (2*slant (T.b j-T.a j)-x)

def parity {α : Type} : List α → ℝ
  | [] => 1
  | _ :: w => -parity w

def legOrigin (T : Table) (i j : Fin T.n) (w : List (Fin T.k)) : Plane :=
  wordImage T w (T.c i) - T.c j

def legMap (T : Table) (i j : Fin T.n) (w : List (Fin T.k)) (p : XY) : XY :=
  (wordAngle T w p.1, parity w * p.2 + wedge (vec (wordAngle T w p.1)) (legOrigin T i j w))

def turnLine (a : ℝ) (p : XY) : XY := (p.1-Real.pi-2*Real.arcsin (p.2/a),p.2)

def hop (T : Table) (i j : Fin T.n) (w : List (Fin T.k)) (p : XY) : XY :=
  turnLine (T.rad j) (legMap T i j w p)

def stepLength (T : Table) (i j : Fin T.n) (w : List (Fin T.k)) (p : XY) : ℝ :=
  -⟪vec (wordAngle T w p.1),legOrigin T i j w⟫_ℝ - height (T.rad i) p.2 -
    height (T.rad j) (hop T i j w p).2

def stepSet (T : Table) (i j : Fin T.n) (w : List (Fin T.k)) : Set XY :=
  {p ∈ cylinder (T.rad i) | block T i p.1 p.2 w (some j)}

def Variation (a : ℝ) (f : ℝ → XY) (r u t : ℝ) : Prop :=
  HasStrictDerivAt (fun s => (f s).1) t r ∧
    HasStrictDerivAt (fun s => (f s).2) (u-height a (f r).2*t) r

structure Atlas (T : Table) (d : ℝ) : Prop where
  chart : ∀ i, Set.BijOn (sectionLine T i) strip (cylinder (T.rad i))
  folds : ∀ w, Isometry (wordImage T w)
  area : ∀ i j w, MeasurePreserving (hop T i j w) volume volume
  regular : ∀ i j w, IsOpen (stepSet T i j w)
  move : ∀ i j w p, p ∈ stepSet T i j w →
    hop T i j w p ∈ cylinder (T.rad j) ∧ d ≤ stepLength T i j w p ∧
      reaches T (launchAt T i p.1 p.2) (vec p.1) j (fromLine (T.rad j) (hop T i j w p))
  shear : ∀ i j w f r u t, f r ∈ stepSet T i j w → Variation (T.rad i) f r u t →
    let v := u+stepLength T i j w (f r)*t
    Variation (T.rad j) (hop T i j w ∘ f) r (-parity w*v)
      (-parity w*(t+2/height (T.rad j) (hop T i j w (f r)).2*v))

theorem slantEq {d : Plane} (hd : d ≠ 0) : d = ‖d‖ • vec (slant d) := by
  have hh := norm_pos_iff.mpr hd
  have hn : ‖‖d‖⁻¹ • d‖ = 1 := by
    rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hh.ne']
  obtain ⟨φ,hφ⟩ := unitAngle hn
  have he : ∃ x, d = ‖d‖ • vec x := ⟨φ,by rw [← hφ,smul_inv_smul₀ hh.ne']⟩
  rw [slant,dif_pos he]
  exact Classical.choose_spec he

theorem wordRay {T : Table} (h : Valid T) (w : List (Fin T.k)) (p : Plane) (x t : ℝ) :
    wordImage T w (p+t • vec x) = wordImage T w p + t • vec (wordAngle T w x) := by
  induction w generalizing p x with
  | nil => rfl
  | cons j w ih =>
    have hd := sub_ne_zero.mpr (h.length j).symm
    rw [wordImage,← flipLine,flipVec hd (slantEq hd),ih,wordImage,wordAngle]

theorem wordIso {T : Table} (h : Valid T) (w : List (Fin T.k)) :
    Isometry (wordImage T w) := by
  apply isometry_iff_dist_eq.mpr
  intro p q
  by_cases he : p = q
  · simp [he]
  have hd := sub_ne_zero.mpr he
  have hp : q + ‖p-q‖ • vec (slant (p-q)) = p := by rw [← slantEq hd]; abel
  rw [dist_eq_norm,dist_eq_norm]
  have he' := wordRay h w q (slant (p-q)) ‖p-q‖
  rw [hp] at he'
  rw [he',add_sub_cancel_left,norm_smul_of_nonneg (norm_nonneg _),vecNorm,mul_one]

theorem parityCases {α : Type} (w : List α) : parity w = 1 ∨ parity w = -1 := by
  induction w with
  | nil => exact Or.inl rfl
  | cons j w ih =>
    rcases ih with h|h <;> simp [parity,h]

theorem wordShift (T : Table) (w : List (Fin T.k)) (x t : ℝ) :
    wordAngle T w (x+t) = wordAngle T w x + parity w * t := by
  induction w generalizing x t with
  | nil => simp [wordAngle,parity]
  | cons j w ih =>
    rw [wordAngle,show 2*slant (T.b j-T.a j)-(x+t) =
      2*slant (T.b j-T.a j)-x+(-t) by ring,ih,wordAngle,parity]
    ring

theorem wordNormal (T : Table) (w : List (Fin T.k)) (x : ℝ) :
    vec (wordAngle T w (x+Real.pi/2)) = parity w • vec (wordAngle T w x+Real.pi/2) := by
  rw [wordShift]
  rcases parityCases w with he|he
  · rw [he,one_mul,one_smul]
  · rw [he,neg_one_mul,neg_one_smul,← vecPi]
    rw [show wordAngle T w x + Real.pi/2 + Real.pi =
      wordAngle T w x + -(Real.pi/2) + 2*Real.pi by ring]
    simp [vec,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem wordLaunch {T : Table} (h : Valid T) (i : Fin T.n) (w : List (Fin T.k))
    {p : XY} (hp : p ∈ cylinder (T.rad i)) :
    wordImage T w (launchAt T i p.1 p.2) = wordImage T w (T.c i) +
      height (T.rad i) p.2 • vec (wordAngle T w p.1) +
      (parity w*p.2) • vec (wordAngle T w p.1+Real.pi/2) := by
  have hb : |p.2| < T.rad i := hp
  have he : T.rad i ^ 2 - p.2 ^ 2 = height (T.rad i) p.2 ^ 2 := by
    linarith [heightSquare (h.positive i) hb]
  rw [launchAt,he,Real.sqrt_sq (heightPos (h.positive i) hb).le,
    wordRay h,wordRay h,wordNormal,smul_smul,mul_comm p.2]

theorem angleLaw (T : Table) (w : List (Fin T.k)) :
    MeasurePreserving (wordAngle T w) volume volume := by
  induction w with
  | nil => exact MeasurePreserving.id _
  | cons j w ih =>
    exact ih.comp (Measure.measurePreserving_sub_left _ (2*slant (T.b j-T.a j)))

theorem angleCont (T : Table) (w : List (Fin T.k)) : Continuous (wordAngle T w) := by
  induction w with
  | nil => exact continuous_id
  | cons j w ih => exact ih.comp (continuous_const.sub continuous_id)

theorem parityLaw {α : Type} (w : List α) (c : ℝ) :
    MeasurePreserving (fun b => parity w * b + c) volume volume := by
  rcases parityCases w with he|he
  · simp only [he,one_mul]
    exact measurePreserving_add_right _ _
  · simp only [he,neg_one_mul,neg_add_eq_sub]
    exact Measure.measurePreserving_sub_left _ c

theorem legLaw (T : Table) (i j : Fin T.n) (w : List (Fin T.k)) :
    MeasurePreserving (legMap T i j w) volume volume := by
  have hc := angleCont T w
  refine (angleLaw T w).skew_product (g := fun x b =>
    parity w * b + wedge (vec (wordAngle T w x)) (legOrigin T i j w)) ?_ ?_
  · apply Continuous.measurable
    unfold Function.uncurry wedge vec
    fun_prop
  · exact ae_of_all _ fun _ => (parityLaw w _).map_eq

theorem turnLaw (a : ℝ) : MeasurePreserving (turnLine a) volume volume := by
  have hs : MeasurePreserving (Prod.swap : XY → XY) volume volume :=
    Measure.measurePreserving_swap
  have H : MeasurePreserving (fun p : XY => (p.1,p.2-Real.pi-2*Real.arcsin (p.1/a)))
      volume volume := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun b y => y-Real.pi-2*Real.arcsin (b/a)) ?_ ?_
    · apply Continuous.measurable
      unfold Function.uncurry
      fun_prop
    · refine ae_of_all _ fun b => ?_
      simp only [sub_eq_add_neg]
      exact ((measurePreserving_add_right volume (-(2*Real.arcsin (b/a)))).comp
        (measurePreserving_add_right volume (-Real.pi))).map_eq
  exact hs.comp (H.comp hs)

theorem hopLaw (T : Table) (i j : Fin T.n) (w : List (Fin T.k)) :
    MeasurePreserving (hop T i j w) volume volume :=
  (turnLaw _).comp (legLaw T i j w)

theorem angleDeriv (T : Table) (w : List (Fin T.k)) (x : ℝ) :
    HasStrictDerivAt (wordAngle T w) (parity w) x := by
  induction w generalizing x with
  | nil => exact hasStrictDerivAt_id x
  | cons j w ih =>
    let a := 2*slant (T.b j-T.a j)
    have hd : HasStrictDerivAt (fun t : ℝ => a-t) (-1) x :=
      (hasStrictDerivAt_id x).const_sub a
    have he := (ih (a-x)).comp x hd
    rw [mul_neg_one] at he
    exact he

theorem variationChart {T : Table} (h : Valid T) {i : Fin T.n} {f : ℝ → XY}
    {r x y : ℝ} (hz : f r ∈ strip)
    (hx : HasStrictDerivAt (fun s => (f s).1) x r)
    (hy : HasStrictDerivAt (fun s => (f s).2) y r) :
    Variation (T.rad i) (sectionLine T i ∘ f) r
      (height (T.rad i) (offset T i (f r)) * (x+y)/2) x := by
  refine ⟨hx,?_⟩
  let g := fun s => ((f s).2-(f s).1-Real.pi)/2
  have hd : HasStrictDerivAt g ((y-x)/2) r := by
    have he := ((hy.sub hx).sub (hasStrictDerivAt_const r Real.pi)).div_const 2
    rw [sub_zero] at he
    exact he
  have he := ((Real.hasStrictDerivAt_sin (g r)).comp r hd).const_mul (T.rad i)
  change HasStrictDerivAt _ (height (T.rad i) (offset T i (f r)) * (x+y)/2 -
    height (T.rad i) (offset T i (f r)) * x) r
  rw [height,sectionArg h i hz,show T.rad i * Real.cos (((f r).2-(f r).1-Real.pi)/2) *
    (x+y)/2 - T.rad i * Real.cos (((f r).2-(f r).1-Real.pi)/2) * x =
    T.rad i * (Real.cos (g r) * ((y-x)/2)) by unfold g; ring]
  exact he

theorem turnDeriv {a r t b : ℝ} {f : ℝ → XY} (ha : 0 < a) (hp : |(f r).2| < a)
    (hx : HasStrictDerivAt (fun s => (f s).1) t r)
    (hb : HasStrictDerivAt (fun s => (f s).2) b r) :
    HasStrictDerivAt (fun s => (turnLine a (f s)).1) (t-2/height a (f r).2*b) r := by
  have hd := divRadius ha hp
  have he := (Real.hasStrictDerivAt_arcsin hd.1.ne' hd.2.ne).comp r (hb.div_const a)
  have hy := (hx.sub (hasStrictDerivAt_const r Real.pi)).sub (he.const_mul 2)
  rw [sub_zero,← Real.cos_arcsin] at hy
  rw [height,show t - 2/(a*Real.cos (Real.arcsin ((f r).2/a)))*b =
    t - 2*(1/Real.cos (Real.arcsin ((f r).2/a))*(b/a)) by ring]
  exact hy

theorem legDeriv (T : Table) (i j : Fin T.n) (w : List (Fin T.k)) {f : ℝ → XY}
    {r u t : ℝ} (hv : Variation (T.rad i) f r u t) :
    HasStrictDerivAt (fun s => (legMap T i j w (f s)).1) (parity w*t) r ∧
    HasStrictDerivAt (fun s => (legMap T i j w (f s)).2)
      (parity w*(u+stepLength T i j w (f r)*t+height (T.rad j) (hop T i j w (f r)).2*t)) r := by
  have hx := (angleDeriv T w (f r).1).comp r hv.1
  refine ⟨hx,?_⟩
  have hd := (offsetDeriv (legOrigin T i j w) (wordAngle T w (f r).1)).comp r hx
  have he := (hv.2.const_mul (parity w)).add hd
  rw [show parity w*(u+stepLength T i j w (f r)*t+height (T.rad j) (hop T i j w (f r)).2*t) =
    parity w * (u-height (T.rad i) (f r).2*t) +
      -⟪vec (wordAngle T w (f r).1),legOrigin T i j w⟫_ℝ * (parity w*t) by
        unfold stepLength; ring]
  exact he

theorem shearIdentities {a : ℝ} (ha : 0 < a) (v t s : ℝ) :
    s*t-2/a*(s*(v+a*t)) = -s*(t+2/a*v) ∧
    -s*v-a*(-s*(t+2/a*v)) = s*(v+a*t) := by
  constructor <;> field_simp <;> ring

theorem hopDeriv {T : Table} (h : Valid T) (i j : Fin T.n) (w : List (Fin T.k))
    {f : ℝ → XY} {r u t : ℝ} (hp : hop T i j w (f r) ∈ cylinder (T.rad j))
    (hv : Variation (T.rad i) f r u t) :
    let v := u+stepLength T i j w (f r)*t
    Variation (T.rad j) (hop T i j w ∘ f) r (-parity w*v)
      (-parity w*(t+2/height (T.rad j) (hop T i j w (f r)).2*v)) := by
  let v := u+stepLength T i j w (f r)*t
  have hb : |(hop T i j w (f r)).2| < T.rad j := hp
  obtain ⟨hx,hd⟩ := legDeriv T i j w hv
  have he := turnDeriv (f := legMap T i j w ∘ f) (h.positive j) hb hx hd
  obtain ⟨h₁,h₂⟩ := shearIdentities (heightPos (h.positive j) hb) v t (parity w)
  refine ⟨?_,?_⟩
  · rw [← h₁]
    exact he
  · simp only [Function.comp_apply]
    rw [h₂]
    exact hd

theorem unrollLeg {T : Table} (h : Valid T) {w : List (Fin T.k)} {j : Fin T.n}
    {p q u : Plane} {x d : ℝ}
    (ha : arrive T q u (w.map Sum.inl ++ [Sum.inr j]) p (vec x))
    (hg : ∀ k t, 0 < t → hit T k (p+t • vec x) (vec x) → d ≤ t) :
    ∃ L : ℝ, 0 < L ∧ d ≤ L ∧ q = wordImage T w p + L • vec (wordAngle T w x) ∧
      hit T (.inr j) q (vec (wordAngle T w x)) ∧
      u = (wall T (.inr j)).reflect q (vec (wordAngle T w x)) := by
  induction w generalizing p x d with
  | nil =>
    simp only [List.map_nil,List.nil_append,arrive] at ha
    obtain ⟨t,ht,_,hh,hq,hu⟩ := ha
    subst q
    exact ⟨t,ht,hg _ _ ht hh,rfl,hh,hu.symm⟩
  | cons k w ih =>
    simp only [List.map_cons,List.cons_append,arrive] at ha
    obtain ⟨t,ht,_,hh,ha⟩ := ha
    let a := T.a k
    let D := T.b k-T.a k
    let y := 2*slant D-x
    have hd : D ≠ 0 := sub_ne_zero.mpr (h.length k).symm
    have hv : (wall T (.inl k)).reflect (p+t • vec x) (vec x) = vec y :=
      flipVec hd (slantEq hd) x
    rw [hv] at ha
    have hq : p+t • vec x = flipOrigin a D p + t • vec y := by
      have hf : flipOrigin a D (p+t • vec x) = p+t • vec x :=
        flipFixed (h.length k) hh.1
      rw [← flipLine,flipVec hd (slantEq hd)] at hf
      exact hf.symm
    rw [hq] at ha
    obtain ⟨L,hL,_,he,hi,hu⟩ := ih (d := 0) ha (fun _ _ ht' _ => ht'.le)
    refine ⟨t+L,add_pos ht hL,by linarith [hg _ _ ht hh],?_,hi,hu⟩
    rw [he,wordRay h,wordImage,wordAngle,add_smul,add_assoc]

theorem normalComponents (o : Plane) (y h b L : ℝ) :
    let p := o + h • vec y + b • vec (y+Real.pi/2) + L • vec y
    wedge (vec y) p = b + wedge (vec y) o ∧
    ⟪vec y,p⟫_ℝ = ⟪vec y,o⟫_ℝ + h + L := by
  dsimp only
  constructor
  · rw [wedgeFlight]
    have H : ∀ v p q, wedge v (p+q) = wedge v p + wedge v q := by
      intro v p q
      simp [wedge]
      ring
    rw [H,wedgeFlight,wedgeRadial,add_sub_cancel_left,Real.sin_pi_div_two,mul_one,add_comm]
  · rw [flightRadial,inner_add_right,flightRadial,real_inner_smul_right,vecInner,
      show y-(y+Real.pi/2) = -(Real.pi/2) by ring,Real.cos_neg,
      Real.cos_pi_div_two,vecNorm]
    ring

theorem legComponents {T : Table} (h : Valid T) (i j : Fin T.n) (w : List (Fin T.k))
    {p : XY} (hp : p ∈ cylinder (T.rad i)) {q : Plane} {L : ℝ}
    (he : q = wordImage T w (launchAt T i p.1 p.2) + L • vec (wordAngle T w p.1)) :
    wedge (vec (wordAngle T w p.1)) (q-T.c j) = (legMap T i j w p).2 ∧
    ⟪vec (wordAngle T w p.1),q-T.c j⟫_ℝ =
      ⟪vec (wordAngle T w p.1),legOrigin T i j w⟫_ℝ + height (T.rad i) p.2 + L := by
  rw [he,wordLaunch h i w hp,add_sub_right_comm,add_sub_right_comm,add_sub_right_comm]
  exact normalComponents _ _ _ _ _

theorem arrivalLine {T : Table} (h : Valid T) (i : Fin T.n) {q : Plane} {p : XY}
    (hh : hit T (.inr i) q (vec p.1)) (hb : wedge (vec p.1) (q-T.c i) = p.2) :
    p ∈ cylinder (T.rad i) ∧ ⟪vec p.1,q-T.c i⟫_ℝ = -height (T.rad i) p.2 ∧
    contact T i (fromLine (T.rad i) (turnLine (T.rad i) p)) = q ∧
    vec (turnLine (T.rad i) p).1 = (wall T (.inr i)).reflect q (vec p.1) := by
  obtain ⟨z,hz,hq,hv⟩ := incomingChart h (vecNorm _) hh
  have ho := offsetIn T i z
  have hi := heightIn h i hz
  rw [hv,hq,hb] at ho
  rw [hv,hq,← ho] at hi
  have hp : p ∈ cylinder (T.rad i) := by
    change |p.2| < T.rad i
    rw [ho]
    exact radiusBound h i hz
  let u := fromLine (T.rad i) (turnLine (T.rad i) p)
  have ht : turnLine (T.rad i) p ∈ cylinder (T.rad i) := hp
  have hu : u ∈ strip := lineStrip (h.positive i) ht
  have hy : u.2 = p.1 := by unfold u fromLine turnLine; dsimp; ring
  have hu' : offset T i u = p.2 := offsetFrom h i ht
  have he : contact T i u = q := by
    apply sub_left_injective (b := T.c i)
    apply lineExt (y := p.1)
    · have hu₁ := heightIn h i hu
      rwa [hy,hu',← hi] at hu₁
    · have hu₂ := offsetIn T i u
      rwa [hy,hu',← hb] at hu₂
  refine ⟨hp,hi,he,?_⟩
  have hr := diskReflect h i u
  rw [hy,he] at hr
  exact hr.symm

theorem linePast {T : Table} (h : Valid T) (i : Fin T.n) {p : XY}
    (hp : p ∈ cylinder (T.rad i)) :
    hit T (.inr i) (launchAt T i p.1 p.2) (-vec p.1) := by
  rw [lineLaunch h i hp]
  exact intoPast h i (lineStrip (h.positive i) hp)

theorem Bounds.departure {T : Table} {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q) {l j : Wall T} {p v : Plane} {t : ℝ}
    (hv : ‖v‖ = 1) (hp : hit T l p (-v)) (ht : 0 < t) (hh : hit T j (p+t • v) v) :
    d ≤ t := by
  have hn : j ≠ l := by
    intro he
    subst j
    have he := hitMiss hp ht
    rw [neg_neg] at he
    exact he (hitSolid hh)
  have hd := H.apart j l hn _ (hitSolid hh) _ (hitSolid hp)
  rwa [dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg ht.le,hv,mul_one] at hd

theorem stepMotion {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q) (k j : Fin T.n) (w : List (Fin T.k)) (p : XY)
    (hp : p ∈ stepSet T k j w) :
    hop T k j w p ∈ cylinder (T.rad j) ∧ d ≤ stepLength T k j w p ∧
      reaches T (launchAt T k p.1 p.2) (vec p.1) j (fromLine (T.rad j) (hop T k j w p)) := by
  obtain ⟨hc,ha⟩ := hp
  rw [block] at ha
  obtain ⟨z,_,ha⟩ := ha
  obtain ⟨L,_,hd,he,hh,hu⟩ := unrollLeg h ha
    (fun _ _ ht hh => H.departure (vecNorm _) (linePast h k hc) ht hh)
  obtain ⟨hb,hn⟩ := legComponents h k j w hc he
  obtain ⟨hr,hi,hq,hv⟩ := arrivalLine h j (p := legMap T k j w p) hh hb
  have hr' : hop T k j w p ∈ cylinder (T.rad j) := hr
  refine ⟨hr',?_,lineStrip (h.positive j) hr',w,?_⟩
  · change ⟪vec (wordAngle T w p.1),contact T j z - T.c j⟫_ℝ =
      -height (T.rad j) (hop T k j w p).2 at hi
    unfold stepLength
    linarith only [hn,hi,hd]
  · change arrive T (contact T j (fromLine (T.rad j) (turnLine (T.rad j) (legMap T k j w p))))
      (vec (turnLine (T.rad j) (legMap T k j w p)).1) _ _ _
    rw [hq,hv]
    rw [hu] at ha
    exact ha

theorem stableArrival {Y : Type*} {l : Filter Y} {P V : Y → Plane} {p v : Plane}
    {T : Table} (h : Valid T) {w : List (Fin T.k)} {j : Fin T.n} {q u : Plane}
    (hp : Tendsto P l (𝓝 p)) (hv : Tendsto V l (𝓝 v)) (hu : ∀ᶠ y in l, ‖V y‖ = 1)
    (ha : starts T l P V p) (hr : arrive T q u (w.map Sum.inl ++ [Sum.inr j]) p v) :
    ∀ᶠ y in l, ∃ z ∈ strip, arrive T (contact T j z) (vec z.1)
      (w.map Sum.inl ++ [Sum.inr j]) (P y) (V y) := by
  induction w generalizing p v P V with
  | nil =>
    simp only [List.map_nil,List.nil_append,arrive] at hr ⊢
    obtain ⟨t,ht,hc,hh,_⟩ := hr
    obtain ⟨S,hs,he⟩ := diskNear h j hp hv hh
    filter_upwards [hs.eventually (lt_mem_nhds ht),stableLeg h hp hv hs ha hc hh he,
      he,hu] with y hy h₁ h₂ h₃
    obtain ⟨z,hz,hq,hv'⟩ := incomingChart h h₃ h₂
    refine ⟨z,hz,S y,hy,h₁,h₂,hq.symm,?_⟩
    rw [← hq,← hv',diskReflect h]
  | cons k w ih =>
    simp only [List.map_cons,List.cons_append,arrive] at hr ⊢
    obtain ⟨t,ht,hc,hh,hr⟩ := hr
    obtain ⟨S,hs,he⟩ := slitNear h k hp hv hh
    have hp' := hp.add (hs.smul hv)
    have hv' := reflectLim hp' hv hh
    have ha' : starts T l (fun y => P y+S y • V y)
        (fun y => (wall T (.inl k)).reflect (P y+S y • V y) (V y)) (p+t • v) :=
      startsAt h (hitSolid hh) (he.mono fun y hy => hitBack hy)
    have hu' : ∀ᶠ y in l, ‖(wall T (.inl k)).reflect (P y+S y • V y) (V y)‖ = 1 :=
      hu.mono fun _ hy => (flipUnit (sub_ne_zero.mpr (h.length k).symm) hy).1
    filter_upwards [hs.eventually (lt_mem_nhds ht),stableLeg h hp hv hs ha hc hh he,
      he,ih hp' hv' hu' ha' hr] with y hy h₁ h₂ h₃
    obtain ⟨z,hz,hr'⟩ := h₃
    exact ⟨z,hz,S y,hy,h₁,h₂,hr'⟩

theorem blockOpen {T : Table} (h : Valid T) (i : Fin T.n) (w : List (Fin T.k))
    (j : Option (Fin T.n)) :
    IsOpen {p ∈ cylinder (T.rad i) | block T i p.1 p.2 w j} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hp,hb⟩
  let P := fun y : XY => launchAt T i y.1 y.2
  let V := fun y : XY => vec y.1
  have hc : Continuous P := by unfold P launchAt vec; fun_prop
  have hv : Continuous V := by unfold V vec; fun_prop
  have hs : ∀ᶠ y in 𝓝 p, y ∈ cylinder (T.rad i) := by
    have ho : IsOpen (cylinder (T.rad i)) := isOpen_lt continuous_snd.abs continuous_const
    exact ho.mem_nhds hp
  have ha : starts T (𝓝 p) P V (P p) :=
    startsAt h (hitSolid (linePast h i hp)) (hs.mono fun _ hy => linePast h i hy)
  apply eventually_mem_set.mp
  cases j with
  | none =>
    rw [block] at hb
    have hn : V p ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖V p‖ = 1 from vecNorm _]; norm_num)
    filter_upwards [hs,stableRay h (hc.tendsto p) (hv.tendsto p) hn ha hb] with y hy he
    exact ⟨hy,he⟩
  | some j =>
    rw [block] at hb
    obtain ⟨_,_,hr⟩ := hb
    have hu : ∀ᶠ y in 𝓝 p, ‖V y‖ = 1 := Eventually.of_forall fun _ => vecNorm _
    filter_upwards [hs,stableArrival h (hc.tendsto p) (hv.tendsto p) hu ha hr] with y hy he
    exact ⟨hy,he⟩

theorem blockAtlas {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q) : Atlas T d where
  chart := lineChart h
  folds := wordIso h
  area := hopLaw T
  regular := fun i j w => blockOpen h i w (some j)
  move := stepMotion h H
  shear := fun i j w _ _ _ _ hp => hopDeriv h i j w (stepMotion h H i j w _ hp).1

structure Course (T : Table) where
  disk : ℕ → Fin T.n
  word : ℕ → List (Fin T.k)

def Course.follow {T : Table} (C : Course T) : ℕ → XY → XY
  | 0, p => p
  | n+1, p => hop T (C.disk n) (C.disk (n+1)) (C.word n) (C.follow n p)

def Course.active {T : Table} (C : Course T) (n : ℕ) : Set XY :=
  {p ∈ cylinder (T.rad (C.disk 0)) | ∀ m, m < n →
    C.follow m p ∈ stepSet T (C.disk m) (C.disk (m+1)) (C.word m)}

def Course.H {T : Table} (C : Course T) (p : XY) (m : ℕ) : ℝ :=
  height (T.rad (C.disk m)) (C.follow m p).2

def Course.L {T : Table} (C : Course T) (p : XY) (m : ℕ) : ℝ :=
  stepLength T (C.disk m) (C.disk (m+1)) (C.word m) (C.follow m p)

def Course.sign {T : Table} (C : Course T) : ℕ → ℝ
  | 0 => 1
  | m+1 => -parity (C.word m) * C.sign m

structure Transport (n : ℕ) (h L w t : ℕ → ℝ) : Prop where
  travel : ∀ i, i < n → w (i+1) = w i + L i * t i
  turn : ∀ i, i < n → t (i+1) = t i + (2 / h (i+1)) * w (i+1)

theorem Course.signAbs {T : Table} (C : Course T) (m : ℕ) : |C.sign m| = 1 := by
  induction m with
  | zero => simp [Course.sign]
  | succ m ih =>
    rw [Course.sign,abs_mul,abs_neg,ih,mul_one]
    rcases parityCases (C.word m) with he|he <;> simp [he]

theorem Course.inside {T : Table} {d : ℝ} (D : Atlas T d) (C : Course T)
    {n : ℕ} {p : XY} (hp : p ∈ C.active n) (m : ℕ) (hm : m ≤ n) :
    C.follow m p ∈ cylinder (T.rad (C.disk m)) := by
  cases m with
  | zero => exact hp.1
  | succ m => exact (D.move _ _ _ _ (hp.2 m hm)).1

theorem Course.far {T : Table} {d : ℝ} (D : Atlas T d) (C : Course T)
    {n : ℕ} {p : XY} (hp : p ∈ C.active n) (m : ℕ) (hm : m < n) :
    d ≤ C.L p m := (D.move _ _ _ _ (hp.2 m hm)).2.1

theorem Course.high {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d) (C : Course T)
    {n : ℕ} {p : XY} (hp : p ∈ C.active n) (m : ℕ) (hm : m ≤ n) :
    0 < C.H p m ∧ C.H p m ≤ T.rad (C.disk m) := by
  have hr := h.positive (C.disk m)
  have hb : |(C.follow m p).2| < T.rad (C.disk m) := C.inside D hp m hm
  refine ⟨heightPos hr hb,?_⟩
  unfold Course.H height
  exact mul_le_of_le_one_right hr.le (Real.cos_le_one _)

def propagated (h L : ℕ → ℝ) (u v : ℝ) : ℕ → XY
  | 0 => (u,v)
  | i+1 =>
    let z := propagated h L u v i
    let w := z.1 + L i*z.2
    (w,z.2+2/h (i+1)*w)

theorem scaleShear (a b u v L H : ℝ) :
    -a*(b*u+L*(b*v)) = -a*b*(u+L*v) ∧
    -a*(b*v+2/H*(b*u+L*(b*v))) = -a*b*(v+2/H*(u+L*v)) := by
  constructor <;> ring

theorem Course.transport {T : Table} {d : ℝ} (D : Atlas T d) (C : Course T)
    {n : ℕ} {f : ℝ → XY} {r u v : ℝ} (hp : f r ∈ C.active n)
    (hf : Variation (T.rad (C.disk 0)) f r u v) :
    ∃ w t : ℕ → ℝ, w 0 = u ∧ t 0 = v ∧ Transport n (C.H (f r)) (C.L (f r)) w t ∧
      ∀ m, m ≤ n → Variation (T.rad (C.disk m)) (C.follow m ∘ f) r
        (C.sign m*w m) (C.sign m*t m) := by
  let g := propagated (C.H (f r)) (C.L (f r)) u v
  let w := fun i => (g i).1
  let t := fun i => (g i).2
  have hg : Transport n (C.H (f r)) (C.L (f r)) w t := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨w,t,rfl,rfl,hg,?_⟩
  intro m hm
  induction m with
  | zero =>
    rw [Course.sign,one_mul,one_mul]
    exact hf
  | succ m ih =>
    have he := D.shear (C.disk m) (C.disk (m+1)) (C.word m) (C.follow m ∘ f) r
      (C.sign m*w m) (C.sign m*t m) (hp.2 m hm) (ih (by omega))
    obtain ⟨h₁,h₂⟩ := scaleShear (parity (C.word m)) (C.sign m) (w m) (t m)
      (C.L (f r) m) (C.H (f r) (m+1))
    rw [Course.sign,hg.turn m hm,hg.travel m hm,← h₁,← h₂]
    exact he

theorem hopContinuous (T : Table) (i j : Fin T.n) (w : List (Fin T.k)) :
    Continuous (hop T i j w) := by
  have hc := angleCont T w
  unfold hop turnLine legMap wedge vec
  dsimp only
  fun_prop

theorem Course.continuous {T : Table} (C : Course T) (n : ℕ) : Continuous (C.follow n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (hopContinuous T (C.disk n) (C.disk (n+1)) (C.word n)).comp ih

theorem Course.activeOpen {T : Table} {d : ℝ} (D : Atlas T d) (C : Course T) (n : ℕ) :
    IsOpen (C.active n) := by
  induction n with
  | zero =>
    have he : C.active 0 = cylinder (T.rad (C.disk 0)) := by ext; simp [Course.active]
    rw [he]
    exact isOpen_lt continuous_snd.abs continuous_const
  | succ n ih =>
    have he : C.active (n+1) = C.active n ∩
        C.follow n ⁻¹' stepSet T (C.disk n) (C.disk (n+1)) (C.word n) := by
      ext p
      constructor
      · intro hp
        exact ⟨⟨hp.1,fun m hm => hp.2 m (by omega)⟩,hp.2 n (by omega)⟩
      · rintro ⟨hp,he⟩
        refine ⟨hp.1,?_⟩
        intro m hm
        rcases (Nat.le_of_lt_succ hm).eq_or_lt with e|e
        · subst m
          exact he
        exact hp.2 m e
    rw [he]
    exact ih.inter ((D.regular _ _ _).preimage (C.continuous n))

theorem Transport.negative {n : ℕ} {h L w t : ℕ → ℝ} (g : Transport n h L w t) :
    Transport n h L (fun i => -w i) (fun i => -t i) := by
  constructor
  · intro i hi
    simp only [g.travel i hi,mul_neg,neg_add]
  · intro i hi
    simp only [g.turn i hi,mul_neg,neg_add]

theorem Transport.cone {n : ℕ} {h L w t : ℕ → ℝ} (g : Transport n h L w t)
    (hh : ∀ i, i ≤ n → 0 < h i) (hl : ∀ i, i < n → 0 ≤ L i)
    (hw : 0 ≤ w n) (ht : t n ≤ 0) (i : ℕ) (hi : i ≤ n) :
    0 ≤ w i ∧ t i ≤ 0 := by
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨hw,ht⟩
  | of_succ i hi ih =>
    have h₁ : 0 ≤ 2/h (i+1) * w (i+1) :=
      mul_nonneg (div_nonneg (by norm_num) (hh _ hi).le) ih.1
    have h₂ : t i ≤ 0 := by linarith only [g.turn i hi,ih.2,h₁]
    have h₃ := mul_nonpos_of_nonneg_of_nonpos (hl i hi) h₂
    exact ⟨by linarith only [g.travel i hi,ih.1,h₃],h₂⟩

theorem Transport.parallelCone {n : ℕ} {h L w t : ℕ → ℝ} (g : Transport n h L w t)
    (hh : ∀ i, i ≤ n → 0 < h i) (hl : ∀ i, i < n → 0 ≤ L i)
    (h₀ : w 0 = h 0*(t 0+1)/2) (hn : t n = 0) :
    ∀ i, i ≤ n → 0 ≤ w i ∧ t i ≤ 0 := by
  have hw : 0 ≤ w n := by
    by_contra! hc
    obtain ⟨ha,hb⟩ := g.negative.cone hh hl (neg_nonneg.mpr hc.le)
      (neg_nonpos.mpr hn.ge) 0 (Nat.zero_le _)
    have ht : 0 < t 0 + 1 := by linarith
    have hp : 0 < w 0 := by rw [h₀]; exact half_pos (mul_pos (hh _ (Nat.zero_le _)) ht)
    exact (not_le.mpr hp) (neg_nonneg.mp ha)
  exact g.cone hh hl hw hn.le

theorem Transport.tilt {n : ℕ} {h L w t : ℕ → ℝ} {d : ℝ} (g : Transport n h L w t)
    (hl : ∀ i, i < n → d ≤ L i) (hn : t n = 0)
    (hc : ∀ i, i ≤ n → 0 ≤ w i ∧ t i ≤ 0) (i : ℕ) (hi : i ≤ n) :
    d * |t i| ≤ w i := by
  rw [abs_of_nonpos (hc i hi).2,mul_neg]
  rcases hi.eq_or_lt with e|e
  · subst i
    rw [hn,mul_zero,neg_zero]
    exact (hc n le_rfl).1
  have he := mul_le_mul_of_nonpos_right (hl i e) (hc i hi).2
  linarith only [g.travel i e,he,(hc (i+1) e).1]

theorem Transport.contract {n : ℕ} {h L w t : ℕ → ℝ} {d R : ℝ} (g : Transport n h L w t)
    (hd : 0 < d) (hR : 0 < R) (hh : ∀ i, i ≤ n → 0 < h i ∧ h i ≤ R)
    (hl : ∀ i, i < n → d ≤ L i) (hc : ∀ i, i ≤ n → 0 ≤ w i ∧ t i ≤ 0)
    (i : ℕ) (hi : i < n) : (1+2*d/R)*w (i+1) ≤ w i := by
  have ha := hh (i+1) hi
  have hb : 2/R ≤ 2/h (i+1) := by
    rw [div_le_div_iff₀ hR ha.1]
    linarith only [ha.2]
  have he := mul_le_mul_of_nonneg_right hb (hc _ hi).1
  have ht : 2/R*w (i+1) ≤ -t i := by
    linarith only [he,g.turn i hi,(hc _ hi).2]
  have hf := mul_le_mul_of_nonneg_left ht hd.le
  have hk := mul_le_mul_of_nonpos_right (hl i hi) (hc i hi.le).2
  rw [show (1+2*d/R)*w (i+1) = w (i+1) + d*(2/R*w (i+1)) by ring]
  linarith only [hf,hk,g.travel i hi]

theorem parallelEstimate {n : ℕ} {h L w t : ℕ → ℝ} {d R ρ q : ℝ}
    (hd : 0 < d) (hR : 0 < R) (hr : ρ = 1 / Real.sqrt (1+2*d/R)) (hq : q = R/(2*d+R))
    (hh : ∀ i, i ≤ n → 0 < h i ∧ h i ≤ R) (hl : ∀ i, i < n → d ≤ L i)
    (g : Transport n h L w t) (h₀ : w 0 = h 0*(t 0+1)/2) (hn : t n = 0) :
    -q ≤ t 0 ∧ t 0 ≤ 0 ∧ ∀ i, i ≤ n →
      0 ≤ w i ∧ w i ≤ R*(ρ^i)^2 ∧ |t i| ≤ (R/d)*(ρ^i)^2 ∧
      ∀ l : ℝ, i < n → 0 ≤ l → l ≤ L i → |w i+l*t i| ≤ R*(ρ^i)^2 := by
  have hc := g.parallelCone (fun i hi => (hh i hi).1) (fun i hi => hd.le.trans (hl i hi)) h₀ hn
  have ha := hc 0 (Nat.zero_le _)
  have hb := hh 0 (Nat.zero_le _)
  have hx : 0 ≤ t 0+1 := by
    by_contra! hu
    linarith only [h₀,ha.1,mul_neg_of_pos_of_neg hb.1 hu]
  have hw : w 0 ≤ R*(t 0+1)/2 := by
    linarith only [h₀,mul_le_mul_of_nonneg_right hb.2 hx]
  have ht := g.tilt hl hn hc
  have hscale : 0 < 1+2*d/R := by positivity
  have hρ : ρ^2 = 1/(1+2*d/R) := by rw [hr,div_pow,Real.sq_sqrt hscale.le,one_pow]
  have hw' (i : ℕ) (hi : i ≤ n) : w i ≤ R*(ρ^i)^2 := by
    induction i with
    | zero =>
      rw [pow_zero,one_pow,mul_one]
      linarith only [hw,hR,mul_nonpos_of_nonneg_of_nonpos hR.le ha.2]
    | succ i ih =>
      rw [pow_succ ρ i,mul_pow,hρ,← mul_assoc,mul_one_div,le_div_iff₀ hscale,mul_comm (w _)]
      exact (g.contract hd hR hh hl hc i hi).trans (ih (by omega))
  refine ⟨?_,ha.2,?_⟩
  · have ht' := ht 0 (Nat.zero_le _)
    rw [abs_of_nonpos ha.2] at ht'
    rw [hq,← neg_le_neg_iff,neg_neg,le_div_iff₀ (by positivity)]
    linarith only [hw,ht']
  intro i hi
  refine ⟨(hc _ hi).1,hw' i hi,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
    exact (ht i hi).trans (hw' i hi)
  intro l hi' hl' hL
  have hx := mul_le_mul_of_nonpos_right hL (hc _ hi).2
  have hy : 0 ≤ w i + l*t i := by linarith only [hx,g.travel i hi',(hc (i+1) hi').1]
  rw [abs_of_nonneg hy]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hl' (hc _ hi).2)).trans (hw' i hi)

def rayPoint (T : Table) (i : Fin T.n) (p : XY) : Plane := launchAt T i p.1 p.2

def coincident (T : Table) (i : Fin T.n) (p q : XY) : Prop :=
  rayPoint T i p = rayPoint T i q ∧ vec p.1 = vec q.1

def goes (T : Table) (i j : Fin T.n) (p q : XY) : Prop :=
  p ∈ cylinder (T.rad i) ∧ q ∈ cylinder (T.rad j) ∧
  ∃ w : List (Fin T.k), arrive T (rayPoint T j q) (vec q.1)
    (w.map Sum.inl ++ [Sum.inr j]) (rayPoint T i p) (vec p.1)

def passes (T : Table) (i : Fin T.n) : ℕ → Fin T.n → XY → XY → Prop
  | 0, j, p, q => j = i ∧ p ∈ cylinder (T.rad i) ∧ q = p
  | n+1, j, p, q => ∃ k v, passes T i n k p v ∧ goes T k j v q

def ByBranches (R : XY → XY → Prop) : Prop :=
  ∃ (D : ℕ → Set XY) (F : ℕ → XY → XY),
    (∀ n, MeasurableSet (D n)) ∧ (∀ n, MeasurePreserving (F n) volume volume) ∧
    ∀ p q, R p q ↔ ∃ n, p ∈ D n ∧ F n p = q

theorem firstHitEq {T : Table} (h : Valid T) {p v : Plane} {j k : Wall T} {t s : ℝ}
    (ht : 0 < t) (hc : ∀ r : ℝ, 0 < r → r < t → clear T (p+r • v))
    (hj : hit T j (p+t • v) v)
    (hs : 0 < s) (hc' : ∀ r : ℝ, 0 < r → r < s → clear T (p+r • v))
    (hk : hit T k (p+s • v) v) :
    t = s ∧ j = k := by
  have he : t = s := by
    rcases lt_trichotomy t s with e|e|e
    · exact (hc' t ht e j (hitSolid hj)).elim
    · exact e
    · exact (hc s hs e k (hitSolid hk)).elim
  subst s
  refine ⟨rfl,?_⟩
  by_contra hn
  exact Set.disjoint_left.mp (h.separate j k hn) (hitSolid hj) (hitSolid hk)

theorem firstArrivalEq {T : Table} (h : Valid T) {p v q u q' u' : Plane}
    {j k : Fin T.n} {w w' : List (Fin T.k)}
    (ha : arrive T q u (w.map Sum.inl ++ [Sum.inr j]) p v)
    (hb : arrive T q' u' (w'.map Sum.inl ++ [Sum.inr k]) p v) :
    j = k ∧ w = w' ∧ q = q' ∧ u = u' := by
  induction w generalizing p v w' with
  | nil =>
    simp only [List.map_nil,List.nil_append,arrive] at ha
    obtain ⟨t,ht,hc,hj,hq,hu⟩ := ha
    cases w' with
    | nil =>
      simp only [List.map_nil,List.nil_append,arrive] at hb
      obtain ⟨s,hs,hc',hk,hq',hu'⟩ := hb
      obtain ⟨rfl,e⟩ := firstHitEq h ht hc hj hs hc' hk
      cases e
      exact ⟨rfl,rfl,hq.symm.trans hq',hu.symm.trans hu'⟩
    | cons a l =>
      simp only [List.map_cons,List.cons_append,arrive] at hb
      obtain ⟨s,hs,hc',hk,_⟩ := hb
      cases (firstHitEq h ht hc hj hs hc' hk).2
  | cons a l ih =>
    simp only [List.map_cons,List.cons_append,arrive] at ha
    obtain ⟨t,ht,hc,hj,ha⟩ := ha
    cases w' with
    | nil =>
      simp only [List.map_nil,List.nil_append,arrive] at hb
      obtain ⟨s,hs,hc',hk,_⟩ := hb
      cases (firstHitEq h ht hc hj hs hc' hk).2
    | cons b l' =>
      simp only [List.map_cons,List.cons_append,arrive] at hb
      obtain ⟨s,hs,hc',hk,hb⟩ := hb
      obtain ⟨rfl,e⟩ := firstHitEq h ht hc hj hs hc' hk
      cases e
      obtain ⟨hj',rfl,hq,hu⟩ := ih ha hb
      exact ⟨hj',rfl,hq,hu⟩

theorem diskUndo (d v : Plane) :
    -(v-((2*⟪v,d⟫_ℝ)/‖d‖^2) • d) -
      ((2*⟪-(v-((2*⟪v,d⟫_ℝ)/‖d‖^2) • d),d⟫_ℝ)/‖d‖^2) • d = -v := by
  by_cases hd : d = 0
  · simp [hd]
  have hn : ‖d‖^2 ≠ 0 := by positivity
  rw [inner_neg_left,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hn,show -(⟪v,d⟫_ℝ-2*⟪v,d⟫_ℝ) = ⟪v,d⟫_ℝ by ring]
  abel

theorem undoReflect {T : Table} (h : Valid T) (j : Wall T) (p : Plane) {v : Plane}
    (hv : ‖v‖ = 1) :
    (wall T j).reflect p (-((wall T j).reflect p v)) = -v := by
  cases j with
  | inr i => exact diskUndo (p-T.c i) v
  | inl k =>
    change flipDir (T.b k-T.a k) (-flipDir (T.b k-T.a k) v) = -v
    rw [flipNegative,(flipUnit (sub_ne_zero.mpr (h.length k).symm) hv).2]

theorem reverseArrival {T : Table} (h : Valid T) {p v q u : Plane} {j k : Wall T}
    {w : List (Fin T.k)} (hp : hit T j p (-v)) (hv : ‖v‖ = 1)
    (ha : arrive T q u (w.map Sum.inl ++ [k]) p v) :
    arrive T p ((wall T j).reflect p (-v)) (w.reverse.map Sum.inl ++ [j])
      q ((wall T k).reflect q (-u)) := by
  induction w generalizing p v j with
  | nil =>
    simp only [List.map_nil,List.nil_append,arrive] at ha
    obtain ⟨t,ht,hc,_,hq,hu⟩ := ha
    subst q
    subst u
    rw [undoReflect h k _ hv]
    simp only [List.reverse_nil,List.map_nil,List.nil_append,arrive]
    refine ⟨t,ht,backRun hc,?_⟩
    rw [backEnd]
    exact ⟨hp,rfl,rfl⟩
  | cons l w ih =>
    simp only [List.map_cons,List.cons_append,arrive] at ha
    obtain ⟨t,ht,hc,hh,ha⟩ := ha
    have hv' : ‖(wall T (.inl l)).reflect (p+t • v) v‖ = 1 :=
      (flipUnit (sub_ne_zero.mpr (h.length l).symm) hv).1
    have he := ih (hitBack hh) hv' ha
    rw [undoReflect h _ _ hv] at he
    have hd : arrive T p ((wall T j).reflect p (-v)) [j] (p+t • v) (-v) := by
      rw [arrive]
      refine ⟨t,ht,backRun hc,?_⟩
      rw [backEnd,arrive]
      exact ⟨hp,rfl,rfl⟩
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append] using extendArrival he hd

theorem goesUnique {T : Table} (h : Valid T) {i k j : Fin T.n} {p p' q q' : XY}
    (hp : goes T i j p q) (hp' : goes T k j p' q') (he : coincident T j q q') :
    i = k ∧ coincident T i p p' := by
  obtain ⟨hi,_,w,ha⟩ := hp
  obtain ⟨hk,_,w',ha'⟩ := hp'
  have h₁ := reverseArrival h (linePast h i hi) (vecNorm _) ha
  have h₂ := reverseArrival h (linePast h k hk) (vecNorm _) ha'
  rw [he.1,he.2] at h₁
  obtain ⟨e,_,hq,hv⟩ := firstArrivalEq h h₁ h₂
  subst k
  change rayPoint T i p = rayPoint T i p' at hq
  change (wall T (.inr i)).reflect (rayPoint T i p) (-vec p.1) =
    (wall T (.inr i)).reflect (rayPoint T i p') (-vec p'.1) at hv
  rw [hq] at hv
  have hd := congrArg (fun v => (wall T (.inr i)).reflect (rayPoint T i p') (-v)) hv
  have hn (x : ℝ) : ‖-vec x‖ = 1 := by rw [norm_neg,vecNorm]
  rw [undoReflect h (.inr i) _ (hn p.1),undoReflect h (.inr i) _ (hn p'.1),neg_neg,neg_neg] at hd
  exact ⟨rfl,hq,hd⟩

theorem passesUnique {T : Table} (h : Valid T) {n : ℕ} {i k j : Fin T.n} {p p' q q' : XY}
    (hp : passes T i n j p q) (hp' : passes T k n j p' q') (he : coincident T j q q') :
    i = k ∧ coincident T i p p' := by
  induction n generalizing j q q' with
  | zero =>
    rw [passes] at hp hp'
    obtain ⟨rfl,_,rfl⟩ := hp
    obtain ⟨rfl,_,rfl⟩ := hp'
    exact ⟨rfl,he⟩
  | succ n ih =>
    rw [passes] at hp hp'
    obtain ⟨l,x,hx,ha⟩ := hp
    obtain ⟨l',x',hx',ha'⟩ := hp'
    obtain ⟨e,hh⟩ := goesUnique h ha ha' he
    subst l'
    exact ih hx hx' hh

theorem rayOffset {T : Table} (h : Valid T) {i : Fin T.n} {p : XY}
    (hp : p ∈ cylinder (T.rad i)) : wedge (vec p.1) (rayPoint T i p-T.c i) = p.2 := by
  rw [rayPoint,lineLaunch h i hp]
  exact (offsetOut T i (fromLine (T.rad i) p)).trans (offsetFrom h i hp)

theorem coincidentLine {T : Table} (h : Valid T) {i : Fin T.n} {p q : XY}
    (hp : p ∈ cylinder (T.rad i)) (hq : q ∈ cylinder (T.rad i)) (he : coincident T i p q) :
    Real.cos (p.1-q.1) = 1 ∧ p.2 = q.2 := by
  constructor
  · rw [← vecInner,he.2,vecInner,sub_self,Real.cos_zero]
  rw [← rayOffset h hp,← rayOffset h hq,he.1,he.2]

def liftBy (k : ℤ) (p : XY) : XY := p + ((k:ℝ)*(2*Real.pi),0)

theorem liftLaw (k : ℤ) : MeasurePreserving (liftBy k) volume volume :=
  measurePreserving_add_right _ _

theorem liftVector (k : ℤ) (x : ℝ) : vec (x+(k:ℝ)*(2*Real.pi)) = vec x := by
  rw [vec,vec,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]

theorem liftSame (T : Table) (i : Fin T.n) (k : ℤ) (p : XY) :
    coincident T i (liftBy k p) p := by
  refine ⟨?_,liftVector k p.1⟩
  unfold rayPoint launchAt liftBy
  simp only [Prod.fst_add,Prod.snd_add,add_zero,liftVector,
    show p.1+(k:ℝ)*(2*Real.pi)+Real.pi/2 = p.1+Real.pi/2+(k:ℝ)*(2*Real.pi) by ring]

theorem goesStep {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d) {i j : Fin T.n}
    {w : List (Fin T.k)} {p : XY} (hp : p ∈ stepSet T i j w) :
    goes T i j p (hop T i j w p) := by
  obtain ⟨hr,_,_,l,ha⟩ := D.move i j w p hp
  refine ⟨hp.1,hr,l,?_⟩
  unfold rayPoint
  rw [lineLaunch h j hr]
  exact ha

theorem goesIff {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d) (i j : Fin T.n)
    (p q : XY) : goes T i j p q ↔
    ∃ w k, p ∈ stepSet T i j w ∧ liftBy k (hop T i j w p) = q := by
  constructor
  · rintro ⟨hp,hq,w,ha⟩
    have hw : p ∈ stepSet T i j w := by
      refine ⟨hp,?_⟩
      rw [block]
      refine ⟨_,lineStrip (h.positive j) hq,?_⟩
      unfold rayPoint at ha
      rw [lineLaunch h j hq] at ha
      exact ha
    obtain ⟨_,hu,l,hb⟩ := goesStep h D hw
    obtain ⟨_,_,hc,hv⟩ := firstArrivalEq h ha hb
    obtain ⟨hx,hy⟩ := coincidentLine h hq hu ⟨hc,hv⟩
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp hx
    refine ⟨w,k,hw,?_⟩
    apply Prod.ext
    · change (hop T i j w p).1 + (k:ℝ)*(2*Real.pi) = q.1
      linarith
    · change (hop T i j w p).2 + 0 = q.2
      rw [add_zero,hy]
  · rintro ⟨w,k,hw,rfl⟩
    obtain ⟨hp,hr,l,hb⟩ := goesStep h D hw
    have he := liftSame T j k (hop T i j w p)
    refine ⟨hp,?_,l,?_⟩
    · change |(hop T i j w p).2 + 0| < T.rad j
      rw [add_zero]
      exact hr
    rwa [he.1,he.2]

theorem branchesOf {R : XY → XY → Prop} {α : Type} [Nonempty α] [Countable α]
    (D : α → Set XY) (F : α → XY → XY) (hd : ∀ k, MeasurableSet (D k))
    (hf : ∀ k, MeasurePreserving (F k) volume volume)
    (he : ∀ p q, R p q ↔ ∃ k, p ∈ D k ∧ F k p = q) : ByBranches R := by
  obtain ⟨a,ha⟩ := exists_surjective_nat α
  refine ⟨D ∘ a,F ∘ a,fun _ => hd _,fun _ => hf _,?_⟩
  intro p q
  rw [he]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨n,rfl⟩ := ha k
    exact ⟨n,hk⟩
  · rintro ⟨n,hn⟩
    exact ⟨a n,hn⟩

theorem goesBranches {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    (i j : Fin T.n) : ByBranches (goes T i j) := by
  apply branchesOf (α := List (Fin T.k) × ℤ) (fun a => stepSet T i j a.1)
    (fun a => liftBy a.2 ∘ hop T i j a.1) (fun _ => (D.regular _ _ _).measurableSet)
    (fun _ => (liftLaw _).comp (D.area _ _ _))
  intro p q
  rw [goesIff h D]
  exact ⟨fun ⟨w,k,hk⟩ => ⟨(w,k),hk⟩,fun ⟨a,ha⟩ => ⟨a.1,a.2,ha⟩⟩

theorem branchesChain {α : Type} [Nonempty α] [Countable α]
    {A B : α → XY → XY → Prop} (ha : ∀ k, ByBranches (A k)) (hb : ∀ k, ByBranches (B k)) :
    ByBranches (fun p q => ∃ k v, A k p v ∧ B k v q) := by
  unfold ByBranches at ha hb
  choose P F hP hF h₁ using ha
  choose Q G hQ hG h₂ using hb
  apply branchesOf (α := α × ℕ × ℕ)
    (fun a => P a.1 a.2.1 ∩ F a.1 a.2.1 ⁻¹' Q a.1 a.2.2)
    (fun a => G a.1 a.2.2 ∘ F a.1 a.2.1)
    (fun a => (hP _ _).inter ((hQ _ _).preimage (hF _ _).measurable))
    (fun a => (hG _ _).comp (hF _ _))
  intro p q
  constructor
  · rintro ⟨k,v,hv,hv'⟩
    obtain ⟨m,hm,rfl⟩ := (h₁ k p v).mp hv
    obtain ⟨n,hn,he⟩ := (h₂ k _ q).mp hv'
    exact ⟨(k,m,n),⟨hm,hn⟩,he⟩
  · rintro ⟨⟨k,m,n⟩,⟨hm,hn⟩,he⟩
    exact ⟨k,F k m p,(h₁ _ _ _).mpr ⟨m,hm,rfl⟩,(h₂ _ _ _).mpr ⟨n,hn,he⟩⟩

theorem passesBranches {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    (i : Fin T.n) (n : ℕ) (j : Fin T.n) : ByBranches (passes T i n j) := by
  induction n generalizing j with
  | zero =>
    let S := {p : XY | j = i ∧ p ∈ cylinder (T.rad i)}
    have hs : MeasurableSet S := by
      have hc : IsOpen (cylinder (T.rad i)) := isOpen_lt continuous_snd.abs continuous_const
      by_cases he : j = i
      · simpa [S,he] using hc.measurableSet
      · simp [S,he]
    refine ⟨fun _ => S,fun _ => id,fun _ => hs,fun _ => MeasurePreserving.id _,?_⟩
    intro p q
    rw [passes]
    exact ⟨fun ⟨e,hp,hq⟩ => ⟨0,⟨e,hp⟩,hq.symm⟩,fun ⟨_,⟨e,hp⟩,hq⟩ => ⟨e,hp,hq.symm⟩⟩
  | succ n ih =>
    let _ : Nonempty (Fin T.n) := ⟨i⟩
    exact branchesChain (A := passes T i n) (B := fun k => goes T k j)
      ih (fun k => goesBranches h D k j)

theorem ByBranches.pull {R : XY → XY → Prop} (B : ByBranches R)
    {W : Set XY} (hm : MeasurableSet W)
    (hu : ∀ p ∈ W, ∀ q ∈ W, ∀ y, R p y → R q y → p = q) (S : Set XY) :
    volume {p ∈ W | ∃ y ∈ S, R p y} ≤ volume S := by
  obtain ⟨D,F,hd,hf,he⟩ := B
  let V := toMeasurable volume S
  let A := fun n => (W ∩ D n) ∩ F n ⁻¹' V
  let E := disjointed A
  let G := fun n => F n '' E n
  have ha (n : ℕ) : MeasurableSet (A n) :=
    (hm.inter (hd n)).inter ((measurableSet_toMeasurable volume S).preimage (hf n).measurable)
  have hx (n : ℕ) : MeasurableSet (E n) := MeasurableSet.disjointed ha n
  have hs (n : ℕ) : E n ⊆ A n := disjointed_subset A n
  have uniq (m n : ℕ) (p q : XY) (hp : p ∈ E m) (hq : q ∈ E n)
      (h : F m p = F n q) : p = q :=
    hu p (hs m hp).1.1 q (hs n hq).1.1 (F n q)
      ((he _ _).mpr ⟨m,(hs m hp).1.2,h⟩) ((he _ _).mpr ⟨n,(hs n hq).1.2,rfl⟩)
  have hg (n : ℕ) : MeasurableSet (G n) :=
    (hx n).image_of_measurable_injOn (hf n).measurable
      (fun {p} hp {q} hq h => uniq n n p q hp hq h)
  have hd' : Pairwise (fun m n => Disjoint (G m) (G n)) := by
    intro m n hne
    apply Set.disjoint_left.mpr
    rintro y ⟨p,hp,hp'⟩ ⟨q,hq,hq'⟩
    have e := uniq m n p q hp hq (hp'.trans hq'.symm)
    subst q
    exact Set.disjoint_left.mp (disjoint_disjointed A hne) hp hq
  have hle (n : ℕ) : volume (E n) ≤ volume (G n) :=
    (measure_mono (show E n ⊆ F n ⁻¹' G n from fun p hp => ⟨p,hp,rfl⟩)).trans
      ((hf n).measure_preimage_le _)
  calc
    _ ≤ volume (⋃ n, E n) := by
      apply measure_mono
      rw [show (⋃ n, E n) = ⋃ n, A n from iUnion_disjointed]
      rintro p ⟨hp,y,hy,hr⟩
      obtain ⟨n,hn,rfl⟩ := (he p y).mp hr
      exact Set.mem_iUnion.mpr ⟨n,⟨hp,hn⟩,subset_toMeasurable volume S hy⟩
    _ ≤ ∑' n, volume (E n) := measure_iUnion_le _
    _ ≤ ∑' n, volume (G n) := ENNReal.tsum_le_tsum hle
    _ = volume (⋃ n, G n) := (measure_iUnion hd' hg).symm
    _ ≤ volume V := by
      apply measure_mono
      intro p hp
      obtain ⟨n,q,hq,rfl⟩ := Set.mem_iUnion.mp hp
      exact (hs n hq).2
    _ = volume S := measure_toMeasurable _

theorem passesStart {T : Table} {i j : Fin T.n} {n : ℕ} {p q : XY}
    (hp : passes T i n j p q) : p ∈ cylinder (T.rad i) := by
  induction n generalizing j q with
  | zero => rw [passes] at hp; exact hp.2.1
  | succ n ih =>
    rw [passes] at hp
    obtain ⟨_,_,ha,_⟩ := hp
    exact ih ha

theorem passesPull {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    (i j : Fin T.n) (n : ℕ) {W : Set XY} (hm : MeasurableSet W)
    (hw : ∀ p ∈ W, ∀ q ∈ W, |p.1-q.1| < 2*Real.pi) (S : Set XY) :
    volume {p ∈ W | ∃ y ∈ S, passes T i n j p y} ≤ volume S := by
  apply (passesBranches h D i n j).pull hm _ S
  intro p hp q hq y ha hb
  have he := (passesUnique h ha hb ⟨rfl,rfl⟩).2
  obtain ⟨hx,hy⟩ := coincidentLine h (passesStart ha) (passesStart hb) he
  have ht := abs_lt.mp (hw p hp q hq)
  exact Prod.ext (sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt ht.1 ht.2).mp hx)) hy

theorem visitPasses {T : Table} (h : Valid T) {i j : Fin T.n} {z u : XY} {n : ℕ}
    (hz : z ∈ strip) (hv : visit T i z n j u) :
    u ∈ strip ∧ passes T i n j (sectionLine T i z) (sectionLine T j u) := by
  induction n generalizing j u with
  | zero =>
    rw [visit] at hv
    obtain ⟨rfl,rfl⟩ := hv
    rw [passes]
    exact ⟨hz,rfl,radiusBound h _ hz,rfl⟩
  | succ n ih =>
    rw [visit] at hv
    obtain ⟨k,w,hw,hu,l,ha⟩ := hv
    obtain ⟨hs,hp⟩ := ih hw
    rw [passes]
    refine ⟨hu,k,sectionLine T k w,hp,radiusBound h k hs,radiusBound h j hu,l,?_⟩
    unfold rayPoint sectionLine
    dsimp only
    rw [launchContact h j hu,launchContact h k hs]
    exact ha

theorem visitBound {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    (i j : Fin T.n) (n : ℕ) {W : Set XY} (hm : MeasurableSet W)
    (hw : ∀ p ∈ W, ∀ q ∈ W, |p.1-q.1| < 2*Real.pi) (S : Set XY) :
    volume (W ∩ sectionLine T i '' {z ∈ strip | ∃ u, visit T i z n j u ∧ sectionLine T j u ∈ S})
      ≤ volume S := by
  refine le_trans (measure_mono ?_) (passesPull h D i j n hm hw S)
  rintro p ⟨hp,z,⟨hz,u,hu,hs⟩,rfl⟩
  exact ⟨hp,sectionLine T j u,hs,(visitPasses h hz hu).2⟩

theorem compactExpansion {K : Set XY} (hk : IsCompact K) {f : XY → XY}
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ S ⊆ K, volume (f '' S) ≤ ENNReal.ofReal C * volume S := by
  let g := fderiv ℝ f
  have hc : ContinuousOn (fun x => (g x).det) K := by
    intro x hx
    have hd : Continuous (fun L : XY →L[ℝ] XY => L.det) := ContinuousLinearMap.continuous_det
    exact (hd.continuousAt.comp ((hf x hx).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro S hs
  let V := K ∩ toMeasurable volume S
  have hm : MeasurableSet V := hk.measurableSet.inter (measurableSet_toMeasurable _ _)
  have hv : S ⊆ V := fun _ hx => ⟨hs hx,subset_toMeasurable _ _ hx⟩
  have hd : ∀ x ∈ V, HasFDerivWithinAt f (g x) V x :=
    fun x hx => (hf x hx.1).differentiableAt_one.hasFDerivAt.hasFDerivWithinAt
  calc
    _ ≤ volume (f '' V) := measure_mono (Set.image_mono hv)
    _ ≤ ∫⁻ x in V, ENNReal.ofReal |(g x).det| :=
      addHaar_image_le_lintegral_abs_det_fderiv volume hm hd
    _ ≤ ∫⁻ _ in V, ENNReal.ofReal (max 1 M) := by
      refine setLIntegral_mono' hm fun x hx => ENNReal.ofReal_le_ofReal ?_
      rw [← Real.norm_eq_abs]
      exact (hM x hx.1).trans (le_max_right _ _)
    _ ≤ ENNReal.ofReal (max 1 M) * volume S := by
      rw [setLIntegral_const]
      apply mul_le_mul_right
      exact (measure_mono (show V ⊆ toMeasurable volume S from Set.inter_subset_right)).trans
        (measure_toMeasurable _).le

theorem lineSmooth {a : ℝ} (ha : 0 < a) {p : XY} (hp : p ∈ cylinder a) :
    ContDiffAt ℝ 1 (fromLine a) p := by
  have hb := divRadius ha (show |p.2| < a from hp)
  have hd : ContDiffAt ℝ 1 (fun x : XY => x.2/a) p := contDiffAt_snd.div_const _
  have he : ContDiffAt ℝ 1 (fun x : XY => Real.arcsin (x.2/a)) p :=
    ContDiffAt.comp (f := fun x : XY => x.2/a) (g := Real.arcsin) p
      (Real.contDiffAt_arcsin hb.1.ne' hb.2.ne) hd
  exact contDiffAt_fst.prodMk ((contDiffAt_fst.add contDiffAt_const).add (contDiffAt_const.mul he))

theorem chartExpansion {T : Table} (h : Valid T) (i : Fin T.n) {K : Set XY}
    (hk : IsCompact K) (hs : K ⊆ strip) :
    ∃ C : ℝ, 0 < C ∧ ∀ S ⊆ K, volume S ≤ ENNReal.ofReal C * volume (sectionLine T i '' S) := by
  have hc : Continuous (sectionLine T i) := by unfold sectionLine offset; fun_prop
  have hf : ∀ p ∈ sectionLine T i '' K, ContDiffAt ℝ 1 (fromLine (T.rad i)) p := by
    rintro p ⟨z,hz,rfl⟩
    exact lineSmooth (h.positive i) ((lineChart h i).1 (hs hz))
  obtain ⟨C,hC,hf'⟩ := compactExpansion (hk.image hc) hf
  refine ⟨C,hC,?_⟩
  intro S hS
  refine le_trans (measure_mono ?_) (hf' _ (Set.image_mono hS))
  exact fun z hz => ⟨sectionLine T i z,⟨z,hz,rfl⟩,fromSection h i (hs (hS hz))⟩

theorem localCost {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    (i : Fin T.n) {K U : Set XY} (hk : IsCompact K) (hs : K ⊆ strip) (hu : U ⊆ K)
    (hw : ∀ z ∈ U, ∀ w ∈ U, |z.1-w.1| < Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ n j S, volume {z ∈ U | ∃ u, visit T i z n j u ∧ sectionLine T j u ∈ S}
      ≤ ENNReal.ofReal C * volume S := by
  obtain ⟨C,hC,hb⟩ := chartExpansion h i hk hs
  refine ⟨C,hC,?_⟩
  intro n j S
  rcases U.eq_empty_or_nonempty with e|⟨o,ho⟩
  · simp [e]
  let W := {p : XY | |p.1-o.1| < Real.pi}
  have hm : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  have hw' : ∀ p ∈ W, ∀ q ∈ W, |p.1-q.1| < 2*Real.pi := by
    intro p hp q hq
    have hp' := abs_lt.mp (show |p.1-o.1| < Real.pi from hp)
    have hq' := abs_lt.mp (show |q.1-o.1| < Real.pi from hq)
    rw [abs_lt]
    constructor <;> linarith
  refine le_trans (hb _ (fun _ hz => hu hz.1)) ?_
  apply mul_le_mul_right
  refine le_trans (measure_mono ?_) (visitBound h D i j n hm.measurableSet hw' S)
  rintro p ⟨z,⟨hz,hv⟩,rfl⟩
  exact ⟨hw z hz o ho,z,⟨hs (hu hz),hv⟩,rfl⟩

theorem graphBand (f : ℝ → ℝ) (hf : Measurable f) (S : Set ℝ) (r : ℝ) :
    volume {p : XY | p.1 ∈ S ∧ |p.2-f p.1| ≤ r} ≤ volume S * ENNReal.ofReal (2*r) := by
  have hg : MeasurePreserving (fun p : XY => (p.1,p.2-f p.1)) volume volume := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun x b => b-f x) ?_ ?_
    · exact measurable_snd.sub (hf.comp measurable_fst)
    · filter_upwards with x
      simp only [sub_eq_add_neg]
      exact (measurePreserving_add_right volume (-(f x))).map_eq
  have he := hg.measure_preimage_le (S ×ˢ Metric.closedBall (0 : ℝ) r)
  rw [show volume (S ×ˢ Metric.closedBall (0 : ℝ) r) =
      volume S * volume (Metric.closedBall (0 : ℝ) r) from Measure.prod_prod _ _,
    Real.volume_closedBall] at he
  refine (measure_mono ?_).trans he
  intro p hp
  exact ⟨hp.1,by simpa [Metric.mem_closedBall,Real.dist_eq] using hp.2⟩

theorem noFlatTail {T : Table} (h : Valid T) {p v q u : Plane}
    {w l : List (Fin T.k)} {j : Fin T.n}
    (ha : arrive T q u (w.map Sum.inl ++ [Sum.inr j]) p v) :
    ¬ray T (l.map Sum.inl) p v := by
  intro hr
  induction w generalizing p v l with
  | nil =>
    simp only [List.map_nil,List.nil_append,arrive] at ha
    obtain ⟨t,ht,hc,hh,_⟩ := ha
    cases l with
    | nil => exact hr t ht _ (hitSolid hh)
    | cons k l =>
      simp only [List.map_cons,ray] at hr
      obtain ⟨s,hs,hc',hh',_⟩ := hr
      cases (firstHitEq h ht hc hh hs hc' hh').2
  | cons i w ih =>
    simp only [List.map_cons,List.cons_append,arrive] at ha
    obtain ⟨t,ht,hc,hh,ha⟩ := ha
    cases l with
    | nil => exact hr t ht _ (hitSolid hh)
    | cons k l =>
      simp only [List.map_cons,ray] at hr
      obtain ⟨s,hs,hc',hh',hr⟩ := hr
      obtain ⟨rfl,e⟩ := firstHitEq h ht hc hh hs hc' hh'
      cases e
      exact ih ha hr

theorem stepParallel {T : Table} (h : Valid T) {i j : Fin T.n} {w : List (Fin T.k)}
    {p : XY} {r : ℝ} (hr : 0 ≤ r) (hp : p ∈ stepSet T i j w)
    (hm : margin T i (fromLine (T.rad i) p) r) :
    ∀ b, |b-p.2| ≤ r → (p.1,b) ∈ stepSet T i j w := by
  obtain ⟨l,k,hm⟩ := hm
  have hc := hp.1
  rw [offsetFrom h i hc] at hm
  have hw := hp.2
  rw [block] at hw
  obtain ⟨u,_,ha⟩ := hw
  have hv := (hm p.2 (by rwa [sub_self,abs_zero])).2
  cases k with
  | none =>
    rw [block] at hv
    exact (noFlatTail h ha hv).elim
  | some k =>
    rw [block] at hv
    obtain ⟨v,_,hb⟩ := hv
    obtain ⟨e,e',_⟩ := firstArrivalEq h ha hb
    subst k
    subst l
    exact hm

theorem heightMargin {a b r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (h : ∀ s, |s-b| ≤ r → |s| < a) : a*r ≤ height a b^2 := by
  have hb := h b (by rwa [sub_self,abs_zero])
  have h₁ := abs_lt.mp (h (b+r) (by rw [add_sub_cancel_left,abs_of_nonneg hr]))
  have h₂ := abs_lt.mp (h (b-r) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hr]))
  have e : |b| ≤ a-r := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₃ : r ≤ a := by linarith [abs_nonneg b]
  have h₄ := sq_le_sq₀ (abs_nonneg b) (sub_nonneg.mpr h₃)
  have h₅ := h₄.mpr e
  rw [sq_abs] at h₅
  nlinarith only [h₅,mul_le_mul_of_nonneg_right h₃ hr,heightSquare ha hb]

theorem parallelCover {T : Table} {i j : Fin T.n} {w : List (Fin T.k)}
    {p : XY} {r : ℝ} {d : ℝ} (D : Atlas T d)
    (hb : ∀ b, |b-p.2| ≤ r → (p.1,b) ∈ stepSet T i j w) :
    ∀ s, |s-(hop T i j w p).2| ≤ r → |s| < T.rad j := by
  intro s hs
  let b := p.2 + parity w*(s-(hop T i j w p).2)
  have he : |b-p.2| ≤ r := by
    unfold b
    rw [add_sub_cancel_left,abs_mul]
    rcases parityCases w with h|h <;> simpa [h] using hs
  have hc : |(hop T i j w (p.1,b)).2| < T.rad j := (D.move _ _ _ _ (hb b he)).1
  have ht : (hop T i j w (p.1,b)).2 = s := by
    unfold b hop turnLine legMap
    dsimp only
    rcases parityCases w with h|h <;> rw [h] <;> ring
  rwa [ht] at hc

theorem Course.visits {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    (C : Course T) {n : ℕ} {z : XY} (hz : z ∈ strip)
    (hp : sectionLine T (C.disk 0) z ∈ C.active n) (m : ℕ) (hm : m ≤ n) :
    visit T (C.disk 0) z m (C.disk m)
      (fromLine (T.rad (C.disk m)) (C.follow m (sectionLine T (C.disk 0) z))) := by
  induction m with
  | zero =>
    rw [visit,Course.follow,fromSection h _ hz]
    exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [visit]
    refine ⟨_,_,ih (by omega),?_⟩
    rw [← lineLaunch h _ (C.inside D hp m (by omega))]
    exact (D.move _ _ _ _ (hp.2 m hm)).2.2

theorem Course.marginBounds {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    (C : Course T) {n : ℕ} {z : XY} {K ρ r : ℝ} (hz : z ∈ strip)
    (hp : sectionLine T (C.disk 0) z ∈ C.active n)
    (hs : stable T (C.disk 0) z K ρ r) (hk : 0 ≤ K) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (m : ℕ) (hm : m < n) :
    let p := sectionLine T (C.disk 0) z
    let a := K*r*ρ^m
    (∀ b, |b-(C.follow m p).2| ≤ a →
      ((C.follow m p).1,b) ∈ stepSet T (C.disk m) (C.disk (m+1)) (C.word m)) ∧
    T.rad (C.disk m)*a ≤ C.H p m^2 ∧ T.rad (C.disk (m+1))*a ≤ C.H p (m+1)^2 := by
  have hv := C.visits h D hz hp m hm.le
  have ha : 0 ≤ K*r*ρ^m := by positivity
  have hb := stepParallel h ha (hp.2 m hm) (hs m _ _ hv)
  refine ⟨hb,heightMargin (h.positive _) ha (fun b he => (hb b he).1),?_⟩
  exact heightMargin (h.positive _) ha (parallelCover D hb)

structure Growth (n : ℕ) (h L w t : ℕ → ℝ) : Prop where
  height : ∀ i, i ≤ n → 0 < h i
  length : ∀ i, i < n → 0 ≤ L i
  width : w 0 = 1
  angle : t 0 = 2 / h 0
  travel : ∀ i, i < n → w (i+1) = w i + L i * t i
  turn : ∀ i, i < n → t (i+1) = t i + (2 / h (i+1)) * w (i+1)

theorem Growth.nonnegative {n : ℕ} {h L w t : ℕ → ℝ}
    (g : Growth n h L w t) {i : ℕ} (hi : i ≤ n) : 0 ≤ w i ∧ 0 ≤ t i := by
  induction i with
  | zero =>
    rw [g.width,g.angle]
    exact ⟨zero_le_one,div_nonneg (by norm_num) (g.height 0 hi).le⟩
  | succ i ih =>
    obtain ⟨hw,ht⟩ := ih (by omega)
    have hw' : 0 ≤ w (i+1) := by
      rw [g.travel i hi]
      exact add_nonneg hw (mul_nonneg (g.length i hi) ht)
    refine ⟨hw',?_⟩
    rw [g.turn i hi]
    exact add_nonneg ht (mul_nonneg (div_nonneg (by norm_num) (g.height _ hi).le) hw')

theorem heightFactor {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : 0 ≤ c)
    (h : u^2 - v^2 ≤ c * v^2) : 2/v ≤ Real.exp c * (2/u) := by
  have he := Real.one_le_exp hc
  have h₁ : c + 1 ≤ Real.exp c ^ 2 := by
    nlinarith [Real.add_one_le_exp c]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg v)
  have h₃ : u ≤ Real.exp c * v := by
    rw [← sq_le_sq₀ hu.le (by positivity),mul_pow]
    linarith
  rw [← mul_div_assoc,div_le_div_iff₀ hv hu]
  linarith

theorem sizeFactor {u v c : ℝ} (hu : 0 ≤ u) (h : v-u ≤ c*u) :
    v ≤ Real.exp c * u := by
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp c) hu]

def magnify (A B ρ : ℝ) (i : ℕ) : ℝ :=
  Real.exp ((A+B)*(1-ρ^i)/(1-ρ))

theorem magnifyStep (A B ρ : ℝ) (hr : ρ < 1) (i : ℕ) :
    magnify A B ρ (i+1) = magnify A B ρ i * Real.exp (A*ρ^i) * Real.exp (B*ρ^i) := by
  unfold magnify
  rw [← Real.exp_add,← Real.exp_add,pow_succ]
  congr 1
  have h := (sub_pos.mpr hr).ne'
  field_simp
  ring

theorem scaledProduct {x y x' y' a b : ℝ} (hx : 0 ≤ x) (hy' : 0 ≤ y')
    (ha : 0 ≤ a) (h : x' ≤ a*x) (k : y' ≤ b*y) : x'*y' ≤ b*a*(x*y) := by
  calc
    _ ≤ a*x*(b*y) := mul_le_mul h k hy' (mul_nonneg ha hx)
    _ = _ := by ring

theorem distortion {n : ℕ} {h L w t h' L' w' t' : ℕ → ℝ} {A B ρ : ℝ}
    (g : Growth n h L w t) (g' : Growth n h' L' w' t')
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (hh : ∀ i, i ≤ n → h i ^ 2 - h' i ^ 2 ≤ A * ρ^i * h' i ^ 2)
    (hl : ∀ i, i < n → L' i - L i ≤ B * ρ^i * L i) :
    t' n ≤ Real.exp ((A+B)/(1-ρ)) * t n := by
  let M := magnify A B ρ
  let V := fun i : ℕ => M i * Real.exp (A*ρ^i)
  have hm (i : ℕ) : 0 < M i := Real.exp_pos _
  have hmv (i : ℕ) : M i ≤ V i :=
    le_mul_of_one_le_right (hm i).le (Real.one_le_exp (by positivity))
  have hv (i : ℕ) : V i ≤ M (i+1) := by
    rw [show M (i+1) = V i * Real.exp (B*ρ^i) from magnifyStep A B ρ hr' i]
    exact le_mul_of_one_le_right ((hm i).le.trans (hmv i)) (Real.one_le_exp (by positivity))
  have hk (i : ℕ) (hi : i ≤ n) : 2/h' i ≤ Real.exp (A*ρ^i) * (2/h i) :=
    heightFactor (g.height i hi) (g'.height i hi) (by positivity) (hh i hi)
  have est (i : ℕ) (hi : i ≤ n) : w' i ≤ M i * w i ∧ t' i ≤ V i * t i := by
    induction i with
    | zero =>
      have he : M 0 = 1 := by simp [M,magnify]
      rw [g.width,g'.width,g.angle,g'.angle]
      unfold V
      rw [he,one_mul,one_mul]
      exact ⟨le_rfl,hk 0 hi⟩
    | succ i ih =>
      have hi' : i ≤ n := by omega
      obtain ⟨hw,ht⟩ := ih hi'
      obtain ⟨hw₀,ht₀⟩ := g.nonnegative hi'
      have hw' : w' (i+1) ≤ M (i+1) * w (i+1) := by
        rw [g.travel i hi,g'.travel i hi,mul_add]
        refine add_le_add (hw.trans (mul_le_mul_of_nonneg_right
          ((hmv i).trans (hv i)) hw₀)) ?_
        rw [show M (i+1) = V i * Real.exp (B*ρ^i) from magnifyStep A B ρ hr' i]
        exact scaledProduct (g.length i hi) (g'.nonnegative hi').2 (Real.exp_pos _).le
          (sizeFactor (g.length i hi) (hl i hi)) ht
      refine ⟨hw',?_⟩
      rw [g.turn i hi,g'.turn i hi,mul_add]
      refine add_le_add (ht.trans (mul_le_mul_of_nonneg_right
        ((hv i).trans (hmv (i+1))) ht₀)) ?_
      exact scaledProduct (div_nonneg (by norm_num) (g.height _ hi).le)
        (g'.nonnegative hi).1 (Real.exp_pos _).le (hk _ hi) hw'
  refine (est n le_rfl).2.trans (mul_le_mul_of_nonneg_right
    ((hv n).trans ?_) (g.nonnegative le_rfl).2)
  apply Real.exp_monotone
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hr').le
  nlinarith only [mul_nonneg (add_nonneg ha hb) (pow_nonneg hr (n+1))]

theorem Transport.normalize {n : ℕ} {h L w t : ℕ → ℝ} (g : Transport n h L w t)
    (hh : ∀ i, i ≤ n → 0 < h i) (hl : ∀ i, i < n → 0 ≤ L i)
    (hw : w 0 = h 0/2) (ht : t 0 = 1) :
    Growth n h L (fun m => 2/h 0*w m) (fun m => 2/h 0*t m) := by
  have hp := hh 0 (Nat.zero_le _)
  refine ⟨hh,hl,?_,?_,?_,?_⟩
  · rw [hw]
    field_simp
  · rw [ht,mul_one]
  · intro i hi
    rw [g.travel i hi]
    ring
  · intro i hi
    rw [g.turn i hi]
    ring

theorem Growth.strict {n : ℕ} {h L w t : ℕ → ℝ} (g : Growth n h L w t)
    (m : ℕ) (hm : m ≤ n) : 0 < t m := by
  induction m with
  | zero => rw [g.angle]; exact div_pos (by norm_num) (g.height _ hm)
  | succ m ih =>
    rw [g.turn m hm]
    exact add_pos_of_pos_of_nonneg (ih (by omega))
      (mul_nonneg (div_nonneg (by norm_num) (g.height _ hm).le) (g.nonnegative hm).1)

theorem Course.endGrowth {T : Table} (h : Valid T) {d : ℝ} (hd : 0 < d) (D : Atlas T d)
    (C : Course T) {n : ℕ} {z : XY} (hz : z ∈ strip)
    (hp : sectionLine T (C.disk 0) z ∈ C.active n) :
    let p := sectionLine T (C.disk 0) z
    ∃ w t, Growth n (C.H p) (C.L p) w t ∧ 0 < t n ∧
      HasStrictDerivAt (fun x => (C.follow n (sectionLine T (C.disk 0) (x,z.2))).1)
        (C.sign n * (C.H p 0/2*t n)) z.1 := by
  let p := sectionLine T (C.disk 0) z
  let f := fun x => sectionLine T (C.disk 0) (x,z.2)
  have hv : Variation (T.rad (C.disk 0)) f z.1 (C.H p 0/2) 1 := by
    have he := variationChart h (i := C.disk 0) (f := fun x => (x,z.2))
      (r := z.1) hz (hasStrictDerivAt_id _) (hasStrictDerivAt_const _ _)
    rw [add_zero,mul_one] at he
    exact he
  obtain ⟨w,t,hw,ht,hg,hv'⟩ := C.transport D (f := f) (r := z.1) hp hv
  have hh (m : ℕ) (hm : m ≤ n) : 0 < C.H p m := (C.high h D hp m hm).1
  have hl (m : ℕ) (hm : m < n) : 0 ≤ C.L p m := hd.le.trans (C.far D hp m hm)
  have hu := hg.normalize hh hl hw ht
  refine ⟨_,_,hu,hu.strict n le_rfl,?_⟩
  have h₀ := hh 0 (Nat.zero_le _)
  have he : C.H p 0/2 * (2/C.H p 0*t n) = t n := by field_simp
  change HasStrictDerivAt _ (C.sign n * (C.H p 0/2 * (2/C.H p 0*t n))) z.1
  rw [he]
  exact (hv' n le_rfl).1

theorem offsetSpeed {s u v h R d z : ℝ} (hs : |s| = 1)
    (hu : 0 ≤ u) (hh : 0 < h) (hr : h ≤ R)
    (hw : u ≤ R*z^2) (ht : |v| ≤ (R/d)*z^2) :
    |s*u-h*(s*v)| ≤ R*(1+R/d)*z^2 := by
  calc
    _ ≤ |s*u| + |h*(s*v)| := by simpa using abs_sub_le (s*u) 0 (h*(s*v))
    _ = u + h*|v| := by rw [abs_mul,abs_mul,abs_mul,hs,one_mul,one_mul,
      abs_of_nonneg hu,abs_of_pos hh]
    _ ≤ R*z^2+R*(R/d*z^2) :=
      add_le_add hw (mul_le_mul hr ht (abs_nonneg _) (hh.le.trans hr))
    _ = _ := by ring

theorem Course.graphSlope {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (C : Course T) {n : ℕ} {f : ℝ → ℝ} {r x : ℝ} (hf : HasStrictDerivAt f x r)
    (hz : (f r,r) ∈ strip) (hp : sectionLine T (C.disk 0) (f r,r) ∈ C.active n)
    (ht : HasDerivAt (fun y => (C.follow n (sectionLine T (C.disk 0) (f y,y))).1) 0 r) :
    -q ≤ x ∧ x ≤ 0 ∧ ∀ m, m ≤ n → ∃ b,
      HasStrictDerivAt (fun y => (C.follow m (sectionLine T (C.disk 0) (f y,y))).2) b r ∧
      |b| ≤ R*(1+R/d)*(ρ^m)^2 := by
  let g := fun y => sectionLine T (C.disk 0) (f y,y)
  have hv := variationChart h (i := C.disk 0) (f := fun y => (f y,y))
    (r := r) hz hf (hasStrictDerivAt_id _)
  obtain ⟨w,t,hw,ht₀,hg,hv'⟩ := C.transport D (f := g) (r := r) hp hv
  have hh (m : ℕ) (hm : m ≤ n) : 0 < C.H (g r) m ∧ C.H (g r) m ≤ R :=
    ⟨(C.high h D hp m hm).1,(C.high h D hp m hm).2.trans (H.radii _).2⟩
  have hn : t n = 0 := by
    have he := (hv' n le_rfl).1.hasDerivAt.unique ht
    apply (mul_eq_zero.mp he).resolve_left
    intro hn
    simpa [hn] using C.signAbs n
  have hw' : w 0 = C.H (g r) 0*(t 0+1)/2 := by rw [ht₀]; exact hw
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one H.large
  obtain ⟨hx,hx',hb⟩ := parallelEstimate H.gap hR H.ratio H.slope hh
    (C.far D hp) hg hw' hn
  rw [ht₀] at hx hx'
  refine ⟨hx,hx',?_⟩
  intro m hm
  obtain ⟨hw₁,hw₂,ht',_⟩ := hb m hm
  exact ⟨_,(hv' m hm).2,offsetSpeed (C.signAbs m) hw₁ (hh m hm).1 (hh m hm).2 hw₂ ht'⟩

def Course.domain {T : Table} (C : Course T) (n : ℕ) : Set XY :=
  strip ∩ sectionLine T (C.disk 0) ⁻¹' C.active n

def Course.coords {T : Table} (C : Course T) (n : ℕ) (z : XY) : XY :=
  ((C.follow n (sectionLine T (C.disk 0) z)).1,z.2)

def LocalCoords (F : XY → XY) (W : Set XY) : Prop :=
  ∀ z ∈ W, ∃ e : OpenPartialHomeomorph XY XY, z ∈ e.source ∧ e.source ⊆ W ∧
    (e : XY → XY) = F ∧ ContDiffAt ℝ 1 e.symm (F z)

structure LevelArc (F : XY → XY) (W : Set XY) (c : ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop where
  opened : IsOpen I
  interval : Convex ℝ I
  smooth : ∀ y ∈ I, ContDiffAt ℝ 1 f y
  inside : ∀ y ∈ I, (f y,y) ∈ W
  level : ∀ y ∈ I, F (f y,y) = (c,y)

def LevelArcThrough (F : XY → XY) (W : Set XY) (z : XY) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  LevelArc F W (F z).1 I f ∧ z.2 ∈ I ∧ f z.2 = z.1

theorem triangularDet {F : XY → XY} {z : XY} {a : ℝ}
    (hd : DifferentiableAt ℝ F z) (hy : ∀ p, (F p).2 = p.2)
    (hx : HasDerivAt (fun x => (F (x,z.2)).1) a z.1) :
    (fderiv ℝ F z).det = a := by
  let L := fderiv ℝ F z
  have h₁ : HasDerivAt (fun x => F (x,z.2)) (L (1,0)) z.1 :=
    hd.hasFDerivAt.comp_hasDerivAt z.1 (f := fun x => (x,z.2))
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have h₂ : HasDerivAt (fun y => F (z.1,y)) (L (0,1)) z.2 :=
    hd.hasFDerivAt.comp_hasDerivAt z.2 (f := fun y => (z.1,y))
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have e₁ : L (1,0) = (a,0) := by
    apply h₁.unique
    convert! hx.prodMk (hasDerivAt_const z.1 z.2) using 1
    ext x <;> simp [hy]
  have e₂ : (L (0,1)).2 = 1 := by
    let k := fun y => (F (z.1,y)).1
    have hk : DifferentiableAt ℝ k z.2 := h₂.differentiableAt.fst
    have he : L (0,1) = (deriv k z.2,1) := by
      apply h₂.unique
      convert! hk.hasDerivAt.prodMk (hasDerivAt_id' z.2) using 1
      ext t <;> simp [k,hy]
    rw [he]
  change L.toLinearMap.det = a
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,Module.Basis.finTwoProd_zero,Module.Basis.finTwoProd_one]
  change (L (1,0)).1*(L (0,1)).2-(L (0,1)).1*(L (1,0)).2 = a
  simp [e₁,e₂]

theorem hopSmooth {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    {i j : Fin T.n} {w : List (Fin T.k)} {p : XY} (hp : p ∈ stepSet T i j w) :
    ContDiffAt ℝ 1 (hop T i j w) p := by
  have hw : wordAngle T w = fun t => wordAngle T w 0 + parity w*t := by
    funext t
    simpa using wordShift T w 0 t
  have hl : ContDiffAt ℝ 1 (legMap T i j w) p := by
    unfold legMap
    rw [hw]
    simp only [vecWedge]
    fun_prop
  have hb : |(legMap T i j w p).2| < T.rad j := (D.move _ _ _ _ hp).1
  have hr := divRadius (h.positive j) hb
  have he : ContDiffAt ℝ 1 (fun x => Real.arcsin ((legMap T i j w x).2/T.rad j)) p :=
    ContDiffAt.comp (f := fun x => (legMap T i j w x).2/T.rad j) (g := Real.arcsin) p
      (Real.contDiffAt_arcsin hr.1.ne' hr.2.ne) (hl.snd.div_const _)
  exact ((hl.fst.sub contDiffAt_const).sub (contDiffAt_const.mul he)).prodMk hl.snd

theorem Course.smooth {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    (C : Course T) {n : ℕ} {p : XY} (hp : p ∈ C.active n) :
    ContDiffAt ℝ 1 (C.follow n) p := by
  induction n with
  | zero => exact contDiffAt_id
  | succ n ih =>
    exact (hopSmooth h D (hp.2 n (Nat.lt_succ_self n))).comp p
      (ih ⟨hp.1,fun m hm => hp.2 m (by omega)⟩)

theorem Course.domainOpen {T : Table} {d : ℝ} (D : Atlas T d) (C : Course T) (n : ℕ) :
    IsOpen (C.domain n) := by
  have hc : Continuous (sectionLine T (C.disk 0)) := by unfold sectionLine offset; fun_prop
  exact stripOpen.inter ((C.activeOpen D n).preimage hc)

theorem Course.jacobian {T : Table} (h : Valid T) {d : ℝ} (hd : 0 < d) (D : Atlas T d)
    (C : Course T) {n : ℕ} {z : XY} (hz : z ∈ C.domain n) :
    let p := sectionLine T (C.disk 0) z
    ContDiffAt ℝ 1 (C.coords n) z ∧
    ∃ w t, Growth n (C.H p) (C.L p) w t ∧ 0 < t n ∧
      |(fderiv ℝ (C.coords n) z).det| = C.H p 0/2*t n := by
  have hl : ContDiffAt ℝ 1 (sectionLine T (C.disk 0)) z := by unfold sectionLine offset; fun_prop
  have hc : ContDiffAt ℝ 1 (C.coords n) z :=
    ((C.smooth h D (p := sectionLine T (C.disk 0) z) (n := n) hz.2).comp z hl).fst.prodMk
      contDiffAt_snd
  obtain ⟨w,t,hg,ht,he⟩ := C.endGrowth h hd D hz.1 hz.2
  refine ⟨hc,w,t,hg,ht,?_⟩
  rw [triangularDet hc.differentiableAt_one (fun _ => rfl) he.hasDerivAt,
    abs_mul,C.signAbs,one_mul,abs_of_pos (mul_pos (half_pos (hg.height 0 (Nat.zero_le _))) ht)]

theorem makeCoords {F : XY → XY} {W : Set XY} (hw : IsOpen W)
    (hf : ∀ z ∈ W, ContDiffAt ℝ 1 F z ∧ (fderiv ℝ F z).det ≠ 0) :
    LocalCoords F W := by
  intro z hz
  obtain ⟨hc,hd⟩ := hf z hz
  let L := (fderiv ℝ F z).toLinearMap
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hd
  let g := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have hg : HasFDerivAt F (g : XY →L[ℝ] XY) z := by
    have he : (g : XY →L[ℝ] XY) = fderiv ℝ F z := by
      apply ContinuousLinearMap.ext
      intro x
      exact LinearMap.equivOfIsUnitDet_apply hu x
    rw [he]
    exact hc.differentiableAt_one.hasFDerivAt
  let e := hc.toOpenPartialHomeomorph F hg one_ne_zero
  exact ⟨e.restrOpen W hw,⟨hc.mem_toOpenPartialHomeomorph_source hg one_ne_zero,hz⟩,
    Set.inter_subset_right,rfl,hc.to_localInverse hg one_ne_zero⟩

theorem Course.localCoords {T : Table} (h : Valid T) {d : ℝ} (hd : 0 < d) (D : Atlas T d)
    (C : Course T) (n : ℕ) : LocalCoords (C.coords n) (C.domain n) := by
  apply makeCoords (C.domainOpen D n)
  intro z hz
  obtain ⟨hc,w,t,hg,ht,he⟩ := C.jacobian h hd D hz
  refine ⟨hc,abs_pos.mp ?_⟩
  rw [he]
  exact mul_pos (half_pos (hg.height 0 (Nat.zero_le _))) ht

theorem LocalCoords.localArc {F : XY → XY} {W : Set XY} (hc : LocalCoords F W)
    (hv : ∀ z, (F z).2 = z.2) {z : XY} (hz : z ∈ W) :
    ∃ I f, LevelArcThrough F W z I f := by
  obtain ⟨e,he,hs,rfl,hd⟩ := hc z hz
  let p := fun y : ℝ => ((e z).1,y)
  have hp : p z.2 = e z := Prod.ext rfl (hv z).symm
  have ht : ∀ᶠ y in 𝓝 z.2, p y ∈ e.target ∧ ContDiffAt ℝ 1 e.symm (p y) := by
    have hl : Tendsto p (𝓝 z.2) (𝓝 (e z)) := by
      rw [← hp]
      exact (show Continuous p by unfold p; fun_prop).continuousAt.tendsto
    exact hl.eventually (Filter.Eventually.and (e.open_target.mem_nhds (e.map_source he))
      (hd.eventually (by simp)))
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp ht
  let f := fun y => (e.symm (p y)).1
  have hg (y : ℝ) (hy : y ∈ Metric.ball z.2 r) : (f y,y) = e.symm (p y) := by
    refine Prod.ext rfl ?_
    rw [← hv (e.symm (p y)),e.right_inv (hb y hy).1]
  refine ⟨Metric.ball z.2 r,f,⟨Metric.isOpen_ball,convex_ball _ _,?_,?_,?_⟩,
    Metric.mem_ball_self hr,?_⟩
  · intro y hy
    have h : ContDiffAt ℝ 1 p y := contDiffAt_const.prodMk contDiffAt_id
    exact ((hb y hy).2.comp y h).fst
  · intro y hy
    rw [hg y hy]
    exact hs (e.map_target (hb y hy).1)
  · intro y hy
    rw [hg y hy,e.right_inv (hb y hy).1]
  · unfold f
    rw [hp,e.left_inv he]

theorem LocalCoords.same {F : XY → XY} {W : Set XY} (hc : LocalCoords F W)
    {I : Set ℝ} (ho : IsOpen I) (hi : IsPreconnected I)
    {p q : ℝ → XY} (hp : ∀ x ∈ I, ContinuousAt p x) (hq : ∀ x ∈ I, ContinuousAt q x)
    (hw : ∀ x ∈ I, p x ∈ W) (he : ∀ x ∈ I, F (p x) = F (q x))
    {x : ℝ} (hx : x ∈ I) (hx' : p x = q x) : Set.EqOn p q I := by
  let V := {y ∈ I | p y = q y}
  have hu : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,hy'⟩
    obtain ⟨e,hm,_,rfl,_⟩ := hc _ (hw y hy)
    have hm' : q y ∈ e.source := hy' ▸ hm
    filter_upwards [ho.mem_nhds hy,(hp y hy).preimage_mem_nhds (e.open_source.mem_nhds hm),
      (hq y hy).preimage_mem_nhds (e.open_source.mem_nhds hm')] with t ht h₁ h₂
    exact ⟨ht,e.injOn h₁ h₂ (he _ ht)⟩
  have hs : I ⊆ V := by
    apply hi.subset_of_closure_inter_subset hu ⟨x,hx,hx,hx'⟩
    rintro y ⟨hy,hy'⟩
    refine ⟨hy',?_⟩
    by_contra hn
    have hn' := ((hp y hy').sub (hq y hy')).eventually_ne (sub_ne_zero.mpr hn)
    obtain ⟨u,hu',_,he'⟩ := mem_closure_iff_nhds.mp hy _ hn'
    exact hu' (sub_eq_zero.mpr he')
  exact fun _ ht => (hs ht).2

theorem LevelArc.agree {F : XY → XY} {W : Set XY} (hc : LocalCoords F W)
    {I J : Set ℝ} {f g : ℝ → ℝ} {c : ℝ} (hf : LevelArc F W c I f)
    (hg : LevelArc F W c J g) {y : ℝ} (hy : y ∈ I) (hy' : y ∈ J)
    (he : f y = g y) : Set.EqOn f g (I ∩ J) := by
  have H := hc.same (hf.opened.inter hg.opened) (hf.interval.inter hg.interval).isPreconnected
    (p := fun t => (f t,t)) (q := fun t => (g t,t))
    (fun t ht => (hf.smooth t ht.1).continuousAt.prodMk continuousAt_id)
    (fun t ht => (hg.smooth t ht.2).continuousAt.prodMk continuousAt_id)
    (fun t ht => hf.inside t ht.1) (fun t ht => (hf.level t ht.1).trans (hg.level t ht.2).symm)
    (x := y) ⟨hy,hy'⟩ (Prod.ext he rfl)
  exact fun _ ht => congrArg Prod.fst (H ht)

theorem LevelArc.glue {F : XY → XY} {W : Set XY} (hc : LocalCoords F W)
    {I J : Set ℝ} {f g : ℝ → ℝ} {c : ℝ} (hf : LevelArc F W c I f)
    (hg : LevelArc F W c J g) {y : ℝ} (hy : y ∈ I) (hy' : y ∈ J)
    (he : f y = g y) :
    ∃ u, LevelArc F W c (I ∪ J) u ∧ Set.EqOn u f I := by
  classical
  let u := fun t => if t ∈ I then f t else g t
  have hf' : Set.EqOn u f I := fun t ht => if_pos ht
  have hg' : Set.EqOn u g J := by
    intro t ht
    by_cases hx : t ∈ I
    · exact (hf' hx).trans (hf.agree hc hg hy hy' he ⟨hx,ht⟩)
    exact if_neg hx
  refine ⟨u,⟨hf.opened.union hg.opened,Real.convex_iff_isPreconnected.mpr
    (hf.interval.isPreconnected.union y hy hy' hg.interval.isPreconnected),?_,?_,?_⟩,hf'⟩
  · rintro t (ht|ht)
    · exact (hf.smooth t ht).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hf.opened.mem_nhds ht) fun _ h => hf' h)
    exact (hg.smooth t ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hg.opened.mem_nhds ht) fun _ h => hg' h)
  · rintro t (ht|ht)
    · rw [hf' ht]; exact hf.inside t ht
    rw [hg' ht]; exact hg.inside t ht
  · rintro t (ht|ht)
    · rw [hf' ht]; exact hf.level t ht
    rw [hg' ht]; exact hg.level t ht

theorem LevelArc.extendAt {F : XY → XY} {W : Set XY} (hc : LocalCoords F W)
    (hv : ∀ z, (F z).2 = z.2) {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hf : LevelArc F W c I f)
    {w : XY} (hw : w ∈ closure ((fun y => (f y,y)) '' I)) (hw' : w ∈ W) :
    ∃ J g, I ⊆ J ∧ w.2 ∈ J ∧ LevelArc F W c J g ∧ Set.EqOn g f I := by
  obtain ⟨e,he,_,rfl,_⟩ := hc w hw'
  obtain ⟨J,g,hg,hj,hg'⟩ := hc.localArc hv hw'
  have hq : (e w).1 = c := by
    by_contra hn
    obtain ⟨v,hv',y,hy,rfl⟩ := mem_closure_iff_nhds.mp hw _
      ((e.continuousAt he).fst.eventually_ne hn)
    exact hv' (congrArg Prod.fst (hf.level y hy))
  rw [hq] at hg
  have hx : ∀ᶠ v : XY in 𝓝 w, v ∈ e.source ∧ v.2 ∈ J ∧ (g v.2,v.2) ∈ e.source := by
    have ht : (g w.2,w.2) ∈ e.source := by rwa [hg']
    have ht' : ContinuousAt (fun v : XY => (g v.2,v.2)) w :=
      ((hg.smooth _ hj).continuousAt.comp continuousAt_snd).prodMk continuousAt_snd
    exact (Filter.Eventually.and (e.open_source.mem_nhds he)
      (Filter.Eventually.and (continuousAt_snd.preimage_mem_nhds (hg.opened.mem_nhds hj))
        (ht'.preimage_mem_nhds (e.open_source.mem_nhds ht))))
  obtain ⟨v,⟨ha,hb,hd⟩,y,hy,rfl⟩ := mem_closure_iff_nhds.mp hw _ hx
  have he' := e.injOn ha hd ((hf.level _ hy).trans (hg.level y hb).symm)
  obtain ⟨u,hu,hu'⟩ := hf.glue hc hg hy hb (congrArg Prod.fst he')
  exact ⟨I ∪ J,u,Set.subset_union_left,Or.inr hj,hu,hu'⟩

theorem maximalLevel {F : XY → XY} {W : Set XY} (hc : LocalCoords F W)
    (hv : ∀ z, (F z).2 = z.2) {z : XY} (hz : z ∈ W) :
    ∃ I f, LevelArcThrough F W z I f ∧
      ∀ w ∈ closure ((fun y => (f y,y)) '' I), w ∈ W → w.2 ∈ I := by
  classical
  let A := {J : Set ℝ | ∃ g, LevelArcThrough F W z J g}
  let I := ⋃₀ A
  have hi : z.2 ∈ I := by
    obtain ⟨J,g,hg⟩ := hc.localArc hv hz
    exact ⟨J,⟨g,hg⟩,hg.2.1⟩
  have hx (y : ℝ) (hy : y ∈ I) : ∃ g J, LevelArcThrough F W z J g ∧ y ∈ J := by
    obtain ⟨J,⟨g,hg⟩,hy'⟩ := hy
    exact ⟨g,J,hg,hy'⟩
  choose! u J hu hJ using hx
  let f := fun y => u y y
  have hg (y : ℝ) (hy : y ∈ I) : Set.EqOn f (u y) (J y) := by
    intro t ht
    have ht' : t ∈ I := ⟨J y,⟨u y,hu y hy⟩,ht⟩
    obtain ⟨g₁,x₁,e₁⟩ := hu t ht'
    obtain ⟨g₂,x₂,e₂⟩ := hu y hy
    exact g₁.agree hc g₂ x₁ x₂ (e₁.trans e₂.symm) ⟨hJ t ht',ht⟩
  have hf : LevelArc F W (F z).1 I f := by
    constructor
    · exact isOpen_sUnion fun _ h => h.choose_spec.1.opened
    · exact Real.convex_iff_isPreconnected.mpr (isPreconnected_sUnion z.2 A
        (fun _ h => h.choose_spec.2.1) (fun _ h => h.choose_spec.1.interval.isPreconnected))
    · intro y hy
      have ha := (hu y hy).1
      exact (ha.smooth y (hJ y hy)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (ha.opened.mem_nhds (hJ y hy)) fun _ h => hg y hy h)
    · exact fun y hy => (hu y hy).1.inside y (hJ y hy)
    · exact fun y hy => (hu y hy).1.level y (hJ y hy)
  have he : f z.2 = z.1 := (hu z.2 hi).2.2
  refine ⟨I,f,⟨hf,hi,he⟩,?_⟩
  intro w hw hw'
  obtain ⟨L,g,hL,hL',hl,hl'⟩ := hf.extendAt hc hv hw hw'
  exact ⟨L,⟨g,hl,hL hi,(hl' hi).trans he⟩,hL'⟩

theorem arcMean {I : Set ℝ} {f : ℝ → ℝ} {A : ℝ} (hi : Convex ℝ I)
    (hf : ∀ t ∈ I, ∃ v, HasStrictDerivAt f v t ∧ |v| ≤ A)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : |f x-f y| ≤ A*|x-y| := by
  have hd : ∀ t ∈ I, DifferentiableAt ℝ f t := fun t ht =>
    (hf t ht).choose_spec.1.hasDerivAt.differentiableAt
  have hb : ∀ t ∈ I, ‖deriv f t‖ ≤ A := by
    intro t ht
    obtain ⟨v,hv,hb⟩ := hf t ht
    rwa [hv.hasDerivAt.deriv,Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using hi.norm_image_sub_le_of_norm_deriv_le hd hb hy hx

theorem Course.arcBounds {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (C : Course T) {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (g : LevelArc (C.coords n) (C.domain n) c I f) (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) :
    |f x-f y| ≤ q*|x-y| ∧ ∀ m, m ≤ n →
    let b := fun s => (C.follow m (sectionLine T (C.disk 0) (f s,s))).2
    |b x-b y| ≤ R*(1+R/d)*(ρ^m)^2*|x-y| := by
  have hv (s : ℝ) (hs : s ∈ I) := (g.smooth s hs).hasStrictDerivAt one_ne_zero
  have he (s : ℝ) (hs : s ∈ I) : HasDerivAt
      (fun y => (C.follow n (sectionLine T (C.disk 0) (f y,y))).1) 0 s := by
    apply (hasDerivAt_const _ c).congr_of_eventuallyEq
    filter_upwards [g.opened.mem_nhds hs] with t ht
    exact congrArg Prod.fst (g.level t ht)
  have hg (s : ℝ) (hs : s ∈ I) :=
    C.graphSlope h H D (hv s hs) (g.inside s hs).1 (g.inside s hs).2 (he s hs)
  constructor
  · refine arcMean g.interval (fun t ht => ⟨_,hv t ht,?_⟩) hx hy
    rw [abs_of_nonpos (hg t ht).2.1]
    exact neg_le.mp (hg t ht).1
  intro m hm
  exact arcMean g.interval (fun t ht => (hg t ht).2.2 m hm) hx hy

def Course.Continues {T : Table} (C : Course T) (n : ℕ) (z : XY) (r : ℝ) : Prop :=
  ∀ I f, LevelArcThrough (C.coords n) (C.domain n) z I f →
    ∀ w ∈ closure ((fun y => (f y,y)) '' I), |w.2-z.2| ≤ r → w ∈ C.domain n

theorem Course.fullArc {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (C : Course T) {n : ℕ} {z : XY} {r : ℝ}
    (hz : z ∈ C.domain n) (hc : C.Continues n z r) :
    ∃ I f, LevelArcThrough (C.coords n) (C.domain n) z I f ∧
      Metric.closedBall z.2 r ⊆ I ∧ graphOn q r z f := by
  obtain ⟨I,f,hg,hm⟩ := maximalLevel (C.localCoords h H.gap D n) (fun _ => rfl) hz
  have hq : 0 ≤ q := by
    have hd := H.gap
    have hR := zero_lt_one.trans_le H.large
    rw [H.slope]
    positivity
  have hl : LipschitzOnWith ⟨q,hq⟩ f I := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    exact (C.arcBounds h H D hg.1 x y hx hy).1
  obtain ⟨u,hu,heu⟩ := hl.extend_real
  have hi : Metric.closedBall z.2 r ⊆ I := by
    rcases lt_or_ge r 0 with hr|hr
    · exact fun _ ht => ((dist_nonneg.trans (Metric.mem_closedBall.mp ht)).not_gt hr).elim
    refine (convex_closedBall z.2 r).isPreconnected.subset_of_closure_inter_subset
      hg.1.opened ⟨z.2,Metric.mem_closedBall_self hr,hg.2.1⟩ ?_
    rintro y ⟨hy,hy'⟩
    have hp : Continuous (fun s => (u s,s)) := hu.continuous.prodMk continuous_id
    have hw : (u y,y) ∈ closure ((fun t => (f t,t)) '' I) := by
      refine closure_mono (s := (fun s => (u s,s)) '' I) ?_
        (image_closure_subset_closure_image hp ⟨y,hy,rfl⟩)
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,Prod.ext (heu hx) rfl⟩
    exact hm _ hw (hc I f hg _ hw (by simpa only [Metric.mem_closedBall,Real.dist_eq] using hy'))
  refine ⟨I,f,hg,hi,hg.2.2,?_⟩
  intro x y hx hy
  exact (C.arcBounds h H D hg.1 x y
    (hi (by rwa [Metric.mem_closedBall,Real.dist_eq]))
    (hi (by rwa [Metric.mem_closedBall,Real.dist_eq]))).1

theorem afterArrival {T : Table} (h : Valid T) {p v q u : Plane} {w l : List (Wall T)}
    (ha : arrive T q u w p v) (he : ray T l p v) :
    ∃ l', ray T l' q u ∧ w.length + l'.length = l.length := by
  induction w generalizing p v l with
  | nil =>
    rw [arrive] at ha
    rw [← ha.1,← ha.2]
    exact ⟨l,he,by simp⟩
  | cons j w ih =>
    rw [arrive] at ha
    obtain ⟨t,ht,hc,hh,ha⟩ := ha
    cases l with
    | nil => exact (he t ht _ (hitSolid hh)).elim
    | cons k l =>
      rw [ray] at he
      obtain ⟨s,hs,hc',hh',he⟩ := he
      obtain ⟨rfl,rfl⟩ := firstHitEq h ht hc hh hs hc' hh'
      obtain ⟨l',he',hl⟩ := ih ha he
      refine ⟨l',he',?_⟩
      simp only [List.length_cons]
      omega

theorem visitLength {T : Table} (h : Valid T) {i j : Fin T.n} {z u : XY}
    {l : List (Wall T)} {n : ℕ} (he : ray T l (contact T i z) (vec z.1))
    (hv : visit T i z n j u) :
    ∃ l', ray T l' (contact T j u) (vec u.1) ∧ n + l'.length ≤ l.length := by
  induction n generalizing j u with
  | zero =>
    rw [visit] at hv
    obtain ⟨rfl,rfl⟩ := hv
    exact ⟨l,he,by simp⟩
  | succ n ih =>
    rw [visit] at hv
    obtain ⟨k,v,hv,_,w,ha⟩ := hv
    obtain ⟨l',hr,hl⟩ := ih hv
    obtain ⟨l'',hr',hl'⟩ := afterArrival h ha hr
    simp only [List.length_append,List.length_cons,List.length_nil] at hl'
    exact ⟨l'',hr',by omega⟩

theorem Course.progress {T : Table} (C : Course T) {n : ℕ} {p : XY}
    (hp : p ∈ C.active n) {w : List (Fin T.k)} {j : Fin T.n}
    (hb : C.follow n p ∈ stepSet T (C.disk n) j w) :
    ∃ B : Course T, B.disk 0 = C.disk 0 ∧ p ∈ B.active (n+1) := by
  let B : Course T :=
    ⟨fun m => if m ≤ n then C.disk m else j, fun m => if m < n then C.word m else w⟩
  have hd (m : ℕ) (hm : m ≤ n) : B.disk m = C.disk m := if_pos hm
  have hw (m : ℕ) (hm : m < n) : B.word m = C.word m := if_pos hm
  have he (m : ℕ) (hm : m ≤ n) : B.follow m p = C.follow m p := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Course.follow,Course.follow,ih (by omega),hd m (by omega),hd (m+1) hm,hw m hm]
  refine ⟨B,hd 0 (Nat.zero_le _),?_,?_⟩
  · rw [hd 0 (Nat.zero_le _)]
    exact hp.1
  intro m hm
  rw [he m (by omega),hd m (by omega)]
  rcases (Nat.le_of_lt_succ hm).eq_or_lt with rfl | hlt
  · simpa [B] using hb
  rw [hd (m+1) hlt,hw m hlt]
  exact hp.2 m hlt

def flatFinish (T : Table) (i : Fin T.n) (p : XY) (a : ℝ) : Prop :=
  ∃ w, ∀ b : ℝ, |b-p.2| ≤ a → block T i p.1 b w none

theorem finiteCourse {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    {i : Fin T.n} {z : XY} {K ρ r : ℝ} (hz : z ∈ strip)
    (hs : stable T i z K ρ r) (hk : 0 ≤ K) (hp : 0 ≤ ρ) (hr : 0 ≤ r) (N : ℕ) :
    ∃ C : Course T, C.disk 0 = i ∧ ∃ n, z ∈ C.domain n ∧
      (n = N ∨ flatFinish T (C.disk n) (C.follow n (sectionLine T i z)) (K*r*ρ^n)) := by
  induction N with
  | zero =>
    exact ⟨⟨fun _ => i,fun _ => []⟩,rfl,0,⟨hz,(D.chart i).1 hz,by simp⟩,Or.inl rfl⟩
  | succ N ih =>
    obtain ⟨C,rfl,n,hn,hf⟩ := ih
    rcases hf with e|hf
    · subst N
      let p := sectionLine T (C.disk 0) z
      have hc := C.inside D (p := p) (n := n) hn.2 n le_rfl
      obtain ⟨w,j,hw⟩ := hs n _ _ (C.visits h D hz hn.2 n le_rfl)
      rw [offsetFrom h _ hc] at hw
      cases j with
      | none => exact ⟨C,rfl,n,hn,Or.inr ⟨w,fun b hb => (hw b hb).2⟩⟩
      | some j =>
        have ht := hw (C.follow n p).2 (by rw [sub_self,abs_zero]; positivity)
        obtain ⟨B,hB,hB'⟩ := C.progress (p := p) (n := n) hn.2 (j := j) (w := w) ht
        refine ⟨B,hB,n+1,⟨hz,?_⟩,Or.inl rfl⟩
        change sectionLine T (B.disk 0) z ∈ B.active (n+1)
        rwa [hB]
    exact ⟨C,rfl,n,hn,Or.inr hf⟩

theorem visitEscape {T : Table} {i j : Fin T.n} {z u : XY} {n : ℕ}
    (hv : visit T i z n j u) (he : exitFrom T (contact T j u) (vec u.1)) :
    exitFrom T (contact T i z) (vec z.1) := by
  induction n generalizing j u with
  | zero =>
    rw [visit] at hv
    obtain ⟨rfl,rfl⟩ := hv
    exact he
  | succ n ih =>
    rw [visit] at hv
    obtain ⟨k,v,hv,_,w,ha⟩ := hv
    exact ih hv (attachRay ha he)

theorem Bounds.constants {T : Table} {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q) :
    0 < ρ ∧ ρ ≤ 1 ∧ 0 < K ∧ R*(1+R/d) ≤ K := by
  have hd := H.gap
  have ha := H.small
  have hR := zero_lt_one.trans_le H.large
  have hs : 1 ≤ Real.sqrt (1+2*d/R) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  rw [H.ratio,H.scale]
  refine ⟨by positivity,(div_le_iff₀ (zero_lt_one.trans_le hs)).mpr (by simpa using hs),
    by positivity,mul_le_mul_of_nonneg_right ?_ (by positivity)⟩
  linarith [div_nonneg (sq_nonneg R) ha.le]

theorem Bounds.offsetCost {T : Table} {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q)
    (n : ℕ) {x r : ℝ} (hx : 0 ≤ x) (hr : x ≤ r) :
    R*(1+R/d)*(ρ^n)^2*x ≤ K*r*ρ^n := by
  obtain ⟨hp,hp',hk,hk'⟩ := H.constants
  have ha := pow_le_one₀ hp.le hp' (n := n)
  calc
    _ ≤ K*(ρ^n)*r := mul_le_mul
      (mul_le_mul hk' (by rw [sq]; exact mul_le_of_le_one_right (by positivity) ha)
        (sq_nonneg _) hk.le) hr hx (by positivity)
    _ = _ := by ring

theorem Course.terminalEscape {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q r : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (C : Course T) (hi : C.disk 0 = i) {n : ℕ} {z : XY} (_hr : 0 ≤ r)
    (hz : z ∈ C.domain n) (hc : C.Continues n z r)
    (ht : flatFinish T (C.disk n) (C.follow n (sectionLine T i z)) (K*r*ρ^n)) :
    ∃ f, graphOn q r z f ∧ lineGraph r z f ⊆ escape T i := by
  subst i
  obtain ⟨I,f,hg,hb,hf⟩ := C.fullArc h H D hz hc
  refine ⟨f,hf,?_⟩
  rintro ⟨x,y⟩ ⟨hy,hx⟩
  change x = f y at hx
  subst x
  have hI : y ∈ I := hb (by rw [Metric.mem_closedBall,Real.dist_eq]; exact hy)
  have hw := hg.1.inside y hI
  let p := sectionLine T (C.disk 0) (f y,y)
  let v := sectionLine T (C.disk 0) z
  have he : (C.follow n p).1 = (C.follow n v).1 := by
    have hf' := congrArg Prod.fst (hg.1.level y hI)
    exact hf'
  have hs := (C.arcBounds h H D hg.1 y z.2 hI hg.2.1).2 n le_rfl
  dsimp only at hs
  rw [hg.2.2] at hs
  have hs' : |(C.follow n p).2 - (C.follow n v).2| ≤ K*r*ρ^n :=
    hs.trans (H.offsetCost n (abs_nonneg _) hy)
  obtain ⟨w,ht⟩ := ht
  have ha := ht _ hs'
  rw [block,← he,lineLaunch h _ (C.inside D (n := n) (p := p) hw.2 n le_rfl)] at ha
  exact ⟨hw.1,visitEscape (C.visits h D hw.1 hw.2 n le_rfl) ⟨w.map Sum.inl,ha⟩⟩

def Course.atLine {T : Table} (C : Course T) (z : XY) (m : ℕ) : XY :=
  C.follow m (sectionLine T (C.disk 0) z)

def Course.nearby {T : Table} (C : Course T) (n : ℕ) (z w : XY) (M ρ r : ℝ) : Prop :=
  z ∈ C.domain n ∧ w ∈ C.domain n ∧ ∀ m, m ≤ n →
    |(C.atLine w m).2 - (C.atLine z m).2| ≤ M*r*(ρ^m)^2

def drift (R d r : ℝ) : ℝ := Real.sqrt (2*R*(R*(1+R/d))*r)

def slideFactor (R d ρ : ℝ) : ℝ := 2 * Real.exp ((1+4*drift R d 1/d)/(1-ρ))

theorem rightTriangleChange {x y u v R M : ℝ} (he : x^2+u^2 = y^2+v^2)
    (hu : |u| ≤ R) (hv : |v| ≤ R) (hb : |u-v| ≤ M) :
    |x^2-y^2| ≤ 2*R*M := by
  rw [show x^2-y^2 = v^2-u^2 by linarith,sq_sub_sq,abs_mul,abs_sub_comm v u]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hb (abs_nonneg _)
    (by linarith [abs_nonneg u])

theorem absFromSquares {x y E : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ E)
    (hb : |x^2-y^2| ≤ E^2) : |x-y| ≤ E := by
  rw [← sq_le_sq₀ (abs_nonneg _) he,sq_abs]
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  rcases le_total x y with h|h
  · nlinarith only [hl,mul_le_mul_of_nonneg_left h hx]
  nlinarith only [hu,mul_le_mul_of_nonneg_left h hy]

theorem Bounds.driftSq {T : Table} {i : Fin T.n} {U : Set XY}
    {a d R K ρ q r : ℝ} (H : Bounds T i U a d R K ρ q) (hr : 0 ≤ r) :
    drift R d r ^ 2 = 2*R*(R*(1+R/d))*r := by
  have hd := H.gap
  have hR := zero_lt_one.trans_le H.large
  exact Real.sq_sqrt (by positivity)

theorem Course.nearbyArc {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q r : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (C : Course T) {n : ℕ} {z w : XY} {I : Set ℝ} {f : ℝ → ℝ}
    (g : LevelArcThrough (C.coords n) (C.domain n) z I f)
    (hw : w.2 ∈ I) (he : w.1 = f w.2) (hr : |w.2-z.2| ≤ r) :
    C.nearby n z w (R*(1+R/d)) ρ r := by
  have hz : z ∈ C.domain n := by
    have e := g.1.inside _ g.2.1
    rwa [g.2.2] at e
  have hw' : w ∈ C.domain n := by
    have e := g.1.inside _ hw
    rwa [← he] at e
  refine ⟨hz,hw',?_⟩
  intro m hm
  have hb := (C.arcBounds h H D g.1 _ _ hw g.2.1).2 m hm
  dsimp only at hb
  rw [← he,g.2.2] at hb
  have hd := H.gap
  have hR := zero_lt_one.trans_le H.large
  refine hb.trans ?_
  rw [mul_right_comm _ r]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

theorem Course.highChange {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q r : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (C : Course T) {n : ℕ} {z w : XY} (hr : 0 ≤ r)
    (hw : C.nearby n z w (R*(1+R/d)) ρ r) (m : ℕ) (hm : m ≤ n) :
    let x := C.H (sectionLine T (C.disk 0) w) m
    let y := C.H (sectionLine T (C.disk 0) z) m
    |x^2-y^2| ≤ 2*R*(R*(1+R/d))*r*(ρ^m)^2 ∧ |x-y| ≤ drift R d r*ρ^m := by
  let x := C.H (sectionLine T (C.disk 0) w) m
  let y := C.H (sectionLine T (C.disk 0) z) m
  have hu : |(C.atLine w m).2| < T.rad (C.disk m) := C.inside D hw.2.1.2 m hm
  have hv : |(C.atLine z m).2| < T.rad (C.disk m) := C.inside D hw.1.2 m hm
  have hb : |x^2-y^2| ≤ 2*R*(R*(1+R/d))*r*(ρ^m)^2 := by
    rw [show 2*R*(R*(1+R/d))*r*(ρ^m)^2 = 2*R*(R*(1+R/d)*r*(ρ^m)^2) by ring]
    exact rightTriangleChange ((heightSquare (h.positive _) hu).trans
      (heightSquare (h.positive _) hv).symm) (hu.le.trans (H.radii _).2)
      (hv.le.trans (H.radii _).2) (hw.2.2 m hm)
  have hp := H.constants.1
  refine ⟨hb,absFromSquares (heightPos (h.positive _) hu).le
    (heightPos (h.positive _) hv).le (by unfold drift; positivity) ?_⟩
  rw [mul_pow,H.driftSq hr]
  exact hb

def Course.axial {T : Table} (C : Course T) (z : XY) (m : ℕ) : ℝ :=
  let p := sectionLine T (C.disk 0) z
  C.L p m + C.H p m + C.H p (m+1)

def Course.side {T : Table} (C : Course T) (z : XY) (m : ℕ) : ℝ :=
  (C.atLine z (m+1)).2 - parity (C.word m) * (C.atLine z m).2

theorem Course.triangle {T : Table} (C : Course T) (z : XY) (m : ℕ) :
    (C.axial z m)^2 + (C.side z m)^2 =
      ‖legOrigin T (C.disk m) (C.disk (m+1)) (C.word m)‖^2 := by
  let p := C.atLine z m
  let t := wordAngle T (C.word m) p.1
  let o := legOrigin T (C.disk m) (C.disk (m+1)) (C.word m)
  have hx : C.axial z m = -⟪vec t,o⟫_ℝ := by
    let v := sectionLine T (C.disk 0) z
    change -⟪vec t,o⟫_ℝ - C.H v m - C.H v (m+1) + C.H v m + C.H v (m+1) = _
    ring
  have hy : C.side z m = wedge (vec t) o := add_sub_cancel_left _ _
  rw [hx,hy,neg_sq]
  exact lineComponents t o

theorem Course.triangleBounds {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (C : Course T) {n : ℕ} {z : XY} (hz : z ∈ C.domain n) (m : ℕ) (hm : m < n) :
    0 ≤ C.axial z m ∧ |C.side z m| ≤ 2*R := by
  have hu (k : ℕ) (hk : k ≤ n) : |(C.atLine z k).2| ≤ R :=
    (show |(C.atLine z k).2| < T.rad (C.disk k) from C.inside D hz.2 k hk).le.trans
      (H.radii _).2
  refine ⟨add_nonneg (add_nonneg (H.gap.le.trans (C.far D hz.2 m hm))
    (C.high h D hz.2 m hm.le).1.le) (C.high h D hz.2 (m+1) hm).1.le,?_⟩
  unfold Course.side
  rcases parityCases (C.word m) with e|e <;> rw [e] <;>
    simp only [one_mul,neg_one_mul,sub_neg_eq_add] <;> rw [abs_le] <;>
    constructor <;> linarith [abs_le.mp (hu m hm.le),abs_le.mp (hu (m+1) hm)]

theorem Course.sideChange {T : Table} (C : Course T) {n : ℕ} {z w : XY} {M ρ r : ℝ}
    (hp : 0 < ρ) (hp' : ρ ≤ 1) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hw : C.nearby n z w M ρ r) (m : ℕ) (hm : m < n) :
    |C.side w m - C.side z m| ≤ 2*(M*r*(ρ^m)^2) := by
  have he : M*r*(ρ^(m+1))^2 ≤ M*r*(ρ^m)^2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_succ ρ m,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hp.le hp')
  have hu := abs_le.mp (hw.2.2 m hm.le)
  have hv := abs_le.mp ((hw.2.2 (m+1) hm).trans he)
  unfold Course.side
  rcases parityCases (C.word m) with e|e <;> rw [e,abs_le] <;> constructor <;> linarith

theorem Course.travelBound {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q r : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (C : Course T) {n : ℕ} {z w : XY} (hr : 0 ≤ r)
    (hw : C.nearby n z w (R*(1+R/d)) ρ r) (m : ℕ) (hm : m < n) :
    |C.L (sectionLine T (C.disk 0) w) m - C.L (sectionLine T (C.disk 0) z) m| ≤
      4*drift R d r*ρ^m := by
  have hd := H.gap
  have hR := zero_lt_one.trans_le H.large
  obtain ⟨hp,hp',_⟩ := H.constants
  have he : 0 ≤ drift R d r := Real.sqrt_nonneg _
  obtain ⟨h₁,h₂⟩ := C.triangleBounds h H D hw.1 m hm
  obtain ⟨h₃,h₄⟩ := C.triangleBounds h H D hw.2.1 m hm
  have ht := rightTriangleChange ((C.triangle w m).trans (C.triangle z m).symm) h₄ h₂
    (C.sideChange hp hp' (by positivity) hr hw m hm)
  have hx : |C.axial w m-C.axial z m| ≤ 2*drift R d r*ρ^m := by
    refine absFromSquares h₃ h₁ (by positivity) (ht.trans ?_)
    rw [mul_pow,mul_pow,H.driftSq hr]
    exact le_of_eq (by ring)
  have hu := (C.highChange h H D hr hw m hm.le).2
  have hv := (C.highChange h H D hr hw (m+1) hm).2
  have ha : drift R d r*ρ^(m+1) ≤ drift R d r*ρ^m := by
    rw [pow_succ,← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hp'
  unfold Course.axial at hx
  rw [abs_le] at hx hu hv ⊢
  constructor <;> linarith only [hx,hu,hv,ha]

theorem Bounds.ratioStrict {T : Table} {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q) : ρ < 1 := by
  have hd := H.gap
  have hR := zero_lt_one.trans_le H.large
  rw [H.ratio,div_lt_iff₀ (by positivity),one_mul]
  exact Real.lt_sqrt_of_sq_lt (by rw [one_pow]; exact lt_add_of_pos_right _ (by positivity))

theorem Bounds.largeK {T : Table} {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q) : 4*R*(R*(1+R/d)) ≤ a*K := by
  have ha := H.small
  have hd := H.gap
  have hR := zero_lt_one.trans_le H.large
  rw [H.scale,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  field_simp
  nlinarith [mul_pos ha hR]

theorem relativeHeight {x y u a K M r : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hr : 0 ≤ r)
    (hk : 2*M ≤ a*K) (hy : a*(K*r*u) ≤ y^2) (he : |x^2-y^2| ≤ M*r*u^2) :
    y^2-x^2 ≤ 1*u*x^2 ∧ x^2 ≤ 2*y^2 := by
  have h₁ : 2*(M*r*u^2) ≤ u*y^2 := by
    calc
      _ = 2*M*(r*u^2) := by ring
      _ ≤ a*K*(r*u^2) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = u*(a*(K*r*u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hy hu
  have h₂ := mul_le_of_le_one_left (sq_nonneg y) hu'
  obtain ⟨hl,hg⟩ := abs_le.mp he
  have hx : y^2 ≤ 2*x^2 := by linarith
  constructor
  · rw [one_mul]
    linarith [mul_le_mul_of_nonneg_left hx hu]
  linarith

theorem Course.relativeHigh {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q r : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (C : Course T) {n : ℕ} {z w : XY} (hr : 0 ≤ r)
    (hs : stable T (C.disk 0) z K ρ r) (hw : C.nearby n z w (R*(1+R/d)) ρ r)
    (m : ℕ) (hm : m ≤ n) :
    let x := C.H (sectionLine T (C.disk 0) w) m
    let y := C.H (sectionLine T (C.disk 0) z) m
    y^2-x^2 ≤ 1*ρ^m*x^2 ∧ x^2 ≤ 2*y^2 := by
  obtain ⟨hp,hp',hk,_⟩ := H.constants
  have hv := C.visits h D hw.1.1 hw.1.2 m hm
  obtain ⟨l,j,hl⟩ := hs m _ _ hv
  rw [offsetFrom h _ (C.inside D hw.1.2 m hm)] at hl
  have he := heightMargin (h.positive (C.disk m)) (r := K*r*ρ^m)
    (by positivity) (fun b hb => (hl b hb).1)
  exact relativeHeight (pow_nonneg hp.le _) (pow_le_one₀ hp.le hp') hr
    (by linarith only [H.largeK]) ((mul_le_mul_of_nonneg_right (H.radii _).1
      (by positivity)).trans he) (C.highChange h H D hr hw m hm).1

theorem relativeLength {R d r u x y : ℝ} (hR : 0 < R) (hd : 0 < d) (hu : 0 ≤ u)
    (hr : r ≤ 1) (hx : d ≤ x) (he : |y-x| ≤ 4*drift R d r*u) :
    y-x ≤ 4*drift R d 1/d*u*x := by
  have hh : drift R d r ≤ drift R d 1 :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr (by positivity))
  calc
    _ ≤ _ := (le_abs_self _).trans he
    _ ≤ 4*drift R d 1*u := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by norm_num)) hu
    _ = 4*drift R d 1/d*u*d := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by unfold drift; positivity)

theorem Course.volumeRatio {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q r : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (C : Course T) {n : ℕ} {z w : XY} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : stable T (C.disk 0) z K ρ r) (hw : C.nearby n z w (R*(1+R/d)) ρ r) :
    |(fderiv ℝ (C.coords n) w).det| ≤ slideFactor R d ρ * |(fderiv ℝ (C.coords n) z).det| := by
  obtain ⟨_,u,t,hg,ht,hj⟩ := C.jacobian h H.gap D hw.1
  obtain ⟨_,u',t',hg',ht',hj'⟩ := C.jacobian h H.gap D hw.2.1
  have hd := H.gap
  have hR := zero_lt_one.trans_le H.large
  have hp := H.constants.1
  have hx := C.relativeHigh h H D hr hs hw
  have he := distortion (A := 1) (B := 4*drift R d 1/d) hg hg' zero_le_one
    (by unfold drift; positivity) hp.le H.ratioStrict (fun m hm => (hx m hm).1)
    (fun m hm => relativeLength hR hd (by positivity) hr' (C.far D hw.1.2 m hm)
      (C.travelBound h H D hr hw m hm))
  have hy : C.H (sectionLine T (C.disk 0) w) 0 / 2 ≤
      2*(C.H (sectionLine T (C.disk 0) z) 0 / 2) := by
    have h₁ := (hx 0 (Nat.zero_le n)).2
    have h₂ := hg.height 0 (Nat.zero_le n)
    nlinarith only [h₁,h₂,sq_nonneg (C.H (sectionLine T (C.disk 0) z) 0)]
  rw [hj,hj',slideFactor]
  exact (mul_le_mul hy he ht'.le (mul_nonneg (by norm_num)
    (half_pos (hg.height 0 (Nat.zero_le _))).le)).trans (le_of_eq (by ring))

def guide (T : Table) (j : Fin T.n) (w : List (Fin T.k)) (x : ℝ) (Q : Plane)
    (s b : ℝ) : Prop :=
  ∃ p q u, arrive T q u (w.map Sum.inl ++ [Sum.inr j]) p (vec x) ∧
    Q = p+s • vec x ∧ q = wordImage T w Q + b • vec (wordAngle T w x)

def guided (T : Table) (j : Fin T.n) (w : List (Fin T.k)) (x y : ℝ) (P : Plane)
    (L : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) L, ∃ s b, guide T j w x (P+t • vec y) s b ∧
    (t = 0 → s = 0) ∧ (0 < t → 0 < s) ∧ (t = L → b = 0) ∧ (t < L → 0 < b)

def slitDelta (T : Table) (k : Fin T.k) (x : ℝ) (Q : Plane) : ℝ :=
  wedge (Q-T.a k) (T.b k-T.a k) / wedge (vec x) (T.b k-T.a k)

def reflectSpot (T : Table) (k : Fin T.k) (Q : Plane) : Plane :=
  flipOrigin (T.a k) (T.b k-T.a k) Q

def reflectAngle (T : Table) (k : Fin T.k) (x : ℝ) : ℝ :=
  2*slant (T.b k-T.a k)-x

theorem reflectRay {T : Table} (h : Valid T) (k : Fin T.k) (p : Plane) (x t : ℝ) :
    reflectSpot T k (p+t • vec x) = reflectSpot T k p + t • vec (reflectAngle T k x) := by
  have hd := sub_ne_zero.mpr (h.length k).symm
  unfold reflectSpot reflectAngle
  rw [← flipLine,flipVec hd (slantEq hd)]

theorem reflectVel {T : Table} (h : Valid T) (k : Fin T.k) (p : Plane) (x : ℝ) :
    (wall T (.inl k)).reflect p (vec x) = vec (reflectAngle T k x) := by
  have hd := sub_ne_zero.mpr (h.length k).symm
  exact flipVec hd (slantEq hd) x

theorem timeUnique {p : Plane} {x a b : ℝ}
    (he : p+a • vec x = p+b • vec x) : a = b := by
  have ht := congrArg (fun z => ⟪vec x,z⟫_ℝ) he
  simpa only [flightRadial,vecNorm,one_pow,mul_one,add_right_inj] using ht

theorem guide.positive {T : Table} (h : Valid T) {j : Fin T.n} {w : List (Fin T.k)}
    {x s b : ℝ} {Q : Plane} (hg : guide T j w x Q s b) : 0 < s+b := by
  obtain ⟨p,q,u,ha,rfl,hq⟩ := hg
  obtain ⟨L,hL,_,he,_⟩ := unrollLeg h (d := 0) ha (fun _ _ ht _ => ht.le)
  rw [wordRay h,add_assoc,← add_smul] at hq
  rwa [timeUnique (hq.symm.trans he)]

theorem guide.clearAt {T : Table} {j : Fin T.n} {x s b : ℝ} {Q : Plane}
    (hg : guide T j [] x Q s b) (hs : 0 < s) (hb : 0 < b) : clear T Q := by
  obtain ⟨p,q,u,ha,rfl,hq⟩ := hg
  simp only [List.map_nil,List.nil_append,arrive] at ha
  obtain ⟨l,_,hc,_,he,_⟩ := ha
  rw [wordImage,wordAngle,add_assoc,← add_smul] at hq
  exact hc s hs (by rw [timeUnique (he.trans hq)]; linarith)

theorem slitDeltaEq {T : Table} (h : Valid T) {k : Fin T.k} {p : Plane} {x t : ℝ}
    (hh : hit T (.inl k) (p+t • vec x) (vec x)) (s : ℝ) :
    slitDelta T k x (p+s • vec x) = s-t := by
  have hd := sub_ne_zero.mpr (h.length k).symm
  have hn : wedge (vec x) (T.b k-T.a k) ≠ 0 := fun e => hh.2 ((wedgeZero hd).mp e)
  have hp : p+t • vec x ∈ openSegment ℝ (T.a k) (T.b k) := hh.1
  rw [openSegment_eq_image' ℝ] at hp
  obtain ⟨r,_,hr⟩ := hp
  have he := (div_eq_iff hn).mp (slitParameters hn hr).1
  rw [slitDelta,div_eq_iff hn]
  simp only [wedge,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at he ⊢
  linear_combination -he

theorem guide.advance {T : Table} (h : Valid T) {j : Fin T.n} {w : List (Fin T.k)}
    {k : Fin T.k} {x s b : ℝ} {Q : Plane} (hg : guide T j (k :: w) x Q s b) :
    let r := slitDelta T k x Q
    r < s ∧ (0 < s → r < 0 → clear T Q) ∧
    (r = 0 → Q ∈ openSegment ℝ (T.a k) (T.b k)) ∧
    guide T j w (reflectAngle T k x) (reflectSpot T k Q) r b := by
  obtain ⟨p,q,u,ha,rfl,hq⟩ := hg
  simp only [List.map_cons,List.cons_append,arrive] at ha
  obtain ⟨t,ht,hc,hh,ha⟩ := ha
  rw [reflectVel h] at ha
  dsimp only
  rw [slitDeltaEq h hh]
  refine ⟨by linarith,fun hs hr => hc s hs (by linarith),?_,_,_,_,ha,?_,hq⟩
  · intro e
    rw [sub_eq_zero.mp e]
    exact hh.1
  · have he : p+s • vec x = (p+t • vec x)+(s-t) • vec x := by
      rw [add_assoc,← add_smul,add_sub_cancel]
    rw [he,reflectRay h]
    exact congrArg (fun a => a+(s-t) • vec (reflectAngle T k x)) (flipFixed (h.length k) hh.1)

theorem slitCrossing {T : Table} {k : Fin T.k} {P : Plane} {x y L : ℝ}
    (hl : 0 < L) (h₀ : slitDelta T k x (P+(0:ℝ) • vec y) < 0)
    (h₁ : 0 < slitDelta T k x (P+L • vec y)) :
    ∃ t ∈ Set.Ioo (0 : ℝ) L, slitDelta T k x (P+t • vec y) = 0 ∧
      wedge (vec y) (T.b k-T.a k) ≠ 0 ∧ ∀ s : ℝ,
        (s < t → slitDelta T k x (P+s • vec y) < 0) ∧
        (t < s → 0 < slitDelta T k x (P+s • vec y)) := by
  let d := T.b k-T.a k
  let a := slitDelta T k x P
  let m := wedge (vec y) d / wedge (vec x) d
  have eq (s : ℝ) : slitDelta T k x (P+s • vec y) = a+s*m := by
    unfold a m d slitDelta
    simp only [wedge,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [eq,zero_mul,add_zero] at h₀
  rw [eq] at h₁
  have hm : 0 < m := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hl.le hn]
  let t := -a/m
  have he : a+t*m = 0 := by unfold t; rw [div_mul_cancel₀ _ hm.ne',add_neg_cancel]
  have ht : 0 < t := div_pos (neg_pos.mpr h₀) hm
  refine ⟨t,⟨ht,(div_lt_iff₀ hm).mpr (by linarith)⟩,(eq t).trans he,?_,?_⟩
  · intro hn
    change wedge (vec y) d = 0 at hn
    unfold m at hm
    rw [hn,zero_div] at hm
    exact lt_irrefl _ hm
  intro s
  rw [eq]
  exact ⟨fun hs => by linarith [mul_lt_mul_of_pos_right hs hm],
    fun hs => by linarith [mul_lt_mul_of_pos_right hs hm]⟩

theorem guided.cross {T : Table} (h : Valid T) {j : Fin T.n} {k : Fin T.k}
    {w : List (Fin T.k)} {x y L : ℝ} {P : Plane} (hl : 0 < L)
    (hg : guided T j (k :: w) x y P L) :
    ∃ t ∈ Set.Ioo (0 : ℝ) L,
      (∀ s : ℝ, 0 < s → s < t → clear T (P+s • vec y)) ∧
      hit T (.inl k) (P+t • vec y) (vec y) ∧
      guided T j w (reflectAngle T k x) (reflectAngle T k y) (P+t • vec y) (L-t) := by
  obtain ⟨_,_,h₀,he₀,_⟩ := hg 0 ⟨le_rfl,hl.le⟩
  obtain ⟨_,_,h₁,_,_,he₁,_⟩ := hg L ⟨hl.le,le_rfl⟩
  have hneg := (h₀.advance h).1.trans_eq (he₀ rfl)
  have hpos := (h₁.advance h).2.2.2.positive h
  rw [he₁ rfl,add_zero] at hpos
  obtain ⟨t,ht,he,hne,hs⟩ := slitCrossing hl hneg hpos
  obtain ⟨_,_,hₜ,_⟩ := hg t ⟨ht.1.le,ht.2.le⟩
  have hm := (hₜ.advance h).2.2.1 he
  have hd := sub_ne_zero.mpr (h.length k).symm
  refine ⟨t,ht,?_,⟨hm,fun hn => hne ((wedgeZero hd).mpr hn)⟩,?_⟩
  · intro s h₁ h₂
    obtain ⟨_,_,ha,_,ha',_⟩ := hg s ⟨h₁.le,(h₂.trans ht.2).le⟩
    exact (ha.advance h).2.1 (ha' h₁) ((hs s).1 h₂)
  intro s hss
  obtain ⟨a,b,ha,_,_,hb,hb'⟩ := hg (t+s) ⟨by linarith [ht.1,hss.1],by linarith [hss.2]⟩
  have hp : reflectSpot T k (P+(t+s) • vec y) =
      P+t • vec y+s • vec (reflectAngle T k y) := by
    rw [add_smul,← add_assoc,reflectRay h]
    exact congrArg (fun p => p+s • vec (reflectAngle T k y)) (flipFixed (h.length k) hm)
  have hv := (ha.advance h).2.2.2
  rw [hp] at hv
  refine ⟨_,b,hv,?_,fun h => (hs _).2 (by linarith),
    fun h => hb (by linarith),fun h => hb' (by linarith)⟩
  rintro rfl
  rwa [add_zero]

theorem guideTransfer {T : Table} (h : Valid T) {j : Fin T.n} {w : List (Fin T.k)}
    {x y L : ℝ} {P Q : Plane} (hl : 0 < L) (hg : guided T j w x y P L)
    (he : Q = wordImage T w (P+L • vec y))
    (hh : hit T (.inr j) Q (vec (wordAngle T w y))) :
    arrive T Q ((wall T (.inr j)).reflect Q (vec (wordAngle T w y)))
      (w.map Sum.inl ++ [Sum.inr j]) P (vec y) := by
  induction w generalizing x y L P with
  | nil =>
    simp only [List.map_nil,List.nil_append,arrive]
    change Q = P+L • vec y at he
    rw [he] at hh
    refine ⟨L,hl,?_,hh,he.symm,by rw [he]; rfl⟩
    intro t ht ht'
    obtain ⟨_,_,ha,_,hs,_,hb⟩ := hg t ⟨ht.le,ht'.le⟩
    exact ha.clearAt (hs ht) (hb ht')
  | cons k w ih =>
    obtain ⟨t,ht,hc,hj,ha⟩ := hg.cross h hl
    have he' : Q = wordImage T w (P+t • vec y+(L-t) • vec (reflectAngle T k y)) := by
      have hf : reflectSpot T k (P+t • vec y) = P+t • vec y := flipFixed (h.length k) hj.1
      change Q = wordImage T w (reflectSpot T k (P+L • vec y)) at he
      rw [show P+L • vec y = P+t • vec y+(L-t) • vec y by
        rw [add_assoc,← add_smul,add_sub_cancel],reflectRay h,hf] at he
      exact he
    simp only [List.map_cons,List.cons_append,arrive]
    refine ⟨t,ht.1,hc,hj,?_⟩
    rw [reflectVel h]
    exact ih (sub_pos.mpr ht.2) ha he' hh

theorem wordDelta (T : Table) (w : List (Fin T.k)) (x y : ℝ) :
    wordAngle T w x-wordAngle T w y = parity w*(x-y) := by
  have he := wordShift T w y (x-y)
  rw [add_sub_cancel] at he
  linarith

theorem wordCos (T : Table) (w : List (Fin T.k)) (x y : ℝ) :
    Real.cos (wordAngle T w x-wordAngle T w y) = Real.cos (x-y) := by
  rw [wordDelta]
  rcases parityCases w with he|he
  · rw [he,one_mul]
  rw [he,neg_one_mul,Real.cos_neg]

theorem wordTransverse {T : Table} (h : Valid T) (w : List (Fin T.k)) (x : ℝ) (p q : Plane) :
    wedge (vec (wordAngle T w x)) (wordImage T w p-wordImage T w q) =
      parity w * wedge (vec x) (p-q) := by
  by_cases he : p = q
  · subst p
    simp [wedge]
  let y := slant (p-q)
  have hs : p-q = ‖p-q‖ • vec y := slantEq (sub_ne_zero.mpr he)
  have hp : q+‖p-q‖ • vec y = p := by rw [← hs]; abel
  have ht := wordRay h w q y ‖p-q‖
  rw [hp] at ht
  conv_rhs => rw [hs,wedgeRadial]
  rw [ht,add_sub_cancel_left,wedgeRadial,wordDelta]
  rcases parityCases w with e|e
  · rw [e,one_mul,one_mul]
  rw [e,neg_one_mul,neg_one_mul,Real.sin_neg,mul_neg]

theorem wordBand {T : Table} (h : Valid T) (i j : Fin T.n) (w : List (Fin T.k))
    (x b : ℝ) (p : Plane) :
    |wedge (vec (wordAngle T w x)) (wordImage T w p-T.c j)-(legMap T i j w (x,b)).2| =
      |wedge (vec x) (p-T.c i)-b| := by
  have hw := wordTransverse h w x p (T.c i)
  have he : wedge (vec (wordAngle T w x)) (wordImage T w p-T.c j) =
      parity w * wedge (vec x) (p-T.c i) + wedge (vec (wordAngle T w x)) (legOrigin T i j w) := by
    rw [← hw]
    unfold legOrigin
    simp [wedge]
    ring
  rw [he]
  change |_ + _ - (parity w * b + _)| = _
  rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul]
  rcases parityCases w with e|e <;> simp [e]

theorem bandAffine {P v c : Plane} {x b L t r : ℝ} (_hl : 0 < L) (ht : t ∈ Set.Icc 0 L)
    (h₀ : |wedge (vec x) (P-c)-b| ≤ r) (h₁ : |wedge (vec x) (P+L • v-c)-b| ≤ r) :
    |wedge (vec x) (P+t • v-c)-b| ≤ r := by
  have he (s : ℝ) : wedge (vec x) (P+s • v-c) = wedge (vec x) (P-c) + s*wedge (vec x) v := by
    simp [wedge]
    ring
  rw [he] at h₁ ⊢
  rw [abs_le] at h₀ h₁ ⊢
  rcases le_total 0 (wedge (vec x) v) with e|e
  · constructor <;> linarith only [h₀,h₁,mul_nonneg ht.1 e,mul_le_mul_of_nonneg_right ht.2 e]
  constructor <;> linarith only [h₀,h₁,mul_nonpos_of_nonneg_of_nonpos ht.1 e,
    mul_le_mul_of_nonpos_right ht.2 e]

theorem sameTransverse {x : ℝ} {p q c : Plane}
    (he : wedge (vec x) (q-c) = wedge (vec x) (p-c)) :
    q = p + (⟪vec x,q-c⟫_ℝ-⟪vec x,p-c⟫_ℝ) • vec x := by
  apply sub_left_injective (b := c)
  dsimp only
  rw [add_sub_right_comm]
  apply lineExt (y := x)
  · rw [flightRadial,vecNorm]
    ring
  rwa [wedgeFlight]

theorem guideDistance {T : Table} {i : Fin T.n} {x y t : ℝ} {P Q : Plane}
    (hp : hit T (.inr i) P (-vec x)) (hq : hit T (.inr i) Q (-vec y))
    (hc : 0 < Real.cos (x-y)) (ha : 0 < ⟪vec x,Q-T.c i⟫_ℝ)
    (ht : 0 ≤ t) (he : wedge (vec x) (Q+t • vec y-T.c i) = wedge (vec x) (P-T.c i)) :
    ∃ s : ℝ, Q+t • vec y = P+s • vec x ∧ (t = 0 → s = 0) ∧ (0 < t → 0 < s) := by
  let p := ⟪vec x,P-T.c i⟫_ℝ
  let q := ⟪vec x,Q+t • vec y-T.c i⟫_ℝ
  have hp' : 0 < p := by
    have he' : ⟪-vec x,P-T.c i⟫_ℝ < 0 := hp.2
    rwa [inner_neg_left,neg_lt_zero] at he'
  have hq' : 0 < q := by
    unfold q
    rw [add_sub_right_comm,inner_add_right,real_inner_smul_right,vecInner]
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg ht hc.le)
  have hP : ‖P-T.c i‖ = T.rad i := by rw [← dist_eq_norm]; exact hp.1
  have hs : p^2 + wedge (vec x) (P-T.c i)^2 = T.rad i ^ 2 :=
    (lineComponents x _).trans (congrArg (fun u : ℝ => u^2) hP)
  have hn : q^2 + wedge (vec x) (P-T.c i)^2 = ‖Q+t • vec y-T.c i‖^2 := by
    rw [← he]
    exact lineComponents _ _
  refine ⟨q-p,sameTransverse he,?_,?_⟩
  · intro h
    have hh : ‖Q+t • vec y-T.c i‖ = T.rad i := by
      rw [h,zero_smul,add_zero,← dist_eq_norm]
      exact hq.1
    rw [hh] at hn
    exact sub_eq_zero.mpr ((sq_eq_sq₀ hq'.le hp'.le).mp (by linarith only [hs,hn]))
  intro h
  have ht' := hitMiss hq h
  rw [neg_neg] at ht'
  have hm : T.rad i < ‖Q+t • vec y-T.c i‖ := by
    rw [← dist_eq_norm]
    exact lt_of_not_ge (fun he => ht' (Metric.mem_closedBall.mpr he))
  have hl := pow_lt_pow_left₀ hm ((norm_nonneg _).trans hP.le) (show (2:ℕ) ≠ 0 by decide)
  apply sub_pos.mpr
  exact (sq_lt_sq₀ hp'.le hq'.le).mp (by linarith only [hs,hn,hl])

theorem guideApproach {T : Table} {i : Fin T.n} {x y t : ℝ} {P Q X : Plane}
    (hp : hit T (.inr i) P (vec x)) (hq : hit T (.inr i) Q (vec y))
    (hc : 0 < Real.cos (x-y)) (ha : ⟪vec x,Q-T.c i⟫_ℝ < 0)
    (ht : 0 ≤ t) (hx : X = Q+t • (-vec y))
    (he : wedge (vec x) (X-T.c i) = wedge (vec x) (P-T.c i)) :
    ∃ b : ℝ, P = X+b • vec x ∧ (t = 0 → b = 0) ∧ (0 < t → 0 < b) := by
  have hn (s : ℝ) : -vec (s+Real.pi) = vec s := by rw [vecPi,neg_neg]
  have hh := guideDistance (x := x+Real.pi) (y := y+Real.pi) (P := P) (Q := Q)
    (T := T) (i := i) (by rwa [hn]) (by rwa [hn]) (by rwa [add_sub_add_right_eq_sub])
    (by rwa [vecPi,inner_neg_left,neg_pos]) ht
  rw [vecPi,vecPi,← hx] at hh
  obtain ⟨b,hb,hb₀,hb₁⟩ := hh (by
    have hi (p : Plane) : wedge (-vec x) p = -wedge (vec x) p := by simp [wedge]; ring
    rwa [hi,hi,neg_inj])
  exact ⟨b,by rw [hb,smul_neg]; abel,hb₀,hb₁⟩

theorem parallelComparison {T : Table} (h : Valid T) {i j : Fin T.n}
    {w : List (Fin T.k)} {x y b r L : ℝ} {P Q : Plane}
    (hm : ∀ c, |c-b| ≤ r → (x,c) ∈ stepSet T i j w)
    (hp : hit T (.inr i) P (-vec y)) (hq : hit T (.inr j) Q (vec (wordAngle T w y)))
    (hl : 0 < L) (he : Q = wordImage T w (P+L • vec y))
    (hx : 0 < Real.cos (x-y)) (ha : 0 < ⟪vec x,P-T.c i⟫_ℝ)
    (hd : ⟪vec (wordAngle T w x),Q-T.c j⟫_ℝ < 0)
    (hb : |wedge (vec x) (P-T.c i)-b| ≤ r)
    (hc : |wedge (vec (wordAngle T w x)) (Q-T.c j)-(legMap T i j w (x,b)).2| ≤ r) :
    guided T j w x y P L := by
  intro t ht
  let Z := P+t • vec y
  let c := wedge (vec x) (Z-T.c i)
  have hu : |c-b| ≤ r := by
    refine bandAffine hl ht hb ?_
    rw [he,wordBand h] at hc
    exact hc
  have hv := hm c hu
  have h₀ := hv.1
  have hw := hv.2
  rw [block] at hw
  obtain ⟨z,_,ha'⟩ := hw
  obtain ⟨_,_,_,_,hh,_⟩ := unrollLeg h (d := 0) ha' (fun _ _ he _ => he.le)
  have hv' : wedge (vec x) (Z-T.c i) = wedge (vec x) (launchAt T i x c-T.c i) :=
    (rayOffset h (p := (x,c)) h₀).symm
  obtain ⟨s,hs,hs₀,hs₁⟩ := guideDistance (linePast h i h₀) hp hx ha ht.1 hv'
  have hh' : wedge (vec (wordAngle T w x)) (wordImage T w Z-T.c j) =
      wedge (vec (wordAngle T w x)) (contact T j z-T.c j) := by
    unfold Z
    change P+t • vec y = launchAt T i x c+s • vec x at hs
    rw [hs,wordRay h,add_sub_right_comm,wedgeFlight]
    obtain ⟨L',_,_,he',_⟩ := unrollLeg h (d := 0) ha' (fun _ _ he _ => he.le)
    dsimp only at he'
    rw [he',add_sub_right_comm,wedgeFlight]
  have he' : wordImage T w Z = Q+(L-t) • (-vec (wordAngle T w y)) := by
    unfold Z
    rw [he,wordRay h,wordRay h,smul_neg,sub_smul]
    abel
  have hy : 0 < Real.cos (wordAngle T w x-wordAngle T w y) := by rwa [wordCos]
  obtain ⟨r,hr,hr₀,hr₁⟩ := guideApproach hh hq hy hd (sub_nonneg.mpr ht.2) he' hh'
  exact ⟨s,r,⟨_,_,_,ha',hs,hr⟩,hs₀,hs₁,fun h' => hr₀ (by linarith),
    fun h' => hr₁ (sub_pos.mpr h')⟩

def safeOffset (a b c θ W : ℝ) : Prop :=
  (∀ s, |s-b| ≤ W → |s| < a) ∧ |c-b|+a*|θ| ≤ W

theorem safeOffset.inside {a b c θ W : ℝ} (ha : 0 < a) (hs : safeOffset a b c θ W) :
    |c| < a ∧ a*|θ| < height a c ∧ 0 < Real.cos θ := by
  have hv := mul_nonneg ha.le (abs_nonneg θ)
  have hb := hs.2
  have hd := abs_le.mp (show |c-b| ≤ W-a*|θ| by linarith only [hb])
  have h₁ := (abs_lt.mp (hs.1 (c+a*|θ|) (abs_le.mpr
    ⟨by linarith only [hv,hd],by linarith only [hd]⟩))).2
  have h₂ := (abs_lt.mp (hs.1 (c-a*|θ|) (abs_le.mpr
    ⟨by linarith only [hd],by linarith only [hd,hv]⟩))).1
  have ht : |c| < a-a*|θ| := abs_lt.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  have hc : |c| < a := by linarith only [ht,hv]
  have hv' : a-|c| ≤ height a c := by
    apply (sq_le_sq₀ (sub_nonneg.mpr hc.le) (heightPos ha hc).le).mp
    nlinarith only [heightSquare ha hc,sq_abs c,mul_le_mul_of_nonneg_right hc.le (abs_nonneg c)]
  refine ⟨hc,by linarith only [ht,hv'],Real.cos_pos_of_mem_Ioo ?_⟩
  have he : |θ| < 1 := (mul_lt_mul_iff_right₀ ha).mp (by linarith only [ht,abs_nonneg c])
  exact abs_lt.mp (by linarith only [he,Real.pi_gt_three])

theorem componentChange {a : ℝ} {p : Plane} (ha : 0 < a) (hp : ‖p‖ = a) (x y : ℝ) :
    |wedge (vec x) p-wedge (vec y) p| ≤ a*|x-y| ∧
    |⟪vec x,p⟫_ℝ-⟪vec y,p⟫_ℝ| ≤ a*|x-y| := by
  have he := slantEq (norm_ne_zero_iff.mp (ha.trans_eq hp.symm).ne')
  rw [hp] at he
  rw [he,wedgeRadial,wedgeRadial,real_inner_smul_right,real_inner_smul_right,vecInner,vecInner]
  constructor
  · rw [← mul_sub,abs_mul,abs_of_pos ha]
    apply mul_le_mul_of_nonneg_left _ ha.le
    exact (Real.abs_sin_sub_sin_le _ _).trans (by
      rw [show slant p-x-(slant p-y) = -(x-y) by ring,abs_neg])
  rw [← mul_sub,abs_mul,abs_of_pos ha]
  apply mul_le_mul_of_nonneg_left _ ha.le
  exact (Real.abs_cos_sub_cos_le _ _).trans (by rw [sub_sub_sub_cancel_right])

theorem safeOffset.project {a b c W x y : ℝ} {p : Plane} (ha : 0 < a)
    (hs : safeOffset a b c (x-y) W) (hp : ‖p‖ = a) (he : wedge (vec y) p = c) :
    |wedge (vec x) p-b| ≤ W ∧ |⟪vec x,p⟫_ℝ-⟪vec y,p⟫_ℝ| < height a c := by
  obtain ⟨hu,hv⟩ := componentChange ha hp x y
  rw [he] at hu
  exact ⟨(abs_sub_le _ c _).trans (by linarith only [hu,hs.2]),
    hv.trans_lt (hs.inside ha).2.1⟩

theorem laneStep {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    {i j : Fin T.n} {w : List (Fin T.k)} {p q : XY} {W : ℝ}
    (hm : ∀ c, |c-p.2| ≤ W → (p.1,c) ∈ stepSet T i j w)
    (hi : |q.2-p.2|+T.rad i*|p.1-q.1| ≤ W)
    (hj : |(hop T i j w q).2-(hop T i j w p).2|+T.rad j*|p.1-q.1| ≤ W)
    (hl : 0 < stepLength T i j w q) : q ∈ stepSet T i j w := by
  let P := launchAt T i q.1 q.2
  let L := stepLength T i j w q
  let Q := wordImage T w (P+L • vec q.1)
  let x := wordAngle T w p.1
  let y := wordAngle T w q.1
  have si : safeOffset (T.rad i) p.2 q.2 (p.1-q.1) W :=
    ⟨fun c hc => (hm c hc).1,hi⟩
  have sj : safeOffset (T.rad j) (hop T i j w p).2 (hop T i j w q).2 (x-y) W := by
    refine ⟨parallelCover D hm,?_⟩
    unfold x y
    rw [wordDelta,abs_mul]
    rcases parityCases w with e|e <;> simpa [e] using hj
  have hu : q ∈ cylinder (T.rad i) := (si.inside (h.positive i)).1
  have hv := (sj.inside (h.positive j)).1
  have hp := linePast h i hu
  have hp' : ‖P-T.c i‖ = T.rad i := by rw [← dist_eq_norm]; exact hp.1
  obtain ⟨hb,ha⟩ := si.project (h.positive i) hp' (rayOffset h hu)
  have eh : ⟪vec q.1,P-T.c i⟫_ℝ = height (T.rad i) q.2 := by
    have he := heightOut h i (lineStrip (h.positive i) hu)
    rw [offsetFrom h i hu] at he
    unfold P
    rw [lineLaunch h i hu]
    exact he
  have ha' : 0 < ⟪vec p.1,P-T.c i⟫_ℝ := by
    rw [eh] at ha
    linarith only [(abs_lt.mp ha).1]
  obtain ⟨he,he'⟩ := legComponents h i j w hu (q := Q) (L := L) (wordRay h w P q.1 L)
  have hd : ⟪vec y,Q-T.c j⟫_ℝ = -height (T.rad j) (hop T i j w q).2 := by
    unfold y
    rw [he']
    unfold L stepLength
    ring
  have hq' : ‖Q-T.c j‖ = T.rad j := by
    apply (sq_eq_sq₀ (norm_nonneg _) (h.positive j).le).mp
    rw [← lineComponents y,hd,neg_sq]
    change _ + wedge (vec (wordAngle T w q.1)) (Q-T.c j)^2 = _
    rw [he]
    exact heightSquare (h.positive j) hv
  have hh : hit T (.inr j) Q (vec y) :=
    ⟨show dist Q (T.c j) = T.rad j by rwa [dist_eq_norm],
      hd.trans_lt (neg_lt_zero.mpr (heightPos (h.positive j) hv))⟩
  obtain ⟨hc,hc'⟩ := sj.project (h.positive j) hq' he
  have hd' : ⟪vec x,Q-T.c j⟫_ℝ < 0 := by
    rw [hd] at hc'
    linarith only [(abs_lt.mp hc').2]
  have hg := parallelComparison h hm hp hh hl (P := P) (Q := Q) rfl
    (si.inside (h.positive i)).2.2 ha' hd' hb hc
  have harr := guideTransfer h hl hg (Q := Q) rfl hh
  obtain ⟨_,_,heq,hev⟩ := arrivalLine h j (p := legMap T i j w q) hh he
  refine ⟨hu,?_⟩
  rw [block]
  have hu' : hop T i j w q ∈ cylinder (T.rad j) := hv
  refine ⟨fromLine (T.rad j) (hop T i j w q),lineStrip (h.positive j) hu',?_⟩
  change arrive T (contact T j (fromLine (T.rad j) (turnLine (T.rad j) (legMap T i j w q))))
    (vec (turnLine (T.rad j) (legMap T i j w q)).1) _ _ _
  rw [heq,hev]
  exact harr

theorem Course.angleSlope {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (C : Course T) {n : ℕ} {f : ℝ → ℝ} {r x : ℝ} (hf : HasStrictDerivAt f x r)
    (hz : (f r,r) ∈ strip) (hp : sectionLine T (C.disk 0) (f r,r) ∈ C.active n)
    (ht : HasDerivAt (fun y => (C.follow n (sectionLine T (C.disk 0) (f y,y))).1) 0 r) :
    ∀ m, m ≤ n → ∃ b,
      HasStrictDerivAt (fun y => (C.follow m (sectionLine T (C.disk 0) (f y,y))).1) b r ∧
      |b| ≤ (R/d)*(ρ^m)^2 := by
  let g := fun y => sectionLine T (C.disk 0) (f y,y)
  have hv := variationChart h (i := C.disk 0) (f := fun y => (f y,y))
    (r := r) hz hf (hasStrictDerivAt_id _)
  obtain ⟨w,t,hw,ht₀,hg,hv'⟩ := C.transport D (f := g) (r := r) hp hv
  have hh (m : ℕ) (hm : m ≤ n) : 0 < C.H (g r) m ∧ C.H (g r) m ≤ R :=
    ⟨(C.high h D hp m hm).1,(C.high h D hp m hm).2.trans (H.radii _).2⟩
  have hn : t n = 0 := by
    have he := (hv' n le_rfl).1.hasDerivAt.unique ht
    apply (mul_eq_zero.mp he).resolve_left
    intro hn
    simpa [hn] using C.signAbs n
  have hw' : w 0 = C.H (g r) 0*(t 0+1)/2 := by rw [ht₀]; exact hw
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one H.large
  obtain ⟨hx,hx',hb⟩ := parallelEstimate H.gap hR H.ratio H.slope hh
    (C.far D hp) hg hw' hn
  intro m hm
  refine ⟨_,(hv' m hm).1,?_⟩
  rw [abs_mul,C.signAbs,one_mul]
  exact (hb m hm).2.2.1

theorem Course.arcAngle {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (C : Course T) {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (g : LevelArc (C.coords n) (C.domain n) c I f) (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) :
    ∀ m, m ≤ n →
    let b := fun s => (C.follow m (sectionLine T (C.disk 0) (f s,s))).1
    |b x-b y| ≤ (R/d)*(ρ^m)^2*|x-y| := by
  have hv (s : ℝ) (hs : s ∈ I) := (g.smooth s hs).hasStrictDerivAt one_ne_zero
  have he (s : ℝ) (hs : s ∈ I) : HasDerivAt
      (fun y => (C.follow n (sectionLine T (C.disk 0) (f y,y))).1) 0 s := by
    apply (hasDerivAt_const _ c).congr_of_eventuallyEq
    filter_upwards [g.opened.mem_nhds hs] with t ht
    exact congrArg Prod.fst (g.level t ht)
  have hg (s : ℝ) (hs : s ∈ I) :=
    C.angleSlope h H D (hv s hs) (g.inside s hs).1 (g.inside s hs).2 (he s hs)
  intro m hm
  exact arcMean g.interval (fun t ht => hg t ht m hm) hx hy

theorem Course.lineCont {T : Table} (C : Course T) (m : ℕ) :
    Continuous (fun z => C.atLine z m) :=
  (C.continuous m).comp (show Continuous (sectionLine T (C.disk 0)) by
    unfold sectionLine offset
    fun_prop)

theorem stepLengthCont (T : Table) (i j : Fin T.n) (w : List (Fin T.k)) :
    Continuous (stepLength T i j w) := by
  have hu := angleCont T w
  unfold stepLength height hop turnLine legMap wedge vec
  dsimp only
  fun_prop

theorem limitBound {I : Set ℝ} {f : ℝ → ℝ} {z w : XY} {F : XY → ℝ} {B : ℝ}
    (hw : w ∈ closure ((fun y => (f y,y)) '' I)) (hc : Continuous F)
    (hb : ∀ y ∈ I, |F (f y,y)-F z| ≤ B*|y-z.2|) :
    |F w-F z| ≤ B*|w.2-z.2| := by
  have hs : IsClosed {p : XY | |F p-F z| ≤ B*|p.2-z.2|} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hs hw
  rintro _ ⟨y,hy,rfl⟩
  exact hb y hy

theorem Course.limitLength {T : Table} {d : ℝ} (D : Atlas T d)
    (C : Course T) {n : ℕ} {z w : XY} {I : Set ℝ} {f : ℝ → ℝ}
    (hg : LevelArcThrough (C.coords n) (C.domain n) z I f)
    (hw : w ∈ closure ((fun y => (f y,y)) '' I)) (m : ℕ) (hm : m < n) :
    d ≤ stepLength T (C.disk m) (C.disk (m+1)) (C.word m) (C.atLine w m) := by
  have hs : IsClosed {p : XY | d ≤ stepLength T (C.disk m) (C.disk (m+1)) (C.word m)
      (C.atLine p m)} := isClosed_le continuous_const ((stepLengthCont T _ _ _).comp (C.lineCont m))
  refine closure_minimal ?_ hs hw
  rintro _ ⟨y,hy,rfl⟩
  exact C.far D (hg.1.inside y hy).2 m hm

theorem Bounds.laneCost {T : Table} {i : Fin T.n} {U : Set XY}
    {a d R K ρ q r s θ b : ℝ} (H : Bounds T i U a d R K ρ q)
    {m l : ℕ} (hml : m ≤ l) (j : Fin T.n) (hs : 0 ≤ s) (hr : s ≤ r)
    (hb : |b| ≤ R*(1+R/d)*(ρ^l)^2*s) (ht : |θ| ≤ R/d*(ρ^m)^2*s) :
    |b|+T.rad j*|θ| ≤ K*r*ρ^m := by
  obtain ⟨hp,hp',hk,_⟩ := H.constants
  have hd := H.gap
  have ha := H.small
  have hR := zero_lt_one.trans_le H.large
  have hK : R*(1+R/d)+R*(R/d) ≤ K := by
    rw [H.scale]
    have he : 2*R ≤ 16*(1+R+R^2/a) := by linarith [div_nonneg (sq_nonneg R) ha.le]
    exact le_trans (b := 2*R*(1+R/d)) (by linarith only [hR])
      (mul_le_mul_of_nonneg_right he (by positivity))
  have hpow (k : ℕ) (e : m ≤ k) : (ρ^k)^2 ≤ ρ^m := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hp.le hp' (by omega)
  calc
    _ ≤ R*(1+R/d)*(ρ^l)^2*s + R*(R/d*(ρ^m)^2*s) :=
      add_le_add hb (mul_le_mul (H.radii j).2 ht (abs_nonneg _) hR.le)
    _ ≤ R*(1+R/d)*ρ^m*s + R*(R/d*ρ^m*s) := by
      gcongr
      · exact hpow l hml
      · exact hpow m le_rfl
    _ = (R*(1+R/d)+R*(R/d))*s*ρ^m := by ring
    _ ≤ K*r*ρ^m := mul_le_mul_of_nonneg_right (mul_le_mul hK hr hs hk.le) (by positivity)

theorem Course.limitStep {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q r : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (C : Course T) {n : ℕ} {z w : XY} {I : Set ℝ} {f : ℝ → ℝ}
    (hg : LevelArcThrough (C.coords n) (C.domain n) z I f)
    (hs : stable T (C.disk 0) z K ρ r)
    (hw : w ∈ closure ((fun y => (f y,y)) '' I)) (hr : |w.2-z.2| ≤ r)
    (m : ℕ) (hm : m < n) :
    C.atLine w m ∈ stepSet T (C.disk m) (C.disk (m+1)) (C.word m) := by
  have hz : z ∈ C.domain n := by
    have he := hg.1.inside _ hg.2.1
    rwa [hg.2.2] at he
  obtain ⟨hp,_,hk,_⟩ := H.constants
  have hb (l : ℕ) (hl : l ≤ n) :
      |(C.atLine w l).2-(C.atLine z l).2| ≤ R*(1+R/d)*(ρ^l)^2*|w.2-z.2| := by
    refine limitBound hw (C.lineCont l).snd ?_
    intro y hy
    have he := (C.arcBounds h H D hg.1 y _ hy hg.2.1).2 l hl
    dsimp only at he
    rw [hg.2.2] at he
    exact he
  have ht : |(C.atLine z m).1-(C.atLine w m).1| ≤ R/d*(ρ^m)^2*|w.2-z.2| := by
    rw [abs_sub_comm]
    refine limitBound hw (C.lineCont m).fst ?_
    intro y hy
    have he := C.arcAngle h H D hg.1 y _ hy hg.2.1 m hm.le
    dsimp only at he
    rw [hg.2.2] at he
    exact he
  have hu := C.marginBounds h D hz.1 hz.2 hs hk.le hp.le ((abs_nonneg _).trans hr) m hm
  exact laneStep h D (p := C.atLine z m) hu.1
    (H.laneCost le_rfl (C.disk m) (abs_nonneg _) hr (hb m hm.le) ht)
    (H.laneCost (Nat.le_succ m) (C.disk (m+1)) (abs_nonneg _) hr (hb (m+1) hm) ht)
    (H.gap.trans_le (C.limitLength D hg hw m hm))

theorem stripInterior {T : Table} (h : Valid T) (i : Fin T.n) {w : XY}
    (hw : w ∈ closure strip) (hc : |offset T i w| < T.rad i) : w ∈ strip := by
  have hl : w.1 ≤ w.2 :=
    closure_minimal (t := {z : XY | z.1 ≤ z.2}) (fun _ hz => hz.1.le)
      (isClosed_le continuous_fst continuous_snd) hw
  have hu : w.2 ≤ w.1+2*Real.pi :=
    closure_minimal (t := {z : XY | z.2 ≤ z.1+2*Real.pi}) (fun _ hz => hz.2.le)
      (isClosed_le continuous_snd (by fun_prop)) hw
  unfold offset at hc
  refine ⟨hl.lt_of_ne ?_,hu.lt_of_ne ?_⟩
  · intro e
    rw [show (w.2-w.1-Real.pi)/2 = -(Real.pi/2) by linarith only [e],
      Real.sin_neg,Real.sin_pi_div_two,mul_neg,mul_one,abs_neg,abs_of_pos (h.positive i)] at hc
    exact lt_irrefl _ hc
  intro e
  rw [show (w.2-w.1-Real.pi)/2 = Real.pi/2 by linarith only [e],Real.sin_pi_div_two,
    mul_one,abs_of_pos (h.positive i)] at hc
  exact lt_irrefl _ hc

theorem Course.boundary {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ C : Course T, C.disk 0 = i → ∀ n, 0 < n →
      ∀ z ∈ U ∪ reversed '' U, z ∈ C.domain n → stable T i z K ρ r → C.Continues n z r := by
  filter_upwards with r
  intro C hi n hn z _ _ hs I f hg w hw hr
  subst i
  have he := C.limitStep h H D hg hs hw hr
  have hc := (he 0 hn).1
  refine ⟨stripInterior h (C.disk 0) ?_ hc,hc,he⟩
  refine closure_mono ?_ hw
  rintro _ ⟨y,hy,rfl⟩
  exact (hg.1.inside y hy).1

theorem longerLeaf {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q) (D : Atlas T d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ U ∪ reversed '' U, z ∈ escape T i →
      stable T i z K ρ r → (∃ j u, reaches T (contact T i z) (vec z.1) j u) →
      ∃ f, graphOn q r z f ∧ lineGraph r z f ⊆ escape T i := by
  filter_upwards [Course.boundary h H D,self_mem_nhdsWithin] with r hb hr
  intro z hz he hs hv
  obtain ⟨hz',w,hw⟩ := he
  obtain ⟨hp,_,hk,_⟩ := H.constants
  have hr' : 0 ≤ r := le_of_lt (show 0 < r from hr)
  obtain ⟨C,rfl,n,hn,ht⟩ := finiteCourse h D hz' hs hk.le hp.le hr' (w.length+1)
  rcases ht with e|ht
  · obtain ⟨l,_,hl⟩ := visitLength h hw (C.visits h D hz' hn.2 n le_rfl)
    omega
  have hn' : 0 < n := by
    by_contra! hzero
    have e := Nat.eq_zero_of_le_zero hzero
    subst n
    obtain ⟨j,u,_,l,ha⟩ := hv
    obtain ⟨k,hk'⟩ := ht
    have he := hk' (offset T (C.disk 0) z) (by
      change |offset T (C.disk 0) z - offset T (C.disk 0) z| ≤ _
      rw [sub_self,abs_zero]
      positivity)
    change block T (C.disk 0) z.1 (offset T (C.disk 0) z) k none at he
    rw [block,launchContact h _ hz'] at he
    exact noFlatTail h ha he
  exact C.terminalEscape h H D rfl hr' hn (hb C rfl n hn' z hz hn hs) ht

theorem Bounds.radiusCost {T : Table} {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q) : T.rad i ≤ K := by
  have hR := H.large
  have hd := H.gap
  have ha := H.small
  apply (H.radii i).2.trans
  rw [H.scale]
  have hp : 0 ≤ R := by linarith
  have hx := div_nonneg (sq_nonneg R) ha.le
  have hy := div_nonneg hp hd.le
  exact le_trans (by linarith : R ≤ 16*(1+R+R^2/a))
    (le_mul_of_one_le_right (by positivity) (by linarith))

theorem offsetWindow {T : Table} (h : Valid T) {i : Fin T.n} {K r : ℝ}
    (hk : T.rad i ≤ K) {z : XY} {s : ℝ} (hs : |s-z.2| ≤ r) :
    |offset T i (z.1,s) - offset T i z| ≤ K*r := by
  have h₁ : |(s-z.1-Real.pi)/2 - (z.2-z.1-Real.pi)/2| ≤ r := by
    have hr := (abs_nonneg _).trans hs
    rw [abs_le]
    obtain ⟨hu,hv⟩ := abs_le.mp hs
    constructor <;> linarith
  simp only [offset,← mul_sub,abs_mul,abs_of_pos (h.positive i)]
  exact mul_le_mul hk ((Real.abs_sin_sub_sin_le _ _).trans h₁) (abs_nonneg _)
    ((h.positive i).le.trans hk)

theorem stripWindow {T : Table} (h : Valid T) {i : Fin T.n} {K r : ℝ}
    (hk : T.rad i ≤ K) {z : XY} (hz : z ∈ strip) (hm : margin T i z (K*r))
    {s : ℝ} (hs : |s-z.2| ≤ r) : (z.1,s) ∈ strip := by
  obtain ⟨w,j,hw⟩ := hm
  have test (t : ℝ) (ht : |t-z.2| ≤ r) : |offset T i (z.1,t)| < T.rad i :=
    (hw _ (offsetWindow h hk ht)).1
  obtain ⟨hu,hv⟩ := abs_le.mp hs
  change z.1 < s ∧ s < z.1+2*Real.pi
  constructor
  · by_contra! ha
    have hh := test z.1 (abs_le.mpr (by constructor <;> linarith [hz.1]))
    have he : (z.1-z.1-Real.pi)/2 = -(Real.pi/2) := by ring
    simp only [offset,he,Real.sin_neg,Real.sin_pi_div_two,mul_neg,mul_one,abs_neg,
      abs_of_pos (h.positive i),lt_self_iff_false] at hh
  · by_contra! ha
    have hh := test (z.1+2*Real.pi) (abs_le.mpr (by constructor <;> linarith [hz.2]))
    have he : (z.1+2*Real.pi-z.1-Real.pi)/2 = Real.pi/2 := by ring
    simp only [offset,he,Real.sin_pi_div_two,mul_one,abs_of_pos (h.positive i),
      lt_self_iff_false] at hh

theorem terminalOrVisit {T : Table} (h : Valid T) {i : Fin T.n} {K r : ℝ}
    (hk : T.rad i ≤ K) {z : XY} (hz : z ∈ strip) (hr : 0 < r)
    (hm : margin T i z (K*r)) :
    (∀ s, |s-z.2| ≤ r → (z.1,s) ∈ escape T i) ∨
      ∃ j u, reaches T (contact T i z) (vec z.1) j u := by
  have hw : ∀ {s : ℝ}, |s-z.2| ≤ r → (z.1,s) ∈ strip := fun {_} => stripWindow h hk hz hm
  obtain ⟨w,j,hm⟩ := hm
  cases j with
  | none =>
    left
    intro s hs
    have he := (hm _ (offsetWindow h hk hs)).2
    rw [block] at he
    have he' : launchAt T i z.1 (offset T i (z.1,s)) = contact T i (z.1,s) :=
      launchContact h i (hw hs)
    rw [he'] at he
    exact ⟨hw hs,w.map Sum.inl,he⟩
  | some j =>
    right
    have hp := (h.positive i).trans_le hk
    have he := (hm (offset T i z) (by rw [sub_self,abs_zero]; positivity)).2
    rw [block,launchContact h i hz] at he
    obtain ⟨u,hu,he⟩ := he
    exact ⟨j,u,hu,w,he⟩

theorem reverseEscape {T : Table} {i : Fin T.n} {z : XY} :
    reversed z ∈ escape T i ↔ z ∈ past T i := by
  have hs : reversed z ∈ strip ↔ z ∈ strip := by
    refine ⟨?_,reverseStrip⟩
    intro h
    change z.2+Real.pi < z.1+3*Real.pi ∧ z.1+3*Real.pi < z.2+Real.pi+2*Real.pi at h
    change z.1 < z.2 ∧ z.2 < z.1+2*Real.pi
    constructor <;> linarith [h.1,h.2]
  simp only [escape,past,Set.mem_ofPred_eq,hs,reverseContact,reverseVector]

def oppositeGraph (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t+3*Real.pi)-Real.pi

theorem oppositeOn {f : ℝ → ℝ} {z : XY} {q r : ℝ} (h : graphOn q r (reversed z) f) :
    graphOn q r z.swap (oppositeGraph f) := by
  constructor
  · have he : f (z.1+3*Real.pi) = z.2+Real.pi := h.1
    change f (z.1+3*Real.pi)-Real.pi = z.2
    rw [he,add_sub_cancel_right]
  · intro s t hs ht
    have he := h.2 (s+3*Real.pi) (t+3*Real.pi)
      (by simpa only [reversed,add_sub_add_right_eq_sub] using! hs)
      (by simpa only [reversed,add_sub_add_right_eq_sub] using! ht)
    simpa only [oppositeGraph,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using he

theorem oppositeMember {f : ℝ → ℝ} {z w : XY} {r : ℝ}
    (h : w.swap ∈ lineGraph r z.swap (oppositeGraph f)) :
    reversed w ∈ lineGraph r (reversed z) f := by
  constructor
  · simpa only [reversed,add_sub_add_right_eq_sub] using! h.1
  · change w.2 + Real.pi = f (w.1 + 3*Real.pi)
    have he : w.2 = f (w.1 + 3*Real.pi) - Real.pi := h.2
    linarith

theorem escapingLeaf {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ z ∈ U ∩ good T i K ρ b r, z ∈ escape T i →
      hasLeaf (escape T i) (past T i) b q r z := by
  filter_upwards [longerLeaf h H (blockAtlas h H),self_mem_nhdsWithin] with r hl hr
  have hd := H.gap
  have hR : 0 < R := by linarith [H.large]
  have hq : 0 ≤ q := by rw [H.slope]; positivity
  have chooseGraph (z : XY) (hz : z ∈ U ∪ reversed '' U) (he : z ∈ escape T i)
      (hst : stable T i z K ρ r) : ∃ f, graphOn q r z f ∧ lineGraph r z f ⊆ escape T i := by
    have hm := hst 0 i z (by rw [visit]; exact ⟨rfl,rfl⟩)
    rw [pow_zero,mul_one] at hm
    rcases terminalOrVisit h H.radiusCost he.1 hr hm with hw|hw
    · refine ⟨fun _ => z.1,⟨rfl,?_⟩,?_⟩
      · intro s t _ _
        rw [sub_self,abs_zero]
        positivity
      · rintro ⟨x,y⟩ ⟨hy,hx⟩
        change x = z.1 at hx
        subst x
        exact hw _ hy
    exact hl z hz he hst hw
  intro b z hz he
  cases b
  · obtain ⟨f,hf,hf'⟩ := chooseGraph z (Or.inl hz.1) he hz.2.2.2
    exact ⟨f,hf,fun w hw => ⟨fun _ => hf' hw,fun hn => (hn he).elim⟩⟩
  · have hp := reverseEscape.mpr (hz.2.2.1.mp he)
    obtain ⟨f,hf,hf'⟩ := chooseGraph (reversed z) (Or.inr ⟨z,hz.1,rfl⟩) hp hz.2.2.2
    exact ⟨oppositeGraph f,oppositeOn hf,fun w hw =>
      ⟨fun _ => reverseEscape.mp (hf' (oppositeMember hw)),fun hn => (hn he).elim⟩⟩

def alongSlide (F : XY → XY) (W : Set XY) (v x y : XY) : Prop :=
  ∃ p : ℝ → XY, ContinuousOn p (Set.Icc 0 1) ∧ p 0 = x ∧ p 1 = y ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ W ∧ F (p t) = F x + t • v

def SlideCharts (S : XY → XY → Prop) (v : XY) (M : ℝ) : Prop :=
  ∀ x y, S x y → ∃ F W, Continuous F ∧ LocalCoords F W ∧
    ContDiffAt ℝ 1 F x ∧ ContDiffAt ℝ 1 F y ∧
    0 < |(fderiv ℝ F y).det| ∧ |(fderiv ℝ F x).det| ≤ M*|(fderiv ℝ F y).det| ∧
    alongSlide F W v x y ∧ ∀ᶠ x' in 𝓝 x, ∀ y', S x' y' → alongSlide F W v x' y'

theorem LocalCoords.separate {F : XY → XY} {W K : Set XY} (hf : Continuous F)
    (hc : LocalCoords F W) (hk : IsCompact K) (hs : K ⊆ W) {ε : ℝ} (he : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 < η ∧ ∀ p ∈ K, ∀ q, dist q p = δ →
      η ≤ dist (F q) (F p) := by
  let A := {V : Set XY | IsOpen V ∧ Set.InjOn F V}
  have ha : K ⊆ ⋃₀ A := by
    intro p hp
    obtain ⟨e,hm,_,rfl,_⟩ := hc p (hs hp)
    exact ⟨e.source,⟨e.open_source,e.injOn⟩,hm⟩
  obtain ⟨l,hl,ht⟩ := lebesgue_number_lemma_of_metric_sUnion hk (fun _ h => h.1) ha
  let δ := min ε (l/2)
  have hd : 0 < δ := lt_min he (half_pos hl)
  have hd' : δ < l := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hl)
  let B := K ×ˢ Metric.sphere (0 : XY) δ
  have hb : IsCompact B := hk.prod (isCompact_sphere _ _)
  let g := fun x : XY × XY => dist (F (x.2+x.1)) (F x.1)
  have hg : Continuous g := by unfold g; fun_prop
  have hp : ∀ x ∈ B, 0 < g x := by
    rintro ⟨p,b⟩ ⟨hp,hb⟩
    obtain ⟨V,⟨_,hv⟩,hs⟩ := ht p hp
    have heq : dist (b+p) p = δ := by
      rw [dist_eq_norm,add_sub_cancel_right,← dist_zero_right]
      exact hb
    apply dist_pos.mpr
    intro h
    have h' := hv (hs (show b+p ∈ Metric.ball p l from heq.trans_lt hd'))
      (hs (Metric.mem_ball_self hl)) h
    rw [h',dist_self] at heq
    exact hd.ne heq
  obtain ⟨η,hη,hu⟩ := hb.exists_forall_le' hg.continuousOn hp
  refine ⟨δ,η,hd,min_le_left _ _,hη,?_⟩
  intro p hp q hq
  have hm : q-p ∈ Metric.sphere (0 : XY) δ := by
    rw [Metric.mem_sphere,dist_zero_right,← dist_eq_norm]
    exact hq
  simpa only [g,sub_add_cancel] using hu (p,q-p) ⟨hp,hm⟩

theorem alongSlide.ends {F : XY → XY} {W : Set XY} {v x y : XY}
    (hp : alongSlide F W v x y) : y ∈ W ∧ F y = F x+v := by
  obtain ⟨p,_,_,h₁,he⟩ := hp
  simpa only [h₁,one_smul] using he 1 ⟨zero_le_one,le_rfl⟩

theorem alongSlide.near {F : XY → XY} {W : Set XY} {v x y : XY} (hf : Continuous F)
    (hc : LocalCoords F W) (hp : alongSlide F W v x y) {V : Set XY} (hv : V ∈ 𝓝 y) :
    ∀ᶠ x' in 𝓝 x, ∀ y', alongSlide F W v x' y' → y' ∈ V := by
  obtain ⟨p,hp,h₀,h₁,he⟩ := hp
  obtain ⟨ε,hε,he'⟩ := Metric.mem_nhds_iff.mp hv
  have hk := isCompact_Icc.image_of_continuousOn hp
  obtain ⟨δ,η,hd,hd',hη,hu⟩ := hc.separate hf hk
    (Set.image_subset_iff.mpr (fun t ht => (he t ht).1)) hε
  filter_upwards [Metric.ball_mem_nhds x hd,
    hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (F x) hη)] with z hz hz'
  rintro w ⟨q,hq,hq₀,hq₁,hq'⟩
  apply he'
  apply Metric.mem_ball.mpr
  by_contra! hn
  have ht : δ ∈ Set.Icc (dist (q 0) (p 0)) (dist (q 1) (p 1)) := by
    rw [h₀,h₁,hq₀,hq₁]
    exact ⟨(Metric.mem_ball.mp hz).le,hd'.trans hn⟩
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc zero_le_one (f := fun a => dist (q a) (p a)) (fun a ha => Filter.Tendsto.dist (hq a ha) (hp a ha)) ht
  have hh := hu (p t) ⟨t,ht,rfl⟩ (q t) heq
  rw [(he t ht).2,(hq' t ht).2,dist_eq_norm,add_sub_add_right_eq_sub,← dist_eq_norm] at hh
  exact hh.not_gt (Metric.mem_ball.mp hz')

theorem shiftedDet {F g : XY → XY} {x v : XY}
    (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ F x)
    (hf' : DifferentiableAt ℝ F (g x)) (he : ∀ᶠ p in 𝓝 x, F (g p) = F p+v) :
    |(fderiv ℝ F x).det| = |(fderiv ℝ F (g x)).det| * |(fderiv ℝ g x).det| := by
  have h₁ : HasFDerivAt (F ∘ g) (fderiv ℝ F x) x :=
    (hf.hasFDerivAt.add_const v).congr_of_eventuallyEq he
  have e := h₁.unique (hf'.hasFDerivAt.comp x hg.hasFDerivAt)
  rw [e,← abs_mul]
  exact congrArg abs (LinearMap.det_comp (fderiv ℝ F (g x)).toLinearMap (fderiv ℝ g x).toLinearMap)

theorem SlideCharts.inverse {S : XY → XY → Prop} {v : XY} {M : ℝ} (hs : SlideCharts S v M)
    {x y : XY} (hxy : S x y) :
    ∃ g : XY → XY, ContDiffAt ℝ 1 g x ∧ |(fderiv ℝ g x).det| ≤ M ∧
      ∀ᶠ x' in 𝓝 x, ∀ y', S x' y' → g x' = y' := by
  obtain ⟨F,W,hf,hc,hx,hy,hd,hb,hp,ha⟩ := hs x y hxy
  obtain ⟨e,he,_,rfl,hi⟩ := hc y hp.ends.1
  let g := fun t => e.symm (e t+v)
  have eg : g x = y := by unfold g; rw [← hp.ends.2,e.left_inv he]
  have hg : ContDiffAt ℝ 1 g x := by
    rw [hp.ends.2] at hi
    exact hi.comp x (hx.add (contDiffAt_const (c := v)))
  refine ⟨g,hg,?_,?_⟩
  · have hk : ∀ᶠ t in 𝓝 x, e (g t) = e t + v := by
      have ht : e x + v ∈ e.target := by rw [← hp.ends.2]; exact e.map_source he
      have hu : ContinuousAt (fun t => e t+v) x := hx.continuousAt.add continuousAt_const
      filter_upwards [hu.preimage_mem_nhds (e.open_target.mem_nhds ht)] with t ht'
      exact e.right_inv ht'
    have hj := shiftedDet hg.differentiableAt_one hx.differentiableAt_one
      (by rw [eg]; exact hy.differentiableAt_one) hk
    rw [eg] at hj
    apply le_of_mul_le_mul_left _ hd
    rw [← hj,mul_comm]
    exact hb
  filter_upwards [ha,hp.near hf hc (e.open_source.mem_nhds he)] with z hz hz'
  intro w hw
  have hp' := hz w hw
  unfold g
  rw [← hp'.ends.2,e.left_inv (hz' w hp')]

theorem SlideCharts.patches {S : XY → XY → Prop} {v : XY} {M : ℝ} (hs : SlideCharts S v M)
    (hm : 0 < M) :
    ∃ (A : ℕ → Set XY) (g : ℕ → XY → XY),
      (∀ n, IsOpen (A n)) ∧
      (∀ x y, S x y → x ∈ ⋃ n, A n) ∧
      ∀ n, ∀ x ∈ A n, DifferentiableAt ℝ (g n) x ∧ |(fderiv ℝ (g n) x).det| ≤ 2*M ∧
        ∀ y, S x y → g n x = y := by
  let B := {p : Set XY × (XY → XY) | IsOpen p.1 ∧
    ∀ x ∈ p.1, DifferentiableAt ℝ p.2 x ∧ |(fderiv ℝ p.2 x).det| ≤ 2*M ∧
      ∀ y, S x y → p.2 x = y}
  let V := fun b : B => b.val.1
  have he (x y : XY) (hxy : S x y) : x ∈ ⋃ b : B, V b := by
    obtain ⟨g,hg,hd,hg'⟩ := hs.inverse hxy
    have hc : Continuous (fun L : XY →L[ℝ] XY => L.det) := ContinuousLinearMap.continuous_det
    have hc' : ContinuousAt (fun z => |(fderiv ℝ g z).det|) x :=
      (hc.continuousAt.comp (hg.continuousAt_fderiv one_ne_zero)).abs
    have hb : ∀ᶠ z in 𝓝 x, |(fderiv ℝ g z).det| < 2*M :=
      hc'.eventually_lt continuousAt_const (by linarith)
    have ht := (hg.eventually (by simp)).and (hb.and hg')
    obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp ht
    have hB : (U,g) ∈ B := ⟨ho,fun t h =>
      ⟨(hu h).1.differentiableAt_one,(hu h).2.1.le,(hu h).2.2⟩⟩
    exact Set.mem_iUnion.mpr ⟨⟨(U,g),hB⟩,hx⟩
  obtain ⟨J,hJ,hJ'⟩ := TopologicalSpace.isOpen_iUnion_countable V (fun b => b.property.1)
  rcases J.eq_empty_or_nonempty with e|e
  · refine ⟨fun _ => ∅,fun _ => id,fun _ => isOpen_empty,?_,by simp⟩
    intro x y hxy
    have hh := he x y hxy
    rw [← hJ',e] at hh
    simp at hh
  have : Countable J := hJ.to_subtype
  have : Nonempty J := e.to_subtype
  obtain ⟨b,hb⟩ := exists_surjective_nat J
  refine ⟨fun n => V (b n).val,fun n => (b n).val.val.2,fun n => (b n).val.property.1,
    ?_,fun n => (b n).val.property.2⟩
  intro x y hxy
  have hh := he x y hxy
  rw [← hJ'] at hh
  obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp hh
  obtain ⟨n,hn⟩ := hb ⟨j,hj⟩
  exact Set.mem_iUnion.mpr ⟨n,by rw [hn]; exact hx⟩

theorem SlideCharts.cost {S : XY → XY → Prop} {v : XY} {M : ℝ} (hs : SlideCharts S v M)
    (hm : 0 < M) (U : Set XY) :
    volume {y | ∃ x ∈ U, S x y} ≤ ENNReal.ofReal (2*M) * volume U := by
  obtain ⟨A,g,ha,hb,hg⟩ := hs.patches hm
  let V := toMeasurable volume U
  let D := fun n => A n ∩ V
  let E := disjointed D
  have hE : ∀ n, MeasurableSet (E n) := MeasurableSet.disjointed
    (fun n => (ha n).measurableSet.inter (measurableSet_toMeasurable _ _))
  have hD : ∀ n, E n ⊆ D n := disjointed_subset D
  have bound (n : ℕ) : volume (g n '' E n) ≤ ENNReal.ofReal (2*M)*volume (E n) := by
    have hd : ∀ x ∈ E n, HasFDerivWithinAt (g n) (fderiv ℝ (g n) x) (E n) x :=
      fun x hx => (hg n x (hD n hx).1).1.hasFDerivAt.hasFDerivWithinAt
    refine (addHaar_image_le_lintegral_abs_det_fderiv volume (hE n) hd).trans ?_
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (hE n) fun x hx =>
      ENNReal.ofReal_le_ofReal (hg n x (hD n hx).1).2.1
  calc
    _ ≤ volume (⋃ n, g n '' E n) := by
      apply measure_mono
      rintro y ⟨x,hx,hxy⟩
      have ht : x ∈ ⋃ n, E n := by
        rw [show (⋃ n, E n) = ⋃ n, D n from iUnion_disjointed]
        obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hb x y hxy)
        exact Set.mem_iUnion.mpr ⟨n,hn,subset_toMeasurable volume U hx⟩
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ht
      exact Set.mem_iUnion.mpr ⟨n,x,hn,(hg n x (hD n hn).1).2.2 _ hxy⟩
    _ ≤ ∑' n, volume (g n '' E n) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (2*M)*volume (E n) := ENNReal.tsum_le_tsum bound
    _ = ENNReal.ofReal (2*M)*volume (⋃ n, E n) := by
      rw [ENNReal.tsum_mul_left,measure_iUnion (disjoint_disjointed D) hE]
    _ ≤ _ := by
      apply mul_le_mul_right
      refine le_trans (measure_mono ?_) (measure_toMeasurable U).le
      exact Set.iUnion_subset fun n _ hx => (hD n hx).2

def slideRelation (T : Table) (i : Fin T.n) (K ρ r s : ℝ) (n : ℕ) (x y : XY) : Prop :=
  stable T i y K ρ r ∧ x.2 = y.2+s ∧ ∃ C : Course T, C.disk 0 = i ∧
    ∃ I f, LevelArcThrough (C.coords n) (C.domain n) y I f ∧ x.2 ∈ I ∧ x.1 = f x.2

theorem stepDetermined {T : Table} (h : Valid T) {p : XY} {i j j' : Fin T.n}
    {w w' : List (Fin T.k)} (ha : p ∈ stepSet T i j w) (hb : p ∈ stepSet T i j' w') :
    j = j' ∧ w = w' := by
  have ha' := ha.2
  have hb' := hb.2
  rw [block] at ha' hb'
  obtain ⟨_,_,hx⟩ := ha'
  obtain ⟨_,_,hy⟩ := hb'
  exact ⟨(firstArrivalEq h hx hy).1,(firstArrivalEq h hx hy).2.1⟩

theorem Course.sameSteps {T : Table} (h : Valid T) {C B : Course T} {p : XY} {n : ℕ}
    (hi : C.disk 0 = B.disk 0) (hp : p ∈ C.active n) (hq : p ∈ B.active n) (m : ℕ)
    (hm : m ≤ n) : C.disk m = B.disk m ∧ C.follow m = B.follow m ∧ C.active m = B.active m := by
  induction m with
  | zero =>
    refine ⟨hi,rfl,?_⟩
    ext x
    simp [Course.active,hi]
  | succ m ih =>
    obtain ⟨hd,hf,ha⟩ := ih (by omega)
    have hs := hp.2 m hm
    rw [hd,hf] at hs
    obtain ⟨hd',hw⟩ := stepDetermined h hs (hq.2 m hm)
    refine ⟨hd',?_,?_⟩
    · funext x
      rw [Course.follow,Course.follow,hd,hd',hw,hf]
    have split (A : Course T) : A.active (m+1) =
        A.active m ∩ A.follow m ⁻¹' stepSet T (A.disk m) (A.disk (m+1)) (A.word m) := by
      ext q
      constructor
      · intro he
        exact ⟨⟨he.1,fun k hk => he.2 k (by omega)⟩,he.2 m (by omega)⟩
      rintro ⟨he,ht⟩
      refine ⟨he.1,?_⟩
      intro k hk
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with e|e
      · subst k
        exact ht
      exact he.2 k e
    rw [split C,split B,ha,hf,hd,hd',hw]

theorem Course.sameCharts {T : Table} (h : Valid T) {C B : Course T} {z : XY} {n : ℕ}
    (hi : C.disk 0 = B.disk 0) (hz : z ∈ C.domain n) (hw : z ∈ B.domain n) :
    C.coords n = B.coords n ∧ C.domain n = B.domain n := by
  have he : sectionLine T (C.disk 0) z ∈ B.active n := by rw [hi]; exact hw.2
  obtain ⟨_,hf,ha⟩ := Course.sameSteps h hi hz.2 he n le_rfl
  constructor
  · funext u
    rw [Course.coords,Course.coords,hi,hf]
  rw [Course.domain,Course.domain,hi,ha]

theorem Course.connect {T : Table} {C : Course T} {n : ℕ} {x y : XY} {s : ℝ}
    {I : Set ℝ} {f : ℝ → ℝ}
    (g : LevelArcThrough (C.coords n) (C.domain n) y I f)
    (hx : x.2 ∈ I) (he : x.1 = f x.2) (hs : x.2 = y.2+s) :
    alongSlide (C.coords n) (C.domain n) (0,-s) x y := by
  let u := fun t : ℝ => x.2-t*s
  have hu : Continuous u := by unfold u; fun_prop
  have hi (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : u t ∈ I := by
    have h := g.1.interval hx g.2.1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rwa [show u t = (1-t) • x.2 + t • y.2 by unfold u; rw [hs]; simp only [smul_eq_mul]; ring]
  have hc : ContinuousOn (fun t => f (u t)) (Set.Icc 0 1) := fun t ht =>
    ((g.1.smooth _ (hi t ht)).continuousAt.comp hu.continuousAt).continuousWithinAt
  refine ⟨fun t => (f (u t),u t),hc.prodMk hu.continuousOn,?_,?_,?_⟩
  · simp [u,← he]
  · have ht : u 1 = y.2 := by unfold u; rw [one_mul,hs,add_sub_cancel_right]
    simp [ht,g.2.2]
  intro t ht
  refine ⟨g.1.inside _ (hi t ht),?_⟩
  have h₁ : C.coords n x = ((C.coords n y).1,x.2) := by
    have hh := g.1.level _ hx
    rwa [← he] at hh
  rw [g.1.level _ (hi t ht),h₁]
  exact Prod.ext (by simp) (by simp [u,sub_eq_add_neg])

theorem relationCourse {T : Table} (h : Valid T) {i : Fin T.n} {K ρ r s : ℝ}
    {C : Course T} {n : ℕ} {x y : XY} (hi : C.disk 0 = i)
    (hx : x ∈ C.domain n) (hs : slideRelation T i K ρ r s n x y) :
    alongSlide (C.coords n) (C.domain n) (0,-s) x y := by
  obtain ⟨_,hs,B,hb,I,f,hg,hw,he⟩ := hs
  have hx' := hg.1.inside _ hw
  rw [← he] at hx'
  obtain ⟨h₁,h₂⟩ := Course.sameCharts h (hi.trans hb.symm) hx hx'
  rw [h₁,h₂]
  exact Course.connect hg hw he hs

theorem slideCharts {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q r s : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (n : ℕ) (hr : r ≤ 1) (hs : |s| ≤ r) :
    SlideCharts (slideRelation T i K ρ r s n) (0,-s) (slideFactor R d ρ) := by
  intro x y hxy
  obtain ⟨hst,he,C,rfl,I,f,hg,hw,hf⟩ := hxy
  have hx := hg.1.inside _ hw
  have hy := hg.1.inside _ hg.2.1
  rw [← hf] at hx
  rw [hg.2.2] at hy
  have hn := C.nearbyArc h H D (r := r) hg hw hf (by rw [he,add_sub_cancel_left]; exact hs)
  obtain ⟨hd,u,t,hu,ht,hj⟩ := C.jacobian h H.gap D hy
  have hc : Continuous (sectionLine T (C.disk 0)) := by unfold sectionLine offset; fun_prop
  refine ⟨C.coords n,C.domain n,((C.continuous n).comp hc).fst.prodMk continuous_snd,
    C.localCoords h H.gap D n,(C.jacobian h H.gap D hx).1,hd,?_,
    C.volumeRatio h H D ((abs_nonneg _).trans hs) hr hst hn,
    Course.connect hg hw hf he,?_⟩
  · rw [hj]
    exact mul_pos (half_pos (hu.height 0 (Nat.zero_le _))) ht
  filter_upwards [(C.domainOpen D n).mem_nhds hx] with z hz
  exact fun _ hv => relationCourse h rfl hz hv

def late (T : Table) (i : Fin T.n) (n : ℕ) : Set XY :=
  {p ∈ cylinder (T.rad i) | p.1 ∈ Set.Ico 0 (2*Real.pi) ∧
    ∃ w : List (Wall T), n ≤ w.length ∧
      ray T w (contact T i (fromLine (T.rad i) p)) (-vec (fromLine (T.rad i) p).2)}

def surviving (T : Table) (i : Fin T.n) (n : ℕ) : Set XY :=
  {z ∈ past T i | ∃ j u, visit T i z n j u}

theorem wordLengthEq {T : Table} (h : Valid T) {p v : Plane} {w l : List (Wall T)}
    (ha : ray T w p v) (hb : ray T l p v) : w.length = l.length := by
  induction w generalizing l p v with
  | nil =>
    cases l with
    | nil => rfl
    | cons j l =>
      rw [ray] at hb
      obtain ⟨t,ht,_,hh,_⟩ := hb
      exact (ha _ ht _ (hitSolid hh)).elim
  | cons i w ih =>
    rw [ray] at ha
    obtain ⟨t,ht,hc,hh,ha⟩ := ha
    cases l with
    | nil => exact (hb _ ht _ (hitSolid hh)).elim
    | cons j l =>
      rw [ray] at hb
      obtain ⟨s,hs,hc',hh',hb⟩ := hb
      obtain ⟨rfl,rfl⟩ := firstHitEq h ht hc hh hs hc' hh'
      rw [List.length_cons,List.length_cons,ih ha hb]

theorem longPastOpen {T : Table} (h : Valid T) (i : Fin T.n) (n : ℕ) :
    IsOpen {z ∈ strip | ∃ w : List (Wall T), n ≤ w.length ∧
      ray T w (contact T i z) (-vec z.2)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,w,hl,hw⟩
  let V := fun u : XY => -vec u.2
  have hi (u : XY) (hu : u ∈ strip) : hit T (.inr i) (contact T i u) (-(V u)) := by
    unfold V
    rw [neg_neg]
    exact intoFuture h i hu
  have hc : Continuous (contact T i) := by unfold contact vec; fun_prop
  have hv : Continuous V := by unfold V vec; fun_prop
  have hn := neg_ne_zero.mp (hitNe (hi z hz))
  have hs : ∀ᶠ u in 𝓝 z, u ∈ strip := stripOpen.mem_nhds hz
  have ha : starts T (𝓝 z) (contact T i) V (contact T i z) :=
    startsAt h (hitSolid (hi z hz)) (hs.mono hi)
  apply eventually_mem_set.mp
  filter_upwards [hs,stableRay h (hc.tendsto z) (hv.tendsto z) hn ha hw] with u hu hu'
  exact ⟨hu,w,hl,hu'⟩

theorem lateMeasurable {T : Table} (h : Valid T) (i : Fin T.n) (n : ℕ) :
    MeasurableSet (late T i n) := by
  have hc : IsOpen (cylinder (T.rad i)) := isOpen_lt continuous_snd.abs continuous_const
  have hm : Continuous (fromLine (T.rad i)) := by unfold fromLine; fun_prop
  have he := hc.measurableSet.inter (((measurableSet_Ico (a := (0 : ℝ)) (b := 2*Real.pi)).preimage
    (measurable_fst : Measurable (Prod.fst : XY → ℝ))).inter
      ((longPastOpen h i n).preimage hm).measurableSet)
  convert! he using 1
  ext p
  exact ⟨fun hp => ⟨hp.1,hp.2.1,lineStrip (h.positive _) hp.1,hp.2.2⟩,
    fun hp => ⟨hp.1,hp.2.1,hp.2.2.2⟩⟩

theorem lateLimit {T : Table} (h : Valid T) (i : Fin T.n) :
    Tendsto (fun n => volume (late T i n)) atTop (𝓝 0) := by
  have hm : Antitone (late T i) := by
    rintro n m hn p ⟨hp,hx,w,hw,hr⟩
    exact ⟨hp,hx,w,hn.trans hw,hr⟩
  have hf : volume (late T i 0) ≠ ⊤ := by
    let K := Set.Icc 0 (2*Real.pi) ×ˢ Set.Icc (-(T.rad i)) (T.rad i)
    have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hs : late T i 0 ⊆ K := by
      rintro p ⟨hp,hx,_⟩
      have hd := abs_lt.mp (show |p.2| < T.rad i from hp)
      exact ⟨⟨hx.1,hx.2.le⟩,hd.1.le,hd.2.le⟩
    exact ((measure_mono hs).trans_lt hk.measure_lt_top).ne
  have he : (⋂ n, late T i n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_,_,w,_,hw⟩ := Set.mem_iInter.mp hp 0
    obtain ⟨_,_,l,hl,hr⟩ := Set.mem_iInter.mp hp (w.length+1)
    have ht := wordLengthEq h hw hr
    omega
  have ht := tendsto_measure_iInter_atTop
    (fun n => (lateMeasurable h i n).nullMeasurableSet) hm ⟨0,hf⟩
  rw [he,measure_empty] at ht
  exact ht

theorem rayAppend {T : Table} {p v q u : Plane} {w l : List (Wall T)}
    (ha : arrive T q u w p v) (he : ray T l q u) : ray T (w ++ l) p v := by
  induction w generalizing p v with
  | nil =>
    rw [arrive] at ha
    rwa [List.nil_append,ha.1,ha.2]
  | cons i w ih =>
    rw [arrive] at ha
    obtain ⟨t,ht,hc,hh,ha⟩ := ha
    rw [List.cons_append,ray]
    exact ⟨t,ht,hc,hh,ih ha⟩

theorem pastVector {T : Table} (h : Valid T) (i : Fin T.n) (z : XY) :
    (wall T (.inr i)).reflect (contact T i z) (-vec z.1) = -vec z.2 := by
  have ht := undoReflect h (.inr i) (contact T i z) (vecNorm z.2)
  rwa [diskReflect h i z] at ht

theorem visitBackward {T : Table} (h : Valid T) {i j : Fin T.n} {z u : XY} {n : ℕ}
    (hz : z ∈ past T i) (hv : visit T i z n j u) :
    ∃ w : List (Wall T), n ≤ w.length ∧ ray T w (contact T j u) (-vec u.2) := by
  induction n generalizing j u with
  | zero =>
    rw [visit] at hv
    obtain ⟨rfl,rfl⟩ := hv
    obtain ⟨w,hw⟩ := hz.2
    exact ⟨w,Nat.zero_le _,hw⟩
  | succ n ih =>
    rw [visit] at hv
    obtain ⟨k,v,hv,_,l,ha⟩ := hv
    obtain ⟨w,hw,he⟩ := ih hv
    have ht := reverseArrival h (intoPast h k (visitPasses h hz.1 hv).1) (vecNorm _) ha
    rw [pastVector h,pastVector h] at ht
    refine ⟨_,?_,rayAppend ht he⟩
    simp only [List.length_append,List.length_map,List.length_reverse,List.length_cons,List.length_nil]
    omega

theorem wrapSection {T : Table} (h : Valid T) (j : Fin T.n) {u : XY} (hu : u ∈ strip) :
    ∃ v ∈ strip, v.1 ∈ Set.Ico 0 (2*Real.pi) ∧ contact T j v = contact T j u ∧ vec v.1 = vec u.1 := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*Real.pi by positivity) u.1 0
  let p := liftBy (-k) (sectionLine T j u)
  have hp : p ∈ cylinder (T.rad j) := by
    change |offset T j u + 0| < T.rad j
    rw [add_zero]
    exact radiusBound h j hu
  refine ⟨fromLine (T.rad j) p,lineStrip (h.positive j) hp,?_,?_,
    (liftSame T j (-k) (sectionLine T j u)).2⟩
  · change u.1 + ((-k : ℤ) : ℝ)*(2*Real.pi) ∈ _
    simpa only [Int.cast_neg,neg_mul,← sub_eq_add_neg,zsmul_eq_mul,zero_add] using hk
  · rw [← lineLaunch h j hp]
    exact (liftSame T j (-k) (sectionLine T j u)).1.trans (launchContact h j hu)

theorem lastVisit {T : Table} (h : Valid T) {i : Fin T.n} {z : XY} {n : ℕ}
    (hn : 0 < n) (hz : z ∈ surviving T i n) :
    ∃ j u, visit T i z n j u ∧ sectionLine T j u ∈ late T j n := by
  obtain ⟨hz,j,u,hv⟩ := hz
  obtain ⟨v,hu,hx,he,hf⟩ := wrapSection h j (visitPasses h hz.1 hv).1
  have hv' : visit T i z n j v := by
    cases n with
    | zero => omega
    | succ n =>
      rw [visit] at hv ⊢
      obtain ⟨k,w,hw,_,l,ha⟩ := hv
      exact ⟨k,w,hw,hu,l,by rwa [he,hf]⟩
  refine ⟨j,v,hv',radiusBound h j hu,hx,?_⟩
  rw [fromSection h _ hu]
  exact visitBackward h hz hv'

theorem sumZero {α : Type*} (I : Finset α) {a : α → ℕ → ENNReal}
    (ha : ∀ i ∈ I, Tendsto (a i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ I, a i n) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum I ha

theorem localSurvival {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    (i : Fin T.n) {X V : Set XY} (hk : IsCompact X) (hs : X ⊆ strip) (hv : V ⊆ X)
    (hw : ∀ x ∈ V, ∀ y ∈ V, |x.1-y.1| < Real.pi) :
    Tendsto (fun n => volume (V ∩ surviving T i n)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hc⟩ := localCost h D i hk hs hv hw
  let B := fun j n => ENNReal.ofReal M * volume (late T j n)
  have hb (j : Fin T.n) : Tendsto (B j) atTop (𝓝 0) := by
    simpa only [mul_zero,B] using ENNReal.Tendsto.const_mul (lateLimit h j)
      (Or.inr (ENNReal.ofReal_ne_top (r := M)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (sumZero (a := B) Finset.univ (fun j _ => hb j)) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let E := fun j => {z ∈ V | ∃ u, visit T i z n j u ∧ sectionLine T j u ∈ late T j n}
  have hu : V ∩ surviving T i n ⊆ ⋃ j, E j := by
    rintro z ⟨hz,hz'⟩
    obtain ⟨j,hj⟩ := lastVisit h hn hz'
    exact Set.mem_iUnion.mpr ⟨j,hz,hj⟩
  exact (measure_mono hu).trans ((measure_iUnion_fintype_le volume E).trans
    (Finset.sum_le_sum fun j _ => hc n j (late T j n)))

theorem survivingLimit {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    (i : Fin T.n) {X : Set XY} (hk : IsCompact X) (hs : X ⊆ strip) :
    Tendsto (fun n => volume (X ∩ surviving T i n)) atTop (𝓝 0) := by
  let V := fun p : XY => {x : XY | |x.1-p.1| < Real.pi/2}
  have ho (p : XY) : IsOpen (V p) := isOpen_lt (by fun_prop) continuous_const
  have hu : X ⊆ ⋃ p, V p := fun p _ => Set.mem_iUnion.mpr ⟨p,by
    change |p.1-p.1| < Real.pi/2
    rw [sub_self,abs_zero]
    positivity⟩
  obtain ⟨I,hI⟩ := hk.elim_finite_subcover V ho hu
  let E := fun p n => (X ∩ V p) ∩ surviving T i n
  have hm (p : XY) : Tendsto (fun n => volume (E p n)) atTop (𝓝 0) := by
    refine localSurvival h D i hk hs Set.inter_subset_left ?_
    rintro x ⟨_,hx⟩ y ⟨_,hy⟩
    obtain ⟨hx₁,hx₂⟩ := abs_lt.mp (show |x.1-p.1| < Real.pi/2 from hx)
    obtain ⟨hy₁,hy₂⟩ := abs_lt.mp (show |y.1-p.1| < Real.pi/2 from hy)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (sumZero (a := fun p n => volume (E p n)) I (fun p _ => hm p)) (fun _ => bot_le) ?_
  intro n
  apply le_trans _ (measure_biUnion_finset_le I (fun p => E p n))
  apply measure_mono
  rintro z ⟨hz,hz'⟩
  obtain ⟨p,hp,hv⟩ := Set.mem_iUnion₂.mp (hI hz)
  exact Set.mem_iUnion₂.mpr ⟨p,hp,⟨hz,hv⟩,hz'⟩

theorem chooseHorizons {a : ℕ → ENNReal} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ N : ℕ → ℕ, (∀ n, 0 < N n) ∧ (∑' n, a (N n)) ≠ ⊤ := by
  have e (n : ℕ) : ∃ k : ℕ, 0 < k ∧ a k < (2⁻¹ : ENNReal)^n := by
    have h : (0 : ENNReal) < 2⁻¹ ^ n := ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) _
    exact ((eventually_gt_atTop (0 : ℕ)).and (ha.eventually (gt_mem_nhds h))).exists
  choose N hn he using e
  refine ⟨N,hn,ne_of_lt ((ENNReal.tsum_le_tsum (fun i => (he i).le)).trans_lt ?_)⟩
  rw [ENNReal.tsum_geometric_two]
  norm_num

def continuation (T : Table) (i : Fin T.n) (U : Set XY) (K ρ r : ℝ) : Prop :=
  ∀ C : Course T, C.disk 0 = i → ∀ n, 0 < n →
    ∀ z ∈ U ∪ reversed '' U, z ∈ C.domain n → stable T i z K ρ r → C.Continues n z r

def stableStart (T : Table) (i : Fin T.n) (U : Set XY) (K ρ r : ℝ) : Set XY :=
  {z ∈ U ∪ reversed '' U | stable T i z K ρ r}

theorem Bounds.starts {T : Table} {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q) :
    ∃ X, IsCompact X ∧ X ⊆ strip ∧ U ∪ reversed '' U ⊆ X := by
  have hr : Continuous reversed := by unfold reversed; fun_prop
  refine ⟨closure U ∪ reversed '' closure U,H.region.1.union (H.region.1.image hr),?_,?_⟩
  · rintro _ (hz|⟨z,hz,rfl⟩)
    · exact H.region.2 hz
    exact reverseStrip (H.region.2 hz)
  exact Set.union_subset_union subset_closure (Set.image_mono subset_closure)

theorem nonescapingCourse {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q r : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (hr : 0 ≤ r) {y : XY} (hy : y ∈ stableStart T i U K ρ r) (he : y ∉ escape T i) (n : ℕ) :
    ∃ C : Course T, C.disk 0 = i ∧ y ∈ C.domain n := by
  obtain ⟨_,_,hs,hu⟩ := H.starts
  obtain ⟨hp,_,hk,_⟩ := H.constants
  obtain ⟨C,rfl,m,hm,ht⟩ := finiteCourse h D (hs (hu hy.1)) hy.2 hk.le hp.le hr n
  rcases ht with rfl|⟨w,hw⟩
  · exact ⟨C,rfl,hm⟩
  let p := sectionLine T (C.disk 0) y
  have hh := hw (C.follow m p).2 (by rw [sub_self,abs_zero]; positivity)
  change block T (C.disk m) (C.follow m p).1 (C.follow m p).2 w none at hh
  rw [block,lineLaunch h _ (C.inside D (p := p) (n := m) hm.2 m le_rfl)] at hh
  exact (he ⟨hm.1,visitEscape (C.visits h D hm.1 hm.2 m le_rfl) ⟨w.map Sum.inl,hh⟩⟩).elim

theorem stableGraph {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q r : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    (hr : 0 ≤ r) (hc : continuation T i U K ρ r) {y : XY}
    (hy : y ∈ stableStart T i U K ρ r) (he : y ∉ escape T i) {n : ℕ} (hn : 0 < n) :
    ∃ f, graphOn q r y f ∧ ∀ s : ℝ, |s| ≤ r →
      let x := pointOn false y f s
      slideRelation T i K ρ r s n x y ∧ dist x y ≤ r ∧ ∃ j u, visit T i x n j u := by
  obtain ⟨C,rfl,hm⟩ := nonescapingCourse h H D hr hy he n
  obtain ⟨I,f,hg,hb,hf⟩ := C.fullArc h H D hm (hc C rfl n hn y hy.1 hm hy.2)
  refine ⟨f,hf,?_⟩
  intro s hs
  have ht : |y.2+s-y.2| ≤ r := by rwa [add_sub_cancel_left]
  have hi : y.2+s ∈ I := hb (by rwa [Metric.mem_closedBall,Real.dist_eq])
  have hx := hg.1.inside _ hi
  refine ⟨⟨hy.2,rfl,C,rfl,I,f,hg,hi,rfl⟩,?_,_,_,C.visits h D hx.1 hx.2 n le_rfl⟩
  have hq : q ≤ 1 := by
    have hd := H.gap
    have hR := zero_lt_one.trans_le H.large
    rw [H.slope,div_le_iff₀ (by positivity)]
    linarith
  have hw := hf.2 _ y.2 ht (by rwa [sub_self,abs_zero])
  rw [hf.1] at hw
  exact coordDiff.mpr ⟨hw.trans ((mul_le_of_le_one_left (abs_nonneg _) hq).trans ht),ht⟩

theorem forwardSlides {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q) (D : Atlas T d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), continuation T i U K ρ r →
      slides (escape T i) (past T i) (stableStart T i U K ρ r) false q r := by
  obtain ⟨X,hk,hs,hu⟩ := H.starts
  obtain ⟨δ,hδ,hδ'⟩ := hk.exists_cthickening_subset_open stripOpen hs
  let Y := Metric.cthickening δ X
  have ht := survivingLimit h D i (X := Y) hk.cthickening hδ'
  let M := ENNReal.ofReal (2*slideFactor R d ρ)
  have hm : M ≠ ⊤ := ENNReal.ofReal_ne_top
  have hl : Tendsto (fun n => M * volume (Y ∩ surviving T i n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht (Or.inr hm)
  obtain ⟨N,hN,hN'⟩ := chooseHorizons hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hr hδr hr'
  have hr₀ : 0 ≤ r := le_of_lt (show 0 < r from hr)
  intro hc
  let V := stableStart T i U K ρ r
  choose! f hf hg using fun y (hy : y ∈ V) (he : y ∉ escape T i) n =>
    stableGraph h H D hr₀ hc hy he (hN n)
  refine ⟨f,hf,?_⟩
  intro s hsr
  apply ne_of_lt
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) (lt_top_iff_ne_top.mpr hN')
  intro n
  have hcost := (slideCharts h H D (N n) (show r < 1 from hr').le hsr).cost
    (by unfold slideFactor; positivity) (Y ∩ surviving T i (N n))
  refine le_trans (measure_mono ?_) hcost
  rintro y ⟨hy,he,hx⟩
  obtain ⟨hrel,hd,hv⟩ := hg y hy he n s hsr
  exact ⟨_,⟨Metric.mem_cthickening_of_dist_le _ _ _ X (hu hy.1)
    (hd.trans (show r < δ from hδr).le),hx,hv⟩,hrel⟩

theorem reversePast {T : Table} {i : Fin T.n} {z : XY} (hz : z ∈ escape T i) :
    reversed z ∈ past T i := by
  have hv : -vec (reversed z).2 = vec z.1 := by
    change -vec (z.1+3*Real.pi) = _
    rw [show z.1+3*Real.pi = z.1+Real.pi+2*Real.pi by ring]
    have he : vec (z.1+Real.pi+2*Real.pi) = vec (z.1+Real.pi) := by
      simp [vec,Real.sin_add_two_pi,Real.cos_add_two_pi]
    rw [he,vecPi,neg_neg]
  refine ⟨reverseStrip hz.1,?_⟩
  rw [reverseContact,hv]
  exact hz.2

theorem oppositePoint (z : XY) (f : ℝ → ℝ) (s : ℝ) :
    reversed (pointOn true z (oppositeGraph f) s) = pointOn false (reversed z) f s := by
  change (f (z.1+s+3*Real.pi)-Real.pi+Real.pi,z.1+s+3*Real.pi) =
    (f (z.1+3*Real.pi+s),z.1+3*Real.pi+s)
  rw [sub_add_cancel,add_right_comm z.1 s]

theorem reverseLaw : MeasurePreserving reversed volume volume :=
  (measurePreserving_add_right volume ((Real.pi,3*Real.pi) : XY)).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))

theorem bothSlides {T : Table} {i : Fin T.n} {U : Set XY} {K ρ q r : ℝ}
    (h : slides (escape T i) (past T i) (stableStart T i U K ρ r) false q r) (b : Bool) :
    slides (escape T i) (past T i) (U ∩ good T i K ρ b r) b q r := by
  obtain ⟨f,hf,hc⟩ := h
  cases b
  · have hh (z : XY) (hz : z ∈ U ∩ good T i K ρ false r) :
        z ∈ stableStart T i U K ρ r := ⟨Or.inl hz.1,hz.2.2.2⟩
    refine ⟨f,fun z hz => hf _ (hh z hz),?_⟩
    intro s hs
    apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) (lt_top_iff_ne_top.mpr (hc _ hs))
    exact fun n => measure_mono fun z hz => ⟨hh z hz.1,hz.2⟩
  have hh (z : XY) (hz : z ∈ U ∩ good T i K ρ true r) (he : z ∉ escape T i) :
      reversed z ∈ stableStart T i U K ρ r ∧ reversed z ∉ escape T i :=
    ⟨⟨Or.inr ⟨z,hz.1,rfl⟩,hz.2.2.2⟩,fun h' => he (hz.2.2.1.mpr (reverseEscape.mp h'))⟩
  refine ⟨fun z n => oppositeGraph (f (reversed z) n),?_,?_⟩
  · intro z hz he n
    exact oppositeOn (hf _ (hh z hz he).1 (hh z hz he).2 n)
  intro s hs
  apply ne_of_lt
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) (lt_top_iff_ne_top.mpr (hc _ hs))
  intro n
  refine le_trans (measure_mono ?_) (reverseLaw.measure_preimage_le _)
  rintro z ⟨hz,he,hp⟩
  obtain ⟨ha,hb⟩ := hh z hz he
  refine ⟨ha,hb,?_⟩
  rw [← oppositePoint]
  exact reversePast hp

theorem finiteSlides {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q) (D : Atlas T d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b,
      slides (escape T i) (past T i) (U ∩ good T i K ρ b r) b q r := by
  filter_upwards [forwardSlides h H D,Course.boundary h H D] with r hf hc
  exact bothSlides (hf hc)

def unstableSet (T : Table) (i : Fin T.n) (K ρ r : ℝ) : Set XY :=
  {z | ¬ stable T i z K ρ r}

def slopeBound (q : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ y t, |f y-f t| ≤ q*|y-t|

def graphCover (X : Set XY) (q A : ℝ) (B : ℝ → Set XY) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset (ℝ → ℝ), (∀ f ∈ F, slopeBound q f) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ V : Set XY, volume V ≤ ENNReal.ofReal (ε*r) ∧
      ∀ z ∈ X, z ∈ B r → z ∈ V ∨ ∃ f ∈ F, |z.1-f z.2| ≤ A*r

theorem bandPair {V W : Set XY} {ε r : ℝ} (he : 0 < ε) (hr : 0 < r)
    (hv : volume V ≤ ENNReal.ofReal (ε/2*r)) (hw : volume W ≤ ENNReal.ofReal (ε/2*r)) :
    volume (V ∪ W) ≤ ENNReal.ofReal (ε*r) := by
  refine (measure_union_le V W).trans ((add_le_add hv hw).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem graphCover.union {X : Set XY} {q A : ℝ} {B C : ℝ → Set XY}
    (hb : graphCover X q A B) (hc : graphCover X q A C) :
    graphCover X q A (fun r => B r ∪ C r) := by
  classical
  intro ε he
  obtain ⟨F,hF,hv⟩ := hb _ (half_pos he)
  obtain ⟨G,hG,hw⟩ := hc _ (half_pos he)
  refine ⟨F ∪ G,fun f hf => (Finset.mem_union.mp hf).elim (hF f) (hG f),?_⟩
  filter_upwards [hv,hw,self_mem_nhdsWithin] with r hv' hw' hr
  obtain ⟨V,hV,hv⟩ := hv'
  obtain ⟨W,hW,hw⟩ := hw'
  refine ⟨V ∪ W,bandPair he hr hV hW,?_⟩
  rintro z hz (hh|hh)
  · rcases hv z hz hh with h|⟨f,hf,h⟩
    · exact Or.inl (Or.inl h)
    exact Or.inr ⟨f,Finset.mem_union.mpr (Or.inl hf),h⟩
  rcases hw z hz hh with h|⟨f,hf,h⟩
  · exact Or.inl (Or.inr h)
  exact Or.inr ⟨f,Finset.mem_union.mpr (Or.inr hf),h⟩

theorem graphCover.finite {ι : Type} {X : Set XY} {q A : ℝ}
    {E : ι → ℝ → Set XY} (he : ∀ i, graphCover X q A (E i)) (I : Finset ι) :
    graphCover X q A (fun r => ⋃ i ∈ I, E i r) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro ε _
    refine ⟨∅,by simp,?_⟩
    filter_upwards with r
    exact ⟨∅,by simp,by simp⟩
  | @insert i I _ ih =>
    simpa only [Finset.set_biUnion_insert] using (he i).union ih

theorem graphCover.collect {ι : Type} [Countable ι] {X : Set XY} {q A : ℝ}
    {E : ι → ℝ → Set XY} {B : ℝ → Set XY} {c : ι → ENNReal}
    (he : ∀ i, graphCover X q A (E i)) (hc : (∑' i, c i) ≠ ⊤)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, volume (X ∩ E i r) ≤ c i * ENNReal.ofReal r)
    (hu : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume ((X ∩ B r) \ ⋃ i, E i r) = 0) :
    graphCover X q A B := by
  classical
  intro ε hε
  have hp := half_pos hε
  obtain ⟨I,hI⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hc).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hp))).exists
  change (∑' i : {i // i ∉ I}, c i.val) < ENNReal.ofReal (ε/2) at hI
  obtain ⟨F,hF,hv⟩ := graphCover.finite he I _ hp
  refine ⟨F,hF,?_⟩
  filter_upwards [hv,hb,hu,self_mem_nhdsWithin] with r hv' hb' hu' hr
  obtain ⟨V,hV,hs⟩ := hv'
  let W := ⋃ i : {i // i ∉ I}, X ∩ E i.val r
  let N := (X ∩ B r) \ ⋃ i, E i r
  have hW : volume W ≤ ENNReal.ofReal (ε/2*r) := by
    rw [ENNReal.ofReal_mul hp.le]
    refine (measure_iUnion_le (fun i : {i // i ∉ I} => X ∩ E i.val r)).trans ?_
    refine (ENNReal.tsum_le_tsum (fun i : {i // i ∉ I} => hb' i.val)).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left hI.le _
  refine ⟨(V ∪ W) ∪ N,?_,?_⟩
  · exact (measure_union_le _ _).trans (by
      have hN : volume N = 0 := hu'
      rw [hN,add_zero]
      exact bandPair hε hr hV hW)
  intro z hz hz'
  by_cases h : z ∈ ⋃ i, E i r
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    by_cases hm : i ∈ I
    · exact (hs z hz (Set.mem_iUnion₂.mpr ⟨i,hm,hi⟩)).imp_left fun h => Or.inl (Or.inl h)
    exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨i,hm⟩,hz,hi⟩)))
  exact Or.inl (Or.inr ⟨⟨hz,hz'⟩,h⟩)

theorem slopeBound.continuous {q : ℝ} {f : ℝ → ℝ} (hf : slopeBound q f) : Continuous f := by
  have hl : LipschitzWith q.toNNReal f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact (hf x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
  exact hl.continuous

theorem slopeBound.trim {q A ε : ℝ} {X C : Set XY} {f : ℝ → ℝ}
    (hf : slopeBound q f) (ha : 0 < A) (he : 0 < ε) (hk : IsCompact X) (hc : IsCompact C) :
    ∃ S, IsCompact S ∧ narrow q S ∧ Disjoint S C ∧
      ∀ r : ℝ, 0 < r → ∃ V : Set XY, volume V ≤ ENNReal.ofReal (ε*r) ∧
        ∀ z ∈ X, |z.1-f z.2| ≤ A*r → z ∈ V ∨ z ∈ tube (A*r) S ∨ z ∈ tube (A*r) C := by
  let g := fun y => (f y,y)
  have hg : Continuous g := hf.continuous.prodMk continuous_id
  let J := (Prod.snd '' X) \ g ⁻¹' C
  have hm : MeasurableSet J :=
    (hk.image continuous_snd).measurableSet.diff (hc.measurableSet.preimage hg.measurable)
  have hj : volume J ≠ ⊤ := ((measure_mono (show J ⊆ Prod.snd '' X from Set.sdiff_subset)).trans_lt
    (hk.image continuous_snd).measure_lt_top).ne
  have hd : 0 < ε/(2*A) := by positivity
  obtain ⟨K,hK,hk',hs⟩ := hm.exists_isCompact_sdiff_lt hj (ENNReal.ofReal_pos.mpr hd).ne'
  refine ⟨g '' K,hk'.image hg,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
    exact hf x y
  · apply Set.disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact (hK hy).2
  intro r hr
  let W := {p : XY | p.1 ∈ J \ K ∧ |p.2-f p.1| ≤ A*r}
  refine ⟨orient true ⁻¹' W,?_,?_⟩
  · refine (orientArea true W).trans ((graphBand f hf.continuous.measurable (J \ K) (A*r)).trans ?_)
    calc
      _ ≤ ENNReal.ofReal (ε/(2*A)) * ENNReal.ofReal (2*(A*r)) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul hd.le]
        congr 1
        field_simp
  intro z hz hz'
  have ht : dist z (g z.2) ≤ A*r := by
    apply coordDiff.mpr
    exact ⟨hz',show |z.2-z.2| ≤ _ by rw [sub_self,abs_zero]; positivity⟩
  by_cases h : g z.2 ∈ C
  · exact Or.inr (Or.inr ⟨_,h,ht⟩)
  by_cases h' : z.2 ∈ K
  · exact Or.inr (Or.inl ⟨_,⟨z.2,h',rfl⟩,ht⟩)
  exact Or.inl ⟨⟨⟨⟨z,hz,rfl⟩,h⟩,h'⟩,hz'⟩

theorem separateGraphs {X : Set XY} {q A : ℝ} (hk : IsCompact X) (ha : 0 < A)
    (F : Finset (ℝ → ℝ)) (hf : ∀ f ∈ F, slopeBound q f) (ε : ℝ) (he : 0 < ε) :
    ∃ G : Finset (Set XY), (∀ S ∈ G, IsCompact S ∧ narrow q S) ∧
      (∀ S ∈ G, ∀ T ∈ G, S ≠ T → Disjoint S T) ∧
      ∀ r : ℝ, 0 < r → ∃ V : Set XY, volume V ≤ ENNReal.ofReal (ε*r) ∧
        ∀ z ∈ X, (∃ f ∈ F, |z.1-f z.2| ≤ A*r) → z ∈ V ∨ ∃ S ∈ G, z ∈ tube (A*r) S := by
  classical
  induction F using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨∅,by simp,by simp,fun r _ => ⟨∅,by simp,by simp⟩⟩
  | @insert f F _ ih =>
    obtain ⟨G,hG,hd,hv⟩ := ih (fun g hg => hf g (Finset.mem_insert_of_mem hg)) _ (half_pos he)
    let C := ⋃ S ∈ G, S
    have hc : IsCompact C := G.isCompact_biUnion fun S hS => (hG S hS).1
    obtain ⟨P,hP,hp,hpc,hw⟩ := (hf f (Finset.mem_insert_self _ _)).trim ha (half_pos he) hk hc
    have hd' (S : Set XY) (hS : S ∈ G) : Disjoint P S :=
      hpc.mono_right (fun x hx => Set.mem_iUnion₂.mpr ⟨S,hS,hx⟩)
    refine ⟨insert P G,?_,?_,?_⟩
    · intro S hS
      rcases Finset.mem_insert.mp hS with rfl|h
      · exact ⟨hP,hp⟩
      exact hG S h
    · intro S hS T hT hne
      rcases Finset.mem_insert.mp hS with rfl|hS'
      · exact hd' _ ((Finset.mem_insert.mp hT).resolve_left (Ne.symm hne))
      rcases Finset.mem_insert.mp hT with rfl|hT'
      · exact (hd' _ hS').symm
      exact hd S hS' T hT' hne
    intro r hr
    obtain ⟨V,hV,hv⟩ := hv r hr
    obtain ⟨W,hW,hw⟩ := hw r hr
    refine ⟨V ∪ W,bandPair he hr hV hW,?_⟩
    rintro z hz ⟨g,hg,hh⟩
    rcases Finset.mem_insert.mp hg with rfl|hh'
    · rcases hw z hz hh with h|h|⟨p,hp',h⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨_,Finset.mem_insert_self _ _,h⟩
      obtain ⟨S,hS,hs⟩ := Set.mem_iUnion₂.mp hp'
      exact Or.inr ⟨S,Finset.mem_insert_of_mem hS,p,hs,h⟩
    rcases hv z hz ⟨g,hh',hh⟩ with h|⟨S,hS,h⟩
    · exact Or.inl (Or.inl h)
    exact Or.inr ⟨S,Finset.mem_insert_of_mem hS,h⟩

def approach (T : Table) (Q : Plane) : List (Fin T.k) → Plane → ℝ → Prop
  | [], p, x => ∃ t : ℝ, 0 < t ∧ (∀ s : ℝ, 0 < s → s < t → clear T (p+s • vec x)) ∧
      Q = p+t • vec x
  | k :: w, p, x => ∃ t : ℝ, 0 < t ∧ (∀ s : ℝ, 0 < s → s < t → clear T (p+s • vec x)) ∧
      hit T (.inl k) (p+t • vec x) (vec x) ∧
      approach T Q w (p+t • vec x) (2*slant (T.b k-T.a k)-x)

def markCenter (T : Table) (s : Bool) : Wall T → Plane
  | .inl k => if s then T.a k else T.b k
  | .inr j => T.c j

def markRadius (T : Table) (s : Bool) : Wall T → ℝ
  | .inl _ => 0
  | .inr j => if s then T.rad j else -T.rad j

def mark (T : Table) (l : Wall T) (s : Bool) (y : ℝ) : Plane :=
  markCenter T s l + markRadius T s l • vec (y+Real.pi/2)

def touches (T : Table) (w : List (Fin T.k)) (l : Wall T) (s : Bool) (p : Plane) (x : ℝ) : Prop :=
  approach T (mark T l s (wordAngle T w x)) w p x

def ordinary (T : Table) (x : ℝ) : Prop :=
  ∀ w k, wedge (vec (wordAngle T w x)) (T.b k-T.a k) ≠ 0

def regularBlock (T : Table) (i : Fin T.n) (x b : ℝ) : Prop :=
  ∃ w j, block T i x b w j

def occurrence (T : Table) (i : Fin T.n) (k : Fin T.k) (w : List (Fin T.k)) : Set XY :=
  {p ∈ cylinder (T.rad i) | ∃ Q, approach T Q w (rayPoint T i p) p.1 ∧
    hit T (.inl k) Q (vec (wordAngle T w p.1))}

abbrev CutLabel (T : Table) := Option (List (Fin T.k) × Wall T) × Bool

def cutDomain (T : Table) (i : Fin T.n) (M : ℝ) (l : CutLabel T) : Set ℝ :=
  {x | |x| ≤ M ∧ match l.1 with
    | none => True
    | some (w,j) => ∃ b, |b| < T.rad i ∧ touches T w j l.2 (launchAt T i x b) x}

def cutValue (T : Table) (i : Fin T.n) (l : CutLabel T) (x : ℝ) : ℝ :=
  match l.1 with
  | none => markRadius T l.2 (.inr i)
  | some (w,j) => parity w * (markRadius T l.2 j -
      wedge (vec (wordAngle T w x)) (wordImage T w (T.c i) - markCenter T l.2 j))

theorem approach.motion {T : Table} (h : Valid T) {Q p : Plane} {w : List (Fin T.k)}
    {x d : ℝ} (ha : approach T Q w p x)
    (hg : ∀ j t, 0 < t → p+t • vec x ∈ solid (wall T j) → d ≤ t)
    {j : Wall T} (hq : Q ∈ solid (wall T j)) :
    ∃ L : ℝ, 0 < L ∧ d ≤ L ∧ Q = wordImage T w p + L • vec (wordAngle T w x) := by
  induction w generalizing p x d with
  | nil =>
    rw [approach] at ha
    obtain ⟨t,ht,_,rfl⟩ := ha
    exact ⟨t,ht,hg j t ht hq,rfl⟩
  | cons k w ih =>
    rw [approach] at ha
    obtain ⟨t,ht,_,hh,ha⟩ := ha
    have hf : reflectSpot T k (p+t • vec x) = p+t • vec x :=
      flipFixed (h.length k) hh.1
    rw [reflectRay h] at hf
    obtain ⟨L,hL,_,he⟩ := ih (d := 0) ha (fun _ _ ht' _ => ht'.le)
    refine ⟨t+L,add_pos ht hL,by linarith [hg _ _ ht (hitSolid hh)],?_⟩
    rw [he,← hf,wordRay h,wordImage,wordAngle,add_smul,add_assoc]
    rfl

theorem approach.back {T : Table} (h : Valid T) {Q p : Plane} {w : List (Fin T.k)}
    {x : ℝ} {j : Wall T} (ha : approach T Q w p x) (hp : hit T j p (-vec x)) :
    arrive T p ((wall T j).reflect p (-vec x)) (w.reverse.map Sum.inl ++ [j])
      Q (-vec (wordAngle T w x)) := by
  induction w generalizing p x j with
  | nil =>
    rw [approach] at ha
    obtain ⟨t,ht,hc,rfl⟩ := ha
    simp only [List.reverse_nil,List.map_nil,List.nil_append,wordAngle,arrive]
    refine ⟨t,ht,backRun hc,?_⟩
    rw [backEnd]
    exact ⟨hp,rfl,rfl⟩
  | cons k w ih =>
    rw [approach] at ha
    obtain ⟨t,ht,hc,hh,ha⟩ := ha
    have hb := hitBack hh
    rw [reflectVel h] at hb
    have he := ih ha hb
    have hu := undoReflect h (.inl k) (p+t • vec x) (vecNorm x)
    rw [reflectVel h,reflectAngle] at hu
    rw [hu] at he
    have hd : arrive T p ((wall T j).reflect p (-vec x)) [j] (p+t • vec x) (-vec x) := by
      rw [arrive]
      refine ⟨t,ht,backRun hc,?_⟩
      rw [backEnd,arrive]
      exact ⟨hp,rfl,rfl⟩
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,wordAngle,
      List.append_assoc,List.cons_append,List.nil_append] using extendArrival he hd

theorem aeOffsetLevel (o : Plane) (e : ℝ) :
    ∀ᵐ x : ℝ, wedge (vec x) o = e → ⟪vec x,o⟫_ℝ = 0 := by
  let S := {x : ℝ | wedge (vec x) o = e ∧ ⟪vec x,o⟫_ℝ ≠ 0}
  have hd : IsDiscrete S := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    have hi := (offsetDeriv o x).eventually_left_inverse (neg_ne_zero.mpr hx.2)
    obtain ⟨U,hu,ho,hx'⟩ := mem_nhds_iff.mp hi
    refine ⟨U,ho,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨hx',hx⟩)⟩
    rintro t ⟨ht,ht'⟩
    have he := hu ht
    have he' := hu hx'
    change t = x
    exact he.symm.trans ((congrArg _ (ht'.1.trans hx.1.symm)).trans he')
  have hc := (HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete hd
  rw [ae_iff]
  exact measure_mono_null (fun x hx => by
    change ¬ (_ → _) at hx
    exact _root_.not_imp.mp hx) (hc.measure_zero volume)

theorem aeOrdinary {T : Table} (h : Valid T) : ∀ᵐ x : ℝ, ordinary T x := by
  apply ae_all_iff.mpr
  intro w
  apply ae_all_iff.mpr
  intro k
  filter_upwards [(angleLaw T w).quasiMeasurePreserving.ae
    (aeOffsetLevel (T.b k-T.a k) 0)] with x hx
  intro he
  have ht := lineComponents (wordAngle T w x) (T.b k-T.a k)
  rw [hx he,he] at ht
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (h.length k).symm)
  nlinarith

theorem shiftedWords (T : Table) (w : List (Fin T.k)) (M : ℝ) :
    ∃ k : ℤ, ∀ x : ℝ, |x| ≤ M → |wordAngle T w x+(k:ℝ)*(2*Real.pi)| ≤ M+2*Real.pi := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*Real.pi by positivity)
    (wordAngle T w 0) 0
  rw [Set.mem_Ico,zsmul_eq_mul,zero_add] at hk
  refine ⟨-k,?_⟩
  intro x hx
  have he := wordDelta T w x 0
  rw [Int.cast_neg,neg_mul,abs_le]
  rw [abs_le] at hx
  rcases parityCases w with e|e <;> rw [e] at he <;> constructor <;> linarith [Real.pi_pos]

def backwardWord (T : Table) (i : Fin T.n) (w : List (Fin T.k)) (p v : Plane) : Prop :=
  ∃ q u, arrive T q u (w.reverse.map Sum.inl ++ [Sum.inr i]) p (-v)

theorem reverseCost {α : Type} [MeasureSpace α] [TopologicalSpace α]
    [BorelSpace α] {T : Table} (h : Valid T) (i : Fin T.n)
    (P V : α → Plane) (E : List (Fin T.k) → Set α) (K : Set α) (hk : MeasurableSet K)
    (hf : volume K ≠ ⊤) (F : List (Fin T.k) → α → α)
    (hm : ∀ w, MeasurePreserving (F w) volume volume)
    (hb : ∀ w, ∀ᵐ z, z ∈ E w → F w z ∈ K ∧
      ∀ᶠ y in 𝓝 (F w z), backwardWord T i w (P y) (V y)) :
    (∑' w, volume (E w)) ≠ ⊤ := by
  let G := fun w => K ∩ interior {y | backwardWord T i w (P y) (V y)}
  have hd : Pairwise (fun w l => Disjoint (G w) (G l)) := by
    intro w l hn
    apply Set.disjoint_left.mpr
    rintro y ⟨_,hw⟩ ⟨_,hl⟩
    obtain ⟨q,u,ha⟩ := interior_subset hw
    obtain ⟨q',u',ha'⟩ := interior_subset hl
    have he := congrArg List.reverse (firstArrivalEq h ha ha').2.1
    exact hn (by simpa using he)
  have he (w) : volume (E w) ≤ volume (G w) := by
    refine le_trans (measure_mono_ae ?_) ((hm w).measure_preimage_le (G w))
    filter_upwards [hb w] with z hz
    intro he
    exact ⟨(hz he).1,mem_interior_iff_mem_nhds.mpr (hz he).2⟩
  refine ne_top_of_le_ne_top hf ((ENNReal.tsum_le_tsum he).trans ?_)
  rw [← measure_iUnion (μ := volume) hd (fun _ => hk.inter isOpen_interior.measurableSet)]
  exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)

theorem approach.reverseNear {Y : Type} [TopologicalSpace Y] {T : Table} (h : Valid T)
    {i : Fin T.n} {w : List (Fin T.k)} {p : XY} (hp : p ∈ cylinder (T.rad i))
    {P V : Y → Plane} {z : Y} (hc : ContinuousAt P z) (hv : ContinuousAt V z)
    (hu : ∀ y, ‖V y‖ = 1) (hs : starts T (𝓝 z) P (fun y => -V y) (P z))
    (ha : approach T (P z) w (rayPoint T i p) p.1) (he : V z = vec (wordAngle T w p.1)) :
    ∀ᶠ y in 𝓝 z, backwardWord T i w (P y) (V y) := by
  have hb := ha.back h (linePast h i hp)
  rw [← he] at hb
  have hn : ∀ᶠ y in 𝓝 z, ‖-V y‖ = 1 := Eventually.of_forall fun y => by rw [norm_neg,hu]
  filter_upwards [stableArrival h hc.tendsto hv.tendsto.neg hn hs hb] with y hy
  obtain ⟨u,_,ha'⟩ := hy
  exact ⟨_,_,ha'⟩

theorem supportStarts {Y : Type} {T : Table} (h : Valid T) {k : Fin T.k}
    {l : Filter Y} {P V : Y → Plane} {p v : Plane}
    (hm : p ∈ solid (wall T (.inl k))) (hv : Tendsto V l (𝓝 v))
    (hn : wedge v (T.b k-T.a k) ≠ 0)
    (hp : ∀ y, ∃ r : ℝ, P y = T.a k + r • (T.b k-T.a k)) :
    starts T l P (fun y => -V y) p := by
  intro j hj
  have hj' : j = .inl k := by
    by_contra he
    exact Set.disjoint_left.mp (h.separate j _ he) hj hm
  subst j
  filter_upwards [(wedgeLim hv (tendsto_const_nhds (x := T.b k-T.a k))).eventually
    (eventually_ne_nhds hn)] with y hy
  intro t ht hh
  change P y + t • -V y ∈ segment ℝ (T.a k) (T.b k) at hh
  rw [segment_eq_image' ℝ] at hh
  obtain ⟨r,_,hr⟩ := hh
  obtain ⟨s,hs⟩ := hp y
  apply hy
  rw [hs,smul_neg,← neg_smul,add_assoc,add_right_inj] at hr
  have he := congrArg (fun z => wedge z (T.b k-T.a k)) hr
  apply mul_left_cancel₀ ht.ne'
  simp only [wedge,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul] at he ⊢
  linear_combination he

def slitLocation (T : Table) (i : Fin T.n) (k : Fin T.k) (p : XY) : Plane :=
  T.a k + ((p.2-wedge (vec p.1) (T.a k-T.c i))/wedge (vec p.1) (T.b k-T.a k)) •
    (T.b k-T.a k)

theorem slitLocationEq {T : Table} (h : Valid T) {i : Fin T.n} {k : Fin T.k}
    {p : XY} {Q : Plane} (hh : hit T (.inl k) Q (vec p.1))
    (he : wedge (vec p.1) (Q-T.c i) = p.2) :
    slitLocation T i k p = Q ∧ ContinuousAt (slitLocation T i k) p ∧
    starts T (𝓝 p) (slitLocation T i k) (fun y => -vec y.1) Q := by
  have hn : wedge (vec p.1) (T.b k-T.a k) ≠ 0 :=
    fun e => hh.2 ((wedgeZero (sub_ne_zero.mpr (h.length k).symm)).mp e)
  refine ⟨?_,?_,supportStarts h (hitSolid hh) (vecCont.continuousAt.tendsto.comp
    continuous_fst.continuousAt.tendsto) hn (fun y => ⟨_,rfl⟩)⟩
  · have hq : Q ∈ openSegment ℝ (T.a k) (T.b k) := hh.1
    rw [openSegment_eq_image' ℝ] at hq
    obtain ⟨r,_,hr⟩ := hq
    rw [slitLocation,← hr]
    congr 2
    rw [div_eq_iff hn,← he,← hr]
    simp [wedge]
    ring
  · unfold slitLocation
    exact continuousAt_const.add ((continuousAt_snd.sub (by unfold wedge vec; fun_prop)).div
      (by unfold wedge vec; fun_prop) hn |>.smul continuousAt_const)

theorem countSlits {T : Table} (h : Valid T) (i : Fin T.n) (k : Fin T.k) (M : ℝ) :
    (∑' w, volume {p ∈ occurrence T i k w | |p.1| ≤ M}) ≠ ⊤ := by
  choose m hm using fun w => shiftedWords T w M
  let F := fun w => liftBy (m w) ∘ legMap T i i w
  have hf (w) : MeasurePreserving (F w) volume volume := (liftLaw _).comp (legLaw _ _ _ _)
  obtain ⟨B,hB⟩ := (compactSolid (wall T (.inl k))).exists_bound_of_continuousOn
    (f := fun q => q-T.c i) (by fun_prop)
  let K := Set.Icc (-(M+2*Real.pi)) (M+2*Real.pi) ×ˢ Set.Icc (-B) B
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  refine reverseCost h i (slitLocation T i k) (fun y => vec y.1) _ K hk.measurableSet
    hk.measure_ne_top F hf ?_
  intro w
  apply ae_of_all
  rintro p ⟨⟨hp,Q,ha,hh⟩,hx⟩
  obtain ⟨L,_,_,he⟩ := ha.motion h (d := 0) (fun _ _ ht _ => ht.le) (hitSolid hh)
  have hv : vec (F w p).1 = vec (wordAngle T w p.1) := liftVector _ _
  have hb : wedge (vec (F w p).1) (Q-T.c i) = (F w p).2 := by
    rw [hv]
    change _ = (legMap T i i w p).2 + 0
    rw [add_zero]
    exact (legComponents h i i w hp he).1
  have hq := hB Q (hitSolid hh)
  rw [← hv] at hh
  obtain ⟨he',hc,hs⟩ := slitLocationEq h hh hb
  refine ⟨⟨abs_le.mp (hm w _ hx),abs_le.mp ?_⟩,?_⟩
  · rw [← hb]
    refine le_trans ?_ hq
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs]
    nlinarith only [lineComponents (F w p).1 (Q-T.c i),sq_nonneg ⟪vec (F w p).1,Q-T.c i⟫_ℝ]
  · rw [← he'] at ha hs
    exact approach.reverseNear h hp hc (vecCont.comp continuous_fst).continuousAt
      (fun _ => vecNorm _) hs ha hv

theorem tangentNorm {T : Table} (i : Fin T.n) (s : Bool) (x : ℝ) :
    ‖mark T (.inr i) s x-T.c i‖ = |T.rad i| ∧
    ⟪vec x,mark T (.inr i) s x-T.c i⟫_ℝ = 0 := by
  simp only [mark,markCenter,markRadius,add_sub_cancel_left,norm_smul,vecNorm,mul_one,
    real_inner_smul_right,vecInner,show x-(x+Real.pi/2) = -(Real.pi/2) by ring,Real.cos_neg,
    Real.cos_pi_div_two,mul_zero,Real.norm_eq_abs]
  cases s <;> simp

theorem markSolid {T : Table} (h : Valid T) (j : Wall T) (s : Bool) (x : ℝ) :
    mark T j s x ∈ solid (wall T j) := by
  cases j with
  | inl k =>
    change mark T (.inl k) s x ∈ segment ℝ (T.a k) (T.b k)
    cases s <;> simp [mark,markCenter,markRadius,left_mem_segment,right_mem_segment]
  | inr i =>
    change dist (mark T (.inr i) s x) (T.c i) ≤ T.rad i
    rw [dist_eq_norm,(tangentNorm i s x).1,abs_of_pos (h.positive i)]

theorem diskMissWeak {T : Table} {i : Fin T.n} {p v : Plane}
    (hp : ‖p-T.c i‖ = T.rad i) (hv : ‖v‖ = 1)
    (hh : 0 ≤ ⟪v,p-T.c i⟫_ℝ) {s : ℝ} (hs : 0 < s) :
    p+s • v ∉ solid (wall T (.inr i)) := by
  change ¬ dist (p+s • v) (T.c i) ≤ T.rad i
  rw [← hp,dist_eq_norm,add_sub_right_comm,not_le,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),flightSquare,hv]
  nlinarith only [mul_nonneg hs.le hh,sq_pos_of_pos hs]

theorem markStarts {T : Table} (h : Valid T) (j : Wall T) (s : Bool) {x : ℝ}
    (ho : ∀ k, wedge (vec x) (T.b k-T.a k) ≠ 0) :
    starts T (𝓝 x) (mark T j s) (fun y => -vec y) (mark T j s x) := by
  cases j with
  | inl k =>
    refine supportStarts h (markSolid h _ _ _) (vecCont.tendsto x) (ho k) ?_
    intro y
    cases s
    · exact ⟨1,by simp [mark,markCenter,markRadius]⟩
    · exact ⟨0,by simp [mark,markCenter,markRadius]⟩
  | inr i =>
    intro l hl
    have e : l = .inr i := by
      by_contra he
      exact Set.disjoint_left.mp (h.separate l _ he) hl (markSolid h _ _ _)
    subst l
    apply Eventually.of_forall
    intro y t ht
    obtain ⟨hn,hv⟩ := tangentNorm (T := T) i s y
    rw [abs_of_pos (h.positive i)] at hn
    exact diskMissWeak hn (by rw [norm_neg,vecNorm]) (by rw [inner_neg_left,hv,neg_zero]) ht

theorem markSame {T : Table} (j : Wall T) (s : Bool) {x y : ℝ} (he : vec x = vec y) :
    mark T j s x = mark T j s y := by
  have h₀ : Real.cos x = Real.cos y := by simpa [vec] using congrArg (fun v : Plane => v 0) he
  have h₁ : Real.sin x = Real.sin y := by simpa [vec] using congrArg (fun v : Plane => v 1) he
  simp [mark,vec,Real.cos_add,Real.sin_add,h₀,h₁]

theorem countMark {T : Table} (h : Valid T) (i : Fin T.n) (M : ℝ) (j : Wall T) (s : Bool) :
    (∑' w, volume (cutDomain T i M (some (w,j),s))) ≠ ⊤ := by
  choose m hm using fun w => shiftedWords T w M
  let F := fun w x => wordAngle T w x+(m w:ℝ)*(2*Real.pi)
  have hf (w) : MeasurePreserving (F w) volume volume :=
    (measurePreserving_add_right volume _).comp (angleLaw T w)
  let K := Set.Icc (-(M+2*Real.pi)) (M+2*Real.pi)
  have hk : IsCompact K := isCompact_Icc
  refine reverseCost h i (mark T j s) vec _ K hk.measurableSet hk.measure_ne_top F hf ?_
  intro w
  filter_upwards [aeOrdinary h] with x hx
  rintro ⟨hx',hb⟩
  change ∃ b, |b| < T.rad i ∧ touches T w j s (launchAt T i x b) x at hb
  obtain ⟨b,hb,ha⟩ := hb
  have he : vec (F w x) = vec (wordAngle T w x) := liftVector _ _
  have hc : Continuous (mark T j s) := by unfold mark vec; fun_prop
  refine ⟨abs_le.mp (hm w _ hx'),approach.reverseNear h (p := (x,b)) hb
    (hc.continuousAt) vecCont.continuousAt vecNorm
    (markStarts h j s (fun k => by rw [he]; exact hx w k)) ?_ he⟩
  rw [markSame j s he]
  exact ha

theorem sumOption {α : Type} (f : Option α → ENNReal) (hn : f none ≠ ⊤)
    (hs : (∑' a, f (some a)) ≠ ⊤) : (∑' a, f a) ≠ ⊤ := by
  classical
  rw [ENNReal.tsum_eq_add_tsum_ite none,ENNReal.add_ne_top]
  refine ⟨hn,?_⟩
  have hi : Function.Injective (some : α → Option α) := fun _ _ e => Option.some.inj e
  rw [← hi.tsum_eq (by
    rintro (_|a) ha
    · exact (ha (if_pos rfl)).elim
    · exact ⟨a,rfl⟩)]
  simpa only [reduceCtorEq,if_false] using hs

theorem countCuts {T : Table} (h : Valid T) (i : Fin T.n) (M : ℝ) :
    (∑' l, volume (cutDomain T i M l)) ≠ ⊤ := by
  unfold CutLabel
  rw [ENNReal.tsum_prod',ENNReal.tsum_comm,tsum_fintype,ENNReal.sum_ne_top]
  intro s _
  apply sumOption
  · exact ne_top_of_le_ne_top (isCompact_Icc.measure_ne_top (μ := volume)
      (K := Set.Icc (-M) M)) (measure_mono fun x hx => abs_le.mp hx.1)
  rw [ENNReal.tsum_prod',ENNReal.tsum_comm,tsum_fintype,ENNReal.sum_ne_top]
  exact fun j _ => countMark h i M j s

def ready (T : Table) (p : Plane) (x : ℝ) : Prop :=
  ∀ j, p ∈ solid (wall T j) → ∀ t : ℝ, 0 < t → p+t • vec x ∉ solid (wall T j)

def offMarks (T : Table) (p : Plane) (x : ℝ) : Prop :=
  ∀ w j s, ¬ touches T w j s p x

def strikes (T : Table) (p : Plane) (x : ℝ) (j : Wall T) (t : ℝ) : Prop :=
  0 < t ∧ (∀ r : ℝ, 0 < r → r < t → clear T (p+r • vec x)) ∧ hit T j (p+t • vec x) (vec x)

theorem weakLaunch {T : Table} (h : Valid T) (i : Fin T.n) (x : ℝ) {b : ℝ}
    (hb : |b| ≤ T.rad i) :
    launchAt T i x b ∈ solid (wall T (.inr i)) ∧
    ∀ t : ℝ, 0 < t → launchAt T i x b+t • vec x ∉ solid (wall T (.inr i)) := by
  rcases hb.eq_or_lt with e|e
  · have he : T.rad i ^ 2 - b ^ 2 = 0 := by rw [← e,sq_abs,sub_self]
    have hn : ‖launchAt T i x b-T.c i‖ = T.rad i := by
      rw [launchAt,he,Real.sqrt_zero,zero_smul,add_zero,add_sub_cancel_left,
        norm_smul,Real.norm_eq_abs,vecNorm,mul_one,e]
    have hz : ⟪vec x,launchAt T i x b-T.c i⟫_ℝ = 0 := by
      rw [launchAt,he,Real.sqrt_zero,zero_smul,add_zero,add_sub_cancel_left,real_inner_smul_right,
        vecInner,show x-(x+Real.pi/2) = -(Real.pi/2) by ring,Real.cos_neg,Real.cos_pi_div_two,mul_zero]
    exact ⟨show dist (launchAt T i x b) (T.c i) ≤ T.rad i by rw [dist_eq_norm,hn],
      fun _ ht => diskMissWeak hn (vecNorm x) hz.ge ht⟩
  have hh := linePast h i (p := (x,b)) e
  refine ⟨hitSolid hh,fun _ ht => ?_⟩
  simpa only [neg_neg] using hitMiss hh ht

theorem solidLaunch {T : Table} (h : Valid T) (i : Fin T.n) (x : ℝ) {b : ℝ}
    (hb : |b| ≤ T.rad i) : ready T (launchAt T i x b) x := by
  intro j hj
  have he : j = .inr i := by
    by_contra hn
    exact Set.disjoint_left.mp (h.separate j _ hn) hj (weakLaunch h i x hb).1
  subst j
  exact (weakLaunch h i x hb).2

theorem firstContact {T : Table} {p : Plane} {x : ℝ} (hp : ready T p x)
    (hn : ¬ray T [] p (vec x)) :
    ∃ j t, 0 < t ∧ (∀ r : ℝ, 0 < r → r < t → clear T (p+r • vec x)) ∧
      p+t • vec x ∈ solid (wall T j) := by
  rw [ray] at hn
  unfold clear at hn
  push Not at hn
  obtain ⟨u,hu,j,hj⟩ := hn
  let K := ⋃ l : {l : Wall T // p ∉ solid (wall T l)}, solid (wall T l.val)
  let S := Set.Ici (0 : ℝ) ∩ (fun s : ℝ => p+s • vec x) ⁻¹' K
  have hK : IsClosed K := isClosed_iUnion_of_finite fun l => (compactSolid _).isClosed
  have hS : IsClosed S := isClosed_Ici.inter (hK.preimage (by fun_prop))
  have hm (t : ℝ) (ht : 0 < t) (k : Wall T) (hk : p+t • vec x ∈ solid (wall T k)) :
      t ∈ S := ⟨ht.le,Set.mem_iUnion.mpr ⟨⟨k,fun h => hp k h t ht hk⟩,hk⟩⟩
  have hl := hS.isLeast_csInf ⟨u,hm u hu j hj⟩ ⟨0,fun _ h => h.1⟩
  obtain ⟨l,hl'⟩ := Set.mem_iUnion.mp (show p+sInf S • vec x ∈ K from hl.1.2)
  have ht : 0 < sInf S := by
    refine lt_of_le_of_ne hl.1.1 ?_
    intro he
    rw [← he,zero_smul,add_zero] at hl'
    exact l.property hl'
  exact ⟨l.val,sInf S,ht,fun r hr hr' k hk => hr'.not_ge (hl.2 (hm r hr k hk)),hl'⟩

theorem markComponents (T : Table) (j : Wall T) (s : Bool) (y : ℝ) :
    wedge (vec y) (mark T j s y-markCenter T s j) = markRadius T s j ∧
    ⟪vec y,mark T j s y-markCenter T s j⟫_ℝ = 0 := by
  rw [mark,add_sub_cancel_left,wedgeRadial,add_sub_cancel_left,Real.sin_pi_div_two,mul_one,
    real_inner_smul_right,vecInner,show y-(y+Real.pi/2) = -(Real.pi/2) by ring,
    Real.cos_neg,Real.cos_pi_div_two,mul_zero]
  exact ⟨rfl,rfl⟩

theorem markTangent {T : Table} (h : Valid T) (i : Fin T.n) {p : Plane} {x : ℝ}
    (hn : ‖p-T.c i‖ = T.rad i) (hz : ⟪vec x,p-T.c i⟫_ℝ = 0) :
    ∃ s, mark T (.inr i) s x = p := by
  have hb : |wedge (vec x) (p-T.c i)| = T.rad i := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (h.positive i).le,sq_abs,← hn,← lineComponents x,hz]
    ring
  have he : ∃ s, markRadius T s (.inr i) = wedge (vec x) (p-T.c i) := by
    rcases (abs_eq (h.positive i).le).mp hb with e|e
    · exact ⟨true,e.symm⟩
    · exact ⟨false,e.symm⟩
  obtain ⟨s,hs⟩ := he
  obtain ⟨ha,hb'⟩ := markComponents T (.inr i) s x
  exact ⟨s,sub_left_injective (b := T.c i) (lineExt (hb'.trans hz.symm) (ha.trans hs))⟩

theorem firstRegular {T : Table} (h : Valid T) {p : Plane} {x : ℝ} (hp : ready T p x)
    (ho : ordinary T x) (ha : offMarks T p x) (hn : ¬ray T [] p (vec x)) :
    ∃ j t, strikes T p x j t := by
  obtain ⟨j,t,ht,hc,hm⟩ := firstContact hp hn
  have he (s : Bool) : mark T j s x ≠ p+t • vec x := by
    intro he
    apply ha [] j s
    rw [touches,wordAngle,approach]
    exact ⟨t,ht,hc,he⟩
  refine ⟨j,t,ht,hc,?_⟩
  cases j with
  | inl k =>
    refine ⟨?_,fun e => ho [] k ((wedgeZero (sub_ne_zero.mpr (h.length k).symm)).mpr e)⟩
    change p+t • vec x ∈ segment ℝ (T.a k) (T.b k) at hm
    change p+t • vec x ∈ openSegment ℝ (T.a k) (T.b k)
    rw [segment_eq_image' ℝ] at hm
    obtain ⟨r,⟨hr,hr'⟩,he'⟩ := hm
    rw [openSegment_eq_image' ℝ]
    refine ⟨r,⟨lt_of_le_of_ne hr ?_,lt_of_le_of_ne hr' ?_⟩,he'⟩
    · intro e
      subst r
      exact he true (by simpa [mark,markCenter,markRadius] using he')
    · intro e
      subst r
      exact he false (by simpa [mark,markCenter,markRadius] using he')
  | inr i =>
    obtain ⟨hm',hv⟩ := weakEntry ht (c := T.c i) (a := T.rad i) hm (fun _ hs hs' => hc _ hs hs' (.inr i))
    refine ⟨show dist (p+t • vec x) (T.c i) = T.rad i by rw [dist_eq_norm,hm'],lt_of_le_of_ne hv ?_⟩
    intro e
    obtain ⟨s,hs⟩ := markTangent h i hm' e
    exact he s hs

def flatEnd (T : Table) (x : ℝ) (p : Plane) (w : List (Fin T.k)) : Option (Fin T.n) → Prop
  | none => ray T (w.map Sum.inl) p (vec x)
  | some j => ∃ u ∈ strip, arrive T (contact T j u) (vec u.1)
      (w.map Sum.inl ++ [Sum.inr j]) p (vec x)

theorem flatEnd.blockIff (T : Table) (i : Fin T.n) (x b : ℝ) (w : List (Fin T.k))
    (j : Option (Fin T.n)) :
    flatEnd T x (launchAt T i x b) w j ↔ block T i x b w j := by
  cases j <;> rfl

theorem flatEnd.cons {T : Table} (h : Valid T) (x : ℝ) (p : Plane) (w : List (Fin T.k))
    (j : Option (Fin T.n)) (k : Fin T.k) :
    flatEnd T x p (k :: w) j ↔ ∃ t, strikes T p x (.inl k) t ∧
      flatEnd T (reflectAngle T k x) (p+t • vec x) w j := by
  cases j with
  | none =>
    simp only [flatEnd,List.map_cons,ray,reflectVel h,strikes,and_assoc]
  | some j =>
    simp only [flatEnd,List.map_cons,List.cons_append,arrive,reflectVel h]
    constructor
    · rintro ⟨u,hu,t,ht,hc,hh,ha⟩
      exact ⟨t,⟨ht,hc,hh⟩,u,hu,ha⟩
    · rintro ⟨t,⟨ht,hc,hh⟩,u,hu,ha⟩
      exact ⟨u,hu,t,ht,hc,hh,ha⟩

theorem flatEnd.disk {T : Table} (h : Valid T) (x : ℝ) (p : Plane) (i : Fin T.n) :
    flatEnd T x p [] (some i) ↔ ∃ t, strikes T p x (.inr i) t := by
  simp only [flatEnd,List.map_nil,List.nil_append,arrive]
  constructor
  · rintro ⟨u,_,t,ht,hc,hh,_⟩
    exact ⟨t,ht,hc,hh⟩
  rintro ⟨t,ht,hc,hh⟩
  obtain ⟨u,hu,hq,hv⟩ := incomingChart h (vecNorm _) hh
  refine ⟨u,hu,t,ht,hc,hh,hq.symm,?_⟩
  rw [← hq,← hv,diskReflect h]

theorem strikes.unique {T : Table} (h : Valid T) {p : Plane} {x t s : ℝ} {j k : Wall T}
    (ha : strikes T p x j t) (hb : strikes T p x k s) : t = s ∧ j = k :=
  firstHitEq h ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2

theorem strikes.notTail {T : Table} {p : Plane} {x t : ℝ} {j : Wall T}
    (ha : strikes T p x j t) : ¬ray T [] p (vec x) :=
  fun he => he t ha.1 j (hitSolid ha.2.2)

theorem strikes.after {T : Table} (h : Valid T) {p : Plane} {x t : ℝ} {k : Fin T.k}
    (ha : strikes T p x (.inl k) t) (ho : ordinary T x) (hm : offMarks T p x) :
    ready T (p+t • vec x) (reflectAngle T k x) ∧ ordinary T (reflectAngle T k x) ∧
      offMarks T (p+t • vec x) (reflectAngle T k x) := by
  refine ⟨?_,fun w j => ho (k :: w) j,?_⟩
  · intro j hj
    have he : j = .inl k := by
      by_contra hn
      exact Set.disjoint_left.mp (h.separate j _ hn) hj (hitSolid ha.2.2)
    subst j
    intro s hs
    have hb := hitMiss (hitBack ha.2.2) hs
    rwa [neg_neg,reflectVel h] at hb
  intro w j s ht
  apply hm (k :: w) j s
  rw [touches,wordAngle,approach]
  exact ⟨t,ha.1,ha.2.1,ha.2.2,ht⟩

theorem strikes.near {Y : Type} {l : Filter Y} {P : Y → Plane}
    {T : Table} (h : Valid T) {p : Plane} {x t : ℝ} {j : Wall T}
    (ha : strikes T p x j t) (hp : Tendsto P l (𝓝 p))
    (hs : starts T l P (fun _ => vec x) p) :
    ∃ S : Y → ℝ, Tendsto S l (𝓝 t) ∧ ∀ᶠ y in l, strikes T (P y) x j (S y) := by
  have hv : Tendsto (fun _ : Y => vec x) l (𝓝 (vec x)) := tendsto_const_nhds
  have H : ∃ S : Y → ℝ, Tendsto S l (𝓝 t) ∧
      ∀ᶠ y in l, hit T j (P y+S y • vec x) (vec x) := by
    cases j with
    | inl k => exact slitNear h k hp hv ha.2.2
    | inr i => exact diskNear h i hp hv ha.2.2
  obtain ⟨S,ht,hh⟩ := H
  refine ⟨S,ht,?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds ha.1),
    stableLeg h hp hv ht hs ha.2.1 ha.2.2 hh,hh] with y hy hc hh'
  exact ⟨hy,hc,hh'⟩

theorem strikes.consIff {T : Table} (h : Valid T) {p : Plane} {x t : ℝ} {j : Wall T}
    (ha : strikes T p x j t) (k : Fin T.k) (w : List (Fin T.k)) (i : Option (Fin T.n)) :
    flatEnd T x p (k :: w) i ↔ j = .inl k ∧
      flatEnd T (reflectAngle T k x) (p+t • vec x) w i := by
  rw [flatEnd.cons h]
  constructor
  · rintro ⟨s,hs,he⟩
    obtain ⟨rfl,hj⟩ := ha.unique h hs
    exact ⟨hj,he⟩
  rintro ⟨rfl,he⟩
  exact ⟨t,ha,he⟩

theorem flatEnd.near {Y : Type} {l : Filter Y} {P : Y → Plane}
    {T : Table} (h : Valid T) {p : Plane} {x : ℝ}
    (hp : Tendsto P l (𝓝 p)) (hs : starts T l P (fun _ => vec x) p)
    (hr : ready T p x) (ho : ordinary T x) (hm : offMarks T p x)
    (w : List (Fin T.k)) (i : Option (Fin T.n)) :
    ∀ᶠ y in l, flatEnd T x p w i ↔ flatEnd T x (P y) w i := by
  induction w generalizing P p x with
  | nil =>
    by_cases ht : ray T [] p (vec x)
    · have hn : vec x ≠ 0 := norm_ne_zero_iff.mp (by rw [vecNorm]; norm_num)
      filter_upwards [stableRay h hp tendsto_const_nhds hn hs ht] with y hy
      cases i with
      | none => exact iff_of_true ht hy
      | some j =>
        rw [flatEnd.disk h,flatEnd.disk h]
        exact iff_of_false (fun ⟨_,ha⟩ => ha.notTail ht) (fun ⟨_,ha⟩ => ha.notTail hy)
    obtain ⟨j,t,ha⟩ := firstRegular h hr ho hm ht
    obtain ⟨S,_,he⟩ := ha.near h hp hs
    filter_upwards [he] with y hy
    cases i with
    | none => exact iff_of_false ht hy.notTail
    | some k =>
      rw [flatEnd.disk h,flatEnd.disk h]
      constructor
      · rintro ⟨_,hb⟩
        have e := (ha.unique h hb).2
        subst j
        exact ⟨_,hy⟩
      rintro ⟨_,hb⟩
      have e := (hy.unique h hb).2
      subst j
      exact ⟨_,ha⟩
  | cons k w ih =>
    by_cases ht : ray T [] p (vec x)
    · have hn : vec x ≠ 0 := norm_ne_zero_iff.mp (by rw [vecNorm]; norm_num)
      filter_upwards [stableRay h hp tendsto_const_nhds hn hs ht] with y hy
      rw [flatEnd.cons h,flatEnd.cons h]
      exact iff_of_false (fun ⟨_,ha,_⟩ => ha.notTail ht) (fun ⟨_,ha,_⟩ => ha.notTail hy)
    obtain ⟨j,t,ha⟩ := firstRegular h hr ho hm ht
    obtain ⟨S,hS,he⟩ := ha.near h hp hs
    by_cases hj : j = .inl k
    · subst j
      obtain ⟨hr',ho',hm'⟩ := ha.after h ho hm
      have hs' : starts T l (fun y => P y+S y • vec x) (fun _ => vec (reflectAngle T k x))
          (p+t • vec x) := by
        apply startsAt h (hitSolid ha.2.2)
        filter_upwards [he] with y hy
        have hb := hitBack hy.2.2
        rwa [reflectVel h] at hb
      have hp' := hp.add (hS.smul (tendsto_const_nhds (x := vec x)))
      filter_upwards [he,ih hp' hs' hr' ho' hm'] with y hy hy'
      rw [ha.consIff h,hy.consIff h,hy']
    filter_upwards [he] with y hy
    rw [ha.consIff h,hy.consIff h]
    simp [hj]

theorem unlimitedSlits {T : Table} (h : Valid T) {p : Plane} {x : ℝ}
    (hr : ready T p x) (ho : ordinary T x) (hm : offMarks T p x)
    (hn : ∀ w i, ¬flatEnd T x p w i) (n : ℕ) :
    ∃ w : List (Fin T.k), w.length = n ∧ ∃ k : Fin T.k, ∃ Q, approach T Q w p x ∧
      hit T (.inl k) Q (vec (wordAngle T w x)) := by
  induction n generalizing p x with
  | zero =>
    obtain ⟨j,t,ha⟩ := firstRegular h hr ho hm (hn [] none)
    cases j with
    | inr i => exact (hn [] (some i) ((flatEnd.disk h _ _ _).mpr ⟨t,ha⟩)).elim
    | inl k =>
      refine ⟨[],rfl,k,p+t • vec x,?_,ha.2.2⟩
      rw [approach]
      exact ⟨t,ha.1,ha.2.1,rfl⟩
  | succ n ih =>
    obtain ⟨j,t,ha⟩ := firstRegular h hr ho hm (hn [] none)
    cases j with
    | inr i => exact (hn [] (some i) ((flatEnd.disk h _ _ _).mpr ⟨t,ha⟩)).elim
    | inl k =>
      obtain ⟨hr',ho',hm'⟩ := ha.after h ho hm
      obtain ⟨w,hw,j,Q,hQ,hh⟩ := ih hr' ho' hm' (fun w i he =>
        hn (k :: w) i ((ha.consIff h k w i).mpr ⟨rfl,he⟩))
      refine ⟨k :: w,by rw [List.length_cons,hw],j,Q,?_,hh⟩
      rw [approach]
      exact ⟨t,ha.1,ha.2.1,ha.2.2,hQ⟩

def finiteHits (T : Table) (i : Fin T.n) (z : XY) : Prop :=
  ∀ k, {w | z ∈ occurrence T i k w}.Finite

theorem aeFiniteHits {T : Table} (h : Valid T) (i : Fin T.n) :
    ∀ᵐ x : ℝ, ∀ᵐ b : ℝ, finiteHits T i (x,b) := by
  have he : ∀ᵐ z : XY, finiteHits T i z := by
    have hb : ∀ᵐ z : XY, ∀ (n : ℕ) (k : Fin T.k),
        {w | z ∈ occurrence T i k w ∧ |z.1| ≤ (n:ℝ)}.Finite :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => ae_finite_setOfPred_mem (countSlits h i k n)
    filter_upwards [hb] with z hz
    obtain ⟨n,hn⟩ := exists_nat_gt |z.1|
    exact fun k => (hz n k).subset fun _ hw => ⟨hw,hn.le⟩
  exact Measure.ae_ae_of_ae_prod he

theorem finiteRegular {T : Table} (h : Valid T) {i : Fin T.n} {x b : ℝ}
    (hb : |b| < T.rad i) (ho : ordinary T x) (hm : offMarks T (launchAt T i x b) x)
    (hf : finiteHits T i (x,b)) : regularBlock T i x b := by
  have hu : (⋃ k, {w | (x,b) ∈ occurrence T i k w}).Finite := Set.finite_iUnion hf
  obtain ⟨N,hN⟩ := (hu.image List.length).bddAbove
  by_contra hn
  have he (w j) : ¬flatEnd T x (launchAt T i x b) w j :=
    fun hh => hn ⟨w,j,(flatEnd.blockIff T i x b w j).mp hh⟩
  obtain ⟨w,hw,k,hk⟩ := unlimitedSlits h (solidLaunch h i x hb.le) ho hm he (N+1)
  have h' : w.length ≤ N := hN ⟨w,Set.mem_iUnion.mpr ⟨k,hb,hk⟩,rfl⟩
  omega

theorem commonWord {T : Table} (h : Valid T) (i : Fin T.n) {x : ℝ} (ho : ordinary T x)
    (hf : ∀ᵐ b : ℝ, finiteHits T i (x,b)) {J : Set ℝ} (hj : IsPreconnected J)
    (hn : volume J ≠ 0) (hb : ∀ b ∈ J, |b| ≤ T.rad i)
    (hm : ∀ b ∈ J, offMarks T (launchAt T i x b) x) :
    ∃ w j, ∀ b ∈ J, block T i x b w j := by
  have ht : ∀ᵐ b : ℝ, |b| ≠ T.rad i := by
    filter_upwards [Measure.ae_ne volume (T.rad i),Measure.ae_ne volume (-T.rad i)] with b h₁ h₂
    exact fun he => ((abs_eq (h.positive i).le).mp he).elim h₁ h₂
  obtain ⟨b,hb',hf',ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn (ae_restrict_of_ae (hf.and ht))
  obtain ⟨w,j,hw⟩ := finiteRegular h (lt_of_le_of_ne (hb b hb') ht') ho (hm b hb') hf'
  refine ⟨w,j,?_⟩
  let B := fun y => block T i x y w j
  have hc (y : ℝ) (hy : y ∈ J) : ∀ᶠ z in 𝓝[J] y, B y ↔ B z := by
    have hp : Continuous (launchAt T i x) := by unfold launchAt; fun_prop
    have hs : starts T (𝓝[J] y) (launchAt T i x) (fun _ => vec x) (launchAt T i x y) := by
      intro l hl
      have e : l = .inr i := by
        by_contra he
        exact Set.disjoint_left.mp (h.separate l _ he) hl (weakLaunch h i x (hb y hy)).1
      subst l
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (weakLaunch h i x (hb z hz)).2
    filter_upwards [flatEnd.near h (hp.continuousWithinAt.tendsto) hs
      (solidLaunch h i x (hb y hy)) ho (hm y hy) w j] with z hz
    rwa [flatEnd.blockIff,flatEnd.blockIff] at hz
  intro z hz
  exact (hj.induction₂ (fun y t => B y ↔ B t) hc (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hb' hz).mp hw

def markOrigin (T : Table) (i : Fin T.n) (w : List (Fin T.k)) (j : Wall T) (s : Bool) : Plane :=
  wordImage T w (T.c i)-markCenter T s j

theorem touchGeometry {T : Table} (h : Valid T) {i : Fin T.n} {w : List (Fin T.k)}
    {j : Wall T} {s : Bool} {x b d : ℝ} (ha : touches T w j s (launchAt T i x b) x)
    (hg : ∀ l t, 0 < t → launchAt T i x b+t • vec x ∈ solid (wall T l) → d ≤ t) :
    b = cutValue T i (some (w,j),s) x ∧
    ∃ L : ℝ, 0 < L ∧ d ≤ L ∧
      ⟪vec (wordAngle T w x),markOrigin T i w j s⟫_ℝ +
        Real.sqrt (T.rad i ^ 2-b^2) + L = 0 := by
  unfold touches at ha
  obtain ⟨L,hL,hd,he⟩ := ha.motion h hg (markSolid h _ _ _)
  obtain ⟨hu,hv⟩ := markComponents T j s (wordAngle T w x)
  rw [he,launchAt,wordRay h,wordRay h,wordNormal,smul_smul,mul_comm b,
    add_sub_right_comm,add_sub_right_comm,add_sub_right_comm] at hu hv
  have ht := normalComponents (markOrigin T i w j s) (wordAngle T w x)
    (Real.sqrt (T.rad i ^ 2-b^2)) (parity w*b) L
  refine ⟨?_,L,hL,hd,ht.2.symm.trans hv⟩
  have hb := ht.1.symm.trans hu
  change b = parity w*(markRadius T s j-wedge (vec (wordAngle T w x)) (markOrigin T i w j s))
  rw [← hb,add_sub_cancel_right]
  rcases parityCases w with e|e <;> simp [e]

theorem aeTangentClean {T : Table} (h : Valid T) (i : Fin T.n) :
    ∀ᵐ x : ℝ, ∀ b, |b| = T.rad i → offMarks T (launchAt T i x b) x := by
  have he : ∀ᵐ x : ℝ, ∀ w j s a, wedge (vec (wordAngle T w x)) (markOrigin T i w j s) =
      markRadius T s j - parity w*markRadius T a (.inr i) →
      ⟪vec (wordAngle T w x),markOrigin T i w j s⟫_ℝ = 0 :=
    ae_all_iff.mpr fun w => ae_all_iff.mpr fun j => ae_all_iff.mpr fun s =>
      ae_all_iff.mpr fun a => (angleLaw T w).quasiMeasurePreserving.ae (aeOffsetLevel _ _)
  filter_upwards [he] with x hx
  intro b hb w j s ha
  obtain ⟨hv,L,hL,_,hc⟩ := touchGeometry h (d := 0) ha (fun _ _ ht _ => ht.le)
  obtain ⟨a,ha'⟩ : ∃ a, markRadius T a (.inr i) = b := by
    rcases (abs_eq (h.positive i).le).mp hb with e|e
    · exact ⟨true,e.symm⟩
    · exact ⟨false,e.symm⟩
  have hn := hx w j s a (by
    rw [ha']
    change b = parity w*(markRadius T s j-wedge (vec (wordAngle T w x)) (markOrigin T i w j s)) at hv
    rcases parityCases w with e|e <;> rw [e] at hv ⊢ <;> linarith)
  linarith [Real.sqrt_nonneg (T.rad i ^ 2-b^2)]

theorem aeFiniteMarks {T : Table} (h : Valid T) (i : Fin T.n) :
    ∀ᵐ x : ℝ, {b : ℝ | |b| ≤ T.rad i ∧ ¬offMarks T (launchAt T i x b) x}.Finite := by
  have hf : ∀ᵐ x : ℝ, ∀ n : ℕ, {l | x ∈ cutDomain T i n l}.Finite :=
    ae_all_iff.mpr fun n => ae_finite_setOfPred_mem (countCuts h i n)
  filter_upwards [hf,aeTangentClean h i] with x hx ht
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  apply ((hx n).image (fun l => cutValue T i l x)).subset
  rintro b ⟨hb,ha⟩
  have hb' : |b| < T.rad i := lt_of_le_of_ne hb (fun e => ha (ht b e))
  unfold offMarks at ha
  push Not at ha
  obtain ⟨w,j,s,ha⟩ := ha
  exact ⟨(some (w,j),s),⟨hn.le,b,hb',ha⟩,(touchGeometry h (d := 0) ha
    (fun _ _ ht _ => ht.le)).1.symm⟩

theorem typicalBlock {T : Table} (h : Valid T) (i : Fin T.n) :
    ∀ᵐ x : ℝ, ordinary T x ∧ (∀ b, |b| ≤ T.rad i → ¬ regularBlock T i x b →
      ∃ w j s, touches T w j s (launchAt T i x b) x) ∧
      ∀ b, |b| = T.rad i → regularBlock T i x b := by
  filter_upwards [aeOrdinary h,aeFiniteHits h i,aeFiniteMarks h i,aeTangentClean h i]
    with x ho hf hm ht
  have he (b : ℝ) (hb : |b| ≤ T.rad i) (ha : offMarks T (launchAt T i x b) x) :
      regularBlock T i x b := by
    let S := {b : ℝ | |b| ≤ T.rad i ∧ ¬offMarks T (launchAt T i x b) x}
    have hn : b ∈ Sᶜ := fun hx => hx.2 ha
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hm.isClosed.isOpen_compl.mem_nhds hn)
    let J := Set.Icc (max (-T.rad i) (b-r)) (min (T.rad i) (b+r))
    obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
    have hj : b ∈ J := ⟨max_le hb₁ (by linarith),le_min hb₂ (by linarith)⟩
    have hv : volume J ≠ 0 := by
      unfold J
      rw [Real.volume_Icc]
      apply ne_of_gt
      rw [ENNReal.ofReal_pos,sub_pos]
      exact max_lt (lt_min (by linarith [h.positive i]) (by linarith))
        (lt_min (by linarith) (by linarith))
    have hc (t : ℝ) (hu : t ∈ J) : |t| ≤ T.rad i :=
      abs_le.mpr ⟨(le_max_left _ _).trans hu.1,hu.2.trans (min_le_left _ _)⟩
    have hd (t : ℝ) (hu : t ∈ J) : offMarks T (launchAt T i x t) x := by
      have hl := (le_max_right _ _).trans hu.1
      have hh := hu.2.trans (min_le_right _ _)
      by_contra h'
      exact hs (show t ∈ Metric.closedBall b r by
        rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
        constructor <;> linarith) ⟨hc t hu,h'⟩
    obtain ⟨w,j,hw⟩ := commonWord h i ho hf (J := J) isPreconnected_Icc hv hc hd
    exact ⟨w,j,hw b hj⟩
  refine ⟨ho,?_,fun b hb => he b hb.le (ht b hb)⟩
  intro b hb hn
  by_contra! hu
  exact hn (he b hb hu)

theorem marginCut {T : Table} (h : Valid T) (i : Fin T.n) (M : ℝ) :
    ∀ᵐ x : ℝ, ∀ y r, (x,y) ∈ strip → |x| ≤ M → 0 < r → ¬margin T i (x,y) r →
      ∃ l, x ∈ cutDomain T i M l ∧ |offset T i (x,y)-cutValue T i l x| ≤ r := by
  filter_upwards [aeOrdinary h,aeFiniteHits h i] with x ho hf
  intro y r hy hx hr hn
  let b := offset T i (x,y)
  have hb : |b| < T.rad i := radiusBound h i hy
  by_contra ha
  have he (l : CutLabel T) (hl : x ∈ cutDomain T i M l) : r < |b-cutValue T i l x| :=
    lt_of_not_ge (fun h' => ha ⟨l,hl,h'⟩)
  have h₁ : r < |b-T.rad i| := he (none,true) ⟨hx,trivial⟩
  have h₂ : r < |b- -T.rad i| := he (none,false) ⟨hx,trivial⟩
  obtain ⟨hb₁,hb₂⟩ := abs_lt.mp hb
  rw [abs_of_neg (sub_neg.mpr hb₂)] at h₁
  rw [abs_of_pos (sub_pos.mpr hb₁)] at h₂
  let J := Metric.closedBall b r
  have hc (t : ℝ) (ht : t ∈ J) : |t| < T.rad i := by
    have ht' : |t-b| ≤ r := by simpa only [J,Metric.mem_closedBall,Real.dist_eq] using ht
    rw [abs_le] at ht'
    rw [abs_lt]
    constructor <;> linarith
  have hm (t : ℝ) (ht : t ∈ J) : offMarks T (launchAt T i x t) x := by
    intro w j s hs
    have hh := he (some (w,j),s) ⟨hx,t,hc t ht,hs⟩
    rw [← (touchGeometry h (d := 0) hs (fun _ _ ht _ => ht.le)).1,abs_sub_comm] at hh
    exact hh.not_ge (by simpa only [J,Metric.mem_closedBall,Real.dist_eq] using ht)
  have hv : volume J ≠ 0 := by
    rw [show J = Metric.closedBall b r from rfl,Real.volume_closedBall]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨w,j,hw⟩ := commonWord h i ho hf (convex_closedBall b r).isPreconnected hv
    (fun t ht => (hc t ht).le) hm
  apply hn
  refine ⟨w,j,?_⟩
  intro t ht
  have ht' : t ∈ J := by rwa [show J = Metric.closedBall b r from rfl,Metric.mem_closedBall,Real.dist_eq]
  exact ⟨hc t ht',hw t ht'⟩

def visitBand (T : Table) (i j : Fin T.n) (n : ℕ) (K ρ : ℝ)
    (l : CutLabel T) (S : Set ℝ) (r : ℝ) : Set XY :=
  {z | ∃ u, visit T i z n j u ∧ u.1 ∈ S ∧ |offset T j u-cutValue T j l u.1| ≤ K*r*ρ^n}

def displace (p : XY) (e : ℝ) : XY := (p.1,p.2+e)

def atVisit (T : Table) (i j : Fin T.n) (n : ℕ) (z p : XY) : Prop :=
  ∃ u, visit T i z n j u ∧ vec u.1 = -vec p.1 ∧ offset T j u = -p.2

def fits (q A : ℝ) (X : Set XY) (T : Table) (i j : Fin T.n) (n : ℕ)
    (f : ℝ → XY) (t : ℝ) : Prop :=
  ∃ F : Finset (ℝ → ℝ), (∀ g ∈ F, slopeBound q g) ∧
    ∀ᶠ v : XY in 𝓝 (t,0), ∀ z ∈ X, atVisit T i j n z (displace (f v.1) v.2) →
      ∃ g ∈ F, |z.1-g z.2| ≤ A*|v.2|

def centerLine (T : Table) (j : Fin T.n) (l : CutLabel T) (x : ℝ) : XY :=
  (x+Real.pi,-cutValue T j l x)

def steep (a d : ℝ) (f : ℝ → XY) (t : ℝ) : Prop :=
  |(f t).2| < a ∧ ∃ x v : ℝ, x ≠ 0 ∧ height a (f t).2+d ≤ v ∧
    HasStrictDerivAt (fun s => (f s).1) x t ∧ HasStrictDerivAt (fun s => (f s).2) (v*x) t

theorem compactCost {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    (i : Fin T.n) {X : Set XY} (hk : IsCompact X) (hs : X ⊆ strip) :
    ∃ C : ℝ, 0 < C ∧ ∀ n j S, volume {z ∈ X | ∃ u, visit T i z n j u ∧ sectionLine T j u ∈ S}
      ≤ ENNReal.ofReal C * volume S := by
  let V := fun p : XY => {x : XY | |x.1-p.1| < Real.pi/2}
  have ho (p : XY) : IsOpen (V p) := isOpen_lt (by fun_prop) continuous_const
  have hu : X ⊆ ⋃ p, V p := fun p _ => Set.mem_iUnion.mpr ⟨p,by
    change |p.1-p.1| < Real.pi/2
    rw [sub_self,abs_zero]
    positivity⟩
  obtain ⟨I,hI⟩ := hk.elim_finite_subcover V ho hu
  have hw (p : XY) : ∀ x ∈ X ∩ V p, ∀ y ∈ X ∩ V p, |x.1-y.1| < Real.pi := by
    rintro x ⟨_,hx⟩ y ⟨_,hy⟩
    obtain ⟨hx₁,hx₂⟩ := abs_lt.mp (show |x.1-p.1| < Real.pi/2 from hx)
    obtain ⟨hy₁,hy₂⟩ := abs_lt.mp (show |y.1-p.1| < Real.pi/2 from hy)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  choose C hC hc using fun p => localCost h D i hk hs Set.inter_subset_left (hw p)
  refine ⟨max 1 (∑ p ∈ I, C p),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro n j S
  let E := fun p => {z ∈ X ∩ V p | ∃ u, visit T i z n j u ∧ sectionLine T j u ∈ S}
  refine le_trans (measure_mono ?_) ((measure_biUnion_finset_le I E).trans ?_)
  · rintro z ⟨hz,he⟩
    obtain ⟨p,hp,hv⟩ := Set.mem_iUnion₂.mp (hI hz)
    exact Set.mem_iUnion₂.mpr ⟨p,hp,⟨hz,hv⟩,he⟩
  refine (Finset.sum_le_sum (fun p _ => hc p n j S)).trans ?_
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun p _ => (hC p).le)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

theorem cutContinuous (T : Table) (i : Fin T.n) (l : CutLabel T) :
    Continuous (cutValue T i l) := by
  obtain ⟨_|⟨w,j⟩,s⟩ := l
  · exact continuous_const
  have hc := angleCont T w
  change Continuous (fun x => parity w * (markRadius T s j -
    wedge (vec (wordAngle T w x)) (wordImage T w (T.c i)-markCenter T s j)))
  unfold wedge vec
  fun_prop

theorem visitBandCost {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d)
    (i : Fin T.n) {X : Set XY} (hk : IsCompact X) (hs : X ⊆ strip) {K ρ : ℝ}
    (hK : 0 < K) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j n l S r, 0 < r →
      volume (X ∩ visitBand T i j n K ρ l S r) ≤
      ENNReal.ofReal C * volume S * ENNReal.ofReal ρ ^ n * ENNReal.ofReal r := by
  obtain ⟨M,hM,hc⟩ := compactCost h D i hk hs
  refine ⟨M*(2*K),by positivity,?_⟩
  intro j n l S r hr
  let B := {p : XY | p.1 ∈ S ∧ |p.2-cutValue T j l p.1| ≤ K*r*ρ^n}
  refine (hc n j B).trans ?_
  refine (mul_le_mul_right (graphBand _ (cutContinuous T j l).measurable S (K*r*ρ^n))
    (ENNReal.ofReal M)).trans ?_
  rw [show 2*(K*r*ρ^n) = (2*K)*(ρ^n*r) by ring,
    ENNReal.ofReal_mul (show 0 ≤ 2*K by positivity),
    ENNReal.ofReal_mul (pow_nonneg hρ.le n),ENNReal.ofReal_pow hρ.le,ENNReal.ofReal_mul hM.le]
  exact le_of_eq (by ac_rfl)

theorem typicalVisit {T : Table} (h : Valid T) {d : ℝ} (D : Atlas T d) (i : Fin T.n)
    {X : Set XY} (hk : IsCompact X) (hs : X ⊆ strip) (P : Fin T.n → ℝ → Prop)
    (hp : ∀ j, ∀ᵐ x, P j x) :
    ∀ᵐ z : XY, z ∈ X → ∀ n j u, visit T i z n j u → P j u.1 := by
  obtain ⟨C,_,hc⟩ := compactCost h D i hk hs
  have he : ∀ᵐ z : XY, ∀ n j, z ∈ X → ∀ u, visit T i z n j u → P j u.1 := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro j
    let B := {x | ¬P j x} ×ˢ (Set.univ : Set ℝ)
    have hb : volume B = 0 := by
      rw [show volume B = volume {x | ¬P j x} * volume (Set.univ : Set ℝ) from
        Measure.prod_prod _ _,ae_iff.mp (hp j),zero_mul]
    rw [ae_iff]
    apply le_bot_iff.mp
    refine (measure_mono ?_).trans ((hc n j B).trans (by rw [hb,mul_zero]; exact le_rfl))
    intro z hz
    change ¬ (_ → ∀ _, _ → _) at hz
    push Not at hz
    obtain ⟨hz,u,hv,hu⟩ := hz
    exact ⟨hz,u,hv,hu,trivial⟩
  filter_upwards [he] with z hz
  exact fun hx n j => hz n j hx

theorem strictGraph {f g : ℝ → ℝ} {x y t q : ℝ}
    (hf : HasStrictDerivAt f x t) (hg : HasStrictDerivAt g y t) (hq : 0 < q)
    (hl : |x| < q*|y|) :
    ∃ G, slopeBound q G ∧ ∀ᶠ s in 𝓝 t, f s = G (g s) := by
  have hy : y ≠ 0 := by intro he; simp [he] at hl; exact (abs_nonneg x).not_gt hl
  let u := hg.localInverse g y t hy
  have hu : HasStrictDerivAt u y⁻¹ (g t) := hg.to_localInverse hy
  have he : u (g t) = t := (hg.eventually_left_inverse hy).self_of_nhds
  have hf' : HasStrictDerivAt f x (u (g t)) := by rwa [he]
  have hd := hf'.comp (g t) hu
  obtain ⟨U,hU,hb⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt ⟨q,hq.le⟩ (by
    rw [ContinuousLinearMap.nnnorm_toSpanSingleton]
    change ‖x*y⁻¹‖ < q
    rw [Real.norm_eq_abs,abs_mul,abs_inv,← div_eq_mul_inv]
    exact (div_lt_iff₀ (abs_pos.mpr hy)).mpr hl)
  obtain ⟨G,hG,heq⟩ := hb.extend_real
  refine ⟨G,?_,?_⟩
  · intro a b
    have hw := hG.dist_le_mul a b
    rw [Real.dist_eq,Real.dist_eq] at hw
    exact hw
  filter_upwards [hg.hasDerivAt.continuousAt.tendsto.eventually hU,hg.eventually_left_inverse hy]
    with s hs hs'
  exact (congrArg f hs'.symm).trans (heq hs)

theorem strictPull {P : ℝ → Prop} (hp : ∀ᵐ x : ℝ, P x) (f : ℝ → ℝ) :
    ∀ᵐ t : ℝ, ∀ a : ℝ, a ≠ 0 → HasStrictDerivAt f a t → P (f t) := by
  classical
  let S := {t | ¬∀ a : ℝ, a ≠ 0 → HasStrictDerivAt f a t → P (f t)}
  have he (t : ℝ) (ht : t ∈ S) : ∃ U ∈ 𝓝 t, volume (U ∩ S) = 0 := by
    change ¬∀ a : ℝ, a ≠ 0 → HasStrictDerivAt f a t → P (f t) at ht
    push Not at ht
    obtain ⟨a,ha,hf,_⟩ := ht
    let u := hf.localInverse f a t ha
    have hu : HasStrictDerivAt u a⁻¹ (f t) := hf.to_localInverse ha
    obtain ⟨K,V,hV,hb⟩ := hu.hasStrictFDerivAt.exists_lipschitzOnWith
    obtain ⟨G,hG,hg⟩ := hb.extend_real
    have hn : volume (G '' {x | ¬P x}) = 0 := by
      have hm := hG.hausdorffMeasure_image_le (zero_le_one : (0:ℝ) ≤ 1) {x | ¬P x}
      rw [hausdorffMeasure_real,ae_iff.mp hp,mul_zero] at hm
      exact le_bot_iff.mp hm
    have hx : ∀ᶠ s in 𝓝 t, G (f s) = s := by
      filter_upwards [hf.hasDerivAt.continuousAt.tendsto.eventually hV,hf.eventually_left_inverse ha]
        with s hs hs'
      exact (hg hs).symm.trans hs'
    refine ⟨{s | G (f s) = s},hx,measure_mono_null ?_ hn⟩
    rintro s ⟨hs,hs'⟩
    exact ⟨f s,fun h => hs' (fun _ _ _ => h),hs⟩
  choose! U hu hn using he
  obtain ⟨I,hi,hc,hs⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := S) (f := U) (fun t ht => mem_nhdsWithin_of_mem_nhds (hu t ht))
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ i ∈ I, U i ∩ S) ?_
    ((measure_biUnion_null_iff hc).mpr fun i h => hn i (hi h))
  intro t ht
  obtain ⟨i,hI,hU⟩ := Set.mem_iUnion₂.mp (hs ht)
  exact Set.mem_iUnion₂.mpr ⟨i,hI,hU,ht⟩

theorem angleBend {a b : ℝ} (ha : 0 < a) (hb : |b| < a) :
    HasStrictDerivAt (fun u => 2*Real.arcsin (u/a)) (2/height a b) b := by
  have hd := divRadius ha hb
  have he := ((Real.hasStrictDerivAt_arcsin hd.1.ne' hd.2.ne).comp b
    ((hasStrictDerivAt_id b).div_const a)).const_mul 2
  rw [← Real.cos_arcsin] at he
  rw [height,show 2/(a*Real.cos (Real.arcsin (b/a))) =
    2*(1/Real.cos (Real.arcsin (b/a))*(1/a)) by ring]
  exact he

theorem slopeBound.abs {q : ℝ} {G : ℝ → ℝ} (hg : slopeBound q G) {x y : ℝ} :
    |G x-G y| ≤ q*|x-y| := hg x y

theorem steep.cont {a d t : ℝ} {f : ℝ → XY} (hf : steep a d f t) :
    ContinuousAt f t := by
  obtain ⟨_,_,_,_,_,hx,hy⟩ := hf
  exact hx.hasDerivAt.continuousAt.tendsto.prodMk_nhds hy.hasDerivAt.continuousAt.tendsto

theorem steep.turn {a d t : ℝ} {f : ℝ → XY} (hf : steep a d f t)
    (ha : 0 < a) (hd : 0 < d) :
    ∃ x v : ℝ, x ≠ 0 ∧ -height a (f t).2 ≤ v ∧ v ≤ 0 ∧
      HasStrictDerivAt (fun s => (turnLine a (f s)).1) x t ∧
      HasStrictDerivAt (fun s => (turnLine a (f s)).2) (v*x) t := by
  obtain ⟨hb,x,v,hx,hv,h₁,h₂⟩ := hf
  let H := height a (f t).2
  have hp : 0 < H := heightPos ha hb
  have hv' : H < v := by exact lt_of_lt_of_le (lt_add_of_pos_right _ hd) hv
  have ht := turnDeriv (f := f) ha hb h₁ h₂
  let r := 1-2/H*v
  have hr : r < 0 := by
    unfold r
    rw [sub_neg,div_mul_eq_mul_div,lt_div_iff₀ hp]
    linarith
  refine ⟨r*x,v/r,mul_ne_zero hr.ne hx,?_,div_nonpos_of_nonneg_of_nonpos
    (hp.le.trans hv'.le) hr.le,?_,?_⟩
  · rw [le_div_iff_of_neg hr]
    change v ≤ -H*(1-2/H*v)
    field_simp
    linarith
  · rw [show r*x = x-2/height a (f t).2*(v*x) by unfold r H; ring]
    exact ht
  rw [← mul_assoc,div_mul_cancel₀ _ hr.ne]
  exact h₂

theorem steep.slope {a d t R q : ℝ} {f : ℝ → XY} (hf : steep a d f t)
    (ha : 0 < a) (hd : 0 < d) (hr : a ≤ R) (hq : q = R/(2*d+R))
    (hn : (f t).2 ≠ 0) :
    ∃ G, slopeBound q G ∧ ∀ᶠ s in 𝓝 t, (f s).1 = G (turnLine a (f s)).1 := by
  obtain ⟨hb,x,v,hx,hv,h₁,h₂⟩ := hf
  let H := height a (f t).2
  have hp : 0 < H := heightPos ha hb
  have hR := ha.trans_le hr
  have hq' : 0 < q := by rw [hq]; positivity
  have hh : H < R := by
    apply lt_of_lt_of_le _ hr
    change height a (f t).2 < a
    nlinarith [heightSquare ha hb,sq_pos_of_ne_zero hn]
  have ht := turnDeriv (f := f) ha hb h₁ h₂
  apply strictGraph h₁ ht hq'
  rw [show x-2/height a (f t).2*(v*x) = (1-2/H*v)*x by unfold H; ring,abs_mul,← mul_assoc]
  apply lt_mul_of_one_lt_left (abs_pos.mpr hx)
  have hm : 1 < q * (-(1-2/H*v)) := by
    rw [hq]
    field_simp
    change H+d ≤ v at hv
    nlinarith only [mul_lt_mul_of_pos_left hh hd,mul_le_mul_of_nonneg_left hv hR.le]
  exact hm.trans_le (mul_le_mul_of_nonneg_left (neg_le_abs _) hq'.le)

theorem displacedLim {f : ℝ → XY} {t : ℝ} (hf : ContinuousAt f t) :
    Tendsto (fun v : XY => displace (f v.1) v.2) (𝓝 (t,0)) (𝓝 (f t)) := by
  have hp : Tendsto (fun v : XY => f v.1) (𝓝 (t,0)) (𝓝 (f t)) :=
    hf.tendsto.comp continuous_fst.continuousAt.tendsto
  have hv : Tendsto (fun v : XY => v.2) (𝓝 (t,0)) (𝓝 0) := continuous_snd.continuousAt
  have hl := hp.fst_nhds.prodMk_nhds (hp.snd_nhds.add hv)
  rw [add_zero] at hl
  exact hl

theorem bendBound {a t : ℝ} {f : ℝ → XY} (ha : 0 < a) (hf : ContinuousAt f t)
    (hb : |(f t).2| < a) :
    ∀ᶠ v : XY in 𝓝 (t,0),
      |(turnLine a (f v.1)).1 - (turnLine a (displace (f v.1) v.2)).1| ≤
      4/height a (f t).2 * |v.2| := by
  have hh := heightPos ha hb
  obtain ⟨G,hG,he⟩ := strictGraph (angleBend ha hb) (hasStrictDerivAt_id _)
    (show 0 < 4/height a (f t).2 by positivity) (by
      rw [abs_one,mul_one,abs_of_pos (by positivity)]
      exact div_lt_div_of_pos_right (by norm_num) hh)
  have hp : Tendsto (fun v : XY => f v.1) (𝓝 (t,0)) (𝓝 (f t)) :=
    hf.tendsto.comp continuous_fst.continuousAt.tendsto
  filter_upwards [hp.snd_nhds.eventually he,(displacedLim hf).snd_nhds.eventually he] with v h₁ h₂
  simp only [id_eq,displace] at h₁ h₂
  unfold turnLine displace
  dsimp only
  rw [sub_sub_sub_cancel_left,h₁,h₂]
  simpa only [add_sub_cancel_left] using hG ((f v.1).2+v.2) (f v.1).2

theorem finiteLifts {X : Set XY} (hk : IsCompact X) {f : ℝ → XY} {t : ℝ}
    (hf : ContinuousAt f t) :
    ∃ I : Finset ℝ, ∀ᶠ s in 𝓝 t, ∀ z ∈ X, vec z.1 = -vec (f s).1 →
      ∃ c ∈ I, z.1 = (f s).1 + c := by
  classical
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn continuous_fst.continuousOn
  let B := M+|(f t).1|+1+Real.pi
  have hp : 0 < 2*Real.pi := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (B/(2*Real.pi))
  let c := fun k : ℤ => Real.pi+(k:ℝ)*(2*Real.pi)
  refine ⟨(Finset.Icc (-(N:ℤ)) (N:ℤ)).image c,?_⟩
  have hv : ∀ᶠ s in 𝓝 t, |(f s).1| < |(f t).1|+1 :=
    hf.fst.tendsto.abs.eventually_lt_const (by linarith)
  filter_upwards [hv] with s hs
  intro z hz he
  have hh : Real.cos (z.1-((f s).1+Real.pi)) = 1 := by
    rw [← vecInner,vecPi,← he,vecInner,sub_self,Real.cos_zero]
  obtain ⟨k,hk'⟩ := (Real.cos_eq_one_iff _).mp hh
  have hm : |z.1| ≤ M := by rw [← Real.norm_eq_abs]; exact hM z hz
  have hB : |(k:ℝ)*(2*Real.pi)| ≤ B := by
    rw [hk',abs_le]
    unfold B
    constructor <;> linarith [abs_lt.mp hs,abs_le.mp hm,abs_le.mp (le_refl |(f t).1|),Real.pi_pos]
  rw [abs_mul,abs_of_pos hp] at hB
  have hk'' : |(k:ℝ)| ≤ (N:ℝ) := ((le_div_iff₀ hp).mpr hB).trans hN.le
  rw [abs_le] at hk''
  refine ⟨c k,Finset.mem_image_of_mem c ?_,by unfold c; linarith⟩
  rw [Finset.mem_Icc]
  exact_mod_cast hk''

theorem minHeight {T : Table} (h : Valid T) (i : Fin T.n) {X : Set XY}
    (hk : IsCompact X) (hs : X ⊆ strip) :
    ∃ m : ℝ, 0 < m ∧ ∀ b : ℝ, -b ∈ offset T i '' X → m ≤ height (T.rad i) b := by
  rcases X.eq_empty_or_nonempty with he|he
  · exact ⟨1,zero_lt_one,by simp [he]⟩
  let f := fun z => height (T.rad i) (offset T i z)
  have hc : Continuous f := by unfold f height offset; fun_prop
  obtain ⟨z,hz,hm⟩ := hk.exists_isMinOn he hc.continuousOn
  refine ⟨f z,heightPos (h.positive i) (radiusBound h i (hs hz)),?_⟩
  rintro b ⟨u,hu,he⟩
  have hh := isMinOn_iff.mp hm u hu
  unfold f height at hh
  rwa [he,neg_div,Real.arcsin_neg,Real.cos_neg] at hh

theorem missedZero {T : Table} {i : Fin T.n} {X : Set XY} (hk : IsCompact X)
    {f : ℝ → XY} {t : ℝ} (hf : ContinuousAt f t) (hn : -(f t).2 ∉ offset T i '' X)
    (q A : ℝ) : fits q A X T i i 0 f t := by
  have hc : Continuous (offset T i) := by unfold offset; fun_prop
  refine ⟨∅,by simp,?_⟩
  filter_upwards [(displacedLim hf).snd_nhds.neg.eventually
    ((hk.image hc).isClosed.isOpen_compl.mem_nhds hn)] with v hv
  rintro z hz ⟨u,hu,_,hb⟩
  rw [visit] at hu
  exact (hv ⟨z,hz,by rwa [hu.2] at hb⟩).elim

theorem fitZero {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q)
    {X : Set XY} (hk : IsCompact X) (hs : X ⊆ strip) {m : ℝ} (hm : 0 < m)
    (hb : ∀ b : ℝ, -b ∈ offset T i '' X → m ≤ height (T.rad i) b)
    {f : ℝ → XY} {t : ℝ} (hf : steep (T.rad i) d f t) (hn : (f t).2 ≠ 0) :
    fits q (4/m) X T i i 0 f t := by
  classical
  by_cases he : -(f t).2 ∈ offset T i '' X
  case neg => exact missedZero hk hf.cont he _ _
  obtain ⟨G,hG,hg⟩ := hf.slope (h.positive i) H.gap (H.radii i).2 H.slope hn
  obtain ⟨I,hI⟩ := finiteLifts hk hf.cont
  let shift := fun c y => G (y-(c+2*Real.pi))+c
  refine ⟨I.image shift,?_,?_⟩
  · intro g hg'
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hg'
    intro y z
    unfold shift
    rw [add_sub_add_right_eq_sub]
    simpa only [sub_sub_sub_cancel_right] using hG (y-(c+2*Real.pi)) (z-(c+2*Real.pi))
  have hq : q ≤ 1 := by
    have hR := zero_lt_one.trans_le H.large
    have hd := H.gap
    rw [H.slope,div_le_iff₀ (by positivity)]
    linarith
  have hv : Tendsto (fun v : XY => v.1) (𝓝 (t,0)) (𝓝 t) := continuous_fst.continuousAt
  filter_upwards [hv.eventually hg,hv.eventually hI,bendBound (h.positive i) hf.cont hf.1]
    with v hg' hi hv'
  rintro z hz ⟨u,hu,he',hb'⟩
  rw [visit] at hu
  rw [hu.2] at he' hb'
  obtain ⟨c,hc,hx⟩ := hi z hz he'
  have hy : z.2-(c+2*Real.pi) =
      (turnLine (T.rad i) (displace (f v.1) v.2)).1 := by
    have ht := sectionArg h i (hs hz)
    rw [hb',neg_div,Real.arcsin_neg] at ht
    change _ = (f v.1).1-Real.pi-2*Real.arcsin ((displace (f v.1) v.2).2/T.rad i)
    linarith
  refine ⟨shift c,Finset.mem_image_of_mem _ hc,?_⟩
  unfold shift
  rw [hy,hx,add_sub_add_right_eq_sub]
  calc
    _ = |G (turnLine (T.rad i) (f v.1)).1-G
        (turnLine (T.rad i) (displace (f v.1) v.2)).1| := by rw [← hg']
    _ ≤ _ := (hG _ _).trans ((mul_le_of_le_one_left (abs_nonneg _) hq).trans
      (hv'.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
        (by norm_num) hm (hb _ he)) (abs_nonneg _))))

theorem turnWidth {a d t : ℝ} {f : ℝ → XY} (ha : 0 < a) (hd : 0 < d)
    (hf : steep a d f t) :
    ∃ G : XY → XY, Tendsto G (𝓝 (t,0)) (𝓝 (t,0)) ∧
      ∀ᶠ v : XY in 𝓝 (t,0), |(G v).2| ≤ |v.2| ∧
        turnLine a (displace (f v.1) v.2) =
          displace (turnLine a (f (G v).1)) (G v).2 := by
  obtain ⟨y,_,hy,_,_,hg,_⟩ := hf.turn ha hd
  let g := fun s => (turnLine a (f s)).1
  let u := hg.localInverse g y t hy
  have hu : HasStrictDerivAt u y⁻¹ (g t) := hg.to_localInverse hy
  have he : u (g t) = t := (hg.eventually_left_inverse hy).self_of_nhds
  let p := fun v : XY => displace (f v.1) v.2
  let s := fun v : XY => u (turnLine a (p v)).1
  let G := fun v : XY => (s v,(p v).2-(f (s v)).2)
  have hc : Continuous (turnLine a) := by unfold turnLine; fun_prop
  have hp : Tendsto p (𝓝 (t,0)) (𝓝 (f t)) := displacedLim hf.cont
  have hq : Tendsto (fun v => (turnLine a (p v)).1) (𝓝 (t,0)) (𝓝 (g t)) :=
    ((hc.tendsto _).comp hp).fst_nhds
  have hs : Tendsto s (𝓝 (t,0)) (𝓝 t) := by
    have h := hu.hasDerivAt.continuousAt.tendsto.comp hq
    rwa [he] at h
  have hr := hf.cont.tendsto.comp hs
  refine ⟨G,?_,?_⟩
  · have hb := hp.snd_nhds.sub hr.snd_nhds
    rw [sub_self] at hb
    exact hs.prodMk_nhds hb
  obtain ⟨hb,x,b,hx,hb',hx',hv⟩ := hf
  let B := height a (f t).2+d/2
  have hh := heightPos ha hb
  have hB : 0 < B := by unfold B; positivity
  have hB' : B < b := by unfold B; linarith
  obtain ⟨F,hF,h₁⟩ := strictGraph hx' hv (show 0 < 1/B by positivity) (by
    rw [abs_mul,abs_of_pos (hB.trans hB'),← mul_assoc,one_div,inv_mul_eq_div]
    exact lt_mul_of_one_lt_left (abs_pos.mpr hx) ((one_lt_div hB).mpr hB'))
  obtain ⟨L,hL,h₂⟩ := strictGraph (hasStrictDerivAt_id _) (angleBend ha hb) (half_pos hB) (by
    rw [abs_one,abs_of_pos (by positivity)]
    field_simp
    unfold B
    linarith)
  have hπ : Tendsto (fun v : XY => v.1) (𝓝 (t,0)) (𝓝 t) := continuous_fst.continuousAt
  filter_upwards [hq.eventually (hg.eventually_right_inverse hy),hπ.eventually h₁,
    hs.eventually h₁,hp.snd_nhds.eventually h₂,hr.snd_nhds.eventually h₂] with v he' hf₁ hf₂ hl₁ hl₂
  have heq : g (s v) = (turnLine a (p v)).1 := he'
  have he'' : 2*Real.arcsin ((p v).2/a)-2*Real.arcsin ((f (s v)).2/a) =
      (f v.1).1-(f (s v)).1 := by
    change (f (s v)).1-Real.pi-2*Real.arcsin ((f (s v)).2/a) =
      (f v.1).1-Real.pi-2*Real.arcsin ((p v).2/a) at heq
    linarith
  have h₃ : |(f v.1).1-(f (s v)).1| ≤ 1/B*|(f v.1).2-(f (s v)).2| := by
    rw [hf₁,hf₂]
    exact hF _ _
  have h₄ : |(p v).2-(f (s v)).2| ≤ B/2*|(f v.1).1-(f (s v)).1| := by
    rw [← he'']
    exact (show |(p v).2-(f (s v)).2| =
      |L (2*Real.arcsin ((p v).2/a))-L (2*Real.arcsin ((f (s v)).2/a))| from
        congrArg abs (congrArg₂ (fun a b : ℝ => a-b) hl₁ hl₂)).le.trans (hL _ _)
  constructor
  · have h₅ := h₄.trans (mul_le_mul_of_nonneg_left h₃ (half_pos hB).le)
    rw [← mul_assoc,show B/2*(1/B) = 1/2 by field_simp] at h₅
    change |(p v).2-(f (s v)).2| ≤ |v.2|
    have h₆ := abs_sub_le (f v.1).2 (p v).2 (f (s v)).2
    rw [show (f v.1).2-(p v).2 = -v.2 by unfold p displace; dsimp; ring,abs_neg] at h₆
    linarith
  apply Prod.ext
  · exact heq.symm
  change (p v).2 = (f (s v)).2 + ((p v).2 - (f (s v)).2)
  abel

theorem heightRoot {a b : ℝ} (ha : 0 < a) (hb : |b| ≤ a) :
    Real.sqrt (a^2-b^2) = height a b := by
  rcases hb.eq_or_lt with he|he
  · have ht : a^2-b^2 = 0 := by rw [← he,sq_abs,sub_self]
    rw [ht,Real.sqrt_zero,height]
    rcases (abs_eq ha.le).mp he with e|e <;>
      rw [e] <;> simp [neg_div,ha.ne',Real.arcsin_one,Real.cos_neg]
  rw [show a^2-b^2 = height a b^2 by linarith [heightSquare ha he],
    Real.sqrt_sq (heightPos ha he).le]

theorem Bounds.closedDeparture {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q) {j : Fin T.n} {x b : ℝ}
    (hb : |b| ≤ T.rad j) (k : Wall T) (t : ℝ) (ht : 0 < t)
    (hh : launchAt T j x b+t • vec x ∈ solid (wall T k)) : d ≤ t := by
  obtain ⟨hs,hn⟩ := weakLaunch h j x hb
  have he : k ≠ .inr j := by rintro rfl; exact hn t ht hh
  have hd := H.apart k _ he _ hh _ hs
  rwa [dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg ht.le,vecNorm,mul_one] at hd

theorem closedMotion {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q)
    {j k : Fin T.n} {w : List (Fin T.k)} {p : XY}
    (hp : |p.2| ≤ T.rad j) (hb : block T j p.1 p.2 w (some k)) :
    |(legMap T j k w p).2| < T.rad k ∧ d ≤ stepLength T j k w p := by
  rw [block] at hb
  obtain ⟨u,_,ha⟩ := hb
  obtain ⟨L,_,hd,he,hh,_⟩ := unrollLeg h ha
    (fun _ _ ht hh => H.closedDeparture h hp _ _ ht (hitSolid hh))
  have hx : contact T k u-T.c k =
      legOrigin T j k w + height (T.rad j) p.2 • vec (wordAngle T w p.1) +
      (parity w*p.2) • vec (wordAngle T w p.1+Real.pi/2) +
      L • vec (wordAngle T w p.1) := by
    rw [he,launchAt,heightRoot (h.positive j) hp,wordRay h,wordRay h,wordNormal,smul_smul,
      mul_comm p.2,add_sub_right_comm,add_sub_right_comm,add_sub_right_comm]
    rfl
  have hn := normalComponents (legOrigin T j k w) (wordAngle T w p.1)
    (height (T.rad j) p.2) (parity w*p.2) L
  rw [← hx] at hn
  obtain ⟨hr,hi,_⟩ := arrivalLine h k (p := legMap T j k w p) hh hn.1
  refine ⟨hr,?_⟩
  change ⟪vec (wordAngle T w p.1),contact T k u-T.c k⟫_ℝ =
    -height (T.rad k) (hop T j k w p).2 at hi
  unfold stepLength
  linarith only [hd,hi,hn.2]

theorem closedNear {T : Table} (h : Valid T) {i : Fin T.n}
    {w : List (Fin T.k)} {j : Option (Fin T.n)} {p : XY}
    (hp : |p.2| ≤ T.rad i) (hb : block T i p.1 p.2 w j) :
    ∀ᶠ y in 𝓝 p, y ∈ cylinder (T.rad i) → block T i y.1 y.2 w j := by
  rw [← eventually_nhdsWithin_iff]
  let l := 𝓝[cylinder (T.rad i)] p
  let P := rayPoint T i
  let V := fun y : XY => vec y.1
  have hc : Continuous P := by unfold P rayPoint launchAt vec; fun_prop
  have hv : Continuous V := by unfold V vec; fun_prop
  have hs : starts T l P V (P p) := by
    intro k hk
    have he : k = .inr i := by
      by_contra he
      exact Set.disjoint_left.mp (h.separate k _ he) hk (weakLaunch h i p.1 hp).1
    subst k
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (weakLaunch h i y.1 (show |y.2| < T.rad i from hy).le).2
  cases j with
  | none =>
    rw [block] at hb
    have hn : V p ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖V p‖ = 1 from vecNorm _]; norm_num)
    exact stableRay h hc.continuousWithinAt.tendsto hv.continuousWithinAt.tendsto hn hs hb
  | some j =>
    rw [block] at hb
    obtain ⟨_,_,hr⟩ := hb
    exact stableArrival h hc.continuousWithinAt.tendsto hv.continuousWithinAt.tendsto
      (Eventually.of_forall fun _ => vecNorm _) hs hr

theorem wedgeNeg (u v : Plane) : wedge (-u) v = -wedge u v := by
  simp [wedge]
  ring

theorem atVisit.inside {T : Table} (h : Valid T) {i j : Fin T.n} {n : ℕ} {z p : XY}
    (hz : z ∈ strip) (hv : atVisit T i j n z p) : p ∈ cylinder (T.rad j) := by
  obtain ⟨u,hu,_,hb⟩ := hv
  have he := radiusBound h j (visitPasses h hz hu).1
  rwa [hb,abs_neg] at he

theorem atVisit.reverse {T : Table} (h : Valid T) {i j : Fin T.n} {n : ℕ} {z p : XY}
    (hz : z ∈ strip) (hv : atVisit T i j (n+1) z p) :
    ∃ k u, visit T i z n k u ∧ ∃ w : List (Fin T.k),
      arrive T (contact T k u) (-vec u.2) (w.map Sum.inl ++ [Sum.inr k])
        (rayPoint T j (turnLine (T.rad j) p)) (vec (turnLine (T.rad j) p).1) := by
  obtain ⟨u,hu,he,hb⟩ := hv
  rw [visit] at hu
  obtain ⟨k,v,hv,hs,l,ha⟩ := hu
  have hr := reverseArrival h (intoPast h k (visitPasses h hz hv).1) (vecNorm _) ha
  rw [pastVector h] at hr
  have hh := intoPast h j hs
  have hn := offsetOut T j u
  rw [he,neg_neg] at hh
  rw [he,wedgeNeg,hb,neg_inj] at hn
  obtain ⟨hp,_,hq,hv'⟩ := arrivalLine h j (p := p) hh hn
  refine ⟨k,v,hv,l.reverse,?_⟩
  have hp' : turnLine (T.rad j) p ∈ cylinder (T.rad j) := hp
  unfold rayPoint
  rw [lineLaunch h j hp',hq,hv']
  rw [he,neg_neg] at hr
  exact hr

theorem atVisit.step {T : Table} (h : Valid T) {i j k : Fin T.n} {n : ℕ} {z p : XY}
    {w : List (Fin T.k)} (hz : z ∈ strip) (hv : atVisit T i j (n+1) z p)
    (ha : block T j (turnLine (T.rad j) p).1 (turnLine (T.rad j) p).2 w (some k)) :
    atVisit T i k n z (legMap T j k w (turnLine (T.rad j) p)) := by
  obtain ⟨l,u,hu,v,hr⟩ := hv.reverse h hz
  rw [block] at ha
  obtain ⟨_,_,ha⟩ := ha
  obtain ⟨hl,hw,_,_⟩ := firstArrivalEq h ha hr
  subst l
  subst v
  let q := turnLine (T.rad j) p
  have hi := hv.inside h hz
  have hq : q ∈ cylinder (T.rad j) := hi
  obtain ⟨L,_,_,he,_,hf⟩ := unrollLeg h (d := 0) hr (fun _ _ ht _ => ht.le)
  have hb := (legComponents h j k w hq he).1
  have ht := undoReflect h (.inr k) (contact T k u)
    (vecNorm (wordAngle T w (turnLine (T.rad j) p).1))
  rw [← hf,neg_neg,diskReflect h] at ht
  refine ⟨u,hu,ht,?_⟩
  rw [← offsetOut,ht,wedgeNeg]
  exact congrArg Neg.neg hb

theorem atVisit.none {T : Table} (h : Valid T) {i j : Fin T.n} {n : ℕ} {z p : XY}
    {w : List (Fin T.k)} (hz : z ∈ strip) (hv : atVisit T i j (n+1) z p)
    (ha : block T j (turnLine (T.rad j) p).1 (turnLine (T.rad j) p).2 w none) : False := by
  obtain ⟨_,_,_,_,hr⟩ := hv.reverse h hz
  rw [block] at ha
  exact noFlatTail h hr ha

def spreading (a : ℝ) (f : ℝ → XY) (t : ℝ) : Prop :=
  |(f t).2| ≤ a ∧ ∃ x v : ℝ, x ≠ 0 ∧ -height a (f t).2 ≤ v ∧ v ≤ 0 ∧
    HasStrictDerivAt (fun s => (f s).1) x t ∧ HasStrictDerivAt (fun s => (f s).2) (v*x) t

theorem spreading.cont {a t : ℝ} {f : ℝ → XY} (hf : spreading a f t) : ContinuousAt f t := by
  obtain ⟨_,_,_,_,_,_,hx,hy⟩ := hf
  exact hx.hasDerivAt.continuousAt.tendsto.prodMk_nhds hy.hasDerivAt.continuousAt.tendsto

theorem cutDeriv (T : Table) (i : Fin T.n) (w : List (Fin T.k)) (j : Wall T) (s : Bool) (x : ℝ) :
    HasStrictDerivAt (cutValue T i (some (w,j),s))
      ⟪vec (wordAngle T w x),markOrigin T i w j s⟫_ℝ x := by
  let o := markOrigin T i w j s
  have hd := (offsetDeriv o (wordAngle T w x)).comp x (angleDeriv T w x)
  have he := ((hasStrictDerivAt_const x (markRadius T s j)).sub hd).const_mul (parity w)
  rw [show parity w*(0- -⟪vec (wordAngle T w x),o⟫_ℝ * parity w) =
    ⟪vec (wordAngle T w x),o⟫_ℝ by rcases parityCases w with e|e <;> rw [e] <;> ring] at he
  exact he

theorem spreadRegular {T : Table} (h : Valid T) (i : Fin T.n) (f : ℝ → XY) :
    ∀ᵐ t : ℝ, spreading (T.rad i) f t → regularBlock T i (f t).1 (f t).2 := by
  let B := fun l t => (f t).2-cutValue T i l (f t).1
  have he : ∀ᵐ t : ℝ, ∀ l a, a ≠ 0 → HasStrictDerivAt (B l) a t → B l t ≠ 0 :=
    ae_all_iff.mpr fun l => strictPull (Measure.ae_ne volume 0) (B l)
  filter_upwards [he,strictPull (typicalBlock h i) (fun t => (f t).1)] with t ht hu
  rintro ⟨hb,x,v,hx,hv,_,h₁,h₂⟩
  have hh := hu x hx h₁
  by_contra hn
  obtain ⟨w,j,s,ha⟩ := hh.2.1 (f t).2 hb hn
  obtain ⟨hc,L,hL,_,hl⟩ := touchGeometry h (d := 0) ha (fun _ _ ht _ => ht.le)
  rw [heightRoot (h.positive i) hb] at hl
  have hd := h₂.sub ((cutDeriv T i w j s (f t).1).comp t h₁)
  apply ht (some (w,j),s) _ _ hd (sub_eq_zero.mpr hc)
  rw [← sub_mul]
  exact mul_ne_zero (by linarith) hx

theorem spreadNext {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q)
    {j k : Fin T.n} {w : List (Fin T.k)} {f : ℝ → XY} {t : ℝ}
    (hf : spreading (T.rad j) f t)
    (hb : block T j (f t).1 (f t).2 w (some k)) :
    steep (T.rad k) d (legMap T j k w ∘ f) t := by
  obtain ⟨hp,x,v,hx,hv,_,h₁,h₂⟩ := hf
  obtain ⟨hr,hl⟩ := closedMotion h H hp hb
  have hn : parity w ≠ 0 := by rcases parityCases w with e|e <;> rw [e] <;> norm_num
  let b := v-⟪vec (wordAngle T w (f t).1),legOrigin T j k w⟫_ℝ
  have he := (angleDeriv T w (f t).1).comp t h₁
  refine ⟨hr,parity w*x,b,mul_ne_zero hn hx,?_,he,?_⟩
  · change height (T.rad k) (hop T j k w (f t)).2 + d ≤ b
    unfold b
    unfold stepLength at hl
    linarith
  have h₃ := (offsetDeriv (legOrigin T j k w) (wordAngle T w (f t).1)).comp t he
  have h₄ := (h₂.const_mul (parity w)).add h₃
  rw [show b*(parity w*x) = parity w*(v*x) +
    -⟪vec (wordAngle T w (f t).1),legOrigin T j k w⟫_ℝ * (parity w*x) by unfold b; ring]
  exact h₄

def turnControl (a : ℝ) (f g : ℝ → XY) (t : ℝ) : Prop :=
  ∃ G : XY → XY, Tendsto G (𝓝 (t,0)) (𝓝 (t,0)) ∧
    ∀ᶠ v : XY in 𝓝 (t,0), |(G v).2| ≤ |v.2| ∧
      turnLine a (displace (f v.1) v.2) = displace (g (G v).1) (G v).2

theorem legDisplace (T : Table) (j k : Fin T.n) (w : List (Fin T.k)) (p : XY) (e : ℝ) :
    legMap T j k w (displace p e) = displace (legMap T j k w p) (parity w*e) := by
  apply Prod.ext
  · rfl
  unfold legMap displace
  dsimp only
  ring

theorem fitStep {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q)
    {X : Set XY} (hs : X ⊆ strip) {n : ℕ} {A : ℝ} (ha : 0 < A)
    (ih : ∀ (k : Fin T.n) (f : ℝ → XY), ∀ᵐ t : ℝ,
      steep (T.rad k) d f t → fits q A X T i k n f t)
    (j : Fin T.n) (f g : ℝ → XY) :
    ∀ᵐ t : ℝ, spreading (T.rad j) g t → turnControl (T.rad j) f g t →
      fits q A X T i j (n+1) f t := by
  have he : ∀ᵐ t : ℝ, ∀ k w, steep (T.rad k) d (legMap T j k w ∘ g) t →
      fits q A X T i k n (legMap T j k w ∘ g) t :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun w => ih k _
  filter_upwards [he,spreadRegular h j g] with t ht hr
  rintro hg ⟨G,hG,he⟩
  obtain ⟨w,k,hb⟩ := hr hg
  have hm := ((displacedLim hg.cont).comp hG).eventually (closedNear h hg.1 hb)
  have hc : ∀ᶠ v : XY in 𝓝 (t,0), ∀ z ∈ X, atVisit T i j (n+1) z (displace (f v.1) v.2) →
      block T j (turnLine (T.rad j) (displace (f v.1) v.2)).1
        (turnLine (T.rad j) (displace (f v.1) v.2)).2 w k := by
    filter_upwards [hm,he] with v hv hv'
    intro z hz hu
    have hi := hu.inside h (hs hz)
    change turnLine (T.rad j) (displace (f v.1) v.2) ∈ cylinder (T.rad j) at hi
    rw [hv'.2] at hi ⊢
    exact hv hi
  cases k with
  | none =>
    refine ⟨∅,by simp,?_⟩
    filter_upwards [hc] with v hv
    exact fun z hz hu => (hu.none h (hs hz) (hv z hz hu)).elim
  | some k =>
    obtain ⟨F,hF,hh⟩ := ht k w (spreadNext h H hg hb)
    have hG' : Tendsto (fun v => ((G v).1,parity w*(G v).2)) (𝓝 (t,0)) (𝓝 (t,0)) := by
      simpa only [mul_zero] using hG.fst_nhds.prodMk_nhds (hG.snd_nhds.const_mul (parity w))
    refine ⟨F,hF,?_⟩
    filter_upwards [hc,he,hG'.eventually hh] with v hv hv' hv''
    intro z hz hu
    have hw := hu.step h (hs hz) (hv z hz hu)
    rw [hv'.2,legDisplace] at hw
    obtain ⟨u,hU,hu'⟩ := hv'' z hz hw
    refine ⟨u,hU,hu'.trans (mul_le_mul_of_nonneg_left ?_ ha.le)⟩
    change |parity w*(G v).2| ≤ |v.2|
    rcases parityCases w with e|e <;> simpa [e] using hv'.1

theorem fitRegular {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q) (_D : Atlas T d)
    {X : Set XY} (hk : IsCompact X) (hs : X ⊆ strip) :
    ∃ A, 0 < A ∧ ∀ (n : ℕ) (j : Fin T.n) (f : ℝ → XY), ∀ᵐ t : ℝ,
      steep (T.rad j) d f t → fits q A X T i j n f t := by
  obtain ⟨m,hm,hb⟩ := minHeight h i hk hs
  have ha : 0 < 4/m := by positivity
  refine ⟨4/m,ha,?_⟩
  intro n
  induction n with
  | zero =>
    intro j f
    filter_upwards [strictPull (Measure.ae_ne volume 0) (fun t => (f t).2)] with t ht
    intro hf
    by_cases he : j = i
    · subst j
      apply fitZero h H hk hs hm hb hf
      obtain ⟨hu,x,v,hx,hv,_,hd⟩ := hf
      have hv' : 0 < v := (add_pos (heightPos (h.positive _) hu) H.gap).trans_le hv
      exact ht _ (mul_ne_zero hv'.ne' hx) hd
    refine ⟨∅,by simp,?_⟩
    filter_upwards with v
    rintro z _ ⟨u,hu,_⟩
    rw [visit] at hu
    exact (he hu.1).elim
  | succ n ih =>
    intro j f
    filter_upwards [fitStep h H hs ha ih j f (turnLine (T.rad j) ∘ f)] with t ht
    intro hf
    exact ht ⟨hf.1.le,hf.turn (h.positive j) H.gap⟩ (turnWidth (h.positive j) H.gap hf)

theorem tangentControl {a b : ℝ} (t : ℝ) :
    turnControl a (fun x => (x+Real.pi,b))
      (fun x => (x-2*Real.arcsin (b/a),b)) t := by
  let y := fun v : XY => v.1-2*Real.arcsin ((b+v.2)/a)+2*Real.arcsin (b/a)
  let G := fun v : XY => (y v,v.2)
  have hc : Continuous G := by unfold G y; fun_prop
  have he : G (t,0) = (t,0) := by simp [G,y]
  refine ⟨G,by simpa only [he] using hc.tendsto (t,0),?_⟩
  filter_upwards with v
  refine ⟨le_rfl,?_⟩
  unfold turnLine displace G y
  dsimp only
  rw [add_sub_cancel_right,add_sub_cancel_right]

theorem fitTangent {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY}
    {a d R K ρ q : ℝ} (H : Bounds T i U a d R K ρ q)
    {X : Set XY} (hk : IsCompact X) (hs : X ⊆ strip) {A : ℝ} (ha : 0 < A)
    (ih : ∀ (n : ℕ) (j : Fin T.n) (f : ℝ → XY), ∀ᵐ t : ℝ,
      steep (T.rad j) d f t → fits q A X T i j n f t)
    (j : Fin T.n) (n : ℕ) {b : ℝ} (hb : |b| = T.rad j) :
    ∀ᵐ t : ℝ, fits q A X T i j n (fun x => (x+Real.pi,b)) t := by
  cases n with
  | zero =>
    filter_upwards with t
    by_cases he : j = i
    · subst j
      apply missedZero hk (by fun_prop)
      rintro ⟨z,hz,hh⟩
      have hn := radiusBound h i (hs hz)
      rw [hh,abs_neg] at hn
      exact hb.not_lt hn
    refine ⟨∅,by simp,?_⟩
    filter_upwards with v
    rintro z _ ⟨u,hu,_⟩
    rw [visit] at hu
    exact (he hu.1).elim
  | succ n =>
    let g := fun x => (x-2*Real.arcsin (b/T.rad j),b)
    filter_upwards [fitStep h H hs ha (ih n) j (fun x => (x+Real.pi,b)) g] with t ht
    refine ht ⟨hb.le,1,0,one_ne_zero,?_,le_rfl,?_,?_⟩ (tangentControl t)
    · change -height (T.rad j) b ≤ 0
      rw [← heightRoot (h.positive j) hb.le]
      exact neg_nonpos.mpr (Real.sqrt_nonneg _)
    · have he := (hasStrictDerivAt_id t).sub (hasStrictDerivAt_const t (2*Real.arcsin (b/T.rad j)))
      rw [sub_zero] at he
      exact he
    · rw [zero_mul]
      exact hasStrictDerivAt_const _ _

theorem fitCut {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    {X : Set XY} (hk : IsCompact X) (hs : X ⊆ strip) :
    ∃ A, 0 < A ∧ ∀ (j : Fin T.n) (n : ℕ) (l : CutLabel T) (M : ℝ),
      ∀ᵐ x : ℝ, x ∈ cutDomain T j M l → fits q A X T i j n (centerLine T j l) x := by
  obtain ⟨A,ha,ih⟩ := fitRegular h H D hk hs
  refine ⟨A,ha,?_⟩
  rintro j n ⟨_|⟨w,k⟩,s⟩ M
  · have hb : |-markRadius T s (.inr j)| = T.rad j := by
      cases s <;> simp [markRadius,abs_of_pos (h.positive j)]
    filter_upwards [fitTangent h H hk hs ha ih j n hb] with t ht
    exact fun _ => ht
  filter_upwards [ih n j (centerLine T j (some (w,k),s))] with t ht
  rintro ⟨_,hc⟩
  change ∃ b, |b| < T.rad j ∧ touches T w k s (launchAt T j t b) t at hc
  obtain ⟨b,hb,hb'⟩ := hc
  obtain ⟨he,L,_,hL,hl⟩ := touchGeometry h hb' (H.closedDeparture h hb.le)
  apply ht
  let v := ⟪vec (wordAngle T w t),markOrigin T j w k s⟫_ℝ
  refine ⟨?_,1,-v,one_ne_zero,?_,?_,?_⟩
  · change |-cutValue T j (some (w,k),s) t| < T.rad j
    rwa [← he,abs_neg]
  · change height (T.rad j) (-cutValue T j (some (w,k),s) t)+d ≤ -v
    rw [← he,← heightRoot (h.positive j) (by simpa only [abs_neg] using hb.le),neg_sq]
    unfold v
    linarith
  · have h' := (hasStrictDerivAt_id t).add (hasStrictDerivAt_const t Real.pi)
    rw [add_zero] at h'
    exact h'
  · rw [mul_one]
    exact (cutDeriv T j w k s t).neg

theorem fits.patch {T : Table} {i j : Fin T.n} {X : Set XY} {A q K ρ x : ℝ}
    {n : ℕ} {l : CutLabel T} (ha : 0 < A) (hK : 0 < K) (hp : 0 < ρ) (hp' : ρ ≤ 1)
    (hf : fits q A X T i j n (centerLine T j l) x) :
    ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ ∃ F : Finset (ℝ → ℝ), (∀ g ∈ F, slopeBound q g) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ X, z ∈ visitBand T i j n K ρ l V r →
        ∃ g ∈ F, |z.1-g z.2| ≤ A*K*r := by
  obtain ⟨F,hF,hf⟩ := hf
  rw [nhds_prod_eq,eventually_prod_iff] at hf
  obtain ⟨P,hP,Q,hQ,hf⟩ := hf
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp hP
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hQ
  refine ⟨V,ho,hx,F,hF,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hK)] with r hr
  rintro z hz ⟨u,hv,hu,he⟩
  let e := cutValue T j l u.1-offset T j u
  have hb : |e| ≤ K*r := by
    unfold e
    rw [abs_sub_comm]
    exact he.trans (mul_le_of_le_one_right (mul_pos hK hr.1).le (pow_le_one₀ hp.le hp'))
  have hq : Q e := hd (show e ∈ Metric.closedBall (0 : ℝ) δ by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    exact hb.trans (by linarith [(lt_div_iff₀ hK).mp hr.2]))
  have ht : atVisit T i j n z (displace (centerLine T j l u.1) e) := by
    refine ⟨u,hv,?_,?_⟩
    · change vec u.1 = -vec (u.1+Real.pi)
      rw [vecPi,neg_neg]
    change offset T j u = -(-cutValue T j l u.1 + e)
    unfold e
    ring
  obtain ⟨g,hg,hh⟩ := hf (hV hu) hq z hz ht
  refine ⟨g,hg,hh.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb ha.le

theorem singleBand {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    {X : Set XY} (hk : IsCompact X) (hs : X ⊆ strip) :
    ∃ A, 0 < A ∧ ∀ (j : Fin T.n) (n : ℕ) (l : CutLabel T) (M : ℝ),
      graphCover X q A (visitBand T i j n K ρ l (cutDomain T j M l)) := by
  classical
  obtain ⟨A,hA,ha⟩ := fitCut h H D hk hs
  obtain ⟨hp,hp',hK,_⟩ := H.constants
  obtain ⟨C,hC,hc⟩ := visitBandCost h D i hk hs hK hp
  refine ⟨A*K,mul_pos hA hK,?_⟩
  intro j n l M ε he
  let S := cutDomain T j M l
  let G := {x ∈ S | fits q A X T i j n (centerLine T j l) x}
  choose V ho hv F hF hf using fun x : G => x.property.2.patch hA hK hp hp'
  let W := Set.Icc (-M) M ∩ ⋃ x, V x
  have hm : MeasurableSet W := measurableSet_Icc.inter (isOpen_iUnion ho).measurableSet
  have hw : volume W ≠ ⊤ := ne_top_of_le_ne_top isCompact_Icc.measure_ne_top
    (measure_mono Set.inter_subset_left)
  have hsw : S ≤ᵐ[volume] W := by
    filter_upwards [ha j n l M] with x hx
    intro hx'
    exact ⟨abs_le.mp hx'.1,Set.mem_iUnion.mpr ⟨⟨x,hx',hx hx'⟩,hv _⟩⟩
  obtain ⟨L,hl,hL,hle⟩ := hm.exists_isCompact_sdiff_lt hw
    (ENNReal.ofReal_pos.mpr (div_pos he hC)).ne'
  obtain ⟨I,hI⟩ := hL.elim_finite_subcover V ho (fun _ hx => (hl hx).2)
  refine ⟨I.biUnion F,?_,?_⟩
  · intro g hg
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hg
    exact hF x g hx
  have hu := (eventually_all_finset I).mpr (fun x _ => hf x)
  filter_upwards [hu,self_mem_nhdsWithin] with r hr hr'
  refine ⟨X ∩ visitBand T i j n K ρ l (S \ L) r,?_,?_⟩
  · have hx : volume (S \ L) ≤ ENNReal.ofReal (ε/C) := by
      refine le_trans (measure_mono_ae ?_) hle.le
      filter_upwards [hsw] with x hx
      exact fun h' => ⟨hx h'.1,h'.2⟩
    have hp'' : ENNReal.ofReal ρ ^ n ≤ 1 :=
      pow_le_one₀ bot_le (ENNReal.ofReal_lt_one.mpr H.ratioStrict).le
    refine (hc j n l _ r hr').trans ?_
    rw [ENNReal.ofReal_mul he.le]
    apply mul_le_mul_left
    refine (mul_le_of_le_one_right bot_le hp'').trans ?_
    refine (mul_le_mul_right hx _).trans ?_
    rw [← ENNReal.ofReal_mul hC.le,mul_div_cancel₀ _ hC.ne']
  rintro z hz ⟨u,hv',hs',hh⟩
  by_cases ht : u.1 ∈ L
  · obtain ⟨x,hx,hx'⟩ := Set.mem_iUnion₂.mp (hI ht)
    obtain ⟨g,hg,hg'⟩ := hr x hx z hz ⟨u,hv',hx',hh⟩
    exact Or.inr ⟨g,Finset.mem_biUnion.mpr ⟨x,hx,hg⟩,hg'⟩
  exact Or.inl ⟨hz,u,hv',⟨hs',ht⟩,hh⟩

theorem marginSame {T : Table} (h : Valid T) (i : Fin T.n) {u v : XY}
    (hu : u ∈ strip) (hv : v ∈ strip) (he : contact T i v = contact T i u)
    (hf : vec v.1 = vec u.1) {r : ℝ} (hm : margin T i v r) : margin T i u r := by
  have hc : coincident T i (sectionLine T i v) (sectionLine T i u) := by
    refine ⟨?_,hf⟩
    unfold rayPoint sectionLine
    dsimp only
    rwa [launchContact h i hv,launchContact h i hu]
  have hb : offset T i v = offset T i u :=
    (coincidentLine h (lineChart h i |>.1 hv) (lineChart h i |>.1 hu) hc).2
  have h₀ : Real.cos v.1 = Real.cos u.1 := by simpa [vec] using congrArg (fun a : Plane => a 0) hf
  have h₁ : Real.sin v.1 = Real.sin u.1 := by simpa [vec] using congrArg (fun a : Plane => a 1) hf
  obtain ⟨w,j,hw⟩ := hm
  rw [hb] at hw
  refine ⟨w,j,?_⟩
  intro b ht
  have hp : launchAt T i v.1 b = launchAt T i u.1 b := by
    simp [launchAt,vec,Real.cos_add,Real.sin_add,h₀,h₁]
  obtain ⟨hr,ha⟩ := hw b ht
  refine ⟨hr,?_⟩
  cases j <;> rw [block] at ha ⊢ <;> rwa [hp,hf] at ha

theorem boundedFailure {T : Table} (h : Valid T) (i : Fin T.n) {z : XY} (hz : z ∈ strip)
    {M K ρ r : ℝ} (hm : 2*Real.pi ≤ M) (hx : |z.1| ≤ M) (hb : z ∈ unstableSet T i K ρ r) :
    ∃ n j u, visit T i z n j u ∧ |u.1| ≤ M ∧ ¬margin T j u (K*r*ρ^n) := by
  change ¬ stable T i z K ρ r at hb
  unfold stable at hb
  push Not at hb
  obtain ⟨n,j,u,hv,hn⟩ := hb
  cases n with
  | zero =>
    rw [visit] at hv
    obtain ⟨hj,hu⟩ := hv
    subst j
    subst u
    exact ⟨0,i,z,by rw [visit]; exact ⟨rfl,rfl⟩,hx,hn⟩
  | succ n =>
    have hu := (visitPasses h hz hv).1
    obtain ⟨v,hs,ha,he,hf⟩ := wrapSection h j hu
    refine ⟨n+1,j,v,?_,by rw [abs_of_nonneg ha.1]; exact ha.2.le.trans hm,
      fun hh => hn (marginSame h j hu hs he hf hh)⟩
    rw [visit] at hv ⊢
    obtain ⟨k,w,hw,_,l,hl⟩ := hv
    exact ⟨k,w,hw,hs,l,by rwa [he,hf]⟩

theorem stableBands {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    {X : Set XY} (hk : IsCompact X) (hs : X ⊆ strip) :
    ∃ A, 0 < A ∧ graphCover X q A (unstableSet T i K ρ) := by
  obtain ⟨A,hA,ha⟩ := singleBand h H D hk hs
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn continuous_fst.continuousOn
  let M := max B (2*Real.pi)
  obtain ⟨hρ,_,hK,_⟩ := H.constants
  obtain ⟨C,hC,hc⟩ := visitBandCost h D i hk hs hK hρ
  let E := fun t : Fin T.n × CutLabel T × ℕ =>
    visitBand T i t.1 t.2.2 K ρ t.2.1 (cutDomain T t.1 M t.2.1)
  let c := fun t : Fin T.n × CutLabel T × ℕ =>
    ENNReal.ofReal C * volume (cutDomain T t.1 M t.2.1) * ENNReal.ofReal ρ ^ t.2.2
  refine ⟨A,hA,graphCover.collect (E := E) (c := c)
    (fun t => ha t.1 t.2.2 t.2.1 M) ?_ ?_ ?_⟩
  · rw [ENNReal.tsum_prod',tsum_fintype,ENNReal.sum_ne_top]
    intro j _
    rw [ENNReal.tsum_prod']
    simp only [c,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (countCuts h j M))
      (tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr H.ratioStrict)).ne
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact fun t => hc t.1 t.2.2 t.2.1 _ r hr
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  let P := fun j x => ∀ y r, (x,y) ∈ strip → |x| ≤ M → 0 < r → ¬margin T j (x,y) r →
    ∃ l, x ∈ cutDomain T j M l ∧ |offset T j (x,y)-cutValue T j l x| ≤ r
  have he := typicalVisit h D i hk hs P (fun j => marginCut h j M)
  refine measure_mono_null ?_ (ae_iff.mp he)
  rintro z ⟨⟨hz,hb⟩,hn⟩ hp
  have hw : |z.1| ≤ M := by rw [← Real.norm_eq_abs]; exact (hB z hz).trans (le_max_left _ _)
  obtain ⟨n,j,u,hv,hx,hm⟩ := boundedFailure h i (hs hz) (le_max_right _ _) hw hb
  obtain ⟨l,hl,hd⟩ := hp hz n j u hv u.2 _ (visitPasses h (hs hz) hv).1 hx
    (show 0 < K*r*ρ^n by positivity) hm
  exact hn (Set.mem_iUnion.mpr ⟨(j,l,n),u,hv,hl,hd⟩)

theorem graphCover.thin {X : Set XY} {q A : ℝ} {B : ℝ → Set XY}
    (hk : IsCompact X) (ha : 0 < A) (hb : graphCover X q A B) :
    thin X q A B := by
  intro ε he
  obtain ⟨F,hF,hv⟩ := hb _ (half_pos he)
  obtain ⟨G,hG,hd,hw⟩ := separateGraphs hk ha F hF _ (half_pos he)
  refine ⟨G,hG,hd,?_⟩
  filter_upwards [hv,self_mem_nhdsWithin] with r hv' hr
  obtain ⟨V,hV,hv⟩ := hv'
  obtain ⟨W,hW,hw⟩ := hw r hr
  refine ⟨toMeasurable volume (V ∪ W),measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measure_toMeasurable]
    exact bandPair he hr hV hW
  intro z hz hg
  rcases hv z hz hg with h|h
  · exact Or.inl (subset_toMeasurable _ _ (Or.inl h))
  exact (hw z hz h).imp_left fun h' => subset_toMeasurable _ _ (Or.inr h')

theorem stableCost {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    {X : Set XY} (hk : IsCompact X) (hs : X ⊆ strip) :
    ∃ A, 0 < A ∧ thin X q A (unstableSet T i K ρ) := by
  obtain ⟨A,ha,hb⟩ := stableBands h H D hk hs
  exact ⟨A,ha,hb.thin hk ha⟩

theorem narrow.extend {S : Set XY} {q : ℝ} (hs : narrow q S) (hq : 0 ≤ q) :
    ∃ f : ℝ → ℝ, LipschitzWith ⟨q,hq⟩ f ∧ ∀ z ∈ S, z.1 = f z.2 := by
  classical
  let I := Prod.snd '' S
  have he (y : ℝ) (hy : y ∈ I) : ∃ x, (x,y) ∈ S := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨_,hz⟩
  let f := fun y => if h : y ∈ I then (he y h).choose else 0
  have hf (y : ℝ) (hy : y ∈ I) : (f y,y) ∈ S := by
    unfold f
    rw [dif_pos hy]
    exact (he y hy).choose_spec
  have hl : LipschitzOnWith ⟨q,hq⟩ f I := by
    apply LipschitzOnWith.of_dist_le_mul
    exact fun x hx y hy => hs _ (hf x hx) _ (hf y hy)
  obtain ⟨g,hg,heq⟩ := hl.extend_real
  refine ⟨g,hg,?_⟩
  intro z hz
  have hy : z.2 ∈ I := ⟨z,hz,rfl⟩
  have hd : |z.1-f z.2| ≤ q*|z.2-z.2| := hs _ hz _ (hf _ hy)
  rw [← heq hy]
  rw [sub_self,abs_zero,mul_zero] at hd
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _)))

theorem narrow.band {S X : Set XY} {q : ℝ} (hs : narrow q S) (hq : 0 ≤ q) (w : ℝ) :
    volume (X ∩ tube w S) ≤ volume (Prod.snd '' X) * ENNReal.ofReal (2*((1+q)*w)) := by
  obtain ⟨f,hf,hg⟩ := hs.extend hq
  refine le_trans (measure_mono ?_) ((orientArea true _).trans
    (graphBand f hf.continuous.measurable (Prod.snd '' X) ((1+q)*w)))
  rintro z ⟨hz,p,hp,hd⟩
  have h₁ := coordDiff.mp hd
  have h₂ : |f p.2-f z.2| ≤ q*|p.2-z.2| := hf.dist_le_mul _ _
  rw [← hg p hp,abs_sub_comm p.2] at h₂
  refine ⟨⟨z,hz,rfl⟩,show |z.1-f z.2| ≤ _ from ?_⟩
  linarith only [abs_sub_le z.1 p.1 (f z.2),h₁.1,h₂,mul_le_mul_of_nonneg_left h₁.2 hq]

theorem thin.negligible {X : Set XY} {q A : ℝ} {B : ℝ → Set XY} (hk : IsCompact X)
    (hq : 0 ≤ q) (ht : thin X q A B) :
    volume {z ∈ X | ∀ r : ℝ, 0 < r → z ∈ B r} = 0 := by
  obtain ⟨F,hF,_,hv⟩ := ht 1 zero_lt_one
  let C := volume (Prod.snd '' X)
  let B := fun r : ℝ => C * ENNReal.ofReal (2*((1+q)*(A*r)))
  have hc : C ≠ ⊤ := (hk.image continuous_snd).measure_lt_top.ne
  have hb : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have he : Continuous (fun r : ℝ => 2*((1+q)*(A*r))) := by fun_prop
    have hl := ENNReal.tendsto_ofReal ((he.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    simpa [B] using ENNReal.Tendsto.const_mul hl (Or.inr hc)
  have hsum : Tendsto (fun r => ∑ _s ∈ F, B r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum F (fun _ _ => hb))
  have ht' : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ))))
  have he := ht'.add hsum
  rw [zero_add] at he
  apply le_bot_iff.mp
  apply ge_of_tendsto he
  filter_upwards [hv,self_mem_nhdsWithin] with r hr hr'
  obtain ⟨V,_,hm,hs⟩ := hr
  rw [one_mul] at hm
  let E := fun S => X ∩ tube (A*r) S
  refine le_trans (measure_mono ?_) ((measure_union_le V (⋃ S ∈ F, E S)).trans
    (add_le_add hm ((measure_biUnion_finset_le F E).trans (Finset.sum_le_sum
      (fun S hS => (hF S hS).2.band hq _)))))
  rintro z ⟨hz,hz'⟩
  rcases hs _ hz (hz' r hr') with he|⟨S,hS,h₁⟩
  · exact Or.inl he
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨S,hS,hz,h₁⟩)

theorem labelsAgree {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY} {a d R K ρ q A : ℝ}
    (H : Bounds T i U a d R K ρ q) (D : Atlas T d)
    {X : Set XY} (hk : IsCompact X) (hs : X ⊆ strip) (hu : U ∪ reversed '' U ⊆ X)
    (ht : thin X q A (unstableSet T i K ρ)) :
    volume {z ∈ U | ¬ (z ∈ escape T i ↔ z ∈ past T i)} = 0 := by
  have hq : 0 ≤ q := by
    have hd := H.gap
    have hR := zero_lt_one.trans_le H.large
    rw [H.slope]
    positivity
  let E := {z ∈ U ∪ reversed '' U | z ∈ past T i ∧ z ∉ escape T i}
  have hn : volume (⋂ n, X ∩ surviving T i n) = 0 := by
    apply le_bot_iff.mp
    apply ge_of_tendsto (survivingLimit h D i hk hs)
    exact Eventually.of_forall fun n => measure_mono (Set.iInter_subset _ n)
  have he : volume E = 0 := by
    refine measure_mono_null ?_ (measure_union_null (ht.negligible hk hq) hn)
    rintro z ⟨hz,hp,he⟩
    by_cases hb : ∀ r : ℝ, 0 < r → z ∈ unstableSet T i K ρ r
    · exact Or.inl ⟨hu hz,hb⟩
    push Not at hb
    obtain ⟨r,hr,hb⟩ := hb
    have hst : stable T i z K ρ r := not_not.mp hb
    right
    apply Set.mem_iInter.mpr
    intro n
    refine ⟨hu hz,hp,?_⟩
    obtain ⟨C,hi,hc⟩ := nonescapingCourse h H D hr.le (y := z) ⟨hz,hst⟩ he n
    rw [← hi]
    exact ⟨_,_,C.visits h D hc.1 hc.2 n le_rfl⟩
  have he' : volume (reversed ⁻¹' E) = 0 :=
    le_bot_iff.mp ((reverseLaw.measure_preimage_le _).trans he.le)
  refine measure_mono_null ?_ (measure_union_null he he')
  rintro z ⟨hz,hm⟩
  by_cases ha : z ∈ escape T i
  · exact Or.inr ⟨Or.inr ⟨z,hz,rfl⟩,reversePast ha,
      fun hv => hm ⟨fun _ => reverseEscape.mp hv,fun _ => ha⟩⟩
  exact Or.inl ⟨Or.inl hz,Classical.byContradiction fun hp => hm ⟨fun he => (ha he).elim,
    fun he => (hp he).elim⟩,ha⟩

theorem thin.translate {X : Set XY} {q A : ℝ} {B : ℝ → Set XY}
    (ht : thin X q A B) (v : XY) :
    thin ((fun z => z+v) ⁻¹' X) q A (fun r => (fun z => z+v) ⁻¹' B r) := by
  classical
  intro ε he
  obtain ⟨F,hF,hd,hv⟩ := ht ε he
  let L := fun S : Set XY => (fun z => z+v) ⁻¹' S
  refine ⟨F.image L,?_,?_,?_⟩
  · intro S hS
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    constructor
    · have heq : L T = (fun z => z-v) '' T := by
        ext z
        exact ⟨fun hz => ⟨z+v,hz,add_sub_cancel_right _ _⟩,by
          rintro ⟨y,hy,rfl⟩
          change y-v+v ∈ T
          rwa [sub_add_cancel]⟩
      rw [heq]
      exact (hF T hT).1.image (by fun_prop)
    intro z hz w hw
    have hh := (hF T hT).2 (z+v) hz (w+v) hw
    simpa only [Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub] using hh
  · intro S hS T hT hne
    obtain ⟨S',hS',rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨T',hT',rfl⟩ := Finset.mem_image.mp hT
    exact Set.disjoint_left.mpr fun _ hz hw =>
      Set.disjoint_left.mp (hd S' hS' T' hT' (fun e => hne (congrArg L e))) hz hw
  filter_upwards [hv] with r hr
  obtain ⟨V,hm,hc,hs⟩ := hr
  have hp := measurePreserving_add_right (volume : Measure XY) v
  refine ⟨L V,hm.preimage hp.measurable,(hp.measure_preimage_le _).trans hc,?_⟩
  intro z hz hb
  rcases hs (z+v) hz hb with hh|⟨S,hS,w,hw,hw'⟩
  · exact Or.inl hh
  right
  refine ⟨L S,Finset.mem_image_of_mem _ hS,w-v,?_,?_⟩
  · change w-v+v ∈ S
    rwa [sub_add_cancel]
  rw [dist_eq_norm] at hw' ⊢
  rwa [show z-(w-v) = z+v-w by abel]

theorem thin.exception {X U E : Set XY} {q A : ℝ} {B G : ℝ → Set XY}
    (ht : thin X q A B) (hu : U ⊆ X) (he : volume E = 0)
    (h : ∀ r z, z ∈ U → z ∈ G r → z ∉ E → z ∈ B r) : thin U q A G := by
  intro ε hε
  obtain ⟨F,hF,hd,hv⟩ := ht ε hε
  refine ⟨F,hF,hd,?_⟩
  filter_upwards [hv] with r hr
  obtain ⟨V,_,hc,hs⟩ := hr
  refine ⟨toMeasurable volume (V ∪ E),measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measure_toMeasurable]
    exact (measure_union_le V E).trans (by rwa [he,add_zero])
  intro z hz hg
  by_cases hn : z ∈ E
  · exact Or.inl (subset_toMeasurable _ _ (Or.inr hn))
  exact (hs z (hu hz) (h r z hz hg hn)).imp_left fun h' => subset_toMeasurable _ _ (Or.inl h')

theorem marginCost {T : Table} (h : Valid T) {i : Fin T.n} {U : Set XY} {a d R K ρ q : ℝ}
    (H : Bounds T i U a d R K ρ q) (D : Atlas T d) :
    ∃ A, 0 < A ∧ ∀ b, thin (orient b '' U) q A (defectSet (good T i K ρ) b) := by
  obtain ⟨X,hk,hs,hu⟩ := H.starts
  obtain ⟨A,ha,ht⟩ := stableCost h H D hk hs
  let E := {z ∈ U | ¬ (z ∈ escape T i ↔ z ∈ past T i)}
  have he : volume E = 0 := labelsAgree h H D hk hs hu ht
  refine ⟨A,ha,?_⟩
  intro b
  let v : XY := if b then (Real.pi,3*Real.pi) else 0
  have hv (z : XY) : orient b z + v = if b then reversed z else z := by
    cases b
    · exact add_zero _
    · rfl
  have hU : orient b '' U ⊆ (fun z => z+v) ⁻¹' X := by
    rintro _ ⟨z,hz,rfl⟩
    change orient b z + v ∈ X
    rw [hv]
    cases b
    · exact hu (Or.inl hz)
    exact hu (Or.inr ⟨z,hz,rfl⟩)
  have hE : volume (orient b ⁻¹' E) = 0 := le_bot_iff.mp ((orientArea b E).trans he.le)
  apply (ht.translate v).exception hU hE
  rintro r _ ⟨z,hz,rfl⟩ hg hn
  change orient b (orient b z) ∉ E at hn
  change orient b (orient b z) ∉ good T i K ρ b r at hg
  rw [orientTwice] at hn hg
  have hl : z ∈ escape T i ↔ z ∈ past T i := not_not.mp (fun hn' => hn ⟨hz,hn'⟩)
  change ¬stable T i (orient b z+v) K ρ r
  rw [hv]
  exact fun h' => hg ⟨hs (hu (Or.inl hz)),hl,h'⟩

theorem graphLimit {q r : ℝ} {z : XY} {f : ℕ → ℝ → ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hf : ∀ n, graphOn q r z (f n)) :
    ∃ g, graphOn q r z g ∧ ∀ t : ℝ, |t-z.2| ≤ r →
      Tendsto (fun n => f n t) (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 (g t)) := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have h : ∀ t : ℝ, ∃ x : ℝ, |t-z.2| ≤ r →
      Tendsto (fun n => f n t) (F : Filter ℕ) (𝓝 x) := by
    intro t
    by_cases ht : |t-z.2| ≤ r
    · let I := Set.Icc (z.1-q*r) (z.1+q*r)
      have hi : ∀ n, f n t ∈ I := by
        intro n
        apply inWindow.mpr
        have h' := (hf n).2 t z.2 ht (by simpa using hr.le)
        rw [(hf n).1] at h'
        exact h'.trans (mul_le_mul_of_nonneg_left ht hq)
      have hm : I ∈ F.map (fun n => f n t) := Ultrafilter.mem_map.mpr
        (show ∀ᶠ n in (F : Filter ℕ), f n t ∈ I from Eventually.of_forall hi)
      obtain ⟨x,_,hx⟩ := (show IsCompact I from isCompact_Icc).ultrafilter_le_nhds' _ hm
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h' => (ht h').elim⟩
  choose g hg using h
  refine ⟨g,⟨?_,?_⟩,hg⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hg z.2 (by simpa using hr.le))
      tendsto_const_nhds (Eventually.of_forall fun n => (hf n).1)
  · intro t u ht hu
    exact le_of_tendsto ((hg t ht).sub (hg u hu)).abs
      (Eventually.of_forall fun n => (hf n).2 t u ht hu)

theorem orientContinuous (b : Bool) : Continuous (orient b) := by
  cases b
  · exact continuous_id
  · exact continuous_swap

theorem slideLimit {E P U : Set XY} {b : Bool} {q r : ℝ}
    (he : IsOpen E) (hp : IsOpen P) (hq : 0 ≤ q) (hr : 0 < r)
    (h : slides E P U b q r) :
    ∀ᵐ z ∂volume, z ∈ U → z ∉ E → hasLeaf E P b q r z := by
  obtain ⟨f,hg,hcost⟩ := h
  let V := if b then E else P
  have hop : IsOpen V := by unfold V; split <;> assumption
  let J := {s : ℝ // |s| ≤ r}
  let : Nonempty J := ⟨⟨0,by simpa using hr.le⟩⟩
  let a := TopologicalSpace.denseSeq J
  have hd : DenseRange a := TopologicalSpace.denseRange_denseSeq J
  have ht : ∀ᵐ z ∂volume, ∀ i, ∀ᶠ n in atTop,
      z ∉ {y ∈ U | y ∉ E ∧ pointOn b y (f y n) (a i).val ∈ V} :=
    ae_all_iff.mpr fun i => ae_eventually_notMem (hcost _ (a i).property)
  filter_upwards [ht] with z hz
  intro hu hn
  obtain ⟨g,hg',hlim⟩ := graphLimit hq hr (hg z hu hn)
  let x := (orient b z).2
  have hJ : ∀ s : J, |x+s.val-x| ≤ r := by
    intro s
    rw [add_sub_cancel_left]
    exact s.property
  have hcg : Continuous (fun s : J => g (x+s.val)) :=
    (hg'.cont hq).comp_continuous (continuous_const.add continuous_subtype_val)
      (fun s => inWindow.mpr (hJ s))
  have hpt : Continuous (fun s : J => pointOn b z g s.val) :=
    (orientContinuous b).comp (hcg.prodMk (continuous_const.add continuous_subtype_val))
  have hall : ∀ s : J, pointOn b z g s.val ∈ Vᶜ := by
    intro s
    refine hd.induction_on (p := fun t => pointOn b z g t.val ∈ Vᶜ) s (hop.isClosed_compl.preimage hpt) ?_
    intro i
    have ht' : Tendsto (fun n => pointOn b z (f z n) (a i).val)
        (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 (pointOn b z g (a i).val)) :=
      ((orientContinuous b).tendsto _).comp
        ((hlim _ (hJ (a i))).prodMk_nhds tendsto_const_nhds)
    apply hop.isClosed_compl.mem_of_tendsto ht'
    exact ((hz i).filter_mono (Ultrafilter.of_le _)).mono fun _ hi h' => hi ⟨hu,hn,h'⟩
  refine ⟨g,hg',?_⟩
  intro w hw
  refine ⟨fun h' => (hn h').elim,fun _ => ?_⟩
  let s : J := ⟨(orient b w).2-x,hw.1⟩
  have hw' : pointOn b z g s.val = w := by
    change orient b (g (x+((orient b w).2-x)), x+((orient b w).2-x)) = w
    rw [add_comm x,sub_add_cancel,← hw.2]
    exact orientTwice _ _
  have hh := hall s
  rw [hw'] at hh
  exact hh

theorem absorbNull {U E P : Set XY} {q A : ℝ} {G : Bool → ℝ → Set XY}
    (hq : 0 ≤ q) (hq' : q < 1) (ha : 0 < A)
    (ht : ∀ b, thin (orient b '' U) q A (defectSet G b))
    (hl : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ᵐ z ∂volume,
      z ∈ U ∩ G b r → hasLeaf E P b q r z) :
    ∃ bad, LocalData E P U q A bad := by
  let bad := fun b r => {w | ¬ hasLeaf E P b q r (orient b w)}
  refine ⟨bad,hq,hq',ha,?_,?_⟩
  · intro b ε he
    obtain ⟨F,hF,hd,hv⟩ := ht b ε he
    refine ⟨F,hF,hd,?_⟩
    filter_upwards [hl,hv] with r hr hv'
    obtain ⟨V,hm,hc,hs⟩ := hv'
    let N := {z | ¬ (z ∈ U ∩ G b r → hasLeaf E P b q r z)}
    have hn : volume N = 0 := ae_iff.mp (hr b)
    have hn' : volume (orient b ⁻¹' N) ≤ 0 := (orientArea b N).trans hn.le
    let W := V ∪ orient b ⁻¹' N
    have hw : volume W ≤ ENNReal.ofReal (ε*r) := by
      have h := (measure_union_le V (orient b ⁻¹' N)).trans (add_le_add hc hn')
      rwa [add_zero] at h
    refine ⟨toMeasurable volume W,measurableSet_toMeasurable _ _,by rwa [measure_toMeasurable],?_⟩
    intro z hz hz'
    by_cases hg : orient b z ∈ G b r
    · left
      apply subset_toMeasurable volume W
      right
      obtain ⟨w,hw',rfl⟩ := hz
      exact fun h' => hz' (h' ⟨by rwa [orientTwice],hg⟩)
    rcases hs z hz hg with h|h
    · exact Or.inl (subset_toMeasurable volume W (Or.inl h))
    exact Or.inr h
  · refine Eventually.of_forall fun r b z _ h => ?_
    have hh : hasLeaf E P b q r (orient b (orient b z)) := not_not.mp h
    rwa [orientTwice] at hh

theorem billiardCharts {T : Table} (h : Valid T) (i : Fin T.n) :
    Charts (escape T i) (past T i) := by
  obtain ⟨he,hp⟩ := openEnds h i
  refine ⟨he,fun _ hz => hz.1,?_⟩
  intro z hz
  obtain ⟨l,hl,a,d,R,K,ρ,q,H⟩ := chartBounds h i z hz
  obtain ⟨A,ha,ht⟩ := marginCost h H (blockAtlas h H)
  have hd := H.gap
  have hR : 0 < R := by linarith [H.large]
  have hq : 0 ≤ q := by rw [H.slope]; positivity
  have hq' : q < 1 := by rw [H.slope,div_lt_iff₀ (by positivity)]; linarith
  refine ⟨l,hl,q,A,absorbNull (E := escape T i) (P := past T i) hq hq' ha ht ?_⟩
  filter_upwards [escapingLeaf h H,finiteSlides h H (blockAtlas h H),self_mem_nhdsWithin] with r h₁ h₂ hr
  intro b
  filter_upwards [slideLimit he hp hq hr (h₂ b)] with w hw
  intro hw'
  by_cases hh : w ∈ escape T i
  · exact h₁ b w hw' hh
  exact hw hw' hh

theorem pullLink {T : Table} {i j : Fin T.n} (h : link T i j)
    (hj : full (escape T j)) : (escape T i).Nonempty := by
  obtain ⟨U,ho,hu,hs,he⟩ := h
  by_contra hn
  apply ho.measure_ne_zero volume hu
  apply measure_mono_null _ hj
  intro z hz
  obtain ⟨w,hw,ha⟩ := he z hz
  exact ⟨hs hz,fun hz' => hn ⟨w,hw,joinRay ha hz'⟩⟩

theorem allDisks {T : Table} (h : Valid T) (hf : flatPaths T) (i : Fin T.n) :
    full (escape T i) := by
  obtain ⟨j, hw, hj⟩ := diskAccess h hf i
  apply labelFull (billiardCharts h i)
  induction hw with
  | refl => exact hj
  | @tail k l _ hkl ih => exact ih (pullLink hkl (labelFull (billiardCharts h l) hj))

theorem tableEscape {T : Table} (h : Valid T) {p : Plane} (hp : clear T p) :
    ∃ v : Plane, ‖v‖ = 1 ∧ exitFrom T p v := by
  have hf := useFlat h
  rcases firstDisk h hf hp with H | ⟨i, hi⟩
  · exact H
  obtain ⟨z, hz, v, hv, hr⟩ := pencilCrossing (billiardCharts h i) (allDisks h hf i) hi
  exact ⟨v, hv, joinRay hr hz⟩

end

end Mixed

theorem OMA.solution : type_of% @OMA.S_mo_449522_c2.main := by
  intro m M hn hd p hp
  obtain ⟨T, ht, hc, h⟩ := Mixed.reduceTable M hn hd p hp
  obtain ⟨v, hv, he⟩ := Mixed.tableEscape ht h
  exact Mixed.pack hc hv he
