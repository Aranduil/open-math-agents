import OMAReductions.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H2_R1

-- Step wp-hodge-conjecture.R3.H2.R3.H1.R1.H2.R1.H2
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402894
-- Credit: @drdedge, @William7743, @tharunekam and @vavo.
-- Reuse the Cauchy, finite projection and cone arguments for sharpness.
-- The final argument uses a Noetherian ideal on tuples of lifts.
namespace Solo396137
open OMA.R_wp_hodge_conjecture_R3_H2_R3
namespace VerifiedStokes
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
end VerifiedStokes
/- H3Certificate -/
section
-- Source: @vavo, https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H1.lean
-- Step wp-hodge-conjecture.R3.H1: hypothesis H1 of reduction wp-hodge-conjecture.R3
-- Credit: @vavo

namespace SupportCertificate
open MvPolynomial
variable {I J : Type} [Fintype I] [Fintype J]
abbrev Pol (I : Type) := MvPolynomial I ℂ
noncomputable def row (L : J × I → ℂ) (j : J) : Pol I :=
  ∑ i, C (L (j,i)) * X i

private lemma full_degree (D : Ideal (Pol I))
    (h : ∀ z ∈ zeroLocus ℂ D, z = 0) :
    ∃ d : ℕ, ∀ p ∈ homogeneousSubmodule I ℂ d, p ∈ D := by
  classical
  let A : Ideal (Pol I) := Ideal.span (Set.range X)
  have ha : A ≤ D.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    simp [h z hz]
  obtain ⟨d,hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ha (isNoetherian_def.mp inferInstance A)
  refine ⟨d, fun p hp => hd ?_⟩
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X] at hp
  have aux (n : ℕ) : (Submodule.span ℂ (Set.range (X : I → Pol I))) ^ n ≤
      (A ^ n).restrictScalars ℂ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      apply Submodule.mul_le.mpr
      intro a ha b hb
      have inc : Submodule.span ℂ (Set.range (X : I → Pol I)) ≤ A.restrictScalars ℂ :=
        Submodule.span_le.mpr (fun _ hx => Ideal.subset_span hx)
      exact Ideal.mul_mem_mul (ih ha) (inc hb)
  exact aux d hp

private lemma deform (E : Set (Pol I)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
    (d : ℕ) (L₀ : J × I → ℂ) (b : homogeneousSubmodule I ℂ d)
    (hb : b.val ∈ Ideal.span E ⊔ Ideal.span (Set.range (row L₀))) :
    ∃ (a : homogeneousSubmodule I ℂ d) (v : J × I → homogeneousSubmodule I ℂ d),
      a + ∑ t, L₀ t • v t = b ∧
      ∀ L : J × I → ℂ, (a + ∑ t, L t • v t).val ∈
        Ideal.span E ⊔ Ideal.span (Set.range (row L)) := by
  classical
  obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hw
  let proj : Pol I →ₗ[ℂ] homogeneousSubmodule I ℂ d :=
    (homogeneousComponent d).codRestrict _ (fun p => homogeneousComponent_mem _ _)
  let v := fun t : J × I => proj (c t.1 * X t.2)
  have rep (L : J × I → ℂ) : proj u + ∑ t, L t • v t =
      proj (u + ∑ j, c j * row L j) := by
    rw [map_add, map_sum, Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [row, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change L (j,i) • proj (c j * X i) = _
    rw [← map_smul, smul_eq_C_mul]
    congr 1
    ring
  refine ⟨proj u,v,?_,?_⟩
  · rw [rep,eq]
    exact Subtype.ext (homogeneousComponent_eq_self b.property)
  intro L
  rw [rep]
  let : GradedAlgebra (homogeneousSubmodule I ℂ) := MvPolynomial.gradedAlgebra
  have hi : (Ideal.span E ⊔ Ideal.span (Set.range (row L))).IsHomogeneous
      (homogeneousSubmodule I ℂ) := by
    rw [← Ideal.span_union]
    apply Ideal.homogeneous_span
    rintro f (hf|⟨j,rfl⟩)
    · exact he f hf
    · exact ⟨1, IsHomogeneous.sum _ _ _ (fun i _ =>
        (isHomogeneous_C I (L (j,i))).mul (isHomogeneous_X ℂ i))⟩
  apply homogeneousComponent_mem_of_mem hi
  exact Submodule.mem_sup.mpr ⟨u,hu,_,Ideal.mem_span_range_iff_exists_fun.mpr ⟨c,rfl⟩,rfl⟩

private lemma certificate (E : Set (Pol I)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
    (L₀ : J × I → ℂ) (h : ∀ z ∈ zeroLocus ℂ
      (Ideal.span E ⊔ Ideal.span (Set.range (row L₀))), z = 0) :
    ∃ p : Pol (J × I), p ≠ 0 ∧ ∀ L : J × I → ℂ, eval L p ≠ 0 →
      ∀ z ∈ zeroLocus ℂ (Ideal.span E ⊔ Ideal.span (Set.range (row L))), z = 0 := by
  classical
  obtain ⟨d,hd⟩ := full_degree _ h
  let V := homogeneousSubmodule I ℂ d
  let : Module.Finite ℂ V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let B := Fin (Module.finrank ℂ V)
  let b := Module.finBasis ℂ V
  choose a v hav hm using fun i : B => deform E he d L₀ (b i) (hd _ (b i).property)
  let w := fun (L : J × I → ℂ) (i : B) => a i + ∑ t, L t • v i t
  let M : Matrix B B (Pol (J × I)) := Matrix.of fun i j =>
    C (b.repr (a j) i) + ∑ t, X t * C (b.repr (v j t) i)
  have det (L : J × I → ℂ) : eval L M.det = b.det (w L) := by
    rw [RingHom.map_det, Module.Basis.det_apply]
    congr 1
    ext i j
    simp [Module.Basis.toMatrix_apply, M, w]
  refine ⟨M.det, ?_, ?_⟩
  · have heq : w L₀ = b := funext hav
    intro hh
    have h0 := det L₀
    rw [heq, b.det_self, hh, map_zero] at h0
    exact zero_ne_one h0
  intro L hL z hz
  rw [det] at hL
  have hs := (b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hL)).2
  let ev := (aeval z : Pol I →ₐ[ℂ] ℂ).toLinearMap.comp V.subtype
  have hk : Submodule.span ℂ (Set.range (w L)) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_zeroLocus_iff.mp hz _ (hm i L)
  rw [hs] at hk
  funext i
  have hi : (X i : Pol I) ^ d ∈ V := by
    rw [show V = homogeneousSubmodule I ℂ d from rfl, mem_homogeneousSubmodule]
    simpa using (isHomogeneous_X ℂ i).pow d
  have hez : aeval z ((X i : Pol I)^d) = 0 :=
    hk (show (⟨_,hi⟩ : V) ∈ (⊤ : Submodule ℂ V) from trivial)
  simp only [map_pow, aeval_X] at hez
  exact eq_zero_of_pow_eq_zero hez

open OMA.S_wp_hodge_conjecture

-- Adapted from sum_mul_star_ne_zero in reductions/wp-hodge-conjecture.R1.lean.
private lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i, hi⟩ := hex
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re = ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

private lemma transfer {n : ℕ} {z w : Fin (n+1) → ℂ} (hw : w ≠ 0)
    (h : projPt w = projPt z) (l : Fin (n+1) → ℂ) (hz : ∑ i, l i * z i = 0) :
    ∑ i, l i * w i = 0 := by
  obtain ⟨r,hr⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  have e : (∑ i, l i * w i) * star (w r) / (∑ i, w i * star (w i)) =
      (∑ i, l i * z i) * star (z r) / (∑ i, z i * star (z i)) := by
    simp only [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [projPt, ← mul_div_assoc, ← mul_assoc] using
      congrArg (l i * ·) (congrFun h (i,r))
  rw [hz, zero_mul, zero_div] at e
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right
    (sum_mul_star_ne_zero hw))).resolve_right (star_ne_zero.mpr hr)

end SupportCertificate

open SupportCertificate OMA.S_wp_hodge_conjecture MvPolynomial in
theorem Route04.generic : OMA.R_wp_hodge_conjecture_R3.H1 := by
  classical
  rintro n k Y ⟨⟨E,he,hY⟩,L₀,h₀⟩
  let L' : Fin (k+1) × Fin (n+1) → ℂ := Function.uncurry L₀
  have hc : ∀ z ∈ zeroLocus ℂ (Ideal.span E ⊔ Ideal.span (Set.range (row L'))), z = 0 := by
    intro z hz
    by_contra hn
    rw [← Ideal.span_union] at hz
    have hz' := mem_zeroLocus_iff.mp hz
    have hy : projPt z ∈ Y := (hY _).mpr ⟨z,hn,rfl,fun f hf => by
      rw [← aeval_eq_eval]
      exact hz' f (Ideal.subset_span (Or.inl hf))⟩
    obtain ⟨j,hj⟩ := h₀ z hn hy
    apply hj
    have hh := hz' (row L' j) (Ideal.subset_span (Or.inr (Set.mem_range_self j)))
    simpa [row,L',Function.uncurry] using hh
  obtain ⟨p,hp,good⟩ := certificate E he L' hc
  refine ⟨p,hp,?_⟩
  intro L hL z _ hy
  obtain ⟨w,hw,hwz,hE⟩ := (hY _).mp hy
  by_contra! hbad
  apply hw
  apply good L hL w
  rw [mem_zeroLocus_iff]
  change Ideal.span E ⊔ Ideal.span (Set.range (row L)) ≤ RingHom.ker (aeval w).toRingHom
  apply sup_le
  · apply Ideal.span_le.mpr
    intro f hf
    change aeval w f = 0
    rw [aeval_eq_eval]
    exact hE f hf
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change aeval w (row L j) = 0
    simpa [row] using transfer hw hwz (fun i => L (j,i)) (hbad j)
end

/- H3FiniteProjection -/
section
/-!
## Finiteness by one-variable specializations of a projective certificate

For an affine lift L z = v, perturb L by subtracting c times v times
one coordinate functional. If this coordinate of z is nonzero, its
reciprocal must be a root of the specialized certificate. The constant
coefficient is the original nonzero value at L.
-/
noncomputable section
namespace Route04.Projection
open OMA.S_wp_hodge_conjecture MvPolynomial Finset
open scoped Classical BigOperators
variable {n k : ℕ} {X : Set (HSpace n)}

abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
abbrev Entries (n k : ℕ) := Fin (k+1) × Fin (n+1)
abbrev Rows (n k : ℕ) := Entries n k → ℂ
abbrev Cert (n k : ℕ) := MvPolynomial (Entries n k) ℂ

def value (L : Rows n k) (z : Vec n) (i : Fin (k+1)) := ∑ j, L (i,j) * z j

def matrix (L : Rows n k) : Vec n →ₗ[ℂ] Vec k where
  toFun := value L
  map_add' x y := by funext i; simp [value,mul_add,sum_add_distrib]
  map_smul' a x := by funext i; simp [value,mul_sum,mul_left_comm]

def Valid (X : Set (HSpace n)) (p : Cert n k) : Prop :=
  ∀ L : Rows n k, eval L p ≠ 0 → ∀ z : Vec n, z ≠ 0 → projPt z ∈ X → value L z ≠ 0

lemma principal (h : SmallSupport n k X) : ∃ p : Cert n k, p ≠ 0 ∧ Valid X p := by
  obtain ⟨p,np,ok⟩ := generic n k X h
  refine ⟨p,np,fun L hl z nz hz zero => ?_⟩
  obtain ⟨i,ne⟩ := ok L hl z nz hz
  exact ne (congrFun zero i)

def linear (p : Cert n k) (L M : Rows n k) : Polynomial ℂ :=
  aeval (fun e => Polynomial.C (L e) + Polynomial.X * Polynomial.C (M e)) p

lemma eval_linear (p : Cert n k) (L M : Rows n k) (c : ℂ) :
    (linear p L M).eval c = eval (L + c • M) p := by
  let f (e : Entries n k) := Polynomial.C (L e) + Polynomial.X * Polynomial.C (M e)
  change Polynomial.aeval c (MvPolynomial.aeval f p) = MvPolynomial.aeval (L + c • M) p
  have eq : (fun e => Polynomial.aeval c (f e)) = L + c • M := by
    funext e
    simp [f]
    exact mul_comm _ _
  rw [comp_aeval_apply,eq]

theorem finite_bad {p : Cert n k} {L : Rows n k} (hp : eval L p ≠ 0) (M : Rows n k) :
    {c : ℂ | eval (L + c • M) p = 0}.Finite := by
  have ne : linear p L M ≠ 0 := by
    intro zero
    have h := eval_linear p L M 0
    simp [zero] at h
    exact hp h.symm
  exact (Polynomial.finite_setOfPred_isRoot ne).subset
    (fun c hc => (eval_linear p L M c).trans hc)

def perturb (v : Vec k) (i : Fin (n+1)) : Rows n k :=
  fun e => if e.2 = i then -v e.1 else 0

lemma perturbed {z : Vec n} {v : Vec k} {L : Rows n k} (hv : value L z = v)
    {i : Fin (n+1)} (ne : z i ≠ 0) :
    value (L + (z i)⁻¹ • perturb v i) z = 0 := by
  funext j
  have e : (∑ b, L (j,b) * z b) = v j := congrFun hv j
  simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,e]
  simp [perturb,mul_ite,ite_mul,ne,mul_right_comm]

def lifts (X : Set (HSpace n)) (L : Rows n k) (v : Vec k) : Set (Vec n) :=
  {z | z ≠ 0 ∧ projPt z ∈ X ∧ value L z = v}

theorem finite_lifts {p : Cert n k} (good : Valid X p) {L : Rows n k}
    (hl : eval L p ≠ 0) (v : Vec k) : (lifts X L v).Finite := by
  let R (i : Fin (n+1)) := {c : ℂ | eval (L + c • perturb v i) p = 0}
  let T (i : Fin (n+1)) := insert (0:ℂ) ((fun a : ℂ => a⁻¹) '' R i)
  have fin (i) : (T i).Finite := ((finite_bad hl (perturb v i)).image _).insert 0
  let t := Fintype.piFinset fun i => (fin i).toFinset
  apply t.finite_toSet.subset
  rintro z ⟨nz,hz,hv⟩
  change z ∈ t
  rw [show t = _ from rfl,Fintype.mem_piFinset]
  intro i
  rw [Set.Finite.mem_toFinset]
  by_cases zero : z i = 0
  · exact Or.inl zero
  refine Or.inr ⟨(z i)⁻¹,?_,inv_inv _⟩
  by_contra ne
  exact good _ ne z nz hz (perturbed hv zero)

theorem finite_system (h : SmallSupport n k X) :
    ∃ L : Rows n k, (∀ z, z ≠ 0 → projPt z ∈ X → value L z ≠ 0) ∧
      ∀ v, (lifts X L v).Finite := by
  obtain ⟨p,np,good⟩ := principal h
  obtain ⟨L,hl⟩ : ∃ L, eval L p ≠ 0 := by
    by_contra! van
    exact np (MvPolynomial.funext fun L => by rw [van L,map_zero])
  exact ⟨L,good L hl,finite_lifts good hl⟩

end Route04.Projection
end
end
/- H3ConeOpen -/
section
/-!
## An affine lift of a chart cannot have too large a dimension

Choose a row system avoiding the variety. Perturb the rows in the
directions dual to the chart derivative and retain one extra output.
The polynomial certificate and the characteristic polynomial exclude
only finitely many parameters. The resulting open image would put a
complex neighbourhood inside one finite fibre.
-/
noncomputable section
namespace Route04.Projection
open OMA.S_wp_hodge_conjecture MvPolynomial Finset Function Set Filter
open scoped Classical BigOperators Topology
variable {n k : ℕ} {X : Set (HSpace n)}
abbrev Domain (k : ℕ) := ℂ × Vec k

def coeffs (L : Vec n →ₗ[ℂ] Vec k) : Rows n k :=
  fun e => L (Pi.single e.2 1) e.1

lemma coeffs_value (L : Vec n →ₗ[ℂ] Vec k) (z : Vec n) : value (coeffs L) z = L z := by
  have ex : z = ∑ j, z j • Pi.single j 1 := by funext j; simp [Finset.sum_apply,Pi.single_apply]
  funext i
  conv_rhs => rw [ex,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul]; exact mul_comm _ _

lemma shifted (L : Rows n k) (M : Vec n →ₗ[ℂ] Vec k) (c : ℂ) (z : Vec n) :
    value (L + c • coeffs M) z = value L z + c • M z := by
  rw [← coeffs_value M z]
  funext i
  simp [value,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

def extendRows (L : Rows n k) : Vec n →ₗ[ℂ] Domain k :=
  LinearMap.prod 0 (matrix L)

lemma generic_extension {p : Cert n k} {L : Rows n k} (hp : eval L p ≠ 0)
    (D : Domain k →ₗ[ℂ] Vec n) (inj : Injective D) :
    ∃ (U : Rows n k) (W : Vec n →ₗ[ℂ] Domain k), eval U p ≠ 0 ∧
      (∀ z, (W z).2 = value U z) ∧ Surjective (W.comp D) := by
  let R := D.leftInverse
  let M := (LinearMap.snd ℂ ℂ (Vec k)).comp R
  let E := (extendRows L).comp D
  obtain ⟨c,hc⟩ := ((finite_bad hp (coeffs M)).union
    (Module.End.finite_spectrum (-E))).exists_notMem
  obtain ⟨good,reg⟩ := not_or.mp hc
  let W := extendRows L + c • R
  refine ⟨L + c • coeffs M,W,good,fun z => (shifted L M c z).symm,?_⟩
  have eq : W.comp D = algebraMap ℂ (Module.End ℂ (Domain k)) c - (-E) := by
    apply LinearMap.ext
    intro x
    have id : R (D x) = x := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj) x
    rw [sub_neg_eq_add,Algebra.algebraMap_eq_smul_one]
    change E x + c • R (D x) = c • x + E x
    rw [id,add_comm]
  rw [eq]
  exact ((Module.End.isUnit_iff _).mp (spectrum.notMem_iff.mp reg)).surjective

theorem small_excludes_open {g : Domain k → Vec n} {x : Domain k}
    (h : SmallSupport n k X)
    (dg : ContDiffAt ℂ 1 g x)
    (ig : Injective (fderiv ℂ g x))
    (hg : ∀ᶠ t in 𝓝 x, g t ≠ 0 ∧ projPt (g t) ∈ X) : False := by
  obtain ⟨p,np,valid⟩ := principal h
  obtain ⟨L,hl⟩ : ∃ L, eval L p ≠ 0 := by
    by_contra! van
    exact np (MvPolynomial.funext fun L => by rw [van L,map_zero])
  obtain ⟨U,W,hu,snd,onto⟩ := generic_extension hl (fderiv ℂ g x).toLinearMap ig
  let F := W.toContinuousLinearMap
  let T := F ∘ g
  have dt : HasStrictFDerivAt T (F.comp (fderiv ℂ g x)) x :=
    F.hasStrictFDerivAt.comp x (dg.hasStrictFDerivAt one_ne_zero)
  have op : Filter.map T (𝓝 x) = 𝓝 (T x) :=
    dt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr onto)
  let v := (T x).2
  let r := (fun z : Vec n => (W z).1) '' lifts X U v
  have fin : r.Finite := (finite_lifts valid hu v).image _
  have hit : ∀ᶠ y in 𝓝 (T x), y.2 = v → y.1 ∈ r := by
    rw [← op,eventually_map]
    filter_upwards [hg] with t ht eq
    exact ⟨g t,⟨ht.1,ht.2,(snd _).symm.trans eq⟩,rfl⟩
  have cont : ContinuousAt (fun a : ℂ => (a,v)) (T x).1 :=
    continuousAt_id.prodMk continuousAt_const
  have near : r ∈ 𝓝 (T x).1 := by
    have e := cont.eventually (show ∀ᶠ y in 𝓝 ((T x).1,v), y.2 = v → y.1 ∈ r from hit)
    exact e.mono fun _ ha => ha rfl
  exact infinite_of_mem_nhds _ near fin

end Route04.Projection
end
end

/- H3ConeRank -/
section
/-!
## Adding the missing radial direction

The local affine cone map (a,u) ↦ a g(u) has injective complex derivative
at (1,u). For the base coordinates this follows from the derivative of
the actual Hermitian projector, which is only real differentiable.
-/
noncomputable section
namespace Route04.Projection
open OMA.S_wp_hodge_conjecture Function Filter Set
open scoped Classical Topology ContDiff
variable {n k : ℕ} {X : Set (HSpace n)} {U : Set (Vec k)} {g : Vec k → Vec n}
variable {u : Vec k}

def cone (g : Vec k → Vec n) (q : Domain k) := q.1 • g q.2

@[simp] lemma cone_one (g : Vec k → Vec n) (u : Vec k) : cone g (1,u) = g u := one_smul _ _

lemma scale_near (u : Vec k) : ∀ᶠ q : Domain k in 𝓝 (1,u), q.1 ≠ 0 :=
  continuousAt_fst.eventually_ne one_ne_zero

lemma cone_diff (dg : ContDiffAt ℂ 1 g u) : ContDiffAt ℂ 1 (cone g) (1,u) :=
  contDiffAt_fst.smul (dg.comp (1,u) contDiffAt_snd)

lemma kernel_base (dg : ContDiffAt ℂ 1 g u) (ng : g u ≠ 0)
    (imm : Injective (fderiv ℝ (fun t => projPt (g t)) u))
    {v : Domain k} (z : fderiv ℂ (cone g) (1,u) v = 0) : v.2 = 0 := by
  have dp := (GeometricExtension.contDiffAt_projPt ng 1).differentiableAt one_ne_zero
  have dc := (cone_diff dg).differentiableAt one_ne_zero
  have dz : fderiv ℝ (cone g) (1,u) v = 0 := by
    rw [dc.fderiv_restrictScalars ℝ]
    exact z
  have he : (projPt ∘ cone g) =ᶠ[𝓝 ((1,u) : Domain k)] (fun t => projPt (g t)) ∘ Prod.snd := by
    filter_upwards [scale_near u] with q hq
    exact projPt_smul (g q.2) hq
  have dc' : DifferentiableAt ℝ projPt (cone g (1,u)) := by rw [cone_one]; exact dp
  have dt : DifferentiableAt ℝ (fun t => projPt (g t)) u :=
    dp.comp u ((dg.differentiableAt one_ne_zero).restrictScalars ℝ)
  have eq := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ dc' (dc.restrictScalars ℝ),
    fderiv_comp _ dt differentiableAt_snd,fderiv_snd] at eq
  have ev := DFunLike.congr_fun eq v
  rw [ContinuousLinearMap.comp_apply,dz,map_zero] at ev
  exact imm (ev.symm.trans (map_zero _).symm)

lemma cone_inj (dg : ContDiffAt ℂ 1 g u) (ng : g u ≠ 0)
    (imm : Injective (fderiv ℝ (fun t => projPt (g t)) u)) :
    Injective (fderiv ℂ (cone g) (1,u)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v z
  have sec := kernel_base dg ng imm z
  have h := (dg.differentiableAt one_ne_zero).hasFDerivAt
  have de := (hasFDerivAt_fst (𝕜:=ℂ) (p:=((1,u) : Domain k))).smul
    (h.comp (1,u) hasFDerivAt_snd)
  have dx := de.fderiv
  change fderiv ℂ (cone g) (1,u) = _ at dx
  rw [dx] at z
  change (1:ℂ) • (fderiv ℂ g u v.2) + v.1 • g u = 0 at z
  rw [sec,map_zero,smul_zero,zero_add] at z
  exact Prod.ext ((smul_eq_zero.mp z).resolve_right ng) sec

lemma local_bound (lift : HolLiftInto X U g) (hu : u ∈ U)
    (imm : Injective (fderiv ℝ (fun t => projPt (g t)) u)) :
    ¬SmallSupport n k X := by
  intro sm
  have dg : ContDiffAt ℂ 1 g u :=
    (VerifiedStokes.W863HolomorphicC1.contDiffOn_one lift.1 lift.2.1).contDiffAt
      (lift.1.mem_nhds hu)
  apply small_excludes_open sm (cone_diff dg) (cone_inj dg (lift.2.2 u hu).1 imm)
  have inside : ∀ᶠ q : Domain k in 𝓝 (1,u), q.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (lift.1.mem_nhds hu)
  filter_upwards [scale_near u,inside] with q hq h
  obtain ⟨nz,sub⟩ := lift.2.2 q.2 h
  exact ⟨smul_ne_zero hq nz,(projPt_smul (g q.2) hq).symm ▸ sub⟩

theorem sharp (sm : SmoothProj n (k+1) X) : ¬SmallSupport n k X := by
  obtain ⟨x,hx⟩ := sm.2.1.nonempty
  obtain ⟨U,V,g,h,hol,_,xv,eq,_,_,ig⟩ := sm.2.2 x hx
  obtain ⟨u,hu,_⟩ := (show x ∈ (fun u => projPt (g u)) '' U by rw [eq]; exact ⟨hx,xv⟩)
  exact local_bound hol hu (ig u hu)

end Route04.Projection
end
end
end Solo396137

open OMA.S_wp_hodge_conjecture MvPolynomial
open OMA.R_wp_hodge_conjecture_R3_H2_R3.ProjectiveImages (projPt_eq_iff eval_smul)

-- A positive-degree homogeneous separator at any one exterior lift.
-- Multiplying by a nonzero coordinate also handles degree-zero equations.
private theorem separateLift {N : Nat} {Z : Set (HSpace N)}
    (alg : ProjAlg N Z) (v : Fin (N+1) -> Complex) (nv : Not (v = 0))
    (outside : Not (Membership.mem Z (projPt v))) :
    Exists fun f : MvPolynomial (Fin (N+1)) Complex =>
      And (And (Exists fun e : Nat => And (0 < e) (f.IsHomogeneous e))
        (forall u, Not (u = 0) -> Membership.mem Z (projPt u) -> eval u f = 0))
        (Not (eval v f = 0)) := by
  classical
  refine alg.elim fun equations defn => ?_
  have found : Exists fun f => And (Membership.mem equations f) (Not (eval v f = 0)) := by
    by_contra fail
    exact outside ((defn.2 _).mpr (Exists.intro v (And.intro nv (And.intro rfl
      (fun f hf => not_not.mp fun ne => fail (Exists.intro f (And.intro hf ne)))))))
  refine found.elim fun f hf => ?_
  refine (defn.1 f hf.1).elim fun d hd => ?_
  refine (Function.ne_iff.mp nv).elim fun j hj => ?_
  refine Exists.intro (f * X j) (And.intro (And.intro
    (Exists.intro (d+1) (And.intro (Nat.succ_pos _) (hd.mul (isHomogeneous_X Complex j)))) ?_) ?_)
  . intro u nu hu
    refine ((defn.2 _).mp hu).elim fun w hw => ?_
    refine ((projPt_eq_iff nu hw.1).mp hw.2.1.symm).elim fun c hc => ?_
    have eq : u = HSMul.hSMul c w := funext hc.2
    rw [map_mul, eq, eval_smul hd, hw.2.2 f hf.1, mul_zero, zero_mul]
  . rw [map_mul, eval_X]
    exact mul_ne_zero hf.2 hj

-- Encode simultaneous nonvanishing as one evaluation on a product of
-- affine spaces. Noetherianity gives finitely many original products.
private theorem finiteProducts {m r : Nat} (G : MvPolynomial (Fin m) Complex -> Prop) :
    Exists fun B : Finset (MvPolynomial (Fin m) Complex) =>
      And (forall p, Membership.mem B p -> G p)
        (forall v : Fin r -> Fin m -> Complex,
          (Exists fun p => And (G p) (forall i, Not (eval (v i) p = 0))) ->
          Exists fun p => And (Membership.mem B p) (forall i, Not (eval (v i) p = 0))) := by
  classical
  let R := MvPolynomial (Prod (Fin r) (Fin m)) Complex
  let block (p : Subtype G) : R :=
    Finset.univ.prod fun i : Fin r => rename (Prod.mk i) p.val
  have fg := IsNoetherian.noetherian (Submodule.span R (Set.range block))
  refine ((Submodule.fg_span_iff_fg_span_finset_subset (R := R) _).mp fg).elim fun S hs => ?_
  have lift (b : S) : Exists fun p => block p = b.val := hs.1 b.property
  choose q hq using lift
  let B := Finset.univ.image fun b : S => (q b).val
  refine Exists.intro B (And.intro ?_ ?_)
  . intro p hp
    refine (Finset.mem_image.mp hp).elim fun b hb => ?_
    rw [<- hb.2]
    exact (q b).property
  intro v possible
  let t := fun u : Prod (Fin r) (Fin m) => v u.1 u.2
  have test (p : Subtype G) : Iff (Not (eval t (block p) = 0))
      (forall i, Not (eval (v i) p.val = 0)) := by
    simp only [block, map_prod, eval_rename, Finset.prod_ne_zero_iff, Finset.mem_univ,
      forall_const]
    rfl
  by_contra miss
  have incl : Ideal.span (Set.range block) <= RingHom.ker (eval t) := by
    change Submodule.span R (Set.range block) <= _
    rw [hs.2]
    apply Submodule.span_le.mpr
    intro w hw
    let b : S := Subtype.mk w hw
    apply RingHom.mem_ker.mpr
    have eq : block (q b) = w := hq b
    rw [<- eq]
    exact not_not.mp fun h => miss (Exists.intro (q b).val (And.intro
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)) ((test _).mp h)))
  refine possible.elim fun p hp => ?_
  let u : Subtype G := Subtype.mk p hp.1
  exact (test u).mpr hp.2 (RingHom.mem_ker.mp (incl
    (Ideal.subset_span (Set.mem_range_self u))))

-- Equalize degrees by taking powers. At the old and new points
-- together, each nonzero second value forbids just one scalar.
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H2_R1.H2 := by
  classical
  intro N s Y Z sy sub sz
  have proper : Exists fun y => And (Membership.mem Y y) (Not (Membership.mem Z y)) := by
    by_contra h
    have eq : Y = Z := Set.Subset.antisymm
      (fun y hy => not_not.mp fun hn => h (Exists.intro y (And.intro hy hn))) sub
    exact Solo396137.Route04.Projection.sharp sy (by rw [eq]; exact sz)
  refine proper.elim fun y hy => ?_
  refine (OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H2_R1.representative sy.1 hy.1).elim fun a ha => ?_
  have ma : Membership.mem Y (projPt a) := by rw [ha.2]; exact hy.1
  have oa : Not (Membership.mem Z (projPt a)) := by rw [ha.2]; exact hy.2
  refine Exists.intro a (And.intro ha.1 (And.intro ma (And.intro oa ?_)))
  let V := Fin (N+1) -> Complex
  let P := MvPolynomial (Fin (N+1)) Complex
  let good (f : P) := And (Exists fun d : Nat => And (0 < d) (f.IsHomogeneous d))
    (forall u : V, Not (u = 0) -> Membership.mem Z (projPt u) -> eval u f = 0)
  let out (x : V) := And (Not (x = 0)) (Not (Membership.mem Z (projPt x)))
  have together (S : Finset V) (outside : forall x, Membership.mem S x -> out x) :
      Exists fun f => And (good f) (forall x, Membership.mem S x -> Not (eval x f = 0)) := by
    induction S using Finset.induction_on with
    | empty =>
      refine (separateLift sz.1 a ha.1 oa).elim fun f h =>
        Exists.intro f (And.intro h.1 ?_)
      exact fun x hx => (Finset.notMem_empty x hx).elim
    | insert x T _ ih =>
      have ox := outside x (Finset.mem_insert_self _ _)
      refine (separateLift sz.1 x ox.1 ox.2).elim fun g hg => ?_
      refine (ih fun t ht => outside t (Finset.mem_insert_of_mem ht)).elim fun f hf => ?_
      refine hf.1.1.elim fun d hd => ?_
      refine hg.1.1.elim fun e he => ?_
      let U := insert x T
      let bad := U.image fun t => -(eval t f ^ e) / (eval t g ^ d)
      refine bad.finite_toSet.exists_notMem.elim fun c hc => ?_
      refine Exists.intro (f ^ e + C c * g ^ d) (And.intro (And.intro ?_ ?_) ?_)
      . refine Exists.intro (d*e) (And.intro (Nat.mul_pos hd.1 he.1) ((hd.2.pow e).add ?_))
        rw [Nat.mul_comm d e, <- Nat.zero_add (e*d)]
        exact (isHomogeneous_C _ c).mul (he.2.pow d)
      . intro v nv mv
        rw [map_add, map_mul, map_pow, map_pow, hf.1.2 v nv mv, hg.1.2 v nv mv,
          zero_pow (Nat.ne_of_gt he.1), zero_pow (Nat.ne_of_gt hd.1), mul_zero, add_zero]
      intro v hv
      rw [map_add, map_mul, eval_C, map_pow, map_pow]
      intro eq
      by_cases z : eval v g = 0
      . rw [z, zero_pow (Nat.ne_of_gt hd.1), mul_zero, add_zero] at eq
        rcases Finset.mem_insert.mp hv with rfl | ht
        . exact hg.2 z
        . exact pow_ne_zero _ (hf.2 v ht) eq
      . apply hc
        refine Finset.mem_image.mpr (Exists.intro v (And.intro hv ?_))
        exact ((eq_div_iff (pow_ne_zero d z)).mpr (eq_neg_of_add_eq_zero_left
          ((add_comm _ _).trans eq))).symm
  refine (finiteProducts (r := s+1) (fun f : P => And (good f) (Not (eval a f = 0)))).elim
    fun B hb => Exists.intro B (And.intro hb.1 ?_)
  intro v hv
  apply hb.2 v
  let S := insert a (Finset.univ.image v)
  have outside (x : V) (hx : Membership.mem S x) : out x := by
    rcases Finset.mem_insert.mp hx with rfl | h
    . exact And.intro ha.1 oa
    refine (Finset.mem_image.mp h).elim fun i hi => ?_
    rw [<- hi.2]
    exact hv i
  refine (together S outside).elim fun p hp => Exists.intro p (And.intro
    (And.intro hp.1 (hp.2 a (Finset.mem_insert_self _ _))) ?_)
  exact fun i => hp.2 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ i)))
