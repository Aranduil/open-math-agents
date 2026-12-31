import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3

-- Step wp-hodge-conjecture.R3.H2.R1.H3.R3.H3
-- Credit: @William7743

/-!
# Finite simultaneous period data on smooth cycles

The finite simplex family depends on X and the degree alone. For
a smooth input cycle the actual filling from that cycle to its
representative in the family is smooth. A single linear algebra lemma
therefore handles both the boundary quotient and the simultaneous
map to all periods. In particular, we do not require the vector
space of test forms or its full dual to be finite dimensional.

Statement by @Hennyrick and reductions by @zxcipo753, @Falcury and
@William7743. I use the finite-representative and Stokes parts of my
earlier R3.H2.R1.H2 proof, with the retraction, prism and subdivision
work of @tharunekam (R2.H2), and projector computations of @AnilAlapati
and @matthewalbert-tech.
Source: https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/

section
namespace VerifiedStokes

namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)
end PairCompact

-- W863CompactRetraction
/- Globalizing local smooth retractions of a compact subset of a vector space. -/
namespace W863CompactRetraction

open Set Filter Metric
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extend a local retraction to a smooth ambient map. It fixes all of X and
sends a neighborhood of the chosen center into X. -/
theorem cutoff_patch [FiniteDimensional ℝ E] {X V : Set E} {p : E} (hV : IsOpen V)
    (hp : p ∈ V) (r : E → E) (hr : ContDiffOn ℝ ∞ r V) (into : MapsTo r V X)
    (fixes : ∀ y ∈ V, y ∈ X → r y = y) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ (∀ y ∈ X, F y = y) ∧
      ∀ᶠ y in 𝓝 p, F y ∈ X := by
  obtain ⟨a, ha, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hp)
  let χ : ContDiffBump p := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  let F : E → E := fun y => y + χ y • (r y - y)
  have off (y : E) (hy : y ∉ closedBall p a) : F y = y := by
    have hz : χ y = 0 := χ.zero_of_le_dist (le_of_lt (lt_of_not_ge hy))
    simp only [F, hz, zero_smul, add_zero]
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ V
    · exact contDiffAt_id.add (χ.contDiff.contDiffAt.smul
        ((hr.contDiffAt (hV.mem_nhds hy)).sub contDiffAt_id))
    · have hclosed : y ∉ closedBall p a := fun h => hy (hball h)
      apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hclosed] with z hz
      exact off z hz
  · intro y hy
    by_cases hv : y ∈ V
    · simp only [F, fixes y hv hy, sub_self, smul_zero, add_zero]
    · exact off y (fun h => hv (hball h))
  · filter_upwards [χ.eventuallyEq_one, hV.mem_nhds hp] with y hχ hy
    change χ y = 1 at hχ
    have hv : F y = r y := by
      simp only [F, hχ, one_smul]
      abel
    rw [hv]
    exact into hy

/-- For finitely many smooth maps fixing X, compose them in any order.
Near x, a patch that reaches X still reaches it after all earlier and later maps. -/
theorem finite_patches {I : Type*} (X : Set E) (F : I → E → E)
    (smooth : ∀ i, ContDiff ℝ ∞ (F i)) (fixes : ∀ i, ∀ y ∈ X, F i y = y) (s : Finset I) :
    ∃ R : E → E, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∀ i ∈ s, ∀ x ∈ X, (∀ᶠ y in 𝓝 x, F i y ∈ X) → ∀ᶠ y in 𝓝 x, R y ∈ X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, contDiff_id, fun _ _ => rfl, by simp⟩
  | @insert i s _hi ih =>
    obtain ⟨R, hr, hfix, hits⟩ := ih
    refine ⟨F i ∘ R, (smooth i).comp hr, ?_, ?_⟩
    · intro y hy
      exact (congrArg (F i) (hfix y hy)).trans (fixes i y hy)
    · intro j hj x hx reach
      rcases Finset.mem_insert.mp hj with hji | hj
      · rw [hji] at reach
        have hnear : ∀ᶠ y in 𝓝 (R x), F i y ∈ X := by rwa [hfix x hx]
        exact hr.continuous.continuousAt hnear
      · filter_upwards [hits j hj x hx reach] with y hy
        change F i (R y) ∈ X
        rwa [fixes i (R y) hy]

/-- Compactness globalizes pointwise local ambient retractions. The resulting
map is smooth on the entire ambient space and retracts an open neighborhood. -/
theorem of_local [FiniteDimensional ℝ E] {X : Set E} (compact : IsCompact X)
    (loc : ∀ p : X, ∃ V : Set E, IsOpen V ∧ p.val ∈ V ∧ ∃ r : E → E,
      ContDiffOn ℝ ∞ r V ∧ MapsTo r V X ∧ ∀ y ∈ V, y ∈ X → r y = y) :
    ∃ R : E → E, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∃ U : Set E, IsOpen U ∧ X ⊆ U ∧ MapsTo R U X := by
  classical
  have patches (p : X) : ∃ F : E → E, ContDiff ℝ ∞ F ∧
      (∀ y ∈ X, F y = y) ∧ ∀ᶠ y in 𝓝 p.val, F y ∈ X := by
    obtain ⟨V,ho,hp,r,hr,hm,hf⟩ := loc p
    exact cutoff_patch ho hp r hr hm hf
  choose F smooth fixes reaches using patches
  let O (i : X) := interior (F i ⁻¹' X)
  have cover : X ⊆ ⋃ i : X, O i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (reaches ⟨x,hx⟩)⟩
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover O (fun _ => isOpen_interior) cover
  obtain ⟨R,hr,hfix,hits⟩ := finite_patches X F smooth fixes s
  refine ⟨R,hr,hfix,interior (R ⁻¹' X),isOpen_interior,?_,fun _ hy => (interior_subset (s := R ⁻¹' X)) hy⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨his,hi⟩ := mem_iUnion.mp hi
  exact mem_interior_iff_mem_nhds.mpr (hits i his x hx (mem_interior_iff_mem_nhds.mp hi))
end W863CompactRetraction

-- W863SmoothChartLift
/- Higher regularity of a continuous lift through an immersion. The projected
chart is locally invertible by the ordinary inverse function theorem on the
chart parameter space. The intrinsic coordinate map of a registered chart is
only assumed continuous. -/

namespace W863SmoothChartLift

open OMA.S_wp_hodge_conjecture
open Filter Set
open scoped Topology ContDiff BigOperators

section Lift

variable {A P E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive-order local lift theorem. Only continuity at the base point is
needed to enter the domain of the inverse. A complete chart parameter space
suffices even when the ambient normed space is not complete. -/
theorem contDiffAt_lift {r : ℕ∞ω} (hr : r ≠ 0)
    {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContinuousAt v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (L : E →L[ℝ] P) (left : Function.LeftInverse L (fderiv ℝ f (v x))) :
    ContDiffAt ℝ r v x := by
  let q : P → P := fun u => L (f u)
  have hq : ContDiffAt ℝ r q (v x) := L.contDiff.contDiffAt.comp (v x) hf
  have hid : L.comp (fderiv ℝ f (v x)) =
      (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) := by
    ext a
    exact left a
  have dq : HasFDerivAt q (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) (v x) := by
    rw [← hid]
    exact L.hasFDerivAt.comp (v x) (hf.differentiableAt hr).hasFDerivAt
  let inv := hq.localInverse dq hr
  have section_eq : ∀ᶠ y in 𝓝 (v x), inv (q y) = y :=
    (hq.hasStrictFDerivAt' dq hr).eventually_left_inverse
  have point : f (v x) = g x := he.self_of_nhds
  have hi : ContDiffAt ℝ r inv (L (g x)) := by
    rw [← point]
    exact hq.to_localInverse dq hr
  have local_eq : v =ᶠ[𝓝 x] fun y => inv (L (g y)) := by
    filter_upwards [hv section_eq, he] with y hy hey
    change f (v y) = g y at hey
    rw [← hey]
    exact hy.symm
  exact (hi.comp x (L.contDiff.contDiffAt.comp x hg)).congr_of_eventuallyEq local_eq

/-- All orders, including zero. In this formulation the local lift is
continuous on a neighborhood, precisely the zero-order regularity predicate. -/
theorem contDiffAt_lift_all {r : ℕ∞ω} {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContDiffAt ℝ 0 v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (L : E →L[ℝ] P) (left : Function.LeftInverse L (fderiv ℝ f (v x))) :
    ContDiffAt ℝ r v x := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact hv
  · exact contDiffAt_lift hr hf hg hv.continuousAt he L left

theorem contDiffAt_lift_of_injective [FiniteDimensional ℝ E] {r : ℕ∞ω} (hr : r ≠ 0)
    {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContinuousAt v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (inj : Function.Injective (fderiv ℝ f (v x))) : ContDiffAt ℝ r v x := by
  obtain ⟨L, left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional inj
  exact contDiffAt_lift hr hf hg hv he L left
end Lift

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
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (PairCompact.normSum_ne_zero' hz))

theorem projected_chart {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {p : HChartSpace d} (hp : p ∈ U) {r : ℕ∞ω} (hz : ContDiffAt ℝ r z p) :
    ContDiffAt ℝ r (fun t => projPt (z t)) p :=
  (contDiffAt_projPt (hl.2.2 p hp).1 r).comp p hz
end W863SmoothChartLift

namespace W863ProjectiveCompact
open OMA.S_wp_hodge_conjecture
theorem smoothProj_compact {n d : ℕ} {X : Set (HSpace n)}
    (h : SmoothProj n d X) : IsCompact X :=
  PairCompact.projective_compact h.1
end W863ProjectiveCompact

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

/-- A smooth ambient map with a continuous local lift to a registered
immersed chart automatically has smooth chart coordinates. -/
theorem lifted {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {G : A → HSpace n} {v : A → HChartSpace d} {x : A} (hp : v x ∈ U)
    (hG : ContDiffAt ℝ ∞ G x) (hv : ContinuousAt v x)
    (he : (fun p => projPt (z p)) ∘ v =ᶠ[𝓝 x] G)
    (inj : Function.Injective (fderiv ℝ (fun p => projPt (z p)) (v x))) :
    ContDiffAt ℝ ∞ v x :=
  W863SmoothChartLift.contDiffAt_lift_of_injective (by simp)
    ((projected hl _ hp).contDiffAt (hl.1.mem_nhds hp)) hG hv he inj
end W863HolomorphicCharts

-- W863ProjectiveAtlas
/- The actual underlying real smooth atlas on a registered smooth projective
set. It uses the subtype topology on X. The projectors and changes of chart
are real smooth; the model space has real dimension twice the chart dimension. -/

namespace W863ProjectiveAtlas

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology Manifold ContDiff

/-- Raw charts in the exact registered direction, together with a base point
that only totalizes the inverse outside the open parameter domain. -/
structure Data {n : ℕ} (d : ℕ) (X : Set (HSpace n)) where
  base : X
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  z : HChartSpace d → Fin (n+1) → ℂ
  coord : HSpace n → HChartSpace d
  lift : HolLiftInto X U z
  openV : IsOpen V
  base_mem : base.val ∈ V
  image : (fun t => projPt (z t)) '' U = X ∩ V
  continuousCoord : ContinuousOn coord (X ∩ V)
  left : ∀ p ∈ U, coord (projPt (z p)) = p
  injective : ∀ p ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (z t)) p)

variable {n d : ℕ} {X : Set (HSpace n)}

namespace Data

noncomputable def geom (c : Data d X) : HChartSpace d → HSpace n := fun t => projPt (c.z t)

theorem section_on (c : Data d X) {x : HSpace n} (hx : x ∈ X ∩ c.V) :
    c.coord x ∈ c.U ∧ c.geom (c.coord x) = x := by
  rw [← c.image] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  rw [c.left p hp]
  exact ⟨hp,rfl⟩

theorem geom_mem (c : Data d X) {p : HChartSpace d} (hp : p ∈ c.U) :
    c.geom p ∈ X ∩ c.V := by
  rw [← c.image]
  exact ⟨p,hp,rfl⟩
end Data

theorem exists_center (hX : SmoothProj n d X) (x : X) : ∃ c : Data d X, c.base = x := by
  obtain ⟨U,V,z,h,hl,ho,hx,hi,hc,hleft,hinj⟩ := hX.2.2 x.val x.property
  exact ⟨⟨x,U,V,z,h,hl,ho,hx,hi,hc,hleft,hinj⟩,rfl⟩
end W863ProjectiveAtlas

-- W863SimplexInterior
/- The affine coordinates used in simplexPeriod determine the original barycentric
point. Two extensions agreeing with the simplex consequently have the same germ
and the same derivative at each interior point of the affine simplex.

AscentSB, findings/hodge/Audit.lean at commit 1e79be8f4a9373432247a69fae3748a59f9046b6,
lines 176–219, previously proved barycentric existence and independence of the
integral from a smooth extension. Here the inverse in both directions and
the pointwise interior germ are exposed for use with the face maps. -/

namespace W863SimplexInterior

open OMA.S_wp_hodge_conjecture
open Filter
open scoped Topology BigOperators

abbrev affine {j : ℕ} (t : BarySimplex j) : Param j := fun i => t.val i.succ

theorem affine_mem {j : ℕ} (t : BarySimplex j) :
    affine t ∈ OMA.S_wp_hodge_conjecture.stdSimplex j := by
  refine ⟨fun i => t.property.1 i.succ, ?_⟩
  have total := t.property.2
  rw [Fin.sum_univ_succ] at total
  change (∑ i : Fin j, t.val i.succ) ≤ 1
  linarith [t.property.1 0]

/-- Restore the omitted zeroth barycentric coordinate as one minus the other
coordinates' sum. This also applies to the zero-dimensional simplex. -/
noncomputable def bary {j : ℕ} (u : Param j)
    (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) : BarySimplex j :=
  ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
    (fun i => hu.1 i) i, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel _ _⟩

theorem affine_bary {j : ℕ} (u : Param j) (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    affine (bary u hu) = u := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i.succ = u i
  exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i

theorem bary_affine {j : ℕ} (t : BarySimplex j) : bary (affine t) (affine_mem t) = t := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · change 1 - (∑ b : Fin j, t.val b.succ) = t.val 0
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    linarith
  · exact congrFun (affine_bary (affine t) (affine_mem t)) b

theorem extensions_eqOn {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t) :
    Set.EqOn g h (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  intro u hu
  simpa only [affine_bary] using (hg (bary u hu)).trans (hh (bary u hu)).symm

theorem extensions_germ {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t)
    {u : Param j} (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    g =ᶠ[𝓝 u] h :=
  Filter.mem_of_superset (isOpen_interior.mem_nhds hu)
    (fun _ hv => extensions_eqOn s g h hg hh (interior_subset hv))

theorem extension_derivative {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex j E) (hs : IsSmoothSimplex s) (g : Param j → E)
    (hg : ∀ t, g (affine t) = s t) {u : Param j}
    (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    simplexExtension s u = g u ∧ fderiv ℝ (simplexExtension s) u = fderiv ℝ g u := by
  have pick (t : BarySimplex j) : simplexExtension s (affine t) = s t := by
    rw [simplexExtension, dif_pos hs]
    exact hs.choose_spec.2 t
  exact ⟨extensions_eqOn s _ _ pick hg (interior_subset hu),
    (extensions_germ s _ _ pick hg hu).fderiv_eq⟩
end W863SimplexInterior

-- W863SimplexSlice
/- Slice the registered affine simplex along an arbitrary coordinate. This uses
the volume-preserving finite product splitting and ordinary Bochner Fubini;
the equality is in Lebesgue measure, with no factorial or Jacobian factor. -/

namespace W863SimplexSlice

open MeasureTheory Set
open OMA.S_wp_hodge_conjecture (Param)
open scoped BigOperators

noncomputable def height {n : ℕ} (u : Param n) : ℝ := 1 - ∑ j, u j

theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

theorem compact_domain (n : ℕ) : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  apply (show IsCompact (Icc (0 : Param n) 1) from isCompact_Icc).of_isClosed_subset (closed_domain n)
  intro u hu
  refine ⟨hu.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ j)).trans hu.2

theorem height_nonneg {n : ℕ} {u : Param n} (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n) : 0 ≤ height u :=
  sub_nonneg.mpr hu.2

theorem insert_mem_iff {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (u : Param n) :
    i.insertNth t u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (n + 1) ↔ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n ∧ t ∈ Icc 0 (height u) := by
  let w : Param (n+1) := Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i t u
  change ((∀ r, 0 ≤ w r) ∧ (∑ r, w r) ≤ 1) ↔
    ((∀ j, 0 ≤ u j) ∧ (∑ j, u j) ≤ 1) ∧ 0 ≤ t ∧ t ≤ 1 - ∑ j, u j
  dsimp only [w]
  rw [Fin.forall_iff_succAbove i, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨ht, hu⟩, hs⟩
    exact ⟨⟨hu, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨hu, _⟩, ht, htop⟩
    exact ⟨⟨ht, hu⟩, by linarith⟩

/-- Every integrable function on the simplex admits the indicated coordinate slice. -/
theorem integral_slice {n : ℕ} (i : Fin (n + 1)) (f : Param (n + 1) → ℂ)
    (hf : IntegrableOn f (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1))) :
    (∫ z in OMA.S_wp_hodge_conjecture.stdSimplex (n + 1), f z) =
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, ∫ t in Icc 0 (height u), f (i.insertNth t u) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp : MeasurePreserving e.symm (volume : Measure (ℝ × Param n)) volume :=
    MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
  let g := (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1)).indicator f
  have hg : Integrable g := (integrable_indicator_iff (closed_domain _).measurableSet).mpr hf
  let inner := fun u : Param n => ∫ t in Icc 0 (height u), f (i.insertNth t u)
  have point (u : Param n) (t : ℝ) :
      g (i.insertNth t u) = if u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n then
        (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t else 0 := by
    by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n <;> by_cases ht : t ∈ Icc 0 (height u) <;>
      simp [g, Set.indicator, insert_mem_iff, hu, ht]
  calc
    _ = ∫ z, g z := (integral_indicator (closed_domain _).measurableSet).symm
    _ = ∫ p : ℝ × Param n, g (e.symm p) := (hp.integral_comp' g).symm
    _ = ∫ u : Param n, ∫ t : ℝ, g (i.insertNth t u) :=
      integral_prod_symm _ (hp.integrable_comp_of_integrable hg)
    _ = ∫ u : Param n, (OMA.S_wp_hodge_conjecture.stdSimplex n).indicator inner u := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n
      · rw [Set.indicator_of_mem hu]
        calc
          _ = ∫ t : ℝ, (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_pos hu] using point u t)
          _ = inner u := integral_indicator measurableSet_Icc
      · rw [Set.indicator_of_notMem hu]
        calc
          _ = ∫ _t : ℝ, (0 : ℂ) :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_neg hu] using point u t)
          _ = 0 := by simp
    _ = _ := integral_indicator (closed_domain _).measurableSet
end W863SimplexSlice

-- W863LocalExtension
/- Glue local ambient smooth extensions of a vector-valued simplex to the
single globally smooth map required by the registration. Extendibility on
each neighborhood is required at boundary points as well as interior points. -/

namespace W863LocalExtension

open Set Filter
open scoped Topology Manifold ContDiff
open OMA.S_wp_hodge_conjecture W863SimplexInterior

variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
end W863LocalExtension

-- W863ChartInverse
/- An inverse of an embedded smooth chart has a smooth ambient extension near
each point of its image. In particular, changing to chart coordinates preserves
the registration's global-extension notion of a smooth simplex, even on corners. -/

namespace W863ChartInverse

open Set Filter
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture W863SimplexInterior

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local inverse to an immersion, defined and smooth on an actual ambient
neighborhood. The C¹ inverse is C¹ throughout a neighborhood; there its
differential gives a left inverse pointwise, upgrading it to C∞ at every
point. Thus the smooth neighborhood does not shrink with the derivative order. -/
theorem ambient_left_inverse {U : Set P} {f : P → E} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : P} (hp : p ∈ U)
    (inj : Function.Injective (fderiv ℝ f p)) :
    ∃ H : E → P, ∃ O ∈ 𝓝 (f p), ContDiffOn ℝ ∞ H O ∧
      ∀ᶠ a in 𝓝 p, H (f a) = a := by
  obtain ⟨L, left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional inj
  let q : P → P := fun a => L (f a)
  have hq : ContDiffOn ℝ ∞ q U := L.contDiff.comp_contDiffOn hf
  have hf₁ := ((contDiffOn_infty.mp hf) 1).contDiffAt (ho.mem_nhds hp)
  have hq₁ := ((contDiffOn_infty.mp hq) 1).contDiffAt (ho.mem_nhds hp)
  have hid : L.comp (fderiv ℝ f p) = (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) := by
    ext a
    exact left a
  have dq : HasFDerivAt q (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) p := by
    rw [← hid]
    exact L.hasFDerivAt.comp p (hf₁.differentiableAt one_ne_zero).hasFDerivAt
  let e := hq₁.toOpenPartialHomeomorph q dq one_ne_zero
  have ps : p ∈ e.source := hq₁.mem_toOpenPartialHomeomorph_source dq one_ne_zero
  have pt : q p ∈ e.target := hq₁.image_mem_toOpenPartialHomeomorph_target dq one_ne_zero
  have inv₁ : ContDiffAt ℝ 1 (e.symm : P → P) (q p) := hq₁.to_localInverse dq one_ne_zero
  have intoU : ∀ᶠ y in 𝓝 (q p), e.symm y ∈ U := by
    apply e.continuousAt_symm pt
    have hbase : e.symm (q p) = p := e.left_inv ps
    rw [hbase]
    exact ho.mem_nhds hp
  have smooth : ∀ᶠ y in 𝓝 (q p), ContDiffAt ℝ ∞ (e.symm : P → P) y := by
    filter_upwards [e.open_target.mem_nhds pt, intoU, inv₁.eventually (by norm_num)] with y hy hU h₁
    have back : q (e.symm y) = y := e.right_inv hy
    have hqa := hq.contDiffAt (ho.mem_nhds hU)
    have hqa₁ := ((contDiffOn_infty.mp hq) 1).contDiffAt (ho.mem_nhds hU)
    have invD : HasFDerivAt (e.symm : P → P) (fderiv ℝ (e.symm : P → P) y) (q (e.symm y)) := by
      rw [back]
      exact (h₁.differentiableAt one_ne_zero).hasFDerivAt
    have leftGerm : (e.symm : P → P) ∘ q =ᶠ[𝓝 (e.symm y)] id := e.eventually_left_inverse' hy
    have compD := invD.comp (e.symm y) (hqa₁.differentiableAt one_ne_zero).hasFDerivAt
    have eqD := (compD.congr_of_eventuallyEq leftGerm.symm).fderiv
    rw [fderiv_id] at eqD
    have invL : Function.LeftInverse (fderiv ℝ (e.symm : P → P) y) (fderiv ℝ q (e.symm y)) :=
      fun a => congrArg (fun T : P →L[ℝ] P => T a) eqD.symm
    exact W863SmoothChartLift.contDiffAt_lift_all hqa contDiffAt_id
      (h₁.of_le (by norm_num)) (e.eventually_right_inverse hy) _ invL
  let H : E → P := (e.symm : P → P) ∘ L
  have pulled : ∀ᶠ x in 𝓝 (f p), ContDiffAt ℝ ∞ (e.symm : P → P) (L x) :=
    L.continuous.continuousAt smooth
  have good : ∀ᶠ x in 𝓝 (f p), ContDiffAt ℝ ∞ H x :=
    pulled.mono fun x hx => hx.comp x L.contDiff.contDiffAt
  exact ⟨H, {x | ContDiffAt ℝ ∞ H x}, good, fun x hx => (show ContDiffAt ℝ ∞ H x from hx).contDiffWithinAt,
    e.eventually_left_inverse ps⟩

/-- The ambient extension agrees with the given continuous chart inverse on a
relative neighborhood in the chart image. -/
theorem relative_inverse {U : Set P} {f : P → E} {h : E → P} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : P} (hp : p ∈ U)
    (inj : Function.Injective (fderiv ℝ f p)) (hh : ContinuousOn h (f '' U))
    (left : ∀ a ∈ U, h (f a) = a) :
    ∃ H : E → P, ∃ O ∈ 𝓝 (f p), ContDiffOn ℝ ∞ H O ∧ H =ᶠ[𝓝[f '' U] (f p)] h := by
  obtain ⟨H, O, hO, hd, hloc⟩ := ambient_left_inverse ho hf hp inj
  refine ⟨H, O, hO, hd, ?_⟩
  have hm : f p ∈ f '' U := ⟨p, hp, rfl⟩
  have atH : ∀ᶠ a in 𝓝 (h (f p)), H (f a) = a := by rwa [left p hp]
  filter_upwards [(hh (f p) hm).tendsto atH, self_mem_nhdsWithin] with y hy hY
  obtain ⟨a, ha, rfl⟩ := hY
  change H (f (h (f a))) = h (f a) at hy
  simpa only [left a ha] using hy
end W863ChartInverse

-- W863ProjectiveRetraction
/- A smooth ambient map retracting a whole neighborhood of each registered
smooth projective set. The retraction is produced from the registered charts. -/
namespace W863ProjectiveRetraction

open Set Filter
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture

variable {n d : ℕ} {X : Set (HSpace n)}

/-- Local chart coordinates extend off X near the chart center. After shrinking,
postcomposing them with the chart gives a local ambient retraction. -/
theorem chart_retraction (c : W863ProjectiveAtlas.Data d X) :
    ∃ V : Set (HSpace n), IsOpen V ∧ c.base.val ∈ V ∧ ∃ r : HSpace n → HSpace n,
      ContDiffOn ℝ ∞ r V ∧ MapsTo r V X ∧ ∀ y ∈ V, y ∈ X → r y = y := by
  let x := c.base.val
  have hx : x ∈ X ∩ c.V := ⟨c.base.property,c.base_mem⟩
  obtain ⟨hp,hbase⟩ := c.section_on hx
  have image : c.geom '' c.U = X ∩ c.V := c.image
  have sm : ContDiffOn ℝ ∞ c.geom c.U := W863HolomorphicCharts.projected c.lift
  have cc : ContinuousOn c.coord (c.geom '' c.U) := by
    rw [image]
    exact c.continuousCoord
  obtain ⟨H,O,hO,hd,eqn⟩ := W863ChartInverse.relative_inverse
    c.lift.1 sm hp (c.injective _ hp) cc c.left
  rw [hbase] at hO eqn
  have hximg : x ∈ c.geom '' c.U := by
    rw [image]
    exact hx
  have agrees : ∀ᶠ y in 𝓝 x, y ∈ c.geom '' c.U → H y = c.coord y :=
    eventually_nhdsWithin_iff.mp eqn
  have hcenter : H x = c.coord x := agrees.self_of_nhds hximg
  have intoU : ∀ᶠ y in 𝓝 x, H y ∈ c.U := by
    apply (hd.contDiffAt hO).continuousAt
    rw [hcenter]
    exact c.lift.1.mem_nhds hp
  let S := {y : HSpace n | y ∈ O ∧ H y ∈ c.U ∧ y ∈ c.V ∧
    (y ∈ c.geom '' c.U → H y = c.coord y)}
  have hs : S ∈ 𝓝 x := by
    filter_upwards [hO, intoU, c.openV.mem_nhds hx.2, agrees] with y hy hU hV he
    exact ⟨hy,hU,hV,he⟩
  obtain ⟨V,sub,ho,hpV⟩ := mem_nhds_iff.mp hs
  refine ⟨V,ho,hpV,c.geom ∘ H,sm.comp (hd.mono (fun y hy => (sub hy).1))
    (fun y hy => (sub hy).2.1),fun y hy => (c.geom_mem (sub hy).2.1).1,?_⟩
  intro y hy hX
  have hXV : y ∈ X ∩ c.V := ⟨hX,(sub hy).2.2.1⟩
  have hIm : y ∈ c.geom '' c.U := by
    rw [image]
    exact hXV
  change c.geom (H y) = y
  rw [(sub hy).2.2.2 hIm]
  exact (c.section_on hXV).2

/-- The requested ambient retraction with one smooth map on all coordinates.
This works with the registered real finite-dimensional projector space. -/
theorem exists_retraction (hX : SmoothProj n d X) :
    ∃ R : HSpace n → HSpace n, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∃ U : Set (HSpace n), IsOpen U ∧ X ⊆ U ∧ MapsTo R U X := by
  apply W863CompactRetraction.of_local (W863ProjectiveCompact.smoothProj_compact hX)
  intro p
  obtain ⟨c,hc⟩ := W863ProjectiveAtlas.exists_center hX p
  simpa only [hc] using chart_retraction c
end W863ProjectiveRetraction

-- W863SingularSimplex
/- Compare the registered rational singular chains with Mathlib's singular simplicial set.
The face comparison uses the actual order-preserving injections in the simplex category.
It identifies the two alternating boundaries on every finite chain. The final theorem also
identifies these face generators with the differential in Mathlib's categorical chain complex. -/

namespace W863SingularSimplex

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture

universe u v w

noncomputable abbrev singularSet (E : Type u) [TopologicalSpace E] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of E)

abbrev SingularSimplex (n : ℕ) (E : Type u) [TopologicalSpace E] :=
  (singularSet E).obj (Opposite.op ⦋n⦌)

noncomputable def simplexEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    SingularSimplex n E ≃ Simplex n E :=
  TopCat.toSSetObjEquiv (TopCat.of E) (Opposite.op ⦋n⦌)

variable {E : Type u} [TopologicalSpace E]

/-- The identification respects precomposition by every simplex-category map. -/
theorem simplexEquiv_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : SingularSimplex n E) :
    simplexEquiv m E ((singularSet E).map θ.op s) =
      (simplexEquiv n E s).comp ⟨_root_.stdSimplex.map θ, _root_.stdSimplex.continuous_map θ⟩ := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of E) θ s z

theorem simplexEquiv_face {n : ℕ} (s : SingularSimplex (n + 1) E) (i : Fin (n + 2)) :
    simplexEquiv n E ((singularSet E).δ i s) =
      simplexFace (simplexEquiv (n + 1) E s) i := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of E) s i z

/-- Degreewise linear identification on rational linear combinations of generators. -/
noncomputable def chainEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    (SingularSimplex n E →₀ ℚ) ≃ₗ[ℚ] Chain n E :=
  Finsupp.domLCongr (simplexEquiv n E)

theorem chainEquiv_single {n : ℕ} (s : SingularSimplex n E) (q : ℚ) :
    chainEquiv n E (Finsupp.single s q) = Finsupp.single (simplexEquiv n E s) q :=
  Finsupp.domLCongr_single (simplexEquiv n E) s q
end W863SingularSimplex

-- W863SingularChains
/- A degreewise isomorphism from Mathlib's rational singular chain complex to the
registered chain groups. Both coproducts are identified by their proven universal
properties. On each generator the isomorphism is the simplex comparison, with no
choice of representatives, and it intertwines the differentials on all chains.

The ambient space is a small type, which includes every registered ambient `HSpace n`.
This keeps the rational coefficient object in the same universe as its coproduct. -/

namespace W863SingularChains

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture W863SingularSimplex

abbrev coefficients : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The chain complex of the actual singular simplicial set, with rational coefficients. -/
noncomputable abbrev rationalComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (singularSet E).chainComplex coefficients

/-- Compare two independently constructed coproducts indexed by the same Mathlib simplices. -/
noncomputable def coproductIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (SingularSimplex n E →₀ ℚ) :=
  ((singularSet E).isColimitChainComplexXCofan coefficients n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E))

variable {E : Type} [TopologicalSpace E]

theorem ι_coproductIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (coproductIso n E).hom =
      ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    ((singularSet E).isColimitChainComplexXCofan coefficients n)
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E)) (Discrete.mk s)

/-- The categorical chain object is isomorphic to the registered rational chains. -/
noncomputable def degreeIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (Chain n E) :=
  coproductIso n E ≪≫ (chainEquiv n E).toModuleIso

noncomputable def registeredι {n : ℕ} (s : Simplex n E) :
    coefficients ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s)

theorem ι_degreeIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (degreeIso n E).hom =
      registeredι (simplexEquiv n E s) := by
  rw [degreeIso, Iso.trans_hom, ← Category.assoc, ι_coproductIso]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun q => chainEquiv_single s q

/-- Evaluation on one rational unit reconciles the categorical ℤ-sign with the ℚ coefficient. -/
theorem registeredι_boundary {n : ℕ} (s : Simplex (n + 1) E) :
    registeredι s ≫ ModuleCat.ofHom (boundary n) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • registeredι (simplexFace s i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp [registeredι, boundary, LinearMap.sum_apply, Finsupp.smul_single, zsmul_eq_mul]

/-- Every boundary square commutes. Equality on the entire categorical coproduct follows
from its generator inclusions, not from an assumed isomorphism of chain complexes. -/
theorem differential_commutes (n : ℕ) :
    (rationalComplex E).d (n + 1) n ≫ (degreeIso n E).hom =
      (degreeIso (n + 1) E).hom ≫ ModuleCat.ofHom (boundary n) := by
  apply SSet.chainComplex_hom_ext (X := singularSet E) (R := coefficients)
  intro s
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_degreeIso, simplexEquiv_face]
  rw [← Category.assoc, ι_degreeIso, registeredι_boundary]
end W863SingularChains

-- W863SingularHomology
/- The registered rational boundary defines a chain complex. The boundary squares
to zero by transport from Mathlib's genuine singular complex. The degreewise
coproduct comparisons then assemble into a chain isomorphism, so they induce
isomorphisms on rational singular homology in every degree. -/

namespace W863SingularHomology

open CategoryTheory CategoryTheory.Limits
open OMA.S_wp_hodge_conjecture W863SingularChains

variable {E : Type} [TopologicalSpace E]

noncomputable abbrev registeredD (n : ℕ) (E : Type) [TopologicalSpace E] :
    ModuleCat.of ℚ (Chain (n + 1) E) ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (boundary n)

/-- The square of the registered rational boundary is zero as a module morphism. -/
theorem boundary_square (n : ℕ) :
    registeredD (n + 1) E ≫ registeredD n E = 0 := by
  apply (cancel_epi (degreeIso (n + 2) E).hom).mp
  rw [comp_zero, ← Category.assoc, ← differential_commutes (E := E) (n + 1),
    Category.assoc, ← differential_commutes (E := E) n, ← Category.assoc,
    HomologicalComplex.d_comp_d, zero_comp]

theorem boundary_boundary (n : ℕ) (c : Chain (n + 2) E) :
    boundary n (boundary (n + 1) c) = 0 := by
  have h := congrArg (fun f : ModuleCat.of ℚ (Chain (n + 2) E) ⟶
      ModuleCat.of ℚ (Chain n E) => f.hom c) (boundary_square (E := E) n)
  simpa only [ModuleCat.hom_comp, registeredD, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using h

theorem isCycle_boundary (n : ℕ) (c : Chain (n + 1) E) : IsCycle (boundary n c) := by
  cases n with
  | zero => trivial
  | succ n => exact boundary_boundary n c

/-- The objects and consecutive differentials are the original definitions. -/
noncomputable abbrev registeredComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (Chain n E)) (fun n => registeredD n E)
    (fun n => boundary_square (E := E) n)

theorem registeredComplex_d (n : ℕ) :
    (registeredComplex E).d (n + 1) n = registeredD n E :=
  ChainComplex.of_d (fun j => ModuleCat.of ℚ (Chain j E)) (fun j => registeredD j E) n

/-- A genuine isomorphism of chain complexes, not only a family of object isomorphisms. -/
noncomputable def chainIso (E : Type) [TopologicalSpace E] :
    rationalComplex E ≅ registeredComplex E :=
  HomologicalComplex.Hom.isoOfComponents (fun n => degreeIso n E) (by
    intro i j h
    change j + 1 = i at h
    subst i
    rw [registeredComplex_d]
    exact (differential_commutes (E := E) j).symm)
end W863SingularHomology

-- W863PrismTransport
/- Transfer the simplicial prism, with its signed generators, to the literal
rational chain and boundary operators of the registered conjecture. -/
namespace W863PrismTransport

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open OMA.S_wp_hodge_conjecture W863SingularSimplex W863SingularChains W863SingularHomology
open scoped BigOperators

variable {E : Type} [TopologicalSpace E]
variable {f g : singularSet E ⟶ singularSet E}

noncomputable def endpointMap (f : singularSet E ⟶ singularSet E) :
    registeredComplex E ⟶ registeredComplex E :=
  ((chainIso E).inv ≫ SSet.chainComplexMap f coefficients) ≫ (chainIso E).hom

noncomputable def endpoint (f : singularSet E ⟶ singularSet E) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain j E := ((endpointMap f).f j).hom

noncomputable def transported (H : SSet.Homotopy f g) :
    _root_.Homotopy (endpointMap f) (endpointMap g) :=
  ((H.chainComplexMap coefficients).compLeft (chainIso E).inv).compRight (chainIso E).hom

noncomputable def prism (H : SSet.Homotopy f g) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain (j+1) E := ((transported H).hom j (j+1)).hom

noncomputable def piece (H : SSet.Homotopy f g) {j : ℕ} (i : Fin (j+1))
    (s : Simplex j E) : Simplex (j+1) E :=
  simplexEquiv (j+1) E (H.toSimplicialObjectHomotopy.h i ((simplexEquiv j E).symm s))

private theorem incl_inv {j : ℕ} (s : SingularSimplex j E) :
    registeredι (simplexEquiv j E s) ≫ (degreeIso j E).inv =
      (singularSet E).ιChainComplex (R := coefficients) s := by
  rw [← ι_degreeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem incl_index {p q : ℕ} (u : SingularSimplex p E ⟶ SingularSimplex q E)
    (s : SingularSimplex p E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (sigmaConst.obj coefficients).map u =
      (singularSet E).ιChainComplex (R := coefficients) (u s) := by
  change Sigma.ι (fun _ : SingularSimplex p E => coefficients) s ≫
    Sigma.map' (f := fun _ : SingularSimplex p E => coefficients)
      (g := fun _ : SingularSimplex q E => coefficients) u (fun _ => 𝟙 coefficients) =
    Sigma.ι (fun _ : SingularSimplex q E => coefficients) (u s)
  rw [Sigma.ι_comp_map', Category.id_comp]

theorem endpoint_single (f : singularSet E ⟶ singularSet E) {j : ℕ} (s : Simplex j E) (a : ℚ) :
    endpoint f j (Finsupp.single s a) =
      Finsupp.single (simplexEquiv j E (f.app _ ((simplexEquiv j E).symm s))) a := by
  obtain ⟨t,rfl⟩ := (simplexEquiv j E).surjective s
  have h : registeredι (simplexEquiv j E t) ≫ (endpointMap f).f j =
      registeredι (simplexEquiv j E (f.app _ t)) := by
    change _ ≫ (((degreeIso j E).inv ≫ (SSet.chainComplexMap f coefficients).f j) ≫
      (degreeIso j E).hom) = _
    rw [← Category.assoc, ← Category.assoc, incl_inv, SSet.ι_chainComplexMap_f, ι_degreeIso]
  rw [Equiv.symm_apply_apply]
  have value := congrArg (fun u : coefficients ⟶ ModuleCat.of ℚ (Chain j E) => u.hom a) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, registeredι, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply, endpoint] using value

private theorem signed_comp {A B C D : ModuleCat.{0} ℚ} {I : Type} [Fintype I]
    (l : A ⟶ B) (m : I → (B ⟶ C)) (r : C ⟶ D) (w : I → ℤ) :
    (l ≫ (-∑ i, w i • m i)) ≫ r = -∑ i, w i • ((l ≫ m i) ≫ r) := by
  rw [Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]

private theorem signed_apply {A B : ModuleCat.{0} ℚ} {I : Type} [Fintype I]
    (m : I → (A ⟶ B)) (w : I → ℤ) (a : A) :
    (-∑ i, w i • m i).hom a = -∑ i, w i • (m i).hom a := by
  simp only [ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply]

theorem prism_single (H : SSet.Homotopy f g) {j : ℕ} (s : Simplex j E) (a : ℚ) :
    prism H j (Finsupp.single s a) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • Finsupp.single (piece H i s) a := by
  obtain ⟨t,rfl⟩ := (simplexEquiv j E).surjective s
  let h := H.toSimplicialObjectHomotopy
  have signed : (H.chainComplexMap coefficients).hom j (j+1) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • (sigmaConst.obj coefficients).map (h.h i) :=
    SimplicialObject.Homotopy.ToChainHomotopy.hom_eq (h.whiskerRight (sigmaConst.obj coefficients)) j
  have eqn : registeredι (simplexEquiv j E t) ≫ (transported H).hom j (j+1) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • registeredι (simplexEquiv (j+1) E (h.h i t)) := by
    change _ ≫ (((degreeIso j E).inv ≫ (H.chainComplexMap coefficients).hom j (j+1)) ≫
      (degreeIso (j+1) E).hom) = _
    rw [← Category.assoc, ← Category.assoc, incl_inv, signed]
    have dist := signed_comp (A := coefficients)
      (B := (sigmaConst.obj coefficients).obj (SingularSimplex j E))
      (C := (sigmaConst.obj coefficients).obj (SingularSimplex (j+1) E))
      ((singularSet E).ιChainComplex (R := coefficients) t)
      (fun i : Fin (j+1) => (sigmaConst.obj coefficients).map (h.h i))
      (degreeIso (j+1) E).hom (fun i => (-1 : ℤ)^i.val)
    calc
      _ = -∑ i : Fin (j+1), (-1 : ℤ)^i.val •
          (((singularSet E).ιChainComplex (R := coefficients) t ≫
            (sigmaConst.obj coefficients).map (h.h i)) ≫ (degreeIso (j+1) E).hom) := dist
      _ = _ := by
        exact congrArg (fun q : coefficients ⟶ ModuleCat.of ℚ (Chain (j+1) E) => -q)
          (Finset.sum_congr rfl fun i _ =>
            congrArg (fun q : coefficients ⟶ ModuleCat.of ℚ (Chain (j+1) E) =>
              (-1 : ℤ)^i.val • q)
              ((congrArg (fun q : coefficients ⟶
                  (sigmaConst.obj coefficients).obj (SingularSimplex (j+1) E) =>
                    q ≫ (degreeIso (j+1) E).hom)
                (incl_index (h.h i) t)).trans (ι_degreeIso (h.h i t))))
  change (registeredι (simplexEquiv j E t) ≫ (transported H).hom j (j+1)).hom a = _
  rw [eqn, signed_apply]
  simp only [piece, h, Equiv.symm_apply_apply, registeredι, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply]

theorem boundary_zero (H : SSet.Homotopy f g) (c : Chain 0 E) :
    boundary 0 (prism H 0 c) = endpoint f 0 c - endpoint g 0 c := by
  have comm := (transported H).comm 0
  rw [Homotopy.dNext_zero_chainComplex, zero_add, Homotopy.prevD_chainComplex,
    registeredComplex_d] at comm
  have eqn : endpoint f 0 c = boundary 0 (prism H 0 c) + endpoint g 0 c := by
    have val := congrArg (fun u : (registeredComplex E).X 0 ⟶ (registeredComplex E).X 0 =>
        u.hom c) comm
    simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, registeredD, ModuleCat.hom_ofHom, endpoint, prism] using val
  rw [eqn]
  abel

theorem boundary_succ (H : SSet.Homotopy f g) (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (prism H (j+1) c) =
      endpoint f (j+1) c - endpoint g (j+1) c - prism H j (boundary j c) := by
  have comm := (transported H).comm (j+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    registeredComplex_d, registeredComplex_d] at comm
  have eqn : endpoint f (j+1) c =
      prism H j (boundary j c) + boundary (j+1) (prism H (j+1) c) + endpoint g (j+1) c := by
    have val := congrArg (fun u : (registeredComplex E).X (j+1) ⟶
          (registeredComplex E).X (j+1) => u.hom c) comm
    simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, registeredD, ModuleCat.hom_ofHom, endpoint, prism] using val
  rw [eqn]
  abel
end W863PrismTransport

-- W863SimplexFaces
/- Affine coordinate formulae for the registered simplexFace. The affine-barycentric
inverse used here builds on the earlier extension analysis by AscentSB in
findings/hodge/Audit.lean, commit 1e79be8f4a9373432247a69fae3748a59f9046b6. -/

namespace W863SimplexFaces

open OMA.S_wp_hodge_conjecture W863SimplexInterior
open scoped BigOperators
end W863SimplexFaces

-- W863Bernstein
/- Ordered-word Bernstein approximation on the registered barycentric simplex.
Using words rather than multiplicities removes multinomial coefficients from the
proof that faces commute at the very same approximation degree. -/

namespace W863Bernstein

open OMA.S_wp_hodge_conjecture W863SimplexInterior W863SimplexFaces
open scoped BigOperators ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine barycentric coordinate functions on the entire parameter space. -/
noncomputable def coord {j : ℕ} (i : Fin (j+1)) (u : Param j) : ℝ :=
  Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ a, u a) u i

theorem coord_affine {j : ℕ} (i : Fin (j+1)) (x : BarySimplex j) :
    coord i (affine x) = x.val i :=
  congrFun (congrArg (fun y : BarySimplex j => y.val) (bary_affine x)) i

theorem smooth_coord {j : ℕ} (i : Fin (j+1)) (r : ℕ) : ContDiff ℝ r (coord i) := by
  refine Fin.cases ?_ (fun a => ?_) i
  · change ContDiff ℝ r (fun u : Param j => 1 - ∑ a, u a)
    exact contDiff_const.sub (ContDiff.sum fun a _ => by fun_prop)
  · change ContDiff ℝ r (fun u : Param j => u a)
    fun_prop
end W863Bernstein

-- W863PrismCoordinates
/- Affine coordinates and support estimates for every simplex of a prism.
Both vertex maps are arbitrary. In particular these formulas apply to the
standard degree-raising simplices in the product with the simplicial interval. -/

namespace W863PrismCoordinates

open OMA.S_wp_hodge_conjecture W863SimplexInterior
open Set Metric
open scoped ContDiff

/-- Extend the pushforward of barycentric weights to all affine parameters. -/
noncomputable def fullPush {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (u : Param q) :
    Fin (p+1) → ℝ :=
  FunOnFinite.linearMap ℝ ℝ v (fun i => W863Bernstein.coord i u)

theorem fullPush_affine {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (t : BarySimplex q) :
    fullPush v (affine t) = (_root_.stdSimplex.map v t).val := by
  change FunOnFinite.linearMap ℝ ℝ v (fun i => W863Bernstein.coord i (affine t)) =
    FunOnFinite.linearMap ℝ ℝ v t.val
  exact congrArg (FunOnFinite.linearMap ℝ ℝ v) (funext fun i => W863Bernstein.coord_affine i t)

theorem smooth_fullPush {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (r : ℕ) :
    ContDiff ℝ r (fullPush v) := by
  let L : (Fin (q+1) → ℝ) →L[ℝ] (Fin (p+1) → ℝ) :=
    ⟨FunOnFinite.linearMap ℝ ℝ v, FunOnFinite.continuous_linearMap ℝ ℝ v⟩
  exact L.contDiff.comp (contDiff_pi.mpr fun i => W863Bernstein.smooth_coord i r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The straight segment from x to y at t, followed elsewhere by retraction. -/
def blend (t : ℝ) (x y : E) : E := x + t • (y - x)

theorem blend_zero (x y : E) : blend 0 x y = x := by simp [blend]
theorem blend_one (x y : E) : blend 1 x y = y := by simp [blend, add_comm x]

theorem dist_blend {t : ℝ} (ht : t ∈ Icc 0 1) (x y : E) :
    dist (blend t x y) x ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  have eqn : blend t x y - x = t • (y-x) := by
    unfold blend
    abel
  rw [eqn, norm_smul, Real.norm_of_nonneg ht.1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (y-x))

/-- Evaluate the retracted linear homotopy on a barycentric simplex of the
product. The second vertex map supplies the time at every barycentric point. -/
noncomputable def simplex {p q : ℕ} (R : E → E) (hR : Continuous R) (s b : Simplex p E)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) : Simplex q E :=
  ⟨fun t => R (blend ((_root_.stdSimplex.map time t).val 1)
    (s (_root_.stdSimplex.map v t)) (b (_root_.stdSimplex.map v t))), by
    have cv := _root_.stdSimplex.continuous_map (S := ℝ) v
    have ct : Continuous (fun t : BarySimplex q => (_root_.stdSimplex.map time t).val 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (S := ℝ) time))
    exact hR.comp ((s.continuous.comp cv).add
      (ct.smul ((b.continuous.comp cv).sub (s.continuous.comp cv))))⟩

theorem smooth_simplex {p q : ℕ} (R : E → E) (hR : ContDiff ℝ ∞ R) (s b : Simplex p E)
    (hs : IsSmoothSimplex s) (hb : IsSmoothSimplex b)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    IsSmoothSimplex (simplex R hR.continuous s b v time) := by
  obtain ⟨g, hg, eg⟩ := hs
  obtain ⟨h, hh, eh⟩ := hb
  let pv := fun u : Param q => fun i : Fin p => fullPush v u i.succ
  let τ := fun u : Param q => fullPush (p := 1) time u 1
  have sv (r : ℕ) : ContDiff ℝ r pv := contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ ℝ i.succ).comp (smooth_fullPush v r)
  have st (r : ℕ) : ContDiff ℝ r τ :=
    (contDiff_apply ℝ ℝ (1 : Fin 2)).comp (smooth_fullPush time r)
  have ev (t : BarySimplex q) : pv (affine t) = affine (_root_.stdSimplex.map v t) :=
    funext fun i => congrFun (fullPush_affine v t) i.succ
  have et (t : BarySimplex q) : τ (affine t) = (_root_.stdSimplex.map time t).val 1 :=
    congrFun (fullPush_affine time t) 1
  refine ⟨fun u => R (blend (τ u) (g (pv u)) (h (pv u))), ?_, ?_⟩
  · intro r
    exact ((contDiff_infty.mp hR) r).comp (((hg r).comp (sv r)).add
      ((st r).smul (((hh r).comp (sv r)).sub ((hg r).comp (sv r)))))
  · intro t
    change R (blend (τ (affine t)) (g (pv (affine t))) (h (pv (affine t)))) =
      R (blend ((_root_.stdSimplex.map time t).val 1)
        (s (_root_.stdSimplex.map v t)) (b (_root_.stdSimplex.map v t)))
    rw [ev, et, eg, eh]

/-- A single radius protects every interpolating prism at every dimension. -/
theorem uniform_tube {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ R : HSpace n → HSpace n, ContDiff ℝ ∞ R ∧ (∀ x ∈ X, R x = x) ∧
      ∃ δ > (0 : ℝ), ∀ x ∈ X, ∀ y : HSpace n, dist y x < δ →
        ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X := by
  obtain ⟨R, hs, fix, U, ho, hx, into⟩ := W863ProjectiveRetraction.exists_retraction hX
  obtain ⟨δ, hp, ht⟩ := (W863ProjectiveCompact.smoothProj_compact hX).exists_thickening_subset_open ho hx
  exact ⟨R, hs, fix, δ, hp, fun x hx y hy t tmem => into (ht (Metric.mem_thickening_iff.mpr
    ⟨x, hx, (dist_blend tmem x y).trans_lt hy⟩))⟩

theorem stays_in {p q : ℕ} {X : Set E} {δ : ℝ} (R : E → E) (hR : Continuous R)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (s b : Simplex p E) (inside : ∀ t, s t ∈ X) (close : ∀ t, dist (b t) (s t) < δ)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    ∀ t, simplex R hR s b v time t ∈ X := by
  intro t
  let z := _root_.stdSimplex.map v t
  let a := _root_.stdSimplex.map time t
  exact tube (s z) (inside z) (b z) (close z) (a.val 1) ⟨a.property.1 1, _root_.stdSimplex.le_one a 1⟩
end W863PrismCoordinates

-- W863BernsteinNatural
/- Naturality of the ordered-word Bernstein operator for every map of
vertices, including non-injective degeneracies. A coarse word has weight
equal to the sum of the weights of all its lifts. -/

namespace W863BernsteinNatural

open W863Bernstein

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

theorem map_coord {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (y : Fin (l+1)) :
    (_root_.stdSimplex.map u x).val y =
      ∑ a : Fin (j+1), if u a = y then x.val a else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ u x.val y = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual bundled affine vertex map of the barycentric domains. -/
noncomputable def vertexMap {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) :
    C(BarySimplex j, BarySimplex l) :=
  ⟨_root_.stdSimplex.map u, _root_.stdSimplex.continuous_map u⟩
end W863BernsteinNatural

-- W863NaturalCylinder
/- A natural family of simplex replacements gives a retracted simplicial cylinder,
also on degenerate singular simplices. Its standard prisms have explicit affine
coordinates, so smoothness and support can be checked separately. -/
namespace W863NaturalCylinder

open CategoryTheory MonoidalCategory Simplicial Opposite
open OMA.S_wp_hodge_conjecture W863SingularSimplex
open W863BernsteinNatural W863PrismCoordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A replacement commutes with affine pushforward along every map of vertices. -/
structure Transform (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  obj {p : ℕ} : Simplex p E → Simplex p E
  map_obj {q p : ℕ} (v : Fin (q+1) → Fin (p+1)) (s : Simplex p E) :
    (obj s).comp (vertexMap v) = obj (s.comp (vertexMap v))

noncomputable def evaluate (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) : Simplex p E :=
  simplex R hR s (A.obj s) id time

theorem evaluate_apply (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) (y : BarySimplex p) :
    evaluate A R hR s time y = R (blend ((_root_.stdSimplex.map time y).val 1)
      (s y) (A.obj s y)) := by
  change R (blend _ (s (_root_.stdSimplex.map id y)) _) = _
  rw [_root_.stdSimplex.map_id_apply]

theorem evaluate_pulled (A : Transform E) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    evaluate A R hR (s.comp (vertexMap v)) time =
      simplex R hR s (A.obj s) v time := by
  apply ContinuousMap.ext
  intro y
  calc
    _ = R (blend ((_root_.stdSimplex.map time y).val 1) ((s.comp (vertexMap v)) y)
        (A.obj (s.comp (vertexMap v)) y)) := evaluate_apply ..
    _ = _ := congrArg (fun b : Simplex q E => R (blend ((_root_.stdSimplex.map time y).val 1)
      ((s.comp (vertexMap v)) y) (b y))) (A.map_obj v s).symm

theorem evaluate_map (A : Transform E) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (p+1) → Fin 2) :
    evaluate A R hR (s.comp (vertexMap v)) (time ∘ v) =
      (evaluate A R hR s time).comp (vertexMap v) := by
  apply ContinuousMap.ext
  intro y
  change evaluate A R hR (s.comp (vertexMap v)) (time ∘ v) y =
    evaluate A R hR s time (_root_.stdSimplex.map v y)
  rw [evaluate_apply, evaluate_apply, ← A.map_obj, _root_.stdSimplex.map_comp_apply]
  rfl

/-- The time coordinate of the cylinder comes from the second simplicial factor. -/
noncomputable def cylinder (A : Transform E) (R : E → E) (hR : Continuous R) :
    singularSet E ⊗ Δ[1] ⟶ singularSet E where
  app q := ↾fun st => (simplexEquiv q.unop.len E).symm
    (evaluate A R hR (simplexEquiv _ E st.1) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k))
  naturality U V θ := by
    apply ConcreteCategory.hom_ext
    intro st
    apply (simplexEquiv V.unop.len E).injective
    change simplexEquiv _ E ((simplexEquiv _ E).symm (evaluate A R hR
      (simplexEquiv _ E ((singularSet E).map θ st.1)) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom (θ.unop.toOrderHom k)))) =
      simplexEquiv _ E ((singularSet E).map θ ((simplexEquiv _ E).symm
        (evaluate A R hR (simplexEquiv _ E st.1) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k))))
    rw [Equiv.apply_symm_apply]
    have leftMap := simplexEquiv_map (E := E) θ.unop st.1
    have rightMap := simplexEquiv_map (E := E) θ.unop
      ((simplexEquiv U.unop.len E).symm
        (evaluate A R hR (simplexEquiv U.unop.len E st.1)
          (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k)))
    let s : Simplex U.unop.len E := simplexEquiv U.unop.len E st.1
    let v : Fin (V.unop.len+1) → Fin (U.unop.len+1) := θ.unop.toOrderHom
    let τ : Fin (U.unop.len+1) → Fin 2 := (SSet.stdSimplex.objEquiv st.2).toOrderHom
    have l : evaluate A R hR (simplexEquiv V.unop.len E ((singularSet E).map θ st.1))
        (τ ∘ v) = evaluate A R hR (s.comp (vertexMap v)) (τ ∘ v) :=
      congrArg (fun b : Simplex V.unop.len E => evaluate A R hR b (τ ∘ v)) leftMap
    have r : simplexEquiv V.unop.len E ((singularSet E).map θ
        ((simplexEquiv U.unop.len E).symm (evaluate A R hR s τ))) =
        (evaluate A R hR s τ).comp (vertexMap v) :=
      rightMap.trans (congrArg (fun b : Simplex U.unop.len E => b.comp (vertexMap v))
        ((simplexEquiv U.unop.len E).apply_symm_apply (evaluate A R hR s τ)))
    exact l.trans ((evaluate_map A R hR s v τ).trans r.symm)

private theorem cylinder_apply (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (x : SingularSimplex p E) (τ : Δ[1] _⦋p⦌) :
    simplexEquiv p E ((cylinder A R hR).app (op ⦋p⦌) (x, τ)) =
      evaluate A R hR (simplexEquiv p E x) (fun k => τ k) :=
  (simplexEquiv p E).apply_symm_apply _

noncomputable def homotopy (A : Transform E) (R : E → E) (hR : Continuous R) :
    SSet.Homotopy (SSet.ι₀ ≫ cylinder A R hR) (SSet.ι₁ ≫ cylinder A R hR) where
  h := cylinder A R hR
  h₀ := rfl
  h₁ := rfl
  rel := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    exact False.elim x.1.2

noncomputable def spatial {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin (p+1) :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1 k

noncomputable def temporal {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin 2 :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.2 k

/-- The signed sum uses exactly these standard affine simplices. -/
theorem piece_eq (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (i : Fin (p+1)) (s : Simplex p E) :
    W863PrismTransport.piece (homotopy A R hR) i s =
      simplex R hR s (A.obj s) (spatial i) (temporal i) := by
  let α := (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1
  let τ := (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.2
  change simplexEquiv (p+1) E ((cylinder A R hR).app _
    ((SSet.yonedaEquiv.symm ((simplexEquiv p E).symm s)).app _ α, τ)) = _
  rw [cylinder_apply, ← SSet.stdSimplex.map_objEquiv_op_apply, simplexEquiv_map,
    Equiv.apply_symm_apply]
  exact evaluate_pulled A R hR s (spatial i) (temporal i)

private theorem constant_mass {q : ℕ} (a : Fin 2) (y : BarySimplex q) :
    (_root_.stdSimplex.map (fun _ : Fin (q+1) => a) y).val 1 = if a = 1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (q+1) => a) y.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases h : a = 1 <;> simp [h, y.property.2]

theorem zero_simplex (A : Transform E) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₀ ≫ cylinder A R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp s := by
  let x := (simplexEquiv p E).symm s
  let st := (SSet.ι₀ (X := singularSet E)).app (op ⦋p⦌) x
  change simplexEquiv p E ((cylinder A R R.continuous).app _ (st.1, st.2)) = _
  have fst : st.1 = x := SSet.ι₀_app_fst x
  have timeEq : (fun k : Fin (p+1) => st.2 k) = fun _ => (0 : Fin 2) :=
    funext (SSet.ι₀_app_snd_apply x)
  rw [cylinder_apply, fst, timeEq]
  change evaluate A R R.continuous (simplexEquiv p E ((simplexEquiv p E).symm s))
    (fun _ => (0 : Fin 2)) = _
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  have hn : (0 : Fin 2) ≠ 1 := by decide
  simp only [hn, if_false, blend_zero, ContinuousMap.comp_apply]

theorem one_simplex (A : Transform E) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₁ ≫ cylinder A R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp (A.obj s) := by
  let x := (simplexEquiv p E).symm s
  let st := (SSet.ι₁ (X := singularSet E)).app (op ⦋p⦌) x
  change simplexEquiv p E ((cylinder A R R.continuous).app _ (st.1, st.2)) = _
  have fst : st.1 = x := SSet.ι₁_app_fst x
  have timeEq : (fun k : Fin (p+1) => st.2 k) = fun _ => (1 : Fin 2) :=
    funext (SSet.ι₁_app_snd_apply x)
  rw [cylinder_apply, fst, timeEq]
  change evaluate A R R.continuous (simplexEquiv p E ((simplexEquiv p E).symm s))
    (fun _ => (1 : Fin 2)) = _
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  change R (blend 1 (s t) (A.obj s t)) = R (A.obj s t)
  exact congrArg R (blend_one (s t) (A.obj s t))
end W863NaturalCylinder

-- W863RipsRealization
/- A finite flag complex of centers, with its barycentric carrier inside a
standard simplex. Its defining radius is strict at vertices; the carrier
is nevertheless closed because it is a finite union of closed faces. -/

namespace W863RipsRealization

open scoped BigOperators
open Set OMA.S_wp_hodge_conjecture W863PrismCoordinates

variable {ι : Type*} [Fintype ι]

abbrev Point (ι : Type*) [Fintype ι] := ↥(_root_.stdSimplex ℝ ι)

section Faces

variable {E : Type*} [PseudoMetricSpace E]

theorem positive_coordinate (t : Point ι) : ∃ i, 0 < t.val i := by
  by_contra! nonpos
  have zero : (∑ i, t.val i) = 0 :=
    Finset.sum_eq_zero fun i _ => (nonpos i).antisymm (t.property.1 i)
  rw [t.property.2] at zero
  exact one_ne_zero zero
end Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def barycenter (c : ι → E) (t : Point ι) : E := ∑ i, t.val i • c i

theorem continuous_barycenter (c : ι → E) : Continuous (barycenter c) := by
  unfold barycenter
  exact continuous_finsetSum (Finset.univ : Finset ι) fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

/-- Only positive coordinates constrain the centers. At least one coordinate
is positive, which makes the distance estimate strict. -/
theorem dist_barycenter_lt (c : ι → E) (t : Point ι) (x : E) {δ : ℝ}
    (near : ∀ i, 0 < t.val i → dist (c i) x < δ) :
    dist (barycenter c t) x < δ := by
  have diff : (∑ i, t.val i • (c i - x)) = barycenter c t - x := by
    simp only [barycenter, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      t.property.2, one_smul]
  have leterm (i : ι) : t.val i * dist (c i) x ≤ t.val i * δ := by
    by_cases hi : 0 < t.val i
    · exact mul_le_mul_of_nonneg_left (near i hi).le hi.le
    · rw [(le_of_not_gt hi).antisymm (t.property.1 i), zero_mul, zero_mul]
  obtain ⟨j, hj⟩ := positive_coordinate t
  calc
    dist (barycenter c t) x = ‖∑ i, t.val i • (c i - x)‖ := by rw [dist_eq_norm, diff]
    _ ≤ ∑ i, ‖t.val i • (c i - x)‖ := norm_sum_le _ _
    _ = ∑ i, t.val i * dist (c i) x := Finset.sum_congr rfl fun i _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.property.1 i), dist_eq_norm]
    _ < ∑ i, t.val i * δ := Finset.sum_lt_sum (fun i _ => leterm i)
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (near j hj) hj⟩
    _ = δ := by rw [← Finset.sum_mul, t.property.2, one_mul]
end W863RipsRealization

-- W863VertexRounding
/- Rounding the vertices of a sufficiently small simplex produces one of a
finite list of affine simplices. The selection of a center at a vertex may be
discontinuous; interpolation has continuous barycentric coefficients. -/

namespace W863VertexRounding

open OMA.S_wp_hodge_conjecture W863BernsteinNatural W863RipsRealization
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type}

noncomputable def affineSimplex {j : ℕ} (a : Fin (j+1) → E) : Simplex j E :=
  ⟨barycenter a, continuous_barycenter a⟩

theorem affine_map {p q : ℕ} (a : Fin (p+1) → E) (v : Fin (q+1) → Fin (p+1)) :
    (affineSimplex a).comp (vertexMap v) = affineSimplex (a ∘ v) := by
  classical
  apply ContinuousMap.ext
  intro x
  change (∑ i, ((_root_.stdSimplex.map v x).val i) • a i) = ∑ k, x.val k • a (v k)
  simp only [map_coord, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

noncomputable def labels {j : ℕ} (Q : E → ι) (s : Simplex j E) (i : Fin (j+1)) : ι :=
  Q (s (_root_.stdSimplex.vertex i))

omit [NormedSpace ℝ E] in
theorem labels_map {p q : ℕ} (Q : E → ι) (v : Fin (q+1) → Fin (p+1)) (s : Simplex p E) :
    labels Q (s.comp (vertexMap v)) = labels Q s ∘ v := by
  funext i
  change Q (s (_root_.stdSimplex.map v (_root_.stdSimplex.vertex i))) = Q (s (_root_.stdSimplex.vertex (v i)))
  rw [_root_.stdSimplex.map_vertex]

noncomputable def transform (c : ι → E) (Q : E → ι) : W863NaturalCylinder.Transform E where
  obj s := affineSimplex (c ∘ labels Q s)
  map_obj v s := by
    rw [affine_map, labels_map, Function.comp_assoc]

theorem close {j : ℕ} (c : ι → E) (Q : E → ι) {X : Set E} {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (s : Simplex j E) (inside : ∀ x, s x ∈ X)
    (small : ∀ x y, dist (s x) (s y) < δ / 2) (x : BarySimplex j) :
    dist ((transform c Q).obj s x) (s x) < δ := by
  change dist (barycenter (c ∘ labels Q s) x) (s x) < δ
  refine dist_barycenter_lt (c ∘ labels Q s) x (s x) ?_
  intro i _
  let v : BarySimplex j := _root_.stdSimplex.vertex i
  calc
    dist (c (Q (s v))) (s x) ≤ dist (c (Q (s v))) (s v) + dist (s v) (s x) := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add (near _ (inside v)) (small v x)
    _ = δ := add_halves _

variable [Fintype ι]

/-- The family is fixed in degree j and independent of the input chain. -/
noncomputable def templates (j : ℕ) (c : ι → E) (R : C(E,E)) : Finset (Simplex j E) := by
  classical
  exact (Finset.univ : Finset (Fin (j+1) → ι)).image (fun v => R.comp (affineSimplex (c ∘ v)))

theorem mem_templates {j : ℕ} (c : ι → E) (Q : E → ι) (R : C(E,E)) (s : Simplex j E) :
    R.comp ((transform c Q).obj s) ∈ templates j c R := by
  classical
  exact Finset.mem_image.mpr ⟨labels Q s, Finset.mem_univ _, rfl⟩
end W863VertexRounding

-- W863SupportClasses
/- Supported representatives for the chain model in the registered Hodge statement. -/

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Rational chains whose nonzero simplices have image in the specified set. -/
noncomputable def supportedChains (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ t, s t ∈ X}

theorem mem_supportedChains {j : ℕ} (X : Set E) (c : Chain j E) :
    c ∈ supportedChains j X ↔ ChainIn X c := by
  change ((↑c.support : Set (Simplex j E)) ⊆ {s | ∀ t, s t ∈ X}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

/-- The cycle submodule in each degree, including degree zero. -/
noncomputable def cycles (F : Type*) [TopologicalSpace F] :
    (j : ℕ) → Submodule ℚ (Chain j F)
  | 0 => ⊤
  | j + 1 => (boundary j (E := F)).ker

theorem mem_cycles {j : ℕ} (c : Chain j E) : c ∈ cycles E j ↔ IsCycle c := by
  cases j with
  | zero => exact ⟨fun _ => trivial, fun _ => Submodule.mem_top⟩
  | succ j => exact LinearMap.mem_ker
end W863SupportClasses

-- W863OrdinaryPrismSupport
/- Support and boundary of the simplicial prism on ordinary rational chains. -/

namespace W863PrismSupport

open OMA.S_wp_hodge_conjecture W863SingularSimplex W863PrismTransport
open W863SupportClasses
open CategoryTheory
open scoped BigOperators

section Linear
variable {E V : Type*} [TopologicalSpace E] [AddCommGroup V] [Module ℚ V]

theorem sum_on_support {j : ℕ} (L : Chain j E →ₗ[ℚ] V) (c : Chain j E) :
    L c = ∑ s ∈ c.support, L (Finsupp.single s (c s)) := by
  classical
  rw [← map_sum]
  exact congrArg L (Finsupp.sum_single c).symm

theorem agree_on_support {j : ℕ} (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (agree : ∀ s ∈ c.support, L (Finsupp.single s (c s)) = M (Finsupp.single s (c s))) :
    L c = M c := by
  rw [sum_on_support L c, sum_on_support M c]
  exact Finset.sum_congr rfl agree
end Linear

variable {E : Type} [TopologicalSpace E] {f g : singularSet E ⟶ singularSet E}

theorem prism_mem (H : SSet.Homotopy f g) {j : ℕ} (V : Submodule ℚ (Chain (j+1) E))
    (c : Chain j E)
    (h : ∀ s ∈ c.support, ∀ i : Fin (j+1), Finsupp.single (piece H i s) (c s) ∈ V) :
    prism H j c ∈ V := by
  classical
  rw [sum_on_support (prism H j) c]
  apply V.sum_mem
  intro s hs
  rw [prism_single]
  exact V.neg_mem (V.sum_mem fun i _ => V.toAddSubgroup.zsmul_mem (h s hs i) _)

theorem inside_prism (H : SSet.Homotopy f g) {j : ℕ} (X : Set E) (c : Chain j E)
    (inside : ∀ s ∈ c.support, ∀ i : Fin (j+1), ∀ t, piece H i s t ∈ X) :
    ChainIn X (prism H j c) := by
  apply (mem_supportedChains X _).mp
  exact prism_mem H _ c (fun s hs i => Finsupp.single_mem_supported ℚ _ (inside s hs i))

theorem boundary_on_cycle (H : SSet.Homotopy f g) {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (prism H j c) = endpoint f j c - endpoint g j c := by
  cases j with
  | zero => exact boundary_zero H c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_succ, hc, map_zero, sub_zero]
end W863PrismSupport

-- W863OrdinaryRounding
/- Vertex rounding and its explicit supported filling for ordinary rational chains. -/

namespace W863SmallRepresentatives

open CategoryTheory OMA.S_wp_hodge_conjecture
open W863SingularHomology W863PrismTransport W863PrismSupport W863PrismCoordinates
open W863NaturalCylinder W863VertexRounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {j : ℕ}

omit [NormedSpace ℝ E] in
theorem cycle_of_boundary_sub {c a : Chain j E} (hz : IsCycle c) (P : Chain (j+1) E)
    (hp : boundary j P = c - a) : IsCycle a := by
  have origin := (W863SupportClasses.mem_cycles c).mpr hz
  have boundary_mem := (W863SupportClasses.mem_cycles (boundary j P)).mpr (isCycle_boundary j P)
  apply (W863SupportClasses.mem_cycles a).mp
  have h := (W863SupportClasses.cycles E j).sub_mem origin boundary_mem
  have back : c - (c - a) = a := by abel
  rwa [hp, back] at h

noncomputable def rounded {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E)) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => R.comp ((transform c Q).obj s))

theorem rounded_single {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (s : Simplex j E) (v : ℚ) : rounded c Q R j (Finsupp.single s v) =
      Finsupp.single (R.comp ((transform c Q).obj s)) v := Finsupp.mapDomain_single

theorem rounded_preimage {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (a : Chain j E) (s : Simplex j E) (hs : s ∈ (rounded c Q R j a).support) :
    ∃ t ∈ a.support, R.comp ((transform c Q).obj t) = s := by
  classical
  exact Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := fun t : Simplex j E => R.comp ((transform c Q).obj t))
      (s := a) hs)

/-- The explicit vertex-rounded chain comes with a filling in X. Tracking
the rounded chain identifies the actual words surviving cancellation. -/
theorem rounded_filling {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (a : Chain j E) (hx : ChainIn X a) (hz : IsCycle a)
    (small : ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2) :
    ChainIn X (rounded c Q R j a) ∧ IsCycle (rounded c Q R j a) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = a - rounded c Q R j a := by
  classical
  let A := transform c Q
  let H := homotopy A R R.continuous
  let z := rounded c Q R j a
  have approximates (s : Simplex j E) (hs : s ∈ a.support) :
      ∀ x, dist (A.obj s x) (s x) < δ :=
    close c Q near s (hx s (Finsupp.mem_support_iff.mp hs)) (small s hs)
  have inside : ChainIn X z := by
    intro t ht x
    obtain ⟨s, hs, rfl⟩ := rounded_preimage c Q R a t (Finsupp.mem_support_iff.mpr ht)
    simpa only [ContinuousMap.comp_apply, blend_one] using tube (s x)
      (hx s (Finsupp.mem_support_iff.mp hs) x) (A.obj s x) (approximates s hs x) 1 ⟨zero_le_one, le_rfl⟩
  have zero_end : endpoint (SSet.ι₀ ≫ cylinder A R R.continuous) j a = a := by
    apply agree_on_support _ (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E) a
    intro s hs
    have he : R.comp s = s := ContinuousMap.ext fun x => fixed _ (hx s (Finsupp.mem_support_iff.mp hs) x)
    rw [endpoint_single, zero_simplex, he, LinearMap.id_apply]
  have one_end : endpoint (SSet.ι₁ ≫ cylinder A R R.continuous) j a = z := by
    apply agree_on_support _ (rounded c Q R j) a
    intro s _
    rw [endpoint_single, one_simplex, rounded_single]
  have boundary_eq : boundary j (prism H j a) = a - z :=
    (boundary_on_cycle H a hz).trans (congrArg₂ (fun u v : Chain j E => u-v) zero_end one_end)
  have in_prism : ChainIn X (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R R.continuous i s]
    exact stays_in R R.continuous tube s (A.obj s) (hx s (Finsupp.mem_support_iff.mp hs))
      (approximates s hs) (spatial i) (temporal i)
  have cy := cycle_of_boundary_sub hz _ boundary_eq
  exact ⟨inside, cy, prism H j a, in_prism, boundary_eq⟩
end W863SmallRepresentatives

-- W863SubdivisionMesh
/- Mesh loss for a simplex of barycenters of nested faces. All sets index
vertex positions; the vertex map itself need not be injective. -/

namespace W863SubdivisionMesh

open Set Metric
open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mean (v : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

theorem mean_mem_convex (v : ι → E) (S : Finset ι) (hS : S.Nonempty)
    {C : Set E} (hc : Convex ℝ C) (hv : ∀ i ∈ S, v i ∈ C) : mean v S ∈ C := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have total : 0 < ∑ _i ∈ S, (1 : ℝ) := by simpa using pos
  have mem : S.centerMass (fun _ => (1 : ℝ)) v ∈ C :=
    hc.centerMass_mem (fun _ _ => zero_le_one) total hv
  simpa [mean, Finset.centerMass] using mem

theorem card_smul_centered (v : ι → E) (S : Finset ι) (hS : S.Nonempty) (x : E) :
    (S.card : ℝ) • (mean v S - x) = ∑ i ∈ S, (v i - x) := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_sub, mean, smul_smul, mul_inv_cancel₀ pos.ne', one_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Exact size-dependent diameter bound. The centered sum on S cancels
identically, leaving at most one contribution of size D for each vertex of
T outside S. -/
theorem nested_ratio [DecidableEq ι] (v : ι → E) {S T : Finset ι}
    (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ}
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) / T.card * D := by
  have hT : T.Nonempty := hS.mono sub
  have pos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have centered : (∑ i ∈ S, (v i - mean v S)) = 0 := by
    rw [← card_smul_centered v S hS, sub_self, smul_zero]
  have keep : (∑ i ∈ T \ S, (v i - mean v S)) = ∑ i ∈ T, (v i - mean v S) := by
    have h : (∑ i ∈ T \ S, (v i - mean v S)) + (∑ i ∈ S, (v i - mean v S)) =
        ∑ i ∈ T, (v i - mean v S) := Finset.sum_sdiff sub
    simpa only [centered, add_zero] using h
  have near (i : ι) (hi : i ∈ T) : ‖v i - mean v S‖ ≤ D := by
    have inside : mean v S ∈ closedBall (v i) D :=
      mean_mem_convex v S hS (convex_closedBall _ _) fun j hj => diam j (sub hj) i hi
    rw [mem_closedBall, dist_comm, dist_eq_norm] at inside
    exact inside
  have bound : (T.card : ℝ) * dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) * D := calc
    _ = ‖(T.card : ℝ) • (mean v T - mean v S)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg pos.le, dist_eq_norm]
    _ = ‖∑ i ∈ T \ S, (v i - mean v S)‖ := by rw [card_smul_centered v T hT, keep]
    _ ≤ ∑ i ∈ T \ S, ‖v i - mean v S‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T \ S, D := Finset.sum_le_sum fun i hi => near i (Finset.mem_sdiff.mp hi).1
    _ = _ := by simp
  calc
    _ ≤ (((T \ S).card : ℝ) * D) / T.card :=
      (le_div_iff₀ pos).mpr (by simpa only [mul_comm (dist (mean v T) (mean v S))] using bound)
    _ = _ := by ring

/-- The standard mesh contraction m/(m+1); it also covers m=0 and S=T. -/
theorem nested [DecidableEq ι] (v : ι → E) {S T : Finset ι} (hS : S.Nonempty)
    (sub : S ⊆ T) {m : ℕ} (size : T.card ≤ m+1) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((m : ℝ) / (m+1)) * D := by
  have tp : (0 : ℝ) < T.card := by exact_mod_cast (hS.mono sub).card_pos
  have sn : 1 ≤ S.card := hS.card_pos
  have sp : (1 : ℝ) ≤ S.card := by exact_mod_cast sn
  have cap : (T.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast size
  have nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have below : (T.card : ℝ) ≤ (S.card : ℝ) * ((m : ℝ) + 1) :=
    cap.trans (le_mul_of_one_le_left nonneg sp)
  have count : ((T \ S).card : ℝ) + S.card = T.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have frac : ((T \ S).card : ℝ) / T.card ≤ (m : ℝ) / (m+1) := by
    apply (div_le_div_iff₀ tp (by positivity)).mpr
    rw [show ((T \ S).card : ℝ) = (T.card : ℝ) - S.card by linarith only [count]]
    nlinarith only [below]
  exact (nested_ratio v hS sub diam).trans (mul_le_mul_of_nonneg_right frac hD)

/-- Every pair of points in the convex hull inherits the vertex diameter bound. -/
theorem hull_diameter (v : ι → E) (S : Finset ι) {D : ℝ}
    (diam : ∀ i ∈ S, ∀ j ∈ S, dist (v i) (v j) ≤ D) {x y : E}
    (hx : x ∈ convexHull ℝ (v '' (S : Set ι))) (hy : y ∈ convexHull ℝ (v '' (S : Set ι))) :
    dist x y ≤ D := by
  have first (i : ι) (hi : i ∈ S) : y ∈ closedBall (v i) D := by
    apply convexHull_min _ (convex_closedBall _ _) hy
    rintro _ ⟨j, hj, rfl⟩
    exact diam j hj i hi
  apply convexHull_min (t := closedBall y D) _ (convex_closedBall _ _) hx
  rintro _ ⟨i, hi, rfl⟩
  simpa only [mem_closedBall, dist_comm (v i) y] using first i hi
end W863SubdivisionMesh

-- W863AffineWords
/- Affine words in the literal barycentric domains of registered singular
simplices. Both source and target reindexing of a word commute with evaluation. -/
namespace W863AffineWords

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j) :
    BarySimplex n := by
  let y := ∑ a, u.val a • (v a).val
  have at_i (i : Fin (n+1)) : y i = ∑ a, u.val a * (v a).val i := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [at_i]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (u.property.1 a) ((v a).property.1 i)
  · calc
      _ = ∑ i, ∑ a, u.val a * (v a).val i := Finset.sum_congr rfl fun i _ => at_i i
      _ = ∑ a, ∑ i, u.val a * (v a).val i := Finset.sum_comm
      _ = ∑ a, u.val a := Finset.sum_congr rfl fun a _ => by
        rw [← Finset.mul_sum, (v a).property.2, mul_one]
      _ = 1 := u.property.2

theorem mix_val_apply {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j)
    (i : Fin (n+1)) : (mix v u).val i = ∑ a, u.val a * (v a).val i := by
  change (∑ a, u.val a • (v a).val) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem continuous_mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : Continuous (mix v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun u : BarySimplex j => (mix v u).val i)
  simp only [mix_val_apply]
  exact continuous_finsetSum (Finset.univ : Finset (Fin (j+1))) fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

/-- Reindexing the source replaces the vertex list by its precomposition. -/
theorem mix_pre {j l n : ℕ} (v : Fin (l+1) → BarySimplex n)
    (f : Fin (j+1) → Fin (l+1)) (u : BarySimplex j) :
    mix v (_root_.stdSimplex.map f u) = mix (v ∘ f) u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply, mix_val_apply]
  change (∑ b, FunOnFinite.linearMap ℝ ℝ f u.val b * (v b).val i) =
    ∑ a, u.val a * (v (f a)).val i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), u.val a * (v (f a)).val i := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f _

theorem mix_vertices {j : ℕ} (u : BarySimplex j) :
    mix (fun i => _root_.stdSimplex.vertex (S := ℝ) i) u = u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ a, u.val a * (Pi.single a 1 : Fin (j+1) → ℝ) i) = u.val i
  simp [Pi.single_apply, mul_ite]

noncomputable def mean {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : BarySimplex n :=
  mix v _root_.stdSimplex.barycenter

variable {E : Type*} [TopologicalSpace E]

noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single
end W863AffineWords

-- W863SubdivisionCenters
/- Barycenters of indexed faces of a word in the barycentric domain.
Full-word centers are the literal affine-word averages used in realization. -/

namespace W863SubdivisionCenters

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def faceCenter {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) : BarySimplex p :=
  ⟨W863SubdivisionMesh.mean (fun i => (v i).val) S,
    W863SubdivisionMesh.mean_mem_convex _ S hS
      (convex_stdSimplex ℝ (Fin (p+1))) fun i _ => (v i).property⟩

/-- This spelling is definitionally the center used by the affine evaluation
map, including when a word repeats some vertices. -/
noncomputable def center {p : ℕ} (j : ℕ) (v : Fin (j+1) → BarySimplex p) : BarySimplex p :=
  W863AffineWords.mean v

theorem center_eq_full {j p : ℕ} (v : Fin (j+1) → BarySimplex p) :
    center j v = faceCenter v Finset.univ Finset.univ_nonempty := by
  apply Subtype.ext
  funext k
  change (W863AffineWords.mix v _root_.stdSimplex.barycenter).val k =
    (W863SubdivisionMesh.mean (fun i => (v i).val) Finset.univ) k
  rw [W863AffineWords.mix_val_apply]
  simp only [_root_.stdSimplex.barycenter_apply, W863SubdivisionMesh.mean, Finset.card_univ,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]

theorem faceCenter_singleton {j p : ℕ} (v : Fin (j+1) → BarySimplex p) (i : Fin (j+1)) :
    faceCenter v {i} (Finset.singleton_nonempty i) = v i := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun a => (v a).val) {i} = (v i).val
  simp [W863SubdivisionMesh.mean]

theorem faceCenter_image {a b p : ℕ} (v : Fin (b+1) → BarySimplex p)
    (f : Fin (a+1) ↪ Fin (b+1)) (S : Finset (Fin (a+1))) (hS : S.Nonempty) :
    faceCenter (fun i => v (f i)) S hS = faceCenter v (S.image f) (hS.image f) := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun i => (v (f i)).val) S =
    W863SubdivisionMesh.mean (fun i => (v i).val) (S.image f)
  simp only [W863SubdivisionMesh.mean, Finset.card_image_of_injective _ f.injective,
    Finset.sum_image (fun _ _ _ _ h => f.injective h)]

theorem nested_distance {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    {S T : Finset (Fin (j+1))} (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ a ∈ T, ∀ b ∈ T, dist (v a) (v b) ≤ D) :
    dist (faceCenter v T (hS.mono sub)) (faceCenter v S hS) ≤ (j : ℝ) / (j+1) * D := by
  exact W863SubdivisionMesh.nested (fun i => (v i).val) hS sub
    (by simpa using Finset.card_le_univ T) hD diam
end W863SubdivisionCenters

-- W863SubdivisionFlags
/- An affine word in the barycentric subdivision consists of centers of a flag
of nonempty faces of the original indexed word. The flag may be constructed
one coning step at a time. -/

namespace W863SubdivisionFlags

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters
open Filter Set
open scoped Topology

/-- Comparability by inclusion suffices; no independent ordering convention for
the prism or alternating boundary is imposed. -/
def Flag {j p : ℕ} (v w : Fin (j+1) → BarySimplex p) : Prop :=
  ∃ (F : Fin (j+1) → Finset (Fin (j+1))) (hn : ∀ i, (F i).Nonempty),
    (∀ i k, F i ⊆ F k ∨ F k ⊆ F i) ∧ ∀ i, w i = faceCenter v (F i) (hn i)

theorem zero {p : ℕ} (v : Fin 1 → BarySimplex p) : Flag v v := by
  refine ⟨fun i => {i}, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
  · intro i k
    obtain rfl : i = k := Fin.ext (by
      have hi := i.isLt
      have hk := k.isLt
      omega)
    exact Or.inl (fun _ h => h)
  · intro i
    exact (faceCenter_singleton v i).symm

/-- Deleting position i embeds every face of the child as an indexed face of
the parent. The last vertex added by coning is the center of all positions. -/
theorem cons {j p : ℕ} (v : Fin (j+2) → BarySimplex p) (i : Fin (j+2))
    (w : Fin (j+1) → BarySimplex p) (flag : Flag (fun k => v (i.succAbove k)) w) :
    Flag v (Fin.cons (center (j+1) v) w) := by
  obtain ⟨F, hn, cmp, eqn⟩ := flag
  let e : Fin (j+1) ↪ Fin (j+2) := ⟨i.succAbove, fun _ _ h => Fin.succAbove_right_inj.mp h⟩
  let G : Fin (j+2) → Finset (Fin (j+2)) := Fin.cons Finset.univ (fun a => (F a).image e)
  have ng (k : Fin (j+2)) : (G k).Nonempty :=
    Fin.cases Finset.univ_nonempty (fun a => (hn a).image e) k
  refine ⟨G, ng, ?_, ?_⟩
  · intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · exact Or.inr (Finset.subset_univ _)
    · refine Fin.cases ?_ (fun b' => ?_) b
      · exact Or.inl (Finset.subset_univ _)
      · change (F a').image e ⊆ (F b').image e ∨ (F b').image e ⊆ (F a').image e
        exact (cmp a' b').imp (fun h => Finset.image_mono e h) (fun h => Finset.image_mono e h)
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact center_eq_full v
    · exact (eqn b).trans (faceCenter_image v e _ (hn b))

theorem mesh {j p : ℕ} {v w : Fin (j+1) → BarySimplex p} (flag : Flag v w)
    {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b, dist (v a) (v b) ≤ D) :
    ∀ a b, dist (w a) (w b) ≤ ((j : ℝ) / (j+1)) * D := by
  obtain ⟨F, hn, comparable, eqn⟩ := flag
  intro a b
  rw [eqn a, eqn b]
  rcases comparable a b with ab | ba
  · rw [dist_comm]
    exact nested_distance v (hn a) ab hD (fun i _ k _ => diam i k)
  · exact nested_distance v (hn b) ba hD (fun i _ k _ => diam i k)

/-- The common quantitative bound goes to zero at every fixed dimension,
including the zero-dimensional case. -/
theorem eventually_small (j : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ((j : ℝ) / (j+1))^N * D < ε := by
  have nonneg : (0 : ℝ) ≤ (j : ℝ) / (j+1) := by positivity
  have below : (j : ℝ) / (j+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have tend : Tendsto (fun N : ℕ => ((j : ℝ) / (j+1))^N * D) atTop (𝓝 ((0 : ℝ)*D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg below).mul tendsto_const_nhds
  rw [zero_mul] at tend
  exact Filter.eventually_atTop.mp (tend.eventually (Iio_mem_nhds hε))
end W863SubdivisionFlags

-- W863WordSubdivision
/- Rational chains on ordered lists of vertices, with deletion boundary and prefix cone. -/

namespace W863WordSubdivision

open CategoryTheory Simplicial
open scoped BigOperators

abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

/-- Pulling a word back along a simplex-category arrow includes all faces and degeneracies. -/
noncomputable def wordObject (V : Type*) : SimplicialObject (ModuleCat ℚ) where
  obj q := ModuleCat.of ℚ (Words q.unop.len V)
  map θ := ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ (fun v => v ∘ θ.unop.toOrderHom))
  map_id q := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    exact Finsupp.mapDomain_single
  map_comp θ φ := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    change Finsupp.mapDomain _ (Finsupp.single v a) =
      Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single v a))
    simp only [Finsupp.mapDomain_single]
    exact congrArg (fun w : Word _ V => Finsupp.single w a) (funext fun _ => rfl)

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j).hom

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j + 2) V) :
    boundary j (boundary (j + 1) c) = 0 :=
  ConcreteCategory.congr_hom
    (AlgebraicTopology.AlternatingFaceMapComplex.d_squared (wordObject V) j) c

private theorem delta_single {V : Type*} {j : ℕ} (i : Fin (j + 2)) (v : Word (j + 1) V)
    (a : ℚ) : ((wordObject V).δ i).hom (Finsupp.single v a) = Finsupp.single (drop v i) a :=
  Finsupp.mapDomain_single

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  let ev : ((wordObject V) _⦋j + 1⦌ ⟶ (wordObject V) _⦋j⦌) →+ Words j V :=
    { toFun := fun g => g.hom (Finsupp.single v a)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun c : Words j V => (-1 : ℤ) ^ i.val • c) (delta_single i v a)

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c
end W863WordSubdivision

-- W863SubdivisionOperator
/- Subdivide a positive-dimensional word by coning its subdivided oriented boundary
at its center. Centers need no symmetry for the boundary identity. Vertex maps
that carry the chosen centers to centers commute with the resulting operator. -/

namespace W863WordSubdivision

open scoped BigOperators

abbrev Centers (V : Type*) := (j : ℕ) → Word j V → V

noncomputable def subdivide {V : Type*} (center : Centers V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words j V
  | 0 => LinearMap.id
  | j + 1 => Finsupp.linearCombination ℚ (fun v : Word (j + 1) V =>
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))))

theorem subdivide_zero {V : Type*} (center : Centers V) (c : Words 0 V) :
    subdivide center 0 c = c := rfl

theorem subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j + 1) V) :
    subdivide center (j + 1) (Finsupp.single v 1) =
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))) := by
  rw [subdivide, Finsupp.linearCombination_single, one_smul]

theorem boundary_subdivide {V : Type*} (center : Centers V) (j : ℕ) (c : Words (j + 1) V) :
    boundary j (subdivide center (j + 1) c) = subdivide center j (boundary j c) := by
  induction j with
  | zero =>
    have h : (boundary 0).comp (subdivide center 1) = (subdivide center 0).comp (boundary 0) := by
      apply ext_single_one
      intro v
      change boundary 0 (subdivide center 1 (Finsupp.single v 1)) =
        subdivide center 0 (boundary 0 (Finsupp.single v 1))
      rw [subdivide_single_succ]
      simp only [subdivide_zero, boundary_cone_zero, augmentation_boundary, Finsupp.single_zero,
        sub_zero]
    exact DFunLike.congr_fun h c
  | succ j ih =>
    have h : (boundary (j+1)).comp (subdivide center (j+2)) =
        (subdivide center (j+1)).comp (boundary (j+1)) := by
      apply ext_single_one
      intro v
      change boundary (j+1) (subdivide center (j+2) (Finsupp.single v 1)) =
        subdivide center (j+1) (boundary (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, boundary_cone, ih, boundary_boundary, map_zero, map_zero,
        sub_zero]
    exact DFunLike.congr_fun h c

theorem map_subdivide {V W : Type*} (f : V → W) (centerV : Centers V) (centerW : Centers W)
    (hcenter : ∀ j (v : Word j V), f (centerV j v) = centerW j (f ∘ v))
    (j : ℕ) (c : Words j V) :
    mapVertices f j (subdivide centerV j c) = subdivide centerW j (mapVertices f j c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (mapVertices f (j+1)).comp (subdivide centerV (j+1)) =
        (subdivide centerW (j+1)).comp (mapVertices f (j+1)) := by
      apply ext_single_one
      intro v
      change mapVertices f (j+1) (subdivide centerV (j+1) (Finsupp.single v 1)) =
        subdivide centerW (j+1) (mapVertices f (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, map_cone, ih, map_boundary]
      simp only [mapVertices_single, subdivide_single_succ, hcenter]
    exact DFunLike.congr_fun h c

private theorem cone_support {V : Type*} (a : V) {j : ℕ} (c : Words j V) (t : Word (j+1) V)
    (ht : t ∈ (cone a j c).support) : ∃ w ∈ c.support, t = prepend a w := by
  classical
  let f : Word j V ↪ Word (j+1) V := ⟨prepend a, fun v w eq => by
    simpa only [drop_zero] using congrArg (fun s => drop s 0) eq⟩
  change t ∈ (Finsupp.mapDomain f c).support at ht
  rw [Finsupp.support_mapDomain_embedding] at ht
  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp ht
  exact ⟨w, hw, heq.symm⟩

/-- Every surviving top word is the full-word center followed by a word from
one of the subdivided facets. Cancellations can only remove possibilities. -/
theorem mem_subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j+1) V) (t : Word (j+1) V)
    (ht : t ∈ (subdivide center (j+1) (Finsupp.single v 1)).support) :
    ∃ i : Fin (j+2), ∃ w ∈ (subdivide center j (Finsupp.single (drop v i) 1)).support,
      t = prepend (center (j+1) v) w := by
  classical
  rw [subdivide_single_succ] at ht
  obtain ⟨w, hw, rfl⟩ := cone_support _ _ _ ht
  rw [boundary_single, map_sum] at hw
  obtain ⟨i, _, hi⟩ := Finsupp.mem_support_finsetSum w hw
  refine ⟨i, w, ?_, rfl⟩
  rw [map_zsmul, Finsupp.mem_support_iff] at hi
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact hi (by rw [Finsupp.smul_apply, hz, smul_zero])
end W863WordSubdivision

-- W863WordMesh
/- Certified mesh of the surviving words of the signed, iterated subdivision
operator. Support is read after rational coefficients of identical words have
been combined. -/

namespace W863WordMesh

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters W863SubdivisionFlags
open W863WordSubdivision
open scoped Function BigOperators

theorem surviving_flag {p j : ℕ} (v w : Word j (BarySimplex p))
    (hw : w ∈ (subdivide center j (Finsupp.single v 1)).support) : Flag v w := by
  classical
  induction j with
  | zero =>
    have e : w = v := by simpa [subdivide_zero] using hw
    subst w
    exact W863SubdivisionFlags.zero v
  | succ k ih =>
    obtain ⟨i, u, hu, rfl⟩ := mem_subdivide_single_succ center v w hw
    exact W863SubdivisionFlags.cons v i u (ih (drop v i) u hu)

def Diameter {p j : ℕ} (D : ℝ) (w : Word j (BarySimplex p)) : Prop :=
  ∀ a b, dist (w a) (w b) ≤ D

noncomputable def bounded (j p : ℕ) (D : ℝ) : Submodule ℚ (Words j (BarySimplex p)) :=
  Finsupp.supported ℚ ℚ {w | Diameter D w}

theorem mem_bounded {j p : ℕ} (D : ℝ) (c : Words j (BarySimplex p)) :
    c ∈ bounded j p D ↔ ∀ w ∈ c.support, Diameter D w := by
  change ((↑c.support : Set (Word j (BarySimplex p))) ⊆ {w | Diameter D w}) ↔ _
  exact ⟨fun h _ hw => h hw, fun h w hw => h w hw⟩

theorem one_step {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) :
    bounded j p D ≤ (bounded j p (((j : ℝ) / (j+1)) * D)).comap (subdivide center j) := by
  classical
  rw [bounded, Finsupp.supported_eq_span_single ℚ _, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  change subdivide center j (Finsupp.single v 1) ∈ bounded j p _
  apply (mem_bounded _ _).mpr
  intro w hw
  exact W863SubdivisionFlags.mesh (surviving_flag v w hw) hD hv

theorem iterated {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) (c : Words j (BarySimplex p))
    (hc : c ∈ bounded j p D) (N : ℕ) :
    ((subdivide center j)^[N]) c ∈ bounded j p (((j : ℝ) / (j+1))^N * D) := by
  induction N with
  | zero => simpa using hc
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact one_step _ (mul_nonneg (pow_nonneg (by positivity) _) hD) ih

theorem mix_mem_hull {p j : ℕ} (w : Word j (BarySimplex p)) (u : BarySimplex j) :
    (W863AffineWords.mix w u).val ∈
      convexHull ℝ ((fun i => (w i).val) '' ((Finset.univ : Finset (Fin (j+1))) : Set _)) := by
  change (∑ i, u.val i • (w i).val) ∈ _
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => u.property.1 i) u.property.2
    (fun i _ => subset_convexHull ℝ _ ⟨i, Finset.mem_univ _, rfl⟩)

theorem mix_diameter {p j : ℕ} (w : Word j (BarySimplex p)) {D : ℝ} (hw : Diameter D w)
    (u v : BarySimplex j) : dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) ≤ D :=
  W863SubdivisionMesh.hull_diameter (fun i => (w i).val) Finset.univ
    (fun a _ b _ => hw a b) (mix_mem_hull w u) (mix_mem_hull w v)

/-- The degree j is fixed and there is a single depth after which all outputs,
including the entire affine image of each surviving word, are small. -/
theorem eventually_small {j p : ℕ} (c : Words j (BarySimplex p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ w ∈ (((subdivide center j)^[N]) c).support,
      ∀ u v : BarySimplex j, dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) < ε := by
  let D := Metric.diam (Set.univ : Set (BarySimplex p))
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hc : c ∈ bounded j p D := (mem_bounded D c).mpr fun w _ a b =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ (w a)) (Set.mem_univ (w b))
  obtain ⟨K, hK⟩ := W863SubdivisionFlags.eventually_small j D hε
  refine ⟨K, fun N hN w hw u v => ?_⟩
  exact (mix_diameter w ((mem_bounded _ _).mp (iterated D hD c hc N) w hw) u v).trans_lt (hK N hN)
end W863WordMesh

-- W863WordRealization
/- Evaluation on a singular simplex transports both the alternating
boundary and any operation natural under affine evaluation of vertex lists. -/
namespace W863WordRealization

open OMA.S_wp_hodge_conjecture W863AffineWords
open W863WordSubdivision hiding boundary
open scoped BigOperators

theorem mix_assoc {a b p : ℕ} (v : Word b (BarySimplex p)) (w : Word a (BarySimplex b))
    (u : BarySimplex a) : mix v (mix w u) = mix (mix v ∘ w) u := by
  apply Subtype.ext
  funext i
  simp only [mix_val_apply, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ q, ∑ r, u.val r * (w r).val q * (v q).val i := rfl
    _ = ∑ r, ∑ q, u.val r * (w r).val q * (v q).val i := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem mix_vertex {j n : ℕ} (v : Word j (BarySimplex n)) (a : Fin (j+1)) :
    mix v (_root_.stdSimplex.vertex (S := ℝ) a) = v a := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ b, (Pi.single a 1 : Fin (j+1) → ℝ) b * (v b).val i) = (v a).val i
  simp [Pi.single_apply, ite_mul]

noncomputable def original (j : ℕ) : Words j (BarySimplex j) :=
  Finsupp.single (fun i => _root_.stdSimplex.vertex (S := ℝ) i) 1

theorem map_original {j n : ℕ} (v : Word j (BarySimplex n)) :
    mapVertices (mix v) j (original j) = Finsupp.single v 1 := by
  unfold original
  rw [mapVertices_single]
  exact congrArg (fun w : Word j (BarySimplex n) => Finsupp.single w (1 : ℚ))
    (funext (mix_vertex v))

variable {E : Type*} [TopologicalSpace E]

theorem realize_original {j : ℕ} (s : Simplex j E) :
    realize s j (original j) = Finsupp.single s 1 := by
  unfold original
  rw [realize_single]
  exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
    (ContinuousMap.ext fun u => congrArg s (mix_vertices u))

theorem realize_under {j n p : ℕ} (s : Simplex p E) (v : Word n (BarySimplex p))
    (c : Words j (BarySimplex n)) :
    realize (evaluate s v) j c = realize s j (mapVertices (mix v) j c) := by
  have h : realize (evaluate s v) j = (realize s j).comp (mapVertices (mix v) j) := by
    apply ext_single_one
    intro w
    rw [LinearMap.comp_apply, mapVertices_single, realize_single, realize_single]
    exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
      (ContinuousMap.ext fun u => congrArg s (mix_assoc v w u))
  exact DFunLike.congr_fun h c

private theorem boundary_unit {j : ℕ} (s : Simplex (j+1) E) :
    boundary j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

theorem realize_boundary {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words (j+1) (BarySimplex n)) :
    boundary j (realize s (j+1) c) = realize s j (W863WordSubdivision.boundary j c) := by
  have h : (boundary j).comp (realize s (j+1)) =
      (realize s j).comp (W863WordSubdivision.boundary j) := by
    apply ext_single_one
    intro v
    change boundary j (realize s (j+1) (Finsupp.single v 1)) =
      realize s j (W863WordSubdivision.boundary j (Finsupp.single v 1))
    rw [realize_single, boundary_unit, boundary_single, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, realize_single, evaluate_face, W863WordSubdivision.drop]
  exact DFunLike.congr_fun h c

/-- Use the same chain in the model simplex on every singular generator. -/
noncomputable def lift (j l : ℕ) (T : Words l (BarySimplex j)) : Chain j E →ₗ[ℚ] Chain l E :=
  Finsupp.linearCombination ℚ fun s => realize s l T

theorem lift_single (j l : ℕ) (T : Words l (BarySimplex j)) (s : Simplex j E) (q : ℚ) :
    lift j l T (Finsupp.single s q) = q • realize s l T := by
  unfold lift
  rw [Finsupp.linearCombination_single]

theorem lift_realize {j l n : ℕ} (F : (p : ℕ) → Words j (BarySimplex p) →ₗ[ℚ] Words l (BarySimplex p))
    (natural : ∀ (p : ℕ) (v : Word j (BarySimplex p)) (w : Words j (BarySimplex j)),
      mapVertices (mix v) l (F j w) = F p (mapVertices (mix v) j w))
    (s : Simplex n E) (c : Words j (BarySimplex n)) :
    lift j l (F j (original j)) (realize s j c) = realize s l (F n c) := by
  have h : (lift j l (F j (original j))).comp (realize s j) = (realize s l).comp (F n) := by
    apply ext_single_one
    intro v
    simp only [LinearMap.comp_apply, realize_single, lift_single, one_smul]
    rw [realize_under, natural, map_original]
  exact DFunLike.congr_fun h c

/-- Every nonzero output simplex maps into the image of a single nonzero input
simplex. This remains true even when multiple words have the same realization. -/
theorem lift_ranges (j l : ℕ) (T : Words l (BarySimplex j)) (c : Chain j E)
    (t : Simplex l E) (ht : lift j l T c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s := by
  classical
  let S := {t : Simplex l E | ∃ s ∈ c.support, Set.range t ⊆ Set.range s}
  let V := Finsupp.supported ℚ ℚ S
  have good (s : Simplex j E) (hs : s ∈ c.support) : realize s l T ∈ V := by
    change ↑(realize s l T).support ⊆ S
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := evaluate s) (s := T) hz)
    exact ⟨s, hs, by rintro _ ⟨u, rfl⟩; exact ⟨mix v u, rfl⟩⟩
  have total : lift j l T c ∈ V := by
    change (∑ s ∈ c.support, c s • realize s l T) ∈ V
    exact V.sum_mem fun s hs => V.smul_mem _ (good s hs)
  have hsub : ↑(lift j l T c).support ⊆ S := total
  exact hsub (Finsupp.mem_support_iff.mpr ht)
end W863WordRealization

-- W863WordHomotopy
/- A natural chain homotopy from subdivision to the identity on vertex
words. Cone each generator's discrepancy to its first vertex after removing
the correction already constructed on the boundary. -/

namespace W863WordHomotopy

open W863WordSubdivision

variable {V W : Type*}

noncomputable def homotopy (center : (j : ℕ) → Word j V → V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) V
  | 0 => 0
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (v 0) (j+1)
        (Finsupp.single v 1 - subdivide center (j+1) (Finsupp.single v 1) -
          homotopy center j (boundary j (Finsupp.single v 1)))

private noncomputable def residual (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    Words (j+1) V →ₗ[ℚ] Words (j+1) V :=
  (LinearMap.id - subdivide center (j+1)) - (homotopy center j).comp (boundary j)

private theorem residual_apply (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    residual center j c = c - subdivide center (j+1) c - homotopy center j (boundary j c) := rfl

private theorem homotopy_unit (center : (j : ℕ) → Word j V → V) (j : ℕ) (v : Word (j+1) V) :
    homotopy center (j+1) (Finsupp.single v 1) =
      cone (v 0) (j+1) (residual center j (Finsupp.single v 1)) := by
  rw [residual_apply]
  change Finsupp.linearCombination ℚ _ (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private theorem step (center : (j : ℕ) → Word j V → V) (j : ℕ)
    (closed : ∀ c, boundary j (residual center j c) = 0) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  apply ext_single_one
  intro v
  rw [LinearMap.comp_apply, homotopy_unit, boundary_cone, closed, map_zero, sub_zero]

private theorem identityMaps (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  induction j with
  | zero =>
    apply step
    intro c
    rw [residual_apply, map_sub, map_sub, boundary_subdivide]
    simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]
  | succ j ih =>
    apply step
    intro c
    have prev := DFunLike.congr_fun ih (boundary (j+1) c)
    change boundary (j+1) (homotopy center (j+1) (boundary (j+1) c)) = _ at prev
    rw [residual_apply, map_sub, map_sub, boundary_subdivide, prev, residual_apply,
      boundary_boundary, map_zero, sub_zero, sub_self]

theorem boundary_homotopy_zero (center : (j : ℕ) → Word j V → V) (c : Words 0 V) :
    boundary 0 (homotopy center 0 c) = c - subdivide center 0 c := by
  simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]

theorem boundary_homotopy_succ (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (homotopy center (j+1) c) =
      c - subdivide center (j+1) c - homotopy center j (boundary j c) :=
  DFunLike.congr_fun (identityMaps center j) c

theorem map_homotopy (f : V → W) (vCenter : (j : ℕ) → Word j V → V)
    (wCenter : (j : ℕ) → Word j W → W)
    (centers : ∀ j v, f (vCenter j v) = wCenter j (f ∘ v)) (j : ℕ) (c : Words j V) :
    mapVertices f (j+1) (homotopy vCenter j c) = homotopy wCenter j (mapVertices f j c) := by
  have natural (j : ℕ) : (mapVertices f (j+1)).comp (homotopy vCenter j) =
      (homotopy wCenter j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, homotopy, LinearMap.zero_apply, map_zero]
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply, mapVertices_single, homotopy_unit, map_cone,
        residual_apply, map_sub, map_subdivide f vCenter wCenter centers]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices f (j+1) (homotopy vCenter j _) = homotopy wCenter j _ at prev
      rw [prev, map_boundary, mapVertices_single]
      simp only [Function.comp_apply]
  exact DFunLike.congr_fun (natural j) c
end W863WordHomotopy

-- W863RegisteredSubdivision
/- Signed barycentric subdivision and its support-preserving chain
homotopy on the literal rational singular chains of the registered problem. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization W863SubdivisionCenters
open W863WordSubdivision hiding boundary
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

noncomputable def subdivision (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  lift j j (subdivide center j (original j))

noncomputable def correction (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  lift j (j+1) (W863WordHomotopy.homotopy center j (original j))

private theorem affine_center {a b p : ℕ} (v : Word b (BarySimplex p))
    (w : Word a (BarySimplex b)) : mix v (center a w) = center a (mix v ∘ w) :=
  mix_assoc v w _root_.stdSimplex.barycenter

theorem subdivision_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    subdivision j (realize s j c) = realize s j (subdivide center j c) :=
  lift_realize (fun p => subdivide (center (p := p)) j)
    (fun _ v w => map_subdivide (mix v) _ _ (fun _ u => affine_center v u) j w) s c

theorem correction_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    correction j (realize s j c) = realize s (j+1) (W863WordHomotopy.homotopy center j c) :=
  lift_realize (fun p => W863WordHomotopy.homotopy (center (p := p)) j)
    (fun _ v w => W863WordHomotopy.map_homotopy (mix v) _ _ (fun _ u => affine_center v u) j w) s c

private theorem ext_chain {j : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Chain j E →ₗ[ℚ] M) (he : ∀ s, f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro s q
  have split : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, he]

theorem boundary_subdivision (j : ℕ) (c : Chain (j+1) E) :
    boundary j (subdivision (j+1) c) = subdivision j (boundary j c) := by
  have h : (boundary j).comp (subdivision (E := E) (j+1)) = (subdivision j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary j (subdivision (j+1) (Finsupp.single s 1)) =
      subdivision j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [subdivision_realize, realize_boundary, boundary_subdivide]
  exact DFunLike.congr_fun h c

theorem boundary_correction_zero (c : Chain 0 E) :
    boundary 0 (correction 0 c) = c - subdivision 0 c := by
  have h : (boundary 0).comp (correction (E := E) 0) = LinearMap.id - subdivision 0 := by
    apply ext_chain
    intro s
    change boundary 0 (correction 0 (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision 0 (Finsupp.single s 1)
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_zero, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_succ (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (correction (j+1) c) =
      c - subdivision (j+1) c - correction j (boundary j c) := by
  have h : (boundary (j+1)).comp (correction (E := E) (j+1)) =
      (LinearMap.id - subdivision (j+1)) - (correction j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary (j+1) (correction (j+1) (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision (j+1) (Finsupp.single s 1) -
        correction j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_succ, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (correction j c) = c - subdivision j c := by
  cases j with
  | zero => exact boundary_correction_zero c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_correction_succ, hc, map_zero, sub_zero]

theorem subdivision_ranges {j : ℕ} (c : Chain j E) (t : Simplex j E) (ht : subdivision j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j j _ c t ht

theorem correction_ranges {j : ℕ} (c : Chain j E) (t : Simplex (j+1) E) (ht : correction j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j (j+1) _ c t ht

theorem iterate_realize {n : ℕ} (s : Simplex n E) (j N : ℕ) (c : Words j (BarySimplex n)) :
    ((subdivision j)^[N]) (realize s j c) = realize s j (((subdivide center j)^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, subdivision_realize, Function.iterate_succ_apply']

theorem iterate_single {j : ℕ} (s : Simplex j E) (N : ℕ) :
    ((subdivision j)^[N]) (Finsupp.single s 1) =
      realize s j (((subdivide center j)^[N]) (original j)) := by
  rw [← realize_original s, iterate_realize]

private theorem iterate_decomp {j : ℕ} (N : ℕ) (c : Chain j E) :
    ((subdivision j)^[N]) c =
      ∑ s ∈ c.support, c s • ((subdivision j)^[N]) (Finsupp.single s 1) := by
  classical
  induction N with
  | zero =>
    change c = ∑ s ∈ c.support, c s • Finsupp.single s 1
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single c).symm
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, Function.iterate_succ_apply']

/-- The same iterate works on a finite chain and on each of its generators.
Any output with nonzero coefficient survives on at least one original generator. -/
theorem iterate_preimage {j : ℕ} (c : Chain j E) (N : ℕ) (t : Simplex j E)
    (ht : ((subdivision j)^[N]) c t ≠ 0) :
    ∃ s ∈ c.support, t ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support := by
  classical
  let A := {u : Simplex j E | ∃ s ∈ c.support,
    u ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support}
  let V := Finsupp.supported ℚ ℚ A
  have total : ((subdivision j)^[N]) c ∈ V := by
    rw [iterate_decomp N c]
    exact V.sum_mem fun s hs => V.smul_mem _ (show ((subdivision j)^[N]) (Finsupp.single s 1) ∈ V from
      fun _ hu => ⟨s, hs, hu⟩)
  have contained : ↑(((subdivision j)^[N]) c).support ⊆ A := total
  exact contained (Finsupp.mem_support_iff.mpr ht)
end W863RegisteredSubdivision

-- W863SmallChains
/- Lebesgue subdivision in the literal registered rational singular chains.
For an open family it is enough that its union covers the input chain's
actual simplices. A single depth works for every term and every later depth. -/

namespace W863SmallChains

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization
open W863SubdivisionCenters W863RegisteredSubdivision
open scoped Function
open Set

variable {E I : Type*} [TopologicalSpace E]

noncomputable def small (j : ℕ) (U : I → Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}

theorem mem_small {j : ℕ} (U : I → Set E) (c : Chain j E) :
    c ∈ small j U ↔ ∀ s ∈ c.support, ∃ i, ∀ x, s x ∈ U i := by
  change ((↑c.support : Set _) ⊆ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}) ↔ _
  exact ⟨fun h _ hs => h hs, fun h s hs => h s hs⟩

theorem eventually_single {j : ℕ} (s : Simplex j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) (Finsupp.single s (1:ℚ)) ∈ small j U := by
  classical
  have covered : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ i, s ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (opened i).preimage s.continuous) covered
  obtain ⟨K, mesh⟩ := W863WordMesh.eventually_small (original j) hδ
  refine ⟨K, fun N hN => ?_⟩
  rw [iterate_single]
  apply (mem_small U _).mpr
  intro t ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := evaluate s) (s := ((W863WordSubdivision.subdivide center j)^[N]) (original j)) ht)
  let z : BarySimplex j := _root_.stdSimplex.barycenter
  obtain ⟨i, hi⟩ := ball (mix w z) (Set.mem_univ _)
  exact ⟨i, fun x => hi (mesh N hN w hw x z)⟩

/-- Finite support permits one depth, even with duplicate or cancelling
simplices. No global Lebesgue number on the target space is necessary. -/
theorem eventually_subordinate {j : ℕ} (c : Chain j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) c ∈ small j U := by
  classical
  have good (s : ↥c.support) := eventually_single s.val U opened (cover s.val s.property)
  let threshold (s : ↥c.support) := Classical.choose (good s)
  refine ⟨Finset.univ.sup threshold, fun N hN => ?_⟩
  apply (mem_small U _).mpr
  intro w hw
  obtain ⟨s, hs, sw⟩ := iterate_preimage c N w (Finsupp.mem_support_iff.mp hw)
  let t : ↥c.support := ⟨s, hs⟩
  have low : threshold t ≤ Finset.univ.sup threshold := Finset.le_sup (Finset.mem_univ t)
  exact (mem_small U _).mp (Classical.choose_spec (good t) N (low.trans hN)) w sw

/-- The diameter bound is strict and is uniform over all simplices that
survive at every depth beyond the selected input-chain threshold. -/
theorem eventually_diameter {A : Type*} [PseudoMetricSpace A] {j : ℕ} (c : Chain j A)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ s ∈ (((subdivision j)^[N]) c).support,
      ∀ x y, dist (s x) (s y) < r := by
  let U : A → Set A := fun a => Metric.ball a (r/2)
  have cov (s : Simplex j A) (_ : s ∈ c.support) (x : BarySimplex j) : ∃ a, s x ∈ U a :=
    ⟨s x, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨K, hK⟩ := eventually_subordinate c U (fun _ => Metric.isOpen_ball) cov
  refine ⟨K, fun N hN s hs x y => ?_⟩
  obtain ⟨a, ha⟩ := (mem_small U _).mp (hK N hN) s hs
  have hx : dist (s x) a < r/2 := ha x
  have hy : dist (s y) a < r/2 := ha y
  calc
    _ ≤ dist (s x) a + dist a (s y) := dist_triangle _ _ _
    _ < r/2 + r/2 := add_lt_add hx (by rwa [dist_comm])
    _ = r := add_halves r
end W863SmallChains

-- W863SubdivisionInvariance
/- Every finite subdivision iterate of a supported cycle is homologous to
that cycle through a chain in the same subset. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

private theorem inside_of_ranges {j l : ℕ} {X : Set E} {c : Chain j E} {a : Chain l E}
    (inside : ChainIn X c)
    (ranges : ∀ t, a t ≠ 0 → ∃ s ∈ c.support, Set.range t ⊆ Set.range s) : ChainIn X a := by
  intro t ht u
  obtain ⟨s, hs, sub⟩ := ranges t ht
  obtain ⟨v, he⟩ := sub (Set.mem_range_self u)
  rw [← he]
  exact inside s (Finsupp.mem_support_iff.mp hs) v

theorem iterate_inside {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact inside_of_ranges ih (subdivision_ranges _)

theorem correction_inside {j : ℕ} {X : Set E} (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (correction j c) := inside_of_ranges hx (correction_ranges c)

private theorem subdivision_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    IsCycle (subdivision j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j (subdivision (j+1) c) = 0
    rw [boundary_subdivision, hc, map_zero]

theorem iterate_cycle {j : ℕ} (N : ℕ) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact subdivision_cycle _ ih

/-- Telescoping the individual supported corrections gives the original
cycle minus its iterate, with the registered boundary sign. -/
theorem iterate_filling {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c := by
  induction N with
  | zero =>
    exact ⟨0, (mem_supportedChains X _).mp (Submodule.zero_mem _), by simp⟩
  | succ N ih =>
    obtain ⟨b, hb, hbc⟩ := ih
    let d := ((subdivision j)^[N]) c
    have hdx : ChainIn X d := iterate_inside N c hx
    have hdc : IsCycle d := iterate_cycle N c hc
    refine ⟨b + correction j d, (mem_supportedChains X _).mp
      ((supportedChains (j+1) X).add_mem ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside d hdx))), ?_⟩
    rw [map_add, hbc, boundary_correction_cycle d hdc, Function.iterate_succ_apply']
    change c - d + (d - subdivision j d) = c - subdivision j d
    abel
end W863RegisteredSubdivision

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open OMA.S_wp_hodge_conjecture
namespace SimplexStokes
noncomputable section
variable {n : ℕ}

def basisVec (i : Fin n) : Param n := Pi.single i (1 : ℝ)

def topFrame (i : Fin n) : Param (n+1) :=
  basisVec i.succ - basisVec 0

/-- Column subtraction without choosing a matrix representation of the form. -/
lemma subtract_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E [⋀^Fin (n+1)]→L[ℝ] ℂ) (v : Fin (n+1) → E) :
    f (Fin.cons (v 0) (fun i : Fin n => v i.succ - v 0)) = f v := by
  classical
  let w : Finset (Fin n) → Fin (n+1) → E := fun s =>
    Fin.cons (v 0) (fun i : Fin n => if i ∈ s then v i.succ - v 0 else v i.succ)
  have h (s : Finset (Fin n)) : f (w s) = f v := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : w ∅ = v := by
        funext i
        cases i using Fin.cases <;> simp [w]
      rw [eq]
    | @insert i s hi ih =>
      have eq : w (insert i s) = Function.update (w s) i.succ (w s i.succ - w s 0) := by
        funext j
        cases j using Fin.cases with
        | zero => simp [w,Ne.symm (Fin.succ_ne_zero i)]
        | succ j =>
          by_cases h : j = i
          · subst j; simp [w,hi]
          · simp [w,h]
      have zero : f (Function.update (w s) i.succ (w s 0)) = 0 :=
        f.map_eq_zero_of_eq _ (i := i.succ) (j := 0) (by simp [Ne.symm (Fin.succ_ne_zero i)]) (Fin.succ_ne_zero _)
      rw [eq,f.map_update_sub,Function.update_eq_self,zero,sub_zero,ih]
  simpa only [w,Finset.mem_univ,if_true] using h Finset.univ

/-- The slant facet carries the alternating sum of all coordinate minors. -/
lemma slant_orientation (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
  let L : Param (n+1) →L[ℝ] ℝ := ∑ i : Fin (n+1), ContinuousLinearMap.proj i
  have hL (i : Fin (n+1)) : L (basisVec i) = 1 := by
    simp [L,basisVec,Pi.single_apply]
  let F := ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight η)
  have base : F basisVec = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
    simp only [F,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply,hL,one_smul]
  rw [← base,← subtract_first F basisVec]
  unfold F
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  simp [ContinuousLinearMap.smulRight_apply,hL]
  rfl

open W863SimplexSlice

abbrev Domain (n : ℕ) := OMA.S_wp_hodge_conjecture.stdSimplex n

def ins (i : Fin (n+1)) (t : ℝ) (x : Param n) : Param (n+1) :=
  i.insertNth t x

def topChart (i : Fin (n+1)) (x : Param n) : Param (n+1) :=
  ins i (height x) x

lemma swap_insert (i : Fin (n+1)) (a b : ℝ) (x : Param n) :
    ins i.castSucc a (ins i b x) = ins i.succ b (ins i a x) := by
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rw [← Fin.succAbove_succ_self i,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
  · apply Fin.insertNth_eq_iff.mpr
    constructor
    · rw [Fin.removeNth_apply,Fin.succAbove_castSucc_self,Fin.insertNth_apply_same]
    · rw [Fin.removeNth_removeNth_eq_swap,Fin.succAbove_castSucc_self,Fin.predAbove_castSucc_self,
        Fin.removeNth_insertNth,Fin.removeNth_insertNth]

lemma height_ins (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    height (ins i t x) = height x - t := by
  unfold height ins
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ring

lemma adjacent (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    topChart i.castSucc (ins i t x) = topChart i.succ (ins i (height x-t) x) := by
  unfold topChart
  rw [height_ins,swap_insert,height_ins,sub_sub_cancel]

lemma continuous_height : Continuous (height (n := n)) :=
  continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)

lemma continuous_top (i : Fin (n+1)) : Continuous (topChart i) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_height continuous_id

lemma continuous_base (i : Fin (n+1)) : Continuous (ins i 0) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_const continuous_id

lemma integral_chart {f : Param (n+1) → ℂ} (hf : Continuous f)
    (i : Fin (n+1)) :
    (∫ x in Domain n, f (topChart i x)) = ∫ x in Domain n, f (topChart 0 x) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have integ (r : Fin (n+2)) :
          IntegrableOn (fun x => f (topChart r x)) (Domain (n+1)) :=
        (hf.comp (continuous_top r)).continuousOn.integrableOn_compact (compact_domain _)
      rw [integral_slice i _ (integ i.succ),integral_slice i _ (integ i.castSucc)]
      apply setIntegral_congr_fun (closed_domain _).measurableSet
      intro x hx
      have h := height_nonneg hx
      change (∫ t in Icc (0:ℝ) (height x), f (topChart i.succ (ins i t x))) =
        ∫ t in Icc (0:ℝ) (height x), f (topChart i.castSucc (ins i t x))
      simp only [adjacent,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
      simpa only [sub_self,sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := height x)
          (fun t => f (topChart i.succ (ins i t x))) (height x)).symm

lemma ins_affine (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    ins i t x = ins i 0 x + t • basisVec i := by
  funext j
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,basisVec]
  · intro k
    simp [ins,basisVec,i.succAbove_ne k]

lemma ins_deriv (i : Fin (n+1)) (x : Param n) (t : ℝ) :
    HasDerivAt (fun r => ins i r x) (basisVec i) t := by
  have eq : (fun r => ins i r x) = fun r => ins i 0 x + r • basisVec i :=
    funext fun _ => ins_affine i _ x
  rw [eq]
  simpa only [id_eq,one_smul] using
    (((hasDerivAt_id' t).smul_const (basisVec i)).const_add (ins i 0 x))

lemma derivative_slice (i : Fin (n+1)) {f : Param (n+1) → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ x in Domain (n+1), fderiv ℝ f x (basisVec i)) =
    (∫ x in Domain n, f (topChart i x)) - ∫ x in Domain n, f (ins i 0 x) := by
  have h : Continuous (fun x => fderiv ℝ f x (basisVec i)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have top : IntegrableOn (fun x => f (topChart i x)) (Domain n) :=
    (hf.continuous.comp (continuous_top i)).continuousOn.integrableOn_compact (compact_domain _)
  have low : IntegrableOn (fun x => f (ins i 0 x)) (Domain n) :=
    (hf.continuous.comp (continuous_base i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [integral_slice i _ (h.continuousOn.integrableOn_compact (compact_domain _)),← integral_sub top low]
  apply setIntegral_congr_fun (closed_domain _).measurableSet
  intro x hx
  have r : Continuous (fun t => ins i t x) := continuous_iff_continuousAt.mpr fun t =>
    (ins_deriv i x t).continuousAt
  change (∫ t in Icc 0 (height x), fderiv ℝ f (ins i t x) (basisVec i)) =
    f (ins i (height x) x) - f (ins i 0 x)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (height_nonneg hx)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => f (ins i t x)) (height_nonneg hx)
    (hf.continuous.comp r).continuousOn
    (fun t _ => ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (ins_deriv i x t))
    ((h.comp r).intervalIntegrable _ _)

lemma eval_smooth {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

lemma top_expansion (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1 : ℂ)^i.val * η (i.removeNth basisVec) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using slant_orientation η

lemma d_expansion {η : AmbientForm (Param (n+1)) n} {x : Param (n+1)}
    (h : DifferentiableAt ℝ η x) :
    extDeriv η x basisVec = ∑ i : Fin (n+1), (-1 : ℂ)^i.val *
      fderiv ℝ (fun y => η y (i.removeNth basisVec)) x (basisVec i) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using extDeriv_apply h basisVec

lemma int_linear {m : ℕ} (a : Fin m → ℂ) {f : Fin m → Param n → ℂ}
    (hf : ∀ i, Continuous (f i)) {g : Param n → ℂ} (eq : ∀ x, g x = ∑ i, a i * f i x) :
    (∫ x in Domain n, g x) = ∑ i, a i * ∫ x in Domain n, f i x := by
  have h (i : Fin m) (_ : i ∈ Finset.univ) :
      Integrable (fun x => a i * f i x) (volume.restrict (Domain n)) :=
    (continuous_const.mul (hf i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [funext eq,integral_finsetSum _ h]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

set_option maxHeartbeats 600000 in
/-- Stokes in the registered affine simplex coordinates, including n = 0. -/
theorem stokes_domain {η : AmbientForm (Param (n+1)) n} (d : Differentiable ℝ η)
    (h : ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 fun y => η y v) :
    (∫ x in Domain (n+1), extDeriv η x basisVec) =
      (∫ x in Domain n, η (topChart 0 x) topFrame) -
        ∑ i : Fin (n+1), (-1 : ℂ)^i.val * ∫ x in Domain n, η (ins i 0 x) (i.removeNth basisVec) := by
  let f := fun (i : Fin (n+1)) (x : Param (n+1)) => η x (i.removeNth basisVec)
  let a := fun i : Fin (n+1) => (-1 : ℂ)^i.val
  have hf (i) : ContDiff ℝ 1 (f i) := h _
  have hd (i) : Continuous (fun x => fderiv ℝ (f i) x (basisVec i)) :=
    ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht (i) : Continuous (fun x => f i (topChart 0 x)) :=
    (hf i).continuous.comp (continuous_top _)
  rw [int_linear a hd (fun x => d_expansion (d x)),
      int_linear a ht (fun x => top_expansion (η (topChart 0 x))), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_slice i (hf i),integral_chart (hf i).continuous i,mul_sub]

open W863SimplexInterior W863BernsteinNatural

lemma face_val (t : BarySimplex n) (i : Fin (n+2)) (l : Fin (n+1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove l) = t.val l := by
  rw [map_coord]
  simp only [Fin.succAbove_right_inj,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma top_affine (t : BarySimplex n) :
    affine (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t) =
      topChart 0 (affine t) := by
  funext i
  change (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t).val
    ((0 : Fin (n+2)).succAbove i) = _
  rw [face_val]
  cases i using Fin.cases with
  | zero =>
    rw [topChart,ins,Fin.insertNth_apply_same]
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    exact eq_sub_of_add_eq total
  | succ i =>
    exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height (affine t))
      (affine t) i).symm

lemma base_affine (t : BarySimplex n) (i : Fin (n+1)) :
    affine (_root_.stdSimplex.map i.succ.succAbove t) =
      ins i 0 (affine t) := by
  symm
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · change 0 = (_root_.stdSimplex.map i.succ.succAbove t).val i.succ
    rw [map_coord]
    simp [Fin.succAbove_ne]
  · funext l
    change t.val l.succ =
      (_root_.stdSimplex.map i.succ.succAbove t).val (i.succAbove l).succ
    rw [← Fin.succ_succAbove_succ,face_val]

lemma smooth_base (i : Fin (n+1)) : ContDiff ℝ ∞ (ins i 0) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove i]
  simp only [ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const,fun j => contDiff_apply ℝ ℝ j⟩

lemma smooth_top : ContDiff ℝ ∞ (topChart (0 : Fin (n+1))) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove 0]
  simp only [topChart,ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i),
    fun j => contDiff_apply ℝ ℝ j⟩

lemma coord {m : ℕ} {g : Param n → Param m} {x : Param n}
    (h : DifferentiableAt ℝ g x) (v : Param n) (i : Fin m) :
    fderiv ℝ g x v i = fderiv ℝ (fun y => g y i) x v := by
  rw [fderiv_apply h]
  rfl

lemma dt (x : Param n) (l : Fin n) :
    fderiv ℝ (topChart 0) x (basisVec l) = topFrame l := by
  have h : DifferentiableAt ℝ (topChart (0 : Fin (n+1))) x :=
    (smooth_top.differentiable (by simp)) x
  funext i
  rw [coord h]
  cases i using Fin.cases with
  | zero =>
    have dh : HasFDerivAt height (0 - ∑ i : Fin n, ContinuousLinearMap.proj i :
        Param n →L[ℝ] ℝ) x := by
      exact (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub
        (HasFDerivAt.fun_sum fun i _ => hasFDerivAt_apply i x)
    simp only [topChart,ins,Fin.insertNth_apply_same]
    rw [dh.fderiv]
    simp [topFrame,basisVec,Pi.single_apply]
  | succ i =>
    have eq : (fun y : Param n => topChart 0 y i.succ) = fun y => y i := by
      funext y
      exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height y) y i
    rw [eq,(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
    simp [topFrame,basisVec,Pi.single_apply]

lemma db (x : Param n) (i : Fin (n+1)) (l : Fin n) :
    fderiv ℝ (ins i 0) x (basisVec l) = i.removeNth basisVec l := by
  have h : DifferentiableAt ℝ (ins i 0) x := ((smooth_base i).differentiable (by simp)) x
  funext j
  rw [coord h]
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,Fin.removeNth_apply,basisVec]
  · intro j
    simp only [ins,Fin.insertNth_apply_succAbove,Fin.removeNth_apply]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
    simp [basisVec,Pi.single_apply]

lemma convex_domain : Convex ℝ (Domain n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (Domain n), x ∈ interior (Domain n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (Domain n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

variable {N : ℕ}
lemma period_formula (η : AmbientForm (HSpace N) n) (s : Simplex n (HSpace N))
    (g : Param n → HSpace N) (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (affine t) = s t) :
    simplexPeriod η s = ∫ x in Domain n, η (g x) (fun i => fderiv ℝ g x (basisVec i)) := by
  have hs : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,he⟩
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  obtain ⟨e,d⟩ := extension_derivative s hs g he hx
  simp only [e,d,basisVec]

def pull (η : AmbientForm (HSpace N) n) (g : Param (n+1) → HSpace N) :
    AmbientForm (Param (n+1)) n :=
  fun x => (η (g x)).compContinuousLinearMap (fderiv ℝ g x)

theorem pull_smooth {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {g : Param (n+1) → HSpace N} (hg : ContDiff ℝ ∞ g) :
    Differentiable ℝ (pull η g) ∧
      ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 (fun x => pull η g x v) := by
  have h := hη.comp (contDiff_infty.mp hg 1)
  have dh : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  constructor
  · exact fun x => (h.differentiable one_ne_zero x).continuousAlternatingMapCompContinuousLinearMap
      (dh.differentiable one_ne_zero x)
  · intro v
    exact eval_smooth (v := fun x i => fderiv ℝ g x (v i)) h fun i =>
      dh.clm_apply contDiff_const

lemma face_period (η : AmbientForm (HSpace N) n) (s : Simplex (n+1) (HSpace N))
    (g : Param (n+1) → HSpace N) (hg : ContDiff ℝ ∞ g)
    (he : ∀ t, g (affine t) = s t)
    (i : Fin (n+2)) (τ : Param n → Param (n+1)) (v : Fin n → Param (n+1))
    (hτ : ContDiff ℝ ∞ τ)
    (hface : ∀ t : BarySimplex n,
      affine (_root_.stdSimplex.map i.succAbove t) = τ (affine t))
    (dτ : ∀ x l, fderiv ℝ τ x (basisVec l) = v l) :
    simplexPeriod η (simplexFace s i) =
      ∫ x in Domain n, pull η g (τ x) v := by
  have hf (t : BarySimplex n) : (g ∘ τ) (affine t) = simplexFace s i t := by
    rw [Function.comp_apply,← hface,he]
    rfl
  rw [period_formula η _ _ (hg.comp hτ) hf]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x (hg.differentiable (by simp) _) (hτ.differentiable (by simp) _)]
  simp only [pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,ContinuousLinearMap.comp_apply,dτ]

set_option maxHeartbeats 800000 in
/-- Exact orientation of all faces, using the registered arbitrary
extensions on both sides. -/
theorem stokes_simplex {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {s : Simplex (n+1) (HSpace N)} (hs : IsSmoothSimplex s) :
    (∑ i : Fin (n+2), (-1 : ℂ)^i.val * simplexPeriod η (simplexFace s i)) =
      simplexPeriod (extDeriv η) s := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  obtain ⟨dif,hp⟩ := pull_smooth hη h
  have st := stokes_domain dif hp
  have e : simplexPeriod (extDeriv η) s =
      ∫ x in Domain (n+1), extDeriv (pull η g) x basisVec := by
    rw [period_formula _ _ _ h he]
    apply integral_congr_ae
    filter_upwards with x
    unfold pull
    rw [extDeriv_pullback (hη.differentiable one_ne_zero (g x))
      (h.contDiffAt (x := x)) (by simp; decide)]
    rfl
  rw [e,st,Fin.sum_univ_succ,face_period η s g h he 0 (topChart 0) topFrame
    smooth_top top_affine dt]
  simp only [Fin.val_zero,pow_zero,one_mul,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [face_period η s g h he i.succ (ins i 0) (i.removeNth basisVec) (smooth_base i)
    (fun t => base_affine t i) (fun x => db x i)]
  simp [pow_succ,neg_mul]

variable {d k : ℕ} {X : Set (HSpace N)}

/-- Each derivative at a relative interior point of a smooth parametrisation
whose image stays in X lands in the derivative of a registered chart. -/
theorem tangent_lift {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (hX : SmoothProj N d X) {g : A → HSpace N} {x : A}
    (hg : ContDiffAt ℝ ∞ g x) (im : ∀ᶠ t in 𝓝 x, g t ∈ X) :
    ∃ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (N+1) → ℂ),
      HolLiftInto X U z ∧ ∃ p ∈ U, projPt (z p) = g x ∧
        ∃ L : A →L[ℝ] HChartSpace d,
          fderiv ℝ g x = (fderiv ℝ (fun t => projPt (z t)) p).comp L := by
  obtain ⟨U,V,z,h,hl,ho,hx,eq,cont,left,inj⟩ := hX.2.2 _ im.self_of_nhds
  let F := fun t => projPt (z t)
  let v := h ∘ g
  have rel : ∀ᶠ t in 𝓝 x, g t ∈ X ∩ V := im.and (hg.continuousAt (ho.mem_nhds hx))
  have inv {t : A} (ht : g t ∈ X ∩ V) : v t ∈ U ∧ F (v t) = g t := by
    rw [← eq] at ht
    obtain ⟨u,hu,he⟩ := ht
    have ev : v t = u := by rw [show v t = h (g t) from rfl, ← he,left u hu]
    rw [ev]
    exact ⟨hu,he⟩
  have hp := (inv rel.self_of_nhds).1
  have he : F ∘ v =ᶠ[𝓝 x] g := rel.mono fun t ht => (inv ht).2
  have hv : ContinuousAt v x :=
    (cont (g x) rel.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt,rel⟩)
  have sm := W863HolomorphicCharts.lifted hl hp hg hv he (inj _ hp)
  have sf := (W863HolomorphicCharts.projected hl _ hp).contDiffAt (hl.1.mem_nhds hp)
  refine ⟨U,z,hl,v x,hp,he.eq_of_nhds,fderiv ℝ v x,?_⟩
  rw [← he.fderiv_eq, fderiv_comp x (sf.differentiableAt (by simp))
    (sm.differentiableAt (by simp))]

theorem closed_period {η : AmbientForm (HSpace N) (k)}
    (hX : SmoothProj N d X) (ht : ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (N+1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, ∀ v : Fin (k+1) → HChartSpace d,
        extDeriv η (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) = 0)
    {s : Simplex (k+1) (HSpace N)} (hs : IsSmoothSimplex s)
    (hin : ∀ t, s t ∈ X) : simplexPeriod (extDeriv η) s = 0 := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  rw [period_formula _ _ _ h he]
  apply setIntegral_eq_zero_of_ae_eq_zero
  rw [← ae_restrict_iff' (closed_domain _).measurableSet]
  filter_upwards [inside_ae (n := k+1)] with x hx
  have hok : ∀ᶠ t in 𝓝 x, g t ∈ X := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with t ht
    have eq : g (affine (bary t ht)) = s (bary t ht) := he _
    rw [affine_bary] at eq
    rw [eq]
    exact hin _
  obtain ⟨U,z,hl,p,hp,e,L,l⟩ := tangent_lift hX h.contDiffAt hok
  rw [← e,l]
  exact ht U z hl p hp (fun i => L (basisVec i))

def periods (η : AmbientForm (HSpace N) n) :
    Chain n (HSpace N) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (simplexPeriod η)

theorem periods_eq (η : AmbientForm (HSpace N) n) (c : Chain n (HSpace N)) :
    periods η c = period η c := by
  simp only [periods,Finsupp.linearCombination_apply,period,Rat.smul_def]

theorem stokes_chain {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {c : Chain (n+1) (HSpace N)} (hs : IsSmoothChain c) :
    periods η (boundary n c) = periods (extDeriv η) c := by
  classical
  rw [boundary,Finsupp.linearCombination_apply,periods_eq _ c,period]
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro s h
  dsimp only
  rw [map_smul,map_sum,← stokes_simplex hη (hs _ (Finsupp.mem_support_iff.mp h))]
  simp [periods,Finsupp.linearCombination_single,Rat.smul_def]

theorem period_boundary {η : AmbientForm (HSpace N) (k)}
    (hX : SmoothProj N d X) (hη : ContDiff ℝ 1 η)
    (ht : ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (N+1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, ∀ v : Fin (k+1) → HChartSpace d,
        extDeriv η (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) = 0)
    {c : Chain (k+1) (HSpace N)} (hi : ChainIn X c) (hs : IsSmoothChain c) :
    periods η (boundary (k) c) = 0 := by
  rw [stokes_chain hη hs,periods_eq,period]
  apply Finset.sum_eq_zero
  intro s h
  have hne := Finsupp.mem_support_iff.mp h
  dsimp only
  rw [closed_period hX ht (hs _ hne) (hi _ hne),mul_zero]

end
end SimplexStokes

namespace SmoothReduction
open CategoryTheory OMA.S_wp_hodge_conjecture
open W863SingularHomology W863PrismTransport W863PrismSupport W863PrismCoordinates
open W863NaturalCylinder W863VertexRounding W863SmallRepresentatives
open W863SimplexInterior W863Bernstein
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {j : ℕ}

def smoothChains (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | IsSmoothSimplex s}

theorem mem_smooth (a : Chain j E) : a ∈ smoothChains E j ↔ IsSmoothChain a := by
  classical
  rw [smoothChains,Finsupp.mem_supported]
  exact ⟨fun h s hs => h (Finsupp.mem_support_iff.mpr hs),
    fun h s hs => h s (Finsupp.mem_support_iff.mp hs)⟩

theorem smooth_affine (a : Fin (j+1) → E) : IsSmoothSimplex (affineSimplex a) := by
  refine ⟨fun u => ∑ i, coord i u • a i,
    fun r => ContDiff.sum fun i _ => (smooth_coord i r).smul contDiff_const,?_⟩
  intro t
  change (∑ i, coord i (affine t) • a i) = ∑ i, t.val i • a i
  simp only [coord_affine]

theorem smooth_rounded {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (hr : ContDiff ℝ ∞ R) (a : Chain j E) :
    IsSmoothChain (rounded c Q R j a) := by
  intro t ht
  obtain ⟨s, _, rfl⟩ := rounded_preimage c Q R a t (Finsupp.mem_support_iff.mpr ht)
  obtain ⟨g,hg,he⟩ := smooth_affine (c ∘ labels Q s)
  exact ⟨R ∘ g, fun r => (contDiff_infty.mp hr r).comp (hg r),
    fun x => congrArg R (he x)⟩

theorem smooth_prism {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (hr : ContDiff ℝ ∞ R) {a : Chain j E} (hs : IsSmoothChain a) :
    IsSmoothChain (prism (homotopy (transform c Q) R R.continuous) j a) := by
  apply (mem_smooth _).mp
  apply prism_mem
  intro s he i
  rw [piece_eq]
  apply Finsupp.single_mem_supported
  exact smooth_simplex R hr s ((transform c Q).obj s)
    (hs _ (Finsupp.mem_support_iff.mp he))
    (smooth_affine (c ∘ labels Q s)) _ _

section Subdivision
open W863AffineWords W863WordRealization W863RegisteredSubdivision W863SupportClasses

theorem smooth_word {m : ℕ} {s : Simplex j E} (hs : IsSmoothSimplex s)
    (v : Fin (m+1) → BarySimplex j) :
    IsSmoothSimplex (W863AffineWords.evaluate s v) := by
  obtain ⟨g,hg,he⟩ := hs
  let u : Param m → Param j := fun t i => ∑ a, coord a t * (v a).val i.succ
  have h (r : ℕ) : ContDiff ℝ r u := contDiff_pi.mpr fun i =>
    ContDiff.sum fun a _ => (smooth_coord a r).mul contDiff_const
  refine ⟨g ∘ u,fun r => (hg r).comp (h r),?_⟩
  intro t
  have eq : u (affine t) = affine (mix v t) := by
    funext i
    change (∑ a, coord a (affine t) * (v a).val i.succ) = (mix v t).val i.succ
    rw [mix_val_apply]
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (fun z => z * (v a).val i.succ) (coord_affine a t)
  change g (u (affine t)) = s (mix v t)
  rw [eq]
  exact he _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L8636-L8653 (via LTS Wiki)
-- Adapted from the support argument in lift_ranges.
theorem smooth_lift {m : ℕ} (T : (Fin (m+1) → BarySimplex j) →₀ ℚ)
    {a : Chain j E} (hs : IsSmoothChain a) :
    IsSmoothChain (lift j m T a) := by
  classical
  apply (mem_smooth _).mp
  change (∑ s ∈ a.support, a s • W863AffineWords.realize s m T) ∈ smoothChains E m
  apply Submodule.sum_mem
  intro s h
  apply Submodule.smul_mem
  apply (mem_smooth _).mpr
  intro t ht
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := W863AffineWords.evaluate s) (s := T)
      (Finsupp.mem_support_iff.mpr ht))
  exact smooth_word (hs _ (Finsupp.mem_support_iff.mp h)) v

theorem smooth_iterate (m : ℕ) {c : Chain j E} (hs : IsSmoothChain c) :
    IsSmoothChain (((subdivision j)^[m]) c) := by
  induction m with
  | zero => exact hs
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    unfold subdivision
    exact smooth_lift _ ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L9009-L9025 (via LTS Wiki)
-- Adapted to require both support and smoothness.
/-- The homotopy witnessing subdivision of a smooth cycle can be chosen
smooth and inside the original subset. -/
theorem smooth_filling (m : ℕ) {c : Chain j E} (hx : ChainIn X c)
    (hs : IsSmoothChain c) (hz : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ IsSmoothChain b ∧
      boundary j b = c - ((subdivision j)^[m]) c := by
  induction m with
  | zero =>
    exact ⟨0,(mem_supportedChains X _).mp (Submodule.zero_mem _),
      (mem_smooth _).mp (Submodule.zero_mem _),by simp⟩
  | succ m ih =>
    obtain ⟨b,hb,hsb,eq⟩ := ih
    let u := ((subdivision j)^[m]) c
    have hi : ChainIn X u := iterate_inside m c hx
    have hu : IsSmoothChain (correction j u) := by
      unfold correction
      exact smooth_lift _ (smooth_iterate m hs)
    refine ⟨b + correction j u, (mem_supportedChains X _).mp
      (Submodule.add_mem _ ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside u hi))),
      (mem_smooth _).mp (Submodule.add_mem _ ((mem_smooth _).mpr hsb) ((mem_smooth _).mpr hu)),
      ?_⟩
    rw [map_add,eq,boundary_correction_cycle _ (iterate_cycle m c hz),
      Function.iterate_succ_apply']
    change c - u + (u - subdivision j u) = c - subdivision j u
    abel
end Subdivision

open W863SupportClasses W863RegisteredSubdivision W863SmallChains
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L7791-L7830 (via LTS Wiki)
-- Adapted proof of rounded_filling retaining the actual chain homotopy.
theorem prism_data {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (a : Chain j E) (hx : ChainIn X a)
    (small : ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2) :
    let q := rounded c Q R j a
    let P := prism (homotopy (transform c Q) R R.continuous) j a
    ChainIn X q ∧ ChainIn X P ∧ (IsCycle a → boundary j P = a - q) := by
  let A := transform c Q
  let H := homotopy A R R.continuous
  let z := rounded c Q R j a
  have approximates (s : Simplex j E) (hs : s ∈ a.support) :
      ∀ x, dist (A.obj s x) (s x) < δ :=
    close c Q near s (hx s (Finsupp.mem_support_iff.mp hs)) (small s hs)
  have inside : ChainIn X z := by
    intro t ht x
    obtain ⟨s, hs, rfl⟩ := rounded_preimage c Q R a t (Finsupp.mem_support_iff.mpr ht)
    simpa only [ContinuousMap.comp_apply, blend_one] using tube (s x)
      (hx s (Finsupp.mem_support_iff.mp hs) x) (A.obj s x) (approximates s hs x) 1 ⟨zero_le_one, le_rfl⟩
  have zero_end : endpoint (SSet.ι₀ ≫ cylinder A R R.continuous) j a = a := by
    apply agree_on_support _ (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E) a
    intro s hs
    have he : R.comp s = s := ContinuousMap.ext fun x => fixed _ (hx s (Finsupp.mem_support_iff.mp hs) x)
    rw [endpoint_single, zero_simplex, he, LinearMap.id_apply]
  have one_end : endpoint (SSet.ι₁ ≫ cylinder A R R.continuous) j a = z := by
    apply agree_on_support _ (rounded c Q R j) a
    intro s _
    rw [endpoint_single, one_simplex, rounded_single]
  have in_prism : ChainIn X (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R R.continuous i s]
    exact stays_in R R.continuous tube s (A.obj s) (hx s (Finsupp.mem_support_iff.mp hs))
      (approximates s hs) (spatial i) (temporal i)
  exact ⟨inside,in_prism,fun hz => (boundary_on_cycle H a hz).trans
    (congrArg₂ (fun u v : Chain j E => u-v) zero_end one_end)⟩

theorem net {A : Type} [MetricSpace A] {Y : Set A} (hc : IsCompact Y)
    (hn : Y.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Set A), S.Finite ∧ ∃ Q : A → S, ∀ x ∈ Y, dist (Q x).val x < δ / 2 := by
  classical
  obtain ⟨S,_,fin,cov⟩ := hc.finite_cover_balls (half_pos hδ)
  have near (x : A) (hx : x ∈ Y) : ∃ y : S, dist y.val x < δ / 2 := by
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (cov hx)
    exact ⟨⟨y,hy⟩,by rw [dist_comm]; exact h⟩
  obtain ⟨x,hx⟩ := hn
  refine ⟨S,fin,fun t => if h : t ∈ Y then (near t h).choose else (near x hx).choose,?_⟩
  intro t ht
  simp only [dif_pos ht]
  exact (near t ht).choose_spec

theorem rounded_boundary {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (a : Chain (j+1) E) :
    boundary j (rounded c Q R (j+1) a) = rounded c Q R j (boundary j a) := by
  classical
  suffices (boundary j).comp (rounded c Q R (j+1)) = (rounded c Q R j).comp (boundary j) from
    LinearMap.congr_fun this a
  apply Finsupp.lhom_ext
  intro s r
  simp only [LinearMap.comp_apply,rounded_single,boundary,Finsupp.linearCombination_single,
    map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have eq : simplexFace (R.comp ((transform c Q).obj s)) i =
      R.comp ((transform c Q).obj (simplexFace s i)) := by
    rw [show simplexFace s i = s.comp (W863BernsteinNatural.vertexMap i.succAbove)
      from rfl,← (transform c Q).map_obj]
    rfl
  rw [eq]

def controlled (δ : ℝ) (a : Chain j E) : Prop :=
  ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2

theorem compare {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (hr : ContDiff ℝ ∞ R) (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (m : ℕ) (a : Chain j E) (hx : ChainIn X a) (hz : IsCycle a)
    (small : controlled δ (((subdivision j)^[m]) a)) :
    let q := rounded c Q R j (((subdivision j)^[m]) a)
    ChainIn X q ∧ IsSmoothChain q ∧ IsCycle q ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ (IsSmoothChain a → IsSmoothChain b) ∧
        boundary j b = a - q := by
  classical
  let u := ((subdivision j)^[m]) a
  let q := rounded c Q R j u
  let P := prism (homotopy (transform c Q) R R.continuous) j u
  obtain ⟨hi,hP,hb⟩ := prism_data c Q R fixed near tube u (iterate_inside m a hx) small
  have e : boundary j P = u - q := hb (iterate_cycle m a hz)
  have sub : ∃ b : Chain (j+1) E, ChainIn X b ∧ (IsSmoothChain a → IsSmoothChain b) ∧
      boundary j b = a - u := by
    by_cases h : IsSmoothChain a
    · obtain ⟨b,ib,sb,eb⟩ := smooth_filling m hx h hz
      exact ⟨b,ib,fun _ => sb,eb⟩
    · obtain ⟨b,ib,eb⟩ := iterate_filling m a hx hz
      exact ⟨b,ib,fun H => (h H).elim,eb⟩
  obtain ⟨b,ib,sb,eb⟩ := sub
  refine ⟨hi,smooth_rounded _ _ _ hr _,cycle_of_boundary_sub (iterate_cycle m a hz) _ e,
    b+P,(mem_supportedChains X _).mp (Submodule.add_mem _ ((mem_supportedChains X _).mpr ib)
      ((mem_supportedChains X _).mpr hP)),fun ha => ?_,?_⟩
  · exact (mem_smooth _).mp (Submodule.add_mem _ ((mem_smooth _).mpr (sb ha))
      ((mem_smooth _).mpr (smooth_prism c Q R hr (smooth_iterate m ha))))
  · rw [map_add,eb,e]
    change a - u + (u - q) = a - q
    abel

variable {n d : ℕ} {X' : Set (HSpace n)}

theorem finite_reps (hX : SmoothProj n d X') (j : ℕ) :
    ∃ T : Finset (Simplex j (HSpace n)), ∀ a : Chain j (HSpace n), ChainIn X' a →
    IsCycle a → ∃ q : Chain j (HSpace n), q.support ⊆ T ∧ ChainIn X' q ∧
      IsSmoothChain q ∧ IsCycle q ∧ ∃ b : Chain (j+1) (HSpace n),
        ChainIn X' b ∧ (IsSmoothChain a → IsSmoothChain b) ∧ boundary j b = a - q := by
  classical
  obtain ⟨r,hr,fixed,δ,hδ,tube⟩ := uniform_tube hX
  let R : C(HSpace n,HSpace n) := ⟨r,hr.continuous⟩
  obtain ⟨S,hs,Q,near⟩ := net (W863ProjectiveCompact.smoothProj_compact hX) hX.2.1.1 hδ
  let := hs.fintype
  let c : S → HSpace n := Subtype.val
  refine ⟨templates j c R,?_⟩
  intro a hx hz
  obtain ⟨m,hm⟩ := eventually_diameter a (half_pos hδ)
  let u := ((subdivision j)^[m]) a
  refine ⟨rounded c Q R j u,?_,compare c Q R hr fixed near tube m a hx hz (hm m le_rfl)⟩
  intro t ht
  obtain ⟨s,_,rfl⟩ := rounded_preimage c Q R u t ht
  exact mem_templates c Q R s
end
end SmoothReduction
end VerifiedStokes
end

noncomputable section
namespace Route04.FiniteTests
open OMA.S_wp_hodge_conjecture VerifiedStokes Set
open VerifiedStokes.SmoothReduction VerifiedStokes.SimplexStokes
open scoped BigOperators Classical

variable {n d j : ℕ} {X : Set (HSpace n)}

/-- The same finite family of individual simplices works for every
linear observable on smooth cycles killing smooth fillings. The codomain
can be an arbitrary rational module. -/
theorem finite_observables {A : Type} [AddCommGroup A] [Module ℚ A]
    (sx : SmoothProj n d X) (L : Chain j (HSpace n) →ₗ[ℚ] A)
    (closed : ∀ c, ChainIn X c → IsSmoothChain c → L (boundary j c)=0) :
    let Z := Submodule.span ℚ {c : Chain j (HSpace n) | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    Module.Finite ℚ (LinearMap.range (L.comp Z.subtype)) := by
  obtain ⟨T,h⟩ := finite_reps sx j
  let v := fun s : ↥T => L (Finsupp.single s.val 1)
  let W := Submodule.span ℚ (Set.range v)
  haveI : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range v)
  let Z := Submodule.span ℚ {c : Chain j (HSpace n) | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  have sub : Z ≤ W.comap L := by
    apply Submodule.span_le.mpr
    rintro a ⟨i,s,z⟩
    obtain ⟨q,t,_,_,_,b,ib,sb,e⟩ := h _ i z
    have r := closed b ib (sb s)
    rw [e,map_sub,sub_eq_zero] at r
    change L a ∈ W
    rw [r,W863PrismSupport.sum_on_support]
    apply W.sum_mem
    intro f hf
    have w : L (Finsupp.single f 1) ∈ W :=
      Submodule.subset_span (s:=Set.range v) ⟨⟨f,t hf⟩,rfl⟩
    simpa only [← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one] using W.smul_mem (q f) w
  have range : LinearMap.range (L.comp Z.subtype) ≤ W := by
    rintro _ ⟨a,rfl⟩
    exact sub a.property
  exact Module.Finite.of_injective (Submodule.inclusion range)
    (Submodule.inclusion_injective range)
end Route04.FiniteTests
end

open OMA.S_wp_hodge_conjecture

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3.H3 := by
  intro n d X sx k hk
  let C := Chain (2*k) (HSpace n)
  let Z := Submodule.span ℚ {c : C | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let B := Submodule.span ℚ {c : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = c}
  let G := fun ω : {ω // OffDiagonalTest X d k ω} =>
    Finsupp.linearCombination ℚ (simplexPeriod ω.val)
  constructor
  · apply Route04.FiniteTests.finite_observables sx B.mkQ
    intro b i _
    exact (Submodule.Quotient.mk_eq_zero B).mpr
      (Submodule.subset_span ⟨b,i,rfl⟩)
  · have h := Route04.FiniteTests.finite_observables sx (LinearMap.pi G) (by
      intro b i s
      funext ω
      obtain ⟨reg,_,_,_,_,c⟩ := ω.property
      exact VerifiedStokes.SimplexStokes.period_boundary sx (reg 1)
        (fun U g a y hy => (c U g a y hy).1) i s)
    exact h
