import OMAReductions.R_wp_hodge_conjecture_R3_H2_R3_H1_R1

-- Step wp-hodge-conjecture.R3.H2.R3.H1.R1.H4
-- Credit: @William7743

/-!
# Descent of periods on a closed union

A rational row on continuous cycles extends the real periods. Its
pullback has a smooth representative. If every restriction vanishes,
use the two differentials on each compact Kähler intersection to choose
successive primitives. The alternating restrictions admit an explicit
Čech contraction. The final closed degree-zero term vanishes on each
piece. Smooth approximation and subdivision then identify the reading on
the original continuous cycle with zero, contradicting its given period.

The construction is in Route04.ClosedCover03 and OMA.solution.

For @Hennyrick's statement, @zxcipo753's dual formulation, and
@William7743's divisorial criterion #327251 and #401449. Adapted from
the geometric constructions assembled in #400019 and #396137 by
@William7743. The projective and compactness calculations include work
by @AnilAlapati, @matthewalbert-tech and @scipher888. The chart,
subdivision and prism arguments use @tharunekam's W863. The generic
projection construction is due to @vavo. Earlier work includes @Falcury,
@Baseball6438 and @ogawa-tdu. Apache-2.0.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bfec7d287de1ab67fcb311039fff6b0cd696e151/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H1.R1.H1.lean
-- Source: @William7743, https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Excerpts from @William7743, https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/reductions/wp-hodge-conjecture.R3.H2.R3.lean
-- Source: @vavo, https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H1.lean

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

namespace W863Bernstein
open OMA.S_wp_hodge_conjecture W863SimplexInterior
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
end W863VertexRounding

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
end W863SmallRepresentatives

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
omit [NormedSpace ℝ E] in

theorem boundary_iterate (m : ℕ) (a : Chain (j+1) E) :
    boundary j (((subdivision (j+1))^[m]) a) =
      ((subdivision j)^[m]) (boundary j a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',boundary_subdivision,ih,Function.iterate_succ_apply']

/-- No initial regularity of the given filling is assumed. -/
theorem replace_filling (hX : SmoothProj n d X') {a : Chain j (HSpace n)}
    (hx : ChainIn X' a) (hs : IsSmoothChain a) (hz : IsCycle a)
    {p : Chain (j+1) (HSpace n)} (hp : ChainIn X' p) (ep : boundary j p = a) :
    ∃ b : Chain (j+1) (HSpace n), ChainIn X' b ∧ IsSmoothChain b ∧ boundary j b = a := by
  classical
  obtain ⟨r,hr,fixed,δ,hδ,tube⟩ := uniform_tube hX
  let R : C(HSpace n,HSpace n) := ⟨r,hr.continuous⟩
  obtain ⟨S,_,Q,near⟩ := net (W863ProjectiveCompact.smoothProj_compact hX) hX.2.1.1 hδ
  let c : S → HSpace n := Subtype.val
  obtain ⟨ma,ha⟩ := eventually_diameter a (half_pos hδ)
  obtain ⟨mp,hm⟩ := eventually_diameter p (half_pos hδ)
  let m := max ma mp
  let v := ((subdivision (j+1))^[m]) p
  obtain ⟨_,_,_,b,ib,sb,eb⟩ := compare c Q R hr fixed near tube m a hx hz
    (ha m (le_max_left _ _))
  have i := (prism_data c Q R fixed near tube v (iterate_inside m p hp)
    (hm m (le_max_right _ _))).1
  refine ⟨b + rounded c Q R (j+1) v,
    (mem_supportedChains X' _).mp (Submodule.add_mem _ ((mem_supportedChains X' _).mpr ib)
      ((mem_supportedChains X' _).mpr i)),
    (mem_smooth _).mp (Submodule.add_mem _ ((mem_smooth _).mpr (sb hs))
      ((mem_smooth _).mpr (smooth_rounded c Q R hr v))),?_⟩
  rw [map_add,eb,rounded_boundary,boundary_iterate,ep,sub_add_cancel]
end
end SmoothReduction

namespace PeriodDescent
open OMA.S_wp_hodge_conjecture Set
open W863SupportClasses SimplexStokes SmoothReduction

/-- Extend through a quotient when the given functional vanishes on the
overlap. Neither finiteness nor closedness of either subspace is needed. -/
theorem descend {V : Type*} [AddCommGroup V] [Module ℚ V]
    (S B : Submodule ℚ V) (P : V →ₗ[ℚ] ℂ)
    (compat : ∀ x ∈ S, x ∈ B → P x = 0) :
    ∃ L : V →ₗ[ℚ] ℂ, (∀ x ∈ B, L x = 0) ∧ ∀ x ∈ S, L x = P x := by
  let T := B.mkQ.comp S.subtype
  obtain ⟨r,hr⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let f := (P.comp S.subtype).comp r
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨g.comp B.mkQ, ?_, ?_⟩
  · intro x hx
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero B).mpr hx,map_zero]
  intro x hx
  let y : S := ⟨x,hx⟩
  let t := T.rangeRestrict y
  have et : T (r t) = T y := congrArg Subtype.val (LinearMap.congr_fun hr t)
  have hsub : (r t : V) - x ∈ B := (Submodule.Quotient.eq B).mp et
  have he : P (r t : V) = P x := by
    have h := compat _ (S.sub_mem (r t).property hx) hsub
    rwa [map_sub,sub_eq_zero] at h
  exact (LinearMap.congr_fun hg t).trans he

def ExtensionStatement : Prop :=
  ∀ (n d j : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ η : AmbientForm (HSpace n) j, ContDiff ℝ 1 η →
    (∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, ∀ v : Fin (j+1) → HChartSpace d,
        extDeriv η (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) = 0) →
    ∃ L : Chain j (HSpace n) →ₗ[ℚ] ℂ,
      (∀ b, ChainIn X b → L (boundary j b) = 0) ∧
      ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → L c = period η c

theorem extension : ExtensionStatement := by
  intro n d j X hX η hη ht
  let S := supportedChains j X ⊓ smoothChains (HSpace n) j
  let B := (supportedChains (j+1) X).map (boundary j)
  have compat : ∀ c ∈ S, c ∈ B → periods η c = 0 := by
    intro c hc hb
    obtain ⟨a,ha,eq⟩ := Submodule.mem_map.mp hb
    have hz : IsCycle c := eq ▸ W863SingularHomology.isCycle_boundary j a
    obtain ⟨q,iq,sq,eb⟩ := replace_filling hX ((mem_supportedChains X c).mp hc.1)
      ((mem_smooth c).mp hc.2) hz ((mem_supportedChains X a).mp ha) eq
    rw [← eb]
    exact period_boundary hX hη ht iq sq
  obtain ⟨L,zero,agree⟩ := descend S B (periods η) compat
  refine ⟨L, ?_, ?_⟩
  · intro b ib
    exact zero _ (Submodule.mem_map.mpr ⟨b, (mem_supportedChains X b).mpr ib, rfl⟩)
  intro c ic sc _
  exact (agree _ ⟨(mem_supportedChains X c).mpr ic, (mem_smooth c).mpr sc⟩).trans
    (periods_eq η c)
end PeriodDescent
end VerifiedStokes
end

section

noncomputable section

namespace Route04
open MeasureTheory Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Topology Classical

section Pull
variable {n m k d j : ℕ}

lemma eval_smooth {n : ℕ} {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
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

theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

lemma convex_domain {n : ℕ} : Convex ℝ (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae {n : ℕ} : ∀ᵐ x ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex n), x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩
end Pull

section InitialGeometry
open MvPolynomial

section Projective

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
end Projective
end InitialGeometry
open scoped Manifold ContDiff
open Set Filter Topology

namespace GeometricExtension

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
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (normSum_ne_zero' hz))
end GeometricExtension
end Route04
end
end

section

noncomputable section

namespace Route04.Segre
open OMA.S_wp_hodge_conjecture MvPolynomial Set
open scoped Classical BigOperators
variable {n N m : ℕ}

/-- Homogeneous evaluation, from @William7743's projective compactness
proof in PR #327251, H2, lines 72–81. -/
lemma eval_scale {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  rw [MvPolynomial.eval_eq,MvPolynomial.eval_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,← hp.degree_eq_sum_deg_support he]
  ring
end Route04.Segre
end
end

section

namespace Route04.Weight
open scoped BigOperators
open Complex Function

noncomputable section

abbrev CSpace (d : ℕ) := Fin d → ℂ
variable {d r : ℕ}
end
end Route04.Weight
end

section

namespace Route04
open Weight
open scoped BigOperators

noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d r a b : ℕ}

abbrev TangentData (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) :=
  Set (E × (CSpace d →L[ℝ] E))
end
end Route04
end

noncomputable section

namespace Route04

section
open OMA.S_wp_hodge_conjecture MeasureTheory
open scoped Classical BigOperators ComplexConjugate
variable {n d k j a b : ℕ}

def tangentData (X : Set (HSpace n)) (d : ℕ) : TangentData (HSpace n) d :=
  {p | ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → Fin (n+1) → ℂ),
    HolLiftInto X U g ∧ ∃ u ∈ U,
      (projPt (g u),fderiv ℝ (fun t => projPt (g t)) u) = p}
end

section
open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter GeometricExtension
open scoped Classical BigOperators Topology
variable {n d k j a b : ℕ} {X : Set (HSpace n)}

lemma tangent_once {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (hx : SmoothProj n d X) {g : A → HSpace n} {x : A}
    (hg : DifferentiableAt ℝ g x) (inside : ∀ᶠ t in 𝓝 x, g t ∈ X) :
    ∃ p ∈ tangentData X d, p.1 = g x ∧ ∃ L : A →L[ℝ] HChartSpace d,
      fderiv ℝ g x = p.2.comp L := by
  obtain ⟨U,V,z,h,hl,ho,hv,eq,cont,left,inj⟩ := hx.2.2 _ inside.self_of_nhds
  let F := fun t => projPt (z t)
  let v := h ∘ g
  have rel : ∀ᶠ t in 𝓝 x, g t ∈ X ∩ V := inside.and (hg.continuousAt (ho.mem_nhds hv))
  have inv {t : A} (ht : g t ∈ X ∩ V) : v t ∈ U ∧ F (v t) = g t := by
    rw [← eq] at ht
    obtain ⟨u,hu,e⟩ := ht
    have ev : v t = u := by rw [show v t = h (g t) from rfl,← e,left u hu]
    rw [ev]
    exact ⟨hu,e⟩
  have hp := (inv rel.self_of_nhds).1
  have he : F ∘ v =ᶠ[𝓝 x] g := rel.mono fun t ht => (inv ht).2
  have cv : ContinuousAt v x :=
    (cont (g x) rel.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt,rel⟩)
  have dz : DifferentiableAt ℝ z (v x) :=
    ((hl.2.1 (v x) hp).differentiableAt (hl.1.mem_nhds hp)).restrictScalars ℝ
  have df : DifferentiableAt ℝ F (v x) :=
    ((contDiffAt_projPt (hl.2.2 (v x) hp).1 1).differentiableAt one_ne_zero).comp _ dz
  let D := fderiv ℝ F (v x)
  obtain ⟨l,el⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (inj _ hp))
  let L : HSpace n →L[ℝ] HChartSpace d := ⟨l, l.continuous_of_finiteDimensional⟩
  have back : Function.LeftInverse L D := fun w => LinearMap.congr_fun el w
  have dv := HasFDerivAt.of_comp_of_leftInverse cv df.hasFDerivAt hg.hasFDerivAt he back
  refine ⟨(F (v x),D),⟨U,z,hl,v x,hp,rfl⟩,he.eq_of_nhds,L.comp (fderiv ℝ g x),?_⟩
  exact ((df.hasFDerivAt.comp x dv).congr_of_eventuallyEq he.symm).fderiv
end
end Route04
end

noncomputable section

namespace Route04.Moving

section
open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators
variable {n k : ℕ}

abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
end
end Route04.Moving
end

noncomputable section

namespace Route04.Tube
open OMA.S_wp_hodge_conjecture Set Moving Metric
open scoped Classical BigOperators Topology
variable {n d : ℕ} {X : Set (HSpace n)}

lemma continuous_projective (n : ℕ) :
    ContinuousOn (projPt (n:=n)) {z : Vec n | z ≠ 0} := by
  apply continuousOn_pi.mpr
  intro a
  apply ContinuousOn.div
  · fun_prop
  · exact (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul (continuous_apply j).star).continuousOn
  exact fun z nz => normSum_ne_zero' nz

/-- Compactness via the unit sphere, cf. @scipher888, R3.H2.R1.H1. -/
lemma compact (alg : ProjAlg n X) : IsCompact X := by
  obtain ⟨S,hom,desc⟩ := alg
  let Y := sphere (0 : Vec n) 1 ∩ {z : Vec n | ∀ f ∈ S, MvPolynomial.eval z f = 0}
  have cl : IsClosed {z : Vec n | ∀ f ∈ S, MvPolynomial.eval z f = 0} := by
    rw [show {z : Vec n | ∀ f ∈ S, MvPolynomial.eval z f = 0} =
      ⋂ f ∈ S, {z | MvPolynomial.eval z f = 0} by ext; simp]
    exact isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const
  have comp : IsCompact Y := (isCompact_sphere _ _).inter_right cl
  have nz : Y ⊆ {z | z ≠ 0} := by
    rintro z ⟨hz,_⟩ eq
    simp [eq] at hz
  have e : X = projPt '' Y := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,nz,rfl,hz⟩ := (desc x).mp hx
      let a := ((‖z‖⁻¹:ℝ):ℂ)
      have na : a ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr nz))
      refine ⟨a • z,⟨?_,?_⟩,projPt_smul _ na⟩
      · simp [a,norm_smul,norm_ne_zero_iff.mpr nz]
      intro f hf
      obtain ⟨j,hj⟩ := hom f hf
      rw [Segre.eval_scale hj,hz _ hf,mul_zero]
    rintro ⟨z,hz,rfl⟩
    exact (desc _).mpr ⟨z,nz hz,rfl,hz.2⟩
  rw [e]
  exact comp.image_of_continuousOn ((continuous_projective _).mono nz)
end Route04.Tube
end

noncomputable section

namespace Route04.Prism

section
open scoped BigOperators
variable {j : ℕ}

def time (i : Fin (j+1)) (a : Fin (j+2)) : Fin 2 := if a.val ≤ i.val then 0 else 1

def cutTime (i : Fin (j+2)) (a : Fin (j+1)) : Fin 2 := if a.val < i.val then 0 else 1

def side (i : Fin (j+1)) (l : Fin j) : Fin (j+2) := i.castSucc.succAbove (i.succAbove l)

lemma succ_val (p : Fin (j+1)) (i : Fin j) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val+1 := by
  by_cases h : i.val < p.val
  · rw [Fin.succAbove_of_castSucc_lt p i h,if_pos h,Fin.val_castSucc]
  · have nh : ¬ i.castSucc < p := h
    rw [Fin.succAbove,if_neg nh,if_neg h,Fin.val_succ]

lemma pred_val (p : Fin j) (i : Fin (j+1)) :
    (p.predAbove i).val = if p.val < i.val then i.val-1 else i.val := by
  by_cases h : p.val < i.val
  · rw [Fin.predAbove_of_castSucc_lt p i h,if_pos h,Fin.val_pred]
  · have le : i ≤ p.castSucc := le_of_not_gt h
    rw [Fin.predAbove_of_le_castSucc p i le,if_neg h]
    rfl

lemma mid_left (i : Fin (j+1)) : i.predAbove ∘ i.castSucc.succAbove = id :=
  funext (Fin.predAbove_succAbove i)

lemma mid_right (i : Fin (j+1)) : i.predAbove ∘ i.succ.succAbove = id := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,id_eq,pred_val,succ_val,Fin.val_succ]
  split_ifs <;> omega

lemma time_left (i : Fin (j+1)) : time i ∘ i.castSucc.succAbove = cutTime i.castSucc := by
  funext a
  simp only [Function.comp_apply,time,cutTime,succ_val,Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

lemma time_right (i : Fin (j+1)) : time i ∘ i.succ.succAbove = cutTime i.succ := by
  funext a
  simp only [Function.comp_apply,time,cutTime,succ_val,Fin.val_succ]
  split_ifs <;> first | rfl | omega

lemma side_val (i : Fin (j+1)) (l : Fin j) :
    (side i l).val = if l.val < i.val then l.val else l.val + 2 := by
  simp only [side,succ_val,Fin.val_castSucc]
  split_ifs <;> omega

lemma side_sign (i : Fin (j+1)) (l : Fin j) :
    i.val + (side i l).val = (i.succAbove l).val + (l.predAbove i).val + 1 := by
  simp only [side_val,succ_val,pred_val]
  split_ifs <;> omega

lemma side_space (i : Fin (j+2)) (l : Fin (j+1)) :
    i.predAbove ∘ (side i l).succAbove =
      (i.succAbove l).succAbove ∘ (l.predAbove i).predAbove := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,pred_val,succ_val,side_val]
  split_ifs <;> omega

lemma side_time (i : Fin (j+2)) (l : Fin (j+1)) :
    time i ∘ (side i l).succAbove = time (l.predAbove i) := by
  funext a
  simp only [Function.comp_apply,time,pred_val,succ_val,side_val]
  split_ifs <;> first | rfl | omega

def swapSide (p : Fin (j+1) × Fin j) : Fin (j+1) × Fin j :=
  (p.1.succAbove p.2,p.2.predAbove p.1)

lemma involution : Function.Involutive (swapSide (j := j)) := by
  rintro ⟨i,l⟩
  exact Prod.ext (Fin.succAbove_succAbove_predAbove i l) (Fin.predAbove_predAbove_succAbove i l)

lemma sign_mid (i : Fin (j+1)) : (-1:ℚ)^(i.val+i.val) = 1 := by
  rw [← two_mul,pow_mul,neg_one_sq,one_pow]

lemma sign_next (i : Fin (j+1)) : (-1:ℚ)^(i.val+i.succ.val) = -1 := by
  rw [Fin.val_succ,← add_assoc,pow_succ,sign_mid,one_mul]

lemma signed_side (i : Fin (j+1)) (l : Fin j) :
    (-1:ℚ)^(i.val+(side i l).val) =
      -((-1:ℚ)^((i.succAbove l).val+(l.predAbove i).val)) := by
  rw [side_sign,pow_succ,mul_neg_one]
variable {A : Type} [AddCommGroup A]

theorem sum_middle (P : Fin (j+2) → A) :
    (∑ i : Fin (j+1), (P i.castSucc - P i.succ)) = P 0 - P (Fin.last (j+1)) := by
  have e : P 0 + ∑ i : Fin (j+1), P i.succ =
      (∑ i : Fin (j+1), P i.castSucc) + P (Fin.last (j+1)) :=
    (Fin.sum_univ_succ P).symm.trans (Fin.sum_univ_castSucc P)
  rw [Finset.sum_sub_distrib,sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using e.symm

theorem sum_prism (F : Fin (j+1) → Fin (j+2) → A)
    (P : Fin (j+2) → A) (G : Fin (j+1) → Fin j → A)
    (left : ∀ i, F i i.castSucc = P i.castSucc)
    (right : ∀ i, F i i.succ = -P i.succ)
    (sides : ∀ i l, F i (side i l) = - G (i.succAbove l) (l.predAbove i)) :
    (∑ i, ∑ a, F i a) = P 0 - P (Fin.last (j+1)) - ∑ k, ∑ l, G k l := by
  have each (i : Fin (j+1)) :
      (∑ a, F i a) = (P i.castSucc - P i.succ) - ∑ l, G (i.succAbove l) (l.predAbove i) := by
    rw [Fin.sum_univ_succAbove _ i.castSucc,left,
      Fin.sum_univ_succAbove _ i,Fin.succAbove_castSucc_of_le i i le_rfl,right]
    have h (l : Fin j) : F i (i.castSucc.succAbove (i.succAbove l)) =
        - G (i.succAbove l) (l.predAbove i) := sides i l
    simp only [h,Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc]
  have reindex : (∑ i : Fin (j+1), ∑ l : Fin j, G (i.succAbove l) (l.predAbove i)) = ∑ k, ∑ l, G k l := by
    let f := fun p : Fin (j+1) × Fin j => G p.1 p.2
    have h := Equiv.sum_comp (involution (j := j)).toPerm f
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
    exact h
  simp_rw [each]
  rw [Finset.sum_sub_distrib,sum_middle,reindex]
end

section
open OMA.S_wp_hodge_conjecture

section
open scoped Classical BigOperators Topology
variable {E : Type} [TopologicalSpace E] {j q : ℕ}

structure Motion (E : Type) [TopologicalSpace E] where
  domain : Set E
  move : ℝ × E → E
  continuous : ∀ r, ∀ x ∈ domain, ContinuousAt move (r,x)
  start : ∀ x ∈ domain, move (0,x) = x
variable (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)

def target (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain) : Simplex j E :=
  ⟨fun v => H.move (1,s v),continuous_iff_continuousAt.mpr fun t =>
    (H.continuous 1 _ (hs t)).comp (f := fun x => ((1:ℝ),s x)) (x := t)
      (continuousAt_const.prodMk s.continuous.continuousAt)⟩

def walk (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (π : Fin (q+1) → Fin (j+1)) (τ : Fin (q+1) → Fin 2) : Simplex q E :=
  ⟨fun t => H.move (((_root_.stdSimplex.map τ t).val 1),s (_root_.stdSimplex.map π t)), by
    have a : Continuous (fun t : BarySimplex q => (_root_.stdSimplex.map τ t).val 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (S := ℝ) τ))
    have b := s.continuous.comp (_root_.stdSimplex.continuous_map (S := ℝ) π)
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (H.continuous _ _ (hs _)).comp
      (f := fun x => ((_root_.stdSimplex.map τ x).val 1,s (_root_.stdSimplex.map π x)))
      (x := t) (a.prodMk b).continuousAt⟩

def piece (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+1)) : Simplex (j+1) E :=
  walk H s hs i.predAbove (time i)

def middle (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+2)) : Simplex j E := walk H s hs id (cutTime i)

lemma face_piece (i : Fin (j+1)) (a : Fin (j+2)) :
    simplexFace (piece H s hs i) a =
      walk H s hs (i.predAbove ∘ a.succAbove) (time i ∘ a.succAbove) := by
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,piece,walk,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

lemma face_left (i : Fin (j+1)) :
    simplexFace (piece H s hs i) i.castSucc = middle H s hs i.castSucc := by
  rw [face_piece,mid_left,time_left]
  rfl

lemma face_right (i : Fin (j+1)) :
    simplexFace (piece H s hs i) i.succ = middle H s hs i.succ := by
  rw [face_piece,mid_right,time_right]
  rfl

lemma inside_face {s : Simplex (j+1) E} {D : Set E} (inside : ∀ t, s t ∈ D)
    (i : Fin (j+2)) : ∀ t, simplexFace s i t ∈ D :=
  fun _ => inside _

lemma face_side (s : Simplex (j+1) E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+2)) (l : Fin (j+1)) :
    simplexFace (piece H s hs i) (side i l) =
      piece H (simplexFace s (i.succAbove l)) (inside_face hs _) (l.predAbove i) := by
  rw [face_piece,side_space,side_time]
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,piece,walk,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

/-- The endpoint mass computation is also used by @William7743 in the
H2 candidate, W863NaturalCylinder.constant_mass, lines 2133–2137. -/
private lemma mass (a : Fin 2) (v : BarySimplex j) :
    (_root_.stdSimplex.map (fun _ : Fin (j+1) => a) v).val 1 = if a = 1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => a) v.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases eq : a = 1 <;> simp [eq,v.property.2]

lemma first : middle H s hs 0 = target H s hs := by
  have eq : cutTime (0 : Fin (j+2)) = fun _ => 1 := by funext i; simp [cutTime]
  apply ContinuousMap.ext
  intro t
  simp only [middle,walk,target,ContinuousMap.coe_mk,eq,mass,if_true,_root_.stdSimplex.map_id_apply]

lemma last : middle H s hs (Fin.last (j+1)) = s := by
  have eq : cutTime (Fin.last (j+1)) = fun _ => 0 := by
    funext i
    simp only [cutTime,Fin.val_last,if_pos i.isLt]
  apply ContinuousMap.ext
  intro t
  simp only [middle,walk,ContinuousMap.coe_mk,eq,mass,if_neg (by decide : (0:Fin 2) ≠ 1),
    _root_.stdSimplex.map_id_apply,H.start _ (hs t)]
end

section
open scoped BigOperators Classical
variable {E : Type} [TopologicalSpace E] {j : ℕ} (H : Motion E)

def point (s : Simplex j E) : Chain j E := Finsupp.single s 1

def send (H : Motion E) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s : Simplex j E =>
    if h : ∀ x, s x ∈ H.domain then point (target H s h) else 0

def prism (H : Motion E) (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  Finsupp.linearCombination ℚ fun s : Simplex j E =>
    if h : ∀ x, s x ∈ H.domain then
      ∑ i : Fin (j+1), (-1:ℚ)^i.val • point (piece H s h i)
    else 0

lemma send_point {s : Simplex j E} (hs : ∀ x, s x ∈ H.domain) :
    send H j (point s) = point (target H s hs) := by
  rw [send,point,Finsupp.linearCombination_single,one_smul,dif_pos hs]

lemma prism_point {s : Simplex j E} (hs : ∀ x, s x ∈ H.domain) :
    prism H j (point s) = ∑ i, (-1:ℚ)^i.val • point (piece H s hs i) := by
  rw [prism,point,Finsupp.linearCombination_single,one_smul,dif_pos hs]

lemma boundary_point (s : Simplex (j+1) E) :
    boundary j (point s) = ∑ i, (-1:ℚ)^i.val • point (simplexFace s i) := by
  simp only [point,boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single,smul_eq_mul,mul_one]

lemma boundary_point_formula (s : Simplex j E) (hs : ∀ x, s x ∈ H.domain)
    (G : Fin (j+1) → Fin j → Chain j E)
    (sides : ∀ i l, (-1:ℚ)^(i.val+(side i l).val) •
       point (simplexFace (piece H s hs i) (side i l)) = - G (i.succAbove l) (l.predAbove i)) :
    boundary j (prism H j (point s)) =
      send H j (point s) - point s - ∑ k, ∑ l, G k l := by
  let F := fun (i : Fin (j+1)) (a : Fin (j+2)) => (-1:ℚ)^(i.val+a.val) •
    point (simplexFace (piece H s hs i) a)
  let P := fun k => point (middle H s hs k)
  have left (i) : F i i.castSucc = P i.castSucc := by
    dsimp only [F,P]
    rw [Fin.val_castSucc,sign_mid,one_smul,face_left]
  have right (i) : F i i.succ = -P i.succ := by
    dsimp only [F,P]
    rw [sign_next,neg_one_smul,face_right]
  have h := sum_prism F P G left right sides
  have hp : P 0 = point (target H s hs) := congrArg point (first H s hs)
  have he : P (Fin.last (j+1)) = point s := congrArg point (last H s hs)
  rw [hp,he] at h
  rw [prism_point H hs,map_sum,send_point H hs]
  simp only [map_smul,boundary_point,Finset.smul_sum,smul_smul,← pow_add]
  exact h

lemma prism_zero_point (s : Simplex 0 E) (hs : ∀ x, s x ∈ H.domain) :
    boundary 0 (prism H 0 (point s)) = send H 0 (point s) - point s := by
  simpa using boundary_point_formula H s hs (fun _ _ => 0)
    (fun _ l => Fin.elim0 l)

lemma prism_succ_point (s : Simplex (j+1) E) (hs : ∀ x, s x ∈ H.domain) :
    boundary (j+1) (prism H (j+1) (point s)) =
      send H (j+1) (point s) - point s - prism H j (boundary j (point s)) := by
  let G := fun (k : Fin (j+2)) (l : Fin (j+1)) =>
    (-1:ℚ)^(k.val+l.val) • point (piece H (simplexFace s k) (inside_face hs k) l)
  have sides (i : Fin (j+2)) (l : Fin (j+1)) :
      (-1:ℚ)^(i.val+(side i l).val) • point (simplexFace (piece H s hs i) (side i l)) =
        - G (i.succAbove l) (l.predAbove i) := by
    dsimp only [G]
    rw [signed_side,neg_smul,face_side]
  rw [boundary_point_formula H s hs G sides,boundary_point,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,prism_point H (inside_face hs k),Finset.smul_sum]
  exact Finset.sum_congr rfl (fun l _ => by rw [smul_smul,← pow_add])

lemma expand (c : Chain j E) :
    (∑ s ∈ c.support, c s • point s) = c := by
  simp only [point,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact Finsupp.sum_single c

lemma on_chain {W : Type} [AddCommGroup W] [Module ℚ W]
    (P Q : Chain j E →ₗ[ℚ] W) (h : ∀ s : Simplex j E, (∀ x, s x ∈ H.domain) → P (point s) = Q (point s))
    {c : Chain j E} (hc : ChainIn H.domain c) : P c = Q c := by
  rw [← expand c,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,map_smul,h s (hc s (Finsupp.mem_support_iff.mp hs))]

lemma boundary_prism {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c) :
    boundary j (prism H j c) = send H j c - c := by
  cases j with
  | zero =>
    exact on_chain H ((boundary 0).comp (prism H 0)) (send H 0 - LinearMap.id)
      (prism_zero_point H) hc
  | succ j =>
    have h : boundary (j+1) (prism H (j+1) c) = send H (j+1) c - c - prism H j (boundary j c) :=
      on_chain H ((boundary (j+1)).comp (prism H (j+1)))
        (send H (j+1) - LinearMap.id - (prism H j).comp (boundary j)) (prism_succ_point H) hc
    change boundary j c = 0 at zc
    rwa [zc,map_zero,sub_zero] at h
end

section
open scoped Classical BigOperators
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Y : Set E} (H : Motion E)

def allowed (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ x, s x ∈ X}

lemma allowed_iff {c : Chain j E} : c ∈ allowed j X ↔ ChainIn X c := by
  rw [allowed,Finsupp.mem_supported]
  exact ⟨fun h s hs => h (Finsupp.mem_support_iff.mpr hs),
    fun h _ hs => h _ (Finsupp.mem_support_iff.mp hs)⟩

lemma point_allowed {s : Simplex j E} (inside : ∀ x, s x ∈ X) : point s ∈ allowed j X :=
  Finsupp.single_mem_supported ℚ 1 inside
end
end
end Route04.Prism
end

noncomputable section

namespace Route04.Prism
open OMA.S_wp_hodge_conjecture Function Set
open scoped Classical BigOperators Topology
variable {E F G : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {X : Set E} {Y : Set F} {j : ℕ}

def act (j : ℕ) (f : C(E,F)) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Simplex j E => f.comp v)

lemma act_point (f : C(E,F)) (v : Simplex j E) : act j f (point v) = point (f.comp v) := by
  rw [act,point,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  rfl

lemma act_eq {W : Type} [AddCommGroup W] [Module ℚ W]
    (P Q : Chain j E →ₗ[ℚ] W) (h : ∀ s : Simplex j E, (∀ x, s x ∈ X) → P (point s) = Q (point s))
    {c : Chain j E} (hc : ChainIn X c) : P c = Q c := by
  rw [← expand c,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,map_smul,h s (hc s (Finsupp.mem_support_iff.mp hs))]

lemma act_boundary (f : C(E,F)) (b : Chain (j+1) E) :
    boundary j (act (j+1) f b) = act j f (boundary j b) := by
  refine act_eq ((boundary j).comp (act (j+1) f)) ((act j f).comp (boundary j))
    ?_ (show ChainIn univ b from fun _ _ _ => mem_univ _)
  intro s _
  simp only [LinearMap.comp_apply,act_point,boundary_point,map_sum,map_smul]
  rfl

lemma act_in {f : C(E,F)} (h : MapsTo f X Y) {c : Chain j E} (hc : ChainIn X c) :
    ChainIn Y (act j f c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul,act_point]
  exact Submodule.smul_mem _ _ (point_allowed fun x => h (hc s (Finsupp.mem_support_iff.mp hs) x))

lemma act_cycle (f : C(E,F)) {c : Chain j E} (zc : IsCycle c) : IsCycle (act j f c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at zc
    change boundary j _ = 0
    rw [act_boundary,zc,map_zero]

lemma act_comp (f : C(E,F)) (g : C(F,G)) (a : C(E,G)) (e : ∀ x ∈ X, g (f x) = a x)
    {c : Chain j E} (hc : ChainIn X c) : act j g (act j f c) = act j a c := by
  refine act_eq ((act j g).comp (act j f)) (act j a) ?_ hc
  intro s h
  simp only [LinearMap.comp_apply,act_point]
  exact congrArg point (ContinuousMap.ext fun x => e _ (h x))
end Route04.Prism
end

noncomputable section

namespace Route04.Weighted

section
open OMA.S_wp_hodge_conjecture Prism Set
open scoped Classical
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {Y : Set F} {j n k : ℕ} {a b c : Chain j E}

def Fills (X : Set E) (c : Chain j E) := ∃ b, ChainIn X b ∧ boundary j b = c
end
end Route04.Weighted
end

noncomputable section

namespace Route04.MV
open OMA.S_wp_hodge_conjecture Set Prism Weighted
open VerifiedStokes.W863RegisteredSubdivision VerifiedStokes.W863SmallChains
open VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators

section
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Y Z U V : Set E}
    {a b : Chain j E}

lemma enlarge (h : ChainIn X a) (sub : X ⊆ Y) : ChainIn Y a :=
  fun s hs t => sub (h s hs t)

lemma overlap (h : ChainIn X a) (g : ChainIn Y a) : ChainIn (X ∩ Y) a :=
  fun s hs t => ⟨h s hs t,g s hs t⟩

lemma negative (h : ChainIn X a) : ChainIn X (-a) :=
  allowed_iff.mp (Submodule.neg_mem _ (allowed_iff.mpr h))

lemma edge {u : Chain (j+1) E} (hu : ChainIn X u) : ChainIn X (boundary j u) := by
  apply allowed_iff.mp
  rw [← expand u,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul,boundary_point]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (point_allowed fun _ => hu s (Finsupp.mem_support_iff.mp hs) _)
end
end Route04.MV
end

noncomputable section

namespace Route04.PD
open OMA.S_wp_hodge_conjecture Set Function Prism Weighted MV
open VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators Topology

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

section

lemma nil (X : Set E) (j : ℕ) : ChainIn X (0 : Chain j E) :=
  allowed_iff.mp (Submodule.zero_mem _)

lemma every (c : Chain j E) : ChainIn univ c := fun _ _ _ => mem_univ _

lemma inside_empty : ChainIn ∅ c ↔ c = 0 := by
  constructor
  · intro h
    ext s
    change c s = 0
    by_contra ne
    exact h s ne (_root_.stdSimplex.vertex 0)
  · rintro rfl; exact nil _ _
end

section
variable {B D : Set F}

lemma act_id (c : Chain j E) : act j (ContinuousMap.id E) c = c := by
  refine act_eq (act j (ContinuousMap.id E)) (LinearMap.id) ?_ (every c)
  intro s _
  rw [act_point,LinearMap.id_apply]
  rfl
end
end

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

def mass (j : ℕ) : Chain j E →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun _ => 1

def mark (j : ℕ) (x : E) := point (j:=j) (ContinuousMap.const _ x)

lemma mass_one (s : Simplex j E) : mass j (point s) = 1 := by
  rw [mass,point,Finsupp.linearCombination_single,one_smul]

lemma mark_in (j : ℕ) {x : E} (h : x ∈ X) : ChainIn X (mark j x) :=
  allowed_iff.mp (point_allowed fun _ => h)

def signs (j : ℕ) : ℚ := ∑ i : Fin (j+1), (-1:ℚ)^i.val

lemma signs_succ (j : ℕ) : signs (j+1) = 1-signs j := by
  rw [signs,signs,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,mul_neg_one,
    Finset.sum_neg_distrib,sub_eq_add_neg]

lemma mass_boundary (d : Chain (j+1) E) :
    mass j (boundary j d) = signs (j+1) * mass (j+1) d := by
  rw [← expand d,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,map_smul,map_smul,boundary_point,map_sum,mass_one]
  simp only [map_smul,mass_one,smul_eq_mul,mul_one,signs]
  exact mul_comm _ _

lemma mark_boundary (j : ℕ) (x : E) :
    boundary j (mark (j+1) x) = signs (j+1) • mark j x := by
  rw [mark,boundary_point,signs,Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma const_act (c : Chain j E) (y : F) :
    act j (ContinuousMap.const E y) c = mass j c • mark j y := by
  rw [← expand c,map_sum,map_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,map_smul,act_point,mass_one,smul_eq_mul,mul_one]
  rfl
end
end Route04.PD
end

noncomputable section

namespace Route04.Cylinder
open OMA.S_wp_hodge_conjecture Set Prism Weighted
open scoped Classical BigOperators
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {j : ℕ}
    {X : Set E} {Y : Set F}

def start (r : ℝ) : C(E,ℝ × E) := ⟨fun x => (r,x),continuous_const.prodMk continuous_id⟩

def move (E : Type) [TopologicalSpace E] : Motion (ℝ × E) where
  domain := {x | x.1 = 0}
  move := fun x => (x.1,x.2.2)
  continuous := fun _ _ _ => (continuous_fst.prodMk continuous_snd.snd).continuousAt
  start := fun x hx => Prod.ext (Eq.symm hx) rfl

def cross (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) (ℝ × E) :=
  (prism (move E) j).comp (act j (start 0))

lemma time_zero (c : Chain j E) : ChainIn (move E).domain (act j (start 0) c) :=
  act_in (X := univ) (fun _ _ => rfl) (fun _ _ _ => mem_univ _)

lemma time_one (c : Chain j E) :
    send (move E) j (act j (start 0) c) = act j (start 1) c := by
  refine act_eq ((send (move E) j).comp (act j (start 0))) (act j (start 1)) ?_
    (show ChainIn univ c from fun _ _ _ => mem_univ _)
  intro s _
  rw [LinearMap.comp_apply,act_point,act_point,send_point (move E) (fun _ => rfl)]
  rfl

lemma cross_cycle {c : Chain j E} (zc : IsCycle c) :
    boundary j (cross j c) = act j (start 1) c - act j (start 0) c := by
  rw [cross,LinearMap.comp_apply,boundary_prism (move E) (time_zero c) (act_cycle _ zc),time_one]

lemma cross_point (s : Simplex j E) :
    cross j (point s) = ∑ i, (-1:ℚ)^i.val •
      point (piece (move E) ((start 0).comp s) (fun _ => rfl) i) := by
  rw [cross,LinearMap.comp_apply,act_point,prism_point (move E) (fun _ => rfl)]

lemma cross_in {c : Chain j E} (hc : ChainIn X c) :
    ChainIn (Icc (0:ℝ) 1 ×ˢ X) (cross j c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul,cross_point]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply point_allowed
  intro t
  let v := _root_.stdSimplex.map (time i) t
  exact ⟨⟨v.property.1 1,_root_.stdSimplex.le_one v 1⟩,hc s (Finsupp.mem_support_iff.mp hs) _⟩

lemma compose (f : C(E,F)) {G : Type} [TopologicalSpace G] (g : C(F,G)) (c : Chain j E) :
    act j g (act j f c) = act j (g.comp f) c :=
  act_comp f g _ (X := univ) (fun _ _ => rfl) (fun _ _ _ => mem_univ _)

lemma identity (f : C(E,E)) (eq : ∀ x ∈ X, f x = x)
    {c : Chain j E} (hc : ChainIn X c) : act j f c = c := by
  refine act_eq (act j f) LinearMap.id ?_ hc
  intro s hs
  rw [act_point,LinearMap.id_apply]
  exact congrArg point (ContinuousMap.ext fun t => eq _ (hs t))
end Route04.Cylinder
end

noncomputable section

namespace Route04.Sweep

section
open MeasureTheory Set Filter OMA.S_wp_hodge_conjecture
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior VerifiedStokes.W863BernsteinNatural
open scoped Classical ContDiff Topology BigOperators
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def simple (η : AmbientForm E n) (s : Simplex n E) :=
  let g := simplexExtension s
  ∫ x in Domain n, η (g x) (fun i => fderiv ℝ g x (basisVec i))

lemma compute (η : AmbientForm (E) n) (s : Simplex n (E))
    (g : Param n → E) (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (affine t) = s t) :
    simple η s = ∫ x in Domain n, η (g x) (fun i => fderiv ℝ g x (basisVec i)) := by
  have hs : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,he⟩
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  obtain ⟨e,d⟩ := extension_derivative s hs g he hx
  simp only [e,d,basisVec]

def simplePull (η : AmbientForm (E) n) (g : Param (n+1) → E) :
    AmbientForm (Param (n+1)) n :=
  fun x => (η (g x)).compContinuousLinearMap (fderiv ℝ g x)

theorem pull_regular {η : AmbientForm (E) n} (hη : ContDiff ℝ 1 η)
    {g : Param (n+1) → E} (hg : ContDiff ℝ ∞ g) :
    Differentiable ℝ (simplePull η g) ∧
      ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 (fun x => simplePull η g x v) := by
  have h := hη.comp (contDiff_infty.mp hg 1)
  have dh : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  constructor
  · exact fun x => (h.differentiable one_ne_zero x).continuousAlternatingMapCompContinuousLinearMap
      (dh.differentiable one_ne_zero x)
  · intro v
    exact eval_smooth (v := fun x i => fderiv ℝ g x (v i)) h fun i =>
      dh.clm_apply contDiff_const

lemma face_value (η : AmbientForm (E) n) (s : Simplex (n+1) (E))
    (g : Param (n+1) → E) (hg : ContDiff ℝ ∞ g)
    (he : ∀ t, g (affine t) = s t)
    (i : Fin (n+2)) (τ : Param n → Param (n+1)) (v : Fin n → Param (n+1))
    (hτ : ContDiff ℝ ∞ τ)
    (hface : ∀ t : BarySimplex n,
      affine (_root_.stdSimplex.map i.succAbove t) = τ (affine t))
    (dτ : ∀ x l, fderiv ℝ τ x (basisVec l) = v l) :
    simple η (simplexFace s i) =
      ∫ x in Domain n, simplePull η g (τ x) v := by
  have hf (t : BarySimplex n) : (g ∘ τ) (affine t) = simplexFace s i t := by
    rw [Function.comp_apply,← hface,he]
    rfl
  rw [compute η _ _ (hg.comp hτ) hf]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x (hg.differentiable (by simp) _) (hτ.differentiable (by simp) _)]
  simp only [simplePull,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,ContinuousLinearMap.comp_apply,dτ]
set_option maxHeartbeats 800000 in

/-- Exact orientation of all faces, using the registered arbitrary
extensions on both sides. -/
theorem stokes {η : AmbientForm (E) n} (hη : ContDiff ℝ 1 η)
    {s : Simplex (n+1) (E)} (hs : IsSmoothSimplex s) :
    (∑ i : Fin (n+2), (-1 : ℂ)^i.val * simple η (simplexFace s i)) =
      simple (extDeriv η) s := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  obtain ⟨dif,hp⟩ := pull_regular hη h
  have st := stokes_domain dif hp
  have e : simple (extDeriv η) s =
      ∫ x in Domain (n+1), extDeriv (simplePull η g) x basisVec := by
    rw [compute _ _ _ h he]
    apply integral_congr_ae
    filter_upwards with x
    unfold simplePull
    rw [extDeriv_pullback (hη.differentiable one_ne_zero (g x))
      (h.contDiffAt (x := x)) (by simp; decide)]
    rfl
  rw [e,st,Fin.sum_univ_succ,face_value η s g h he 0 (topChart 0) topFrame
    smooth_top top_affine dt]
  simp only [Fin.val_zero,pow_zero,one_mul,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [face_value η s g h he i.succ (ins i 0) (i.removeNth basisVec) (smooth_base i)
    (fun t => base_affine t i) (fun x => db x i)]
  simp [pow_succ,neg_mul]

def readForm (η : AmbientForm E n) : Chain n E →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (simple η)

lemma read_point (η : AmbientForm E n) (s : Simplex n E) :
    readForm η (Prism.point s) = simple η s := by
  rw [readForm,Prism.point,Finsupp.linearCombination_single,one_smul]

lemma integral_stokes {η : AmbientForm E n} (hη : ContDiff ℝ 1 η)
    {c : Chain (n+1) E} (hs : IsSmoothChain c) :
    readForm η (boundary n c) = readForm (extDeriv η) c := by
  rw [← Prism.expand c,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s h
  rw [map_smul,map_smul,map_smul,Prism.boundary_point,map_sum,read_point,
    ← stokes hη (hs _ (Finsupp.mem_support_iff.mp h))]
  simp only [map_smul,read_point,Rat.smul_def,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,smul_eq_mul]
end

section
open OMA.S_wp_hodge_conjecture Set Function Prism Cylinder
open VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexInterior
open VerifiedStokes.SmoothReduction
open scoped Classical ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}

def leg (s : Simplex j E) (i : Fin (j+1)) :=
  Prism.piece (move E) ((start 0).comp s) (fun _ => rfl) i

def part (i : Fin (j+1)) (u : Param (j+1)) : Param j :=
  fun l => fullPush i.predAbove u l.succ

def moment (i : Fin (j+1)) (u : Param (j+1)) : ℝ := fullPush (p := 1) (time i) u 1

lemma cd_part (i : Fin (j+1)) : ContDiff ℝ ∞ (part i) :=
  contDiff_infty.mpr fun r => contDiff_pi.mpr fun l =>
    (contDiff_apply ℝ ℝ l.succ).comp (smooth_fullPush i.predAbove r)

lemma cd_moment (i : Fin (j+1)) : ContDiff ℝ ∞ (moment i) :=
  contDiff_infty.mpr fun r =>
    (contDiff_apply ℝ ℝ (1 : Fin 2)).comp (smooth_fullPush (time i) r)

def run (i : Fin (j+1)) (g : Param j → E) (u : Param (j+1)) :=
  (moment i u, g (part i u))

lemma cd_run (i : Fin (j+1)) {g : Param j → E} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (run i g) := (cd_moment i).prodMk (hg.comp (cd_part i))

lemma run_affine (i : Fin (j+1)) {s : Simplex j E} {g : Param j → E}
    (he : ∀ t, g (affine t) = s t) (t : BarySimplex (j+1)) :
    run i g (affine t) = leg s i t := by
  have pe : part i (affine t) = affine (_root_.stdSimplex.map i.predAbove t) :=
    funext fun l => congrFun (fullPush_affine i.predAbove t) l.succ
  have te : moment i (affine t) = (_root_.stdSimplex.map (time i) t).val 1 :=
    congrFun (fullPush_affine (time i) t) 1
  rw [run,te,pe,he]
  rfl

lemma smooth_leg {s : Simplex j E} (hs : IsSmoothSimplex s) (i : Fin (j+1)) :
    IsSmoothSimplex (leg s i) := by
  obtain ⟨g,hg,he⟩ := hs
  exact ⟨run i g,contDiff_infty.mp (cd_run i (contDiff_infty.mpr hg)),run_affine i he⟩

lemma smooth_cross {c : Chain j E} (hc : IsSmoothChain c) : IsSmoothChain (cross j c) := by
  apply (mem_smooth _).mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul,cross_point]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact Finsupp.single_mem_supported ℚ 1 (smooth_leg (hc s (Finsupp.mem_support_iff.mp hs)) i)

lemma smooth_act {f : C(E,F)} (cf : ContDiff ℝ ∞ f) {c : Chain j E}
    (hc : IsSmoothChain c) : IsSmoothChain (act j f c) := by
  apply (mem_smooth _).mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  obtain ⟨g,hg,he⟩ := hc s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,act_point]
  apply Submodule.smul_mem
  exact Finsupp.single_mem_supported ℚ 1
    (show IsSmoothSimplex (f.comp s) from
      ⟨f ∘ g,contDiff_infty.mp (cf.comp (contDiff_infty.mpr hg)),fun t => congrArg f (he t)⟩)
end
end Route04.Sweep
end

noncomputable section

namespace Route04.Weighted
open OMA.S_wp_hodge_conjecture Set Function Prism
open VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863VertexRounding
open VerifiedStokes.W863WordSubdivision hiding boundary
open VerifiedStokes.W863WordHomotopy VerifiedStokes.W863SmallRepresentatives
open scoped Classical Topology ContDiff

structure Tube {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Set E) where
  R : C(E,E)
  rad : ℝ
  pos : 0 < rad
  smooth : ContDiff ℝ ∞ R
  fix : ∀ x ∈ X, R x = x
  strip : ∀ x ∈ X, ∀ y : E, dist y x < rad →
    ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X

lemma tube_exists {n d : ℕ} {X : Set (HSpace n)} (sx : SmoothProj n d X) : Nonempty (Tube X) := by
  obtain ⟨R,sm,fix,r,p,t⟩ := uniform_tube sx
  exact ⟨⟨⟨R,sm.continuous⟩,r,p,sm,fix,t⟩⟩
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
    {j : ℕ} {s : ℝ} (u : Tube X)

lemma Tube.land {x y : E} (hx : x ∈ X) (d : dist y x < u.rad) : u.R y ∈ X := by
  simpa only [blend_one] using u.strip _ hx _ d 1 (right_mem_Icc.mpr zero_le_one)
end Route04.Weighted
end

noncomputable section

namespace Route04.Area
open Set Function Filter MeasureTheory
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H}

section

structure Chart (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : Set H) where
  U : Set E
  V : Set H
  f : E → H
  g : H → E
  center : E
  mem : center ∈ U
  openU : IsOpen U
  openV : IsOpen V
  sf : ContDiff ℝ ∞ f
  sg : ContDiff ℝ ∞ g
  lands : MapsTo f U (X ∩ V)
  range : MapsTo g (X ∩ V) U
  left : LeftInvOn g f U
  right : RightInvOn g f (X ∩ V)

namespace Chart
variable (P : Chart E X)

def target := {x : X | x.val ∈ P.V}

lemma open_target : IsOpen P.target := P.openV.preimage continuous_subtype_val

def param (x : E) : X :=
  if h : x ∈ P.U then ⟨P.f x,(P.lands h).1⟩ else ⟨P.f P.center,(P.lands P.mem).1⟩

def coord : C(X,E) := ⟨fun x => P.g x.val,P.sg.continuous.comp continuous_subtype_val⟩

lemma param_eq {x} (hx : x ∈ P.U) : (P.param x).val = P.f x := by
  rw [param,dif_pos hx]

lemma into : MapsTo P.param P.U P.target := by
  intro x hx
  change (P.param x).val ∈ P.V
  rw [P.param_eq hx]
  exact (P.lands hx).2

lemma back : MapsTo P.coord P.target P.U :=
  fun x hx => P.range ⟨x.property,hx⟩

lemma coord_param {x} (h : x ∈ P.U) : P.coord (P.param x) = x := by
  change P.g (P.param x).val = x
  rw [P.param_eq h,P.left h]

lemma param_coord {x} (h : x ∈ P.target) : P.param (P.coord x) = x := by
  ext1
  rw [P.param_eq (P.back h)]
  exact P.right ⟨x.property,h⟩

lemma param_cont : ContinuousOn P.param P.U := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_induced_rng.mpr
  have e : (Subtype.val ∘ (P.U.domRestrict P.param)) = P.f ∘ Subtype.val :=
    funext (fun x => P.param_eq x.property)
  rw [e]
  exact P.sf.continuous.comp continuous_subtype_val

lemma param_inj : InjOn P.param P.U :=
  (show LeftInvOn P.coord P.param P.U from fun _ h => P.coord_param h).injOn

lemma derivative {x} (h : x ∈ P.U) :
    (fderiv ℝ P.g (P.f x)).comp (fderiv ℝ P.f x) = 1 := by
  have e : P.g ∘ P.f =ᶠ[𝓝 x] id :=
    (P.openU.eventually_mem h).mono (fun _ ha => P.left ha)
  rw [← fderiv_comp x (P.sg.differentiable (by simp) _) (P.sf.differentiable (by simp) _),
    e.fderiv_eq,fderiv_id]
  rfl

lemma inject {x} (h : x ∈ P.U) : Injective (fderiv ℝ P.f x) := by
  apply (show LeftInverse (fderiv ℝ P.g (P.f x)) (fderiv ℝ P.f x) from ?_).injective
  intro v
  exact DFunLike.congr_fun (P.derivative h) v
end Chart
end

section

def jac (a : E →L[ℝ] H) := a.toLinearMap.normDet

lemma nonneg (a : E →L[ℝ] H) : 0 ≤ jac a := LinearMap.normDet_nonneg _

lemma positive {a : E →L[ℝ] H} (h : Injective a) : 0 < jac a := by
  apply lt_of_le_of_ne (nonneg _) (Ne.symm _)
  exact fun e => (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp e) (LinearMap.ker_eq_bot.mpr h)

lemma compose (a : E →L[ℝ] H) (b : E →L[ℝ] E) :
    jac (a.comp b) = jac a * |b.det| := by
  change (a.toLinearMap ∘ₗ b.toLinearMap).normDet = _
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ rfl,LinearMap.normDet_eq_abs_det]
  rfl

lemma prod_smooth {I : Type} {f : I → F → ℝ} (s : Finset I) (h : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i).mul ih

lemma sq_smooth {a : F → E →L[ℝ] H} (h : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun y => jac (a y)^2) := by
  let e := stdOrthonormalBasis ℝ E
  have u (y : F) : jac (a y)^2 = (Matrix.gram ℝ (fun i => a y (e i))).det :=
    (a y).toLinearMap.normDet_sq_eq_det_gram e
  simp_rw [u,Matrix.det_apply',Matrix.gram_apply]
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply prod_smooth
  intro i
  exact ContDiff.inner ℝ (h.clm_apply contDiff_const) (h.clm_apply contDiff_const)

lemma jac_cont {a : F → E →L[ℝ] H} (h : ContDiff ℝ ∞ a) :
    Continuous (fun y => jac (a y)) := by
  have k := (sq_smooth h).continuous.sqrt
  simpa only [Real.sqrt_sq (nonneg _)] using k

lemma jac_smooth {a : F → E →L[ℝ] H} (h : ContDiff ℝ ∞ a) {y : F} (i : Injective (a y)) :
    ContDiffAt ℝ ∞ (fun z => jac (a z)) y := by
  have k := (sq_smooth h).contDiffAt (x:=y) |>.sqrt (pow_ne_zero 2 (positive i).ne')
  simpa only [Real.sqrt_sq (nonneg _)] using k
end

section
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

namespace Chart
variable (P : Chart E X)

lemma param_meas : Measurable P.param := by
  have e : (fun x => (P.param x).val) = (fun x => if x ∈ P.U then P.f x else P.f P.center) := by
    ext1 x
    by_cases h : x ∈ P.U <;> simp [param,h]
  have a : Measurable (fun x => (P.param x).val) :=
    e.symm ▸ Measurable.ite P.openU.measurableSet P.sf.continuous.measurable measurable_const
  exact a.subtype_mk

def rho (x : E) := jac (fderiv ℝ P.f x)

lemma rho_cont : Continuous P.rho := jac_cont (P.sf.fderiv_right (by simp))

lemma rho_nn (x : E) : 0 ≤ P.rho x := nonneg _

lemma rho_pos {x} (h : x ∈ P.U) : 0 < P.rho x := positive (P.inject h)

lemma rho_smooth {x} (h : x ∈ P.U) : ContDiffAt ℝ ∞ P.rho x :=
  jac_smooth (P.sf.fderiv_right (by simp)) (P.inject h)

def density (x : E) := ENNReal.ofReal (P.rho x)

def localVolume : Measure X :=
  Measure.map P.param ((volume.withDensity P.density).restrict P.U)

def region (S : Set X) := P.param ⁻¹' S ∩ P.U

lemma measurable_region {S : Set X} (h : MeasurableSet S) : MeasurableSet (P.region S) :=
  (P.param_meas h).inter P.openU.measurableSet

lemma volume_apply {S : Set X} (h : MeasurableSet S) :
    P.localVolume S = ∫⁻ x in P.region S, P.density x := by
  rw [localVolume,Measure.map_apply P.param_meas h,Measure.restrict_apply (P.param_meas h)]
  exact withDensity_apply _ (P.measurable_region h)
end Chart
end
end Route04.Area
end

noncomputable section

namespace Route04.Diverge
open Set Function Filter MeasureTheory Area
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {P : Chart E X} {A B : E →L[ℝ] H} {x : H} {z : E}

section

def tr (A : E →L[ℝ] E) := LinearMap.trace ℝ E A.toLinearMap

lemma tr_inner (A : E →L[ℝ] E) :
    tr A = ∑ i, inner ℝ (stdOrthonormalBasis ℝ E i) (A (stdOrthonormalBasis ℝ E i)) :=
  LinearMap.trace_eq_sum_inner _ _

lemma tr_swap (A : E →L[ℝ] H) (B : H →L[ℝ] E) :
    tr (B.comp A) = tr (A.comp B) :=
  LinearMap.trace_comp_comm' A.toLinearMap B.toLinearMap

lemma tr_add (A B : E →L[ℝ] E) : tr (A+B) = tr A + tr B := by
  rw [tr,tr,tr]
  exact map_add _ _ _

lemma tr_zero : tr (0 : E →L[ℝ] E) = 0 := map_zero (LinearMap.trace ℝ E)

lemma tr_cont : Continuous (tr (E:=E)) := by
  simp_rw [funext (tr_inner (E:=E))]
  fun_prop
open Polynomial in

lemma mat_det {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • B).det) B.trace 0 := by
  let p := (1 + (Polynomial.X : ℝ[X]) • B.map Polynomial.C).det.divX.divX
  have a := ((hasDerivAt_const (0:ℝ) (1:ℝ)).add
    ((hasDerivAt_id' (0:ℝ)).const_mul B.trace)).add
      ((p.hasDerivAt 0).mul ((hasDerivAt_id' (0:ℝ)).pow 2))
  simp [pow_two] at a
  apply a.congr_of_eventuallyEq
  filter_upwards with t
  simpa only [pow_two,p,Pi.mul_apply,Pi.add_apply] using Matrix.det_one_add_smul t B

lemma det_id (B : E →L[ℝ] E) :
    HasDerivAt (fun t : ℝ => (1 + t • B).det) (tr B) 0 := by
  let b := Module.finBasis ℝ E
  rw [tr,LinearMap.trace_eq_matrix_trace ℝ b]
  apply (mat_det (LinearMap.toMatrix b b B.toLinearMap)).congr_of_eventuallyEq
  filter_upwards with t
  change LinearMap.det (1 + t • B.toLinearMap) = _
  rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_one,map_smul]
end

section

lemma jac_der (i : Injective A) (B : E →L[ℝ] H) :
    HasDerivAt (fun t : ℝ => jac (A + t • B)) (fderiv ℝ jac A B) 0 := by
  have r : DifferentiableAt ℝ jac A :=
    (jac_smooth (a:=id) contDiff_id i).differentiableAt (by simp)
  have d : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const B).const_add A)
  have e : HasFDerivAt jac (fderiv ℝ jac A) ((fun t : ℝ => A + t • B) 0) := by
    simpa using r.hasFDerivAt
  exact e.comp_hasDerivAt 0 d

lemma normal_even (h : ∀ x y, inner ℝ (A x) (B y) = 0) (t : ℝ) :
    jac (A+t • B) = jac (A+t • (-B)) := by
  let b := stdOrthonormalBasis ℝ E
  have g : Matrix.gram ℝ (fun i => (A+t • B) (b i)) =
      Matrix.gram ℝ (fun i => (A+t • (-B)) (b i)) := by
    ext i j
    have f (u v : E) : inner ℝ (B u) (A v) = 0 := (real_inner_comm _ _).trans (h _ _)
    simp only [Matrix.gram_apply,add_apply,neg_apply,
      smul_apply,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      inner_neg_left,inner_neg_right,h,f]
    ring
  apply (sq_eq_sq₀ (Area.nonneg _) (Area.nonneg _)).mp
  have r (C : E →L[ℝ] H) : jac C ^2 = (Matrix.gram ℝ (fun i => C (b i))).det :=
    C.toLinearMap.normDet_sq_eq_det_gram b
  rw [r,r,g]

lemma normal (i : Injective A) (h : ∀ x y, inner ℝ (A x) (B y) = 0) :
    fderiv ℝ jac A B = 0 := by
  have e := (jac_der i B).unique ((jac_der i (-B)).congr_of_eventuallyEq
    (Eventually.of_forall (normal_even h)))
  rw [map_neg] at e
  linarith

lemma tangential (i : Injective A) (R : E →L[ℝ] E) :
    fderiv ℝ jac A (A.comp R) = jac A * tr R := by
  refine (jac_der i (A.comp R)).unique (((det_id R).const_mul (jac A)).congr_of_eventuallyEq ?_)
  have p : ∀ᶠ t : ℝ in 𝓝 0, 0 < (1 + t • R).det :=
    (det_id R).continuousAt.eventually (isOpen_Ioi.eventually_mem (by
      change 0 < (1 + (0:ℝ) • R).det
      rw [zero_smul,add_zero]
      change 0 < LinearMap.det (1 : E →ₗ[ℝ] E)
      rw [map_one]; exact zero_lt_one))
  filter_upwards [p] with t ht
  have e : A + t • A.comp R = A.comp (1 + t • R) := by
    ext x
    simp
  rw [e,Area.compose,abs_of_pos ht]
end

section

lemma vary (i : Injective A) (R : E →L[ℝ] E)
    (h : ∀ x y, inner ℝ (A x) (B y - A (R y)) = 0) :
    fderiv ℝ jac A B = jac A * tr R := by
  have e := normal (B:=B-A.comp R) i h
  rw [map_sub,tangential i R,sub_eq_zero] at e
  exact e

lemma tr_scale (a : ℝ) (B : E →L[ℝ] E) : tr (a • B) = a * tr B :=
  map_smul (LinearMap.trace ℝ E) a B.toLinearMap

lemma tr_rank (a : E →L[ℝ] ℝ) (v : E) : tr (a.smulRight v) = a v :=
  LinearMap.trace_smulRight a.toLinearMap v

lemma tr_deriv {a : E → ℝ} {V : E → E} (s : DifferentiableAt ℝ a z)
    (r : DifferentiableAt ℝ V z) :
    tr (fderiv ℝ (a • V) z) =
      a z * tr (fderiv ℝ V z) + fderiv ℝ a z (V z) := by
  rw [fderiv_smul s r,tr_add,tr_rank,tr_scale]

lemma rho_d (q : z ∈ P.U) :
    fderiv ℝ P.rho z =
      (fderiv ℝ jac (fderiv ℝ P.f z)).comp (fderiv ℝ (fderiv ℝ P.f) z) := by
  have i := P.inject q
  exact fderiv_comp z
    (show DifferentiableAt ℝ jac (fderiv ℝ P.f z) from
      (jac_smooth (a:=id) contDiff_id i).differentiableAt (by simp))
    (P.sf.fderiv_right (m:=∞) (by simp) |>.differentiable (by simp) _)

lemma product_d {V : E → E} (q : z ∈ P.U) (r : ContDiff ℝ ∞ V) :
    tr (fderiv ℝ (P.rho • V) z) =
      fderiv ℝ jac (fderiv ℝ P.f z) (fderiv ℝ (fun y => fderiv ℝ P.f y (V y)) z) := by
  have u := r.differentiable (by simp) z
  have a := P.sf.fderiv_right (m:=∞) (by simp) |>.differentiable (by simp) z
  have eq : (fderiv ℝ (fderiv ℝ P.f) z).flip (V z) = fderiv ℝ (fderiv ℝ P.f) z (V z) := by
    ext1 v
    exact P.sf.contDiffAt.isSymmSndFDerivAt (by simp; decide) v (V z)
  have g : ContDiffAt ℝ ∞ P.rho z := jac_smooth (P.sf.fderiv_right (by simp)) (P.inject q)
  rw [tr_deriv (g.differentiableAt (by simp)) u,rho_d q,
    fderiv_clm_apply a u,eq,map_add,tangential (P.inject q)]
  rfl
end
end Route04.Diverge
end

noncomputable section

namespace Route04.Area
open Set Function Filter MeasureTheory
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H}
open scoped Manifold
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {Z U : Set D} {a : D → F}

lemma cutoff (k : IsCompact Z) (o : IsOpen U) (i : Z ⊆ U) :
    ∃ b : D → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧
      ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, b y = 1 := by
  obtain ⟨S,c,g,e⟩ := exists_compact_between k o i
  obtain ⟨b,h,u,_⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,D) (n:=⊤) k.isClosed g
  have z : support (⇑b) ⊆ S := fun x hx => by
    by_contra n
    exact hx (u x n)
  exact ⟨b,b.contMDiff.contDiff,HasCompactSupport.of_support_subset_isCompact c z,
    (closure_minimal z c.isClosed).trans e,fun _ hx => h.filter_mono (nhds_le_nhdsSet hx)⟩

lemma extend (k : IsCompact Z) (h : ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ a y) :
    ∃ b : D → F, ContDiff ℝ ∞ b ∧ ∀ x ∈ Z, b =ᶠ[𝓝 x] a := by
  let U := interior {x | ContDiffAt ℝ ∞ a x}
  obtain ⟨g,d,_,t,e⟩ := cutoff (U:=U) k isOpen_interior
    (fun _ hx => mem_interior_iff_mem_nhds.mpr (h _ hx))
  refine ⟨fun x => g x • a x,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases m : x ∈ tsupport g
    · exact d.contDiffAt.smul (show ContDiffAt ℝ ∞ a x from interior_subset (t m))
    · apply (contDiffAt_const (c:=(0:F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp m] with y hy
      rw [hy,Pi.zero_apply,zero_smul]
  · intro x hx
    filter_upwards [e _ hx] with y hy
    rw [hy,one_smul]

lemma extend_on (k : IsCompact Z) (o : IsOpen U) (i : Z ⊆ U) (h : ContDiffOn ℝ ∞ a U) :
    ∃ b : D → F, ContDiff ℝ ∞ b ∧ ∀ x ∈ Z, b =ᶠ[𝓝 x] a :=
  extend k fun _ hx =>
    (o.eventually_mem (i hx)).mono (fun _ hy => h.contDiffAt (o.mem_nhds hy))
end Route04.Area
end

noncomputable section

namespace Route04.Geo
open Set Function Filter MeasureTheory Area
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X : Set H} {P : Chart E X} {x : H}

section

lemma shrink {f : E → H} {g : H → E} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (m : x ∈ X) (a : ∀ᶠ z in 𝓝 (g x), g (f z) = z ∧ f z ∈ X)
    (b : ∀ᶠ y in 𝓝 x, y ∈ X → f (g y) = y) : ∃ P : Chart E X, x ∈ P.V := by
  obtain ⟨O,i,o,h⟩ := mem_nhds_iff.mp a
  obtain ⟨T,j,p,k⟩ := mem_nhds_iff.mp b
  have center : f (g x) = x := b.self_of_nhds m
  refine ⟨⟨O ∩ f ⁻¹' T,T ∩ g ⁻¹' O,f,g,g x,⟨h,show f (g x) ∈ T from center.symm ▸ k⟩,
    o.inter (p.preimage sf.continuous),p.inter (o.preimage sg.continuous),sf,sg,?_,?_,
    fun _ hz => (i hz.1).1,fun _ hy => j hy.2.1 hy.1⟩,⟨k,h⟩⟩
  · intro z hz
    exact ⟨(i hz.1).2,hz.2,show g (f z) ∈ O from (i hz.1).1.symm ▸ hz.1⟩
  · intro y hy
    exact ⟨hy.2.2,show f (g y) ∈ T from (j hy.2.1 hy.1).symm ▸ hy.2.1⟩

lemma shrink_local {f : E → H} {g : H → E}
    (sf : ∀ᶠ z in 𝓝 (g x), ContDiffAt ℝ ∞ f z)
    (sg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y)
    (m : x ∈ X) (a : ∀ᶠ z in 𝓝 (g x), g (f z) = z ∧ f z ∈ X)
    (b : ∀ᶠ y in 𝓝 x, y ∈ X → f (g y) = y) : ∃ P : Chart E X, x ∈ P.V := by
  obtain ⟨F,sF,hF⟩ := extend (a:=f) (isCompact_singleton (x:=g x)) (by rintro z rfl; exact sf)
  obtain ⟨G,sG,hG⟩ := extend (a:=g) (isCompact_singleton (x:=x)) (by rintro z rfl; exact sg)
  have e := hF _ (mem_singleton _)
  have d := hG _ (mem_singleton _)
  apply shrink sF sG m
  · rw [d.self_of_nhds]
    have i : ∀ᶠ z in 𝓝 (g x), G (f z) = g (f z) :=
      sf.self_of_nhds.continuousAt.eventually (by rw [b.self_of_nhds m]; exact d)
    filter_upwards [a,e,i] with z hz eq ge
    rw [eq,ge]
    exact hz
  · filter_upwards [b,d,sg.self_of_nhds.continuousAt.eventually e] with y hy eq ge
    rw [eq,ge]
    exact hy
end

section
variable {D R : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {Y : Set R} {y : R}

lemma lift_chart (e : R ≃L[ℝ] H) (q : D ≃L[ℝ] E) {f : D → R} {g : R → D}
    (sf : ∀ᶠ z in 𝓝 (g y), ContDiffAt ℝ ∞ f z)
    (sg : ∀ᶠ w in 𝓝 y, ContDiffAt ℝ ∞ g w)
    (m : y ∈ Y) (a : ∀ᶠ z in 𝓝 (g y), g (f z) = z ∧ f z ∈ Y)
    (b : ∀ᶠ w in 𝓝 y, w ∈ Y → f (g w) = w) :
    ∃ P : Chart E (e '' Y), e y ∈ P.V := by
  let F := e ∘ f ∘ q.symm
  let G := q ∘ g ∘ e.symm
  have t : Tendsto q.symm (𝓝 (G (e y))) (𝓝 (g y)) := by
    simpa only [G,Function.comp_apply,e.symm_apply_apply,q.symm_apply_apply] using
      q.symm.continuous.tendsto (q (g y))
  have r : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.symm_apply_apply] using e.symm.continuous.tendsto (e y)
  refine shrink_local (f:=F) (g:=G) ?_ ?_ (mem_image_of_mem e m) ?_ ?_
  · filter_upwards [t.eventually sf] with z h
    exact e.contDiff.contDiffAt.comp z (h.comp z q.symm.contDiff.contDiffAt)
  · filter_upwards [r.eventually sg] with z h
    exact q.contDiff.contDiffAt.comp z (h.comp z e.symm.contDiff.contDiffAt)
  · filter_upwards [t.eventually a] with z h
    exact ⟨by simp only [F,G,Function.comp_apply,e.symm_apply_apply,h.1,q.apply_symm_apply],
      mem_image_of_mem e h.2⟩
  · filter_upwards [r.eventually b] with w h hw
    have mw : e.symm w ∈ Y := by
      obtain ⟨x,hx,rfl⟩ := hw
      rwa [e.symm_apply_apply]
    simp only [F,G,Function.comp_apply,q.symm_apply_apply,h mw,e.apply_symm_apply]
end

section
open OMA.S_wp_hodge_conjecture VerifiedStokes
variable {n d : ℕ} {Y : Set (HSpace n)}

theorem chart_at (e : HSpace n ≃L[ℝ] H) (q : HChartSpace d ≃L[ℝ] E)
    (c : W863ProjectiveAtlas.Data d Y) :
    ∃ P : Chart E (e '' Y), e c.base.val ∈ P.V := by
  let x := c.base.val
  have hx : x ∈ Y ∩ c.V := ⟨c.base.property,c.base_mem⟩
  obtain ⟨m,k⟩ := c.section_on hx
  have sm : ContDiffOn ℝ ∞ c.geom c.U := W863HolomorphicCharts.projected c.lift
  have im : c.geom '' c.U = Y ∩ c.V := c.image
  have cc : ContinuousOn c.coord (c.geom '' c.U) := im.symm ▸ c.continuousCoord
  obtain ⟨g,O,hO,sg,hg⟩ := W863ChartInverse.relative_inverse
    c.lift.1 sm m (c.injective _ m) cc c.left
  rw [k] at hO hg
  rw [im] at hg
  have a : ∀ᶠ y in 𝓝 x, y ∈ Y ∩ c.V → g y = c.coord y :=
    eventually_nhdsWithin_iff.mp hg
  have b : g x = c.coord x := a.self_of_nhds hx
  have i : g x ∈ c.U := b.symm ▸ m
  have l : c.geom (g x) = x := by rw [b,k]
  refine lift_chart e q (f:=c.geom) (g:=g) (y:=x) ?_ ?_ hx.1 ?_ ?_
  · exact (c.lift.1.eventually_mem i).mono (fun _ hz => sm.contDiffAt (c.lift.1.mem_nhds hz))
  · exact (eventually_eventually_nhds.mpr hO).mono (fun _ hz => sg.contDiffAt hz)
  · have e' : Tendsto c.geom (𝓝 (g x)) (𝓝 x) := by
      simpa only [l] using (sm.contDiffAt (c.lift.1.mem_nhds i)).continuousAt.tendsto
    filter_upwards [c.lift.1.eventually_mem i,e'.eventually a] with z hz he
    have hz' := c.geom_mem hz
    exact ⟨(he hz').trans (c.left z hz),hz'.1⟩
  · filter_upwards [a,c.openV.eventually_mem hx.2] with y hy m' w
    rw [hy ⟨w,m'⟩]
    exact (c.section_on ⟨w,m'⟩).2

theorem atlas (e : HSpace n ≃L[ℝ] H) (q : HChartSpace d ≃L[ℝ] E) (h : SmoothProj n d Y)
    (x : e '' Y) : ∃ P : Chart E (e '' Y), x ∈ P.target := by
  obtain ⟨x,y,hx,rfl⟩ := x
  obtain ⟨c,hc⟩ := W863ProjectiveAtlas.exists_center h ⟨y,hx⟩
  obtain ⟨P,i⟩ := chart_at e q c
  rw [hc] at i
  exact ⟨P,i⟩
end
end Route04.Geo
end

noncomputable section

namespace Route04.Area
open Set Function Filter MeasureTheory
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H}

section

namespace Chart
variable (P Q : Chart E X)

def move := Q.g ∘ P.f

lemma smooth_move : ContDiff ℝ ∞ (P.move Q) := Q.sg.comp P.sf

lemma move_eq {x} (h : x ∈ P.U) : P.move Q x = Q.coord (P.param x) := by
  change _ = Q.g (P.param x).val
  rw [P.param_eq h]
  rfl

lemma move_left {x} (h : x ∈ P.U) (i : P.param x ∈ Q.target) :
    Q.param (P.move Q x) = P.param x := by
  rw [P.move_eq Q h,Q.param_coord i]

lemma move_in {x} (h : x ∈ P.U) (i : P.param x ∈ Q.target) : P.move Q x ∈ Q.U := by
  rw [P.move_eq Q h]
  exact Q.back i

lemma factor {x} (h : x ∈ P.U) (i : P.param x ∈ Q.target) :
    Q.f ∘ P.move Q =ᶠ[𝓝 x] P.f := by
  have a : P.f x ∈ Q.V := by rw [← P.param_eq h]; exact i
  filter_upwards [P.openU.mem_nhds h,
    P.sf.continuous.continuousAt (Q.openV.mem_nhds a)] with t tU tV
  exact Q.right ⟨(P.lands tU).1,tV⟩

lemma derivative_move {x} (h : x ∈ P.U) (i : P.param x ∈ Q.target) :
    fderiv ℝ P.f x = (fderiv ℝ Q.f (P.move Q x)).comp (fderiv ℝ (P.move Q) x) := by
  rw [← fderiv_comp _ (Q.sf.differentiable (by simp) _) ((P.smooth_move Q).differentiable (by simp) _),
    (P.factor Q h i).fderiv_eq]
end Chart
end

section
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

section

namespace Chart
variable (P Q : Chart E X) {S : Set X}

lemma move_inj (s : S ⊆ Q.target) : InjOn (P.move Q) (P.region S) := by
  intro x hx y hy e
  apply P.param_inj hx.2 hy.2
  rw [← P.move_left Q hx.2 (s hx.1),← P.move_left Q hy.2 (s hy.1),e]

lemma move_onto (s : S ⊆ Q.target) (r : S ⊆ P.target) :
    P.move Q '' P.region S = Q.region S := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨show Q.param (P.move Q x) ∈ S from
      by rw [P.move_left Q hx.2 (s hx.1)]; exact hx.1,P.move_in Q hx.2 (s hx.1)⟩
  · intro hy
    have h := Q.move_in P hy.2 (r hy.1)
    have e := Q.move_left P hy.2 (r hy.1)
    refine ⟨Q.move P y,⟨show P.param (Q.move P y) ∈ S from by rw [e]; exact hy.1,h⟩,?_⟩
    rw [P.move_eq Q h,e,Q.coord_param hy.2]

lemma scale {x} (h : x ∈ P.U) (i : P.param x ∈ Q.target) :
    ENNReal.ofReal |(fderiv ℝ (P.move Q) x).det| * Q.density (P.move Q x) = P.density x := by
  unfold density rho
  rw [P.derivative_move Q h i,compose,mul_comm,ENNReal.ofReal_mul (nonneg _)]

theorem agree (h : MeasurableSet S) (r : S ⊆ P.target) (s : S ⊆ Q.target) :
    P.localVolume S = Q.localVolume S := by
  rw [P.volume_apply h,Q.volume_apply h,← P.move_onto Q s r]
  have d := (P.smooth_move Q).differentiable (by simp)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (P.measurable_region h)
    (fun x _ => (d x).hasFDerivAt.hasFDerivWithinAt) (P.move_inj Q s) Q.density]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (P.measurable_region h)] with x hx
  exact (P.scale Q hx.2 (s hx.1)).symm
end Chart
end

section

namespace Chart
variable (P : Chart E X)

lemma region_subset {S : Set X} : P.region S ⊆ P.g '' X :=
  fun x hx => ⟨P.f x,(P.lands hx.2).1,P.left hx.2⟩

lemma finite (c : IsCompact X) : IsFiniteMeasure P.localVolume := by
  constructor
  rw [P.volume_apply MeasurableSet.univ]
  have h := c.image P.sg.continuous
  have g := P.rho_cont.continuousOn.integrableOn_compact h (μ:=volume)
  apply lt_of_le_of_lt (lintegral_mono_set P.region_subset)
  exact (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => P.rho_nn _)).mp g.hasFiniteIntegral

lemma support {S : Set X} (h : MeasurableSet S) :
    P.localVolume S = P.localVolume (S ∩ P.target) := by
  rw [P.volume_apply h,P.volume_apply (h.inter P.open_target.measurableSet)]
  have e : P.region S = P.region (S ∩ P.target) :=
    Set.ext fun _ => ⟨fun u => ⟨⟨u.1,P.into u.2⟩,u.2⟩,fun u => ⟨u.1.1,u.2⟩⟩
  rw [e]
end Chart
end

section
variable (E) in

def Patches (W : Set X) (μ : Measure X) : Prop :=
  ∀ (P : Chart E X) (S : Set X), MeasurableSet S → S ⊆ P.target → S ⊆ W →
    μ S = P.localVolume S
variable {μ : Measure X} {W : Set X}

lemma Patches.insert (h : Patches E W μ) (P : Chart E X) :
    Patches E (P.target ∪ W) (P.localVolume + μ.restrict P.targetᶜ) := by
  intro Q S s q k
  have p := P.open_target.measurableSet
  have i : S ∩ P.targetᶜ ⊆ W := fun _ a => (k a.1).resolve_left a.2
  rw [Measure.add_apply,Measure.restrict_apply s,P.support s,
    P.agree Q (s.inter p) inter_subset_right (inter_subset_left.trans q),
    h Q _ (s.inter p.compl) (inter_subset_left.trans q) i]
  exact measure_inter_add_sdiff _ p

theorem finite_glue (c : IsCompact X) (s : Finset (Chart E X)) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ Patches E (⋃ P ∈ s, P.target) μ := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,inferInstance,?_⟩
    intro P S _ _ sub
    have k : S = ∅ := by simpa using sub
    simp [k]
  | @insert P s h ih =>
    obtain ⟨μ,f,q⟩ := ih
    letI := P.finite c
    rw [Finset.set_biUnion_insert]
    exact ⟨_,inferInstance,q.insert P⟩

structure Volume (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (X : Set H) where
  measure : Measure X
  finite : IsFiniteMeasure measure
  patch : Patches E univ measure

theorem exists_volume (c : IsCompact X) (h : ∀ x : X, ∃ P : Chart E X, x ∈ P.target) :
    Nonempty (Volume E X) := by
  have cov : (univ : Set X) ⊆ ⋃ P : Chart E X, P.target := fun x _ => mem_iUnion.mpr (h x)
  letI := isCompact_iff_compactSpace.mp c
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun P => P.open_target) cov
  obtain ⟨μ,m,p⟩ := finite_glue c s
  exact ⟨⟨μ,m,fun P S a b k => p P S a b (k.trans hs)⟩⟩
end
end
end Route04.Area
end

noncomputable section

namespace Route04.Geo
open Set Function Filter MeasureTheory Area
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X : Set H} {P : Chart E X} {x : H}

section
open OMA.S_wp_hodge_conjecture VerifiedStokes
variable {n d : ℕ} {Y : Set (HSpace n)}

abbrev Mat (n : ℕ) := EuclideanSpace ℂ (Fin (n+1) × Fin (n+1))

abbrev Param (d : ℕ) := EuclideanSpace ℂ (Fin d)

def embed (n : ℕ) : HSpace n ≃L[ℝ] Mat n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) × Fin (n+1) => ℂ)).symm

def euclid (d : ℕ) : HChartSpace d ≃L[ℝ] Param d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm

def copy (Y : Set (HSpace n)) := embed n '' Y

lemma compact (s : SmoothProj n d Y) : IsCompact (copy Y) :=
  (W863ProjectiveCompact.smoothProj_compact s).image (embed n).continuous

lemma has_chart (s : SmoothProj n d Y) (y : copy Y) :
    ∃ P : Chart (Param d) (copy Y), y ∈ P.target :=
  atlas (embed n) (euclid d) s y

lemma has_volume (s : SmoothProj n d Y) : Nonempty (Volume (Param d) (copy Y)) :=
  exists_volume (compact s) (has_chart s)
end

section

structure Retreat (X : Set H) where
  r : H → H
  smooth : ContDiff ℝ ∞ r
  fix : ∀ x ∈ X, r x = x
  land : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, r y ∈ X

namespace Retreat
variable (T : Retreat X)

def D : H → H →L[ℝ] H := fderiv ℝ T.r

lemma cd : ContDiff ℝ ∞ T.D := T.smooth.fderiv_right (by simp)

lemma acts {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → H} {y : F} (sm : DifferentiableAt ℝ f y)
    (m : ∀ᶠ z in 𝓝 y, f z ∈ X) :
    (T.D (f y)).comp (fderiv ℝ f y) = fderiv ℝ f y := by
  have e : T.r ∘ f =ᶠ[𝓝 y] f := m.mono (fun _ h => T.fix _ h)
  rw [D,← fderiv_comp y (T.smooth.differentiable (by simp) _) sm,e.fderiv_eq]

lemma idem (m : x ∈ X) : T.D x * T.D x = T.D x := by
  have h := T.acts (T.smooth.differentiable (by simp) x) (T.land x m)
  rw [T.fix x m] at h
  exact h

lemma comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : H → F} (sm : DifferentiableAt ℝ f x) (sg : DifferentiableAt ℝ g x) (m : x ∈ X)
    (e : ∀ᶠ z in 𝓝 x, z ∈ X → f z = g z) :
    (fderiv ℝ f x).comp (T.D x) = (fderiv ℝ g x).comp (T.D x) := by
  have r := T.smooth.differentiable (by simp) x
  have eq : f ∘ T.r =ᶠ[𝓝 x] g ∘ T.r := by
    filter_upwards [T.land _ m, (show ∀ᶠ y in 𝓝 x, T.r y ∈ X → f (T.r y) = g (T.r y) from
      r.continuousAt.eventually (by rw [T.fix _ m]; exact e))] with y hy he
    exact he hy
  have h := eq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x (by rwa [T.fix x m]) r,
      fderiv_comp x (by rwa [T.fix x m]) r,T.fix x m] at h
  exact h
end Retreat
end

section
open OMA.S_wp_hodge_conjecture VerifiedStokes
variable {n d : ℕ} {Y : Set (HSpace n)}
open Weighted

lemma pull_retreat {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Z : Set D} (e : D ≃L[ℝ] H) (T : Tube Z) : Nonempty (Retreat (e '' Z)) := by
  refine ⟨⟨e ∘ T.R ∘ e.symm,e.contDiff.comp (T.smooth.comp e.symm.contDiff),?_,?_⟩⟩
  · rintro _ ⟨y,hy,rfl⟩
    simp only [Function.comp_apply,e.symm_apply_apply,T.fix y hy]
  · rintro _ ⟨y,hy,rfl⟩
    have h : ∀ᶠ v in 𝓝 (e y), dist (e.symm v) y < T.rad :=
      e.symm.continuous.continuousAt.eventually (p:=fun w => dist w y < T.rad) (by
        rw [e.symm_apply_apply]
        exact Metric.ball_mem_nhds _ T.pos)
    filter_upwards [h] with w hw
    exact mem_image_of_mem e (T.land hy hw)

lemma has_retreat (s : SmoothProj n d Y) : Nonempty (Retreat (copy Y)) := by
  obtain ⟨T⟩ := tube_exists s
  exact pull_retreat (embed n) T
end

section
variable [CompleteSpace H] {A : H →L[ℝ] H}

section

def B (A : H →L[ℝ] H) := A + ContinuousLinearMap.adjoint A - 1

lemma cd_B : ContDiff ℝ ∞ (B (H:=H)) := by
  let e : (H →L[ℝ] H) ≃L[ℝ] (H →L[ℝ] H) :=
    (ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=H) (F:=H)).toContinuousLinearEquiv
  exact (contDiff_id.add e.contDiff).sub contDiff_const

lemma B_inner (d : A*A = A) (x y : H) :
    inner ℝ (B A x) (A y) = inner ℝ (A x) (A y) := by
  have e : A (A y) = A y := DFunLike.congr_fun d y
  change inner ℝ (A x + ContinuousLinearMap.adjoint A x - x) (A y) = _
  rw [inner_sub_left,inner_add_left,ContinuousLinearMap.adjoint_inner_left,e,add_sub_cancel_right]

lemma B_unit (d : A*A = A) : IsUnit (B A) := by
  have z (v : H) (h : B A v = 0) : v = 0 := by
    have a : A v = 0 := by
      apply (inner_self_eq_zero (𝕜:=ℝ)).mp
      rw [← B_inner d,h,inner_zero_left]
    change A v + ContinuousLinearMap.adjoint A v - v = 0 at h
    rw [a,zero_add,sub_eq_zero] at h
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    nth_rw 1 [← h]
    rw [ContinuousLinearMap.adjoint_inner_left,a,inner_zero_right]
  have i : Injective (B A) := fun x y h => sub_eq_zero.mp
    (z _ (by rw [map_sub,h,sub_self]))
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨i,(LinearMap.injective_iff_surjective (f:=(B A).toLinearMap)).mp i⟩

def orth (A : H →L[ℝ] H) := A * Ring.inverse (B A)

lemma orth_in (d : A*A = A) (v : H) : A (orth A v) = orth A v := by
  rw [orth,← mul_apply_eq_comp,← mul_assoc,d]

lemma orth_inner (d : A*A = A) (x y : H) :
    inner ℝ (orth A x) (A y) = inner ℝ x (A y) := by
  rw [orth,mul_apply_eq_comp,← B_inner d,← mul_apply_eq_comp,
    Ring.mul_inverse_cancel _ (B_unit d)]
  rfl
end

section

lemma orth_symm (d : A*A = A) (x y : H) :
    inner ℝ (orth A x) y = inner ℝ x (orth A y) := by
  have a : inner ℝ (orth A x) (orth A y) = inner ℝ x (orth A y) :=
    orth_inner d _ (Ring.inverse (B A) y)
  have b : inner ℝ (orth A y) (orth A x) = inner ℝ y (orth A x) :=
    orth_inner d _ (Ring.inverse (B A) x)
  rw [← a,real_inner_comm y (orth A x),real_inner_comm (orth A y) (orth A x),b]

lemma orth_fix (d : A*A = A) {v : H} (h : A v = v) : orth A v = v := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  have e : A (orth A v - v) = orth A v - v := by rw [map_sub,orth_in d,h]
  have g := orth_inner d v (orth A v - v)
  rw [e] at g
  rw [inner_sub_left,g,sub_self]

lemma smooth_orth (d : A*A = A) :
    ∀ᶠ a in 𝓝 A, ContDiffAt ℝ ∞ orth a := by
  have i : ∀ᶠ a in 𝓝 A, IsUnit (B a) :=
    cd_B.continuous.continuousAt (Units.isOpen.mem_nhds (B_unit d))
  filter_upwards [i] with a ha
  have r : ContDiffAt ℝ ∞ Ring.inverse (B a) := contDiffAt_ringInverse ℝ ha.unit
  exact contDiffAt_id.mul (r.comp a cd_B.contDiffAt)
end
end

section

structure Projector (X : Set H) where
  T : Retreat X
  p : H → H →L[ℝ] H
  cd : ContDiff ℝ ∞ p
  into : ∀ {x}, x ∈ X → ∀ v, T.D x (p x v) = p x v
  back : ∀ {x}, x ∈ X → ∀ v, p x (T.D x v) = T.D x v
  symm : ∀ {x}, x ∈ X → ∀ u v, inner ℝ (p x u) v = inner ℝ u (p x v)

lemma make (k : IsCompact X) (T : Retreat X) : Nonempty (Projector X) := by
  letI := FiniteDimensional.complete ℝ H
  have h : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (orth ∘ T.D) y := by
    intro x hx
    filter_upwards [T.cd.continuous.continuousAt.eventually (smooth_orth (T.idem hx))] with y hy
    exact hy.comp y T.cd.contDiffAt
  obtain ⟨p,sp,e⟩ := extend k h
  have eq (x : H) (hx : x ∈ X) : p x = orth (T.D x) := (e x hx).self_of_nhds
  refine ⟨⟨T,p,sp,?_,?_,?_⟩⟩
  · intro x hx v
    rw [eq _ hx,orth_in (T.idem hx)]
  · intro x hx v
    rw [eq _ hx]
    exact orth_fix (T.idem hx) (DFunLike.congr_fun (T.idem hx) v)
  · intro x hx u v
    rw [eq _ hx,orth_symm (T.idem hx)]

namespace Projector
variable (M : Projector X)

lemma fixes (m : x ∈ X) {v : H} (h : M.T.D x v = v) : M.p x v = v := by
  simpa only [h] using M.back m v

lemma idem (m : x ∈ X) (v : H) : M.p x (M.p x v) = M.p x v :=
  M.fixes m (M.into m v)

lemma acts {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → H} {y : D} (sm : DifferentiableAt ℝ f y)
    (m : ∀ᶠ z in 𝓝 y, f z ∈ X) (v : D) :
    M.p (f y) (fderiv ℝ f y v) = fderiv ℝ f y v :=
  M.fixes m.self_of_nhds (DFunLike.congr_fun (M.T.acts sm m) v)

lemma preserves {f : H → H} (m : x ∈ X) (s : ContDiff ℝ ∞ f) (i : MapsTo f X X) (v : H) :
    M.p (f x) (fderiv ℝ f x (M.p x v)) = fderiv ℝ f x (M.p x v) := by
  have h := M.acts ((s.comp M.T.smooth).differentiable (by simp) x)
    ((M.T.land _ m).mono (fun _ j => i j)) (M.p x v)
  rw [fderiv_comp _ (s.differentiable (by simp) _) (M.T.smooth.differentiable (by simp) _),
    Function.comp_apply,M.T.fix _ m,ContinuousLinearMap.comp_apply] at h
  change M.p (f x) (fderiv ℝ f x (M.T.D x (M.p x v))) = fderiv ℝ f x (M.T.D x (M.p x v)) at h
  rwa [M.into m] at h
end Projector
end

section

namespace Projector
variable (M : Projector X)

lemma comp {f g : H → F} (sm : DifferentiableAt ℝ f x) (sg : DifferentiableAt ℝ g x) (m : x ∈ X)
    (e : ∀ᶠ z in 𝓝 x, z ∈ X → f z = g z) (v : H) :
    fderiv ℝ f x (M.p x v) = fderiv ℝ g x (M.p x v) := by
  have h := DFunLike.congr_fun (M.T.comp sm sg m e) (M.p x v)
  rwa [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,M.into m] at h

lemma target (P : Chart E X) (m : x ∈ X) (i : x ∈ P.V) (v : H) :
    fderiv ℝ P.f (P.g x) (fderiv ℝ P.g x (M.p x v)) = M.p x v := by
  have h := M.comp ((P.sf.comp P.sg).differentiable (by simp) x) differentiableAt_id m
    ((P.openV.eventually_mem i).mono (fun _ hV hX => P.right ⟨hX,hV⟩)) v
  rw [fderiv_comp x (P.sf.differentiable (by simp) _) (P.sg.differentiable (by simp) _),
    fderiv_id] at h
  exact h

lemma tangent (P : Chart E X) {z : E} (m : z ∈ P.U) (v : E) :
    M.p (P.f z) (fderiv ℝ P.f z v) = fderiv ℝ P.f z v :=
  M.acts (P.sf.differentiable (by simp) z)
    ((P.openU.eventually_mem m).mono (fun _ h => (P.lands h).1)) v
end Projector
variable (E) in

structure Space (X : Set H) where
  compact : IsCompact X
  M : Projector X
  atlas : ∀ x : X, ∃ P : Chart E X, x ∈ P.target
open OMA.S_wp_hodge_conjecture VerifiedStokes
variable {n d : ℕ} {Y : Set (HSpace n)}

theorem space (s : SmoothProj n d Y) : Nonempty (Space (Param d) (copy Y)) := by
  obtain ⟨T⟩ := has_retreat s
  obtain ⟨M⟩ := make (compact s) T
  exact ⟨⟨compact s,M,has_chart s⟩⟩
end
end Route04.Geo
end

noncomputable section

namespace Route04.Diverge
open Set Function Filter MeasureTheory Area
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {P : Chart E X} {A B : E →L[ℝ] H} {x : H} {z : E}

section

def Tan (M : Geo.Projector X) (Y : H → H) := ∀ x ∈ X, M.p x (Y x) = Y x

def div (M : Geo.Projector X) (Y : H → H) (x : H) :=
  tr ((fderiv ℝ Y x).comp (M.p x))

def coord (P : Chart E X) (Y : H → H) (z : E) :=
  fderiv ℝ P.g (P.f z) (Y (P.f z))
variable {M : Geo.Projector X} {Y : H → H}

lemma cd_coord (P : Chart E X) (s : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (coord P Y) :=
  ((P.sg.fderiv_right (m:=∞) (by simp)).comp P.sf).clm_apply (s.comp P.sf)

lemma pushed (h : Tan M Y) (m : z ∈ P.U) :
    fderiv ℝ P.f z (coord P Y z) = Y (P.f z) := by
  obtain ⟨i,j⟩ := P.lands m
  have u := M.target P i j (Y (P.f z))
  rw [P.left m,h _ i] at u
  exact u

def lower (M : Geo.Projector X) (P : Chart E X) (z : E) :=
  (fderiv ℝ P.g (P.f z)).comp (M.p (P.f z))

lemma composite (M : Geo.Projector X) (m : z ∈ P.U) :
    (fderiv ℝ P.f z).comp (lower M P z) = M.p (P.f z) := by
  ext1 v
  obtain ⟨i,j⟩ := P.lands m
  have a := M.target P i j v
  rw [P.left m] at a
  exact a

lemma expand (M : Geo.Projector X) (m : z ∈ P.U) (B : E →L[ℝ] H) :
    fderiv ℝ jac (fderiv ℝ P.f z) B = P.rho z * tr ((lower M P z).comp B) := by
  apply vary (P.inject m)
  intro u v
  rw [ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,composite M m,
    inner_sub_right,← M.symm (P.lands m).1,M.tangent P m,sub_self]

lemma chart_formula (s : ContDiff ℝ ∞ Y) (h : Tan M Y) (m : z ∈ P.U) :
    tr (fderiv ℝ (P.rho • coord P Y) z) = P.rho z * div M Y (P.f z) := by
  have e : (fun y => fderiv ℝ P.f y (coord P Y y)) =ᶠ[𝓝 z] (Y ∘ P.f) :=
    (P.openU.eventually_mem m).mono (fun _ a => pushed h a)
  rw [product_d m (cd_coord P s),e.fderiv_eq,expand M m,
    fderiv_comp z (s.differentiable (by simp) _) (P.sf.differentiable (by simp) _),
    tr_swap (B:=lower M P z),ContinuousLinearMap.comp_assoc,composite M m]
  rfl
end

section
variable [MeasurableSpace E] [BorelSpace E]

lemma line_int {f : E → ℝ} (s : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (e : E) :
    Integrable (fun x => fderiv ℝ f x e) := by
  have a : HasCompactSupport (fun x => fderiv ℝ f x e) :=
    (k.fderiv ℝ).comp_left (g:=fun l : E →L[ℝ] ℝ => l e) rfl
  exact ((s.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y:=e))).integrable_of_hasCompactSupport a

lemma line_zero {f : E → ℝ} (s : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (e : E) :
    (∫ x, fderiv ℝ f x e) = 0 := by
  have w := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=volume) (f:=fun _ => (1:ℝ)) (g:=f) (v:=e)
    (by simp) (by simpa using line_int s k e)
    (by simpa using s.continuous.integrable_of_hasCompactSupport (μ:=volume) k)
    (fun _ _ => differentiableAt_const _) (fun _ _ => s.differentiable (by simp) _)
  simpa using w

lemma flat_zero {Y : E → E} (s : ContDiff ℝ ∞ Y) (k : HasCompactSupport Y) :
    (∫ x, tr (fderiv ℝ Y x)) = 0 := by
  let b := stdOrthonormalBasis ℝ E
  let F (i) := (innerSL ℝ (b i)) ∘ Y
  have r (i) : ContDiff ℝ ∞ (F i) := (innerSL ℝ (b i)).contDiff.comp s
  have h (i) : HasCompactSupport (F i) := k.comp_left (map_zero _)
  have g (x : E) :
      tr (fderiv ℝ Y x) = ∑ i, fderiv ℝ (F i) x (b i) := by
    rw [tr_inner]
    apply Finset.sum_congr rfl
    intro i _
    have a := (innerSL ℝ (b i)).hasFDerivAt.comp x
      (s.differentiable (by simp) x).hasFDerivAt
    rw [show fderiv ℝ (F i) x = _ from a.fderiv]
    rfl
  simp_rw [g]
  rw [integral_finsetSum _ (fun i _ => line_int (r i) (h i) (b i))]
  exact Finset.sum_eq_zero (fun i _ => line_zero (r i) (h i) (b i))
end
end Route04.Diverge
end

noncomputable section

namespace Route04.Area
open Set Function Filter MeasureTheory
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H}
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

namespace Volume
variable (v : Volume E X) (P : Chart E X)

instance : IsFiniteMeasure v.measure := v.finite

lemma restrict : v.measure.restrict P.target = P.localVolume := by
  ext S h
  rw [Measure.restrict_apply h,v.patch P _ (h.inter P.open_target.measurableSet)
    inter_subset_right (subset_univ _),← P.support h]

lemma integrate {g : X → F} (h : AEStronglyMeasurable g v.measure) :
    (∫ y in P.target, g y ∂v.measure) = ∫ x in P.U, P.rho x • g (P.param x) := by
  have k : AEStronglyMeasurable g P.localVolume := (v.restrict P) ▸ h.restrict
  rw [v.restrict P,Chart.localVolume,integral_map P.param_meas.aemeasurable k]
  have m : Measurable P.density := P.rho_cont.measurable.ennreal_ofReal
  have b : ∀ᵐ x ∂volume.restrict P.U, P.density x < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul m b _ P.openU.measurableSet]
  simp only [Chart.density,ENNReal.toReal_ofReal (P.rho_nn _)]

lemma supported {g : X → F} (h : AEStronglyMeasurable g v.measure)
    (z : ∀ y ∉ P.target, g y = 0) :
    (∫ y, g y ∂v.measure) = ∫ x in P.U, P.rho x • g (P.param x) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero z).symm.trans (v.integrate P h)
end Volume
end Route04.Area
end

noncomputable section

namespace Route04.Diverge
open Set Function Filter MeasureTheory Area
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {P : Chart E X} {A B : E →L[ℝ] H} {x : H} {z : E}
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
variable {M : Geo.Projector X} {Y : H → H}

section

lemma localization (k : IsCompact X) (s : ContDiff ℝ ∞ Y) (i : X ∩ tsupport Y ⊆ P.V) :
    ∃ Z : E → E, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧ tsupport Z ⊆ P.U ∧
      EqOn Z (P.rho • coord P Y) P.U := by
  have m : IsCompact (P.g '' (X ∩ tsupport Y)) :=
    (k.inter_right (isClosed_tsupport Y)).image P.sg.continuous
  have l : P.g '' (X ∩ tsupport Y) ⊆ P.U := by
    rintro _ ⟨y,hy,rfl⟩
    exact P.range ⟨hy.1,i hy⟩
  obtain ⟨a,r,c,b,e⟩ := cutoff m P.openU l
  let w := P.rho • coord P Y
  refine ⟨fun z => a z • w z,contDiff_iff_contDiffAt.mpr ?_,
    HasCompactSupport.of_support_subset_isCompact c (subset_closure.trans
      (tsupport_smul_subset_left a w)),(tsupport_smul_subset_left a w).trans b,?_⟩
  · intro z
    by_cases d : z ∈ tsupport a
    · exact r.contDiffAt.smul ((P.rho_smooth (b d)).smul (cd_coord P s).contDiffAt)
    · apply (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp d] with y hy
      rw [hy,Pi.zero_apply,zero_smul]
  · intro z hz
    change a z • (P.rho z • coord P Y z) = P.rho z • coord P Y z
    by_cases d : P.f z ∈ tsupport Y
    · have q : z ∈ P.g '' (X ∩ tsupport Y) :=
        ⟨P.f z,⟨(P.lands hz).1,d⟩,P.left hz⟩
      rw [(e z q).self_of_nhds,one_smul]
    · simp only [coord,image_eq_zero_of_notMem_tsupport d,map_zero,smul_zero]

lemma div_cont (M : Geo.Projector X) (s : ContDiff ℝ ∞ Y) : Continuous (div M Y) :=
  tr_cont.comp ((s.continuous_fderiv (by simp)).clm_comp M.cd.continuous)

lemma off (M : Geo.Projector X) (i : x ∉ tsupport Y) : div M Y x = 0 := by
  rw [div,fderiv_of_notMem_tsupport ℝ i]
  exact tr_zero

lemma chart_zero (v : Volume E X) (k : IsCompact X) (s : ContDiff ℝ ∞ Y)
    (h : Tan M Y) (i : X ∩ tsupport Y ⊆ P.V) :
    (∫ y, div M Y y.val ∂v.measure) = 0 := by
  obtain ⟨Z,r,c,b,e⟩ := localization k s i
  have a : ∀ y : X, y ∉ P.target → div M Y y.val = 0 :=
    fun y hy => off M (fun t => hy (i ⟨y.property,t⟩))
  rw [v.supported P (g:=fun y => div M Y y.val) ((div_cont M s).comp continuous_subtype_val).aestronglyMeasurable a,
    ← flat_zero r c,← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s:=P.U) (f:=fun z => tr (fderiv ℝ Z z)) (fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ (mt (@b z) hz),tr_zero])]
  apply setIntegral_congr_fun P.openU.measurableSet
  intro z hz
  have g : Z =ᶠ[𝓝 z] P.rho • coord P Y := (P.openU.eventually_mem hz).mono fun _ t => e t
  change P.rho z • div M Y (P.param z).val = tr (fderiv ℝ Z z)
  rw [P.param_eq hz,g.fderiv_eq,chart_formula s h hz,smul_eq_mul]
end

section

lemma Tan.scale (h : Tan M Y) (a : H → ℝ) :
    Tan M (fun x => a x • Y x) := by
  intro x hx
  rw [map_smul,h x hx]

lemma Tan.minus {Z : H → H} (h : Tan M Y) (g : Tan M Z) : Tan M (Y-Z) := by
  intro x hx
  rw [Pi.sub_apply,map_sub,h _ hx,g _ hx]

lemma cut {U V : Set H} (k : IsCompact X) (o : IsOpen U) (p : IsOpen V)
    (i : X ∩ tsupport Y ⊆ U ∪ V) (s : ContDiff ℝ ∞ Y) (h : Tan M Y) :
    ∃ Z : H → H, ContDiff ℝ ∞ Z ∧ Tan M Z ∧ X ∩ tsupport Z ⊆ U ∧ X ∩ tsupport (Y-Z) ⊆ V := by
  have c := (k.inter_right (isClosed_tsupport Y)).inter_right p.isClosed_compl
  have l : (X ∩ tsupport Y) ∩ Vᶜ ⊆ U := fun _ m => (i m.1).resolve_right m.2
  obtain ⟨a,r,_,b,g⟩ := cutoff c o l
  let Z := fun x => a x • Y x
  refine ⟨Z,r.smul s,h.scale a,fun _ m => b (tsupport_smul_subset_left a Y m.2),?_⟩
  rintro x ⟨hx,hy⟩
  by_contra w
  refine (show x ∉ tsupport (Y-Z) from notMem_tsupport_iff_eventuallyEq.mpr ?_) hy
  by_cases t : x ∈ tsupport Y
  · filter_upwards [g x ⟨⟨hx,t⟩,w⟩] with y eq
    change Y y - a y • Y y = 0
    rw [eq,one_smul,sub_self]
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp t] with y eq
    change Y y - a y • Y y = 0
    rw [eq,Pi.zero_apply,smul_zero,sub_self]

lemma div_diff (M : Geo.Projector X) {Z : H → H}
    (s : ContDiff ℝ ∞ Y) (r : ContDiff ℝ ∞ Z) (x : H) :
    div M (Y-Z) x = div M Y x - div M Z x := by
  rw [div,div,div,fderiv_sub (s.differentiable (by simp) _) (r.differentiable (by simp) _)]
  exact map_sub (LinearMap.trace ℝ H)
    ((fderiv ℝ Y x).comp (M.p x)).toLinearMap ((fderiv ℝ Z x).comp (M.p x)).toLinearMap

lemma int_diff (v : Volume E X) (k : IsCompact X) (M : Geo.Projector X)
    {Z : H → H} (s : ContDiff ℝ ∞ Y) (r : ContDiff ℝ ∞ Z) :
    (∫ x, div M (Y-Z) x.val ∂v.measure) = (∫ x, div M Y x.val ∂v.measure) -
      (∫ x, div M Z x.val ∂v.measure) := by
  letI := isCompact_iff_compactSpace.mp k
  have g {F : H → H} (d : ContDiff ℝ ∞ F) :
      Integrable (fun x : X => div M F x.val) v.measure :=
    ((div_cont M d).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [div_diff M s r]
  exact integral_sub (g s) (g r)
end

section

lemma finite (v : Volume E X) (k : IsCompact X) (q : Finset (Chart E X))
    (s : ContDiff ℝ ∞ Y) (h : Tan M Y) (i : X ∩ tsupport Y ⊆ ⋃ P ∈ q, P.V) :
    (∫ y, div M Y y.val ∂v.measure) = 0 := by
  induction q using Finset.induction_on generalizing Y with
  | empty =>
    have a (y : X) : div M Y y.val = 0 := off M (fun t => by
      have z := i ⟨y.property,t⟩
      simp at z)
    simp_rw [a,integral_zero]
  | @insert Q t _ ih =>
    rw [Finset.set_biUnion_insert] at i
    have b : IsOpen (⋃ P ∈ t, P.V) := isOpen_iUnion fun P => isOpen_iUnion fun _ => P.openV
    obtain ⟨Z,r,g,d,m⟩ := cut k Q.openV b i s h
    have l := ih (Y:=Y-Z) (s.sub r) (h.minus g) m
    rw [int_diff v k M s r,chart_zero v k r g d,sub_zero] at l
    exact l

theorem divergence (W : Geo.Space E X) (v : Volume E X) (s : ContDiff ℝ ∞ Y) (h : Tan W.M Y) :
    (∫ y, div W.M Y y.val ∂v.measure) = 0 := by
  have c : X ⊆ ⋃ P : Chart E X, P.V := by
    intro y hy
    obtain ⟨P,p⟩ := W.atlas ⟨y,hy⟩
    exact mem_iUnion.mpr ⟨P,p⟩
  obtain ⟨q,i⟩ := W.compact.elim_finite_subcover _ (fun P => P.openV) c
  exact finite v W.compact q s h (inter_subset_left.trans i)
end
end Route04.Diverge
end

noncomputable section

namespace Route04.Sweep

section
open OMA.S_wp_hodge_conjecture MeasureTheory Set Function Prism Cylinder
open VerifiedStokes.SimplexStokes
open scoped Classical ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}

def axis (E : Type) [Zero E] : ℝ × E := (1,0)

def Horizontal (η : AmbientForm (ℝ × E) j) :=
  ∀ x, ∀ v : Fin j → ℝ × E, ∀ i, v i = axis E → η x v = 0

lemma first_enough {η : AmbientForm (ℝ × E) (j+1)}
    (h : ∀ x v, η x (Matrix.vecCons (axis E) v) = 0) : Horizontal η := by
  have a (x) (v : Fin (j+1) → ℝ × E) (e : v 0 = axis E) : η x v = 0 := by
    have q : v = Matrix.vecCons (axis E) (Fin.tail v) := by
      funext i
      cases i using Fin.cases with
      | zero => exact e
      | succ _ => rfl
    rw [q,h]
  intro x v i hi
  by_cases zi : (0 : Fin (j+1)) = i
  · exact a x v (zi.symm ▸ hi)
  have u := a x (v ∘ Equiv.swap 0 i) (by simpa using hi)
  have b := (η x).toAlternatingMap.map_swap v zi
  change η x (v ∘ Equiv.swap 0 i) = -η x v at b
  rw [u] at b
  exact neg_eq_zero.mp b.symm
end

section
open MeasureTheory Set Filter Metric
open scoped Classical ContDiff Topology Interval
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def partialX (f : E × ℝ → F) (v : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ f v).comp (ContinuousLinearMap.inl ℝ E ℝ)
omit [FiniteDimensional ℝ E] in

theorem smooth_partialX {f : E × ℝ → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialX f) := by
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := h.fderiv_right (by simp)
  exact d.clm_comp contDiff_const

theorem parameter {f : E × ℝ → F} (h : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, f (y,t)) (∫ t in (0:ℝ)..1, partialX f (x,t)) x := by
  let _ := FiniteDimensional.proper ℝ E
  have c := (smooth_partialX h).continuous
  have ct (y : E) := h.continuous.comp (continuous_const (y := y) |>.prodMk
    (continuous_id (X := ℝ)))
  obtain ⟨C,bd⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn c.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F := fun y t => f (y,t))
    (F' := fun y t => partialX f (y,t)) (bound := fun _ => C)
    (closedBall_mem_nhds _ one_pos) (Eventually.of_forall fun y => (ct y).aestronglyMeasurable)
    ((ct x).intervalIntegrable _ _) (c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ?_ intervalIntegrable_const ?_
  · rw [uIoc_of_le (zero_le_one' ℝ)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact fun y hy => bd (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩
  exact Eventually.of_forall fun t y _ =>
    ((h.differentiable (by simp) (y,t)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t))

theorem smooth_parameter_nat (m : ℕ) {f : E × ℝ → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ m (fun y => ∫ t in (0:ℝ)..1, f (y,t)) := by
  induction m generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (parameter h x).continuousAt
  | succ m ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (parameter h x).differentiableAt,by simp,?_⟩
    have eq : fderiv ℝ (fun y => ∫ t in (0:ℝ)..1, f (y,t)) =
        fun x => ∫ t in (0:ℝ)..1, partialX f (x,t) := funext fun x => (parameter h x).fderiv
    rw [eq]
    exact ih (smooth_partialX h)

theorem smooth_parameter {f : E × ℝ → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, f (y,t)) :=
  contDiff_infty.mpr fun m => smooth_parameter_nat m h

theorem smooth_primitive {f : ℝ × E → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : ℝ × E => ∫ s in (0:ℝ)..x.1, f (s,x.2)) := by
  let g := fun p : (ℝ × E) × ℝ => p.1.1 • f (p.1.1 * p.2,p.1.2)
  have q : ContDiff ℝ ∞ g := by unfold g; fun_prop
  convert smooth_parameter q using 1
  funext x
  dsimp only [g]
  rw [intervalIntegral.integral_smul]
  by_cases z : x.1 = 0
  · simp [z]
  rw [intervalIntegral.integral_comp_mul_left (fun s => f (s,x.2)) z,
    mul_zero,mul_one,smul_inv_smul₀ z]
end

section
open OMA.S_wp_hodge_conjecture MeasureTheory Set Function Prism Cylinder

section
open VerifiedStokes.W863SimplexInterior
open scoped Classical ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {j : ℕ}

lemma by_values [FiniteDimensional ℝ E] {η : F → E [⋀^Fin j]→L[ℝ] ℂ}
    (h : ∀ v : Fin j → E, ContDiff ℝ ∞ (fun x => η x v)) : ContDiff ℝ ∞ η := by
  let b := Module.finBasis ℝ E
  let A : (E [⋀^Fin j]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin j → Fin (Module.finrank ℝ E)) → ℂ) :=
    LinearMap.pi fun v => (ContinuousAlternatingMap.apply ℝ E ℂ
      (fun i => b (v i))).toLinearMap
  have inj : Function.Injective A := by
    intro f g he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply Module.Basis.ext_alternating b
    exact fun v _ => congrFun he v
  have smooth : ContDiff ℝ ∞ (A ∘ η) := contDiff_pi.mpr fun v => h (fun i => b (v i))
  have hleft := LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr inj)
  have eq : η = A.leftInverse.toContinuousLinearMap ∘ (A ∘ η) := by
    funext x
    exact (LinearMap.congr_fun hleft (η x)).symm
  rw [eq]
  exact A.leftInverse.toContinuousLinearMap.contDiff.comp smooth

def drag (f : E → F) (η : AmbientForm F j) : AmbientForm E j :=
  fun x => (η (f x)).compContinuousLinearMap (fderiv ℝ f x)

lemma drag_apply (f : E → F) (η : AmbientForm F j) (x : E) (v : Fin j → E) :
    drag f η x v = η (f x) (fun i => fderiv ℝ f x (v i)) := rfl

lemma drag_comp {f : E → F} {g : F → G} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (η : AmbientForm G j) : drag f (drag g η) = drag (g ∘ f) η := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [drag_apply,drag_apply,drag_apply,fderiv_comp x (hg.differentiable (by simp) _)
    (hf.differentiable (by simp) _)]
  rfl

lemma cd_drag [FiniteDimensional ℝ E] {f : E → F} {η : AmbientForm F j}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (drag f η) := by
  apply by_values
  intro v
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact Route04.eval_smooth (v := fun x i => fderiv ℝ f x (v i)) (hη.comp hf)
    (fun _ => d.clm_apply contDiff_const)

lemma cd_d {η : AmbientForm E j} (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (extDeriv η) := by
  have d : ContDiff ℝ ∞ (fderiv ℝ η) := hη.fderiv_right (by simp)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ (n := j)).contDiff.comp d

lemma d_drag {f : E → F} {η : AmbientForm F j}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η) :
    extDeriv (drag f η) = drag f (extDeriv η) := by
  funext x
  exact extDeriv_pullback (hη.differentiable (by simp) _) (hf.contDiffAt (x := x))
    (by simp; decide)

lemma read_act {f : C(E,F)} (hf : ContDiff ℝ ∞ f) (η : AmbientForm F j)
    {c : Chain j E} (hc : IsSmoothChain c) :
    readForm η (act j f c) = readForm (drag f η) c := by
  rw [← expand c,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨g,hg,he⟩ := hc s (Finsupp.mem_support_iff.mp hs)
  have dg := contDiff_infty.mpr hg
  have a : ∀ t, (f ∘ g) (affine t) = f.comp s t := fun t => congrArg f (he t)
  rw [map_smul,map_smul,map_smul,act_point,read_point,read_point,
    compute _ _ _ (hf.comp dg) a,compute _ _ _ dg he]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [drag_apply,fderiv_comp x (hf.differentiable (by simp) _) (dg.differentiable (by simp) _)]
  rfl
end

section
open VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SimplexSlice
open VerifiedStokes.W863PrismCoordinates VerifiedStokes.SmoothReduction
open scoped Classical ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}

lemma smooth_face {s : Simplex (j+1) E} (hs : IsSmoothSimplex s) (i : Fin (j+2)) :
    IsSmoothSimplex (simplexFace s i) := by
  obtain ⟨g,hg,he⟩ := hs
  let P := fun u : Param j => fun l : Fin (j+1) => fullPush i.succAbove u l.succ
  have cp (r : ℕ) : ContDiff ℝ r P := contDiff_pi.mpr fun l =>
    (contDiff_apply ℝ ℝ l.succ).comp (smooth_fullPush i.succAbove r)
  refine ⟨g ∘ P,fun r => (hg r).comp (cp r),?_⟩
  intro t
  have pe : P (affine t) = affine (_root_.stdSimplex.map i.succAbove t) :=
    funext fun l => congrFun (fullPush_affine i.succAbove t) l.succ
  change g (P (affine t)) = _
  rw [pe]
  exact he _

lemma smooth_edge {c : Chain (j+1) E} (hc : IsSmoothChain c) :
    IsSmoothChain (boundary j c) := by
  apply (mem_smooth _).mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul,boundary_point]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact Finsupp.single_mem_supported ℚ 1 (smooth_face (hc s (Finsupp.mem_support_iff.mp hs)) i)
open VerifiedStokes.SimplexStokes in

lemma integrable_plot {η : AmbientForm E j} (hη : ContDiff ℝ ∞ η) {g : Param j → E}
    (hg : ContDiff ℝ ∞ g) :
    IntegrableOn (fun x => η (g x) (fun i => fderiv ℝ g x (basisVec i))) (Domain j) := by
  have d : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have c := Route04.eval_smooth (v := fun x i => fderiv ℝ g x (basisVec i))
    (hη.comp hg) (fun _ => d.clm_apply contDiff_const)
  exact c.continuous.continuousOn.integrableOn_compact (compact_domain _)

lemma read_sub {η θ : AmbientForm E j} (hη : ContDiff ℝ ∞ η) (hθ : ContDiff ℝ ∞ θ)
    {c : Chain j E} (hc : IsSmoothChain c) :
    readForm (η-θ) c = readForm η c - readForm θ c := by
  rw [← expand c,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨g,hg,he⟩ := hc s (Finsupp.mem_support_iff.mp hs)
  have dg := contDiff_infty.mpr hg
  rw [map_smul,map_smul,map_smul,← smul_sub,read_point,read_point,read_point,
    compute _ _ _ dg he,compute _ _ _ dg he,compute _ _ _ dg he,
    ← integral_sub (integrable_plot hη dg) (integrable_plot hθ dg)]
  rfl
end

section
open scoped Classical ContDiff Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}

section

lemma Horizontal.vertical {η : AmbientForm (ℝ × E) j} (h : Horizontal η)
    (s : ContDiff ℝ ∞ η) (x) (v : Fin j → ℝ × E) :
    extDeriv η x (Matrix.vecCons (axis E) v) = fderiv ℝ (fun p => η p v) x (axis E) := by
  let m := Matrix.vecCons (axis E) v
  rw [extDeriv_apply (s.differentiable (by simp) _),Fin.sum_univ_succ]
  have tail : (0 : Fin (j+1)).removeNth m = v := rfl
  change (-1:ℤ)^(0 : Fin (j+1)).val • fderiv ℝ (fun p => η p ((0 : Fin (j+1)).removeNth m)) x (m 0)
    + (∑ i : Fin j, (-1:ℤ)^i.succ.val •
      fderiv ℝ (fun p => η p (i.succ.removeNth m)) x (m i.succ)) = _
  rw [tail,Fin.val_zero,pow_zero,one_smul,show m 0 = axis E from rfl]
  suffices h0 : ∀ i : Fin j, (fun p => η p (i.succ.removeNth m)) = (fun _ => (0:ℂ)) by
    have d0 : fderiv ℝ (fun _ : ℝ × E => (0:ℂ)) x = 0 := (hasFDerivAt_const _ _).fderiv
    simp only [h0,d0,zero_apply,smul_zero,Finset.sum_const_zero,add_zero]
  intro i
  let k : Fin j := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have g : k.castSucc < i.succ := Nat.succ_pos _
  funext p
  apply h _ _ k
  change m (i.succ.succAbove k) = _
  rw [Fin.succAbove_of_castSucc_lt _ _ g]
  rfl

lemma time_deriv {η : AmbientForm (ℝ × E) j} (s : ContDiff ℝ ∞ η)
    (t : ℝ) (x : E) (v : Fin j → ℝ × E) :
    HasDerivAt (fun u => η (u,x) v) (fderiv ℝ (fun p => η p v) (t,x) (axis E)) t := by
  have h : ContDiff ℝ ∞ (fun p => η p v) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ v).contDiff.comp s
  exact ((h.differentiable (by simp) (t,x)).hasFDerivAt.comp t
    (hasFDerivAt_prodMk_left t x)).hasDerivAt

def insertTime (η : AmbientForm (ℝ × E) (j+1)) : AmbientForm (ℝ × E) j :=
  fun x => (η x).curryLeft (axis E)

lemma cd_insert {η : AmbientForm (ℝ × E) (j+1)} (s : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (insertTime η) := by
  let C := (ContinuousAlternatingMap.curryLeftLI
    (𝕜 := ℝ) (E := ℝ × E) (F := ℂ) (n := j)).toContinuousLinearMap
  exact (C.contDiff.comp s).clm_apply contDiff_const

def primitive (η : AmbientForm (ℝ × E) (j+1)) : AmbientForm (ℝ × E) j :=
  fun p => ∫ t in (0:ℝ)..p.1, insertTime η (t,p.2)

lemma cd_primitive [FiniteDimensional ℝ E] {η : AmbientForm (ℝ × E) (j+1)} (s : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (primitive η) := smooth_primitive (cd_insert s)

lemma primitive_eval {η : AmbientForm (ℝ × E) (j+1)} (s : ContDiff ℝ ∞ η)
    (t : ℝ) (x : E) (v : Fin j → ℝ × E) :
    primitive η (t,x) v = ∫ u in (0:ℝ)..t, η (u,x) (Matrix.vecCons (axis E) v) := by
  have c : Continuous (fun u => insertTime η (u,x)) :=
    (cd_insert s).continuous.comp (continuous_id.prodMk continuous_const)
  exact ((ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ v).intervalIntegral_comp_comm
    (c.intervalIntegrable (0:ℝ) t)).symm

lemma primitive_horizontal {η : AmbientForm (ℝ × E) (j+1)} (s : ContDiff ℝ ∞ η) :
    Horizontal (primitive η) := by
  rintro ⟨t,x⟩ v i hi
  rw [primitive_eval s]
  have eq (u : ℝ) : η (u,x) (Matrix.vecCons (axis E) v) = 0 :=
    (η (u,x)).map_eq_zero_of_eq _ (i := i.succ) (j := 0) hi (Fin.succ_ne_zero _)
  simp only [eq,intervalIntegral.integral_zero]

lemma primitive_vertical [FiniteDimensional ℝ E] {η : AmbientForm (ℝ × E) (j+1)}
    (s : ContDiff ℝ ∞ η) (p : ℝ × E) (v : Fin j → ℝ × E) :
    extDeriv (primitive η) p (Matrix.vecCons (axis E) v) =
      η p (Matrix.vecCons (axis E) v) := by
  obtain ⟨t,x⟩ := p
  rw [(primitive_horizontal s).vertical (cd_primitive s)]
  apply (time_deriv (cd_primitive s) t x v).unique
  simp only [primitive_eval s]
  have c : Continuous (fun u => η (u,x) (Matrix.vecCons (axis E) v)) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ _).continuous.comp
      (s.continuous.comp (continuous_id.prodMk continuous_const))
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt
end

section

lemma d_sub {η θ : AmbientForm E j} (a : ContDiff ℝ ∞ η) (b : ContDiff ℝ ∞ θ) :
    extDeriv (η-θ) = extDeriv η - extDeriv θ := by
  apply eq_sub_iff_add_eq.mpr
  funext x
  rw [Pi.add_apply,← extDeriv_add (ω₁ := η-θ) ((a.sub b).differentiable (by simp) x)
    (b.differentiable (by simp) x),sub_add_cancel]

def endForm (t : ℝ) (η : AmbientForm (ℝ × E) j) : AmbientForm E j :=
  drag (fun x => (t,x)) η

def flat (v : Fin j → E) : Fin j → ℝ × E := fun i => (0,v i)

lemma end_eval (t : ℝ) (η : AmbientForm (ℝ × E) j) (x : E) (v : Fin j → E) :
    endForm t η x v = η (t,x) (flat v) := by
  rw [endForm,drag_apply,(hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).fderiv]
  rfl

def sweep (η : AmbientForm (ℝ × E) (j+1)) : AmbientForm E j := endForm 1 (primitive η)

lemma sweep_eval {η : AmbientForm (ℝ × E) (j+1)} (s : ContDiff ℝ ∞ η) (x : E)
    (v : Fin j → E) :
    sweep η x v = ∫ t in (0:ℝ)..1, η (t,x) (Matrix.vecCons (axis E) (flat v)) := by
  rw [sweep,end_eval,primitive_eval s]

lemma cd_sweep [FiniteDimensional ℝ E] {η : AmbientForm (ℝ × E) (j+1)}
    (s : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (sweep η) :=
  cd_drag (contDiff_const.prodMk contDiff_id) (cd_primitive s)

lemma zero_end (η : AmbientForm (ℝ × E) (j+1)) : endForm 0 (primitive η) = 0 := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [end_eval]
  simp [primitive]

def residue (η : AmbientForm (ℝ × E) (j+1)) : AmbientForm (ℝ × E) (j+1) :=
  η - extDeriv (primitive η)
variable [FiniteDimensional ℝ E] {η : AmbientForm (ℝ × E) (j+1)}

lemma cd_residue (s : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (residue η) :=
  s.sub (cd_d (cd_primitive s))

lemma hor_residue (s : ContDiff ℝ ∞ η) : Horizontal (residue η) := by
  apply first_enough
  intro x v
  change η x _ - extDeriv (primitive η) x _ = 0
  rw [primitive_vertical s,sub_self]

lemma d_residue (s : ContDiff ℝ ∞ η) : extDeriv (residue η) = extDeriv η := by
  rw [residue,d_sub s (cd_d (cd_primitive s)),
    extDeriv_extDeriv (cd_primitive s) (by simp; decide),sub_zero]

lemma endpoint_difference (s : ContDiff ℝ ∞ η) :
    sweep (extDeriv η) = endForm 1 (residue η) - endForm 0 (residue η) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  change sweep (extDeriv η) x v =
    endForm 1 (residue η) x v - endForm 0 (residue η) x v
  rw [sweep_eval (cd_d s),end_eval,end_eval]
  have c : Continuous (fun t => extDeriv η (t,x) (Matrix.vecCons (axis E) (flat v))) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ _).continuous.comp
      ((cd_d s).continuous.comp (continuous_id.prodMk continuous_const))
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => residue η (t,x) (flat v)) ?_ (c.intervalIntegrable _ _)
  intro t _
  rw [← d_residue s,(hor_residue s).vertical (cd_residue s)]
  exact time_deriv (cd_residue s) _ _ _

lemma d_sweep (s : ContDiff ℝ ∞ η) :
    extDeriv (sweep η) = endForm 1 η - endForm 0 η - sweep (extDeriv η) := by
  have eq (t : ℝ) : endForm t (residue η) =
      endForm t η - extDeriv (endForm t (primitive η)) := by
    rw [endForm,endForm,endForm,d_drag (f := fun x : E => (t,x)) (by fun_prop) (cd_primitive s)]
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  have z : extDeriv (0 : AmbientForm E j) = 0 := by
    funext x
    have b : fderiv ℝ (0 : AmbientForm E j) x = 0 := (hasFDerivAt_const _ _).fderiv
    rw [extDeriv,b]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ)
  rw [endpoint_difference s,eq,eq,zero_end,z,sweep]
  abel
end
end
end
end Route04.Sweep
end

noncomputable section

namespace Route04.Wedge
open OMA.S_wp_hodge_conjecture ContinuousAlternatingMap Set Function
open scoped Classical BigOperators ContDiff Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q n : ℕ}

section

abbrev Alt (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (j : ℕ) :=
  V [⋀^Fin j]→L[ℝ] ℂ

abbrev alt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    (E →L[ℝ] Alt E j) →L[ℝ] Alt E (j+1) :=
  alternatizeUncurryFinCLM ℝ E ℂ

abbrev cur (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    Alt E (j+1) →L[ℝ] E →L[ℝ] Alt E j :=
  curryLeftLI.toContinuousLinearMap

private lemma anti {G K : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : (E →L[ℝ] F) →L[ℝ] G) (U : (E →L[ℝ] G) →L[ℝ] K)
    (h : ∀ Z : E →L[ℝ] E →L[ℝ] F, (∀ x y, Z x y = Z y x) → U (T.comp Z) = 0)
    (A : E →L[ℝ] E →L[ℝ] F) : U (T.comp A) = - U (T.comp A.flip) := by
  have sym : ∀ x y, (A+A.flip) x y = (A+A.flip) y x := fun x y => add_comm (A x y) (A y x)
  have hz := h (A+A.flip) sym
  rwa [ContinuousLinearMap.comp_add,map_add,add_eq_zero_iff_eq_neg] at hz

lemma swap (A : E →L[ℝ] E →L[ℝ] Alt E p) :
    alt E (p+1) ((alt E p).comp A) =
      -alt E (p+1) ((alt E p).comp A.flip) :=
  anti (alt E p) (alt E (p+1)) (fun _ h =>
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric h) A

lemma cur_alt_zero (A : E →L[ℝ] Alt E 0) (x : E) :
    (alt E 0 A).curryLeft x = A x := by
  apply ContinuousAlternatingMap.ext
  intro v
  change alternatizeUncurryFin A (Matrix.vecCons x v) = A x v
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero]
  rfl

lemma cur_alt (A : E →L[ℝ] Alt E (p+1)) (x : E) :
    (alt E (p+1) A).curryLeft x =
      A x - alt E p (((cur E p).flip x).comp A) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.sub_apply]
  change alternatizeUncurryFin A (Matrix.vecCons x v) = A x v -
    alternatizeUncurryFin (((cur E p).flip x).comp A) v
  rw [alternatizeUncurryFin_apply,alternatizeUncurryFin_apply,Fin.sum_univ_succ,
      Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have R : i.succ.removeNth (Matrix.vecCons x v) = Matrix.vecCons x (i.removeNth v) :=
    Fin.cons_comp_succ_succAbove x v i
  rw [R,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Matrix.cons_val_succ]
  rfl
end

section
open Sweep

def radial (u : ℝ × E) : E := u.1 • u.2

lemma cd_radial : ContDiff ℝ ∞ (radial (E := E)) := contDiff_fst.smul contDiff_snd

def prim (a : AmbientForm E (p+1)) : AmbientForm E p := sweep (drag radial a)

lemma cd_prim [FiniteDimensional ℝ E] {a : AmbientForm E (p+1)} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (prim a) := cd_sweep (cd_drag cd_radial ha)

lemma drag_id (a : AmbientForm E p) : drag id a = a := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [drag_apply,fderiv_id]
  rfl

lemma drag_const (a : AmbientForm E (p+1)) (y : E) : drag (fun _ : E => y) a = 0 := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [drag_apply,(hasFDerivAt_const _ _).fderiv]
  exact (a y).map_coord_zero 0 rfl

lemma ends (a : AmbientForm E p) (t : ℝ) :
    endForm t (drag radial a) = drag (fun x => t • x) a :=
  drag_comp (contDiff_const.prodMk contDiff_id) cd_radial a

def Rad (U : Set E) : Prop := ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ U, t • x ∈ U

def ClosedOn (U : Set E) (a : AmbientForm E p) : Prop := ∀ x ∈ U, extDeriv a x = 0

lemma d_prim [FiniteDimensional ℝ E] {U : Set E} (hU : Rad U)
    {a : AmbientForm E (p+1)} (ha : ContDiff ℝ ∞ a) (h : ClosedOn U a) :
    EqOn (extDeriv (prim a)) a U := by
  rw [prim,d_sweep (cd_drag cd_radial ha),ends a,ends a,
    show (fun x : E => (1:ℝ) • x) = id by funext x; simp,
    show (fun x : E => (0:ℝ) • x) = fun _ => (0:E) by funext x; simp,
    drag_id,drag_const,sub_zero,d_drag cd_radial ha]
  intro x hx
  rw [Pi.sub_apply]
  suffices t : sweep (drag radial (extDeriv a)) x = 0 by rw [t,sub_zero]
  apply ContinuousAlternatingMap.ext
  intro w
  rw [sweep_eval (cd_drag cd_radial (cd_d ha))]
  change _ = (0:ℂ)
  trans ∫ _t in (0:ℝ)..1, (0:ℂ)
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [drag_apply,show radial (t,x) = t • x from rfl,h _ (hU t ht x hx)]
    rfl
  · simp
end

section
open Sweep VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open VerifiedStokes.W863BernsteinNatural

lemma zero_mem (n : ℕ) : (0 : Param n) ∈ Domain n := by
  exact ⟨fun i => le_rfl, by simp⟩
end
end Route04.Wedge
end

noncomputable section

namespace Route04.Cap
open OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863WordSubdivision hiding boundary
open Weighted Set Function
open scoped Classical BigOperators Topology
variable {D E F : Type} {j k p δ : ℕ} {s t r ε : ℝ}

section
open Prism VerifiedStokes.W863AffineWords VerifiedStokes.SmoothReduction
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {n : ℕ}
omit [NormedSpace ℝ E] in

lemma edge_in {b : Chain (j+1) E} (h : ChainIn U b) :
    ChainIn U (boundary j b) := by
  apply allowed_iff.mp
  rw [← expand b,map_sum]
  apply Submodule.sum_mem
  intro v hv
  rw [map_smul,boundary_point]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (point_allowed fun _ => h v (Finsupp.mem_support_iff.mp hv) _)
end

section
open Prism VerifiedStokes.SmoothReduction
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℚ F]
    {U : Set E} {n : ℕ}

lemma smooth_single {v : Simplex n E} (hv : IsSmoothSimplex v) : IsSmoothChain (point v) :=
  (mem_smooth _).mp (Finsupp.single_mem_supported ℚ 1 hv)

lemma factor_through {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (T : Submodule ℚ A)
    (d : A →ₗ[ℚ] B) (L : A →ₗ[ℚ] F) (kill : ∀ x ∈ T, d x = 0 → L x = 0) :
    ∃ M : B →ₗ[ℚ] F, ∀ x ∈ T, M (d x) = L x := by
  let b := d.comp T.subtype
  obtain ⟨r,h⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  let f := L.comp (T.subtype.comp r)
  obtain ⟨M,g⟩ := f.exists_extend
  refine ⟨M,?_⟩
  intro x hx
  let y : T := ⟨x,hx⟩
  let t := b.rangeRestrict y
  have e : d (r t).val = d x := congrArg Subtype.val (LinearMap.congr_fun h t)
  have w := kill _ (T.sub_mem (r t).property hx) (by rw [map_sub,e,sub_self])
  rw [map_sub,sub_eq_zero] at w
  exact (LinearMap.congr_fun g t).trans w
end
end Route04.Cap
end

noncomputable section

namespace Route04.Wedge
open OMA.S_wp_hodge_conjecture ContinuousAlternatingMap Set Function
open scoped Classical BigOperators ContDiff Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q n : ℕ}
open Sweep VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open VerifiedStokes.W863BernsteinNatural

section

def model (n : ℕ) : Simplex n (Param n) :=
  ⟨affine, continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val⟩

structure Plot (s : Simplex n E) (g : Param n → E) : Prop where
  cd : ContDiff ℝ ∞ g
  at_simplex : ∀ t, g (affine t) = s t
variable {s : Simplex n E} {g : Param n → E}

lemma Plot.smooth (h : Plot s g) : IsSmoothSimplex s :=
  ⟨g,contDiff_infty.mp h.cd,h.at_simplex⟩

lemma chosen (hs : IsSmoothSimplex s) : Plot s (simplexExtension s) := by
  rw [simplexExtension,dif_pos hs]
  exact ⟨contDiff_infty.mpr hs.choose_spec.1,hs.choose_spec.2⟩

lemma Plot.maps (h : Plot s g) {U : Set E} (u : ∀ t, s t ∈ U) :
    MapsTo g (Domain n) U := by
  intro x hx
  have he := h.at_simplex (bary x hx)
  rw [affine_bary] at he
  rw [he]
  exact u _
open Cap

theorem read_eq {a b : AmbientForm E n} {U : Set E} (h : EqOn a b U)
    (u : ∀ t, s t ∈ U) (hs : IsSmoothSimplex s) : simple a s = simple b s := by
  have z := chosen hs
  rw [compute _ _ _ z.cd z.at_simplex,compute _ _ _ z.cd z.at_simplex]
  apply MeasureTheory.setIntegral_congr_fun (closed_domain _).measurableSet
  intro x hx
  dsimp only
  rw [h (z.maps u hx)]
end

section
open Cap Prism MeasureTheory

lemma nonempty_domain (n : ℕ) : (interior (Domain n)).Nonempty := by
  let s : Set (Param n) := {x | ∀ i, 0 < x i} ∩ {x | (∑ i, x i) < 1}
  have hs : IsOpen s := by
    apply IsOpen.inter
    · rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    · exact isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply _) continuous_const
  have sub : s ⊆ Domain n := fun _ h => ⟨fun i => (h.1 i).le,h.2.le⟩
  refine ⟨fun _ => ((n:ℝ)+1)⁻¹,interior_maximal sub hs ?_⟩
  refine ⟨fun _ => by positivity,?_⟩
  change (∑ _i : Fin n, ((n:ℝ)+1)⁻¹) < 1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← div_eq_mul_inv]
  exact (div_lt_one (by positivity : 0 < (n:ℝ)+1)).mpr (lt_add_one _)
end
end Route04.Wedge
end

noncomputable section

namespace Route04.Area
open Set Function Filter MeasureTheory
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H}

section
variable {Z : Set H} {a : E × H → H}

lemma uniform {p : E × H → Prop} {x : E} (k : IsCompact Z)
    (h : ∀ y ∈ Z, ∀ᶠ z in 𝓝 (x,y), p z) :
    ∀ᶠ t in 𝓝 x, ∀ y ∈ Z, p (t,y) := by
  obtain ⟨U,V,o,_,u,v,i⟩ := generalized_tube_lemma (isCompact_singleton (x:=x)) k
    (isOpen_interior (s:={z | p z})) (by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      change t = x at ht
      subst t
      exact mem_interior_iff_mem_nhds.mpr (h _ hy))
  filter_upwards [o.mem_nhds (u (mem_singleton x))] with t ht y hy
  exact interior_subset (i (show (t,y) ∈ U ×ˢ V from ⟨ht,v hy⟩))

def part (a : E × H → H) (t : E) := fun y => a (t,y)

lemma smooth_part (s : ContDiff ℝ ∞ a) (t : E) : ContDiff ℝ ∞ (part a t) :=
  s.comp (contDiff_const.prodMk contDiff_id)

lemma smooth_diff (s : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun z : E × H => fderiv ℝ (part a z.1) z.2) := by
  have e (z : E × H) : fderiv ℝ (part a z.1) z.2 =
      (fderiv ℝ a z).comp (ContinuousLinearMap.inr ℝ E H) := by
    have k : HasFDerivAt (fun y : H => (z.1,y)) (ContinuousLinearMap.inr ℝ E H) z.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact ((s.differentiable (by simp) z).hasFDerivAt.comp z.2 k).fderiv
  simp_rw [e]
  exact (s.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const

structure Small (f : H → H) : Prop where
  smooth : ContDiff ℝ ∞ f
  close : ∀ x, ‖fderiv ℝ f x - 1‖ < 1/2
  unit : ∀ x, IsUnit (fderiv ℝ f x)

lemma small (s : ContDiff ℝ ∞ a) (e : part a 0 = id) (k : IsCompact Z)
    (h : ∀ t, EqOn (part a t) id Zᶜ) :
    ∀ᶠ t in 𝓝 (0:E), Small (part a t) := by
  letI := FiniteDimensional.complete ℝ H
  have g : ∀ y ∈ Z, ∀ᶠ z : E × H in 𝓝 (0,y),
      ‖fderiv ℝ (part a z.1) z.2 - 1‖ < 1/2 ∧ IsUnit (fderiv ℝ (part a z.1) z.2) := by
    intro y _
    apply (smooth_diff s).continuous.continuousAt.eventually (p:=fun b => ‖b-1‖ < 1/2 ∧ IsUnit b)
    change ∀ᶠ b : H →L[ℝ] H in 𝓝 (fderiv ℝ (part a 0) y), _
    rw [e,fderiv_id]
    have o : IsOpen {b : H →L[ℝ] H | ‖b-1‖ < 1/2 ∧ IsUnit b} :=
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter Units.isOpen
    exact o.mem_nhds (by change ‖(1:H →L[ℝ] H)-1‖ < 1/2 ∧ IsUnit (1:H →L[ℝ] H); simp)
  filter_upwards [uniform k g] with t ht
  have b (x : H) : ‖fderiv ℝ (part a t) x - 1‖ < 1/2 ∧ IsUnit (fderiv ℝ (part a t) x) := by
    by_cases i : x ∈ Z
    · exact ht _ i
    have v : part a t =ᶠ[𝓝 x] id := (k.isClosed.isOpen_compl.eventually_mem i).mono fun _ y => h t y
    rw [v.fderiv_eq,fderiv_id]
    change ‖(1:H →L[ℝ] H)-1‖ < 1/2 ∧ IsUnit (1:H →L[ℝ] H)
    simp
  exact ⟨smooth_part s _,fun x => (b x).1,fun x => (b x).2⟩
end

section
open scoped NNReal
variable {f : H → H}

lemma Small.approx (h : Small f) :
    ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℝ H : H →L[ℝ] H) univ (1/2:ℝ≥0) := by
  intro x _ y _
  have b (v : H) (_ : v ∈ (univ : Set H)) :
      ‖fderiv ℝ f v - (1:H →L[ℝ] H)‖ ≤ ((1/2:ℝ≥0):ℝ) := by
    simpa using (h.close v).le
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le'
    (fun v _ => h.smooth.differentiable (by simp) v) b (mem_univ y) (mem_univ x)

lemma Small.inverse (h : Small f) :
    ∃ g : H → H, ContDiff ℝ ∞ g ∧ LeftInverse g f ∧ RightInverse g f := by
  letI := FiniteDimensional.complete ℝ H
  have c : Subsingleton H ∨ (1/2:ℝ≥0) < ‖(ContinuousLinearMap.id ℝ H)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial H with i|i
    · exact Or.inl i
    · right
      rw [ContinuousLinearMap.nnnorm_id,inv_one]
      norm_num
  let T := h.approx.toHomeomorph f c
  have e : (⇑T) = f := rfl
  refine ⟨T.symm,contDiff_iff_contDiffAt.mpr ?_,T.left_inv,T.right_inv⟩
  intro y
  let x := T.symm y
  let L := ContinuousLinearEquiv.unitsEquiv ℝ H (h.unit x).unit
  apply T.toOpenPartialHomeomorph.contDiffAt_symm (f₀':=L) (mem_univ y)
  · exact (h.smooth.differentiable (by simp) x).hasFDerivAt
  · exact h.smooth.contDiffAt
end

section

structure Bump (P : Chart E X) where
  a : E → ℝ
  b : H → ℝ
  sa : ContDiff ℝ ∞ a
  sb : ContDiff ℝ ∞ b
  ca : HasCompactSupport a
  cb : HasCompactSupport b
  inU : tsupport a ⊆ P.U
  inV : tsupport b ⊆ P.V
  plateau : ∀ u ∈ tsupport a, b (P.f u) = 1

namespace Bump
variable {P : Chart E X} (L : Bump P)

lemma exists_at {u} (h : u ∈ P.U) :
    ∃ M : Bump P, ∀ᶠ x in 𝓝 u, M.a x = 1 := by
  obtain ⟨a,sa,ca,ia,e⟩ := cutoff isCompact_singleton P.openU (singleton_subset_iff.mpr h)
  obtain ⟨b,sb,cb,ib,g⟩ := cutoff (ca.image P.sf.continuous) P.openV
    (by rintro _ ⟨x,hx,rfl⟩; exact (P.lands (ia hx)).2)
  exact ⟨⟨a,b,sa,sb,ca,cb,ia,ib,fun x hx =>
    (g _ (mem_image_of_mem _ hx)).self_of_nhds⟩,e u (mem_singleton _)⟩

def step (z : E × E) := z.2 + L.a z.2 • z.1

def coeff (y : H) := L.b y * L.a (P.g y)

def slide (z : E × H) :=
  z.2 + (P.f (P.g z.2 + L.coeff z.2 • z.1) - P.f (P.g z.2))

lemma coeff_smooth : ContDiff ℝ ∞ L.coeff := L.sb.mul (L.sa.comp P.sg)

lemma step_smooth : ContDiff ℝ ∞ L.step :=
  contDiff_snd.add ((L.sa.comp contDiff_snd).smul contDiff_fst)

lemma slide_smooth : ContDiff ℝ ∞ L.slide := by
  have a : ContDiff ℝ ∞ (fun z : E × H => P.g z.2) := P.sg.comp contDiff_snd
  exact contDiff_snd.add ((P.sf.comp (a.add ((L.coeff_smooth.comp contDiff_snd).smul
    contDiff_fst))).sub (P.sf.comp a))

lemma step_zero : part L.step 0 = id := by ext1 x; simp [part,step]

lemma slide_zero : part L.slide 0 = id := by ext1 x; simp [part,slide]

lemma step_out (t : E) : EqOn (part L.step t) id (tsupport L.a)ᶜ := by
  intro u hu
  simp [part,step,image_eq_zero_of_notMem_tsupport hu]

lemma slide_out (t : E) : EqOn (part L.slide t) id (tsupport L.b)ᶜ := by
  intro u hu
  simp [part,slide,coeff,image_eq_zero_of_notMem_tsupport hu]

lemma both : ∀ᶠ t in 𝓝 (0:E), Small (part L.step t) ∧ Small (part L.slide t) :=
  (small L.step_smooth L.step_zero L.ca L.step_out).and
    (small L.slide_smooth L.slide_zero L.cb L.slide_out)

lemma of_chart {u} (h : u ∈ P.U) (t : E) :
    L.slide (t,P.f u) = P.f (L.step (t,u)) := by
  have a : L.coeff (P.f u) = L.a u := by
    rw [coeff,P.left h]
    by_cases hx : u ∈ tsupport L.a
    · rw [L.plateau u hx,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  change P.f u + (P.f (P.g (P.f u) + L.coeff (P.f u) • t) - P.f (P.g (P.f u))) = _
  rw [a,P.left h,add_comm,sub_add_cancel]
  rfl
end Bump
end

section
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

namespace Bump
variable {P : Chart E X} (L : Bump P)

def ratio (z : E × E) : ℝ :=
  if z.2 ∈ P.U then
    jac (fderiv ℝ (part L.step z.1) z.2) * P.rho (L.step z) / P.rho z.2
  else 1

def weight (z : E × H) : ℝ :=
  1 + L.b z.2 * (L.ratio (z.1,P.g z.2) - 1)

lemma jac_id : jac (1:E →L[ℝ] E) = 1 := by
  change (LinearMap.id : E →ₗ[ℝ] E).normDet = 1
  exact LinearMap.normDet_id

lemma ratio_zero (u : E) : L.ratio (0,u) = 1 := by
  rw [ratio]
  split_ifs with h
  · change jac (fderiv ℝ (part L.step 0) u) * P.rho (part L.step 0 u) / P.rho u = _
    rw [L.step_zero,fderiv_id]
    exact (show jac (1:E →L[ℝ] E) * P.rho u / P.rho u = 1 by
      rw [jac_id,one_mul,div_self (P.rho_pos h).ne'])
  · rfl

lemma ratio_out (t : E) {u : E} (h : u ∉ tsupport L.a) : L.ratio (t,u) = 1 := by
  rw [ratio]
  split_ifs with m
  · have e : part L.step t =ᶠ[𝓝 u] id :=
      ((isClosed_tsupport L.a).isOpen_compl.eventually_mem h).mono fun _ k => L.step_out t k
    change jac (fderiv ℝ (part L.step t) u) * P.rho (part L.step t u) / P.rho u = _
    rw [e.fderiv_eq,e.self_of_nhds,fderiv_id]
    exact (show jac (1:E →L[ℝ] E) * P.rho u / P.rho u = 1 by
      rw [jac_id,one_mul,div_self (P.rho_pos m).ne'])
  · rfl

lemma weight_zero (y : H) : L.weight (0,y) = 1 := by simp [weight,L.ratio_zero]

lemma weight_eq (t : E) {u : E} (h : u ∈ P.U) :
    L.weight (t,P.f u) = L.ratio (t,u) := by
  change 1 + L.b (P.f u) * (L.ratio (t,P.g (P.f u)) - 1) = _
  rw [P.left h]
  by_cases m : u ∈ tsupport L.a
  · rw [L.plateau _ m,one_mul,add_comm,sub_add_cancel]
  · simp [L.ratio_out _ m]

lemma weight_out (t : E) {y} (h : y ∉ P.V) : L.weight (t,y) = 1 := by
  simp [weight,image_eq_zero_of_notMem_tsupport (mt (@L.inV y) h)]
end Bump
end

section

namespace Bump
variable {P : Chart E X} {L : Bump P} {t : E}

structure Valid (L : Bump P) (t : E) : Prop where
  coord : Small (part L.step t)
  ambient : Small (part L.slide t)

lemma valid (L : Bump P) : ∀ᶠ t in 𝓝 (0:E), Valid L t := L.both.mono
  fun _ h => ⟨h.1,h.2⟩

namespace Valid
variable (h : Valid L t)
include h

lemma global_step : Bijective (part L.step t) := by
  obtain ⟨_,_,i,s⟩ := h.coord.inverse
  exact ⟨i.injective,s.surjective⟩

lemma step_bij : BijOn (part L.step t) P.U P.U := by
  have f := h.global_step
  have e : EqOn (part L.step t) id P.Uᶜ := (L.step_out t).mono (compl_subset_compl.mpr L.inU)
  constructor
  · intro x hx
    by_contra i
    have a : part L.step t (part L.step t x) = part L.step t x := e i
    exact i ((f.1 a).symm ▸ hx)
  refine ⟨f.1.injOn,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := f.2 x
  refine ⟨y,?_,rfl⟩
  by_contra i
  have a : part L.step t y = y := e i
  exact i (a ▸ hx)

lemma slide_mem : MapsTo (part L.slide t) X X := by
  intro x hx
  by_cases a : x ∈ P.V
  · have i := P.range (show x ∈ X ∩ P.V from ⟨hx,a⟩)
    have e : x = P.f (P.g x) := (P.right ⟨hx,a⟩).symm
    change L.slide (t,x) ∈ X
    rw [e,L.of_chart i]
    exact (P.lands (h.step_bij.mapsTo i)).1
  · rw [L.slide_out t (mt (@L.inV x) a)]
    exact hx

lemma slide_surj : SurjOn (part L.slide t) X X := by
  intro x hx
  by_cases a : x ∈ P.V
  · obtain ⟨u,hu,k⟩ := h.step_bij.surjOn (P.range ⟨hx,a⟩)
    refine ⟨P.f u,(P.lands hu).1,?_⟩
    change L.slide (t,P.f u) = x
    rw [L.of_chart hu]
    exact (congrArg P.f k).trans (P.right ⟨hx,a⟩)
  · exact ⟨x,hx,L.slide_out t (mt (@L.inV x) a)⟩
end Valid
end Bump
end

section

lemma Small.inj {f : H → H} (h : Small f) (x : H) : Injective (fderiv ℝ f x) :=
  (ContinuousLinearEquiv.unitsEquiv ℝ H (h.unit x).unit).injective

namespace Bump.Valid
variable {P : Chart E X} {L : Bump P} {t : E} (h : Valid L t)

def act (h : Valid L t) : C(X,X) := by
  exact ⟨fun x => ⟨L.slide (t,x.val),h.slide_mem x.property⟩,
    (h.ambient.smooth.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma eval {y : X} : (h.act y).val = L.slide (t,y.val) := rfl

lemma chart {u} (a : u ∈ P.U) :
    h.act (P.param u) = P.param (part L.step t u) := by
  ext1
  rw [h.eval,P.param_eq a,P.param_eq (h.step_bij.mapsTo a),L.of_chart a]
  rfl

lemma fixed {x : X} (a : x ∉ P.target) : h.act x = x := by
  ext1
  exact L.slide_out t (mt (@L.inV x.val) a)
end Bump.Valid
end

section
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

section

namespace Bump.Valid
variable {P : Chart E X} {L : Bump P} {t : E} (h : Valid L t)
include h

lemma ratio_smooth (x : E) : ContDiffAt ℝ ∞ L.ratio (t,x) := by
  by_cases m : x ∈ P.U
  · have j := jac_smooth (smooth_diff L.step_smooth) (y:=(t,x)) (h.coord.inj x)
    have b := (P.rho_smooth (h.step_bij.mapsTo m)).comp (t,x) L.step_smooth.contDiffAt
    have c := (P.rho_smooth m).comp (t,x) contDiffAt_snd
    apply ((j.mul b).div c (P.rho_pos m).ne').congr_of_eventuallyEq
    filter_upwards [continuousAt_snd (P.openU.mem_nhds m)] with z hz
    exact if_pos hz
  have n : x ∉ tsupport L.a := mt (@L.inU x) m
  apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd ((isClosed_tsupport L.a).isOpen_compl.mem_nhds n)] with z hz
  exact L.ratio_out _ hz

lemma weight_smooth (y : H) : ContDiffAt ℝ ∞ L.weight (t,y) := by
  have a : ContDiffAt ℝ ∞ (fun z : E × H => (z.1,P.g z.2)) (t,y) :=
    contDiffAt_fst.prodMk (P.sg.contDiffAt.comp (t,y) contDiffAt_snd)
  have b := ContDiffAt.comp (t,y) (f:=fun z : E × H => (z.1,P.g z.2))
    (h.ratio_smooth (P.g y)) a
  exact contDiffAt_const.add ((L.sb.contDiffAt.comp (t,y) contDiffAt_snd).mul
    (b.sub contDiffAt_const))

def factor (h : Valid L t) : C(X,ℝ) :=
  ⟨fun x => L.weight (t,x.val),continuous_iff_continuousAt.mpr fun x =>
    ContinuousAt.comp (f:=fun y : X => (t,y.val))
      (h.weight_smooth x.val).continuousAt (continuousAt_const.prodMk
      continuous_subtype_val.continuousAt)⟩

lemma weight_rule {x} (m : x ∈ P.U) :
    P.rho x * h.factor (P.param x) =
      |(fderiv ℝ (part L.step t) x).det| * P.rho (part L.step t x) := by
  change P.rho x * L.weight (t,(P.param x).val) = _
  rw [P.param_eq m,L.weight_eq _ m,Bump.ratio,if_pos m,mul_div_cancel₀ _ (P.rho_pos m).ne']
  unfold jac
  rw [LinearMap.normDet_eq_abs_det]
  rfl
end Bump.Valid
end

section

namespace Bump.Valid
variable {P : Chart E X} {L : Bump P} {t : E} (h : Valid L t) (v : Volume E X)

lemma chart_integral (f : C(X,ℝ)) :
    (∫ y in P.target, h.factor y * f (h.act y) ∂v.measure) = ∫ y in P.target, f y ∂v.measure := by
  rw [v.integrate P (g:=fun y => h.factor y * f (h.act y)) (h.factor.continuous.mul (f.continuous.comp h.act.continuous)).aestronglyMeasurable,
    v.integrate P f.continuous.aestronglyMeasurable]
  have e := integral_image_eq_integral_abs_det_fderiv_smul volume P.openU.measurableSet
    (fun x _ => (h.coord.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    h.step_bij.injOn (fun x => P.rho x • f (P.param x))
  rw [h.step_bij.image_eq] at e
  refine Eq.trans ?_ e.symm
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem P.openU.measurableSet] with x hx
  simp only [smul_eq_mul,← mul_assoc,h.chart hx,h.weight_rule hx]

lemma transform [CompactSpace X] (f : C(X,ℝ)) :
    (∫ y, h.factor y * f (h.act y) ∂v.measure) = ∫ y, f y ∂v.measure := by
  have g : Integrable f v.measure := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have i : Integrable (fun y => h.factor y * f (h.act y)) v.measure :=
    (h.factor.continuous.mul (f.continuous.comp h.act.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_add_compl P.open_target.measurableSet i,← integral_add_compl P.open_target.measurableSet g,
    h.chart_integral v f]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem P.open_target.measurableSet.compl] with x hx
  rw [h.fixed hx,show h.factor x = 1 from L.weight_out t hx,one_mul]
end Bump.Valid
end
end
end Route04.Area
end

noncomputable section

namespace Route04.Var
open Set Function Filter Asymptotics
open scoped Classical ContDiff BigOperators Topology
variable {E F G K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace K] [CompactSpace K]

section

def switch₀ : C(K,E →L[ℝ] F) →ₗ[ℝ] E →ₗ[ℝ] C(K,F) :=
    { toFun := fun a =>
       { toFun := fun v => ⟨fun x => a x v, a.continuous.clm_apply continuous_const⟩
         map_add' := fun x y => by ext; simp
         map_smul' := fun r x => by ext; simp }
      map_add' := fun a b => by ext; simp
      map_smul' := fun r a => by ext; simp }

lemma bound_switch (a : C(K,E →L[ℝ] F)) (v : E) :
    ‖switch₀ a v‖ ≤ 1 * ‖a‖ * ‖v‖ := by
  rw [one_mul]
  apply (ContinuousMap.norm_le (switch₀ a v) (mul_nonneg (norm_nonneg a) (norm_nonneg v))).mpr
  intro x
  exact ((a x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _))

def switchMap : C(K,E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous₂ (E:=C(K,E →L[ℝ] F)) (F:=E) (G:=C(K,F))
    (σ₁₃:=RingHom.id ℝ) (σ₂₃:=RingHom.id ℝ) switch₀ 1 bound_switch

lemma hasDeriv {f : E → C(K,F)} {d : E → C(K,E →L[ℝ] F)}
    (hf : ∀ t x, HasFDerivAt (fun u => f u x) (d t x) t)
    (hd : Continuous d) (u : E) :
    HasFDerivAt f (switchMap (d u)) u := by
  rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε ep
  obtain ⟨r,rp,hr⟩ := Metric.continuousAt_iff (f:=d) (a:=u) |>.mp hd.continuousAt ε ep
  filter_upwards [Metric.ball_mem_nhds u rp] with v hv
  apply (ContinuousMap.norm_le _ (mul_nonneg ep.le (norm_nonneg _))).mpr
  intro x
  have b (t) (ht : t ∈ Metric.ball u r) : ‖d t x - d u x‖ ≤ ε := by
    apply ((d t - d u).norm_coe_le_norm x).trans
    rw [← dist_eq_norm]
    exact (hr ht).le
  exact (convex_ball u r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun t _ => (hf t x).hasFDerivWithinAt) b (Metric.mem_ball_self rp) hv
end

section

def slice (p : C(K,F)) (f : E × F → G) (h : ContDiff ℝ ∞ f) (u : E) : C(K,G) :=
  ⟨fun x => f (u,p x), h.continuous.comp (continuous_const.prodMk p.continuous)⟩

lemma continuous_slice (p : C(K,F)) (f : E × F → G) (h : ContDiff ℝ ∞ f) :
    Continuous (slice p f h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact h.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))

def first (f : E × F → G) (x : E × F) :=
  (fderiv ℝ f x).comp (ContinuousLinearMap.inl ℝ E F)

lemma smooth_first {f : E × F → G} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (first f) :=
  (h.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const

lemma slice_deriv (p : C(K,F)) (f : E × F → G) (h : ContDiff ℝ ∞ f) (u : E) :
    HasFDerivAt (slice p f h) (switchMap (slice p (first f) (smooth_first h) u)) u := by
  apply hasDeriv _ (continuous_slice _ _ _)
  intro t x
  have k : HasFDerivAt (fun y : E => (y,p x)) (ContinuousLinearMap.inl ℝ E F) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const _ _)
  exact (h.differentiable (by simp) _).hasFDerivAt.comp t k

theorem smooth_slice (p : C(K,F)) (f : E × F → G) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (slice p f h) := by
  apply contDiff_infty.mpr
  intro j
  induction j generalizing G with
  | zero => simpa using continuous_slice p f h
  | succ j ih =>
    have de : fderiv ℝ (slice p f h) =
        switchMap ∘ slice p (first f) (smooth_first h) :=
      funext (fun u => (slice_deriv p f h u).fderiv)
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,de]
    exact ⟨fun u => (slice_deriv p f h u).differentiableAt,by simp,
      (switchMap (E:=E) (F:=G) (K:=K)).contDiff.comp (ih (first f) (smooth_first h))⟩
end
end Route04.Var
end

noncomputable section

namespace Route04.Area
open Set Function Filter MeasureTheory
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H}
variable {a : E × H → F}

theorem globalize (k : IsCompact X)
    (h : ∀ᶠ t in 𝓝 (0:E), ∀ y ∈ X, ∀ᶠ z in 𝓝 (t,y), ContDiffAt ℝ ∞ a z) :
    ∃ b : E × H → F, ContDiff ℝ ∞ b ∧
      ∀ᶠ t in 𝓝 (0:E), ∀ y ∈ X, b (t,y) = a (t,y) := by
  have c := isCompact_singleton (x:=(0:E)) |>.prod k
  obtain ⟨b,s,e⟩ := extend (a:=a) c (by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    exact h.self_of_nhds _ hx)
  exact ⟨b,s,uniform k (p:=fun z => b z = a z) (fun y hy => e _ ⟨rfl,hy⟩)⟩

theorem smooth_on_compact [CompactSpace X] {g : E → C(X,F)}
    (s : ∀ᶠ t in 𝓝 (0:E), ∀ y, ContDiffAt ℝ ∞ a (t,y))
    (e : ∀ᶠ t in 𝓝 (0:E), ∀ y : X, g t y = a (t,y.val)) :
    ∀ᶠ t in 𝓝 (0:E), ContDiffAt ℝ ∞ g t := by
  have k : IsCompact X := isCompact_iff_compactSpace.mpr inferInstance
  have h : ∀ᶠ t in 𝓝 (0:E), ∀ y ∈ X, ∀ᶠ z in 𝓝 (t,y), ContDiffAt ℝ ∞ a z := by
    filter_upwards [eventually_eventually_nhds.mpr s] with t ht x _
    filter_upwards [continuousAt_fst.eventually ht] with z hz
    exact hz z.2
  obtain ⟨b,c,w⟩ := globalize k h
  let p : C(X,H) := ⟨Subtype.val,continuous_subtype_val⟩
  have eq : g =ᶠ[𝓝 (0:E)] Var.slice p b c := by
    filter_upwards [e,w] with t ht wt
    ext1 y
    exact (ht _).trans (wt _ y.property).symm
  filter_upwards [eventually_eventually_nhds.mpr eq] with t ht
  exact (Var.smooth_slice p b c).contDiffAt.congr_of_eventuallyEq ht
end Route04.Area
end

noncomputable section

namespace Route04.Var

section
open Set Function Filter MeasureTheory Real
open scoped Classical ContDiff BigOperators Topology InnerProductSpace FourierTransform SchwartzMap
variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace K] [CompactSpace K]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section

abbrev Read (K : Type) [TopologicalSpace K] [CompactSpace K] := C(K,ℂ) →L[ℂ] ℂ

def wave (p : C(K,E)) (ξ : E) : C(K,ℂ) :=
  ⟨fun x => 𝐞 (inner ℝ (p x) ξ),by fun_prop⟩

lemma wave_apply (p : C(K,E)) (ξ : E) (x : K) :
    wave p ξ x = 𝐞 (inner ℝ (p x) ξ) := rfl

lemma norm_wave (p : C(K,E)) (ξ : E) : ‖wave p ξ‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  rw [wave_apply,Circle.norm_coe]

lemma continuous_wave (p : C(K,E)) : Continuous (wave p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun t : E × K => (𝐞 (inner ℝ (p t.2) t.1) : ℂ))
  fun_prop

def signal (p : C(K,E)) (q : Read K) (ξ : E) : ℂ := q (wave p ξ)

lemma continuous_signal (p : C(K,E)) (q : Read K) : Continuous (signal p q) :=
  q.continuous.comp (continuous_wave p)

def Equivariant (p : C(K,E)) (q : E → Read K) : Prop :=
  ∀ᶠ t in 𝓝 (0:E), ∀ ξ, q t (wave p ξ) =
    𝐞 (-inner ℝ t ξ) • q 0 (wave p ξ)
end

section

lemma cut {P : E → Prop} (h : ∀ᶠ t in 𝓝 (0:E), P t) :
    ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∫ t, b t) = 1 ∧ ∀ t ∈ tsupport b, P t := by
  obtain ⟨r,p,i⟩ := Metric.mem_nhds_iff.mp h
  let b : ContDiffBump (0:E) := ⟨r/2/2,r/2,by positivity,by linarith⟩
  refine ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,
    b.integral_normed,?_⟩
  rw [b.tsupport_normed_eq]
  exact fun _ ht => i (Metric.closedBall_subset_ball (show b.rOut < r by
    change r/2 < r
    linarith) ht)

lemma bump_smooth {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {q : E → B} {b : E → ℝ} (c : ContDiff ℝ ∞ b)
    (g : ∀ t ∈ tsupport b, ContDiffAt ℝ ∞ q t) :
    ContDiff ℝ ∞ (fun t => b t • q t) := by
  have d : ContDiff ℝ ∞ (fun t => b t • q t) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : t ∈ tsupport b
    · exact c.contDiffAt.smul (g t ht)
    · apply (contDiffAt_const (c:=(0:B))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with y hy
      rw [hy,Pi.zero_apply]
      exact zero_smul ℝ (q y)
  exact d

lemma window_aux {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {q : E → B} {b : E → ℝ} (c : ContDiff ℝ ∞ b) (k : HasCompactSupport b)
    (g : ∀ t ∈ tsupport b, ContDiffAt ℝ ∞ q t) :
    ∃ F : 𝓢(E,B), ∀ t, F t = b t • q t := by
  have a : HasCompactSupport (fun t => b t • q t) := k.smul_right
  exact ⟨a.toSchwartzMap (bump_smooth c g),fun _ => rfl⟩

lemma window {q : E → Read K} {p : C(K,E)}
    (s : ∀ᶠ t in 𝓝 (0:E), ContDiffAt ℝ ∞ q t) (e : Equivariant p q) :
    ∃ G : 𝓢(E,Read K), ∃ b : E → ℝ, (∫ t, b t) = 1 ∧
      ∀ t ξ, G t (wave p ξ) = b t • (𝐞 (-inner ℝ t ξ) • signal p (q 0) ξ) := by
  obtain ⟨b,c,k,i,g⟩ := cut (s.and e)
  obtain ⟨G,a⟩ := window_aux (q:=q) c k (fun t ht => (g t ht).1)
  refine ⟨G,b,i,?_⟩
  intro t ξ
  rw [a t]
  change b t • q t (wave p ξ) = _
  by_cases ht : t ∈ tsupport b
  · exact congrArg (fun y : ℂ => b t • y) ((g t ht).2 ξ)
  · rw [image_eq_zero_of_notMem_tsupport ht]
    exact (zero_smul ℝ _).trans (zero_smul ℝ _).symm
end

section

lemma recover {p : C(K,E)} {r : Read K} {G : 𝓢(E,Read K)} {b : E → ℝ}
    (i : (∫ t, b t) = 1)
    (h : ∀ t ξ, G t (wave p ξ) = b t • (𝐞 (-inner ℝ t ξ) • signal p r ξ)) (ξ : E) :
    (𝓕⁻ G : 𝓢(E,Read K)) ξ (wave p ξ) = signal p r ξ := by
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,Real.fourier_eq,
    ContinuousLinearMap.integral_apply ((Real.fourierIntegral_convergent_iff _).mpr G.integrable)]
  have e : ∀ t, (𝐞 (-inner ℝ t (-ξ)) • G t) (wave p ξ) = b t • signal p r ξ := by
    intro t
    rw [inner_neg_right,neg_neg]
    change 𝐞 (inner ℝ t ξ) • G t (wave p ξ) = _
    rw [h,smul_comm (𝐞 (inner ℝ t ξ)) (b t),← mul_smul,← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one,one_smul]
  simp_rw [e]
  rw [integral_smul_const,i,one_smul]

lemma fast {p : C(K,E)} {r : Read K} {G : 𝓢(E,Read K)}
    (h : ∀ ξ, G ξ (wave p ξ) = signal p r ξ) (j : ℕ) :
    Integrable (fun ξ => ‖ξ‖^j * ‖signal p r ξ‖) := by
  apply (G.integrable_pow_mul volume j).mono
  · exact ((continuous_norm.pow j).mul (continuous_signal p r).norm).aestronglyMeasurable
  · filter_upwards with ξ
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),← h]
    exact mul_le_mul_of_nonneg_left ((G ξ).le_opNorm (wave p ξ) |>.trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_wave p ξ))) (by positivity)
end

section

lemma fourier_weight (p : C(K,E)) (f : 𝓢(E,ℂ)) :
    Integrable (fun ξ => 𝓕 f ξ • wave p ξ) := by
  apply ((𝓕 f : 𝓢(E,ℂ)).integrable (μ:=volume)).norm.mono
  · exact ((𝓕 f : 𝓢(E,ℂ)).continuous.smul (continuous_wave p)).aestronglyMeasurable
  · filter_upwards with ξ
    rw [norm_smul,norm_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_wave p ξ)

def restrict (p : C(K,E)) (f : 𝓢(E,ℂ)) : C(K,ℂ) :=
  ⟨fun x => f (p x),f.continuous.comp p.continuous⟩

lemma inversion (p : C(K,E)) (f : 𝓢(E,ℂ)) :
    restrict p f = ∫ ξ, 𝓕 f ξ • wave p ξ := by
  ext x
  rw [ContinuousMap.integral_apply (fourier_weight p f)]
  change f (p x) = ∫ ξ, 𝓕 f ξ * (𝐞 (inner ℝ (p x) ξ) : ℂ)
  have h : 𝓕⁻ (𝓕 f : 𝓢(E,ℂ)) = f := FourierTransform.fourierInv_fourier_eq f
  conv_lhs => rw [← h]
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [real_inner_comm ξ,Circle.smul_def,smul_eq_mul,mul_comm]

lemma test (p : C(K,E)) (r : Read K) (f : 𝓢(E,ℂ)) :
    r (restrict p f) = ∫ ξ, 𝓕 f ξ * signal p r ξ := by
  rw [inversion,← r.integral_comp_comm (fourier_weight p f)]
  exact integral_congr_ae (Eventually.of_forall fun ξ => map_smul r _ _)
end

section

lemma pairing (f : 𝓢(E,ℂ)) {g : E → ℂ} (hg : Integrable g) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ E) continuous_fourierChar continuous_inner
    f.integrable hg

theorem density {p : C(K,E)} {q : E → Read K}
    (s : ∀ᶠ t in 𝓝 (0:E), ContDiffAt ℝ ∞ q t) (h : Equivariant p q) :
    ∃ u : E → ℂ, ContDiff ℝ ∞ u ∧
      ∀ f : 𝓢(E,ℂ), q 0 (restrict p f) = ∫ x, f x * u x := by
  obtain ⟨G,b,i,w⟩ := window s h
  have z := fast (G:=𝓕⁻ G) (recover i w)
  have a : Integrable (signal p (q 0)) := by
    apply (z 0).mono (continuous_signal p _).aestronglyMeasurable
    exact Eventually.of_forall (fun _ => by simp)
  exact ⟨𝓕 (signal p (q 0)),Real.contDiff_fourier (fun j _ => z j),
    fun f => (test p (q 0) f).trans (pairing f a)⟩
end
end

section
open Set Function Filter
open scoped Classical ContDiff BigOperators Topology InnerProductSpace

section
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} (M : Submodule ℝ H) [M.HasOrthogonalProjection]

def least (x : H) := x - M.starProjection x

lemma least_orth (x : H) : least M x ∈ Mᗮ :=
  Submodule.sub_starProjection_mem_orthogonal _

lemma least_sub (x : H) : least M x - x ∈ M := by
  rw [least,sub_right_comm,sub_self,zero_sub]
  exact M.neg_mem (M.orthogonalProjectionOnto x).property

def adjust (b : H →L[ℝ] H) : H →L[ℝ] H :=
  1 - M.starProjection + M.starProjection * b

lemma adjust_one : adjust M 1 = 1 := by rw [adjust,mul_one,sub_add_cancel]

lemma adjust_apply {x y : H} {b : H →L[ℝ] H}
    (u : y - x ∈ M) (o : b y ∈ Mᗮ) :
    adjust M b y = least M x := by
  have z := Submodule.starProjection_eq_self_iff.mpr u
  rw [map_sub] at z
  have e := (Submodule.starProjection_apply_eq_zero_iff M).mpr o
  change y - M.starProjection y + M.starProjection (b y) = x - M.starProjection x
  rw [e,add_zero]
  apply sub_eq_zero.mp
  rw [show y - M.starProjection y - (x - M.starProjection x) =
    (y - x) - (M.starProjection y - M.starProjection x) from by abel,z,sub_self]

theorem orbit [CompleteSpace H] (x : H) {b : E → H →L[ℝ] H} {v : E → H}
    (n : U ∈ 𝓝 (0:E)) (s : ContDiffOn ℝ ∞ b U) (one : b 0 = 1)
    (u : ∀ᶠ t in 𝓝 (0:E), v t - x ∈ M)
    (o : ∀ᶠ t in 𝓝 (0:E), b t (v t) ∈ Mᗮ) :
    ∀ᶠ t in 𝓝 (0:E), ContDiffAt ℝ ∞ v t := by
  let a := fun t => adjust M (b t)
  have a0 : a 0 = 1 := by rw [show a 0 = adjust M (b 0) from rfl,one,adjust_one]
  have sa : ContDiffOn ℝ ∞ a U :=
    contDiffOn_const.add (contDiffOn_const.mul s)
  have ra : ∀ᶠ t in 𝓝 (0:E), IsUnit (a t) :=
    (sa.contDiffAt n).continuousAt (Units.isOpen.mem_nhds (by simp [a0]))
  have eq : v =ᶠ[𝓝 (0:E)] fun t => Ring.inverse (a t) (least M x) := by
    filter_upwards [ra,u,o] with t ht ut ot
    have g : a t (v t) = least M x := adjust_apply M ut ot
    rw [← g,← mul_apply_eq_comp,Ring.inverse_mul_cancel _ ht]
    rfl
  filter_upwards [ra,eventually_eventually_nhds.mpr eq,interior_mem_nhds.mpr n] with t ht et mt
  have h : ContDiffAt ℝ ∞ Ring.inverse (a t) := contDiffAt_ringInverse ℝ ht.unit
  have g := h.comp t (sa.contDiffAt (mem_interior_iff_mem_nhds.mp mt))
  exact (g.clm_apply (contDiffAt_const (c:=least M x))).congr_of_eventuallyEq et
end

section
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

section

lemma lower_bound {b : H →L[ℝ] H} (hb : ‖b-1‖ < 1/2) (v : H) :
    ‖v‖^2 ≤ 2 * inner ℝ (b v) v := by
  have h := (abs_real_inner_le_norm ((1-b) v) v).trans
    (mul_le_mul_of_nonneg_right ((1-b).le_opNorm v) (norm_nonneg v))
  rw [norm_sub_rev] at h
  have e := (le_abs_self _).trans h
  rw [ContinuousLinearMap.sub_apply,one_apply_eq_self,inner_sub_left,real_inner_self_eq_norm_sq] at e
  nlinarith [mul_le_mul_of_nonneg_right hb.le (sq_nonneg ‖v‖)]

def IsometricPair (s : Set (H × H)) (b : H →L[ℝ] H) :=
  ∀ u ∈ s, ∀ v ∈ s, inner ℝ (b u.2) v.2 = inner ℝ u.1 v.1

lemma IsometricPair.dist {s : Set (H × H)} {b : H →L[ℝ] H}
    (i : IsometricPair s b) (hb : ‖b-1‖ < 1/2) {x y : H × H} (u : x ∈ s) (v : y ∈ s) :
    dist x.2 y.2 ≤ 2 * dist x.1 y.1 := by
  have h := lower_bound hb (x.2-y.2)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    i _ u _ u,i _ u _ v,i _ v _ u,i _ v _ v,
    ← inner_sub_right,← inner_sub_right,← inner_sub_left,real_inner_self_eq_norm_sq] at h
  rw [dist_eq_norm,dist_eq_norm]
  nlinarith [sq_nonneg ‖x.1-y.1‖,norm_nonneg (x.2-y.2),norm_nonneg (x.1-y.1)]

lemma IsometricPair.close {s : Set (H × H)} {b : H →L[ℝ] H}
    (i : IsometricPair s b) : IsometricPair (closure s) b := by
  intro u hu v hv
  have h : closure (s ×ˢ s) ⊆
      {t : (H × H) × H × H | inner ℝ (b t.1.2) t.2.2 = inner ℝ t.1.1 t.2.1} :=
    closure_minimal (fun t ht => i _ ht.1 _ ht.2) (isClosed_eq (by fun_prop) (by fun_prop))
  rw [closure_prod_eq] at h
  exact h (show (u,v) ∈ closure s ×ˢ closure s from ⟨hu,hv⟩)
end

section
variable {s : Set (H × H)} {b : H →L[ℝ] H}

lemma IsometricPair.transport (i : IsometricPair s b) (hb : ‖b-1‖ < 1/2)
    {x : H} (hx : x ∈ closure (Prod.fst '' s)) :
    ∃ y, (x,y) ∈ closure s := by
  obtain ⟨a,ha,t⟩ := mem_closure_iff_seq_limit.mp hx
  choose u hu eu using fun n => ha n
  have c : CauchySeq (fun n => (u n).2) := by
    rw [Metric.cauchySeq_iff]
    intro ε ep
    obtain ⟨N,w⟩ := Metric.cauchySeq_iff.mp t.cauchySeq (ε/2) (half_pos ep)
    refine ⟨N,fun m hm n hn => ?_⟩
    apply (i.dist hb (hu m) (hu n)).trans_lt
    rw [eu m,eu n]
    linarith [w m hm n hn]
  obtain ⟨y,ty⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨y,mem_closure_iff_seq_limit.mpr ⟨u,hu,?_⟩⟩
  have tx : Tendsto (fun n => (u n).1) atTop (𝓝 x) := by
    simp_rw [eu]
    exact t
  exact tx.prodMk_nhds ty
end

section
variable {s : Set (H × H)} {b : H →L[ℝ] H} {M : Submodule ℝ H} [M.HasOrthogonalProjection]
    {x y : H}

structure Graph (M : Submodule ℝ H) (x : H) (s : Set (H × H)) (b : H →L[ℝ] H) : Prop where
  fst : ∀ u, u ∈ closure (Prod.fst '' s) ↔ u - x ∈ M
  snd : ∀ u, u ∈ closure (Prod.snd '' s) ↔ u - x ∈ M
  iso : IsometricPair s b

lemma Graph.lift (h : Graph M x s b) (hb : ‖b-1‖ < 1/2) :
    ∃ y, (least M x,y) ∈ closure s :=
  h.iso.transport hb ((h.fst _).mpr (least_sub M x))

lemma Graph.affine (h : Graph M x s b) (a : (least M x,y) ∈ closure s) : y - x ∈ M :=
  (h.snd y).mp ((map_mem_closure continuous_snd a (fun _ h => mem_image_of_mem _ h)))

lemma Graph.orth (h : Graph M x s b) (a : (least M x,y) ∈ closure s) : b y ∈ Mᗮ := by
  have e : closure (Prod.snd '' s) ⊆ {v | inner ℝ (b y) v = inner ℝ (least M x) x} := by
    apply closure_minimal _ (isClosed_eq (by fun_prop) continuous_const)
    rintro _ ⟨v,hv,rfl⟩
    have w := (h.fst v.1).mp (subset_closure (mem_image_of_mem _ hv))
    have o := (M.mem_orthogonal' _).mp (least_orth M x) _ w
    rw [inner_sub_right,sub_eq_zero] at o
    exact (h.iso.close _ a v (subset_closure hv)).trans o
  apply (M.mem_orthogonal' _).mpr
  intro u hu
  have g : inner ℝ (b y) (u+x) = inner ℝ (least M x) x :=
    e ((h.snd _).mpr (by simpa using hu))
  have k : inner ℝ (b y) x = inner ℝ (least M x) x :=
    e ((h.snd _).mpr (by simp))
  rw [inner_add_right,k] at g
  exact add_right_cancel (g.trans (zero_add _).symm)
end
end
end

section
open Set Function Filter MeasureTheory Real
open scoped Classical ContDiff BigOperators Topology InnerProductSpace FourierTransform SchwartzMap
variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace K] [CompactSpace K]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : Submodule ℝ H} [M.HasOrthogonalProjection] {x : H} {p : C(K,E)}
    {b : E → H →L[ℝ] H} {a : E → H →L[ℝ] Read K}
    {s : E → Set (H × H)} {r : H →L[ℝ] Read K}

section

def Law (p : C(K,E)) (r : H →L[ℝ] Read K)
    (s : E → Set (H × H)) (a : E → H →L[ℝ] Read K) : Prop :=
  ∀ᶠ t in 𝓝 (0:E), ∀ u ∈ s t, ∀ ξ,
    a t u.2 (wave p ξ) = 𝐞 (-inner ℝ t ξ) • r u.1 (wave p ξ)

lemma Law.close (l : Law p r s a) : Law p r (fun t => closure (s t)) a := by
  filter_upwards [l] with t ht
  intro u hu ξ
  have i : closure (s t) ⊆ {u | a t u.2 (wave p ξ) =
      𝐞 (-inner ℝ t ξ) • r u.1 (wave p ξ)} :=
    closure_minimal (fun v hv => ht v hv ξ) (isClosed_eq (by fun_prop) (by fun_prop))
  exact i hu

lemma minimizer {U : Set E} (n : U ∈ 𝓝 (0:E)) (sb : ContDiffOn ℝ ∞ b U)
    (one : b 0 = 1) (g : ∀ᶠ t in 𝓝 (0:E), Graph M x (s t) (b t)) :
    ∃ v : E → H, (∀ᶠ t in 𝓝 (0:E), ContDiffAt ℝ ∞ v t) ∧
      ∀ᶠ t in 𝓝 (0:E), (least M x,v t) ∈ closure (s t) := by
  let v := fun t => if h : ∃ y, (least M x,y) ∈ closure (s t) then h.choose else 0
  have c : ∀ᶠ t in 𝓝 (0:E), ‖b t - 1‖ < 1/2 :=
    ((sb.contDiffAt n).continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simp [one]))
  have w : ∀ᶠ t in 𝓝 (0:E), (least M x,v t) ∈ closure (s t) := by
    filter_upwards [g,c] with t gt ct
    have h := gt.lift ct
    simp only [v,dif_pos h]
    exact h.choose_spec
  exact ⟨v,orbit M x n sb one ((g.and w).mono fun _ u => u.1.affine u.2)
    ((g.and w).mono fun _ u => u.1.orth u.2),w⟩
end

section

theorem regular {U : Set E} (n : U ∈ 𝓝 (0:E)) (sb : ContDiffOn ℝ ∞ b U)
    (one : b 0 = 1) (g : ∀ᶠ t in 𝓝 (0:E), Graph M x (s t) (b t))
    (sa : ∀ z ∈ U, ∀ v : E → H, ContDiffAt ℝ ∞ v z →
      ContDiffAt ℝ ∞ (fun t => a t (v t)) z) (l : Law p r s a) :
    ∃ u : E → ℂ, ContDiff ℝ ∞ u ∧
      ∀ f : 𝓢(E,ℂ), r (least M x) (restrict p f) = ∫ z, f z * u z := by
  obtain ⟨v,d,w⟩ := minimizer n sb one g
  let q := fun t => a t (v t)
  have qc : ∀ᶠ t in 𝓝 (0:E), ContDiffAt ℝ ∞ q t := by
    filter_upwards [d,interior_mem_nhds.mpr n] with t dt mt
    exact sa t (interior_subset mt) v dt
  have e : ∀ᶠ t in 𝓝 (0:E), ∀ ξ,
      q t (wave p ξ) = 𝐞 (-inner ℝ t ξ) • r (least M x) (wave p ξ) := by
    filter_upwards [l.close,w] with t ht wt
    exact ht _ wt
  have zero (ξ : E) : q 0 (wave p ξ) = r (least M x) (wave p ξ) := by
    simpa using e.self_of_nhds ξ
  have eq : Equivariant p q := by
    filter_upwards [e] with t ht ξ
    rw [zero,ht ξ]
  obtain ⟨u,c,hu⟩ := density qc eq
  refine ⟨u,c,fun f => Eq.trans ?_ (hu f)⟩
  rw [test,test]
  exact integral_congr_ae (Eventually.of_forall fun ξ => congrArg (fun y => 𝓕 f ξ * y) (zero ξ).symm)
end
end

section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E F V K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] {μ : Measure K}

section

abbrev L (μ : Measure K) (E : Type) [NormedAddCommGroup E] := Lp E 2 μ

lemma measurable_eval (a : C(K,E →L[ℝ] F)) (u : L μ E) :
    AEStronglyMeasurable (fun x => a x (u x)) μ := by
  have r : Continuous (fun t : (E →L[ℝ] F) × E => t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  exact r.comp_aestronglyMeasurable
    (a.continuous.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u))

lemma upper (a : C(K,E →L[ℝ] F)) (u : L μ E) (x : K) :
    ‖a x (u x)‖ ≤ ‖a‖ * ‖u x‖ :=
  ((a x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _))

lemma in_L (a : C(K,E →L[ℝ] F)) (u : L μ E) :
    MemLp (fun x => a x (u x)) 2 μ :=
  (Lp.memLp u).of_le_mul (measurable_eval a u) (Eventually.of_forall (upper a u))

def point (a : C(K,E →L[ℝ] F)) (u : L μ E) : L μ F := (in_L a u).toLp _

lemma point_ae (a : C(K,E →L[ℝ] F)) (u : L μ E) :
    ∀ᵐ x ∂μ, point a u x = a x (u x) := (in_L a u).coeFn_toLp

def point₀ (μ : Measure K) : C(K,E →L[ℝ] F) →ₗ[ℝ] L μ E →ₗ[ℝ] L μ F where
  toFun a :=
    { toFun := point a
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [point_ae a (u+v),Lp.coeFn_add u v,
          Lp.coeFn_add (point a u) (point a v),point_ae a u,point_ae a v] with x h e g i j
        rw [h,e,g,Pi.add_apply,Pi.add_apply,i,j,map_add]
      map_smul' := by
        intro r u
        change point a (r • u) = r • point a u
        apply Lp.ext
        filter_upwards [point_ae a (r • u),Lp.coeFn_smul r u,Lp.coeFn_smul r (point a u),
          point_ae a u] with x h e g i
        rw [h,e,g,Pi.smul_apply,Pi.smul_apply,i,map_smul] }
  map_add' := by
    intro a b
    ext1 u
    change point (a+b) u = point a u + point b u
    apply Lp.ext
    filter_upwards [point_ae (a+b) u,Lp.coeFn_add (point a u) (point b u),
      point_ae a u,point_ae b u] with x h e i j
    rw [h,e,Pi.add_apply,i,j]
    rfl
  map_smul' := by
    intro r a
    ext1 u
    change point (r • a) u = r • point a u
    apply Lp.ext
    filter_upwards [point_ae (r • a) u,Lp.coeFn_smul r (point a u),point_ae a u] with x h e i
    rw [h,e,Pi.smul_apply,i]
    rfl

lemma point_bound (a : C(K,E →L[ℝ] F)) (u : L μ E) :
    ‖point₀ μ a u‖ ≤ 1 * ‖a‖ * ‖u‖ := by
  rw [one_mul]
  change ‖point a u‖ ≤ _
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [point_ae a u] with x h
  rw [h]
  exact upper a u x

def field (μ : Measure K) : C(K,E →L[ℝ] F) →L[ℝ] L μ E →L[ℝ] L μ F :=
  LinearMap.mkContinuous₂ (E:=C(K,E →L[ℝ] F)) (F:=L μ E) (G:=L μ F)
    (σ₁₃:=RingHom.id ℝ) (σ₂₃:=RingHom.id ℝ) (point₀ μ) 1 point_bound

lemma field_ae (a : C(K,E →L[ℝ] F)) (u : L μ E) :
    ∀ᵐ x ∂μ, field μ a u x = a x (u x) := point_ae a u
end

section
variable [IsFiniteMeasure μ]

section

def vector (μ : Measure K) [IsFiniteMeasure μ] : C(K,E) →L[ℝ] L μ E :=
  ContinuousMap.toLp 2 μ ℝ

lemma vector_ae (f : C(K,E)) : ∀ᵐ x ∂μ, vector μ f x = f x :=
  ContinuousMap.coeFn_toLp μ f

lemma eval_ae (a : C(K,E →L[ℝ] F)) (f : C(K,E)) :
    ∀ᵐ x ∂μ, field μ a (vector μ f) x = a x (f x) := by
  filter_upwards [field_ae a (vector μ f),vector_ae (μ:=μ) f] with x h e
  rw [h,e]

lemma field_one (a : C(K,E →L[ℝ] E)) (h : ∀ x, a x = 1) :
    field μ a = 1 := by
  ext1 u
  change field μ a u = u
  apply Lp.ext
  filter_upwards [field_ae a u] with x e
  rw [e,h]
  rfl

lemma inner_vector (μ : Measure K) [IsFiniteMeasure μ] (f g : C(K,V)) :
    inner ℝ (vector μ f) (vector μ g) = ∫ x, inner ℝ (f x) (g x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vector_ae (μ:=μ) f,vector_ae (μ:=μ) g] with x h e
  rw [h,e]

lemma inner_field (μ : Measure K) [IsFiniteMeasure μ] (a : C(K,V →L[ℝ] V)) (f g : C(K,V)) :
    inner ℝ (field μ a (vector μ f)) (vector μ g) =
      ∫ x, inner ℝ (a x (f x)) (g x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [eval_ae (μ:=μ) a f, vector_ae (μ:=μ) g] with x h e
  rw [h,e]
end

section

def flat (D : Submodule ℝ C(K,E)) (x : C(K,E)) := {u | u - x ∈ D}

def exactSpace (μ : Measure K) [IsFiniteMeasure μ] (D : Submodule ℝ C(K,E)) :=
  (D.map (vector μ).toLinearMap).topologicalClosure

lemma exactSpace_closed (μ : Measure K) [IsFiniteMeasure μ] (D : Submodule ℝ C(K,E)) :
    IsClosed (exactSpace μ D : Set (L μ E)) :=
  isClosed_closure

instance exactSpace_project (μ : Measure K) [IsFiniteMeasure μ] [CompleteSpace V]
    (D : Submodule ℝ C(K,V)) : (exactSpace μ D).HasOrthogonalProjection := by
  letI : CompleteSpace (exactSpace μ D) := (exactSpace_closed μ D).completeSpace_coe
  infer_instance

lemma affine_closure (D : Submodule ℝ C(K,E)) (x : C(K,E)) (u : L μ E) :
    u ∈ closure (vector μ '' flat D x) ↔ u - vector μ x ∈ exactSpace μ D := by
  constructor
  · intro h
    apply map_mem_closure (continuous_id.sub (continuous_const (y:=vector μ x))) h
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a-x,ha,map_sub (vector μ) a x⟩
  · intro h
    have c : (u - vector μ x) + vector μ x ∈ closure (vector μ '' flat D x) := by
      apply map_mem_closure (continuous_id.add (continuous_const (y:=vector μ x))) h
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨a+x,show a+x-x ∈ D from by simpa using ha,map_add (vector μ) a x⟩
    simpa using c
end
end

section
variable [CompleteSpace V]

structure Motion (K V : Type) [TopologicalSpace K] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  map : C(K,K)
  w : C(K,ℝ)
  A : C(K,V →L[ℝ] V)

def Motion.metric (m : Motion K V) : C(K,V →L[ℝ] V) :=
  ⟨fun x => m.w x • (ContinuousLinearMap.adjoint (m.A x) * m.A x),
    m.w.continuous.smul ((ContinuousLinearMap.adjoint.continuous.comp m.A.continuous).mul m.A.continuous)⟩

def Motion.probe (m : Motion K V) (χ : C(K,V →L[ℝ] ℂ)) : C(K,V →L[ℝ] ℂ) :=
  ⟨fun x => m.w x • (χ (m.map x)).comp (m.A x),
    m.w.continuous.smul ((χ.continuous.comp m.map.continuous).clm_comp m.A.continuous)⟩

lemma Motion.inner_eq (m : Motion K V) (x : K) (v w : V) :
    inner ℝ (m.metric x v) w = m.w x * inner ℝ (m.A x v) (m.A x w) := by
  change inner ℝ (m.w x • ContinuousLinearMap.adjoint (m.A x) (m.A x v)) w = _
  rw [real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]

lemma Motion.probe_apply (m : Motion K V) (χ : C(K,V →L[ℝ] ℂ)) (x : K) (v : V) :
    m.probe χ x v = m.w x • χ (m.map x) (m.A x v) := rfl

def Motion.carries (m : Motion K V) (f g : C(K,V)) : Prop :=
  ∀ x, m.A x (g x) = f (m.map x)

structure Preserves (μ : Measure K) (D : Set C(K,V)) (m : Motion K V) : Prop where
  change : ∀ f : C(K,ℝ), (∫ x, m.w x * f (m.map x) ∂μ) = ∫ x, f x ∂μ
  left : ∀ f ∈ D, ∃ g ∈ D, m.carries f g
  right : ∀ g ∈ D, ∃ f ∈ D, m.carries f g
end

section
variable [IsFiniteMeasure μ] [CompleteSpace V] {m : Motion K V} {D : Set C(K,V)}

def graphOf (μ : Measure K) [IsFiniteMeasure μ] (D : Set C(K,V)) (m : Motion K V) :
    Set (L μ V × L μ V) :=
  {u | ∃ f ∈ D, ∃ g ∈ D, m.carries f g ∧ (vector μ f,vector μ g) = u}

lemma Preserves.fst (h : Preserves μ D m) :
    Prod.fst '' graphOf μ D m = vector μ '' D := by
  ext v
  constructor
  · rintro ⟨u,⟨a,ha,b,hb,_,rfl⟩,rfl⟩
    exact ⟨a,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hb,k⟩ := h.left a ha
    exact ⟨_,⟨a,ha,b,hb,k,rfl⟩,rfl⟩

lemma Preserves.snd (h : Preserves μ D m) :
    Prod.snd '' graphOf μ D m = vector μ '' D := by
  ext v
  constructor
  · rintro ⟨u,⟨a,ha,b,hb,_,rfl⟩,rfl⟩
    exact ⟨b,hb,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,ha,k⟩ := h.right b hb
    exact ⟨_,⟨a,ha,b,hb,k,rfl⟩,rfl⟩

lemma Preserves.iso (h : Preserves μ D m) :
    IsometricPair (graphOf μ D m) (field μ m.metric) := by
  rintro _ ⟨a,_,b,_,hb,rfl⟩ _ ⟨c,_,d,_,hd,rfl⟩
  change inner ℝ (field μ m.metric (vector μ b)) (vector μ d) =
    inner ℝ (vector μ a) (vector μ c)
  rw [inner_field,inner_vector]
  simp_rw [m.inner_eq,hb _,hd _]
  exact h.change ⟨_,a.continuous.inner c.continuous⟩

theorem Preserves.graph {A : Submodule ℝ C(K,V)} {x : C(K,V)}
    (h : Preserves μ (flat A x) m) :
    Graph (exactSpace μ A) (vector μ x) (graphOf μ (flat A x) m) (field μ m.metric) := by
  refine ⟨?_,?_,h.iso⟩
  · rw [h.fst]
    exact affine_closure A x
  · rw [h.snd]
    exact affine_closure A x
end

section
variable [IsFiniteMeasure μ] {m : Motion K V} {D : Set C(K,V)}

lemma Preserves.scalar (h : Preserves μ D m) (f : C(K,ℂ)) (q : ℂ →L[ℝ] ℝ) :
    q (∫ x, m.w x • f (m.map x) ∂μ) = q (∫ x, f x ∂μ) := by
  have i : Integrable (fun x => m.w x • f (m.map x)) μ :=
    (m.w.continuous.smul (f.continuous.comp m.map.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have j : Integrable f μ := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [← q.integral_comp_comm i,← q.integral_comp_comm j]
  simp_rw [map_smul,smul_eq_mul]
  exact h.change ⟨_,q.continuous.comp f.continuous⟩

lemma Preserves.complex (h : Preserves μ D m) (f : C(K,ℂ)) :
    (∫ x, m.w x • f (m.map x) ∂μ) = ∫ x, f x ∂μ :=
  Complex.ext (h.scalar f Complex.reCLM) (h.scalar f Complex.imCLM)
end

section
variable [IsFiniteMeasure μ]

section

def inc (μ : Measure K) [IsFiniteMeasure μ] : C(K,ℂ) →L[ℂ] L μ ℂ :=
  ContinuousMap.toLp 2 μ ℂ

def row (u : L μ ℂ) : C(K,ℂ) →ₗ[ℂ] ℂ where
  toFun f := inner ℂ (inc μ (star f)) u
  map_add' f g := by rw [star_add,map_add,inner_add_left]
  map_smul' c f := by
    rw [star_smul,map_smul,inner_smul_left,RingHom.id_apply]
    simp

lemma row_bound (u : L μ ℂ) (f : C(K,ℂ)) :
    ‖row u f‖ ≤ (‖inc μ‖ * ‖u‖) * ‖f‖ := by
  apply (norm_inner_le_norm (𝕜:=ℂ) (inc μ (star f)) u).trans
  apply (mul_le_mul_of_nonneg_right ((inc μ).le_opNorm _) (norm_nonneg _)).trans
  rw [norm_star,mul_right_comm]

def readout (u : L μ ℂ) : Read K :=
  (row u).mkContinuous _ (row_bound u)

def detector₀ (μ : Measure K) [IsFiniteMeasure μ] : L μ ℂ →ₗ[ℝ] Read K where
  toFun := readout
  map_add' := by
    intro u v
    ext1 f
    change inner ℂ _ (u+v) = inner ℂ (inc μ (star f)) u + inner ℂ (inc μ (star f)) v
    rw [inner_add_right]
  map_smul' := by
    intro r u
    ext1 f
    change inner ℂ (inc μ (star f)) (r • u) = r • inner ℂ (inc μ (star f)) u
    rw [inner_smul_right_eq_smul]

def detector (μ : Measure K) [IsFiniteMeasure μ] : L μ ℂ →L[ℝ] Read K :=
  (detector₀ μ).mkContinuous ‖inc μ‖ fun u =>
    ContinuousLinearMap.opNorm_le_bound (readout u) (by positivity) (row_bound u)

lemma detector_apply (u : L μ ℂ) (f : C(K,ℂ)) :
    detector μ u f = ∫ x, f x * u x ∂μ := by
  change inner ℂ (inc μ (star f)) u = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ (star f)] with x hx
  change inc μ (star f) x = (star f) x at hx
  rw [hx,RCLike.inner_apply]
  simp [mul_comm]
end

section

def sample (μ : Measure K) [IsFiniteMeasure μ] (a : C(K,E →L[ℝ] ℂ)) :
    L μ E →L[ℝ] Read K :=
  (detector μ).comp (field μ a)

lemma sample_apply (μ : Measure K) [IsFiniteMeasure μ] (a : C(K,E →L[ℝ] ℂ))
    (f : C(K,E)) (u : C(K,ℂ)) :
    sample μ a (vector μ f) u = ∫ x, u x * a x (f x) ∂μ := by
  rw [show sample μ a (vector μ f) = detector μ (field μ a (vector μ f)) from rfl,detector_apply]
  apply integral_congr_ae
  filter_upwards [eval_ae (μ:=μ) a f] with x h
  rw [h]

lemma sample_smooth {u : F → L μ E} {a : F → C(K,E →L[ℝ] ℂ)} {t : F}
    (sa : ContDiffAt ℝ ∞ a t) (su : ContDiffAt ℝ ∞ u t) :
    ContDiffAt ℝ ∞ (fun x => sample μ (a x) (u x)) t := by
  have g := ((field μ (E:=E) (F:=ℂ)).contDiff.contDiffAt.comp t sa).clm_apply su
  have h : ContDiff ℝ ∞ (detector μ) := ContinuousLinearMap.contDiff (E:=L μ ℂ) (F:=Read K) (detector μ)
  exact h.contDiffAt.comp t g
end
end

section
open Real
open scoped FourierTransform
variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {m : Motion K V} {χ : C(K,V →L[ℝ] ℂ)} {p : C(K,B)}
    {t : B} {f g : C(K,V)} {D : Set C(K,V)}

section

def Moves (m : Motion K V) (χ : C(K,V →L[ℝ] ℂ)) (p : C(K,B)) (t : B) :=
  ∀ x, χ (m.map x) ≠ 0 → p (m.map x) = p x + t

lemma Moves.wave_eq (a : Moves m χ p t) (x : K) (ξ : B) (h : χ (m.map x) ≠ 0) :
    wave p ξ x = (𝐞 (-inner ℝ t ξ) : ℂ) * wave p ξ (m.map x) := by
  change (𝐞 (inner ℝ (p x) ξ) : ℂ) =
    (𝐞 (-inner ℝ t ξ) : ℂ) * (𝐞 (inner ℝ (p (m.map x)) ξ) : ℂ)
  rw [a x h,inner_add_left,← Circle.coe_mul,← AddChar.map_add_eq_mul,
    add_left_comm,neg_add_cancel,add_zero]

lemma Moves.eq [CompleteSpace V] (a : Moves m χ p t) (gk : m.carries f g) (x : K) (ξ : B) :
    wave p ξ x * m.probe χ x (g x) =
      m.w x • (𝐞 (-inner ℝ t ξ) • (wave p ξ (m.map x) * χ (m.map x) (f (m.map x)))) := by
  rw [m.probe_apply,gk x]
  by_cases h : χ (m.map x) = 0
  · simp [h]
  rw [a.wave_eq x ξ h,Circle.smul_def,smul_eq_mul,← mul_assoc,mul_smul_comm]
end

section
variable [CompleteSpace V] [IsFiniteMeasure μ]

lemma Moves.transport (a : Moves m χ p t) (s : Preserves μ D m)
    (u : L μ V × L μ V) (hu : u ∈ graphOf μ D m) (ξ : B) :
    sample μ (m.probe χ) u.2 (wave p ξ) = 𝐞 (-inner ℝ t ξ) • sample μ χ u.1 (wave p ξ) := by
  obtain ⟨f,_,g,_,c,rfl⟩ := hu
  change sample μ (m.probe χ) (vector μ g) _ = _ • sample μ χ (vector μ f) _
  rw [sample_apply,sample_apply,Circle.smul_def,← integral_smul]
  let l := fun x => 𝐞 (-inner ℝ t ξ) • (wave p ξ x * χ x (f x))
  have h : Continuous l := continuous_const.smul
    ((wave p ξ).continuous.mul (χ.continuous.clm_apply f.continuous))
  exact Eq.trans (integral_congr_ae (Eventually.of_forall fun x => a.eq c x ξ)) (s.complex ⟨l,h⟩)

lemma moving_law {w : B → Motion K V}
    (s : ∀ᶠ t in 𝓝 (0:B), Preserves μ D (w t))
    (a : ∀ᶠ t in 𝓝 (0:B), Moves (w t) χ p t) :
    Law p (sample μ χ) (fun t => graphOf μ D (w t)) (fun t => sample μ ((w t).probe χ)) := by
  filter_upwards [a,s] with t at' st
  exact at'.transport st
end
end

section
open scoped SchwartzMap
variable [CompleteSpace V] [IsFiniteMeasure μ]
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [MeasurableSpace B]
    [BorelSpace B] [FiniteDimensional ℝ B] {p : C(K,B)}
    {A : Submodule ℝ C(K,V)} {x : C(K,V)} {χ : C(K,V →L[ℝ] ℂ)}
    {w : B → Motion K V} {U : Set B}

def best (μ : Measure K) [IsFiniteMeasure μ] (A : Submodule ℝ C(K,V)) (x : C(K,V)) :=
  least (exactSpace μ A) (vector μ x)

theorem smooth_density (n : U ∈ 𝓝 (0:B)) (oU : IsOpen U)
    (sb : ContDiffOn ℝ ∞ (fun t => (w t).metric) U)
    (sa : ContDiffOn ℝ ∞ (fun t => (w t).probe χ) U)
    (one : ∀ y, (w 0).metric y = 1)
    (s : ∀ᶠ t in 𝓝 (0:B), Preserves μ (flat A x) (w t))
    (h : ∀ᶠ t in 𝓝 (0:B), Moves (w t) χ p t) :
    ∃ u : B → ℂ, ContDiff ℝ ∞ u ∧ ∀ f : 𝓢(B,ℂ),
      (∫ y, f (p y) * χ y ((best μ A x) y) ∂μ) = ∫ z, f z * u z := by
  have cd : ContDiff ℝ ∞ (field μ (E:=V) (F:=V)) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (n:=∞) (E:=C(K,V →L[ℝ] V)) (F:=L μ V →L[ℝ] L μ V) (field μ (E:=V) (F:=V))
  have b : ContDiffOn ℝ ∞ (fun t => field μ ((w t).metric)) U := cd.comp_contDiffOn sb
  have o := field_one (μ:=μ) _ one
  obtain ⟨u,c,a⟩ := regular (M:=exactSpace μ A) (x:=vector μ x) (p:=p)
    (r:=sample μ χ) (a:=fun t => sample μ ((w t).probe χ)) n b o (s.mono fun _ ht => ht.graph)
    (fun z hz v hv => sample_smooth (sa.contDiffAt (oU.mem_nhds hz)) hv)
    (moving_law s h)
  · refine ⟨u,c,fun f => Eq.trans ?_ (a f)⟩
    change _ = detector μ (field μ χ (best μ A x)) (restrict p f)
    rw [detector_apply]
    apply integral_congr_ae
    filter_upwards [field_ae χ (best μ A x)] with y hy
    rw [hy]
    rfl
end
end
end Route04.Var
end

noncomputable section

namespace Route04.Area
open Set Function Filter MeasureTheory
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H}
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {P : Chart E X} {L : Bump P} {t : E}
open Var

structure Frame (L : Bump P) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  op : E × H → V →L[ℝ] V
  cd : ∀ t, L.Valid t → ∀ y, ContDiffAt ℝ ∞ op (t,y)
  one : ∀ y, op (0,y) = 1

namespace Frame
variable (G : Frame L V)

def sectionMap (h : L.Valid t) : C(X,V →L[ℝ] V) :=
  ⟨fun y => G.op (t,y.val),continuous_iff_continuousAt.mpr fun y =>
    ContinuousAt.comp (f:=fun u : X => (t,u.val)) (G.cd t h y.val).continuousAt
      (continuousAt_const.prodMk continuous_subtype_val.continuousAt)⟩

def motion (t : E) : Motion X V :=
  if h : L.Valid t then ⟨h.act,h.factor,G.sectionMap h⟩
  else ⟨ContinuousMap.id X,1,ContinuousMap.const X 1⟩

lemma map (h : L.Valid t) : (G.motion t).map = h.act := by rw [motion,dif_pos h]

lemma weight (h : L.Valid t) : (G.motion t).w = h.factor := by rw [motion,dif_pos h]

lemma act (h : L.Valid t) (x : X) : (G.motion t).A x = G.op (t,x.val) := by
  rw [motion,dif_pos h]
  rfl

def gram (z : E × H) := L.weight z • (ContinuousLinearMap.adjoint (G.op z) * G.op z)

lemma gram_eq (h : L.Valid t) (x : X) : (G.motion t).metric x = G.gram (t,x.val) := by
  rw [motion,dif_pos h]
  rfl

lemma gram_smooth (h : L.Valid t) (y : H) : ContDiffAt ℝ ∞ G.gram (t,y) := by
  have d := G.cd t h y
  have s : ContDiff ℝ ∞ (ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=V) (F:=V)) :=
    by
      let B : (V →L[ℝ] V) ≃L[ℝ] (V →L[ℝ] V) :=
        (ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=V) (F:=V)).toContinuousLinearEquiv
      exact B.contDiff
  exact (h.weight_smooth y).smul ((s.contDiffAt.comp (t,y) d).mul d)

lemma starts (x : X) : (G.motion 0).metric x = 1 := by
  rw [G.gram_eq (L.valid.self_of_nhds),gram,G.one,L.weight_zero]
  simp [ContinuousLinearMap.adjoint_one]

theorem smooth [CompactSpace X] :
    ∀ᶠ t in 𝓝 (0:E), ContDiffAt ℝ ∞ (fun s => (G.motion s).metric) t :=
  smooth_on_compact (a:=G.gram) (L.valid.mono fun _ h => G.gram_smooth h)
    (L.valid.mono fun _ h => G.gram_eq h)
end Frame
end Route04.Area
end

noncomputable section

namespace Route04.Coeff
open Set Function Filter MeasureTheory Area Geo OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X : Set H} {P : Chart E X} {x : H}
variable {j k : ℕ} {M : Projector X} {L : Bump P} {t : E}
    {α β γ : AmbientForm H j} {η θ : AmbientForm H (j+1)}

section

abbrev Alt (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : ℕ) :=
  H [⋀^Fin j]→L[ℝ] ℂ

abbrev Idx (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  Fin (Module.finrank ℝ H)

abbrev Value (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : ℕ) :=
  EuclideanSpace ℂ (Fin j → Idx H)

def vec (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :=
  stdOrthonormalBasis ℝ H

def tuple (a : Fin j → Idx H) : Fin j → H := fun i => vec H (a i)

def encode : Alt H j →L[ℝ] Value H j :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j → Idx H => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun a => ContinuousAlternatingMap.apply ℝ H ℂ (tuple a)))

lemma dot (A B : Alt H j) :
    inner ℝ (encode A) (encode B) = ∑ a : Fin j → Idx H, inner ℝ (A (tuple a)) (B (tuple a)) :=
  PiLp.inner_apply _ _

lemma inject : Injective (encode (H:=H) (j:=j)) := by
  intro f g e
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply Module.Basis.ext_alternating (vec H).toBasis
  exact fun a _ => congrArg (fun u : Value H j => u a) e

def decode : Value H j →L[ℝ] Alt H j :=
  encode.toLinearMap.leftInverse.toContinuousLinearMap

lemma inverse (A : Alt H j) : decode (encode A) = A :=
  LinearMap.congr_fun (LinearMap.leftInverse_comp_of_inj (f:=encode.toLinearMap)
    (LinearMap.ker_eq_bot.mpr inject)) A
end

section

def plug (A : H →L[ℝ] H) : Alt H j →L[ℝ] Alt H j :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM A

lemma plug_apply (A : H →L[ℝ] H) (b : Alt H j) (v : Fin j → H) :
    plug A b v = b (fun i => A (v i)) := rfl

lemma plug_one : plug (1 : H →L[ℝ] H) (j:=j) = 1 := by
  ext b v
  rfl

lemma cd_plug {f : F → H →L[ℝ] H} {g : F → Alt H j}
    (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => plug (f x) (g x)) := by
  apply by_values
  intro v
  exact Route04.eval_smooth (v:=fun x => fun i => f x (v i))
    b (fun _ => a.clm_apply contDiff_const)

def rep (A : H →L[ℝ] H) : Value H j →L[ℝ] Value H j :=
  1 + encode.comp ((plug A - 1).comp decode)

lemma rep_apply (A : H →L[ℝ] H) (b : Alt H j) :
    rep A (encode b) = encode (plug A b) := by
  change encode b + encode (plug A (decode (encode b)) - decode (encode b)) = _
  rw [inverse,map_sub]
  abel

lemma rep_one : rep (1 : H →L[ℝ] H) (j:=j) = 1 := by
  simp [rep,plug_one]

lemma cd_rep : ContDiff ℝ ∞ (rep (H:=H) (j:=j)) :=
  by
    apply contDiff_clm_apply_iff.mpr
    intro v
    change ContDiff ℝ ∞ (fun A : H →L[ℝ] H => v + encode (plug A (decode v) - decode v))
    have a : ContDiff ℝ ∞ (fun A : H →L[ℝ] H => plug A (decode v) - decode v) :=
      (cd_plug contDiff_id (contDiff_const (c:=decode v))).sub contDiff_const
    exact contDiff_const.add ((encode (j:=j) (H:=H)).contDiff.comp a)
end
end Route04.Coeff
end

noncomputable section

namespace Route04.Area
open Set Function Filter MeasureTheory
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H}

section

namespace Bump
variable {P : Chart E X} (L : Bump P)

def core : Set H := P.V ∩ interior {y | L.a (P.g y) = 1}

lemma core_open : IsOpen L.core := P.openV.inter isOpen_interior

lemma core_mem {x : X} (hx : x ∈ P.target) (a : ∀ᶠ u in 𝓝 (P.coord x), L.a u = 1) :
    x.val ∈ L.core :=
  ⟨hx,mem_interior_iff_mem_nhds.mpr (P.sg.continuous.continuousAt.eventually a)⟩

lemma core_step {t} (h : L.Valid t) {y : X} (m : y.val ∈ L.core) :
    P.coord (h.act y) = P.coord y + t := by
  have i := P.back (x:=y) m.1
  have b : L.a (P.coord y) = 1 := interior_subset (s:={y | L.a (P.g y) = 1}) m.2
  have e := h.chart i
  rw [P.param_coord (x:=y) m.1] at e
  rw [e,P.coord_param (h.step_bij.mapsTo i)]
  change P.coord y + L.a (P.coord y) • t = _
  rw [b,one_smul]

lemma stays (c : IsCompact X) {Z : Set H} (cl : IsClosed Z) (i : Z ⊆ L.core) :
    ∀ᶠ t in 𝓝 (0:E), ∀ y ∈ X, L.slide (t,y) ∈ Z → y ∈ L.core := by
  apply uniform c (p:=fun z => L.slide z ∈ Z → z.2 ∈ L.core)
  intro x _
  by_cases m : x ∈ L.core
  · filter_upwards [continuousAt_snd (L.core_open.mem_nhds m)] with t h
    exact fun _ => h
  · have e : L.slide (0,x) = x := congrFun L.slide_zero x
    have n : L.slide (0,x) ∈ Zᶜ := by rw [e]; exact mt (@i x) m
    filter_upwards [L.slide_smooth.continuous.continuousAt (cl.isOpen_compl.mem_nhds n)]
      with t h
    exact fun w => False.elim (h w)
end Bump
end

section
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {P : Chart E X} {L : Bump P} {t : E}
open Var

def onX {χ : H → F} (s : ContDiff ℝ ∞ χ) (X : Set H) : C(X,F) :=
  ⟨fun x => χ x.val,s.continuous.comp continuous_subtype_val⟩

namespace Frame
variable (G : Frame L V) {χ : H → V →L[ℝ] ℂ}

def scan (G : Frame L V) (χ : H → V →L[ℝ] ℂ) (z : E × H) :=
  L.weight z • (χ (L.slide z)).comp (G.op z)

lemma scan_eq (c : ContDiff ℝ ∞ χ) (h : L.Valid t) (x : X) :
    (G.motion t).probe (onX c X) x = G.scan χ (t,x.val) := by
  rw [motion,dif_pos h]
  rfl

lemma scan_smooth (c : ContDiff ℝ ∞ χ) (h : L.Valid t) (y : H) :
    ContDiffAt ℝ ∞ (G.scan χ) (t,y) :=
  (h.weight_smooth y).smul (((c.comp L.slide_smooth).contDiffAt).clm_comp (G.cd t h y))

theorem probe [CompactSpace X] (c : ContDiff ℝ ∞ χ) :
    ∀ᶠ t in 𝓝 (0:E), ContDiffAt ℝ ∞ (fun s => (G.motion s).probe (onX c X)) t :=
  smooth_on_compact (a:=G.scan χ) (L.valid.mono fun _ h => G.scan_smooth c h)
    (L.valid.mono fun _ h => G.scan_eq c h)

theorem moves [CompactSpace X] (c : ContDiff ℝ ∞ χ) (i : tsupport χ ⊆ L.core) :
    ∀ᶠ t in 𝓝 (0:E), Moves (G.motion t) (onX c X) P.coord t := by
  have k := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace X)
  filter_upwards [L.valid,L.stays k (isClosed_tsupport χ) i] with t ht w
  unfold Moves
  rw [G.map ht]
  intro x a
  apply L.core_step ht
  exact w x.val x.property (subset_tsupport χ a)
end Frame
end
end Route04.Area
end

noncomputable section

namespace Route04.Coeff
open Set Function Filter MeasureTheory Area Geo OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X : Set H} {P : Chart E X} {x : H}
variable {j k : ℕ} {M : Projector X} {L : Bump P} {t : E}
    {α β γ : AmbientForm H j} {η θ : AmbientForm H (j+1)}

def field (M : Projector X) (α : AmbientForm H j) : AmbientForm H j :=
  fun x => plug (M.p x) (α x)

lemma field_apply (M : Projector X) (α : AmbientForm H j) (x : H) (v : Fin j → H) :
    field M α x v = α x (fun i => M.p x (v i)) := rfl

lemma cd_field (M : Projector X) (s : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (field M α) :=
  cd_plug M.cd s

def sec (M : Projector X) (s : ContDiff ℝ ∞ α) : C(X,Value H j) :=
  onX (encode.contDiff.comp (cd_field M s)) X

lemma sec_eq (M : Projector X) (s : ContDiff ℝ ∞ α) (x : X) :
    sec M s x = encode (field M α x.val) := rfl

lemma sec_congr (M : Projector X) (s : ContDiff ℝ ∞ α) (r : ContDiff ℝ ∞ β)
    (h : EqOn α β X) : sec M s = sec M r := by
  ext1 x
  rw [sec_eq,sec_eq,field,field,h x.property]

lemma sec_add (M : Projector X) (s : ContDiff ℝ ∞ α) (r : ContDiff ℝ ∞ β) :
    sec M (s.add r) = sec M s + sec M r := by
  ext1 x
  rw [ContinuousMap.add_apply,sec_eq,sec_eq,sec_eq]
  simp only [field,map_add]

lemma sec_sub (M : Projector X) (s : ContDiff ℝ ∞ α) (r : ContDiff ℝ ∞ β) :
    sec M (s.sub r) = sec M s - sec M r := by
  ext1 x
  rw [ContinuousMap.sub_apply,sec_eq,sec_eq,sec_eq]
  simp only [field,map_sub]

lemma sec_smul (M : Projector X) (s : ContDiff ℝ ∞ α) (c : ℝ) :
    sec M (s.const_smul c) = c • sec M s := by
  ext1 x
  rw [ContinuousMap.smul_apply,sec_eq,sec_eq]
  simp only [field,map_smul]
end Route04.Coeff
end

noncomputable section

namespace Route04.Geo
open Set Function Filter MeasureTheory Area
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X : Set H} {P : Chart E X} {x : H}
variable {L : Bump P} {t : E}

section

lemma back {f g : H → H} (s : ContDiff ℝ ∞ f) (r : ContDiff ℝ ∞ g)
    (l : LeftInverse g f) (u : IsUnit (fderiv ℝ f x)) :
    Ring.inverse (fderiv ℝ f x) = fderiv ℝ g (f x) := by
  have h : fderiv ℝ g (f x) * fderiv ℝ f x = 1 := by
    change (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = 1
    rw [← fderiv_comp x (r.differentiable (by simp) _) (s.differentiable (by simp) _),
      l.id,fderiv_id]
    rfl
  calc
    _ = (fderiv ℝ g (f x) * fderiv ℝ f x) * Ring.inverse (fderiv ℝ f x) := by rw [h,one_mul]
    _ = _ := by rw [mul_assoc,Ring.mul_inverse_cancel _ u,mul_one]

lemma inverse_slide (h : L.Valid t) :
    ∃ g : H → H, ContDiff ℝ ∞ g ∧ LeftInverse g (part L.slide t) ∧
      RightInverse g (part L.slide t) ∧ MapsTo g X X := by
  obtain ⟨g,r,l,i⟩ := h.ambient.inverse
  refine ⟨g,r,l,i,?_⟩
  intro y hy
  obtain ⟨x,hx,e⟩ := h.slide_surj hy
  rw [← e,l x]
  exact hx
end

section

def shift (M : Projector X) (L : Bump P) (z : E × H) : H →L[ℝ] H :=
  Ring.inverse (fderiv ℝ (part L.slide z.1) z.2) * M.p (L.slide z) + 1 - M.p z.2

lemma shift_zero (M : Projector X) (L : Bump P) (y : H) : shift M L (0,y) = 1 := by
  have e : L.slide (0,y) = y := congrFun L.slide_zero y
  simp only [shift,e,L.slide_zero,fderiv_id]
  change Ring.inverse (1:H →L[ℝ] H) * M.p y + 1 - M.p y = 1
  rw [Ring.inverse_one,one_mul]
  abel

lemma cd_shift (M : Projector X) (h : L.Valid t) (y : H) :
    ContDiffAt ℝ ∞ (shift M L) (t,y) := by
  letI := FiniteDimensional.complete ℝ H
  have r : ContDiffAt ℝ ∞ Ring.inverse (fderiv ℝ (part L.slide t) y) :=
    contDiffAt_ringInverse ℝ (h.ambient.unit y).unit
  exact (((r.comp (t,y) (smooth_diff L.slide_smooth).contDiffAt).mul
    (M.cd.comp L.slide_smooth).contDiffAt).add contDiffAt_const).sub
      (M.cd.comp contDiff_snd).contDiffAt

lemma shift_eq (M : Projector X) (h : L.Valid t) {y : H} (m : y ∈ X) (v : H) :
    fderiv ℝ (part L.slide t) y (M.p y (shift M L (t,y) v)) =
      M.p (L.slide (t,y)) v := by
  obtain ⟨g,r,l,_,i⟩ := inverse_slide h
  let f := part L.slide t
  have w := M.preserves (h.slide_mem m) r i v
  change M.p (g (f y)) (fderiv ℝ g (f y) (M.p (f y) v)) =
    fderiv ℝ g (f y) (M.p (f y) v) at w
  have k := back h.ambient.smooth r l (h.ambient.unit y)
  rw [l y,← k] at w
  change fderiv ℝ f y (M.p y
    (Ring.inverse (fderiv ℝ f y) (M.p (f y) v) + v - M.p y v)) = M.p (f y) v
  rw [map_sub,map_add,w,M.idem m,add_sub_cancel_right,
    ← mul_apply_eq_comp,Ring.mul_inverse_cancel _ (h.ambient.unit y)]
  rfl
end
end Route04.Geo
end

noncomputable section

namespace Route04.Coeff
open Set Function Filter MeasureTheory Area Geo OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X : Set H} {P : Chart E X} {x : H}
variable {j k : ℕ} {M : Projector X} {L : Bump P} {t : E}
    {α β γ : AmbientForm H j} {η θ : AmbientForm H (j+1)}

section

def frame (M : Projector X) (L : Bump P) (j : ℕ) : Frame L (Value H j) where
  op := rep ∘ Geo.shift M L
  cd := fun _ h y => cd_rep.contDiffAt.comp _ (cd_shift M h y)
  one := fun y => by rw [Function.comp_apply,Geo.shift_zero,rep_one]
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

lemma carries (M : Projector X) (h : L.Valid t) (s : ContDiff ℝ ∞ α) :
    ((frame M L j).motion t).carries (sec M s) (sec M (cd_drag h.ambient.smooth s)) := by
  intro y
  rw [(frame M L j).act h,(frame M L j).map h,sec_eq,sec_eq]
  change rep (Geo.shift M L (t,y.val)) (encode (field M (drag (part L.slide t) α) y.val)) =
    encode (field M α (L.slide (t,y.val)))
  rw [rep_apply]
  congr 1
  apply ContinuousAlternatingMap.ext
  intro v
  rw [plug_apply,field_apply,drag_apply,field_apply]
  simp only [Geo.shift_eq M h y.property]
  rfl

lemma carries_eq (M : Projector X) (h : L.Valid t) (s : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ β)
    (e : EqOn (drag (part L.slide t) α) β X) :
    ((frame M L j).motion t).carries (sec M s) (sec M b) := by
  rw [← sec_congr M (cd_drag h.ambient.smooth s) b e]
  exact carries M h s
end

section

def exactForms (M : Projector X) (j : ℕ) : Submodule ℝ C(X,Value H (j+1)) where
  carrier := {v | ∃ β : AmbientForm H j, ∃ b : ContDiff ℝ ∞ β, sec M (cd_d b) = v}
  add_mem' := by
    rintro f g ⟨α,a,rfl⟩ ⟨β,b,rfl⟩
    refine ⟨α+β,a.add b,?_⟩
    rw [← sec_add]
    apply sec_congr
    intro y _
    exact extDeriv_add (a.differentiable (by simp) y) (b.differentiable (by simp) y)
  zero_mem' := by
    have a : ContDiff ℝ ∞ (0 : AmbientForm H j) := contDiff_const
    refine ⟨0,a,?_⟩
    have h := sec_sub M (cd_d a) (cd_d a)
    rw [sub_self] at h
    refine (sec_congr M _ _ ?_).trans h
    intro y _
    have e := d_sub a a
    rw [sub_self] at e
    exact congrFun e y
  smul_mem' := by
    rintro c f ⟨α,a,rfl⟩
    refine ⟨c • α,a.const_smul c,?_⟩
    rw [← sec_smul]
    apply sec_congr
    intro y _
    rw [extDeriv_smul]

lemma flat_iff (M : Projector X) (s : ContDiff ℝ ∞ η) {v : C(X,Value H (j+1))} :
    v ∈ Var.flat (exactForms M j) (sec M s) ↔
      ∃ β : AmbientForm H j, ∃ b : ContDiff ℝ ∞ β, sec M (s.add (cd_d b)) = v := by
  constructor
  · rintro ⟨β,b,h⟩
    exact ⟨β,b,by rw [sec_add M s (cd_d b),h]; abel⟩
  · rintro ⟨β,b,rfl⟩
    exact ⟨β,b,by rw [sec_add M s (cd_d b)]; abel⟩
end

section
open Wedge

def path (f : H → H) (z : ℝ × H) := z.2 + z.1 • (f z.2 - z.2)

lemma cd_path {f : H → H} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (path f) :=
  contDiff_snd.add (contDiff_fst.smul ((h.comp contDiff_snd).sub contDiff_snd))

def Inside (f : H → H) (X U : Set H) :=
  ∀ x ∈ X, ∀ a ∈ Icc (0:ℝ) 1, path f (a,x) ∈ U

lemma local_path (L : Bump P) (k : IsCompact X) {U : Set H} (o : IsOpen U) (i : X ⊆ U) :
    ∀ᶠ t in 𝓝 (0:E), Inside (part L.slide t) X U := by
  have a : Continuous (fun z : E × H × ℝ => path (part L.slide z.1) (z.2.2,z.2.1)) := by
    have c : Continuous (fun z : E × H × ℝ => L.slide (z.1,z.2.1)) :=
      L.slide_smooth.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_fst.comp continuous_snd).add ((continuous_snd.comp continuous_snd).smul
      (c.sub (continuous_fst.comp continuous_snd)))
  obtain ⟨W,R,w,_,j,l,r⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=(0:E))) (k.prod (isCompact_Icc (a:=(0:ℝ)) (b:=1)))
    (o.preimage a) (by
      rintro ⟨t,x,s⟩ ⟨ht,hx,_⟩
      change t = 0 at ht
      subst t
      change path (part L.slide 0) (s,x) ∈ U
      rw [L.slide_zero]
      simpa [path] using i hx)
  filter_upwards [w.mem_nhds (j (mem_singleton _))] with t ht x hx s hs
  exact r (show (t,x,s) ∈ W ×ˢ R from ⟨ht,l (show (x,s) ∈ X ×ˢ Icc (0:ℝ) 1 from ⟨hx,hs⟩)⟩)

lemma homotopy {f : H → H} (h : ContDiff ℝ ∞ f) {U : Set H} (m : Inside f X U)
    (s : ContDiff ℝ ∞ η) (z : ClosedOn U η) :
    ∃ β : AmbientForm H j, ContDiff ℝ ∞ β ∧ EqOn (extDeriv β) (drag f η - η) X := by
  have a := cd_path h
  refine ⟨sweep (drag (path f) η),cd_sweep (cd_drag a s),?_⟩
  have e (t : ℝ) : endForm t (drag (path f) η) = drag (fun x => path f (t,x)) η :=
    drag_comp (contDiff_const.prodMk contDiff_id) a η
  have e₁ : (fun x => path f (1,x)) = f := by funext x; simp [path]
  have e₀ : (fun x => path f (0,x)) = id := by funext x; simp [path]
  rw [d_sweep (cd_drag a s),e,e,e₁,e₀,drag_id,d_drag a s]
  intro x hx
  rw [Pi.sub_apply]
  suffices b : sweep (drag (path f) (extDeriv η)) x = 0 by rw [b,sub_zero]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [sweep_eval (cd_drag a (cd_d s))]
  change _ = (0:ℂ)
  trans ∫ _t in (0:ℝ)..1, (0:ℂ)
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [drag_apply,z _ (m x hx t ht)]
    rfl
  · simp
end

section

lemma drag_plus (f : H → H) (α β : AmbientForm H j) :
    drag f (α + β) = drag f α + drag f β := by
  funext x
  exact ContinuousAlternatingMap.ext fun _ => rfl

lemma d_plus (a : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ β) :
    extDeriv (α + β) = extDeriv α + extDeriv β := by
  funext x
  exact extDeriv_add (a.differentiable (by simp) x) (b.differentiable (by simp) x)
variable {f g : H → H}

lemma adjust (s : ContDiff ℝ ∞ f) (a : ContDiff ℝ ∞ α)
    (b : ContDiff ℝ ∞ β) (w : EqOn (extDeriv α) (drag f η - η) X) :
    EqOn (drag f (η + extDeriv β)) (η + extDeriv (α + drag f β)) X := by
  rw [drag_plus,d_plus a (cd_drag s b),d_drag s b]
  intro y hy
  simp only [Pi.add_apply,w hy,Pi.sub_apply]
  abel

lemma adjust_back (s : ContDiff ℝ ∞ f) (r : ContDiff ℝ ∞ g) (l : LeftInverse g f)
    (a : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ β)
    (w : EqOn (extDeriv α) (drag f η - η) X) :
    EqOn (drag f (η + extDeriv (drag g (β - α)))) (η + extDeriv β) X := by
  rw [drag_plus,← d_drag s (cd_drag (η:=β-α) r (b.sub a)),drag_comp s r,l.id,Wedge.drag_id,d_sub b a]
  intro y hy
  simp only [Pi.add_apply,w hy,Pi.sub_apply]
  abel
end
end Route04.Coeff
end

noncomputable section

namespace Route04.Area
open Set Function Filter MeasureTheory
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H}

section
variable [MeasurableSpace H] {μ : Measure X} {g : X → F}

def Near (μ : Measure X) (g : X → F) (x : X) :=
  ∃ U : Set H, IsOpen U ∧ x.val ∈ U ∧
    ∃ f : H → F, ContDiff ℝ ∞ f ∧ ∀ᵐ y ∂μ, y.val ∈ U → g y = f y.val

def Patch (μ : Measure X) (g : X → F) (S : Set H) :=
  IsCompact (closure S) ∧ ∃ U : Set H, IsOpen U ∧ closure S ⊆ U ∧
    ∃ f : H → F, ContDiff ℝ ∞ f ∧ ∀ᵐ y ∂μ, y.val ∈ U → g y = f y.val

lemma Patch.mono {S T : Set H} (h : Patch μ g T) (i : S ⊆ T) : Patch μ g S := by
  obtain ⟨k,U,o,r,e⟩ := h
  exact ⟨k.of_isClosed_subset isClosed_closure (closure_mono i),U,o,(closure_mono i).trans r,e⟩

lemma Patch.join {S T : Set H} (h : Patch μ g S) (j : Patch μ g T) :
    Patch μ g (S ∪ T) := by
  obtain ⟨c,U,o,r,a,d,m⟩ := h
  obtain ⟨k,V,p,i,b,e,n⟩ := j
  obtain ⟨q,s,_,z,w⟩ := cutoff c o r
  let W := interior {y | q y = 1}
  have left : closure S ⊆ W := fun y hy => mem_interior_iff_mem_nhds.mpr (w y hy)
  refine ⟨by rw [closure_union]; exact c.union k,W ∪ V,isOpen_interior.union p,
    by rw [closure_union]; exact union_subset_union left i,
    fun y => q y • a y + (1 - q y) • b y,(s.smul d).add ((contDiff_const.sub s).smul e),?_⟩
  filter_upwards [m,n] with y hy ny h
  by_cases u : y.val ∈ U
  · rcases h with j|j
    · have t : q y.val = 1 := interior_subset (s:={y | q y=1}) j
      simp [t,hy u]
    · rw [← hy u,← ny j,← add_smul,add_comm,sub_add_cancel,one_smul]
  have t := image_eq_zero_of_notMem_tsupport (mt (@z y.val) u)
  have v : y.val ∈ V := h.resolve_left (by
    intro j
    have a : q y.val = 1 := interior_subset (s:={y | q y=1}) j
    exact zero_ne_one (t.symm.trans a))
  simp [t,ny v]

theorem join (c : IsCompact X) (h : ∀ x, Near μ g x) :
    ∃ f : H → F, ContDiff ℝ ∞ f ∧ ∀ᵐ y ∂μ, g y = f y.val := by
  have k : Patch μ g X := by
    refine c.induction_on (p:=Patch μ g) ?_ ?_ ?_ ?_
    · exact ⟨by simp,∅,isOpen_empty,by simp,fun _ => 0,contDiff_const,
        Eventually.of_forall fun _ j => False.elim j⟩
    · exact fun _ _ i t => t.mono i
    · exact fun _ _ a b => a.join b
    · intro x hx
      obtain ⟨U,o,i,e⟩ := h ⟨x,hx⟩
      obtain ⟨K,k,p,r⟩ := exists_compact_between isCompact_singleton o
        (singleton_subset_iff.mpr i)
      exact ⟨K,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp
        (p (mem_singleton _))),by rw [Patch,k.isClosed.closure_eq]; exact ⟨k,U,o,r,e⟩⟩
  obtain ⟨_,U,_,i,f,s,e⟩ := k
  exact ⟨f,s,e.mono fun y h => h (i (subset_closure y.property))⟩
end

section
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {P : Chart E X} {L : Bump P} {t : E}
open Var

section
variable [FiniteDimensional ℝ V] {μ : Measure X} {g : X → V}

theorem assemble (c : IsCompact X) (h : ∀ x : X, ∀ q : V →L[ℝ] ℂ,
    Near μ (fun y => q (g y)) x) :
    ∃ f : H → V, ContDiff ℝ ∞ f ∧ ∀ᵐ y ∂μ, g y = f y.val := by
  let e := stdOrthonormalBasis ℝ V
  let q := fun j => Complex.ofRealCLM.comp (innerSL ℝ (e j))
  choose f sf hf using fun j => Area.join c (fun x => h x (q j))
  refine ⟨fun y => ∑ j, (f j y).re • e j,ContDiff.sum (fun j _ =>
    (Complex.reCLM.contDiff.comp (sf j)).smul contDiff_const),?_⟩
  filter_upwards [ae_all_iff.mpr hf] with y hy
  conv_lhs => rw [← e.sum_repr (g y)]
  apply Finset.sum_congr rfl
  intro j _
  have b : ((inner ℝ (e j) (g y)) : ℂ) = f j y.val := hy j
  rw [← b,Complex.ofReal_re,OrthonormalBasis.repr_apply_apply]
end

section
open scoped SchwartzMap
variable [CompactSpace X]

namespace Frame
variable (G : Frame L V) {χ : H → V →L[ℝ] ℂ}
    {A : Submodule ℝ C(X,V)} {x : C(X,V)}

def Stable (G : Frame L V) (D : Set C(X,V)) :=
  (∀ᶠ t in 𝓝 (0:E), ∀ f ∈ D, ∃ g ∈ D, (G.motion t).carries f g) ∧
  (∀ᶠ t in 𝓝 (0:E), ∀ g ∈ D, ∃ f ∈ D, (G.motion t).carries f g)

theorem preserves (v : Volume E X) {D : Set C(X,V)} (s : G.Stable D) :
    ∀ᶠ t in 𝓝 (0:E), Preserves v.measure D (G.motion t) := by
  filter_upwards [L.valid,s.1,s.2] with t ht a b
  refine ⟨?_,a,b⟩
  rw [G.map ht,G.weight ht]
  exact ht.transform v

theorem local_density (v : Volume E X) (s : G.Stable (flat A x))
    (c : ContDiff ℝ ∞ χ) (i : tsupport χ ⊆ L.core) :
    ∃ u : E → ℂ, ContDiff ℝ ∞ u ∧ ∀ f : 𝓢(E,ℂ),
      (∫ y, f (P.coord y) * χ y.val ((best v.measure A x) y) ∂v.measure) =
        ∫ z, f z * u z := by
  obtain ⟨U,j,o,m⟩ := mem_nhds_iff.mp (G.smooth.and (G.probe c))
  exact smooth_density (o.mem_nhds m) o (fun _ h => (j h).1.contDiffWithinAt)
    (fun _ h => (j h).2.contDiffWithinAt)
    G.starts (G.preserves v s) (G.moves c i)
end Frame
end
end

section

namespace Volume
variable (v : Volume E X) (P : Chart E X)

def pull (P : Chart E X) (g : X → F) : E → F :=
  P.U.indicator (fun x => P.rho x • g (P.param x))

lemma integrable {g : X → F} (h : Integrable g v.measure) : Integrable (pull P g) := by
  have k : Integrable g P.localVolume := (v.restrict P) ▸ h.integrableOn
  have a := (integrable_map_measure k.aestronglyMeasurable P.param_meas.aemeasurable).mp k
  have m : Measurable P.density := P.rho_cont.measurable.ennreal_ofReal
  rw [restrict_withDensity P.openU.measurableSet,integrable_withDensity_iff_integrable_smul'
    m (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at a
  apply (integrable_indicator_iff P.openU.measurableSet).mpr
  simpa only [IntegrableOn,Chart.density,ENNReal.toReal_ofReal (P.rho_nn _),Function.comp_apply] using a

lemma ae_in {r : X → Prop} (h : ∀ᵐ x ∂volume.restrict P.U, r (P.param x)) :
    ∀ᵐ x ∂v.measure.restrict P.target, r x := by
  obtain ⟨S,i,m,z⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have g : ∀ᵐ y ∂v.measure.restrict P.target, P.coord y ∉ S := by
    rw [v.restrict P,Chart.localVolume]
    apply (ae_map_iff P.param_meas.aemeasurable (P.coord.continuous.measurable m.compl)).mpr
    rw [restrict_withDensity P.openU.measurableSet]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    have w : ∀ᵐ x ∂volume.restrict P.U, x ∉ S := by rw [ae_iff]; simpa using z
    filter_upwards [w,ae_restrict_mem P.openU.measurableSet] with x hx hu
    rw [P.coord_param hu]
    exact hx
  filter_upwards [g,ae_restrict_mem P.open_target.measurableSet] with y hy ht
  by_contra hr
  exact hy (i (by change ¬ r (P.param (P.coord y)); rw [P.param_coord ht]; exact hr))
end Volume
end

section

namespace Volume
variable (v : Volume E X) (P : Chart E X)

lemma test {g : X → ℂ} (h : Integrable g v.measure) (z : ∀ y ∉ P.target, g y = 0)
    {φ : E → ℂ} (c : Continuous φ) :
    (∫ u, φ u * pull P g u) = ∫ y, φ (P.coord y) * g y ∂v.measure := by
  have k : AEStronglyMeasurable (fun y => φ (P.coord y) * g y) v.measure :=
    (c.comp P.coord.continuous).aestronglyMeasurable.mul h.aestronglyMeasurable
  rw [v.supported P k (fun y hy => by rw [z y hy,mul_zero]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=P.U) (f:=fun u => φ u * pull P g u)
      (fun x hx => by simp [pull,indicator_of_notMem hx])]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem P.openU.measurableSet] with u hu
  rw [P.coord_param hu,pull,indicator_of_mem hu,mul_smul_comm]

lemma shape {g : X → ℂ} {f : E → ℂ} (h : ∀ᵐ u, pull P g u = f u) :
    ∀ᵐ y ∂v.measure.restrict P.target, g y = (P.rho (P.coord y))⁻¹ • f (P.coord y) := by
  apply v.ae_in P
  filter_upwards [ae_restrict_mem P.openU.measurableSet,ae_restrict_of_ae h] with u hu e
  rw [P.coord_param hu,← e,pull,indicator_of_mem hu,inv_smul_smul₀ (P.rho_pos hu).ne']
end Volume
end
end

section
open scoped SchwartzMap
variable [MeasurableSpace E] [BorelSpace E]

lemma unique {h f : E → ℂ} (k : Integrable h) (s : ContDiff ℝ ∞ f)
    (a : ∀ φ : 𝓢(E,ℂ), (∫ u, φ u * h u) = ∫ u, φ u * f u) :
    ∀ᵐ u, h u = f u := by
  apply ae_eq_of_integral_contDiff_smul_eq k.locallyIntegrable s.continuous.locallyIntegrable
  intro g c m
  let φ := fun z => (g z : ℂ)
  have d : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp c
  have t : HasCompactSupport φ := m.comp_left (f:=g) (g:=Complex.ofReal) (by simp)
  have b := a (t.toSchwartzMap d)
  change (∫ u, (g u : ℂ) * h u) = ∫ u, (g u : ℂ) * f u at b
  simpa only [Complex.real_smul] using b
end

section
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {P : Chart E X} {L : Bump P} {t : E}
open Var

section
variable [CompactSpace X]

section

namespace Frame
variable (G : Frame L V) {χ : H → V →L[ℝ] ℂ}
    {A : Submodule ℝ C(X,V)} {x : C(X,V)}

theorem read_shape (v : Volume E X) (s : G.Stable (flat A x))
    (c : ContDiff ℝ ∞ χ) (i : tsupport χ ⊆ L.core) :
    ∃ u : E → ℂ, ContDiff ℝ ∞ u ∧
      ∀ᵐ y ∂v.measure.restrict P.target, χ y.val (best v.measure A x y) =
        (P.rho (P.coord y))⁻¹ • u (P.coord y) := by
  obtain ⟨u,k,t⟩ := G.local_density v s c i
  let g := fun y : X => χ y.val (best v.measure A x y)
  have g₀ : ∀ y ∉ P.target, g y = 0 := by
    intro y n
    have a := image_eq_zero_of_notMem_tsupport (f:=χ) (x:=y.val)
      (fun h => n (i h).1)
    simp [g,a]
  have gi : Integrable g v.measure :=
    (in_L (onX c X) (best v.measure A x)).integrable (by norm_num)
  refine ⟨u,k,v.shape P (unique (v.integrable P gi) k ?_)⟩
  intro f
  exact (v.test P gi g₀ f.continuous).trans (t f)
end Frame
end

section

namespace Frame
variable (G : Frame L V) {A : Submodule ℝ C(X,V)} {x : C(X,V)} {z : X}

lemma component (v : Volume E X) (s : G.Stable (flat A x))
    (m : z.val ∈ L.core) (q : V →L[ℝ] ℂ) :
    Near v.measure (fun y => q (best v.measure A x y)) z := by
  obtain ⟨b,d,_,k,a⟩ := cutoff isCompact_singleton L.core_open (singleton_subset_iff.mpr m)
  let χ := fun y => b y • q
  have c : ContDiff ℝ ∞ χ := d.smul contDiff_const
  have i : tsupport χ ⊆ L.core := by
    apply Subset.trans _ k
    apply closure_mono
    intro y hy
    exact fun e => hy (by change b y • q = 0; rw [e]; exact zero_smul ℝ q)
  obtain ⟨u,r,h⟩ := G.read_shape v s c i
  let f := fun y => (P.rho y)⁻¹ • u y
  have fs : ContDiffOn ℝ ∞ f P.U := by
    intro y hy
    exact (((P.rho_smooth hy).inv (P.rho_pos hy).ne').smul r.contDiffAt).contDiffWithinAt
  have j := P.back (x:=z) m.1
  obtain ⟨w,dw,e⟩ := extend_on isCompact_singleton P.openU (singleton_subset_iff.mpr j) fs
  have a' := a z.val (mem_singleton _)
  have e' : ∀ᶠ y in 𝓝 z.val, w (P.g y) = f (P.g y) :=
    P.sg.continuous.continuousAt.eventually (e _ (mem_singleton _))
  obtain ⟨U,t,o,y⟩ := mem_nhds_iff.mp ((P.openV.eventually_mem m.1).and (a'.and e'))
  refine ⟨U,o,y,w ∘ P.g,dw.comp P.sg,?_⟩
  filter_upwards [(ae_restrict_iff' P.open_target.measurableSet).mp h] with y hy hu
  obtain ⟨e₁,e₂,e₃⟩ := t hu
  have hh := hy e₁
  change (b y.val • q) _ = f (P.g y.val) at hh
  rw [e₂,one_smul] at hh
  exact hh.trans e₃.symm
end Frame
end
end

section
variable [CompactSpace X] [FiniteDimensional ℝ V]
    {A : Submodule ℝ C(X,V)} {x : C(X,V)}
variable (E) in

def Mobile (D : Set C(X,V)) : Prop :=
  ∀ y : X, ∃ (_P : Chart E X) (M : Bump _P) (G : Frame M V),
    y.val ∈ M.core ∧ G.Stable D

theorem smooth_best (v : Volume E X) (h : Mobile E (flat A x)) :
    ∃ f : H → V, ∃ sf : ContDiff ℝ ∞ f, vector v.measure (onX sf X) = best v.measure A x := by
  have k := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace X)
  obtain ⟨f,d,e⟩ := assemble k (μ:=v.measure) (g:=fun y => best v.measure A x y) (by
    intro y q
    obtain ⟨P,M,G,c,s⟩ := h y
    exact G.component v s c q)
  refine ⟨f,d,Lp.ext ?_⟩
  filter_upwards [e,vector_ae (μ:=v.measure) (onX d X)] with y hy ty
  exact ty.trans hy.symm

theorem minimize (v : Volume E X) (h : Mobile E (flat A x)) :
    ∃ f : H → V, ∃ sf : ContDiff ℝ ∞ f,
      vector v.measure (onX sf X) - vector v.measure x ∈ exactSpace v.measure A ∧
      ∀ b : C(X,V), b ∈ A → (∫ y, inner ℝ (f y.val) (b y) ∂v.measure) = 0 := by
  obtain ⟨f,d,e⟩ := smooth_best v h
  refine ⟨f,d,by rw [e]; exact least_sub _ _,?_⟩
  intro b hb
  have o := least_orth (exactSpace v.measure A) (vector v.measure x)
  have m : vector v.measure b ∈ exactSpace v.measure A :=
    subset_closure (show vector v.measure b ∈ A.map (vector v.measure).toLinearMap from ⟨b,hb,rfl⟩)
  have w := ((exactSpace v.measure A).mem_orthogonal' _).mp o _ m
  change inner ℝ (best v.measure A x) _ = 0 at w
  rw [← e,inner_vector] at w
  exact w
end
end
end Route04.Area
end

noncomputable section

namespace Route04.Coeff
open Set Function Filter MeasureTheory Area Geo OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X : Set H} {P : Chart E X} {x : H}
variable {j k : ℕ} {M : Projector X} {L : Bump P} {t : E}
    {α β γ : AmbientForm H j} {η θ : AmbientForm H (j+1)}

section
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
open Wedge

lemma stable (M : Projector X) (L : Bump P) (k : IsCompact X)
    {U : Set H} (o : IsOpen U) (i : X ⊆ U)
    (s : ContDiff ℝ ∞ η) (z : ClosedOn U η) :
    (frame M L (j+1)).Stable (Var.flat (exactForms M j) (sec M s)) := by
  constructor
  · filter_upwards [L.valid,local_path L k o i] with t h m v hv
    obtain ⟨β,b,rfl⟩ := (flat_iff M s).mp hv
    obtain ⟨α,a,w⟩ := homotopy h.ambient.smooth m s z
    have c : ContDiff ℝ ∞ (α + drag (part L.slide t) β) := a.add (cd_drag h.ambient.smooth b)
    exact ⟨sec M (s.add (cd_d c)),(flat_iff M s).mpr ⟨_,c,rfl⟩,
      carries_eq M h _ _ (adjust h.ambient.smooth a b w)⟩
  · filter_upwards [L.valid,local_path L k o i] with t h m v hv
    obtain ⟨β,b,rfl⟩ := (flat_iff M s).mp hv
    obtain ⟨α,a,w⟩ := homotopy h.ambient.smooth m s z
    obtain ⟨g,r,l,_⟩ := inverse_slide h
    have c : ContDiff ℝ ∞ (drag g (β-α)) := cd_drag r (b.sub a)
    exact ⟨sec M (s.add (cd_d c)),(flat_iff M s).mpr ⟨_,c,rfl⟩,
      carries_eq M h _ _ (adjust_back h.ambient.smooth r l a b w)⟩

theorem mobile (W : Space E X) {U : Set H} (o : IsOpen U) (i : X ⊆ U)
    (s : ContDiff ℝ ∞ η) (z : ClosedOn U η) :
    Mobile E (Var.flat (exactForms W.M j) (sec W.M s)) := by
  intro y
  obtain ⟨Q,a⟩ := W.atlas y
  obtain ⟨B,b⟩ := Bump.exists_at (Q.back a)
  exact ⟨Q,B,frame W.M B (j+1),B.core_mem a b,stable W.M B W.compact o i s z⟩
end

section

def fiber (M : Projector X) (x : X) : Value H j →L[ℝ] Value H j :=
  encode.comp ((plug (M.p x.val)).comp decode)

lemma field_idem (M : Projector X) (α : AmbientForm H j) (h : x ∈ X) :
    field M (field M α) x = field M α x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [field_apply,field_apply,field_apply]
  simp only [M.idem h]

lemma sec_field (M : Projector X) (s : ContDiff ℝ ∞ α) :
    sec M (cd_field M s) = sec M s :=
  ContinuousMap.ext fun y => congrArg encode (field_idem M α y.property)

lemma fiber_sec (M : Projector X) (s : ContDiff ℝ ∞ α) (x : X) :
    fiber M x (sec M s x) = sec M s x := by
  rw [sec_eq]
  change encode (plug _ (decode (encode _))) = _
  rw [inverse]
  exact congrArg encode (field_idem M α x.property)

lemma fiber_closed [CompactSpace X] {f : C(X,Value H (j+1))}
    (h : f ∈ (exactForms M j).topologicalClosure) (x : X) :
    fiber M x (f x) = f x := by
  let A := exactForms M j
  have c : Continuous (fun g : C(X,Value H (j+1)) => g x) := (ContinuousMap.evalCLM ℝ x).continuous
  refine closure_minimal (s:=(A : Set C(X,Value H (j+1))))
    (t:={g | fiber M x (g x) = g x}) ?_ (isClosed_eq ((fiber M x).continuous.comp c) c) h
  rintro _ ⟨α,a,rfl⟩
  exact fiber_sec M (cd_d a) x

lemma reconstruct [CompactSpace X] (s : ContDiff ℝ ∞ η) {f : H → Value H (j+1)}
    (r : ContDiff ℝ ∞ f) (h : onX r X - sec M s ∈ (exactForms M j).topologicalClosure) :
    sec M ((decode (H:=H) (j:=j+1)).contDiff.comp r) = onX r X := by
  ext1 x
  have u := fiber_closed h x
  rw [ContinuousMap.sub_apply,map_sub,fiber_sec M s,sub_left_inj] at u
  exact u
end
end Route04.Coeff
end

noncomputable section

namespace Route04.Avg
open Set Function Filter MeasureTheory
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H}
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
open Area
variable {P : Chart E X} {L : Bump P} {t : E}
open Var
variable [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {u v : C(X,V)}
   {S T U : Set X} {D : Set C(X,V)} {a b : ℝ}

section

def loss (μ : Measure X) (v : C(X,V)) : ℝ := ∫ x, ‖v x‖ ∂μ

lemma int_norm (μ : Measure X) [IsFiniteMeasure μ] (v : C(X,V)) :
    Integrable (fun x => ‖v x‖) μ :=
  v.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma norm_sq (μ : Measure X) [IsFiniteMeasure μ] (v : C(X,V)) :
    ‖vector μ v‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,inner_vector]
  simp only [real_inner_self_eq_norm_sq]

lemma loss_le (μ : Measure X) [IsFiniteMeasure μ] (v : C(X,V)) :
    loss μ v ≤ ‖vector μ (1 : C(X,ℝ))‖ * ‖vector μ v‖ := by
  let b : C(X,ℝ) := ⟨fun x => ‖v x‖,v.continuous.norm⟩
  have e : ‖vector μ b‖ = ‖vector μ v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq,norm_sq]
    simp [b]
  have k := real_inner_le_norm (vector μ (1:C(X,ℝ))) (vector μ b)
  rw [e,inner_vector] at k
  simp only [Real.inner_apply,ContinuousMap.one_apply,mul_one,one_mul] at k
  exact k

def Approx (μ : Measure X) (D : Set C(X,V)) (u : C(X,V)) (S : Set X) :=
  ∀ ε : ℝ, 0 < ε → ∃ g ∈ D, loss μ (g - u) ≤ ε ∧ ∀ y ∈ S, ‖g y - u y‖ ≤ ε

lemma initial (h : vector μ u ∈ closure (vector μ '' D)) :
    Approx μ D u ∅ := by
  intro ε ep
  let r := ‖vector μ (1:C(X,ℝ))‖
  have n : 0 ≤ r := norm_nonneg _
  obtain ⟨_,⟨g,hg,rfl⟩,d⟩ := Metric.mem_closure_iff.mp h (ε/(r+1)) (by positivity)
  refine ⟨g,hg,(loss_le μ _).trans ?_,by simp⟩
  rw [map_sub,← dist_eq_norm,dist_comm]
  exact (mul_le_mul_of_nonneg_left d.le n).trans (by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith)
end

section

lemma uniform' {p : E × X → Prop} {x : E} (k : IsCompact S)
    (h : ∀ y ∈ S, ∀ᶠ z in 𝓝 (x,y), p z) :
    ∀ᶠ t in 𝓝 x, ∀ y ∈ S, p (t,y) := by
  obtain ⟨U,V,o,_,u,v,i⟩ := generalized_tube_lemma (isCompact_singleton (x:=x)) k
    (isOpen_interior (s:={z | p z})) (by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      change t = x at ht
      subst t
      exact mem_interior_iff_mem_nhds.mpr (h _ hy))
  filter_upwards [o.mem_nhds (u (mem_singleton x))] with t ht y hy
  exact interior_subset (i (show (t,y) ∈ U ×ˢ V from ⟨ht,v hy⟩))
variable (G : Frame L V)

lemma move_cont (h : ∀ᶠ s in 𝓝 t, L.Valid s) (y : X) :
    ContinuousAt (fun z : E × X => (G.motion z.1).map z.2) (t,y) := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  have c : ContinuousAt (fun z : E × X => L.slide (z.1,z.2.val)) (t,y) :=
    (L.slide_smooth.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).continuousAt
  apply c.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually h] with z hz
  simp only [Function.comp_apply,G.map hz,hz.eval]

lemma move_zero (y : X) : (G.motion 0).map y = y := by
  rw [G.map L.valid.self_of_nhds]
  ext1
  exact congrFun L.slide_zero y.val

lemma op_cont (h : L.Valid t) (y : X) :
    ContinuousAt (fun z : E × X => G.op (z.1,z.2.val)) (t,y) :=
  ContinuousAt.comp (f:=fun z : E × X => (z.1,z.2.val)) (G.cd t h y.val).continuousAt
    (continuousAt_fst.prodMk (continuous_subtype_val.comp continuous_snd).continuousAt)

lemma move_into (k : IsCompact S) (o : IsOpen U) (i : S ⊆ U) :
    ∀ᶠ t in 𝓝 (0:E), MapsTo (G.motion t).map S U := by
  apply uniform' k (p:=fun z => (G.motion z.1).map z.2 ∈ U)
  intro y hy
  exact (move_cont G L.valid y) (o.mem_nhds (by change (G.motion 0).map y ∈ U; rw [move_zero]; exact i hy))
end

section
variable {G : Frame L V}

structure Near (G : Frame L V) (u : C(X,V)) (a : ℝ) (t : E) : Prop where
  valid : ∀ᶠ s in 𝓝 t, L.Valid s
  close : ∀ y : X, ‖G.op (t,y.val) - 1‖ < 1/2
  unit : ∀ y : X, IsUnit (G.op (t,y.val))
  wt : ∀ y : X, 1/2 < L.weight (t,y.val)
  moved : ∀ y : X, ‖u ((G.motion t).map y) - G.op (t,y.val) (u y)‖ < a

lemma near (G : Frame L V) (u : C(X,V)) (p : 0 < a) :
    ∀ᶠ t in 𝓝 (0:E), Near G u a t := by
  have h : ∀ y : X, ∀ᶠ z : E × X in 𝓝 ((0:E),y),
      (‖G.op (z.1,z.2.val) - 1‖ < 1/2 ∧ IsUnit (G.op (z.1,z.2.val))) ∧
      1/2 < L.weight (z.1,z.2.val) ∧
      ‖u ((G.motion z.1).map z.2) - G.op (z.1,z.2.val) (u z.2)‖ < a := by
    intro y
    have r := op_cont G L.valid.self_of_nhds y
    have s : ContinuousAt (fun z : E × X => L.weight (z.1,z.2.val)) (0,y) :=
      ContinuousAt.comp (x:=((0:E),y)) (f:=fun z : E × X => (z.1,z.2.val))
        (L.valid.self_of_nhds.weight_smooth y.val).continuousAt
        (continuousAt_fst.prodMk (continuous_subtype_val.comp continuous_snd).continuousAt)
    have m := (u.continuous.continuousAt.comp (move_cont G L.valid y)).sub
      (r.clm_apply (u.continuous.comp continuous_snd).continuousAt)
    have o : IsOpen {b : V →L[ℝ] V | ‖b-1‖ < 1/2 ∧ IsUnit b} :=
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter Units.isOpen
    refine Eventually.and (r (o.mem_nhds ?_)) (Eventually.and
      (s (isOpen_Ioi.mem_nhds ?_)) (m.norm (isOpen_Iio.mem_nhds ?_)))
    · simp [G.one]
    · change 1/2 < L.weight (0,y.val)
      rw [L.weight_zero]; norm_num
    · change ‖u ((G.motion 0).map y) - G.op (0,y.val) (u y)‖ < a
      simpa [move_zero,G.one] using p
  filter_upwards [eventually_eventually_nhds.mpr L.valid,
    uniform' (isCompact_univ (X:=X)) (fun y _ => h y)] with t ht c
  exact ⟨ht,fun y => (c y (mem_univ y)).1.1,fun y => (c y (mem_univ y)).1.2,
    fun y => (c y (mem_univ y)).2.1,fun y => (c y (mem_univ y)).2.2⟩
end

section

lemma norm_lower {A : V →L[ℝ] V} (h : ‖A - 1‖ < 1/2) (v : V) :
    ‖v‖ ≤ 2*‖A v‖ := by
  have b := ((A-1).le_opNorm v).trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg v))
  change ‖A v - v‖ ≤ 1/2 * ‖v‖ at b
  have n := norm_sub_le (A v) (A v - v)
  rw [sub_sub_cancel] at n
  linarith
variable {G : Frame L V} {f g : C(X,V)}

lemma point (h : Near G u a t) (c : (G.motion t).carries f g) (y : X) :
    ‖g y - u y‖ ≤ 2 * ‖(f - u) ((G.motion t).map y)‖ + 2*a := by
  have e := c y
  rw [G.act h.valid.self_of_nhds] at e
  refine (norm_lower (h.close y) _).trans ?_
  rw [map_sub,e,← mul_add,ContinuousMap.sub_apply]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (u ((G.motion t).map y)) _).trans
    (add_le_add le_rfl (h.moved y).le)

lemma weighted (v : Volume E X) (h : Near G u a t) (c : (G.motion t).carries f g) :
    loss v.measure (g-u) ≤ 4 * loss v.measure (f-u) + 2 * a * v.measure.real univ := by
  let r : C(X,ℝ) := ⟨fun y => ‖(f-u) y‖,(f-u).continuous.norm⟩
  have p := h.valid.self_of_nhds
  have i : Integrable (fun y => p.factor y * r (p.act y)) v.measure :=
    (p.factor.continuous.mul (r.continuous.comp p.act.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have j := i.const_mul 4
  have b := integrable_const (μ:=v.measure) (2*a)
  refine (integral_mono (int_norm v.measure (g-u)) (j.add b) ?_).trans ?_
  · intro y
    have l := point h c y
    rw [G.map p] at l
    refine l.trans (add_le_add ?_ le_rfl)
    change 2*r (p.act y) ≤ 4 * (p.factor y * r (p.act y))
    have w : 1/2 < p.factor y := h.wt y
    nlinarith [show 0 ≤ r (p.act y) from norm_nonneg ((f-u) (p.act y))]
  simp only [Pi.add_apply]
  rw [integral_add j b,integral_const_mul,p.transform v r,integral_const,smul_eq_mul,
    mul_comm (v.measure.real univ)]
  exact le_rfl
end

section

lemma floor (P : Chart E X) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ P.U, m ≤ P.rho x := by
  have sm : P.U ⊆ P.g '' X := fun x hx => ⟨P.f x,(P.lands hx).1,P.left hx⟩
  have k : IsCompact (closure P.U) :=
    ((isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace X)).image
      P.sg.continuous).closure_of_subset sm
  obtain ⟨y,hy,hmin⟩ := k.exists_isMinOn
    (show (closure P.U).Nonempty from ⟨P.center,subset_closure P.mem⟩) P.rho_cont.continuousOn
  refine ⟨P.rho y,?_,fun x hx => hmin (subset_closure hx)⟩
  have e : (fderiv ℝ P.g (P.f y)).comp (fderiv ℝ P.f y) = 1 := by
    apply closure_minimal (t:={z | (fderiv ℝ P.g (P.f z)).comp (fderiv ℝ P.f z) = 1})
      (fun _ h => P.derivative h) _ hy
    exact isClosed_eq (((P.sg.continuous_fderiv (by simp)).comp P.sf.continuous).clm_comp
      (P.sf.continuous_fderiv (by simp))) continuous_const
  apply Area.positive
  exact (show LeftInverse (fderiv ℝ P.g (P.f y)) (fderiv ℝ P.f y) from
    fun v => DFunLike.congr_fun e v).injective
end

section

lemma on_core {y : X} (q : y.val ∈ L.core) (h : L.Valid t) :
    P.coord y + t ∈ P.U ∧ P.param (P.coord y + t) = h.act y := by
  have m : h.act y ∈ P.target := by
    have i := P.back (x:=y) q.1
    have e := h.chart i
    rw [P.param_coord (x:=y) q.1] at e
    rw [e]
    exact P.into (h.step_bij.mapsTo i)
  rw [← L.core_step h q]
  exact ⟨P.back m,P.param_coord m⟩

lemma translate (v : Volume E X) {m : ℝ} (b : ∀ x ∈ P.U, m ≤ P.rho x)
    {J : Set E} (me : MeasurableSet J) {y : X} (q : y.val ∈ L.core)
    {φ : E → ℝ} (i : IntegrableOn φ J)
    (e : ∀ t ∈ J, ∃ h : L.Valid t, φ t = ‖u (h.act y)‖) :
    m * (∫ t in J, φ t) ≤ loss v.measure u := by
  let r := fun x => ‖u x‖
  let f := Volume.pull P r
  have g : Integrable r v.measure := int_norm v.measure u
  have j : Integrable f := v.integrable P g
  have n (x : E) : 0 ≤ f x := by
    by_cases h : x ∈ P.U
    · simp only [f,Volume.pull,indicator_of_mem h,smul_eq_mul]
      exact mul_nonneg (P.rho_nn x) (norm_nonneg _)
    · simp [f,Volume.pull,h]
  have s := j.comp_add_left (P.coord y)
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (i.const_mul m) s.integrableOn me ?_).trans ?_
  · intro t ht
    obtain ⟨h,p⟩ := e t ht
    obtain ⟨hx,ey⟩ := on_core q h
    simp only [f,Volume.pull,indicator_of_mem hx,smul_eq_mul,ey,p,r]
    exact mul_le_mul_of_nonneg_right (b _ hx) (norm_nonneg _)
  refine (setIntegral_le_integral s (Eventually.of_forall fun _ => n _)).trans ?_
  rw [integral_add_left_eq_self]
  change (∫ x, P.U.indicator (fun z => P.rho z • r (P.param z)) x) ≤ _
  rw [integral_indicator P.openU.measurableSet,← v.integrate P g.aestronglyMeasurable]
  exact setIntegral_le_integral g (Eventually.of_forall fun _ => norm_nonneg _)
end

section
variable {J : Set E} {G : Frame L V} {f : C(X,V)} {g : E → C(X,V)}

lemma gain (v : Volume E X) (k : IsCompact J)
    {m : ℝ} (p : 0 < m) (b : ∀ x ∈ P.U, m ≤ P.rho x)
    (c : ContinuousOn g J) (h : ∀ t ∈ J, Near G u a t)
    (d : ∀ t ∈ J, (G.motion t).carries f (g t)) {y : X} (q : y.val ∈ L.core) :
    (∫ t in J, ‖g t y - u y‖) ≤
    2 * (loss v.measure (f-u) / m) + 2 * a * volume.real J := by
  let φ : E → ℝ := fun t => ‖(f-u) ((G.motion t).map y)‖
  have cf : ContinuousOn φ J := by
    intro t ht
    have r : ContinuousAt (fun s => (G.motion s).map y) t :=
      ContinuousAt.comp (x:=t) (f:=fun s => (s,y)) (move_cont G (h t ht).valid y)
        (continuousAt_id.prodMk continuousAt_const)
    exact ((f-u).continuous.norm.continuousAt.comp r).continuousWithinAt
  have i : IntegrableOn φ J := cf.integrableOn_compact k
  have a₁ : (∫ t in J, φ t) ≤ loss v.measure (f-u) / m := by
    rw [le_div_iff₀ p,mul_comm]
    refine translate v b k.measurableSet q i ?_
    intro t ht
    have j := (h t ht).valid.self_of_nhds
    exact ⟨j,by simp only [φ,G.map j]⟩
  have cg : ContinuousOn (fun t => ‖g t y - u y‖) J :=
    (((ContinuousMap.evalCLM ℝ y).continuous.comp_continuousOn c).sub continuousOn_const).norm
  have a₂ : IntegrableOn (fun _ : E => 2*a) J := integrableOn_const k.measure_lt_top.ne
  have a₃ := i.const_mul 2
  refine (setIntegral_mono_on (cg.integrableOn_compact k) (a₃.add a₂)
    k.measurableSet (fun t ht => point (h t ht) (d t ht) y)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add a₃ a₂,integral_const_mul,setIntegral_const,smul_eq_mul,mul_comm (volume.real J)]
  exact add_le_add (mul_le_mul_of_nonneg_left a₁ (by norm_num)) le_rfl
end

section
variable {J : Set E} {G : Frame L V}

lemma family {f : C(X,V)} (m : f ∈ D)
    (h : ∀ t ∈ J, Near G u a t)
    (s : ∀ t ∈ J, ∀ v ∈ D, ∃ w ∈ D, (G.motion t).carries v w) :
    ∃ g : E → C(X,V), ContinuousOn g J ∧
      ∀ t ∈ J, g t ∈ D ∧ (G.motion t).carries f (g t) := by
  have w : ∀ t : E, ∃ x : C(X,V), t ∈ J → x ∈ D ∧ (G.motion t).carries f x := by
    intro t
    by_cases y : t ∈ J
    · obtain ⟨x,p,b⟩ := s t y f m
      exact ⟨x,fun _ => ⟨p,b⟩⟩
    · exact ⟨f,fun a => (y a).elim⟩
  choose g d using w
  refine ⟨g,?_,d⟩
  rw [continuousOn_iff_continuous_domRestrict]
  apply ContinuousMap.continuous_of_continuous_uncurry
  let e : J × X → E × X := fun z => (z.1.val,z.2)
  have ce : Continuous e := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have eq : uncurry (fun t : J => fun y => (J.domRestrict g t) y) =
      fun z : J × X => Ring.inverse (G.op (z.1.val,z.2.val)) (f ((G.motion z.1.val).map z.2)) := by
    ext1 z
    have b := (d z.1.val z.1.property).2 z.2
    rw [G.act (h _ z.1.property).valid.self_of_nhds] at b
    rw [← b,← mul_apply_eq_comp,Ring.inverse_mul_cancel _ ((h _ z.1.property).unit z.2)]
    rfl
  rw [eq,continuous_iff_continuousAt]
  intro z
  have i := h _ z.1.property
  have r : ContDiffAt ℝ ∞ Ring.inverse (G.op (z.1.val,z.2.val)) :=
    contDiffAt_ringInverse ℝ (i.unit z.2).unit
  have c₁ : ContinuousAt (fun q : J × X => G.op (q.1.val,q.2.val)) z :=
    ContinuousAt.comp (f:=e) (x:=z) (op_cont G i.valid.self_of_nhds z.2) ce.continuousAt
  have c₂ : ContinuousAt (fun q : J × X => (G.motion q.1.val).map q.2) z :=
    ContinuousAt.comp (f:=e) (x:=z) (move_cont G i.valid z.2) ce.continuousAt
  exact (ContinuousAt.comp (x:=z) (f:=fun q : J × X => G.op (q.1.val,q.2.val))
    r.continuousAt c₁).clm_apply (f.continuous.continuousAt.comp c₂)
end

section

def Good (μ : Measure X) (D : Set C(X,V)) (u : C(X,V)) (S : Set X) (ε : ℝ) :=
  {g | g ∈ D ∧ loss μ (g - u) ≤ ε ∧ ∀ y ∈ S, ‖g y - u y‖ ≤ ε}

lemma convex_good (c : Convex ℝ D) (μ : Measure X) [IsFiniteMeasure μ] (u : C(X,V))
    (S : Set X) (ε : ℝ) : Convex ℝ (Good μ D u S ε) := by
  rintro f ⟨hf,hf',hs⟩ g ⟨hg,hg',ht⟩ a b ha hb hab
  have bound (y : X) :
      ‖(a • f + b • g) y - u y‖ ≤ a * ‖f y - u y‖ + b * ‖g y - u y‖ := by
    have e : (a • f + b • g) y - u y = a • (f y - u y) + b • (g y - u y) := by
      simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_sub]
      nth_rw 1 [← one_smul ℝ (u y),← hab,add_smul]
      abel
    rw [e]
    simpa only [norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] using
      norm_add_le (a • (f y - u y)) (b • (g y - u y))
  have step {x y : ℝ} (hx : x ≤ ε) (hy : y ≤ ε) : a*x+b*y ≤ ε := calc
    _ ≤ a*ε + b*ε := add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by rw [← add_mul,hab,one_mul]
  refine ⟨c hf hg ha hb hab,?_,fun y hy => (bound y).trans (step (hs y hy) (ht y hy))⟩
  have i := (int_norm μ (f - u)).const_mul a
  have j := (int_norm μ (g - u)).const_mul b
  refine (integral_mono (int_norm μ (a • f + b • g - u)) (i.add j) bound).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i j,integral_const_mul,integral_const_mul]
  exact step hf' hg'
end

section
variable {J : Set E} {g : E → C(X,V)}

lemma avg_bound (k : IsCompact J) (h0 : volume J ≠ 0)
    (c : ContinuousOn g J) (y : X)
    (h : (∫ t in J, ‖g t y - u y‖) ≤ a * volume.real J) :
    ‖(⨍ t in J, g t) y - u y‖ ≤ a := by
  have p : 0 < volume.real J := ENNReal.toReal_pos h0 k.measure_lt_top.ne
  have i : IntegrableOn g J := c.integrableOn_compact k
  have ie : IntegrableOn (fun t => g t y) J :=
    ((ContinuousMap.evalCLM ℝ y).continuous.comp_continuousOn c).integrableOn_compact k
  have ic : IntegrableOn (fun _ : E => u y) J := integrableOn_const k.measure_lt_top.ne
  rw [setAverage_eq,ContinuousMap.smul_apply,ContinuousMap.integral_apply i]
  have e : (volume.real J)⁻¹ • (∫ t in J, g t y) - u y =
      (volume.real J)⁻¹ • (∫ t in J, g t y - u y) := by
    rw [integral_sub ie ic,setIntegral_const,smul_sub,inv_smul_smul₀ p.ne']
  rw [e,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_le_iff₀ p,mul_comm]
  exact (norm_integral_le_integral_norm _).trans h

lemma average (k : IsCompact J) (h0 : volume J ≠ 0)
    (c : ContinuousOn g J) (cv : Convex ℝ D) (p : 0 < a)
    (hs : ∀ t ∈ J, g t ∈ Good μ D u S a)
    (ht : ∀ y ∈ T, (∫ t in J, ‖g t y - u y‖) ≤ a * volume.real J) :
    ∃ v, v ∈ Good μ D u (S ∪ T) (2*a) := by
  have cl : (⨍ t in J, g t) ∈ closure (Good μ D u S a) :=
    (convex_good cv μ u S a).set_average_mem_closure h0 k.measure_lt_top.ne
      ((ae_restrict_mem k.measurableSet).mono hs) (c.integrableOn_compact k)
  obtain ⟨v,⟨d,l,z⟩,r⟩ := Metric.mem_closure_iff.mp cl a p
  refine ⟨v,d,l.trans (by linarith),?_⟩
  intro y hy
  rcases hy with hy|hy
  · exact (z y hy).trans (by linarith)
  rw [dist_comm,dist_eq_norm] at r
  have v' := (ContinuousMap.norm_coe_le_norm (v - (⨍ t in J, g t)) y).trans r.le
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub (v y) ((⨍ t in J,g t) y) (u y)).trans
    (add_le_add v' (avg_bound k h0 c y (ht y hy)))
end

section
variable {G : Frame L V}

def core (L : Bump P) : Set X := {y | y.val ∈ L.core}

lemma opened (L : Bump P) : IsOpen (core L) := L.core_open.preimage continuous_subtype_val
set_option maxHeartbeats 600000 in

lemma step (v : Volume E X) (c : Convex ℝ D) (s : G.Stable D)
    (k : IsCompact S) (o : IsOpen U) (i : S ⊆ U) (h : Approx v.measure D u U) :
    Approx v.measure D u (S ∪ core L) := by
  intro ε p
  let r := v.measure.real univ
  have n : 0 ≤ r := measureReal_nonneg
  let a := ε/8/(r+1)
  have pa : 0 < a := by unfold a; positivity
  have e : a * (r+1) = ε/8 := div_mul_cancel₀ _ (by positivity)
  have d : a ≤ ε/8 := by nlinarith
  have w : 2 * a * v.measure.real univ ≤ ε/4 := by change 2*a*r ≤ _; nlinarith
  obtain ⟨m,pm,b⟩ := floor P
  obtain ⟨R,pR,q⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (((near G u pa).and (move_into G k o i)).and s.1)
  let J := Metric.closedBall (0:E) R
  have kj : IsCompact J := isCompact_closedBall _ _
  have nz : volume J ≠ 0 := (Metric.measure_closedBall_pos volume _ pR).ne'
  have pj : 0 < volume.real J := ENNReal.toReal_pos nz kj.measure_lt_top.ne
  have j : ∀ t ∈ J, Near G u a t := fun t ht => (q ht).1.1
  let δ := min (ε/16) ((ε/8*volume.real J)*m)
  have pd : 0 < δ := by unfold δ; positivity
  have sd : δ ≤ ε/16 := min_le_left _ _
  have td : δ/m ≤ ε/8*volume.real J := (div_le_iff₀ pm).mpr (min_le_right _ _)
  obtain ⟨f,hf,l,z⟩ := h δ pd
  obtain ⟨g,cg,dg⟩ := family hf j (fun t ht => (q ht).2)
  have old : ∀ t ∈ J, g t ∈ Good v.measure D u S (ε/2) := by
    intro t ht
    obtain ⟨m₁,m₂⟩ := dg t ht
    refine ⟨m₁,(weighted v (j t ht) m₂).trans (by linarith),?_⟩
    intro y hy
    refine (point (j t ht) m₂ y).trans ?_
    rw [ContinuousMap.sub_apply]
    have t₁ := z _ ((q ht).1.2 hy)
    linarith
  have extra : ∀ y ∈ core L, (∫ t in J, ‖g t y - u y‖) ≤ ε/2 * volume.real J := by
    intro y hy
    refine (gain v kj pm b cg j (fun t ht => (dg t ht).2) hy).trans ?_
    have l₁ := (div_le_div_of_nonneg_right l pm.le).trans td
    linarith [mul_le_mul_of_nonneg_right d pj.le]
  have done := average kj nz cg c (half_pos p) old extra
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at done
  exact done
end

section

def Covered (μ : Measure X) (D : Set C(X,V)) (u : C(X,V)) (K : Set X) :=
  ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ Approx μ D u U

lemma add (v : Volume E X) (c : Convex ℝ D) {G : Frame L V} (s : G.Stable D)
    (k : IsCompact S) (b : Covered v.measure D u S) (j : T ⊆ core L) :
    Covered v.measure D u (T ∪ S) := by
  obtain ⟨U,o,i,h⟩ := b
  obtain ⟨R,d,e,w⟩ := exists_compact_between k o i
  refine ⟨interior R ∪ core L,isOpen_interior.union (opened L),
    union_subset (j.trans subset_union_right) (e.trans subset_union_left),?_⟩
  have r := step v c s d o w h
  intro ε p
  obtain ⟨g,m,l,z⟩ := r ε p
  exact ⟨g,m,l,fun y hy => z y (union_subset_union_left _ interior_subset hy)⟩

lemma finite_cover (v : Volume E X) (c : Convex ℝ D) (s : Mobile E D)
    (b : vector v.measure u ∈ closure (vector v.measure '' D)) :
    Covered v.measure D u univ := by
  choose P L G h using s
  have basis (x : X) :
      ∃ K : Set X, IsCompact K ∧ x ∈ interior K ∧ K ⊆ core (L x) := by
    obtain ⟨K,i,e,j⟩ := exists_compact_between (isCompact_singleton (x:=x)) (opened (L x))
      (singleton_subset_iff.mpr (h x).1)
    exact ⟨K,i,e (mem_singleton x),j⟩
  choose K k using basis
  have ind (t : Finset X) : Covered v.measure D u (⋃ x ∈ t, K x) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨∅,isOpen_empty,by simp,initial b⟩
    | @insert x t _ ih =>
      have e : (⋃ y ∈ insert x t, K y) = K x ∪ ⋃ y ∈ t, K y := by
        ext y
        simp only [mem_iUnion,Finset.mem_insert,mem_union]
        grind
      rw [e]
      exact add v c (h x).2 (t.finite_toSet.isCompact_biUnion (fun y _ => (k y).1))
        ih (k x).2.2
  obtain ⟨t,j⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,(k x).2.1⟩)
  obtain ⟨U,o,i,z⟩ := ind t
  exact ⟨U,o,j.trans ((iUnion₂_mono fun _ _ => interior_subset).trans i),z⟩
end

section

theorem upgrade (v : Volume E X) (c : Convex ℝ D) (s : Mobile E D)
    (b : vector v.measure u ∈ closure (vector v.measure '' D)) :
    u ∈ closure D := by
  obtain ⟨U,_,i,z⟩ := finite_cover v c s b
  rw [Metric.mem_closure_iff]
  intro ε p
  obtain ⟨g,d,_,h⟩ := z _ (half_pos p)
  refine ⟨g,d,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact ((ContinuousMap.norm_le _ (half_pos p).le).mpr
    (fun x => h x (i (mem_univ _)))).trans_lt (half_lt_self p)

lemma flat_convex (A : Submodule ℝ C(X,V)) (x : C(X,V)) : Convex ℝ (flat A x) := by
  intro f hf g hg a b ha hb e
  change a • f + b • g - x ∈ A
  have m := A.add_mem (A.smul_mem a (show f - x ∈ A from hf))
    (A.smul_mem b (show g - x ∈ A from hg))
  rw [show a • f + b • g - x = a • (f - x) + b • (g - x) by
        simp only [smul_sub]
        nth_rw 1 [← one_smul ℝ x,← e,add_smul]
        abel]
  exact m

theorem minimize [FiniteDimensional ℝ V] (v : Volume E X)
    {A : Submodule ℝ C(X,V)} {x : C(X,V)} (h : Mobile E (flat A x)) :
    ∃ f : H → V, ∃ sf : ContDiff ℝ ∞ f,
      onX sf X - x ∈ A.topologicalClosure ∧
      ∀ b : C(X,V), b ∈ A → (∫ y, inner ℝ (f y.val) (b y) ∂v.measure) = 0 := by
  obtain ⟨f,sf,m,o⟩ := Area.minimize v h
  refine ⟨f,sf,?_,o⟩
  have m' := upgrade v (flat_convex A x) h ((affine_closure A x _).mpr m)
  exact map_mem_closure (f:=fun z => z - x) (continuous_id.sub (continuous_const (y:=x))) m'
    (show MapsTo (fun z => z - x) (flat A x) (A : Set C(X,V)) from fun _ hu => hu)
end
end Route04.Avg
end

noncomputable section

namespace Route04.Coeff
open Set Function Filter MeasureTheory Area Geo OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X : Set H} {P : Chart E X} {x : H}
variable {j k : ℕ} {M : Projector X} {L : Bump P} {t : E}
    {α β γ : AmbientForm H j} {η θ : AmbientForm H (j+1)}

def Tangent (M : Projector X) (α : AmbientForm H j) : Prop :=
  ∀ x ∈ X, field M α x = α x
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

def Balanced (M : Projector X) (μ : Measure X) (η : AmbientForm H (j+1)) : Prop :=
  ∀ α : AmbientForm H j, ContDiff ℝ ∞ α →
    (∫ y, inner ℝ (encode (η y.val)) (encode (field M (extDeriv α) y.val)) ∂μ) = 0

theorem minimize (W : Space E X) (v : Volume E X) {U : Set H}
    (o : IsOpen U) (i : X ⊆ U) (s : ContDiff ℝ ∞ η) (z : Wedge.ClosedOn U η) :
    ∃ θ : AmbientForm H (j+1), ∃ b : ContDiff ℝ ∞ θ,
      Tangent W.M θ ∧ Balanced W.M v.measure θ ∧
      sec W.M b - sec W.M s ∈ (exactForms W.M j).topologicalClosure := by
  letI := isCompact_iff_compactSpace.mp W.compact
  obtain ⟨f,r,h,n⟩ := Avg.minimize v (mobile W o i s z)
  let β : AmbientForm H (j+1) := decode ∘ f
  have d : ContDiff ℝ ∞ β := (decode (H:=H) (j:=j+1)).contDiff.comp r
  have e : sec W.M d = onX r X := reconstruct s r h
  refine ⟨field W.M β,cd_field W.M d,fun _ hx => field_idem W.M β hx,?_,?_⟩
  · intro α a
    have q : ∀ y : X, encode (field W.M β y.val) = f y.val :=
      fun y => DFunLike.congr_fun e y
    simp_rw [q]
    exact n (sec W.M (cd_d a)) ⟨α,a,rfl⟩
  · rw [sec_field W.M d,e]
    exact h
end Route04.Coeff
end

noncomputable section

namespace Route04.Wedge
open OMA.S_wp_hodge_conjecture ContinuousAlternatingMap Set Function
open scoped Classical BigOperators ContDiff Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q n : ℕ}

section
open Sweep VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open VerifiedStokes.W863BernsteinNatural
open Cap Prism MeasureTheory
variable {U : Set E} {s : Simplex (q+p) E}
    {a a' : AmbientForm E p} {b b' : AmbientForm E q}

lemma simple_vanish {a : AmbientForm E p} (ha : ∀ x ∈ U, a x = 0)
    {s : Simplex p E} (u : ∀ t, s t ∈ U) (hs : IsSmoothSimplex s) : simple a s = 0 := by
  rw [read_eq (show EqOn a 0 U from fun _ hx => ha _ hx) u hs]
  simp [simple]
end
end Route04.Wedge
end

noncomputable section

namespace Route04.DR
open OMA.S_wp_hodge_conjecture Set Function Prism Weighted MV Sweep Wedge
open VerifiedStokes.SmoothReduction VerifiedStokes.W863SingularHomology
open scoped Classical ContDiff BigOperators Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W K L : Set E} {a b c : Chain j E}
    {α β γ : AmbientForm E j} {η : AmbientForm E (j+1)}
    {q : Chain j E →ₗ[ℚ] ℂ} {x : E}

section

structure Related (U : Set E) (η : AmbientForm E (j+1)) (q : Chain j E →ₗ[ℚ] ℂ) : Prop where
  smooth : ContDiff ℝ ∞ η
  closed : ClosedOn U η
  stokes : ∀ c, ChainIn U c → IsSmoothChain c → q (boundary j c) = readForm η c

structure Solution (U : Set E) (η : AmbientForm E (j+1))
    (q : Chain j E →ₗ[ℚ] ℂ) (α : AmbientForm E j) : Prop where
  smooth : ContDiff ℝ ∞ α
  deriv : EqOn (extDeriv α) η U
  period : ∀ c, ChainIn U c → IsSmoothChain c → IsCycle c → q c = readForm α c

lemma Related.mono (h : Related U η q) (sub : V ⊆ U) : Related V η q :=
  ⟨h.smooth,fun _ i => h.closed _ (sub i),fun _ i s => h.stokes _ (enlarge i sub) s⟩

lemma read_local (h : EqOn α β U) (i : ChainIn U c) (s : IsSmoothChain c) :
    readForm α c = readForm β c := by
  rw [← expand c,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have e := Finsupp.mem_support_iff.mp hv
  rw [map_smul,map_smul,read_point,read_point,read_eq h (i v e) (s v e)]

lemma read_zero (i : ChainIn U c) (s : IsSmoothChain c) (h : ∀ x ∈ U, α x = 0) :
    readForm α c = 0 := by
  rw [← expand c,map_sum]
  apply Finset.sum_eq_zero
  intro v hv
  have e := Finsupp.mem_support_iff.mp hv
  rw [map_smul,read_point,simple_vanish h (i v e) (s v e),smul_zero]

lemma Related.equal_on_edge (h : Related U η q) (d : ContDiff ℝ ∞ α)
    (e : EqOn (extDeriv α) η U) {v : Chain (j+1) E}
    (i : ChainIn U v) (s : IsSmoothChain v) :
    q (boundary j v) = readForm α (boundary j v) := by
  rw [h.stokes _ i s,integral_stokes (contDiff_infty.mp d 1) s,read_local e i s]
end

section
open VerifiedStokes.W863RegisteredSubdivision VerifiedStokes.W863SmallChains

lemma parts (s : IsSmoothChain c)
    (h : ∀ v ∈ c.support, (∀ t, v t ∈ U) ∨ (∀ t, v t ∈ V)) :
    ∃ a b, ChainIn U a ∧ IsSmoothChain a ∧ ChainIn V b ∧ IsSmoothChain b ∧ c = a+b := by
  let A (W : Set E) := {v : Simplex j E | (∀ t, v t ∈ W) ∧ IsSmoothSimplex v}
  have r : c ∈ Finsupp.supported ℚ ℚ (A U) ⊔ Finsupp.supported ℚ ℚ (A V) := by
    rw [← Finsupp.supported_union,Finsupp.mem_supported]
    intro v hv
    have p := s _ (Finsupp.mem_support_iff.mp hv)
    exact (h v hv).imp (fun i => ⟨i,p⟩) (fun i => ⟨i,p⟩)
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp r
  rw [Finsupp.mem_supported] at ha hb
  exact ⟨a,b,fun _ i => (ha (Finsupp.mem_support_iff.mpr i)).1,
    fun _ i => (ha (Finsupp.mem_support_iff.mpr i)).2,
    fun _ i => (hb (Finsupp.mem_support_iff.mpr i)).1,
    fun _ i => (hb (Finsupp.mem_support_iff.mpr i)).2,e.symm⟩

theorem divide (h : Related (U ∪ V) η q) (ca : ContDiff ℝ ∞ α)
    (d : EqOn (extDeriv α) η (U ∪ V)) (u : IsOpen U) (v : IsOpen V)
    (g : ∀ a b, ChainIn U a → IsSmoothChain a → ChainIn V b → IsSmoothChain b →
      IsCycle (a+b) → q (a+b) = readForm α (a+b)) :
    Solution (U ∪ V) η q α := by
  refine ⟨ca,d,?_⟩
  intro c i s z
  let O : Bool → Set E := fun b => if b then U else V
  have opened : ∀ t, IsOpen (O t) := by rintro (_|_); exact v; exact u
  have cover : ∀ w ∈ c.support, ∀ t, ∃ i, w t ∈ O i := by
    intro w hw t
    rcases i w (Finsupp.mem_support_iff.mp hw) t with k|k
    · exact ⟨true,k⟩
    exact ⟨false,k⟩
  obtain ⟨n,b⟩ := eventually_subordinate c O opened cover
  obtain ⟨a,y,ia,sa,iy,sy,e⟩ := parts (U:=U) (V:=V) (smooth_iterate n s) (by
    intro w hw
    obtain ⟨k,hk⟩ := (mem_small O _).mp (b n le_rfl) w hw
    cases k
    · exact Or.inr hk
    · exact Or.inl hk)
  obtain ⟨b',i',s',t⟩ := smooth_filling n i s z
  have eq := h.equal_on_edge ca d i' s'
  rw [t,e,map_sub,map_sub,g _ _ ia sa iy sy (e ▸ iterate_cycle n c z)] at eq
  exact sub_left_inj.mp eq
end

section

def Joins (U V W : Set E) (q : Chain j E →ₗ[ℚ] ℂ) (α β : AmbientForm E j) : Prop :=
  ∀ P Q, P ⊆ U → Q ⊆ V → P ∩ Q ⊆ W →
    ∀ a b, ChainIn P a → IsSmoothChain a → ChainIn Q b → IsSmoothChain b →
      IsCycle (a+b) → q (a+b) = readForm α a + readForm β b

lemma extension (a : EqOn (extDeriv α) η U)
    (u : IsOpen V) (i : V ⊆ U) (e : EqOn γ α V) :
    EqOn (extDeriv γ) η V := by
  intro x hx
  exact Filter.EventuallyEq.extDeriv_eq (e.eventuallyEq_of_mem (u.mem_nhds hx))
    |>.trans (a (i hx))

lemma combine (h : Related (U ∪ V) η q) (a : EqOn (extDeriv α) η U) (b : EqOn (extDeriv β) η V)
    (r : Joins U V W q α β)
    {P Q : Set E} (u : IsOpen P) (v : IsOpen Q) (i : P ⊆ U) (l : Q ⊆ V) (o : P ∩ Q ⊆ W)
    (g : ContDiff ℝ ∞ γ) (ea : EqOn γ α P) (eb : EqOn γ β Q) :
    Solution (P ∪ Q) η q γ := by
  apply divide (h.mono (union_subset_union i l)) g
    ((extension a u i ea).union (extension b v l eb)) u v
  intro c d ic sc id sd z
  rw [r P Q i l o _ _ ic sc id sd z,map_add,read_local ea ic sc,read_local eb id sd]
end
end Route04.DR
end

noncomputable section

namespace Route04.Wedge
open OMA.S_wp_hodge_conjecture ContinuousAlternatingMap Set Function
open scoped Classical BigOperators ContDiff Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q n : ℕ}
open Sweep VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open VerifiedStokes.W863BernsteinNatural
open Cap Prism MeasureTheory

lemma simple0 {a : AmbientForm E 0} {s : Simplex 0 E} (hs : IsSmoothSimplex s)
    {L : Alt E 0} (he : ∀ t, a (s t) = L) : simple a s = L 0 := by
  have h := chosen hs
  have u := zero_mem 0
  have e := h.at_simplex (bary 0 u)
  rw [affine_bary] at e
  have whole : Domain 0 = univ := eq_univ_of_forall (fun y => by rw [Subsingleton.elim y (0:Param 0)]; exact u)
  rw [compute a _ _ h.cd h.at_simplex,Measure.volume_pi_eq_dirac (0 : Param 0),
      whole,Measure.restrict_univ,integral_dirac,e,he]
  exact congrArg L (Subsingleton.elim _ _)
end Route04.Wedge
end

noncomputable section

namespace Route04.DR
open OMA.S_wp_hodge_conjecture Set Function Prism Weighted MV Sweep Wedge
open VerifiedStokes.SmoothReduction VerifiedStokes.W863SingularHomology
open scoped Classical ContDiff BigOperators Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W K L : Set E} {a b c : Chain j E}
    {α β γ : AmbientForm E j} {η : AmbientForm E (j+1)}
    {q : Chain j E →ₗ[ℚ] ℂ} {x : E}
open Cylinder PD

def contract (x : E) : C(ℝ × E,E) :=
  ⟨fun p => (1-p.1) • x + p.1 • p.2,by fun_prop⟩

lemma contract_smooth (x : E) : ContDiff ℝ ∞ (contract x) :=
  ((contDiff_const.sub contDiff_fst).smul contDiff_const).add (contDiff_fst.smul contDiff_snd)

lemma constant_smooth (j : ℕ) (x : E) : IsSmoothChain (mark j x) :=
  Cap.smooth_single ⟨fun _ => x,fun _ => contDiff_const,fun _ => rfl⟩

theorem contract_cycle (cv : Convex ℝ U) (hx : x ∈ U) (i : ChainIn U c)
    (s : IsSmoothChain c) (z : IsCycle c) :
    ∃ b, ChainIn U b ∧ IsSmoothChain b ∧ boundary j b = c - mass j c • mark j x := by
  have l : MapsTo (contract x) (Icc (0:ℝ) 1 ×ˢ U) U := by
    rintro ⟨t,y⟩ h
    exact cv hx h.2 (sub_nonneg.mpr h.1.2) h.1.1 (sub_add_cancel _ _)
  refine ⟨_,act_in l (cross_in i),smooth_act (contract_smooth _) (smooth_cross s),?_⟩
  rw [act_boundary,cross_cycle z,map_sub,compose,compose]
  have a : (contract x).comp (start 1) = ContinuousMap.id E := by
    ext y
    simp [contract,start]
  have b : (contract x).comp (start 0) = ContinuousMap.const E x := by
    ext y
    simp [contract,start]
  rw [a,b,act_id,const_act]
end Route04.DR
end

noncomputable section

namespace Route04.Wedge
open OMA.S_wp_hodge_conjecture ContinuousAlternatingMap Set Function
open scoped Classical BigOperators ContDiff Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q n : ℕ}
open Sweep VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open VerifiedStokes.W863BernsteinNatural
open Cap Prism MeasureTheory

lemma ClosedOn.pull {a : AmbientForm E p} {g : F → E} {U : Set E} {V : Set F}
    (ha : ClosedOn U a) (ca : ContDiff ℝ ∞ a) (cg : ContDiff ℝ ∞ g) (h : MapsTo g V U) :
    ClosedOn V (drag g a) := by
  intro x hx
  rw [d_drag cg ca,drag,ha _ (h hx)]
  exact ContinuousAlternatingMap.ext fun _ => rfl
end Route04.Wedge
end

noncomputable section

namespace Route04.DR
open OMA.S_wp_hodge_conjecture Set Function Prism Weighted MV Sweep Wedge
open VerifiedStokes.SmoothReduction VerifiedStokes.W863SingularHomology
open scoped Classical ContDiff BigOperators Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W K L : Set E} {a b c : Chain j E}
    {α β γ : AmbientForm E j} {η : AmbientForm E (j+1)}
    {q : Chain j E →ₗ[ℚ] ℂ} {x : E}

section

theorem primitive [FiniteDimensional ℝ E] (cv : Convex ℝ U) (hx : x ∈ U)
    (d : ContDiff ℝ ∞ η) (h : ClosedOn U η) :
    ∃ α : AmbientForm E j, ContDiff ℝ ∞ α ∧ EqOn (extDeriv α) η U := by
  let F := fun y : E => x+y
  let G := fun y : E => y-x
  have f : ContDiff ℝ ∞ F := contDiff_const.add contDiff_id
  have g : ContDiff ℝ ∞ G := contDiff_id.sub contDiff_const
  have e : F ∘ G = id := by funext y; simp [F,G]
  have r : Rad (F ⁻¹' U) := by
    intro t ht y hy
    have i := cv hx (show F y ∈ U from hy) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    change F (t • y) ∈ U
    exact (show (1-t) • x + t • F y = F (t • y) from by unfold F; module) ▸ i
  have i : MapsTo F (F ⁻¹' U) U := fun _ hy => hy
  have a := cd_drag f d
  have b := h.pull d f i
  have c := cd_prim a
  refine ⟨_,cd_drag g c,?_⟩
  intro y hy
  have y' : G y ∈ F ⁻¹' U := by simpa [F,G] using hy
  rw [d_drag g c]
  calc
    _ = drag G (drag F η) y := by rw [drag,drag,d_prim r a b y']
    _ = η y := by rw [drag_comp g f,e,drag_id]
end

section
open PD

section

lemma adjust_zero (α : AmbientForm E 0) (ca : ContDiff ℝ ∞ α) (x : E) (z : ℂ) :
    ∃ β : AmbientForm E 0, ContDiff ℝ ∞ β ∧ extDeriv β = extDeriv α ∧
      readForm β (mark 0 x) = z := by
  let u := readForm α (mark 0 x) - z
  let b : Alt E 0 := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) u
  let t : AmbientForm E 0 := fun _ => b
  have ct : ContDiff ℝ ∞ t := contDiff_const
  have dt : extDeriv t = 0 := by
    funext y
    simp [extDeriv,t]
    exact (alt E 0).map_zero
  have w : readForm t (mark 0 x) = u := by
    rw [mark,read_point,simple0 (L:=b)
      (show IsSmoothSimplex (ContinuousMap.const (BarySimplex 0) x) from
       ⟨fun _ => x, fun _ => contDiff_const, fun _ => rfl⟩) (fun _ => rfl)]
    rfl
  exact ⟨α-t,ca.sub ct,by rw [d_sub ca ct,dt,sub_zero],
    by rw [read_sub ca ct (constant_smooth _ _),w,show u = readForm α (mark 0 x) - z from rfl,sub_sub_cancel]⟩

lemma Related.convex (h : Related U η q) (cv : Convex ℝ U) (hx : x ∈ U)
    (ca : ContDiff ℝ ∞ α) (d : EqOn (extDeriv α) η U)
    (init : j=0 → q (mark j x) = readForm α (mark j x)) : Solution U η q α := by
  refine ⟨ca,d,?_⟩
  intro c i s z
  obtain ⟨b,ib,sb,e⟩ := contract_cycle cv hx i s z
  have w := h.equal_on_edge ca d ib sb
  rw [e,map_sub,map_sub] at w
  have a : q (mass j c • mark j x) = readForm α (mass j c • mark j x) := by
    cases j with
    | zero => rw [map_smul,map_smul,init rfl]
    | succ j =>
      have m := mass_boundary c
      change boundary j c = 0 at z
      rw [z,map_zero] at m
      have r := h.equal_on_edge ca d (mark_in (j+2) hx) (constant_smooth _ _)
      rw [mark_boundary] at r
      have a := congrArg (fun u : ℂ => mass (j+1) c • u) r
      have y : mass (j+1) c * signs (j+2) = mass (j+1) c := by
        rw [signs_succ (j+1),_root_.mul_sub,mul_one,mul_comm (mass _ c),← m,sub_zero]
      simp only [← map_smul,smul_smul,y] at a
      exact a
  rw [a] at w
  exact sub_left_inj.mp w

theorem convex_solution [FiniteDimensional ℝ E] (h : Related U η q)
    (cv : Convex ℝ U) (hx : x ∈ U) : ∃ α, Solution U η q α := by
  obtain ⟨α,c,d⟩ := primitive cv hx h.smooth h.closed
  cases j with
  | zero =>
    obtain ⟨β,u,v,w⟩ := adjust_zero α c x (q (mark 0 x))
    exact ⟨_,h.convex cv hx u (v.symm ▸ d) (fun _ => w.symm)⟩
  | succ j => exact ⟨_,h.convex cv hx c d (by intro; omega)⟩
end

section
variable {f : Chain 0 E →ₗ[ℚ] ℂ} {ξ : AmbientForm E 1}
    {θ φ : AmbientForm E 0}

lemma value_zero (s : Solution U ξ f θ) (hx : x ∈ U) :
    f (mark 0 x) = θ x 0 := by
  rw [s.period _ (mark_in _ hx) (constant_smooth _ _) trivial,mark,read_point]
  exact simple0 (L:=θ x) ⟨fun _ => x,fun _ => contDiff_const,fun _ => rfl⟩ (fun _ => rfl)

lemma overlap_zero (a : Solution U ξ f θ) (b : Solution V ξ f φ) :
    EqOn θ φ (U ∩ V) ∧ Joins U V (U ∩ V) f θ φ := by
  constructor
  · intro x hx
    apply ContinuousAlternatingMap.ext
    intro w
    rw [Subsingleton.elim w 0]
    exact (value_zero a hx.1).symm.trans (value_zero b hx.2)
  intro P Q i l _ c d ic sc id sd _
  rw [map_add,a.period c (enlarge ic i) sc trivial,b.period d (enlarge id l) sd trivial]
end
end

section
open scoped Manifold
variable [FiniteDimensional ℝ E]

theorem patch (p : IsCompact K) (q : IsCompact L)
    (u : IsOpen U) (v : IsOpen V) (w : IsOpen W)
    (i : K ⊆ U) (j' : L ⊆ V) (s : K ∩ L ⊆ W)
    (a : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ β) (agree : EqOn α β W) :
    ∃ P Q, IsOpen P ∧ IsOpen Q ∧ K ⊆ P ∧ L ⊆ Q ∧ P ⊆ U ∧ Q ⊆ V ∧ P ∩ Q ⊆ W ∧
      ∃ γ, ContDiff ℝ ∞ γ ∧ EqOn γ α P ∧ EqOn γ β Q := by
  have d : Disjoint (K \ W) (L \ W) := disjoint_left.mpr (fun _ x y => x.2 (s ⟨x.1,y.1⟩))
  obtain ⟨f,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,E) (n:=⊤)
    (p.isClosed.sdiff w) (q.isClosed.sdiff w) d
  have cf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  let P := interior {x | f x = 0}
  let Q := interior {x | f x = 1}
  have zero {x} (hx : x ∈ P) : f x = 0 := show x ∈ {x | f x = 0} from interior_subset hx
  have one {x} (hx : x ∈ Q) : f x = 1 := show x ∈ {x | f x = 1} from interior_subset hx
  refine ⟨U ∩ (W ∪ P),V ∩ (W ∪ Q),u.inter (w.union isOpen_interior),
    v.inter (w.union isOpen_interior),?_,?_,inter_subset_left,inter_subset_left,?_,
    α - (fun x => f x • (α x - β x)),a.sub (cf.smul (a.sub b)),?_,?_⟩
  · intro x hx
    refine ⟨i hx,or_iff_not_imp_left.mpr ?_⟩
    intro n
    exact mem_interior_iff_mem_nhds.mpr (h0.filter_mono (nhds_le_nhdsSet (show x ∈ K \ W from ⟨hx,n⟩)))
  · intro x hx
    refine ⟨j' hx,or_iff_not_imp_left.mpr ?_⟩
    intro n
    exact mem_interior_iff_mem_nhds.mpr (h1.filter_mono (nhds_le_nhdsSet (show x ∈ L \ W from ⟨hx,n⟩)))
  · rintro x ⟨⟨_,h|h⟩,⟨_,k|k⟩⟩ <;> first | assumption | exact (zero_ne_one ((zero h).symm.trans (one k))).elim
  · rintro x ⟨_,h|h⟩
    · simp [agree h]
    · change α x - f x • (α x - β x) = α x
      rw [zero h]
      apply sub_eq_self.mpr
      apply ContinuousAlternatingMap.ext
      intro b
      exact zero_smul ℝ ((α x - β x) b)
  · rintro x ⟨_,h|h⟩
    · simp [agree h]
    · simp [one h]
end

section
variable {f g : Chain (j+1) E →ₗ[ℚ] ℂ} {ξ : AmbientForm E (j+2)}

def Error (U : Set E) (f : Chain (j+1) E →ₗ[ℚ] ℂ) (η : AmbientForm E (j+1))
    (q : Chain j E →ₗ[ℚ] ℂ) :=
  ∀ c, ChainIn U c → IsSmoothChain c → q (boundary j c) = readForm η c - f c

theorem Solution.factor (a : Solution U ξ f η) :
    ∃ q, Error U f η q := by
  let T := allowed (j+1) U ⊓ smoothChains E (j+1)
  obtain ⟨q,w⟩ := Cap.factor_through T (boundary j) (readForm η - f) (by
    intro c h z
    exact sub_eq_zero.mpr (a.period _ (allowed_iff.mp h.1) ((mem_smooth _).mp h.2) z).symm)
  exact ⟨q,fun c i s => w c ⟨allowed_iff.mpr i,(mem_smooth _).mpr s⟩⟩

theorem overlap_data {θ : AmbientForm E (j+1)} {t : Chain j E →ₗ[ℚ] ℂ}
    (a : Solution U ξ f η) (b : Solution V ξ f θ)
    (e : Error U f η q) (k : Error V f θ t) :
    Related (U ∩ V) (η-θ) (q-t) := by
  refine ⟨a.smooth.sub b.smooth,?_,?_⟩
  · intro x hx
    rw [d_sub a.smooth b.smooth,Pi.sub_apply,a.deriv hx.1,b.deriv hx.2,sub_self]
  intro c i s
  rw [LinearMap.sub_apply,e _ (enlarge i inter_subset_left) s,
    k _ (enlarge i inter_subset_right) s,read_sub a.smooth b.smooth s]
  abel
end

section
variable {f : Chain (j+1) E →ₗ[ℚ] ℂ} {ξ : AmbientForm E (j+2)}
    {θ : AmbientForm E (j+1)} {r : Chain j E →ₗ[ℚ] ℂ}

lemma joins_next (e : Error U f η q) (g : Error V f θ r)
    (s : Solution W (η-θ) (q-r) α)
    (cd : ContDiff ℝ ∞ η) :
    Joins U V W f (η-extDeriv α) θ := by
  intro P Q i l o a b ia sa ib sb z
  change boundary j (a+b) = 0 at z
  rw [map_add] at z
  have k : boundary j b = -boundary j a := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  have m : ChainIn W (boundary j a) := by
    have t := edge ib
    rw [k] at t
    exact enlarge (overlap (edge ia) (by simpa using negative t)) o
  have w := s.period _ m (smooth_edge sa) (isCycle_boundary _ _)
  have a' := e a (enlarge ia i) sa
  have b' := g b (enlarge ib l) sb
  rw [LinearMap.sub_apply] at w
  rw [k,map_neg] at b'
  rw [map_add,read_sub cd (cd_d s.smooth) sa,← integral_stokes (contDiff_infty.mp s.smooth 1) sa,
    ← w,show f a = readForm η a - q (boundary j a) from by rw [a',sub_sub_cancel],
    show f b = readForm θ b - -r (boundary j a) from by rw [b',sub_sub_cancel]]
  abel

lemma corrected (a : Solution U ξ f η)
    (s : Solution W (η-θ) (q-r) α) :
    EqOn (extDeriv (η-extDeriv α)) ξ U ∧ EqOn (η-extDeriv α) θ W := by
  constructor
  · rw [d_sub a.smooth (cd_d s.smooth),extDeriv_extDeriv s.smooth (by simp; decide),sub_zero]
    exact a.deriv
  intro x hx
  rw [Pi.sub_apply,s.deriv hx,Pi.sub_apply,sub_sub_cancel]
end

section

def Resolution (K : Set E) : Prop :=
  ∀ U : Set E, IsOpen U → K ⊆ U → ∀ j, ∀ η : AmbientForm E (j+1), ∀ q,
    Related U η q → ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ∃ α, Solution V η q α
variable [FiniteDimensional ℝ E]

theorem Resolution.join (p : IsCompact K) (l : IsCompact L)
    (a : Resolution K) (b : Resolution L) (w : Resolution (K ∩ L)) :
    Resolution (K ∪ L) := by
  intro X ox sub j η f h
  obtain ⟨U,u,i,ux,α,sa⟩ := a X ox (subset_union_left.trans sub) _ _ _ h
  obtain ⟨V,v,r,vx,β,sb⟩ := b X ox (subset_union_right.trans sub) _ _ _ h
  have hu := h.mono (union_subset ux vx)
  cases j with
  | zero =>
    obtain ⟨e,z⟩ := overlap_zero sa sb
    obtain ⟨P,Q,op,oq,k,g,t,m,n,γ,cg,ea,eb⟩ := patch p l u v (u.inter v)
      i r (inter_subset_inter i r) sa.smooth sb.smooth e
    exact ⟨P ∪ Q,op.union oq,union_subset_union k g,union_subset (t.trans ux) (m.trans vx),
      _,combine hu sa.deriv sb.deriv z op oq t m n cg ea eb⟩
  | succ j =>
    obtain ⟨q,d⟩ := sa.factor
    obtain ⟨t,g⟩ := sb.factor
    obtain ⟨W,o,y,_,δ,s⟩ := w _ (u.inter v) (inter_subset_inter i r) _ _ _
      (overlap_data sa sb d g)
    obtain ⟨z,e⟩ := corrected sa s
    obtain ⟨P,Q,op,oq,k,b',u',v',m,γ,cg,ea,eb⟩ := patch p l u v o i r y
      (sa.smooth.sub (cd_d s.smooth)) sb.smooth e
    exact ⟨P ∪ Q,op.union oq,union_subset_union k b',union_subset (u'.trans ux) (v'.trans vx),
      _,combine hu z sb.deriv (joins_next d g s sa.smooth) op oq u' v' m cg ea eb⟩
end

section
open Metric

section
variable [FiniteDimensional ℝ E]

section

theorem compact_convex (p : IsCompact K) (cv : Convex ℝ K) :
    Resolution K := by
  intro U op sub j η q h
  by_cases t : K.Nonempty
  · obtain ⟨x,hx⟩ := t
    obtain ⟨r,pr,w⟩ := p.exists_thickening_subset_open op sub
    exact ⟨_,isOpen_thickening,self_subset_thickening pr K,w,
      convex_solution (h.mono w) (cv.thickening r) (self_subset_thickening pr K hx)⟩
  refine ⟨∅,isOpen_empty,fun x i => (t ⟨x,i⟩).elim,empty_subset _,0,contDiff_const,
    fun _ i => i.elim,?_⟩
  intro c i _ _
  rw [PD.inside_empty.mp i,map_zero,map_zero]

inductive Pieces (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set E → Prop where
  | one {K : Set E} (p : IsCompact K) (cv : Convex ℝ K) : Pieces E K
  | more {K L : Set E} (p : IsCompact K) (cv : Convex ℝ K) (a : Pieces E L) : Pieces E (K ∪ L)

theorem Pieces.compact (h : Pieces E K) : IsCompact K := by
  induction h with
  | one p _ => exact p
  | more p _ _ ih => exact p.union ih

theorem Pieces.compare (h : Pieces E K) :
    Resolution K ∧ ∀ L, IsCompact L → Convex ℝ L → Resolution (K ∩ L) := by
  induction h with
  | one p cv =>
    exact ⟨compact_convex p cv,fun L l c => compact_convex (p.inter l) (cv.inter c)⟩
  | @more K M p cv a ih =>
    constructor
    · exact Resolution.join p a.compact (compact_convex p cv) ih.1
        ((inter_comm M K) ▸ ih.2 _ p cv)
    intro L l c
    rw [union_inter_distrib_right]
    apply Resolution.join (p.inter l) (a.compact.inter l)
      (compact_convex (p.inter l) (cv.inter c)) (ih.2 _ l c)
    have e : (K ∩ L) ∩ (M ∩ L) = M ∩ (K ∩ L) := by ext; simp; tauto
    rw [e]
    exact ih.2 _ (p.inter l) (cv.inter c)
end

section

lemma finitely_many (T : Set E) (fin : T.Finite) (r : ℝ) :
    Pieces E (⋃ x ∈ T, closedBall x r) := by
  induction T,fin using Set.Finite.induction_on with
  | empty =>
    simp
    exact Pieces.one isCompact_empty convex_empty
  | @insert x T hx fin ih =>
    rw [biUnion_insert]
    exact Pieces.more (isCompact_closedBall _ _) (convex_closedBall _ _) ih

theorem compact (p : IsCompact K) : Resolution K := by
  intro U op i j η q h
  obtain ⟨s,ps,b⟩ := p.exists_thickening_subset_open op i
  obtain ⟨T,t,a,cov⟩ := p.finite_cover_balls (half_pos ps)
  let D := ⋃ x ∈ T, closedBall x (s/2)
  have l : K ⊆ D := by
    intro x hx
    obtain ⟨y,hy,w⟩ := mem_iUnion₂.mp (cov hx)
    exact mem_iUnion₂.mpr ⟨y,hy,ball_subset_closedBall w⟩
  have s' : D ⊆ U := by
    intro x hx
    obtain ⟨y,hy,w⟩ := mem_iUnion₂.mp hx
    exact b (mem_thickening_iff.mpr ⟨y,t hy,(mem_closedBall.mp w).trans_lt (half_lt_self ps)⟩)
  obtain ⟨V,v,u,r,g⟩ := (finitely_many T a (s/2)).compare.1 _ op s' _ _ _ h
  exact ⟨V,v,l.trans u,r,g⟩
end
end

section

lemma zero_closed (U : Set E) (j : ℕ) : ClosedOn U (0 : AmbientForm E j) := by
  intro x _
  change alt E j (fderiv ℝ (fun _ : E => (0 : Alt E j)) x) = 0
  rw [(hasFDerivAt_const _ _).fderiv,map_zero]

theorem compare [FiniteDimensional ℝ E] (u : Tube X) (p : IsCompact X)
    (k : ∀ c, ChainIn X c → IsSmoothChain c → q (boundary j c) = 0) :
    ∃ U, IsOpen U ∧ X ⊆ U ∧ ∃ α : AmbientForm E j, ContDiff ℝ ∞ α ∧ ClosedOn U α ∧
      ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → q c = readForm α c := by
  let W := thickening u.rad X
  have i : X ⊆ W := self_subset_thickening u.pos X
  have l : MapsTo u.R W X := by
    intro x hx
    obtain ⟨y,hy,d⟩ := mem_thickening_iff.mp hx
    exact u.land hy d
  have h : Related W 0 (q.comp (act j u.R)) := by
    refine ⟨contDiff_const,zero_closed _ _,?_⟩
    intro c ic sc
    rw [LinearMap.comp_apply,← act_boundary,k _ (act_in l ic) (smooth_act u.smooth sc),
      read_zero (α:=0) ic sc (fun _ _ => rfl)]
  obtain ⟨V,v,b,_,α,a⟩ := compact p _ isOpen_thickening i _ _ _ h
  refine ⟨V,v,b,α,a.smooth,fun _ hx => a.deriv hx,?_⟩
  intro c ic sc zc
  have t := a.period _ (enlarge ic b) sc zc
  rwa [LinearMap.comp_apply,Cylinder.identity u.R u.fix ic] at t
end
end
end Route04.DR
end

noncomputable section

namespace Route04.DR
open OMA.S_wp_hodge_conjecture Set Function Prism Weighted MV Sweep Wedge
open VerifiedStokes.SmoothReduction VerifiedStokes.W863SingularHomology
open scoped Classical ContDiff BigOperators Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W K L : Set E} {a b c : Chain j E}
    {α β γ : AmbientForm E j} {η : AmbientForm E (j+1)}
    {q : Chain j E →ₗ[ℚ] ℂ} {x : E}
variable [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in

theorem zero_of_primitive (i : EqOn (extDeriv α) η X) (d : ContDiff ℝ ∞ α)
    {a : Chain (j+1) E} (ha : ChainIn X a) (sa : IsSmoothChain a) (za : IsCycle a) :
    readForm η a = 0 := by
  change boundary j a = 0 at za
  rw [← read_local i ha sa,← integral_stokes (contDiff_infty.mp d 1) sa,za,map_zero]
end Route04.DR
end

noncomputable section

namespace Route04.Harm
open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory Coeff Prism Weighted Sweep Wedge
open VerifiedStokes.SmoothReduction VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X U : Set H} {M : Geo.Projector X}
    {j : ℕ} {x : H} {α β : AmbientForm H j} {η θ : AmbientForm H (j+1)} {c : Chain j H}

section

def collar (M : Geo.Projector X) := interior {x | M.T.r x ∈ X}

lemma holds (M : Geo.Projector X) : X ⊆ collar M :=
  fun x hx => mem_interior_iff_mem_nhds.mpr (M.T.land x hx)

lemma maps (M : Geo.Projector X) : MapsTo M.T.r (collar M) X :=
  fun _ hx => interior_subset (s:={x| M.T.r x ∈ X}) hx

lemma fix_inside (m : x ∈ collar M) (v : H) :
    M.p (M.T.r x) (M.T.D x v) = M.T.D x v :=
  M.acts (M.T.smooth.differentiable (by simp) x)
    ((isOpen_interior.eventually_mem m).mono (fun _ h => maps M h)) v

lemma drag_inside (m : x ∈ collar M) (α : AmbientForm H j) (v : Fin j → H) :
    drag M.T.r α x v = field M α (M.T.r x) (fun i => M.T.D x (v i)) := by
  rw [drag_apply,field_apply]
  simp only [fix_inside m]
  rfl

lemma pull_back (m : x ∈ X) (M : Geo.Projector X) (α : AmbientForm H j) :
    field M (drag M.T.r α) x = field M α x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [field_apply,drag_apply,field_apply,M.T.fix _ m]
  change α x (fun i => M.T.D x (M.p x (v i))) = _
  simp only [M.into m]

lemma inside_norm [CompactSpace X] (m : x ∈ collar M)
    (s : ContDiff ℝ ∞ α) (v : Fin j → H) :
    ‖drag M.T.r α x v‖ ≤ ‖decode (H:=H) (j:=j)‖ * ‖sec M s‖ *
      ∏ i, ‖M.T.D x (v i)‖ := by
  rw [drag_inside m]
  refine ((field M α _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
  let y : X := ⟨M.T.r x,maps M m⟩
  have h := (decode (j:=j) (H:=H)).le_opNorm (sec M s y)
  have b := h.trans (mul_le_mul_of_nonneg_left ((sec M s).norm_coe_le_norm y) (norm_nonneg _))
  rw [sec_eq,inverse] at b
  exact b
end

section
open VerifiedStokes.W863SimplexSlice

def axes (v : Fin j → H) : Param j →L[ℝ] H :=
  ∑ i : Fin j, (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin j => ℝ) i).smulRight (v i)

lemma axis (v : Fin j → H) (i : Fin j) : axes v (basisVec i) = v i := by
  have e (z : Param j) : axes v z = ∑ i, z i • v i := by
    simp only [axes,sum_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  simp [e,basisVec,Pi.single_apply,ite_smul]

def zoom (x : H) (v : Fin j → H) (t : ℝ) (z : Param j) := x + t • axes v z

lemma zoom_cont (x : H) (v : Fin j → H) :
    Continuous (fun z : ℝ × Param j => zoom x v z.1 z.2) :=
  continuous_const.add (continuous_fst.smul ((axes v).continuous.comp continuous_snd))

lemma zoom_small (o : IsOpen U) (m : x ∈ U) (v : Fin j → H) :
    ∀ᶠ t in 𝓝 (0:ℝ), MapsTo (zoom x v t) (Domain j) U := by
  obtain ⟨W,R,w,_,e,i,l⟩ := generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ)))
    (compact_domain j) (o.preimage (zoom_cont x v)) (by
      rintro ⟨t,z⟩ ⟨ht,_⟩
      change t = 0 at ht
      subst t
      change zoom x v 0 z ∈ U
      simpa [zoom] using m)
  filter_upwards [w.mem_nhds (e (mem_singleton _))] with t ht z hz
  exact l (show (t,z) ∈ W ×ˢ R from ⟨ht,i hz⟩)

def tiny (x : H) (v : Fin j → H) (t : ℝ) : Simplex j H :=
  ⟨fun u => zoom x v t (affine u),
   ((zoom_cont x v).comp (continuous_const.prodMk (model j).continuous))⟩

lemma tiny_plot (x : H) (v : Fin j → H) (t : ℝ) : Plot (tiny x v t) (zoom x v t) :=
  ⟨contDiff_const.add (contDiff_const.smul (axes v).contDiff),fun _ => rfl⟩

lemma tiny_value (α : AmbientForm H j) (x : H) (v : Fin j → H) (t : ℝ) :
    simple α (tiny x v t) =
       (t^j) • ∫ z in Domain j, α (zoom x v t z) v := by
  have q := tiny_plot x v t
  rw [compute _ _ _ q.cd q.at_simplex,← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  have e : fderiv ℝ (zoom x v t) z = t • axes v :=
    ((t • axes v).hasFDerivAt.const_add x).fderiv
  have d (i : Fin j) : fderiv ℝ (zoom x v t) z (basisVec i) = t • v i := by
    rw [e,ContinuousLinearMap.smul_apply,axis]
  have h := (α (zoom x v t z)).map_smul_univ (fun _ => t) v
  simpa only [d,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
end

section

lemma detect (o : IsOpen U) (s : ContDiff ℝ ∞ α)
    (h : ∀ σ : Simplex j H, (∀ t, σ t ∈ U) → IsSmoothSimplex σ → simple α σ = 0)
    (m : x ∈ U) : α x = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  let G (t : ℝ) := ∫ z in Domain j, α (zoom x v t z) v
  have k : IsCompact (Domain j) := VerifiedStokes.W863SimplexSlice.compact_domain j
  have cg : Continuous G :=
    continuous_parametric_integral_of_continuous
      (f:=fun t z => α (zoom x v t z) v)
      ((ContinuousAlternatingMap.apply ℝ H ℂ v).continuous.comp
        (s.continuous.comp (zoom_cont x v))) k
  have g : ∀ᶠ t in 𝓝[>] (0:ℝ), G t = 0 := by
    filter_upwards [(zoom_small o m v).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht b
    have e := h _ (fun z => ht (affine_mem z)) (tiny_plot x v t).smooth
    rw [tiny_value] at e
    exact (smul_eq_zero.mp e).resolve_left (pow_ne_zero _ (ne_of_gt b))
  have q : G 0 = 0 :=
    tendsto_nhds_unique (cg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (show (fun _ => (0:ℂ)) =ᶠ[𝓝[>] (0:ℝ)] G from g.mono fun _ ht => ht.symm))
  simp only [G,zoom,zero_smul,add_zero,setIntegral_const] at q
  have p : 0 < volume (Domain j) := lt_of_lt_of_le
    (isOpen_interior.measure_pos volume (nonempty_domain j)) (measure_mono interior_subset)
  exact (smul_eq_zero.mp q).resolve_left (ENNReal.toReal_pos p.ne' k.measure_lt_top.ne).ne'
end
end Route04.Harm
end

noncomputable section

namespace Route04.Wedge
open OMA.S_wp_hodge_conjecture ContinuousAlternatingMap Set Function
open scoped Classical BigOperators ContDiff Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q n : ℕ}
open Sweep VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open VerifiedStokes.W863BernsteinNatural
open Cap Prism MeasureTheory

lemma drag_sub (f : E → F) (a a' : AmbientForm F p) :
    drag f (a-a') = drag f a - drag f a' := by
  funext x
  exact ContinuousAlternatingMap.ext fun _ => rfl
end Route04.Wedge
end

noncomputable section

namespace Route04.Harm
open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory Coeff Prism Weighted Sweep Wedge
open VerifiedStokes.SmoothReduction VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal

section
variable {E H F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X U : Set H} {M : Geo.Projector X}
    {j : ℕ} {x : H} {α β : AmbientForm H j} {η θ : AmbientForm H (j+1)} {c : Chain j H}

section
variable [CompactSpace X]

lemma bounded_simplex {σ : Simplex j H} (i : ∀ t, σ t ∈ collar M)
    (h : IsSmoothSimplex σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : AmbientForm H j) (s : ContDiff ℝ ∞ α),
        ‖simple (drag M.T.r α) σ‖ ≤ C * ‖sec M s‖ := by
  obtain ⟨g,a,b⟩ := h
  have d := contDiff_infty.mpr a
  have u := (show Plot σ g from ⟨d,b⟩).maps i
  let V (z : Param j) (l : Fin j) := M.T.D (g z) (fderiv ℝ g z (basisVec l))
  have cv (l : Fin j) : Continuous (fun z => V z l) :=
    (M.T.cd.continuous.comp d.continuous).clm_apply
      ((d.continuous_fderiv (by simp)).clm_apply continuous_const)
  have cd : Continuous (fun z => ∏ l, ‖V z l‖) := continuous_finsetProd _ (fun l _ => (cv l).norm)
  have k : IsCompact (Domain j) := VerifiedStokes.W863SimplexSlice.compact_domain j
  obtain ⟨B,hb⟩ := k.bddAbove_image cd.continuousOn
  let R := ‖decode (H:=H) (j:=j)‖
  have r : 0 ≤ R := norm_nonneg (decode (H:=H) (j:=j))
  refine ⟨R * |B| * volume.real (Domain j),by positivity,?_⟩
  intro α s
  rw [compute _ _ _ d b]
  have bound (z : Param j) (hz : z ∈ Domain j) :
      ‖drag M.T.r α (g z) (fun l => fderiv ℝ g z (basisVec l))‖ ≤ R * ‖sec M s‖ * |B| := by
    refine (inside_norm (u hz) s _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg r (norm_nonneg _))
    exact (hb (mem_image_of_mem _ hz)).trans (le_abs_self _)
  refine (norm_setIntegral_le_of_norm_le_const k.measure_lt_top bound).trans_eq ?_
  ring

lemma bounded_chain (i : ChainIn (collar M) c) (h : IsSmoothChain c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : AmbientForm H j) (s : ContDiff ℝ ∞ α),
        ‖readForm (drag M.T.r α) c‖ ≤ C * ‖sec M s‖ := by
  have w : ∀ σ : Simplex j H, ∃ C : ℝ, 0 ≤ C ∧ (σ ∈ c.support →
      ∀ (α : AmbientForm H j) (s : ContDiff ℝ ∞ α),
      ‖simple (drag M.T.r α) σ‖ ≤ C * ‖sec M s‖) := by
    intro σ
    by_cases k : σ ∈ c.support
    · have m := Finsupp.mem_support_iff.mp k
      obtain ⟨C,p,u⟩ := bounded_simplex (i σ m) (h σ m)
      exact ⟨C,p,fun _ => u⟩
    · exact ⟨0,le_rfl,fun a => (k a).elim⟩
  choose C g using w
  refine ⟨∑ σ ∈ c.support, ‖c σ‖ * C σ,
    Finset.sum_nonneg (fun σ _ => mul_nonneg (norm_nonneg _) (g σ).1),?_⟩
  intro α s
  conv_lhs => rw [← expand c,map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro σ hσ
  rw [map_smul,read_point,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((g σ).2 hσ α s) (norm_nonneg _)
end

section

def NoPeriods (U : Set H) (α : AmbientForm H j) :=
  ∀ c : Chain j H, ChainIn U c → IsSmoothChain c → IsCycle c → readForm α c = 0

theorem periods [CompactSpace X] (s : ContDiff ℝ ∞ η)
    (b : sec M s ∈ (exactForms M j).topologicalClosure) :
    NoPeriods (collar M) (drag M.T.r η) := by
  intro a i d z
  obtain ⟨C,n,w⟩ := bounded_chain i d
  by_contra h
  let R := ‖readForm (drag M.T.r η) a‖
  have p : 0 < R := norm_pos_iff.mpr h
  obtain ⟨u,mem,dist⟩ := Metric.mem_closure_iff.mp
    (show sec M s ∈ closure (exactForms M j : Set C(X,Value H (j+1))) from b)
    (R/(C+1)) (by positivity)
  obtain ⟨β,b',rfl⟩ := mem
  have z' : readForm (drag M.T.r (extDeriv β)) a = 0 :=
    DR.zero_of_primitive (fun y _ => congrFun (d_drag M.T.smooth b') y) (cd_drag M.T.smooth b') i d z
  have g := w (η - extDeriv β) (s.sub (cd_d b'))
  rw [Wedge.drag_sub,read_sub (cd_drag M.T.smooth s) (cd_drag M.T.smooth (cd_d b')) d,
    z',sub_zero] at g
  have e : sec M (show ContDiff ℝ ∞ (η - extDeriv β) from s.sub (cd_d b')) =
      sec M s - sec M (cd_d b') := sec_sub M s (cd_d b')
  rw [e] at g
  rw [dist_eq_norm] at dist
  have l : R ≤ C * (R/(C+1)) := g.trans (mul_le_mul_of_nonneg_left dist.le n)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at l
  nlinarith
end

section

lemma NoPeriods.closed (q : NoPeriods U α) (o : IsOpen U) (s : ContDiff ℝ ∞ α) :
    ClosedOn U α := by
  intro y hy
  refine detect o (cd_d s) ?_ hy
  intro σ i h
  have m := Cap.smooth_single h
  have t := allowed_iff.mp (point_allowed i)
  rw [← read_point,← integral_stokes (contDiff_infty.mp s 1) m]
  exact q _ (Cap.edge_in t) (smooth_edge m) (isCycle_boundary _ _)

theorem NoPeriods.primitive (q : NoPeriods U η) (o : IsOpen U) (s : ContDiff ℝ ∞ η)
    (k : IsCompact X) (i : X ⊆ U) :
    ∃ α : AmbientForm H j, ContDiff ℝ ∞ α ∧ EqOn (extDeriv α) η X := by
  let S := allowed (j+1) U ⊓ smoothChains H (j+1)
  obtain ⟨r,e⟩ := Cap.factor_through S (boundary j) (readForm η)
    (fun c m z => q c (allowed_iff.mp m.1) ((mem_smooth _).mp m.2) z)
  have w : DR.Related U η r :=
    ⟨s,q.closed o s,fun a m d => e _ ⟨allowed_iff.mpr m,(mem_smooth _).mpr d⟩⟩
  obtain ⟨_,_,h,_,α,t⟩ := DR.compact k U o i j η r w
  exact ⟨α,t.smooth,t.deriv.mono h⟩

theorem exact_closed [CompactSpace X] (s : ContDiff ℝ ∞ η)
    (b : sec M s ∈ (exactForms M j).topologicalClosure) :
    ∃ α : AmbientForm H j, ContDiff ℝ ∞ α ∧
      EqOn (field M (extDeriv α)) (field M η) X := by
  have k := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace X)
  obtain ⟨α,a,e⟩ := (periods s b).primitive isOpen_interior (cd_drag M.T.smooth s) k (holds M)
  refine ⟨α,a,?_⟩
  intro x hx
  rw [← pull_back hx M η]
  exact congrArg (plug (M.p x)) (e hx)
end

section

def Closed (M : Geo.Projector X) (α : AmbientForm H j) : Prop :=
  ∀ x ∈ X, field M (extDeriv α) x = 0

lemma same_pull (h : EqOn (field M α) (field M β) X) :
    EqOn (drag M.T.r α) (drag M.T.r β) (collar M) := by
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  rw [drag_inside hx,drag_inside hx,h (maps M hx)]

lemma same_d (a : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ β)
    (h : EqOn (field M α) (field M β) X) :
    EqOn (field M (extDeriv α)) (field M (extDeriv β)) X := by
  intro x hx
  have eq : drag M.T.r α =ᶠ[𝓝 x] drag M.T.r β :=
    (isOpen_interior.eventually_mem (holds M hx)).mono (fun _ m => same_pull h m)
  have z : extDeriv (drag M.T.r α) x = extDeriv (drag M.T.r β) x := by
    rw [extDeriv,extDeriv,eq.fderiv_eq]
  rw [d_drag M.T.smooth a,d_drag M.T.smooth b] at z
  rw [← pull_back hx M (extDeriv α),← pull_back hx M (extDeriv β)]
  exact congrArg (plug (M.p x)) z

lemma Closed.congr (a : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ β) (q : Closed M α)
    (h : EqOn (field M α) (field M β) X) : Closed M β :=
  fun x hx => (same_d a b h hx).symm.trans (q x hx)

lemma closed_exact (M : Geo.Projector X) (s : ContDiff ℝ ∞ η) (c : ClosedOn U η)
    (i : X ⊆ U) (a : ContDiff ℝ ∞ α) : Closed M (η-extDeriv α) := by
  intro x hx
  rw [d_sub s (cd_d a),extDeriv_extDeriv a (by simp; decide),sub_zero,field,c _ (i hx),map_zero]
end
end

section
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X U : Set H} {M : Geo.Projector X}
    {j : ℕ} {x : H} {α β : AmbientForm H j} {η θ : AmbientForm H (j+1)} {c : Chain j H}
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

structure Harmonic (M : Geo.Projector X) (μ : Measure X) (η : AmbientForm H (j+1)) : Prop where
  smooth : ContDiff ℝ ∞ η
  tangent : Coeff.Tangent M η
  closed : Closed M η
  orthogonal : Balanced M μ η

theorem minimize (W : Geo.Space E X) (v : Area.Volume E X) (o : IsOpen U) (i : X ⊆ U)
    (s : ContDiff ℝ ∞ η) (z : ClosedOn U η) :
    ∃ (α : AmbientForm H j) (θ : AmbientForm H (j+1)), ContDiff ℝ ∞ α ∧
      Harmonic W.M v.measure θ ∧ EqOn (field W.M (η-extDeriv α)) θ X := by
  letI := isCompact_iff_compactSpace.mp W.compact
  obtain ⟨θ,b,t,h,l⟩ := Coeff.minimize W v o i s z
  have m : sec W.M (show ContDiff ℝ ∞ (η-θ) from s.sub b) ∈
      (exactForms W.M j).topologicalClosure := by
    have e : sec W.M (show ContDiff ℝ ∞ (η-θ) from s.sub b) = sec W.M s - sec W.M b :=
      sec_sub W.M s b
    rw [e,← neg_sub]
    exact (exactForms W.M j).topologicalClosure.neg_mem l
  obtain ⟨α,a,q⟩ := exact_closed (η:=η-θ) (s.sub b) m
  have e : EqOn (field W.M (η-extDeriv α)) (field W.M θ) X := by
    intro x hx
    have r := q hx
    simp only [field,Pi.sub_apply,map_sub] at r ⊢
    rw [r,sub_sub_cancel]
  have c := Closed.congr (α:=η-extDeriv α) (s.sub (cd_d a)) b (closed_exact W.M s z i a) e
  exact ⟨α,θ,a,⟨b,t,c,h⟩,fun x hx => (e hx).trans (t x hx)⟩
end
end Route04.Harm
end

noncomputable section

namespace Route04.Ka
open Set Function Filter MeasureTheory Coeff OMA.S_wp_hodge_conjecture Sweep
open Wedge hiding Alt
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {M : Geo.Projector X} {x : H} {j k : ℕ}
    {α β : AmbientForm H j} {η θ : AmbientForm H (j+1)}

section

def pair (a b : Alt H j) := inner ℝ (encode a) (encode b)

lemma pair_sum {ι : Type} [Fintype ι] (a : Alt H j) (b : ι → Alt H j) :
    pair a (∑ i, b i) = ∑ i, pair a (b i) := by
  simp only [pair,map_sum,inner_sum]

lemma pair_sub (a b c : Alt H j) :
    pair (a-b) c = pair a c - pair b c := by rw [pair,pair,pair,map_sub,inner_sub_left]

lemma pair_neg (a b : Alt H j) :
    pair a (-b) = - pair a b := by rw [pair,pair,map_neg,inner_neg_right]

abbrev ins (v : H) : Alt H (j+1) →L[ℝ] Alt H j := (cur H j).flip v

lemma ins_apply (v : H) (a : Alt H (j+1)) (u : Fin j → H) :
    ins v a u = a (Matrix.vecCons v u) := rfl

lemma ins_repeat (v : H) (a : Alt H (j+2)) : ins v (ins v a) = 0 := by
  apply ContinuousAlternatingMap.ext
  intro u
  exact a.map_eq_zero_of_eq (Matrix.vecCons v (Matrix.vecCons v u))
    (i:=0) (j:=(0:Fin (j+1)).succ) rfl (Fin.succ_ne_zero _).symm

lemma ins_anti (u v : H) (a : Alt H (j+2)) : ins u (ins v a) = - ins v (ins u a) := by
  have h := ins_repeat (u+v) a
  have e {k : ℕ} (x y : H) (b : Alt H (k+1)) : ins (x+y) b = ins x b + ins y b :=
    map_add (cur H k b) x y
  rw [e (k:=j+1),map_add,e,e,ins_repeat,ins_repeat,add_zero,zero_add] at h
  exact add_eq_zero_iff_eq_neg.mp ((add_comm _ _).trans h)

lemma pair_succ (a b : Alt H (j+1)) :
    pair a b = ∑ i, pair (ins (vec H i) a) (ins (vec H i) b) := by
  simp only [pair,dot]
  rw [← (Fin.consEquiv (fun _ : Fin (j+1) => Idx H)).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  have e : tuple (H:=H) (Fin.consEquiv (fun _ : Fin (j+1) => Idx H) (i,t)) =
      Matrix.vecCons (vec H i) (tuple t) := by
    funext l
    cases l using Fin.cases <;> rfl
  rw [e,ins_apply,ins_apply]
end

section

lemma expand {f : H → F} (l : IsLinearMap ℝ f) (x : H) :
    f x = ∑ i, inner ℝ (vec H i) x • f (vec H i) := by
  let A := IsLinearMap.mk' f l
  have e := congrArg A ((vec H).sum_repr x)
  rw [map_sum] at e
  simp only [map_smul,OrthonormalBasis.repr_apply_apply] at e
  exact e.symm

lemma move (A B : H →L[ℝ] H)
    (h : ∀ x y, inner ℝ (A x) y = inner ℝ x (B y))
    (G : H → H → F) (l : ∀ y, IsLinearMap ℝ (fun x => G x y)) (r : ∀ x, IsLinearMap ℝ (G x)) :
    ∑ i, G (A (vec H i)) (vec H i) = ∑ i, G (vec H i) (B (vec H i)) := by
  have a (i : Idx H) : G (A (vec H i)) (vec H i) =
      ∑ k, inner ℝ (vec H k) (A (vec H i)) • G (vec H k) (vec H i) :=
    expand (l _) _
  have b (i : Idx H) : G (vec H i) (B (vec H i)) =
      ∑ k, inner ℝ (vec H k) (B (vec H i)) • G (vec H i) (vec H k) :=
    expand (r _) _
  simp_rw [a,b]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_comm (A _),h]

lemma ins_plug (v : H) (P : H →L[ℝ] H) (a : Alt H (j+1)) :
    ins v (plug P a) = plug P (ins (P v) a) := by
  apply ContinuousAlternatingMap.ext
  intro u
  rw [ins_apply,plug_apply,plug_apply,ins_apply]
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

lemma pair_move (P Q : H →L[ℝ] H)
    (s : ∀ x y, inner ℝ (P x) y = inner ℝ x (Q y)) (a b : Alt H j) :
    pair (plug P a) b = pair a (plug Q b) := by
  induction j with
  | zero =>
    have g (R : H →L[ℝ] H) (c : Alt H 0) : plug R c = c := by
      apply ContinuousAlternatingMap.ext
      intro t
      rw [plug_apply]
      exact congrArg c (funext (fun i => Fin.elim0 i))
    rw [g,g]
  | succ j ih =>
    rw [pair_succ,pair_succ a]
    simp_rw [ins_plug,ih]
    apply move P Q s (fun x y => pair (ins x a) (plug Q (ins y b)))
    · intro y
      constructor <;> intros <;>
        simp only [pair,ins,map_add,map_smul,add_apply,smul_apply,inner_add_left,
          real_inner_smul_left,smul_eq_mul]
    · intro x
      constructor <;> intros <;>
        simp only [pair,ins,map_add,map_smul,add_apply,smul_apply,inner_add_right,
          real_inner_smul_right,smul_eq_mul]
end

section

lemma ins_alt0 (A : H →L[ℝ] Alt H 0) (x : H) : ins x (alt H 0 A) = A x :=
  cur_alt_zero A x

lemma ins_alt (A : H →L[ℝ] Alt H (j+1)) (x : H) :
    ins x (alt H (j+1) A) = A x - alt H j ((ins x).comp A) :=
  cur_alt A x

lemma pair_alt (A : H →L[ℝ] Alt H j) (b : Alt H (j+1)) :
    pair (alt H j A) b =
      ((j:ℝ)+1) * ∑ i, pair (A (vec H i)) (ins (vec H i) b) := by
  induction j with
  | zero =>
    rw [pair_succ]
    simp only [ins_alt0,Nat.cast_zero,zero_add,one_mul]
  | succ j ih =>
    have e : ∑ i, pair (alt H j ((ins (vec H i)).comp A)) (ins (vec H i) b) =
        -(((j:ℝ)+1) * ∑ k, pair (A (vec H k)) (ins (vec H k) b)) := by
      simp_rw [ih,ContinuousLinearMap.comp_apply]
      rw [← Finset.mul_sum,Finset.sum_comm,← mul_neg,← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [pair_succ,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [ins_anti (vec H k) (vec H i),pair_neg]
    rw [pair_succ]
    simp only [ins_alt,pair_sub,Finset.sum_sub_distrib,e,Nat.cast_succ]
    ring
end

section
open Diverge

structure Parallel (M : Geo.Projector X) where
  J : H → H →L[ℝ] H
  cd : ContDiff ℝ ∞ J
  skew : ∀ {x}, x ∈ X → ∀ u v, inner ℝ (J x u) v = -inner ℝ u (J x v)
  sq : ∀ {x}, x ∈ X → ∀ v, J x (J x v) = -M.p x v
  into : ∀ {x}, x ∈ X → ∀ v, M.p x (J x v) = J x v
  flat : ∀ {x}, x ∈ X → ∀ u v, M.p x (fderiv ℝ J x (M.p x u) (M.p x v)) = 0
variable (K : Parallel M)

lemma Parallel.out (m : x ∈ X) (v : H) : K.J x (M.p x v) = K.J x v := by
  apply ext_inner_left ℝ
  intro y
  rw [← neg_inj,← K.skew m,← K.skew m,← M.symm m,K.into m]

lemma Parallel.adj (m : x ∈ X) (u v : H) :
    inner ℝ (K.J x u) v = inner ℝ u ((-K.J x) v) := by
  rw [K.skew m,neg_apply,inner_neg_right]

lemma Parallel.div_J {Y : H → H} (s : ContDiff ℝ ∞ Y) (h : Tan M Y) (m : x ∈ X) :
    div M (fun y => K.J y (Y y)) x = tr ((fderiv ℝ Y x).comp (K.J x)) := by
  let A := (fderiv ℝ K.J x).flip (Y x)
  have z : tr (A.comp (M.p x)) = 0 := by
    have g : (A.comp (M.p x)).comp (M.p x) = A.comp (M.p x) := by
      ext u
      simp only [ContinuousLinearMap.comp_apply,M.idem m]
    have l : (M.p x).comp (A.comp (M.p x)) = 0 := by
      ext u
      have t := K.flat m u (Y x)
      rw [h x m] at t
      exact t
    calc
      _ = tr ((A.comp (M.p x)).comp (M.p x)) := congrArg tr g.symm
      _ = tr ((M.p x).comp (A.comp (M.p x))) := tr_swap _ _
      _ = 0 := by rw [l,tr_zero]
  rw [div,fderiv_clm_apply (K.cd.differentiable (by simp) x) (s.differentiable (by simp) x)]
  change tr (((K.J x).comp (fderiv ℝ Y x) + A).comp (M.p x)) = _
  rw [ContinuousLinearMap.add_comp,tr_add,z,add_zero]
  have r : (M.p x).comp (K.J x) = K.J x := ContinuousLinearMap.ext (K.into m)
  calc
    _ = tr ((K.J x).comp ((fderiv ℝ Y x).comp (M.p x))) := rfl
    _ = tr (((fderiv ℝ Y x).comp (M.p x)).comp (K.J x)) := tr_swap _ _
    _ = tr ((fderiv ℝ Y x).comp ((M.p x).comp (K.J x))) := rfl
    _ = _ := by rw [r]
end

section

lemma plug_comp (P Q : H →L[ℝ] H) (a : Alt H j) :
    plug P (plug Q a) = plug (Q.comp P) a := rfl

lemma plug_p (m : x ∈ X) (a : Alt H j) :
    plug (M.p x) (plug (M.p x) a) = plug (M.p x) a := by
  rw [plug_comp,show (M.p x).comp (M.p x) = M.p x from ContinuousLinearMap.ext (M.idem m)]

lemma field_tangent (M : Geo.Projector X) (α : AmbientForm H j) :
    Tangent M (field M α) := fun _ m => plug_p m _

lemma plug_alt (P : H →L[ℝ] H) (A : H →L[ℝ] Alt H j) :
    plug P (alt H j A) = alt H j ((plug P).comp (A.comp P)) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [plug_apply]
  change ContinuousAlternatingMap.alternatizeUncurryFin A _ =
    ContinuousAlternatingMap.alternatizeUncurryFin _ _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

lemma alt_congr (P : H →L[ℝ] H) {A B : H →L[ℝ] Alt H j}
    (h : ∀ u, plug P (A (P u)) = plug P (B (P u))) :
    plug P (alt H j A) = plug P (alt H j B) := by
  rw [plug_alt,plug_alt]
  exact congrArg (alt H j) (ContinuousLinearMap.ext h)

lemma alt_zero (P : H →L[ℝ] H) {A : H →L[ℝ] Alt H j}
    (h : ∀ u, plug P (A (P u)) = 0) :
    plug P (alt H j A) = 0 := by
  rw [plug_alt,show (plug P).comp (A.comp P) = 0 from ContinuousLinearMap.ext h,map_zero]

lemma ins_zero (P : H →L[ℝ] H) {a : Alt H (j+1)} (t : plug P a = a)
    (u : H) (z : P u = 0) : ins u a = 0 := by
  calc
    _ = ins u (plug P a) := congrArg _ t.symm
    _ = 0 := by rw [ins_plug,z,show ins (0:H) a = 0 from map_zero (cur H j a),map_zero]
end

section
open Diverge

section

def flux (α : AmbientForm H j) (η : AmbientForm H (j+1)) (x : H) : H :=
  ∑ i, pair (α x) (ins (vec H i) (η x)) • vec H i

lemma flux_eq (α : AmbientForm H j) (η : AmbientForm H (j+1)) (x u : H) :
    inner ℝ u (flux α η x) = pair (α x) (ins u (η x)) := by
  have l : IsLinearMap ℝ (fun v => pair (α x) (ins v (η x))) := by
    constructor <;> intros <;>
      simp only [pair,ins,map_add,map_smul,add_apply,smul_apply,inner_add_right,
        real_inner_smul_right,smul_eq_mul]
  refine Eq.trans ?_ (expand l u).symm
  rw [flux,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right,real_inner_comm,smul_eq_mul,mul_comm]

lemma flux_smooth (a : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (flux α η) := by
  apply ContDiff.sum
  intro i _
  exact ((encode.contDiff.comp a).inner ℝ
    (encode.contDiff.comp ((ins (vec H i)).contDiff.comp b))).smul contDiff_const

lemma ins_eq (A : Alt H (j+1)) (m : x ∈ X) (t : plug (M.p x) A = A) (u : H) :
    ins (M.p x u) A = ins u A := by
  calc
    _ = ins (M.p x u) (plug (M.p x) A) := congrArg _ t.symm
    _ = ins u (plug (M.p x) A) := by rw [ins_plug,ins_plug,M.idem m]
    _ = _ := by rw [t]

lemma flux_tangent (t : Tangent M η) : Tan M (flux α η) := by
  intro x m
  apply ext_inner_left ℝ
  intro v
  rw [← M.symm m,flux_eq,flux_eq,ins_eq (M:=M) (η x) m (t x m)]

lemma flux_diff (a : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ η) (x u v : H) :
    inner ℝ u (fderiv ℝ (flux α η) x v) =
      pair (α x) (ins u (fderiv ℝ η x v)) + pair (fderiv ℝ α x v) (ins u (η x)) := by
  have d := (flux_smooth a b).differentiable (by simp) x
  have e : (fun z => inner ℝ u (flux α η z)) =
      (fun z => inner ℝ (encode (α z)) (encode (ins u (η z)))) :=
    funext (fun z => flux_eq α η z u)
  have l := encode.hasFDerivAt.comp x (a.differentiable (by simp) x).hasFDerivAt
  have r := encode.hasFDerivAt.comp x ((ins u).hasFDerivAt.comp x
    (b.differentiable (by simp) x).hasFDerivAt)
  have h := congrArg (fun f => fderiv ℝ f x v) e
  rw [fderiv_inner_apply ℝ (differentiableAt_const _) d,(hasFDerivAt_const (𝕜:=ℝ) u x).fderiv] at h
  simp at h
  rw [h]
  exact congrArg (fun A : H →L[ℝ] ℝ => A v) (l.inner ℝ r).fderiv
end

section

namespace Parallel
variable (K : Parallel M)

def twist (α : AmbientForm H j) : AmbientForm H (j+1) :=
  fun x => alt H j ((fderiv ℝ α x).comp (K.J x))

def co (η : AmbientForm H (j+1)) : AmbientForm H j :=
  fun x => ∑ i, ins (vec H i) (fderiv ℝ η x (K.J x (vec H i)))

lemma cd_twist (a : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (K.twist α) :=
  by
    have s : ContDiff ℝ ∞ (alt H j) := ContinuousLinearMap.contDiff _
    exact s.comp ((a.fderiv_right (m:=∞) (by simp)).clm_comp K.cd)

lemma green (a : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ η) (t : Tangent M η) (m : x ∈ X) :
    ((j : ℝ)+1) * div M (fun y => K.J y (flux α η y)) x =
      ((j : ℝ)+1) * pair (α x) (K.co η x) + pair (K.twist α x) (η x) := by
  rw [K.div_J (flux_smooth a b) (flux_tangent t) m,tr_inner,co,pair_sum,twist,pair_alt]
  simp only [vec,ContinuousLinearMap.comp_apply,flux_diff a b,Finset.sum_add_distrib,mul_add]
end Parallel
end
end

section

def derivation (J : H →L[ℝ] H) (a : Alt H (j+1)) : Alt H (j+1) :=
  alt H j ((cur H j a).comp J)

def insertD (J : H →L[ℝ] H) (A : H →L[ℝ] Alt H (j+1)) :
    H →L[ℝ] H →L[ℝ] Alt H j :=
  ((ContinuousLinearMap.compL ℝ H H (Alt H j)).flip J).comp ((cur H j).comp A)

lemma derivation_alt (J : H →L[ℝ] H) (A : H →L[ℝ] Alt H (j+1)) :
    derivation J (alt H (j+1) A) =
      alt H (j+1) (A.comp J) + alt H (j+1) ((alt H j).comp (insertD J A)) := by
  have h : (cur H (j+1) (alt H (j+1) A)).comp J =
      A.comp J - (alt H j).comp (insertD J A).flip := by
    apply ContinuousLinearMap.ext
    intro u
    exact ins_alt A (J u)
  rw [derivation,h,map_sub (alt H (j+1)) (A.comp J) ((alt H j).comp (insertD J A).flip),Wedge.swap (insertD J A).flip,sub_neg_eq_add]
  rfl

lemma derivation_zero (K : Parallel M) (m : x ∈ X) (a : Alt H (j+1))
    (z : plug (M.p x) a = 0) : plug (M.p x) (derivation (K.J x) a) = 0 := by
  apply alt_zero
  intro u
  change plug (M.p x) (ins (K.J x (M.p x u)) a) = 0
  rw [K.out m]
  have h := congrArg (ins (j:=j) (K.J x u)) z
  rwa [ins_plug,K.into m,map_zero] at h

lemma diff_clm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : F →L[ℝ] G) {f : H → F} (s : ContDiff ℝ ∞ f) (x : H) :
    fderiv ℝ (fun y => P (f y)) x = P.comp (fderiv ℝ f x) :=
  (P.hasFDerivAt.comp x (s.differentiable (by simp) x).hasFDerivAt).fderiv

lemma cd_clm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : F →L[ℝ] G) {f : H → F} (s : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => P (f y)) := P.contDiff.comp s
end

section

def lower (A : H →L[ℝ] H) : Alt H (j+2) →L[ℝ] Alt H j :=
  ∑ i, (ins (A (vec H i))).comp (ins (vec H i))

lemma lower_apply (A : H →L[ℝ] H) (b : Alt H (j+2)) :
    lower A b = ∑ i, ins (A (vec H i)) (ins (vec H i) b) := by
  rw [lower,sum_apply]
  rfl

lemma move_lower (A B : H →L[ℝ] H)
    (s : ∀ x y, inner ℝ (A x) y = inner ℝ x (B y))
    (C : H →L[ℝ] H) (b : Alt H (j+2)) :
    ∑ i, ins (C (vec H i)) (ins (A (vec H i)) b) = lower (C.comp B) b := by
  rw [lower_apply]
  apply move A B s (fun u v => ins (C v) (ins u b))
  · intro v
    constructor <;> intros <;> simp only [ins,map_add,map_smul,add_apply,smul_apply]
  · intro u
    constructor <;> intros <;> simp only [ins,map_add,map_smul,add_apply,smul_apply]

lemma lower_zero (K : Parallel M) (m : x ∈ X) (b : Alt H (j+2))
    (z : plug (M.p x) b = 0) : plug (M.p x) (lower (K.J x) b) = 0 := by
  have g := move_lower _ _ (M.symm m) (K.J x) b
  rw [show (K.J x).comp (M.p x) = K.J x from ContinuousLinearMap.ext (K.out m)] at g
  rw [← g,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have h := congrArg (fun c => ins (K.J x (vec H i)) (ins (j:=j+1) (vec H i) c)) z
  rw [ins_plug,ins_plug,K.into m,map_zero,map_zero] at h
  exact h

lemma lower_flat (K : Parallel M) (m : x ∈ X) (b : Alt H (j+2))
    (t : plug (M.p x) b = b) (u : H) :
    lower (fderiv ℝ K.J x (M.p x u)) b = 0 := by
  let C := fderiv ℝ K.J x (M.p x u)
  have g := move_lower _ _ (M.symm m) C b
  simp_rw [ins_eq (M:=M) b m t] at g
  rw [← lower_apply] at g
  change lower C b = 0
  rw [g,lower_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h : plug (M.p x) (ins (vec H i) b) = ins (vec H i) b := by
    have r := congrArg (ins (j:=j+1) (vec H i)) t
    rwa [ins_plug,ins_eq (M:=M) b m t] at r
  exact ins_zero (M.p x) h _ (K.flat m u (vec H i))
end

section

lemma ins_alt_twice (A : H →L[ℝ] Alt H (j+2)) (u v : H) :
    ins v (ins u (alt H (j+2) A)) =
      (ins v (A u) - ins u (A v)) + alt H j (((ins v).comp (ins u)).comp A) := by
  rw [ins_alt,map_sub,ins_alt,ContinuousLinearMap.comp_apply,sub_sub_eq_add_sub]
  rw [sub_add_eq_add_sub]
  rfl

lemma move_co (K : Parallel M) (m : x ∈ X) (A : H →L[ℝ] Alt H (j+1)) :
    (∑ i, ins (K.J x (vec H i)) (A (vec H i))) =
      -∑ i, ins (vec H i) (A (K.J x (vec H i))) := by
  have g : (∑ i, ins (K.J x (vec H i)) (A (vec H i))) =
      ∑ i, ins (vec H i) (A ((-K.J x) (vec H i))) := by
    apply move _ _ (K.adj m) (fun u v => ins u (A v))
    · intro v
      constructor <;> intros <;> simp only [ins,map_add,map_smul,add_apply,smul_apply]
    · intro u
      constructor <;> intros <;> simp only [ins,map_add,map_smul]
  rw [g]
  simp only [neg_apply,map_neg,Finset.sum_neg_distrib]

lemma lower_alt (K : Parallel M) (m : x ∈ X) (A : H →L[ℝ] Alt H (j+2)) :
    lower (K.J x) (alt H (j+2) A) =
      (-∑ i, ins (vec H i) (A (K.J x (vec H i)))) -
      (∑ i, ins (vec H i) (A (K.J x (vec H i)))) +
      alt H j ((lower (K.J x)).comp A) := by
  rw [lower_apply]
  simp_rw [ins_alt_twice]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,move_co K m A]
  congr 1
  rw [← map_sum (alt H j)]
  apply congrArg (alt H j)
  apply ContinuousLinearMap.ext
  intro v
  rw [sum_apply,ContinuousLinearMap.comp_apply _ A,lower_apply]
  rfl
end

section

def lowerL : (H →L[ℝ] H) →L[ℝ] Alt H (j+2) →L[ℝ] Alt H j :=
  LinearMap.toContinuousLinearMap {
    toFun := lower
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      intro b
      rw [add_apply,lower_apply,lower_apply,lower_apply]
      simp only [ins,add_apply,map_add,Finset.sum_add_distrib]
    map_smul' := by
      intro r A
      apply ContinuousLinearMap.ext
      intro b
      rw [smul_apply,lower_apply,lower_apply,RingHom.id_apply]
      simp only [ins,smul_apply,map_smul,Finset.smul_sum] }

namespace Parallel
variable {γ : AmbientForm H (j+2)} (K : Parallel M)

def contract (γ : AmbientForm H (j+2)) : AmbientForm H j :=
  fun y => lowerL (K.J y) (γ y)

lemma cd_contract (s : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (K.contract γ) :=
  (cd_clm (G:=Alt H (j+2) →L[ℝ] Alt H j) (lowerL (H:=H) (j:=j)) K.cd).clm_apply s

lemma d_contract (s : ContDiff ℝ ∞ γ) (t : Tangent M γ) (m : x ∈ X) :
    field M (extDeriv (K.contract γ)) x =
      plug (M.p x) (alt H j ((lower (K.J x)).comp (fderiv ℝ γ x))) := by
  have a := cd_clm (G:=Alt H (j+2) →L[ℝ] Alt H j) (lowerL (H:=H) (j:=j)) K.cd
  change plug (M.p x) (alt H j (fderiv ℝ (fun y => lowerL (K.J y) (γ y)) x)) = _
  rw [fderiv_clm_apply (a.differentiable (by simp) x) (s.differentiable (by simp) x),
    diff_clm (G:=Alt H (j+2) →L[ℝ] Alt H j) (lowerL (H:=H) (j:=j)) K.cd x]
  apply alt_congr
  intro u
  change plug (M.p x) (lower (K.J x) (fderiv ℝ γ x (M.p x u)) +
    lower (fderiv ℝ K.J x (M.p x u)) (γ x)) = _
  rw [lower_flat K m _ (t x m) u,add_zero]
  rfl

lemma contraction (s : ContDiff ℝ ∞ γ) (t : Tangent M γ) (c : Harm.Closed M γ) (m : x ∈ X) :
    field M (extDeriv (K.contract γ)) x =
      plug (M.p x) (K.co γ x) + plug (M.p x) (K.co γ x) := by
  have e := lower_zero K m (alt H (j+2) (fderiv ℝ γ x)) (c x m)
  rw [lower_alt K m,map_add,map_sub,map_neg] at e
  rw [K.d_contract s t m,co]
  exact (eq_neg_of_add_eq_zero_right e).trans (by abel)
end Parallel
end

section

namespace Parallel
variable (K : Parallel M)

def act (η : AmbientForm H (j+1)) : AmbientForm H (j+1) :=
  fun y => derivation (K.J y) (η y)

lemma cd_act (s : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (K.act η) :=
  cd_clm (alt H j) ((cd_clm (G:=H →L[ℝ] Alt H j) (cur H j) s).clm_comp K.cd)

lemma d_act (s : ContDiff ℝ ∞ η) (t : Tangent M η) (m : x ∈ X) :
    field M (extDeriv (K.act η)) x =
      plug (M.p x) (alt H (j+1) ((alt H j).comp (insertD (K.J x) (fderiv ℝ η x)))) := by
  let B := fun z => (cur H j (η z)).comp (K.J z)
  have a := cd_clm (G:=H →L[ℝ] Alt H j) (cur H j) s
  have b : ContDiff ℝ ∞ B := a.clm_comp K.cd
  change plug (M.p x) (alt H (j+1) (fderiv ℝ (fun z => alt H j (B z)) x)) = _
  rw [diff_clm (G:=Alt H (j+1)) (alt H j) b x]
  unfold B
  rw [fderiv_clm_comp (a.differentiable (by simp) x) (K.cd.differentiable (by simp) x),
    diff_clm (G:=H →L[ℝ] Alt H j) (cur H j) s x]
  apply alt_congr
  intro u
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  apply alt_congr
  intro v
  change plug (M.p x) (ins (fderiv ℝ K.J x (M.p x u) (M.p x v)) (η x) +
    ins (K.J x (M.p x v)) (fderiv ℝ η x (M.p x u))) = _
  rw [ins_zero (M.p x) (t x m) _ (K.flat m u v),zero_add]
  rfl

lemma twist_exact (s : ContDiff ℝ ∞ η) (t : Tangent M η) (c : Harm.Closed M η) :
    EqOn (field M (K.twist η)) (field M (-(extDeriv (K.act η)))) X := by
  intro x m
  have e := derivation_zero K m (alt H (j+1) (fderiv ℝ η x)) (c x m)
  rw [derivation_alt,map_add] at e
  change _ = plug (M.p x) (-(extDeriv (K.act η) x))
  rw [map_neg,← field,K.d_act s t m]
  exact eq_neg_of_add_eq_zero_left e

lemma twist_closed (s : ContDiff ℝ ∞ η) (t : Tangent M η) (c : Harm.Closed M η) :
    Harm.Closed M (field M (K.twist η)) := by
  apply Harm.Closed.congr (cd_d (K.cd_act s)).neg (cd_field M (K.cd_twist s))
  · intro x _
    change plug (M.p x) (alt H (j+2) (fderiv ℝ (-extDeriv (K.act η)) x)) = 0
    rw [fderiv_neg,map_neg (alt H (j+2))]
    change plug (M.p x) (-extDeriv (extDeriv (K.act η)) x) = 0
    rw [extDeriv_extDeriv (K.cd_act s) (by simp; decide),Pi.zero_apply,neg_zero,map_zero]
  · intro x m
    exact ((K.twist_exact s t c m).symm.trans (plug_p (M:=M) m _).symm)
end Parallel
end

section

namespace Parallel
variable {γ : AmbientForm H (j+2)} (K : Parallel M)

lemma pair_co (t : Tangent M η) (s : ContDiff ℝ ∞ γ) (g : Tangent M γ)
    (c : Harm.Closed M γ) (m : x ∈ X) :
    pair (η x) (field M (extDeriv (K.contract γ)) x) = 2 * pair (η x) (K.co γ x) := by
  have a : plug (M.p x) (η x) = η x := t x m
  rw [K.contraction s g c m,show ∀ v : Alt H (j+1), pair (η x) (v+v) =
      2 * pair (η x) v from fun v => by rw [pair,pair,map_add,inner_add_right,two_mul],
    ← pair_move _ _ (M.symm m),a]

lemma pointwise (a : ContDiff ℝ ∞ η) (t : Tangent M η)
    (s : ContDiff ℝ ∞ γ) (g : Tangent M γ) (c : Harm.Closed M γ)
    (e : field M (K.twist η) x = γ x) (m : x ∈ X) :
    ‖encode (γ x)‖ ^ 2 =
      (((j+1:ℕ) : ℝ)+1) * Diverge.div M (fun y => K.J y (flux η γ y)) x -
      ((((j+1:ℕ) : ℝ)+1)/2) * pair (η x) (field M (extDeriv (K.contract γ)) x) := by
  have n : pair (K.twist η x) (γ x) = ‖encode (γ x)‖ ^ 2 := by
    have r : plug (M.p x) (γ x) = γ x := g x m
    have h := pair_move _ _ (M.symm m) (K.twist η x) (γ x)
    rw [r,← field,e] at h
    rw [← h,pair,real_inner_self_eq_norm_sq]
  rw [K.green a s g m,n,K.pair_co t s g c m]
  ring
end Parallel
end

section
open Diverge
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

lemma restrict_int (μ : Measure X) [IsFiniteMeasure μ] [CompactSpace X]
    {f : H → ℝ} (a : Continuous f) : Integrable (fun y : X => f y.val) μ :=
  (a.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

namespace Parallel
variable {γ : AmbientForm H (j+2)} (W : Geo.Space E X) (v : Area.Volume E X) (K : Parallel W.M)

lemma energy (h : Harm.Harmonic W.M v.measure η)
    (s : ContDiff ℝ ∞ γ) (g : Tangent W.M γ) (c : Harm.Closed W.M γ)
    (e : EqOn (field W.M (K.twist η)) γ X) :
    (∫ y : X, ‖encode (γ y.val)‖ ^ 2 ∂v.measure) = 0 := by
  let := isCompact_iff_compactSpace.mp W.compact
  let := v.finite
  let Y := fun y => K.J y (flux η γ y)
  let L : H → ℝ := fun z => pair (η z) (field W.M (extDeriv (K.contract γ)) z)
  let n : ℝ := (((j+1:ℕ) : ℝ)+1)
  have u : ContDiff ℝ ∞ Y := K.cd.clm_apply (flux_smooth h.smooth s)
  have r : Continuous L :=
    (cd_clm encode h.smooth).continuous.inner
      (cd_clm encode (cd_field W.M (cd_d (K.cd_contract s)))).continuous
  have a : (∫ y : X, L y.val ∂v.measure) = 0 := h.orthogonal _ (K.cd_contract s)
  have b := divergence W v u (fun z hz => K.into hz _)
  have q := restrict_int v.measure r
  have p := restrict_int v.measure (div_cont W.M u)
  have l : (fun y : X => ‖encode (γ y.val)‖ ^ 2) =
      fun y : X => n * div W.M Y y.val - (n/2) * L y.val :=
    funext (fun y => K.pointwise h.smooth h.tangent s g c (e y.property) y.property)
  rw [l,integral_sub (p.const_mul n) (q.const_mul (n/2)),integral_const_mul,
    integral_const_mul,a,b,mul_zero,mul_zero,sub_zero]
end Parallel
end

section

def freeze (P : H →L[ℝ] H) : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
  (ContinuousLinearMap.compL ℝ H H H P).comp ((ContinuousLinearMap.compL ℝ H H H).flip P)

lemma cd_plug_map : ContDiff ℝ ∞ (plug (H:=H) (j:=j)) := by
  let : FiniteDimensional ℝ (Alt H j) :=
    FiniteDimensional.of_injective encode.toLinearMap Coeff.inject
  apply contDiff_clm_apply_iff.mpr
  intro v
  exact cd_plug contDiff_id contDiff_const

namespace Parallel
variable (K : Parallel M)

lemma frozen_ins (m : x ∈ X) (t : Tangent M α) (u : H) :
    plug (M.p x) (fderiv ℝ (fun y => plug (K.J y) (α x)) x (M.p x u)) = 0 := by
  let P := M.p x
  let f := fun A : H →L[ℝ] H => plug A (α x)
  have a : ContDiff ℝ ∞ f := cd_plug contDiff_id contDiff_const
  have b := cd_clm (freeze P) K.cd
  have g : (fun y => plug P (plug (K.J y) (α x))) =
      f ∘ (fun y => freeze P (K.J y)) := by
    funext y
    have e := t x m
    change plug P (α x) = α x at e
    calc
      _ = plug P (plug (K.J y) (plug P (α x))) := by rw [e]
      _ = _ := rfl
  have r := congrArg (fun q => fderiv ℝ q x (P u)) g
  rw [diff_clm (plug P) (cd_plug K.cd contDiff_const) x,
    fderiv_comp x (a.differentiable (by simp) _) (b.differentiable (by simp) x),
    diff_clm (freeze P) K.cd x] at r
  have l : freeze P (fderiv ℝ K.J x (P u)) = 0 := ContinuousLinearMap.ext (K.flat m u)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,l,map_zero] at r
  exact r
end Parallel
end

section

namespace Parallel
variable (K : Parallel M)

def spin (α : AmbientForm H j) : AmbientForm H j :=
  fun y => plug (K.J y) (α y)

lemma cd_spin (s : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (K.spin α) := cd_plug K.cd s

lemma diff_spin (s : ContDiff ℝ ∞ α) (t : Tangent M α) (m : x ∈ X) (u : H) :
    plug (M.p x) (fderiv ℝ (K.spin α) x (M.p x u)) =
      plug (K.J x) (fderiv ℝ α x (M.p x u)) := by
  have a : ContDiff ℝ ∞ (fun y => plug (j:=j) (K.J y)) := cd_plug_map.comp K.cd
  have d := a.differentiable (by simp) x
  have l := K.frozen_ins m t u
  rw [fderiv_clm_apply d (differentiableAt_const _),(hasFDerivAt_const (𝕜:=ℝ) (α x) x).fderiv,
    add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add] at l
  unfold spin
  rw [fderiv_clm_apply d (s.differentiable (by simp) x),add_apply,map_add,l,add_zero,
    ContinuousLinearMap.comp_apply,plug_comp,show (K.J x).comp (M.p x) = K.J x from
      ContinuousLinearMap.ext (K.out m)]

lemma d_spin (s : ContDiff ℝ ∞ α) (t : Tangent M α) (m : x ∈ X) :
    field M (extDeriv (K.spin α)) x = -plug (K.J x) (field M (K.twist α) x) := by
  have p : (M.p x).comp (K.J x) = K.J x := ContinuousLinearMap.ext (K.into m)
  change plug (M.p x) (alt H j (fderiv ℝ (K.spin α) x)) =
    -plug (K.J x) (plug (M.p x) (alt H j ((fderiv ℝ α x).comp (K.J x))))
  rw [plug_comp,p,plug_alt,plug_alt,← map_neg (alt H j)]
  apply congrArg (alt H j)
  apply ContinuousLinearMap.ext
  intro u
  change plug (M.p x) (fderiv ℝ (K.spin α) x (M.p x u)) =
    -plug (K.J x) (fderiv ℝ α x (K.J x (K.J x u)))
  rw [K.diff_spin s t m,K.sq m,map_neg,map_neg,neg_neg]
end Parallel
end

section
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

lemma vanishing (W : Geo.Space E X) (v : Area.Volume E X)
    (p : v.measure.IsOpenPosMeasure) (s : ContDiff ℝ ∞ α)
    (h : (∫ y : X, ‖encode (α y.val)‖ ^ 2 ∂v.measure) = 0) :
    EqOn α 0 X := by
  let := isCompact_iff_compactSpace.mp W.compact
  let := v.finite
  let f := fun z => ‖encode (α z)‖ ^ 2
  have a : Continuous f := (cd_clm encode s).continuous.norm.pow 2
  have b := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (restrict_int v.measure a)).mp h
  have e : (fun y : X => f y.val) = 0 :=
    ((a.comp continuous_subtype_val).ae_eq_iff_eq (μ:=v.measure) continuous_zero).mp b
  intro z m
  have l : ‖encode (α z)‖ ^ 2 = 0 := congrFun e ⟨z,m⟩
  have r : encode (α z) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp l)
  apply Coeff.inject
  rw [Pi.zero_apply,map_zero,r]

namespace Parallel
variable (W : Geo.Space E X) (v : Area.Volume E X) (K : Parallel W.M)

lemma spin_harmonic (p : v.measure.IsOpenPosMeasure) (h : Harm.Harmonic W.M v.measure η) :
    Harm.Closed W.M (K.spin η) := by
  have s := cd_field W.M (K.cd_twist h.smooth)
  have b := K.energy W v h s (field_tangent W.M _) (K.twist_closed h.smooth h.tangent h.closed)
    (eqOn_refl _ _)
  have r := vanishing W v p s b
  intro z m
  rw [K.d_spin h.smooth h.tangent m,r m,Pi.zero_apply,map_zero,neg_zero]
end Parallel
end

section

namespace Parallel
variable (K : Parallel M)

lemma rotate_congr (m : x ∈ X) (h : field M α x = field M β x) :
    K.spin α x = K.spin β x := by
  have p : (M.p x).comp (K.J x) = K.J x := ContinuousLinearMap.ext (K.into m)
  have r := congrArg (plug (K.J x)) h
  rw [field,field,plug_comp,plug_comp,p] at r
  exact r
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
end Parallel
end

section

lemma dp (m : x ∈ X) (u v : H) :
    M.p x (fderiv ℝ M.p x (M.p x u) (M.p x v)) = 0 := by
  have s := M.cd.differentiable (by simp) x
  have r := M.comp ((M.cd.clm_comp M.cd).differentiable (by simp) x) s m
    (Filter.Eventually.of_forall (fun z h => ContinuousLinearMap.ext (M.idem h))) u
  rw [fderiv_clm_comp s s] at r
  have b := DFunLike.congr_fun r (M.p x v)
  change M.p x (fderiv ℝ M.p x (M.p x u) (M.p x v)) +
      fderiv ℝ M.p x (M.p x u) (M.p x (M.p x v)) =
      fderiv ℝ M.p x (M.p x u) (M.p x v) at b
  rw [M.idem m] at b
  exact add_right_cancel (b.trans (zero_add _).symm)

structure Ambient (M : Geo.Projector X) where
  J : H →L[ℝ] H →L[ℝ] H
  skew : ∀ {x}, x ∈ X → ∀ u v, inner ℝ (J x u) v = -inner ℝ u (J x v)
  stable : ∀ {x}, x ∈ X → ∀ u, M.p x (J x (M.p x u)) = J x (M.p x u)
  square : ∀ {x}, x ∈ X → ∀ u, J x (J x (M.p x u)) = -M.p x u
  normal : ∀ {x}, x ∈ X → ∀ u v, J x (J (M.p x u) (M.p x v)) = 0

namespace Ambient
variable (B : Ambient M)

lemma commute (m : x ∈ X) (u : H) : M.p x (B.J x u) = B.J x (M.p x u) := by
  apply ext_inner_left ℝ
  intro v
  rw [← M.symm m,← neg_inj,← B.skew m,← B.skew m,← M.symm m]
  have t : inner ℝ (B.J x (M.p x v)) u = inner ℝ (M.p x (B.J x v)) u := by
    rw [← B.stable m v,M.symm m,M.symm m,B.skew m,B.skew m,M.symm m,B.stable m]
  exact t

lemma perp (m : x ∈ X) (u v : H) :
    M.p x (B.J (M.p x u) (M.p x v)) = 0 := by
  have t := B.square m (B.J (M.p x u) (M.p x v))
  rw [← B.commute m,B.normal m,map_zero,map_zero,eq_comm,neg_eq_zero] at t
  exact t
end Ambient

namespace Ambient
variable (B : Ambient M)

def parallel : Parallel M where
  J := fun x => (B.J x).comp (M.p x)
  cd := B.J.contDiff.clm_comp M.cd
  skew := by
    intro x m u v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,B.skew m,M.symm m,B.commute m]
  sq := by
    intro x m v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,B.stable m,B.square m]
  into := fun m u => B.stable m u
  flat := by
    intro x m u v
    rw [fderiv_clm_comp B.J.differentiableAt (M.cd.differentiable (by simp) x),
      B.J.hasFDerivAt.fderiv]
    change M.p x (B.J x (fderiv ℝ M.p x (M.p x u) (M.p x v)) +
      B.J (M.p x u) (M.p x (M.p x v))) = 0
    rw [M.idem m,map_add,B.commute m,dp m,map_zero,B.perp m,add_zero]
end Ambient
end
end Route04.Ka
end

noncomputable section

namespace Route04.Dc
open OMA.S_wp_hodge_conjecture Set Function Prism Weighted Sweep Wedge
open scoped Classical ContDiff BigOperators Topology ComplexConjugate
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n d p : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → HChartSpace (n+1)} {u : HChartSpace d}
    {α β γ : AmbientForm (HSpace n) j} {η : AmbientForm (HSpace n) (j+1)}

section

abbrev Vec (n : ℕ) := HChartSpace (n+1)

def prodM (x y : HSpace n) (ij : Fin (n+1) × Fin (n+1)) : ℂ :=
  ∑ b, x (ij.1,b) * y (b,ij.2)

def appM (x : HSpace n) (z : Vec n) (i : Fin (n+1)) : ℂ :=
  ∑ b, x (i,b) * z b

lemma app_self {z : Vec n} (nz : z ≠ 0) (i) : appM (projPt z) z i = z i := by
  unfold appM projPt
  simp only
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
  conv_rhs => rw [← mul_div_cancel_right₀ (z i) (normSum_ne_zero' nz)]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma right_column (X : HSpace n) (z : Vec n) (i j) :
    prodM X (projPt z) (i,j) =
      appM X z i * star (z j) / (∑ b, z b * star (z b)) := by
  unfold prodM projPt appM
  simp only
  simp_rw [← mul_div_assoc,← Finset.sum_div]
  rw [Finset.sum_mul]
  exact congrArg (fun v => v / _) (Finset.sum_congr rfl (fun _ _ => by ring))

lemma square {z : Vec n} (nz : z ≠ 0) (i j) :
    prodM (projPt z) (projPt z) (i,j) = projPt z (i,j) := by
  rw [right_column,app_self nz]
  rfl

lemma hermitian (z : Vec n) (i j) : star (projPt z (j,i)) = projPt z (i,j) := by
  simp only [projPt,star_div₀,star_mul,star_star,star_sum]

lemma dot {ι : Type} [Fintype ι] {l r : ι → E → ℂ} {a b : ι → E →L[ℝ] ℂ}
    {x : E} {f : E → ℂ} {p : E →L[ℝ] ℂ}
    (h : ∀ i, HasFDerivAt (l i) (a i) x) (k : ∀ i, HasFDerivAt (r i) (b i) x)
    (m : HasFDerivAt f p x)
    (e : (fun y => ∑ i, l i y * r i y) =ᶠ[𝓝 x] f) (v : E) :
    (∑ i, a i v * r i x) + (∑ i, l i x * b i v) = p v := by
  have w := HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (h i).fun_mul (k i))
  have r := DFunLike.congr_fun ((w.congr_of_eventuallyEq e.symm).unique m) v
  rw [sum_apply] at r
  simp only [add_apply,smul_apply,smul_eq_mul,
    Finset.sum_add_distrib] at r
  rw [← r,add_comm]
  apply congrArg (_ + ·)
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end

section
open Complex

section

lemma eval_at {ι : Type} [Fintype ι] {x : E}
    {f : E → ι → ℂ} {A : E →L[ℝ] (ι → ℂ)} (h : HasFDerivAt f A x) (i : ι) :
    HasFDerivAt (fun y => f y i) ((ContinuousLinearMap.proj i).comp A) x :=
  (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp x h

lemma d_self {P : E → HSpace n} {x : E} (h : DifferentiableAt ℝ P x)
    (e : ∀ᶠ y in 𝓝 x, ∀ i j, prodM (P y) (P y) (i,j) = P y (i,j)) (v : E) (i j) :
    prodM (fderiv ℝ P x v) (P x) (i,j) + prodM (P x) (fderiv ℝ P x v) (i,j) =
      fderiv ℝ P x v (i,j) := by
  exact dot (fun a => eval_at h.hasFDerivAt (i,a)) (fun a => eval_at h.hasFDerivAt (a,j))
    (eval_at h.hasFDerivAt (i,j)) (e.mono (fun _ r => r _ _)) v

lemma d_app {P : HChartSpace d → HSpace n} (h : DifferentiableAt ℝ P u)
    (t : DifferentiableAt ℂ g u)
    (e : ∀ᶠ y in 𝓝 u, ∀ i, appM (P y) (g y) i = g y i)
    (v : HChartSpace d) (i) :
    appM (fderiv ℝ P u v) (g u) i + appM (P u) (fderiv ℂ g u v) i =
      (fderiv ℂ g u v) i := by
  have a := t.hasFDerivAt.restrictScalars ℝ
  exact dot (fun b => eval_at h.hasFDerivAt (i,b)) (fun b => eval_at a b)
    (eval_at a i) (e.mono (fun _ r => r _)) v

lemma d_I {P : HChartSpace d → HSpace n} (h : DifferentiableAt ℝ P u)
    (t : DifferentiableAt ℂ g u)
    (e : ∀ᶠ y in 𝓝 u, ∀ i, appM (P y) (g y) i = g y i)
    (v : HChartSpace d) (i j) :
    prodM (fderiv ℝ P u (I • v)) (projPt (g u)) (i,j) =
      I * prodM (fderiv ℝ P u v) (projPt (g u)) (i,j) := by
  have a := d_app h t e v i
  have b := d_app h t e (I • v) i
  have q (z : Vec n) : appM (P u) (I • z) i = I * appM (P u) z i := by
    simp only [appM,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [map_smul (fderiv ℂ g u),q,Pi.smul_apply,smul_eq_mul] at b
  rw [right_column,right_column,eq_sub_of_add_eq b,eq_sub_of_add_eq a]
  ring
end

section

lemma d_hermitian {P : E → HSpace n} {x : E} (h : DifferentiableAt ℝ P x)
    (e : ∀ y i j, star (P y (j,i)) = P y (i,j)) (v : E) (i j) :
    star (fderiv ℝ P x v (j,i)) = fderiv ℝ P x v (i,j) := by
  have d := conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (eval_at h.hasFDerivAt (j,i))
  have t := d.congr_of_eventuallyEq
    (show (fun y => P y (i,j)) =ᶠ[𝓝 x] _ from Filter.Eventually.of_forall (fun y => (e y i j).symm))
  exact DFunLike.congr_fun (t.unique (eval_at h.hasFDerivAt (i,j))) v

lemma mirror {P : E → HSpace n} {x : E} (h : DifferentiableAt ℝ P x)
    (e : ∀ y i j, star (P y (j,i)) = P y (i,j)) (v : E) (i j) :
    star (prodM (fderiv ℝ P x v) (P x) (j,i)) = prodM (P x) (fderiv ℝ P x v) (i,j) := by
  simp only [prodM,star_sum,star_mul,e,d_hermitian h e]

def comm (x v : HSpace n) : HSpace n := fun i =>
  I * (prodM v x i - prodM x v i)

theorem comm_chart (h : HolLiftInto X U g) (a : u ∈ U) (v : HChartSpace d) :
    comm (projPt (g u)) (fderiv ℝ (fun y => projPt (g y)) u v) =
      fderiv ℝ (fun y => projPt (g y)) u (I • v) := by
  let P := fun y => projPt (g y)
  have t := h.2.1.differentiableAt (h.1.mem_nhds a)
  have p : DifferentiableAt ℝ P u :=
    ((GeometricExtension.contDiffAt_projPt (h.2.2 _ a).1 1).differentiableAt one_ne_zero).comp u
      (t.restrictScalars ℝ)
  have s : ∀ᶠ y in 𝓝 u, ∀ i j, prodM (P y) (P y) (i,j) = P y (i,j) :=
    Filter.eventually_of_mem (h.1.mem_nhds a) fun y hy => square (h.2.2 _ hy).1
  have b : ∀ᶠ y in 𝓝 u, ∀ i, appM (P y) (g y) i = g y i :=
    Filter.eventually_of_mem (h.1.mem_nhds a) fun y hy => app_self (h.2.2 _ hy).1
  have r := d_I p t b v
  have y := mirror p (fun y => hermitian (g y))
  funext ⟨i,j⟩
  change I * (prodM (fderiv ℝ P u v) (P u) (i,j) - prodM (P u) (fderiv ℝ P u v) (i,j)) =
    fderiv ℝ P u (I • v) (i,j)
  change ∀ i j, prodM (fderiv ℝ P u (I • v)) (P u) (i,j) =
    I * prodM (fderiv ℝ P u v) (P u) (i,j) at r
  rw [← d_self p s (I • v) i j,← y (I • v) i j,r,r,star_mul,y,star_def,conj_I]
  ring
end

section

def J (x : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  LinearMap.toContinuousLinearMap {
    toFun := comm x
    map_add' := by
      intro a b
      funext i
      simp only [comm,prodM,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro t a
      funext i
      simp only [comm,prodM,Pi.smul_apply,real_smul,RingHom.id_apply]
      have c (x y : ℂ) : x * ((t:ℂ) * y) = t * (x*y) := mul_left_comm _ _ _
      simp_rw [c,mul_assoc (t:ℂ),← Finset.mul_sum]
      ring }
end
end

section

abbrev project (g : HChartSpace d → Vec n) := fun y => projPt (g y)

lemma project_smooth (h : HolLiftInto X U g) (a : u ∈ U) :
    ContDiffAt ℝ ∞ (project g) u :=
  (VerifiedStokes.W863HolomorphicCharts.projected h).contDiffAt (h.1.mem_nhds a)
end
end Route04.Dc
end

noncomputable section

namespace Route04.Cap
open OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863WordSubdivision hiding boundary
open Weighted Set Function
open scoped Classical BigOperators Topology
variable {D E F : Type} {j k p δ : ℕ} {s t r ε : ℝ}
open Prism
variable [NormedAddCommGroup E] {n : ℕ}

abbrev Rows (E : Type) [TopologicalSpace E] (n : ℕ) := Chain n E →ₗ[ℚ] ℂ

abbrev RatRows (E : Type) [TopologicalSpace E] (n : ℕ) := Chain n E →ₗ[ℚ] ℚ

def Kills {F : Type} [AddCommGroup F] [Module ℚ F]
    (X : Set E) (f : Chain n E →ₗ[ℚ] F) :=
  ∀ c, ChainIn X c → f (boundary n c) = 0

def cx (f : RatRows E p) : Rows E p := (Algebra.linearMap ℚ ℂ).comp f

lemma Kills.fills {F : Type} [AddCommGroup F] [Module ℚ F] {X : Set E}
    {f : Chain p E →ₗ[ℚ] F} (h : Kills X f)
    {a : Chain p E} (ha : Fills X a) : f a = 0 := by
  obtain ⟨b,hb,rfl⟩ := ha
  exact h _ hb
end Route04.Cap
end

noncomputable section

namespace Route04.Cap
open OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863WordSubdivision hiding boundary
open Weighted Set Function
open scoped Classical BigOperators Topology
variable {D E F : Type} {j k p δ : ℕ} {s t r ε : ℝ}
open Prism
variable [NormedAddCommGroup E] {n : ℕ} {X : Set E}
    {B : Type} [AddCommGroup B] [Module ℚ B]

lemma Kills.cx {q : RatRows E j} (h : Kills X q) : Kills X (Cap.cx q) := by
  intro b hb
  rw [Cap.cx,LinearMap.comp_apply,h _ hb,map_zero]

lemma Kills.eq {f : Chain j E →ₗ[ℚ] B} (h : Kills X f) {x y : Chain j E}
    (k : Fills X (x-y)) : f x = f y := by
  have a := h.fills k
  rwa [map_sub,sub_eq_zero] at a
variable [NormedSpace ℝ E]
end Route04.Cap
end

noncomputable section

namespace Route04.Ka
open Set Function Filter MeasureTheory Coeff OMA.S_wp_hodge_conjecture Sweep
open Wedge hiding Alt
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {M : Geo.Projector X} {x : H} {j k : ℕ}
    {α β : AmbientForm H j} {η θ : AmbientForm H (j+1)}

section
open Geo Complex
open scoped ComplexConjugate
variable {n d : ℕ} {Y : Set (HSpace n)} {V : Set (HChartSpace d)}
    {g : HChartSpace d → HChartSpace (n+1)} {y : HChartSpace d}
    {N : Projector (Geo.copy Y)} {z : Geo.Mat n}

section

def transport (z : Geo.Mat n) : Geo.Mat n →L[ℝ] Geo.Mat n :=
  (embed n).toContinuousLinearMap.comp
    ((Dc.J ((embed n).symm z)).comp (embed n).symm.toContinuousLinearMap)

lemma exchange (z v : Geo.Mat n) : transport z v = -transport v z := by
  change embed n (Dc.comm ((embed n).symm z) ((embed n).symm v)) =
    -(embed n (Dc.comm ((embed n).symm v) ((embed n).symm z)))
  rw [← map_neg]
  apply congrArg (embed n)
  funext i
  rw [Pi.neg_apply,Dc.comm,Dc.comm,← mul_neg,neg_sub]

def turn (n : ℕ) : Geo.Mat n →L[ℝ] Geo.Mat n →L[ℝ] Geo.Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := transport
    map_add' := by
      intro z y
      apply ContinuousLinearMap.ext
      intro v
      rw [exchange,map_add,neg_add,add_apply,← exchange,← exchange]
    map_smul' := by
      intro c z
      apply ContinuousLinearMap.ext
      intro v
      rw [exchange,map_smul,← smul_neg,smul_apply,RingHom.id_apply,← exchange] }

lemma turn_apply (z v : Geo.Mat n) :
    turn n z v = embed n (Dc.comm ((embed n).symm z) ((embed n).symm v)) := rfl

lemma turn_emb (x u : HSpace n) :
    turn n (embed n x) (embed n u) = embed n (Dc.comm x u) := by
  rw [turn_apply,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

lemma copy_symm (m : z ∈ Geo.copy Y) : (embed n).symm z ∈ Y := by
  rcases m with ⟨x,hx,rfl⟩
  rwa [ContinuousLinearEquiv.symm_apply_apply]

lemma copy_emb {x : HSpace n} (h : x ∈ Y) : embed n x ∈ Geo.copy Y := mem_image_of_mem _ h
end

section

abbrev Square (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ

def mat (x : HSpace n) : Square n := Matrix.of (fun i j => x (i,j))

lemma zero_mat {x : HSpace n} (e : mat x = 0) : x = 0 := by
  funext ⟨i,j⟩
  exact congrArg (fun A : Square n => A i j) e

lemma mat_comm (x u : HSpace n) :
    mat (Dc.comm x u) = I • (mat u * mat x - mat x * mat u) := by
  ext i j
  rfl

lemma prod_comm {Q A B : Square n} (a : A*Q+Q*A=A) (b : B*Q+Q*B=B) :
    Q*(A*B) = A*B*Q := by
  rw [← mul_assoc,eq_sub_of_add_eq' a,sub_mul,mul_assoc A Q,eq_sub_of_add_eq' b,
    _root_.mul_sub,sub_sub_cancel,mul_assoc]

lemma zero_comm {x u v : HSpace n} (a : mat u*mat x + mat x*mat u = mat u)
    (b : mat v*mat x + mat x*mat v = mat v) : Dc.comm x (Dc.comm u v) = 0 := by
  apply zero_mat
  rw [mat_comm,mat_comm,smul_mul_assoc,mul_smul_comm,_root_.mul_sub,sub_mul,prod_comm b a,
    prod_comm a b,sub_self,smul_zero]

lemma tangent_mat (h : HolLiftInto Y V g) (a : y ∈ V) (u : HChartSpace d) :
    let Q := mat (projPt (g y))
    let A := mat (fderiv ℝ (fun t => projPt (g t)) y u)
    A*Q + Q*A = A := by
  let P := fun t => projPt (g t)
  have p : DifferentiableAt ℝ P y := (Dc.project_smooth h a).differentiableAt (by simp)
  have r : ∀ᶠ t in 𝓝 y, ∀ i j, Dc.prodM (P t) (P t) (i,j) = P t (i,j) :=
    (h.1.eventually_mem a).mono (fun _ hV => Dc.square (h.2.2 _ hV).1)
  exact Matrix.ext (Dc.d_self p r u)
end

section

lemma real_trace (u v : HSpace n) :
    inner ℝ (embed n u) (embed n v) = ((mat u).conjTranspose * mat v).trace.re := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Matrix.trace,Finset.sum_comm,re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply,re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.conjTranspose_apply,mul_comm]
  rfl

lemma skew_trace {Q : Square n} (s : Q.conjTranspose = Q) (A B : Square n) :
    ((I • (A*Q-Q*A)).conjTranspose * B).trace =
      -(A.conjTranspose * (I • (B*Q-Q*B))).trace := by
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,s,smul_mul_assoc,mul_smul_comm,
    Matrix.trace_smul,Matrix.trace_smul,sub_mul,_root_.mul_sub,Matrix.trace_sub,Matrix.trace_sub,
    ← Matrix.trace_mul_cycle A.conjTranspose B Q,← mul_assoc A.conjTranspose Q B,
    mul_assoc A.conjTranspose B Q,star_def,conj_I,neg_smul]

lemma turn_skew (s : SmoothProj n d Y) (m : z ∈ Geo.copy Y) (u v : Geo.Mat n) :
    inner ℝ (turn n z u) v = -inner ℝ u (turn n z v) := by
  rcases m with ⟨x,hx,rfl⟩
  obtain ⟨f,_,p⟩ := s.1
  obtain ⟨w,_,rfl,_⟩ := (p x).mp hx
  have r : (mat (projPt w)).conjTranspose = mat (projPt w) := Matrix.ext (Dc.hermitian w)
  obtain ⟨a,rfl⟩ := (embed n).surjective u
  obtain ⟨b,rfl⟩ := (embed n).surjective v
  rw [turn_emb,turn_emb,real_trace,real_trace,mat_comm,mat_comm,skew_trace r,neg_re]
end

section

lemma projected (N : Projector (Geo.copy Y)) (h : HolLiftInto Y V g)
    (a : y ∈ V) (v : HChartSpace d) :
    N.p (embed n (projPt (g y))) (embed n (fderiv ℝ (Dc.project g) y v)) =
      embed n (fderiv ℝ (Dc.project g) y v) := by
  have q := ((embed n).toContinuousLinearMap.hasFDerivAt.comp y
    ((Dc.project_smooth h a).differentiableAt (by simp)).hasFDerivAt)
  have m : ∀ᶠ t in 𝓝 y, embed n (Dc.project g t) ∈ Geo.copy Y :=
    (h.1.eventually_mem a).mono (fun _ hv => copy_emb (h.2.2 _ hv).2)
  have g := N.acts q.differentiableAt m v
  rw [q.fderiv] at g
  exact g

lemma one_chart (N : Projector (Geo.copy Y)) (s : SmoothProj n d Y) (m : z ∈ Geo.copy Y) :
    ∃ (V : Set (HChartSpace d)) (g : HChartSpace d → HChartSpace (n+1)),
      HolLiftInto Y V g ∧ ∃ y ∈ V, z = embed n (projPt (g y)) ∧
        ∀ v, ∃ w : HChartSpace d, N.p z v = embed n (fderiv ℝ (Dc.project g) y w) := by
  have r := (embed n).symm.toContinuousLinearMap.hasFDerivAt.comp z
    (N.T.smooth.differentiable (by simp) z).hasFDerivAt
  obtain ⟨_,⟨V,g,h,y,a,rfl⟩,e,L,b⟩ := tangent_once s r.differentiableAt
    ((N.T.land z m).mono (fun _ h => copy_symm h))
  refine ⟨V,g,h,y,a,?_,fun v => ⟨L (N.p z v),?_⟩⟩
  · change projPt (g y) = (embed n).symm (N.T.r z) at e
    rw [e,N.T.fix z m,ContinuousLinearEquiv.apply_symm_apply]
  · rw [r.fderiv] at b
    have l := DFunLike.congr_fun b (N.p z v)
    change (embed n).symm (N.T.D z (N.p z v)) = fderiv ℝ (Dc.project g) y (L (N.p z v)) at l
    rw [N.into m] at l
    rw [← l,ContinuousLinearEquiv.apply_symm_apply]
end

section

lemma turn_chart (h : HolLiftInto Y V g) (a : y ∈ V) (w : HChartSpace d) :
    turn n (embed n (projPt (g y))) (embed n (fderiv ℝ (Dc.project g) y w)) =
      embed n (fderiv ℝ (Dc.project g) y (I • w)) := by
  rw [turn_emb]
  exact congrArg (embed n) (Dc.comm_chart h a w)

lemma turn_stable (s : SmoothProj n d Y) (N : Projector (Geo.copy Y))
    (m : z ∈ Geo.copy Y) (v : Geo.Mat n) :
    N.p z (turn n z (N.p z v)) = turn n z (N.p z v) := by
  obtain ⟨V,g,h,y,a,e,r⟩ := one_chart N s m
  obtain ⟨w,b⟩ := r v
  rw [b,e,turn_chart h a,projected N h a]

lemma turn_square (s : SmoothProj n d Y) (N : Projector (Geo.copy Y))
    (m : z ∈ Geo.copy Y) (v : Geo.Mat n) :
    turn n z (turn n z (N.p z v)) = -N.p z v := by
  obtain ⟨V,g,h,y,a,e,r⟩ := one_chart N s m
  obtain ⟨w,b⟩ := r v
  rw [b,e,turn_chart h a,turn_chart h a,smul_smul,I_mul_I,neg_one_smul,map_neg,map_neg]

lemma turn_normal (s : SmoothProj n d Y) (N : Projector (Geo.copy Y))
    (m : z ∈ Geo.copy Y) (u v : Geo.Mat n) :
    turn n z (turn n (N.p z u) (N.p z v)) = 0 := by
  obtain ⟨V,g,h,y,a,e,r⟩ := one_chart N s m
  obtain ⟨w,b⟩ := r u
  obtain ⟨t,l⟩ := r v
  rw [b,l,e,turn_emb,turn_emb,
    zero_comm (tangent_mat h a w) (tangent_mat h a t),map_zero]

def complexStructure (s : SmoothProj n d Y) (N : Projector (Geo.copy Y)) : Ambient N where
  J := turn n
  skew := turn_skew s
  stable := turn_stable s N
  square := turn_square s N
  normal := turn_normal s N
end
end
end Route04.Ka
end

noncomputable section

namespace Route04.Area
open Set Function Filter MeasureTheory
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H}
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

theorem Volume.positive (v : Volume E X) (a : ∀ x : X, ∃ P : Chart E X, x ∈ P.target) :
    v.measure.IsOpenPosMeasure := by
  constructor
  rintro S o ⟨x,hx⟩ e
  obtain ⟨P,hp⟩ := a x
  let T := S ∩ P.target
  have t : IsOpen T := o.inter P.open_target
  have u : v.measure T = 0 :=
    (measure_mono (show T ⊆ S from inter_subset_left)).trans_eq e |>.antisymm bot_le
  rw [v.patch P _ t.measurableSet inter_subset_right (subset_univ _),P.volume_apply t.measurableSet] at u
  have m : Measurable P.density := P.rho_cont.measurable.ennreal_ofReal
  have z := (setLIntegral_eq_zero_iff (P.measurable_region t.measurableSet) m).mp u
  have j : IsOpen (P.region T) := by
    rw [Chart.region,inter_comm]
    exact P.param_cont.isOpen_inter_preimage P.openU t
  have n : (P.region T).Nonempty := by
    refine ⟨P.coord x,?_,P.back hp⟩
    change P.param (P.coord x) ∈ T
    rw [P.param_coord hp]
    exact ⟨hx,hp⟩
  apply j.measure_ne_zero (μ:=volume) n
  have b : ∀ᵐ y ∂volume, y ∉ P.region T := by
    filter_upwards [z] with y h hy
    exact (ENNReal.ofReal_pos.mpr (P.rho_pos hy.2)).ne' (h hy)
  simpa using ae_iff.mp b
end Route04.Area
end

noncomputable section

namespace Route04.Kw
open Set Function Filter MeasureTheory Coeff OMA.S_wp_hodge_conjecture Sweep Ka
open Wedge hiding Alt
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {M : Geo.Projector X} {x : H} {j k p q m : ℕ}
    {α β : AmbientForm H j} {η θ : AmbientForm H (j+1)}

section

lemma lower_alt1 (K : Parallel M) (h : x ∈ X) (A : H →L[ℝ] Alt H 1) :
    Ka.lower (K.J x) (alt H 1 A) =
      (-∑ i, ins (vec H i) (A (K.J x (vec H i)))) -
      (∑ i, ins (vec H i) (A (K.J x (vec H i)))) := by
  rw [lower_apply]
  simp_rw [ins_alt,map_sub,ins_alt0,ContinuousLinearMap.comp_apply]
  rw [Finset.sum_sub_distrib,move_co K h A]
open Diverge
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
    {W : Geo.Space E X} {v : Area.Volume E X} {μ : Measure X}
    {γ : AmbientForm H (j+2)} (K : Parallel W.M)
end

section
open Diverge
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
    {W : Geo.Space E X} {v : Area.Volume E X} {μ : Measure X}
    {γ : AmbientForm H (j+2)} (K : Parallel W.M)

def Canon (M : Geo.Projector X) (μ : Measure X) : {i : ℕ} → AmbientForm H i → Prop
  | 0,a => ContDiff ℝ ∞ a ∧ Tangent M a ∧ Harm.Closed M a
  | _+1,a => Harm.Harmonic M μ a
end

section
open Prism Weighted Harm
open VerifiedStokes.SmoothReduction VerifiedStokes.W863SingularHomology

lemma pull_none (M : Geo.Projector X) (z : NoPeriods X α) :
    NoPeriods (collar M) (drag M.T.r α) := by
  intro c i t w
  let f : C(H,H) := ⟨M.T.r,M.T.smooth.continuous⟩
  exact (read_act (f:=f) M.T.smooth α t).symm.trans
    (z _ (act_in (f:=f) (maps M) i) (smooth_act (f:=f) M.T.smooth t) (act_cycle _ w))

lemma exact_tan {W : Geo.Space E X} (s : ContDiff ℝ ∞ η)
    (t : Tangent W.M η) (z : NoPeriods X η) :
    ∃ β : AmbientForm H j, ContDiff ℝ ∞ β ∧ EqOn (field W.M (extDeriv β)) η X := by
  obtain ⟨β,b,e⟩ := (pull_none W.M z).primitive isOpen_interior
    (cd_drag W.M.T.smooth s) W.compact (holds W.M)
  refine ⟨β,b,?_⟩
  intro x h
  rw [← t x h,← pull_back h W.M η]
  exact congrArg (plug (W.M.p x)) (e h)
open Diverge
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
    {W : Geo.Space E X} {v : Area.Volume E X} {μ : Measure X}
    {γ : AmbientForm H (j+2)} (K : Parallel W.M)
end
end Route04.Kw
end

noncomputable section

namespace Route04.Kg
open Set Function Filter MeasureTheory Coeff OMA.S_wp_hodge_conjecture Sweep Ka Kw
open Wedge hiding Alt
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {M : Geo.Projector X} {x : H} {j k p q m : ℕ}
    {α β : AmbientForm H j} {η θ : AmbientForm H (j+1)}
open Prism Weighted Harm
open VerifiedStokes.SmoothReduction VerifiedStokes.W863SingularHomology

section

lemma read_tan (M : Geo.Projector X) (e : EqOn (field M α) (field M β) X)
    {c : Chain j H} (i : ChainIn X c) (t : IsSmoothChain c) :
    readForm α c = readForm β c := by
  let f : C(H,H) := ⟨M.T.r,M.T.smooth.continuous⟩
  have h : act j f c = c := Cylinder.identity f M.T.fix i
  have r := DR.read_local (same_pull e) (show ChainIn (collar M) c from fun σ h y => holds M (i σ h y)) t
  exact (congrArg (readForm α) h.symm).trans <|
    (read_act (f:=f) M.T.smooth α t).trans <| r.trans <|
      (read_act (f:=f) M.T.smooth β t).symm.trans (congrArg (readForm β) h)
open Diverge
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
    {W : Geo.Space E X} {v : Area.Volume E X} {μ : Measure X}
    {γ : AmbientForm H (j+2)} (K : Parallel W.M)

theorem representative (W : Geo.Space E X) (v : Area.Volume E X) {U : Set H}
    (o : IsOpen U) (i : X ⊆ U) (s : ContDiff ℝ ∞ α) (b : ClosedOn U α) :
    ∃ β : AmbientForm H j, Canon W.M v.measure β ∧
      ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → readForm β c = readForm α c := by
  cases j with
  | zero =>
    have a := cd_field W.M s
    have h : Harm.Closed W.M α := by
      intro x m
      rw [field,b x (i m),map_zero]
    have l : EqOn (field W.M (field W.M α)) (field W.M α) X :=
      fun _ hx => field_tangent _ _ _ hx
    refine ⟨field W.M α,⟨a,field_tangent _ _,Harm.Closed.congr s a h l.symm⟩,?_⟩
    exact fun _ g t _ => read_tan W.M l g t
  | succ j =>
    obtain ⟨δ,β,a,h,e⟩ := Harm.minimize W v o i s b
    refine ⟨β,h,?_⟩
    intro c g t z
    have e' : EqOn (field W.M β) (field W.M (α-extDeriv δ)) X :=
      fun _ hx => (h.tangent _ hx).trans (e hx).symm
    rw [read_tan W.M e' g t,read_sub s (cd_d a) t,
      DR.zero_of_primitive (eqOn_refl (extDeriv δ) X) a g t z,sub_zero]
end

section
open Geo Cap PD
variable {n d r : ℕ} {Y Z : Set (HSpace n)} {N : Projector (Geo.copy Y)}
    {W : Geo.Space (Geo.Param d) (Geo.copy Y)} {v : Area.Volume (Geo.Param d) (Geo.copy Y)}
    {a b : AmbientForm (Geo.Mat n) j} {ξ : AmbientForm (HSpace n) j}
    {f g : Rows (HSpace n) j} {c : Chain j (HSpace n)} {u : RatRows (HSpace n) j}

section

def Rep (Y : Set (HSpace n)) (a : AmbientForm (Geo.Mat n) j) (f : Rows (HSpace n) j) : Prop :=
  ∀ c, ChainIn Y c → IsSmoothChain c → IsCycle c →
    readForm (drag (embed n) a) c = f c

lemma Rep.copy_zero (h : Rep Y a f) (l : ∀ c, ChainIn Y c → IsSmoothChain c →
    IsCycle c → f c = 0) : NoPeriods (Geo.copy Y) a := by
  let g : C(Geo.Mat n,HSpace n) := ⟨(embed n).symm,(embed n).symm.continuous⟩
  intro x i t w
  have b := act_in (f:=g) (show MapsTo g (Geo.copy Y) Y from fun _ z => copy_symm z) i
  have e := (h _ b (smooth_act (f:=g) (embed n).symm.contDiff t) (act_cycle _ w)).trans
    (l _ b (smooth_act (f:=g) (embed n).symm.contDiff t) (act_cycle _ w))
  rw [read_act (f:=g) (embed n).symm.contDiff _ t] at e
  change readForm (drag (embed n).symm (drag (embed n) a)) x = 0 at e
  rwa [drag_comp (embed n).symm.contDiff (embed n).contDiff,show (embed n) ∘
    (embed n).symm = id from funext (embed n).apply_symm_apply,drag_id] at e

def pack (n : ℕ) : C(HSpace n,Geo.Mat n) := ⟨embed n,(embed n).continuous⟩

lemma read_embed (c : Chain j (HSpace n)) (t : IsSmoothChain c)
    (a : AmbientForm (Geo.Mat n) j) :
    readForm (drag (embed n) a) c = readForm a (act j (pack n) c) :=
  (read_act (f:=(pack n)) (embed n).contDiff a t).symm

lemma Rep.congr (h : Rep Y a f) (e : EqOn (field N a) (field N b) (Geo.copy Y)) :
    Rep Y b f := by
  intro x i t w
  rw [← h x i t w,read_embed _ t,read_embed _ t]
  exact read_tan N e.symm (act_in (f:=(pack n))
    (fun _ m => copy_emb m) i) (smooth_act (f:=(pack n)) (embed n).contDiff t)
end

section

theorem choose (s : SmoothProj n d Y) (W : Geo.Space (Geo.Param d) (Geo.copy Y))
    (v : Area.Volume (Geo.Param d) (Geo.copy Y)) (h : Kills Y f) :
    ∃ a : AmbientForm (Geo.Mat n) j, Canon W.M v.measure a ∧ Rep Y a f := by
  obtain ⟨u⟩ := tube_exists s
  obtain ⟨U,o,i,α,t,z,l⟩ := DR.compare (q:=f) u (Tube.compact s.1) (fun y b _ => h y b)
  let T := (embed n).symm ⁻¹' U
  have oT : IsOpen T := o.preimage (embed n).symm.continuous
  have iT : Geo.copy Y ⊆ T := fun _ m => i (copy_symm m)
  have q : ClosedOn T (drag (embed n).symm α) := by
    intro x m
    rw [d_drag (embed n).symm.contDiff t]
    apply ContinuousAlternatingMap.ext
    intro w
    rw [drag_apply,z _ m]
    rfl
  obtain ⟨a,b,e⟩ := representative W v oT iT (cd_drag (embed n).symm.contDiff t) q
  refine ⟨a,b,?_⟩
  intro c ic sc zc
  have m := act_in (f:=pack n) (show MapsTo (pack n) Y (Geo.copy Y) from fun _ j => copy_emb j) ic
  rw [read_embed _ sc,e _ m (smooth_act (f:=pack n) (embed n).contDiff sc)
    (act_cycle _ zc),read_act (f:=pack n) (embed n).contDiff _ sc,l _ ic sc zc]
  change readForm (drag (embed n) (drag (embed n).symm α)) c = _
  rw [drag_comp (embed n).contDiff (embed n).symm.contDiff,show (embed n).symm ∘
    (embed n) = id from funext (embed n).symm_apply_apply,drag_id]
end

section

lemma nested {Y : Set H} (M : Geo.Projector X) (N : Geo.Projector Y) (l : X ⊆ Y)
    (h : x ∈ X) (u : H) : N.p x (M.p x u) = M.p x u := by
  have q := N.acts (M.T.smooth.differentiable (by simp) x)
    ((M.T.land x h).mono (fun _ hz => l hz)) (M.p x u)
  change N.p (M.T.r x) (M.T.D x (M.p x u)) = M.T.D x (M.p x u) at q
  rwa [M.T.fix x h,M.into h] at q

def J (s : SmoothProj n d Y) (N : Projector (Geo.copy Y)) : Parallel N :=
  (complexStructure s N).parallel

lemma Rep.restrict (l : Z ⊆ Y) (h : Rep Y a f) : Rep Z a f :=
  fun x i t z => h _ (fun σ k y => l (i σ k y)) t z
end
end
end Route04.Kg
end

section
noncomputable section
namespace Route04.Gauge03
open Set Function Filter MeasureTheory Area Geo Coeff OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    {X : Set H} {P : Chart E X} {x : H} {B : Bump P} {t : E} {A : Submodule ℝ C(X,V)}
variable {j k : ℕ} {M : Projector X}
    {α β γ : AmbientForm H j} {η θ : AmbientForm H (j+1)}
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

/-- One extra real coordinate turns a translation of an invariant
subspace into a linear, isometric-at-zero frame for the affine problem. -/
abbrev Aug (V : Type) := WithLp 2 (V × ℝ)

def first : Aug V →L[ℝ] V := WithLp.fstL 2 ℝ V ℝ
def last : Aug V →L[ℝ] ℝ := WithLp.sndL 2 ℝ V ℝ

def embed : V →L[ℝ] Aug V :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ V ℝ)

def affineOp (a : V →L[ℝ] V) (x y : V) : Aug V →L[ℝ] Aug V :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.toContinuousLinearMap.comp
    ((a.comp first + last.smulRight (y - a x)).prod last)

lemma action (a : V →L[ℝ] V) (x y v : V) (t : ℝ) :
    affineOp a x y (WithLp.toLp 2 (v,t)) =
      WithLp.toLp 2 (a v + t • (y-a x),t) := rfl

lemma op_one (x : V) : affineOp 1 x x = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change affineOp 1 x x (WithLp.toLp 2 (v.ofLp.1,v.ofLp.2)) = _
  rw [action]
  simp only [one_apply_eq_self,sub_self,smul_zero,add_zero]

lemma smooth_op :
    ContDiff ℝ ∞ (fun p : (V →L[ℝ] V) × V × V => affineOp p.1 p.2.1 p.2.2) := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  have a : ContDiff ℝ ∞ (fun p : (V →L[ℝ] V) × V × V =>
      (p.1 u.ofLp.1 + u.ofLp.2 • (p.2.2 - p.1 p.2.1),u.ofLp.2)) :=
    ((contDiff_fst.clm_apply contDiff_const).add
      (contDiff_const.smul ((contDiff_snd.comp contDiff_snd).sub
        (contDiff_fst.clm_apply (contDiff_fst.comp contDiff_snd))))).prodMk contDiff_const
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.contDiff.comp a

def twist (G : Frame B V) {s : H → V} (h : ContDiff ℝ ∞ s) : Frame B (Aug V) where
  op := fun z => affineOp (G.op z) (s z.2) (s (B.slide z))
  cd := by
    intro t ht y
    let F : E × H → (V →L[ℝ] V) × V × V := fun z => (G.op z,s z.2,s (B.slide z))
    have d : ContDiffAt ℝ ∞ F (t,y) := (G.cd t ht y).prodMk
      ((h.comp (show ContDiff ℝ ∞ (@Prod.snd E H) from contDiff_snd)).contDiffAt.prodMk
        (h.comp B.slide_smooth).contDiffAt)
    have b := (smooth_op (V:=V)).contDiffAt.comp (t,y) d
    exact b
  one := by
    intro y
    rw [G.one,show B.slide (0,y)=y from congrFun B.slide_zero y,op_one]

def inj : C(X,V) →L[ℝ] C(X,Aug V) := ContinuousLinearMap.compLeftContinuous ℝ X embed

def pro : C(X,Aug V) →L[ℝ] C(X,V) := ContinuousLinearMap.compLeftContinuous ℝ X first

def offset {s : H → V} (h : ContDiff ℝ ∞ s) (X : Set H) : C(X,Aug V) :=
  ⟨fun y => WithLp.toLp 2 (s y.val,1),(WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.continuous.comp
    ((h.continuous.comp continuous_subtype_val).prodMk continuous_const)⟩

lemma bridge (G : Frame B V) {s : H → V} (h : ContDiff ℝ ∞ s) (ht : B.Valid t)
    {f g : C(X,V)} (e : (G.motion t).carries f g) :
    ((twist G h).motion t).carries (inj f + offset h X) (inj g + offset h X) := by
  intro y
  have c := e y
  rw [G.act ht,G.map ht] at c
  rw [(twist G h).act ht,(twist G h).map ht]
  change affineOp (G.op (t,y.val)) (s y.val) (s (B.slide (t,y.val)))
    (WithLp.toLp 2 (g y+s y.val, (0:ℝ)+1)) =
    WithLp.toLp 2 (f (ht.act y)+s (B.slide (t,y.val)),(0:ℝ)+1)
  rw [action,zero_add,one_smul,map_add,c]
  congr 2
  abel

def augmented (A : Submodule ℝ C(X,V)) := A.map inj.toLinearMap

lemma flat_iff_aug {s : H → V} (h : ContDiff ℝ ∞ s) {u : C(X,Aug V)} :
    u ∈ Var.flat (augmented A) (offset h X) ↔ ∃ f ∈ A, inj f + offset h X = u := by
  constructor
  · rintro ⟨f,hf,e⟩
    exact ⟨f,hf,eq_sub_iff_add_eq.mp e⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,hf,(add_sub_cancel_right _ _).symm⟩

lemma transferred (G : Frame B V) {s : H → V} (h : ContDiff ℝ ∞ s)
    (l : G.Stable (A : Set C(X,V))) :
    (twist G h).Stable (Var.flat (augmented A) (offset h X)) := by
  constructor
  · filter_upwards [B.valid,l.1] with t ht u f hf
    obtain ⟨x,hx,rfl⟩ := (flat_iff_aug h).mp hf
    obtain ⟨y,hy,c⟩ := u x hx
    exact ⟨_,(flat_iff_aug h).mpr ⟨y,hy,rfl⟩,bridge G h ht c⟩
  · filter_upwards [B.valid,l.2] with t ht u f hf
    obtain ⟨x,hx,rfl⟩ := (flat_iff_aug h).mp hf
    obtain ⟨y,hy,c⟩ := u x hx
    exact ⟨_,(flat_iff_aug h).mpr ⟨y,hy,rfl⟩,bridge G h ht c⟩

lemma translation [CompactSpace X] {s : H → V} (h : ContDiff ℝ ∞ s)
    (l : Mobile E (A : Set C(X,V))) (v : Volume E X) :
    ∃ f : H → V, ∃ sf : ContDiff ℝ ∞ f, onX sf X - onX h X ∈ A.topologicalClosure ∧
      ∀ b : C(X,V), b ∈ A → (∫ y, inner ℝ (f y.val) (b y) ∂v.measure) = 0 := by
  have a : Mobile E (Var.flat (augmented A) (offset h X)) := by
    intro y
    obtain ⟨Q,L,G,hy,hg⟩ := l y
    exact ⟨Q,L,twist G h,hy,transferred G h hg⟩
  obtain ⟨g,dg,m,n⟩ := Avg.minimize v a
  refine ⟨first ∘ g, first.contDiff.comp dg,?_,?_⟩
  · have r : MapsTo pro (augmented A : Set C(X,Aug V)) A := by
      rintro _ ⟨f,hf,rfl⟩
      exact hf
    have q := map_mem_closure (pro (X:=X) (V:=V)).continuous m r
    rw [map_sub] at q
    exact q
  intro b hb
  have k := n (inj b) ⟨b,hb,rfl⟩
  refine Eq.trans ?_ k
  apply integral_congr_ae
  filter_upwards with y
  rw [WithLp.prod_inner_apply]
  change inner ℝ (g y.val).ofLp.1 (b y) =
    inner ℝ (g y.val).ofLp.1 (b y) + inner ℝ (g y.val).ofLp.2 0
  rw [inner_zero_right,add_zero]

lemma forms_mobile (W : Space E X) [CompactSpace X] (j : ℕ) :
    Mobile E (exactForms W.M j : Set C(X,Value H (j+1))) := by
  have s : ContDiff ℝ ∞ (0 : AmbientForm H (j+1)) := contDiff_const
  have e : sec W.M s = 0 := by
    ext1 y
    rw [sec_eq]
    simp only [field,Pi.zero_apply,map_zero,ContinuousMap.zero_apply]
  have q := Coeff.mobile W isOpen_univ (subset_univ X) s (DR.zero_closed _ _)
  rw [e,show Var.flat (exactForms W.M j) 0 = (exactForms W.M j : Set C(X,Value H (j+1)))
    from Set.ext fun x => by simp [Var.flat]] at q
  exact q

/-- Smooth minimization modulo exact forms for a prescribed smooth
form, without a closedness assumption on that form. -/
theorem minimize (W : Space E X) (v : Volume E X) (s : ContDiff ℝ ∞ η) :
    ∃ θ : AmbientForm H (j+1), ∃ b : ContDiff ℝ ∞ θ,
      Tangent W.M θ ∧ Balanced W.M v.measure θ ∧
      sec W.M b - sec W.M s ∈ (exactForms W.M j).topologicalClosure := by
  let := isCompact_iff_compactSpace.mp W.compact
  obtain ⟨f,r,h,n⟩ := translation (encode.contDiff.comp (cd_field W.M s)) (forms_mobile W j) v
  let β : AmbientForm H (j+1) := decode ∘ f
  have d : ContDiff ℝ ∞ β := (decode (H:=H) (j:=j+1)).contDiff.comp r
  have e : sec W.M d = onX r X := reconstruct s r h
  refine ⟨field W.M β,cd_field W.M d,fun _ hx => field_idem W.M β hx,?_,?_⟩
  · intro α a
    have q : ∀ y : X, encode (field W.M β y.val) = f y.val :=
      fun y => DFunLike.congr_fun e y
    simp_rw [q]
    exact n (sec W.M (cd_d a)) ⟨α,a,rfl⟩
  · rw [sec_field W.M d,e]
    exact h

theorem balanced (W : Space E X) (v : Volume E X) (s : ContDiff ℝ ∞ η) :
    ∃ (α : AmbientForm H j) (θ : AmbientForm H (j+1)), ContDiff ℝ ∞ α ∧
      ContDiff ℝ ∞ θ ∧ Tangent W.M θ ∧ Balanced W.M v.measure θ ∧
      EqOn (field W.M (η-extDeriv α)) θ X := by
  let := isCompact_iff_compactSpace.mp W.compact
  obtain ⟨θ,b,t,h,l⟩ := minimize W v s
  have m : sec W.M (show ContDiff ℝ ∞ (η-θ) from s.sub b) ∈
      (exactForms W.M j).topologicalClosure := by
    rw [sec_sub W.M s b,← neg_sub]
    exact (exactForms W.M j).topologicalClosure.neg_mem l
  obtain ⟨α,a,q⟩ := Harm.exact_closed (η:=η-θ) (s.sub b) m
  refine ⟨α,θ,a,b,t,h,?_⟩
  intro x hx
  refine Eq.trans ?_ (t x hx)
  have w := q hx
  simp only [field,Pi.sub_apply,map_sub] at w ⊢
  rw [w,sub_sub_cancel]

end Route04.Gauge03
end
end

section
noncomputable section
namespace Route04.TwoDifferentials03
open Set Function Filter MeasureTheory Area Geo Coeff OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    {X : Set H} {P : Chart E X} {x : H} {B : Bump P} {t : E} {A : Submodule ℝ C(X,V)}
variable {j k : ℕ} {M : Projector X}
    {α β γ : AmbientForm H j} {η θ : AmbientForm H (j+1)}
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

open Ka Diverge
open Wedge hiding Alt
variable (K : Parallel M)
def invJ (K : Parallel M) : Parallel M where
  J := -K.J
  cd := K.cd.neg
  skew := by intro x h u v; simp only [Pi.neg_apply,ContinuousLinearMap.neg_apply,inner_neg_left,
    inner_neg_right,K.skew h]
  sq := by intro x h u; simp only [Pi.neg_apply,ContinuousLinearMap.neg_apply,map_neg,K.sq h,neg_neg]
  into := by intro x h u; simp only [Pi.neg_apply,ContinuousLinearMap.neg_apply,map_neg,K.into h]
  flat := by
    intro x h u v
    rw [fderiv_neg]
    simp only [ContinuousLinearMap.neg_apply,map_neg,K.flat h,neg_zero]

lemma twice (h : x ∈ X) (a : Alt H j) :
    plug (-K.J x) (plug (K.J x) a) = plug (M.p x) a := by
  rw [plug_comp]
  have e : (K.J x).comp (-K.J x) = M.p x := by
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,map_neg,K.sq h,neg_neg]
  rw [e]

lemma twice' (h : x ∈ X) (a : Alt H j) :
    plug (K.J x) (plug (-K.J x) a) = plug (M.p x) a := by
  rw [plug_comp]
  have e : (-K.J x).comp (K.J x) = M.p x := by
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,K.sq h,neg_neg]
  rw [e]

lemma zero_twist (a : ContDiff ℝ ∞ α) (t : Tangent M α) (q : Harm.Closed M (K.spin α)) :
    EqOn (field M (K.twist α)) 0 X := by
  intro x h
  have l := q x h
  rw [K.d_spin a t h,neg_eq_zero] at l
  have v := congrArg (plug (-K.J x)) l
  rw [twice K h,map_zero] at v
  exact (field_idem M _ h).symm.trans v

lemma closed_act (a : ContDiff ℝ ∞ η) (t : Tangent M η) (c : Harm.Closed M η)
    (q : Harm.Closed M (K.spin η)) : Harm.Closed M (K.act η) := by
  intro x h
  have u := (K.twist_exact a t c h).symm.trans (zero_twist K a t q h)
  change plug (M.p x) (-(extDeriv (K.act η) x)) = 0 at u
  rwa [map_neg,neg_eq_zero] at u

lemma act_same (h : x ∈ X) (a b : Alt H (j+1)) (e : plug (M.p x) a = plug (M.p x) b) :
    plug (M.p x) (derivation (K.J x) a) = plug (M.p x) (derivation (K.J x) b) := by
  have q := derivation_zero K h (a-b) (by rw [map_sub,e,sub_self])
  rw [derivation,map_sub,ContinuousLinearMap.sub_comp,map_sub (alt H j),map_sub,sub_eq_zero] at q
  exact q

variable {γ : AmbientForm H (j+2)}

/-- The tangential derivative of the twist vanishes if the derivative
of the original form is closed after rotation. -/
lemma closed_twist (s : ContDiff ℝ ∞ η) (t : Tangent M η)
    (a : ContDiff ℝ ∞ γ) (u : Tangent M γ) (c : Harm.Closed M γ)
    (q : Harm.Closed M (K.spin γ)) (v : EqOn (field M (extDeriv η)) γ X) :
    Harm.Closed M (field M (K.twist η)) := by
  have g := closed_act K a u c q
  apply Harm.Closed.congr ((K.cd_act a).sub (cd_d (K.cd_act s))) (cd_field M (K.cd_twist s))
  · intro x h
    change field M (extDeriv (K.act γ - extDeriv (K.act η))) x = 0
    rw [d_sub (K.cd_act a) (cd_d (K.cd_act s)),
      extDeriv_extDeriv (K.cd_act s) (by simp; decide),sub_zero,g _ h]
  · intro x h
    have e := act_same K h (alt H (j+1) (fderiv ℝ η x)) (γ x) ((v h).trans (u x h).symm)
    rw [derivation_alt,map_add] at e
    rw [field_idem M _ h]
    change plug (M.p x) (derivation (K.J x) (γ x) - extDeriv (K.act η) x) = _
    have l := K.d_act s t h
    unfold field at l
    rw [map_sub,← e,l,add_sub_cancel_right]
    rfl

lemma balanced_energy (W : Geo.Space E X) (v : Area.Volume E X) (K : Parallel W.M)
    (aη : ContDiff ℝ ∞ η) (tη : Tangent W.M η) (bη : Balanced W.M v.measure η)
    (s : ContDiff ℝ ∞ γ) (g : Tangent W.M γ) (c : Harm.Closed W.M γ)
    (e : EqOn (field W.M (K.twist η)) γ X) :
    (∫ y : X, ‖encode (γ y.val)‖ ^ 2 ∂v.measure) = 0 := by
  let := isCompact_iff_compactSpace.mp W.compact
  let := v.finite
  let Y := fun y => K.J y (flux η γ y)
  let L : H → ℝ := fun z => pair (η z) (field W.M (extDeriv (K.contract γ)) z)
  let n : ℝ := (((j+1:ℕ) : ℝ)+1)
  have u : ContDiff ℝ ∞ Y := K.cd.clm_apply (flux_smooth aη s)
  have r : Continuous L :=
    (cd_clm encode aη).continuous.inner
      (cd_clm encode (cd_field W.M (cd_d (K.cd_contract s)))).continuous
  have a : (∫ y : X, L y.val ∂v.measure) = 0 := bη _ (K.cd_contract s)
  have b := divergence W v u (fun z hz => K.into hz _)
  have q := restrict_int v.measure r
  have p := restrict_int v.measure (div_cont W.M u)
  have l : (fun y : X => ‖encode (γ y.val)‖ ^ 2) =
      fun y : X => n * div W.M Y y.val - (n/2) * L y.val :=
    funext (fun y => K.pointwise aη tη s g c (e y.property) y.property)
  rw [l,integral_sub (p.const_mul n) (q.const_mul (n/2)),integral_const_mul,
    integral_const_mul,a,b,mul_zero,mul_zero,sub_zero]

lemma balanced_rotated (W : Geo.Space E X) (v : Area.Volume E X) (P : Parallel W.M)
    (p : v.measure.IsOpenPosMeasure) (s : ContDiff ℝ ∞ η) (t : Tangent W.M η)
    (b : Balanced W.M v.measure η) (a : ContDiff ℝ ∞ γ) (u : Tangent W.M γ)
    (c : Harm.Closed W.M γ) (q : Harm.Closed W.M (P.spin γ))
    (e : EqOn (field W.M (extDeriv η)) γ X) : Harm.Closed W.M (P.spin η) := by
  have d := cd_field W.M (P.cd_twist s)
  have l := balanced_energy W v P s t b d (field_tangent W.M _)
    (closed_twist P s t a u c q e) (eqOn_refl _ _)
  have z := vanishing W v p d l
  intro x h
  rw [P.d_spin s t h,z h,Pi.zero_apply,map_zero,neg_zero]

end Route04.TwoDifferentials03
end
end

section
noncomputable section
namespace Route04.TwoDifferentials03
open Set Function Filter MeasureTheory Area Geo Coeff OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {x : H}
variable {j : ℕ} {M : Projector X}
    {α β : AmbientForm H j} {η θ : AmbientForm H (j+1)} {γ : AmbientForm H (j+2)}
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
open Ka Diverge
open Wedge hiding Alt

lemma spin_tan (K : Parallel M) (α : AmbientForm H j) : Tangent M (K.spin α) := by
  intro x m
  unfold field Parallel.spin
  rw [plug_comp, show (K.J x).comp (M.p x) = K.J x from ContinuousLinearMap.ext (K.out m)]

theorem exact_spin_primitive (W : Space E X) (v : Volume E X) (K : Parallel W.M)
    (p : v.measure.IsOpenPosMeasure)
    (s : ContDiff ℝ ∞ η) (a : ContDiff ℝ ∞ γ) (t : Tangent W.M γ)
    (c : Harm.Closed W.M γ) (q : Harm.Closed W.M (K.spin γ))
    (e : EqOn (field W.M (extDeriv η)) γ X) :
    ∃ (β : AmbientForm H (j+1)) (τ : AmbientForm H j),
      ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ τ ∧ Tangent W.M β ∧
      EqOn (field W.M (extDeriv β)) γ X ∧ EqOn (K.spin β) (field W.M (extDeriv τ)) X := by
  obtain ⟨ρ,h,u,b,r,m,y⟩ := Gauge03.balanced W v s
  have dh : EqOn (field W.M (extDeriv h)) γ X := by
    have l := Harm.same_d (M:=W.M) (α:=η-extDeriv ρ) (s.sub (cd_d u)) b
      (fun x hx => (y hx).trans (r x hx).symm)
    intro x hx
    refine (l hx).symm.trans ?_
    rw [d_sub s (cd_d u),extDeriv_extDeriv u (by simp; decide),sub_zero]
    exact e hx
  have hc := balanced_rotated W v K p b r m a t c q dh
  obtain ⟨τ,w,z,d,g,o,i⟩ := Gauge03.balanced W v (K.cd_spin b)
  have cw : Harm.Closed W.M w := by
    apply Harm.Closed.congr (α:=K.spin h - extDeriv τ) ((K.cd_spin b).sub (cd_d z)) d
    · intro x hx
      rw [d_sub (K.cd_spin b) (cd_d z),extDeriv_extDeriv z (by simp; decide),sub_zero]
      exact hc x hx
    · intro x hx
      exact (i hx).trans (g x hx).symm
  have hw : Harm.Harmonic W.M v.measure w := ⟨d,g,cw,o⟩
  have cp := (invJ K).spin_harmonic W v p hw
  have us := (invJ K).cd_spin d
  refine ⟨h - (invJ K).spin w,τ,b.sub us,z,?_,?_,?_⟩
  · intro x hx
    have f := spin_tan (invJ K) w x hx
    have l := r x hx
    simp only [field,Pi.sub_apply,map_sub] at l f ⊢
    rw [l,f]
  · intro x hx
    rw [d_sub b us]
    have f := cp x hx
    simp only [field,Pi.sub_apply,map_sub] at f ⊢
    rw [f,sub_zero]
    exact dh hx
  · intro x hx
    have f := spin_tan K h x hx
    have l := i hx
    have w' := g x hx
    simp only [field,Pi.sub_apply,map_sub] at l f w'
    rw [f] at l
    change plug (K.J x) (h x - plug (-K.J x) (w x)) = _
    rw [map_sub,twice' K hx,w',← l]
    exact sub_sub_cancel (K.spin h x) (field W.M (extDeriv τ) x)

end Route04.TwoDifferentials03
end
end

section

noncomputable section
namespace Route04.TwoDifferentials03
open Set Function Filter MeasureTheory Area Geo Coeff OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {x : H} {j : ℕ} {M : Projector X}
    {f : AmbientForm H 0} {θ₁ : AmbientForm H 1}
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
open Ka Diverge
open Wedge hiding Alt

lemma plug_scalar (A : H →L[ℝ] H) (a : Alt H 0) : plug A a = a := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [plug_apply]
  have e : (fun i => A (v i)) = v := funext fun i => Fin.elim0 i
  rw [e]

lemma co_zero_one (K : Parallel M) (c : Harm.Closed M θ₁) (x : H) (hx : x ∈ X) :
    K.co θ₁ x = 0 := by
  have h := lower_zero K hx (j:=0) (extDeriv θ₁ x) (c x hx)
  rw [plug_scalar] at h
  change Ka.lower (K.J x) (alt H 1 (fderiv ℝ θ₁ x)) = 0 at h
  rw [Kw.lower_alt1 K hx] at h
  change -(K.co θ₁ x) - K.co θ₁ x = 0 at h
  apply ContinuousAlternatingMap.ext
  intro u
  have w := congrArg (fun a : Alt H 0 => a u) h
  change -((K.co θ₁ x) u) - (K.co θ₁ x) u = (0 : ℂ) at w
  change (K.co θ₁ x) u = (0 : ℂ)
  linear_combination (-(1 : ℂ)/2) * w

lemma scalar_spin_d (K : Parallel M) (f : AmbientForm H 0) (x : H) :
    K.spin (extDeriv f) x = K.twist f x := by
  change plug (K.J x) (alt H 0 (fderiv ℝ f x)) = alt H 0 ((fderiv ℝ f x).comp (K.J x))
  rw [plug_alt]
  apply congrArg (alt H 0)
  apply ContinuousLinearMap.ext
  intro z
  rw [ContinuousLinearMap.comp_apply,plug_scalar]

theorem exact_one_zero (W : Space E X) (v : Volume E X) (K : Parallel W.M)
    (p : v.measure.IsOpenPosMeasure) (a : ContDiff ℝ ∞ f) (s : ContDiff ℝ ∞ θ₁)
    (t : Tangent W.M θ₁) (q : Harm.Closed W.M (K.spin θ₁))
    (e : EqOn (field W.M (extDeriv f)) θ₁ X) : EqOn θ₁ 0 X := by
  let β := K.spin θ₁
  have b : ContDiff ℝ ∞ β := K.cd_spin s
  have g : Tangent W.M β := spin_tan K θ₁
  have l (x : H) (hx : x ∈ X) : K.twist f x = β x := by
    rw [← scalar_spin_d]
    exact K.rotate_congr hx ((e hx).trans (t x hx).symm)
  let Y := fun y => K.J y (flux f β y)
  have d : (fun y : X => ‖encode (β y.val)‖ ^ 2) =
      fun y => div W.M Y y.val := by
    funext y
    have r := K.green a b g y.property
    have z : K.co β y.val = 0 := co_zero_one K q _ y.property
    rw [Nat.cast_zero,zero_add,one_mul,z,l y.val y.property,pair,map_zero,inner_zero_right,
      one_mul,zero_add,pair,real_inner_self_eq_norm_sq] at r
    exact r.symm
  have z : EqOn β 0 X := by
    apply vanishing W v p b
    rw [d]
    exact divergence W v (K.cd.clm_apply (flux_smooth a b)) (fun _ h => K.into h _)
  intro x hx
  have h : plug (K.J x) (θ₁ x) = 0 := z hx
  have w := congrArg (plug (-K.J x)) h
  rw [twice K hx,map_zero] at w
  exact (t _ hx).symm.trans w

end Route04.TwoDifferentials03
end
end

section
noncomputable section
namespace Route04.TwoDifferentials03
open Set Function Filter MeasureTheory Area Geo Coeff OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {x : H} {j : ℕ} {M : Projector X}
    {α β : AmbientForm H j} {η : AmbientForm H (j+1)} {γ : AmbientForm H (j+2)}
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
open Ka Diverge
open Wedge hiding Alt

lemma closed_exact_field (a : ContDiff ℝ ∞ α) (s : ContDiff ℝ ∞ η)
    (e : EqOn (field M (extDeriv α)) η X) : Harm.Closed M η := by
  apply Harm.Closed.congr (cd_d a) s
  · intro x _
    rw [extDeriv_extDeriv a (by simp; decide),field,Pi.zero_apply,map_zero]
  · intro x hx
    have w := congrArg (plug (M.p x)) (e hx)
    exact (field_idem M _ hx).symm.trans w

lemma spin_inj (K : Parallel M) (hx : x ∈ X) (a b : Alt H j)
    (e : plug (K.J x) a = plug (K.J x) b) :
    plug (M.p x) a = plug (M.p x) b := by
  have t := congrArg (plug (-K.J x)) e
  rwa [twice K hx,twice K hx] at t

lemma undo_closed (K : Parallel M) (a : ContDiff ℝ ∞ α) (h : Harm.Closed M α) :
    Harm.Closed M ((invJ K).spin (K.spin α)) := by
  apply Harm.Closed.congr a ((invJ K).cd_spin (K.cd_spin a)) h
  intro x hx
  change field M α x = plug (M.p x) (plug (-K.J x) (plug (K.J x) (α x)))
  rw [twice K hx,plug_p hx]
  rfl

theorem exact_of_rotated (W : Space E X) (v : Volume E X) (K : Parallel W.M)
    (p : v.measure.IsOpenPosMeasure) (a : ContDiff ℝ ∞ γ) (t : Tangent W.M γ)
    (c : Harm.Closed W.M γ) (s : ContDiff ℝ ∞ η)
    (e : EqOn (field W.M (extDeriv η)) (K.spin γ) X) :
    ∃ β : AmbientForm H (j+1), ContDiff ℝ ∞ β ∧ EqOn (field W.M (extDeriv β)) γ X := by
  have q := closed_exact_field s (K.cd_spin a) e
  obtain ⟨u,w,b,r,g,d,k⟩ := exact_spin_primitive W v (invJ K) p s (K.cd_spin a)
    (spin_tan K γ) q (undo_closed K a c) e
  let θ := (invJ K).spin u
  have y : ContDiff ℝ ∞ θ := (invJ K).cd_spin b
  have ty : Tangent W.M θ := spin_tan (invJ K) u
  have cy : Harm.Closed W.M θ := closed_exact_field r y k.symm
  have hu : EqOn (field W.M (K.spin θ)) (field W.M u) X := by
    intro x hx
    have l : K.spin θ x = u x := (twice' K hx (u x)).trans (g _ hx)
    exact congrArg (plug (W.M.p x)) l
  have same := Harm.same_d (K.cd_spin y) b hu
  refine ⟨K.act θ,K.cd_act y,?_⟩
  intro x hx
  have l := (same hx).trans (d hx)
  rw [K.d_spin y ty hx,K.twist_exact y ty cy hx] at l
  change -plug (K.J x) (plug (W.M.p x) (-extDeriv (K.act θ) x)) = plug (K.J x) (γ x) at l
  rw [map_neg,map_neg,neg_neg] at l
  exact ((field_idem W.M _ hx).symm.trans (spin_inj K hx _ _ l)).trans (t _ hx)

theorem rotated_primitive (W : Space E X) (v : Volume E X) (K : Parallel W.M)
    (p : v.measure.IsOpenPosMeasure) (a : ContDiff ℝ ∞ γ) (t : Tangent W.M γ)
    (c : Harm.Closed W.M γ) (s : ContDiff ℝ ∞ η)
    (e : EqOn (field W.M (extDeriv η)) (K.spin γ) X) :
    ∃ (β : AmbientForm H (j+1)) (τ : AmbientForm H j),
      ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ τ ∧ Tangent W.M β ∧
      EqOn (field W.M (extDeriv β)) γ X ∧ EqOn (K.spin β) (field W.M (extDeriv τ)) X := by
  obtain ⟨u,b,d⟩ := exact_of_rotated W v K p a t c s e
  exact exact_spin_primitive W v K p b a t c (closed_exact_field s (K.cd_spin a) e) d

theorem zero_rotated_one (W : Space E X) (v : Volume E X) (K : Parallel W.M)
    (p : v.measure.IsOpenPosMeasure) {γ : AmbientForm H 1} {η : AmbientForm H 0}
    (a : ContDiff ℝ ∞ γ) (t : Tangent W.M γ) (c : Harm.Closed W.M γ)
    (s : ContDiff ℝ ∞ η) (e : EqOn (field W.M (extDeriv η)) (K.spin γ) X) :
    EqOn γ 0 X := by
  have z := exact_one_zero W v (invJ K) p s (K.cd_spin a)
    (spin_tan K γ) (undo_closed K a c) e
  intro x hx
  have h : plug (K.J x) (γ x) = 0 := z hx
  have w := congrArg (plug (-K.J x)) h
  rw [twice K hx,map_zero] at w
  exact (t _ hx).symm.trans w

end Route04.TwoDifferentials03
end
end

section

/-!
Finite ordered Čech rows, with repetitions. The contracting argument works
on germs at closed intersections. One cutoff at a time suffices, so no
ordering of the labels, division by partition weights or extension from
an arbitrary singular space is required.
-/
noncomputable section
namespace Route04.ClosedCover03
open Set Function Filter OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators Topology ContDiff

abbrev Word (I : Type) (r : ℕ) := Fin r → I

variable {I A B : Type} {r j : ℕ}
def put (i : I) (s : Word I r) : Word I (r+1) := Fin.cases i s
def rest (s : Word I (r+1)) : Word I r := fun k => s k.succ
@[simp] lemma put_zero (i : I) (s : Word I r) : put i s 0 = i := rfl
@[simp] lemma put_succ (i : I) (s : Word I r) (j : Fin r) :
    put i s j.succ = s j := by simp [put]
@[simp] lemma rest_put (i : I) (s : Word I r) : rest (put i s) = s :=
  funext fun _ => put_succ _ _ _

def cut (i : I) (u : Word I (r+1) → A) : Word I r → A := fun s => u (put i s)

def delta [Sub A] : (r : ℕ) → (Word I r → A) → Word I (r+1) → A
  | 0,u => fun t => u (rest t)
  | r+1,u => fun t => u (rest t) - delta r (cut (t 0) u) (rest t)

lemma cut_delta [Sub A] (u : Word I (r+1) → A) (i : I) :
    cut i (delta (r+1) u) = u - delta r (cut i u) := by
  funext t
  change u (rest (put i t)) - delta r (cut (put i t 0) u) (rest (put i t)) =
    u t - delta r (cut i u) t
  rw [rest_put,put_zero]

lemma delta_sub [AddCommGroup A] (u v : Word I r → A) :
    delta r (u-v) = delta r u - delta r v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext t
    have h : cut (t 0) (u-v) = cut (t 0) u - cut (t 0) v := rfl
    simp only [Pi.sub_apply,delta,h,ih]
    abel

lemma delta_add [AddCommGroup A] (u v : Word I r → A) :
    delta r (u+v) = delta r u + delta r v := by
  have h := delta_sub (u+v) v
  rw [show u+v-v=u by abel] at h
  exact sub_eq_iff_eq_add.mp h.symm

lemma delta_twice [AddCommGroup A] (u : Word I r → A) :
    delta (r+1) (delta r u) = 0 := by
  induction r with
  | zero =>
    funext t
    change u (rest (rest t)) - u (put (t 0) (rest (rest t)) |> rest) = (0:A)
    rw [rest_put,sub_self]
  | succ r ih =>
    funext t
    change delta (r+1) u (rest t) - delta (r+1) (cut (t 0) (delta (r+1) u))
      (rest t) = (0:A)
    rw [cut_delta,delta_sub,ih,sub_zero,sub_self]

lemma delta_relation [Sub A] [Sub B] (R : A → B → Prop)
    (dif : ∀ a b c d, R a b → R c d → R (a-c) (b-d))
    (P : I → Prop) (u : Word I r → A) (v : Word I r → B)
    (f : ∀ t, (∀ i, P (t i)) → R (u t) (v t))
    (t : Word I (r+1)) (h : ∀ i, P (t i)) : R (delta r u t) (delta r v t) := by
  induction r with
  | zero => exact f _ (fun i => h i.succ)
  | succ r ih =>
    rw [delta,delta]
    refine dif _ _ _ _ (f _ (fun i => h i.succ)) (ih _ _ ?_ _ (fun i => h i.succ))
    intro s g
    apply f
    intro i
    cases i using Fin.cases with
    | zero => simpa using h 0
    | succ i => simpa using g i

lemma delta_map [Sub A] [Sub B] (L : A → B) (m : ∀ a b, L (a-b) = L a-L b)
    (u : Word I r → A) (t : Word I (r+1)) :
    delta r (fun s => L (u s)) t = L (delta r u t) := by
  apply delta_relation (fun a b => a = L b) _ (fun _ => True) _ _ (fun _ _ => rfl) _ (fun _ => trivial)
  rintro _ b _ d rfl rfl
  exact (m b d).symm

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Row (I H E : Type) (r : ℕ) := Word I r → H → E

def Smooth (u : Row I H E r) := ∀ s, ContDiff ℝ ∞ (u s)

lemma smooth_delta {u : Row I H E r} (a : Smooth u) : Smooth (delta r u) := by
  intro t
  apply delta_relation (fun f (_ : H → E) => ContDiff ℝ ∞ f) _ (fun _ => True)
    u u (fun s _ => a s) t (fun _ => trivial)
  exact fun _ _ _ _ b c => b.sub c

def patch (Y : I → Set H) (s : Word I r) :=
  {x | (∃ i, x ∈ Y i) ∧ ∀ i, x ∈ Y (s i)}

lemma compact_patch [Fintype I] {Y : I → Set H} (c : ∀ i, IsCompact (Y i))
    (s : Word I r) : IsCompact (patch Y s) := by
  have e : patch Y s = (⋃ i, Y i) ∩ ⋂ i, Y (s i) := by
    ext x
    simp [patch]
  rw [e]
  exact (isCompact_iUnion c).inter_right (isClosed_iInter fun i => (c _).isClosed)

lemma in_put {Y : I → Set H} {x : H} {s : Word I r} {i : I} :
    x ∈ patch Y (put i s) ↔ x ∈ Y i ∧ x ∈ patch Y s := by
  constructor
  · intro h
    exact ⟨by simpa using h.2 0, h.1,fun k => by simpa using h.2 k.succ⟩
  · intro h
    refine ⟨h.2.1,?_⟩
    intro k
    cases k using Fin.cases with
    | zero => simpa using h.1
    | succ k => simpa using h.2.2 k

def Near (Y : I → Set H) (u v : Row I H E r) :=
  ∀ t, ∀ x ∈ patch Y t, u t =ᶠ[𝓝 x] v t

lemma near_delta {Y : I → Set H} {u v : Row I H E r} (g : Near Y u v) :
    Near Y (delta r u) (delta r v) := by
  intro t x h
  exact delta_relation (fun a b => a =ᶠ[𝓝 x] b) (fun _ _ _ _ s w => s.sub w)
    (fun i => x ∈ Y i) u v (fun z d => g z x ⟨h.1,d⟩) t h.2

variable [Fintype I] {Y : I → Set H}

lemma add_patch (c : ∀ i, IsCompact (Y i)) {v : Row I H E (r+1)} (s : Smooth v)
    (z : Near Y (delta (r+1) v) 0) (i : I) :
    ∃ u : Row I H E r, Smooth u ∧
      ∀ t, ∀ x ∈ patch Y t, (x ∈ Y i ∨ v t =ᶠ[𝓝 x] 0) →
        delta r u t =ᶠ[𝓝 x] v t := by
  let U := ⋂ t : Word I (r+1), ((patch Y t) ∩ tsupport (delta (r+1) v (put i t)))ᶜ
  have o : IsOpen U := isOpen_iInter_of_finite fun t =>
    ((compact_patch c t).isClosed.inter (isClosed_tsupport _)).isOpen_compl
  have l : Y i ⊆ U := by
    intro x hx
    apply mem_iInter.mpr
    intro t h
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (z (put i t) x (in_put.mpr ⟨hx,h.1⟩))) h.2
  obtain ⟨b,db,_,tb,one⟩ := Area.cutoff (c i) o l
  let L : (H → E) → (H → E) := fun f x => b x • f x
  have dm : ∀ a a', L (a-a') = L a - L a' := fun a a' => funext fun x => smul_sub _ _ _
  refine ⟨fun t => L (cut i v t),fun t => db.smul (s _),?_⟩
  intro t x hx h
  rw [delta_map L dm]
  have e : delta r (cut i v) t = v t - delta (r+1) v (put i t) := by
    have j := congrFun (cut_delta v i) t
    change delta (r+1) v (put i t) = v t - delta r (cut i v) t at j
    rw [j,sub_sub_cancel]
  rw [e]
  have vanish : ∀ᶠ y in 𝓝 x, b y • (delta (r+1) v (put i t) y) = 0 := by
    by_cases hy : x ∈ tsupport b
    · have y : x ∉ tsupport (delta (r+1) v (put i t)) :=
        fun hv => (mem_iInter.mp (tb hy) t) ⟨hx,hv⟩
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp y] with y ey
      rw [ey,Pi.zero_apply,smul_zero]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with y ey
      rw [ey,Pi.zero_apply,zero_smul]
  have fixed : ∀ᶠ y in 𝓝 x, b y • v t y = v t y := by
    rcases h with h|h
    · filter_upwards [one x h] with y ey
      rw [ey,one_smul]
    · filter_upwards [h] with y ey
      rw [ey,Pi.zero_apply,smul_zero]
  filter_upwards [fixed,vanish] with y hv hz
  change b y • (v t y - delta (r+1) v (put i t) y) = v t y
  rw [smul_sub,hv,hz,sub_zero]

theorem contract (c : ∀ i, IsCompact (Y i)) {v : Row I H E (r+1)} (s : Smooth v)
    (z : Near Y (delta (r+1) v) 0) :
    ∃ u : Row I H E r, Smooth u ∧ Near Y (delta r u) v := by
  have step (S : Finset I) : ∃ u : Row I H E r, Smooth u ∧
      ∀ t, ∀ x ∈ patch Y t, (∃ i ∈ S, x ∈ Y i) → delta r u t =ᶠ[𝓝 x] v t := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨0,fun _ => contDiff_const,fun _ _ _ h => by simpa using h⟩
    | @insert i S hi ih =>
      obtain ⟨u,g,h⟩ := ih
      have a : Smooth (v - delta r u) := fun t => (s t).sub (smooth_delta g t)
      have b : Near Y (delta (r+1) (v - delta r u)) 0 := by
        rw [delta_sub,delta_twice,sub_zero]
        exact z
      obtain ⟨w,f,t⟩ := add_patch c a b i
      refine ⟨u+w,fun s => (g s).add (f s),?_⟩
      intro p x hx y
      have q : x ∈ Y i ∨ (v - delta r u) p =ᶠ[𝓝 x] 0 := by
        obtain ⟨a,ha,l⟩ := y
        rcases Finset.mem_insert.mp ha with rfl|e
        · exact Or.inl l
        right
        filter_upwards [h p x hx ⟨a,e,l⟩] with y eq
        change v p y - delta r u p y = 0
        rw [eq,sub_self]
      rw [delta_add]
      filter_upwards [t p x hx q] with y eq
      change delta r u p y + delta r w p y = v p y
      rw [eq,Pi.sub_apply,Pi.sub_apply]
      abel
  obtain ⟨u,g,h⟩ := step Finset.univ
  refine ⟨u,g,?_⟩
  intro t x hx
  obtain ⟨i,l⟩ := hx.1
  exact h t x hx ⟨i,Finset.mem_univ _,l⟩

end Route04.ClosedCover03
end
end

section

noncomputable section
namespace Route04.ClosedCover03
open Set Function Filter MeasureTheory Area Geo Coeff OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {X Y : Set H} {j : ℕ} {M : Projector X}
    {a b : AmbientForm H j} {η θ : AmbientForm H (j+1)}
open Ka Harm Metric
open Wedge hiding Alt

def Along (X : Set H) (a b : AmbientForm H j) : Prop :=
  ∀ N : Projector X, EqOn (field N a) (field N b) X

def Here (X : Set H) (a b : AmbientForm H j) : Prop :=
  ∀ x ∈ X, a =ᶠ[𝓝 x] b

lemma along_of (N : Projector X) (h : EqOn (field N a) (field N b) X) :
    Along X a b := by
  intro B x hx
  have t : (N.p x).comp (B.p x) = B.p x :=
    ContinuousLinearMap.ext (Kg.nested B N (Subset.refl X) hx)
  have e := congrArg (plug (B.p x)) (h hx)
  simp only [field,plug_comp,t] at e
  exact e

lemma Along.restrict (h : Along Y a b) (N : Projector Y) (i : X ⊆ Y) :
    Along X a b := by
  intro B x hx
  have t : (N.p x).comp (B.p x) = B.p x := ContinuousLinearMap.ext (Kg.nested B N i hx)
  have e := congrArg (plug (B.p x)) (h N (i hx))
  simp only [field,plug_comp,t] at e
  exact e

lemma along_zero (q : Along X a 0) (N : Projector X) : EqOn (field N a) 0 X := by
  intro x hx
  exact (q N hx).trans (map_zero (plug (N.p x)))

lemma Here.along (q : Here X a b) : Along X a b :=
  fun N x hx => congrArg (plug (N.p x)) (q x hx).eq_of_nhds

lemma Here.d (q : Here X a b) : Here X (extDeriv a) (extDeriv b) := by
  intro x hx
  filter_upwards [(q x hx).eventuallyEq_nhds] with y e
  rw [extDeriv,extDeriv,e.fderiv_eq]

lemma d_zero (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (j : ℕ) :
    extDeriv (0 : AmbientForm H j) = 0 := by
  funext x
  change Wedge.alt H j (fderiv ℝ (fun _ : H => (0 : Wedge.Alt H j)) x) = 0
  rw [(hasFDerivAt_const _ _).fderiv,map_zero]

lemma constant_zero {a : AmbientForm H 0} (s : ContDiff ℝ ∞ a)
    {x} (h : extDeriv a =ᶠ[𝓝 x] 0) (e : a x = 0) : a =ᶠ[𝓝 x] 0 := by
  obtain ⟨r,pr,inside⟩ := Metric.mem_nhds_iff.mp h
  have f := s.differentiable (by simp)
  have z (y) (hy : y ∈ ball x r) : fderiv ℝ a y = 0 := by
    have d : Wedge.alt H 0 (fderiv ℝ a y) = 0 := inside hy
    apply ContinuousLinearMap.ext
    intro u
    have l := congrArg (Ka.ins u) d
    rw [Ka.ins_alt0,map_zero] at l
    exact l
  filter_upwards [ball_mem_nhds x pr] with y hy
  refine Eq.trans ?_ e
  refine (convex_ball x r).is_const_of_fderivWithin_eq_zero f.differentiableOn ?_ hy
    (mem_ball_self pr)
  intro u hu
  rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffOn u hu) (f u)]
  exact z u hu

lemma retract_zero (N : Projector X) (h : Along X a 0) :
    EqOn (drag N.T.r a) 0 (collar N) := by
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  rw [drag_inside hx,along_zero h N (maps N hx)]
  rfl

lemma path_near (N : Projector X) (cx : IsCompact X)
    {U : Set H} (o : IsOpen U) (i : X ⊆ U) :
    ∃ V, IsOpen V ∧ X ⊆ V ∧ Inside N.T.r V U := by
  obtain ⟨L,V,_,ov,l,b,r⟩ := generalized_tube_lemma
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)) cx
    (o.preimage (cd_path N.T.smooth).continuous) (by
      rintro ⟨t,x⟩ ⟨_,hx⟩
      change path N.T.r (t,x) ∈ U
      simpa [path,N.T.fix _ hx] using i hx)
  exact ⟨V,ov,b,fun x hx t ht => r (show (t,x) ∈ L ×ˢ V from ⟨l ht,hx⟩)⟩

/-- Correct a tangential primitive without changing its tangential values. -/
lemma extend_primitive (N : Projector X) (cx : IsCompact X)
    (s : ContDiff ℝ ∞ η) (closed : Here X (extDeriv η) 0)
    (t : ContDiff ℝ ∞ a) (e : Along X (extDeriv a) η) :
    ∃ u : AmbientForm H j, ContDiff ℝ ∞ u ∧ Along X u a ∧ Here X (extDeriv u) η := by
  let b := η - extDeriv a
  have sb : ContDiff ℝ ∞ b := s.sub (cd_d t)
  have vb : Along X b 0 := by
    intro M x hx
    have y := e M hx
    simp only [b,field,Pi.sub_apply,Pi.zero_apply,map_sub,map_zero] at y ⊢
    rw [y,sub_self]
  let U := interior {y | extDeriv η y = 0}
  have i : X ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr (closed x hx)
  have ob : ClosedOn U b := by
    intro y hy
    dsimp only [b]
    rw [d_sub s (cd_d t),extDeriv_extDeriv t (by simp; decide),sub_zero]
    exact (show y ∈ {t | extDeriv η t = 0} from interior_subset hy)
  obtain ⟨V,o,m,p⟩ := path_near N cx (show IsOpen U from isOpen_interior) i
  obtain ⟨f,sf,hf⟩ := Coeff.homotopy N.T.smooth p sb ob
  have df (x : H) (hx : x ∈ V) (hy : x ∈ collar N) : extDeriv f x = -b x := by
    rw [hf hx,Pi.sub_apply,retract_zero N vb hy,Pi.zero_apply,zero_sub]
  have tg : Along X (extDeriv f) 0 := by
    apply along_of N
    intro x hx
    have u : plug (N.p x) (b x) = 0 := along_zero vb N hx
    simp only [field,df x (m hx) (holds N hx),map_neg,u,neg_zero,Pi.zero_apply,map_zero]
  have sr := cd_drag N.T.smooth sf
  refine ⟨a - (f-drag N.T.r f),t.sub (sf.sub sr),?_,?_⟩
  · apply along_of N
    intro x hx
    have l := pull_back hx N f
    simp only [field,Pi.sub_apply,map_sub] at l ⊢
    rw [l,sub_self,sub_zero]
  intro x hx
  have st : ContDiff ℝ ∞ (f-drag N.T.r f) := sf.sub sr
  rw [d_sub t st,d_sub sf sr,d_drag N.T.smooth sf]
  filter_upwards [o.mem_nhds (m hx),isOpen_interior.mem_nhds (holds N hx)] with y hv hy
  rw [Pi.sub_apply,Pi.sub_apply,df y hv hy,retract_zero N tg hy,Pi.zero_apply,sub_zero]
  change extDeriv a y - (-(η y-extDeriv a y)) = η y
  abel

end Route04.ClosedCover03
end
end

section

noncomputable section
namespace Route04.ClosedCover03
open Set Function Filter MeasureTheory Area Geo Coeff OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
open Ka Harm Metric TwoDifferentials03
open Wedge hiding Alt

variable {n j d : ℕ} {X Z : Set (Geo.Mat n)} {Y : Set (HSpace n)}
    {M : Projector (Geo.copy Y)}
    {a b : AmbientForm (Geo.Mat n) j} {η θ : AmbientForm (Geo.Mat n) (j+1)}
    {γ : AmbientForm (Geo.Mat n) (j+2)}

/-- A globally defined rotation. The tangential restriction agrees with
the intrinsic rotation of every smooth subvariety in this projective space. -/
def turnForm (a : AmbientForm (Geo.Mat n) j) : AmbientForm (Geo.Mat n) j :=
  fun x => plug (Ka.turn n x) (a x)

lemma turn_cd (s : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (turnForm a) :=
  cd_plug (Ka.turn n).contDiff s

lemma intrinsic (sy : SmoothProj n d Y) (N : Projector (Geo.copy Y)) (a : AmbientForm (Geo.Mat n) j)
    (x : Geo.Mat n) : field N (turnForm a) x = (Kg.J sy N).spin a x := by
  unfold field turnForm Parallel.spin
  rw [plug_comp]
  rfl

lemma turn_congr (sy : SmoothProj n d Y) (e : Along (Geo.copy Y) a b) :
    Along (Geo.copy Y) (turnForm a) (turnForm b) := by
  intro N x hx
  rw [intrinsic sy,intrinsic sy]
  exact (Kg.J sy N).rotate_congr hx (e N hx)

lemma project_along (N : Projector X) (a : AmbientForm (Geo.Mat n) j) :
    Along X a (field N a) := along_of N (fun _ h => (field_idem N a h).symm)

def Piece (X : Set (Geo.Mat n)) : Prop :=
  X = ∅ ∨ ∃ (d : ℕ) (Y : Set (HSpace n)), SmoothProj n d Y ∧ X = Geo.copy Y

def RotExact (X : Set (Geo.Mat n)) (η : AmbientForm (Geo.Mat n) (j+1)) : Prop :=
  ∃ u : AmbientForm (Geo.Mat n) j, ContDiff ℝ ∞ u ∧ Along X (turnForm η) (extDeriv u)

lemma RotExact.mono (r : RotExact X η) (p : Piece X) (l : Z ⊆ X) : RotExact Z η := by
  obtain ⟨u,b,e⟩ := r
  refine ⟨u,b,?_⟩
  rcases p with rfl|⟨d,Y,sy,rfl⟩
  · exact fun _ _ hx => (l hx).elim
  obtain ⟨W⟩ := Geo.space sy
  exact e.restrict W.M l

lemma RotExact.sub (h : RotExact X η) (g : RotExact X θ) : RotExact X (η-θ) := by
  obtain ⟨a,s,e⟩ := h
  obtain ⟨b,t,f⟩ := g
  refine ⟨a-b,s.sub t,?_⟩
  rw [d_sub s t]
  intro N x hx
  have ea := e N hx
  have eb := f N hx
  simp only [field,turnForm,Pi.sub_apply,map_sub] at ea eb ⊢
  rw [ea,eb]

lemma RotExact.eq_along (sy : SmoothProj n d Y) (r : RotExact (Geo.copy Y) η)
    (e : Along (Geo.copy Y) θ η) : RotExact (Geo.copy Y) θ := by
  obtain ⟨u,s,l⟩ := r
  exact ⟨u,s,fun M x hx => (turn_congr sy e M hx).trans (l M hx)⟩

lemma intrinsic_exact (sy : SmoothProj n d Y) (N : Projector (Geo.copy Y))
    (r : RotExact (Geo.copy Y) η) :
    ∃ u : AmbientForm (Geo.Mat n) j, ContDiff ℝ ∞ u ∧
      EqOn (field N (extDeriv u)) ((Kg.J sy N).spin (field N η)) (Geo.copy Y) := by
  obtain ⟨u,s,e⟩ := r.eq_along sy (θ:=field N η)
    (fun B _ hx => (project_along N η B hx).symm)
  refine ⟨u,s,?_⟩
  intro x hx
  exact (e N hx).symm.trans (intrinsic sy N _ x)

lemma field_closed (N : Projector X) (s : ContDiff ℝ ∞ a) (c : Here X (extDeriv a) 0) :
    Harm.Closed N (field N a) := by
  refine Harm.Closed.congr s (cd_field N s) ?_ (project_along N a N)
  intro x hx
  exact along_zero c.along N hx

lemma step_primitive (p : Piece X) (s : ContDiff ℝ ∞ γ)
    (c : Here X (extDeriv γ) 0) (r : RotExact X γ) :
    ∃ u : AmbientForm (Geo.Mat n) (j+1),
      ContDiff ℝ ∞ u ∧ RotExact X u ∧ Here X (extDeriv u) γ := by
  rcases p with rfl|⟨d,Y,sy,rfl⟩
  · exact ⟨0,contDiff_const,⟨0,contDiff_const,fun _ _ hx => hx.elim⟩,fun _ hx => hx.elim⟩
  obtain ⟨W⟩ := Geo.space sy
  obtain ⟨v⟩ := Geo.has_volume sy
  let N := W.M
  let K := Kg.J sy N
  obtain ⟨η,t,eq⟩ := intrinsic_exact sy N r
  obtain ⟨b,u,h,k,_,w,f⟩ := rotated_primitive W v K (v.positive W.atlas)
    (cd_field N s) (field_tangent N _) (field_closed N s c) t eq
  have d : Along (Geo.copy Y) (extDeriv b) γ := along_of N w
  have z : RotExact (Geo.copy Y) b :=
    ⟨u,k,along_of N (fun x hx => (intrinsic sy N _ x).trans (f hx))⟩
  obtain ⟨b',s',ep,g⟩ := extend_primitive N W.compact s c h d
  exact ⟨b',s',z.eq_along sy ep,g⟩

lemma step_one {θ₁ : AmbientForm (Geo.Mat n) 1} (p : Piece X)
    (s : ContDiff ℝ ∞ θ₁) (c : Here X (extDeriv θ₁) 0) (r : RotExact X θ₁) :
    ∃ u : AmbientForm (Geo.Mat n) 0, ContDiff ℝ ∞ u ∧ EqOn u 0 X ∧ Here X (extDeriv u) θ₁ := by
  rcases p with rfl|⟨d,Y,sy,rfl⟩
  · exact ⟨0,contDiff_const,fun _ hx => hx.elim,fun _ hx => hx.elim⟩
  obtain ⟨W⟩ := Geo.space sy
  obtain ⟨v⟩ := Geo.has_volume sy
  let N := W.M
  let K := Kg.J sy N
  obtain ⟨η,t,eq⟩ := intrinsic_exact sy N r
  have l := zero_rotated_one W v K (v.positive W.atlas)
    (cd_field N s) (field_tangent N _) (field_closed N s c) t eq
  have d : Along (Geo.copy Y) (extDeriv (0 : AmbientForm (Geo.Mat n) 0)) θ₁ := by
    rw [d_zero]
    apply along_of N
    intro x hx
    rw [l hx,field,Pi.zero_apply,map_zero]
  obtain ⟨u,s',e,g⟩ := extend_primitive N W.compact s c contDiff_const d
  refine ⟨u,s',?_,g⟩
  intro x hx
  have a := e N hx
  simp only [field,plug_scalar] at a
  exact a

lemma start_exact (sy : SmoothProj n d Y) (s : ContDiff ℝ ∞ γ)
    (c : Along (Geo.copy Y) (extDeriv (turnForm γ)) 0)
    (z : NoPeriods (Geo.copy Y) γ) : RotExact (Geo.copy Y) γ := by
  obtain ⟨W⟩ := Geo.space sy
  obtain ⟨v⟩ := Geo.has_volume sy
  let N := W.M
  let K := Kg.J sy N
  have t := cd_field N s
  have h := field_tangent N γ
  have xy := project_along N γ
  have ze : NoPeriods (Geo.copy Y) (field N γ) := by
    intro x i u a
    rw [← Kg.read_tan N (xy N) i u]
    exact z _ i u a
  obtain ⟨β,b,f⟩ := Kw.exact_tan (W:=W) t h ze
  have k : Harm.Closed N (K.spin (field N γ)) := by
    refine Harm.Closed.congr (turn_cd s) (K.cd_spin t) (fun x hx => along_zero c N hx) ?_
    intro x hx
    exact (turn_congr sy xy N hx).trans ((intrinsic sy N _ x).trans
      (spin_tan K _ x hx).symm)
  have eq : EqOn (field N (extDeriv β)) ((invJ K).spin (K.spin (field N γ))) (Geo.copy Y) := by
    intro x hx
    exact (f hx).trans ((h x hx).symm.trans (twice K hx _).symm)
  obtain ⟨α,a,e⟩ := exact_of_rotated W v (invJ K) (v.positive W.atlas)
    (K.cd_spin t) (spin_tan K _) k b eq
  refine ⟨α,a,along_of N ?_⟩
  intro x hx
  exact (turn_congr sy xy N hx).trans ((intrinsic sy N _ x).trans (e hx).symm)

end Route04.ClosedCover03
end
end

section

/-!
A finite disjoint union is enough at each closed intersection. There
is no assumption that an intersection is connected, or that different
connected components have the same dimension. The rotation condition
is tested on all smooth subpieces, so it is hereditary by construction.
-/
noncomputable section
namespace Route04.ClosedCover03
open Set Function Filter MeasureTheory Area Geo Coeff OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology
open Ka Harm
open Wedge hiding Alt

section
variable {I V E : Type} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : I → Set V} {Z : Set V}

lemma separate_patch (c : ∀ i, IsCompact (D i))
    (disj : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (i : I) :
    ∃ U, IsOpen U ∧ D i ⊆ U ∧ ∀ j, j ≠ i → D j ⊆ Uᶜ := by
  let F := ⋃ j : {j // j ≠ i}, D j.val
  have k : IsCompact F := isCompact_iUnion fun j => c j.val
  refine ⟨Fᶜ,k.isClosed.isOpen_compl,?_,?_⟩
  · intro x hx h
    obtain ⟨j,m⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (disj j.val i j.property) m hx
  intro j n x hx y
  exact y (mem_iUnion.mpr ⟨⟨j,n⟩,hx⟩)

lemma connected_piece (c : ∀ i, IsCompact (D i))
    (disj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (z : IsConnected Z) (h : Z ⊆ ⋃ i, D i) : ∃ i, Z ⊆ D i := by
  obtain ⟨x,hx⟩ := z.nonempty
  obtain ⟨i,m⟩ := mem_iUnion.mp (h hx)
  obtain ⟨U,o,l,e⟩ := separate_patch c disj i
  have sub : Z ⊆ D i ∪ Uᶜ := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h hy)
    by_cases ji : j = i
    · exact Or.inl (ji ▸ hj)
    exact Or.inr (e j ji hj)
  refine ⟨i,?_⟩
  intro y hy
  by_contra b
  obtain ⟨u,_,p,q⟩ := isPreconnected_closed_iff.mp z.isPreconnected _ _
    (c i).isClosed o.isClosed_compl sub ⟨x,hx,m⟩ ⟨y,hy,(sub hy).resolve_left b⟩
  exact q (l p)

lemma assemble_disjoint (c : ∀ i, IsCompact (D i))
    (disj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    {a : I → V → E} (s : ∀ i, ContDiff ℝ ∞ (a i)) :
    ∃ f : V → E, ContDiff ℝ ∞ f ∧ ∀ i, ∀ x ∈ D i, f =ᶠ[𝓝 x] a i := by
  have pieces (R : Finset I) :
      ∃ f : V → E, ContDiff ℝ ∞ f ∧ ∀ i ∈ R, ∀ x ∈ D i, f =ᶠ[𝓝 x] a i := by
    induction R using Finset.induction_on with
    | empty =>
      exact ⟨0,contDiff_const,fun i hi => False.elim (Finset.notMem_empty i hi)⟩
    | @insert i R hi ih =>
      obtain ⟨f,sf,g⟩ := ih
      obtain ⟨U,o,l,e⟩ := separate_patch c disj i
      obtain ⟨b,sb,_,tb,one⟩ := Area.cutoff (c i) o l
      refine ⟨fun y => f y + b y • (a i y - f y),sf.add (sb.smul ((s i).sub sf)),?_⟩
      intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl|inside
      · filter_upwards [one x hx] with y hy
        rw [hy,one_smul]
        abel
      have n : j ≠ i := fun e => hi (e ▸ inside)
      have z : x ∉ tsupport b := fun h => e j n hx (tb h)
      filter_upwards [g j inside x hx,notMem_tsupport_iff_eventuallyEq.mp z] with y h t
      rw [t,Pi.zero_apply,zero_smul,add_zero,h]
  obtain ⟨f,sf,g⟩ := pieces Finset.univ
  exact ⟨f,sf,fun i => g i (Finset.mem_univ _)⟩
end

variable {n j d : ℕ} {X Z : Set (Geo.Mat n)} {Y : Set (HSpace n)}
    {η θ : AmbientForm (Geo.Mat n) (j+1)}
    {γ : AmbientForm (Geo.Mat n) (j+2)}

def Pieces (X : Set (Geo.Mat n)) : Prop :=
  ∃ (m : ℕ) (D : Fin m → Set (Geo.Mat n)), X = ⋃ i, D i ∧
    (∀ i, ∃ d Y, SmoothProj n d Y ∧ D i = Geo.copy Y) ∧
    ∀ i j, i ≠ j → Disjoint (D i) (D j)

def Good (X : Set (Geo.Mat n)) (η : AmbientForm (Geo.Mat n) (j+1)) : Prop :=
  ∀ d Y, SmoothProj n d Y → Geo.copy Y ⊆ X → RotExact (Geo.copy Y) η

lemma Good.restrict (h : Good X η) (l : Z ⊆ X) : Good Z η :=
  fun d Y s e => h d Y s (e.trans l)

lemma Good.sub (h : Good X η) (k : Good X θ) : Good X (η-θ) :=
  fun d Y s e => (h d Y s e).sub (k d Y s e)

lemma RotExact.good (h : RotExact (Geo.copy Y) η) (s : SmoothProj n d Y) : Good (Geo.copy Y) η :=
  fun _ _ _ l => h.mono (Or.inr ⟨d,Y,s,rfl⟩) l

lemma Good.along (h : Good X η) (e : Here X θ η) : Good X θ := by
  intro d Y sy l
  exact (h d Y sy l).eq_along sy (Here.along (fun x hx => e x (l hx)))

lemma step_pieces (p : Pieces X) (s : ContDiff ℝ ∞ γ)
    (c : Here X (extDeriv γ) 0) (r : Good X γ) :
    ∃ u : AmbientForm (Geo.Mat n) (j+1),
      ContDiff ℝ ∞ u ∧ Good X u ∧ Here X (extDeriv u) γ := by
  obtain ⟨m,D,rfl,sm,disj⟩ := p
  have h (i) : IsCompact (D i) ∧ ∃ u : AmbientForm (Geo.Mat n) (j+1),
      ContDiff ℝ ∞ u ∧ Good (D i) u ∧ Here (D i) (extDeriv u) γ := by
    have l : D i ⊆ ⋃ j, D j := subset_iUnion _ _
    obtain ⟨k,Y,t,e⟩ := sm i
    rw [e] at l ⊢
    obtain ⟨a,b,f,q⟩ := step_primitive (Or.inr ⟨k,Y,t,rfl⟩) s
      (fun x hx => c x (l hx)) (r k Y t l)
    exact ⟨(Tube.compact t.1).image (embed n).continuous,a,b,f.good t,q⟩
  have cmp (i) := (h i).1
  choose a b f g using fun i => (h i).2
  obtain ⟨u,t,v⟩ := assemble_disjoint cmp disj (a:=a) b
  refine ⟨u,t,?_,?_⟩
  · intro d Y sy l
    have con : IsConnected (Geo.copy Y) := sy.2.1.image _ (embed n).continuous.continuousOn
    obtain ⟨i,z⟩ := connected_piece cmp disj con l
    exact ((f i).along (v i)) d Y sy z
  intro x hx
  obtain ⟨i,w⟩ := mem_iUnion.mp hx
  exact (Here.d (v i) x w).trans (g i x w)

lemma one_pieces {θ₁ : AmbientForm (Geo.Mat n) 1} (p : Pieces X)
    (s : ContDiff ℝ ∞ θ₁) (c : Here X (extDeriv θ₁) 0) (r : Good X θ₁) :
    ∃ u : AmbientForm (Geo.Mat n) 0, ContDiff ℝ ∞ u ∧ EqOn u 0 X ∧ Here X (extDeriv u) θ₁ := by
  obtain ⟨m,D,rfl,sm,disj⟩ := p
  have h (i) : IsCompact (D i) ∧ ∃ u : AmbientForm (Geo.Mat n) 0,
      ContDiff ℝ ∞ u ∧ EqOn u 0 (D i) ∧ Here (D i) (extDeriv u) θ₁ := by
    have l : D i ⊆ ⋃ j, D j := subset_iUnion _ _
    obtain ⟨k,Y,t,e⟩ := sm i
    rw [e] at l ⊢
    exact ⟨(Tube.compact t.1).image (embed n).continuous,step_one (Or.inr ⟨k,Y,t,rfl⟩) s
      (fun x hx => c x (l hx)) (r k Y t l)⟩
  choose a b f g using fun i => (h i).2
  obtain ⟨u,t,v⟩ := assemble_disjoint (fun i => (h i).1) disj (a:=a) b
  refine ⟨u,t,?_,?_⟩
  · intro x hx
    obtain ⟨i,w⟩ := mem_iUnion.mp hx
    exact (v i x w).eq_of_nhds.trans (f i w)
  intro x hx
  obtain ⟨i,w⟩ := mem_iUnion.mp hx
  exact (Here.d (v i) x w).trans (g i x w)

end Route04.ClosedCover03
end
end

section

noncomputable section
namespace Route04.ClosedCover03
open Set Function Filter Coeff OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology
open Wedge hiding Alt

variable {I : Type} {n r j : ℕ}
abbrev FormRow (I : Type) (n r j : ℕ) := Word I r → AmbientForm (Geo.Mat n) j
variable {Y : I → Set (Geo.Mat n)}

def der (f : FormRow I n r j) : FormRow I n r (j+1) := fun t => extDeriv (f t)

lemma der_cd {f : FormRow I n r j} (u : Smooth f) : Smooth (der f) :=
  fun t => cd_d (u t)

lemma delta_der {f : FormRow I n r j} (u : Smooth f) :
    der (delta r f) = delta r (der f) := by
  funext t
  have p := delta_relation (fun a b => ContDiff ℝ ∞ a ∧ extDeriv a=b)
    (P:=fun _ => True) f (der f)
    (fun z _ => ⟨u z,rfl⟩) t (fun _ => trivial)
    (dif:=by
      rintro a b c d ⟨s,rfl⟩ ⟨w,rfl⟩
      exact ⟨s.sub w,d_sub s w⟩)
  exact p.2

lemma der_twice {f : FormRow I n r j} (u : Smooth f) : der (der f) = 0 :=
  funext fun t => extDeriv_extDeriv (u t) (by simp; decide)

lemma der_sub {f g : FormRow I n r j} (u : Smooth f) (v : Smooth g) :
    der (f-g) = der f-der g := funext fun t => d_sub (u t) (v t)

lemma near_der {f g : FormRow I n r j} (e : Near Y f g) : Near Y (der f) (der g) :=
  fun t => Here.d (e t)

lemma next_closed {f : FormRow I n r (j+1)} {u : FormRow I n r j}
    (z : Near Y (delta r f) 0) (s : Smooth u) (e : Near Y (der u) f) :
    Near Y (der (delta r u)) 0 := by
  rw [delta_der s]
  exact fun t x hx => (near_delta e t x hx).trans (z t x hx)

lemma patch_mono (Y : I → Set (Geo.Mat n)) {q : ℕ} {s : Word I r} {t : Word I q}
    (h : ∀ i, patch Y s ⊆ Y (t i)) : patch Y s ⊆ patch Y t :=
  fun _ y => ⟨y.1,fun i => h i y⟩

lemma next_rotated
    {f : FormRow I n r (j+1)} (e : ∀ t, Good (patch Y t) (f t))
    (s : Word I (r+1)) : Good (patch Y s) (delta r f s) := by
  exact delta_relation (fun a _ => Good (patch Y s) a)
    (fun _ _ _ _ k l => k.sub l) (fun i => patch Y s ⊆ Y i) f f
    (fun t h => (e t).restrict (patch_mono Y h)) s (fun i _ x => x.2 i)

lemma zero_delta_scalar {f : FormRow I n r 0} (e : ∀ t, EqOn (f t) 0 (patch Y t))
    (s : Word I (r+1)) {x} (hx : x ∈ patch Y s) : delta r f s x = 0 := by
  exact delta_relation (fun a _ => a x=0)
    (fun a _ b _ k l => by rw [Pi.sub_apply,k,l,sub_self])
    (fun i => x ∈ Y i) f f (fun t h => e _ (show x ∈ patch Y t from ⟨hx.1,h⟩)) s hx.2

variable [Fintype I]

/-- Every closed positive-degree row with rotated-exact restrictions admits
a primitive which is a Čech cocycle near the intersections. -/
theorem solve (c : ∀ i, IsCompact (Y i))
    (p : ∀ r, ∀ s : Word I (r+1), Pieces (patch Y s))
    {f : FormRow I n (r+1) (j+1)}
    (h : Smooth f) (z : Near Y (delta (r+1) f) 0)
    (d : Near Y (der f) 0) (e : ∀ t, Good (patch Y t) (f t)) :
    ∃ u : FormRow I n (r+1) j, Smooth u ∧ Near Y (der u) f ∧ Near Y (delta (r+1) u) 0 := by
  induction j generalizing r with
  | zero =>
    choose a b g k using fun t => one_pieces (p r t) (h t) (d t) (e t)
    refine ⟨a,b,k,?_⟩
    have y := next_closed z (u:=a) b k
    intro s x hx
    exact constant_zero (smooth_delta (u:=a) b s) (y s x hx) (zero_delta_scalar g s hx)
  | succ j ih =>
    choose a b g k using fun t => step_pieces (p r t) (h t) (d t) (e t)
    have y := next_closed z (u:=a) b k
    have l := next_rotated (Y:=Y) (f:=a) g
    have square : Near Y (delta (r+2) (delta (r+1) a)) 0 := by
      rw [delta_twice]
      intro t x hx
      exact Filter.EventuallyEq.rfl
    obtain ⟨w,v,ew,zw⟩ := ih (smooth_delta (u:=a) b) square y l
    obtain ⟨u,k',eu⟩ := contract c v zw
    have su := der_cd k'
    refine ⟨a-der u,fun t => (b t).sub (su t),?_,?_⟩
    · rw [der_sub (f:=a) b su,der_twice k',sub_zero]
      exact k
    rw [delta_sub,← delta_der k']
    intro t x hx
    have same := (near_der eu t x hx).trans (ew t x hx)
    filter_upwards [same] with y hy
    rw [Pi.sub_apply,Pi.sub_apply,hy,sub_self]
    rfl

theorem primitive (c : ∀ i, IsCompact (Y i))
    (p : ∀ r, ∀ s : Word I (r+1), Pieces (patch Y s))
    {a : AmbientForm (Geo.Mat n) (j+1)}
    (h : ContDiff ℝ ∞ a) (d : Here (⋃ i, Y i) (extDeriv a) 0)
    (e : ∀ i, Good (Y i) a) :
    ∃ u : AmbientForm (Geo.Mat n) j, ContDiff ℝ ∞ u ∧ Here (⋃ i, Y i) (extDeriv u) a := by
  let f : FormRow I n 1 (j+1) := fun _ => a
  have eq (s : Word I 1) : patch Y s = Y (s 0) := by
    ext x
    exact ⟨fun h => h.2 0,fun h => ⟨⟨s 0,h⟩,fun i => by rwa [Subsingleton.elim i 0]⟩⟩
  have z : Near Y (delta 1 f) 0 := by
    intro s x hx
    change a-a =ᶠ[𝓝 x] 0
    rw [sub_self]
  have hf : Smooth f := fun _ => h
  have df : Near Y (der f) 0 := fun _ x hx => d x (mem_iUnion.mpr hx.1)
  have ef : ∀ t, Good (patch Y t) (f t) := by
    intro t
    rw [eq]
    exact e (t 0)
  obtain ⟨b,db,bf,zb⟩ := solve c p hf z df ef
  obtain ⟨u,k,g⟩ := contract c db zb
  let nil : Word I 0 := fun j => Fin.elim0 j
  refine ⟨u nil,k nil,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have m : x ∈ patch Y (put i nil) := by rwa [eq,put_zero]
  have l := near_der g (put i nil) x m
  change extDeriv (u (rest (put i nil))) =ᶠ[𝓝 x] extDeriv (b (put i nil)) at l
  rw [rest_put] at l
  exact l.trans (bf (put i nil) x m)

end Route04.ClosedCover03
end
end

section

-- Open-prism and approximation arguments from @William7743 #400093, Apache-2.0.
-- OpenPrism
section
open VerifiedStokes OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace ClosedCoverApprox03
open CategoryTheory VerifiedStokes.W863SingularHomology VerifiedStokes.W863PrismTransport
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863PrismCoordinates
open VerifiedStokes.W863NaturalCylinder VerifiedStokes.W863VertexRounding
open VerifiedStokes.W863SmallRepresentatives VerifiedStokes.W863SimplexInterior
open VerifiedStokes.W863SupportClasses VerifiedStokes.W863RegisteredSubdivision
open VerifiedStokes.W863SmallChains VerifiedStokes.SmoothReduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X U V : Set E} {j : ℕ}

omit [NormedSpace ℝ E] in
theorem enlarge {a : Chain j E} (hx : ChainIn X a) (sub : X ⊆ U) : ChainIn U a :=
  fun s h t => sub (hx s h t)

theorem stays_open {p q : ℕ} {X : Set E} {δ : ℝ} (R : E → E) (hR : Continuous R)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ U)
    (s b : Simplex p E) (inside : ∀ t, s t ∈ X) (close : ∀ t, dist (b t) (s t) < δ)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    ∀ t, simplex R hR s b v time t ∈ U := by
  intro t
  let z := _root_.stdSimplex.map v t
  let a := _root_.stdSimplex.map time t
  exact tube (s z) (inside z) (b z) (close z) (a.val 1) ⟨a.property.1 1, _root_.stdSimplex.le_one a 1⟩

theorem prism_open {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ U)
    (a : Chain j E) (hx : ChainIn X a)
    (small : ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2) :
    let q := rounded c Q R j a
    let P := prism (homotopy (transform c Q) R R.continuous) j a
    ChainIn U q ∧ ChainIn U P ∧ (IsCycle a → boundary j P = a - q) := by
  let A := transform c Q
  let H := homotopy A R R.continuous
  let z := rounded c Q R j a
  have approximates (s : Simplex j E) (hs : s ∈ a.support) :
      ∀ x, dist (A.obj s x) (s x) < δ :=
    close c Q near s (hx s (Finsupp.mem_support_iff.mp hs)) (small s hs)
  have inside : ChainIn U z := by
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
  have in_prism : ChainIn U (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R R.continuous i s]
    exact stays_open R R.continuous tube s (A.obj s) (hx s (Finsupp.mem_support_iff.mp hs))
      (approximates s hs) (spatial i) (temporal i)
  exact ⟨inside,in_prism,fun hz => (boundary_on_cycle H a hz).trans
    (congrArg₂ (fun u v : Chain j E => u-v) zero_end one_end)⟩

theorem compare_open {ι : Type} (sub : X ⊆ U) (c : ι → E) (Q : E → ι) (R : C(E,E))
    (hr : ContDiff ℝ ∞ R) (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ U)
    (m : ℕ) (a : Chain j E) (hx : ChainIn X a) (hz : IsCycle a)
    (small : controlled δ (((subdivision j)^[m]) a)) :
    let q := rounded c Q R j (((subdivision j)^[m]) a)
    ChainIn U q ∧ IsSmoothChain q ∧ IsCycle q ∧
      ∃ b : Chain (j+1) E, ChainIn U b ∧ (IsSmoothChain a → IsSmoothChain b) ∧
        boundary j b = a - q := by
  classical
  let u := ((subdivision j)^[m]) a
  let q := rounded c Q R j u
  let P := prism (homotopy (transform c Q) R R.continuous) j u
  obtain ⟨hi,hP,hb⟩ := prism_open c Q R fixed near tube u (iterate_inside m a hx) small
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
    b+P,(mem_supportedChains U _).mp (Submodule.add_mem _ ((mem_supportedChains U _).mpr (enlarge ib sub))
      ((mem_supportedChains U _).mpr hP)),fun ha => ?_,?_⟩
  · exact (mem_smooth _).mp (Submodule.add_mem _ ((mem_smooth _).mpr (sb ha))
      ((mem_smooth _).mpr (smooth_prism c Q R hr (smooth_iterate m ha))))
  · rw [map_add,eb,e]
    change a - u + (u - q) = a - q
    abel

end ClosedCoverApprox03
end
end

-- OpenApproximation
section
open VerifiedStokes OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace ClosedCoverApprox03
open CategoryTheory VerifiedStokes.W863SingularHomology VerifiedStokes.W863PrismTransport
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863PrismCoordinates
open VerifiedStokes.W863NaturalCylinder VerifiedStokes.W863VertexRounding
open VerifiedStokes.W863SmallRepresentatives VerifiedStokes.W863SimplexInterior
open VerifiedStokes.W863SupportClasses VerifiedStokes.W863RegisteredSubdivision
open VerifiedStokes.W863SmallChains VerifiedStokes.SmoothReduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X U V : Set E} {j : ℕ}

open Metric

omit [NormedSpace ℝ E] in
theorem carrier (a : Chain j E) (ha : ChainIn U a) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ChainIn K a := by
  let K := ⋃ s ∈ (↑a.support : Set (Simplex j E)), Set.range s
  refine ⟨K,a.support.finite_toSet.isCompact_biUnion
    (fun s _ => isCompact_range s.continuous),?_,?_⟩
  · intro x hx
    obtain ⟨s,hs,t,rfl⟩ := mem_iUnion₂.mp hx
    exact ha s (Finsupp.mem_support_iff.mp hs) t
  intro s hs t
  exact mem_iUnion₂.mpr ⟨s,Finsupp.mem_support_iff.mpr hs,t,rfl⟩

theorem blend_tube (c : IsCompact X) (o : IsOpen U) (sub : X ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ X, ∀ y : E, dist y x < δ →
      ∀ t ∈ Icc (0:ℝ) 1, blend t x y ∈ U := by
  obtain ⟨δ,hδ,h⟩ := c.exists_cthickening_subset_open o sub
  exact ⟨δ,hδ,fun x hx y hy t ht =>
    h (mem_cthickening_of_dist_le _ _ _ _ hx ((dist_blend ht x y).trans hy.le))⟩

theorem smooth_near (o : IsOpen U) {a : Chain j E} (hx : ChainIn U a) (hz : IsCycle a) :
    ∃ b : Chain j E, ChainIn U b ∧ IsSmoothChain b ∧ IsCycle b ∧
      ∃ p : Chain (j+1) E, ChainIn U p ∧ boundary j p = a - b := by
  obtain ⟨K,c,sub,h⟩ := carrier a hx
  obtain ⟨δ,hδ,tube⟩ := blend_tube c o sub
  obtain ⟨m,hm⟩ := eventually_diameter a (half_pos hδ)
  have ne : ∀ x ∈ K, dist (id (id x)) x < δ / 2 :=
    fun x _ => (dist_self x).trans_lt (half_pos hδ)
  obtain ⟨i,s,z,p,ip,_,eq⟩ := compare_open sub id id (ContinuousMap.id E) contDiff_id
    (fun _ _ => rfl) ne tube m a h hz (hm m le_rfl)
  exact ⟨_,i,s,z,p,ip,eq⟩
end ClosedCoverApprox03
end
end

noncomputable section
namespace Route04.ClosedCover03
open Set Function Filter MeasureTheory Area Geo Coeff OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
open Ka Harm Prism Weighted Cap PD
open Wedge hiding Alt

variable {n j d : ℕ} {Y Z : Set (HSpace n)} {q : RatRows (HSpace n) (j+1)}
    {a : AmbientForm (Geo.Mat n) (j+1)} {b : AmbientForm (Geo.Mat n) j}
    {c : Chain (j+1) (HSpace n)} {I : Type}

lemma vanishes_near (N : Projector (Geo.copy Y)) (k : Kills Y q)
    (r : Kg.Rep Y a (cx q)) (l : Z ⊆ Y)
    (e : Here (Geo.copy Z) (extDeriv b) (drag N.T.r a)) (sb : ContDiff ℝ ∞ b)
    (i : ChainIn Z c) (z : IsCycle c) : q c = 0 := by
  let U := collar N ∩ interior {x | extDeriv b x = drag N.T.r a x}
  have op : IsOpen U := isOpen_interior.inter isOpen_interior
  have inc : Geo.copy Z ⊆ U := fun x h =>
    ⟨holds N (image_mono l h),mem_interior_iff_mem_nhds.mpr (e x h)⟩
  let g : C(Geo.Mat n,Geo.Mat n) := ⟨N.T.r,N.T.smooth.continuous⟩
  let f : C(Geo.Mat n,HSpace n) := ⟨(embed n).symm ∘ N.T.r,
    (embed n).symm.continuous.comp N.T.smooth.continuous⟩
  have sf : ContDiff ℝ ∞ f := (embed n).symm.contDiff.comp N.T.smooth
  have fy : MapsTo f U Y := fun _ h => copy_symm (maps N h.1)
  have ee : ∀ x ∈ Z, f (Kg.pack n x) = (ContinuousMap.id _) x := by
    intro x hx
    change (embed n).symm (N.T.r (embed n x)) = x
    rw [N.T.fix _ (copy_emb (l hx)),ContinuousLinearEquiv.symm_apply_apply]
  have ix : ChainIn U (act (j+1) (Kg.pack n) c) :=
    act_in (f:=Kg.pack n) (fun _ m => inc (copy_emb m)) i
  obtain ⟨y,iy,sy,zy,w,iw,ew⟩ :=
    ClosedCoverApprox03.smooth_near op ix (act_cycle _ z)
  have x : Fills Y (c - act (j+1) f y) := by
    refine ⟨act _ f w,act_in fy iw,?_⟩
    rw [act_boundary,ew,map_sub,act_comp (Kg.pack n) f (ContinuousMap.id _) ee i,
      Cylinder.identity _ (fun _ _ => rfl) i]
  rw [k.eq x]
  have d := r _ (act_in fy iy) (smooth_act (f:=f) sf sy) (act_cycle _ zy)
  have p : ∀ x ∈ U, Kg.pack n (f x) = g x := fun x _ => (embed n).apply_symm_apply _
  have eq : EqOn (extDeriv b) (drag N.T.r a) U := fun y hx =>
    (show y ∈ {x | extDeriv b x = drag N.T.r a x} from interior_subset hx.2)
  rw [Kg.read_embed _ (smooth_act (f:=f) sf sy),act_comp f (Kg.pack n) g p iy,
    read_act (f:=g) N.T.smooth a sy] at d
  change readForm (drag N.T.r a) y = (q (act (j+1) f y) : ℂ) at d
  change boundary j y = 0 at zy
  rw [← DR.read_local eq iy sy,← integral_stokes (contDiff_infty.mp sb 1) sy,
    zy,map_zero] at d
  exact_mod_cast d.symm

variable [Fintype I] {D : I → Set (HSpace n)} {k : ℕ}

theorem detects_component
    (s : SmoothProj n d Y)
    (sm : ∀ i, ∃ e, SmoothProj n e (D i)) (inside : ∀ i, D i ⊆ Y)
    (simple : ∀ r, ∀ t : Word I (r+1), Pieces (patch (fun i => Geo.copy (D i)) t))
    {q : RatRows (HSpace n) (k+2)} (kq : Kills Y q)
    {c : Chain (k+2) (HSpace n)} (i : ChainIn (⋃ i, D i) c) (z : IsCycle c) (nz : q c ≠ 0) :
    ∃ i, ∃ b : Chain (k+2) (HSpace n),
      ChainIn (D i) b ∧ IsSmoothChain b ∧ IsCycle b ∧ q b ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨W⟩ := Geo.space s
  obtain ⟨v⟩ := Geo.has_volume s
  let M := W.M
  let K := Kg.J s M
  obtain ⟨θ₁,hθ₁,A⟩ := Kg.choose s W v kq.cx
  change Harm.Harmonic W.M v.measure θ₁ at hθ₁
  let α := drag M.T.r θ₁
  have smooth : ContDiff ℝ ∞ α := cd_drag M.T.smooth hθ₁.smooth
  have tg : Along (Geo.copy Y) α θ₁ := along_of M (fun _ hx => pull_back hx M θ₁)
  have rep : Kg.Rep Y α (cx q) := A.congr (N:=M) (fun _ hx => (tg M hx).symm)
  let G := fun i => Geo.copy (D i)
  have comp (i : I) : IsCompact (G i) := by
    obtain ⟨_,g⟩ := sm i
    exact (Tube.compact g.1).image (embed n).continuous
  have le : (⋃ i, D i) ⊆ Y := iUnion_subset inside
  have cp : Geo.copy (⋃ i, D i) = ⋃ i, G i := by simp only [Geo.copy,image_iUnion,G]
  have dz : Here (⋃ i, G i) (extDeriv α) 0 := by
    rw [← cp]
    intro x hx
    have H : Along (Geo.copy Y) (extDeriv θ₁) 0 := by
      apply along_of M
      intro y hy
      exact (hθ₁.closed y hy).trans (map_zero (plug (M.p y))).symm
    change extDeriv (drag M.T.r θ₁) =ᶠ[𝓝 x] 0
    rw [d_drag M.T.smooth hθ₁.smooth]
    filter_upwards [isOpen_interior.mem_nhds (holds M (image_mono le hx))] with y hy
    exact retract_zero M H hy
  have cl : Along (Geo.copy Y) (extDeriv (turnForm α)) 0 := by
    have f : Harm.Closed M (turnForm α) := by
      apply Harm.Closed.congr (K.cd_spin hθ₁.smooth) (turn_cd smooth)
        (K.spin_harmonic W v (v.positive W.atlas) hθ₁)
      intro x hx
      exact (TwoDifferentials03.spin_tan K θ₁ _ hx).trans
        ((intrinsic s M _ x).symm.trans (turn_congr s tg M hx).symm)
    apply along_of M
    intro x hx
    exact (f x hx).trans (map_zero (plug (M.p x))).symm
  have e (u : I) : Good (G u) α := by
    obtain ⟨_,su⟩ := sm u
    refine RotExact.good ?_ su
    apply start_exact su smooth (cl.restrict M (image_mono (inside u)))
    apply (rep.restrict (inside u)).copy_zero
    intro a ha sa za
    change (q a : ℂ) = 0
    rw [h u a ha sa za,Rat.cast_zero]
  obtain ⟨u,su,du⟩ := primitive comp simple smooth dz e
  rw [← cp] at du
  exact nz (vanishes_near M kq A le du su i z)

end Route04.ClosedCover03
end
end

section

/-!
The real part of the period descends through all continuous boundaries.
The analytic detection result only uses rational rows. A left inverse
of the rational scalar inclusion suffices since only smooth cycles are
compared with the actual real period.
-/
noncomputable section
open OMA.S_wp_hodge_conjecture Route04
open Route04.Ka Route04.Geo Set Route04.Cap Route04.Prism Route04.Weighted Route04.PD
open scoped Classical

theorem rational_row03 {n d j : ℕ} {X : Set (HSpace n)}
    (s : SmoothProj n d X) (η : AmbientForm (HSpace n) j)
    (sm : ContDiff ℝ 1 η)
    (cl : ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ u ∈ U, ∀ v,
      extDeriv η (projPt (g u)) ((fderiv ℝ (fun y => projPt (g y)) u) ∘ v) = 0)
    (rat : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v →
      ∃ t : ℚ, (t : ℝ) = (period η v).re) :
    ∃ q : RatRows (HSpace n) j, Kills X q ∧
      ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → (q c : ℝ) = (period η c).re := by
  obtain ⟨L,k,e⟩ := VerifiedStokes.PeriodDescent.extension n d j X s η sm cl
  let inc : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  have inj : Function.Injective inc := by
    intro x y h
    apply Rat.cast_injective (α := ℝ)
    exact h
  obtain ⟨p,l⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let R : ℂ →ₗ[ℚ] ℝ := Complex.reCLM.toLinearMap.restrictScalars ℚ
  refine ⟨p.comp (R.comp L),?_,?_⟩
  · intro b ib
    rw [LinearMap.comp_apply,LinearMap.comp_apply,k _ ib,map_zero,map_zero]
  intro c ic sc zc
  obtain ⟨w,h⟩ := rat c ic sc zc
  change ((p (L c).re : ℚ) : ℝ) = _
  rw [e c ic sc zc,← h]
  exact congrArg (fun x : ℚ => (x : ℝ)) (show p (inc w) = w from LinearMap.congr_fun l w)

end
end

section

noncomputable section
open OMA.S_wp_hodge_conjecture Route04 Route04.ClosedCover03
open Route04.Ka Route04.Geo Set Route04.Cap Route04.Prism Route04.Weighted Route04.PD
open scoped Classical

set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1.H4 := by
  intro n N s k T X hk st sx r D inc sm meet F ft f sf η cd cl rat a ia za y iy sy zy nz b
  obtain ⟨q,kq,agree⟩ := rational_row03 sx η cd cl rat
  have non : q (f a) ≠ 0 := by
    obtain ⟨v,iv,ev⟩ := b
    have e := kq _ iv
    rw [ev,map_sub,sub_eq_zero] at e
    intro z
    apply nz
    rw [← agree y iy sy zy,← e,z,Rat.cast_zero]
  have kf : Kills T (q.comp f) := by
    intro c ic
    change q (act (2*k) F (boundary (2*k) c)) = 0
    rw [← act_boundary]
    exact kq _ (act_in ft ic)
  have p (u : ℕ) (t : Word (Fin r) (u+1)) :
      Pieces (patch (fun i => Geo.copy (D i)) t) := by
    have e : patch (fun i => Geo.copy (D i)) t = Geo.copy (⋂ i, D (t i)) := by
      ext x
      constructor
      · intro hx
        refine ⟨(embed n).symm x,mem_iInter.mpr ?_,(embed n).apply_symm_apply _⟩
        exact fun i => copy_symm (hx.2 i)
      rintro ⟨y,hy,rfl⟩
      have l (i) := copy_emb (mem_iInter.mp hy i)
      exact ⟨⟨t 0,l 0⟩,l⟩
    obtain ⟨m,A,b,v,w⟩ := meet u t
    rw [e,b]
    refine ⟨m,fun i => Geo.copy (A i),?_,?_,?_⟩
    · simp only [Geo.copy,image_iUnion]
    · intro a
      obtain ⟨u,su⟩ := v a
      exact ⟨u,A a,su,rfl⟩
    intro a b ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (w a b ne) (copy_symm hx) (copy_symm hy)
  obtain ⟨i,u,iu,su,zu,hit⟩ : ∃ i, ∃ u : Chain (2*k) (HSpace n),
      ChainIn (D i) u ∧ IsSmoothChain u ∧ IsCycle u ∧ q (f u) ≠ 0 := by
    cases k with
    | zero => omega
    | succ j =>
      exact detects_component (k:=2*j) st (fun i => ⟨s,sm i⟩) inc p
        (q:=q.comp f) kf ia za non
  refine ⟨i,u,iu,su,zu,?_⟩
  have iz : ChainIn X (f u) := act_in (f:=F) ft (MV.enlarge iu (inc i))
  rw [← agree (f u) iz (sf i u iu su) (act_cycle F zu)]
  exact_mod_cast hit

end
end
