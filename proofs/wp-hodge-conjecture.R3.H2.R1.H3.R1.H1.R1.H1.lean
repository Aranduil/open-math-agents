import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1

-- Step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H1
-- Credit: @William7743

/-!
# Growth of the total rational Hodge rank

Fix a point in X. A face of a Segre power lets some coordinates range
over X and fixes all others at that point. The fundamental cycle of a
face is Hodge by restriction of tests along holomorphic tangent maps.
The retraction onto that face sends the other faces of the same dimension
into lower-dimensional smooth projective varieties when the dimension
of X is positive. Projecting a relation and using vanishing of homology
above the real dimension therefore proves independence. In dimension
zero the full space alone supplies positivity.

For the upper bound use ordinary rational homology. A graded basis with
b elements gives b^m coordinates on the power by the chain-level
Künneth argument. For each k the rational Hodge subspace injects into
the coordinates of degree 2*k, and these sets of coordinates are disjoint.
See R03Layer.Faces and OMA.solution.

Statement by @Hennyrick and previous reductions by @zxcipo753, @Falcury
and @William7743. The individual geometric and topological arguments
below are adapted from #398122 by @William7743, including contributions
by @vavo, @tharunekam, @AnilAlapati, @matthewalbert-tech, @Baseball6438
and the authors credited inline. The quotient comparison uses the
companion reduction for R3.H2.R1.H3.R1.H2. The lemmas used here are
proved below from the registered import. Apache-2.0.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3b5b1c81c13cccbabbe89e7ff89376961606159f/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R1.H2.R1.H2.lean

noncomputable section

namespace R03Layer.Barrier

section
open Set Function Filter
open scoped Classical Topology
variable {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
  {S D : Set T} {x y z : T} {f : T → ℝ} {t : ℝ}

def Link (S : Set T) (x y : T) :=
  ∃ K : Set T, IsCompact K ∧ IsPreconnected K ∧ K ⊆ S ∧ x ∈ K ∧ y ∈ K

lemma Link.symm : Link S x y → Link S y x := by
  rintro ⟨K,h,c,s,a,b⟩
  exact ⟨K,h,c,s,b,a⟩

lemma Link.trans : Link S x y → Link S y z → Link S x z := by
  rintro ⟨K,h,c,s,a,b⟩ ⟨L,g,d,t,e,f⟩
  exact ⟨K ∪ L,h.union g,IsPreconnected.union y b e c d,union_subset s t,Or.inl a,Or.inr f⟩

lemma Link.map {V : Set U} (l : Link S x y) {u : T → U}
    (cu : ContinuousOn u S) (sub : MapsTo u S V) : Link V (u x) (u y) := by
  obtain ⟨K,h,c,s,a,b⟩ := l
  exact ⟨u '' K,h.image_of_continuousOn (cu.mono s),c.image _ (cu.mono s),
    (image_mono s).trans sub.image_subset,mem_image_of_mem _ a,mem_image_of_mem _ b⟩
end

section
open Set Function Filter Metric
open scoped Classical Topology

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x v : E} {K : Set E} {t : ℝ}

lemma uniform_near {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {x : A} {S : Set B} {P : A × B → Prop} (compact : IsCompact S)
    (hp : ∀ b ∈ S, ∀ᶠ p in 𝓝 (x,b), P p) :
    ∀ᶠ y in 𝓝 x, ∀ b ∈ S, P (y,b) := by
  have sub : {x} ×ˢ S ⊆ interior {q | P q} := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain rfl := mem_singleton_iff.mp ha
    exact mem_interior_iff_mem_nhds.mpr (hp b hb)
  obtain ⟨U,V,ou,_,hx,sv,h⟩ := generalized_tube_lemma isCompact_singleton compact
    isOpen_interior sub
  filter_upwards [ou.mem_nhds (hx (mem_singleton x))] with y hy b hb
  exact interior_subset (h (show (y,b) ∈ U ×ˢ V from ⟨hy,sv hb⟩))
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x y : E} {K S U : Set E} {δ : ℝ}

lemma link_convex (c : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S) : Link S x y := by
  refine ⟨segment ℝ x y,?_,(convex_segment x y).isPreconnected,c.segment_subset hx hy,
    left_mem_segment _ _ _,right_mem_segment _ _ _⟩
  rw [← Path.range_segment]
  exact isCompact_range (Path.segment x y).continuous
end
end
end R03Layer.Barrier
end

section

namespace VerifiedStokes

namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

-- Source: @William7743, https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
-- Credit: @William7743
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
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
end W863SimplexInterior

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

/-- The family is fixed in degree j and independent of the input chain. -/
noncomputable def templates (j : ℕ) (c : ι → E) (R : C(E,E)) : Finset (Simplex j E) := by
  classical
  exact (Finset.univ : Finset (Fin (j+1) → ι)).image (fun v => R.comp (affineSimplex (c ∘ v)))

theorem mem_templates {j : ℕ} (c : ι → E) (Q : E → ι) (R : C(E,E)) (s : Simplex j E) :
    R.comp ((transform c Q).obj s) ∈ templates j c R := by
  classical
  exact Finset.mem_image.mpr ⟨labels Q s, Finset.mem_univ _, rfl⟩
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

namespace R03Layer
open scoped NNReal ENNReal Topology
open Set Metric Filter
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem dimH_by_pointwise_bound {f : E → F} {U : Set E}
    (df : ∀ x ∈ U, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ c * ‖y - x‖) :
    dimH (f '' U) ≤ Module.finrank ℝ E := by
  let r (j : ℕ) := 1 / ((j:ℝ) + 1)
  let S (p : ℕ × ℕ) := {x : E | ∀ y : E, dist y x < r p.2 →
    dist (f y) (f x) ≤ (p.1:ℝ) * dist y x}
  have cover : f '' U ⊆ ⋃ p : ℕ × ℕ, f '' S p := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨c,hc⟩ := df x hx
    obtain ⟨n,hn⟩ := exists_nat_gt c
    obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hc
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.mpr ⟨(n,j),x,?_,rfl⟩
    intro y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact (h (show y ∈ ball x δ from hy.trans hj)).trans
      (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
  apply (dimH_mono cover).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro p
  have le : dimH (S p) ≤ Module.finrank ℝ E :=
    (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank E)
  apply le_trans _ le
  apply dimH_image_le_of_locally_lipschitzOn
  intro x _
  have pos : 0 < r p.2 / 2 := by dsimp [r]; positivity
  refine ⟨(p.1:ℝ≥0),ball x (r p.2/2) ∩ S p,
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x pos)) self_mem_nhdsWithin,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have a := mem_ball.mp hy.1
  have b := mem_ball.mp hz.1
  have yz : dist y z < r p.2 := by
    have t := dist_triangle y x z
    rw [dist_comm x z] at t
    linarith
  simpa only [NNReal.coe_natCast] using hz.2 y yz

theorem dimH_differentiable [NormedSpace ℂ E] [NormedSpace ℂ F] {f : E → F} {U : Set E}
    (df : ∀ x ∈ U, DifferentiableAt ℂ f x) :
    dimH (f '' U) ≤ Module.finrank ℝ E :=
  dimH_by_pointwise_bound fun x hx => (df x hx).isBigO_sub.bound
end R03Layer
end

noncomputable section

namespace R03Layer.Incidence
open OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators
variable {n d : ℕ}

abbrev Rows (n d : ℕ) := Fin (d+1) → Fin (n+1) → ℂ

abbrev Parameters (n d : ℕ) := HChartSpace d × (Fin (d+1) → Fin n → ℂ)

abbrev Lift (n d : ℕ) := HChartSpace d → Fin (n+1) → ℂ

def badRows (g : Lift n d) (j : Fin (n+1)) (p : Parameters n d) : Rows n d :=
  fun l => Fin.insertNth (α := fun _ => ℂ) j
    (-(∑ t, p.2 l t * g p.1 (j.succAbove t)) / g p.1 j) (p.2 l)

def badDomain (g : Lift n d) (U : Set (HChartSpace d)) (j : Fin (n+1)) :
    Set (Parameters n d) := {p | p.1 ∈ U ∧ g p.1 j ≠ 0}

lemma parameter_drop (n d : ℕ) : Module.finrank ℝ (Parameters n d) + 2 =
    Module.finrank ℝ (Rows n d) := by
  simp [Parameters,HChartSpace,Rows,Module.finrank_prod,Module.finrank_pi_fintype,
    Complex.finrank_real_complex]
  ring

lemma hit {g : Lift n d} {U : Set (HChartSpace d)} (j : Fin (n+1))
    (M : Rows n d) {u : HChartSpace d} (hu : u ∈ U) (nz : g u j ≠ 0)
    (zero : ∀ l, ∑ i, M l i * g u i = 0) :
    M ∈ badRows g j '' badDomain g U j := by
  let p : Parameters n d := (u,fun l t => M l (j.succAbove t))
  refine ⟨p,⟨hu,nz⟩,?_⟩
  funext l
  apply funext
  rw [Fin.forall_iff_succAbove j]
  constructor
  · rw [badRows,Fin.insertNth_apply_same]
    apply (div_eq_iff nz).mpr
    have h := zero l
    rw [Fin.sum_univ_succAbove _ j] at h
    exact (eq_neg_of_add_eq_zero_left h).symm
  · intro t
    rw [badRows,Fin.insertNth_apply_succAbove]

lemma derivative {g : Lift n d} {U : Set (HChartSpace d)} (j : Fin (n+1))
    (op : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (p : Parameters n d) (hp : p ∈ badDomain g U j) :
    DifferentiableAt ℂ (badRows g j) p := by
  have h : DifferentiableAt ℂ g p.1 := (hg p.1 hp.1).differentiableAt (op.mem_nhds hp.1)
  have h' (a : Fin (n+1)) : DifferentiableAt ℂ (fun q : Parameters n d => g q.1 a) p :=
    differentiableAt_pi.mp (h.comp p differentiableAt_fst) a
  apply differentiableAt_pi.mpr
  intro l
  apply differentiableAt_pi.mpr
  rw [Fin.forall_iff_succAbove j]
  constructor
  · simp only [badRows,Fin.insertNth_apply_same,div_eq_mul_inv]
    refine DifferentiableAt.fun_mul ?_ ((h' j).inv hp.2)
    apply DifferentiableAt.fun_neg
    apply DifferentiableAt.fun_sum
    intro i _
    exact DifferentiableAt.fun_mul (by fun_prop) (h' _)
  · intro t
    simp only [badRows,Fin.insertNth_apply_succAbove]
    fun_prop
end R03Layer.Incidence
end

noncomputable section

namespace R03Layer.Secants
open OMA.S_wp_hodge_conjecture Incidence Set Function
open VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
open scoped Classical BigOperators ENNReal Topology ContDiff
variable {n d k : ℕ} {X : Set (HSpace n)}

theorem atlas (sm : SmoothProj n d X) :
    ∃ C : Finset (Data d X), ∀ x ∈ X, ∃ c ∈ C, x ∈ c.V := by
  have cover : X ⊆ ⋃ c : Data d X, c.V := by
    intro x hx
    obtain ⟨c,hc⟩ := exists_center sm ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨c,by simpa only [hc] using c.base_mem⟩
  obtain ⟨S,hS⟩ := (W863ProjectiveCompact.smoothProj_compact sm).elim_finite_subcover
    Data.V Data.openV cover
  refine ⟨S,?_⟩
  intro x hx
  obtain ⟨c,hc,xc⟩ := mem_iUnion₂.mp (hS hx)
  exact ⟨c,hc,xc⟩
end R03Layer.Secants
end

section

noncomputable section

namespace R03Layer
open MeasureTheory Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Topology Classical

section Pull
variable {n m k d j : ℕ}

-- Excerpts from @William7743, https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/reductions/wp-hodge-conjecture.R3.H2.R3.lean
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

lemma simplex_compute (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace n))
    (g : Param j → HSpace n) (hg : ∀ r : ℕ, ContDiff ℝ r g)
    (he : ∀ t : BarySimplex j, g (fun i => t.val i.succ) = s t) :
    simplexPeriod ω s =
      ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex j,
        ω (g x) (fun i => fderiv ℝ g x (Pi.single i (1:ℝ))) := by
  have hs : IsSmoothSimplex s := ⟨g,hg,he⟩
  have on : EqOn (simplexExtension s) g (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
    intro x hx
    let t : BarySimplex j :=
      ⟨Fin.cons (1 - ∑ i, x i) x, fun i => Fin.cases (sub_nonneg.mpr hx.2)
        (fun i => hx.1 i) i, by
          simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
          exact sub_add_cancel _ _⟩
    have e : (fun i : Fin j => t.val i.succ) = x := by
      funext i
      exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ i, x i) x i
    rw [simplexExtension,dif_pos hs]
    simpa only [e] using (hs.choose_spec.2 t).trans (he t).symm
  apply integral_congr_ae
  filter_upwards [inside_ae (n := j)] with x hx
  have germ : simplexExtension s =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx)
      fun _ h => on (interior_subset h)
  simp only [germ.eq_of_nhds,germ.fderiv_eq]
end Pull

-- Basic chain lemmas adapted from @matthewalbert-tech, R2.
theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

section Chains
variable {n m k r j : ℕ}

lemma coeff_in {E : Type} [TopologicalSpace E] {Y : Set E} {a : Chain j E}
    (q : ℚ) (h : ChainIn Y a) : ChainIn Y (q • a) := by
  intro s hs
  apply h
  intro e
  exact hs (by rw [Finsupp.smul_apply,e,smul_zero])

lemma coeff_cycle {E : Type} [TopologicalSpace E] {a : Chain j E}
    (q : ℚ) (h : IsCycle a) : IsCycle (q • a) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at h
    change boundary j (q • a) = 0
    rw [map_smul,h,smul_zero]

lemma smooth_space (m j : ℕ) (Z : Set (HSpace m)) :
    ∃ S : Submodule ℚ (Chain j (HSpace m)),
      ∀ v, v ∈ S ↔ ChainIn Z v ∧ IsSmoothChain v ∧ IsCycle v := by
  let S : Submodule ℚ (Chain j (HSpace m)) :=
    { carrier := {v | ChainIn Z v ∧ IsSmoothChain v ∧ IsCycle v}
      zero_mem' := ⟨OMA.R_wp_hodge_conjecture_R3.zero_in _ _, fun _ h => absurd rfl h, OMA.R_wp_hodge_conjecture_R3.zero_cycle _⟩
      add_mem' := by
        rintro a b ⟨ia,sa,za⟩ ⟨ib,sb,zb⟩
        refine ⟨chainIn_add ia ib,?_,?_⟩
        · intro s h
          by_cases t : a s = 0
          · exact sb _ (by simpa only [Finsupp.add_apply,t,zero_add] using h)
          · exact sa _ t
        · cases j with
          | zero => trivial
          | succ j =>
            change boundary j a = 0 at za
            change boundary j b = 0 at zb
            change boundary j (a+b) = 0
            rw [map_add,za,zb,zero_add]
      smul_mem' := by
        rintro q a ⟨ia,sa,za⟩
        refine ⟨coeff_in _ ia,?_,coeff_cycle _ za⟩
        intro s h
        exact sa _ (fun e => h (by rw [Finsupp.smul_apply,e,smul_zero])) }
  exact ⟨S,fun _ => Iff.rfl⟩

lemma boundary_space (n j : ℕ) (X : Set (HSpace n)) :
    ∃ D : Submodule ℚ (Chain j (HSpace n)),
      ∀ v, v ∈ D ↔ ∃ b, ChainIn X b ∧ boundary j b = v := by
  let D : Submodule ℚ (Chain j (HSpace n)) :=
    { carrier := {v | ∃ b, ChainIn X b ∧ boundary j b = v}
      zero_mem' := ⟨0,OMA.R_wp_hodge_conjecture_R3.zero_in _ _,map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨b,hb,rfl⟩ ⟨a,ha,rfl⟩
        exact ⟨b+a,chainIn_add hb ha,map_add _ _ _⟩
      smul_mem' := by
        rintro q _ ⟨b,hb,rfl⟩
        exact ⟨q • b,coeff_in q hb,map_smul _ _ _⟩ }
  exact ⟨D,fun _ => Iff.rfl⟩
end Chains

section InitialGeometry
open MvPolynomial

section Projective

-- @Baseball6438 and the point argument also considered by @AnilAlapati.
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

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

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

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]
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
end R03Layer
end
end

noncomputable section

namespace R03Layer.Secants
open OMA.S_wp_hodge_conjecture Function Set Filter
open scoped Classical Topology
variable {n d : ℕ} {z : Fin (n+1) → ℂ} {b : Fin (n+1)}
  {g : HChartSpace d → Fin (n+1) → ℂ} {u : HChartSpace d}

def normalize (b : Fin (n+1)) (x : HSpace n) : Fin (n+1) → ℂ :=
  fun j => x (j,b) / x (b,b)

lemma nonzero (hb : z b ≠ 0) : z ≠ 0 :=
  fun h => hb (congrFun h b)

lemma diag_ne (hb : z b ≠ 0) : projPt z (b,b) ≠ 0 :=
  div_ne_zero (mul_ne_zero hb (star_ne_zero.mpr hb)) (normSum_ne_zero' (nonzero hb))

lemma normalize_point (hb : z b ≠ 0) :
    normalize b (projPt z) = (z b)⁻¹ • z := by
  funext j
  simp only [normalize,projPt,Pi.smul_apply,smul_eq_mul]
  rw [div_div_div_cancel_right₀ (normSum_ne_zero' (nonzero hb)),
    mul_div_mul_right _ _ (star_ne_zero.mpr hb),div_eq_inv_mul]

lemma normalize_diff (hb : z b ≠ 0) : DifferentiableAt ℝ (normalize b) (projPt z) := by
  apply differentiableAt_pi.mpr
  intro j
  have ev (i l) : DifferentiableAt ℝ (fun x : HSpace n => x (i,l)) (projPt z) := by fun_prop
  simp only [normalize,div_eq_mul_inv]
  exact (ev j b).fun_mul ((ev b b).inv (diag_ne hb))

lemma radial_zero (nz : z ≠ 0) (a : ℂ) :
    fderiv ℝ projPt z (a • z) = 0 := by
  let s := fun x : ℂ => x • z
  have dp := (GeometricExtension.contDiffAt_projPt nz 1).differentiableAt one_ne_zero
  have ds := (hasFDerivAt_id (𝕜:=ℝ) (1:ℂ)).smul (hasFDerivAt_const z (1:ℂ) (𝕜:=ℝ))
  have he : projPt ∘ s =ᶠ[𝓝 (1:ℂ)] (fun _ => projPt z) := by
    filter_upwards [continuousAt_id.eventually_ne (show (1:ℂ) ≠ 0 from one_ne_zero)] with x hx
    exact projPt_smul z hx
  have dt : DifferentiableAt ℝ projPt (s 1) := by simpa [s] using dp
  have h := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ dt (show DifferentiableAt ℝ s 1 from ds.differentiableAt),
    fderiv_const_apply] at h
  have ht := DFunLike.congr_fun h a
  have e : fderiv ℝ s 1 = _ := ds.fderiv
  rw [ContinuousLinearMap.comp_apply,e] at ht
  change fderiv ℝ projPt ((1:ℂ) • z) ((1:ℂ) • (0 : Fin (n+1) → ℂ) + a • z) = 0 at ht
  simpa only [smul_zero,zero_add,one_smul] using ht

lemma only_radial (nz : z ≠ 0) {w} (ker : fderiv ℝ projPt z w = 0) :
    ∃ a : ℂ, w = a • z := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nz
  have dp := (GeometricExtension.contDiffAt_projPt nz 1).differentiableAt one_ne_zero
  have dn := (normalize_diff hb).hasFDerivAt.comp z dp.hasFDerivAt
  have de : DifferentiableAt ℝ (fun u : Fin (n+1) → ℂ => u b) z := by fun_prop
  have he : (fun u : Fin (n+1) → ℂ => u b • normalize b (projPt u)) =ᶠ[𝓝 z] id := by
    filter_upwards [de.continuousAt.eventually_ne hb] with u hu
    rw [normalize_point hu,smul_inv_smul₀ hu]
    rfl
  have ht := (de.hasFDerivAt.smul dn).congr_of_eventuallyEq he.symm
  have hv := DFunLike.congr_fun ht.fderiv.symm w
  rw [fderiv_id] at hv
  let a := fderiv ℝ (fun u : Fin (n+1) → ℂ => u b) z w
  change z b • ((fderiv ℝ (normalize b) (projPt z)) (fderiv ℝ projPt z w)) +
    a • normalize b (projPt z) = w at hv
  rw [ker,map_zero,smul_zero,zero_add,normalize_point hb,smul_smul] at hv
  exact ⟨_,hv.symm⟩

theorem radial_iff (dg : DifferentiableAt ℂ g u) (nz : g u ≠ 0) :
    Injective (fderiv ℝ (fun x => projPt (g x)) u) ↔
    ∀ v a, fderiv ℂ g u v + (a:ℂ) • g u = 0 → v = 0 := by
  have dp := (GeometricExtension.contDiffAt_projPt nz 1).differentiableAt one_ne_zero
  change Injective (fderiv ℝ (projPt ∘ g) u) ↔ _
  rw [injective_iff_map_eq_zero,fderiv_comp _ dp (dg.restrictScalars ℝ),dg.fderiv_restrictScalars ℝ]
  constructor
  · intro h v a hv
    apply h v
    change fderiv ℝ projPt (g u) (fderiv ℂ g u v) = 0
    rw [eq_neg_of_add_eq_zero_left hv,← neg_smul]
    exact radial_zero nz _
  intro h v hv
  obtain ⟨a,ha⟩ := only_radial nz (w:=fderiv ℂ g u v) hv
  exact h v (-a) (by rw [ha,neg_smul,add_neg_cancel])
end R03Layer.Secants
end

noncomputable section

namespace R03Layer.RegularLevel
open OMA.S_wp_hodge_conjecture Function Set Filter Module

section
open scoped Classical ContDiff Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

structure Slice (f : E → F) (m : ℕ) (x : E) where
  source : Set E
  domain : Set (HChartSpace m)
  param : HChartSpace m → E
  coord : E → HChartSpace m
  openSource : IsOpen source
  openDomain : IsOpen domain
  point : x ∈ source
  dc : ContDiff ℂ 1 coord
  dp : ∀ u ∈ domain, ContDiffAt ℂ 1 param u
  into : ∀ u ∈ domain, param u ∈ source ∧ f (param u) = 0
  left : ∀ u ∈ domain, coord (param u) = u
  right : ∀ y ∈ source, f y = 0 → coord y ∈ domain ∧ param (coord y) = y
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
variable {f : E → F} {x : E} {m : ℕ}
omit [FiniteDimensional ℂ F] in

lemma cut_dimension (D : E →L[ℂ] F) (onto : Surjective D)
    (dim : finrank ℂ E = finrank ℂ F + m) :
    finrank ℂ D.ker = m := by
  have h := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,dim] at h
  exact Nat.add_left_cancel h

theorem of_regular (df : ContDiffAt ℂ 1 f x) (zero : f x = 0)
    (onto : Surjective (fderiv ℂ f x)) (dim : finrank ℂ E = finrank ℂ F + m) :
    Nonempty (Slice f m x) := by
  let D := fderiv ℂ f x
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  let : CompleteSpace D.ker := FiniteDimensional.complete ℂ D.ker
  have hs : HasStrictFDerivAt f D x := df.hasStrictFDerivAt one_ne_zero
  have hD : D.range = ⊤ := LinearMap.range_eq_top.mpr onto
  have hc := D.ker_closedComplemented_of_finiteDimensional_range
  let φ := hs.implicitFunctionDataOfComplemented f D hD hc
  let e : HChartSpace m ≃L[ℂ] D.ker :=
    (LinearEquiv.ofFinrankEq (R:=ℂ) (M:=HChartSpace m) (M':=D.ker)
      (by rw [cut_dimension D onto dim]; simp [HChartSpace])).toContinuousLinearEquiv
  let I := φ.toOpenPartialHomeomorph
  let c : E → HChartSpace m := e.symm ∘ φ.rightFun
  let g : HChartSpace m → F × D.ker := fun a => (0,e a)
  let p : HChartSpace m → E := I.symm ∘ g
  have h0 : φ.prodFun φ.pt = (0,0) := by
    change (f x, Classical.choose hc (x-x)) = (0,0)
    rw [zero,sub_self,map_zero]
  have cent : I x = (0,0) := h0
  have hsrc : x ∈ I.source := φ.pt_mem_toOpenPartialHomeomorph_source
  have ct : (0,0) ∈ I.target := cent ▸ I.map_source hsrc
  have rc : ContDiff ℂ 1 φ.rightFun := by
    change ContDiff ℂ 1 (fun y => Classical.choose hc (y-x))
    exact (Classical.choose hc).contDiff.comp (contDiff_id.sub contDiff_const)
  have dc : ContDiff ℂ 1 c := e.symm.contDiff.comp rc
  have dg : ContDiff ℂ 1 g := contDiff_const.prodMk e.contDiff
  have dp : ContDiffAt ℂ 1 p 0 := by
    have h := φ.contDiffAt_implicitFunction (show ContDiffAt ℂ 1 φ.leftFun φ.pt from df)
      rc.contDiffAt one_ne_zero
    rw [h0] at h
    have q : ContDiffAt ℂ 1 I.symm (g 0) := by
      rw [show g 0 = (0,0) by simp [g]]
      exact h
    exact q.comp 0 dg.contDiffAt
  let U := (g ⁻¹' I.target) ∩ interior {a | ContDiffAt ℂ 1 p a}
  let V := I.source ∩ c ⁻¹' U
  have op : IsOpen U := (I.open_target.preimage dg.continuous).inter isOpen_interior
  have vo : IsOpen V := I.open_source.inter (op.preimage dc.continuous)
  have cu : c x = 0 := by
    change e.symm (I x).2 = 0
    rw [cent]
    exact e.symm.map_zero
  have cx : c x ∈ U := by
    rw [cu]
    refine ⟨?_,mem_interior_iff_mem_nhds.mpr (dp.eventually (by simp))⟩
    simpa only [g,mem_preimage,map_zero] using ct
  have inv (a) (ha : a ∈ U) : I (p a) = g a := I.right_inv ha.1
  have left (a) (ha : a ∈ U) : c (p a) = a := by
    change e.symm (I (p a)).2 = a
    rw [inv a ha]
    exact e.symm_apply_apply _
  refine ⟨⟨V,U,p,c,vo,op,⟨hsrc,cx⟩,dc,fun a ha => interior_subset ha.2,?_,left,?_⟩⟩
  · intro a ha
    refine ⟨⟨I.map_target ha.1,?_⟩,congrArg Prod.fst (inv a ha)⟩
    rw [mem_preimage,left a ha]
    exact ha
  intro y hy hz
  refine ⟨hy.2,?_⟩
  have same : g (c y) = I y := by
    apply Prod.ext
    · exact hz.symm
    exact e.apply_symm_apply _
  exact (congrArg (⇑I.symm) same).trans (I.left_inv hy.1)
end

section
open scoped Classical ContDiff ENNReal Topology
variable {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {f : E → F} {S : Set E} {m : ℕ} {π : E → P}

theorem dimH_regular_image (dim : finrank ℂ E = finrank ℂ F + m)
    (reg : ∀ x ∈ S, ContDiffAt ℂ 1 f x ∧ f x = 0 ∧ Surjective (fderiv ℂ f x))
    (proj : Differentiable ℂ π) :
    dimH (π '' S) ≤ (2*m : ℕ) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have local_chart (x : S) : Nonempty (Slice f m x.val) := by
    obtain ⟨df,z,s⟩ := reg x x.property
    exact of_regular df z s dim
  let c := fun x : S => Classical.choice (local_chart x)
  have cover : S ⊆ ⋃ x : S, (c x).source := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,(c _).point⟩
  obtain ⟨T,count,hT⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    (fun x => (c x).source) (fun x => (c x).openSource) cover
  let : Countable T := countable_coe_iff.mpr count
  have subset : π '' S ⊆ ⋃ x : T, (π ∘ (c x.val).param) '' (c x.val).domain := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,mem⟩ := mem_iUnion₂.mp (hT hy)
    obtain ⟨hu,eq⟩ := (c x).right y mem (reg y hy).2.1
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,_,hu,congrArg π eq⟩
  apply le_trans (dimH_mono subset)
  rw [dimH_iUnion]
  apply iSup_le
  intro x
  have r : finrank ℝ (HChartSpace m) = 2*m := by
    simp [HChartSpace,finrank_pi_fintype,Complex.finrank_real_complex,mul_comm]
  rw [← r]
  exact dimH_differentiable (fun u hu =>
    (proj _).comp u (((c x.val).dp u hu).differentiableAt one_ne_zero))

theorem dimH_bad {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    [FiniteDimensional ℂ P] {f : Q × P → F} {S : Set (Q × P)}
    (dim : finrank ℂ F = finrank ℂ Q + 1) (pos : 0 < finrank ℂ P)
    (reg : ∀ x ∈ S, ContDiffAt ℂ 1 f x ∧ f x = 0 ∧ Surjective (fderiv ℂ f x)) :
    dimH (Prod.snd '' S) ≤ (2*(finrank ℂ P - 1) : ℕ) := by
  apply dimH_regular_image _ reg differentiable_snd
  rw [finrank_prod,dim]
  omega

theorem dense_compl {I : Type} [Countable I] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P]
    [FiniteDimensional ℂ P] (S : I → Set P) (pos : 0 < finrank ℂ P)
    (small : ∀ i, dimH (S i) ≤ (2*(finrank ℂ P - 1) : ℕ)) :
    Dense (⋃ i, S i)ᶜ := by
  have : FiniteDimensional ℝ P := FiniteDimensional.trans ℝ ℂ P
  apply dense_compl_of_dimH_lt_finrank
  rw [dimH_iUnion]
  apply lt_of_le_of_lt (iSup_le small)
  rw [Nat.cast_lt,← finrank_mul_finrank ℝ ℂ P,Complex.finrank_real_complex]
  omega
end
end R03Layer.RegularLevel
end

noncomputable section

namespace R03Layer.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical
variable {A B C H : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

abbrev Covec (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] ℂ

def frame (z : A) (D : H →L[ℂ] A) : ℂ × H →L[ℂ] A :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight z).coprod D

@[simp] lemma frame_apply (z : A) (D : H →L[ℂ] A) (c : ℂ) (v : H) :
    frame z D (c,v) = c • z + D v := rfl

lemma frame_inj {n d : ℕ} {X : Set (HSpace n)} (c : Data d X) {u} (hu : u ∈ c.U) :
    Injective (frame (c.z u) (fderiv ℂ c.z u)) := by
  obtain ⟨nz,_⟩ := c.lift.2.2 u hu
  have dg := c.lift.2.1.differentiableAt (c.lift.1.mem_nhds hu)
  have h := (Secants.radial_iff dg nz).mp (c.injective u hu)
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,v⟩ eq
  rw [frame_apply,add_comm (a • c.z u)] at eq
  obtain rfl := h v a eq
  rw [map_zero,zero_add] at eq
  exact Prod.ext ((smul_eq_zero.mp eq).resolve_right nz) rfl

lemma linear_extension [FiniteDimensional ℂ A] {z : A} {D : H →L[ℂ] A}
    (inj : Injective (frame z D)) (w : B) (T : H →L[ℂ] B) :
    ∃ N : A →L[ℂ] B, N z = w ∧ N.comp D = T := by
  let P := (frame z D).toLinearMap
  let N := (frame w T).comp P.leftInverse.toContinuousLinearMap
  have act (a : ℂ) (v : H) : N (a • z + D v) = a • w + T v := by
    change frame w T (P.leftInverse (P (a,v))) = _
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
    rfl
  refine ⟨N,by simpa using act 1 0,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  simpa using act 0 v

lemma vary_matrix [FiniteDimensional ℂ A] {z : A} {D : H →L[ℂ] A}
    (inj : Injective (frame z D)) {l : Covec B} {e : B} (pivot : l e = 1)
    (w : B) (q : Covec H) :
    ∃ N : A →L[ℂ] B, N z = w ∧ l.comp (N.comp D) = q := by
  obtain ⟨N,nz,nd⟩ := linear_extension inj w (q.smulRight e)
  refine ⟨N,nz,?_⟩
  rw [nd]
  apply ContinuousLinearMap.ext
  intro v
  change l (q v • e) = q v
  rw [map_smul,pivot,smul_eq_mul,mul_one]

lemma vary_covector [FiniteDimensional ℂ B] {z : B} {D : H →L[ℂ] B}
    (inj : Injective (frame z D)) {l : Covec B} {e : B} (pivot : l e = 1)
    (lz : l z = 0) (ld : l.comp D = 0) (q : Covec H) (t a : ℂ) :
    ∃ β : Covec B, β.comp D = q ∧ β z = t ∧ β e = a := by
  obtain ⟨b,bz,bd⟩ := linear_extension inj t q
  refine ⟨b + (a - b e) • l,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    have ex : l (D x) = 0 := DFunLike.congr_fun ld x
    change b (D x) + (a - b e) * l (D x) = q x
    rw [ex,mul_zero,add_zero]
    exact DFunLike.congr_fun bd x
  · change b z + (a - b e) * l z = t
    rw [lz,mul_zero,add_zero,bz]
  · simp [pivot]

lemma linear_rank (A B : Type) [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ A] :
    finrank ℂ (A →L[ℂ] B) = finrank ℂ A * finrank ℂ B := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜:=ℂ) (E:=A) (F':=B)).finrank_eq]
  exact finrank_linearMap ℂ ℂ A B

lemma along {f : A → B} {p v : A} {w : B} (df : DifferentiableAt ℂ f p)
    (eq : ∀ t : ℂ, f (p + t • v) = f p + t • w) : fderiv ℂ f p v = w := by
  have line (x y : A) : HasDerivAt (fun t : ℂ => x + t • y) y 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const y).const_add x)
  have a := line p v
  have b : HasDerivAt (fun t : ℂ => f p + t • w) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const w).const_add (f p))
  have c : HasFDerivAt f (fderiv ℂ f p) ((fun t : ℂ => p + t • v) 0) := by
    simpa using df.hasFDerivAt
  have h := c.comp_hasDerivAt 0 a
  rw [show f ∘ (fun t : ℂ => p + t • v) = (fun t : ℂ => f p + t • w) from funext eq] at h
  exact h.unique b
end R03Layer.Transverse
end

section

namespace SupportCertificate
open MvPolynomial
variable {I J : Type} [Fintype I] [Fintype J]

-- Source: @vavo, https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H1.lean
-- Credit: @vavo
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

theorem R03Layer.generic : OMA.R_wp_hodge_conjecture_R3.H1 := by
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

noncomputable section

namespace R03Layer.Projection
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
end R03Layer.Projection
end

noncomputable section

namespace R03Layer.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module Projection
open VerifiedStokes.W863ProjectiveAtlas

section
open scoped Classical

section
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
  {c : Data r A} {b : Data d W}

abbrev Operator (n r : ℕ) := Vec n →L[ℂ] Vec r

abbrev Var (r d : ℕ) := HChartSpace r × HChartSpace d × ℂ

abbrev Aux (r d : ℕ) := Var r d × Covec (Vec r)

abbrev Source (n r d : ℕ) := Aux r d × Operator n r

abbrev Target (r d : ℕ) := Vec r × Covec (HChartSpace r) × Covec (HChartSpace d) × ℂ × ℂ

def incidence (c : Data r A) (b : Data d W) (e : Vec r) (p : Source n r d) : Target r d :=
  let u := p.1.1.1
  let v := p.1.1.2.1
  let a := p.1.1.2.2
  let l := p.1.2
  let M := p.2
  (M (c.z u) - a • b.z v,
    l.comp (M.comp (fderiv ℂ c.z u)), l.comp (fderiv ℂ b.z v), l (b.z v), l e - 1)

lemma jet_dim (r d : ℕ) : finrank ℂ (Target r d) = finrank ℂ (Aux r d) + 1 := by
  simp only [Target,Aux,Var,Covec,finrank_prod,linear_rank,HChartSpace,Vec,
    finrank_pi,finrank_self,Fintype.card_fin]
  ring

lemma op_pos (n r : ℕ) : 0 < finrank ℂ (Operator n r) := by
  simp [Operator,linear_rank,Vec]

lemma chart_c2 {a m : ℕ} {Z : Set (HSpace a)} {x} (B : Data m Z) (hx : x ∈ B.U) :
    ContDiffAt ℂ (1+1) B.z x :=
  (VerifiedStokes.W863HolomorphicCharts.finite_order B.lift.1 B.lift.2.1 2).contDiffAt
    (B.lift.1.mem_nhds hx)

lemma incidence_smooth (e : Vec r) (p : Source n r d) (hu : p.1.1.1 ∈ c.U)
    (hv : p.1.1.2.1 ∈ b.U) : ContDiffAt ℂ 1 (incidence c b e) p := by
  have du : ContDiffAt ℂ 1 (fun q : Source n r d => q.1.1.1) p := by fun_prop
  have dv : ContDiffAt ℂ 1 (fun q : Source n r d => q.1.1.2.1) p := by fun_prop
  have da : ContDiffAt ℂ 1 (fun q : Source n r d => q.1.1.2.2) p := by fun_prop
  have dl : ContDiffAt ℂ 1 (fun q : Source n r d => q.1.2) p := by fun_prop
  have dM : ContDiffAt ℂ 1 (fun q : Source n r d => q.2) p := contDiffAt_snd
  have dg := chart_c2 c hu
  have dh := chart_c2 b hv
  have g := (dg.of_le (show (1:WithTop ℕ∞) ≤ 1+1 by decide)).comp p du
  have h := (dh.of_le (show (1:WithTop ℕ∞) ≤ 1+1 by decide)).comp p dv
  have g' := dg.fderiv_right_succ.comp p du
  have h' := dh.fderiv_right_succ.comp p dv
  exact ((dM.clm_apply g).sub (da.smul h)).prodMk
    ((dl.clm_comp (dM.clm_comp g')).prodMk ((dl.clm_comp h').prodMk
      ((dl.clm_apply h).prodMk ((dl.clm_apply (contDiffAt_const (c:=e))).sub
        (contDiffAt_const (c:=(1:ℂ)))))))

def locus (c : Data r A) (b : Data d W) (e : Vec r) : Set (Source n r d) :=
  {p | p.1.1.1 ∈ c.U ∧ p.1.1.2.1 ∈ b.U ∧ incidence c b e p = 0}
end

section
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
  {c : Data r A} {b : Data d W} {M : Operator n r} {p : Var r d}

def equation (c : Data r A) (b : Data d W) (M : Operator n r) (p : Var r d) : Vec r :=
  M (c.z p.1) - p.2.2 • b.z p.2.1

def openPart (c : Data r A) (b : Data d W) : Set (Var r d) :=
  c.U ×ˢ b.U ×ˢ {a | a ≠ (0:ℂ)}

lemma equation_d (M : Operator n r) (hp : p ∈ openPart c b) (w : Var r d) :
    fderiv ℂ (equation c b M) p w =
      M (fderiv ℂ c.z p.1 w.1) -
        (p.2.2 • fderiv ℂ b.z p.2.1 w.2.1 + w.2.2 • b.z p.2.1) := by
  have dg := c.lift.2.1.differentiableAt (c.lift.1.mem_nhds hp.1)
  have dh := b.lift.2.1.differentiableAt (b.lift.1.mem_nhds hp.2.1)
  have ds := hasFDerivAt_snd (𝕜:=ℂ) (p:=p)
  have dv := (hasFDerivAt_fst (𝕜:=ℂ) (p:=p.2)).comp p ds
  have da := (hasFDerivAt_snd (𝕜:=ℂ) (p:=p.2)).comp p ds
  have g := M.hasFDerivAt.comp p (dg.hasFDerivAt.comp p hasFDerivAt_fst)
  have h := da.smul (dh.hasFDerivAt.comp p dv)
  exact DFunLike.congr_fun (g.sub h).fderiv w

lemma separating_form {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {D : H →L[ℂ] Vec r} (bad : ¬Surjective D) :
    ∃ (j : Fin (r+1)) (l : Covec (Vec r)), l (Pi.single j 1) = 1 ∧ ∀ x, l (D x) = 0 := by
  obtain ⟨v,hv⟩ := not_forall.mp bad
  obtain ⟨f,ne,ker⟩ := Submodule.exists_le_ker_of_notMem
    (show v ∉ D.toLinearMap.range from hv)
  have ex : ∃ i, f (Pi.single i 1) ≠ 0 := by
    by_contra! h
    have de : v = ∑ i, v i • Pi.single i 1 := by funext i; simp [Finset.sum_apply,Pi.single_apply]
    apply ne
    conv_lhs => rw [de,map_sum]
    simp [map_smul,h]
  obtain ⟨j,nj⟩ := ex
  refine ⟨j,(f (Pi.single j 1))⁻¹ • f.toContinuousLinearMap,?_,?_⟩
  · exact inv_mul_cancel₀ nj
  intro x
  have hz := LinearMap.mem_ker.mp (ker (show D x ∈ D.toLinearMap.range from ⟨x,rfl⟩))
  change (f (Pi.single j 1))⁻¹ * f (D x) = 0
  rw [hz,mul_zero]

lemma cokernel (hp : p ∈ openPart c b) (zero : equation c b M p = 0)
    (bad : ¬Surjective (fderiv ℂ (equation c b M) p)) :
    ∃ j, M ∈ Prod.snd '' locus c b (Pi.single j 1) := by
  obtain ⟨j,l,piv,h⟩ := separating_form bad
  have g : l.comp (M.comp (fderiv ℂ c.z p.1)) = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    have a := h (u,0,0)
    rw [equation_d M hp] at a
    simpa using a
  have v : l.comp (fderiv ℂ b.z p.2.1) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    have a := h (0,x,0)
    rw [equation_d M hp] at a
    have b' : p.2.2 * l (fderiv ℂ b.z p.2.1 x) = 0 := by simpa using a
    exact (mul_eq_zero.mp b').resolve_left hp.2.2
  have q : l (b.z p.2.1) = 0 := by
    have a := h (0,0,1)
    rw [equation_d M hp] at a
    simpa using a
  refine ⟨j,((p,l),M),⟨hp.1,hp.2.1,?_⟩,rfl⟩
  exact Prod.ext zero (Prod.ext g (Prod.ext v (Prod.ext q (sub_eq_zero.mpr piv))))
end
end

section
open scoped Classical ENNReal
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
  {c : Data r A} {b : Data d W} {p : Source n r d} {e : Vec r}

def moveM (c : Data r A) (p : Source n r d) (N : Operator n r) : Target r d :=
  (N (c.z p.1.1.1),p.1.2.comp (N.comp (fderiv ℂ c.z p.1.1.1)),0,0,0)

def moveL (c : Data r A) (b : Data d W) (e : Vec r) (p : Source n r d)
    (β : Covec (Vec r)) : Target r d :=
  (0,β.comp (p.2.comp (fderiv ℂ c.z p.1.1.1)),β.comp (fderiv ℂ b.z p.1.1.2.1),
    β (b.z p.1.1.2.1), β e)

lemma matrix_d (df : DifferentiableAt ℂ (incidence c b e) p) (N : Operator n r) :
    fderiv ℂ (incidence c b e) p (0,N) = moveM c p N := by
  apply along df
  intro t
  have same : p + t • ((0,N) : Source n r d) = (p.1,p.2 + t • N) := by
    ext <;> simp
  rw [same]
  apply Prod.ext
  · change (p.2 + t • N) (c.z p.1.1.1) - p.1.1.2.2 • b.z p.1.1.2.1 =
      p.2 (c.z p.1.1.1) - p.1.1.2.2 • b.z p.1.1.2.1 + t • N (c.z p.1.1.1)
    simp [sub_eq_add_neg,add_right_comm]
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro v
    let z := fderiv ℂ c.z p.1.1.1 v
    change p.1.2 (p.2 z + t • N z) = p.1.2 (p.2 z) + t • p.1.2 (N z)
    rw [map_add,map_smul]
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro x
    change p.1.2 (fderiv ℂ b.z p.1.1.2.1 x) = p.1.2 (fderiv ℂ b.z p.1.1.2.1 x) + t * 0
    rw [mul_zero,add_zero]
  apply Prod.ext
  · change p.1.2 (b.z p.1.1.2.1) = p.1.2 (b.z p.1.1.2.1) + t * 0
    rw [mul_zero,add_zero]
  change p.1.2 e - 1 = p.1.2 e - 1 + t * 0
  rw [mul_zero,add_zero]

lemma covector_d (df : DifferentiableAt ℂ (incidence c b e) p) (β : Covec (Vec r)) :
    fderiv ℂ (incidence c b e) p ((0,β),0) = moveL c b e p β := by
  apply along df
  intro t
  have same : p + t • (((0,β),0) : Source n r d) = ((p.1.1,p.1.2 + t • β),p.2) := by
    ext <;> simp
  rw [same]
  apply Prod.ext
  · change (incidence c b e p).1 = (incidence c b e p).1 + t • (0 : Vec r)
    rw [smul_zero,add_zero]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  change p.1.2 e + t • β e - 1 = p.1.2 e - 1 + t • β e
  abel

theorem jet_onto (hp : p ∈ locus c b e) : Surjective (fderiv ℂ (incidence c b e) p) := by
  obtain ⟨hu,hv,zero⟩ := hp
  have df := (incidence_smooth e p hu hv).differentiableAt one_ne_zero
  have ld : p.1.2.comp (fderiv ℂ b.z p.1.1.2.1) = 0 := congrArg (fun x => x.2.2.1) zero
  have lz : p.1.2 (b.z p.1.1.2.1) = 0 := congrArg (fun x => x.2.2.2.1) zero
  have piv : p.1.2 e = 1 := sub_eq_zero.mp (congrArg (fun x => x.2.2.2.2) zero)
  rintro ⟨w,s,q,t,a⟩
  obtain ⟨β,bd,bz,be⟩ := vary_covector (frame_inj b hv) piv lz ld q t a
  obtain ⟨N,ng,nd⟩ := vary_matrix (frame_inj c hu) piv w
    (s - β.comp (p.2.comp (fderiv ℂ c.z p.1.1.1)))
  refine ⟨(0,N) + ((0,β),0),?_⟩
  rw [map_add,matrix_d df,covector_d df]
  simp only [moveM,moveL,bd,bz,be,ng,nd,Prod.mk_add_mk,add_zero,zero_add,sub_add_cancel]

theorem bad_small (c : Data r A) (b : Data d W) (e : Vec r) :
    dimH (Prod.snd '' locus c b e) ≤ (2*(finrank ℂ (Operator n r) - 1) : ℕ) := by
  apply RegularLevel.dimH_bad (f:=incidence c b e) (jet_dim r d) (op_pos n r)
  intro p hp
  exact ⟨incidence_smooth e p hp.1 hp.2.1,hp.2.2,jet_onto hp⟩
end
end R03Layer.Transverse
end

noncomputable section

namespace R03Layer
open OMA.S_wp_hodge_conjecture Incidence Set
open scoped Classical BigOperators ENNReal Topology
variable {n d : ℕ} {X : Set (HSpace n)}

def GoodRows (X : Set (HSpace n)) (d : ℕ) : Set (Rows n d) :=
  {M | ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ X →
    ∃ l, (∑ i, M l i * z i) ≠ 0}

theorem dense_by_charts {I : Type} [Countable I] (U : I → Set (HChartSpace d))
    (g : I → Lift n d) (hol : ∀ i, HolLiftInto X (U i) (g i))
    (cover : ∀ x ∈ X, ∃ i, ∃ u ∈ U i, projPt (g i u) = x) :
    Dense (GoodRows X d) := by
  let bad := ⋃ i : I, ⋃ j : Fin (n+1), badRows (g i) j '' badDomain (g i) (U i) j
  have le : dimH bad ≤ Module.finrank ℝ (Parameters n d) := by
    unfold bad
    rw [dimH_iUnion]
    apply iSup_le
    intro i
    rw [dimH_iUnion]
    apply iSup_le
    intro j
    exact dimH_differentiable (derivative j (hol i).1 (hol i).2.1)
  have drop : Module.finrank ℝ (Parameters n d) < Module.finrank ℝ (Rows n d) := by
    rw [← parameter_drop n d]
    exact Nat.lt_add_of_pos_right (by decide)
  have dense : Dense badᶜ :=
    dense_compl_of_dimH_lt_finrank (le.trans_lt (Nat.cast_lt.mpr drop))
  apply dense.mono
  intro M hm z _ hz
  obtain ⟨i,u,hu,eq⟩ := cover _ hz
  have nz := ((hol i).2.2 u hu).1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  by_contra! h
  apply hm
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hit j M hu hj
    (fun l => dot_eq_zero_of_projPt_eq nz eq.symm _ (h l))⟩⟩

theorem dense_goodRows (hx : SmoothProj n d X) : Dense (GoodRows X d) := by
  have charts (x : X) : ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n)) (g : Lift n d),
      HolLiftInto X U g ∧ IsOpen V ∧ x.val ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V := by
    obtain ⟨U,V,g,_,hol,op,mem,eq,_⟩ := hx.2.2 x x.property
    exact ⟨U,V,g,hol,op,mem,eq⟩
  choose U V g data using charts
  have cover : X ⊆ ⋃ x : X, V x :=
    fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,(data ⟨y,hy⟩).2.2.1⟩
  obtain ⟨r,cr,sub⟩ := (HereditarilyLindelofSpace.isLindelof X).elim_countable_subcover
    V (fun x => (data x).2.1) cover
  let : Countable r := countable_coe_iff.mpr cr
  apply dense_by_charts (fun i : r => U i.val) (fun i => g i.val) (fun i => (data i.val).1)
  intro y hy
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (sub hy)
  have h : y ∈ X ∩ V i := ⟨hy,mem⟩
  rw [← (data i).2.2.2] at h
  exact ⟨⟨i,hi⟩,h⟩

theorem smooth_small (hx : SmoothProj n d X) : SmallSupport n d X :=
  ⟨hx.1,(dense_goodRows hx).nonempty⟩
end R03Layer
end

section

noncomputable section

namespace R03Layer
open MeasureTheory Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Topology Classical

namespace ProjectiveImages

-- Excerpts from @William7743, https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/reductions/wp-hodge-conjecture.R3.H2.R3.lean
lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]
variable {n m k : ℕ}
open MvPolynomial
open scoped Pointwise
end ProjectiveImages
end R03Layer
end
end

noncomputable section

namespace R03Layer.Projection

section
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
end

section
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
end

section
open OMA.S_wp_hodge_conjecture Function Filter Set Finset
open scoped Classical BigOperators
variable {n d : ℕ} {X : Set (HSpace n)} {L : Rows n d}

def NoBase (X : Set (HSpace n)) (L : Rows n d) :=
  ∀ z, z ≠ 0 → projPt z ∈ X → value L z ≠ 0

lemma meet (sm : SmoothProj n d X) (D : Fin d → Vec n) :
    ∃ z : Vec n, z ≠ 0 ∧ projPt z ∈ X ∧ ∀ i, ∑ j, D i j * z j = 0 := by
  cases d with
  | zero =>
    obtain ⟨x,hx⟩ := sm.2.1.nonempty
    obtain ⟨_,_,e⟩ := sm.1
    obtain ⟨z,hz,rfl,_⟩ := (e x).mp hx
    exact ⟨z,hz,hx,fun i => Fin.elim0 i⟩
  | succ k =>
    by_contra! miss
    exact sharp sm ⟨sm.1,D,miss⟩

lemma normalize {v : Vec d} {z : Vec n} (nz : z ≠ 0) (hx : projPt z ∈ X) (nv : value L z ≠ 0)
    {b : Fin (d+1)} (nb : v b ≠ 0)
    (parallel : ∀ i, v b * value L z i = v i * value L z b) :
    ∃ w, w ∈ lifts X L v ∧ projPt w = projPt z := by
  have ne : value L z b ≠ 0 := by
    intro zero
    apply nv
    funext i
    have h := parallel i
    rw [zero,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left nb
  let q := v b / value L z b
  have nq : q ≠ 0 := div_ne_zero nb ne
  have eq := projPt_smul z nq
  refine ⟨q • z,⟨smul_ne_zero nq nz,eq.symm ▸ hx,?_⟩,eq⟩
  change matrix L (q • z) = v
  rw [map_smul]
  funext i
  change v b / value L z b * value L z i = v i
  rw [div_mul_eq_mul_div,parallel,mul_div_cancel_right₀ _ ne]

lemma covers (sm : SmoothProj n d X) (ok : NoBase X L) {v : Vec d} (nv : v ≠ 0) :
    (lifts X L v).Nonempty := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nv
  let D : Fin d → Vec n := fun i j => v b * L (b.succAbove i,j) - v (b.succAbove i) * L (b,j)
  obtain ⟨z,nz,hx,cut⟩ := meet sm D
  have parallel (i) : v b * value L z i = v i * value L z b := by
    by_cases e : i = b
    · rw [e]
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq e
    have h := cut l
    simp only [D,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] at h
    exact sub_eq_zero.mp h
  obtain ⟨w,hw,_⟩ := normalize nz hx (ok z nz hx) hb parallel
  exact ⟨w,hw⟩

lemma projective_lift {v : Vec d} {z : Vec n} (nz : z ≠ 0) (hx : projPt z ∈ X)
    (ok : NoBase X L) (nv : v ≠ 0) (eq : projPt (value L z) = projPt v) :
    ∃ w, w ∈ lifts X L v ∧ projPt w = projPt z := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nv
  apply normalize nz hx (ok z nz hx) hb
  intro i
  let F : Vec d := fun j => (if j = i then v b else 0) - (if j = b then v i else 0)
  have formula (u : Vec d) : (∑ j, F j * u j) = v b * u i - v i * u b := by
    simp [F,sub_mul,ite_mul,Finset.sum_sub_distrib]
  have e : ∑ j, F j * v j = 0 := by rw [formula,mul_comm,sub_self]
  have f := dot_eq_zero_of_projPt_eq (ok z nz hx) eq.symm F e
  rw [formula] at f
  exact sub_eq_zero.mp f

/-- The rectangular projector formula extends the square calculation in H3MoveMatrix. -/
def raw (L : Rows n d) (x : HSpace n) : HSpace d :=
  fun a => ∑ i, ∑ j, L (a.1,i) * star (L (a.2,j)) * x (i,j)

def tr (x : HSpace d) := ∑ i, x (i,i)

def normSq (z : Vec n) := ∑ i, z i * star (z i)

def project (L : Rows n d) (x : HSpace n) : HSpace d :=
  fun a => raw L x a / tr (raw L x)

lemma raw_point (L : Rows n d) (z : Vec n) (a : Fin (d+1) × Fin (d+1)) :
    raw L (projPt z) a = value L z a.1 * star (value L z a.2) / normSq z := by
  unfold raw projPt normSq value
  rw [star_sum,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_mul']
  ring

lemma tr_raw (L : Rows n d) (z : Vec n) :
    tr (raw L (projPt z)) = normSq (value L z) / normSq z := by
  unfold tr
  simp_rw [raw_point]
  rw [← Finset.sum_div]
  rfl

lemma project_point (L : Rows n d) {z : Vec n} (nz : z ≠ 0) :
    project L (projPt z) = projPt (value L z) := by
  funext a
  unfold project
  rw [raw_point,tr_raw,div_div_div_cancel_right₀ (show normSq z ≠ 0 from normSum_ne_zero' nz)]
  rfl

def space (d : ℕ) : Set (HSpace d) := {x | ∃ z : Vec d, z ≠ 0 ∧ projPt z = x}

lemma representation (alg : ProjAlg n X) {x} (hx : x ∈ X) : x ∈ space n := by
  obtain ⟨_,_,e⟩ := alg
  obtain ⟨z,hz,eq,_⟩ := (e x).mp hx
  exact ⟨z,hz,eq⟩

lemma image_eq (sm : SmoothProj n d X) (ok : NoBase X L) :
    project L '' X = space d := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,nz,rfl⟩ := representation sm.1 hy
    exact ⟨value L z,ok z nz hy,(project_point L nz).symm⟩
  rintro ⟨v,nv,rfl⟩
  obtain ⟨z,nz,hz,eq⟩ := covers sm ok nv
  exact ⟨projPt z,hz,(project_point L nz).trans (congrArg projPt eq)⟩

theorem finite_fibre (alg : ProjAlg n X) (ok : NoBase X L)
    (finite : ∀ v, (lifts X L v).Finite) (y : HSpace d) :
    {x ∈ X | project L x = y}.Finite := by
  by_cases vy : y ∈ space d
  · obtain ⟨v,nv,rfl⟩ := vy
    apply ((finite v).image projPt).subset
    rintro x ⟨hx,eq⟩
    obtain ⟨z,nz,rfl⟩ := representation alg hx
    rw [project_point _ nz] at eq
    exact projective_lift nz hx ok nv eq
  refine finite_empty.subset ?_
  rintro x ⟨hx,rfl⟩
  obtain ⟨z,nz,rfl⟩ := representation alg hx
  exact (vy ⟨value L z,ok z nz hx,(project_point L nz).symm⟩).elim

lemma continuous (alg : ProjAlg n X) (ok : NoBase X L) : ContinuousOn (project L) X := by
  intro x hx
  obtain ⟨z,nz,rfl⟩ := representation alg hx
  have h : tr (raw L (projPt z)) ≠ 0 := by
    rw [tr_raw]
    exact div_ne_zero (normSum_ne_zero' (ok z nz hx)) (normSum_ne_zero' nz)
  have c (a) : Continuous (fun x => raw L x a) := by unfold raw; fun_prop
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro i
  exact (c i).continuousAt.div (continuous_finsetSum _ (fun j _ => c (j,j))).continuousAt h
end

section
open OMA.S_wp_hodge_conjecture Function Set MvPolynomial
open scoped Classical BigOperators
variable {n d k r : ℕ} {X : Set (HSpace n)} {L : Rows n r}

def form (L : Rows n r) (i : Fin (r+1)) : MvPolynomial (Fin (n+1)) ℂ :=
  ∑ j, C (L (i,j)) * MvPolynomial.X j

lemma form_hom (L : Rows n r) (i) : (form L i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X ℂ j).C_mul _)

@[simp] lemma eval_form (L : Rows n r) (i) (z) : eval z (form L i) = value L z i := by
  simp only [form,map_sum,map_mul,eval_C,eval_X,value]
end

section
open OMA.S_wp_hodge_conjecture Function Set Secants
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical BigOperators
variable {n d r : ℕ} {X : Set (HSpace n)}
    {C : Finset (Data d X)} {M : Incidence.Rows n (2*d+1)}

def Covers (C : Finset (Data d X)) : Prop := ∀ x ∈ X, ∃ c ∈ C, x ∈ c.V
end
end R03Layer.Projection
end

noncomputable section

namespace R03Layer.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module Projection
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {C : Finset (Data r A)} {B : Finset (Data d W)}
    {M : Operator n r}

def rows (M : Operator n r) := coeffs M.toLinearMap

@[simp] lemma value_rows (M : Operator n r) (z : Vec n) : value (rows M) z = M z :=
  coeffs_value _ _

lemma all_rows (L : Rows n r) : rows (matrix L).toContinuousLinearMap = L := by
  funext y
  change (∑ i, L (y.1,i) * (Pi.single y.2 (1:ℂ) : Vec n) i) = L y
  simp [Pi.single_apply]

lemma continuous_rows (n r : ℕ) : Continuous (rows (n:=n) (r:=r)) := by
  apply continuous_pi
  intro a
  change Continuous (fun M : Operator n r => M (Pi.single a.2 1) a.1)
  fun_prop

theorem choose_rows {S : Set (Operator n r)} (small : SmallSupport n r A) (dense : Dense S) :
    ∃ M ∈ S, NoBase A (rows M) := by
  obtain ⟨p,np,good⟩ := principal small
  let U := {M : Operator n r | MvPolynomial.eval (rows M) p ≠ 0}
  have op : IsOpen U :=
    isOpen_ne_fun (p.continuous_eval.comp (continuous_rows n r)) continuous_const
  obtain ⟨L,hL⟩ : ∃ L, MvPolynomial.eval L p ≠ 0 := by
    by_contra! van
    exact np (MvPolynomial.funext fun L => by rw [van L,map_zero])
  have ne : U.Nonempty := ⟨(matrix L).toContinuousLinearMap,by
    change MvPolynomial.eval (rows _) p ≠ 0
    rwa [all_rows]⟩
  obtain ⟨M,hs,hm⟩ := dense.exists_mem_open op ne
  exact ⟨M,hs,good _ hm⟩

def Regular (C : Finset (Data r A)) (B : Finset (Data d W)) (M : Operator n r) : Prop :=
  ∀ c ∈ C, ∀ b ∈ B, ∀ p ∈ openPart c b,
    equation c b M p = 0 → Surjective (fderiv ℂ (equation c b M) p)

theorem dense_regular (C : Finset (Data r A)) (B : Finset (Data d W)) :
    Dense {M | Regular C B M} := by
  let I := C × B × Fin (r+1)
  let bad (i : I) : Set (Operator n r) :=
    Prod.snd '' locus i.1.val i.2.1.val (Pi.single i.2.2 1)
  have outside := RegularLevel.dense_compl bad (op_pos n r) (fun _ => bad_small _ _ _)
  apply outside.mono
  intro M hm c hc b hb p hp eq
  by_contra e
  obtain ⟨j,hj⟩ := cokernel hp eq e
  exact hm (mem_iUnion.mpr ⟨(⟨c,hc⟩,⟨b,hb⟩,j),hj⟩)

structure Good (A : Set (HSpace n)) (W : Set (HSpace r)) (d : ℕ) (M : Operator n r) : Prop where
  base : NoBase A (rows M)
  charts : ∃ (C : Finset (Data r A)) (B : Finset (Data d W)),
    Covers C ∧ Covers B ∧ Regular C B M

theorem transverse (sa : SmoothProj n r A) (sw : SmoothProj r d W) :
    ∃ M : Operator n r, Good A W d M := by
  obtain ⟨C,hC⟩ := Secants.atlas sa
  obtain ⟨B,hB⟩ := Secants.atlas sw
  obtain ⟨M,reg,ok⟩ := choose_rows (smooth_small sa) (dense_regular C B)
  exact ⟨M,ok,C,B,hC,hB,reg⟩
end R03Layer.Transverse
end

section

namespace R03Layer
open scoped BigOperators

noncomputable section
variable {K : Type} {n m N : ℕ}

abbrev Slot (m : ℕ) := Fin (m+1)

abbrev Row (n : ℕ) (K : Type) := Fin (n+1) → K

abbrev Mat (n : ℕ) (K : Type) := Fin (n+1) × Fin (n+1) → K

abbrev Label (n m N : ℕ) := Fin (N+1) ≃ (Slot m → Fin (n+1))

def slice (e : Label n m N) (i : Slot m) (a : Fin m → Fin (n+1)) (j : Fin (n+1)) :
    Fin (N+1) :=
  e.symm (i.insertNth (α := fun _ => Fin (n+1)) j a)

section Product
variable [CommSemiring K]

def rowProd (e : Label n m N) (z : Slot m → Row n K) : Row N K :=
  fun a => ∏ i, z i (e a i)

def matProd (e : Label n m N) (x : Slot m → Mat n K) : Mat N K :=
  fun a => ∏ i, x i (e a.1 i, e a.2 i)

def traceSlot (e : Label n m N) (i : Slot m) (x : Mat N K) : Mat n K :=
  fun a => ∑ b : Fin m → Fin (n+1), x (slice e i b a.1, slice e i b a.2)

lemma row_slice (e : Label n m N) (i : Slot m) (z : Slot m → Row n K)
    (a : Fin m → Fin (n+1)) (j : Fin (n+1)) :
    rowProd e z (slice e i a j) =
      z i j * ∏ b, z (i.succAbove b) (a b) := by
  unfold rowProd slice
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Equiv.apply_symm_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma trace_product (e : Label n m N) (i : Slot m) (x : Slot m → Mat n K)
    (hx : ∀ b, ∑ j, x b (j,j) = 1) :
    traceSlot e i (matProd e x) = x i := by
  funext a
  unfold traceSlot matProd slice
  have h (b : Fin m → Fin (n+1)) :
      (∏ u, x u (e (e.symm (i.insertNth (α := fun _ => Fin (n+1)) a.1 b)) u,
        e (e.symm (i.insertNth (α := fun _ => Fin (n+1)) a.2 b)) u)) =
        x i a * ∏ t : Fin m, x (i.succAbove t) (b t, b t) := by
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Equiv.apply_symm_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  simp_rw [h]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun t : Fin m => fun j : Fin (n+1) =>
    x (i.succAbove t) (j,j))]
  simp [hx]

lemma nz_row [NoZeroDivisors K] [Nontrivial K] (e : Label n m N) (z : Slot m → Row n K)
    (hz : ∀ i, z i ≠ 0) : rowProd e z ≠ 0 := by
  choose b hb using fun i => Function.ne_iff.mp (hz i)
  intro eq
  have bad := congrFun eq (e.symm b)
  simp only [rowProd, Equiv.apply_symm_apply, Pi.zero_apply] at bad
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hb i) bad
end Product
end
end R03Layer
end

section

namespace R03Layer
open scoped BigOperators

noncomputable section
variable {K : Type} {n m N : ℕ}

section Line
variable [Field K] [StarRing K]

private lemma product_star {I : Type} [Fintype I] (f : I → K) :
    star (∏ i, f i) = ∏ i, star (f i) := map_prod (starMulAut : K ≃* K) _ _

def lineMatrix (z : Row n K) : Mat n K :=
  fun a => z a.1 * star (z a.2) / ∑ j, z j * star (z j)

lemma line_product (e : Label n m N) (z : Slot m → Row n K) :
    lineMatrix (rowProd e z) = matProd e (fun i => lineMatrix (z i)) := by
  have norm :
      (∑ a, rowProd e z a * star (rowProd e z a)) =
      ∏ i, ∑ j, z i j * star (z i j) := by
    rw [Fintype.prod_sum (fun i => fun j => z i j * star (z i j))]
    apply Fintype.sum_equiv e
    intro a
    simp only [rowProd, product_star, Finset.prod_mul_distrib]
  funext a
  unfold lineMatrix matProd
  rw [norm]
  simp only [rowProd, product_star, Finset.prod_div_distrib, Finset.prod_mul_distrib]
end Line
end
end R03Layer
end

noncomputable section

namespace R03Layer
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators Classical
variable {n m N d k : ℕ}

def power (e : Label n m N) (X : Set (HSpace n)) : Set (HSpace N) :=
  {y | ∃ z : Slot m → Row n ℂ, (∀ i, z i ≠ 0 ∧ projPt (z i) ∈ X) ∧
    matProd e (fun i => projPt (z i)) = y}

lemma rep_of_mem {X : Set (HSpace n)} (alg : ProjAlg n X) {x : HSpace n} (hx : x ∈ X) :
    ∃ w : Row n ℂ, w ≠ 0 ∧ projPt w = x := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨w,nw,ex,_⟩ := (eq x).mp hx
  exact ⟨w,nw,ex⟩

lemma power_of_mem (e : Label n m N) {X : Set (HSpace n)} (alg : ProjAlg n X)
    {x : Slot m → HSpace n} (hx : ∀ i, x i ∈ X) :
    matProd e x ∈ power e X := by
  choose z nz eq using fun i => rep_of_mem alg (hx i)
  exact ⟨z, fun i => ⟨nz i, (eq i).symm ▸ hx i⟩, by simp_rw [eq]⟩

lemma trace_point {z : Row n ℂ} (hz : z ≠ 0) : ∑ j, projPt z (j,j) = 1 := by
  unfold projPt
  rw [← Finset.sum_div, div_self (normSum_ne_zero' hz)]

def project (e : Label n m N) (i : Slot m) : C(HSpace N, HSpace n) :=
  ⟨traceSlot e i, continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_apply _⟩

lemma project_power (e : Label n m N) (i : Slot m) (X : Set (HSpace n)) :
    MapsTo (project e i) (power e X) X := by
  rintro _ ⟨z,hz,rfl⟩
  have eq := trace_product e i (fun j => projPt (z j)) (fun b => trace_point (hz b).1)
  change traceSlot e i (matProd e (fun j => projPt (z j))) ∈ X
  rw [eq]
  exact (hz i).2
end R03Layer
end

noncomputable section

namespace R03Layer.Segre
open OMA.S_wp_hodge_conjecture MvPolynomial Set
open scoped Classical BigOperators
variable {n N m : ℕ}

def cut (e : Label n m N) (b : Fin (N+1)) (i : Slot m) : Fin (n+1) → Fin (N+1) :=
  slice e i (i.removeNth (e b))

lemma cut_center (e : Label n m N) (b : Fin (N+1)) (i : Slot m) :
    cut e b i (e b i) = b := by
  simp [cut,slice]

def rankEquation (e : Label n m N) (a b : Fin (N+1)) : MvPolynomial (Fin (N+1)) ℂ :=
  X b * (∏ i : Slot m, X (cut e b i (e a i))) - X b^(m+1) * X a

lemma homogeneous_rank (e : Label n m N) (a b : Fin (N+1)) :
    (rankEquation e a b).IsHomogeneous (m+1+1) := by
  have prod : (∏ i : Slot m, X (R := ℂ) (cut e b i (e a i))).IsHomogeneous (m+1) := by
    have h := IsHomogeneous.prod Finset.univ
      (fun i : Slot m => X (R := ℂ) (cut e b i (e a i))) (fun _ => 1)
      (fun i _ => isHomogeneous_X _ _)
    simpa [Slot] using h
  apply IsHomogeneous.sub
  · rw [Nat.add_comm (m+1)]
    exact (isHomogeneous_X _ _).mul prod
  exact (isHomogeneous_X_pow _ _).mul (isHomogeneous_X _ _)

lemma entry_eq (e : Label n m N) (z : Slot m → Row n ℂ) (a b : Fin (N+1))
    (i : Slot m) :
    z i (e b i) * rowProd e z (cut e b i (e a i)) =
    rowProd e z b * z i (e a i) := by
  rw [cut,row_slice]
  unfold rowProd
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.removeNth]
  ring

lemma rank_zero (e : Label n m N) (z : Slot m → Row n ℂ) (a b : Fin (N+1)) :
    eval (rowProd e z) (rankEquation e a b) = 0 := by
  have h := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => entry_eq e z a b i)
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  simp only [rankEquation,map_sub,map_mul,map_prod,eval_X,map_pow]
  exact sub_eq_zero.mpr h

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

lemma axis_zero (e : Label n m N) (z : Slot m → Row n ℂ) (b : Fin (N+1)) (i : Slot m)
    {f : MvPolynomial (Fin (n+1)) ℂ} {d : ℕ} (hf : f.IsHomogeneous d)
    (hz : eval (z i) f = 0) : eval (rowProd e z) (rename (cut e b i) f) = 0 := by
  let c := ∏ t : Fin m, z (i.succAbove t) ((i.removeNth (e b)) t)
  have eq : (rowProd e z) ∘ (cut e b i) = c • (z i) := by
    funext j
    rw [Function.comp_apply,cut,row_slice,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [eval_rename,eq,eval_scale hf,hz,mul_zero]

def equations (e : Label n m N) (S : Set (MvPolynomial (Fin (n+1)) ℂ)) :
    Set (MvPolynomial (Fin (N+1)) ℂ) :=
  {p | (∃ a b, p = rankEquation e a b) ∨ (∃ b i, ∃ f ∈ S, p = rename (cut e b i) f)}

theorem power_alg (e : Label n m N) {Y : Set (HSpace n)} (alg : ProjAlg n Y) :
    ProjAlg N (power e Y) := by
  obtain ⟨S,hom,descr⟩ := alg
  refine ⟨equations e S,?_,?_⟩
  · rintro p (⟨a,b,rfl⟩|⟨b,i,f,hf,rfl⟩)
    · exact ⟨_,homogeneous_rank e a b⟩
    obtain ⟨d,hd⟩ := hom _ hf
    exact ⟨d,hd.rename_isHomogeneous⟩
  intro y
  constructor
  · rintro ⟨z,hz,rfl⟩
    choose w nz eq zero using fun i => (descr _).mp (hz i).2
    refine ⟨rowProd e w,nz_row e _ nz,?_,?_⟩
    · have same (i) : lineMatrix (w i) = projPt (z i) := eq i
      change lineMatrix _ = _
      rw [line_product]
      simp_rw [same]
    · rintro p (⟨a,b,rfl⟩|⟨b,i,f,hf,rfl⟩)
      · exact rank_zero e w a b
      obtain ⟨d,hd⟩ := hom _ hf
      exact axis_zero e w b i hd (zero i _ hf)
  · rintro ⟨w,nw,rfl,zero⟩
    obtain ⟨b,hb⟩ := Function.ne_iff.mp nw
    have nb : w b ≠ 0 := hb
    let z : Slot m → Row n ℂ := fun i => w ∘ cut e b i
    have nz (i : Slot m) : z i ≠ 0 := by
      intro eq
      have h := congrFun eq (e b i)
      apply nb
      simpa only [z,Function.comp_apply,cut_center,Pi.zero_apply] using h
    have member (i) : projPt (z i) ∈ Y := by
      apply (descr _).mpr
      refine ⟨z i,nz i,rfl,?_⟩
      intro f hf
      have h := zero _ (Or.inr ⟨b,i,f,hf,rfl⟩)
      rw [eval_rename] at h
      exact h
    have factor : rowProd e z = (w b)^m • w := by
      funext a
      have h := zero _ (Or.inl ⟨a,b,rfl⟩)
      simp only [rankEquation,map_sub,map_mul,map_prod,eval_X,map_pow,sub_eq_zero] at h
      apply mul_left_cancel₀ nb
      change w b * (∏ i : Slot m, w (cut e b i (e a i))) = w b * ((w b)^m * w a)
      rw [h,pow_succ]
      ring
    refine ⟨z,fun i => ⟨nz i,member i⟩,?_⟩
    have eq : projPt (rowProd e z) = matProd e (fun i => projPt (z i)) := line_product e z
    rw [← eq,factor,projPt_smul w (pow_ne_zero _ nb)]

lemma continuous_product (e : Label n m N) :
    Continuous (fun x : Slot m → HSpace n => matProd e x) := by
  exact continuous_pi fun _ => continuous_finsetProd _ fun i _ =>
    (continuous_apply _).comp (continuous_apply i)

lemma power_image (e : Label n m N) {Y : Set (HSpace n)} (alg : ProjAlg n Y) :
    power e Y = matProd e '' (Set.pi univ (fun _ : Slot m => Y)) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,fun i _ => (hz i).2,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact power_of_mem e alg (fun i => hx i (mem_univ i))

lemma connected_power (e : Label n m N) {Y : Set (HSpace n)}
    (alg : ProjAlg n Y) (conn : IsConnected Y) : IsConnected (power e Y) := by
  rw [power_image e alg]
  exact (isConnected_univ_pi.mpr fun _ => conn).image _ (continuous_product e).continuousOn
end R03Layer.Segre
end

noncomputable section

namespace R03Layer.Projection
open OMA.S_wp_hodge_conjecture Function Set MvPolynomial
open scoped Classical BigOperators
variable {n d r k : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace r)} {L : Rows n r}

def pullForm (L : Rows n r) (f : MvPolynomial (Fin (r+1)) ℂ) :
    MvPolynomial (Fin (n+1)) ℂ :=
  ∑ e ∈ f.support, C (coeff e f) * ∏ i ∈ e.support, (form L i) ^ (e i)

lemma pull_hom (L : Rows n r) {f : MvPolynomial (Fin (r+1)) ℂ} (hom : f.IsHomogeneous d) :
    (pullForm L f).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro e he
  apply IsHomogeneous.C_mul
  rw [hom.degree_eq_sum_deg_support he]
  exact IsHomogeneous.prod _ _ (fun i => e i) (fun i _ => by
    simpa only [one_mul] using (form_hom L i).pow (e i))

lemma eval_pull (L : Rows n r) (z : Vec n) (f) :
    eval z (pullForm L f) = eval (value L z) f := by
  rw [MvPolynomial.eval_eq (value L z)]
  simp only [pullForm,map_sum,map_mul,map_prod,map_pow,eval_C,eval_form]

def inside (X : Set (HSpace n)) (L : Rows n r) (Y : Set (HSpace r)) :=
  X ∩ project L ⁻¹' Y

theorem alg_inside (ax : ProjAlg n X) (ok : NoBase X L) (ay : ProjAlg r Y) :
    ProjAlg n (inside X L Y) := by
  obtain ⟨F,hF,dF⟩ := ax
  obtain ⟨G,hG,dG⟩ := ay
  refine ⟨F ∪ pullForm L '' G,?_,?_⟩
  · rintro f (hf|⟨g,hg,rfl⟩)
    · exact hF f hf
    obtain ⟨e,he⟩ := hG g hg
    exact ⟨_,pull_hom L he⟩
  intro x
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨z,nz,rfl,zero⟩ := (dF _).mp hx
    have nv := ok _ nz hx
    rw [mem_preimage,project_point _ nz] at hy
    obtain ⟨v,hv,eq,zv⟩ := (dG _).mp hy
    obtain ⟨a,_,ha⟩ := (ProjectiveImages.projPt_eq_iff nv hv).mp eq.symm
    have line : value L z = a • v := funext ha
    refine ⟨z,nz,rfl,?_⟩
    rintro f (hf|⟨g,hg,rfl⟩)
    · exact zero _ hf
    obtain ⟨e,he⟩ := hG g hg
    rw [eval_pull,line,Segre.eval_scale he,zv _ hg,mul_zero]
  rintro ⟨z,nz,rfl,zero⟩
  have hx := (dF _).mpr ⟨z,nz,rfl,fun f hf => zero f (Or.inl hf)⟩
  refine ⟨hx,?_⟩
  rw [mem_preimage,project_point _ nz]
  apply (dG _).mpr
  refine ⟨_,ok _ nz hx,rfl,?_⟩
  intro g hg
  rw [← eval_pull]
  exact zero _ (Or.inr ⟨g,hg,rfl⟩)

theorem small_inside (ax : ProjAlg n X) (ok : NoBase X L) (sy : SmallSupport r k Y) :
    SmallSupport n k (inside X L Y) := by
  obtain ⟨alg,B,hB⟩ := sy
  let D : Fin (k+1) → Vec n := fun i j => ∑ l, B i l * L (l,j)
  refine ⟨alg_inside ax ok alg,D,?_⟩
  rintro z nz ⟨hx,hy⟩
  rw [mem_preimage,project_point _ nz] at hy
  obtain ⟨i,hi⟩ := hB _ (ok _ nz hx) hy
  refine ⟨i,?_⟩
  simp only [D,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simpa only [value,Finset.mul_sum] using hi
end R03Layer.Projection
end

noncomputable section

namespace R03Layer.Transverse

section
open OMA.S_wp_hodge_conjecture Function Set Module Projection
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical BigOperators
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {c : Data r A} {b : Data d W} {M : Operator n r}
    {x : HSpace n} {p : Var r d}

def ratio (z w : Vec r) := (∑ i, z i * star (w i)) / Projection.normSq w

lemma ratio_smul {w : Vec r} (nw : w ≠ 0) (a : ℂ) : ratio (a • w) w = a := by
  unfold ratio Projection.normSq
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  exact mul_div_cancel_right₀ _ (normSum_ne_zero' nw)

lemma ratio_cont {T : Type} [TopologicalSpace T] {U : Set T} {z w : T → Vec r}
    (cz : ContinuousOn z U) (cw : ContinuousOn w U) (nw : ∀ x ∈ U, w x ≠ 0) :
    ContinuousOn (fun x => ratio (z x) (w x)) U := by
  have ev (i) : ContinuousOn (fun x => z x i) U := (continuous_apply i).comp_continuousOn cz
  have ew (i) : ContinuousOn (fun x => w x i) U := (continuous_apply i).comp_continuousOn cw
  exact (continuousOn_finsetSum _ (fun i _ => (ev i).mul (ew i).star)).div
    (continuousOn_finsetSum _ (fun i _ => (ew i).mul (ew i).star))
    (fun x hx => normSum_ne_zero' (nw x hx))

def patch (c : Data r A) (b : Data d W) (M : Operator n r) :=
  (A ∩ c.V) ∩ Projection.project (rows M) ⁻¹' (W ∩ b.V)

def scene (c : Data r A) (b : Data d W) (M : Operator n r) (x : HSpace n) : Var r d :=
  let u := c.coord x
  let v := b.coord (Projection.project (rows M) x)
  (u,v,ratio (M (c.z u)) (b.z v))

def point (c : Data r A) (p : Var r d) := projPt (c.z p.1)

lemma from_patch (nb : NoBase A (rows M)) (hx : x ∈ patch c b M) :
    scene c b M x ∈ openPart c b ∧ equation c b M (scene c b M x) = 0 ∧
      point c (scene c b M x) = x := by
  let u := c.coord x
  let v := b.coord (Projection.project (rows M) x)
  obtain ⟨hu,cu⟩ := c.section_on hx.1
  obtain ⟨hv,bv⟩ := b.section_on hx.2
  obtain ⟨ng,hg⟩ := c.lift.2.2 _ hu
  have nh := (b.lift.2.2 _ hv).1
  have m : M (c.z u) ≠ 0 := by rw [← value_rows]; exact nb _ ng hg
  have eq : projPt (M (c.z u)) = projPt (b.z v) := by
    change projPt (c.z u) = x at cu
    change projPt (b.z v) = Projection.project (rows M) x at bv
    rw [bv,← value_rows,← project_point _ ng,cu]
  obtain ⟨a,na,par⟩ := (ProjectiveImages.projPt_eq_iff m nh).mp eq
  have e : M (c.z u) = a • b.z v := funext par
  have h : scene c b M x = (u,v,a) := by
    change (u,v,ratio (M (c.z u)) (b.z v)) = _
    rw [e,ratio_smul nh]
  rw [h]
  exact ⟨⟨hu,hv,na⟩,sub_eq_zero.mpr e,cu⟩
end

section
open OMA.S_wp_hodge_conjecture Function Set Projection Filter
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {z : Vec n} {a : ℂ}

def punctured (A : Set (HSpace n)) : Set (Vec n) := {z | z ≠ 0 ∧ projPt z ∈ A}

lemma punctured_scale (hz : z ∈ punctured A) (ha : a ≠ 0) : a • z ∈ punctured A :=
  ⟨smul_ne_zero ha hz.1,by rw [projPt_smul _ ha]; exact hz.2⟩

lemma punctured_cont : ContinuousOn projPt (punctured A) :=
  fun _ hz => (GeometricExtension.contDiffAt_projPt hz.1 1).continuousAt.continuousWithinAt

lemma cone_closed (cl : IsClosed A) : IsClosed (insert 0 (punctured A)) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have nz : z ≠ 0 := fun e => hz (Or.inl e)
  have out : projPt z ∈ Aᶜ := fun h => hz (Or.inr ⟨nz,h⟩)
  have cont := (GeometricExtension.contDiffAt_projPt nz 1).continuousAt
  have away : ({0} : Set (Vec n))ᶜ ∈ 𝓝 z := isClosed_singleton.isOpen_compl.mem_nhds nz
  filter_upwards [away,cont.eventually (cl.isOpen_compl.mem_nhds out)] with y ne h
  exact fun k => k.elim (fun eq => ne eq) fun hy => h hy.2

def col (j : Fin (n+1)) (x : HSpace n) : Vec n := fun i => x (i,j)

lemma col_cont (j : Fin (n+1)) : Continuous (col j) :=
  continuous_pi fun i => continuous_apply (i,j)

lemma col_eq (j : Fin (n+1)) (z : Vec n) :
    col j (projPt z) = (star (z j) / Projection.normSq z) • z := by
  funext i
  simp only [col,projPt,Projection.normSq,Pi.smul_apply,smul_eq_mul]
  ring

lemma good_column (alg : ProjAlg n A) {x} (hx : x ∈ A) :
    ∃ j, col j x ∈ punctured A := by
  obtain ⟨z,nz,rfl⟩ := representation alg hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  refine ⟨j,?_⟩
  rw [col_eq]
  exact punctured_scale ⟨nz,hx⟩ (div_ne_zero (star_ne_zero.mpr hj) (normSum_ne_zero' nz))

lemma line_preconnected (z : Vec n) :
    IsPreconnected ((fun a : ℂ => a • z) '' ({0} : Set ℂ)ᶜ) := by
  have h := isConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) (0:ℂ)
  exact h.isPreconnected.image _ (by fun_prop)

lemma col_closure {K L : Set (Vec n)} (ck : IsClosed K) (cl : IsClosed L)
    (cover : punctured A ⊆ K ∪ L) (sep : ¬(punctured A ∩ (K ∩ L)).Nonempty)
    (j : Fin (n+1)) :
    closure (projPt '' (punctured A ∩ K)) ⊆ col j ⁻¹' insert 0 K := by
  apply closure_minimal _ ((isClosed_singleton.union ck).preimage (col_cont j))
  rintro x ⟨z,⟨hz,hk⟩,rfl⟩
  rw [mem_preimage,col_eq]
  generalize star (z j) / Projection.normSq z = a
  by_cases zero : a = 0
  · simp [zero]
  right
  let R := (fun a : ℂ => a • z) '' ({0} : Set ℂ)ᶜ
  have sub : R ⊆ punctured A := by
    rintro _ ⟨c,hc,rfl⟩
    exact punctured_scale hz hc
  have hr : z ∈ R := ⟨1,one_ne_zero,one_smul ℂ z⟩
  have ar : a • z ∈ R := ⟨a,zero,rfl⟩
  by_contra miss
  obtain ⟨u,hu,hku,hlu⟩ := isPreconnected_closed_iff.mp (line_preconnected z) K L ck cl
    (sub.trans cover) ⟨z,hr,hk⟩ ⟨_,ar,(cover (sub ar)).resolve_left miss⟩
  exact sep ⟨u,sub hu,hku,hlu⟩

theorem punctured_connected (alg : ProjAlg n A) (con : IsConnected A) :
    IsConnected (punctured A) := by
  constructor
  · obtain ⟨x,hx⟩ := con.nonempty
    obtain ⟨z,nz,rfl⟩ := representation alg hx
    exact ⟨z,nz,hx⟩
  apply isPreconnected_closed_iff.mpr
  rintro K L ck cl cov ⟨z,hz,hk⟩ ⟨w,hw,hl⟩
  by_contra sep
  let P := projPt '' (punctured A ∩ K)
  let Q := projPt '' (punctured A ∩ L)
  have sub : A ⊆ closure P ∪ closure Q := by
    intro x hx
    obtain ⟨u,nu,rfl⟩ := representation alg hx
    have hu : u ∈ punctured A := ⟨nu,hx⟩
    rcases cov hu with a | a
    · exact Or.inl (subset_closure ⟨u,⟨hu,a⟩,rfl⟩)
    exact Or.inr (subset_closure ⟨u,⟨hu,a⟩,rfl⟩)
  obtain ⟨x,hx,hp,hq⟩ := isPreconnected_closed_iff.mp con.isPreconnected _ _
    isClosed_closure isClosed_closure sub
    ⟨projPt z,hz.2,subset_closure ⟨z,⟨hz,hk⟩,rfl⟩⟩
    ⟨projPt w,hw.2,subset_closure ⟨w,⟨hw,hl⟩,rfl⟩⟩
  obtain ⟨j,hj⟩ := good_column alg hx
  have a : col j x ∈ insert 0 K := col_closure ck cl cov sep j hp
  have b : col j x ∈ insert 0 L := col_closure cl ck (by rwa [union_comm])
    (by rwa [inter_comm L K]) j hq
  exact sep ⟨_,hj,a.resolve_left hj.1,b.resolve_left hj.1⟩
end

section
open OMA.S_wp_hodge_conjecture Function Set Projection Barrier Filter
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {c : Data r A} {b : Data d W} {p : Vec n × Vec r} {z : Vec n}

def chunk (c : Data r A) := punctured A ∩ projPt ⁻¹' c.V

def coor (c : Data r A) (z : Vec n) := c.coord (projPt z)

def factor (c : Data r A) (z : Vec n) := ratio z (c.z (coor c z))

lemma coor_mem (hz : z ∈ chunk c) : coor c z ∈ c.U :=
  (c.section_on ⟨hz.1.2,hz.2⟩).1

lemma factor_eq (hz : z ∈ chunk c) :
    factor c z ≠ 0 ∧ factor c z • c.z (coor c z) = z := by
  have nw := (c.lift.2.2 _ (coor_mem hz)).1
  have eq : projPt z = projPt (c.z (coor c z)) := (c.section_on ⟨hz.1.2,hz.2⟩).2.symm
  obtain ⟨a,ha,h⟩ := (ProjectiveImages.projPt_eq_iff hz.1.1 nw).mp eq
  have e : z = a • c.z (coor c z) := funext h
  have f : factor c z = a := by
    unfold factor
    conv_lhs => arg 1; rw [e]
    exact ratio_smul nw _
  rw [f]
  exact ⟨ha,e.symm⟩

lemma coor_cont (c : Data r A) : ContinuousOn (coor c) (chunk c) :=
  c.continuousCoord.comp (punctured_cont.mono inter_subset_left) (fun _ h => ⟨h.1.2,h.2⟩)

lemma factor_cont (c : Data r A) : ContinuousOn (factor c) (chunk c) :=
  ratio_cont continuousOn_id
    (c.lift.2.1.continuousOn.comp (coor_cont c) (fun _ h => coor_mem h))
    (fun _ h => (c.lift.2.2 _ (coor_mem h)).1)
end
end R03Layer.Transverse
end

section

namespace R03Layer.Weight
open scoped BigOperators
open Complex Function

noncomputable section

abbrev CSpace (d : ℕ) := Fin d → ℂ

abbrev Idx (d : ℕ) := Σ _ : Fin d, Fin 2

abbrev Alt (d r : ℕ) := CSpace d [⋀^Fin r]→L[ℝ] ℂ

def B (d : ℕ) : Module.Basis (Idx d) ℝ (CSpace d) := Pi.basis fun _ => basisOneI
variable {d r : ℕ}

def quarter (x : Idx d) : Idx d := ⟨x.1,1 - x.2⟩

lemma quarter_inj : Injective (quarter (d := d)) := by
  have h : LeftInverse (quarter (d := d)) quarter := by
    rintro ⟨a,b⟩
    simp [quarter]
  exact h.injective

lemma quarter_ne (x : Idx d) : quarter x ≠ x := by
  obtain ⟨a,b⟩ := x
  intro h
  have eq := congrArg (fun j : Idx d => j.2) h
  change (1 : Fin 2) - b = b at eq
  fin_cases b <;> revert eq <;> decide

lemma quarter_axis (x : Idx d) :
    I • B d x = B d (quarter x) ∨ I • B d x = (-1 : ℝ) • B d (quarter x) := by
  obtain ⟨a,b⟩ := x
  fin_cases b
  · left
    change I • B d ⟨a,0⟩ = B d ⟨a,1⟩
    funext i
    by_cases h : i = a <;> simp [B,h]
  · right
    change I • B d ⟨a,1⟩ = (-1 : ℝ) • B d ⟨a,0⟩
    funext i
    by_cases h : i = a <;> simp [B,h,Complex.I_mul_I]

lemma quarter_norm (F : Alt d r) (s : Fin r → Idx d) (i : Fin r) :
    ‖F (update (B d ∘ s) i (I • B d (s i)))‖ =
      ‖F (B d ∘ update s i (quarter (s i)))‖ := by
  rw [comp_update]
  rcases quarter_axis (s i) with h | h
  · rw [h]
  rw [h,F.map_update_smul,neg_one_smul,norm_neg]

lemma nonzero_on_basis {F : Alt d r} (hf : F ≠ 0) :
    ∃ s : Fin r → Idx d, F (B d ∘ s) ≠ 0 := by
  by_contra! h
  have he : F.toAlternatingMap.toMultilinearMap = 0 := by
    apply Module.Basis.ext_multilinear (fun _ => B d)
    exact fun s => h s
  apply hf
  exact ContinuousAlternatingMap.ext fun v => MultilinearMap.congr_fun he v

theorem weight_bound {F : Alt d r} (hf : F ≠ 0) (lam : ℂ)
    (eigen : ∀ v : Fin r → CSpace d, ∑ i, F (update v i (I • v i)) = lam * F v) :
    ‖lam‖ + (r : ℝ) ≤ 2 * (d : ℝ) := by
  classical
  obtain ⟨w,hw⟩ := nonzero_on_basis hf
  obtain ⟨s,_,max⟩ := Finset.exists_max_image Finset.univ
    (fun x => ‖F (B d ∘ x)‖) ⟨w,Finset.mem_univ _⟩
  have pos : 0 < ‖F (B d ∘ s)‖ := (norm_pos_iff.mpr hw).trans_le (max w (Finset.mem_univ w))
  have inj : Injective s := by
    by_contra hn
    have ne : ¬ Injective (B d ∘ s) := fun h => hn (Injective.of_comp h)
    exact (norm_pos_iff.mp pos) (F.map_eq_zero_of_not_injective _ ne)
  let R := Finset.univ.image s
  let S := Finset.univ.filter (fun i => quarter (s i) ∉ R)
  have count : S.card + r ≤ 2*d := by
    have h : S.card ≤ ((Finset.univ : Finset (Idx d)) \ R).card := by
      apply Finset.card_le_card_of_injOn (quarter ∘ s)
      · intro i hi
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      exact (quarter_inj.comp inj).injOn
    have eq := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
    have card : R.card = r := by
      rw [show R = Finset.univ.image s from rfl, Finset.card_image_of_injective _ inj]
      simp
    rw [card, Finset.card_univ] at eq
    have e : Fintype.card (Idx d) = 2*d := by
      simp [Idx,Fintype.card_sigma,Nat.mul_comm]
    rw [e] at eq
    omega
  let term (i : Fin r) := F (update (B d ∘ s) i (I • B d (s i)))
  have eval : ∑ i ∈ S, term i = lam * F (B d ∘ s) := by
    refine (Finset.sum_subset (s₁ := S) (Finset.subset_univ S) ?_).trans (eigen _)
    intro i _ hi
    have hi' : quarter (s i) ∈ R := by simpa [S] using hi
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hi'
    have ne : i ≠ j := by
      intro e
      subst j
      exact quarter_ne (s i) eq.symm
    apply norm_eq_zero.mp
    unfold term
    rw [quarter_norm]
    have hz : F (B d ∘ update s i (quarter (s i))) = 0 := by
      apply F.map_eq_zero_of_eq _ _ ne
      simp [Function.comp,update_of_ne ne.symm,eq]
    rw [hz,norm_zero]
  have estimate : ‖lam‖ * ‖F (B d ∘ s)‖ ≤ (S.card : ℝ) * ‖F (B d ∘ s)‖ := by
    rw [← norm_mul, ← eval]
    apply (norm_sum_le S term).trans
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i _
    unfold term
    rw [quarter_norm]
    exact max _ (Finset.mem_univ _)
  have le := le_of_mul_le_mul_right estimate pos
  exact (add_le_add_left le _).trans (by exact_mod_cast count)
end
end R03Layer.Weight
end

section

namespace R03Layer.Weight
open scoped BigOperators
open Complex Function

noncomputable section
variable {d r a b : ℕ}

def Character (F : Alt d r) (a b : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin r → CSpace d,
    F (fun i => z • v i) = (z ^ a * (star z) ^ b) * F v

lemma beyond_circle {F : Alt d r} (char : Character F a b) (degree : a+b = r)
    (z : ℂ) (nz : z ≠ 0) (v : Fin r → CSpace d) :
    F (fun i => z • v i) = (z^a * (star z)^b) * F v := by
  obtain ⟨c,w,hw,rfl⟩ : ∃ (c : ℝ) (w : ℂ), ‖w‖ = 1 ∧ c • w = z := by
    refine ⟨‖z‖,‖z‖⁻¹ • z,?_,smul_inv_smul₀ (norm_ne_zero_iff.mpr nz) z⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  have h := F.map_smul_univ (fun _ => c) (fun i => w • v i)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,char w hw] at h
  simp_rw [smul_assoc]
  have hc : c ^ r = c ^ a * c ^ b := by rw [← degree,pow_add]
  rw [h,star_smul,star_trivial c,Complex.real_smul,Complex.real_smul,Complex.real_smul,
      hc,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,mul_pow,mul_pow]
  ring

def ray (t : ℝ) : ℂ := 1 + t • I

lemma ray_nonzero (t : ℝ) : ray t ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp [ray,Complex.real_smul] at e

lemma ray_deriv : HasDerivAt ray I 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const I).const_add 1
  rw [one_smul] at h
  exact h

lemma conj_ray_deriv : HasDerivAt (fun t => star (ray t)) (-I) (0 : ℝ) := by
  simpa [ray,star_smul,Complex.star_def] using
    ((hasDerivAt_id' (0 : ℝ)).smul_const (-I)).const_add 1

theorem infinitesimal {F : Alt d r} (char : Character F a b) (degree : a+b = r)
    (v : Fin r → CSpace d) :
    ∑ i, F (update v i (I • v i)) = ((a : ℂ) - (b : ℂ)) * I * F v := by
  have base : ray 0 = 1 := by simp [ray]
  have lhs := (F.hasFDerivAt _).comp_hasDerivAt (0 : ℝ) (ray_deriv.smul_const v)
  have rhs := ((ray_deriv.pow a).mul (conj_ray_deriv.pow b)).mul_const (F v)
  have eq : F ∘ (fun t => ray t • v) =
      fun t => ((ray t)^a * (star (ray t))^b) * F v :=
    funext fun t => beyond_circle char degree _ (ray_nonzero t) v
  rw [eq] at lhs
  have ee := lhs.unique rhs
  simp only [ContinuousMultilinearMap.linearDeriv_apply,Pi.pow_apply,
    base,one_smul,star_one,one_pow,mul_one,one_mul,Pi.smul_apply] at ee
  exact ee.trans (by ring)

theorem allowable {F : Alt d r} (hf : F ≠ 0) (char : Character F a b)
    (degree : a+b = r) : a ≤ d ∧ b ≤ d := by
  have h := weight_bound hf _ (infinitesimal char degree)
  rw [norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← degree,Nat.cast_add] at h
  have la := le_abs_self ((a : ℝ) - b)
  have lb := neg_le_abs ((a : ℝ) - b)
  constructor
  · have : (a : ℝ) ≤ d := by linarith
    exact_mod_cast this
  · have : (b : ℝ) ≤ d := by linarith
    exact_mod_cast this
end
end R03Layer.Weight
end

section

namespace R03Layer
open scoped BigOperators

noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

abbrev Forms (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ) :=
  E → E [⋀^Fin r]→L[ℝ] ℂ
end
end R03Layer
end

section

namespace R03Layer
open Weight
open scoped BigOperators

noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d r a b : ℕ}

abbrev TangentData (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) :=
  Set (E × (CSpace d →L[ℝ] E))

def IsPure (T : TangentData E d) (a b : ℕ) (ω : Forms E r) : Prop :=
  (∀ j : ℕ, ContDiff ℝ j ω) ∧ ∀ p ∈ T,
    (∀ v : Fin (r+1) → CSpace d, extDeriv ω p.1 (fun i => p.2 (v i)) = 0) ∧
    Character ((ω p.1).compContinuousLinearMap p.2) a b
variable {T : TangentData E d} {ω η : Forms E r}

lemma IsPure.outside (h : IsPure T a b ω) (degree : a+b = r) (out : d < a ∨ d < b)
    (p) (hp : p ∈ T) (v : Fin r → CSpace d) :
    ω p.1 (fun i => p.2 (v i)) = 0 := by
  have h0 : (ω p.1).compContinuousLinearMap p.2 = 0 := by
    by_contra ne
    obtain ⟨ha,hb⟩ := allowable ne (h.2 p hp).2 degree
    omega
  change (ω p.1).compContinuousLinearMap p.2 v = 0
  rw [h0]
  rfl
end
end R03Layer
end

noncomputable section

namespace R03Layer

section
open OMA.S_wp_hodge_conjecture MeasureTheory
open scoped Classical BigOperators ComplexConjugate
variable {n d k j a b : ℕ}

def tangentData (X : Set (HSpace n)) (d : ℕ) : TangentData (HSpace n) d :=
  {p | ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → Fin (n+1) → ℂ),
    HolLiftInto X U g ∧ ∃ u ∈ U,
      (projPt (g u),fderiv ℝ (fun t => projPt (g t)) u) = p}

lemma off_iff {X : Set (HSpace n)} {ω : AmbientForm (HSpace n) (2*k)} :
    OffDiagonalTest X d k ω ↔
      ∃ a b, a + b = 2*k ∧ a ≠ b ∧ IsPure (tangentData X d) a b ω := by
  constructor
  · rintro ⟨sm,a,b,eq,ne,h⟩
    refine ⟨a,b,eq,ne,sm,?_⟩
    rintro _ ⟨U,g,hg,u,hu,rfl⟩
    exact h U g hg u hu
  · rintro ⟨a,b,eq,ne,sm,h⟩
    refine ⟨sm,a,b,eq,ne,?_⟩
    intro U g hg u hu
    exact h _ ⟨U,g,hg,u,hu,rfl⟩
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

lemma outside_simplex (hx : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) j} (hw : IsPure (tangentData X d) a b ω)
    (deg : a+b = j) (out : d < a ∨ d < b) {s : Simplex j (HSpace n)}
    (hs : IsSmoothSimplex s) (hin : ∀ t, s t ∈ X) : simplexPeriod ω s = 0 := by
  obtain ⟨g,hg,he⟩ := hs
  rw [simplex_compute ω s g hg he]
  apply setIntegral_eq_zero_of_ae_eq_zero
  rw [← ae_restrict_iff' (closed_domain _).measurableSet]
  filter_upwards [inside_ae (n := j)] with x hxi
  have into : ∀ᶠ t in 𝓝 x, g t ∈ X := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hxi] with y hy
    let t : BarySimplex j :=
      ⟨Fin.cons (1 - ∑ i, y i) y, fun i => Fin.cases (sub_nonneg.mpr hy.2)
        (fun i => hy.1 i) i, by
          simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
          exact sub_add_cancel _ _⟩
    have e : (fun i : Fin j => t.val i.succ) = y := by
      funext i
      exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ i, y i) y i
    have et := he t
    rw [e] at et
    rw [et]
    exact hin t
  obtain ⟨p,hp,e,L,l⟩ := tangent_once hx ((hg 1).differentiable one_ne_zero x) into
  rw [← e,l]
  exact hw.outside deg out p hp (fun i => L (Pi.single i (1:ℝ)))

lemma outside_period (hx : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) j} (hw : IsPure (tangentData X d) a b ω)
    (deg : a+b = j) (out : d < a ∨ d < b) (c : Chain j (HSpace n))
    (ic : ChainIn X c) (sc : IsSmoothChain c) : period ω c = 0 := by
  unfold period Finsupp.sum
  apply Finset.sum_eq_zero
  intro s hs
  have ne := Finsupp.mem_support_iff.mp hs
  dsimp only
  rw [outside_simplex hx hw deg out (sc s ne) (ic s ne),mul_zero]
end

section
open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators
variable {n d k : ℕ} {X : Set (HSpace n)}

/-- Projective union argument from @zxcipo753, common_projection, R3. -/
lemma alg_union {Y Z : Set (HSpace n)} (hy : ProjAlg n Y) (hz : ProjAlg n Z) :
    ProjAlg n (Y ∪ Z) := by
  · obtain ⟨A, hA, a⟩ := hy
    obtain ⟨B, hB, b⟩ := hz
    refine ⟨Set.image2 (· * ·) A B, ?_, ?_⟩
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      obtain ⟨i, hi⟩ := hA u hu
      obtain ⟨j, hj⟩ := hB v hv
      exact ⟨i+j, hi.mul hj⟩
    intro x
    rw [Set.mem_union, a, b]
    constructor
    · rintro (⟨z, hn, e, h⟩ | ⟨z, hn, e, h⟩)
      · refine ⟨z, hn, e, ?_⟩
        rintro _ ⟨u, hu, v, _, rfl⟩
        rw [map_mul, h u hu, zero_mul]
      · refine ⟨z, hn, e, ?_⟩
        rintro _ ⟨u, _, v, hv, rfl⟩
        rw [map_mul, h v hv, mul_zero]
    · rintro ⟨z, hn, e, h⟩
      by_cases ha : ∀ u ∈ A, MvPolynomial.eval z u = 0
      · exact .inl ⟨z, hn, e, ha⟩
      push Not at ha
      obtain ⟨u, hu, hne⟩ := ha
      refine .inr ⟨z, hn, e, fun v hv => ?_⟩
      have hprod := h (u*v) ⟨u, hu, v, hv, rfl⟩
      rw [map_mul] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left hne

lemma point_rep (h : ProjAlg n X) {x : HSpace n} (hx : x ∈ X) :
    ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x := by
  obtain ⟨_,_,e⟩ := h
  obtain ⟨z,hz,ez,_⟩ := (e x).mp hx
  exact ⟨z,hz,ez⟩

lemma alg_finite (h : ProjAlg n X) (T : Finset (HSpace n)) (sub : (T : Set _) ⊆ X) :
    ProjAlg n (T : Set _) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨{1},?_,?_⟩
    · intro f hf
      obtain rfl := Set.mem_singleton_iff.mp hf
      exact ⟨0,MvPolynomial.isHomogeneous_one _ _⟩
    · intro x
      simp
  | @insert a T ha ih =>
    have hx : a ∈ X := sub (Finset.mem_insert_self _ _)
    have tx : (T : Set _) ⊆ X := fun _ ht => sub (Finset.mem_insert_of_mem ht)
    obtain ⟨z,nz,e⟩ := point_rep h hx
    rw [Finset.coe_insert,← Set.singleton_union]
    apply alg_union _ (ih tx)
    rw [← e]
    exact projAlg_singleton nz

lemma small_finite (h : ProjAlg n X) (T : Finset (HSpace n)) (sub : (T : Set _) ⊆ X) :
    SmallSupport n 0 (T : Set _) := by
  have alg := alg_finite h T sub
  choose z nz e using (fun p : T => point_rep alg p.property)
  have dense : Dense (GoodRows (T : Set (HSpace n)) 0) := by
    apply dense_by_charts (d := 0) (fun _ : T => univ) (fun p _ => z p)
    · intro p
      exact ⟨isOpen_univ,differentiableOn_const _,fun _ _ => ⟨nz p,by rw [e]; exact p.property⟩⟩
    · intro p hp
      exact ⟨⟨p,hp⟩,0,mem_univ _,e _⟩
  exact ⟨alg,dense.nonempty⟩
end
end R03Layer
end

noncomputable section

namespace R03Layer.Projection
open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators
variable {n d r : ℕ} {X : Set (HSpace n)} {L : Rows n r}

lemma space_alg (n : ℕ) : ProjAlg n (space n) := by
  refine ⟨∅,by simp,?_⟩
  intro x
  simp [space]

lemma unique_zero {z : Vec 0} (nz : z ≠ 0) : projPt z = projPt (1 : Vec 0) := by
  have un (i : Fin (0+1)) : i = 0 := Fin.ext (by omega)
  have h : z 0 ≠ 0 := by
    intro eq
    apply nz
    funext i
    rw [un i,eq,Pi.zero_apply]
  have e : z = z 0 • (1 : Vec 0) := by
    funext i
    simp [un i]
  exact (congrArg projPt e).trans (projPt_smul _ h)

lemma finite_of_zero (small : SmallSupport n 0 X) : X.Finite := by
  obtain ⟨L,ok,fin⟩ := finite_system small
  apply (finite_fibre small.1 ok fin (projPt (1 : Vec 0))).subset
  intro x hx
  obtain ⟨z,nz,rfl⟩ := representation small.1 hx
  exact ⟨hx,(project_point L nz).trans (unique_zero (ok _ nz hx))⟩

theorem zero_iff : SmallSupport n 0 X ↔ X ⊆ space n ∧ X.Finite := by
  refine ⟨fun h => ⟨fun _ hx => representation h.1 hx,finite_of_zero h⟩,?_⟩
  rintro ⟨sub,fin⟩
  exact fin.coe_toFinset ▸ small_finite (space_alg n) fin.toFinset (by simpa using sub)

theorem NoBase.finite (ok : NoBase X L) (ax : ProjAlg n X) (y : HSpace r) :
    {x ∈ X | project L x = y}.Finite := by
  by_cases hy : y ∈ space r
  · have point := zero_iff.mpr ⟨singleton_subset_iff.mpr hy,Set.finite_singleton y⟩
    exact finite_of_zero (small_inside ax ok point)
  apply Set.finite_empty.subset
  rintro _ ⟨hx,rfl⟩
  obtain ⟨z,nz,rfl⟩ := representation ax hx
  exact (hy ⟨_,ok _ nz hx,(project_point L nz).symm⟩).elim
end R03Layer.Projection
end

noncomputable section

namespace R03Layer.Moving

section
open OMA.S_wp_hodge_conjecture Incidence Set
open scoped Classical BigOperators
variable {n k : ℕ}

abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
end

section
open OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical
variable {n : ℕ}

abbrev End (n : ℕ) := Module.End ℂ (Vec n)

def unitVec (i : Fin (n+1)) : Vec n := Pi.single i 1

lemma vec_expand (z : Vec n) : z = ∑ i, z i • unitVec i := by
  funext j
  simp [unitVec,Finset.sum_apply,Pi.single_apply]

lemma entries (L : End n) (z : Vec n) (a : Fin (n+1)) :
    (∑ i, L (unitVec i) a * z i) = L z a := by
  conv => rhs; rw [vec_expand z,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm])

def path (P : End n) (t : ℝ) : End n :=
  (1 - (t:ℂ)) • LinearMap.id + (t:ℂ) • P

lemma path_apply (P : End n) (t : ℝ) (z : Vec n) :
    path P t z = (1 - (t:ℂ)) • z + (t:ℂ) • P z := rfl

@[simp] lemma path_zero (P : End n) (z : Vec n) : path P 0 z = z := by
  simp [path_apply]

@[simp] lemma path_one (P : End n) (z : Vec n) : path P 1 z = P z := by
  simp [path_apply]

def raw (L : End n) (x : HSpace n) : HSpace n :=
  fun a => ∑ i, ∑ j, L (unitVec i) a.1 * star (L (unitVec j) a.2) * x (i,j)

def tr (x : HSpace n) : ℂ := ∑ i, x (i,i)

def norm2 (z : Vec n) : ℂ := ∑ i, z i * star (z i)

def motion (P : End n) (p : ℝ × HSpace n) : HSpace n :=
  let y := raw (path P p.1) p.2
  fun a => y a / tr y

lemma raw_point (L : End n) (z : Vec n) (a : Fin (n+1) × Fin (n+1)) :
    raw L (projPt z) a = L z a.1 * star (L z a.2) / norm2 z := by
  unfold raw projPt norm2
  rw [← entries L z a.1,← entries L z a.2,star_sum,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_mul']
  ring

lemma tr_raw (L : End n) (z : Vec n) :
    tr (raw L (projPt z)) = norm2 (L z) / norm2 z := by
  unfold tr
  simp_rw [raw_point]
  rw [← Finset.sum_div]
  rfl

lemma motion_point (P : End n) (t : ℝ) {z : Vec n} (nz : z ≠ 0) :
    motion P (t,projPt z) = projPt (path P t z) := by
  funext a
  unfold motion
  dsimp only
  rw [raw_point,tr_raw,div_div_div_cancel_right₀ (show norm2 z ≠ 0 from normSum_ne_zero' nz)]
  rfl

lemma raw_continuous (P : End n) (a : Fin (n+1) × Fin (n+1)) :
    Continuous (fun p : ℝ × HSpace n => raw (path P p.1) p.2 a) := by
  simp only [raw,path_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

lemma motion_at (P : End n) (t : ℝ) {z : Vec n} (nz : z ≠ 0) (ne : path P t z ≠ 0) :
    ContinuousAt (motion P) (t,projPt z) := by
  have c : Continuous (fun p : ℝ × HSpace n => tr (raw (path P p.1) p.2)) :=
    continuous_finsetSum _ fun i _ => raw_continuous P (i,i)
  have nt : tr (raw (path P t) (projPt z)) ≠ 0 := by
    rw [tr_raw]
    exact div_ne_zero (normSum_ne_zero' ne) (normSum_ne_zero' nz)
  apply continuousAt_pi.mpr
  intro a
  exact (raw_continuous P a).continuousAt.div c.continuousAt nt
end
end R03Layer.Moving
end

noncomputable section

namespace R03Layer.Tube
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
end R03Layer.Tube
end

noncomputable section

namespace R03Layer.Bi

section
open OMA.S_wp_hodge_conjecture Moving Set
open scoped Classical BigOperators
variable {n m N : ℕ}

abbrev Index (n m N : ℕ) := Fin (N+1) ≃ Fin (n+1) × Fin (m+1)

def column (e : Index n m N) (b : Fin (m+1)) (i : Fin (n+1)) := e.symm (i,b)

def row (e : Index n m N) (a : Fin (n+1)) (j : Fin (m+1)) := e.symm (a,j)

def pureRow (e : Index n m N) (u : Vec n) (v : Vec m) : Vec N :=
  fun a => u (e a).1 * v (e a).2

def tensor (e : Index n m N) (x : HSpace n) (y : HSpace m) : HSpace N :=
  fun a => x ((e a.1).1,(e a.2).1) * y ((e a.1).2,(e a.2).2)

def pair (e : Index n m N) (X : Set (HSpace n)) (Y : Set (HSpace m)) : Set (HSpace N) :=
  {z | ∃ x ∈ X, ∃ y ∈ Y, tensor e x y = z}

def base (e : Index n m N) (z : HSpace N) : HSpace n :=
  fun a => ∑ j, z (column e j a.1,column e j a.2)

def fibre (e : Index n m N) (z : HSpace N) : HSpace m :=
  fun b => ∑ i, z (row e i b.1,row e i b.2)

lemma diff_base (e : Index n m N) : Differentiable ℝ (base e) := by
  unfold base
  fun_prop

lemma diff_fibre (e : Index n m N) : Differentiable ℝ (fibre e) := by
  unfold fibre
  fun_prop

lemma continuous_tensor (e : Index n m N) :
    Continuous (fun p : HSpace n × HSpace m => tensor e p.1 p.2) := by
  unfold tensor
  fun_prop

lemma pure_ne (e : Index n m N) {u : Vec n} {v : Vec m} (nu : u ≠ 0) (nv : v ≠ 0) :
    pureRow e u v ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nu
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nv
  intro eq
  have h := congrFun eq (e.symm (i,j))
  simp only [pureRow,Equiv.apply_symm_apply,Pi.zero_apply] at h
  exact (mul_ne_zero hi hj) h

lemma pure_norm (e : Index n m N) (u : Vec n) (v : Vec m) :
    norm2 (pureRow e u v) = norm2 u * norm2 v := by
  unfold norm2
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun i j => u i * star (u i) * (v j * star (v j)))]
  apply Fintype.sum_equiv e
  intro a
  simp only [pureRow,star_mul']
  ring

lemma proj_tensor (e : Index n m N) (u : Vec n) (v : Vec m) :
    projPt (pureRow e u v) = tensor e (projPt u) (projPt v) := by
  funext a
  change pureRow e u v a.1 * star (pureRow e u v a.2) / norm2 (pureRow e u v) = _
  rw [pure_norm]
  simp only [tensor,projPt,pureRow,star_mul',norm2,div_mul_div_comm]
  ring

lemma trace_mem {X : Set (HSpace n)} (alg : ProjAlg n X) {x : HSpace n} (hx : x ∈ X) :
    ∑ j, x (j,j) = 1 := by
  obtain ⟨w,nw,rfl⟩ := rep_of_mem alg hx
  exact trace_point nw

lemma base_tensor (e : Index n m N) (x : HSpace n) {y : HSpace m}
    (h : ∑ j, y (j,j) = 1) : base e (tensor e x y) = x := by
  funext a
  simp only [base,column,tensor,Equiv.apply_symm_apply,← Finset.mul_sum,h,mul_one]

lemma fibre_tensor (e : Index n m N) {x : HSpace n} (y : HSpace m)
    (h : ∑ j, x (j,j) = 1) : fibre e (tensor e x y) = y := by
  funext a
  simp only [fibre,row,tensor,Equiv.apply_symm_apply,← Finset.sum_mul,h,one_mul]
end

section
open OMA.S_wp_hodge_conjecture Moving Set MvPolynomial
open scoped Classical BigOperators
variable {n m N : ℕ}

def minor (e : Index n m N) (a b : Fin (N+1)) : MvPolynomial (Fin (N+1)) ℂ :=
  X a * X b - X (column e (e b).2 (e a).1) * X (row e (e b).1 (e a).2)

lemma minor_zero (e : Index n m N) (a b : Fin (N+1)) (u : Vec n) (v : Vec m) :
    eval (pureRow e u v) (minor e a b) = 0 := by
  simp only [minor,map_sub,map_mul,eval_X,pureRow,column,row,Equiv.apply_symm_apply]
  ring

lemma homogeneous_minor (e : Index n m N) (a b : Fin (N+1)) :
    (minor e a b).IsHomogeneous 2 :=
  ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))

lemma pull_column (e : Index n m N) (u : Vec n) (v : Vec m) (b : Fin (m+1))
    {f : MvPolynomial (Fin (n+1)) ℂ} {d : ℕ} (hom : f.IsHomogeneous d)
    (zero : eval u f = 0) : eval (pureRow e u v) (rename (column e b) f) = 0 := by
  have eq : pureRow e u v ∘ column e b = v b • u := by
    funext i; simp [pureRow,column,mul_comm]
  rw [eval_rename,eq,Segre.eval_scale hom,zero,mul_zero]

lemma pull_row (e : Index n m N) (u : Vec n) (v : Vec m) (a : Fin (n+1))
    {f : MvPolynomial (Fin (m+1)) ℂ} {d : ℕ} (hom : f.IsHomogeneous d)
    (zero : eval v f = 0) : eval (pureRow e u v) (rename (row e a) f) = 0 := by
  have eq : pureRow e u v ∘ row e a = u a • v := by
    funext j; simp [pureRow,row]
  rw [eval_rename,eq,Segre.eval_scale hom,zero,mul_zero]

def equations (e : Index n m N) (S : Set (MvPolynomial (Fin (n+1)) ℂ))
    (T : Set (MvPolynomial (Fin (m+1)) ℂ)) : Set (MvPolynomial (Fin (N+1)) ℂ) :=
  {p | (∃ a b, p = minor e a b) ∨ (∃ b, ∃ f ∈ S, p = rename (column e b) f) ∨
    (∃ a, ∃ f ∈ T, p = rename (row e a) f)}

theorem alg_pair (e : Index n m N) {X : Set (HSpace n)} {Y : Set (HSpace m)}
    (ax : ProjAlg n X) (ay : ProjAlg m Y) : ProjAlg N (pair e X Y) := by
  obtain ⟨S,hs,descX⟩ := ax
  obtain ⟨T,ht,descY⟩ := ay
  refine ⟨equations e S T,?_,?_⟩
  · rintro p (⟨a,b,rfl⟩|⟨b,f,hf,rfl⟩|⟨a,f,hf,rfl⟩)
    · exact ⟨2,homogeneous_minor _ _ _⟩
    · obtain ⟨d,hd⟩ := hs f hf
      exact ⟨d,hd.rename_isHomogeneous⟩
    obtain ⟨d,hd⟩ := ht f hf
    exact ⟨d,hd.rename_isHomogeneous⟩
  intro z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨u,nu,rfl,zu⟩ := (descX _).mp hx
    obtain ⟨v,nv,rfl,zv⟩ := (descY _).mp hy
    refine ⟨_,pure_ne e nu nv,proj_tensor e _ _,?_⟩
    rintro p (⟨a,b,rfl⟩|⟨b,f,hf,rfl⟩|⟨a,f,hf,rfl⟩)
    · exact minor_zero _ _ _ _ _
    · obtain ⟨d,hd⟩ := hs f hf
      exact pull_column _ _ _ _ hd (zu _ hf)
    obtain ⟨d,hd⟩ := ht f hf
    exact pull_row _ _ _ _ hd (zv _ hf)
  rintro ⟨w,nw,rfl,zero⟩
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nw
  have nb : w b ≠ 0 := hb
  let u := w ∘ column e (e b).2
  let v := w ∘ row e (e b).1
  have nu : u ≠ 0 := by
    intro h
    exact nb (by simpa [u,column] using congrFun h (e b).1)
  have nv : v ≠ 0 := by
    intro h
    exact nb (by simpa [v,row] using congrFun h (e b).2)
  have fact : pureRow e u v = w b • w := by
    funext a
    have h := zero _ (Or.inl ⟨a,b,rfl⟩)
    simp only [minor,map_sub,map_mul,eval_X,sub_eq_zero] at h
    rw [Pi.smul_apply,smul_eq_mul,mul_comm (w b)]
    exact h.symm
  refine ⟨projPt u,(descX _).mpr ⟨u,nu,rfl,?_⟩,projPt v,(descY _).mpr ⟨v,nv,rfl,?_⟩,?_⟩
  · intro f hf
    have h := zero _ (Or.inr (Or.inl ⟨(e b).2,f,hf,rfl⟩))
    rwa [eval_rename] at h
  · intro f hf
    have h := zero _ (Or.inr (Or.inr ⟨(e b).1,f,hf,rfl⟩))
    rwa [eval_rename] at h
  rw [← proj_tensor,fact,projPt_smul _ nb]
end
end R03Layer.Bi
end

noncomputable section

namespace R03Layer.Segre

section
open OMA.S_wp_hodge_conjecture GeometricExtension Set Filter
open scoped Classical Topology BigOperators
variable {n N m d D : ℕ} {X : Set (HSpace n)}

abbrev Combined (m d : ℕ) := HChartSpace ((m+1)*d)

def split (m d : ℕ) : Combined m d ≃L[ℂ] (Slot m → HChartSpace d) :=
  (LinearEquiv.ofFinrankEq (R := ℂ) (M := Combined m d) (M' := Slot m → HChartSpace d)
    (by simp [Combined,HChartSpace,Slot,Module.finrank_pi_fintype])).toContinuousLinearEquiv

def part (d : ℕ) (i : Slot m) : Combined m d →L[ℂ] HChartSpace d :=
  (ContinuousLinearMap.proj i).comp (split m d).toContinuousLinearMap

def combinedOpen (m : ℕ) (U : Slot m → Set (HChartSpace d)) : Set (Combined m d) :=
  ⋂ i : Slot m, part d i ⁻¹' U i

def combinedLift (e : Label n m N) (g : Slot m → HChartSpace d → Row n ℂ)
    (x : Combined m d) := rowProd e (fun i => g i (part d i x))

lemma hol_prod {f : Slot m → Combined m d → ℂ} {S : Set (Combined m d)}
    (diff : ∀ i, DifferentiableOn ℂ (f i) S) (t : Finset (Slot m)) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ t, f i x) S := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableOn_const _
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (diff i).mul ih

lemma combined_hol (e : Label n m N) {U : Slot m → Set (HChartSpace d)}
    {g : Slot m → HChartSpace d → Row n ℂ} (hol : ∀ i, HolLiftInto X (U i) (g i)) :
    HolLiftInto (power e X) (combinedOpen m U) (combinedLift e g) := by
  refine ⟨isOpen_iInter_of_finite fun i => (hol i).1.preimage (part d i).continuous,?_,?_⟩
  · apply differentiableOn_pi.mpr
    intro a
    refine hol_prod (S := combinedOpen m U) (f := fun i x => g i (part d i x) (e a i)) ?_ Finset.univ
    intro i
    apply (differentiableOn_pi.mp (hol i).2.1 _).comp (part d i).differentiable.differentiableOn
    exact fun _ hu => mem_iInter.mp hu i
  intro u hu
  have data (i : Slot m) := (hol i).2.2 _ (show part d i u ∈ U i from mem_iInter.mp hu i)
  exact ⟨nz_row e _ (fun i => (data i).1),_,data,(line_product e _).symm⟩

lemma project_combined (e : Label n m N) (i : Slot m) {U : Slot m → Set (HChartSpace d)}
    {g : Slot m → HChartSpace d → Row n ℂ} (hol : ∀ i, HolLiftInto X (U i) (g i))
    {x : Combined m d} (hx : x ∈ combinedOpen m U) :
    project e i (projPt (combinedLift e g x)) = projPt (g i (part d i x)) := by
  let z := fun t => g t (part d t x)
  have eq : projPt (combinedLift e g x) = matProd e (fun t => projPt (z t)) :=
    line_product e z
  rw [eq]
  exact trace_product e i _ (fun t =>
    trace_point ((hol t).2.2 _ (show part d t x ∈ U t from mem_iInter.mp hx t)).1)

lemma project_diff (e : Label n m N) (i : Slot m) : Differentiable ℝ (project e i) := by
  intro x
  apply differentiableAt_pi.mpr
  intro a
  change DifferentiableAt ℝ (fun y : HSpace N =>
    ∑ b : Fin m → Fin (n+1), y (slice e i b a.1,slice e i b a.2)) x
  apply DifferentiableAt.fun_sum
  intro b _
  fun_prop

lemma hol_differentiable {U : Set (HChartSpace d)} {g : HChartSpace d → Row n ℂ}
    (h : HolLiftInto X U g) {x : HChartSpace d} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun t => projPt (g t)) x :=
  ((contDiffAt_projPt (h.2.2 x hx).1 1).differentiableAt one_ne_zero).comp x
    ((h.2.1.differentiableAt (h.1.mem_nhds hx)).restrictScalars ℝ)

lemma combined_immersive (e : Label n m N) {U : Slot m → Set (HChartSpace d)}
    {g : Slot m → HChartSpace d → Row n ℂ} (hol : ∀ i, HolLiftInto X (U i) (g i))
    (imm : ∀ i, ∀ u ∈ U i, Function.Injective (fderiv ℝ (fun t => projPt (g i t)) u))
    (x : Combined m d) (hx : x ∈ combinedOpen m U) :
    Function.Injective (fderiv ℝ (fun t => projPt (combinedLift e g t)) x) := by
  have hg := combined_hol e hol
  intro v w eq
  apply (split m d).injective
  funext i
  have ui : part d i x ∈ U i := mem_iInter.mp hx i
  apply imm i _ ui
  let F := fun t => projPt (combinedLift e g t)
  let P := (part d i).restrictScalars ℝ
  have localEq : (project e i ∘ F) =ᶠ[𝓝 x] ((fun t => projPt (g i t)) ∘ P) := by
    filter_upwards [hg.1.mem_nhds hx] with y hy
    exact project_combined e i hol hy
  have de := localEq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (project_diff e i _) (hol_differentiable hg hx),
    fderiv_comp (f := P) x (hol_differentiable (hol i) ui) P.differentiableAt,
    ContinuousLinearMap.fderiv] at de
  have same := congrArg (fderiv ℝ (project e i) (F x)) eq
  exact (DFunLike.congr_fun de v).symm.trans (same.trans (DFunLike.congr_fun de w))
end

section
open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators
variable {n N m d : ℕ} {X : Set (HSpace n)}

lemma reconstruct (e : Label n m N) {y : HSpace N} (hy : y ∈ power e X) :
    matProd e (fun i => project e i y) = y := by
  obtain ⟨z,hz,rfl⟩ := hy
  have h (i : Slot m) : project e i (matProd e (fun j => projPt (z j))) = projPt (z i) :=
    trace_product e i _ (fun j => trace_point (hz j).1)
  simp_rw [h]

def rowOpen (e : Label n m N) (V : Slot m → Set (HSpace n)) : Set (HSpace N) :=
  ⋂ i, project e i ⁻¹' V i

lemma chart_image (e : Label n m N) {U : Slot m → Set (HChartSpace d)}
    {g : Slot m → HChartSpace d → Row n ℂ} (hol : ∀ i, HolLiftInto X (U i) (g i))
    {V : Slot m → Set (HSpace n)}
    (eq : ∀ i, (fun t => projPt (g i t)) '' U i = X ∩ V i) :
    (fun t => projPt (combinedLift e g t)) '' combinedOpen m U = power e X ∩ rowOpen e V := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨((combined_hol e hol).2.2 x hx).2,mem_iInter.mpr ?_⟩
    intro i
    change project e i _ ∈ V i
    rw [project_combined e i hol hx]
    have h : projPt (g i (part d i x)) ∈ X ∩ V i := by
      rw [← eq]
      exact ⟨_,mem_iInter.mp hx i,rfl⟩
    exact h.2
  rintro ⟨hy,hv⟩
  have pre (i : Slot m) : ∃ t ∈ U i, projPt (g i t) = project e i y := by
    have h : project e i y ∈ X ∩ V i := ⟨project_power e i X hy,mem_iInter.mp hv i⟩
    rwa [← eq] at h
  choose t ht et using pre
  let x := (split m d).symm t
  have part_x (i : Slot m) : part d i x = t i :=
    congrFun ((split m d).apply_symm_apply t) i
  refine ⟨x,mem_iInter.mpr (fun i => ?_),?_⟩
  · change part d i x ∈ U i
    rw [part_x]; exact ht i
  · have form : projPt (combinedLift e g x) =
        matProd e (fun i => projPt (g i (part d i x))) := line_product e _
    change projPt (combinedLift e g x) = y
    rw [form]
    simp_rw [part_x,et]
    exact reconstruct e hy

def combinedInverse (e : Label n m N) (h : Slot m → HSpace n → HChartSpace d)
    (y : HSpace N) : Combined m d :=
  (split m d).symm (fun i => h i (project e i y))

lemma inverse_continuous (e : Label n m N)
    {V : Slot m → Set (HSpace n)} {h : Slot m → HSpace n → HChartSpace d}
    (cont : ∀ i, ContinuousOn (h i) (X ∩ V i)) :
    ContinuousOn (combinedInverse e h) (power e X ∩ rowOpen e V) := by
  apply (split m d).symm.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  apply (cont i).comp (project e i).continuous.continuousOn
  exact fun y hy => ⟨project_power e i X hy.1,mem_iInter.mp hy.2 i⟩

lemma inverse_left (e : Label n m N) {U : Slot m → Set (HChartSpace d)}
    {g : Slot m → HChartSpace d → Row n ℂ} (hol : ∀ i, HolLiftInto X (U i) (g i))
    {h : Slot m → HSpace n → HChartSpace d}
    (left : ∀ i, ∀ u ∈ U i, h i (projPt (g i u)) = u)
    (x : Combined m d) (hx : x ∈ combinedOpen m U) :
    combinedInverse e h (projPt (combinedLift e g x)) = x := by
  apply (split m d).injective
  rw [combinedInverse,ContinuousLinearEquiv.apply_symm_apply]
  funext i
  rw [project_combined e i hol hx]
  exact left i _ (mem_iInter.mp hx i)

theorem smooth_power (e : Label n m N) (hx : SmoothProj n d X) :
    SmoothProj N ((m+1)*d) (power e X) := by
  refine ⟨power_alg e hx.1,connected_power e hx.1 hx.2.1,?_⟩
  intro y hy
  choose U V g h data using fun i => hx.2.2 _ (project_power e i X hy)
  have hol (i : Slot m) := (data i).1
  refine ⟨combinedOpen m U,rowOpen e V,combinedLift e g,combinedInverse e h,combined_hol e hol,
    isOpen_iInter_of_finite fun i => (data i).2.1.preimage (project e i).continuous,
    mem_iInter.mpr (fun i => (data i).2.2.1),chart_image e hol (fun i => (data i).2.2.2.1),
    inverse_continuous e (fun i => (data i).2.2.2.2.1),
    inverse_left e hol (fun i => (data i).2.2.2.2.2.1),
    combined_immersive e hol (fun i => (data i).2.2.2.2.2.2)⟩
end
end R03Layer.Segre
end

noncomputable section

namespace R03Layer.Bi

section
open OMA.S_wp_hodge_conjecture Moving Set Filter
open scoped Classical BigOperators Topology
variable {n m N d r : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace m)}

def pack (d r : ℕ) : HChartSpace (d+r) ≃L[ℂ] HChartSpace d × HChartSpace r :=
  (LinearEquiv.ofFinrankEq (R:=ℂ) (M:=HChartSpace (d+r)) (M':=HChartSpace d × HChartSpace r)
    (by simp [HChartSpace,Module.finrank_prod])).toContinuousLinearEquiv

def left (d r : ℕ) : HChartSpace (d+r) →L[ℂ] HChartSpace d :=
  (ContinuousLinearMap.fst ℂ _ _).comp (pack d r).toContinuousLinearMap

def right (d r : ℕ) : HChartSpace (d+r) →L[ℂ] HChartSpace r :=
  (ContinuousLinearMap.snd ℂ _ _).comp (pack d r).toContinuousLinearMap

def joint (U : Set (HChartSpace d)) (V : Set (HChartSpace r)) :=
  pack d r ⁻¹' (U ×ˢ V)

def jointLift (e : Index n m N) (g : HChartSpace d → Vec n) (h : HChartSpace r → Vec m)
    (z : HChartSpace (d+r)) := pureRow e (g (left d r z)) (h (right d r z))

def both (e : Index n m N) (U : Set (HSpace n)) (V : Set (HSpace m)) :=
  base e ⁻¹' U ∩ fibre e ⁻¹' V

def jointRead (e : Index n m N) (f : HSpace n → HChartSpace d) (l : HSpace m → HChartSpace r)
    (z : HSpace N) : HChartSpace (d+r) := (pack d r).symm (f (base e z),l (fibre e z))

theorem connected_pair (e : Index n m N) (hx : IsConnected X) (hy : IsConnected Y) :
    IsConnected (pair e X Y) := by
  have eq : pair e X Y = (fun p : HSpace n × HSpace m => tensor e p.1 p.2) '' (X ×ˢ Y) := by
    ext z
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨x,hx,y,hy,rfl⟩
  rw [eq]
  exact (hx.prod hy).image _ (continuous_tensor e).continuousOn
variable (e : Index n m N) {U : Set (HChartSpace d)} {V : Set (HChartSpace r)}
    {g : HChartSpace d → Vec n} {h : HChartSpace r → Vec m}

lemma joint_hol (hg : HolLiftInto X U g) (hh : HolLiftInto Y V h) :
    HolLiftInto (pair e X Y) (joint U V) (jointLift e g h) := by
  refine ⟨(hg.1.prod hh.1).preimage (pack d r).continuous,?_,?_⟩
  · intro z hz
    have dg := (hg.2.1.differentiableAt (hg.1.mem_nhds (show left d r z ∈ U from hz.1))).comp
      z (left d r).differentiableAt
    have dh := (hh.2.1.differentiableAt (hh.1.mem_nhds (show right d r z ∈ V from hz.2))).comp
      z (right d r).differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro i
    exact (differentiableAt_pi.mp dg (e i).1).mul (differentiableAt_pi.mp dh (e i).2)
  intro z hz
  obtain ⟨nu,x⟩ := hg.2.2 (left d r z) hz.1
  obtain ⟨nv,y⟩ := hh.2.2 (right d r z) hz.2
  exact ⟨pure_ne e nu nv,_,x,_,y,(proj_tensor e _ _).symm⟩

lemma first_joint (hh : HolLiftInto Y V h) (g : HChartSpace d → Vec n)
    {z : HChartSpace (d+r)} (hz : right d r z ∈ V) :
    base e (projPt (jointLift e g h z)) = projPt (g (left d r z)) := by
  rw [jointLift,proj_tensor,base_tensor _ _ (trace_point (hh.2.2 _ hz).1)]

lemma second_joint (hg : HolLiftInto X U g) (h : HChartSpace r → Vec m)
    {z : HChartSpace (d+r)} (hz : left d r z ∈ U) :
    fibre e (projPt (jointLift e g h z)) = projPt (h (right d r z)) := by
  rw [jointLift,proj_tensor,fibre_tensor _ _ (trace_point (hg.2.2 _ hz).1)]

lemma detect {d r n N : ℕ} {f : HChartSpace d → HSpace n}
    {G : HChartSpace r → HSpace N} {P : HSpace N → HSpace n}
    (L : HChartSpace r →L[ℂ] HChartSpace d)
    {x v w : HChartSpace r} (eq : P ∘ G =ᶠ[𝓝 x] f ∘ L)
    (df : DifferentiableAt ℝ f (L x)) (dG : DifferentiableAt ℝ G x)
    (dP : DifferentiableAt ℝ P (G x))
    (inj : Function.Injective (fderiv ℝ f (L x)))
    (same : fderiv ℝ G x v = fderiv ℝ G x w) : L v = L w := by
  let R := L.restrictScalars ℝ
  have he : fderiv ℝ (P ∘ G) x = fderiv ℝ (f ∘ R) x := eq.fderiv_eq
  rw [fderiv_comp x dP dG,fderiv_comp (f:=R) x df R.differentiableAt,
    ContinuousLinearMap.fderiv] at he
  exact inj ((DFunLike.congr_fun he v).symm.trans ((congrArg (fderiv ℝ P (G x)) same).trans
    (DFunLike.congr_fun he w)))

lemma joint_immersive (hg : HolLiftInto X U g) (hh : HolLiftInto Y V h)
    (ig : ∀ x ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) x))
    (ih : ∀ y ∈ V, Function.Injective (fderiv ℝ (fun t => projPt (h t)) y))
    {z : HChartSpace (d+r)} (hz : z ∈ joint U V) :
    Function.Injective (fderiv ℝ (fun t => projPt (jointLift e g h t)) z) := by
  let G := fun t => projPt (jointLift e g h t)
  have hol := joint_hol e hg hh
  have dg := Segre.hol_differentiable hol hz
  have e1 : base e ∘ G =ᶠ[𝓝 z] (fun u => projPt (g u)) ∘ left d r := by
    filter_upwards [hol.1.mem_nhds hz] with x hx
    exact first_joint e hh g hx.2
  have e2 : fibre e ∘ G =ᶠ[𝓝 z] (fun u => projPt (h u)) ∘ right d r := by
    filter_upwards [hol.1.mem_nhds hz] with x hx
    exact second_joint e hg h hx.1
  intro v w eq
  apply (pack d r).injective
  exact Prod.ext
    (detect _ e1 (Segre.hol_differentiable hg hz.1) dg (diff_base e _) (ig _ hz.1) eq)
    (detect _ e2 (Segre.hol_differentiable hh hz.2) dg (diff_fibre e _) (ih _ hz.2) eq)
end

section
open OMA.S_wp_hodge_conjecture Moving Set
open scoped Classical BigOperators
variable {n m N d r : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace m)}
variable (e : Index n m N) {U : Set (HChartSpace d)} {V : Set (HChartSpace r)}
    {g : HChartSpace d → Vec n} {h : HChartSpace r → Vec m}
    {W : Set (HSpace n)} {T : Set (HSpace m)}
    {f : HSpace n → HChartSpace d} {l : HSpace m → HChartSpace r}

lemma left_pack (u : HChartSpace d) (v : HChartSpace r) :
    left d r ((pack d r).symm (u,v)) = u :=
  congrArg Prod.fst ((pack d r).apply_symm_apply _)

lemma right_pack (u : HChartSpace d) (v : HChartSpace r) :
    right d r ((pack d r).symm (u,v)) = v :=
  congrArg Prod.snd ((pack d r).apply_symm_apply _)

lemma joint_image (ax : ProjAlg n X) (ay : ProjAlg m Y)
    (hg : HolLiftInto X U g) (hh : HolLiftInto Y V h)
    (ig : (fun t => projPt (g t)) '' U = X ∩ W)
    (ih : (fun t => projPt (h t)) '' V = Y ∩ T) :
    (fun t => projPt (jointLift e g h t)) '' joint U V = pair e X Y ∩ both e W T := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨((joint_hol e hg hh).2.2 _ hu).2,?_⟩
    have gmem : projPt (g (left d r u)) ∈ X ∩ W := by rw [← ig]; exact ⟨_,hu.1,rfl⟩
    have hmem : projPt (h (right d r u)) ∈ Y ∩ T := by rw [← ih]; exact ⟨_,hu.2,rfl⟩
    unfold both
    rw [mem_inter_iff,mem_preimage,mem_preimage,first_joint e hh g hu.2,second_joint e hg h hu.1]
    exact ⟨gmem.2,hmem.2⟩
  rintro ⟨⟨x,hx,y,hy,rfl⟩,hxw,hyt⟩
  have xw : x ∈ X ∩ W := ⟨hx,by
    rw [mem_preimage,base_tensor _ _ (trace_mem ay hy)] at hxw
    exact hxw⟩
  have yt : y ∈ Y ∩ T := ⟨hy,by
    rw [mem_preimage,fibre_tensor _ _ (trace_mem ax hx)] at hyt
    exact hyt⟩
  rw [← ig] at xw
  rw [← ih] at yt
  obtain ⟨u,hu,rfl⟩ := xw
  obtain ⟨v,hv,rfl⟩ := yt
  refine ⟨(pack d r).symm (u,v),?_,?_⟩
  · rw [joint,mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hu,hv⟩
  simp only [jointLift,left_pack,right_pack,proj_tensor]

lemma joint_cont (ax : ProjAlg n X) (ay : ProjAlg m Y)
    (cf : ContinuousOn f (X ∩ W)) (cl : ContinuousOn l (Y ∩ T)) :
    ContinuousOn (jointRead e f l) (pair e X Y ∩ both e W T) := by
  apply (pack d r).symm.continuous.comp_continuousOn
  apply ContinuousOn.prodMk
  · apply cf.comp (diff_base e).continuous.continuousOn
    rintro _ ⟨⟨x,hx,y,hy,rfl⟩,hw,_⟩
    exact ⟨by rwa [base_tensor _ _ (trace_mem ay hy)],hw⟩
  apply cl.comp (diff_fibre e).continuous.continuousOn
  rintro _ ⟨⟨x,hx,y,hy,rfl⟩,_,ht⟩
  exact ⟨by rwa [fibre_tensor _ _ (trace_mem ax hx)],ht⟩

lemma joint_left (hg : HolLiftInto X U g) (hh : HolLiftInto Y V h)
    (lf : ∀ x ∈ U, f (projPt (g x)) = x) (ll : ∀ y ∈ V, l (projPt (h y)) = y)
    (z : HChartSpace (d+r)) (hz : z ∈ joint U V) :
    jointRead e f l (projPt (jointLift e g h z)) = z := by
  apply (pack d r).injective
  rw [jointRead,ContinuousLinearEquiv.apply_symm_apply,first_joint e hh g hz.2,
    second_joint e hg h hz.1,lf (left d r z) hz.1,ll (right d r z) hz.2]
  rfl

theorem smooth_pair (sx : SmoothProj n d X) (sy : SmoothProj m r Y) :
    SmoothProj N (d+r) (pair e X Y) := by
  refine ⟨alg_pair e sx.1 sy.1,connected_pair e sx.2.1 sy.2.1,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨U,W,g,f,hg,ow,xw,ig,cf,lf,dg⟩ := sx.2.2 _ hx
  obtain ⟨V,T,h,l,hh,ot,yt,ih,cl,ll,dh⟩ := sy.2.2 _ hy
  exact ⟨joint U V,both e W T,jointLift e g h,jointRead e f l,joint_hol e hg hh,
    (ow.preimage (diff_base e).continuous).inter (ot.preimage (diff_fibre e).continuous),
    ⟨by rwa [mem_preimage,base_tensor _ _ (trace_mem sy.1 hy)],
      by rwa [mem_preimage,fibre_tensor _ _ (trace_mem sx.1 hx)]⟩,
    joint_image e sx.1 sy.1 hg hh ig ih,joint_cont e sx.1 sy.1 cf cl,
    joint_left e hg hh lf ll,fun _ hz => joint_immersive e hg hh dg dh hz⟩

theorem smooth_point {x : HSpace n} (alg : ProjAlg n X) (hx : x ∈ X) :
    SmoothProj n 0 {x} := by
  obtain ⟨u,nu,rfl⟩ := rep_of_mem alg hx
  refine ⟨projAlg_singleton nu,isConnected_singleton,?_⟩
  intro y _
  refine ⟨univ,univ,fun _ => u,fun _ => 0,⟨isOpen_univ,differentiableOn_const _,
    fun _ _ => ⟨nu,rfl⟩⟩,isOpen_univ,mem_univ _,?_,continuousOn_const,
    fun _ _ => Subsingleton.elim _ _,fun _ _ => Function.injective_of_subsingleton _⟩
  simp
end
end R03Layer.Bi
end

noncomputable section

namespace R03Layer.Prism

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

lemma target_face (s : Simplex (j+1) E) (hs : ∀ u, s u ∈ H.domain) (i : Fin (j+2)) :
    simplexFace (target H s hs) i = target H (simplexFace s i) (inside_face hs i) := rfl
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

lemma send_boundary_point (s : Simplex (j+1) E) (hs : ∀ x, s x ∈ H.domain) :
    boundary j (send H (j+1) (point s)) = send H j (boundary j (point s)) := by
  rw [send_point H hs,boundary_point,boundary_point,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,send_point H (inside_face hs i),target_face]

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

lemma send_cycle {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c) :
    IsCycle (send H j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    have h : boundary j (send H (j+1) c) = send H j (boundary j c) :=
      on_chain H ((boundary j).comp (send H (j+1))) ((send H j).comp (boundary j))
        (send_boundary_point H) hc
    change boundary j c = 0 at zc
    change boundary j _ = 0
    rw [h,zc,map_zero]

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

lemma send_inside {c : Chain j E} (hc : ChainIn H.domain c)
    (toY : ∀ x ∈ H.domain, H.move (1,x) ∈ Y) : ChainIn Y (send H j c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,send_point H h]
  exact Submodule.smul_mem _ _ (point_allowed fun x => toY _ (h x))

lemma prism_inside {c : Chain j E} (hc : ChainIn H.domain c)
    (toX : ∀ r, ∀ x ∈ H.domain, H.move (r,x) ∈ X) : ChainIn X (-prism H j c) := by
  apply allowed_iff.mp
  apply Submodule.neg_mem
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,prism_point H h]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (point_allowed fun x => toX _ _ (h _))

theorem move_cycle {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c)
    (toX : ∀ r, ∀ x ∈ H.domain, H.move (r,x) ∈ X)
    (toY : ∀ x ∈ H.domain, H.move (1,x) ∈ Y) :
    ∃ a : Chain j E, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - a :=
  ⟨send H j c,send_inside H hc toY,send_cycle H hc zc,-prism H j c,
    prism_inside H hc toX,by rw [map_neg,boundary_prism H hc zc,neg_sub]⟩
end
end
end R03Layer.Prism
end

noncomputable section

namespace R03Layer.Transfer
open scoped Classical
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable (U B S : Submodule ℚ V) (T D : Submodule ℚ W)

abbrev Image (U B : Submodule ℚ V) := U.map B.mkQ

def read (U B : Submodule ℚ V) : U →ₗ[ℚ] Image U B :=
  (B.mkQ.comp U.subtype).codRestrict _ fun x => ⟨x,x.property,rfl⟩

lemma onto (U B : Submodule ℚ V) : Function.Surjective (read U B) := by
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

def rep (U B : Submodule ℚ V) : Image U B →ₗ[ℚ] U :=
  ((read U B).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (onto U B))).choose

@[simp] lemma read_rep (U B : Submodule ℚ V) (x : Image U B) : read U B (rep U B x) = x :=
  LinearMap.congr_fun ((read U B).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (onto U B))).choose_spec x

lemma read_zero (U B : Submodule ℚ V) (x : U) : read U B x = 0 ↔ x.val ∈ B := by
  constructor
  · intro e
    exact (Submodule.Quotient.mk_eq_zero B).mp (congrArg Subtype.val e)
  intro h
  apply Subtype.ext
  exact (Submodule.Quotient.mk_eq_zero B).mpr h
end R03Layer.Transfer
end

section

noncomputable section

namespace R03Layer.Transfer
open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators
variable {n d k : ℕ} {X Y : Set (HSpace n)}

def bound (X : Set (HSpace n)) (k : ℕ) :=
  Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ∃ b, ChainIn X b ∧ boundary (2*k) b = c}

def hodge (X : Set (HSpace n)) (d k : ℕ) :=
  Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest X d k ω → period ω c = 0}
end R03Layer.Transfer
end
end

noncomputable section

namespace R03Layer
open OMA.S_wp_hodge_conjecture Set Filter GeometricExtension
open scoped BigOperators Classical Topology
variable {n m N d k D : ℕ}

def Good (X : Set (HSpace n)) (d k : ℕ) (c : Chain (2*k) (HSpace n)) : Prop :=
  ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ ω, OffDiagonalTest X d k ω → period ω c = 0

/-- Membership in this linear subspace is equivalent to literal smoothness,
cycle, and period conditions. This does not assume a homological descent. -/
def smoothHodge (X : Set (HSpace n)) (d k : ℕ) : Submodule ℚ (Chain (2*k) (HSpace n)) :=
  Submodule.span ℚ {c | Good X d k c}

lemma lin_period (ω : AmbientForm (HSpace n) k) (c : Chain k (HSpace n)) :
    Finsupp.linearCombination ℚ (simplexPeriod ω) c = period ω c := by
  simp only [Finsupp.linearCombination_apply,period,Rat.smul_def]

lemma mem_smoothHodge {X : Set (HSpace n)} {c : Chain (2*k) (HSpace n)} :
    c ∈ smoothHodge X d k ↔ Good X d k c := by
  refine ⟨fun hc => ?_, fun h => Submodule.subset_span h⟩
  obtain ⟨S,hS⟩ := smooth_space n (2*k) X
  have sub : smoothHodge X d k ≤ S := by
    apply Submodule.span_le.mpr
    rintro y ⟨iy,sy,zy,_⟩
    exact (hS y).mpr ⟨iy,sy,zy⟩
  obtain ⟨i,s,z⟩ := (hS c).mp (sub hc)
  refine ⟨i,s,z,fun ω hω => ?_⟩
  have van : smoothHodge X d k ≤ LinearMap.ker
      (Finsupp.linearCombination ℚ (simplexPeriod ω)) := by
    apply Submodule.span_le.mpr
    rintro y ⟨_,_,_,periods⟩
    exact LinearMap.mem_ker.mpr ((lin_period _ _).trans (periods _ hω))
  exact (lin_period _ _).symm.trans (LinearMap.mem_ker.mp (van hc))
end R03Layer
end

noncomputable section

namespace R03Layer.Transfer

section
open OMA.S_wp_hodge_conjecture Set Bi
open scoped Classical BigOperators
variable {n m r j : ℕ} {X : Set (HSpace n)}

abbrev size (n m : ℕ) := (n+1)^m-1

def unpack (n m r : ℕ) : (Fin (m+r) → Fin (n+1)) ≃
    (Fin m → Fin (n+1)) × (Fin r → Fin (n+1)) where
  toFun x := (fun i => x (Fin.castAdd r i),fun i => x (Fin.natAdd m i))
  invFun x := Fin.append x.1 x.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv x := by simp
end
end R03Layer.Transfer
end

noncomputable section

namespace R03Layer.Flags
open OMA.S_wp_hodge_conjecture Moving
open scoped Classical BigOperators
variable {n m N k : ℕ}

def ambient (n : ℕ) : Set (HSpace n) := {x | ∃ z : Vec n, z ≠ 0 ∧ projPt z = x}

theorem alg_ambient (n : ℕ) : ProjAlg n (ambient n) := by
  refine ⟨∅,by simp,?_⟩
  simp [ambient]

lemma diag_zero {z : Vec n} (nz : z ≠ 0) (j : Fin (n+1)) :
    projPt z (j,j) = 0 ↔ z j = 0 := by
  constructor
  · intro h
    by_contra ne
    exact (div_ne_zero (mul_ne_zero ne (star_ne_zero.mpr ne)) (normSum_ne_zero' nz)) h
  intro eq
  simp [projPt,eq]
end R03Layer.Flags
end

noncomputable section

namespace R03Layer.Full
open OMA.S_wp_hodge_conjecture Set Moving Flags
open scoped Classical BigOperators
variable {n : ℕ}

def lift (j : Fin (n+1)) (u : HChartSpace n) : Vec n :=
  j.insertNth (α := fun _ => ℂ) 1 u

def coord (j : Fin (n+1)) (y : HSpace n) : HChartSpace n :=
  fun i => y (j.succAbove i,j) / y (j,j)

def patch (j : Fin (n+1)) := {y : HSpace n | y (j,j) ≠ 0}

lemma lift_ne (j : Fin (n+1)) (u : HChartSpace n) : lift j u ≠ 0 := by
  intro h
  simpa [lift] using congrFun h j

lemma hol (j : Fin (n+1)) : HolLiftInto (ambient n) univ (lift j) := by
  refine ⟨isOpen_univ,?_,fun u _ => ⟨lift_ne _ _,_,lift_ne _ _,rfl⟩⟩
  apply Differentiable.differentiableOn
  apply differentiable_pi.mpr
  rw [Fin.forall_iff_succAbove j]
  constructor
  · simp only [lift,Fin.insertNth_apply_same]
    exact differentiable_const _
  intro t
  simp only [lift,Fin.insertNth_apply_succAbove]
  fun_prop

lemma coord_proj (j : Fin (n+1)) {z : Vec n} (nz : z ≠ 0) (hj : z j ≠ 0) (i : Fin n) :
    coord j (projPt z) i = z (j.succAbove i) / z j := by
  unfold coord projPt
  rw [div_div_div_cancel_right₀ (normSum_ne_zero' nz),
    mul_div_mul_right _ _ (star_ne_zero.mpr hj)]

lemma coord_left (j : Fin (n+1)) (u : HChartSpace n) :
    coord j (projPt (lift j u)) = u := by
  funext i
  have hj : lift j u j ≠ 0 := by simp [lift]
  rw [coord_proj _ (lift_ne j u) hj]
  simp [lift]

lemma chart_image (j : Fin (n+1)) :
    (fun u => projPt (lift j u)) '' univ = ambient n ∩ patch j := by
  ext y
  constructor
  · rintro ⟨u,_,rfl⟩
    refine ⟨⟨_,lift_ne j u,rfl⟩,?_⟩
    exact mt (diag_zero (lift_ne j u) j).mp (by simp [lift])
  rintro ⟨⟨z,nz,rfl⟩,h⟩
  have hj : z j ≠ 0 := mt (diag_zero nz j).mpr h
  refine ⟨coord j (projPt z),mem_univ _,?_⟩
  have eq : lift j (coord j (projPt z)) = (z j)⁻¹ • z := by
    apply funext
    rw [Fin.forall_iff_succAbove j]
    constructor
    · simp [lift,hj]
    intro t
    rw [Pi.smul_apply,smul_eq_mul,lift,Fin.insertNth_apply_succAbove,coord_proj _ nz hj]
    rw [div_eq_mul_inv,mul_comm]
  change projPt (lift j (coord j (projPt z))) = _
  rw [eq,projPt_smul _ (inv_ne_zero hj)]

lemma contains (n : ℕ) : projPt (1 : Vec n) ∈ ambient n :=
  ⟨1,one_ne_zero,rfl⟩

lemma first {x : HSpace n} (hx : x ∈ ambient n) : ∃ j, x ∈ patch j := by
  obtain ⟨z,nz,rfl⟩ := hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  exact ⟨j,mt (diag_zero nz j).mp hj⟩

lemma connected (n : ℕ) : IsConnected (ambient n) := by
  refine ⟨⟨_,contains n⟩,?_⟩
  have all : ambient n = ⋃ j : Fin (n+1), ambient n ∩ patch j := by
    ext y
    exact ⟨fun h => (first h).elim (fun j hj => mem_iUnion.mpr ⟨j,h,hj⟩),
      fun h => (mem_iUnion.mp h).elim (fun _ hj => hj.1)⟩
  rw [all]
  apply isPreconnected_iUnion
  · exact ⟨_,mem_iInter.mpr fun j =>
      ⟨contains n,mt (diag_zero (show (1 : Vec n) ≠ 0 from one_ne_zero) j).mp (by simp)⟩⟩
  intro j
  rw [← chart_image]
  exact (isConnected_univ.image _ (fun u hu =>
    (Segre.hol_differentiable (hol j) hu).continuousAt.continuousWithinAt)).isPreconnected

lemma coord_diff {j : Fin (n+1)} {y : HSpace n} (h : y ∈ patch j) :
    DifferentiableAt ℝ (coord j) y := by
  apply differentiableAt_pi.mpr
  intro i
  simp only [coord,div_eq_mul_inv]
  have d : DifferentiableAt ℝ (fun w : HSpace n => w (j,j)) y := by fun_prop
  exact DifferentiableAt.fun_mul (by fun_prop) (d.inv h)

lemma inject (j : Fin (n+1)) (u : HChartSpace n) :
    Function.Injective (fderiv ℝ (fun v => projPt (lift j v)) u) := by
  let g := fun v => projPt (lift j v)
  have img : g u ∈ patch j :=
    (show g u ∈ ambient n ∩ patch j by rw [← chart_image]; exact ⟨u,mem_univ _,rfl⟩).2
  have eq : coord j ∘ g = id := funext (coord_left j)
  have diff : DifferentiableAt ℝ g u := Segre.hol_differentiable (hol j) (mem_univ u)
  have h := congrArg (fun f => fderiv ℝ f u) eq
  rw [fderiv_comp u (coord_diff img) diff,fderiv_id] at h
  intro v w he
  have same := congrArg (fderiv ℝ (coord j) (g u)) he
  exact (DFunLike.congr_fun h v).symm.trans (same.trans (DFunLike.congr_fun h w))

theorem smooth_ambient (n : ℕ) : SmoothProj n n (ambient n) := by
  refine ⟨alg_ambient n,connected n,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := first hx
  refine ⟨univ,patch j,lift j,coord j,hol j,?_,hj,chart_image j,?_,
    fun u _ => coord_left j u,fun u _ => inject j u⟩
  · exact isOpen_ne_fun (continuous_apply _) continuous_const
  exact fun y hy => (coord_diff hy.2).continuousAt.continuousWithinAt
end R03Layer.Full
end

noncomputable section

namespace R03Layer.LocalInverse
open Function Set Filter Module
open scoped Classical Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  {f : E → F} {x : E}

theorem regular (h : ContDiffAt ℂ 1 f x)
    (dim : finrank ℂ E = finrank ℂ F) (surj : Surjective (fderiv ℂ f x)) :
    ∃ g : F → E, ContDiffAt ℂ 1 g (f x) ∧ g (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  let D := fderiv ℂ f x
  have inj : Injective D.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj
  let L := (LinearEquiv.ofBijective D.toLinearMap ⟨inj,surj⟩).toContinuousLinearEquiv
  have df : HasFDerivAt f (L : E →L[ℂ] F) x := (h.differentiableAt one_ne_zero).hasFDerivAt
  have hs := h.hasStrictFDerivAt' df one_ne_zero
  exact ⟨h.localInverse df one_ne_zero,h.to_localInverse df one_ne_zero,
    h.localInverse_apply_image df one_ne_zero,hs.eventually_right_inverse,hs.eventually_left_inverse⟩

theorem immersion (h : ContDiffAt ℂ 1 f x) (inj : Injective (fderiv ℂ f x)) :
    ∃ g : F → E, ContDiffAt ℂ 1 g (f x) ∧ g (f x) = x ∧
      (∀ᶠ u in 𝓝 x, g (f u) = u) := by
  let D := (fderiv ℂ f x).toLinearMap
  let L := D.leftInverse.toContinuousLinearMap
  have left (v : E) : L (D v) = v :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj) v
  have d := L.hasFDerivAt.comp x (h.differentiableAt one_ne_zero).hasFDerivAt
  have surj : Surjective (fderiv ℂ (L ∘ f) x) := by
    rw [d.fderiv]
    exact fun v => ⟨v,left v⟩
  obtain ⟨g,c,e,_,near⟩ := regular (L.contDiff.contDiffAt.comp x h) rfl surj
  exact ⟨g ∘ L,c.comp (f x) L.contDiff.contDiffAt,e,near⟩
end R03Layer.LocalInverse
end

noncomputable section

namespace R03Layer.Transverse
open OMA.S_wp_hodge_conjecture Function Set Projection Module Filter
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {c : Data d A} {z : Vec n} {q : ℂ × HChartSpace d}

def coneChart (c : Data d A) (q : ℂ × HChartSpace d) : Vec n := q.1 • c.z q.2

def coneRead (c : Data d A) (z : Vec n) : ℂ × HChartSpace d := (factor c z,coor c z)

def coneDomain (c : Data d A) := ({0} : Set ℂ)ᶜ ×ˢ c.U

lemma cone_open (c : Data d A) : IsOpen (coneDomain c) :=
  isClosed_singleton.isOpen_compl.prod c.lift.1

lemma cone_mem (h : q ∈ coneDomain c) : coneChart c q ∈ punctured A :=
  punctured_scale (c.lift.2.2 _ h.2) h.1

lemma read_cone (h : z ∈ chunk c) :
    coneRead c z ∈ coneDomain c ∧ coneChart c (coneRead c z) = z :=
  ⟨⟨(factor_eq h).1,coor_mem h⟩,(factor_eq h).2⟩

lemma chunk_near (h : z ∈ chunk c) : chunk c ∈ 𝓝[punctured A] z :=
  inter_mem self_mem_nhdsWithin ((punctured_cont _ h.1).preimage_mem_nhdsWithin
    (c.openV.mem_nhds h.2))

lemma coneRead_cont (h : z ∈ chunk c) :
    ContinuousWithinAt (coneRead c) (punctured A) z :=
  (((factor_cont c).prodMk (coor_cont c)) _ h).mono_of_mem_nhdsWithin (chunk_near h)

lemma cone_c1 (h : q ∈ coneDomain c) : ContDiffAt ℂ 1 (coneChart c) q :=
  contDiffAt_fst.smul (((chart_c2 c h.2).of_le (by decide)).comp q contDiffAt_snd)

lemma cone_d (h : q ∈ coneDomain c) (v : ℂ × HChartSpace d) :
    fderiv ℂ (coneChart c) q v =
      q.1 • fderiv ℂ c.z q.2 v.2 + v.1 • c.z q.2 := by
  have dz := ((chart_c2 c h.2).differentiableAt (by decide)).hasFDerivAt
  exact DFunLike.congr_fun (hasFDerivAt_fst.smul (dz.comp q hasFDerivAt_snd)).fderiv v

lemma cone_injective (h : q ∈ coneDomain c) : Injective (fderiv ℂ (coneChart c) q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v he
  rw [cone_d h] at he
  have e : frame (c.z q.2) (fderiv ℂ c.z q.2) (v.1,q.1 • v.2) = 0 := by
    rw [frame_apply,map_smul,add_comm (v.1 • c.z q.2)]; exact he
  have b := frame_inj c h.2 (e.trans (map_zero _).symm)
  have first : v.1 = 0 := congrArg Prod.fst b
  exact Prod.ext first
    ((smul_eq_zero.mp (show q.1 • v.2 = 0 from congrArg Prod.snd b)).resolve_left h.1)
variable {M : Operator n r} {a : Data r A} {b : Data 0 W} {p : Var r 0} {s : ℂ}

lemma cone_onto (hp : p ∈ openPart a b) (eq : equation a b M p = 0)
    (reg : Surjective (fderiv ℂ (equation a b M) p)) (hs : s ≠ 0) :
    Surjective (fderiv ℂ (M ∘ coneChart a) (s,p.1)) := by
  intro y
  obtain ⟨w,hw⟩ := reg y
  have z : w.2.1 = 0 := Subsingleton.elim _ _
  rw [equation_d M hp,z,map_zero,smul_zero,zero_add] at hw
  have h : (s,p.1) ∈ coneDomain a := ⟨hs,hp.1⟩
  have d := M.hasFDerivAt.comp _ ((cone_c1 h).differentiableAt one_ne_zero).hasFDerivAt
  have e : M (a.z p.1) = p.2.2 • b.z p.2.1 := sub_eq_zero.mp eq
  refine ⟨(-(w.2.2 / p.2.2),s⁻¹ • w.1),?_⟩
  rw [d.fderiv,ContinuousLinearMap.comp_apply,cone_d h]
  simp only [map_smul,smul_inv_smul₀ hs,map_sub,e,smul_smul,div_mul_cancel₀ _ hp.2.2,
    neg_smul,← sub_eq_add_neg]
  exact hw

theorem good_cone {v : Vec r} (good : Good A {projPt v} 0 M)
    (hz : z ∈ punctured A) (e : M z = v) :
    ∃ a : Data r A, z ∈ chunk a ∧ Surjective (fderiv ℂ (M ∘ coneChart a) (coneRead a z)) := by
  obtain ⟨C,B,hc,hb,reg⟩ := good.charts
  obtain ⟨a,ha,hza⟩ := hc _ hz.2
  obtain ⟨b,hb',hvb⟩ := hb (projPt v) rfl
  have h : z ∈ chunk a := ⟨hz,hza⟩
  have p : projPt z ∈ patch a b M := by
    refine ⟨⟨hz.2,hza⟩,?_⟩
    rw [mem_preimage,project_point _ hz.1,value_rows,e]
    exact ⟨rfl,hvb⟩
  obtain ⟨hp,eq,_⟩ := from_patch good.base p
  exact ⟨a,h,cone_onto hp eq (reg a ha b hb' _ hp eq) (factor_eq h).1⟩
end R03Layer.Transverse
end

noncomputable section

namespace R03Layer.Morphism
open OMA.S_wp_hodge_conjecture Function Set Projection Transverse Filter

section
open scoped Classical Topology ContDiff Manifold
variable {n m : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace m)}
    {f : HSpace n → HSpace m} {z : Vec n}

lemma glue (closed : IsClosed X)
    (localF : ∀ x ∈ X, ∃ G : HSpace n → HSpace m,
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ G y) ∧ (∀ᶠ y in 𝓝[X] x, G y = f y)) :
    ∃ F : C(HSpace n,HSpace m), (∀ k : ℕ, ContDiff ℝ k F) ∧ EqOn F f X := by
  let T : HSpace n → Set (HSpace m) := fun x => if x ∈ X then {f x} else univ
  have cv (x) : Convex ℝ (T x) := by
    unfold T
    split
    · exact convex_singleton _
    exact convex_univ
  have loc (x) : ∃ U ∈ 𝓝 x, ∃ g : HSpace n → HSpace m,
      ContMDiffOn 𝓘(ℝ,HSpace n) 𝓘(ℝ,HSpace m) ∞ g U ∧ ∀ y ∈ U, g y ∈ T y := by
    by_cases hx : x ∈ X
    · obtain ⟨g,d,e⟩ := localF x hx
      let U := {y | ContDiffAt ℝ ∞ g y ∧ (y ∈ X → g y = f y)}
      have h : U ∈ 𝓝 x := d.and (eventually_nhdsWithin_iff.mp e)
      refine ⟨U,h,g,contMDiffOn_iff_contDiffOn.mpr
        (fun _ hy => hy.1.contDiffWithinAt),?_⟩
      intro y hy
      by_cases a : y ∈ X
      · simp [T,a,hy.2 a]
      simp [T,a]
    exact ⟨Xᶜ,closed.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,
      fun _ hy => by simp [T,show _ ∉ X from hy]⟩
  obtain ⟨F,hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (n:=(⊤ : ℕ∞)) 𝓘(ℝ,HSpace n) cv loc
  have d : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.mp F.contMDiff
  refine ⟨⟨F,d.continuous⟩,contDiff_infty.mp d,?_⟩
  intro x hx
  have e := hF x
  simpa [T,hx] using e

lemma complex_smooth {G : Vec n → Vec m} (h : ContDiffAt ℂ 1 G z) :
    ContDiffAt ℝ ∞ G z := by
  have near : {y | DifferentiableAt ℂ G y} ∈ 𝓝 z :=
    (h.eventually (by decide)).mono fun _ e => e.differentiableAt one_ne_zero
  let U := interior {y | DifferentiableAt ℂ G y}
  have op : IsOpen U := isOpen_interior
  have hu : z ∈ U := mem_interior_iff_mem_nhds.mpr near
  have dg : DifferentiableOn ℂ G U := fun y hy =>
    (show DifferentiableAt ℂ G y from (show y ∈ {a | DifferentiableAt ℂ G a} from interior_subset hy)).differentiableWithinAt
  apply contDiffAt_infty.mpr
  intro k
  exact ((VerifiedStokes.W863HolomorphicCharts.finite_order op dg k).contDiffAt
    (op.mem_nhds hu)).restrict_scalars ℝ

/-- Local homogeneous representatives of a projective map. -/
def HasLifts (X : Set (HSpace n)) (Y : Set (HSpace m)) (f : HSpace n → HSpace m) :=
  ∀ z ∈ punctured X, ∃ G : Vec n → Vec m, ContDiffAt ℂ 1 G z ∧
    ∀ᶠ w in 𝓝[punctured X] z, G w ∈ punctured Y ∧ projPt (G w) = f (projPt w)

lemma HasLifts.maps (h : HasLifts X Y f) (ax : ProjAlg n X) : MapsTo f X Y := by
  intro x hx
  obtain ⟨z,nz,rfl⟩ := representation ax hx
  obtain ⟨_,_,e⟩ := h z ⟨nz,hx⟩
  obtain ⟨hg,p⟩ := e.self_of_nhdsWithin ⟨nz,hx⟩
  rw [← p]
  exact hg.2

lemma lifts_linear (M : Operator n m) (nb : NoBase X (rows M)) :
    HasLifts X (Projection.project (rows M) '' X) (Projection.project (rows M)) := by
  intro z _
  refine ⟨M,M.contDiff.contDiffAt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with w h
  have e : Projection.project (rows M) (projPt w) = projPt (M w) := by
    rw [project_point _ h.1,value_rows]
  exact ⟨⟨by rw [← value_rows]; exact nb _ h.1 h.2,_,h.2,e⟩,e.symm⟩

lemma col_project (ax : ProjAlg n X) {x} (hx : x ∈ X) {j : Fin (n+1)}
    (ne : col j x ≠ 0) : projPt (col j x) = x := by
  obtain ⟨z,nz,rfl⟩ := representation ax hx
  rw [col_eq] at ne ⊢
  exact projPt_smul _ (fun e => ne (by rw [e,zero_smul]))

lemma col_smooth (j : Fin (n+1)) : ContDiff ℝ ∞ (col j) :=
  contDiff_pi.mpr fun i => by unfold col; fun_prop

theorem HasLifts.extend (h : HasLifts X Y f) (ax : ProjAlg n X) (closed : IsClosed X) :
    ∃ F : C(HSpace n,HSpace m), (∀ k : ℕ, ContDiff ℝ k F) ∧ EqOn F f X := by
  apply glue closed
  intro x hx
  obtain ⟨j,hj⟩ := good_column ax hx
  obtain ⟨G,dG,near⟩ := h _ hj
  have cc := (col_cont j).continuousAt (x:=x)
  have nz := cc.eventually_ne hj.1
  have g0 := (near.self_of_nhdsWithin hj).1.1
  have ng := cc.eventually (dG.continuousAt.eventually_ne g0)
  refine ⟨fun y => projPt (G (col j y)),?_,?_⟩
  · filter_upwards [ng,cc.eventually (dG.eventually (by decide))] with y ne d
    exact (GeometricExtension.contDiffAt_projPt ne ∞).comp y
      ((complex_smooth d).comp y (col_smooth j).contDiffAt)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [nz,cc.eventually (eventually_nhdsWithin_iff.mp near)] with y ne e hy
  have eq := col_project ax hy ne
  have p := e (show col j y ∈ punctured X from ⟨ne,by rwa [eq]⟩)
  exact p.2.trans (congrArg f eq)
end

section
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical Topology ContDiff
variable {n m d p : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace m)}
    {f : HSpace n → HSpace m} {c : Data d Y} {z : Vec m}
    {U : Set (HChartSpace p)} {g : HChartSpace p → Vec n} {u : HChartSpace p}

lemma inverse_coor (hz : z ∈ chunk c) :
    ∃ K : Vec m → HChartSpace d, ContDiffAt ℂ 1 K z ∧
      ∀ᶠ y in 𝓝[punctured Y] z, y ∈ chunk c ∧ K y = coor c y := by
  obtain ⟨hq,e⟩ := read_cone hz
  obtain ⟨L,dL,_,left⟩ := LocalInverse.immersion (cone_c1 hq) (cone_injective hq)
  rw [e] at dL
  refine ⟨Prod.snd ∘ L,contDiffAt_snd.comp _ dL,?_⟩
  filter_upwards [chunk_near hz,(coneRead_cont hz).eventually left] with y hy hp
  rw [(read_cone hy).2] at hp
  exact ⟨hy,congrArg Prod.snd hp⟩

lemma transition {H : HChartSpace p → Vec m}
    (dH : DifferentiableAt ℂ H u) (hz : H u ∈ chunk c)
    (near : ∀ᶠ y in 𝓝 u, H y ∈ punctured Y) :
    ∃ K : HChartSpace p → HChartSpace d, DifferentiableAt ℂ K u ∧
      ∀ᶠ y in 𝓝 u, K y ∈ c.U ∧ c.geom (K y) = projPt (H y) := by
  obtain ⟨L,dL,loc⟩ := inverse_coor hz
  refine ⟨L ∘ H,(dL.differentiableAt one_ne_zero).comp _ dH,?_⟩
  filter_upwards [near,dH.continuousAt.eventually (eventually_nhdsWithin_iff.mp loc)] with y hy h
  obtain ⟨v,e⟩ := h hy
  rw [comp_apply,e]
  exact c.section_on ⟨v.1.2,v.2⟩

lemma HasLifts.param (hf : HasLifts X Y f) (sy : SmoothProj m d Y)
    (hg : HolLiftInto X U g) (hu : u ∈ U) :
    ∃ (c : Data d Y) (K : HChartSpace p → HChartSpace d), DifferentiableAt ℂ K u ∧
      ∀ᶠ y in 𝓝 u, K y ∈ c.U ∧ c.geom (K y) = f (projPt (g y)) := by
  obtain ⟨G,dG,loc⟩ := hf _ (hg.2.2 _ hu)
  have dg := hg.2.1.differentiableAt (hg.1.mem_nhds hu)
  have dh := (dG.differentiableAt one_ne_zero).comp u dg
  have near : ∀ᶠ y in 𝓝 u, G (g y) ∈ punctured Y ∧ projPt (G (g y)) = f (projPt (g y)) := by
    filter_upwards [hg.1.mem_nhds hu,dg.continuousAt.eventually
      (eventually_nhdsWithin_iff.mp loc)] with y hy h
    exact h (hg.2.2 _ hy)
  obtain ⟨C,hC⟩ := Secants.atlas sy
  obtain ⟨c,_,hc⟩ := hC _ near.self_of_nhds.1.2
  obtain ⟨K,dK,k⟩ := transition dh (show (G ∘ g) u ∈ chunk c from ⟨near.self_of_nhds.1,hc⟩)
    (near.mono fun _ h => h.1)
  refine ⟨c,K,dK,?_⟩
  filter_upwards [k,near] with y hy h
  exact ⟨hy.1,hy.2.trans h.2⟩

lemma real_diff (hg : HolLiftInto X U g) (hu : u ∈ U) :
    DifferentiableAt ℝ (fun t => projPt (g t)) u := by
  have dg := hg.2.1.differentiableAt (hg.1.mem_nhds hu)
  exact ((GeometricExtension.contDiffAt_projPt (hg.2.2 _ hu).1 1).differentiableAt
    one_ne_zero).comp u (dg.restrictScalars ℝ)

lemma HasLifts.tangent (hf : HasLifts X Y f) (sy : SmoothProj m d Y)
    {F : C(HSpace n,HSpace m)} (dF : ∀ k : ℕ, ContDiff ℝ k F) (eq : EqOn F f X)
    (hg : HolLiftInto X U g) (hu : u ∈ U) :
    ∃ (V : Set (HChartSpace d)) (h : HChartSpace d → Vec m),
      HolLiftInto Y V h ∧ ∃ w ∈ V, projPt (h w) = F (projPt (g u)) ∧
        ∃ L : HChartSpace p →ₗ[ℂ] HChartSpace d, ∀ v,
          fderiv ℝ F (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
            fderiv ℝ (fun t => projPt (h t)) w (L v) := by
  obtain ⟨b,K,dk,near⟩ := hf.param sy hg hu
  have e : F ∘ (fun t => projPt (g t)) =ᶠ[𝓝 u] b.geom ∘ K := by
    filter_upwards [near,hg.1.mem_nhds hu] with t ht h
    exact (eq (hg.2.2 _ h).2).trans ht.2.symm
  have hku := near.self_of_nhds.1
  refine ⟨b.U,b.z,b.lift,K u,hku,e.self_of_nhds.symm,(fderiv ℂ K u).toLinearMap,?_⟩
  intro v
  have de := e.fderiv_eq (𝕜:=ℝ)
  have db : DifferentiableAt ℝ b.geom (K u) := real_diff b.lift hku
  rw [fderiv_comp _ ((dF 1).differentiable (by simp) _) (real_diff hg hu),
    fderiv_comp _ db (dk.restrictScalars ℝ),dk.fderiv_restrictScalars ℝ] at de
  exact DFunLike.congr_fun de v
end
end R03Layer.Morphism
end

noncomputable section

namespace R03Layer.RayAvoid

section
open Function Set Filter Module Barrier
open scoped Classical Topology ENNReal
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {S T : Set P} {a b : P}

def rays (a : P) (S : Set P) := {b : P | ∃ x ∈ S, ∃ s : ℝ, a + s • (x-a) = b}

def Thin (S : Set P) : Prop :=
  ∀ a, dimH (rays a S) ≤ (2*(finrank ℂ P - 1)+1 : ℕ)

lemma Thin.mono (h : Thin T) (sub : S ⊆ T) : Thin S := by
  intro a
  apply le_trans _ (h a)
  apply dimH_mono
  rintro _ ⟨x,hx,t,e⟩
  exact ⟨x,sub hx,t,e⟩

lemma Thin.union (h : Thin S) (k : Thin T) : Thin (S ∪ T) := by
  intro a
  have eq : rays a (S ∪ T) = rays a S ∪ rays a T := by
    ext y
    simp only [rays,mem_ofPred_eq,mem_union]
    grind
  rw [eq,dimH_union]
  exact max_le (h a) (k a)

lemma Thin.iUnion {I : Type} [Countable I] {D : I → Set P}
    (h : ∀ i, Thin (D i)) : Thin (⋃ i, D i) := by
  intro a
  have eq : rays a (⋃ i, D i) = ⋃ i, rays a (D i) := by
    ext y
    simp only [rays,mem_ofPred_eq,mem_iUnion]
    grind
  rw [eq,dimH_iUnion]
  exact iSup_le fun i => h i a

lemma ray_link (ha : a ∈ S) (hb : b ∉ rays a Sᶜ) : Link S a b := by
  have l := link_convex (convex_Icc (0:ℝ) 1) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  let f := fun t : ℝ => a + t • (b-a)
  have send : MapsTo f (Icc 0 1) S := by
    intro t _
    by_cases h : t = 0
    · simpa [f,h] using ha
    by_contra bad
    apply hb
    refine ⟨f t,bad,t⁻¹,?_⟩
    rw [show f t = a + t • (b-a) from rfl,add_sub_cancel_left,inv_smul_smul₀ h,
      add_sub_cancel]
  simpa [f] using l.map (by unfold f; fun_prop) send

theorem Thin.connected [FiniteDimensional ℂ P] (h : Thin Sᶜ) (pos : 0 < finrank ℂ P) : IsPreconnected S := by
  let : FiniteDimensional ℝ P := FiniteDimensional.trans ℝ ℂ P
  rintro U V ou ov cover ⟨a,ha,ua⟩ ⟨b,hb,vb⟩
  have small : dimH (rays a Sᶜ ∪ rays b Sᶜ) < (finrank ℝ P : ℝ≥0∞) := by
    rw [dimH_union]
    apply lt_of_le_of_lt (max_le (h a) (h b))
    rw [Nat.cast_lt,← finrank_mul_finrank ℝ ℂ P,Complex.finrank_real_complex]
    omega
  obtain ⟨w,hw⟩ := (dense_compl_of_dimH_lt_finrank small).nonempty
  have aw : w ∉ rays a Sᶜ := fun e => hw (Or.inl e)
  have bw : w ∉ rays b Sᶜ := fun e => hw (Or.inr e)
  obtain ⟨K,_,con,sub,ak,bk⟩ := (ray_link ha aw).trans (ray_link hb bw).symm
  obtain ⟨z,hz,e⟩ := con U V ou ov (sub.trans cover) ⟨a,ak,ua⟩ ⟨b,bk,vb⟩
  exact ⟨z,sub hz,e⟩
end

section
open OMA.S_wp_hodge_conjecture Function Set Filter Module RegularLevel
open scoped Classical Topology ENNReal
variable {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {f : E → F} {S : Set E} {π : E → P}
omit [FiniteDimensional ℂ P] in

lemma chart_thin {U : Set (HChartSpace (finrank ℂ P-1))}
    {g : HChartSpace (finrank ℂ P-1) → P} (df : ∀ x ∈ U, DifferentiableAt ℂ g x) :
    Thin (g '' U) := by
  intro a
  let m := finrank ℂ P - 1
  let R := fun q : ℝ × HChartSpace m => a + q.1 • (g q.2 - a)
  have sub : rays a (g '' U) ⊆ R '' (univ ×ˢ U) := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,s,rfl⟩
    exact ⟨(s,u),⟨mem_univ _,hu⟩,rfl⟩
  have d : ∀ q ∈ (univ : Set ℝ) ×ˢ U, DifferentiableAt ℝ R q := by
    intro q hq
    have c := (df _ hq.2).restrictScalars ℝ
    have g' : DifferentiableAt ℝ (fun t : ℝ × HChartSpace m => g t.2) q :=
      c.comp q (differentiableAt_snd (p:=q))
    exact (differentiableAt_const a).add ((differentiableAt_fst (p:=q)).smul (𝕜':=ℝ) (g'.sub (differentiableAt_const a)))
  have dim : finrank ℝ (ℝ × HChartSpace m) = 2*(finrank ℂ P-1)+1 := by
    simp [HChartSpace,m,finrank_prod,finrank_pi_fintype,Complex.finrank_real_complex,
      add_comm,mul_comm]
  rw [← dim]
  exact (dimH_mono sub).trans (dimH_by_pointwise_bound fun q hq => (d q hq).isBigO_sub.bound)
omit [FiniteDimensional ℂ P] in

theorem thin_regular (dim : finrank ℂ E = finrank ℂ F + (finrank ℂ P-1))
    (reg : ∀ x ∈ S, ContDiffAt ℂ 1 f x ∧ f x = 0 ∧ Surjective (fderiv ℂ f x))
    (proj : Differentiable ℂ π) : Thin (π '' S) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let m := finrank ℂ P-1
  have chart (x : S) : Nonempty (Slice f m x.val) := by
    obtain ⟨df,z,s⟩ := reg _ x.property
    exact of_regular df z s dim
  let c := fun x => Classical.choice (chart x)
  have cover : S ⊆ ⋃ x : S, (c x).source :=
    fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,(c _).point⟩
  obtain ⟨T,count,hT⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    (fun x => (c x).source) (fun x => (c x).openSource) cover
  let : Countable T := count.to_subtype
  have sub : π '' S ⊆ ⋃ x : T, (π ∘ (c x.val).param) '' (c x.val).domain := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,mem⟩ := mem_iUnion₂.mp (hT hy)
    obtain ⟨hu,eq⟩ := (c x).right y mem (reg y hy).2.1
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,_,hu,congrArg π eq⟩
  apply Thin.mono _ sub
  exact Thin.iUnion (fun x => chart_thin (fun u hu =>
    (proj _).comp u (((c x.val).dp _ hu).differentiableAt one_ne_zero)))

theorem thin_projection {S : Set (E × P)} {f : E × P → F}
    (dim : finrank ℂ F = finrank ℂ E + 1) (pos : 0 < finrank ℂ P)
    (reg : ∀ x ∈ S, ContDiffAt ℂ 1 f x ∧ f x = 0 ∧ Surjective (fderiv ℂ f x)) :
    Thin (Prod.snd '' S) := by
  apply thin_regular _ reg differentiable_snd
  rw [finrank_prod,dim]
  omega
end
end R03Layer.RayAvoid
end

noncomputable section

namespace R03Layer.Transverse

section
open OMA.S_wp_hodge_conjecture Function Set Projection Filter Metric
open VerifiedStokes.W863ProjectiveCompact
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {M : Operator n r}
    {z : Vec n} {v : Vec r} {x : HSpace r}

def fibre (A : Set (HSpace n)) (M : Operator n r) (v : Vec r) :=
  {z ∈ punctured A | M z = v}

def projFibre (A : Set (HSpace n)) (M : Operator n r) (x : HSpace r) :=
  {y ∈ A | Projection.project (rows M) y = x}

lemma fibre_nonempty (sa : SmoothProj n r A) (nb : NoBase A (rows M)) (nv : v ≠ 0) :
    (fibre A M v).Nonempty := by
  obtain ⟨z,nz,hz,e⟩ := covers sa nb nv
  rw [value_rows] at e
  exact ⟨z,⟨nz,hz⟩,e⟩

lemma fibre_bij (alg : ProjAlg n A) (nb : NoBase A (rows M)) (nv : v ≠ 0) :
    BijOn projPt (fibre A M v) (projFibre A M (projPt v)) := by
  refine ⟨?_,?_,?_⟩
  · rintro z ⟨hz,e⟩
    exact ⟨hz.2,by rw [project_point _ hz.1,value_rows,e]⟩
  · rintro z ⟨hz,e⟩ w ⟨hw,h⟩ eq
    obtain ⟨a,_,p⟩ := (ProjectiveImages.projPt_eq_iff hz.1 hw.1).mp eq
    have a' : z = a • w := funext p
    rw [a',map_smul,h] at e
    have one : a = 1 := smul_left_injective ℂ nv (e.trans (one_smul ℂ v).symm)
    rw [a',one,one_smul]
  · rintro y ⟨hy,e⟩
    obtain ⟨z,nz,rfl⟩ := representation alg hy
    rw [project_point _ nz] at e
    obtain ⟨w,⟨nw,hw,eq⟩,p⟩ := projective_lift nz hy nb nv e
    rw [value_rows] at eq
    exact ⟨w,⟨⟨nw,hw⟩,eq⟩,p⟩

lemma finite_fibre (alg : ProjAlg n A) (nb : NoBase A (rows M)) (nv : v ≠ 0) :
    (fibre A M v).Finite := by
  have b := fibre_bij alg nb nv
  exact ((nb.finite alg _).subset b.mapsTo.image_subset).of_finite_image b.injOn

lemma radial_unit (hz : z ∈ punctured A) :
    ((‖z‖ : ℂ)⁻¹) • z ∈ sphere (0 : Vec n) 1 ∩ insert 0 (punctured A) := by
  have n := norm_ne_zero_iff.mpr hz.1
  refine ⟨mem_sphere_zero_iff_norm.mpr ?_,
    Or.inr (punctured_scale hz (inv_ne_zero (Complex.ofReal_ne_zero.mpr n)))⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z)]
  exact inv_mul_cancel₀ n

lemma no_base_lower (sa : SmoothProj n d A) (nb : NoBase A (rows M)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ punctured A, δ * ‖z‖ ≤ ‖M z‖ := by
  have cp := (isCompact_sphere (0 : Vec n) 1).inter_right
    (cone_closed (smoothProj_compact sa).isClosed)
  obtain ⟨z,hz⟩ := (punctured_connected sa.1 sa.2.1).nonempty
  obtain ⟨a,⟨ha,h⟩,min⟩ := cp.exists_isMinOn ⟨_,radial_unit hz⟩ M.continuous.norm.continuousOn
  have a0 : a ≠ 0 := by
    intro zero
    have eq := mem_sphere_zero_iff_norm.mp ha
    simp [zero] at eq
  have p : a ∈ punctured A := h.resolve_left a0
  have n : M a ≠ 0 := by rw [← value_rows]; exact nb _ p.1 p.2
  refine ⟨‖M a‖,norm_pos_iff.mpr n,?_⟩
  intro y hy
  have l : ‖M a‖ ≤ ‖M (((‖y‖ : ℂ)⁻¹) • y)‖ := min (radial_unit hy)
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg y),
    ← div_eq_inv_mul] at l
  exact (le_div_iff₀ (norm_pos_iff.mpr hy.1)).mp l
end

section
open OMA.S_wp_hodge_conjecture Function Set Projection Filter
open scoped Classical Topology
variable {n r : ℕ} {A : Set (HSpace n)} {M : Operator n r}
    {v : Vec r} {I : Type}

lemma injective_near {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Finite I] {F : I → X → Y} {x : X}
    (c : ∀ i, ContinuousAt (F i) x) (inj : Injective (fun i => F i x)) :
    ∀ᶠ y in 𝓝 x, Injective (fun i => F i y) := by
  have all : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → F i y ≠ F j y := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases eq : i = j
    · exact Eventually.of_forall fun _ h => (h eq).elim
    have h : F i x ≠ F j x := fun e => eq (inj e)
    have near := ((c i).ne_iff_eventually_ne (c j)).mp h
    exact near.mono fun _ hn _ => hn
  exact all.mono fun _ h i j e => by_contra fun ne => h i j ne e
end

section
open OMA.S_wp_hodge_conjecture Function Set Projection Filter Metric
open VerifiedStokes.W863ProjectiveCompact
open scoped Classical Topology
variable {n r : ℕ} {A : Set (HSpace n)} {M : Operator n r} {v : Vec r}

lemma stable_lower (sa : SmoothProj n r A) (nb : NoBase A (rows M)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in 𝓝 M, ∀ z ∈ punctured A, ε * ‖z‖ ≤ ‖N z‖ := by
  obtain ⟨δ,pos,lo⟩ := no_base_lower sa nb
  let K := sphere (0 : Vec n) 1 ∩ insert 0 (punctured A)
  have cp : IsCompact K := (isCompact_sphere _ _).inter_right
    (cone_closed (smoothProj_compact sa).isClosed)
  have stable : ∀ᶠ N in 𝓝 M, ∀ z ∈ K, δ/2 < ‖N z‖ := by
    apply Barrier.uniform_near (P:=fun p : Operator n r × Vec n => δ/2 < ‖p.1 p.2‖) cp
    intro z hz
    have h : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz.1
    have a : z ∈ punctured A := hz.2.resolve_left (by intro he; simp [he] at h)
    have lower := lo z a
    rw [h,mul_one] at lower
    have c : Continuous (fun p : Operator n r × Vec n => ‖p.1 p.2‖) := by fun_prop
    exact c.continuousAt.eventually (lt_mem_nhds ((half_lt_self pos).trans_le lower))
  refine ⟨_,half_pos pos,?_⟩
  filter_upwards [stable] with N upper z hz
  have h := upper _ (radial_unit hz)
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),
    ← div_eq_inv_mul] at h
  exact ((lt_div_iff₀ (norm_pos_iff.mpr hz.1)).mp h).le

theorem stable_fibre (sa : SmoothProj n r A) (nb : NoBase A (rows M)) (nv : v ≠ 0)
    {P : Operator n r × Vec n → Prop}
    (near : ∀ z ∈ fibre A M v, ∀ᶠ q in 𝓝 (M,z), q.2 ∈ punctured A → P q) :
    ∀ᶠ N in 𝓝 M, ∀ z ∈ fibre A N v, P (N,z) := by
  obtain ⟨ε,pos,lo⟩ := stable_lower sa nb
  let K := closedBall (0 : Vec n) (‖v‖/ε) ∩ insert 0 (punctured A)
  have cp : IsCompact K := (isCompact_closedBall _ _).inter_right
    (cone_closed (smoothProj_compact sa).isClosed)
  have all : ∀ᶠ N in 𝓝 M, ∀ z ∈ K, z ∈ fibre A N v → P (N,z) := by
    apply Barrier.uniform_near (P:=fun p : Operator n r × Vec n =>
      p.2 ∈ fibre A p.1 v → P p) cp
    intro z hz
    by_cases eq : M z = v
    · have nz : z ≠ 0 := fun e => nv (eq.symm.trans (by rw [e,map_zero]))
      have h : z ∈ fibre A M v := ⟨hz.2.resolve_left nz,eq⟩
      exact (near z h).mono fun _ hp hf => hp hf.1
    have c : Continuous (fun p : Operator n r × Vec n => p.1 p.2) := by fun_prop
    have h := (c.continuousAt (x:=(M,z))).eventually_ne eq
    exact h.mono fun _ ne hf => (ne hf.2).elim
  filter_upwards [lo,all] with N lower h z hz
  refine h z ⟨?_,Or.inr hz.1⟩ hz
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ pos,mul_comm]
  exact (lower z hz.1).trans_eq (congrArg norm hz.2)
end

section
open OMA.S_wp_hodge_conjecture Function Set Projection Module Filter
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical Topology
variable {n r : ℕ} {A : Set (HSpace n)} {M : Operator n r} {v : Vec r}
    {z : Vec n} {c : Data r A} {q : ℂ × HChartSpace r}

def movingChart (c : Data r A) (p : Operator n r × (ℂ × HChartSpace r)) :=
  (p.1,p.1 (coneChart c p.2))

lemma moving_c1 (M : Operator n r) (hq : q ∈ coneDomain c) :
    ContDiffAt ℂ 1 (movingChart c) (M,q) :=
  by
    have a : ContDiffAt ℂ 1 (fun p : Operator n r × (ℂ × HChartSpace r) => coneChart c p.2)
        (M,q) := (cone_c1 hq).comp (M,q) (contDiffAt_snd (p:=(M,q)))
    exact contDiffAt_fst.prodMk (contDiffAt_fst.clm_apply a)

lemma moving_d (M : Operator n r) (hq : q ∈ coneDomain c)
    (N : Operator n r) (w : ℂ × HChartSpace r) :
    fderiv ℂ (movingChart c) (M,q) (N,w) =
      (N, fderiv ℂ (M ∘ coneChart c) q w + N (coneChart c q)) := by
  have d := ((cone_c1 hq).differentiableAt one_ne_zero).hasFDerivAt
  have e := hasFDerivAt_fst (𝕜:=ℂ) (p:=(M,q))
  have b := d.comp (M,q) (hasFDerivAt_snd (𝕜:=ℂ) (p:=(M,q)))
  rw [(M.hasFDerivAt.comp q d).fderiv]
  exact DFunLike.congr_fun (e.prodMk (e.clm_apply b)).fderiv (N,w)

lemma moving_onto (hq : q ∈ coneDomain c) (reg : Surjective (fderiv ℂ (M ∘ coneChart c) q)) :
    Surjective (fderiv ℂ (movingChart c) (M,q)) := by
  rintro ⟨N,y⟩
  obtain ⟨w,hw⟩ := reg (y-N (coneChart c q))
  exact ⟨(N,w),by rw [moving_d M hq,hw,sub_add_cancel]⟩

def Nice (A : Set (HSpace n)) (v : Vec r) (M : Operator n r) : Prop :=
  NoBase A (rows M) ∧ ∀ z ∈ fibre A M v,
    ∃ c : Data r A, z ∈ chunk c ∧ Surjective (fderiv ℂ (M ∘ coneChart c) (coneRead c z))

lemma Good.nice (h : Good A {projPt v} 0 M) : Nice A v M :=
  ⟨h.base,fun _ hz => good_cone h hz.1 hz.2⟩

structure Motion (A : Set (HSpace n)) (M : Operator n r) (v : Vec r) (z : Vec n)
    (G : Operator n r → Vec n) : Prop where
  cont : ContinuousAt G M
  value : G M = z
  lift : ∀ᶠ N in 𝓝 M, G N ∈ fibre A N v
  unique : ∀ᶠ p in 𝓝 (M,z), p.2 ∈ punctured A → p.1 p.2 = v → G p.1 = p.2

theorem motion (nice : Nice A v M) (hz : z ∈ fibre A M v) :
    ∃ G, Motion A M v z G := by
  obtain ⟨a,ha,reg⟩ := nice.2 z hz
  let q := coneRead a z
  have hq : q ∈ coneDomain a := (read_cone ha).1
  have e : coneChart a q = z := (read_cone ha).2
  have dim : finrank ℂ (Operator n r × (ℂ × HChartSpace r)) =
      finrank ℂ (Operator n r × Vec r) := by
    simp only [finrank_prod,HChartSpace,Vec,finrank_pi,Fintype.card_fin,finrank_self]
    omega
  obtain ⟨g,dg,eq,right,left⟩ := LocalInverse.regular (moving_c1 M hq)
    dim (moving_onto hq reg)
  have point : movingChart a (M,q) = (M,v) := by rw [movingChart,e,hz.2]
  rw [point] at dg eq right
  let u := fun N : Operator n r => (g (N,v)).2
  have center : u M = q := congrArg Prod.snd eq
  have inc : ContinuousAt (fun N : Operator n r => (N,v)) M := by fun_prop
  have c : ContinuousAt u M :=
    (dg.continuousAt.comp (f:=fun N : Operator n r => (N,v)) inc).snd
  let G := coneChart a ∘ u
  have a0 : u M ∈ coneDomain a := center.symm ▸ hq
  refine ⟨G,(cone_c1 a0).continuousAt.comp c,by rw [show G M = coneChart a (u M) from rfl,center,e],
    ?_,?_⟩
  · have near : ∀ᶠ N in 𝓝 M, movingChart a (g (N,v)) = (N,v) :=
      inc.eventually right
    filter_upwards [near,c.eventually ((cone_open a).mem_nhds a0)] with N hN hd
    have f : (g (N,v)).1 = N := congrArg Prod.fst hN
    have s : (g (N,v)).1 (G N) = v := congrArg Prod.snd hN
    rw [f] at s
    exact ⟨cone_mem hd,s⟩
  have read : ∀ᶠ p in 𝓝 (M,z), p.2 ∈ punctured A →
      g (movingChart a (p.1,coneRead a p.2)) = (p.1,coneRead a p.2) := by
    obtain ⟨U,hU,V,hV,inc⟩ := mem_nhds_prod_iff.mp left
    have near := eventually_nhdsWithin_iff.mp
      ((coneRead_cont ha).preimage_mem_nhdsWithin hV)
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hU,
      continuous_snd.continuousAt.eventually near] with p hp h hp'
    exact inc (show (p.1,coneRead a p.2) ∈ U ×ˢ V from ⟨hp,h hp'⟩)
  filter_upwards [read,continuous_snd.continuousAt.eventually
    (eventually_nhdsWithin_iff.mp (chunk_near ha))] with p h k hp ev
  have ed := (read_cone (k hp)).2
  specialize h hp
  rw [movingChart,ed,ev] at h
  change coneChart a (g (p.1,v)).2 = _
  rw [h]
  exact ed
end

section
open OMA.S_wp_hodge_conjecture Function Set Projection Filter
open scoped Classical Topology
variable {n r : ℕ} {A : Set (HSpace n)} {M N : Operator n r} {v : Vec r}

theorem moving_bijections (sa : SmoothProj n r A) (nv : v ≠ 0) (h : Nice A v M) :
    ∃ G : fibre A M v → Operator n r → Vec n, (∀ i, Motion A M v i.val (G i)) ∧
      ∀ᶠ N in 𝓝 M, BijOn (fun i => G i N) univ (fibre A N v) := by
  let : Fintype (fibre A M v) := (finite_fibre sa.1 h.1 nv).fintype
  choose G hg using fun i : fibre A M v => motion h i.property
  refine ⟨G,hg,?_⟩
  have lifts := eventually_all.mpr (fun i => (hg i).lift)
  have inj := injective_near (fun i => (hg i).cont) (by
    intro i j e
    change G i M = G j M at e
    rw [(hg i).value,(hg j).value] at e
    exact Subtype.ext e)
  have onto : ∀ᶠ N in 𝓝 M, ∀ z ∈ fibre A N v, N z = v → ∃ i, G i N = z := by
    apply stable_fibre sa h.1 nv (P:=fun q => q.1 q.2 = v → ∃ i, G i q.1 = q.2)
    intro z hz
    let i : fibre A M v := ⟨z,hz⟩
    exact (hg i).unique.mono fun _ a hw e => ⟨i,a hw e⟩
  filter_upwards [lifts,inj,onto] with N l i o
  refine ⟨fun j _ => l j,i.injOn,?_⟩
  intro z hz
  obtain ⟨j,e⟩ := o z hz hz.2
  exact ⟨j,mem_univ _,e⟩

theorem local_count (sa : SmoothProj n r A) (nv : v ≠ 0) (h : Nice A v M) :
    ∀ᶠ N in 𝓝 M, (fibre A N v).ncard = (fibre A M v).ncard := by
  obtain ⟨G,_,near⟩ := moving_bijections sa nv h
  exact near.mono fun _ b => b.ncard_eq.symm.trans near.self_of_nhds.ncard_eq

theorem count_eq_of_connected (sa : SmoothProj n r A) (nv : v ≠ 0)
    (h : Nice A v M) (k : Nice A v N) (con : IsPreconnected {L | Nice A v L}) :
    (fibre A M v).ncard = (fibre A N v).ncard := by
  let g := fun L : Operator n r => (fibre A L v).ncard
  have cg : ContinuousOn g {L | Nice A v L} := by
    intro L hl
    have c : ContinuousAt g L :=
      continuousAt_const.congr (show (fun _ => g L) =ᶠ[𝓝 L] g from
        (local_count sa nv hl).mono fun _ e => e.symm)
    exact c.continuousWithinAt
  exact (con.image g cg).subsingleton (mem_image_of_mem g h) (mem_image_of_mem g k)
end

section
open OMA.S_wp_hodge_conjecture Function Set Projection Module Filter
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {M N : Operator n r} {v : Vec r} {c : Data r A} {b : Data d W}

def baseEq (c : Data r A) (q : HChartSpace r × Operator n r) := q.2 (c.z q.1)

def baseLocus (c : Data r A) :=
  {q : HChartSpace r × Operator n r | q.1 ∈ c.U ∧ baseEq c q = 0}

lemma base_reg (c : Data r A) (q) (hq : q ∈ baseLocus c) :
    ContDiffAt ℂ 1 (baseEq c) q ∧ baseEq c q = 0 ∧ Surjective (fderiv ℂ (baseEq c) q) := by
  have d : ContDiffAt ℂ 1 (fun p : HChartSpace r × Operator n r => c.z p.1) q :=
    ((chart_c2 c hq.1).of_le (by decide)).comp q (contDiffAt_fst (p:=q))
  have df : ContDiffAt ℂ 1 (baseEq c) q := contDiffAt_snd.clm_apply d
  refine ⟨df,hq.2,?_⟩
  intro y
  obtain ⟨N,h,_⟩ := linear_extension (frame_inj c hq.1) y 0
  refine ⟨(0,N),along (df.differentiableAt one_ne_zero) ?_⟩
  intro t
  simp [baseEq,h]

lemma base_thin (c : Data r A) : RayAvoid.Thin (Prod.snd '' baseLocus c) := by
  apply RayAvoid.thin_projection _ (op_pos n r) (base_reg c)
  simp [Vec,HChartSpace]

lemma jet_thin (c : Data r A) (b : Data d W) (e : Vec r) :
    RayAvoid.Thin (Prod.snd '' locus c b e) := by
  apply RayAvoid.thin_projection (f:=incidence c b e) (jet_dim r d) (op_pos n r)
  intro p hp
  exact ⟨incidence_smooth e p hp.1 hp.2.1,hp.2.2,jet_onto hp⟩

lemma failures_thin {C : Finset (Data r A)} {B : Finset (Data d W)}
    (hc : Covers C) (hb : Covers B) :
    RayAvoid.Thin {M : Operator n r | Good A W d M}ᶜ := by
  let X := fun c : C => Prod.snd '' baseLocus c.val
  let I := C × B × Fin (r+1)
  let Y := fun i : I => Prod.snd '' locus i.1.val i.2.1.val (Pi.single i.2.2 1)
  have x : RayAvoid.Thin (⋃ c, X c) := RayAvoid.Thin.iUnion (fun _ => base_thin _)
  have y : RayAvoid.Thin (⋃ i, Y i) := RayAvoid.Thin.iUnion (fun _ => jet_thin _ _ _)
  apply (x.union y).mono
  intro M bad
  by_contra miss
  apply bad
  refine ⟨?_,C,B,hc,hb,?_⟩
  · intro z nz hz eq
    obtain ⟨c,hc',inV⟩ := hc _ hz
    have h : z ∈ chunk c := ⟨⟨nz,hz⟩,inV⟩
    obtain ⟨ne,e⟩ := factor_eq h
    have zero : M (c.z (coor c z)) = 0 := by
      rw [value_rows] at eq
      have a : M (factor c z • c.z (coor c z)) = 0 := by rw [e,eq]
      rw [map_smul] at a
      exact (smul_eq_zero.mp a).resolve_left ne
    exact miss (Or.inl (mem_iUnion.mpr ⟨⟨c,hc'⟩,(coor c z,M),⟨coor_mem h,zero⟩,rfl⟩))
  intro c hc' b hb' p hp eq
  by_contra fail
  obtain ⟨j,hj⟩ := cokernel hp eq fail
  exact miss (Or.inr (mem_iUnion.mpr ⟨(⟨c,hc'⟩,⟨b,hb'⟩,j),hj⟩))

theorem nice_connected (sa : SmoothProj n r A) (nv : v ≠ 0) :
    IsPreconnected {M | Nice A v M} := by
  obtain ⟨C,hc⟩ := Secants.atlas sa
  have point : SmoothProj r 0 {projPt v} :=
    Bi.smooth_point (space_alg r) ⟨v,nv,rfl⟩
  obtain ⟨B,hb⟩ := Secants.atlas point
  have sub : {L | Nice A v L}ᶜ ⊆ {L : Operator n r | Good A {projPt v} 0 L}ᶜ :=
    fun _ h k => h (Good.nice k)
  exact ((failures_thin hc hb).mono sub).connected (op_pos n r)

theorem count_same_value (sa : SmoothProj n r A) (nv : v ≠ 0)
    (h : Nice A v M) (k : Nice A v N) :
    (fibre A M v).ncard = (fibre A N v).ncard :=
  count_eq_of_connected sa nv h k (nice_connected sa nv)
end
end R03Layer.Transverse
end

noncomputable section

namespace R03Layer
open Function Set Filter Module
open scoped Classical Topology ENNReal

namespace RayAvoid
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] {S : Set P} {a b : P}

theorem Thin.through (h : Thin Sᶜ) (pos : 0 < finrank ℂ P)
    (ha : a ∈ S) (hb : b ∈ S) (U : Set P) (op : IsOpen U) (ne : U.Nonempty) :
    ∃ w ∈ U, (∀ t : ℝ, a + t • (w-a) ∈ S) ∧ (∀ t : ℝ, b + t • (w-b) ∈ S) := by
  let : FiniteDimensional ℝ P := FiniteDimensional.trans ℝ ℂ P
  have small : dimH (rays a Sᶜ ∪ rays b Sᶜ) < (finrank ℝ P : ℝ≥0∞) := by
    rw [dimH_union]
    apply lt_of_le_of_lt (max_le (h a) (h b))
    rw [Nat.cast_lt,← finrank_mul_finrank ℝ ℂ P,Complex.finrank_real_complex]
    omega
  obtain ⟨w,uw,hw⟩ := (dense_compl_of_dimH_lt_finrank small).inter_open_nonempty U op ne
  have aux {p : P} (hp : p ∈ S) (avoid : w ∉ rays p Sᶜ) (t : ℝ) :
      p + t • (w-p) ∈ S := by
    by_cases h0 : t = 0
    · simpa [h0] using hp
    by_contra bad
    apply avoid
    exact ⟨_,bad,t⁻¹,by rw [add_sub_cancel_left,inv_smul_smul₀ h0,add_sub_cancel]⟩
  exact ⟨w,uw,aux ha (fun e => hw (Or.inl e)),aux hb (fun e => hw (Or.inr e))⟩
end RayAvoid
end R03Layer
end

noncomputable section

namespace R03Layer.Transverse
open OMA.S_wp_hodge_conjecture Function Set Projection Module Filter
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical Topology
variable {n r : ℕ} {A : Set (HSpace n)} {M N : Operator n r} {v w : Vec r} {δ : ℕ}

lemma change_pivot (j : Fin (r+1)) (hv : v j ≠ 0) (hw : w j ≠ 0) :
    ∃ T : Operator r r, Bijective T ∧ T v = w := by
  let a : Vec r →L[ℂ] ℂ := (v j)⁻¹ • ContinuousLinearMap.proj j
  let T := ContinuousLinearMap.id ℂ (Vec r) + a.smulRight (w-v)
  have formula (x : Vec r) : T x = x + ((v j)⁻¹ * x j) • (w-v) := rfl
  have inj : Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x eq
    rw [formula] at eq
    have p := congrFun eq j
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,smul_eq_mul] at p
    have z : x j = 0 := by
      have e : x j * w j = 0 := by
        field_simp at p
        linear_combination p
      exact (mul_eq_zero.mp e).resolve_right hw
    simpa only [z,mul_zero,zero_smul,add_zero] using eq
  have surj : Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=T.toLinearMap) rfl).mp inj
  exact ⟨T,⟨inj,surj⟩,by rw [formula,inv_mul_cancel₀ hv,one_smul,add_sub_cancel]⟩

lemma change_value (nv : v ≠ 0) (nw : w ≠ 0) :
    ∃ T : Operator r r, Bijective T ∧ T v = w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nv
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nw
  obtain ⟨S,hs,es⟩ := change_pivot (w:=1) i hi one_ne_zero
  obtain ⟨T,ht,et⟩ := change_pivot (v:=1) j one_ne_zero hj
  exact ⟨T.comp S,ht.comp hs,by rw [ContinuousLinearMap.comp_apply,es,et]⟩

lemma changed_fibre {T : Operator r r} (inj : Injective T) (e : T v = w) (M : Operator n r) :
    fibre A (T.comp M) w = fibre A M v := by
  ext z
  simp only [fibre,mem_ofPred_eq,ContinuousLinearMap.comp_apply,← e,inj.eq_iff]

lemma Nice.post (h : Nice A v M) {T : Operator r r} (bij : Bijective T) (e : T v = w) :
    Nice A w (T.comp M) := by
  constructor
  · intro z nz hz
    have n := h.1 z nz hz
    rw [value_rows] at n ⊢
    exact fun eq => n (bij.1 (eq.trans (map_zero T).symm))
  intro z hz
  rw [changed_fibre bij.1 e] at hz
  obtain ⟨c,hc,reg⟩ := h.2 z hz
  refine ⟨c,hc,?_⟩
  have df := (M.contDiff.contDiffAt.comp _ (cone_c1 (read_cone hc).1)).differentiableAt
    one_ne_zero
  have d := T.hasFDerivAt.comp _ df.hasFDerivAt
  change Surjective (fderiv ℂ (T ∘ (M ∘ coneChart c)) (coneRead c z))
  rw [d.fderiv]
  exact bij.2.comp reg

theorem degree_invariant (sa : SmoothProj n r A) (nv : v ≠ 0) (nw : w ≠ 0)
    (h : Nice A v M) (k : Nice A w N) :
    (fibre A M v).ncard = (fibre A N w).ncard := by
  obtain ⟨T,bij,e⟩ := change_value nv nw
  rw [← changed_fibre bij.1 e M]
  exact count_same_value sa nw (h.post bij e) k

def GeometricDegree (A : Set (HSpace n)) (r δ : ℕ) : Prop :=
  0 < δ ∧ ∀ (M : Operator n r) (v : Vec r), v ≠ 0 → Nice A v M → (fibre A M v).ncard = δ

lemma degree_at (sa : SmoothProj n r A) (nv : v ≠ 0) (h : Nice A v M) :
    GeometricDegree A r (fibre A M v).ncard :=
  ⟨(ncard_pos (finite_fibre sa.1 h.1 nv)).mpr (fibre_nonempty sa h.1 nv),
    fun _ _ nw k => degree_invariant sa nw nv k h⟩

theorem geometric_degree (sa : SmoothProj n r A) : ∃! δ, GeometricDegree A r δ := by
  let v : Vec r := 1
  have nv : v ≠ 0 := one_ne_zero
  have sw : SmoothProj r 0 {projPt v} := Bi.smooth_point (space_alg r) ⟨v,nv,rfl⟩
  obtain ⟨M,h⟩ := transverse sa sw
  exact ⟨_,degree_at sa nv h.nice,fun _ p => (p.2 M v nv h.nice).symm⟩

lemma GeometricDegree.count (deg : GeometricDegree A r δ) (sa : SmoothProj n r A)
    (nv : v ≠ 0) (h : Nice A v M) :
    (projFibre A M (projPt v)).ncard = δ :=
  (fibre_bij sa.1 h.1 nv).ncard_eq.symm.trans (deg.2 _ _ nv h)
end R03Layer.Transverse
end

noncomputable section

namespace R03Layer
open Function Set Filter Module Metric
open scoped Classical Topology ENNReal

namespace RayAvoid
open Barrier
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] {S U : Set P} {a b : P}

lemma Thin.dense (h : Thin Sᶜ) (pos : 0 < finrank ℂ P) : Dense S := by
  let : FiniteDimensional ℝ P := FiniteDimensional.trans ℝ ℂ P
  rw [← compl_compl S]
  apply dense_compl_of_dimH_lt_finrank
  have sub : Sᶜ ⊆ rays 0 Sᶜ := fun x hx => ⟨x,hx,1,by simp⟩
  apply lt_of_le_of_lt ((dimH_mono sub).trans (h 0))
  rw [Nat.cast_lt,← finrank_mul_finrank ℝ ℂ P,Complex.finrank_real_complex]
  omega

lemma line_link (cv : Convex ℝ U) (aU : a ∈ U) (bU : b ∈ U)
    (good : ∀ t : ℝ, a+t • (b-a) ∈ S) : Link (U ∩ S) a b := by
  obtain ⟨K,cp,con,sub,ak,bk⟩ := link_convex (show Convex ℝ (segment ℝ a b) from convex_segment a b)
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  refine ⟨K,cp,con,?_,ak,bk⟩
  intro x hx
  refine ⟨cv.segment_subset aU bU (sub hx),?_⟩
  obtain ⟨t,u,_,_,eq,rfl⟩ := sub hx
  rw [show t = 1-u by linarith,sub_smul,one_smul,
    show a - u • a + u • b = a + u • (b-a) by rw [smul_sub]; abel]
  exact good _

lemma Thin.local_link (h : Thin Sᶜ) (pos : 0 < finrank ℂ P) (op : IsOpen U)
    (cv : Convex ℝ U) (ha : a ∈ U ∩ S) (hb : b ∈ U ∩ S) : Link (U ∩ S) a b := by
  obtain ⟨w,uw,f,g⟩ := h.through pos ha.2 hb.2 U op ⟨a,ha.1⟩
  exact (line_link cv ha.1 uw f).trans (line_link cv hb.1 uw g).symm

theorem Thin.stable {T : Type} (h : Thin Sᶜ) (pos : 0 < finrank ℂ P) (a : P)
    (g : P → T) (loc : ∀ᶠ x in 𝓝 a, x ∈ S → ∀ᶠ y in 𝓝 x, g y = g x) :
    ∃ t, ∀ᶠ x in 𝓝 a, x ∈ S → g x = t := by
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨ε,e,u⟩ := Metric.mem_nhds_iff.mp loc
  obtain ⟨x,xu,hx⟩ := (h.dense pos).inter_open_nonempty (ball a ε) isOpen_ball
    ⟨a,mem_ball_self e⟩
  refine ⟨g x,?_⟩
  filter_upwards [ball_mem_nhds a e] with y yu hy
  obtain ⟨K,_,con,sub,yk,xk⟩ := h.local_link pos isOpen_ball (convex_ball a ε)
    (a:=y) (b:=x) ⟨yu,hy⟩ ⟨xu,hx⟩
  have cg : ContinuousOn g K := by
    intro z hz
    have lc : ∀ᶠ w in 𝓝 z, g w = g z := u (sub hz).1 (sub hz).2
    have c : ContinuousAt g z := continuousAt_const.congr
      (show (fun _ => g z) =ᶠ[𝓝 z] g from lc.mono fun _ eq => eq.symm)
    exact c.continuousWithinAt
  exact (con.image g cg).subsingleton (mem_image_of_mem g yk) (mem_image_of_mem g xk)
end RayAvoid

namespace Transverse
open OMA.S_wp_hodge_conjecture Projection
variable {n r : ℕ} {A : Set (HSpace n)} {v w : Vec r}

theorem nice_thin (sa : SmoothProj n r A) (nv : v ≠ 0) :
    RayAvoid.Thin {M | Nice A v M}ᶜ := by
  obtain ⟨C,hc⟩ := Secants.atlas sa
  have point : SmoothProj r 0 {projPt v} := Bi.smooth_point (space_alg r) ⟨v,nv,rfl⟩
  obtain ⟨B,hb⟩ := Secants.atlas point
  exact (failures_thin hc hb).mono (fun _ h k => h (Good.nice k))

theorem nice_pair (sa : SmoothProj n r A) (nv : v ≠ 0) (nw : w ≠ 0) :
    Dense {M | Nice A v M ∧ Nice A w M} := by
  have h := (nice_thin sa nv).union (nice_thin sa nw)
  rw [← compl_inter] at h
  exact h.dense (op_pos n r)
end Transverse
end R03Layer
end

noncomputable section

namespace R03Layer.Morphism
open OMA.S_wp_hodge_conjecture Function Set Projection Transfer
open scoped Classical Topology
variable {n m d p k : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace m)}
  {f : HSpace n → HSpace m} {F : C(HSpace n,HSpace m)}

structure SmoothAction (X : Set (HSpace n)) (Y : Set (HSpace m)) (f : HSpace n → HSpace m)
    (F : C(HSpace n,HSpace m)) : Prop where
  lifts : HasLifts X Y f
  agrees : EqOn F f X
  lands : MapsTo F X Y
  smooth : ∀ k : ℕ, ContDiff ℝ k F

theorem HasLifts.action (h : HasLifts X Y f) (sx : SmoothProj n p X) :
    ∃ F, SmoothAction X Y f F := by
  obtain ⟨F,s,e⟩ := h.extend sx.1 (VerifiedStokes.W863ProjectiveCompact.smoothProj_compact sx).isClosed
  exact ⟨F,h,e,fun _ hx => (e hx).symm ▸ h.maps sx.1 hx,s⟩
end R03Layer.Morphism
end

noncomputable section

namespace R03Layer.Labels
open Set Function Filter Metric
open scoped Classical Topology
variable {D : Type} [MetricSpace D] {K : Set D} {η : ℝ}

structure Separates (K : Set D) (η : ℝ) (l : D → D) : Prop where
  pos : 0 < η
  gap : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → 4*η < dist x y
  gives : ∀ x ∈ K, ∀ p, dist p x < η → l p = x

lemma separation (fin : K.Finite) (p : 0 < η) :
    ∃ ε, ε < η ∧ ∃ l, Separates K ε l := by
  let : Fintype K := fin.fintype
  have g : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x y : K, x.val ≠ y.val → 4*t < dist x.val y.val := by
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro y
    by_cases e : x.val = y.val
    · exact Eventually.of_forall fun _ a => (a e).elim
    have a : ∀ᶠ t : ℝ in 𝓝 0, 4*t < dist x.val y.val :=
      (continuous_const.mul continuous_id).continuousAt.eventually
        (gt_mem_nhds (by simpa using dist_pos.mpr e : 4*(0:ℝ) < dist x.val y.val))
    exact (a.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t < η :=
    (show ∀ᶠ t : ℝ in 𝓝 0, t < η from gt_mem_nhds p).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,pε,lt,gap⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (small.and g)).exists
  have pos : 0 < ε := pε
  have h (x) (hx : x ∈ K) (y) (hy : y ∈ K) (e : x ≠ y) : 4*ε < dist x y :=
    gap ⟨x,hx⟩ ⟨y,hy⟩ e
  let l := fun z : D => if a : ∃ y ∈ K, dist z y < ε then a.choose else z
  refine ⟨ε,lt,l,pos,h,?_⟩
  intro x hx z hz
  have a : ∃ y ∈ K, dist z y < ε := ⟨x,hx,hz⟩
  rw [show l z = a.choose from dif_pos a]
  by_contra ne
  have b := h _ a.choose_spec.1 _ hx ne
  have c := dist_triangle a.choose z x
  rw [dist_comm a.choose z] at c
  linarith [a.choose_spec.2]
variable {l : D → D}

lemma Separates.fix (s : Separates K η l) (x) (hx : x ∈ K) : l x = x :=
  s.gives x hx _ (by simpa using s.pos)

lemma Separates.flat (s : Separates K η l) (x) (hx : x ∈ K) :
    ∀ᶠ y in 𝓝 x, l y = l x := by
  rw [s.fix x hx]
  filter_upwards [ball_mem_nhds x s.pos] with y hy
  exact s.gives x hx y hy

lemma Separates.rigid (s : Separates K η l) {x y : D} (ax : l x ∈ K)
    (ay : l y ∈ K) (hx : dist x (l x) < η) (hy : dist y (l y) < η)
    (h : dist x y < η) : l x = l y := by
  by_contra ne
  have e := s.gap _ ax _ ay ne
  have a := dist_triangle (l x) x (l y)
  rw [dist_comm (l x) x] at a
  linarith [dist_triangle x y (l y),s.pos]
end R03Layer.Labels
end

noncomputable section

namespace R03Layer.Weighted
open Function Set Filter Metric
open scoped Classical Topology
variable {D E : Type} [MetricSpace D] [MetricSpace E]
    {μ : E → Multiset D} {V W : Set E} {x : E} {s t ε : ℝ} {l a : D → D}

def points (μ : E → Multiset D) (V : Set E) := {z | ∃ y ∈ V, z ∈ μ y}
omit [MetricSpace D] [MetricSpace E] in

lemma points_mono (μ : E → Multiset D) (h : V ⊆ W) : points μ V ⊆ points μ W := by
  rintro _ ⟨y,hy,hz⟩
  exact ⟨_,h hy,hz⟩

structure Patch (μ : E → Multiset D) (V : Set E) (s ε : ℝ) (l : D → D) : Prop where
  same : ∀ x ∈ V, ∀ y ∈ V, (μ x).map l = (μ y).map l
  rigid : ∀ u ∈ points μ V, ∀ v ∈ points μ V, dist u v < s → l u = l v
  near : ∀ u ∈ points μ V, ∀ v ∈ points μ V, l u = l v → dist u v < ε

structure Anchor (μ : E → Multiset D) (V : Set E) (x : E) (s ε : ℝ) (a : D → D) : Prop where
  fixes : ∀ u ∈ points μ V, a u ∈ μ x
  small : ∀ u ∈ points μ V, dist (a u) u < ε
  rigid : ∀ u ∈ points μ V, ∀ v ∈ points μ V, dist u v < s → a u = a v
  same : ∀ y ∈ V, (μ y).map a = (μ x).map a

lemma Patch.shrink (h : Patch μ W s ε l) (sub : V ⊆ W) (le : t ≤ s) :
    Patch μ V t ε l :=
  ⟨fun _ hx _ hy => h.same _ (sub hx) _ (sub hy),
    fun _ hu _ hv c => h.rigid _ (points_mono _ sub hu) _ (points_mono _ sub hv) (c.trans_le le),
    fun _ hu _ hv => h.near _ (points_mono _ sub hu) _ (points_mono _ sub hv)⟩
omit [MetricSpace E] in

theorem Patch.anchor (h : Patch μ V s ε l) (hx : x ∈ V) : ∃ a, Anchor μ V x s ε a := by
  let g := fun z => if e : ∃ u ∈ μ x, l u = z then e.choose else z
  have im (u) (hu : u ∈ points μ V) : g (l u) ∈ μ x ∧ l (g (l u)) = l u := by
    obtain ⟨y,hy,huy⟩ := hu
    have w : l u ∈ (μ x).map l := by
      rw [h.same x hx y hy]
      exact Multiset.mem_map.mpr ⟨_,huy,rfl⟩
    have e := Multiset.mem_map.mp w
    rw [show g (l u) = e.choose from dif_pos e]
    exact e.choose_spec
  refine ⟨g ∘ l,fun _ hu => (im _ hu).1,?_,?_,?_⟩
  · exact fun u hu => h.near _ ⟨x,hx,(im _ hu).1⟩ _ hu (im _ hu).2
  · exact fun _ hu _ hv d => congrArg g (h.rigid _ hu _ hv d)
  intro y hy
  rw [← Multiset.map_map,← Multiset.map_map,h.same y hy x hx]

theorem uniform_anchor (B : Set E) (cp : IsCompact B) (μ : E → Multiset D) (ε : ℝ)
    (loc : ∀ x ∈ B, ∃ t > (0:ℝ), ∃ l, ∃ U ∈ 𝓝 x, Patch μ (B ∩ U) t ε l) :
    ∃ s > (0:ℝ), ∀ x ∈ B, ∃ a, Anchor μ (B ∩ ball x s) x s ε a := by
  have near : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x ∈ B, 0 < s →
      ∃ a, Anchor μ (B ∩ ball x s) x s ε a := by
    refine (Barrier.uniform_near (x:=(0:ℝ)) (P:=fun p : ℝ × E => 0 < p.1 → p.2 ∈ B →
      ∃ a, Anchor μ (B ∩ ball p.2 p.1) p.2 p.1 ε a) cp ?_).mono fun s h x hx pos => h x hx pos hx
    intro x hx
    obtain ⟨t,pt,l,U,hU,patch⟩ := loc _ hx
    obtain ⟨r,pr,b⟩ := Metric.mem_nhds_iff.mp hU
    have a : ∀ᶠ p : ℝ × E in 𝓝 (0,x), p.1 + dist p.2 x < r :=
      (show Continuous (fun p : ℝ × E => p.1 + dist p.2 x) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using pr))
    have d : ∀ᶠ p : ℝ × E in 𝓝 (0,x), p.1 < t :=
      continuous_fst.continuousAt.eventually (gt_mem_nhds pt)
    filter_upwards [a,d] with p h u pos hp
    have sub : B ∩ ball p.2 p.1 ⊆ B ∩ U := by
      rintro y ⟨hy,hb⟩
      exact ⟨hy,b ((dist_triangle y p.2 x).trans_lt
        ((add_lt_add_left (mem_ball.mp hb) _).trans h))⟩
    exact (patch.shrink sub u.le).anchor ⟨hp,mem_ball_self pos⟩
  have a := near.filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨s,h,p⟩ := (a.and (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin)).exists
  exact ⟨s,p,fun x hx => h x hx p⟩
end R03Layer.Weighted
end

noncomputable section

namespace R03Layer.Transverse

section
open OMA.S_wp_hodge_conjecture Set Projection Function Filter
open scoped Classical Topology
variable {n r : ℕ} {A : Set (HSpace n)} {v : Vec r} {M : Operator n r}
    {D E T : Type} {U : Set D} {V : Set E}

def listing (U : Set D) : Multiset D := if h : U.Finite then h.toFinset.val else 0

lemma mem_listing (h : U.Finite) {x} : x ∈ listing U ↔ x ∈ U := by
  rw [listing,dif_pos h]
  exact h.mem_toFinset

lemma card_listing (h : U.Finite) : (listing U).card = U.ncard := by
  rw [listing,dif_pos h,U.ncard_eq_toFinset_card h]
  rfl

lemma map_listing {f : D → E} (h : U.Finite) (b : BijOn f U V) :
    (listing U).map f = listing V := by
  have k : V.Finite := b.image_eq ▸ h.image f
  have nd (W : Set E) (hw : W.Finite) : (listing W).Nodup := by
    rw [listing,dif_pos hw]
    exact hw.toFinset.nodup
  have d : (listing U).Nodup := by
    rw [listing,dif_pos h]
    exact h.toFinset.nodup
  have md : ((listing U).map f).Nodup :=
    Multiset.Nodup.map_on (fun _ a _ c e =>
      b.injOn ((mem_listing h).mp a) ((mem_listing h).mp c) e) d
  apply (md.ext (nd V k)).mpr
  intro y
  rw [Multiset.mem_map,mem_listing k]
  simp only [mem_listing h]
  exact show y ∈ f '' U ↔ y ∈ V from by rw [b.image_eq]

def Flat (l : Vec n → T) (z : Vec n) := ∀ᶠ w in 𝓝 z, l w = l z

lemma Flat.near {l : Vec n → T} {z} (h : Flat l z) : ∀ᶠ w in 𝓝 z, Flat l w := by
  have a : ∀ᶠ w in 𝓝 z, ∀ᶠ u in 𝓝 w, l u = l z := eventually_eventually_nhds.mpr h
  filter_upwards [a,h] with w hw e
  exact hw.mono fun _ k => k.trans e.symm

lemma stable_flat (sa : SmoothProj n r A) (nb : NoBase A (rows M)) (nv : v ≠ 0)
    {l : Vec n → T} (flat : ∀ z ∈ fibre A M v, Flat l z) :
    ∀ᶠ N in 𝓝 M, ∀ z ∈ fibre A N v, Flat l z := by
  apply stable_fibre sa nb nv (P:=fun q => Flat l q.2)
  intro z hz
  exact ((continuous_snd.continuousAt (x:=(M,z))).eventually
    (flat z hz).near).mono fun _ h _ => h

lemma local_labels (sa : SmoothProj n r A) (nv : v ≠ 0) (nice : Nice A v M)
    {l : Vec n → T} (flat : ∀ z ∈ fibre A M v, Flat l z) :
    ∀ᶠ N in 𝓝 M, (listing (fibre A N v)).map l = (listing (fibre A M v)).map l := by
  obtain ⟨G,hg,near⟩ := moving_bijections sa nv nice
  let : Fintype (fibre A M v) := (finite_fibre sa.1 nice.1 nv).fintype
  have fixes (i : fibre A M v) : ∀ᶠ N in 𝓝 M, l (G i N) = l (G i M) := by
    apply (hg i).cont.eventually (p:=fun z => l z = l (G i M))
    rw [(hg i).value]
    exact flat _ i.property
  have m := near.self_of_nhds
  filter_upwards [near,eventually_all.mpr fixes] with N b h
  rw [← map_listing finite_univ b,← map_listing finite_univ m,
    Multiset.map_map,Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => h i

theorem stable_labels (sa : SmoothProj n r A) (nb : NoBase A (rows M)) (nv : v ≠ 0)
    {l : HSpace n → T} (flat : ∀ x ∈ projFibre A M (projPt v), ∀ᶠ y in 𝓝 x, l y = l x) :
    ∃ t, ∀ᶠ N in 𝓝 M, Nice A v N → (listing (projFibre A N (projPt v))).map l = t := by
  have simple : ∀ z ∈ fibre A M v, Flat (l ∘ projPt) z := by
    intro z hz
    exact (GeometricExtension.contDiffAt_projPt hz.1.1 1).continuousAt.eventually
      (flat _ ((fibre_bij sa.1 nb nv).mapsTo hz))
  obtain ⟨t,u⟩ := (nice_thin sa nv).stable (op_pos n r) M
    (fun N => (listing (fibre A N v)).map (l ∘ projPt))
    ((stable_flat sa nb nv simple).mono fun _ a nice => local_labels sa nv nice a)
  refine ⟨t,u.mono fun N h good => ?_⟩
  rw [← map_listing (finite_fibre sa.1 good.1 nv) (fibre_bij sa.1 good.1 nv),Multiset.map_map]
  exact h good
end

section
open OMA.S_wp_hodge_conjecture Set Projection Function Filter Labels
open scoped Classical Topology
variable {n r δ : ℕ} {A : Set (HSpace n)} {v w : Vec r} {M : Operator n r}
    {x : HSpace r} {μ : Multiset (HSpace n)}

lemma near_nice_pair (sa : SmoothProj n r A) (nv : v ≠ 0) (nw : w ≠ 0)
    {P : Operator n r → Prop} (p : ∀ᶠ N in 𝓝 M, P N) :
    ∃ N, P N ∧ Nice A v N ∧ Nice A w N :=
  mem_closure_iff_nhds.mp (nice_pair sa nv nw M) _ p

lemma stable_proj (sa : SmoothProj n r A) (nb : NoBase A (rows M)) (nv : v ≠ 0)
    {P : HSpace n → Prop}
    (near : ∀ x ∈ projFibre A M (projPt v), ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ N in 𝓝 M, NoBase A (rows N) → ∀ y ∈ projFibre A N (projPt v), P y := by
  have h : ∀ᶠ N in 𝓝 M, ∀ z ∈ fibre A N v, P (projPt z) := by
    apply stable_fibre sa nb nv (P:=fun q => P (projPt q.2))
    intro z hz
    have c : ContinuousAt (fun q : Operator n r × Vec n => projPt q.2) (M,z) :=
      (GeometricExtension.contDiffAt_projPt hz.1.1 1).continuousAt.comp (f:=Prod.snd) (x:=(M,z))
        continuous_snd.continuousAt
    exact (c.eventually (near _ ((fibre_bij sa.1 nb nv).mapsTo hz))).mono fun _ u _ => u
  filter_upwards [h] with N s nb' y hy
  obtain ⟨z,hz,rfl⟩ := (fibre_bij sa.1 nb' nv).surjOn hy
  exact s z hz

structure BranchMass (A : Set (HSpace n)) (M : Operator n r) (δ : ℕ) (x : HSpace r)
    (μ : Multiset (HSpace n)) : Prop where
  card : μ.card = δ
  lies : ∀ z ∈ μ, z ∈ projFibre A M x
  labels : ∀ v : Vec r, v ≠ 0 → projPt v = x → ∀ l : HSpace n → HSpace n,
    (∀ z ∈ projFibre A M x, ∀ᶠ y in 𝓝 z, l y = l z) →
    ∀ᶠ N in 𝓝 M, Nice A v N → (listing (projFibre A N x)).map l = μ.map l

lemma BranchMass.unique {ν : Multiset (HSpace n)} (sa : SmoothProj n r A)
    (nb : NoBase A (rows M)) (hx : x ∈ space r)
    (h : BranchMass A M δ x μ) (k : BranchMass A M δ x ν) : μ = ν := by
  obtain ⟨v,nv,rfl⟩ := hx
  obtain ⟨_,_,l,s⟩ := separation (show (projFibre A M (projPt v)).Finite from nb.finite sa.1 _)
    (by norm_num : (0:ℝ) < 1)
  obtain ⟨N,⟨p,q⟩,n,_⟩ := near_nice_pair sa nv nv
    ((h.labels v nv rfl l s.flat).and (k.labels v nv rfl l s.flat))
  have pm : μ.map l = μ := (Multiset.map_congr (g:=id) rfl
    (fun x hx => s.fix _ (h.lies _ hx))).trans (Multiset.map_id _)
  have pn : ν.map l = ν := (Multiset.map_congr (g:=id) rfl
    (fun x hx => s.fix _ (k.lies _ hx))).trans (Multiset.map_id _)
  exact pm.symm.trans (((p n).symm.trans (q n)).trans pn)

theorem branch_mass (sa : SmoothProj n r A) (nb : NoBase A (rows M))
    (deg : GeometricDegree A r δ) (hx : x ∈ space r) :
    ∃! μ, BranchMass A M δ x μ := by
  obtain ⟨v,nv,rfl⟩ := hx
  let K := projFibre A M (projPt v)
  obtain ⟨_,_,l,s⟩ := separation (show K.Finite from nb.finite sa.1 _)
    (by norm_num : (0:ℝ) < 1)
  obtain ⟨m,t⟩ := stable_labels sa nb nv (l:=l) s.flat
  have mass : BranchMass A M δ (projPt v) m := by
    have use : ∀ᶠ N in 𝓝 M, NoBase A (rows N) →
        ∀ y ∈ projFibre A N (projPt v), l y ∈ K := by
      apply stable_proj sa nb nv (P:=fun y => l y ∈ K)
      intro z hz
      exact (s.flat z hz).mono fun _ e => (e.trans (s.fix _ hz)).symm ▸ hz
    obtain ⟨N,⟨u,q⟩,n,_⟩ := near_nice_pair sa nv nv (use.and t)
    constructor
    · rw [← q n,Multiset.card_map,card_listing (show (projFibre A N (projPt v)).Finite from n.1.finite sa.1 _)]
      exact deg.count sa nv n
    · intro z hz
      rw [← q n,Multiset.mem_map] at hz
      obtain ⟨y,hy,rfl⟩ := hz
      exact u n.1 _ ((mem_listing (n.1.finite sa.1 _)).mp hy)
    intro w nw ew g flat
    have a : ∀ᶠ L in 𝓝 M, Nice A w L → (listing (projFibre A L (projPt v))).map g =
        m.map g := by
      have lc : ∀ z ∈ projFibre A M (projPt w), ∀ᶠ y in 𝓝 z, g y = g z := by rw [ew]; exact flat
      obtain ⟨t',p⟩ := stable_labels sa nb nw lc
      rw [ew] at p
      have agree : ∀ᶠ L in 𝓝 M, NoBase A (rows L) →
          ∀ y ∈ projFibre A L (projPt v), g (l y) = g y := by
        apply stable_proj sa nb nv (P:=fun y => g (l y) = g y)
        intro z hz
        filter_upwards [s.flat z hz,flat z hz] with y eq u'
        rw [eq,s.fix _ hz,u']
      obtain ⟨L,⟨⟨h1,h2⟩,h3⟩,a1,a2⟩ := near_nice_pair sa nv nw ((t.and p).and agree)
      have et : m.map g = t' := by
        rw [← h1 a1,Multiset.map_map,← h2 a2]
        exact Multiset.map_congr rfl fun y hy =>
          h3 a1.1 y ((mem_listing (a1.1.finite sa.1 _)).mp hy)
      rwa [et]
    exact a
  exact ⟨m,mass,fun _ h => BranchMass.unique sa nb ⟨v,nv,rfl⟩ h mass⟩
end

section
open OMA.S_wp_hodge_conjecture Set Projection Function Filter
open scoped Classical Topology
variable {n r : ℕ} {A : Set (HSpace n)} {M : Operator n r}
    {v w : Vec r} {x : HSpace r}

def restore (i : Fin (r+1)) (v w : Vec r) : Operator r r :=
  ContinuousLinearMap.id ℂ (Vec r) +
    ((w i)⁻¹ • (ContinuousLinearMap.proj i : Vec r →L[ℂ] ℂ)).smulRight (v-w)

lemma restore_cont (i : Fin (r+1)) (hv : v i ≠ 0) : ContinuousAt (restore i v) v := by
  change ContinuousAt (fun w : Vec r => ContinuousLinearMap.id ℂ (Vec r) +
    ContinuousLinearMap.smulRightL ℂ (Vec r) (Vec r) ((w i)⁻¹ • ContinuousLinearMap.proj i) (v-w)) v
  have h : ContinuousAt (fun w : Vec r => (w i)⁻¹ •
      (ContinuousLinearMap.proj i : Vec r →L[ℂ] ℂ)) v :=
    ((continuous_apply i).continuousAt.inv₀ hv).smul continuousAt_const
  exact continuousAt_const.add
    (((ContinuousLinearMap.smulRightL ℂ (Vec r) (Vec r)).continuous.continuousAt.comp (x:=v) h).clm_apply
      (continuousAt_const.sub continuousAt_id))

lemma restore_id (i : Fin (r+1)) (v : Vec r) : restore i v v = ContinuousLinearMap.id ℂ _ := by
  ext z
  simp [restore]

lemma restore_bij (i : Fin (r+1)) (hv : v i ≠ 0) (hw : w i ≠ 0) :
    Bijective (restore i v w) ∧ restore i v w w = v := by
  let T := restore i v w
  have formula (x : Vec r) : T x = x + ((w i)⁻¹ * x i) • (v-w) := rfl
  have inj : Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x eq
    rw [formula] at eq
    have p := congrFun eq i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,smul_eq_mul] at p
    have z : x i = 0 := by
      have e : x i * v i = 0 := by
        field_simp at p
        linear_combination p
      exact (mul_eq_zero.mp e).resolve_right hv
    simpa only [z,mul_zero,zero_smul,add_zero] using eq
  have surj : Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=T.toLinearMap) rfl).mp inj
  exact ⟨⟨inj,surj⟩,by change T w = v; rw [formula,inv_mul_cancel₀ hw,one_smul,add_sub_cancel]⟩

theorem fixed_frame (hx : x ∈ space r) :
    ∃ (v : Vec r) (T : HSpace r → Operator r r), v ≠ 0 ∧ projPt v = x ∧
      ContinuousAt T x ∧ T x = ContinuousLinearMap.id ℂ _ ∧
      ∀ᶠ y in 𝓝 x, y ∈ space r → Bijective (T y) ∧ ∃ w : Vec r, w ≠ 0 ∧
        projPt w = y ∧ T y w = v := by
  obtain ⟨j,hj⟩ := good_column (space_alg r) hx
  let v := col j x
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hj.1
  have iv : v i ≠ 0 := hi
  refine ⟨v,restore i v ∘ col j,hj.1,Morphism.col_project (space_alg r) hx hj.1,
    (restore_cont i iv).comp (col_cont j).continuousAt,restore_id i v,?_⟩
  have c : Continuous (fun y : HSpace r => col j y i) := (continuous_apply i).comp (col_cont j)
  filter_upwards [(c.continuousAt (x:=x)).eventually_ne iv] with y hy h
  have ne : col j y ≠ 0 := fun e => hy (congrFun e i)
  obtain ⟨b,a⟩ := restore_bij i iv hy
  exact ⟨b,_,ne,Morphism.col_project (space_alg r) h ne,a⟩

lemma NoBase_post (nb : NoBase A (rows M)) {T : Operator r r} (inj : Injective T) :
    NoBase A (rows (T.comp M)) := by
  intro z nz hz
  have k := nb z nz hz
  rw [value_rows] at k ⊢
  exact fun eq => k (inj (eq.trans (map_zero T).symm))

lemma changed_projFibre (sa : ProjAlg n A) (nb : NoBase A (rows M)) {T : Operator r r}
    (inj : Injective T) (e : T w = v) (nw : w ≠ 0) (nv : v ≠ 0) :
    projFibre A (T.comp M) (projPt v) = projFibre A M (projPt w) := by
  rw [← (fibre_bij sa (NoBase_post nb inj) nv).image_eq,
    ← (fibre_bij sa nb nw).image_eq,changed_fibre inj e]
end

section
open OMA.S_wp_hodge_conjecture Set Projection Function Filter Labels
open scoped Classical Topology
variable {n r δ : ℕ} {A : Set (HSpace n)} {M : Operator n r}
    {x : HSpace r} {μ : HSpace r → Multiset (HSpace n)}

def WeightSystem (A : Set (HSpace n)) (M : Operator n r) (δ : ℕ)
    (μ : HSpace r → Multiset (HSpace n)) :=
  ∀ x ∈ space r, BranchMass A M δ x (μ x)

lemma weight_system (sa : SmoothProj n r A) (nb : NoBase A (rows M))
    (deg : GeometricDegree A r δ) : ∃ μ, WeightSystem A M δ μ := by
  choose! μ h using fun x hx => (branch_mass sa nb deg (x:=x) hx).exists
  exact ⟨μ,h⟩

lemma fibre_upper {E F : Type} [TopologicalSpace E] [TopologicalSpace F] [T2Space F]
    {X : Set E} {f : E → F} {w : F} (cp : IsCompact X) (c : ContinuousOn f X)
    {P : E → Prop} (near : ∀ z ∈ X, f z = w → ∀ᶠ u in 𝓝 z, P u) :
    ∀ᶠ y in 𝓝 w, ∀ z ∈ X, f z = y → P z := by
  let U := interior {z | P z}
  have closed := ((cp.inter_right isOpen_interior.isClosed_compl).image_of_continuousOn
    (c.mono (show X ∩ Uᶜ ⊆ X from inter_subset_left))).isClosed
  have m : w ∉ f '' (X ∩ Uᶜ) := by
    rintro ⟨z,⟨hz,hu⟩,e⟩
    exact hu (mem_interior_iff_mem_nhds.mpr (near z hz e))
  filter_upwards [closed.isOpen_compl.mem_nhds m] with y hy z hz e
  by_contra h
  exact hy ⟨z,⟨hz,fun a => h (interior_subset a)⟩,e⟩

theorem WeightSystem.regroup (sys : WeightSystem A M δ μ) (sa : SmoothProj n r A)
    (nb : NoBase A (rows M)) (hx : x ∈ space r) {l : HSpace n → HSpace n}
    (flat : ∀ z ∈ projFibre A M x, ∀ᶠ y in 𝓝 z, l y = l z) :
    ∀ᶠ y in 𝓝 x, y ∈ space r → (μ y).map l = (μ x).map l := by
  obtain ⟨v,T,nv,ex,cT,idT,fr⟩ := fixed_frame hx
  have pc : ContinuousAt (fun q : HSpace r × Operator n r =>
      (T q.1).comp q.2) (x,M) := by
    have a : ContinuousAt (fun q : HSpace r × Operator n r => T q.1) (x,M) :=
      cT.comp (x:=(x,M)) continuous_fst.continuousAt
    exact a.clm_comp continuous_snd.continuousAt
  have tend : Tendsto (fun q : HSpace r × Operator n r => (T q.1).comp q.2)
      (𝓝 (x,M)) (𝓝 M) := by
    convert pc.tendsto using 2
    simp [idT]
  have near := tend.eventually ((sys _ hx).labels v nv ex l flat)
  rw [nhds_prod_eq] at near
  have points : ∀ᶠ y in 𝓝 x, ∀ z ∈ projFibre A M y, ∀ᶠ u in 𝓝 z, l u = l z := by
    have a := fibre_upper (w:=x) (VerifiedStokes.W863ProjectiveCompact.smoothProj_compact sa)
      (Projection.continuous sa.1 nb) (P:=fun z => ∀ᶠ u in 𝓝 z, l u = l z) (by
        intro z hz e
        have p := flat z ⟨hz,e⟩
        filter_upwards [p,eventually_eventually_nhds.mpr p] with t u a
        exact a.mono fun _ i => i.trans u.symm)
    exact a.mono fun _ p _ h => p _ h.1 h.2
  filter_upwards [fr,points,near.curry] with y hr fy py hy
  obtain ⟨b,w,nw,ey,e⟩ := hr hy
  have gy := (sys y hy).labels w nw ey l fy
  obtain ⟨N,⟨h,k⟩,nice,_⟩ := near_nice_pair sa nw nw (gy.and py)
  have a := k (nice.post b e)
  have pe : projFibre A ((T y).comp N) x = projFibre A N y := by
    have eq := changed_projFibre sa.1 nice.1 b.1 e nw nv
    rwa [ex,ey] at eq
  change (listing (projFibre A ((T y).comp N) x)).map l = (μ x).map l at a
  rw [pe] at a
  exact (h nice).symm.trans a
end
end R03Layer.Transverse
end

noncomputable section

namespace R03Layer

namespace Weighted
open Set Metric

structure System {D E : Type} [MetricSpace D] [MetricSpace E]
    (A : Set D) (B : Set E) (f : D → E) (δ : ℕ) (μ : E → Multiset D) : Prop where
  card : ∀ x ∈ B, (μ x).card = δ
  lies : ∀ x ∈ B, ∀ z ∈ μ x, z ∈ A ∧ f z = x
  scale : ∀ ε > (0:ℝ), ∃ s > (0:ℝ), ∀ x ∈ B, ∃ a, Anchor μ (B ∩ ball x s) x s ε a
end Weighted

namespace Transverse
open OMA.S_wp_hodge_conjecture Set Projection Function Filter Labels Weighted Metric
open VerifiedStokes.W863ProjectiveCompact
open scoped Classical Topology
variable {n r δ : ℕ} {A : Set (HSpace n)} {M : Operator n r}
    {x : HSpace r} {μ : HSpace r → Multiset (HSpace n)}

theorem WeightSystem.patch (sys : WeightSystem A M δ μ) (sa : SmoothProj n r A)
    (nb : NoBase A (rows M)) (hx : x ∈ space r) (ε : ℝ) (pos : 0 < ε) :
    ∃ t > (0:ℝ), ∃ l, ∃ U ∈ 𝓝 x, Patch μ (space r ∩ U) t ε l := by
  let K := projFibre A M x
  obtain ⟨t,small,l,sep⟩ := separation (show K.Finite from nb.finite sa.1 x) (half_pos pos)
  let P := fun z => l z ∈ K ∧ dist z (l z) < t
  have near : ∀ᶠ y in 𝓝 x, ∀ z ∈ projFibre A M y, P z := by
    have p := fibre_upper (w:=x) (smoothProj_compact sa) (Projection.continuous sa.1 nb)
      (P:=P) (by
        intro z hz e
        have zK : z ∈ K := ⟨hz,e⟩
        filter_upwards [ball_mem_nhds z sep.pos] with w hw
        unfold P
        rw [sep.gives _ zK _ hw]
        exact ⟨zK,hw⟩)
    exact p.mono fun _ g _ h => g _ h.1 h.2
  let U := {y | (∀ z ∈ projFibre A M y, P z) ∧
    (y ∈ space r → (μ y).map l = (μ x).map l)}
  have hU : U ∈ 𝓝 x := near.and (sys.regroup sa nb hx sep.flat)
  have aux : ∀ u ∈ points μ (space r ∩ U), P u := by
    rintro u ⟨y,⟨hy,hu⟩,m⟩
    exact hu.1 u ((sys y hy).lies u m)
  refine ⟨t,sep.pos,l,U,hU,?_,?_,?_⟩
  · exact fun _ h _ k => (h.2.2 h.1).trans (k.2.2 k.1).symm
  · exact fun _ h _ k => sep.rigid (aux _ h).1 (aux _ k).1 (aux _ h).2 (aux _ k).2
  intro u hu w hw e
  have d := dist_triangle u (l u) w
  rw [dist_comm (l u) w] at d
  have a := (aux w hw).2
  rw [← e] at a
  linarith [(aux u hu).2]

theorem WeightSystem.system (sys : WeightSystem A M δ μ) (sa : SmoothProj n r A)
    (nb : NoBase A (rows M)) : System A (space r) (Projection.project (rows M)) δ μ := by
  have cp : IsCompact (space r) :=
    (image_eq sa nb) ▸ (smoothProj_compact sa).image_of_continuousOn
      (Projection.continuous sa.1 nb)
  exact ⟨fun _ hx => (sys _ hx).card,fun _ hx => (sys _ hx).lies,
    fun ε pos => uniform_anchor _ cp μ ε fun _ h => sys.patch sa nb h ε pos⟩

theorem weighted_projection (sa : SmoothProj n r A) (nb : NoBase A (rows M))
    (deg : GeometricDegree A r δ) :
    ∃ μ, System A (space r) (Projection.project (rows M)) δ μ := by
  obtain ⟨μ,h⟩ := weight_system sa nb deg
  exact ⟨μ,h.system sa nb⟩
end Transverse
end R03Layer
end

noncomputable section

namespace R03Layer.Weighted

section
open VerifiedStokes.W863WordSubdivision

section
open Set Function
open scoped Classical BigOperators

section
variable {D E : Type} {j k : ℕ}

def letter (v : Word j D) : Words j D := Finsupp.single v 1

lemma expand_words (c : Words j D) : (∑ v ∈ c.support, c v • letter v) = c := by
  simp only [letter,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact Finsupp.sum_single c

lemma agree_words {T : Type} [AddCommGroup T] [Module ℚ T]
    (P Q : Words j D →ₗ[ℚ] T) {c : Words j D}
    (h : ∀ v ∈ c.support, P (letter v) = Q (letter v)) : P c = Q c := by
  rw [← expand_words c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun v hv => by rw [map_smul,map_smul,h v hv]

lemma extend_words {T : Type} [AddCommGroup T] [Module ℚ T] {U : Submodule ℚ T}
    (P : Words j D →ₗ[ℚ] T) {c : Words j D}
    (h : ∀ v ∈ c.support, P (letter v) ∈ U) : P c ∈ U := by
  rw [← expand_words c,map_sum]
  exact Submodule.sum_mem _ fun v hv => by rw [map_smul]; exact Submodule.smul_mem _ _ (h v hv)

lemma boundary_letter (v : Word (j+1) D) :
    boundary j (letter v) = ∑ i, (-1:ℤ)^i.val • letter (drop v i) :=
  boundary_single v 1

lemma map_letter (f : D → E) (v : Word j D) :
    mapVertices f j (letter v) = letter (f ∘ v) := mapVertices_single _ _ _
variable [MetricSpace D] {U V : Set D} {s t : ℝ}

def Short (U : Set D) (s : ℝ) (v : Word j D) : Prop :=
  (∀ i, v i ∈ U) ∧ ∀ i k, dist (v i) (v k) < s

def chunks (U : Set D) (s : ℝ) (j : ℕ) : Submodule ℚ (Words j D) :=
  Finsupp.supported ℚ ℚ {v | Short U s v}

lemma short_mem {c : Words j D} : c ∈ chunks U s j ↔ ∀ v ∈ c.support, Short U s v := by
  rw [chunks,Finsupp.mem_supported]
  exact ⟨fun h _ hv => h hv,fun h _ => h _⟩

lemma letter_mem {v : Word j D} (h : Short U s v) : letter v ∈ chunks U s j :=
  Finsupp.single_mem_supported ℚ 1 h

lemma Short.mono {v : Word j D} (h : Short U s v) (sub : U ⊆ V) (le : s ≤ t) :
    Short V t v :=
  ⟨fun i => sub (h.1 i),fun i a => (h.2 i a).trans_le le⟩

lemma chunks_mono (sub : U ⊆ V) (le : s ≤ t) : chunks U s j ≤ chunks V t j :=
  fun _ h => short_mem.mpr fun _ hv => (short_mem.mp h _ hv).mono sub le

lemma Short.under {v : Word j D} (h : Short U s v) (u : Fin (k+1) → Fin (j+1)) :
    Short U s (v ∘ u) := ⟨fun _ => h.1 _,fun _ _ => h.2 _ _⟩

lemma Short.face {v : Word (j+1) D} (h : Short U s v) (i) : Short U s (drop v i) :=
  h.under i.succAbove

lemma Short.ranges {v : Word j D} (h : Short U s v) : range v ⊆ U := by
  rintro _ ⟨i,rfl⟩
  exact h.1 i

lemma Short.pre {v : Word j D} {x : D} (h : Short U s v) (hx : x ∈ U)
    (p : 0 < s) (close : ∀ i, dist x (v i) < s) : Short U s (prepend x v) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => simpa [prepend] using h.1 i
  intro i k
  cases i using Fin.cases <;> cases k using Fin.cases <;> simp only [prepend,Fin.cons_zero,Fin.cons_succ]
  · simpa using p
  · exact close _
  · rw [dist_comm]; exact close _
  · exact h.2 _ _

lemma boundary_mem {c : Words (j+1) D} (h : c ∈ chunks U s (j+1)) :
    boundary j c ∈ chunks U s j := by
  apply extend_words
  intro v hv
  rw [boundary_letter]
  exact Submodule.sum_mem _ fun i _ =>
    (chunks U s j).toAddSubgroup.zsmul_mem (letter_mem ((short_mem.mp h _ hv).face i)) _

lemma boundary_range {v : Word (j+1) D} (h : Short U s v) :
    boundary j (letter v) ∈ chunks (range v) s j :=
  boundary_mem (letter_mem (show Short (range v) s v from ⟨fun _ => mem_range_self _,h.2⟩))
end

section
variable {D E : Type} {j : ℕ} {s ε : ℝ} {a : D → D}

def grouped (a : D → D) (j : ℕ) : Words j D →ₗ[ℚ] Words (j+1) D :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Word j D => prepend (a (v 0)) v)

lemma grouped_letter (a : D → D) (v : Word j D) :
    grouped a j (letter v) = cone (a (v 0)) j (letter v) := by
  rw [grouped,letter,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,cone_single]

lemma grouped_zero (a : D → D) (c : Words 0 D) :
    boundary 0 (grouped a 0 c) = c - mapVertices a 0 c := by
  refine agree_words ((boundary 0).comp (grouped a 0)) (LinearMap.id - mapVertices a 0) ?_
  intro v _
  change boundary 0 (grouped a 0 (letter v)) = letter v - mapVertices a 0 (letter v)
  rw [grouped_letter,boundary_cone_zero,map_letter]
  have eq : (fun _ : Fin 1 => a (v 0)) = a ∘ v := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  rw [eq,letter,augmentation_single]
  rfl

lemma grouped_projection (f : D → E) (x : E) (c : Words j D)
    (h : ∀ v ∈ c.support, f (a (v 0)) = x) :
    mapVertices f (j+1) (grouped a j c) = cone x j (mapVertices f j c) := by
  refine agree_words ((mapVertices f (j+1)).comp (grouped a j))
    ((cone x j).comp (mapVertices f j)) ?_
  intro v hv
  simp only [LinearMap.comp_apply,grouped_letter,map_cone,h v hv]

lemma grouped_succ {c : Words (j+1) D} (h : ∀ v ∈ c.support, ∀ i, a (v i) = a (v 0)) :
    boundary (j+1) (grouped a (j+1) c) = c - grouped a j (boundary j c) := by
  refine agree_words ((boundary (j+1)).comp (grouped a (j+1)))
    (LinearMap.id - (grouped a j).comp (boundary j)) ?_
  intro v hv
  change boundary (j+1) (grouped a _ (letter v)) =
    letter v - grouped a j (boundary j (letter v))
  rw [grouped_letter,boundary_cone,boundary_letter,map_sum,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,grouped_letter,
    show a (drop v i 0) = a (v 0) from h v hv _]
variable [MetricSpace D] [MetricSpace E] {μ : E → Multiset D}
    {U V : Set E} {x : E}
omit [MetricSpace E] in

lemma Anchor.constant (h : Anchor μ V x s ε a)
    {v : Word j D} (w : Short (points μ V) s v) (i) : a (v i) = a (v 0) :=
  h.rigid _ (w.1 i) _ (w.1 0) (w.2 i 0)
omit [MetricSpace E] in

lemma Anchor.grouped_mem (h : Anchor μ V x s ε a) (sub : U ⊆ V) (hx : x ∈ U)
    (le : s ≤ ε) (pos : 0 < ε) {c : Words j D} (hc : c ∈ chunks (points μ U) s j) :
    grouped a j c ∈ chunks (points μ U) ε (j+1) := by
  apply extend_words
  intro v hv
  have w := short_mem.mp hc v hv
  have b := w.mono (points_mono μ sub) le_rfl
  rw [grouped_letter,letter,cone_single]
  apply letter_mem
  apply (w.mono (Subset.refl _) le).pre ⟨x,hx,h.fixes _ (b.1 _)⟩ pos
  intro i
  rw [← h.constant b i]
  exact h.small _ (b.1 i)
end
end

section
open Set Function Metric
open scoped Classical BigOperators

section
variable {D E : Type} {j δ : ℕ} {s ε : ℝ}

def beads (m : Multiset D) : Words 0 D :=
  (m.map (fun z => letter (fun _ : Fin 1 => z))).sum

lemma beads_cons (z : D) (m : Multiset D) :
    beads (z ::ₘ m) = letter (fun _ => z) + beads m := by simp [beads]

lemma map_beads (f : D → E) (m : Multiset D) :
    mapVertices f 0 (beads m) = beads (m.map f) := by
  induction m using Multiset.induction_on with
  | empty => simp [beads]
  | cons z m ih =>
    rw [beads_cons,Multiset.map_cons,beads_cons,map_add,map_letter,ih]
    rfl

lemma map_beads_constant {f : D → E} (x : E) {m : Multiset D}
    (h : ∀ z ∈ m, f z = x) :
    mapVertices f 0 (beads m) = (m.card:ℚ) • letter (fun _ => x) := by
  induction m using Multiset.induction_on with
  | empty => simp [beads]
  | cons z m ih =>
    rw [beads_cons,map_add,map_letter,ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)),
      show f ∘ (fun _ : Fin 1 => z) = (fun _ => x) from funext
        (fun _ => h z (Multiset.mem_cons_self _ _)),Multiset.card_cons,
      Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm]

def tip {E : Type} : Centers E := fun _ v => v 0

def firstLift (μ : E → Multiset D) : Words 0 E →ₗ[ℚ] Words 0 D :=
  Finsupp.linearCombination ℚ fun v => beads (μ (v 0))

lemma first_letter (μ : E → Multiset D) (v : Word 0 E) :
    firstLift μ (letter v) = beads (μ (v 0)) := by
  rw [firstLift,letter,Finsupp.linearCombination_single,one_smul]
variable [MetricSpace D] [MetricSpace E] {A : Set D} {B : Set E} {f : D → E}
    {μ : E → Multiset D}

lemma beads_mem {U : Set D} {m : Multiset D} (p : 0 < ε) (h : ∀ z ∈ m, z ∈ U) :
    beads m ∈ chunks U ε 0 := by
  induction m using Multiset.induction_on with
  | empty => simp [beads]
  | cons z m ih =>
    rw [beads_cons]
    exact Submodule.add_mem _ (letter_mem ⟨fun _ => h _ (Multiset.mem_cons_self _ _),
      fun _ _ => (dist_self z).trans_lt p⟩)
      (ih fun _ h' => h _ (Multiset.mem_cons_of_mem h'))

def cycleRule (μ : E → Multiset D) (B : Set E) (s : ℝ) :
    (j : ℕ) → (Words j E →ₗ[ℚ] Words j D) → Prop
  | 0, L => L = firstLift μ
  | j+1, L => ∀ c ∈ chunks B s (j+1), boundary j c = 0 → boundary j (L c) = 0

structure Stage (μ : E → Multiset D) (B : Set E) (f : D → E) (δ j : ℕ) (s ε : ℝ)
    (L : Words j E →ₗ[ℚ] Words j D) : Prop where
  carries : ∀ v : Word j E, Short B s v →
    L (letter v) ∈ chunks (points μ (range v)) ε j
  down : ∀ v : Word j E, Short B s v →
    mapVertices f j (L (letter v)) = (δ:ℚ) • subdivide tip j (letter v)
  cycles : cycleRule μ B s j L

theorem System.start (sys : System A B f δ μ) (s : ℝ) (p : 0 < ε) :
    Stage μ B f δ 0 s ε (firstLift μ) := by
  refine ⟨?_,?_,rfl⟩
  · intro v _
    rw [first_letter]
    exact beads_mem p fun _ h => ⟨v 0,mem_range_self _,h⟩
  intro v h
  have e : (fun _ : Fin 1 => v 0) = v := funext fun i => by rw [Fin.eq_zero i]
  rw [first_letter,map_beads_constant (v 0) (fun _ hz => (sys.lies _ (h.1 0) _ hz).2),
    sys.card _ (h.1 0),e,subdivide_zero]

theorem first_balance {x : E} {V : Set E} {a : D → D} (h : Anchor μ V x s ε a)
    (v : Word 1 E) (sub : range v ⊆ V) :
    mapVertices a 0 (firstLift μ (boundary 0 (letter v))) = 0 := by
  have t (i : Fin 2) : mapVertices a 0 (firstLift μ (letter (drop v i))) = beads ((μ x).map a) := by
    rw [first_letter,map_beads,h.same (drop v i 0) (sub ⟨i.succAbove 0,rfl⟩)]
  rw [boundary_letter,Fin.sum_univ_two,map_add,map_zsmul,map_zsmul,map_add,map_zsmul,
    map_zsmul,t,t]
  norm_num
end

section
variable {D E : Type} [MetricSpace D] [MetricSpace E] {j δ : ℕ} {s t ε η : ℝ}
    {A : Set D} {B V U : Set E} {f : D → E} {μ : E → Multiset D}
    {L : Words j E →ₗ[ℚ] Words j D}

section

lemma Stage.shrink (h : Stage μ B f δ j s ε L) (lt : t ≤ s) (le : ε ≤ η) :
    Stage μ B f δ j t η L := by
  refine ⟨fun v hv => chunks_mono (Subset.refl _) le
    (h.carries _ (hv.mono (Subset.refl _) lt)),
    fun v hv => h.down _ (hv.mono (Subset.refl _) lt),?_⟩
  cases j with
  | zero => exact h.cycles
  | succ j => exact fun c hc => h.cycles c (chunks_mono (Subset.refl _) lt hc)

lemma Stage.range_mem (h : Stage μ B f δ j s ε L) (sub : U ⊆ B)
    {c : Words j E} (hc : c ∈ chunks U s j) : L c ∈ chunks (points μ U) ε j := by
  apply extend_words
  intro v hv
  have w := short_mem.mp hc v hv
  exact chunks_mono (points_mono μ w.ranges) le_rfl
    (h.carries v (w.mono sub le_rfl))

lemma Stage.down_map (h : Stage μ B f δ j s ε L) {c : Words j E}
    (hc : c ∈ chunks B s j) :
    mapVertices f j (L c) = (δ:ℚ) • subdivide tip j c := by
  refine agree_words ((mapVertices f j).comp L) ((δ:ℚ) • subdivide tip j) ?_
  exact fun _ hv => h.down _ (short_mem.mp hc _ hv)

lemma Stage.fill (h : Stage μ B f δ j s t L) {v : Word (j+1) E} (hv : Short B s v)
    {a : D → D} (ha : Anchor μ V (v 0) t ε a) (sub : range v ⊆ V) :
    boundary j (grouped a j (L (boundary j (letter v)))) = L (boundary j (letter v)) := by
  cases j with
  | zero =>
    have e : L = firstLift μ := h.cycles
    rw [grouped_zero,e,first_balance ha _ sub,sub_zero]
  | succ j =>
    have closed : boundary j (L (boundary (j+1) (letter v))) = 0 :=
      h.cycles _ (boundary_mem (letter_mem hv)) (boundary_boundary _ _)
    have im := h.range_mem hv.ranges (boundary_range hv)
    rw [grouped_succ,closed,map_zero,sub_zero]
    exact fun _ hw => ha.constant ((short_mem.mp im _ hw).mono (points_mono μ sub) le_rfl)

def liftNext (L : Words j E →ₗ[ℚ] Words j D) (g : E → D → D) :
    Words (j+1) E →ₗ[ℚ] Words (j+1) D :=
  Finsupp.linearCombination ℚ fun v =>
    grouped (g (v 0)) j (L (boundary j (letter v)))

lemma next_letter (g : E → D → D) (v : Word (j+1) E) :
    liftNext L g (letter v) = grouped (g (v 0)) j (L (boundary j (letter v))) := by
  unfold liftNext
  rw [letter,Finsupp.linearCombination_single,one_smul]
  rfl

lemma Short.band {v : Word j E} (h : Short B s v) (le : s ≤ t) :
    range v ⊆ B ∩ ball (v 0) t := by
  rintro _ ⟨i,rfl⟩
  exact ⟨h.1 i,(h.2 i 0).trans_le le⟩

theorem Stage.next (h : Stage μ B f δ j s t L) (sys : System A B f δ μ)
    (le : s ≤ t) (lt : t ≤ ε) (pos : 0 < ε) (g : E → D → D)
    (hg : ∀ x ∈ B, Anchor μ (B ∩ ball x t) x t ε (g x)) :
    Stage μ B f δ (j+1) s ε (liftNext L g) ∧
    ∀ c ∈ chunks B s (j+1), boundary j (liftNext L g c) = L (boundary j c) := by
  have eq : ∀ c ∈ chunks B s (j+1), boundary j (liftNext L g c) = L (boundary j c) := by
    intro c hc
    refine agree_words ((boundary j).comp (liftNext L g)) (L.comp (boundary j)) ?_
    intro v hv
    have w := short_mem.mp hc _ hv
    rw [LinearMap.comp_apply,next_letter,h.fill w (hg _ (w.1 0)) (w.band le)]
    rfl
  refine ⟨⟨?_,?_,?_⟩,eq⟩
  · intro v hv
    rw [next_letter]
    exact (hg _ (hv.1 0)).grouped_mem (hv.band le) (mem_range_self _) lt pos
      (h.range_mem hv.ranges (boundary_range hv))
  · intro v hv
    have im := h.range_mem hv.ranges (boundary_range hv)
    have via : ∀ w ∈ (L (boundary j (letter v))).support, f (g (v 0) (w 0)) = v 0 := by
      intro w hw
      have b := (short_mem.mp im _ hw).mono (points_mono μ (hv.band le)) le_rfl
      exact (sys.lies _ (hv.1 0) _ ((hg _ (hv.1 0)).fixes _ (b.1 0))).2
    rw [next_letter,grouped_projection _ _ _ via,h.down_map (boundary_mem (letter_mem hv)),map_smul]
    exact congrArg (fun x => (δ:ℚ) • x) (subdivide_single_succ tip v).symm
  intro c hc z
  rw [eq c hc,z,map_zero]
end

section

lemma Anchor.shrink {a : D → D} {x : E} (h : Anchor μ V x s ε a) (sub : U ⊆ V)
    (le : t ≤ s) : Anchor μ U x t ε a :=
  ⟨fun _ hu => h.fixes _ (points_mono _ sub hu),
    fun _ hu => h.small _ (points_mono _ sub hu),
    fun _ hu _ hv e => h.rigid _ (points_mono _ sub hu) _ (points_mono _ sub hv)
      (e.trans_le le),fun _ hy => h.same _ (sub hy)⟩

def Adjacent (μ : E → Multiset D) (B : Set E) (f : D → E) (δ j : ℕ) (ε : ℝ) : Prop :=
  ∃ s > (0:ℝ), ∃ (L : Words j E →ₗ[ℚ] Words j D) (R : Words (j+1) E →ₗ[ℚ] Words (j+1) D),
    Stage μ B f δ j s ε L ∧ Stage μ B f δ (j+1) s ε R ∧
    ∀ c ∈ chunks B s (j+1), boundary j (R c) = L (boundary j c)

theorem System.step (sys : System A B f δ μ) (p : 0 < ε)
    (prior : ∀ t > (0:ℝ), ∃ s > (0:ℝ), ∃ L, Stage μ B f δ j s t L) :
    Adjacent μ B f δ j ε := by
  obtain ⟨u,pu,k⟩ := sys.scale ε p
  let : Nonempty (D → D) := ⟨id⟩
  choose! g hg using k
  let t := min u ε
  have pt : 0 < t := lt_min pu p
  obtain ⟨s,ps,L,h⟩ := prior t pt
  have a : ∀ x ∈ B, Anchor μ (B ∩ ball x t) x t ε (g x) := by
    intro x hx
    exact (hg x hx).shrink (inter_subset_inter_right B
      (ball_subset_ball (min_le_left u ε))) (min_le_left _ _)
  have old := h.shrink (min_le_left s t) le_rfl
  refine ⟨min s t,lt_min ps pt,L,liftNext L g,old.shrink le_rfl (min_le_right _ _),?_⟩
  exact old.next sys (min_le_right _ _) (min_le_right _ _) p g a

theorem System.adjacent (sys : System A B f δ μ) (j : ℕ) (ε : ℝ) (p : 0 < ε) :
    Adjacent μ B f δ j ε := by
  induction j generalizing ε with
  | zero =>
    apply sys.step p
    exact fun _ t => ⟨1,one_pos,_,sys.start _ t⟩
  | succ j ih =>
    apply sys.step p
    intro t ht
    obtain ⟨s,ps,_,R,_,r,_⟩ := ih t ht
    exact ⟨s,ps,R,r⟩

lemma System.above (sys : System A B f δ μ) (sub : U ⊆ B) :
    points μ U ⊆ A ∩ f ⁻¹' U := by
  rintro z ⟨y,hy,m⟩
  obtain ⟨hz,e⟩ := sys.lies _ (sub hy) _ m
  exact ⟨hz,show f z ∈ U from e.symm ▸ hy⟩
end
end
end
end

section
open VerifiedStokes.W863WordSubdivision VerifiedStokes.W863WordHomotopy Set
open scoped Classical BigOperators
variable {D E : Type} {j k δ : ℕ}

def Closed : (j : ℕ) → Words j D → Prop
  | 0, _ => True
  | j+1, c => boundary j c = 0

lemma Closed.image (f : D → E) {c : Words j D} (h : Closed j c) :
    Closed j (mapVertices f j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at h
    change boundary j _ = 0
    rw [← map_boundary,h,map_zero]

lemma Closed.correction {c : Words j D} (h : Closed j c) :
    boundary j (homotopy tip j c) = c - subdivide tip j c := by
  cases j with
  | zero => exact boundary_homotopy_zero _ _
  | succ j =>
    change boundary j c = 0 at h
    rw [boundary_homotopy_succ,h,map_zero,sub_zero]
variable [MetricSpace E] {U : Set E} {s ε : ℝ}

lemma Short.map_any {v : Word j E} (hv : Short U s v) (c : Words k (Fin (j+1))) :
    mapVertices v k c ∈ chunks U s k := by
  apply extend_words
  intro w _
  rw [map_letter]
  exact letter_mem (hv.under w)

lemma tip_homotopy_mem {c : Words j E} (h : c ∈ chunks U s j) :
    homotopy tip j c ∈ chunks U s (j+1) := by
  apply extend_words
  intro v hv
  have a := (short_mem.mp h v hv).map_any
    (homotopy tip j (letter (id : Word j (Fin (j+1)))))
  rw [map_homotopy v tip tip (fun _ _ => rfl),map_letter] at a
  exact a
variable [MetricSpace D] {B : Set E} {μ : E → Multiset D} {f : D → E}
    {L : Words j E →ₗ[ℚ] Words j D}

theorem Stage.closed (h : Stage μ B f δ j s ε L) {c : Words j E}
    (hc : c ∈ chunks B s j) (z : Closed j c) : Closed j (L c) := by
  cases j with
  | zero => trivial
  | succ j => exact h.cycles c hc z
end
end R03Layer.Weighted
end

noncomputable section

namespace R03Layer.Prism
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

theorem graph_prism (f g : C(E,F)) (H : ℝ × E → F)
    (cont : ∀ t, ∀ x ∈ X, ContinuousAt H (t,x))
    (start : ∀ x ∈ X, H (0,x) = f x) (stop : ∀ x ∈ X, H (1,x) = g x)
    (sendY : ∀ t, ∀ x ∈ X, H (t,x) ∈ Y)
    {c : Chain j E} (hc : ChainIn X c) (zc : IsCycle c) :
    ∃ b : Chain (j+1) F, ChainIn Y b ∧ boundary j b = act j f c - act j g c := by
  let h : C(E,E × F) := ⟨fun x => (x,f x),continuous_id.prodMk f.continuous⟩
  let π : C(E × F,F) := ⟨Prod.snd, continuous_snd⟩
  let K : Motion (E × F) := {
    domain := h '' X
    move := fun p => (p.2.1,H (p.1,p.2.1))
    continuous := by
      rintro t _ ⟨x,hx,rfl⟩
      exact continuous_snd.fst.continuousAt.prodMk
        ((cont t _ hx).comp (f:=fun p : ℝ × E × F => (p.1,p.2.1))
          (x:=(t,h x)) (continuous_fst.prodMk continuous_snd.fst).continuousAt)
    start := by
      rintro _ ⟨x,hx,rfl⟩
      exact Prod.ext rfl (start x hx) }
  have into : ChainIn K.domain (act j h c) := act_in (mapsTo_image h X) hc
  have mov (t) (z) (hz : z ∈ K.domain) : K.move (t,z) ∈ π ⁻¹' Y := by
    obtain ⟨x,hx,rfl⟩ := hz
    exact sendY t x hx
  have end_eq : act j π (send K j (act j h c)) = act j g c := by
    refine act_eq ((act j π).comp ((send K j).comp (act j h))) (act j g) ?_ hc
    intro s hs
    have im (x) : (h.comp s) x ∈ K.domain := ⟨_,hs x,rfl⟩
    simp only [LinearMap.comp_apply,act_point,send_point K im]
    exact congrArg point (ContinuousMap.ext fun x => stop _ (hs x))
  refine ⟨act (j+1) π (-prism K j (act j h c)),act_in (mapsTo_preimage π Y)
    (prism_inside K into mov),?_⟩
  rw [act_boundary,map_neg,boundary_prism K into (act_cycle _ zc),neg_sub,map_sub,
    end_eq,act_comp h π f (fun _ _ => rfl) hc]
end R03Layer.Prism
end

noncomputable section

namespace R03Layer.Weighted

section
open OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863VertexRounding VerifiedStokes.W863RipsRealization
open VerifiedStokes.W863WordSubdivision hiding boundary
open VerifiedStokes.W863SmallRepresentatives
open Set Function Prism
open scoped Classical BigOperators ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    {U : Set E} {s : ℝ}

abbrev wb {D : Type} (j : ℕ) : Words (j+1) D →ₗ[ℚ] Words j D :=
  VerifiedStokes.W863WordSubdivision.boundary j
omit [NormedSpace ℝ E] in

lemma boundary_int (v : Simplex (j+1) E) :
    boundary j (point v) = ∑ i, (-1:ℤ)^i.val • point (simplexFace v i) := by
  rw [boundary_point]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.cast_smul_eq_zsmul ℚ,Int.cast_pow,Int.cast_neg,Int.cast_one]

def vertices (j : ℕ) : Chain j E →ₗ[ℚ] Words j E :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => labels id s)

def draw (j : ℕ) : Words j E →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Word j E => affineSimplex v)
omit [NormedSpace ℝ E] in

lemma vertices_point (v : Simplex j E) : vertices j (point v) = letter (labels id v) :=
  Finsupp.mapDomain_single

lemma draw_letter (v : Word j E) : draw j (letter v) = point (affineSimplex v) :=
  Finsupp.mapDomain_single
omit [NormedSpace ℝ E] in

lemma vertices_boundary (c : Chain (j+1) E) :
    wb j (vertices (j+1) c) = vertices j (boundary j c) := by
  refine act_eq ((wb j).comp (vertices (j+1))) ((vertices j).comp (boundary j))
    ?_ (show ChainIn univ c from fun _ _ _ => mem_univ _)
  intro v _
  simp only [LinearMap.comp_apply,vertices_point,wb,boundary_letter,boundary_int,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show labels id (simplexFace v i) = drop (labels id v) i from labels_map id i.succAbove v]

lemma draw_boundary (c : Words (j+1) E) :
    boundary j (draw (j+1) c) = draw j (wb j c) := by
  refine agree_words ((boundary j).comp (draw (j+1))) ((draw j).comp (wb j)) ?_
  intro v _
  simp only [LinearMap.comp_apply,draw_letter,boundary_int,wb,boundary_letter,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show simplexFace (affineSimplex v) i = affineSimplex (drop v i) from affine_map v i.succAbove]
omit [NormedSpace ℝ E] in

lemma vertices_cycle {c : Chain j E} (zc : IsCycle c) : Closed j (vertices j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at zc
    change wb j _ = 0
    rw [vertices_boundary,zc,map_zero]

lemma draw_cycle {c : Words j E} (zc : Closed j c) : IsCycle (draw j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change wb j c = 0 at zc
    change boundary j _ = 0
    rw [draw_boundary,zc,map_zero]
omit [NormedSpace ℝ E] in

lemma vertices_small {c : Chain j E} (hc : ChainIn U c)
    (h : ∀ v ∈ c.support, ∀ x y, dist (v x) (v y) < s) :
    vertices j c ∈ chunks U s j := by
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro v hv
  rw [map_smul,vertices_point]
  exact Submodule.smul_mem _ _ (letter_mem
    ⟨fun _ => hc _ (Finsupp.mem_support_iff.mp hv) _,fun _ _ => h _ hv _ _⟩)

lemma draw_close {v : Word j E} (h : Short U s v) (t : BarySimplex j) (i) :
    dist (affineSimplex v t) (v i) < s :=
  dist_barycenter_lt v t _ (fun k _ => h.2 k i)

lemma round_eq (R : C(E,E)) (c : Chain j E) :
    act j R (draw j (vertices j c)) = rounded id id R j c := by
  refine act_eq ((act j R).comp ((draw j).comp (vertices j))) (rounded id id R j) ?_
    (show ChainIn univ c from fun _ _ _ => mem_univ _)
  intro v _
  simp only [LinearMap.comp_apply,vertices_point,draw_letter,act_point]
  exact (rounded_single id id R v 1).symm
end

section
open OMA.S_wp_hodge_conjecture Prism Set
open scoped Classical
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {Y : Set F} {j n k : ℕ} {a b c : Chain j E}

def Fills (X : Set E) (c : Chain j E) := ∃ b, ChainIn X b ∧ boundary j b = c

lemma Fills.zero (X : Set E) (j : ℕ) : Fills X (0 : Chain j E) :=
  ⟨0,allowed_iff.mp (Submodule.zero_mem _),map_zero _⟩

lemma Fills.add (ha : Fills X a) (hb : Fills X b) : Fills X (a+b) := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  exact ⟨u+v,allowed_iff.mp (Submodule.add_mem _ (allowed_iff.mpr hu) (allowed_iff.mpr hv)),
    map_add _ _ _⟩

lemma Fills.neg (ha : Fills X a) : Fills X (-a) := by
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨-u,allowed_iff.mp (Submodule.neg_mem _ (allowed_iff.mpr hu)),map_neg _ _⟩

lemma Fills.scale (ha : Fills X a) (t : ℚ) : Fills X (t • a) := by
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨t • u,allowed_iff.mp (Submodule.smul_mem _ _ (allowed_iff.mpr hu)),map_smul _ _ _⟩

lemma Fills.act {f : C(E,F)} (ha : Fills X a) (map : MapsTo f X Y) :
    Fills Y (Prism.act j f a) := by
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨_,act_in map hu,act_boundary f _⟩

lemma Fills.symm (ha : Fills X (a-b)) : Fills X (b-a) := by
  simpa only [neg_sub] using ha.neg

lemma Fills.trans (ha : Fills X (a-b)) (hb : Fills X (b-c)) : Fills X (a-c) := by
  rw [show a-c = (a-b) + (b-c) by abel]
  exact ha.add hb

lemma Fills.of_diff (ha : Fills X (a-b)) (hb : Fills X b) : Fills X a := by
  simpa only [sub_add_cancel] using ha.add hb

lemma fills_iff_bound {X : Set (HSpace n)} {v : Chain (2*k) (HSpace n)} :
    Fills X v ↔ v ∈ Transfer.bound X k := by
  obtain ⟨D,d⟩ := boundary_space n (2*k) X
  have sub : Transfer.bound X k ≤ D := Submodule.span_le.mpr (fun _ h => (d _).mpr h)
  exact ⟨fun h => Submodule.subset_span h,fun h => (d _).mp (sub h)⟩
end
end R03Layer.Weighted
end

noncomputable section

namespace R03Layer.MV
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

lemma plus (h : ChainIn X a) (g : ChainIn X b) : ChainIn X (a+b) :=
  allowed_iff.mp (Submodule.add_mem _ (allowed_iff.mpr h) (allowed_iff.mpr g))

lemma minus (h : ChainIn X a) (g : ChainIn X b) : ChainIn X (a-b) :=
  allowed_iff.mp (Submodule.sub_mem _ (allowed_iff.mpr h) (allowed_iff.mpr g))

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

lemma split (h : ∀ s ∈ a.support, (∀ t, s t ∈ U) ∨ (∀ t, s t ∈ V)) :
    ∃ c d, ChainIn U c ∧ ChainIn V d ∧ a = c+d := by
  have h' : a ∈ allowed j U ⊔ allowed j V := by
    unfold allowed
    rw [← Finsupp.supported_union, Finsupp.mem_supported]
    exact fun _ hs => h _ hs
  obtain ⟨c,hc,d,hd,e⟩ := Submodule.mem_sup.mp h'
  exact ⟨c,d,allowed_iff.mp hc,allowed_iff.mp hd,e.symm⟩

lemma eventually_split (ha : ChainIn Z a) (hu : IsOpen U) (hv : IsOpen V)
    (cov : Z ⊆ U ∪ V) :
    ∃ m : ℕ, ∀ q ≥ m, ∃ c d, ChainIn (Z ∩ U) c ∧ ChainIn (Z ∩ V) d ∧
      ((subdivision j)^[q]) a = c+d := by
  let O : Bool → Set E := fun b => if b then U else V
  have opened : ∀ i, IsOpen (O i) := by rintro (_|_); exact hv; exact hu
  have cover : ∀ s ∈ a.support, ∀ t, ∃ i, s t ∈ O i := by
    intro s hs t
    rcases cov (ha s (Finsupp.mem_support_iff.mp hs) t) with u|v
    · exact ⟨true,u⟩
    exact ⟨false,v⟩
  obtain ⟨m,h⟩ := eventually_subordinate a O opened cover
  refine ⟨m,fun q mq => split ?_⟩
  intro s hs
  have inz := iterate_inside q a ha s (Finsupp.mem_support_iff.mp hs)
  obtain ⟨i,hi⟩ := (mem_small O _).mp (h q mq) s hs
  cases i with
  | false => exact Or.inr fun t => ⟨inz t,hi t⟩
  | true => exact Or.inl fun t => ⟨inz t,hi t⟩
end

section
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Z U V : Set E}

lemma sub_boundary (q : ℕ) (c : Chain (j+1) E) :
    boundary j (((subdivision (j+1))^[q]) c) =
      ((subdivision j)^[q]) (boundary j c) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply',boundary_subdivision,ih,Function.iterate_succ_apply']
end
end R03Layer.MV
end

noncomputable section

namespace R03Layer.PD
open OMA.S_wp_hodge_conjecture Set Function Prism Weighted MV
open VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators Topology

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

section

def Border (U : Set E) {j : ℕ} (c : Chain j E) : Prop :=
  match j, c with
  | 0, _ => True
  | j+1, a => ChainIn U (boundary j a)

structure Rel (X U : Set E) (c : Chain j E) : Prop where
  inside : ChainIn X c
  edge : Border U c

def Bounds (X U : Set E) (c : Chain j E) : Prop :=
  ∃ d, ChainIn X d ∧ ChainIn U (c - boundary j d)

def Vanishes (j : ℕ) (X U : Set E) : Prop :=
  ∀ c : Chain j E, Rel X U c → Bounds X U c

def Elementary (m : ℕ) (X U : Set E) : Prop :=
  (∀ j, j ≠ m → Vanishes j X U) ∧
  ∃ a : Chain m E, Rel X U a ∧ ¬ Bounds X U a ∧
    ∀ b : Chain m E, Rel X U b → ∃ r : ℚ, Bounds X U (b - r • a)

lemma scale (r : ℚ) (h : ChainIn X c) : ChainIn X (r • c) :=
  allowed_iff.mp (Submodule.smul_mem _ r (allowed_iff.mpr h))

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

lemma zero_border (h : IsCycle c) : Border U c := by
  cases j with
  | zero => trivial
  | succ j =>
    change ChainIn U (boundary j c)
    change boundary j c = 0 at h
    rw [h]; exact nil _ _

lemma supported (h : ChainIn U c) : Border U c := by
  cases j with
  | zero => trivial
  | succ j => exact MV.edge h

lemma Border.enlarge (h : Border U c) (e : U ⊆ V) : Border V c := by
  cases j with
  | zero => trivial
  | succ j => exact MV.enlarge (show ChainIn U (boundary j c) from h) e

lemma Border.sub (h : Border U a) (g : Border U b) : Border U (a-b) := by
  cases j with
  | zero => trivial
  | succ j =>
    change ChainIn U (boundary j (a-b))
    rw [map_sub]
    exact minus h g

lemma Border.scale (r : ℚ) (h : Border U a) : Border U (r • a) := by
  cases j with
  | zero => trivial
  | succ j =>
    change ChainIn U (boundary j (r • a))
    rw [map_smul]
    exact PD.scale _ h

lemma Rel.enlarge (h : Rel X U c) (e : X ⊆ Y) (f : U ⊆ V) : Rel Y V c :=
  ⟨MV.enlarge h.inside e,h.edge.enlarge f⟩

lemma Rel.sub (h : Rel X U a) (g : Rel X U b) : Rel X U (a-b) :=
  ⟨minus h.inside g.inside,h.edge.sub g.edge⟩

lemma Rel.scale (r : ℚ) (h : Rel X U a) : Rel X U (r • a) :=
  ⟨PD.scale r h.inside,h.edge.scale r⟩

lemma Rel.iff_empty : Rel X ∅ c ↔ ChainIn X c ∧ IsCycle c := by
  constructor
  · intro z
    refine ⟨z.inside,?_⟩
    cases j with
    | zero => trivial
    | succ j => exact inside_empty.mp (show ChainIn ∅ (boundary j c) from z.edge)
  · exact fun h => ⟨h.1,zero_border h.2⟩

lemma Rel.at_univ (h : Border U a) : Rel univ U a := ⟨every _,h⟩
end

section

namespace Bounds

lemma mono (h : Bounds X U c) (e : X ⊆ Y) (f : U ⊆ V) : Bounds Y V c := by
  obtain ⟨d,i,z⟩ := h
  exact ⟨_,enlarge i e,enlarge z f⟩

lemma of_chain (h : ChainIn U c) : Bounds X U c :=
  ⟨0,nil _ _,by simpa using h⟩

lemma of_fills (h : Fills X c) : Bounds X U c := by
  obtain ⟨d,i,rfl⟩ := h
  exact ⟨d,i,by rw [sub_self]; exact nil _ _⟩

lemma iff_empty : Bounds X ∅ c ↔ Fills X c := by
  refine ⟨?_,of_fills⟩
  rintro ⟨d,i,z⟩
  exact ⟨d,i,(sub_eq_zero.mp (inside_empty.mp z)).symm⟩

lemma add (h : Bounds X U a) (g : Bounds X U b) : Bounds X U (a+b) := by
  obtain ⟨d,i,y⟩ := h
  obtain ⟨e,l,z⟩ := g
  refine ⟨_,plus i l,?_⟩
  rw [map_add,show a+b-(boundary j d+boundary j e)=a-boundary j d+(b-boundary j e) by abel]
  exact plus y z

lemma sub (h : Bounds X U a) (g : Bounds X U b) : Bounds X U (a-b) := by
  obtain ⟨d,i,y⟩ := h
  obtain ⟨e,l,z⟩ := g
  refine ⟨_,minus i l,?_⟩
  rw [map_sub,show a-b-(boundary j d-boundary j e)=a-boundary j d-(b-boundary j e) by abel]
  exact minus y z

lemma scale (r : ℚ) (h : Bounds X U c) : Bounds X U (r • c) := by
  obtain ⟨d,i,y⟩ := h
  refine ⟨_,PD.scale r i,?_⟩
  rw [map_smul,← smul_sub]
  exact PD.scale r y

lemma neg (h : Bounds X U c) : Bounds X U (-c) := by simpa using h.scale (-1)

lemma symm (h : Bounds X U (a-b)) : Bounds X U (b-a) := by simpa using h.neg

lemma trans (h : Bounds X U (a-b)) (g : Bounds X U (b-c)) : Bounds X U (a-c) := by
  rw [show a-c=(a-b)+(b-c) by abel]
  exact h.add g

lemma of_diff (h : Bounds X U (a-b)) (g : Bounds X U b) : Bounds X U a := by
  simpa using h.add g

lemma rel (h : Bounds X U c) (sub : U ⊆ X) : Rel X U c := by
  obtain ⟨d,i,y⟩ := h
  have z := (supported y).sub (zero_border (U:=U) (isCycle_boundary j d) |>.scale (-1))
  have t : ChainIn X ((c-boundary j d) + boundary j d) := plus (enlarge y sub) (MV.edge i)
  exact ⟨by simpa using t,by simpa using z⟩

lemma act {f : C(E,F)} {B D : Set F} (h : Bounds X U c)
    (e : MapsTo f X B) (l : MapsTo f U D) : Bounds B D (Prism.act j f c) := by
  obtain ⟨d,i,y⟩ := h
  refine ⟨_,act_in e i,?_⟩
  rw [act_boundary,← map_sub]
  exact act_in l y
end Bounds

lemma Rel.act {f : C(E,F)} {B D : Set F} (h : Rel X U c)
    (e : MapsTo f X B) (l : MapsTo f U D) : Rel B D (Prism.act j f c) := by
  refine ⟨act_in e h.inside,?_⟩
  cases j with
  | zero => trivial
  | succ j =>
    change ChainIn D (boundary j _)
    rw [act_boundary]
    exact act_in l h.edge
end

section

abbrev Core (m : ℕ) (X U : Set E) :=
  ∃ a : Chain m E, Rel X U a ∧ ¬ Bounds X U a ∧
    ∀ b : Chain m E, Rel X U b → ∃ r : ℚ, Bounds X U (b - r • a)

structure Bridge (X U : Set E) (j : ℕ) (Y V : Set F) (k : ℕ) where
  R : Chain j E → Chain k F → Prop
  forward : ∀ a, Rel X U a → ∃ b, Rel Y V b ∧ R a b
  back : ∀ b, Rel Y V b → ∃ a, Rel X U a ∧ R a b
  test : ∀ {a b}, R a b → (Bounds X U a ↔ Bounds Y V b)
  linear : ∀ {a b a' b'}, R a b → R a' b' → ∀ r : ℚ, R (a - r • a') (b - r • b')

namespace Bridge
variable {B D : Set F} (t : Bridge X U j B D k)

def flip : Bridge B D k X U j :=
  ⟨fun b a => t.R a b,t.back,t.forward,fun h => (t.test h).symm,fun h g => t.linear h g⟩
include t

theorem core (h : Core j X U) : Core k B D := by
  obtain ⟨a,ha,ne,s⟩ := h
  obtain ⟨b,hb,e⟩ := t.forward _ ha
  refine ⟨b,hb,ne ∘ (t.test e).mpr,?_⟩
  intro b' z
  obtain ⟨a',z',e'⟩ := t.back _ z
  obtain ⟨r,rh⟩ := s _ z'
  exact ⟨r,(t.test (t.linear e' e r)).mp rh⟩

theorem vanish (h : Vanishes j X U) : Vanishes k B D := by
  intro b z
  obtain ⟨a,ha,e⟩ := t.back _ z
  exact (t.test e).mp (h _ ha)
end Bridge

theorem transport {B D : Set F} (t : ∀ j, Bridge X U j B D j)
    (h : Elementary m X U) : Elementary m B D :=
  ⟨fun j r => (t j).vanish (h.1 j r),(t m).core h.2⟩
end

section
open VerifiedStokes.W863RegisteredSubdivision

section

def Opened (X U : Set E) : Prop := ∃ O, IsOpen O ∧ U = X ∩ O

lemma Opened.sub (h : Opened X U) : U ⊆ X := by
  obtain ⟨O,_,rfl⟩ := h
  exact inter_subset_left

lemma Opened.abs (h : IsOpen U) : Opened univ U := ⟨U,h,(univ_inter _).symm⟩

lemma Opened.diff (h : IsClosed U) (X : Set E) : Opened X (X \ U) :=
  ⟨Uᶜ,h.isOpen_compl,rfl⟩

def track (l j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  ∑ i ∈ Finset.range l, (correction j).comp (subdivision j ^ i)

lemma track_next (l : ℕ) (c : Chain j E) :
    track (l+1) j c = track l j c + correction j (((subdivision j)^[l]) c) := by
  rw [track,Finset.sum_range_succ,LinearMap.add_apply,LinearMap.comp_apply,Module.End.pow_apply]
  rfl

lemma track_in (l : ℕ) (hc : ChainIn X c) : ChainIn X (track l j c) := by
  induction l with
  | zero => simpa [track] using nil X (j+1)
  | succ l ih =>
    rw [track_next]
    exact plus ih (correction_inside _ (iterate_inside l _ hc))

lemma track_boundary (l : ℕ) (d : Chain (j+1) E) :
    boundary (j+1) (track l (j+1) d) =
      d - ((subdivision (j+1))^[l]) d - track l j (boundary j d) := by
  induction l with
  | zero => simp [track]
  | succ l ih =>
    rw [track_next,map_add,ih,boundary_correction_succ,sub_boundary,track_next,
      Function.iterate_succ_apply']
    abel

lemma subdiv_rel (l : ℕ) (hc : Rel X U c) :
    Bounds X U (c - ((subdivision j)^[l]) c) := by
  refine ⟨_,track_in l hc.inside,?_⟩
  cases j with
  | zero =>
    have h : boundary 0 (track l 0 c) = c - ((subdivision 0)^[l]) c := by
      induction l with
      | zero => simp [track]
      | succ l ih =>
        rw [track_next,map_add,ih,boundary_correction_zero,Function.iterate_succ_apply']
        abel
    rw [h,sub_self]
    exact nil _ _
  | succ j =>
    rw [track_boundary,sub_sub_cancel]
    exact track_in l hc.edge
end

section

lemma cut (hu : Opened X U) (hv : Opened X V) (h : ChainIn (U ∪ V) c) :
    ∃ l : ℕ, ∃ u v, ChainIn U u ∧ ChainIn V v ∧ ((subdivision j)^[l]) c = u + v := by
  obtain ⟨O,p,rfl⟩ := hu
  obtain ⟨P,q,rfl⟩ := hv
  have cover : X ∩ O ∪ X ∩ P ⊆ O ∪ P := union_subset_union inter_subset_right inter_subset_right
  obtain ⟨l,b⟩ := eventually_split h p q cover
  obtain ⟨u,v,iu,iv,e⟩ := b l le_rfl
  have t : X ∩ O ∪ X ∩ P ⊆ X := union_subset inter_subset_left inter_subset_left
  exact ⟨l,u,v,enlarge iu (inter_subset_inter_left _ t),
    enlarge iv (inter_subset_inter_left _ t),e⟩

lemma cut_edge (hu : Opened X U) (hv : Opened X V)
    {d : Chain (j+1) E} (h : ChainIn (U ∪ V) d)
    (ia : ChainIn U a) (ib : ChainIn V b) (e : boundary j d = a - b) :
    ∃ u v, ChainIn U u ∧ ChainIn V v ∧ boundary j d = boundary j u - boundary j v := by
  obtain ⟨l,u,v,iu,iv,r⟩ := cut hu hv h
  refine ⟨_,_,plus iu (track_in l ia),minus (track_in l ib) iv,?_⟩
  have z := boundary_boundary j (track l (j+1) d)
  rw [track_boundary,r,e,map_sub,map_sub,map_sub,map_add,map_sub] at z
  rw [map_add,map_sub]
  linear_combination (norm := abel) z

lemma excise_bounds (hu : Opened X U) (hv : Opened X V) (cov : X ⊆ U ∪ V)
    (ic : ChainIn V c) (h : Bounds X U c) : Bounds V (U ∩ V) c := by
  obtain ⟨d,i,e⟩ := h
  have t : ChainIn (V ∪ U) d := enlarge i (cov.trans (union_comm _ _).subset)
  obtain ⟨v,u,iv,iu,p⟩ := cut_edge hv hu t ic e (by abel)
  refine ⟨v,iv,overlap ?_ (minus ic (MV.edge iv))⟩
  rw [p] at e
  simpa only [show c-(boundary j v-boundary j u)-boundary j u=c-boundary j v by abel]
    using minus e (MV.edge iu)

lemma Rel.small (h : Rel X U c) (i : ChainIn V c) : Rel V (U ∩ V) c := by
  refine ⟨i,?_⟩
  cases j with
  | zero => trivial
  | succ j => exact overlap h.edge (MV.edge i)

lemma excise_rep (hu : Opened X U) (hv : Opened X V) (cov : X ⊆ U ∪ V)
    (h : Rel X U c) :
    ∃ v, Rel V (U ∩ V) v ∧ Bounds X U (c-v) := by
  obtain ⟨l,u,v,iu,iv,e⟩ := cut hu hv (enlarge h.inside cov)
  have z := subdiv_rel l h
  rw [e] at z
  have y : Bounds X U (c-v) := by
    rw [show c-v=c-(u+v)+u by abel]
    exact z.add (Bounds.of_chain iu)
  have s := h.sub (y.rel hu.sub)
  rw [sub_sub_cancel] at s
  exact ⟨v,s.small iv,y⟩
end
end

section
variable {B D : Set F}

lemma act_id (c : Chain j E) : act j (ContinuousMap.id E) c = c := by
  refine act_eq (act j (ContinuousMap.id E)) (LinearMap.id) ?_ (every c)
  intro s _
  rw [act_point,LinearMap.id_apply]
  rfl

lemma act_back (f : C(E,F)) (g : C(F,E)) (e : ∀ x ∈ X, g (f x) = x)
    (i : ChainIn X c) : act j g (act j f c) = c :=
  (act_comp f g (ContinuousMap.id E) e i).trans (act_id c)

def mapBridge (f : C(E,F)) (ix : MapsTo f X B) (iu : MapsTo f U D)
    (left : ∀ a : Chain j E, Rel X U a → Bounds B D (act j f a) → Bounds X U a)
    (right : ∀ b : Chain j F, Rel B D b →
      ∃ a, Rel X U a ∧ Bounds B D (b - act j f a)) :
    Bridge X U j B D j where
  R a b := Rel X U a ∧ Bounds B D (b - act j f a)
  forward a z := ⟨_,z.act ix iu,z,Bounds.of_chain (by rw [sub_self]; exact nil _ _)⟩
  back b h := by
    obtain ⟨a,z,x⟩ := right b h
    exact ⟨a,z,z,x⟩
  test := fun h => ⟨fun w => h.2.of_diff (w.act ix iu),fun w => left _ h.1 (h.2.symm.of_diff w)⟩
  linear := by
    rintro a b a' b' ⟨ha,z⟩ ⟨ha',z'⟩ r
    refine ⟨ha.sub (ha'.scale r),?_⟩
    rw [map_sub,map_smul,show b-r • b'-(act j f a-r • act j f a') =
      b-act j f a-r • (b'-act j f a') by rw [smul_sub]; abel]
    exact z.sub (z'.scale r)

def pairBridge (f : C(E,F)) (g : C(F,E))
    (ix : MapsTo f X B) (iu : MapsTo f U D) (ib : MapsTo g B X) (id' : MapsTo g D U)
    (lf : ∀ c : Chain j E, Rel X U c → Bounds X U (c-act j g (act j f c)))
    (rt : ∀ d : Chain j F, Rel B D d → Bounds B D (d-act j f (act j g d))) :
    Bridge X U j B D j :=
  mapBridge f ix iu (fun c z h => (lf c z).of_diff (h.act ib id'))
    (fun d z => ⟨_,z.act ib id',rt d z⟩)

def equivBridge (f : C(E,F)) (g : C(F,E))
    (ix : MapsTo f X B) (iu : MapsTo f U D) (ib : MapsTo g B X) (id' : MapsTo g D U)
    (lf : ∀ x ∈ X, g (f x) = x) (rt : ∀ y ∈ B, f (g y) = y) (j : ℕ) :
    Bridge X U j B D j :=
  pairBridge f g ix iu ib id' (fun c z => Bounds.of_chain
    (by rw [act_back f g lf z.inside,sub_self]; exact nil _ _)) (fun d z => Bounds.of_chain
    (by rw [act_back g f rt z.inside,sub_self]; exact nil _ _))

def excision (hu : Opened X U) (hv : Opened X V) (cov : X ⊆ U ∪ V) (j : ℕ) :
    Bridge V (U ∩ V) j X U j := by
  refine mapBridge (ContinuousMap.id E) hv.sub inter_subset_left ?_ ?_
  · intro a z hx
    rw [act_id] at hx
    exact excise_bounds hu hv cov z.inside hx
  · intro b h
    obtain ⟨a,z,e⟩ := excise_rep hu hv cov h
    exact ⟨a,z,by rwa [act_id]⟩
end

section

/-- A compact piece will be chosen inside a chart. All degrees and the
restriction of its unique top class to *any* point are recorded. -/
def Nice (m : ℕ) (X K : Set E) :=
  Elementary m X (X \ K) ∧ ∀ x ∈ K, ∀ c : Chain m E,
    Rel X (X \ K) c → Bounds X (X \ {x}) c → Bounds X (X \ K) c

lemma diff_inter (X Y K : Set E) (sub : Y ⊆ X) : (X \ K) ∩ Y = Y \ K :=
  Set.ext fun z => ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩

lemma diff_cov (X : Set E) (s : Z ⊆ Y) : X ⊆ X \ Z ∪ Y := by
  intro x hx
  by_cases hz : x ∈ Z
  · exact Or.inr (s hz)
  exact Or.inl ⟨hx,hz⟩

lemma diff_bounds (hy : Opened X Y) (cl : IsClosed Z) (s : Z ⊆ Y)
    (ic : ChainIn Y c) (h : Bounds X (X \ Z) c) : Bounds Y (Y \ Z) c := by
  have t := excise_bounds (Opened.diff cl X) hy (diff_cov X s) ic h
  rwa [diff_inter X Y Z hy.sub] at t

theorem nice_iff [T1Space E] (hy : Opened X Y) (cl : IsClosed Z) (s : Z ⊆ Y) :
    Nice m X Z ↔ Nice m Y Z := by
  have w : ∀ j, Bridge Y (Y \ Z) j X (X \ Z) j := by
    rw [← diff_inter X Y Z hy.sub]
    exact excision (Opened.diff cl X) hy (diff_cov X s)
  constructor
  · rintro ⟨h,u⟩
    refine ⟨transport (fun j => (w j).flip) h,?_⟩
    intro x hx c z b
    apply diff_bounds hy cl s z.inside
    exact u x hx c (z.enlarge hy.sub (diff_subset_diff_left hy.sub))
      (b.mono hy.sub (diff_subset_diff_left hy.sub))
  · rintro ⟨h,u⟩
    refine ⟨transport w h,?_⟩
    intro x hx c z b
    obtain ⟨a,i,e⟩ := excise_rep (Opened.diff cl X) hy (diff_cov X s) z
    rw [diff_inter X Y Z hy.sub] at i
    have p := e.symm.mono Subset.rfl (diff_subset_diff_right (singleton_subset_iff.mpr hx))
    have t := diff_bounds hy isClosed_singleton (singleton_subset_iff.mpr (s hx))
      i.inside (p.of_diff b)
    exact e.of_diff ((u x hx _ i t).mono hy.sub (diff_subset_diff_left hy.sub))
end

section

lemma prism_in (H : Motion E) (sub : U ⊆ H.domain) (ic : ChainIn U c)
    (into : ∀ t, ∀ x ∈ U, H.move (t,x) ∈ V) : ChainIn V (prism H j c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have p := ic s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,prism_point H (fun t => sub (p t))]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (point_allowed fun t => into _ _ (p _))

lemma move_relative (H : Motion E) (i : U ⊆ X) (d : X ⊆ H.domain) (z : Rel X U c)
    (ix : ∀ t, ∀ x ∈ X, H.move (t,x) ∈ X)
    (iu : ∀ t, ∀ x ∈ U, H.move (t,x) ∈ U) :
    Bounds X U (send H j c-c) := by
  have inc := enlarge z.inside d
  refine ⟨_,prism_in H d z.inside ix,?_⟩
  cases j with
  | zero =>
    rw [boundary_prism H inc trivial,sub_self]
    exact nil _ _
  | succ j =>
    have h : boundary (j+1) (prism H (j+1) c) =
        send H (j+1) c - c - prism H j (boundary j c) :=
      on_chain H ((boundary (j+1)).comp (prism H (j+1)))
        (send H (j+1) - LinearMap.id - (prism H j).comp (boundary j)) (prism_succ_point H) inc
    rw [h,sub_sub_cancel]
    exact prism_in H (i.trans d) z.edge iu

lemma move_map (H : Motion E) {f : C(E,E)}
    (i : U ⊆ X) (d : X ⊆ H.domain) (z : Rel X U c)
    (ix : ∀ t, ∀ x ∈ X, H.move (t,x) ∈ X)
    (iu : ∀ t, ∀ x ∈ U, H.move (t,x) ∈ U)
    (e : ∀ x ∈ X, H.move (1,x) = f x) :
    Bounds X U (c-act j f c) := by
  have cp : send H j c = act j f c := by
    refine act_eq (send H j) (act j f) ?_ z.inside
    intro s hs
    rw [send_point H (fun t => d (hs t)),act_point]
    exact congrArg point (ContinuousMap.ext fun t => e _ (hs t))
  rw [← cp]
  exact (move_relative H i d z ix iu).symm
end
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

def clip01 (t : ℝ) := max 0 (min t 1)

lemma in01 (t : ℝ) : clip01 t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

lemma straight (f : C(E,E)) (i : U ⊆ X) (z : Rel X U c)
    (ix : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ X, (1-t) • x + t • f x ∈ X)
    (iu : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ U, (1-t) • x + t • f x ∈ U) :
    Bounds X U (c-act j f c) := by
  let H : Motion E := {
    domain := X
    move := fun p => (1-clip01 p.1) • p.2 + clip01 p.1 • f p.2
    continuous := by
      intro t x _
      have h : Continuous clip01 := by unfold clip01; fun_prop
      exact (((continuous_const.sub (h.comp continuous_fst)).smul continuous_snd).add
        ((h.comp continuous_fst).smul (f.continuous.comp continuous_snd))).continuousAt
    start := by intro x _; simp [clip01] }
  apply move_map H i Subset.rfl z (fun t => ix _ (in01 t)) (fun t => iu _ (in01 t))
  intro x _
  simp [H,clip01]

def Ray (U : Set E) (x : E) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ U, (1-t) • y + t • x ∈ U

lemma star_kills {x : E} (i : U ⊆ X) (hx : x ∈ U)
    (ix : Ray X x) (iu : Ray U x) (j : ℕ) : Vanishes j X U := by
  intro c z
  apply (straight (ContinuousMap.const E x) i z ix iu).of_diff
  exact Bounds.of_chain (act_in (f:=ContinuousMap.const E x) (fun _ _ => hx) z.inside)

lemma all_star {x : E} (hx : x ∈ U) (iu : Ray U x) (j : ℕ) : Vanishes j univ U :=
  star_kills (subset_univ U) hx (fun _ _ _ _ => mem_univ _) iu j
end

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

def foot (c : Chain j E) : Set E := ⋃ s ∈ c.support, range s

lemma foot_compact (c : Chain j E) : IsCompact (foot c) :=
  c.support.finite_toSet.isCompact_biUnion (fun s _ => isCompact_range s.continuous)

lemma foot_in (c : Chain j E) : ChainIn (foot c) c :=
  fun s hs t => mem_iUnion₂.mpr ⟨s,Finsupp.mem_support_iff.mpr hs,t,rfl⟩

lemma foot_subset (h : ChainIn X c) : foot c ⊆ X := by
  intro x hx
  obtain ⟨s,hs,t,rfl⟩ := mem_iUnion₂.mp hx
  exact h _ (Finsupp.mem_support_iff.mp hs) t

def rim {j : ℕ} (c : Chain j E) : Set E :=
  match j,c with
  | 0,_ => ∅
  | j+1,d => foot (boundary j d)

lemma rim_compact (c : Chain j E) : IsCompact (rim c) := by
  cases j with
  | zero => exact isCompact_empty
  | succ j => exact foot_compact _

lemma rim_subset (h : Border X c) : rim c ⊆ X := by
  cases j with
  | zero => exact empty_subset _
  | succ j => exact foot_subset (show ChainIn X (boundary j c) from h)

lemma rim_in (c : Chain j E) : Border (rim c) c := by
  cases j with
  | zero => trivial
  | succ j => exact foot_in (boundary j c)

lemma rim_act {f : C(E,F)} {V : Set F} (h : MapsTo f (rim c) V) :
    Border V (act j f c) :=
  ((Rel.at_univ (rim_in c)).act (mapsTo_univ f _) h).edge
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Metric
variable {x : E} {K : Set E} {r : ℝ}

def stretch (x : E) (r : ℝ) : C(E,E) :=
  ⟨fun y => x + r • (y-x),continuous_const.add
    (continuous_const.smul (continuous_id.sub continuous_const))⟩

lemma outward (h : Convex ℝ K) (hx : x ∈ K) (hr : 1 ≤ r) :
    MapsTo (stretch x r) Kᶜ Kᶜ := by
  intro y hy he
  have pr : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have e : (1-r⁻¹) • x + r⁻¹ • stretch x r y = y := by
    change (1-r⁻¹) • x + r⁻¹ • (x + r • (y-x)) = y
    rw [sub_smul,one_smul,smul_add,inv_smul_smul₀ pr.ne']
    abel
  apply hy
  rw [← e]
  exact h hx he (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr)) (by positivity) (by ring)

lemma outside_homotopy (h : Convex ℝ K) (hx : x ∈ K) (hr : 1 ≤ r)
    (z : Rel univ Kᶜ c) : Bounds univ Kᶜ (c - act j (stretch x r) c) := by
  refine straight _ (subset_univ _) z (fun _ _ _ _ => mem_univ _) ?_
  intro t ht y hy
  have e : (1-t) • y + t • stretch x r y = stretch x (1+t*(r-1)) y := by
    change (1-t) • y + t • (x + r • (y-x)) = x + (1+t*(r-1)) • (y-x)
    rw [add_smul,one_smul,mul_smul,sub_smul r,one_smul,smul_add,smul_sub t,sub_smul,one_smul,smul_sub t y x]
    abel
  rw [e]
  exact outward h hx (le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr hr))) hy

lemma far (cp : IsCompact K) (hc : IsCompact X) (ex : x ∉ X) :
    ∃ r : ℝ, 1 ≤ r ∧ MapsTo (stretch x r) X Kᶜ := by
  obtain ⟨ε,pe,hε⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl x (mem_compl ex)
  obtain ⟨M,m⟩ := cp.isBounded.subset_ball x
  let r := max 1 (M/ε)
  have hr : 1 ≤ r := le_max_left _ _
  have p : 0 < r := zero_lt_one.trans_le hr
  refine ⟨r,hr,?_⟩
  intro y hy hz
  have le : ε ≤ ‖y-x‖ := by
    rw [← dist_eq_norm]
    exact not_lt.mp (fun e => hε (mem_ball.mpr e) hy)
  have g := mem_ball.mp (m hz)
  change dist (x+r • (y-x)) x < M at g
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos p] at g
  exact (not_lt_of_ge (((div_le_iff₀ pe).mp (le_max_right 1 (M/ε))).trans
    (mul_le_mul_of_nonneg_left le p.le))) g
end

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

section

def Link (X U V : Set E) (d : Chain (j+1) E) (a : Chain j E) : Prop :=
  ∃ u v, ChainIn X u ∧ ChainIn X v ∧
    ChainIn U (a-boundary j u) ∧ ChainIn V (a-boundary j v) ∧ d=u-v
variable {d e : Chain (j+1) E}

lemma Link.upper (h : Link X U V d a) : Rel X (U ∪ V) d := by
  obtain ⟨u,v,i,l,r,t,rfl⟩ := h
  refine ⟨minus i l,?_⟩
  change ChainIn (U ∪ V) (boundary j (u-v))
  rw [map_sub,show boundary j u-boundary j v=(a-boundary j v)-(a-boundary j u) by abel]
  exact minus (enlarge t subset_union_right) (enlarge r subset_union_left)

lemma Link.lower (h : Link X U V d a) (s : U ⊆ X) : Rel X (U ∩ V) a := by
  obtain ⟨u,v,i,l,r,t,rfl⟩ := h
  have z := (Bounds.rel (c:=a) ⟨u,i,r⟩ s)
  refine ⟨z.inside,?_⟩
  cases j with
  | zero => trivial
  | succ j =>
    have b := MV.edge t
    rw [map_sub,boundary_boundary,sub_zero] at b
    exact overlap z.edge b

lemma Link.linear (h : Link X U V d a) (g : Link X U V e b) (r : ℚ) :
    Link X U V (d-r • e) (a-r • b) := by
  obtain ⟨u,v,i,l,y,z,rfl⟩ := h
  obtain ⟨u',v',i',l',y',z',rfl⟩ := g
  refine ⟨_,_,minus i (scale r i'),minus l (scale r l'),?_,?_,by rw [smul_sub]; abel⟩
  · rw [map_sub,map_smul,show a-r • b-(boundary j u-r • boundary j u') =
      a-boundary j u-r • (b-boundary j u') by rw [smul_sub]; abel]
    exact minus y (scale r y')
  · rw [map_sub,map_smul,show a-r • b-(boundary j v-r • boundary j v') =
      a-boundary j v-r • (b-boundary j v') by rw [smul_sub]; abel]
    exact minus z (scale r z')

lemma Link.down (h : Link X U V d a) (hu : Opened X U) (hv : Opened X V)
    (n : Bounds X (U ∪ V) d) : Bounds X (U ∩ V) a := by
  obtain ⟨u,v,i,l,y,z,rfl⟩ := h
  obtain ⟨w,_,q⟩ := n
  have ed : boundary j (u-v-boundary (j+1) w) = (a-boundary j v)-(a-boundary j u) := by
    rw [map_sub,map_sub,boundary_boundary]; abel
  rw [union_comm] at q
  obtain ⟨r,s,ir,is,ef⟩ := cut_edge hv hu q z y ed
  rw [ed] at ef
  refine ⟨_,plus i (enlarge is hu.sub),overlap ?_ ?_⟩
  · rw [map_add,show a-(boundary j u+boundary j s)=a-boundary j u-boundary j s by abel]
    exact minus y (MV.edge is)
  · rw [map_add,show a-(boundary j u+boundary j s)=a-boundary j v-boundary j r by
      linear_combination (norm := abel) -ef]
    exact minus z (MV.edge ir)

lemma local_inject (hu : Opened X U) (hv : Opened X V)
    (van : Vanishes (j+1) X (U ∪ V)) (x : Bounds X U a) (y : Bounds X V a) :
    Bounds X (U ∩ V) a := by
  obtain ⟨u,i,b⟩ := x
  obtain ⟨v,l,c⟩ := y
  have h : Link X U V (u-v) a := ⟨u,v,i,l,b,c,rfl⟩
  exact h.down hu hv (van _ h.upper)
end

section
open VerifiedStokes.W863RegisteredSubdivision
variable {d : Chain (j+1) E}

lemma Link.up (h : Link X U V d a) (hu : Vanishes (j+1) X U) (hv : Vanishes (j+1) X V)
    (n : Bounds X (U ∩ V) a) : Bounds X (U ∪ V) d := by
  obtain ⟨u,v,i,l,y,z,rfl⟩ := h
  obtain ⟨w,o,q⟩ := n
  have h₁ : Rel X U (u-w) := by
    refine ⟨minus i o,?_⟩
    change ChainIn U (boundary j _)
    rw [map_sub,show boundary j u-boundary j w=(a-boundary j w)-(a-boundary j u) by abel]
    exact minus (enlarge q inter_subset_left) y
  have h₂ : Rel X V (v-w) := by
    refine ⟨minus l o,?_⟩
    change ChainIn V (boundary j _)
    rw [map_sub,show boundary j v-boundary j w=(a-boundary j w)-(a-boundary j v) by abel]
    exact minus (enlarge q inter_subset_right) z
  exact ((hu _ h₁).mono Subset.rfl subset_union_left).trans
    ((hv _ h₂).symm.mono Subset.rfl subset_union_right)

lemma make_link (hu : Opened X U) (hv : Opened X V) (z : Rel X (U ∪ V) d) :
    ∃ e a, Link X U V e a ∧ Bounds X (U ∪ V) (d-e) := by
  obtain ⟨l,u,v,i,o,h⟩ := cut hu hv (show ChainIn (U ∪ V) (boundary j d) from z.edge)
  let e := ((subdivision (j+1))^[l]) d
  have m : boundary j e = u+v := (sub_boundary l d).trans h
  have t : Link X U V e v := by
    refine ⟨e,0,iterate_inside l _ z.inside,nil _ _,?_,by simpa using o,(sub_zero _).symm⟩
    rw [m,show v-(u+v) = -u by abel]
    exact negative i
  exact ⟨_,_,t,subdiv_rel l z⟩

lemma Link.from_lower (hu : Vanishes j X U) (hv : Vanishes j X V)
    (z : Rel X (U ∩ V) a) : ∃ d, Link X U V d a := by
  obtain ⟨u,i,y⟩ := hu _ (z.enlarge Subset.rfl inter_subset_left)
  obtain ⟨v,l,t⟩ := hv _ (z.enlarge Subset.rfl inter_subset_right)
  exact ⟨_,u,v,i,l,y,t,rfl⟩

def linkBridge (hu : Opened X U) (hv : Opened X V)
    (vu : ∀ j, Vanishes j X U) (vv : ∀ j, Vanishes j X V) (j : ℕ) :
    Bridge X (U ∩ V) j X (U ∪ V) (j+1) where
  R a d := ∃ e, Link X U V e a ∧ Bounds X (U ∪ V) (d-e)
  forward a z := by
    obtain ⟨d,l⟩ := Link.from_lower (vu _) (vv _) z
    exact ⟨_,l.upper,d,l,Bounds.of_chain (by rw [sub_self]; exact nil _ _)⟩
  back d z := by
    obtain ⟨e,a,l,h⟩ := make_link hu hv z
    exact ⟨_,l.lower hu.sub,e,l,h⟩
  test := by
    rintro a d ⟨e,l,h⟩
    exact ⟨fun n => h.of_diff (l.up (vu _) (vv _) n),fun n => l.down hu hv (h.symm.of_diff n)⟩
  linear := by
    rintro a d a' d' ⟨e,l,h⟩ ⟨e',l',h'⟩ r
    refine ⟨_,l.linear l' r,?_⟩
    rw [show d-r • d'-(e-r • e')=d-e-r • (d'-e') by rw [smul_sub]; abel]
    exact h.sub (h'.scale _)

theorem suspension (hu : Opened X U) (hv : Opened X V)
    (vu : ∀ j, Vanishes j X U) (vv : ∀ j, Vanishes j X V)
    (h : Elementary m X (U ∩ V)) : Elementary (m+1) X (U ∪ V) := by
  refine ⟨?_,(linkBridge hu hv vu vv m).core h.2⟩
  rintro (_|j) ne
  · intro c z
    exact (vu 0 c ⟨z.inside,trivial⟩).mono Subset.rfl subset_union_left
  exact (linkBridge hu hv vu vv j).vanish (h.1 j (fun e => ne (congrArg Nat.succ e)))
end
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

def half (r : ℝ) : Set (ℝ × E) := {p | 0 < r*p.1 ∨ p.2 ≠ 0}
omit [NormedSpace ℝ E] in

lemma open_half (r : ℝ) : Opened univ (half (E:=E) r) :=
  Opened.abs ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).union
    (isOpen_ne_fun continuous_snd continuous_const))

lemma vanish_half {r : ℝ} (hr : r ≠ 0) (j : ℕ) : Vanishes j univ (half (E:=E) r) := by
  apply all_star (x:=(r,(0:E))) (Or.inl (mul_self_pos.mpr hr))
  intro t ht p hp
  rcases ht.2.eq_or_lt with ht|lt
  · subst t
    simp only [sub_self,zero_smul,one_smul,zero_add]
    exact Or.inl (mul_self_pos.mpr hr)
  rcases hp with e|e
  · left
    change 0 < r*((1-t)*p.1+t*r)
    rw [show r*((1-t)*p.1+t*r)=(1-t)*(r*p.1)+t*(r*r) by ring]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) e) (mul_nonneg ht.1 (mul_self_nonneg r))
  · right
    change (1-t) • p.2 + t • (0:E) ≠ 0
    rw [smul_zero,add_zero]
    exact smul_ne_zero (sub_pos.mpr lt).ne' e

def punct (x : E) : Set E := {y | y ≠ x}

lemma halves : half 1 ∪ half (-1) = punct (0 : ℝ × E) := by
  ext ⟨t,x⟩
  change (0 < 1*t ∨ x ≠ 0) ∨ (0 < -1*t ∨ x ≠ 0) ↔ (t,x) ≠ ((0:ℝ),(0:E))
  simp only [ne_eq,Prod.mk.injEq,one_mul,neg_one_mul,neg_pos]
  by_cases hx : x = 0
  · simp only [hx,not_true_eq_false,or_false,and_true]
    exact ⟨fun h => h.elim (fun t => t.ne') (fun t => t.ne),fun h => (lt_or_gt_of_ne h).symm⟩
  · simp [hx]

lemma waist : half 1 ∩ half (-1) = {p : ℝ × E | p.2 ≠ 0} := by
  ext ⟨t,x⟩
  change (0 < 1*t ∨ x ≠ 0) ∧ (0 < -1*t ∨ x ≠ 0) ↔ x ≠ 0
  rw [one_mul,neg_one_mul,neg_pos]
  exact ⟨fun h => (h.1.elim (fun a => h.2.resolve_left (not_lt_of_ge a.le)) id),
    fun h => ⟨Or.inr h,Or.inr h⟩⟩

theorem waist_equiv (h : Elementary m univ (punct (0:E))) :
    Elementary m univ {p : ℝ × E | p.2 ≠ 0} := by
  let f : C(E,ℝ × E) := ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
  let g : C(ℝ × E,E) := ⟨Prod.snd,continuous_snd⟩
  refine transport (fun j => ?_) h
  refine pairBridge f g (fun _ _ => mem_univ _) (fun _ h => h)
    (fun _ _ => mem_univ _) (fun _ h => h) ?_ ?_
  · intro c z
    rw [act_back f g (fun _ _ => rfl) z.inside,sub_self]
    exact Bounds.of_chain (nil _ _)
  · intro c z
    rw [act_comp g f (f.comp g) (fun _ _ => rfl) z.inside]
    apply straight _ (subset_univ _) z (fun _ _ _ _ => mem_univ _)
    intro t _ p hp
    change (1-t) • p.2 + t • p.2 ≠ 0
    rwa [← add_smul,sub_add_cancel,one_smul]

theorem punct_next (h : Elementary m univ (punct (0:E))) :
    Elementary (m+1) univ (punct (0 : ℝ × E)) := by
  rw [← halves]
  apply suspension (open_half _) (open_half _) (vanish_half one_ne_zero)
    (vanish_half (neg_ne_zero.mpr one_ne_zero))
  rw [waist]
  exact waist_equiv h
end

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

def mass (j : ℕ) : Chain j E →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun _ => 1

def mark (j : ℕ) (x : E) := point (j:=j) (ContinuousMap.const _ x)

lemma mass_one (s : Simplex j E) : mass j (point s) = 1 := by
  rw [mass,point,Finsupp.linearCombination_single,one_smul]

lemma mass_mark (j : ℕ) (x : E) : mass j (mark j x) = 1 := mass_one _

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

lemma mass_zero_edge (d : Chain 1 E) : mass 0 (boundary 0 d) = 0 := by
  rw [mass_boundary,signs_succ]
  simp [signs]

lemma const_act (c : Chain j E) (y : F) :
    act j (ContinuousMap.const E y) c = mass j c • mark j y := by
  rw [← expand c,map_sum,map_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,map_smul,act_point,mass_one,smul_eq_mul,mul_one]
  rfl

lemma at_one {x : E} (i : ChainIn {x} c) : c = mass j c • mark j x := by
  rw [← const_act]
  refine Eq.symm (act_eq _ (LinearMap.id) ?_ i)
  intro s hs
  rw [act_point,LinearMap.id_apply]
  exact congrArg point (ContinuousMap.ext fun t => (show s t = x from hs t).symm)

theorem point_fill {x : E} (hx : x ∈ X) (i : ChainIn {x} c) (z : IsCycle c)
    (pos : 0 < j) : Fills X c := by
  cases j with
  | zero => omega
  | succ j =>
    have m := mass_boundary c
    change boundary j c = 0 at z
    rw [z,map_zero] at m
    refine ⟨_,scale (mass _ c) (mark_in (j+2) hx),?_⟩
    rw [map_smul,mark_boundary,smul_smul,signs_succ (j+1),mul_sub,mul_one,
      mul_comm (mass _ c),← m,sub_zero]
    exact (at_one i).symm

theorem singleton (x : E) : Elementary 0 {x} ∅ := by
  constructor
  · intro j ne c hz
    obtain ⟨i,z⟩ := Rel.iff_empty.mp hz
    exact Bounds.iff_empty.mpr (point_fill (mem_singleton x) i z (Nat.pos_of_ne_zero ne))
  refine ⟨mark 0 x,⟨mark_in _ (mem_singleton x),trivial⟩,?_,?_⟩
  · intro h
    obtain ⟨b,_,e⟩ := Bounds.iff_empty.mp h
    have t := mass_zero_edge b
    rw [e,mass_mark] at t
    exact one_ne_zero t
  intro c hc
  exact ⟨_,Bounds.of_chain (inside_empty.mpr (sub_eq_zero.mpr (at_one hc.inside)))⟩
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

section
open Module

lemma transport_punct (L : E ≃L[ℝ] F) (h : Elementary m univ (punct (0:E))) :
    Elementary m univ (punct (0:F)) := by
  let f : C(E,F) := ⟨L,L.continuous⟩
  let g : C(F,E) := ⟨L.symm,L.symm.continuous⟩
  refine transport (equivBridge f g (fun _ _ => mem_univ _) ?_
    (fun _ _ => mem_univ _) ?_ (fun _ _ => L.symm_apply_apply _)
    (fun _ _ => L.apply_symm_apply _)) h
  · intro x hx
    exact fun hz => hx (L.injective ((show L x = 0 from hz).trans (map_zero L).symm))
  · intro y hy
    exact fun hz => hy (L.symm.injective ((show L.symm y = 0 from hz).trans (map_zero _).symm))

lemma punct_fin (m : ℕ) : Elementary m univ (punct (0 : Fin m → ℝ)) := by
  induction m with
  | zero =>
    rw [show punct (0 : Fin 0 → ℝ) = ∅ from eq_empty_iff_forall_notMem.mpr
      (fun x h => h (Subsingleton.elim x 0))]
    rw [show (univ : Set (Fin 0 → ℝ)) = {0} from Set.ext fun z => ⟨fun _ => Subsingleton.elim z 0,fun _=>mem_univ _⟩]
    exact singleton _
  | succ m ih =>
    exact transport_punct (ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,add_comm])) (punct_next ih)

lemma punct_zero [FiniteDimensional ℝ E] (m : ℕ) (d : finrank ℝ E = m) :
    Elementary m univ (punct (0:E)) :=
  transport_punct (ContinuousLinearEquiv.ofFinrankEq (by simp [d])) (punct_fin m)

theorem local_vector [FiniteDimensional ℝ E] (m : ℕ) (d : finrank ℝ E = m) (x : E) :
    Elementary m univ (punct x) := by
  let f : C(E,E) := ⟨fun z => z+x,continuous_id.add continuous_const⟩
  let g : C(E,E) := ⟨fun z => z-x,continuous_id.sub continuous_const⟩
  refine transport (equivBridge f g (fun _ _ => mem_univ _) ?_
    (fun _ _ => mem_univ _) ?_ (fun _ _ => add_sub_cancel_right _ _)
    (fun _ _ => sub_add_cancel _ _)) (punct_zero m d)
  · intro z hz
    exact fun h => hz (add_right_cancel (show z+x=0+x by rw [zero_add]; exact h))
  · exact fun _ hz h => hz (sub_eq_zero.mp h)
end

section
variable {K : Set E} {x : E}
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in

lemma larger (hx : x ∈ K) : Kᶜ ⊆ punct x :=
  fun _ hy e => hy (e.symm ▸ hx)

theorem compact_bound (cp : IsCompact K) (cv : Convex ℝ K) (hx : x ∈ K)
    (z : Rel univ Kᶜ c) (b : Bounds univ (punct x) c) : Bounds univ Kᶜ c := by
  obtain ⟨d,i,t⟩ := b
  have ex : x ∉ foot (c - boundary j d) := fun h => foot_subset t h rfl
  obtain ⟨r,hr,o⟩ := far cp (foot_compact _) ex
  apply (outside_homotopy cv hx hr z).of_diff
  refine ⟨act _ (stretch x r) d,every _,?_⟩
  rw [act_boundary,← map_sub]
  exact act_in o (foot_in _)

def compact_bridge (cp : IsCompact K) (cv : Convex ℝ K) (hx : x ∈ K) (j : ℕ) :
    Bridge univ Kᶜ j univ (punct x) j := by
  refine mapBridge (ContinuousMap.id E) (subset_univ _) (larger hx) ?_ ?_
  · intro a z b
    rw [act_id] at b
    exact compact_bound cp cv hx z b
  · intro b z
    have ex : x ∉ rim b := fun h => rim_subset z.edge h rfl
    obtain ⟨r,hr,o⟩ := far cp (rim_compact _) ex
    refine ⟨_,Rel.at_univ (rim_act o),?_⟩
    rw [act_id]
    exact outside_homotopy (convex_singleton x) (mem_singleton _) hr z

theorem nice_compact [FiniteDimensional ℝ E] (d : Module.finrank ℝ E = m)
    (cp : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty) : Nice m univ K := by
  obtain ⟨y,hy⟩ := ne
  refine ⟨?_,?_⟩
  · rw [← compl_eq_univ_sdiff]
    exact transport (fun j => (compact_bridge cp cv hy j).flip) (local_vector m d y)
  intro x hx c z b
  rw [← compl_eq_univ_sdiff] at z b ⊢
  exact compact_bound cp cv hx z b
end
end

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

structure Patch (X : Set E) (Y : Set F) where
  f : C(E,F)
  g : C(F,E)
  forward : MapsTo f X Y
  back : MapsTo g Y X
  left : ∀ x ∈ X, g (f x) = x
  right : ∀ y ∈ Y, f (g y) = y

namespace Patch
variable {B : Set F} (t : Patch X B) {K : Set E}

lemma away (s : K ⊆ X) : MapsTo t.f (X \ K) (B \ t.f '' K) := by
  intro x hx
  refine ⟨t.forward hx.1,?_⟩
  rintro ⟨y,hy,e⟩
  apply hx.2
  rw [← t.left x hx.1,← e,t.left y (s hy)]
  exact hy

lemma undo : MapsTo t.g (B \ t.f '' K) (X \ K) := by
  intro y hy
  exact ⟨t.back hy.1,fun h => hy.2 ⟨_,h,t.right _ hy.1⟩⟩

lemma nice (s : K ⊆ X) (h : Nice m X K) : Nice m B (t.f '' K) := by
  refine ⟨transport (equivBridge t.f t.g t.forward (t.away s) t.back t.undo t.left t.right) h.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩ c z w
  have a := z.act t.back t.undo
  have i : MapsTo t.g (B \ {t.f x}) (X \ {x}) := by
    rw [← image_singleton]
    exact t.undo
  have p := (h.2 x hx _ a (w.act t.back i)).act t.forward (t.away s)
  rwa [act_back _ _ t.right z.inside] at p
end Patch

def Around (X : Set E) (x : E) (K : Set E) : Prop :=
  ∃ O, IsOpen O ∧ x ∈ O ∧ X ∩ O ⊆ K

structure Local (m : ℕ) (X : Set E) : Prop where
  point : ∀ x ∈ X, Elementary m X (X \ {x})
  basis : ∀ x ∈ X, ∀ O, IsOpen O → x ∈ O → ∃ K, K ⊆ X ∩ O ∧
    IsCompact K ∧ Around X x K ∧ Nice m X K
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Metric
variable {D : Set F} {x : E}
omit [NormedSpace ℝ E] in

theorem patch_nice [FiniteDimensional ℝ F] (d : Module.finrank ℝ F = m)
    (t : Patch D U) (od : IsOpen D) (ou : Opened X U)
    {V : Set F} (cp : IsCompact V) (cv : Convex ℝ V) (ne : V.Nonempty) (s : V ⊆ D) :
    Nice m X (t.f '' V) := by
  have a := (nice_iff (Opened.abs od) cp.isClosed s).mp (nice_compact d cp cv ne)
  exact (nice_iff ou (cp.image t.f.continuous).isClosed
    (image_subset_iff.mpr (t.forward.mono_left s))).mpr (t.nice s a)

def HasAtlas (X : Set E) (F : Type) [TopologicalSpace F] : Prop :=
  ∀ x ∈ X, ∃ (D : Set F) (U : Set E), IsOpen D ∧ Opened X U ∧ x ∈ U ∧ Nonempty (Patch D U)
omit [NormedSpace ℝ E] in

theorem atlas_local [FiniteDimensional ℝ F] (d : Module.finrank ℝ F = m)
    (p : HasAtlas X F) : Local m X := by
  have := FiniteDimensional.proper ℝ F
  constructor
  · intro x hx
    obtain ⟨D,U,od,ou,xu,⟨t⟩⟩ := p x hx
    have w := patch_nice d t od ou (isCompact_singleton (x:=t.g x))
      (convex_singleton _) (singleton_nonempty _) (singleton_subset_iff.mpr (t.back xu))
    rw [image_singleton,t.right x xu] at w
    exact w.1
  intro x hx O op xo
  obtain ⟨D,U,od,ou,xu,⟨t⟩⟩ := p x hx
  let y := t.g x
  have a : y ∈ D ∩ t.f ⁻¹' O := ⟨t.back xu,by
    change t.f (t.g x) ∈ O
    rwa [t.right x xu]⟩
  obtain ⟨r,pr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((od.inter (op.preimage t.f.continuous)).mem_nhds a)
  have sub : closedBall y r ⊆ D := s.trans inter_subset_left
  have cp := isCompact_closedBall y r
  refine ⟨_,?_,cp.image t.f.continuous,?_,
    patch_nice d t od ou cp (convex_closedBall y r) ⟨y,mem_closedBall_self pr.le⟩ sub⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨ou.sub (t.forward (sub hz)),(s hz).2⟩
  obtain ⟨B,hB,e⟩ := ou
  rw [e] at xu
  refine ⟨B ∩ t.g ⁻¹' ball y r,hB.inter (isOpen_ball.preimage t.g.continuous),
    ⟨xu.2,mem_ball_self pr⟩,?_⟩
  intro z hz
  have zu : z ∈ U := e.symm ▸ (show z ∈ X ∩ B from ⟨hz.1,hz.2.1⟩)
  exact ⟨t.g z,ball_subset_closedBall hz.2.2,t.right z zu⟩
end

section
variable {E F : Type} [MetricSpace E] [MetricSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Metric

lemma extend_map [TietzeExtension.{0,0} F] {f : E → F}
    (h : IsClosed X) (c : ContinuousOn f X) : ∃ g : C(E,F), EqOn g f X := by
  let g : C(X,F) := ⟨_,continuousOn_iff_continuous_domRestrict.mp c⟩
  obtain ⟨G,hG⟩ := g.exists_restrict_eq h
  exact ⟨G,fun x hx => DFunLike.congr_fun hG ⟨x,hx⟩⟩

theorem chart [TietzeExtension.{0,0} E] [TietzeExtension.{0,0} F]
    {D : Set F} {x : E} {f : F → E} {g : E → F}
    (cl : IsClosed X) (ox : x ∈ X) (ov : IsOpen V) (xv : x ∈ V)
    (od : IsOpen D) (cf : ContinuousOn f D) (cg : ContinuousOn g (X ∩ V))
    (s : f '' D = X ∩ V) (l : ∀ y ∈ D, g (f y) = y) :
    ∃ (W : Set F) (U : Set E), IsOpen W ∧ Opened X U ∧ x ∈ U ∧ Nonempty (Patch W U) := by
  have back : ∀ y ∈ X ∩ V, g y ∈ D ∧ f (g y) = y := by
    rw [← s]
    rintro _ ⟨u,hu,rfl⟩
    rw [l _ hu]
    exact ⟨hu,rfl⟩
  obtain ⟨d,r⟩ := back x ⟨ox,xv⟩
  obtain ⟨ε,pe,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ov.mem_nhds xv)
  let A := X ∩ closedBall x ε
  obtain ⟨G,hG⟩ := extend_map (cl.inter isClosed_closedBall)
    (cg.mono (inter_subset_inter_right X b))
  have cf' : ContinuousAt f (g x) := (cf _ d).continuousAt (od.mem_nhds d)
  have i : ball x ε ∈ 𝓝 (f (g x)) := by rw [r]; exact ball_mem_nhds _ pe
  obtain ⟨δ,pδ,q⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (od.mem_nhds d) (cf'.preimage_mem_nhds i))
  obtain ⟨P,hP⟩ := extend_map isClosed_closedBall (cf.mono (q.trans inter_subset_left))
  let W := ball (g x) δ
  let O := ball x ε ∩ G ⁻¹' W
  have inside : X ∩ O ⊆ A := fun _ h => ⟨h.1,ball_subset_closedBall h.2.1⟩
  have a : A ⊆ X ∩ V := fun _ h => ⟨h.1,b h.2⟩
  have points (u) (hu : u ∈ W) : P u ∈ X ∩ O ∧ G (P u) = u := by
    have t := ball_subset_closedBall hu
    have e : f u ∈ X ∩ V := s ▸ mem_image_of_mem f (q t).1
    have m : f u ∈ ball x ε := (q t).2
    rw [hP t]
    have h := (hG (show f u ∈ X ∩ closedBall x ε from ⟨e.1,ball_subset_closedBall m⟩)).trans
      (l _ (q t).1)
    exact ⟨⟨e.1,m,by change G (f u) ∈ W; rwa [h]⟩,h⟩
  refine ⟨W,X ∩ O,isOpen_ball,⟨O,isOpen_ball.inter (isOpen_ball.preimage G.continuous),rfl⟩,
    ⟨ox,mem_ball_self pe,?_⟩,⟨P,G,fun _ hu => (points _ hu).1,
      fun _ hy => hy.2.2,fun _ hu => (points _ hu).2,?_⟩⟩
  · change G x ∈ W
    rw [hG (show x ∈ A from ⟨ox,mem_closedBall_self pe.le⟩)]
    exact mem_ball_self pδ
  · intro y hy
    rw [hP (ball_subset_closedBall (show G y ∈ W from hy.2.2)),hG (inside hy)]
    exact (back _ (a (inside hy))).2
end

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

section
open Module
variable {d : ℕ} {A : Set (HSpace n)}

theorem projective_atlas (h : SmoothProj n d A) : HasAtlas A (HChartSpace d) := by
  let : TietzeExtension.{0,0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  intro x hx
  obtain ⟨D,V,g,f,hol,o,i,e,c,b,_⟩ := h.2.2 x hx
  exact chart (Tube.compact h.1).isClosed hx o i hol.1
    ((Tube.continuous_projective n).comp hol.2.1.continuousOn (fun _ hu => (hol.2.2 _ hu).1))
    c e b

theorem projective (h : SmoothProj n d A) : Local (2*d) A := by
  apply atlas_local _ (projective_atlas h)
  simp [HChartSpace,finrank_pi_fintype,Complex.finrank_real_complex,mul_comm]
end

section
variable {K : Set E} {f : E → ℝ} {t u : ℝ}

lemma merge (hu : IsClosed U) (hv : IsClosed V)
    (van : Vanishes (j+1) X (X \ (U ∩ V)))
    (y : Bounds X (X \ U) c) (z : Bounds X (X \ V) c) :
    Bounds X (X \ (U ∪ V)) c := by
  rw [show X \ (U ∩ V) = X \ U ∪ X \ V by ext; simp; tauto] at van
  rw [show X \ (U ∪ V) = (X \ U) ∩ (X \ V) by ext; simp; tauto]
  exact local_inject (Opened.diff hu _) (Opened.diff hv _) van y z

def level (K : Set E) (f : E → ℝ) (t : ℝ) := K ∩ f ⁻¹' {t}

def below (K : Set E) (f : E → ℝ) (t : ℝ) := K ∩ f ⁻¹' Iic t

lemma strip [T2Space E] (p : IsCompact K) (q : Continuous f)
    (h : Bounds X (X \ level K f t) c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A ⊆ K, (∀ x ∈ A, dist (f x) t < ε) → Bounds X (X \ A) c := by
  obtain ⟨b,ib,e⟩ := h
  let d := c-boundary j b
  have v : t ∉ f '' (K ∩ foot d) := by
    rintro ⟨x,⟨hx,i⟩,eq⟩
    exact (foot_subset e i).2 ⟨hx,eq⟩
  obtain ⟨ε,pe,m⟩ := Metric.isOpen_iff.mp
    (((p.inter_right (foot_compact d).isClosed).image q).isClosed.isOpen_compl) t v
  refine ⟨ε,pe,?_⟩
  intro A sub l
  refine ⟨b,ib,?_⟩
  intro s hs u
  exact ⟨(e _ hs u).1,fun r => m (Metric.mem_ball.mpr (l _ r))
    ⟨_,⟨sub r,foot_in d s hs u⟩,rfl⟩⟩

lemma enlarge_level [T2Space E] (p : IsCompact K) (q : Continuous f)
    (van : Vanishes (j+1) X (X \ level K f t))
    (h : Bounds X (X \ below K f t) c)
    (g : Bounds X (X \ (K ∩ f ⁻¹' Icc t u)) c) (le : t ≤ u) :
    Bounds X (X \ below K f u) c := by
  let A := K ∩ f ⁻¹' Icc t u
  have m : below K f t ∩ A = level K f t := by
    ext x
    exact ⟨fun e => ⟨e.1.1,le_antisymm e.1.2 e.2.2.1⟩,fun e =>
      ⟨⟨e.1,(show f x = t from e.2).le⟩,e.1,(show f x = t from e.2).ge,
        (show f x = t from e.2).le.trans le⟩⟩
  have w : below K f t ∪ A = below K f u := by
    ext x
    exact ⟨fun e => e.elim (fun a => ⟨a.1,le_trans a.2 le⟩) (fun a => ⟨a.1,a.2.2⟩),
      fun e => (le_total (f x) t).elim (fun a => Or.inl ⟨e.1,a⟩)
        (fun a => Or.inr ⟨e.1,a,e.2⟩)⟩
  rw [← w]
  apply merge (p.isClosed.inter (isClosed_Iic.preimage q))
    (p.isClosed.inter (isClosed_Icc.preimage q)) _ h g
  change Vanishes (j+1) X (X \ (below K f t ∩ A))
  rwa [m]
end

section
variable [T2Space E] {K : Set E} {f : E → ℝ}

lemma across (p : IsCompact K) (q : Continuous f) (i : ChainIn X c)
    (h : ∀ t, Bounds X (X \ level K f t) c)
    (v : ∀ t, Vanishes (j+1) X (X \ level K f t)) : Bounds X (X \ K) c := by
  let D := {t | Bounds X (X \ below K f t) c}
  have mono : ∀ {u t}, u ≤ t → t ∈ D → u ∈ D := by
    intro u t le b
    have sub : below K f u ⊆ below K f t := fun x hx => ⟨hx.1,le_trans hx.2 le⟩
    exact Bounds.mono b Subset.rfl (sdiff_subset_sdiff_right sub)
  have near (t) : ∃ ε : ℝ, 0 < ε ∧ ∀ u, dist u t < ε → (u ∈ D ↔ t ∈ D) := by
    obtain ⟨ε,pe,w⟩ := strip p q (h t)
    refine ⟨ε,pe,?_⟩
    intro u du
    rw [Real.dist_eq,abs_lt] at du
    rcases le_total u t with e|e
    · refine ⟨fun b => enlarge_level p q (v u) b (w _ inter_subset_left ?_) e,mono e⟩
      intro x hx
      have a : u ≤ f x ∧ f x ≤ t := hx.2
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith
    · refine ⟨mono e,fun b => enlarge_level p q (v t) b (w _ inter_subset_left ?_) e⟩
      intro x hx
      have a : t ≤ f x ∧ f x ≤ u := hx.2
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith
  have cl : IsClopen D := by
    constructor
    · rw [← isOpen_compl_iff,Metric.isOpen_iff]
      intro t ht
      obtain ⟨ε,pe,n⟩ := near t
      exact ⟨ε,pe,fun u hu => fun h' => ht ((n u hu).mp h')⟩
    · rw [Metric.isOpen_iff]
      intro t ht
      obtain ⟨ε,pe,n⟩ := near t
      exact ⟨ε,pe,fun u hu => (n u hu).mpr ht⟩
  have ne : D.Nonempty := by
    obtain ⟨r,l⟩ := p.bddBelow_image q.continuousOn
    refine ⟨r-1,Bounds.of_chain (enlarge i ?_)⟩
    intro x hx
    refine ⟨hx,?_⟩
    intro b
    have a : r ≤ f x := l (mem_image_of_mem f b.1)
    have z : f x ≤ r-1 := b.2
    linarith
  obtain ⟨r,l⟩ := p.bddAbove_image q.continuousOn
  have b : r ∈ D := (cl.eq_univ ne).symm ▸ mem_univ r
  exact Bounds.mono b Subset.rfl (sdiff_subset_sdiff_right (fun x hx =>
    show x ∈ below K f r from ⟨hx,l (mem_image_of_mem f hx)⟩))
end

section
variable [T2Space E] {K : Set E}

theorem detect_aux {ι : Type} (f : ι → E → ℝ) (cf : ∀ i, Continuous (f i))
    (h : Local m X) (I : Finset ι) (p : IsCompact K) (s : K ⊆ X)
    (sep : ∀ x ∈ K, ∀ y ∈ K, (∀ i ∈ I, f i x = f i y) → x = y)
    (le : m ≤ j) (z : Rel X (X \ K) c) (b : ∀ x ∈ K, Bounds X (X \ {x}) c) :
    Bounds X (X \ K) c := by
  induction I using Finset.induction_on generalizing K j with
  | empty =>
    by_cases t : K.Nonempty
    · obtain ⟨x,hx⟩ := t
      have sub : K ⊆ {x} := fun y hy => sep y hy x hx (by simp)
      exact (b x hx).mono Subset.rfl (sdiff_subset_sdiff_right sub)
    · rw [not_nonempty_iff_eq_empty.mp t,sdiff_empty]
      exact Bounds.of_chain z.inside
  | @insert i S hi ih =>
    have u (t : ℝ) : level K (f i) t ⊆ K := inter_subset_left
    have cp (t : ℝ) : IsCompact (level K (f i) t) :=
      p.inter_right (isClosed_singleton.preimage (cf i))
    have se (t : ℝ) : ∀ x ∈ level K (f i) t, ∀ y ∈ level K (f i) t,
        (∀ l ∈ S, f l x = f l y) → x = y := by
      intro x hx y hy a
      refine sep x hx.1 y hy.1 ?_
      intro l hl
      rcases Finset.mem_insert.mp hl with e|r
      · subst l
        exact (show f i x = t from hx.2).trans (show f i y = t from hy.2).symm
      exact a _ r
    apply across p (cf i) z.inside
    · intro t
      exact ih (cp t) ((u t).trans s) (se t) le
        (z.enlarge Subset.rfl (sdiff_subset_sdiff_right (u t))) (fun x hx => b x hx.1)
    intro t d hz
    refine ih (cp t) ((u t).trans s) (se t) (le.trans (Nat.le_succ j)) hz ?_
    intro x hx
    exact (h.point x (s hx.1)).1 _ (by omega) d
      (hz.enlarge Subset.rfl (sdiff_subset_sdiff_right (singleton_subset_iff.mpr hx)))

theorem detect {ι : Type} [Fintype ι] (f : ι → E → ℝ) (cf : ∀ i, Continuous (f i))
    (inj : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (h : Local m X) (p : IsCompact K) (s : K ⊆ X) (le : m ≤ j) (z : Rel X (X \ K) c)
    (b : ∀ x ∈ K, Bounds X (X \ {x}) c) : Bounds X (X \ K) c :=
  detect_aux f cf h Finset.univ p s (fun x _ y _ a => inj x y fun i => a i (Finset.mem_univ i))
    le z b
end
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
variable [FiniteDimensional ℝ E]

theorem Local.global (h : Local m X) (p : IsCompact X) (le : m ≤ j)
    (i : ChainIn X c) (z : IsCycle c) (b : ∀ x ∈ X, Bounds X (X \ {x}) c) : Fills X c := by
  let d := Module.finrank ℝ E
  let L : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  have sep : ∀ x y : E, (∀ i, L x i = L y i) → x = y := fun _ _ e => L.injective (funext e)
  have a := detect (fun i x => L x i) (fun i => (continuous_apply i).comp L.continuous)
    sep h p Subset.rfl le ⟨i,zero_border z⟩ b
  rw [sdiff_self,Bounds.iff_empty] at a
  exact a

theorem Local.above (h : Local m X) (p : IsCompact X) (lt : m < j)
    (i : ChainIn X c) (z : IsCycle c) : Fills X c :=
  h.global p lt.le i z (fun x hx =>
    (h.point x hx).1 j lt.ne' c ⟨i,zero_border z⟩)
omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in

lemma no_jump (h : Local j X) (i : ChainIn X c) (z : IsCycle c) :
    IsClopen {x : X | Bounds X (X \ {x.val}) c} := by
  have near (x : X) : ∀ᶠ y : X in 𝓝 x,
      Bounds X (X \ {y.val}) c ↔ Bounds X (X \ {x.val}) c := by
    obtain ⟨K,_,_,⟨O,op,xo,w⟩,_,t⟩ := h.basis x x.property univ isOpen_univ (mem_univ _)
    have e (y : X) (hy : y.val ∈ O) :
        Bounds X (X \ {y.val}) c ↔ Bounds X (X \ K) c :=
      ⟨t _ (w ⟨y.property,hy⟩) _ ⟨i,zero_border z⟩,
        fun g => g.mono Subset.rfl (sdiff_subset_sdiff_right
          (singleton_subset_iff.mpr (w ⟨y.property,hy⟩)))⟩
    have v : Continuous (fun y : ↥X => (y.val : E)) := continuous_subtype_val
    filter_upwards [(op.preimage v).mem_nhds (show x ∈ (fun y : ↥X => y.val) ⁻¹' O from xo)] with y hy
    exact (e y hy).trans (e x xo).symm
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),isOpen_iff_mem_nhds.mpr ?_⟩
  · intro x hx
    filter_upwards [near x] with y hy
    exact fun b => hx (hy.mp b)
  · intro x hx
    filter_upwards [near x] with y hy
    exact hy.mpr hx

theorem Local.all_points (h : Local j X) (p : IsCompact X) (con : IsPreconnected X)
    (i : ChainIn X c) (z : IsCycle c) (b : ¬ Fills X c) :
    ∀ x ∈ X, ¬ Bounds X (X \ {x}) c := by
  have : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp con
  intro x hx a
  have e := (no_jump h i z).eq_univ ⟨⟨x,hx⟩,a⟩
  apply b
  refine h.global p le_rfl i z ?_
  intro y hy
  exact (show (⟨y,hy⟩ : X) ∈ {x : X | Bounds X (X \ {x.val}) c} from e.symm ▸ mem_univ _)
end

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Projection

section
open Moving (motion motion_at motion_point path_zero)

abbrev MatSpace := OMA.S_wp_hodge_conjecture.HSpace

def tailV (z : Vec (n+1)) : Vec n := fun i => z i.succ

def extendV (z : Vec n) : Vec (n+1) := Matrix.vecCons 0 z

def apexV (n : ℕ) : Vec (n+1) := Matrix.vecCons 1 0

def pole (n : ℕ) : MatSpace (n+1) := projPt (apexV n)

def away (n : ℕ) := space (n+1) \ {pole n}

lemma apex_ne (n : ℕ) : apexV n ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 0)

lemma pole_mem (n : ℕ) : pole n ∈ space (n+1) := ⟨_,apex_ne n,rfl⟩

lemma tail_away {z : Vec (n+1)} (nz : z ≠ 0) : projPt z ∈ away n ↔ tailV z ≠ 0 := by
  constructor
  · intro h e
    have a : z = z 0 • apexV n := by
      funext i
      cases i using Fin.cases with
      | zero => simp [apexV]
      | succ i =>
        have t : z i.succ = 0 := congrFun e i
        simp [apexV,t]
    have nt : z 0 ≠ 0 := fun u => nz (by simpa [u] using a)
    apply h.2
    change projPt z = pole n
    rw [a,projPt_smul _ nt]
    rfl
  intro ht
  refine ⟨⟨_,nz,rfl⟩,?_⟩
  intro e
  change projPt z = projPt (apexV n) at e
  apply ht
  funext i
  apply (Flags.diag_zero nz i.succ).mp
  rw [e]
  exact (Flags.diag_zero (apex_ne n) i.succ).mpr rfl

def erase (n : ℕ) : Moving.End (n+1) where
  toFun z := extendV (tailV z)
  map_add' := by
    intro u v
    funext i
    cases i using Fin.cases with
    | zero => simp [extendV]
    | succ i => rfl
  map_smul' := by
    intro a v
    funext i
    cases i using Fin.cases with
    | zero => simp [extendV]
    | succ i => rfl

lemma tail_motion (z : Vec (n+1)) (t : ℝ) :
    tailV (Moving.path (erase n) t z) = tailV z := by
  funext i
  change (1-(t:ℂ)) * z i.succ + t * z i.succ = z i.succ
  ring

lemma safe {z : Vec (n+1)} (t : ℝ) (h : tailV z ≠ 0) : Moving.path (erase n) t z ≠ 0 :=
  fun e => h ((tail_motion z t).symm.trans (congrArg tailV e))

def pullAway (n : ℕ) : Motion (MatSpace (n+1)) where
  domain := away n
  move := motion (erase n)
  continuous := by
    rintro t x h
    obtain ⟨z,nz,rfl⟩ := h.1
    exact motion_at _ _ nz (safe _ ((tail_away nz).mp h))
  start := by
    rintro x h
    obtain ⟨z,nz,rfl⟩ := h.1
    rw [motion_point _ _ nz,path_zero]

lemma stays (t : ℝ) (x : MatSpace (n+1)) (h : x ∈ away n) :
    (pullAway n).move (t,x) ∈ away n := by
  obtain ⟨z,nz,rfl⟩ := h.1
  have w := (tail_away nz).mp h
  change motion (erase n) _ ∈ _
  rw [motion_point _ _ nz,tail_away (safe t w),tail_motion]
  exact w
end

section

def subP (n : ℕ) : C(MatSpace (n+1),MatSpace n) :=
  ⟨fun x a => x (a.1.succ,a.2.succ),continuous_pi fun _ => continuous_apply _⟩

def addP (n : ℕ) : C(MatSpace n,MatSpace (n+1)) where
  toFun x a := Matrix.vecCons (0 : Fin (n+2) → ℂ)
    (fun i => Matrix.vecCons 0 (fun j => x (i,j))) a.1 a.2
  continuous_toFun := by
    apply continuous_pi
    rintro ⟨i,j⟩
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i =>
      cases j using Fin.cases with
      | zero => exact continuous_const
      | succ j => exact continuous_apply (i,j)

lemma proj_insert (v : Vec n) : projPt (extendV v) = addP n (projPt v) := by
  ext ⟨i,j⟩ : 1
  unfold projPt
  rw [Fin.sum_univ_succ]
  simp only [extendV,Matrix.cons_val_succ,Matrix.cons_val_zero,zero_mul,zero_add]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [addP]

lemma to_away : MapsTo (addP n) (space n) (away n) := by
  rintro _ ⟨z,nz,rfl⟩
  rw [← proj_insert]
  exact (tail_away (z:=extendV z) (fun h => nz (congrArg (@tailV n) h))).mpr nz

lemma at_wall (x : MatSpace (n+1)) (h : x ∈ away n) :
    (pullAway n).move (1,x) ∈ addP n '' space n := by
  obtain ⟨z,nz,rfl⟩ := h.1
  refine ⟨_,⟨tailV z,(tail_away nz).mp h,rfl⟩,?_⟩
  change _ = Moving.motion (erase n) _
  rw [Moving.motion_point _ _ nz,Moving.path_one,← proj_insert]
  rfl

theorem space_smooth (n : ℕ) : SmoothProj n n (space n) := Full.smooth_ambient n

theorem above_space (p : 2*n < j) {c : Chain j (MatSpace n)} (i : ChainIn (space n) c)
    (z : IsCycle c) : Fills (space n) c :=
  (projective (space_smooth n)).above (Tube.compact (space_smooth n).1) p i z

theorem above_away (p : 2*n < j) {c : Chain j (MatSpace (n+1))} (i : ChainIn (away n) c)
    (z : IsCycle c) : Fills (away n) c := by
  obtain ⟨d,id',zd,r⟩ := move_cycle (pullAway n) i z stays at_wall
  apply Fills.of_diff (b:=d) r
  have st : MapsTo (subP n) (addP n '' space n) (space n) := by
    rintro _ ⟨v,hv,rfl⟩
    exact hv
  have fill := (above_space p (act_in st id') (act_cycle _ zd)).act to_away
  have back (y) (hy : y ∈ addP n '' space n) : addP n (subP n y) = y := by
    obtain ⟨_,_,rfl⟩ := hy
    rfl
  rwa [act_back _ _ back id'] at fill
end
end
end R03Layer.PD
end

noncomputable section

namespace R03Layer.Weighted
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

def Tube.real (u : Tube X) (j : ℕ) : Words j E →ₗ[ℚ] Chain j E :=
  (act j u.R).comp (draw j)

lemma Tube.single (v : Word j E) :
    u.real j (letter v) = point (u.R.comp (affineSimplex v)) := by
  rw [Tube.real,LinearMap.comp_apply,draw_letter,act_point]

lemma Tube.mem {c : Words j E} (d : s ≤ u.rad) (hc : c ∈ chunks X s j) :
    ChainIn X (u.real j c) := by
  apply allowed_iff.mp
  apply extend_words
  intro v hv
  rw [u.single]
  have w := short_mem.mp hc _ hv
  exact point_allowed fun t => u.land (w.1 0) ((draw_close w t 0).trans_le d)

lemma Tube.boundary (c : Words (j+1) E) :
    OMA.S_wp_hodge_conjecture.boundary j (u.real (j+1) c) = u.real j (wb j c) := by
  simp only [Tube.real,LinearMap.comp_apply,act_boundary,draw_boundary]

lemma Tube.cycle {c : Words j E} (z : Closed j c) : IsCycle (u.real j c) :=
  act_cycle _ (draw_cycle z)

lemma Tube.regular (c : Words j E) : IsSmoothChain (u.real j c) := by
  apply (VerifiedStokes.SmoothReduction.mem_smooth _).mp
  apply extend_words
  intro v _
  rw [u.single]
  obtain ⟨g,hg,e⟩ := VerifiedStokes.SmoothReduction.smooth_affine v
  exact Finsupp.single_mem_supported ℚ 1 (show IsSmoothSimplex (u.R.comp (affineSimplex v)) from
    ⟨u.R ∘ g,fun r => (contDiff_infty.mp u.smooth r).comp (hg r),fun x => congrArg u.R (e x)⟩)

lemma Tube.round {c : Chain j E} (hc : ChainIn X c) (zc : IsCycle c)
    (h : ∀ v ∈ c.support, ∀ x y, dist (v x) (v y) < u.rad / 2) :
    Fills X (c - u.real j (vertices j c)) := by
  rw [Tube.real,LinearMap.comp_apply,round_eq]
  exact (rounded_filling id id u.R u.fix (fun _ _ => by simpa using half_pos u.pos)
    u.strip c hc zc h).2.2

lemma Tube.correct {c : Words j E} (d : s ≤ u.rad) (hc : c ∈ chunks X s j) (zc : Closed j c) :
    Fills X (u.real j c - u.real j (subdivide tip j c)) := by
  refine ⟨_,u.mem d (tip_homotopy_mem hc),?_⟩
  rw [u.boundary,wb,zc.correction,map_sub]
end R03Layer.Weighted
end

noncomputable section

namespace R03Layer.Cap
open OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863WordSubdivision hiding boundary
open Weighted Set Function
open scoped Classical BigOperators Topology
variable {D E F : Type} {j k p δ : ℕ} {s t r ε : ℝ}

section
open VerifiedStokes.W863BernsteinNatural
variable {n : ℕ}

def first (h : n=j+p) (i : Fin (p+1)) : Fin (n+1) := ⟨i.val,by omega⟩

def last (h : n=j+p) (i : Fin (j+1)) : Fin (n+1) := ⟨p+i.val,by omega⟩

def left (h : n=j+p) (i : Fin (p+1)) : Fin (n+2) := ⟨i.val,by omega⟩

def right (h : n=j+p) (i : Fin (j+1)) : Fin (n+2) := ⟨p+1+i.val,by omega⟩

lemma inc₁ (h : n=j+p) : n+1=j+(p+1) := by omega

lemma inc₂ (h : n=j+p) : n+1=j+1+p := by omega

lemma sum_split {G : Type} [AddCommMonoid G] (h : n=j+p) (g : Fin (n+2) → G) :
    ∑ i, g i = (∑ i, g (left h i)) + ∑ i, g (right h i) := by
  let e : Fin (p+1+(j+1)) ≃ Fin (n+2) := finCongr (by omega)
  rw [← Equiv.sum_comp e g,Fin.sum_univ_add]
  rfl

lemma above_val {m : ℕ} (i : Fin (m+1)) (a : Fin m) :
    (i.succAbove a).val = if a.val < i.val then a.val else a.val+1 := by
  simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
  split <;> rfl

lemma left_first (h : n=j+p) (i) :
    (left h i).succAbove ∘ first h = first (inc₁ h) ∘ i.castSucc.succAbove := by
  funext a
  apply Fin.ext
  simp only [comp_apply,above_val,first,left,Fin.val_castSucc]

lemma left_last (h : n=j+p) (i) :
    (left h i).succAbove ∘ last h = last (inc₁ h) := by
  funext a
  apply Fin.ext
  simp only [comp_apply,above_val,last,left]
  split <;> omega

lemma right_first (h : n=j+p) (i) :
    (right h i).succAbove ∘ first h = first (inc₂ h) := by
  funext a
  apply Fin.ext
  simp only [comp_apply,above_val,first,right]
  split <;> omega

lemma right_last (h : n=j+p) (i) :
    (right h i).succAbove ∘ last h = last (inc₂ h) ∘ i.succ.succAbove := by
  funext a
  apply Fin.ext
  simp only [comp_apply,above_val,last,right,Fin.val_succ]
  split_ifs <;> omega

lemma first_end (h : n=j+p) :
    first (inc₁ h) ∘ (Fin.last (p+1)).succAbove = first (inc₂ h) := by
  rw [Fin.succAbove_last]
  rfl

lemma last_start (h : n=j+p) :
    last (inc₂ h) ∘ (0 : Fin (j+2)).succAbove = last (inc₁ h) := by
  rw [Fin.succAbove_zero]
  funext i
  apply Fin.ext
  simp only [last,comp_apply,Fin.val_succ]; omega
variable [TopologicalSpace E]

def part (s : Simplex n E) (v : Fin (j+1) → Fin (n+1)) := s.comp (vertexMap v)

lemma part_part (s : Simplex n E) (v : Fin (j+1) → Fin (n+1))
    (w : Fin (p+1) → Fin (j+1)) :
    part (part s v) w = part s (v ∘ w) := by
  apply ContinuousMap.ext
  exact fun x => congrArg s (_root_.stdSimplex.map_comp_apply w v x)

lemma part_face (s : Simplex (n+1) E) (i : Fin (n+2)) :
    simplexFace s i = part s i.succAbove := rfl
end

section
open Prism

section
variable {n : ℕ} [TopologicalSpace E]
variable {A B G : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup G] [Module ℚ G]

def eval (f : Simplex n E → A) : Chain n E →ₗ[ℚ] A := Finsupp.linearCombination ℚ f

@[simp] lemma eval_point (f : Simplex n E → A) (v : Simplex n E) :
    eval f (point v) = f v := by
  rw [eval,point,Finsupp.linearCombination_single,one_smul]

def cob (f : Simplex n E → A) (v : Simplex (n+1) E) : A :=
  ∑ i, (-1:ℚ)^i.val • f (simplexFace v i)

lemma cob_eq (f : Simplex n E → A) (v : Simplex (n+1) E) :
    cob f v = eval f (boundary n (point v)) := by
  simp [cob,boundary_point]

def join (h : n=j+p) (b : A →ₗ[ℚ] B →ₗ[ℚ] G)
    (φ : Simplex p E → A) (ψ : Simplex j E → B) (v : Simplex n E) :=
  b (φ (part v (first h))) (ψ (part v (last h)))

theorem leibniz (h : n=j+p) (b : A →ₗ[ℚ] B →ₗ[ℚ] G)
    (φ : Simplex p E → A) (ψ : Simplex j E → B) (v : Simplex (n+1) E) :
    cob (join h b φ ψ) v =
      join (inc₁ h) b (cob φ) ψ v + (-1:ℚ)^p • join (inc₂ h) b φ (cob ψ) v := by
  let L (i : Fin (p+2)) :=
    (-1:ℚ)^i.val • b (φ (simplexFace (part v (first (inc₁ h))) i))
      (ψ (part v (last (inc₁ h))))
  let R (i : Fin (j+2)) :=
    (-1:ℚ)^i.val • b (φ (part v (first (inc₂ h))))
      (ψ (simplexFace (part v (last (inc₂ h))) i))
  have l : join (inc₁ h) b (cob φ) ψ v = ∑ i, L i := by
    simp only [join,cob,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,L]
  have r : join (inc₂ h) b φ (cob ψ) v = ∑ i, R i := by
    simp only [join,cob,map_sum,map_smul,R]
  have edge : L (Fin.last (p+1)) = -((-1:ℚ)^p • R 0) := by
    simp only [L,R,part_face,part_part,first_end h,last_start h,Fin.val_last,Fin.val_zero,
      pow_zero,one_smul,pow_succ,mul_neg_one,neg_smul]
  have a (i : Fin (p+1)) : (-1:ℚ)^(left h i).val •
      join h b φ ψ (simplexFace v (left h i)) = L i.castSucc := by
    simp only [join,L,part_face,part_part,left_first,left_last,Fin.val_castSucc]
    rfl
  have d (i : Fin (j+1)) : (-1:ℚ)^(right h i).val •
      join h b φ ψ (simplexFace v (right h i)) = (-1:ℚ)^p • R i.succ := by
    have e : (right h i).val = p + i.succ.val := by simp only [right,Fin.val_succ]; omega
    simp only [join,R,part_face,part_part,right_first,right_last,e,pow_add,mul_smul]
  rw [cob,sum_split h,l,r,Fin.sum_univ_castSucc L,Fin.sum_univ_succ R,edge,smul_add,
    Finset.smul_sum]
  simp only [a,d]
  abel
end

section
variable {n : ℕ} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace D]
    {X : Set E} {Y : Set F} {φ : Simplex p E → ℚ}

def Cocy (X : Set E) (φ : Simplex p E → ℚ) :=
  ∀ v : Simplex (p+1) E, (∀ t, v t ∈ X) → cob φ v = 0

def pre (f : C(F,E)) (φ : Simplex p E → ℚ) (v : Simplex p F) := φ (f.comp v)

def clip (h : n=j+p) (φ : Simplex p E → ℚ) : Chain n E →ₗ[ℚ] Chain j E :=
  eval (join h (LinearMap.lsmul ℚ _) φ point)

lemma clip_point (h : n=j+p) (φ : Simplex p E → ℚ) (v : Simplex n E) :
    clip h φ (point v) = φ (part v (first h)) • point (part v (last h)) := by
  rw [clip,eval_point]; rfl

lemma clip_act (h : n=j+p) (φ : Simplex p E → ℚ) (g : C(F,E)) (c : Chain n F) :
    clip h φ (act n g c) = act j g (clip h (pre g φ) c) := by
  refine act_eq ((clip h φ).comp (act n g)) ((act j g).comp (clip h (pre g φ))) ?_
    (show ChainIn univ c from fun _ _ _ => mem_univ _)
  intro v _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,act_point,clip_point,clip_point,map_smul,act_point]
  rfl

lemma clip_inside (h : n=j+p) (φ : Simplex p E → ℚ) {c : Chain n E}
    (hc : ChainIn X c) : ChainIn X (clip h φ c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro v hv
  rw [map_smul,clip_point]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact point_allowed fun _ => hc v (Finsupp.mem_support_iff.mp hv) _

lemma clip_boundary (h : n=j+p) (z : Cocy X φ) {c : Chain (n+1) E}
    (hc : ChainIn X c) :
    clip h φ (boundary n c) = (-1:ℚ)^p • boundary j (clip (inc₂ h) φ c) := by
  refine act_eq ((clip h φ).comp (boundary n))
    ((-1:ℚ)^p • ((boundary j).comp (clip (inc₂ h) φ))) ?_ hc
  intro v hv
  rw [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.comp_apply,clip_point,map_smul,clip,
    ← cob_eq,leibniz]
  have a : cob φ (part v (first (inc₁ h))) = 0 := z _ (fun _ => hv _)
  have e (s : Simplex (j+1) E) : cob point s = boundary j (point s) := (boundary_point s).symm
  rw [join,a,map_zero,LinearMap.zero_apply,zero_add,join,e]
  rfl

theorem clip_cycle (h : n=j+p) (z : Cocy X φ) {c : Chain n E}
    (hc : ChainIn X c) (zc : IsCycle c) : IsCycle (clip h φ c) := by
  cases j with
  | zero => trivial
  | succ j =>
    cases n with
    | zero => omega
    | succ n =>
      change boundary n c = 0 at zc
      change boundary j _ = 0
      have e : n=j+p := by omega
      have a := clip_boundary e z hc
      rw [zc,map_zero] at a
      exact (smul_eq_zero.mp a.symm).resolve_left (pow_ne_zero p (by norm_num))
end
end

section
open Prism VerifiedStokes.SmoothReduction
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℚ F]
    {U : Set E} {n : ℕ}

lemma eval_fn (L : Chain n E →ₗ[ℚ] F) (c : Chain n E) :
    eval (fun v => L (point v)) c = L c := by
  refine act_eq (eval _) L ?_ (show ChainIn univ c from fun _ _ _ => mem_univ _)
  exact fun v _ => eval_point _ _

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
end R03Layer.Cap
end

noncomputable section

namespace R03Layer.Weighted

section
open OMA.S_wp_hodge_conjecture Set Function Prism
open VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863VertexRounding
open VerifiedStokes.W863RipsRealization
open VerifiedStokes.W863WordSubdivision hiding boundary
open scoped Classical Topology BigOperators
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set E} {Y : Set F} {j : ℕ} {s : ℝ}

lemma affine_fst (v : Word j (E × F)) (t : BarySimplex j) :
    (affineSimplex v t).1 = affineSimplex (Prod.fst ∘ v) t := by
  change LinearMap.fst ℝ E F (∑ i, t.val i • v i) = ∑ i, t.val i • (v i).1
  rw [map_sum]
  simp only [map_smul]
  rfl

lemma affine_snd (v : Word j (E × F)) (t : BarySimplex j) :
    (affineSimplex v t).2 = affineSimplex (Prod.snd ∘ v) t := by
  change LinearMap.snd ℝ E F (∑ i, t.val i • v i) = ∑ i, t.val i • (v i).2
  rw [map_sum]
  simp only [map_smul]
  rfl

def plot (f : E → F) (j : ℕ) : Words j E →ₗ[ℚ] Chain j (E × F) :=
  (draw j).comp (mapVertices (fun x => (x,f x)) j)

lemma plot_cycle (f : E → F) {c : Words j E} (h : Closed j c) :
    IsCycle (plot f j c) := draw_cycle (h.image _)

lemma plot_letter (f : E → F) (v : Word j E) :
    plot f j (letter v) = point (affineSimplex (fun i => (v i,f (v i)))) := by
  rw [plot,LinearMap.comp_apply,map_letter,draw_letter]
  rfl

lemma plot_fst (f : E → F) (g : C(E,F)) (c : Words j E) :
    act j (g.comp ⟨Prod.fst,continuous_fst⟩) (plot f j c) = act j g (draw j c) := by
  refine agree_words ((act j _).comp (plot f j)) ((act j g).comp (draw j)) ?_
  intro v _
  simp only [LinearMap.comp_apply,plot_letter,act_point,draw_letter]
  exact congrArg point (ContinuousMap.ext fun x => congrArg g (affine_fst _ x))

lemma plot_snd (f : E → F) (g : C(F,F)) (c : Words j E) :
    act j (g.comp ⟨Prod.snd,continuous_snd⟩) (plot f j c) =
      act j g (draw j (mapVertices f j c)) := by
  refine agree_words ((act j _).comp (plot f j))
    ((act j g).comp ((draw j).comp (mapVertices f j))) ?_
  intro v _
  simp only [LinearMap.comp_apply,plot_letter,act_point,map_letter,draw_letter]
  exact congrArg point (ContinuousMap.ext fun x => congrArg g (affine_snd _ x))

def stripSet (g : C(E,F)) (Y : Set F) (r : ℝ) :=
  {p : E × F | g p.1 ∈ Y ∧ dist p.2 (g p.1) < r}

lemma plot_support (f : E → F) (g : C(E,F)) (r : ℝ)
    (ctrl : ∀ x ∈ X, ∀ y, dist y x < s → g y ∈ Y ∧ dist (f x) (g y) < r)
    {c : Words j E} (hc : c ∈ chunks X s j) :
    ChainIn (stripSet g Y r) (plot f j c) := by
  apply allowed_iff.mp
  apply extend_words
  intro v hv
  have h := short_mem.mp hc _ hv
  rw [plot_letter]
  apply point_allowed
  intro t
  rw [stripSet,mem_setOf_eq,affine_fst,affine_snd]
  have k (i) := ctrl (v i) (h.1 i) _ (draw_close h t i)
  exact ⟨(k 0).1,dist_barycenter_lt (f ∘ v) t _ (fun i _ => (k i).2)⟩
end

section
open OMA.S_wp_hodge_conjecture Set Function Prism Metric
open VerifiedStokes.W863PrismCoordinates
open VerifiedStokes.W863WordSubdivision hiding boundary
open scoped Classical Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set E} {Y : Set F} {j : ℕ} {s : ℝ}

lemma Tube.graph (v : Tube Y) (g : C(E,F)) {b : Chain j (E × F)}
    (hb : ChainIn (stripSet g Y v.rad) b) (zb : IsCycle b) :
    Fills Y (act j (g.comp ⟨Prod.fst,continuous_fst⟩) b -
      act j (v.R.comp ⟨Prod.snd,continuous_snd⟩) b) := by
  let H := fun p : ℝ × E × F =>
    v.R (blend (min (max p.1 0) 1) (g p.2.1) p.2.2)
  have c : Continuous H := by unfold H blend; fun_prop
  refine graph_prism _ _ H (fun _ _ _ => c.continuousAt) ?_ ?_ ?_ hb zb
  · intro p hp
    simp [H,blend_zero,v.fix _ hp.1]
  · intro p _
    simp [H,blend_one]
  intro t p hp
  exact v.strip _ hp.1 _ hp.2 _ ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

lemma compact_close (cp : IsCompact X) (g : C(E,F)) {r : ℝ} (pos : 0 < r) :
    ∃ s > (0:ℝ), ∀ x ∈ X, ∀ y, dist y x < s → dist (g x) (g y) < r := by
  let U := {p : E × E | dist (g p.1) (g p.2) < r}
  have op : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have d : IsCompact ((fun x => (x,x)) '' X) := cp.image (by fun_prop)
  have sub : (fun x => (x,x)) '' X ⊆ U := by
    rintro _ ⟨x,_,rfl⟩
    exact (dist_self _).trans_lt pos
  obtain ⟨s,p,h⟩ := d.exists_thickening_subset_open op sub
  refine ⟨s,p,fun x hx y hy => ?_⟩
  have k : dist (x,y) (x,x) < s := by rw [Prod.dist_eq,dist_self,max_lt_iff]; exact ⟨p,hy⟩
  exact h (mem_thickening_iff.mpr ⟨(x,x),⟨x,hx,rfl⟩,k⟩)

theorem Tube.compare (u : Tube X) (v : Tube Y) (cp : IsCompact X)
    (f : E → F) (G : C(E,F)) (into : MapsTo G X Y) (eq : EqOn G f X) :
    ∃ s > (0:ℝ), ∀ j, ∀ c ∈ chunks X s j, Closed j c →
      Fills Y (act j G (u.real j c) - v.real j (mapVertices f j c)) := by
  let g := G.comp u.R
  obtain ⟨t,p,h⟩ := compact_close cp g v.pos
  let s := min t u.rad
  have ctrl : ∀ x ∈ X, ∀ y, dist y x < s → g y ∈ Y ∧ dist (f x) (g y) < v.rad := by
    intro x hx y hy
    have a := (lt_min_iff.mp hy)
    have e : g x = f x := by rw [show g x = G (u.R x) from rfl,u.fix _ hx,eq hx]
    exact ⟨into (u.land hx a.2),e ▸ h x hx y a.1⟩
  refine ⟨s,lt_min p u.pos,?_⟩
  intro j c hc z
  have a := v.graph g (plot_support f g _ ctrl hc) (plot_cycle f z)
  rw [plot_fst,plot_snd] at a
  have e : act j G (u.real j c) = act j g (draw j c) :=
    act_comp u.R G g (fun _ _ => rfl) (show ChainIn univ _ from fun _ _ _ => mem_univ _)
  rw [e]
  exact a
end
end R03Layer.Weighted
end

noncomputable section

namespace R03Layer.PD
open OMA.S_wp_hodge_conjecture Set Function Prism Weighted MV
open VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators Topology

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Projection

def HasTop (m : ℕ) (X : Set E) := ∃ c : Chain m E, ChainIn X c ∧ IsCycle c ∧ ¬ Fills X c

theorem fundamental_space (n : ℕ) : HasTop (2*n) (space n) := by
  cases n with
  | zero =>
    have hx : projPt (1 : Vec 0) ∈ space 0 := ⟨_,one_ne_zero,rfl⟩
    refine ⟨mark 0 _, mark_in _ hx, trivial, ?_⟩
    rintro ⟨b,_,e⟩
    have h := mass_zero_edge b
    rw [e,mass_mark] at h
    exact one_ne_zero h
  | succ n =>
    have h := (projective (space_smooth (n+1))).point _ (pole_mem n)
    rw [show 2*(n+1) = 2*n+1+1 by omega] at h ⊢
    obtain ⟨a,z,h,_⟩ := h.2
    obtain ⟨b,i,e⟩ := above_away (j:=2*n+1) (n:=n) (by omega)
      (c:=boundary (2*n+1) a) z.edge (isCycle_boundary _ _)
    refine ⟨a-b,minus z.inside (enlarge i diff_subset),?_,?_⟩
    · change boundary (2*n+1) (a-b) = 0
      rw [map_sub,e,sub_self]
    exact fun g => h ((Bounds.of_fills g).of_diff (Bounds.of_chain i))
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open VerifiedStokes.W863WordSubdivision hiding boundary

section
open VerifiedStokes.W863RegisteredSubdivision VerifiedStokes.W863SmallChains

theorem short (u : Tube U) {s : ℝ} (p : 0 < s) (hc : ChainIn U c)
    (zc : IsCycle c) :
    ∃ w : Words j E, w ∈ chunks U s j ∧ Closed j w ∧
      Fills U (c - u.real j (subdivide tip j w)) := by
  let t := min s (u.rad/2)
  have pt : 0 < t := lt_min p (half_pos u.pos)
  obtain ⟨m,h⟩ := eventually_diameter c pt
  let y := ((subdivision j)^[m]) c
  have iy : ChainIn U y := iterate_inside m c hc
  have zy : IsCycle y := iterate_cycle m c zc
  have w : vertices j y ∈ chunks U t j := vertices_small iy (h m le_rfl)
  have zw : Closed j (vertices j y) := vertices_cycle zy
  refine ⟨vertices j y,chunks_mono (Subset.refl _) (min_le_left _ _) w,zw,?_⟩
  have loop : Fills U (c-y) := iterate_filling m c hc zc
  have r := u.round iy zy (fun v hv x x' =>
    (h m le_rfl v hv x x').trans_le (min_le_right _ _))
  have le : t ≤ u.rad := (min_le_right _ _).trans (half_le_self u.pos.le)
  exact (loop.trans r).trans (u.correct le w zw)
end

section

theorem absolute_lift {A : Set F} {δ : ℕ} {f : F → E} {μ : E → Multiset F}
    (sys : System A X f δ μ) (cp : IsCompact A) (u : Tube A) (v : Tube X)
    (G : C(F,E)) (into : MapsTo G A X) (eq : EqOn G f A)
    (hc : ChainIn X c) (zc : IsCycle c) :
    ∃ d : Chain j F, ChainIn A d ∧ IsSmoothChain d ∧ IsCycle d ∧
      Fills X (act j G d - (δ:ℚ) • c) := by
  obtain ⟨r,pr,cmp⟩ := u.compare v cp f G into eq
  let ε := min r u.rad
  have pos : 0 < ε := lt_min pr u.pos
  obtain ⟨s,ps,L,_,hl,_,_⟩ := sys.adjacent j ε pos
  obtain ⟨w,hw,zw,back⟩ := short v ps hc zc
  have inc : points μ X ⊆ A := (sys.above (Subset.refl X)).trans inter_subset_left
  have hL : L w ∈ chunks A ε j := chunks_mono inc le_rfl (hl.range_mem (Subset.refl _) hw)
  have zL := hl.closed hw zw
  refine ⟨u.real j (L w),u.mem (min_le_right _ _) hL,u.regular _,u.cycle zL,?_⟩
  have h := cmp j (L w) (chunks_mono (Subset.refl _) (min_le_left _ _) hL) zL
  rw [hl.down_map hw,map_smul] at h
  have z := back.symm.scale (δ:ℚ)
  rw [smul_sub] at z
  exact h.trans z

theorem lift_nonzero {A : Set F} {δ : ℕ} {f : F → E} {μ : E → Multiset F}
    (sys : System A X f δ μ) (pos : 0 < δ) (cp : IsCompact A) (u : Tube A) (v : Tube X)
    (G : C(F,E)) (into : MapsTo G A X) (eq : EqOn G f A)
    (hc : ChainIn X c) (zc : IsCycle c) (nc : ¬ Fills X c) :
    ∃ d : Chain j F, ChainIn A d ∧ IsSmoothChain d ∧ IsCycle d ∧ ¬ Fills A d := by
  obtain ⟨d,i,s,z,h⟩ := absolute_lift sys cp u v G into eq hc zc
  refine ⟨d,i,s,z,fun b => nc ?_⟩
  have r := (h.symm.of_diff (b.act into)).scale (δ:ℚ)⁻¹
  rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr pos.ne')] at r
end
end

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Projection Transverse Morphism

theorem fundamental {d : ℕ} {A : Set (MatSpace n)} (sx : SmoothProj n d A) :
    ∃ a : Chain (2*d) (MatSpace n), ChainIn A a ∧ IsSmoothChain a ∧ IsCycle a ∧ ¬ Fills A a := by
  have sw : SmoothProj d 0 {projPt (1 : Vec d)} := Bi.smooth_point (space_alg d) ⟨_,one_ne_zero,rfl⟩
  obtain ⟨M,b⟩ := transverse sx sw
  obtain ⟨δ,g,_⟩ := geometric_degree sx
  obtain ⟨μ,h⟩ := weighted_projection sx b.base g
  obtain ⟨u⟩ := tube_exists sx
  obtain ⟨v⟩ := tube_exists (space_smooth d)
  obtain ⟨G,r⟩ := (lifts_linear M b.base).action sx
  have into := r.lands
  rw [image_eq sx b.base] at into
  obtain ⟨c,i,z,l⟩ := fundamental_space d
  exact lift_nonzero h g.1 (Tube.compact sx.1) u v G into r.agrees i z l
end
end R03Layer.PD
end

noncomputable section

namespace R03Layer.Cap
open OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863WordSubdivision hiding boundary
open Weighted Set Function
open scoped Classical BigOperators Topology
variable {D E F : Type} {j k p δ : ℕ} {s t r ε : ℝ}
open Prism
variable [NormedAddCommGroup E] {n : ℕ}

abbrev Rows (E : Type) [TopologicalSpace E] (n : ℕ) := Chain n E →ₗ[ℚ] ℂ

abbrev RatRows (E : Type) [TopologicalSpace E] (n : ℕ) := Chain n E →ₗ[ℚ] ℚ

def row {F : Type} [AddCommGroup F] [Module ℚ F]
    (f : Chain n E →ₗ[ℚ] F) (v : Simplex n E) := f (point v)

def Kills {F : Type} [AddCommGroup F] [Module ℚ F]
    (X : Set E) (f : Chain n E →ₗ[ℚ] F) :=
  ∀ c, ChainIn X c → f (boundary n c) = 0

lemma Kills.cocy {X : Set E} {f : RatRows E p} (h : Kills X f) : Cocy X (row f) := by
  intro v hv
  have a := h _ (allowed_iff.mp (point_allowed hv))
  simpa only [cob,row,boundary_point,map_sum,map_smul] using a

lemma Kills.fills {F : Type} [AddCommGroup F] [Module ℚ F] {X : Set E}
    {f : Chain p E →ₗ[ℚ] F} (h : Kills X f)
    {a : Chain p E} (ha : Fills X a) : f a = 0 := by
  obtain ⟨b,hb,rfl⟩ := ha
  exact h _ hb
end R03Layer.Cap
end

noncomputable section

namespace R03Layer.PD
open OMA.S_wp_hodge_conjecture Set Function Prism Weighted MV
open VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators Topology

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Cap

def edges (X U : Set E) (p : ℕ) : Submodule ℚ (Chain p E) where
  carrier := {a | Bounds X U a}
  zero_mem' := Bounds.of_chain (nil _ _)
  add_mem' := fun h k => Bounds.add h k
  smul_mem' := fun t _ h => Bounds.scale t h
end

section
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Cap Metric
variable {p : ℕ} {r s t ε : ℝ} {x : E} {A B : Chain m E}
variable {K : Set E}

structure Orientation (X : Set E) (A : Chain m E) : Prop where
  inside : ChainIn X A
  cycle : IsCycle A
  core : ∀ x ∈ X, ¬ Bounds X (X \ {x}) A
variable [NormedSpace ℝ E]
end

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

theorem oriented {d : ℕ} {V : Set (MatSpace n)} (sx : SmoothProj n d V) :
    ∃ a : Chain (2*d) (MatSpace n), IsSmoothChain a ∧ Orientation V a := by
  obtain ⟨a,i,s,z,l⟩ := fundamental sx
  exact ⟨a,s,i,z,(projective sx).all_points (Tube.compact sx.1) sx.2.1.2 i z l⟩
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Cap Metric
variable {p : ℕ} {r s t ε : ℝ} {x : E} {A B : Chain m E}
omit [NormedSpace ℝ E] in

section

def hit (h : m=j+p) (A : Chain m E) : RatRows E p →ₗ[ℚ] Chain j E where
  toFun q := clip h (row q) A
  map_add' q u := by
    rw [← expand A,map_sum,map_sum,map_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    simp only [map_smul,clip_point,row,LinearMap.add_apply,add_smul,smul_add]
  map_smul' t q := by
    rw [← expand A,map_sum,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [map_smul,clip_point,row,LinearMap.smul_apply,smul_eq_mul,smul_smul,
      RingHom.id_apply]
    rw [mul_left_comm]

lemma hit_apply (h : m=j+p) (A : Chain m E) (q : RatRows E p) :
    hit h A q = clip h (row q) A := rfl

lemma front_full (v : Simplex p E) :
    part v (Cap.first (j:=0) (p:=p) (zero_add _).symm) = v := by
  apply ContinuousMap.ext
  exact fun x => congrArg v (_root_.stdSimplex.map_id_apply x)

lemma mass_hit (A : Chain p E) (q : RatRows E p) :
    mass 0 (hit (j:=0) (zero_add _).symm A q) = q A := by
  rw [hit_apply,← expand A,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [map_smul,clip_point,row,front_full,mass_one,smul_eq_mul,mul_one]
end
end
end R03Layer.PD
end

noncomputable section

namespace R03Layer.Cap
open OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863WordSubdivision hiding boundary
open Weighted Set Function
open scoped Classical BigOperators Topology
variable {D E F : Type} {j k p δ : ℕ} {s t r ε : ℝ}
open Prism
variable [NormedAddCommGroup E] {n : ℕ} {X : Set E}
    {B : Type} [AddCommGroup B] [Module ℚ B]

lemma Kills.eq {f : Chain j E →ₗ[ℚ] B} (h : Kills X f) {x y : Chain j E}
    (k : Fills X (x-y)) : f x = f y := by
  have a := h.fills k
  rwa [map_sub,sub_eq_zero] at a
variable [NormedSpace ℝ E]
end R03Layer.Cap
end

noncomputable section

namespace R03Layer.Cap
open OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863WordSubdivision hiding boundary
open Weighted Set Function
open scoped Classical BigOperators Topology
variable {D E F : Type} {j k p δ : ℕ} {s t r ε : ℝ}
open Prism
variable {n : ℕ} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace D]
    {X : Set E} {Y : Set F} {Z : Set D} {φ : Simplex p E → ℚ}

def fst (F E : Type) [TopologicalSpace F] [TopologicalSpace E] : C(F × E,F) :=
  ⟨Prod.fst,continuous_fst⟩

def snd (F E : Type) [TopologicalSpace F] [TopologicalSpace E] : C(F × E,E) :=
  ⟨Prod.snd,continuous_snd⟩
end R03Layer.Cap
end

noncomputable section

namespace R03Layer.Bi
open OMA.S_wp_hodge_conjecture Set Function Filter Projection Morphism
open scoped Classical Topology BigOperators
variable {n m N k : ℕ} (e : Index n m N) {X : Set (HSpace n)} {Y : Set (HSpace m)}
    {z : Vec N}

lemma base_lands (ay : ProjAlg m Y) : MapsTo (base e) (pair e X Y) X := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rwa [base_tensor e x (trace_mem ay hy)]

lemma fibre_lands (ax : ProjAlg n X) : MapsTo (fibre e) (pair e X Y) Y := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rwa [fibre_tensor e y (trace_mem ax hx)]

def baseMap : C(HSpace N,HSpace n) := ⟨base e,(diff_base e).continuous⟩

def fibreMap : C(HSpace N,HSpace m) := ⟨fibre e,(diff_fibre e).continuous⟩
end R03Layer.Bi
end

noncomputable section

namespace R03Layer.Cp
open OMA.S_wp_hodge_conjecture Set Function Filter Module Metric
open Prism Weighted Cap PD VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X D S U V : Set E} {Y : Set F} {d n j p k m : ℕ}
    {q q' : RatRows E p} {c : Chain j E} {A : Chain m E}

section

def Null (X : Set E) (q : RatRows E p) :=
  ∀ c, ChainIn X c → IsCycle c → q c = 0

def Twin (X : Set E) (q r : RatRows E p) :=
  ∀ c, ChainIn X c → IsCycle c → q c = r c

lemma twin_sub : Twin X q q' ↔ Null X (q-q') := by
  simp only [Twin,Null,LinearMap.sub_apply,sub_eq_zero]

lemma cob_factor {f : RatRows E (p+1)} (h : Null X f) :
    ∃ r : RatRows E p, ∀ c, ChainIn X c → r (boundary p c) = f c := by
  obtain ⟨r,w⟩ := factor_through (allowed _ X) (boundary p) f (fun x l e =>
    h x (allowed_iff.mp l) e)
  exact ⟨r,fun _ i => w _ (allowed_iff.mpr i)⟩
end

section

lemma clip_cob (h : m=j+p) (q : RatRows E p) (A : Chain (m+1) E) :
    clip h (row q) (boundary m A) =
      clip (inc₁ h) (cob (row q)) A + (-1:ℚ)^p • boundary j (clip (inc₂ h) (row q) A) := by
  refine act_eq ((clip h (row q)).comp (boundary m))
    ((clip (inc₁ h) (cob (row q))) +
      (-1:ℚ)^p • ((boundary j).comp (clip (inc₂ h) (row q)))) ?_
      (show ChainIn univ A from fun _ _ _ => mem_univ _)
  intro v _
  rw [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    clip_point,clip_point,map_smul,clip,← cob_eq,leibniz]
  have e (s : Simplex (j+1) E) : cob point s = boundary j (point s) := (boundary_point s).symm
  rw [Cap.join,Cap.join,e]; rfl

lemma clip_same (h : m=j+p) {a b : Simplex p E → ℚ}
    (e : ∀ v, (∀ t, v t ∈ X) → a v = b v) (i : ChainIn X A) :
    clip h a A = clip h b A := by
  refine act_eq _ _ ?_ i
  intro v hv
  rw [clip_point,clip_point,e _ (fun t => hv _)]

lemma Null.cap (k : Null X q) (h : m=j+p) (i : ChainIn X A) (z : IsCycle A) :
    Fills X (hit h A q) := by
  cases p with
  | zero =>
    have e : hit h A q = 0 := by
      rw [hit_apply,← expand A,map_sum]
      apply Finset.sum_eq_zero
      intro v hv
      have l := i v (Finsupp.mem_support_iff.mp hv)
      rw [map_smul,clip_point,row,k _ (allowed_iff.mp (point_allowed (fun _ => l _))) trivial,
        zero_smul,smul_zero]
    rw [e]; exact Fills.zero _ _
  | succ p =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨r,l⟩ := cob_factor k
      have w : m=j+p := by omega
      have e : hit h A q = clip (inc₁ w) (cob (row r)) A := by
        apply clip_same _ _ i
        intro v hv
        rw [cob_eq]; unfold row; rw [eval_fn,l _ (allowed_iff.mp (point_allowed hv))]
      have b := clip_cob w r A
      change boundary m A = 0 at z
      rw [z,map_zero,← e] at b
      rw [eq_neg_of_add_eq_zero_left b.symm]
      exact ((show Fills X (boundary j (clip (inc₂ w) (row r) A)) from
        ⟨_,clip_inside _ _ i,rfl⟩).scale _).neg
end
end R03Layer.Cp
end

noncomputable section

namespace R03Layer.Hp
open OMA.S_wp_hodge_conjecture Set Function Filter Module Metric
open Cp Prism Weighted Cap PD VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X D S U V : Set E} {Y : Set F} {d n j p k m : ℕ}
    {q q' : RatRows E p} {u u' : RatRows E j} {v : RatRows E k} {c : Chain j E} {A : Chain m E}

section

def prod (h : m=j+p) (q : RatRows E p) (u : RatRows E j) : RatRows E m :=
  u.comp (clip h (row q))

lemma prod_apply (h : m=j+p) (q : RatRows E p) (u : RatRows E j) (a : Chain m E) :
    prod h q u a = u (hit h a q) := rfl

lemma closed (h : m=j+p) (a : Kills X q) (b : Kills X u) : Kills X (prod h q u) := by
  intro c i
  rw [prod,LinearMap.comp_apply,clip_boundary h a.cocy i,map_smul,b _ (clip_inside _ _ i),smul_zero]

lemma vanish_left (h : m=j+p) (a : Null X q) (b : Kills X u) : Null X (prod h q u) :=
  fun _ i z => b.fills (a.cap h i z)

lemma vanish_right (h : m=j+p) (a : Kills X q) (b : Null X u) : Null X (prod h q u) :=
  fun _ i z => b _ (clip_inside h _ i) (clip_cycle h a.cocy i z)

lemma closed_pull (g : C(F,E)) (s : MapsTo g Y X) (a : Kills X q) :
    Kills Y (q.comp (act p g)) := by
  intro c i
  rw [LinearMap.comp_apply,← act_boundary]
  exact a _ (act_in s i)

lemma null_pull (g : C(F,E)) (s : MapsTo g Y X) (a : Null X q) :
    Null Y (q.comp (act p g)) := fun _ i z => a _ (act_in s i) (act_cycle _ z)
end

section

lemma add_l (h : m=j+p) (q q' : RatRows E p) (u : RatRows E j) :
    prod h (q+q') u = prod h q u + prod h q' u := by
  apply LinearMap.ext; intro x
  rw [LinearMap.add_apply,prod_apply,map_add,map_add]; rfl

lemma smul_l (h : m=j+p) (s : ℚ) (q : RatRows E p) (u : RatRows E j) :
    prod h (s • q) u = s • prod h q u := by
  apply LinearMap.ext; intro x
  rw [LinearMap.smul_apply,prod_apply,map_smul,map_smul]; rfl
end

section
open Projection Transverse MV
open Moving (motion motion_point motion_at path_apply path_zero path_one)
variable {B : Set (HSpace n)} {b : Chain j (HSpace n)} {M : Transverse.Operator n d}
  {L : Vec d →ₗ[ℂ] Vec n}

def loops (X : Set E) (j : ℕ) : Submodule ℚ (Chain j E) where
  carrier := {a | Rel X ∅ a}
  zero_mem' := ⟨nil _ _,PD.supported (nil _ _)⟩
  add_mem' := by
    intro x y a b
    have t := Rel.sub (show Rel X ∅ x from a) (Rel.scale (-1) (show Rel X ∅ y from b))
    change PD.Rel X ∅ (x+y)
    simpa only [neg_one_smul,sub_neg_eq_add] using t
  smul_mem' := fun r _ a => Rel.scale r a

lemma in_loops : c ∈ loops X j ↔ ChainIn X c ∧ IsCycle c := Rel.iff_empty
variable {D' : Set (MatSpace n)}
end
end R03Layer.Hp
end

noncomputable section

namespace R03Layer.Ku
open OMA.S_wp_hodge_conjecture Set Function Filter Module Metric
open Prism Weighted Cap PD Cp Hp MV VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X D S U V : Set E} {Y : Set F} {d n j p k m : ℕ}

section

/-- A family of chains in all nonnegative degrees. There is no restriction on
the number of occupied degrees. Each chain separately has finite support. -/
abbrev Complexes (E : Type) [TopologicalSpace E] := (j : ℕ) → Chain j E
variable {a b c : Complexes E}

def edge : Complexes E →ₗ[ℚ] Complexes E where
  toFun a j := boundary j (a (j+1))
  map_add' a b := funext fun j => map_add (boundary j) (a (j+1)) (b (j+1))
  map_smul' r a := funext fun j => map_smul (boundary j) r (a (j+1))

lemma square (a : Complexes E) : edge (edge a) = 0 :=
  funext fun j => boundary_boundary j _

def Here (X : Set E) (a : Complexes E) := ∀ j, ChainIn X (a j)

lemma Here.mono (i : Here U a) (h : U ⊆ X) : Here X a := fun j => MV.enlarge (i j) h

lemma Here.add (i : Here X a) (l : Here X b) : Here X (a+b) := fun j => plus (i j) (l j)

lemma Here.sub (i : Here X a) (l : Here X b) : Here X (a-b) := fun j => minus (i j) (l j)

lemma Here.inf (i : Here U a) (l : Here V a) : Here (U ∩ V) a := fun j => overlap (i j) (l j)

lemma Here.neg (i : Here X a) : Here X (-a) := fun j => negative (i j)

lemma Here.edge (i : Here X a) : Here X (Ku.edge a) := fun j => MV.edge (i (j+1))

lemma zero (X : Set E) : Here X 0 := fun _ => nil _ _

lemma here_empty (i : Here ∅ a) : a = 0 := funext fun _ => inside_empty.mp (i _)

lemma cycles (z : edge a = 0) (j : ℕ) : IsCycle (a j) := by
  cases j with
  | zero => trivial
  | succ j => exact congrFun z j

lemma exact_family (h : ∀ j, Fills X (a j)) :
    ∃ b, Here X b ∧ edge b = a := by
  choose c i e using h
  let b : Complexes E := fun
    | 0 => 0
    | j+1 => c j
  refine ⟨b,?_,funext e⟩
  rintro (_|j)
  · exact nil _ _
  exact i j
end

section
variable {a b c : Complexes E}
open VerifiedStokes.W863RegisteredSubdivision

lemma part_degree (u : Opened X U) (v : Opened X V) (i : Here (U ∪ V) c)
    (ia : Here U a) (ib : Here V b) (z : edge c = a+b) (j : ℕ) :
    ∃ x y t, ChainIn U x ∧ ChainIn V y ∧ ChainIn (U ∪ V) t ∧ c j = x+y+boundary j t := by
  obtain ⟨l,x,y,k,m,e⟩ := PD.cut u v (i j)
  cases j with
  | zero =>
    have t := subdiv_rel l (Rel.iff_empty.mpr ⟨i 0,show IsCycle (c 0) from trivial⟩)
    obtain ⟨w,g,h⟩ := Bounds.iff_empty.mp t
    exact ⟨x,y,w,k,m,g,by rw [h,e]; abel⟩
  | succ j =>
    have w : boundary j (c (j+1)) = a j+b j := congrFun z j
    refine ⟨_,_,_,plus k (track_in l (ia j)),plus m (track_in l (ib j)),track_in l (i (j+1)),?_⟩
    rw [track_boundary,e,w,map_add]
    abel

lemma divide (u : Opened X U) (v : Opened X V) (i : Here (U ∪ V) c)
    (ia : Here U a) (ib : Here V b) (z : edge c = a+b) :
    ∃ x y t, Here U x ∧ Here V y ∧ Here (U ∪ V) t ∧ c = x+y+edge t := by
  choose x y w k m g e using part_degree u v i ia ib z
  let t : Complexes E := fun
    | 0 => 0
    | j+1 => w j
  refine ⟨x,y,t,k,m,?_,funext e⟩
  rintro (_|j)
  · exact nil _ _
  exact g j

lemma divide_cycle (u : Opened X U) (v : Opened X V) (i : Here (U ∪ V) c) (z : edge c = 0) :
    ∃ x y t, Here U x ∧ Here V y ∧ Here (U ∪ V) t ∧ c = x+y+edge t :=
  divide u v i (zero U) (zero V) (by rw [z,add_zero])
end

section
variable {I : Type}

abbrev Bundle (I E : Type) [TopologicalSpace E] := I → Complexes E
variable {b d' u v : Bundle I E}

def down : Bundle I E →ₗ[ℚ] Bundle I E where
  toFun b i := edge (b i)
  map_add' u v := funext fun i => map_add edge (u i) (v i)
  map_smul' t v := funext fun i => map_smul edge t (v i)

lemma twice (b : Bundle I E) : down (down b) = 0 := funext fun _ => square _

def On (X : Set E) (b : Bundle I E) := ∀ i, Here X (b i)

lemma On.mono (i : On U b) (h : U ⊆ X) : On X b := fun j => (i j).mono h

lemma On.add (i : On X b) (l : On X u) : On X (b+u) := fun j => (i j).add (l j)

lemma On.sub (i : On X b) (l : On X u) : On X (b-u) := fun j => (i j).sub (l j)

lemma On.inf (i : On U b) (l : On V b) : On (U ∩ V) b := fun j => (i j).inf (l j)

lemma On.down (i : On X b) : On X (Ku.down b) := fun j => (i j).edge

lemma on_zero (I : Type) (X : Set E) : On X (0 : Bundle I E) := fun _ => zero _

lemma on_empty (i : On ∅ b) : b = 0 := funext fun _ => here_empty (i _)

lemma split_bundle (l : Opened X U) (r : Opened X V) (k : On (U ∪ V) b)
    (s : On U u) (t : On V v) (z : down b = u+v) :
    ∃ x y w, On U x ∧ On V y ∧ On (U ∪ V) w ∧ b = x+y+down w := by
  choose x y w p q a e using fun i => divide l r (k i) (s i) (t i) (congrFun z i)
  exact ⟨x,y,w,p,q,a,funext e⟩

structure Map (I E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Y : Set F) where
  val : Complexes (E × F) →ₗ[ℚ] Bundle I E
  inside : ∀ {X a}, Here (X ×ˢ Y) a → On X (val a)
  comm : ∀ {X a}, Here (X ×ˢ Y) a → val (edge a) = down (val a)

def Exact (P : Map I E F Y) (X : Set E) := ∀ a b, Here (X ×ˢ Y) a → On X b →
  edge a = 0 → P.val a = down b →
    ∃ c d, Here (X ×ˢ Y) c ∧ On X d ∧ a = edge c ∧ b = P.val c + down d
end

section
variable {I : Type} {P : Map I E F Y} {a c x y : Complexes (E × F)} {b d' u v : Bundle I E}

section

lemma prod_inter (U V : Set E) (Y : Set F) :
    U ×ˢ Y ∩ V ×ˢ Y = (U ∩ V) ×ˢ Y := by ext; simp; tauto

lemma prod_union (U V : Set E) (Y : Set F) :
    U ×ˢ Y ∪ V ×ˢ Y = (U ∪ V) ×ˢ Y := by ext; simp

lemma prod_open (h : Opened X U) (Y : Set F) : Opened (X ×ˢ Y) (U ×ˢ Y) := by
  obtain ⟨O,l,rfl⟩ := h
  exact ⟨Prod.fst ⁻¹' O,l.preimage continuous_fst,by ext; simp; tauto⟩

lemma correct (mid : Exact P (U ∩ V)) (ix : Here (U ×ˢ Y) x) (iy : Here (V ×ˢ Y) y)
    (iu : On U u) (iv : On V v) (z : edge x + edge y = 0)
    (f : P.val x + P.val y = down u + down v) :
    ∃ c d, Here ((U ∩ V) ×ˢ Y) c ∧ On (U ∩ V) d ∧
      edge x = edge c ∧ P.val x - down u = P.val c + down d := by
  apply mid
  · rw [← prod_inter]
    apply ix.edge.inf
    rw [eq_neg_of_add_eq_zero_left z]; exact iy.edge.neg
  · apply ((P.inside ix).sub iu.down).inf
    rw [show P.val x - down u = down v - P.val y by linear_combination (norm := abel) f]
    exact iv.down.sub (P.inside iy)
  · exact square _
  rw [P.comm ix,map_sub,twice,sub_zero]

lemma together (l : Exact P U) (r : Exact P V) (mid : Exact P (U ∩ V))
    (ix : Here (U ×ˢ Y) x) (iy : Here (V ×ˢ Y) y) (iu : On U u) (iv : On V v)
    (z : edge x + edge y = 0) (f : P.val x + P.val y = down u + down v) :
    ∃ c d, Here ((U ∪ V) ×ˢ Y) c ∧ On (U ∪ V) d ∧
      x+y = edge c ∧ u+v = P.val c + down d := by
  obtain ⟨c,d,g,w,e,k⟩ := correct mid ix iy iu iv z f
  rw [← prod_inter] at g
  obtain ⟨a,b,i,t,p,q⟩ := l _ _ (ix.sub (g.mono inter_subset_left))
    (iu.add (w.mono inter_subset_left)) (by rw [map_sub,e,sub_self])
    (by rw [map_sub,map_add]; linear_combination (norm := abel) k)
  obtain ⟨a',b',i',t',p',q'⟩ := r _ _ (iy.add (g.mono inter_subset_right))
    (iv.sub (w.mono inter_subset_right)) (by rw [map_add,← e,add_comm,z])
    (by rw [map_add,map_sub]; linear_combination (norm := abel) f - k)
  rw [← prod_union]
  refine ⟨_,_,(i.mono subset_union_left).add (i'.mono subset_union_right),
    (t.mono subset_union_left).add (t'.mono subset_union_right),?_,?_⟩
  · rw [map_add,← p,← p']; abel
  rw [map_add,map_add]; linear_combination (norm := abel) q + q'
end

section

theorem glue (o : Opened X U) (s : Opened X V) (l : Exact P U) (r : Exact P V)
    (mid : Exact P (U ∩ V)) : Exact P (U ∪ V) := by
  intro a b i k z e
  have iz : Here (U ×ˢ Y ∪ V ×ˢ Y) a := by rw [prod_union]; exact i
  obtain ⟨x,y,t,ix,iy,it,h⟩ := divide_cycle (prod_open o Y) (prod_open s Y) iz z
  rw [prod_union] at it
  rw [h,map_add,map_add,square,add_zero] at z
  rw [h,map_add,map_add,P.comm it] at e
  obtain ⟨u,v,w,iu,iv,iw,f⟩ := split_bundle o s (k.sub (P.inside it))
    (P.inside ix) (P.inside iy) (by rw [map_sub,← e,add_sub_cancel_right])
  have e' := (eq_sub_iff_add_eq.mpr e)
  have af := congrArg down f
  rw [map_add,map_add,twice,add_zero,map_sub] at af
  obtain ⟨c,d,g,j,m,q⟩ := together l r mid ix iy iu iv z (e'.trans af)
  refine ⟨_,_,g.add it,j.add iw,?_,?_⟩
  · rw [map_add,← m,h]
  rw [map_add,map_add]
  linear_combination (norm := abel) f + q

lemma empty (P : Map I E F Y) : Exact P ∅ := by
  intro a b i k _ _
  rw [empty_prod] at i
  exact ⟨0,0,zero _,on_zero _ _,by rw [here_empty i,map_zero],
    by rw [on_empty k,map_zero,map_zero,add_zero]⟩
end
end

section

def modB (X : Set E) (p : ℕ) := (PD.edges X ∅ p).mkQ

def quotient (X : Set E) (p : ℕ) := (modB X p).comp (loops X p).subtype

lemma modB_zero {c : Chain p E} : modB X p c = 0 ↔ Fills X c :=
  (Submodule.Quotient.mk_eq_zero _).trans Bounds.iff_empty

lemma modB_closed (X : Set E) (p : ℕ) : Kills X (modB X p) :=
  fun _ i => modB_zero.mpr ⟨_,i,rfl⟩
variable {B : Set (MatSpace n)}

theorem finite (s : SmoothProj n d B) (j : ℕ) :
    Module.Finite ℚ (LinearMap.range (quotient B j)) := by
  obtain ⟨T,h⟩ := VerifiedStokes.SmoothReduction.finite_reps s j
  let q := modB B j
  let atom := fun t : ↥T => q (Finsupp.single t.val 1)
  let W := Submodule.span ℚ (Set.range atom)
  let : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range atom)
  have le : LinearMap.range (quotient B j) ≤ W := by
    rintro _ ⟨c,rfl⟩
    obtain ⟨i,z⟩ := in_loops.mp c.property
    obtain ⟨v,t,_,_,_,b,y,_,e⟩ := h _ i z
    change q c.val ∈ W
    rw [(modB_closed B j).eq (show Fills B (c.val - v) from ⟨b,y,e⟩),
      VerifiedStokes.W863PrismSupport.sum_on_support]
    apply W.sum_mem
    intro f hf
    have l : q (Finsupp.single f 1) ∈ W := Submodule.subset_span
      (s:=Set.range atom) ⟨⟨f,t hf⟩,rfl⟩
    simpa only [← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one] using W.smul_mem (v f) l
  exact Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

structure DualFrame (Y : Set F) (p : ℕ) where
  size : ℕ
  q : Fin size → RatRows F p
  closed : ∀ i, Kills Y (q i)
  read : ∀ c, ChainIn Y c → IsCycle c → (∀ i, q i c = 0) → Fills Y c
  write : ∀ z : Fin size → ℚ, ∃ c, ChainIn Y c ∧ IsCycle c ∧ ∀ i, q i c = z i

lemma frame (h : Module.Finite ℚ (LinearMap.range (quotient Y p))) :
    Nonempty (DualFrame Y p) := by
  let R := quotient Y p
  let T := (Module.finBasis ℚ (LinearMap.range R)).equivFun
  obtain ⟨f,e⟩ := T.toLinearMap.exists_extend
  let q := fun i => (LinearMap.proj i).comp (f.comp (modB Y p))
  have eq (c : ↥(loops Y p)) (i) : q i c.val = T (R.rangeRestrict c) i :=
    congrFun (LinearMap.congr_fun e (R.rangeRestrict c)) i
  refine ⟨⟨_,q,?_,?_,?_⟩⟩
  · intro i c m
    change f (modB Y p (boundary p c)) i = 0
    rw [modB_closed _ _ _ m,map_zero]; rfl
  · intro c i z v
    let a : ↥(loops Y p) := ⟨c,in_loops.mpr ⟨i,z⟩⟩
    have u : T (R.rangeRestrict a) = 0 := funext fun j => (eq a j).symm.trans (v j)
    exact modB_zero.mp (congrArg Subtype.val ((T.map_eq_zero_iff).mp u))
  intro z
  obtain ⟨a,g⟩ := (LinearMap.range_eq_top.mp R.range_rangeRestrict) (T.symm z)
  obtain ⟨i,l⟩ := in_loops.mp a.property
  exact ⟨_,i,l,fun j => (eq a j).trans (congrFun ((congrArg T g).trans (T.apply_symm_apply z)) j)⟩
end

section

abbrev Frames (Y : Set F) := ∀ p, DualFrame Y p

abbrev Ix (T : Frames Y) := Σ p : ℕ, Fin (T p).size
variable {T : Frames Y}

lemma frame_exists {B : Set (MatSpace n)} (s : SmoothProj n d B) : Nonempty (Frames B) :=
  ⟨fun j => Classical.choice (frame (finite s j))⟩

lemma left_in (X : Set E) (Y : Set F) : MapsTo (Cap.fst E F) (X ×ˢ Y) X :=
  fun _ m => m.1

lemma right_in (X : Set E) (Y : Set F) : MapsTo (Cap.snd E F) (X ×ˢ Y) Y :=
  fun _ m => m.2

def vertical (E : Type) [NormedAddCommGroup E] (T : Frames Y) (p : ℕ) (i : Fin (T p).size) :=
  ((T p).q i).comp (act p (Cap.snd E F))

lemma vertical_closed (X : Set E) (T : Frames Y) (p : ℕ) (i : Fin (T p).size) :
    Kills (X ×ˢ Y) (vertical E T p i) :=
  closed_pull _ (right_in X Y) ((T p).closed i)

def component (T : Frames Y) (p j : ℕ) (i : Fin (T p).size) :
    Chain (p+j) (E × F) →ₗ[ℚ] Chain j E :=
  (-1:ℚ)^(p*j) • (act j (Cap.fst E F)).comp
    (clip (Nat.add_comm p j) (row (vertical E T p i)))

lemma component_at (p j : ℕ) (i : Fin (T p).size) (c : Chain (p+j) (E × F)) :
    component T p j i c = (-1:ℚ)^(p*j) • act j (Cap.fst E F)
      (clip (Nat.add_comm p j) (row (vertical E T p i)) c) := rfl

lemma component_edge {a : Chain (p+j+1) (E × F)} (i : Fin (T p).size)
    (h : ChainIn (X ×ˢ Y) a) :
    component T p j i (boundary (p+j) a) = boundary j (component T p (j+1) i a) := by
  rw [component_at,component_at,clip_boundary _ (vertical_closed X T p i).cocy h,
    map_smul,← act_boundary,map_smul,smul_smul,Nat.mul_succ,pow_add]

def assemble (E : Type) [NormedAddCommGroup E] (T : Frames Y) :
    Complexes (E × F) →ₗ[ℚ] Bundle (Ix T) E where
  toFun a i j := component T i.1 j i.2 (a (i.1+j))
  map_add' a b := funext fun i => funext fun j =>
    map_add (component T i.1 j i.2) (a (i.1+j)) (b (i.1+j))
  map_smul' t a := funext fun i => funext fun j =>
    map_smul (component T i.1 j i.2) t (a (i.1+j))

def project (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (T : Frames Y) :
    Map (Ix T) E F Y where
  val := assemble E T
  inside := by
    intro X a u i j
    exact PD.scale _ (act_in (left_in X Y) (clip_inside _ _ (u (i.1+j))))
  comm := fun h => funext fun i => funext fun j => component_edge i.2 (h (i.1+j+1))
end

section
variable {T : Frames Y} {a : Complexes (E × F)} {b : Bundle (Ix T) E} {x : E}

section

lemma mass_act (f : C(E,F)) (c : Chain j E) : mass j (act j f c) = mass j c := by
  rw [← expand c,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,map_smul,map_smul,act_point,mass_one,mass_one]

lemma mass_projection (a : Complexes (E × F)) (p : ℕ) (i : Fin (T p).size) :
    mass 0 ((project E T).val a ⟨p,i⟩ 0) = (T p).q i (act p (Cap.snd E F) (a p)) := by
  change mass 0 (component T p 0 i (a (p+0))) = _
  rw [component_at,mul_zero,pow_zero,one_smul,mass_act]
  exact mass_hit _ (vertical E T p i)

lemma read_projection (ha : Here (X ×ˢ Y) a) (za : edge a = 0)
    (e : (project E T).val a = down b) (p : ℕ) :
    Fills Y (act p (Cap.snd E F) (a p)) := by
  apply (T p).read _ (act_in (right_in X Y) (ha p)) (act_cycle _ (cycles za p))
  intro i
  rw [← mass_projection,e]
  exact mass_zero_edge _

lemma convex_fill (v : Convex ℝ X) (m : x ∈ X) {c : Chain j E}
    (i : ChainIn X c) (z : IsCycle c) (massless : j = 0 → mass j c = 0) : Fills X c := by
  let f := ContinuousMap.const E x
  apply Bounds.iff_empty.mp
  apply (straight f (empty_subset X) (PD.Rel.iff_empty.mpr ⟨i,z⟩) ?_ (by simp)).of_diff
  · by_cases h : j = 0
    · rw [show act j f c = 0 by unfold f; rw [const_act,massless h,zero_smul]]
      exact Bounds.of_chain (nil _ _)
    exact Bounds.of_fills (point_fill m (act_in (f:=f) (fun _ _ => mem_singleton x) i)
      (act_cycle f z) (Nat.pos_of_ne_zero h))
  intro t ht y hy
  exact v hy m (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
end

section

def atLeft (x : E) (F : Type) [NormedAddCommGroup F] : C(F,E×F) :=
  ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩

lemma atLeft_in (m : x ∈ X) (Y : Set F) : MapsTo (atLeft x F) Y (X ×ˢ Y) :=
  fun _ h => ⟨m,h⟩

lemma convex_product (v : Convex ℝ X) (m : x ∈ X) {c : Chain j (E × F)}
    (i : ChainIn (X ×ˢ Y) c) (z : IsCycle c)
    (fill : Fills Y (act j (Cap.snd E F) c)) : Fills (X ×ˢ Y) c := by
  let f := (atLeft x F).comp (Cap.snd E F)
  apply Bounds.iff_empty.mp
  apply (straight f (empty_subset _) (PD.Rel.iff_empty.mpr ⟨i,z⟩) ?_ (by simp)).of_diff
  · have e := (Bounds.iff_empty.mpr fill).act (atLeft_in m Y)
      (D:=∅) (by simp)
    rwa [act_comp _ _ f (fun _ _ => rfl) i] at e
  intro t ht y hy
  refine ⟨v hy.1 m (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _),?_⟩
  change (1-t) • y.2 + t • y.2 ∈ Y
  rw [← add_smul,sub_add_cancel,one_smul]; exact hy.2

lemma write_projection (T : Frames Y) (m : x ∈ X) (b : Bundle (Ix T) E) :
    ∃ a, Here (X ×ˢ Y) a ∧ edge a = 0 ∧
      ∀ i, mass 0 ((project E T).val a i 0) = mass 0 (b i 0) := by
  choose c h z e using fun p => (T p).write (fun i => mass 0 (b ⟨p,i⟩ 0))
  let a := fun p => act p (atLeft x F) (c p)
  refine ⟨a,fun p => act_in (atLeft_in m Y) (h p),funext (fun j => ?_),?_⟩
  · exact act_cycle (atLeft x F) (z (j+1))
  rintro ⟨p,i⟩
  rw [mass_projection]
  unfold a
  rw [act_comp _ _ (ContinuousMap.id F) (fun _ _ => rfl) (h p),act_id,e]
end

section

lemma exact_frame (v : Convex ℝ X) (m : x ∈ X)
    (ib : On X b) (z : down b = 0) :
    ∃ a d, Here (X ×ˢ Y) a ∧ On X d ∧ edge a = 0 ∧ b = (project E T).val a + down d := by
  obtain ⟨c,i,t,e⟩ := write_projection T m b
  have k := ib.sub ((project E T).inside i)
  have l : down (b - (project E T).val c) = 0 := by
    rw [map_sub,z,← (project E T).comm i,t,map_zero,sub_zero]
  have h (s : Ix T) (j : ℕ) : Fills X ((b - (project E T).val c) s j) := by
    apply convex_fill v m (k s j) (cycles (congrFun l s) j)
    intro q
    subst j
    rw [Pi.sub_apply,Pi.sub_apply,map_sub,e,sub_self]
  choose d u w using fun s => exact_family (h s)
  exact ⟨c,d,i,u,t,(sub_eq_iff_eq_add'.mp (funext w : down d = b - (project E T).val c).symm)⟩

theorem convex_exact (T : Frames Y) (v : Convex ℝ X) : Exact (project E T) X := by
  rcases X.eq_empty_or_nonempty with e|⟨x,m⟩
  · subst X; apply empty
  intro a b i k z h
  obtain ⟨c,w,e⟩ := exact_family fun j => convex_product v m (i j) (cycles z j)
    (read_projection i z h j)
  have f : down (b - (project E T).val c) = 0 := by
    rw [map_sub,← h,← (project E T).comm w,e,sub_self]
  obtain ⟨a',d,u,y,t,q⟩ := exact_frame v m (k.sub ((project E T).inside w)) f
  refine ⟨_,d,w.add u,y,?_,?_⟩
  · rw [map_add,e,t,add_zero]
  rw [map_add,sub_eq_iff_eq_add'.mp q,add_assoc]
end
end

section

lemma finite_convex {I : Type} (T : Frames Y) (G : I → Set E)
    (o : ∀ i, IsOpen (G i)) (v : ∀ i, Convex ℝ (G i)) (S : Finset I) :
    Exact (project E T) (⋃ i ∈ S, G i) := by
  induction S using Finset.induction_on generalizing G with
  | empty => simpa using (empty (project E T))
  | @insert i S _ ih =>
    rw [Finset.set_biUnion_insert]
    apply glue (Opened.abs (o i)) (Opened.abs (isOpen_biUnion (fun j _ => o j)))
      (convex_exact T (v i)) (ih G o v)
    simp only [inter_iUnion]
    exact ih (fun j => G i ∩ G j) (fun j => (o i).inter (o j)) (fun j => (v i).inter (v j))

lemma cover (T : Frames Y) (u : Tube X) (h : IsCompact X) :
    ∃ U, X ⊆ U ∧ MapsTo u.R U X ∧ Exact (project E T) U := by
  let G := fun x : X => ball x.val u.rad
  obtain ⟨S,l⟩ := h.elim_finite_subcover G (fun _ => isOpen_ball)
    (fun x m => mem_iUnion.mpr ⟨⟨x,m⟩, mem_ball_self u.pos⟩)
  refine ⟨_,l,?_,finite_convex T G (fun _ => isOpen_ball) (fun _ => convex_ball _ _) S⟩
  intro x m
  obtain ⟨a,_,b⟩ := mem_iUnion₂.mp m
  exact u.land a.property b
end

section
variable {I : Type} {T : Frames Y} {f : C(E,E)} {a : Complexes E} {b : Bundle I E}

def along (f : C(E,E)) (a : Complexes E) : Complexes E := fun p => act p f (a p)

def carryAll (f : C(E,E)) (b : Bundle I E) : Bundle I E := fun i => along f (b i)

def actLeft (f : C(E,E)) (F : Type) [NormedAddCommGroup F] :=
  f.prodMap (ContinuousMap.id F)

lemma along_here (l : MapsTo f X U) (i : Here X a) : Here U (along f a) :=
  fun j => act_in l (i j)

lemma along_on (l : MapsTo f X U) (i : On X b) : On U (carryAll f b) :=
  fun j => along_here l (i j)

lemma along_eq (e : ∀ x ∈ X, f x = x) (i : Here X a) : along f a = a := by
  funext j
  simpa only [along,act_id] using act_back (ContinuousMap.id E) f e (i j)

lemma carry_eq (e : ∀ x ∈ X, f x = x) (i : On X b) : carryAll f b = b :=
  funext fun j => along_eq e (i j)

lemma along_edge (f : C(E,E)) (a : Complexes E) : along f (edge a) = edge (along f a) :=
  funext fun j => (act_boundary f (a (j+1))).symm

lemma carry_down (f : C(E,E)) (b : Bundle I E) : carryAll f (down b) = down (carryAll f b) :=
  funext fun _ => along_edge _ _

lemma carry_add (f : C(E,E)) (b c : Bundle I E) :
    carryAll f (b+c) = carryAll f b + carryAll f c :=
  funext fun i => funext fun j => map_add (act j f) (b i j) (c i j)

lemma vertical_pre (f : C(E,E)) (i : Fin (T p).size) :
    pre (actLeft f F) (row (vertical E T p i)) = row (vertical E T p i) := by
  funext s
  simp only [pre,row,vertical,LinearMap.comp_apply,act_point]
  rfl

lemma along_component (f : C(E,E)) (i : Fin (T p).size) (c : Chain (p+j) (E × F)) :
    component T p j i (act _ (actLeft f F) c) = act j f (component T p j i c) := by
  rw [component_at,component_at,clip_act,vertical_pre,map_smul]
  rw [act_comp (actLeft f F) (Cap.fst E F) (f.comp (Cap.fst E F))
    (fun _ _ => rfl) (every _),act_comp (Cap.fst E F) f (f.comp (Cap.fst E F))
    (fun _ _ => rfl) (every _)]

lemma along_project (T : Frames Y) (f : C(E,E)) (a : Complexes (E × F)) :
    (project E T).val (along (actLeft f F) a) = carryAll f ((project E T).val a) :=
  funext fun i => funext fun _ => along_component f i.2 _
end

section

lemma retract_exact (T : Frames Y) (f : C(E,E)) (i : X ⊆ U) (l : MapsTo f U X)
    (e : ∀ x ∈ X, f x = x) (ex : Exact (project E T) U) : Exact (project E T) X := by
  intro a b u v z h
  obtain ⟨c,d,w,j,k,t⟩ := ex a b (u.mono (Set.prod_mono i Subset.rfl)) (v.mono i) z h
  have lp : MapsTo (actLeft f F) (U ×ˢ Y) (X ×ˢ Y) := fun _ m => ⟨l m.1,m.2⟩
  have idp : ∀ x ∈ X ×ˢ Y, actLeft f F x = x := fun _ m => Prod.ext (e _ m.1) rfl
  refine ⟨_,_,along_here lp w,along_on l j,?_,?_⟩
  · rw [← along_edge,← k,along_eq idp u]
  rw [along_project,← carry_down,← carry_add,← t,carry_eq e v]

theorem split (T : Frames Y) {B : Set (MatSpace n)} (s : SmoothProj n d B) :
    Exact (project (MatSpace n) T) B := by
  obtain ⟨u⟩ := tube_exists s
  obtain ⟨_,l,k,e⟩ := cover T u (Tube.compact s.1)
  exact retract_exact T u.R l k u.fix e
end

section
variable {T : Frames Y} {a : Complexes (E × F)} {b : Bundle (Ix T) E} {x : E}

section

lemma inject (ex : Exact (project E T) X) (i : Here (X ×ˢ Y) a)
    (z : edge a = 0) (w : ∀ s j, Fills X ((project E T).val a s j)) (m : ℕ) :
    Fills (X ×ˢ Y) (a m) := by
  choose b k e using fun s => exact_family (w s)
  obtain ⟨c,_,l,_,g,_⟩ := ex a b i k z (funext e).symm
  exact ⟨_,l (m+1),congrFun g.symm m⟩

lemma surject (ex : Exact (project E T) X) (i : On X b) (z : down b = 0) :
    ∃ a, Here (X ×ˢ Y) a ∧ edge a = 0 ∧
      ∀ s j, Fills X (b s j - (project E T).val a s j) := by
  obtain ⟨a,d,u,v,e,r⟩ := ex 0 b (zero _) i (map_zero _) ((map_zero _).trans z.symm)
  refine ⟨a,u,e.symm,fun s j => ⟨_,v s (j+1),?_⟩⟩
  exact congrFun (congrFun (sub_eq_iff_eq_add'.mpr r).symm s) j

lemma focus {c : Chain m E} (i : ChainIn X c) (z : IsCycle c) :
    ∃ a : Complexes E, Here X a ∧ edge a = 0 ∧ a m = c ∧ ∀ j, j ≠ m → a j = 0 := by
  have e (j : ℕ) : ∃ y : Chain j E, ChainIn X y ∧ IsCycle y ∧
      (∀ h : m = j, h ▸ c = y) ∧ (j ≠ m → y = 0) := by
    by_cases q : m = j
    · subst j; exact ⟨c,i,z,fun _ => rfl,fun l => (l rfl).elim⟩
    exact ⟨0,nil _ _,by cases j with | zero => trivial | succ j => exact map_zero (boundary j),
      fun l => (q l).elim,fun _ => rfl⟩
  choose a u w t r using e
  exact ⟨a,u,funext (fun j => w (j+1)),(t m rfl).symm,r⟩
end

section

/-- Right factor first, following the cap convention. -/
def tensor (h : m=p+j) (q : RatRows F p) (u : RatRows E j) : RatRows (E × F) m :=
  Hp.prod (h.trans (Nat.add_comm p j))
    (q.comp (act p (Cap.snd E F))) (u.comp (act j (Cap.fst E F)))

lemma tensor_closed (h : m=p+j) {q : RatRows F p} {u : RatRows E j}
    (a : Kills Y q) (b : Kills X u) : Kills (X ×ˢ Y) (tensor h q u) :=
  Hp.closed _ (closed_pull _ (right_in X Y) a) (closed_pull _ (left_in X Y) b)

lemma read_component (a : Complexes (E × F)) (h : m=p+j) (i : Fin (T p).size)
    (u : RatRows E j) :
    u ((project E T).val a ⟨p,i⟩ j) = (-1:ℚ)^(p*j) * tensor h ((T p).q i) u (a m) := by
  subst m
  change u (component T p j i (a (p+j))) = _
  rw [component_at,map_smul]
  rfl
variable {L : Frames X}

/-- In each total degree all the tensor rows separate homology. -/
lemma tensor_read (L : Frames X) (ex : Exact (project E T) X) {c : Chain m (E × F)}
    (i : ChainIn (X ×ˢ Y) c) (z : IsCycle c)
    (r : ∀ p j, ∀ h : m=p+j, ∀ f g, tensor h ((T p).q f) ((L j).q g) c = 0) :
    Fills (X ×ˢ Y) c := by
  obtain ⟨a,ia,za,e,off⟩ := focus i z
  rw [← e]
  apply inject ex ia za
  rintro ⟨p,f⟩ j
  have l : down ((project E T).val a) = 0 := by
    rw [← (project E T).comm ia,za,map_zero]
  apply (L j).read _ ((project E T).inside ia _ _) (cycles (congrFun l _) j)
  intro g
  by_cases h : m=p+j
  · rw [read_component a h,e,r,mul_zero]
  rw [read_component a (m:=p+j) rfl,off _ (Ne.symm h),map_zero,mul_zero]
end

section

lemma on_write (L : Frames X)
    (w : ∀ _s : Ix T, ∀ j, Fin (L j).size → ℚ) :
    ∃ b : Bundle (Ix T) E, On X b ∧ down b = 0 ∧
      ∀ s j g, (L j).q g (b s j) = w s j g := by
  choose c i z e using fun s j => (L j).write (w s j)
  exact ⟨c,i,funext fun s => funext fun j => z s (j+1),e⟩

lemma tensor_write (L : Frames X) (ex : Exact (project E T) X)
    (w : ∀ p j, m=p+j → Fin (T p).size → Fin (L j).size → ℚ) :
    ∃ c : Chain m (E × F), ChainIn (X ×ˢ Y) c ∧ IsCycle c ∧
      ∀ p j, ∀ h : m=p+j, ∀ f g, tensor h ((T p).q f) ((L j).q g) c = w p j h f g := by
  obtain ⟨v,k,z,e⟩ := on_write (T:=T) L (fun s j g =>
    if l : m=s.1+j then (-1:ℚ)^(s.1*j) * w s.1 j l s.2 g else 0)
  obtain ⟨u,i,y,r⟩ := surject ex k z
  refine ⟨_,i m,cycles y m,?_⟩
  intro p j l f g
  have a := ((L j).closed g).eq (r ⟨p,f⟩ j)
  rw [read_component u l,e] at a
  simp only [dif_pos l] at a
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero' ℚ))) a.symm
end
end

section
variable {L : Frames X} {T : Frames Y}

lemma coordinates {ι : Type} [Fintype ι] {q : ι → RatRows E m}
    (read : ∀ c, ChainIn X c → IsCycle c → (∀ i, q i c = 0) → Fills X c)
    {u : RatRows E m} (k : Kills X u) :
    ∃ z : ι → ℚ, Twin X u (∑ i, z i • q i) := by
  let d : Chain m E →ₗ[ℚ] (ι → ℚ) := LinearMap.pi q
  obtain ⟨f,h⟩ := factor_through (loops X m) d u (by
    intro c g e
    obtain ⟨i,t⟩ := in_loops.mp g
    exact k.fills (read c i t (fun j => congrFun e j)))
  refine ⟨fun i => f (Pi.single i 1),?_⟩
  intro c i t
  have e : d c = ∑ j, (q j c) • (Pi.single j 1 : ι → ℚ) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [Pi.single_eq_same,d]
    · intro k _ l
      simp [Pi.single_eq_of_ne l.symm]
    simp
  rw [← h c (in_loops.mpr ⟨i,t⟩),e,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
end

section

/-- Degree-mismatched evaluations vanish. -/
def value (a : Chain j E) (p : ℕ) : RatRows E p →ₗ[ℚ] ℚ :=
  if h : j=p then LinearMap.applyₗ (R:=ℚ) (M:=Chain p E) (M₂:=ℚ) (h ▸ a) else 0

lemma value_apply (a : Chain j E) (q : RatRows E j) : value a j q = q a := by
  simp [value]

lemma value_off (a : Chain j E) (q : RatRows E p) (h : j ≠ p) : value a p q = 0 := by
  simp [value,h]

lemma value_null {a : Chain j E} (i : ChainIn X a) (z : IsCycle a)
    {q : RatRows E p} (s : Null X q) : value a p q = 0 := by
  by_cases h : j=p
  · subst p; rw [value_apply]; exact s _ i z
  exact value_off _ _ h

lemma closed_ext (L : DualFrame X j) (f g : RatRows E j →ₗ[ℚ] ℚ)
    (n : ∀ v, Null X v → f v = g v) (e : ∀ i, f (L.q i) = g (L.q i))
    {q : RatRows E j} (a : Kills X q) : f q = g q := by
  obtain ⟨z,k⟩ := coordinates L.read a
  have t := n _ (twin_sub.mp k)
  rw [map_sub,map_sub,map_sum,map_sum] at t
  simp only [map_smul,e] at t
  exact sub_left_inj.mp t

def tensor_l (h : m=p+j) (u : RatRows E j) (a : Chain m (E × F)) :
    RatRows F p →ₗ[ℚ] ℚ where
  toFun q := tensor h q u a
  map_add' q q' := by rw [tensor,LinearMap.add_comp,Hp.add_l,LinearMap.add_apply]; rfl
  map_smul' t q := by rw [tensor,LinearMap.smul_comp,Hp.smul_l,LinearMap.smul_apply]; rfl

def tensor_r (h : m=p+j) (q : RatRows F p) (a : Chain m (E × F)) :
    RatRows E j →ₗ[ℚ] ℚ where
  toFun u := tensor h q u a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end

section
variable {L : Frames X} {T : Frames Y}
variable {r s : ℕ} {a : Chain r E} {b : Chain s F} {c : Chain m (E × F)}

structure Grid (X : Set E) (Y : Set F) (a : Chain r E) (b : Chain s F)
    (c : Chain m (E × F)) : Prop where
  degree : m=s+r
  inside : ChainIn (X ×ˢ Y) c
  cycle : IsCycle c
  eval : ∀ p j, ∀ h : m=p+j, ∀ q : RatRows F p, ∀ u : RatRows E j,
    Kills Y q → Kills X u → tensor h q u c = value b p q * value a j u

lemma grid_extend (L : Frames X) (T : Frames Y) (l : m=s+r)
    (ia : ChainIn X a) (za : IsCycle a) (ib : ChainIn Y b) (zb : IsCycle b)
    (ic : ChainIn (X ×ˢ Y) c) (zc : IsCycle c)
    (e : ∀ p j, ∀ h : m=p+j, ∀ f g, tensor h ((T p).q f) ((L j).q g) c =
      value b p ((T p).q f) * value a j ((L j).q g)) :
    Grid X Y a b c := by
  refine ⟨l,ic,zc,?_⟩
  intro p j h q u v w
  rw [mul_comm]
  apply closed_ext (T p) (tensor_l h u c) (value a j u • value b p) _ _ v
  · intro i n
    rw [LinearMap.smul_apply,value_null ib zb n,smul_zero]
    exact vanish_left _ (null_pull _ (right_in X Y) n) (closed_pull _ (left_in X Y) w) c ic zc
  intro f
  rw [LinearMap.smul_apply,smul_eq_mul,mul_comm]
  apply closed_ext (L j) (tensor_r h ((T p).q f) c) (value b p ((T p).q f) • value a j) _ _ w
  · intro i n
    rw [LinearMap.smul_apply,value_null ia za n,smul_zero]
    exact vanish_right _ (vertical_closed X T p f) (null_pull _ (left_in X Y) n) c ic zc
  exact e p j h f

lemma grid (L : Frames X) (ex : Exact (project E T) X) (l : m=s+r)
    (ia : ChainIn X a) (za : IsCycle a) (ib : ChainIn Y b) (zb : IsCycle b) :
    ∃ c : Chain m (E × F), Grid X Y a b c := by
  obtain ⟨c,i,z,e⟩ := tensor_write L ex (m:=m) (fun p j _ f g =>
    value b p ((T p).q f) * value a j ((L j).q g))
  exact ⟨c,grid_extend L T l ia za ib zb i z e⟩
end
end R03Layer.Ku
end

noncomputable section

namespace R03Layer.Hb
open Set Function Module OMA.S_wp_hodge_conjecture
open Prism Weighted Cap PD Cp Ku
open scoped Classical BigOperators ContDiff Topology
variable {N n d l k j r m p q i : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace l)}
    {Z : Set (HSpace k)} {f : C(HSpace n,HSpace l)} {g : C(HSpace n,HSpace k)}
    {x : Chain j (HSpace l)} {y : Chain r (HSpace k)} {z : Chain m (HSpace n)}

section

def pair (g : C(HSpace n,HSpace k)) (f : C(HSpace n,HSpace l)) :
    C(HSpace n,HSpace k × HSpace l) :=
  ⟨fun z => (g z,f z),g.continuous.prodMk f.continuous⟩
end

section
variable (e : Bi.Index k l n) {a b : ℕ}

def split : C(HSpace n,HSpace k × HSpace l) :=
  pair (Bi.baseMap e) (Bi.fibreMap e)

def put : C(HSpace k × HSpace l,HSpace n) :=
  ⟨_,Bi.continuous_tensor e⟩

lemma put_maps : MapsTo (put e) (Z ×ˢ Y) (Bi.pair e Z Y) :=
  fun w h => ⟨w.1,h.1,w.2,h.2,rfl⟩

lemma split_maps (s : ProjAlg k Z) (t : ProjAlg l Y) :
    MapsTo (split e) (Bi.pair e Z Y) (Z ×ˢ Y) :=
  fun _ j => ⟨Bi.base_lands e t j,Bi.fibre_lands e s j⟩

lemma split_put (s : ProjAlg k Z) (t : ProjAlg l Y) :
    ∀ w ∈ Z ×ˢ Y, split e (put e w) = w := by
  rintro ⟨a,b⟩ ⟨i,h⟩
  exact Prod.ext (Bi.base_tensor e a (Bi.trace_mem t h)) (Bi.fibre_tensor e b (Bi.trace_mem s i))

lemma put_split (s : ProjAlg k Z) (t : ProjAlg l Y) :
    ∀ w ∈ Bi.pair e Z Y, put e (split e w) = w := by
  rintro _ ⟨a,i,b,h,rfl⟩
  exact congrArg (put e) (split_put e s t (a,b) ⟨i,h⟩)

theorem smooth_grid (s : SmoothProj k a Z) (t : SmoothProj l b Y)
    (l₀ : m=j+r) (iy : ChainIn Z y) (cy : IsCycle y) (ix : ChainIn Y x) (cx : IsCycle x) :
    ∃ z : Chain m (HSpace n), ChainIn (Bi.pair e Z Y) z ∧ IsSmoothChain z ∧ IsCycle z ∧
      Grid Z Y y x (act m (split e) z) := by
  obtain ⟨L⟩ := Ku.frame_exists s
  obtain ⟨T⟩ := Ku.frame_exists t
  obtain ⟨w,G⟩ := Ku.grid L (Ku.split T s) l₀ iy cy ix cx
  obtain ⟨_,h⟩ := VerifiedStokes.SmoothReduction.finite_reps (Bi.smooth_pair e s t) m
  obtain ⟨v,_,i,u,z,b,j,_,r⟩ := h _ (act_in (put_maps e) G.inside) (act_cycle _ G.cycle)
  have F : Fills (Bi.pair e Z Y) (act m (put e) w - v) := ⟨b,j,r⟩
  have A := split_maps e s.1 t.1
  have W := F.act A
  rw [map_sub,act_back _ _ (split_put e s.1 t.1) G.inside] at W
  refine ⟨v,i,u,z,l₀,act_in A i,act_cycle _ z,?_⟩
  intro p q E α β c d
  exact ((Ku.tensor_closed E c d).eq W).symm.trans (G.eval _ _ E α β c d)
end
end R03Layer.Hb
end

noncomputable section

namespace R03Layer.Hc
open Set Function Module OMA.S_wp_hodge_conjecture
open Prism Weighted Cap PD Cp Ku Hb
open scoped Classical BigOperators ContDiff Topology
variable {N n d l k j r m p q i a b c h : ℕ} {X : Set (HSpace n)}
    {A : Chain (2*d) (HSpace n)} {x : Chain j (HSpace n)}
    {u v : Rows (HSpace n) j} {f g : Rows (HSpace n) p}

section
open Hp
variable {I : Type} [Fintype I]

structure Sample (X : Set (HSpace n)) (j : ℕ) (I : Type) where
  q : I → RatRows (HSpace n) j
  x : I → Chain j (HSpace n)
  closed : ∀ i, Kills X (q i)
  inside : ∀ i, ChainIn X (x i)
  smooth : ∀ i, IsSmoothChain (x i)
  cycle : ∀ i, IsCycle (x i)
  dual : ∀ i t, q i (x t) = if i=t then 1 else 0
  read : ∀ c, ChainIn X c → IsCycle c → (∀ i, q i c = 0) → Fills X c

theorem sample (s : SmoothProj n d X) (j : ℕ) :
    ∃ r : ℕ, Nonempty (Sample X j (Fin r)) := by
  obtain ⟨T⟩ := Ku.frame (Ku.finite s j)
  obtain ⟨_,a⟩ := VerifiedStokes.SmoothReduction.finite_reps s j
  have w (t : Fin T.size) :
      ∃ c, ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
        ∀ i, T.q i c = if i=t then 1 else 0 := by
    obtain ⟨u,i,z,v⟩ := T.write fun b => if b=t then 1 else 0
    obtain ⟨y,_,h,l,r,b,c,_,g⟩ := a u i z
    have p : Fills X (u-y) := ⟨b,c,g⟩
    exact ⟨y,h,l,r,fun j => ((T.closed j).eq p).symm.trans (v j)⟩
  choose f i l z h using w
  exact ⟨T.size,⟨T.q,f,T.closed,i,l,z,fun a b => by split <;> simpa [*] using h b a,T.read⟩⟩
variable (T : Sample X j I)
end
end R03Layer.Hc
end

noncomputable section

namespace R03Layer.Hd
open Set Function Module OMA.S_wp_hodge_conjecture
open Prism Weighted Cap PD Cp Ku Hb Hc
open scoped Classical BigOperators ContDiff Topology
variable {N n l d u v k j r m p q i a b c h : ℕ} {X : Set (HSpace n)}
    {Y : Set (HSpace l)} {Z : Set (HSpace N)} {I J : Type}
    {x : Chain j (HSpace n)} {f g : Rows (HSpace n) p}

section

structure GradedBasis (X : Set (HSpace n)) (I : Type) where
  deg : I → ℕ
  x : (i : I) → Chain (deg i) (HSpace n)
  q : (i : I) → RatRows (HSpace n) (deg i)
  closed : ∀ i, Kills X (q i)
  inside : ∀ i, ChainIn X (x i)
  smooth : ∀ i, IsSmoothChain (x i)
  cycle : ∀ i, IsCycle (x i)
  dual : ∀ i t, Ku.value (x t) (deg i) (q i) = if i=t then 1 else 0
  read : ∀ {j} (z : Chain j (HSpace n)), ChainIn X z → IsCycle z →
    (∀ i, Ku.value z (deg i) (q i) = 0) → Fills X z
variable (T : GradedBasis X I)

def GradedBasis.coord (x : Chain j (HSpace n)) (i : I) := Ku.value x (T.deg i) (T.q i)
end

section

def atRow (j : ℕ) (f : RatRows (HSpace n) p) : RatRows (HSpace n) j :=
  if e : p=j then e ▸ f else 0

lemma evaluate (f : RatRows (HSpace n) p) (x : Chain j (HSpace n)) :
    atRow j f x = Ku.value x p f := by
  by_cases h : j=p
  · subst j; simp [atRow,Ku.value_apply]
  · rw [Ku.value_off _ _ h]
    simp [atRow,Ne.symm h]
variable (T : GradedBasis X I)

def GradedBasis.code (j : ℕ) : Chain j (HSpace n) →ₗ[ℚ] (I → ℚ) :=
  LinearMap.pi fun i => atRow j (T.q i)

lemma GradedBasis.code_eq (x : Chain j (HSpace n)) : T.code j x = T.coord x :=
  funext fun _ => evaluate _ _
end

section
open Hp
variable (L : GradedBasis Z I) (T : GradedBasis Y J) [Fintype I] [Fintype J]

lemma GradedBasis.probe {q : RatRows (HSpace N) p} (k : Kills Z q)
    (f : RatRows (HSpace N) p →ₗ[ℚ] ℚ) (z : ∀ b, Null Z b → f b=0)
    (g : ∀ i, ∀ e : L.deg i=p, f (e ▸ L.q i) = 0) : f q = 0 := by
  have e (i : I) : f (atRow p (L.q i)) = 0 := by
    unfold atRow
    split
    · apply g
    · exact map_zero _
  obtain ⟨w,t⟩ := Ku.coordinates (q:=fun i => atRow p (L.q i)) (fun x i z h =>
    L.read x i z (fun a => (evaluate _ _).symm.trans (h a))) k
  have l := z _ (twin_sub.mp t)
  simpa only [map_sub,map_sum,map_smul,e,smul_zero,Finset.sum_const_zero,sub_zero] using l

theorem product_detect (s : SmoothProj N u Z) (t : SmoothProj l v Y)
    {z : Chain m (HSpace N × HSpace l)} (i : ChainIn (Z ×ˢ Y) z) (c : IsCycle z)
    (h : ∀ a b, Ku.value z (T.deg b+L.deg a) (Ku.tensor rfl (T.q b) (L.q a)) = 0) :
    Fills (Z ×ˢ Y) z := by
  obtain ⟨A⟩ := Ku.frame_exists s
  obtain ⟨B⟩ := Ku.frame_exists t
  apply Ku.tensor_read A (Ku.split B s) i c
  intro p j e a b
  apply T.probe ((B p).closed a) (tensor_l e ((A j).q b) z)
  · intro q n
    exact vanish_left _ (null_pull _ (right_in Z Y) n)
      (closed_pull _ (left_in Z Y) ((A j).closed b)) z i c
  intro y hy
  subst p
  apply L.probe ((A j).closed b) (tensor_r e (T.q y) z)
  · intro q n
    exact vanish_right _ (closed_pull _ (right_in Z Y) (T.closed y))
      (null_pull _ (left_in Z Y) n) z i c
  intro x hx
  subst j m
  have g := h x y
  rw [Ku.value_apply] at g
  exact g
end

section
variable (L : GradedBasis Z I) (T : GradedBasis Y J) (e : Bi.Index N l n)

section

lemma tensor_value {y : Chain a (HSpace N)} {x : Chain b (HSpace l)}
    {z : Chain m (HSpace N × HSpace l)} (w : Grid Z Y y x z)
    {f : RatRows (HSpace l) p} {g : RatRows (HSpace N) j} (u : Kills Y f) (v : Kills Z g) :
    Ku.value z (p+j) (Ku.tensor rfl f g) = Ku.value x p f * Ku.value y j g := by
  by_cases h : m=p+j
  · subst m; rw [Ku.value_apply]; exact w.eval _ _ rfl _ _ u v
  rw [Ku.value_off _ _ h]
  by_cases l : b=p
  · have s := w.degree
    rw [Ku.value_off _ _ (show a≠j by omega),mul_zero]
  · rw [Ku.value_off _ _ l,zero_mul]

abbrev prodDeg (i : I × J) := T.deg i.2 + L.deg i.1

def prodQ (i : I × J) : RatRows (HSpace n) (prodDeg L T i) :=
  (Ku.tensor rfl (T.q i.2) (L.q i.1)).comp (act _ (Hb.split e))

lemma prodQ_value (i : I × J) (x : Chain j (HSpace n)) :
    Ku.value x (prodDeg L T i) (prodQ L T e i) =
    Ku.value (act j (Hb.split e) x) (T.deg i.2+L.deg i.1)
      (Ku.tensor rfl (T.q i.2) (L.q i.1)) := by
  unfold prodDeg
  by_cases h : j=T.deg i.2+L.deg i.1
  · subst j; rw [Ku.value_apply,Ku.value_apply]; rfl
  rw [Ku.value_off _ _ h,Ku.value_off _ _ h]

lemma prodQ_dual (a i : I × J) {x : Chain j (HSpace n)}
    (w : Grid Z Y (L.x i.1) (T.x i.2) (act j (Hb.split e) x)) :
    Ku.value x (prodDeg L T a) (prodQ L T e a) = if a=i then 1 else 0 := by
  rw [prodQ_value,tensor_value w (T.closed _) (L.closed _),T.dual,L.dual]
  obtain ⟨a,b⟩ := a
  obtain ⟨i,j⟩ := i
  by_cases l : a=i <;> by_cases g : b=j <;> simp [l,g]

structure Products (G : GradedBasis (Bi.pair e Z Y) (I × J)) : Prop where
  shape : ∀ i, G.deg i = prodDeg L T i
  grid : ∀ i, Grid Z Y (L.x i.1) (T.x i.2) (act _ (Hb.split e) (G.x i))
  table : ∀ {j} (x : Chain j (HSpace n)) (i : I × J),
    G.coord x i = Ku.value x (prodDeg L T i) (prodQ L T e i)
end

section
variable [Fintype I] [Fintype J]

lemma prodQ_read (s : SmoothProj N u Z) (t : SmoothProj l v Y)
    (i : ChainIn (Bi.pair e Z Y) x) (c : IsCycle x)
    (h : ∀ a, Ku.value x (prodDeg L T a) (prodQ L T e a) = 0) :
    Fills (Bi.pair e Z Y) x := by
  have g := product_detect L T s t (act_in (Hb.split_maps e s.1 t.1) i)
    (act_cycle _ c) (fun a b => (prodQ_value L T e (a,b) x).symm.trans (h _))
  have w := g.act (Hb.put_maps e)
  rwa [act_back _ _ (Hb.put_split e s.1 t.1) i] at w

theorem products (s : SmoothProj N u Z) (t : SmoothProj l v Y) :
    ∃ G, Products L T e G := by
  have l (i : I × J) :
      ∃ z : Chain (prodDeg L T i) (HSpace n), ChainIn (Bi.pair e Z Y) z ∧
        IsSmoothChain z ∧ IsCycle z ∧ Grid Z Y (L.x i.1) (T.x i.2) (act _ (Hb.split e) z) :=
    Hb.smooth_grid e s t rfl (L.inside _) (L.cycle _) (T.inside _) (T.cycle _)
  choose x i r c w using l
  have q (a : I × J) : Kills (Bi.pair e Z Y) (prodQ L T e a) :=
    Hp.closed_pull _ (Hb.split_maps e s.1 t.1) (Ku.tensor_closed rfl (T.closed _) (L.closed _))
  let G : GradedBasis (Bi.pair e Z Y) (I × J) :=
    ⟨prodDeg L T,x,prodQ L T e,q,i,r,c,fun a b => by
      split <;> simpa [*] using prodQ_dual L T e a b (w b),
      fun _ m z => prodQ_read L T e s t m z⟩
  exact ⟨G,fun _ => rfl,w,fun _ _ => rfl⟩
end
end

section

abbrev Index {d : ℕ} (sizes : Fin (2*d+1) → ℕ) := (j : Fin (2*d+1)) × Fin (sizes j)
variable {sizes : Fin (2*d+1) → ℕ}
    (F : ∀ j, Hc.Sample X j.val (Fin (sizes j))) (s : SmoothProj n d X)

def family : GradedBasis X (Index sizes) where
  deg i := i.1.val
  x i := (F i.1).x i.2
  q i := (F i.1).q i.2
  closed i := (F i.1).closed i.2
  inside i := (F i.1).inside i.2
  smooth i := (F i.1).smooth i.2
  cycle i := (F i.1).cycle i.2
  dual := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    dsimp only
    by_cases h : b=a
    · subst b
      rw [Ku.value_apply,(F a).dual]
      by_cases e : i=j <;> simp [e]
    rw [Ku.value_off _ _ (show b.val ≠ a.val from mt Fin.ext h),if_neg]
    exact fun e => h (congrArg Sigma.fst e.symm)
  read := by
    intro j z i c h
    by_cases e : j ≤ 2*d
    · let a : Fin (2*d+1) := ⟨j,by omega⟩
      apply (F a).read z i c
      intro b
      exact (Ku.value_apply z ((F a).q b)).symm.trans (h ⟨a,b⟩)
    exact (PD.projective s).above (Tube.compact s.1) (by omega) i c
end
end R03Layer.Hd
end

noncomputable section

namespace R03Layer.He
open Set Function Module OMA.S_wp_hodge_conjecture
open Prism Weighted Cap PD Cp Ku Hb Hc Hd Transfer
open scoped Classical BigOperators ContDiff Topology
variable {N n l d u v k j r m p q i a b c h : ℕ} {X : Set (HSpace n)}
    {Y : Set (HSpace l)} {Z : Set (HSpace N)} {I J : Type}
    {D : I → ℕ} {E : J → ℕ} {P : Module.End ℂ (I → ℂ)} {Q : Module.End ℂ (J → ℂ)}

section

abbrev W (I : Type) (m : ℕ) := Fin m → I

def one (I : Type) : W I 1 ≃ I where
  toFun w := w 0
  invFun a _ := a
  left_inv w := funext fun i => by rw [Subsingleton.elim i (0:Fin 1)]
  right_inv _ := rfl
end
end R03Layer.He
end

noncomputable section

namespace R03Layer.Layer
open Set Function Module OMA.S_wp_hodge_conjecture
open Prism Weighted Cap PD Cp Ku Hb Hc Hd Transfer
open scoped Classical BigOperators ContDiff Topology
variable {N n l d u v k j r m p q i a b c h : ℕ} {X : Set (HSpace n)}
    {Y : Set (HSpace l)} {Z : Set (HSpace N)} {I J R : Type}
    {D : I → ℕ} {P : Module.End ℂ (I → ℂ)}
    {s : SmoothProj n d X} {T : GradedBasis X I}

section
open Projection

def registered (n m : ℕ) : Fin (size n m + 1) ≃ (Fin m → Fin (n+1)) :=
  (Fintype.equivFinOfCardEq
    (by simp [size,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])).symm

def seg (n : ℕ) (X : Set (HSpace n)) (m : ℕ) : Set (HSpace (size n m)) :=
  {y | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
    ∀ i j, y (i,j) = ∏ t, x t (registered n m i t,registered n m j t)}

def lengthN (n : ℕ) : ℕ → ℕ
  | 0 => size n 0
  | 1 => n
  | m+2 => size n (m+2)

def lab (n : ℕ) : (m : ℕ) → Fin (lengthN n m+1) ≃ (Fin m → Fin (n+1))
  | 0 => registered n 0
  | 1 => (He.one (Fin (n+1))).symm
  | m+2 => registered n (m+2)

def seqX (n : ℕ) (X : Set (HSpace n)) (m : ℕ) : Set (HSpace (lengthN n m)) :=
  {y | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
    ∀ i j, y (i,j) = ∏ t, x t (lab n m i t,lab n m j t)}

lemma seq_one (X : Set (HSpace n)) : seqX n X 1 = X := by
  have once (i : Fin (lengthN n 1+1)) (t : Fin 1) : lab n 1 i t = i := rfl
  ext y
  constructor
  · rintro ⟨x,h,g⟩
    have e : y = x 0 := by
      funext a
      have w := g a.1 a.2
      simp [once] at w
      exact w
    exact e.symm ▸ h 0
  intro h
  exact ⟨fun _ => y,fun _ => h,by intro i j; simp [once]; rfl⟩

lemma on_power {β : Type} (F : ∀ N : ℕ, ℕ → Set (HSpace N) → β)
    (X : Set (HSpace n)) (d m : ℕ) :
    (if m=1 then F n d X else F _ (m*d) (seg n X m)) =
      F _ (m*d) (seqX n X m) := by
  match m with
  | 0 => rw [if_neg (by decide : (0:ℕ)≠1)]; rfl
  | 1 => rw [if_pos rfl,seq_one,one_mul]; rfl
  | m+2 => rw [if_neg (by omega : m+2≠1)]; rfl

theorem seg_smooth (s : SmoothProj n d X) (m : ℕ) :
    SmoothProj (size n m) (m*d) (seg n X m) := by
  cases m with
  | zero =>
    let z : Fin (0+1) → ℂ := fun _ => 1
    have g : z ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have w : seg n X 0 = ({projPt z} : Set (HSpace 0)) := by
      ext y
      constructor
      · rintro ⟨x,_,e⟩
        apply Set.mem_singleton_iff.mpr
        funext a
        rw [e a.1 a.2]
        simp [projPt,z]
      rintro rfl
      exact ⟨Fin.elim0,fun i => Fin.elim0 i,by intro i j; simp [projPt,z]⟩
    rw [zero_mul,w]
    exact Bi.smooth_point (projAlg_singleton g) (Set.mem_singleton _)
  | succ m =>
    have w : seg n X (m+1) = power (registered n (m+1)) X := by
      ext y
      constructor
      · rintro ⟨x,hx,e⟩
        have same : y = matProd (registered n (m+1)) x := funext fun a => e a.1 a.2
        rw [same]
        exact power_of_mem _ s.1 hx
      rintro ⟨x,hx,rfl⟩
      exact ⟨fun i => projPt (x i),fun i => (hx i).2,fun _ _ => rfl⟩
    rw [w]
    exact Segre.smooth_power _ s
open Bi

def link (n m r : ℕ) : Bi.Index (lengthN n m) (lengthN n r) (lengthN n (m+r)) :=
  ((lab n (m+r)).trans (unpack n m r)).trans
    (Equiv.prodCongr (lab n m).symm (lab n r).symm)

def arranged (n m : ℕ) (x : Fin m → HSpace n) : HSpace (lengthN n m) :=
  fun a => ∏ i, x i (lab n m a.1 i,lab n m a.2 i)

lemma seq_mem {y : HSpace (lengthN n m)} :
    y ∈ seqX n X m ↔ ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ arranged n m x = y := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,funext fun a => (h a.1 a.2).symm⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨x,hx,fun _ _ => rfl⟩

lemma split_arranged (x : Fin (m+r) → HSpace n) :
    arranged n (m+r) x = Bi.tensor (link n m r)
      (arranged n m (fun i => x (Fin.castAdd r i)))
      (arranged n r (fun i => x (Fin.natAdd m i))) := by
  funext a
  simp only [arranged,Fin.prod_univ_add (a:=m) (b:=r),link,Bi.tensor,
    Equiv.trans_apply,Equiv.prodCongr_apply,unpack,Equiv.coe_fn_mk,Prod.map,Equiv.apply_symm_apply]

lemma seq_blocks (X : Set (HSpace n)) (m r : ℕ) :
    seqX n X (m+r) = pair (link n m r) (seqX n X m) (seqX n X r) := by
  ext z
  rw [seq_mem]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,seq_mem.mpr ⟨_,fun i => hx (Fin.castAdd r i),rfl⟩,
      _,seq_mem.mpr ⟨_,fun i => hx (Fin.natAdd m i),rfl⟩,(split_arranged x).symm⟩
  rintro ⟨x,hx,y,hy,rfl⟩
  obtain ⟨u,hu,rfl⟩ := seq_mem.mp hx
  obtain ⟨v,hv,rfl⟩ := seq_mem.mp hy
  refine ⟨Fin.append u v,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => simpa using hu i
    | right i => simpa using hv i
  rw [split_arranged]
  simp
open He
end
end R03Layer.Layer
end

noncomputable section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fb8e3e2341579a440e46ff22e9131d0122b7cf73/reductions/wp-hodge-conjecture.R3.H2.R1.H3.R1.H2.R1.lean#L981-L1094
-- Credit: @William7743
namespace R03Layer.Comparison
open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped BigOperators Classical

theorem cycle_span {n k : ℕ} {X : Set (HSpace n)}
    {c : Chain (2*k) (HSpace n)}
    (hc : c ∈ Submodule.span ℚ {b : Chain (2*k) (HSpace n) |
      ChainIn X b ∧ IsSmoothChain b ∧ IsCycle b}) :
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c := by
  induction hc using Submodule.span_induction with
  | mem a h => exact h
  | zero =>
      exact ⟨OMA.R_wp_hodge_conjecture_R3.zero_in _ _,fun _ ne => (ne rfl).elim,OMA.R_wp_hodge_conjecture_R3.zero_cycle _⟩
  | add a b _ _ ha hb =>
      refine ⟨OMA.R_wp_hodge_conjecture_R3.sum_in ha.1 hb.1 (Set.Subset.refl X) (Set.Subset.refl X),?_,
        by simpa using OMA.R_wp_hodge_conjecture_R3.cycles_linear ha.2.2 hb.2.2 1⟩
      intro t ht
      by_cases he : a t = 0
      · exact hb.2.1 _ (by simpa [he] using ht)
      exact ha.2.1 _ he
  | smul r a _ ha =>
      refine ⟨OMA.R_wp_hodge_conjecture_R3.scale_in ha.1 r,?_,
        by simpa using OMA.R_wp_hodge_conjecture_R3.cycles_linear ha.2.2 (OMA.R_wp_hodge_conjecture_R3.zero_cycle _) r⟩
      intro t ht
      exact ha.2.1 _ (fun e => ht (by simp [e]))

theorem boundary_span {n k : ℕ} {X : Set (HSpace n)}
    (B : Submodule ℚ (Chain (2*k) (HSpace n)))
    (gen : ∀ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) →
        boundary (2*k) (Finsupp.single s 1) ∈ B)
    (b : Chain (2*k+1) (HSpace n)) (hb : ChainIn X b) :
    boundary (2*k) b ∈ B := by
  have rep : (∑ s ∈ b.support, b s • Finsupp.single s (1:ℚ)) = b := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single b)
  rw [← rep,map_sum]
  refine B.sum_mem (fun s hs => ?_)
  rw [map_smul]
  exact B.smul_mem _ (gen s (hb s (Finsupp.mem_support_iff.mp hs)))

lemma identify (N D k : ℕ) (Y : Set (HSpace N)) :
  let S := HSpace N
  let C := Submodule.span ℚ {c : Chain (2*k) S | ∃ s, (∀ t, s t ∈ Y) ∧
    c = boundary (2*k) (Finsupp.single s 1)}
  let Z := Submodule.span ℚ {c : Chain (2*k) S |
    ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
  let H := span ℚ {x : Chain (2*k) S | ChainIn Y x ∧ IsSmoothChain x ∧ IsCycle x ∧
    ∀ η, OffDiagonalTest Y D k η → period η x=0}
  let A := span ℚ {x : Chain (2*k) S | ∃ b, ChainIn Y b ∧ boundary (2*k) b=x}
  (Z ⊓ ⨅ ω : {ω // OffDiagonalTest Y D k ω},
    LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))) = H ∧ C = A := by
  intro S C Z H A
  constructor
  · apply le_antisymm
    · intro x hx
      obtain ⟨i,j,l⟩ := cycle_span hx.1
      refine Submodule.subset_span ⟨i,j,l,?_⟩
      intro η h
      have z := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx.2 ⟨η,h⟩)
      change Finsupp.linearCombination ℚ (simplexPeriod η) x = 0 at z
      simpa only [Finsupp.linearCombination_apply,period,Rat.smul_def] using z
    apply Submodule.span_le.mpr
    rintro x ⟨i,j,l,h⟩
    refine ⟨Submodule.subset_span ⟨i,j,l⟩,(Submodule.mem_iInf _).mpr ?_⟩
    intro ω
    apply LinearMap.mem_ker.mpr
    simpa only [Finsupp.linearCombination_apply,period,Rat.smul_def] using h ω.val ω.property
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    refine Submodule.subset_span ⟨Finsupp.single s 1,?_,rfl⟩
    intro t ht
    by_cases e : s = t
    · subst t
      exact hs
    exact (ht (by simp [e])).elim
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  exact boundary_span C (fun s hs => Submodule.subset_span ⟨s,hs,rfl⟩) b hb

end R03Layer.Comparison

namespace R03Layer.Faces
open OMA.S_wp_hodge_conjecture Set Function Filter Module
open Weighted Prism Transfer PD Hd Layer
open scoped Topology BigOperators Classical

variable {n d m k N D r : ℕ} {I J : Type} {X V : Set (HSpace n)} {Y : Set (HSpace m)}

/-- A pure test restricts to a smooth projective subvariety.
The tangent map between the two holomorphic charts is complex-linear. -/
theorem restrict_test (s : SmoothProj n d X) (u : V ⊆ X)
    {ω : AmbientForm (HSpace n) (2*k)} (w : OffDiagonalTest X d k ω) :
    OffDiagonalTest V k k ω := by
  have lift : Morphism.HasLifts V X id := by
    intro z _
    refine ⟨id,contDiffAt_id,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ⟨⟨hy.1,u hy.2⟩,rfl⟩
  obtain ⟨sm,a,b,ab,ne,p⟩ := w
  refine ⟨sm,a,b,ab,ne,?_⟩
  intro U g h v hv
  obtain ⟨W,f,j,t,ht,e,L,c⟩ := lift.tangent s (F:=ContinuousMap.id _)
    (fun _ => contDiff_id) (fun _ _ => rfl) h hv
  obtain ⟨cl,rot⟩ := p W f j t ht
  change projPt (f t) = projPt (g v) at e
  change ∀ y, fderiv ℝ (id : HSpace n → HSpace n) (projPt (g v))
    (fderiv ℝ (fun x => projPt (g x)) v y) =
      fderiv ℝ (fun x => projPt (f x)) t (L y) at c
  simp only [fderiv_id,ContinuousLinearMap.id_apply] at c
  constructor
  · intro z
    simp only [c,← e]
    exact cl fun i => L (z i)
  intro z hz y
  simp only [c,← e,map_smul]
  exact rot z hz fun i => L (y i)

/-- A smooth top cycle in V represents an ambient rational Hodge class. -/
theorem fundamental (s : SmoothProj n d X) (u : V ⊆ X) (v : SmoothProj n k V) :
    ∃ a : ↥(hodge X d k), ChainIn V a.val ∧ IsCycle a.val ∧ ¬ Fills V a.val := by
  obtain ⟨a,sm,o⟩ := PD.oriented v
  have hh : a ∈ hodge X d k := by
    refine Submodule.subset_span ⟨fun t h y => u (o.inside t h y),sm,o.cycle,?_⟩
    intro ω w
    obtain ⟨p,q,e,ne,pu⟩ := off_iff.mp (restrict_test s u w)
    exact outside_period v pu e (by omega) a o.inside sm
  obtain ⟨z,hz⟩ := v.2.1.1
  exact ⟨⟨a,hh⟩,o.inside,o.cycle,fun h => o.core z hz (Bounds.of_fills h)⟩

/-- The map to a face fixes it. The image of any other face lies in a
smooth subvariety of dimension at most each of the two face dimensions.
Equality in both bounds forces the two faces to coincide. -/
structure Pack (X : Set (HSpace n)) (d : ℕ) (I : Type) where
  dim : I → ℕ
  le : ∀ i, dim i ≤ d
  face : I → Set (HSpace n)
  sub : ∀ i, face i ⊆ X
  smooth : ∀ i, SmoothProj n (dim i) (face i)
  ret : I → C(HSpace n,HSpace n)
  into : ∀ i, MapsTo (ret i) X (face i)
  fix : ∀ i, ∀ z ∈ face i, ret i z = z
  common : ∀ i j, ∃ p W, W ⊆ face i ∧ SmoothProj n p W ∧
    MapsTo (ret i) (face j) W ∧ p ≤ dim i ∧ p ≤ dim j ∧ (p = dim i → p = dim j → i = j)

theorem single (s : SmoothProj n d X) : Nonempty (Pack X d Unit) := by
  refine ⟨⟨fun _ => d,fun _ => le_rfl,fun _ => X,fun _ => Subset.rfl,fun _ => s,
    fun _ => ContinuousMap.id _,fun _ _ h => h,fun _ _ _ => rfl,?_⟩⟩
  exact fun _ _ => ⟨d,X,Subset.rfl,s,fun _ h => h,le_rfl,le_rfl,fun _ _ => Subsingleton.elim _ _⟩

theorem marked (s : SmoothProj n d X) (h : 0 < d) : Nonempty (Pack X d Bool) := by
  obtain ⟨z,hz⟩ := s.2.1.1
  have a := Bi.smooth_point s.1 hz
  have b : ({z} : Set (HSpace n)) ⊆ X := Set.singleton_subset_iff.mpr hz
  refine ⟨⟨fun i => if i then d else 0,?_,fun i => if i then X else {z},?_,?_,
    fun i => if i then ContinuousMap.id _ else ContinuousMap.const _ z,?_,?_,?_⟩⟩
  · rintro (_|_) <;> simp
  · rintro (_|_) <;> simp [hz]
  · rintro (_|_)
    · exact a
    exact s
  · rintro (_|_) x hx
    · exact Set.mem_singleton _
    exact hx
  · rintro (_|_) x hx
    · exact (Set.mem_singleton_iff.mp hx).symm
    rfl
  rintro (_|_) (_|_)
  · exact ⟨0,{z},Subset.rfl,a,fun _ _ => Set.mem_singleton _,le_rfl,le_rfl,fun _ _ => rfl⟩
  · exact ⟨0,{z},Subset.rfl,a,fun _ _ => Set.mem_singleton _,le_rfl,h.le,
      fun _ e => (h.ne e).elim⟩
  · exact ⟨0,{z},b,a,fun _ t => t,h.le,le_rfl,fun e => (h.ne e).elim⟩
  exact ⟨d,X,Subset.rfl,s,fun _ t => t,le_rfl,le_rfl,fun _ _ => rfl⟩

lemma below_pair (e : Bi.Index n m N) {W : Set (HSpace m)} (a : V ⊆ X) (b : W ⊆ Y) :
    Bi.pair e V W ⊆ Bi.pair e X Y := by
  rintro _ ⟨x,h,y,k,rfl⟩
  exact ⟨_,a h,_,b k,rfl⟩

def onPair (e : Bi.Index n m N) (f : C(HSpace n,HSpace n)) (g : C(HSpace m,HSpace m)) :
    C(HSpace N,HSpace N) :=
  (Hb.put e).comp (Hb.pair (f.comp (Bi.baseMap e)) (g.comp (Bi.fibreMap e)))

lemma onPair_maps (e : Bi.Index n m N) {W : Set (HSpace m)}
    {f : C(HSpace n,HSpace n)} {g : C(HSpace m,HSpace m)}
    (ax : ProjAlg n X) (ay : ProjAlg m Y) (a : MapsTo f X V) (b : MapsTo g Y W) :
    MapsTo (onPair e f g) (Bi.pair e X Y) (Bi.pair e V W) :=
  fun _ h => ⟨_,a (Bi.base_lands e ay h),_,b (Bi.fibre_lands e ax h),rfl⟩

def together (e : Bi.Index n m N) (A : Pack X d I) (B : Pack Y D J)
    (s : SmoothProj n d X) (t : SmoothProj m D Y) :
    Pack (Bi.pair e X Y) (d+D) (I × J) where
  dim i := A.dim i.1 + B.dim i.2
  le i := Nat.add_le_add (A.le i.1) (B.le i.2)
  face i := Bi.pair e (A.face i.1) (B.face i.2)
  sub i := below_pair e (A.sub i.1) (B.sub i.2)
  smooth i := Bi.smooth_pair e (A.smooth i.1) (B.smooth i.2)
  ret i := onPair e (A.ret i.1) (B.ret i.2)
  into i := onPair_maps e s.1 t.1 (A.into i.1) (B.into i.2)
  fix := by
    rintro i _ ⟨x,h,y,l,rfl⟩
    change Bi.tensor e (A.ret i.1 (Bi.base e (Bi.tensor e x y)))
      (B.ret i.2 (Bi.fibre e (Bi.tensor e x y))) = _
    rw [Bi.base_tensor e x (Bi.trace_mem t.1 (B.sub i.2 l)),
      Bi.fibre_tensor e y (Bi.trace_mem s.1 (A.sub i.1 h)),A.fix i.1 x h,B.fix i.2 y l]
  common := by
    intro i j
    obtain ⟨p,U,a,b,c,l,r,k⟩ := A.common i.1 j.1
    obtain ⟨q,W,u,v,w,h,g,o⟩ := B.common i.2 j.2
    refine ⟨p+q,Bi.pair e U W,below_pair e a u,Bi.smooth_pair e b v,
      onPair_maps e (A.smooth j.1).1 (B.smooth j.2).1 c w,
      Nat.add_le_add l h,Nat.add_le_add r g,?_⟩
    intro y z
    exact Prod.ext (k (by omega) (by omega)) (o (by omega) (by omega))

theorem powers (s : SmoothProj n d X) (A : Pack X d I) [Fintype I] (hm : 0 < m) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card J = Fintype.card I ^ m ∧
      Nonempty (Pack (seqX n X m) (m*d) J) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m=0
    · subst m
      rw [zero_add,seq_one,one_mul,pow_one]
      exact ⟨I,inferInstance,rfl,⟨A⟩⟩
    obtain ⟨J,_,e,⟨B⟩⟩ := ih (by omega)
    have a : SmoothProj (lengthN n m) (m*d) (seqX n X m) := by
      rw [← on_power SmoothProj X d m]
      split
      · exact s
      exact seg_smooth s m
    rw [seq_blocks X m 1,seq_one,Nat.succ_mul,pow_succ]
    exact ⟨J × I,inferInstance,by rw [Fintype.card_prod,e],⟨together (link n m 1) B A a s⟩⟩

abbrev Part (X : Set (HSpace n)) (d k : ℕ) := Image (hodge X d k) (bound X k)

lemma Pack.kill (A : Pack X d I) {i j : I} (hi : A.dim i = k) (hj : A.dim j = k)
    (ne : j ≠ i) {c : Chain (2*k) (HSpace n)} (m : ChainIn (A.face j) c) (z : IsCycle c) :
    (bound (A.face i) k).mkQ (act (2*k) (A.ret i) c) = 0 := by
  obtain ⟨p,U,b,t,g,l,o,e⟩ := A.common i j
  have h : p < k := by
    by_contra! h
    exact ne (e (by omega) (by omega)).symm
  have a := (PD.projective t).above (Tube.compact t.1) (show 2*p < 2*k by omega)
    (act_in g m) (act_cycle _ z)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  obtain ⟨v,w,r⟩ := a
  exact fills_iff_bound.mp ⟨v,fun x k y => b (w x k y),r⟩

theorem independent (s : SmoothProj n d X) (A : Pack X d I) [Fintype J]
    (f : J → I) (inj : Injective f) (h : ∀ i, A.dim (f i) = k) :
    ∃ g : J → Part X d k, LinearIndependent ℚ g := by
  have a (i : J) : SmoothProj n k (A.face (f i)) := h i ▸ A.smooth (f i)
  choose x m z nz using fun i => fundamental s (A.sub (f i)) (a i)
  let q := read (hodge X d k) (bound X k)
  refine ⟨fun i => q (x i),?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c he i
  change ∑ j, c j • q (x j) = 0 at he
  simp only [← map_smul,← map_sum] at he
  have e := fills_iff_bound.mpr ((read_zero _ _ _).mp he)
  have w := e.act (A.into (f i))
  let B := bound (A.face (f i)) k
  have y := (Submodule.Quotient.mk_eq_zero B).mpr (fills_iff_bound.mp w)
  change B.mkQ (act (2*k) (A.ret (f i)) ((hodge X d k).subtype
    (∑ j, c j • x j))) = 0 at y
  simp only [map_sum,map_smul,Submodule.subtype_apply] at y
  rw [Finset.sum_eq_single i] at y
  · have r := act_back (ContinuousMap.id _) (A.ret (f i)) (A.fix (f i)) (m i)
    rw [act_id] at r
    rw [r] at y
    exact (smul_eq_zero.mp y).resolve_right fun v =>
      nz i (fills_iff_bound.mpr ((Submodule.Quotient.mk_eq_zero B).mp v))
  · intro j _ ne
    rw [A.kill (h i) (h j) (fun q => ne (inj q)) (m j) (z j),smul_zero]
  simp

/-- A single system of ordinary rational homology coordinates works in every degree. -/
theorem coords (s : SmoothProj n d X) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (GradedBasis X I) := by
  choose r t using fun j : Fin (2*d+1) => Hc.sample s j.val
  let F := fun j => Classical.choice (t j)
  exact ⟨Hd.Index r,inferInstance,⟨Hd.family F s⟩⟩

theorem word_coords [Fintype I] (s : SmoothProj n d X) (T : GradedBasis X I)
    (hm : 0 < m) : SmoothProj (lengthN n m) (m*d) (seqX n X m) ∧
      ∃ (J : Type) (_ : Fintype J), Fintype.card J = Fintype.card I ^ m ∧
      Nonempty (GradedBasis (seqX n X m) J) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m=0
    · subst m
      rw [zero_add,seq_one,one_mul,pow_one]
      exact ⟨s,I,inferInstance,rfl,⟨T⟩⟩
    obtain ⟨a,J,_,e,⟨L⟩⟩ := ih (by omega)
    rw [seq_blocks X m 1,seq_one,Nat.succ_mul,pow_succ]
    obtain ⟨G,_⟩ := Hd.products L T (link n m 1) a s
    exact ⟨Bi.smooth_pair _ a s,J × I,inferInstance,by rw [Fintype.card_prod,e],⟨G⟩⟩

abbrev Keys (T : GradedBasis X I) (k : ℕ) := {i : I // T.deg i = 2*k}

theorem embed (T : GradedBasis X I) (d k : ℕ) :
    ∃ f : Part X d k →ₗ[ℚ] (Keys T k → ℚ), Injective f := by
  let U := hodge X d k
  let B := bound X k
  let g := U.subtype.comp (Transfer.rep U B)
  let f := LinearMap.pi fun i : Keys T k => (LinearMap.proj i.val).comp ((T.code (2*k)).comp g)
  refine ⟨f,?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have b : g x ∈ hodge X d k := (Transfer.rep U B x).property
  obtain ⟨i,_,z,_⟩ := (mem_smoothHodge (d:=d) (k:=k) (X:=X)).mp b
  have y : Fills X (g x) := by
    apply T.read _ i z
    intro a
    by_cases h : T.deg a = 2*k
    · have e : T.code (2*k) (g x) a = 0 := congrFun hx ⟨a,h⟩
      rw [T.code_eq] at e
      exact e
    exact Ku.value_off _ _ (Ne.symm h)
  exact (read_rep U B x).symm.trans ((read_zero _ _ _).mpr (fills_iff_bound.mp y))

def sumRank (X : Set (HSpace n)) (d : ℕ) :=
  ∑ k ∈ Finset.range (d+1), finrank ℚ (Part X d k)

lemma bound_top [Fintype I] (T : GradedBasis X I) (d : ℕ) :
    sumRank X d ≤ Fintype.card I := by
  unfold sumRank
  rw [← Fin.sum_univ_eq_sum_range]
  let J := fun k : Fin (d+1) => Keys T k.val
  have b : Injective (fun t : Σ k, J k => t.2.val) := by
    rintro ⟨i,⟨x,hx⟩⟩ ⟨j,⟨y,hy⟩⟩ h
    change x = y at h
    subst y
    have w : i = j := Fin.ext (by omega)
    subst j
    rfl
  have h := Fintype.card_le_of_injective _ b
  rw [Fintype.card_sigma] at h
  refine le_trans (Finset.sum_le_sum ?_) h
  intro k _
  obtain ⟨f,i⟩ := embed T d k.val
  refine (LinearMap.finrank_le_finrank_of_injective i).trans_eq ?_
  rw [Module.finrank_pi]

lemma bound_bot [Fintype I] (s : SmoothProj n d X) (A : Pack X d I) :
    Fintype.card I ≤ sumRank X d := by
  unfold sumRank
  rw [← Fin.sum_univ_eq_sum_range]
  let J := fun k : Fin (d+1) => {i : I // A.dim i = k.val}
  let b : I → Σ k, J k := fun i => ⟨⟨A.dim i,Nat.lt_succ_of_le (A.le i)⟩,⟨i,rfl⟩⟩
  have t : Injective b := fun _ _ h => congrArg (fun w : Σ k, J k => w.2.val) h
  have h := Fintype.card_le_of_injective b t
  rw [Fintype.card_sigma] at h
  refine le_trans h (Finset.sum_le_sum ?_)
  intro k _
  obtain ⟨L,_,⟨T⟩⟩ := coords s
  obtain ⟨f,i⟩ := embed T d k.val
  let _ff : Module.Finite ℚ (Part X d k.val) := Module.Finite.of_injective f i
  obtain ⟨g,l⟩ := independent s A (fun j : J k => j.val) Subtype.val_injective
    (fun j => j.property)
  exact l.fintype_card_le_finrank

def raw (N D : ℕ) (Y : Set (HSpace N)) :=
  let f := fun k =>
    let C := Submodule.span ℚ {c : Chain (2*k) (HSpace N) | ∃ s, (∀ t, s t ∈ Y) ∧
      c = boundary (2*k) (Finsupp.single s 1)}
    let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace N) |
      ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
    let W := (Z ⊓ ⨅ ω : {ω // OffDiagonalTest Y D k ω},
      LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))).map C.mkQ
    Module.finrank ℚ W
  ∑ k ∈ Finset.range (D+1), f k

lemma raw_eq (N D : ℕ) (Y : Set (HSpace N)) : raw N D Y = sumRank Y D := by
  unfold raw sumRank
  dsimp only
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨h,a⟩ := Comparison.identify N D j Y
  rw [h,a]
  <;> rfl

def meets (b d m N D : ℕ) (Y : Set (HSpace N)) : Prop :=
  SmoothProj N D Y ∧ 0 < raw N D Y ∧ raw N D Y ≤ b^m ∧ (0 < d → 2^m ≤ raw N D Y)

theorem growth (s : SmoothProj n d X) : ∃ b : ℕ, ∀ m > 0,
    meets b d m (lengthN n m) (m*d) (seqX n X m) := by
  obtain ⟨I,_,⟨T⟩⟩ := coords s
  refine ⟨Fintype.card I,fun m h => ?_⟩
  obtain ⟨a,J,_,e,⟨L⟩⟩ := word_coords s T h
  unfold meets
  rw [raw_eq]
  have high := (bound_top L (m*d)).trans_eq e
  have low (p : 0 < d) : 2^m ≤ sumRank (seqX n X m) (m*d) := by
    obtain ⟨A⟩ := marked s p
    obtain ⟨K,_,eq,⟨B⟩⟩ := powers s A h
    simpa using eq.symm.trans_le (bound_bot a B)
  refine ⟨a,?_,high,low⟩
  obtain ⟨A⟩ := single a
  exact lt_of_lt_of_le (by simp) (bound_bot a A)
end R03Layer.Faces
end

open R03Layer.Faces R03Layer.Layer in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1.H1 := by
  intro n d X smooth
  obtain ⟨b,hb⟩ := growth smooth
  refine ⟨b,fun m hm => ?_⟩
  change if m=1 then meets b d m n d X else meets b d m _ (m*d) (seg n X m)
  rw [on_power (meets b d m)]
  exact hb m hm
