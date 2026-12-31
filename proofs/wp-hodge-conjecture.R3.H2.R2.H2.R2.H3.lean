import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2

-- Step wp-hodge-conjecture.R3.H2.R2.H2.R2.H3
-- Credit: @William7743

/-!
# Cutting Hodge cycles by an arbitrary ambient two-cocycle

The ordered cap uses the first three vertices and all vertices from
index two onwards. Its value is a supported smooth cycle by the
Alexander–Whitney boundary identity. For a test of bidegree (a,b),
evaluate its period on the cap by the ordered cup. A cohomologically
zero ambient row gives zero. Otherwise, after multiplication by a
nonzero complex number, its restriction has a pure (1,1) representative.
The cup is now the period of a closed form of type (a+1,b+1), which
still has unequal indices. The hypothesis on the original cycle
annihilates this period. Subtraction is by linearity on smooth chains.

See Route04.PureCap.projective_row and Route04.PureCap.preserve for
the comparison, then OMA.solution for the literal cap and difference.
This argument uses no inverse Lefschetz operator or algebraicity of
Hodge classes. Ambient dimension zero is covered by the null case.

The statement is by @Hennyrick after @zxcipo753 and @Falcury.
R3 is #285144 by @zxcipo753. Its R2 branch is #312536 by @ogawa-tdu,
and the immediate parent is #399991 by @William7743. The required
topology, Hodge theory and comparison lemmas are adapted from
#400019 by @William7743 (earlier source credited there, Git blob
4b91d4bba502a7042cdee6ce62751d17c5d6cf1a), incorporating work by
@vavo and the authors credited inline. All needed lemmas are proved
below from the single registered import. Apache-2.0.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59dd02db5ce0138156bcb0af5c8beadcc308ffe5/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H1.R1.H1.lean
-- Source: William7743, #326217 and #325942. The lemmas below do not
-- use either reduction as an import.

section

noncomputable section

namespace Route04.Barrier
open Set Function Filter
open scoped Classical Topology
variable {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
  {S D : Set T} {x y z : T} {f : T → ℝ} {t : ℝ}

-- Credit: @William7743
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
end Route04.Barrier
end
end

section

noncomputable section

namespace Route04.Barrier
open Set Function Filter Metric
open scoped Classical Topology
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
end Route04.Barrier
end
end

section

noncomputable section

namespace Route04.Barrier
open Set Function Filter Metric
open scoped Classical Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x y : E} {K S U : Set E} {δ : ℝ}

lemma link_convex (c : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S) : Link S x y := by
  refine ⟨segment ℝ x y,?_,(convex_segment x y).isPreconnected,c.segment_subset hx hy,
    left_mem_segment _ _ _,right_mem_segment _ _ _⟩
  rw [← Path.range_segment]
  exact isCompact_range (Path.segment x y).continuous
end Route04.Barrier
end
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

/-- Every integrable function on the simplex has the indicated coordinate slice. -/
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
end PeriodDescent
end VerifiedStokes
end

section

noncomputable section

namespace Route04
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
end Route04
end
end

section

noncomputable section

namespace Route04.Incidence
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
end Route04.Incidence
end
end

section

noncomputable section

namespace Route04.Secants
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
end Route04.Secants
end
end

section

noncomputable section

namespace Route04
open MeasureTheory Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Topology Classical

section Pull
variable {n m k d j : ℕ}

-- Excerpts from @William7743, https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/reductions/wp-hodge-conjecture.R3.H2.R3.lean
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
end Route04
end
end

section

noncomputable section

namespace Route04.Secants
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
end Route04.Secants
end
end

section

noncomputable section

namespace Route04.RegularLevel
open OMA.S_wp_hodge_conjecture Function Set Filter Module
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
end Route04.RegularLevel
end
end

section

noncomputable section

namespace Route04.RegularLevel
open OMA.S_wp_hodge_conjecture Function Set Filter Module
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
end Route04.RegularLevel
end
end

section

noncomputable section

namespace Route04.Transverse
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
end Route04.Transverse
end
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

section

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

section

noncomputable section

namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module Projection
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical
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
end Route04.Transverse
end
end

section

noncomputable section

namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module Projection
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical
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
end Route04.Transverse
end
end

section

noncomputable section

namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module Projection
open VerifiedStokes.W863ProjectiveAtlas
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
end Route04.Transverse
end
end

section

noncomputable section

namespace Route04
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
end Route04
end
end

section

noncomputable section

namespace Route04
open MeasureTheory Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Topology Classical

namespace ProjectiveImages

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
end Route04
end
end

section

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

section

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

section

noncomputable section

namespace Route04.Projection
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
end Route04.Projection
end
end

section

noncomputable section

namespace Route04.Projection
open OMA.S_wp_hodge_conjecture Function Set MvPolynomial
open scoped Classical BigOperators
variable {n d k r : ℕ} {X : Set (HSpace n)} {L : Rows n r}

def form (L : Rows n r) (i : Fin (r+1)) : MvPolynomial (Fin (n+1)) ℂ :=
  ∑ j, C (L (i,j)) * MvPolynomial.X j

lemma form_hom (L : Rows n r) (i) : (form L i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X ℂ j).C_mul _)

@[simp] lemma eval_form (L : Rows n r) (i) (z) : eval z (form L i) = value L z i := by
  simp only [form,map_sum,map_mul,eval_C,eval_X,value]
end Route04.Projection
end
end

section

noncomputable section

namespace Route04.Projection
open OMA.S_wp_hodge_conjecture Function Set Secants
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical BigOperators
variable {n d r : ℕ} {X : Set (HSpace n)}
    {C : Finset (Data d X)} {M : Incidence.Rows n (2*d+1)}

def Covers (C : Finset (Data d X)) : Prop := ∀ x ∈ X, ∃ c ∈ C, x ∈ c.V
end Route04.Projection
end
end

section

noncomputable section

namespace Route04.Transverse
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
end Route04.Transverse
end
end

section

namespace Route04
open scoped BigOperators

noncomputable section
variable {K : Type} {n m N : ℕ}

abbrev Row (n : ℕ) (K : Type) := Fin (n+1) → K
end
end Route04
end

section

noncomputable section

namespace Route04
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators Classical
variable {n m N d k : ℕ}

lemma rep_of_mem {X : Set (HSpace n)} (alg : ProjAlg n X) {x : HSpace n} (hx : x ∈ X) :
    ∃ w : Row n ℂ, w ≠ 0 ∧ projPt w = x := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨w,nw,ex,_⟩ := (eq x).mp hx
  exact ⟨w,nw,ex⟩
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

noncomputable section

namespace Route04.Projection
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
end Route04.Projection
end
end

section

noncomputable section

namespace Route04.Transverse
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
end Route04.Transverse
end
end

section

noncomputable section

namespace Route04.Transverse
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
end Route04.Transverse
end
end

section

noncomputable section

namespace Route04.Transverse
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
end Route04.Transverse
end
end

section

namespace Route04.Weight
open scoped BigOperators
open Complex Function

noncomputable section

abbrev CSpace (d : ℕ) := Fin d → ℂ

abbrev Alt (d r : ℕ) := CSpace d [⋀^Fin r]→L[ℝ] ℂ
variable {d r : ℕ}
end
end Route04.Weight
end

section

namespace Route04.Weight
open scoped BigOperators
open Complex Function

noncomputable section
variable {d r a b : ℕ}

def Character (F : Alt d r) (a b : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin r → CSpace d,
    F (fun i => z • v i) = (z ^ a * (star z) ^ b) * F v
end
end Route04.Weight
end

section

namespace Route04
open scoped BigOperators

noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

abbrev Forms (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ) :=
  E → E [⋀^Fin r]→L[ℝ] ℂ
end
end Route04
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

def IsPure (T : TangentData E d) (a b : ℕ) (ω : Forms E r) : Prop :=
  (∀ j : ℕ, ContDiff ℝ j ω) ∧ ∀ p ∈ T,
    (∀ v : Fin (r+1) → CSpace d, extDeriv ω p.1 (fun i => p.2 (v i)) = 0) ∧
    Character ((ω p.1).compContinuousLinearMap p.2) a b
variable {T : TangentData E d} {ω η : Forms E r}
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

def sampleValue (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace n)) (x : Param j) :=
  ω (simplexExtension s x) (fun i => fderiv ℝ (simplexExtension s) x (Pi.single i (1 : ℝ)))

lemma sample_integrable (s : Simplex j (HSpace n)) {ω : AmbientForm (HSpace n) j}
    (hw : ContDiff ℝ 1 ω) :
    IntegrableOn (sampleValue ω s) (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  have hg : ContDiff ℝ 2 (simplexExtension s) := by
    unfold simplexExtension
    split
    · rename_i h
      exact h.choose_spec.1 2
    · exact contDiff_const
  have ht := hg.continuous_fderiv (by decide)
  have dv (i : Fin j) : Continuous (fun x => fderiv ℝ (simplexExtension s) x
      (Pi.single i (1 : ℝ))) := ht.clm_apply continuous_const
  have cont : Continuous (sampleValue ω s) :=
    (hw.continuous.comp hg.continuous).eval (continuous_pi dv)
  have sub : OMA.S_wp_hodge_conjecture.stdSimplex j ⊆ Set.Icc (0 : Param j) (fun _ => 1) := by
    intro x hx
    exact ⟨hx.1,fun i => (Finset.single_le_sum (fun l _ => hx.1 l) (Finset.mem_univ i)).trans hx.2⟩
  exact (cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set sub

lemma simplex_mix (s : Simplex j (HSpace n)) {ω η : AmbientForm (HSpace n) j}
    (hw : ContDiff ℝ 1 ω) (he : ContDiff ℝ 1 η) (c : ℝ) :
    simplexPeriod (ω + c • η) s = simplexPeriod ω s + c • simplexPeriod η s := by
  let μ := volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex j)
  change (∫ t, sampleValue ω s t + c • sampleValue η s t ∂μ) =
    (∫ t, sampleValue ω s t ∂μ) + c • (∫ t, sampleValue η s t ∂μ)
  have i : Integrable (sampleValue ω s) μ := sample_integrable s hw
  have j' : Integrable (fun t => c • sampleValue η s t) μ :=
    (sample_integrable s he).smul c
  rw [integral_add i j',integral_smul]

lemma period_mix {ω η : AmbientForm (HSpace n) j}
    (hw : ContDiff ℝ 1 ω) (he : ContDiff ℝ 1 η) (c : ℝ) (u : Chain j (HSpace n)) :
    period (ω + c • η) u = period ω u + c • period η u := by
  unfold period Finsupp.sum
  rw [Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [simplex_mix s hw he c,Complex.real_smul,Complex.real_smul]
  ring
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
end Route04
end

noncomputable section

namespace Route04.Projection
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
end Route04.Projection
end

noncomputable section

namespace Route04.Moving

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

namespace Route04.Segre

section
open OMA.S_wp_hodge_conjecture GeometricExtension Set Filter
open scoped Classical Topology BigOperators
variable {n N m d D : ℕ} {X : Set (HSpace n)}

lemma hol_differentiable {U : Set (HChartSpace d)} {g : HChartSpace d → Row n ℂ}
    (h : HolLiftInto X U g) {x : HChartSpace d} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun t => projPt (g t)) x :=
  ((contDiffAt_projPt (h.2.2 x hx).1 1).differentiableAt one_ne_zero).comp x
    ((h.2.1.differentiableAt (h.1.mem_nhds hx)).restrictScalars ℝ)
end
end Route04.Segre
end

noncomputable section

namespace Route04.Bi
open OMA.S_wp_hodge_conjecture Moving Set
open scoped Classical BigOperators
variable {n : ℕ} {X : Set (HSpace n)}

theorem smooth_point {x : HSpace n} (alg : ProjAlg n X) (hx : x ∈ X) :
    SmoothProj n 0 {x} := by
  obtain ⟨u,nu,rfl⟩ := rep_of_mem alg hx
  refine ⟨projAlg_singleton nu,isConnected_singleton,?_⟩
  intro y _
  refine ⟨univ,univ,fun _ => u,fun _ => 0,⟨isOpen_univ,differentiableOn_const _,
    fun _ _ => ⟨nu,rfl⟩⟩,isOpen_univ,mem_univ _,?_,continuousOn_const,
    fun _ _ => Subsingleton.elim _ _,fun _ _ => Function.injective_of_subsingleton _⟩
  simp
end Route04.Bi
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
end Route04.Prism
end

noncomputable section

namespace Route04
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
end Route04
end

noncomputable section

namespace Route04.Flags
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
end Route04.Flags
end

noncomputable section

namespace Route04.Full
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
end Route04.Full
end

noncomputable section

namespace Route04.LocalInverse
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
end Route04.LocalInverse
end

noncomputable section

namespace Route04.Transverse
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
end Route04.Transverse
end

noncomputable section

namespace Route04.Morphism
open OMA.S_wp_hodge_conjecture Function Set Projection Transverse Filter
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
end Route04.Morphism
end

noncomputable section

namespace Route04.RayAvoid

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
end Route04.RayAvoid
end

noncomputable section

namespace Route04.Transverse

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
end Route04.Transverse
end

noncomputable section

namespace Route04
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
end Route04
end

noncomputable section

namespace Route04.Transverse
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
end Route04.Transverse
end

noncomputable section

namespace Route04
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
end Route04
end

noncomputable section

namespace Route04.Morphism
open OMA.S_wp_hodge_conjecture Function Set Projection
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
end Route04.Morphism
end

noncomputable section

namespace Route04.Labels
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
end Route04.Labels
end

noncomputable section

namespace Route04.Weighted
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
end Route04.Weighted
end

noncomputable section

namespace Route04.Transverse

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
end Route04.Transverse
end

noncomputable section

namespace Route04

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
end Route04
end

noncomputable section

namespace Route04.Weighted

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
end Route04.Weighted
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
end Route04.Prism
end

noncomputable section

namespace Route04.Weighted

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

lemma Core.any (t : Core j X U) (z : Rel X U c) (nz : ¬ Bounds X U c)
    (h : Rel X U a) : ∃ r : ℚ, Bounds X U (a-r • c) := by
  obtain ⟨v,_,_,sp⟩ := t
  obtain ⟨r,p⟩ := sp c z
  obtain ⟨s,q⟩ := sp a h
  have nr : r ≠ 0 := by
    rintro rfl
    exact nz (by simpa using p)
  have w := p.symm.scale (s / r)
  rw [smul_sub,smul_smul,div_mul_cancel₀ _ nr] at w
  exact ⟨_,q.trans w⟩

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

lemma read_period {N : ℕ} (η : AmbientForm (HSpace N) n) (c : Chain n (HSpace N)) :
    readForm η c = period η c := periods_eq _ _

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

lemma uniq (n : ℕ) : UniqueDiffOn ℝ (Domain n) := by
  apply uniqueDiffOn_convex convex_domain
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

namespace Route04.Cap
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

def clip (h : n=j+p) (φ : Simplex p E → ℚ) : Chain n E →ₗ[ℚ] Chain j E :=
  eval (join h (LinearMap.lsmul ℚ _) φ point)

lemma clip_point (h : n=j+p) (φ : Simplex p E → ℚ) (v : Simplex n E) :
    clip h φ (point v) = φ (part v (first h)) • point (part v (last h)) := by
  rw [clip,eval_point]; rfl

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
open Prism VerifiedStokes.W863AffineWords VerifiedStokes.SmoothReduction
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {n : ℕ}

lemma part_smooth {s : Simplex n E} (h : IsSmoothSimplex s)
    (v : Fin (j+1) → Fin (n+1)) : IsSmoothSimplex (part s v) := by
  have e : part s v = evaluate s (fun i => _root_.stdSimplex.vertex (v i)) := by
    apply ContinuousMap.ext
    intro x
    apply congrArg s
    exact (mix_vertices _).symm.trans (mix_pre (fun i => _root_.stdSimplex.vertex i) v x)
  rw [e]
  exact smooth_word h _

theorem clip_smooth (h : n=j+p) (φ : Simplex p E → ℚ) {c : Chain n E}
    (sc : IsSmoothChain c) : IsSmoothChain (clip h φ c) := by
  apply (mem_smooth _).mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro v hv
  rw [map_smul,clip_point]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact Finsupp.single_mem_supported ℚ 1 (part_smooth (sc _ (Finsupp.mem_support_iff.mp hv)) _)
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

section
open Prism
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {n : ℕ}

def cup (h : n=j+p) := join (E:=E) h (LinearMap.mul ℚ ℂ)
omit [NormedSpace ℝ E] in

lemma cup_apply (h : n=j+p) (φ : Simplex p E → ℂ) (ψ : Simplex j E → ℂ) (v : Simplex n E) :
    cup h φ ψ v = φ (part v (first h)) * ψ (part v (last h)) := rfl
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

namespace Route04.Coeff
open Set Function Filter MeasureTheory Area Geo OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X : Set H} {P : Chart E X} {x : H}
variable {j k : ℕ} {M : Projector X} {t : E}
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
end

section

def plug (A : H →L[ℝ] H) : Alt H j →L[ℝ] Alt H j :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM A

lemma plug_apply (A : H →L[ℝ] H) (b : Alt H j) (v : Fin j → H) :
    plug A b v = b (fun i => A (v i)) := rfl

lemma cd_plug {f : F → H →L[ℝ] H} {g : F → Alt H j}
    (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => plug (f x) (g x)) := by
  apply by_values
  intro v
  exact Route04.eval_smooth (v:=fun x => fun i => f x (v i))
    b (fun _ => a.clm_apply contDiff_const)
end
end Route04.Coeff
end

noncomputable section

namespace Route04.Coeff
open Set Function Filter MeasureTheory Area Geo OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X : Set H} {P : Chart E X} {x : H}
variable {j k : ℕ} {M : Projector X} {t : E}
    {α β γ : AmbientForm H j} {η θ : AmbientForm H (j+1)}

def field (M : Projector X) (α : AmbientForm H j) : AmbientForm H j :=
  fun x => plug (M.p x) (α x)

lemma field_apply (M : Projector X) (α : AmbientForm H j) (x : H) (v : Fin j → H) :
    field M α x v = α x (fun i => M.p x (v i)) := rfl

lemma cd_field (M : Projector X) (s : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (field M α) :=
  cd_plug M.cd s
end Route04.Coeff
end

noncomputable section

namespace Route04.Coeff
open Set Function Filter MeasureTheory Area Geo OMA.S_wp_hodge_conjecture Sweep
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {X : Set H} {P : Chart E X} {x : H}
variable {j k : ℕ} {M : Projector X} {t : E}
    {α β γ : AmbientForm H j} {η θ : AmbientForm H (j+1)}

def Tangent (M : Projector X) (α : AmbientForm H j) : Prop :=
  ∀ x ∈ X, field M α x = α x
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

def Balanced (M : Projector X) (μ : Measure X) (η : AmbientForm H (j+1)) : Prop :=
  ∀ α : AmbientForm H j, ContDiff ℝ ∞ α →
    (∫ y, inner ℝ (encode (η y.val)) (encode (field M (extDeriv α) y.val)) ∂μ) = 0
end Route04.Coeff
end

noncomputable section

namespace Route04.Wedge
open OMA.S_wp_hodge_conjecture ContinuousAlternatingMap Set Function
open scoped Classical BigOperators ContDiff Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q n : ℕ}

section

lemma alt_eval (A : E →L[ℝ] Alt E p) (w : Fin (p+1) → E) :
    alt E p A w = ∑ i : Fin (p+1), (-1:ℤ)^i.val • A (w i) (i.removeNth w) :=
  alternatizeUncurryFin_apply A w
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
end
end
end Route04.DR
end

noncomputable section

namespace Route04.Weighted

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
end Route04.Weighted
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

def NoPeriods (U : Set H) (α : AmbientForm H j) :=
  ∀ c : Chain j H, ChainIn U c → IsSmoothChain c → IsCycle c → readForm α c = 0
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

lemma pair_symm (a b : Alt H j) : pair a b = pair b a := real_inner_comm _ _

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

lemma cd_co (b : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (K.co η) := by
  apply ContDiff.sum
  intro i _
  exact (ins (vec H i)).contDiff.comp <|
    (b.fderiv_right (by simp)).clm_apply (K.cd.clm_apply contDiff_const)

lemma green (a : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ η) (t : Tangent M η) (m : x ∈ X) :
    ((j : ℝ)+1) * div M (fun y => K.J y (flux α η y)) x =
      ((j : ℝ)+1) * pair (α x) (K.co η x) + pair (K.twist α x) (η x) := by
  rw [K.div_J (flux_smooth a b) (flux_tangent t) m,tr_inner,co,pair_sum,twist,pair_alt]
  simp only [vec,ContinuousLinearMap.comp_apply,flux_diff a b,Finset.sum_add_distrib,mul_add]
end Parallel
end
end

section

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
end

section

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
end

section
open Diverge
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]

lemma restrict_int (μ : Measure X) [IsFiniteMeasure μ] [CompactSpace X]
    {f : H → ℝ} (a : Continuous f) : Integrable (fun y : X => f y.val) μ :=
  (a.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end

section

namespace Parallel
variable (K : Parallel M)

def spin (α : AmbientForm H j) : AmbientForm H j :=
  fun y => plug (K.J y) (α y)

lemma cd_spin (s : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (K.spin α) := cd_plug K.cd s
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

def freq (a b : ℕ) (z : ℂ) := z^a * (conj z)^b

def H (n : ℕ) : Submodule ℂ (ℂ → ℂ) :=
  Submodule.span ℂ {f | ∃ a b, a+b=n ∧ f=freq a b}

lemma freq_mem (a b : ℕ) : freq a b ∈ H (a+b) :=
  Submodule.subset_span ⟨a,b,rfl,rfl⟩

lemma grow (u v : ℂ) {f : ℂ → ℂ} (h : f ∈ H n) :
    (fun z => (u*z+v*conj z) * f z) ∈ H (n+1) := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,b,rfl,rfl⟩ := hf
    have x : freq (a+1) b ∈ H (a+b+1) := by rw [show a+b+1=a+1+b by omega]; exact freq_mem _ _
    have y : freq a (b+1) ∈ H (a+b+1) := by rw [Nat.add_assoc]; exact freq_mem _ _
    convert (H _).add_mem ((H _).smul_mem u x) ((H _).smul_mem v y) using 1
    funext z
    simp only [freq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_succ]
    ring
  | zero => simp only [Pi.zero_apply,mul_zero]; exact (H (n+1)).zero_mem
  | add x y _ _ a b =>
    simpa only [Pi.add_apply,mul_add,Pi.add_def] using (H _).add_mem a b
  | smul c f _ a =>
    convert (H _).smul_mem c a using 1
    funext z
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm]

lemma mix_coordinates {f g : ℂ → ℂ} (h : f ∈ H n) (k : g ∈ H n) :
    (fun z => z.re • f z + z.im • g z) ∈ H (n+1) := by
  convert (H _).add_mem (grow (1/2) (1/2) h) (grow (1/(2*I)) (-1/(2*I)) k) using 1
  funext z
  simp only [Pi.add_apply,real_smul,re_eq_add_conj,im_eq_sub_conj]
  ring
end

section

def size (j : ℕ) := 2*(j+1)

lemma positive (j : ℕ) : 0 < size j := by unfold size; omega

def root (j : ℕ) := exp (2 * Real.pi * I / (size j:ℂ))

lemma prim_root (j : ℕ) : IsPrimitiveRoot (root j) (size j) :=
  isPrimitiveRoot_exp _ (positive j).ne'

lemma norm_root (j : ℕ) : ‖root j‖ = 1 := (prim_root j).norm'_eq_one (positive j).ne'

lemma root_ne (j : ℕ) : root j ≠ 0 := norm_pos_iff.mp (by rw [norm_root]; norm_num)

def mode (i : Fin (j+1)) := freq i.val (j-i.val)

lemma mode_one (i : Fin (j+1)) : mode i 1 = 1 := by simp [mode,freq]

lemma mode_prod (i : Fin (j+1)) (x y : ℂ) : mode i (x*y) = mode i x * mode i y := by
  simp only [mode,freq,map_mul,mul_pow]; ring

lemma mode_pow (i : Fin (j+1)) (x : ℂ) (l : ℕ) : mode i (x^l) = (mode i x)^l := by
  induction l with
  | zero => rw [pow_zero,mode_one,pow_zero]
  | succ l ih => rw [pow_succ,mode_prod,ih,pow_succ]

lemma mode_end (i : Fin (j+1)) : (mode i (root j)) ^ size j = 1 := by
  rw [← mode_pow,(prim_root _).pow_eq_one,mode_one]

lemma mode_shift (i : Fin (j+1)) :
    mode i (root j) * (root j)^j = (root j)^(i.val+i.val) := by
  have t : (root j)^j = (root j)^(j-i.val)*(root j)^i.val := by
    rw [← pow_add,Nat.sub_add_cancel (show i.val ≤ j by omega)]
  rw [mode,freq,← inv_eq_conj (norm_root j),inv_pow,t,mul_assoc,← mul_assoc ((root j ^ (j-i.val))⁻¹),
    inv_mul_cancel₀ (pow_ne_zero _ (root_ne _)),one_mul,pow_add]

lemma mode_inj {a b : Fin (j+1)} (e : mode a (root j) = mode b (root j)) : a = b := by
  have g : (root j)^(a.val+a.val) = (root j)^(b.val+b.val) := by
    rw [← mode_shift a,← mode_shift b,e]
  have l := (prim_root j).pow_inj (by unfold size; omega) (by unfold size; omega) g
  exact Fin.ext (by omega)
end

section
variable {a b : Fin (j+1)}

def coeff (a : Fin (j+1)) (l : ℕ) : ℂ :=
  (size j:ℂ)⁻¹ * ((mode a (root j))⁻¹)^l

def read (a : Fin (j+1)) (f : ℂ → ℂ) : ℂ :=
  ∑ l ∈ Finset.range (size j), coeff a l * f ((root j)^l)

lemma read_mode (a b : Fin (j+1)) : read a (mode b) = if a=b then 1 else 0 := by
  let u := (mode a (root j))⁻¹ * mode b (root j)
  have q : read a (mode b) = (size j:ℂ)⁻¹ * ∑ l ∈ Finset.range (size j), u^l := by
    rw [read,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [coeff,mode_pow,mul_assoc,← mul_pow]
  rw [q]
  have nz : mode a (root j) ≠ 0 := by
    intro e
    have h := mode_end a
    rw [e,zero_pow (positive _).ne'] at h
    exact zero_ne_one h
  by_cases eq : a=b
  · subst b
    have e : u=1 := inv_mul_cancel₀ nz
    have p : (size j:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (positive _).ne'
    simp [e,p]
  have m : u ≠ 1 := fun h => eq (mode_inj ((inv_mul_eq_one₀ nz).mp h))
  have h : u ^ size j = 1 := by
    unfold u
    rw [mul_pow,inv_pow,mode_end,mode_end,inv_one,one_mul]
  rw [if_neg eq,geom_sum_eq m,h,sub_self,zero_div,mul_zero]

lemma read_add (a : Fin (j+1)) (f g : ℂ → ℂ) :
    read a (fun z => f z + g z) = read a f + read a g := by
  simp only [read,mul_add,Finset.sum_add_distrib]

lemma read_mul (a : Fin (j+1)) (u : ℂ) (f : ℂ → ℂ) :
    read a (fun z => u * f z) = u * read a f := by
  rw [read,read,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
end

section

theorem expand {f : ℂ → ℂ} (h : f ∈ H j) :
    (∑ a : Fin (j+1), read a f) = f 1 ∧
    ∀ (a : Fin (j+1)) z, read a (fun t => f (z*t)) = mode a z * read a f := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,b,eq,rfl⟩ := hf
    let x : Fin (j+1) := ⟨a,by omega⟩
    have g : freq a b = mode x := by
      unfold mode x
      simp only [show j-a=b by omega]
    rw [g]
    constructor
    · simp [read_mode,mode_one]
    intro y z
    simp_rw [mode_prod,read_mul,read_mode]
    by_cases q : y=x
    · rw [q]
    simp [q]
  | zero =>
    simp [read]
  | add f g _ _ u v =>
    constructor
    · change (∑ a : Fin (j+1), read a (fun t => f t + g t)) = f 1 + g 1
      simp_rw [read_add]
      rw [Finset.sum_add_distrib,u.1,v.1]
    intro a z
    change read a (fun t => f (z*t) + g (z*t)) =
      mode a z * read a (fun t => f t + g t)
    rw [read_add,read_add,u.2,v.2,mul_add]
  | smul c f _ u =>
    constructor
    · change (∑ a : Fin (j+1), read a (fun t => c * f t)) = c * f 1
      simp_rw [read_mul]
      rw [← Finset.mul_sum,u.1]
    intro a z
    change read a (fun t => c * f (z*t)) = mode a z * read a (fun t => c * f t)
    rw [read_mul,read_mul,u.2,mul_left_comm]
end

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

def rot (z : ℂ) (x : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  z.re • ContinuousLinearMap.id ℝ _ + z.im • J x

lemma rot_apply (z : ℂ) (x v : HSpace n) :
    rot z x v = z.re • v + z.im • comm x v := rfl

lemma rot_chart (h : HolLiftInto X U g) (a : u ∈ U) (v : HChartSpace d) (z : ℂ) :
    rot z (projPt (g u)) (fderiv ℝ (fun y => projPt (g y)) u v) =
      fderiv ℝ (fun y => projPt (g y)) u (z • v) := by
  have e : (z.re • v + z.im • (I • v)) = z • v := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,real_smul,smul_eq_mul]
    rw [← mul_assoc,← add_mul,re_add_im]
  rw [rot_apply,comm_chart h a,← map_smul,← map_smul,← map_add,e]

lemma cd_rot (z : ℂ) (v : HSpace n) : ContDiff ℝ ∞ (fun x => rot z x v) := by
  simp_rw [rot_apply]
  apply contDiff_const.add
  suffices c : ContDiff ℝ ∞ (fun x => comm x v) from
    (show ContDiff ℝ ∞ (fun _ : HSpace n => z.im) from contDiff_const).smul c
  apply contDiff_pi.mpr
  intro i
  unfold comm prodM
  fun_prop

def spun (z : ℂ) (α : AmbientForm (HSpace n) j) : AmbientForm (HSpace n) j :=
  fun x => (α x).compContinuousLinearMap (rot z x)

lemma spun_apply (z : ℂ) (α : AmbientForm (HSpace n) j) (x) (v) :
    spun z α x v = α x (fun i => rot z x (v i)) := rfl

lemma cd_spun (z : ℂ) (h : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (spun z α) :=
  by_values fun v => Route04.eval_smooth (v:=fun x i => rot z x (v i)) h (fun _ => cd_rot _ _)
end
end

section

def mask (S : Finset (Fin j)) (x : HSpace n) (z : ℂ) (v : Fin j → HSpace n) :=
  fun i => if i ∈ S then rot z x (v i) else v i

lemma partial_freq (A : Alt (HSpace n) j) (x : HSpace n) (v : Fin j → HSpace n)
    (S : Finset (Fin j)) : (fun z => A (mask S x z v)) ∈ H S.card := by
  induction S using Finset.induction_on generalizing v with
  | empty =>
    rw [Finset.card_empty]
    convert (H 0).smul_mem (A v) (freq_mem 0 0) using 1
    funext z
    have e : mask ∅ x z v = v := by funext i; simp [mask]
    simp [e,freq]
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    convert mix_coordinates (ih v) (ih (update v i (comm x (v i)))) using 1
    funext z
    have e : mask (insert i S) x z v =
        update (mask S x z v) i (z.re • v i + z.im • comm x (v i)) := by
      funext l
      by_cases t : l=i
      · subst l; simp [mask,rot_apply]
      simp [mask,t]
    have a : update (mask S x z v) i (v i) = mask S x z v := by
      funext l
      by_cases t : l=i
      · subst l; simp [mask,hi]
      simp [t]
    have b : update (mask S x z v) i (comm x (v i)) =
        mask S x z (update v i (comm x (v i))) := by
      funext l
      by_cases t : l=i
      · subst l; simp [mask,hi]
      simp [mask,t]
    rw [e,A.map_update_add,A.map_update_smul,A.map_update_smul,a,b]

theorem spun_freq (α : AmbientForm (HSpace n) j) (x) (v : Fin j → HSpace n) :
    (fun z => spun z α x v) ∈ H j := by
  have e : ∀ z, mask Finset.univ x z v = fun i => rot z x (v i) := by
    intro z; funext i; simp [mask]
  simpa only [e,spun_apply,Finset.card_univ,Fintype.card_fin]
    using partial_freq (α x) x v Finset.univ
end

section
open Complex

abbrev Tuple (d j : ℕ) := Fin (j+1) → HChartSpace d

def drift (A : HChartSpace d →L[ℝ] Alt (HChartSpace d) j)
    (w v : Tuple d j) : ℂ :=
  ∑ i : Fin (j+1), (-1:ℤ)^i.val • A (w i) (i.removeNth v)
variable {A : HChartSpace d →L[ℝ] Alt (HChartSpace d) j}

lemma drift_mix (a b : ℝ) (u v w : Tuple d j) :
    drift A (a • u + b • v) w = a • drift A u w + b • drift A v w := by
  rw [drift,drift,drift,Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,smul_add]
  rw [smul_comm ((-1:ℤ)^_) a,smul_comm ((-1:ℤ)^_) b]

lemma drift_back (z : ℂ) (h : ‖z‖ = 1) (v : Tuple d j) :
    z.re • (z • v) + z.im • (-I • z • v) = v := by
  have e : (z.re : ℂ) + (z.im : ℂ) * -I = conj z := by
    simpa using re_add_im (conj z)
  have q : conj z * z = 1 := by rw [mul_comm,mul_conj,normSq_eq_norm_sq,h]; simp
  funext i k
  simp only [Pi.smul_apply,Pi.add_apply,real_smul,smul_eq_mul]
  rw [← mul_assoc (z.im:ℂ),← add_mul,e,← mul_assoc,q,one_mul]

lemma drift_circle (h : ∀ v, drift A v v = 0) (k : ∀ v, drift A v (I • v) = 0)
    (z : ℂ) (n : ‖z‖ = 1) (v : Tuple d j) :
    drift A v (z • v) = 0 := by
  have a := k (-I • z • v)
  rw [smul_smul I (-I),mul_neg,I_mul_I,neg_neg,one_smul] at a
  have b := drift_mix (A:=A) z.re z.im (z • v) (-I • z • v) (z • v)
  rwa [drift_back z n,h,a,smul_zero,smul_zero,zero_add] at b
end

section

abbrev project (g : HChartSpace d → Vec n) := fun y => projPt (g y)

lemma project_smooth (h : HolLiftInto X U g) (a : u ∈ U) :
    ContDiffAt ℝ ∞ (project g) u :=
  (VerifiedStokes.W863HolomorphicCharts.projected h).contDiffAt (h.1.mem_nhds a)

lemma drag_at (h : HolLiftInto X U g) (a : u ∈ U) (c : ContDiff ℝ ∞ α) :
    DifferentiableAt ℝ (drag (project g) α) u := by
  have d := project_smooth h a
  exact ((c.differentiable (by simp) _).comp u (d.differentiableAt (by simp)))
    |>.continuousAlternatingMapCompContinuousLinearMap
      ((d.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero)

lemma deriv_chart (h : HolLiftInto X U g) (a : u ∈ U) (c : ContDiff ℝ ∞ α) :
    extDeriv (drag (project g) α) u = drag (project g) (extDeriv α) u :=
  extDeriv_pullback (c.differentiable (by simp) _) (project_smooth h a) (by simp; decide)

def twist (z : ℂ) : Alt (HChartSpace d) j →L[ℝ] Alt (HChartSpace d) j :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (z • ContinuousLinearMap.id ℝ _)

lemma chart_twist (h : HolLiftInto X U g) (a : u ∈ U) (α : AmbientForm (HSpace n) j)
    (z : ℂ) :
    drag (project g) (spun z α) u = twist z (drag (project g) α u) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [drag_apply,spun_apply]
  simp_rw [show ∀ v, rot z (project g u) (fderiv ℝ (project g) u v) =
    fderiv ℝ (project g) u (z • v) from fun v => rot_chart h a v z]
  rfl
end

section
open Complex

section

def TangentClosed (X : Set (HSpace n)) (d : ℕ) (α : AmbientForm (HSpace n) j) :=
  ∀ p ∈ tangentData X d, ∀ v : Fin (j+1) → HChartSpace d,
    extDeriv α p.1 (fun i => p.2 (v i)) = 0

lemma at_chart (c : ContDiff ℝ ∞ α) (z : ℂ) (h : HolLiftInto X U g)
    (a : u ∈ U) (v : Tuple d j) :
    extDeriv (spun z α) (project g u) (fun i => fderiv ℝ (project g) u (v i)) =
      drift (fderiv ℝ (drag (project g) α) u) v (z • v) := by
  have e : drag (project g) (spun z α) =ᶠ[𝓝 u] ⇑(twist z) ∘ drag (project g) α :=
    Filter.eventually_of_mem (h.1.mem_nhds a) fun _ k => chart_twist h k α z
  have k := ((twist (d:=d) (j:=j) z).hasFDerivAt.comp u (drag_at h a c).hasFDerivAt)
  change drag (project g) (extDeriv (spun z α)) u v = _
  rw [← deriv_chart h a (cd_spun z c)]
  change alt _ _ (fderiv ℝ (drag (project g) (spun z α)) u) v = _
  rw [alt_eval,e.fderiv_eq,k.fderiv]
  rfl

lemma spun_one (α : AmbientForm (HSpace n) j) : spun 1 α = α := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp [spun_apply,rot_apply]

lemma rotated_closed (c : ContDiff ℝ ∞ α) (h : TangentClosed X d α)
    (w : TangentClosed X d (spun I α)) (z : ℂ) (nz : ‖z‖ = 1) :
    TangentClosed X d (spun z α) := by
  rintro _ ⟨U,g,hg,u,hu,rfl⟩ v
  let p := (project g u,fderiv ℝ (project g) u)
  have t : p ∈ tangentData X d := ⟨U,g,hg,u,hu,rfl⟩
  rw [at_chart c z hg hu]
  apply drift_circle _ _ z nz v
  · intro y
    have k := at_chart c 1 hg hu y
    rw [spun_one,one_smul] at k
    exact k.symm.trans (h p t y)
  · exact fun y => (at_chart c I hg hu y).symm.trans (w p t y)
end

section

def piece (a : Fin (j+1)) (α : AmbientForm (HSpace n) j) : AmbientForm (HSpace n) j :=
  ∑ l ∈ Finset.range (size j), coeff a l • spun ((root j)^l) α

lemma piece_apply (a : Fin (j+1)) (α : AmbientForm (HSpace n) j) (x) (v) :
    piece a α x v = read a (fun z => spun z α x v) := by
  simp only [piece,Finset.sum_apply,ContinuousAlternatingMap.sum_apply,Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,read]

lemma sum_pieces (α : AmbientForm (HSpace n) j) :
    ∑ a : Fin (j+1), piece a α = α := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [Finset.sum_apply,ContinuousAlternatingMap.sum_apply,piece_apply]
  rw [(expand (spun_freq α x v)).1,spun_one]

lemma spin_eval (α : AmbientForm (HSpace n) j) {p} (h : p ∈ tangentData X d)
    (z : ℂ) (v : Fin j → HChartSpace d) :
    spun z α p.1 (fun i => p.2 (v i)) = α p.1 (fun i => p.2 (z • v i)) := by
  obtain ⟨U,g,hg,u,hu,rfl⟩ := h
  exact congrArg (fun A : Alt (HChartSpace d) j => A v) (chart_twist hg hu α z)

theorem piece_character (a : Fin (j+1)) (α : AmbientForm (HSpace n) j)
    {p} (h : p ∈ tangentData X d) :
    Weight.Character ((piece a α p.1).compContinuousLinearMap p.2) a.val (j-a.val) := by
  intro z _ v
  change piece a α p.1 (fun i => p.2 (z • v i)) = mode a z * piece a α p.1 (fun i => p.2 (v i))
  rw [piece_apply,piece_apply,← (expand (spun_freq α p.1 (fun i => p.2 (v i)))).2 a z]
  apply congrArg (read a)
  funext t
  rw [spin_eval α h,spin_eval α h (z*t),mul_comm z t]
  simp_rw [smul_smul]
end
end

section

lemma d_scale {x : HSpace n} (h : DifferentiableAt ℝ α x)
    (z : ℂ) (v : Fin (j+1) → HSpace n) :
    extDeriv (z • α) x v = z • extDeriv α x v := by
  change alt _ _ (fderiv ℝ (z • α) x) v = z • alt _ _ (fderiv ℝ α x) v
  rw [alt_eval,alt_eval,fderiv_const_smul h,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm ((-1:ℤ)^i.val) z _

def closed (X : Set (HSpace n)) (d j : ℕ) : Submodule ℂ (AmbientForm (HSpace n) j) where
  carrier := {α | ContDiff ℝ ∞ α ∧ TangentClosed X d α}
  zero_mem' := by
    refine ⟨contDiff_const,?_⟩
    intro p _ v
    rw [DR.zero_closed univ j _ (mem_univ _)]
    rfl
  add_mem' := by
    rintro a b ⟨sa,ha⟩ ⟨sb,hb⟩
    refine ⟨sa.add sb,?_⟩
    intro p i v
    rw [extDeriv_add (sa.differentiable (by simp) _) (sb.differentiable (by simp) _)]
    rw [ContinuousAlternatingMap.add_apply,ha p i v,hb p i v,add_zero]
  smul_mem' := by
    rintro z a ⟨s,h⟩
    refine ⟨contDiff_const.smul s,?_⟩
    intro p i v
    rw [d_scale (s.differentiable (by simp) _) z,h p i v,smul_zero]

lemma mem_closed : α ∈ closed X d j ↔ ContDiff ℝ ∞ α ∧ TangentClosed X d α := Iff.rfl
end

section
open Weight

lemma pure_piece (c : ContDiff ℝ ∞ α) (h : TangentClosed X d α)
    (w : TangentClosed X d (spun Complex.I α)) (a : Fin (j+1)) :
    IsPure (tangentData X d) a.val (j-a.val) (piece a α) := by
  have b : piece a α ∈ closed X d j := by
    unfold piece
    apply Submodule.sum_mem
    intro l _
    apply Submodule.smul_mem
    exact mem_closed.mpr ⟨cd_spun _ c,rotated_closed c h w _ (by rw [norm_pow,norm_root,one_pow])⟩
  obtain ⟨sm,t⟩ := mem_closed.mp b
  exact ⟨contDiff_infty.mp sm,fun p q => ⟨t p q,piece_character a α q⟩⟩
end
end Route04.Dc
end

noncomputable section

namespace Route04.PD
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
end Route04.PD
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

def row {F : Type} [AddCommGroup F] [Module ℚ F]
    (f : Chain n E →ₗ[ℚ] F) (v : Simplex n E) := f (point v)

def Kills {F : Type} [AddCommGroup F] [Module ℚ F]
    (X : Set E) (f : Chain n E →ₗ[ℚ] F) :=
  ∀ c, ChainIn X c → f (boundary n c) = 0

def cx (f : RatRows E p) : Rows E p := (Algebra.linearMap ℚ ℂ).comp f

def project (T : ℂ →ₗ[ℚ] ℚ) (f : Rows E p) : RatRows E p := T.comp f

def bilinear (h : n=j+p) (v : Simplex n E) : Rows E p →ₗ[ℂ] Rows E j →ₗ[ℂ] ℂ where
  toFun f :=
    { toFun := fun g => row f (part v (first h)) * row g (part v (last h))
      map_add' := fun a b => by simp [row,mul_add]
      map_smul' := fun t a => by simp [row,mul_left_comm] }
  map_add' a b := by ext1 g; simp [row,add_mul]
  map_smul' t a := by ext1 g; simp [row,mul_assoc]

def pairing (h : n=j+p) (c : Chain n E) : Rows E p →ₗ[ℂ] Rows E j →ₗ[ℂ] ℂ :=
  eval (bilinear h) c

lemma pairing_eq (h : n=j+p) (c : Chain n E) (f : Rows E p) (g : Rows E j) :
    pairing h c f g = eval (cup h (row f) (row g)) c := by
  rw [← expand c,pairing,map_sum,map_sum,LinearMap.sum_apply,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,eval_point,eval_point]
  rfl

lemma pairing_rat (h : n=j+p) (c : Chain n E) (f : RatRows E p) (g : Rows E j) :
    pairing h c (cx f) g = g (clip h (row f) c) := by
  rw [pairing_eq,← expand c,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_smul,map_smul,map_smul,eval_point,clip_point,map_smul,cup_apply]
  simp [row,cx,Rat.smul_def]

lemma Kills.cocy {X : Set E} {f : RatRows E p} (h : Kills X f) : Cocy X (row f) := by
  intro v hv
  have a := h _ (allowed_iff.mp (point_allowed hv))
  simpa only [cob,row,boundary_point,map_sum,map_smul] using a

lemma Kills.fills {F : Type} [AddCommGroup F] [Module ℚ F] {X : Set E}
    {f : Chain p E →ₗ[ℚ] F} (h : Kills X f)
    {a : Chain p E} (ha : Fills X a) : f a = 0 := by
  obtain ⟨b,hb,rfl⟩ := ha
  exact h _ hb
end Route04.Cap
end

noncomputable section

namespace Route04.PD
open OMA.S_wp_hodge_conjecture Set Function Prism Weighted MV
open VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators Topology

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
end
end
end Route04.PD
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

lemma Kills.project {f : Rows E j} (h : Kills X f) (T : ℂ →ₗ[ℚ] ℚ) :
    Kills X (Cap.project T f) := by
  intro b hb
  rw [Cap.project,LinearMap.comp_apply,h _ hb,map_zero]

lemma Kills.eq {f : Chain j E →ₗ[ℚ] B} (h : Kills X f) {x y : Chain j E}
    (k : Fills X (x-y)) : f x = f y := by
  have a := h.fills k
  rwa [map_sub,sub_eq_zero] at a
variable [NormedSpace ℝ E]
end Route04.Cap
end

noncomputable section

namespace Route04.RealAlg
open Polynomial Filter Set
open scoped Classical Topology BigOperators Polynomial
variable {P Q R : ℝ[X]} {x : ℝ}

section
open OMA.S_wp_hodge_conjecture VerifiedStokes.PairCompact
variable {n : ℕ}

abbrev Pos (n : ℕ) := Fin (n+1)
variable {z : Pos n → ℂ} {m : HSpace n}

def raw (z : Pos n → ℂ) := ∑ j, z j * star (z j)

def column (m : HSpace n) (j : Pos n) := fun i => m (i,j)

lemma column_proj (z : Pos n → ℂ) (j : Pos n) :
    column (projPt z) j = (star (z j) / raw z) • z := by
  funext i
  simp only [column,projPt,raw,Pi.smul_apply,smul_eq_mul]
  ring
end
end Route04.RealAlg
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

lemma turn_rot (z v : Geo.Mat n) : (embed n).symm (turn n z v) =
    Dc.rot I ((embed n).symm z) ((embed n).symm v) := by
  rw [turn_apply,ContinuousLinearEquiv.symm_apply_apply,Dc.rot_apply,I_re,I_im,zero_smul,
    zero_add,one_smul]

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

lemma cpx_apply (s : SmoothProj n d Y) (N : Projector (Geo.copy Y)) (z u : Geo.Mat n) :
    (complexStructure s N).parallel.J z u = turn n z (N.p z u) := rfl
end

section
variable {ξ : AmbientForm (HSpace n) j}

lemma spin_transport (s : SmoothProj n d Y) (N : Projector (Geo.copy Y))
    (ξ : AmbientForm (HSpace n) j) :
    EqOn (field N ((complexStructure s N).parallel.spin (drag (embed n).symm ξ)))
      (field N (drag (embed n).symm (Dc.spun I ξ))) (Geo.copy Y) := by
  intro z m
  apply ContinuousAlternatingMap.ext
  intro v
  rw [field_apply,field_apply,Parallel.spin,plug_apply,drag_apply,drag_apply,Dc.spun_apply,
    (embed n).symm.hasFDerivAt.fderiv]
  apply congrArg (ξ _)
  funext i
  change (embed n).symm (turn n z (N.p z (N.p z (v i)))) =
    Dc.rot I ((embed n).symm z) ((embed n).symm (N.p z (v i)))
  rw [N.idem m,turn_rot]

lemma pullback_closed (N : Projector (Geo.copy Y)) (a : ContDiff ℝ ∞ ξ)
    (c : Harm.Closed N (drag (embed n).symm ξ)) : Dc.TangentClosed Y d ξ := by
  rintro _ ⟨V,g,h,y,l,rfl⟩ v
  let q := projPt (g y)
  have m := copy_emb (h.2.2 _ l).2
  have e := c (embed n q) m
  rw [d_drag (embed n).symm.contDiff a] at e
  let w := fun i => embed n (fderiv ℝ (Dc.project g) y (v i))
  have b := congrArg (fun p : Alt (Geo.Mat n) (j+1) => p w) e
  rw [field_apply,drag_apply,(embed n).symm.hasFDerivAt.fderiv,
    ContinuousLinearEquiv.symm_apply_apply] at b
  change extDeriv ξ q (fun i => (embed n).symm (N.p (embed n q) (w i))) = 0 at b
  simp only [w,q,projected N h l,ContinuousLinearEquiv.symm_apply_apply] at b
  exact b

lemma to_tangent (s : SmoothProj n d Y) (N : Projector (Geo.copy Y)) (a : ContDiff ℝ ∞ ξ)
    (c : Harm.Closed N ((complexStructure s N).parallel.spin (drag (embed n).symm ξ))) :
    Dc.TangentClosed Y d (Dc.spun I ξ) :=
  pullback_closed N (Dc.cd_spun I a) <| Harm.Closed.congr
    ((complexStructure s N).parallel.cd_spin (cd_drag (embed n).symm.contDiff a))
    (cd_drag (embed n).symm.contDiff (Dc.cd_spun I a)) c (spin_transport s N ξ)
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

namespace Route04.Cp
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

section
variable {B W : Set (HSpace n)} {a b : Chain (2*d) (HSpace n)}

lemma top_not_filled (s : SmoothProj n d B) (h : Orientation B a) : ¬ Fills B a := by
  obtain ⟨x,hx⟩ := s.2.1.1
  exact fun f => h.core _ hx (Bounds.of_fills f)

theorem top_span (s : SmoothProj n d B) (h : Orientation B a) (i : ChainIn B b) (z : IsCycle b) :
    ∃ r : ℚ, Fills B (b-r • a) := by
  obtain ⟨x,hx⟩ := s.2.1.1
  have L := projective s
  obtain ⟨r,t⟩ := Core.any (L.point x hx).2 ⟨h.inside,zero_border h.cycle⟩
    (h.core x hx) ⟨i,zero_border z⟩
  refine ⟨r,by_contra fun f => ?_⟩
  have u := (show Rel B ∅ b from ⟨i,zero_border z⟩).sub
    ((show Rel B ∅ a from ⟨h.inside,zero_border h.cycle⟩).scale r)
  apply L.all_points (Tube.compact s.1) s.2.1.2 u.inside _ f x hx t
  exact (Rel.iff_empty.mp u).2
end

section
open Projection Transverse

section
variable {X' Y' : Set (HSpace n)} {b : Chain j (HSpace n)}
    {M : Operator n d} {i : Fin (n+1)} {z : Vec n}

section

def columnMove (M : Operator n d) (i : Fin (n+1)) (w : Vec d) :=
  M + (ContinuousLinearMap.proj i : Vec n →L[ℂ] ℂ).smulRight w

lemma move_cont (M : Operator n d) (i : Fin (n+1)) : Continuous (columnMove M i) :=
  continuous_const.add ((ContinuousLinearMap.smulRightL ℂ (Vec n) (Vec d)
    (ContinuousLinearMap.proj i)).continuous)

lemma move_zero (M : Operator n d) (i : Fin (n+1)) : columnMove M i 0 = M := by
  ext v j
  change (M v + v i • (0:Vec d)) j = _
  simp

def offender (M : Operator n d) (i : Fin (n+1)) (x : HSpace n) :=
  -(x (i,i))⁻¹ • M (RealAlg.column x i)

lemma offender_diff (M : Operator n d) {x : HSpace n} (a : x (i,i) ≠ 0) :
    DifferentiableAt ℝ (offender M i) x := by
  have p : DifferentiableAt ℝ (fun x : HSpace n => (x (i,i))⁻¹) x :=
    (differentiableAt_apply (𝕜:=ℝ) (i,i) x).inv a
  have c : DifferentiableAt ℝ (fun x : HSpace n => RealAlg.column x i) x := by
    unfold RealAlg.column; fun_prop
  exact p.neg.smul ((M.restrictScalars ℝ).differentiableAt.comp x c)

lemma offender_eq (a : z i ≠ 0) {w : Vec d} (e : columnMove M i w z = 0) :
    offender M i (projPt z) = w := by
  let u := RealAlg.column (projPt z) i
  have m : columnMove M i w u = 0 := by
    rw [show u = _ from RealAlg.column_proj z i,map_smul,e,smul_zero]
  change M u + u i • w = 0 at m
  have h : u i ≠ 0 := Secants.diag_ne a
  change -(u i)⁻¹ • M u = w
  rw [eq_neg_of_add_eq_zero_left m,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ h]
end

section

lemma chain_dim {g : E → F} {U : Set E} (df : ∀ x ∈ U, DifferentiableAt ℝ g x)
    (s : IsSmoothChain c) : dimH (g '' (foot c ∩ U)) ≤ j := by
  let I := ↥c.support
  choose f a h using fun v : I => s v.val (Finsupp.mem_support_iff.mp v.property)
  have sub : g '' (foot c ∩ U) ⊆ ⋃ v : I, (g ∘ f v) '' (f v ⁻¹' U) := by
    rintro _ ⟨x,⟨hx,m⟩,rfl⟩
    obtain ⟨v,i,t,rfl⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨⟨v,i⟩,_,show f ⟨v,i⟩ _ ∈ U from (h ⟨v,i⟩ t).symm ▸ m,
      congrArg g (h ⟨v,i⟩ t)⟩
  apply (dimH_mono sub).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro v
  have d : Differentiable ℝ (f v) := (a v 1).differentiable (by simp)
  have e : ∀ x ∈ f v ⁻¹' U, DifferentiableAt ℝ (g ∘ f v) x :=
    fun x hx => (df _ hx).comp x (d x)
  simpa [Param] using dimH_by_pointwise_bound (f:=g ∘ f v) (U:=f v ⁻¹' U)
    (fun x hx => (e x hx).isBigO_sub.bound)

lemma avoid_column (s : IsSmoothChain b) (l : j < 2*(d+1))
    {P : Operator n d → Prop} (p : ∀ᶠ R in 𝓝 M, P R) (i : Fin (n+1)) :
    ∃ w, P (columnMove M i w) ∧
      ∀ z, projPt z ∈ foot b → z i ≠ 0 → columnMove M i w z ≠ 0 := by
  let U := {x : HSpace n | x (i,i) ≠ 0}
  have a : dimH (offender M i '' (foot b ∩ U)) < finrank ℝ (Vec d) := by
    apply (chain_dim (fun _ h => offender_diff M h) s).trans_lt
    rw [← finrank_mul_finrank ℝ ℂ (Vec d),Complex.finrank_real_complex]
    simpa [Vec] using (Nat.cast_lt.mpr l : (j:ENNReal) < ((2*(d+1):ℕ):ENNReal))
  have r : ∀ᶠ w in 𝓝 0, P (columnMove M i w) := by
    apply (move_cont M i).continuousAt.eventually
    rwa [move_zero]
  obtain ⟨w,u,k⟩ := mem_closure_iff_nhds.mp (dense_compl_of_dimH_lt_finrank a 0) _ r
  exact ⟨w,u,fun z m h e => k ⟨_,⟨m,Secants.diag_ne h⟩,offender_eq h e⟩⟩
end

section

lemma extend_project (k : IsCompact X') (u : X' ⊆ space n) {L : Rows n d}
    (nb : NoBase X' L) :
    ∃ G : C(HSpace n,HSpace d), MapsTo G X' (space d) ∧ EqOn G (Projection.project L) X' := by
  have a : ContinuousOn (Projection.project L) X' := by
    intro x hx
    obtain ⟨z,nz,rfl⟩ := u hx
    have q : tr (raw L (projPt z)) ≠ 0 := by
      rw [tr_raw]
      exact div_ne_zero (normSum_ne_zero' (nb z nz hx)) (normSum_ne_zero' nz)
    have c (a) : Continuous (fun x => raw L x a) := by unfold raw; fun_prop
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    exact (c i).continuousAt.div (continuous_finsetSum _ (fun j _ => c (j,j))).continuousAt q
  obtain ⟨G,h⟩ := extend_map k.isClosed a
  refine ⟨G,?_,h⟩
  intro x hx
  obtain ⟨z,nz,rfl⟩ := u hx
  exact ⟨_,nb z nz hx,((h hx).trans (project_point _ nz)).symm⟩
end
end
end
end Route04.Cp
end

noncomputable section

namespace Route04.Hp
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

lemma prod_pt (h : m=j+p) (q : RatRows E p) (u : RatRows E j) (s : Simplex m E) :
    prod h q u (point s) = row q (part s (Cap.first h)) * row u (part s (Cap.last h)) := by
  rw [prod,LinearMap.comp_apply,clip_point,map_smul]; rfl

lemma vanish_left (h : m=j+p) (a : Null X q) (b : Kills X u) : Null X (prod h q u) :=
  fun _ i z => b.fills (a.cap h i z)

lemma row_ext {a b : RatRows E p} (e : ∀ s, a (point s) = b (point s)) : a=b := by
  apply LinearMap.ext; intro c
  exact act_eq a b (fun s _ => e s) (show ChainIn univ c from fun _ _ _ => mem_univ _)
end

section
open VerifiedStokes.W863RegisteredSubdivision VerifiedStokes.W863SmallChains MV

lemma mono_null (a : Null X q) (s : U ⊆ X) : Null U q := fun _ i z => a _ (enlarge i s) z

lemma mono_closed (a : Kills X q) (s : U ⊆ X) : Kills U q := fun _ i => a _ (enlarge i s)
end

section
open Projection Transverse MV
open Moving (motion motion_point motion_at path_apply path_zero path_one)
variable {B : Set (HSpace n)} {b : Chain j (HSpace n)} {M : Transverse.Operator n d}
  {L : Vec d →ₗ[ℂ] Vec n}

section

theorem collapse (i : ChainIn B b) (z : IsCycle b) (s : B ⊆ space n)
    (k : NoBase B (rows M)) (r : ∀ v, M (L v) = v) :
    ∃ a, ChainIn {x | ∃ v : Vec d, v ≠ 0 ∧ projPt (L v) = x} a ∧
      IsCycle a ∧ Fills (space n) (b - a) := by
  let P := L.comp M.toLinearMap
  have ne (t : ℝ) (w : Vec n) (nw : w ≠ 0) (h : projPt w ∈ B) :
      Moving.path P t w ≠ 0 := by
    have y : M (P w) = M w := r _
    have e : M (Moving.path P t w) = M w := by
      rw [path_apply,map_add,map_smul,map_smul,y,← add_smul,sub_add_cancel,one_smul]
    intro l
    apply k w nw h
    rw [value_rows,← e,l,map_zero]
  let H : Prism.Motion (HSpace n) := {
    domain := B
    move := motion P
    continuous := by
      intro t x h
      obtain ⟨w,nw,rfl⟩ := s h
      exact motion_at _ _ nw (ne t w nw h)
    start := by
      intro x h
      obtain ⟨w,nw,rfl⟩ := s h
      rw [motion_point _ _ nw,path_zero] }
  apply move_cycle H i z
  · intro t x h
    obtain ⟨w,nw,rfl⟩ := s h
    change motion P _ ∈ space n
    rw [motion_point _ _ nw]
    exact ⟨_,ne t w nw h,rfl⟩
  intro x h
  obtain ⟨w,nw,rfl⟩ := s h
  change ∃ v, v ≠ 0 ∧ projPt (L v) = motion P _
  rw [motion_point _ _ nw,path_one]
  exact ⟨M w,by simpa only [value_rows] using k w nw h,rfl⟩

def pushV (n : ℕ) : Vec n →ₗ[ℂ] Vec (n+1) where
  toFun := extendV
  map_add' := by
    intro u v; funext i
    cases i using Fin.cases with
    | zero => simp [extendV]
    | succ i => rfl
  map_smul' := by
    intro a v; funext i
    cases i using Fin.cases with
    | zero => simp [extendV]
    | succ i => rfl

def delV (n : ℕ) : Transverse.Operator (n+1) n := ContinuousLinearMap.pi fun i =>
  ContinuousLinearMap.proj i.succ

lemma get_wall {a : Chain j (MatSpace (n+1))} (l : j < 2*(n+1)) (s : IsSmoothChain a) :
    ∃ M : Transverse.Operator (n+1) n, NoBase (foot a) (rows M) ∧ ∀ v, M (pushV n v) = v := by
  obtain ⟨w,_,h⟩ := avoid_column s l (M:=delV n) (P:=fun _ => True) (Eventually.of_forall fun _ => trivial) 0
  refine ⟨columnMove (delV n) 0 w,?_,?_⟩
  · intro z nz m
    rw [value_rows]
    by_cases e : z 0 = 0
    · change tailV z + z 0 • w ≠ 0
      rw [e,zero_smul,add_zero]
      intro t
      apply nz
      funext i
      cases i using Fin.cases with
      | zero => exact e
      | succ i => exact congrFun t i
    exact h z m e
  intro v
  change v + (0:ℂ) • w = v
  rw [zero_smul,add_zero]
end

section
open VerifiedStokes.SmoothReduction

section

def wall (n : ℕ) := addP n '' space n

lemma in_space (n : ℕ) : MapsTo (addP n) (space n) (space (n+1)) :=
  to_away.mono_right sdiff_subset

lemma wall_sub (n : ℕ) : wall n ⊆ space (n+1) := (in_space n).image_subset

lemma wall_back (n : ℕ) : MapsTo (subP n) (wall n) (space n) := by
  rintro _ ⟨v,hv,rfl⟩
  exact hv

lemma back_eq {x : MatSpace (n+1)} (h : x ∈ wall n) : addP n (subP n x) = x := by
  obtain ⟨_,_,rfl⟩ := h; rfl

lemma smooth_add (n : ℕ) : ContDiff ℝ ∞ (addP n) := by
  apply contDiff_pi.mpr
  rintro ⟨i,j⟩
  cases i using Fin.cases with
  | zero => exact contDiff_const
  | succ i =>
    cases j using Fin.cases with
    | zero => exact contDiff_const
    | succ j => exact contDiff_apply ℝ _ (i,j)

lemma slide_wall {a : Chain j (MatSpace (n+1))} (l : j < 2*(n+1)) (i : ChainIn (space (n+1)) a)
    (z : IsCycle a) :
    ∃ x, ChainIn (space n) x ∧ IsCycle x ∧ Fills (space (n+1)) (a - act j (addP n) x) := by
  obtain ⟨T,f⟩ := finite_reps (space_smooth (n+1)) j
  obtain ⟨c,_,ic,sc,zc,r,ir,_,er⟩ := f a i z
  obtain ⟨M,k,y⟩ := get_wall l sc
  obtain ⟨d,m,w,g⟩ := collapse (foot_in c) zc (foot_subset ic) k y
  have t : ChainIn (wall n) d := by
    apply MV.enlarge m
    rintro _ ⟨v,nv,rfl⟩
    exact ⟨_,⟨v,nv,rfl⟩,(proj_insert v).symm⟩
  refine ⟨_,act_in (wall_back n) t,act_cycle _ w,?_⟩
  rw [act_back _ _ (fun _ h => back_eq h) t]
  exact Fills.trans ⟨r,ir,er⟩ g

lemma on_wall {M : Transverse.Operator (n+1) n} (e : ∀ v, M (pushV n v) = v) :
    NoBase (wall n) (rows M) := by
  rintro z nz ⟨_,⟨v,nv,rfl⟩,hv⟩
  have h : z 0 = 0 := (Flags.diag_zero nz 0).mp (by rw [← hv]; rfl)
  have w : z = pushV n (tailV z) := by
    funext i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => rfl
  rw [value_rows,w,e]
  exact fun l => nz (w.trans (by rw [l,map_zero]))
end

section

lemma wall_inj (l : j ≤ 2*n) (i : ChainIn (space n) b) (s : IsSmoothChain b) (z : IsCycle b)
    (e : Fills (space (n+1)) (act j (addP n) b)) : Fills (space n) b := by
  obtain ⟨v,iv,ev⟩ := e
  obtain ⟨a,ia,sa,ea⟩ := replace_filling (space_smooth (n+1)) (act_in (in_space n) i)
    (Sweep.smooth_act (smooth_add n) s) (act_cycle _ z) iv ev
  obtain ⟨M,c,w⟩ := get_wall (by omega : j+1 < 2*(n+1)) sa
  have union : NoBase (wall n ∪ foot a) (rows M) :=
    fun z nz m => m.elim (on_wall w z nz) (c z nz)
  have k : IsCompact (wall n) := (Tube.compact (space_smooth n).1).image (addP n).continuous
  obtain ⟨G,h,y⟩ := extend_project (k.union (foot_compact a))
    (union_subset (wall_sub n) (foot_subset ia)) union
  have t : ∀ x ∈ space n, G (addP n x) = x := by
    rintro _ ⟨r,nr,rfl⟩
    have m : addP n (projPt r) ∈ wall n ∪ foot a := Or.inl ⟨_,⟨r,nr,rfl⟩,rfl⟩
    have nz : extendV r ≠ 0 := fun e => nr (congrArg (@tailV n) e)
    rw [y m,← proj_insert,project_point _ nz,value_rows]
    exact congrArg projPt (w r)
  refine ⟨_,act_in (h.mono_left subset_union_right) (foot_in a),?_⟩
  rw [act_boundary,ea,act_back _ _ t i]

structure Generator (X : Set E) (c : Chain j E) : Prop where
  inside : ChainIn X c
  smooth : IsSmoothChain c
  cycle : IsCycle c
  nonzero : ¬ Fills X c
  spans : ∀ b, ChainIn X b → IsCycle b → ∃ t : ℚ, Fills X (b-t • c)

lemma pushed (l : j ≤ 2*n) (o : Generator (space n) b) :
    Generator (space (n+1)) (act j (addP n) b) := by
  refine ⟨act_in (in_space n) o.inside,Sweep.smooth_act (smooth_add n) o.smooth,
    act_cycle _ o.cycle,fun e => o.nonzero (wall_inj l o.inside o.smooth o.cycle e),?_⟩
  intro a i z
  obtain ⟨x,k,w,h⟩ := slide_wall (by omega) i z
  obtain ⟨t,f⟩ := o.spans x k w
  have g := f.act (in_space n)
  rw [map_sub,map_smul] at g
  exact ⟨t,h.trans g⟩

lemma basis (l : d ≤ n) : ∃ a : Chain (2*d) (MatSpace n), Generator (space n) a := by
  induction n, l using Nat.le_induction with
  | base =>
    obtain ⟨a,s,o⟩ := oriented (space_smooth d)
    exact ⟨a,o.inside,s,o.cycle,top_not_filled (space_smooth d) o,
      fun _ i z => top_span (space_smooth d) o i z⟩
  | succ n l ih =>
    obtain ⟨a,o⟩ := ih
    exact ⟨_,pushed (by omega) o⟩
end
end

section

lemma Generator.test (s : Generator X c) (a : Kills X u) (b : ¬ Null X u) :
    u c ≠ 0 := by
  intro e
  apply b
  intro y i z
  obtain ⟨t,f⟩ := s.spans _ i z
  have h := a.fills f
  rwa [map_sub,map_smul,e,smul_zero,sub_zero] at h

def Hyper (q : RatRows (MatSpace n) 2) := Kills (space n) q ∧ ¬ Null (space n) q
end
end
end Route04.Hp
end

noncomputable section

namespace Route04.Az
open Function Finset
open scoped Classical BigOperators
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {i j n p q : ℕ}

section

abbrev Face (A : Type) [AddCommGroup A] := ℕ → A →+ A

def sign (j : ℕ) : ℤ := (-1)^j

def first (L : Face A) : ℕ → A →+ A
  | 0 => L 0
  | j+1 => L (j+1) - first L j

lemma first_succ (L : Face A) (j : ℕ) (x : A) :
    first L (j+1) x = L (j+1) x - first L j x := rfl

def Simplicial (L : Face A) := ∀ i j, i < j → ∀ x,
  L j (L i x) = L i (L (j-1) x)
variable {L : Face A}

lemma interchange (s : Simplicial L) (l : j<n) (x : A) :
    first L j (L (n-1) x) = L n (first L j x) := by
  induction j with
  | zero => exact (s _ _ l x).symm
  | succ j ih =>
    rw [first_succ,first_succ,map_sub,s _ _ l,ih (by omega)]

lemma square (s : Simplicial L) (j : ℕ) (x : A) :
    first L (j+1) (first L j x) = 0 := by
  induction j with
  | zero =>
    change L 1 (L 0 x) - L 0 (L 0 x) = 0
    rw [s 0 1 (by decide),sub_self]
  | succ j ih =>
    have t := interchange s (show j+1<j+2 by omega) x
    rw [first_succ,← t,show j+2-1=j+1 by omega]
    rw [sub_eq_zero]
    rw [show first L (j+1) x = L (j+1) x - first L j x from rfl,map_sub,ih,sub_zero]

lemma passes (L : Face A) (g : A →+ B) (M : Face B) (h : ∀ i x, g (L i x)=M i (g x))
    (j : ℕ) (x : A) : g (first L j x) = first M j (g x) := by
  induction j with
  | zero => exact h 0 x
  | succ j ih => rw [first_succ,map_sub,h,ih,first_succ]

lemma first_sum (L : Face A) (j : ℕ) (x : A) :
    first L j x = sign j • ∑ i ∈ range (j+1), sign i • L i x := by
  induction j with
  | zero => simp [first,sign]
  | succ j ih =>
    rw [first_succ,ih,Finset.sum_range_succ _ (j+1),smul_add]
    have a : sign (j+1) = -sign j := by simp [sign,pow_succ]
    have b : sign (j+1) * sign (j+1) = 1 := by
      unfold sign
      rw [← mul_pow]; simp
    rw [smul_smul,b,one_smul,a,neg_smul]
    abel
end

section

structure Grid (A : Type) [AddCommGroup A] where
  L : Face A
  D : Face A
  K : A → A
  laws : Simplicial L
  both : ∀ i j x, D i (L j x) = L j (D i x)
  first : ∀ i x, D i (D 0 x) = D 0 (D (i+1) x)
  positive : ∀ i x, D (i+1) (K x) = K (D (i+1) x)
  integral : ∀ i x, K (L i x) = L i (K x)

namespace Grid
variable (C : Grid A)

def good (j : ℕ) (x : A) :=
  C.D 0 x = Az.first C.L j x ∧ ∀ i, C.D (i+1) x = C.L (j+i+1) x

def step (j : ℕ) (x : A) := C.D 0 (C.K x) - Az.first C.L j (C.K x)

def levels (x : A) : ℕ → A
  | 0 => x
  | j+1 => C.step j (levels x j)

lemma move (j i : ℕ) (x : A) :
    C.D i (Az.first C.L j x) = Az.first C.L j (C.D i x) :=
  passes _ _ _ (C.both i) _ _

lemma lifts {x : A} (h : C.good j x) (i : ℕ) :
    C.D (i+1) (C.K x) = C.L (j+i+1) (C.K x) := by
  rw [C.positive,h.2,C.integral]

lemma step_good {x : A} (h : C.good j x) : C.good (j+1) (C.step j x) := by
  have t := C.lifts h
  constructor
  · unfold step
    rw [map_sub,C.first,t 0,C.both,C.move,map_sub,square C.laws,sub_zero,first_succ]
  intro i
  unfold step
  rw [map_sub,C.first,t (i+1),C.both,C.move,t i,map_sub]
  rw [← interchange C.laws (show j<j+1+i+1 by omega)]
  rw [show j+1+i+1-1=j+i+1 by omega,show j+(i+1)+1=j+1+i+1 by omega]

lemma all_good {x : A} (h : ∀ i, C.D i x=C.L i x) (j : ℕ) :
    C.good j (C.levels x j) := by
  induction j with
  | zero => exact ⟨h 0,fun i => by simpa [levels] using h (i+1)⟩
  | succ j ih => exact C.step_good ih
end Grid
end

section

namespace Grid
variable (C : Grid A)

structure Differential (C : Grid A) where
  d : A →+ A
  left : ∀ i x, d (C.L i x) = C.L i (d x)
  down : ∀ i x, d (C.D i x) = C.D i (d x)
variable (d : Differential C)

lemma closed_step {x : A} (h : C.good j x) (r : d.d (C.K x) = x) :
    d.d (C.step j x) = 0 := by
  rw [step,map_sub,d.down,passes C.L d.d C.L d.left,r,h.1,sub_self]

lemma closed {x : A} (h : ∀ i, C.D i x=C.L i x) (z : d.d x=0)
    (u : ∀ l, l<p → d.d (C.levels x l) = 0 →
      d.d (C.K (C.levels x l)) = C.levels x l) (l : j ≤ p) :
    d.d (C.levels x j) = 0 := by
  induction j with
  | zero => exact z
  | succ j ih => exact C.closed_step d (C.all_good h j) (u _ l (ih (by omega)))
end Grid

lemma passes_up_to {L : Face A} {M : Face B} {g f : A →+ B}
    (h : ∀ i, i ≤ j → ∀ x, g (L i x) = M i (f x)) (x : A) :
    g (first L j x) = first M j (f x) := by
  induction j with
  | zero => exact h _ le_rfl x
  | succ j ih =>
    rw [first_succ,map_sub,h _ le_rfl,ih (fun i l => h i (by omega)),first_succ]
end

section

def cobound (L : Face B) (n : ℕ) (x : B) := ∑ i ∈ range (n+1), sign i • L i x

def later (L : Face B) (n j : ℕ) (x : B) :=
  ∑ i ∈ range (n+1) \ range (j+1), sign i • L i x

lemma combine (L : Face B) (h : j≤n) (x : B) :
    first L j x + sign j • later L n j x = sign j • cobound L n x := by
  rw [first_sum,← smul_add,later,add_comm (∑ i ∈ range (j+1), _),
    Finset.sum_sdiff (show range (j+1) ⊆ range (n+1) from range_mono (by omega))]
  rfl

lemma cobound_add (L : Face B) (n : ℕ) (x y : B) :
    cobound L n (x+y) = cobound L n x + cobound L n y := by
  simp [cobound,smul_add,sum_add_distrib]

lemma cobound_scale (L : Face B) (n : ℕ) (x : B) (r : ℤ) :
    cobound L n (r • x) = r • cobound L n x := by
  unfold cobound
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,smul_comm]
end

section

structure Integration (C : Grid A) (B : Type) [AddCommGroup B] where
  restriction : Face B
  read : ℕ → A →+ B
  natural : ∀ j i, i ≤ j → ∀ x, read (j+1) (C.L i x) = restriction i (read j x)

namespace Integration
variable {C : Grid A} (I : Integration C B)

def correction (x : A) (p : ℕ) : B :=
  ∑ j ∈ range p, sign j • I.read j (C.K (C.levels x j))
end Integration
end

section
variable {S : Type}

section

structure Shape (S : Type) where
  size : S → ℕ
  face : S → ℕ → S
  dec : ∀ s i, 0 < size s → i ≤ size s → size (face s i) = size s - 1
  exchange : ∀ s i j, 2 ≤ size s → i < j → j ≤ size s →
    face (face s j) i = face (face s i) (j-1)

namespace Shape
variable (H : Shape S) {s : S}

def valid (s : S) (j : ℕ) := 0 < H.size s ∧ j ≤ H.size s

def L (A : Type) [AddCommGroup A] : Face (S → A) := fun i => {
  toFun x s := if H.valid s i then x (H.face s i) else 0
  map_zero' := by ext; simp
  map_add' x y := by ext; simp; split <;> simp }

lemma L_yes {x : S → A} (h : H.valid s i) :
    H.L A i x s = x (H.face s i) := if_pos h

lemma L_no {x : S → A} (h : ¬ H.valid s i) :
    H.L A i x s = 0 := if_neg h

lemma laws (A : Type) [AddCommGroup A] : Simplicial (H.L A) := by
  intro i j a x
  funext s
  by_cases h : j ≤ H.size s
  · have u : H.valid s j := ⟨by omega,h⟩
    have v : H.valid s i := ⟨by omega,by omega⟩
    rw [H.L_yes u,H.L_yes v]
    have m := H.dec s j u.1 h
    have n := H.dec s i v.1 v.2
    by_cases d : 2 ≤ H.size s
    · rw [H.L_yes (show H.valid (H.face s j) i by unfold valid; omega),
          H.L_yes (show H.valid (H.face s i) (j-1) by unfold valid; omega),
          H.exchange s i j d a h]
    rw [H.L_no (show ¬H.valid (H.face s j) i by unfold valid; omega),
        H.L_no (show ¬H.valid (H.face s i) (j-1) by unfold valid; omega)]
  rw [H.L_no (show ¬H.valid s j from fun b => h b.2)]
  by_cases v : H.valid s i
  · have t := H.dec s i v.1 v.2
    rw [H.L_yes v,H.L_no (show ¬H.valid (H.face s i) (j-1) by
      unfold valid; have := v.1; omega)]
  rw [H.L_no v]

def tail : ℕ → S → S
  | 0, s => s
  | j+1, s => tail j (H.face s 0)

lemma tail_size (u : j ≤ H.size s) : H.size (H.tail j s) = H.size s - j := by
  induction j generalizing s with
  | zero => simp [tail]
  | succ j h =>
    have g := H.dec s 0 (by omega) (by omega)
    rw [tail,h (by omega),g]
    omega
end Shape
end

section

namespace Shape
variable (H : Shape S) {s : S}

lemma earlier (h : j < H.size s) (t : i ≤ j) :
    H.tail j (H.face s i) = H.tail (j+1) s := by
  induction j generalizing s i with
  | zero =>
    have : i=0 := by omega
    subst i
    rfl
  | succ j b =>
    cases i with
    | zero => rfl
    | succ i =>
      have g := H.dec s 0 (by omega) (by omega)
      rw [tail,H.exchange s 0 (i+1) (by omega) (by omega) (by omega),
        Nat.add_sub_cancel,b (by omega) (by omega)]
      rfl

lemma later (h : j < H.size s) (t : j+i ≤ H.size s) :
    H.tail j (H.face s (j+i)) = H.face (H.tail j s) i := by
  induction j generalizing s with
  | zero => simp [tail]
  | succ j b =>
    have g := H.dec s 0 (by omega) (by omega)
    rw [tail,H.exchange s 0 (j+1+i) (by omega) (by omega) t,
      show j+1+i-1=j+i by omega,b (by omega) (by omega)]
    rfl

lemma zero_step (h : j < H.size s) :
    H.face (H.tail j s) 0 = H.tail (j+1) s := by
  rw [← H.later (i:=0) h (by omega),H.earlier h (by omega)]

def front : ℕ → S → S
  | 0, s => s
  | j+1, s => front j (H.face s (H.size s))

lemma front_size (u : j ≤ H.size s) : H.size (H.front j s) = H.size s - j := by
  induction j generalizing s with
  | zero => simp [front]
  | succ j h =>
    have g := H.dec s (H.size s) (by omega) le_rfl
    rw [front,h (by omega),g]
    omega
end Shape
end
end

section
variable {S : Type} {H : Shape S}

structure Table (A : Type) [AddCommGroup A] where
  D : Face A
  K : A → A
  K0 : K 0 = 0
  first : ∀ i x, D i (D 0 x) = D 0 (D (i+1) x)
  positive : ∀ i x, D (i+1) (K x) = K (D (i+1) x)
  d : A →+ A
  down : ∀ i x, d (D i x) = D i (d x)

namespace Table
variable (C : Table A) (H : Shape S)

def onValues (S : Type) (u : A →+ A) : (S → A) →+ S → A where
  toFun x s := u (x s)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma across {f : A → A} (a : f 0=0) (i : ℕ) (x : S → A) :
    (fun s => f (H.L A i x s)) = H.L A i (fun s => f (x s)) := by
  funext s
  by_cases t : H.valid s i
  · rw [H.L_yes t,H.L_yes t]
  rw [H.L_no t,H.L_no t,a]

def grid : Grid (S → A) where
  L := H.L A
  D i := onValues S (C.D i)
  K x s := C.K (x s)
  laws := H.laws A
  both i j x := across H (map_zero (C.D i)) j x
  first i x := funext fun s => C.first i (x s)
  positive i x := funext fun s => C.positive i (x s)
  integral := across H C.K0

def differential : Grid.Differential (C.grid H) where
  d := onValues S C.d
  left i x := across H (map_zero C.d) i x
  down i x := funext fun s => C.down i (x s)

lemma descend {x : S → A} (t : ∀ i, (C.grid H).D i x = H.L A i x)
    (j i : ℕ) (s : S) (b : j+i+1 ≤ H.size s) :
    C.D (i+1) ((C.grid H).levels x j s) =
      (C.grid H).levels x j (H.face s (j+i+1)) := by
  have g := congrFun (((C.grid H).all_good t j).2 i) s
  exact g.trans (H.L_yes (show H.valid s (j+i+1) from ⟨by omega,b⟩))
end Table
end

section
variable {S : Type}

namespace Table
variable (C : Table A) (H : Shape S)

def read (b : S → A →+ ℂ) (j : ℕ) : (S → A) →+ S → ℂ where
  toFun x s := if j ≤ H.size s then b (H.tail j s) (x s) else 0
  map_zero' := by ext; simp
  map_add' x y := by ext; simp; split <;> simp
variable {b : S → A →+ ℂ} {x : S → A} {s : S}

lemma read_yes (a : j ≤ H.size s) :
    read H b j x s = b (H.tail j s) (x s) := if_pos a

lemma read_no (a : H.size s < j) : read H b j x s = 0 := if_neg a.not_ge

lemma natural (u : i ≤ j) :
    read H b (j+1) (H.L A i x) = H.L ℂ i (read H b j x) := by
  funext s
  by_cases l : j < H.size s
  · have a : H.valid s i := ⟨by omega,by omega⟩
    have v := H.dec s i a.1 a.2
    rw [read_yes H l,H.L_yes a,H.L_yes a,read_yes H (by omega),H.earlier l u]
  rw [read_no H (by omega)]
  by_cases a : H.valid s i
  · have v := H.dec s i a.1 a.2
    have := a.1
    rw [H.L_yes a,read_no H (by omega)]
  rw [H.L_no a]

def integration (b : S → A →+ ℂ) : Integration (C.grid H) (S → ℂ) where
  read := read H b
  restriction := H.L ℂ
  natural _ _ u _ := natural H u

def Local (b : S → A →+ ℂ) (s : S) (v : A) : Prop :=
  if 0 < H.size s then
    b s v = ∑ i ∈ range (H.size s+1),
      sign i • b (H.face s i) (C.D i (C.K v))
  else b s v = 0

lemma after_zero (h : j < H.size s) :
    b (H.face (H.tail j s) 0) (C.D 0 (C.K (x s))) =
      read H b (j+1) ((C.grid H).D 0 ((C.grid H).K x)) s := by
  rw [H.zero_step h,read_yes H h]
  rfl

lemma after_pos (h : (C.grid H).good j x) (l : j+i+1 ≤ H.size s) :
    b (H.face (H.tail j s) (i+1)) (C.D (i+1) (C.K (x s))) =
      H.L ℂ (j+i+1) (read H b j ((C.grid H).K x)) s := by
  have a : H.valid s (j+i+1) := ⟨by omega,l⟩
  have r := H.dec s _ a.1 a.2
  have t := congrFun ((C.grid H).lifts h i) s
  change C.D (i+1) (C.K (x s)) = H.L A (j+i+1) ((C.grid H).K x) s at t
  rw [t,H.L_yes a,H.L_yes a,read_yes H (by omega),
      show j+i+1=j+(i+1) by omega,H.later (by omega) (by omega)]
end Table
end

section

lemma two_signs (j i : ℕ) : sign j * sign (j+i+1) = sign (i+1) := by
  unfold sign
  rw [show j+i+1=j+(i+1) by omega,pow_add,← mul_assoc,← mul_pow]
  simp

lemma later_shift {S : Type} (H : Shape S) (x : S → ℂ) (s : S)
    (l : j ≤ n) :
    sign j • later (H.L ℂ) n j x s =
    ∑ i ∈ range (n-j), sign (i+1) • H.L ℂ (j+i+1) x s := by
  unfold later
  rw [Finset.sum_apply,Finset.smul_sum]
  symm
  refine Finset.sum_bij (fun i _ => j+i+1) ?_ ?_ ?_ ?_
  · intro i a
    simp only [Finset.mem_range,Finset.mem_sdiff] at a ⊢
    omega
  · intro i a k b t
    omega
  · intro k a
    simp only [Finset.mem_range,Finset.mem_sdiff] at a
    exact ⟨k-j-1,Finset.mem_range.mpr (by omega),by omega⟩
  intro i a
  rw [Pi.smul_apply,smul_smul,two_signs]

lemma at_combine {S : Type} (H : Shape S) (l : j≤n) (x : S → ℂ) (s : S) :
    first (H.L ℂ) j x s + sign j • later (H.L ℂ) n j x s =
      sign j • cobound (H.L ℂ) n x s :=
  congrFun (combine _ l x) s
end

section
variable {S : Type}

namespace Table
variable (C : Table A) (H : Shape S)
variable {x : S → A} {s : S} {b : S → A →+ ℂ}

lemma local_stokes (h : (C.grid H).good j x) (l : j < H.size s)
    (a : C.Local H b (H.tail j s) (x s)) :
    read H b j x s =
      read H b (j+1) ((C.grid H).D 0 ((C.grid H).K x)) s +
      sign j • later (H.L ℂ) (H.size s) j (read H b j ((C.grid H).K x)) s := by
  have u := H.tail_size l.le
  rw [Local,if_pos (by omega),u,Finset.sum_range_succ',add_comm] at a
  rw [read_yes H l.le,a,show sign 0=1 by simp [sign],one_smul,C.after_zero H l,
      later_shift H _ _ l.le]
  congr 1
  refine Finset.sum_congr rfl (fun i t => ?_)
  rw [C.after_pos H h (show j+i+1 ≤ H.size s by rw [mem_range] at t; omega)]

lemma step (h : (C.grid H).good j x) (l : j < H.size s)
    (a : C.Local H b (H.tail j s) (x s)) :
    read H b j x s = read H b (j+1) ((C.grid H).step j x) s +
      sign j • cobound (H.L ℂ) (H.size s) (read H b j ((C.grid H).K x)) s := by
  have t := C.local_stokes H h l a
  have e : read H b (j+1) (Az.first (C.grid H).L j ((C.grid H).K x)) =
    Az.first (H.L ℂ) j (read H b j ((C.grid H).K x)) :=
    passes_up_to ((C.integration H b).natural j) _
  rw [Grid.step,map_sub,e,Pi.sub_apply,← at_combine H l.le,t]
  abel

lemma comp_point (h : ∀ i, (C.grid H).D i x=H.L A i x) (l : p ≤ H.size s)
    (a : ∀ j, j<p → C.Local H b (H.tail j s) ((C.grid H).levels x j s)) :
    read H b 0 x s = read H b p ((C.grid H).levels x p) s +
      cobound (H.L ℂ) (H.size s) ((C.integration H b).correction x p) s := by
  induction p with
  | zero =>
    simp [Grid.levels,Integration.correction,cobound]
  | succ p ih =>
    rw [ih (by omega) (fun j y => a j (by omega)),
      C.step H ((C.grid H).all_good h p) l (a p (by omega))]
    simp only [Integration.correction,Finset.sum_range_succ,cobound_add,
      cobound_scale,Pi.add_apply,Pi.smul_apply]
    change _ = read H b (p+1) ((C.grid H).step p ((C.grid H).levels x p)) s +
      (_ + sign p • cobound (H.L ℂ) (H.size s)
        (read H b p ((C.grid H).K ((C.grid H).levels x p))) s)
    abel
end Table
end

section
variable {S : Type} {H : Shape S} {C : Table A}

structure Grading (C : Table A) where
  degree : ℕ → ℕ → AddSubgroup A
  high : ∀ m r, m < r → ∀ x ∈ degree m r, x = 0
  face : ∀ m r x, x ∈ degree (m+1) r → ∀ i ≤ m+1, C.D i x ∈ degree m r
  primitive : ∀ m r x, x ∈ degree m (r+1) → C.K x ∈ degree m r
  closed : ∀ m r x, x ∈ degree m (r+1) → C.d x = 0 → C.d (C.K x) = x

namespace Grading
variable (G : Grading C) (H : Shape S)
variable {x : S → A} {s : S} {r m : ℕ}

def supported (j r : ℕ) (x : S → A) :=
  ∀ s, x s ∈ G.degree (H.size s - j) r

lemma zero_low (h : G.supported H j r x) (b : H.size s < j+r) (u : 0<r) : x s = 0 :=
  G.high _ _ (by omega) (x s) (h s)

lemma primitive_level (h : G.supported H j (r+1) x) :
    G.supported H j r ((C.grid H).K x) :=
  fun s => G.primitive _ _ (x s) (h s)

lemma shifted (h : G.supported H j r x) (i : ℕ) :
    G.supported H (j+1) r (H.L A i x) := by
  intro s
  by_cases t : H.valid s i
  · have a := H.dec s _ t.1 t.2
    rw [H.L_yes t,show H.size s-(j+1)=H.size (H.face s i)-j by omega]
    exact h _
  rw [H.L_no t]
  exact zero_mem _

lemma first_mem (h : G.supported H j r x) (i : ℕ) :
    G.supported H (j+1) r (first (H.L A) i x) := by
  induction i with
  | zero => exact G.shifted H h 0
  | succ i a =>
    intro s
    rw [first_succ,Pi.sub_apply]
    exact (G.degree _ _).sub_mem (G.shifted H h _ s) (a s)

lemma next (h : G.supported H j (r+1) x) : G.supported H (j+1) r ((C.grid H).step j x) := by
  have l := G.primitive_level H h
  intro s
  rw [Grid.step,Pi.sub_apply]
  refine (G.degree _ _).sub_mem ?_ (G.first_mem H l j s)
  change C.D 0 (C.K (x s)) ∈ _
  by_cases t : j < H.size s
  · have a : C.K (x s) ∈ G.degree (H.size s-(j+1)+1) r := by
      rw [show H.size s-(j+1)+1=H.size s-j by omega]
      exact l s
    exact G.face _ _ _ a _ (by omega)
  rw [G.zero_low H h (by omega) (by omega),C.K0,map_zero]
  exact zero_mem _
end Grading
end

section
variable {S : Type} {C : Table A}

section

namespace Grading
variable (G : Grading C) (H : Shape S)
variable {x : S → A} {s : S} {r m : ℕ}

lemma level (h : G.supported H 0 p x) (l : j ≤ p) :
    G.supported H j (p-j) ((C.grid H).levels x j) := by
  induction j with
  | zero => simpa only [Nat.sub_zero,Grid.levels] using h
  | succ j b =>
    have a := b (by omega)
    rw [show p-j=p-(j+1)+1 by omega] at a
    exact G.next H a

lemma d_closed (h : G.supported H 0 p x) (l : j ≤ p)
    (e : ∀ i, (C.grid H).D i x=H.L A i x) (d : ∀ s, C.d (x s)=0)
    (s : S) : C.d ((C.grid H).levels x j s) = 0 := by
  have t : (C.differential H).d x = 0 := funext d
  refine congrFun ((C.grid H).closed (C.differential H) e t ?_ l) s
  intro i m u
  have q := G.level H h m.le
  rw [show p-i=p-(i+1)+1 by omega] at q
  exact funext fun y => G.closed _ _ _ (q y) (congrFun u y)

lemma high_zero (h : G.supported H 0 p x) (l : j < p) (b : H.size s < p) :
    (C.grid H).levels x j s = 0 :=
  G.zero_low H (G.level H h l.le) (by omega) (by omega)

lemma correction_low {b : S → A →+ ℂ} (h : G.supported H 0 p x) (t : H.size s < p) :
    (C.integration H b).correction x p s = 0 := by
  unfold Integration.correction
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i m
  have l := G.high_zero H h (mem_range.mp m) t
  rw [Pi.smul_apply]
  have a : Table.read H b i ((C.grid H).K ((C.grid H).levels x i)) s = 0 := by
    by_cases u : i ≤ H.size s
    · rw [Table.read_yes H u]
      change b _ (C.K ((C.grid H).levels x i s)) = 0
      rw [l,C.K0,map_zero]
    exact Table.read_no H (by omega)
  exact (congrArg (fun v : ℂ => sign i • v) a).trans (smul_zero _)
end Grading
end

section

namespace Grading
variable (G : Grading C) (H : Shape S)
variable {x : S → A} {s : S} {r m : ℕ}

structure Scalar (G : Grading C) where
  value : ℕ → A → ℂ
  face : ∀ m v, v ∈ G.degree (m+1) 0 → C.d v = 0 → ∀ i ≤ m+1,
    value (m+1) v = value m (C.D i v)

structure Reader (G : Grading C) (H : Shape S) (P : Scalar G) (q : ℕ) where
  b : S → A →+ ℂ
  top : S → ℂ
  stokes : ∀ m (s : S), H.size s = m+1+q → ∀ v, v ∈ G.degree (H.size s) (m+1) →
    C.d v = 0 → C.Local H b s v
  factor : ∀ s, H.size s = q → ∀ v, v ∈ G.degree q 0 → C.d v = 0 →
    b s v = P.value q v * top s
variable {P : Scalar G} {G H}

structure Form (G : Grading C) (H : Shape S) (p : ℕ) (x : S → A) : Prop where
  lies : G.supported H 0 p x
  face : ∀ i, (C.grid H).D i x = H.L A i x
  closed : ∀ s, C.d (x s)=0
variable (f : Form G H p x) (R : Reader G H P q)
include f in

lemma Form.tail_degree (e : H.size s = p+q) :
    (C.grid H).levels x p s ∈ G.degree q 0 := by
  have a := G.level H f.lies (le_refl _) s
  rwa [Nat.sub_self,e,show p+q-p=q by omega] at a
include f in

lemma Form.tail_closed (s : S) : C.d ((C.grid H).levels x p s) = 0 :=
  G.d_closed H f.lies le_rfl f.face f.closed s
include f R in

lemma Reader.stokes_at (e : H.size s = p+q) (l : j<p) :
    C.Local H R.b (H.tail j s) ((C.grid H).levels x j s) := by
  have t := H.tail_size (s:=s) (j:=j) (by omega)
  refine R.stokes (p-(j+1)) _ (by omega) _ ?_
    (G.d_closed H f.lies l.le f.face f.closed s)
  rw [t,show p-(j+1)+1=p-j by omega]
  exact G.level H f.lies l.le s
end Grading
end

section

namespace Grading
variable {G : Grading C} {H : Shape S} {P : Scalar G}
variable {x : S → A} {s : S} {r m : ℕ}

theorem integral_point (f : Form G H p x) (R : Reader G H P q)
    (e : H.size s=p+q) :
    R.b s (x s) = P.value q ((C.grid H).levels x p s) * R.top (H.tail p s) +
      cobound (H.L ℂ) (H.size s) ((C.integration H R.b).correction x p) s := by
  have l : p ≤ H.size s := by omega
  have h := C.comp_point H f.face l (b:=R.b) (fun _ a => Reader.stokes_at f R e a)
  rw [Table.read_yes H (Nat.zero_le _),Table.read_yes H l,R.factor _
    (by rw [H.tail_size l]; omega) _ (Form.tail_degree f e) (Form.tail_closed f s)] at h
  exact h

lemma zero_boundary (f : Form G H p x) (b : S → A →+ ℂ)
    (e : H.size s=p) :
    cobound (H.L ℂ) (H.size s) ((C.integration H b).correction x p) s = 0 := by
  unfold cobound
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [Pi.smul_apply]
  by_cases u : H.valid s i
  · have a := H.dec s i u.1 u.2
    have := u.1
    rw [H.L_yes u,G.correction_low H f.lies (show H.size (H.face s i)<p by omega),
      smul_zero]
  rw [H.L_no u,smul_zero]

theorem terminal (f : Form G H p x) (R : Reader G H P 0)
    (a : ∀ t, H.size t=0 → R.top t=1) (e : H.size s = p) :
    P.value 0 ((C.grid H).levels x p s) = R.b s (x s) := by
  have g := integral_point f R (s:=s) (by omega)
  rw [a _ (by rw [H.tail_size (by omega)]; omega),mul_one,zero_boundary f _ e,add_zero] at g
  exact g.symm
end Grading
end

section

namespace Grading
variable {G : Grading C} {H : Shape S} {P : Scalar G}
variable {x : S → A} {s : S} {r m : ℕ}

theorem value_front (f : Form G H p x) (P : Scalar G) (e : H.size s=p+q) :
    P.value q ((C.grid H).levels x p s) =
      P.value 0 ((C.grid H).levels x p (H.front q s)) := by
  induction q generalizing s with
  | zero => rfl
  | succ q b =>
    have z := P.face q _ (Form.tail_degree f e) (Form.tail_closed f s) (q+1) le_rfl
    have a := H.dec s (H.size s) (by omega) le_rfl
    have t : C.D (q+1) ((C.grid H).levels x p s) =
        (C.grid H).levels x p (H.face s (H.size s)) := by
      rw [C.descend H f.face p q s (by omega),show p+q+1=H.size s by omega]
    rw [z,t,Shape.front,b (by omega)]

theorem compare (f : Form G H p x) (R : Reader G H P q) (U : Reader G H P 0)
    (a : ∀ t, H.size t=0 → U.top t=1) :
    ∃ B : S → ℂ, ∀ s, H.size s=p+q →
      R.b s (x s) = U.b (H.front q s) (x (H.front q s)) * R.top (H.tail p s) +
      cobound (H.L ℂ) (H.size s) B s := by
  refine ⟨(C.integration H R.b).correction x p,?_⟩
  intro s e
  rw [integral_point f R e,value_front f P e,terminal f U a
    (by rw [H.front_size (by omega)]; omega)]

theorem pairing (f : Form G H p x) (R : Reader G H P q) (U : Reader G H P 0)
    (a : ∀ t, H.size t=0 → U.top t=1) (z : (S → ℂ) →+ ℂ)
    (s : ∀ b : S → ℂ, (∀ t, H.size t=p+q → b t=0) → z b=0)
    (c : ∀ b, z (cobound (H.L ℂ) (p+q) b)=0) :
    z (fun y => R.b y (x y)) =
      z (fun y => U.b (H.front q y) (x (H.front q y)) * R.top (H.tail p y)) := by
  obtain ⟨B,u⟩ := compare f R U a
  have h := s ((fun y => R.b y (x y)) -
    (fun y => U.b (H.front q y) (x (H.front q y)) * R.top (H.tail p y)) -
    cobound (H.L ℂ) (p+q) B) (by
      intro t e
      simp only [Pi.sub_apply,u t e,e]
      abel)
  rw [map_sub,map_sub,c,sub_zero,sub_eq_zero] at h
  exact h
end Grading
end
end

section
open OMA.S_wp_hodge_conjecture

section
variable {E : Type} [TopologicalSpace E]

section

structure Family (E : Type) [TopologicalSpace E] where
  set : ∀ n, Set (Simplex n E)
  stable : ∀ n, ∀ s ∈ set (n+1), ∀ j, simplexFace s j ∈ set n

namespace Family
variable (F : Family E)

abbrev Cell := Σ n, ↥(F.set n)

def cut : F.Cell → ℕ → F.Cell
  | ⟨0,x⟩, _ => ⟨0,x⟩
  | ⟨n+1,x⟩, i =>
    if h : i<n+2 then ⟨n,⟨simplexFace x.val ⟨i,h⟩,F.stable n _ x.property _⟩⟩
    else ⟨n+1,x⟩

lemma cut_of (x : ↥(F.set (n+1))) (i : ℕ) (a : i<n+2) :
    F.cut ⟨n+1,x⟩ i =
      ⟨n,⟨simplexFace x.val ⟨i,a⟩,F.stable n _ x.property _⟩⟩ := by
  simp only [cut,dif_pos a]

lemma index_law (i j : ℕ) (a : i<j) (b : j<n+3) :
    (Fin.succAbove (⟨j,b⟩ : Fin (n+3))) ∘
      (Fin.succAbove (⟨i,by omega⟩ : Fin (n+2))) =
    (Fin.succAbove (⟨i,by omega⟩ : Fin (n+3))) ∘
      (Fin.succAbove (⟨j-1,by omega⟩ : Fin (n+2))) := by
  funext x
  apply Fin.ext
  simp only [comp_apply,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,apply_ite Fin.val,Fin.val_succ]
  split_ifs <;> omega

lemma face_law (x : Simplex (n+2) E) (i j : ℕ) (a : i<j) (b : j<n+3) :
    simplexFace (simplexFace x ⟨j,b⟩) ⟨i,by omega⟩ =
    simplexFace (simplexFace x ⟨i,by omega⟩) ⟨j-1,by omega⟩ := by
  apply ContinuousMap.ext
  intro y
  change x (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ y)) =
    x (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ y))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply,index_law i j a b]

def shape : Shape F.Cell where
  size s := s.1
  face := F.cut
  dec := by
    rintro ⟨n,x⟩ i a b
    change 0<n at a
    change i≤n at b
    cases n with
    | zero => omega
    | succ m => rw [F.cut_of _ _ (by omega)]; rfl
  exchange := by
    rintro ⟨n,x⟩ i j d a b
    change 2≤n at d
    change j≤n at b
    match n with
    | 0 => omega
    | 1 => omega
    | n+2 =>
      rw [F.cut_of _ _ (by omega),F.cut_of _ _ (by omega),
        F.cut_of _ _ (by omega),F.cut_of _ _ (by omega)]
      exact congrArg (fun y : ↥(F.set n) => (⟨n,y⟩ : F.Cell))
        (Subtype.ext (face_law _ i j a (by omega)))
end Family
end

section

namespace Family
variable (F : Family E)

def onCell (b : F.Cell → ℂ) (s : Simplex n E) :=
  if h : s ∈ F.set n then b ⟨n,⟨s,h⟩⟩ else 0

def test (n : ℕ) (b : F.Cell → ℂ) : Chain n E →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (F.onCell b)

def total (z : Chain n E) : (F.Cell → ℂ) →+ ℂ where
  toFun b := F.test n b z
  map_zero' := by simp [test,Finsupp.linearCombination_apply,onCell]
  map_add' a b := by
    have h : F.test n (a+b) = F.test n a + F.test n b := by
      apply Finsupp.lhom_ext
      intro s r
      by_cases e : s ∈ F.set n <;>
        simp [test,Finsupp.linearCombination_single,onCell,e,smul_add]
    rw [h,LinearMap.add_apply]

lemma supported {b : F.Cell → ℂ} (z : Chain n E) (h : ∀ s, F.shape.size s = n → b s = 0) :
    F.total z b = 0 := by
  change F.test n b z = 0
  have a : (F.onCell b : Simplex n E → ℂ) = 0 := by
    funext s
    by_cases t : s ∈ F.set n
    · exact (dif_pos t).trans (h ⟨n,⟨s,t⟩⟩ rfl)
    exact dif_neg t
  simp [test,a,Finsupp.linearCombination_apply]

lemma read_face {s : Simplex (n+1) E} (h : s ∈ F.set (n+1)) (b : F.Cell → ℂ)
    (i : Fin (n+2)) :
    F.shape.L ℂ i.val b ⟨n+1,⟨s,h⟩⟩ = F.onCell b (simplexFace s i) := by
  have t : F.shape.valid ⟨n+1,⟨s,h⟩⟩ i.val := ⟨Nat.zero_lt_succ _,Nat.le_of_lt_succ i.isLt⟩
  rw [F.shape.L_yes t,onCell,dif_pos (F.stable n s h i)]
  change b (F.cut ⟨n+1,⟨s,h⟩⟩ i.val) = _
  rw [F.cut_of _ _ i.isLt]
end Family
end

section

namespace Family
variable (F : Family E)

lemma scalar_eq (i : ℕ) (c : ℂ) : sign i • c = ((-1:ℚ)^i) • c := by
  simp [sign,zsmul_eq_mul,Rat.smul_def]

lemma facet {s : Simplex (n+1) E} (h : s ∈ F.set (n+1)) (b : F.Cell → ℂ) :
    F.test (n+1) (cobound (F.shape.L ℂ) (n+1) b) (Finsupp.single s 1) =
    F.test n b (boundary n (Finsupp.single s 1)) := by
  simp only [test,boundary,Finsupp.linearCombination_single,one_smul,map_sum]
  rw [onCell,dif_pos h,cobound,Finset.sum_apply,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Pi.smul_apply,F.read_face h,scalar_eq]

lemma evaluated {z : Chain (n+1) E} (g : ∀ s, z s ≠ 0 → s ∈ F.set (n+1))
    (b : F.Cell → ℂ) :
    F.total z (cobound (F.shape.L ℂ) (n+1) b) = F.test n b (boundary n z) := by
  let L := F.test (n+1) (cobound (F.shape.L ℂ) (n+1) b)
  let M := (F.test n b).comp (boundary n)
  change L z = M z
  have t : z = ∑ s ∈ z.support, z s • Finsupp.single s (1:ℚ) := by
    simp only [Finsupp.smul_single_one]
    exact (Finsupp.sum_single z).symm
  rw [t,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro s h
  rw [map_smul,map_smul]
  exact congrArg (fun x : ℂ => z s • x) (F.facet (g s (Finsupp.mem_support_iff.mp h)) b)

lemma vanishes {z : Chain n E} (g : ∀ s, z s ≠ 0 → s ∈ F.set n)
    (a : IsCycle z) (b : F.Cell → ℂ) :
    F.total z (cobound (F.shape.L ℂ) n b) = 0 := by
  cases n with
  | zero =>
    apply F.supported
    intro s v
    rw [cobound,Finset.sum_range_one,Pi.smul_apply,
      F.shape.L_no (show ¬F.shape.valid s 0 from fun p => by have := p.1; omega),
      smul_zero]
  | succ m => rw [F.evaluated g,show boundary m z=0 from a,map_zero]
end Family
end

section

namespace Family
variable (F : Family E)
open Grading
variable {C : Table A} {G : Grading C} {P : Scalar G} {F}

theorem pairing {x : F.Cell → A} (f : Form G F.shape p x)
    (R : Reader G F.shape P q) (U : Reader G F.shape P 0)
    (a : ∀ t, F.shape.size t=0 → U.top t=1)
    {z : Chain (p+q) E} (g : ∀ s, z s ≠ 0 → s ∈ F.set (p+q))
    (c : IsCycle z) :
    F.total z (fun s => R.b s (x s)) =
      F.total z (fun s => U.b (F.shape.front q s) (x (F.shape.front q s)) *
        R.top (F.shape.tail p s)) :=
  Grading.pairing f R U a (F.total z) (fun _ => F.supported z) (F.vanishes g c)

lemma on_support {m : ℕ} {z : Chain m E} (g : ∀ s, z s ≠ 0 → s ∈ F.set m)
    (b : F.Cell → ℂ) (u : Simplex m E → ℂ)
    (e : ∀ s, ∀ h : s ∈ F.set m, b ⟨m,⟨s,h⟩⟩ = u s) :
    F.total z b = Finsupp.linearCombination ℚ u z := by
  change F.test m b z = _
  rw [test,Finsupp.linearCombination_apply,Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl ?_
  intro s l
  have a := g s (Finsupp.mem_support_iff.mp l)
  dsimp only
  rw [onCell,dif_pos a,e]
end Family
end
end

section

namespace Family
open Grading
variable {C : Table A} {G : Grading C} {P : Scalar G} {F : Family (HSpace n)}
variable {x : F.Cell → A} {U : Reader G F.shape P 0} {R : Reader G F.shape P q}

def value (a : AmbientForm (HSpace n) p) (s : F.Cell) : ℂ :=
  if h : s.1=p then simplexPeriod a (h ▸ s.2.val) else 0

lemma value_on {a : AmbientForm (HSpace n) p} {s : Simplex p (HSpace n)}
    (h : s ∈ F.set p) :
    value (F:=F) a ⟨p,⟨s,h⟩⟩ = simplexPeriod a s := dif_pos rfl

def cupPair (F : Family (HSpace n))
    (a : AmbientForm (HSpace n) p) (b : AmbientForm (HSpace n) q)
    (z : Chain (p+q) (HSpace n)) :=
  F.total z (fun s => value (F:=F) a (F.shape.front q s) *
    value (F:=F) b (F.shape.tail p s))

theorem homogeneous
    {a : AmbientForm (HSpace n) p} {b : AmbientForm (HSpace n) q}
    {w : AmbientForm (HSpace n) (p+q)}
    (f : Form G F.shape p x)
    (t : ∀ s, F.shape.size s = 0 → U.top s = 1)
    (h : ∀ s, F.shape.size s=p+q → R.b s (x s)=value (F:=F) w s)
    (u : ∀ s, F.shape.size s=p → U.b s (x s)=value (F:=F) a s)
    (v : ∀ s, F.shape.size s=q → R.top s=value (F:=F) b s)
    {z : Chain (p+q) (HSpace n)} (g : ∀ s, z s ≠ 0 → s ∈ F.set (p+q)) (c : IsCycle z) :
    period w z = cupPair F a b z := by
  have e : F.total z (fun s => R.b s (x s)) = period w z := by
    rw [on_support g _ (simplexPeriod w) (fun s j => (h _ rfl).trans (value_on j))]
    simp only [Finsupp.linearCombination_apply,period,Rat.smul_def]
  rw [← e,pairing f R U t g c,cupPair,← sub_eq_zero,← map_sub]
  refine F.supported z ?_
  intro s m
  have l := F.shape.front_size (s:=s) (j:=q) (by omega)
  have r := F.shape.tail_size (s:=s) (j:=p) (by omega)
  rw [Pi.sub_apply,u _ (by omega),v _ (by omega),sub_self]
end Family
end
end

section

structure Bundle where
  F : ℕ → ℕ → Type
  [grp : ∀ m r, AddCommGroup (F m r)]
  high : ∀ m r, m < r → ∀ x : F m r, x = 0
  D : ∀ m r, ℕ → F (m+1) r →+ F m r
  out : ∀ m r i, m+1 < i → ∀ x, D m r i x = 0
  K : ∀ m r, F m (r+1) → F m r
  zero : ∀ m r, K m r 0 = 0
  d : ∀ m r, F m r →+ F m (r+1)
  first : ∀ m r i x, D m r i (D (m+1) r 0 x) = D m r 0 (D (m+1) r (i+1) x)
  positive : ∀ m r i x, D m r (i+1) (K (m+1) r x) = K m r (D m (r+1) (i+1) x)
  down : ∀ m r i x, d m r (D m r i x) = D m (r+1) i (d (m+1) r x)
  closed : ∀ m r x, d m (r+1) x = 0 → d m r (K m r x) = x
  eval : ∀ m, F m 0 → ℂ
  constancy : ∀ m x, d (m+1) 0 x = 0 → ∀ i ≤ m+1,
    eval (m+1) x = eval m (D m 0 i x)

instance groupStruct (B : Bundle) (j d : ℕ) : AddCommGroup (B.F j d) := B.grp j d

namespace Bundle
variable (M : Bundle)

abbrev Full := ∀ m r, M.F m r

def restrict : Face M.Full := fun i => {
  toFun x m r := M.D m r i (x (m+1) r)
  map_zero' := by funext m r; exact map_zero _
  map_add' x y := by funext m r; exact map_add _ _ _ }

def deriv (x : M.Full) (m : ℕ) : ∀ r, M.F m r
  | 0 => 0
  | r+1 => M.d m r (x m r)

def diff : M.Full →+ M.Full where
  toFun := M.deriv
  map_zero' := by
    funext m r
    cases r with
    | zero => rfl
    | succ r => exact map_zero _
  map_add' x y := by
    funext m r
    cases r with
    | zero => exact (zero_add _).symm
    | succ r => exact map_add _ _ _

def table : Table M.Full where
  D := M.restrict
  K x m r := M.K m r (x m (r+1))
  K0 := funext fun m => funext fun r => M.zero m r
  first i x := funext fun m => funext fun r => M.first m r i _
  positive i x := funext fun m => funext fun r => M.positive m r i _
  d := M.diff
  down i x := by
    funext m r
    cases r with
    | zero => exact (map_zero (M.D m 0 i)).symm
    | succ r => exact M.down _ _ _ _

def piece (m r : ℕ) : AddSubgroup M.Full where
  carrier := {x | ∀ i j, i ≠ m ∨ j ≠ r → x i j = 0}
  zero_mem' := fun i j _ => rfl
  add_mem' := by
    intro x y a b i j z
    exact (congrArg₂ (· + ·) (a i j z) (b i j z)).trans (zero_add _)
  neg_mem' := by
    intro x a i j z
    exact (congrArg Neg.neg (a i j z)).trans neg_zero
end Bundle
end

section

namespace Bundle
variable (M : Bundle)
variable {m r : ℕ} {x : M.Full}

lemma closed_at (h : M.table.d x=0) (i j : ℕ) : M.d i j (x i j)=0 :=
  congrFun (congrFun h i) (j+1)

lemma at_high (h : x ∈ M.piece m r) (l : m < r) : x = 0 := by
  funext i j
  by_cases a : i=m
  · by_cases b : j=r
    · subst i j
      exact M.high m r l _
    exact h i j (Or.inr b)
  exact h i j (Or.inl a)

lemma pred_face (h : x ∈ M.piece (m+1) r) (i : ℕ) :
    M.table.D i x ∈ M.piece m r := by
  intro n j b
  change M.D n j i (x (n+1) j)=0
  rw [h _ _ (show n+1 ≠ m+1 ∨ j ≠ r by omega),map_zero]

lemma pred_prim (h : x ∈ M.piece m (r+1)) : M.table.K x ∈ M.piece m r := by
  intro i j b
  change M.K i j (x i (j+1))=0
  rw [h _ _ (show i ≠ m ∨ j+1 ≠ r+1 by omega),M.zero]

lemma integral (h : x ∈ M.piece m (r+1)) (a : M.table.d x = 0) :
    M.table.d (M.table.K x) = x := by
  funext i j
  cases j with
  | zero => exact (h i 0 (Or.inr (by omega))).symm
  | succ j => exact M.closed i j _ (M.closed_at a _ _)

def grading : Grading M.table where
  degree := M.piece
  high _ _ l _ h := M.at_high h l
  face _ _ _ h i _ := M.pred_face h i
  primitive _ _ _ h := M.pred_prim h
  closed _ _ _ h a := M.integral h a

def scalar : Grading.Scalar M.grading where
  value m x := M.eval m (x m 0)
  face m x _ a i l := M.constancy m _ (M.closed_at a _ _) i l
end Bundle
end

section

namespace Bundle
variable (M : Bundle)
variable {m r : ℕ}

def one (x : M.F m r) : M.Full :=
  fun i j => if h : i=m ∧ j=r then cast (by rw [h.1,h.2]) x else 0

lemma one_here (x : M.F m r) : M.one x m r = x := by
  simp [one]

lemma one_else (x : M.F m r) {i j} (h : i ≠ m ∨ j ≠ r) :
    M.one x i j = 0 := by
  rw [one,dif_neg (show ¬ (i=m ∧ j=r) by tauto)]

lemma degree_one (x : M.F m r) : M.one x ∈ M.piece m r :=
  fun _ _ h => M.one_else x h

lemma ext_one {x : M.Full} (h : x ∈ M.piece m r) :
    M.one (x m r) = x := by
  funext i j
  by_cases a : i=m
  · by_cases b : j=r
    · subst i j
      exact M.one_here _
    exact (M.one_else _ (Or.inr b)).trans (h i j (Or.inr b)).symm
  exact (M.one_else _ (Or.inl a)).trans (h i j (Or.inl a)).symm

lemma one_zero : M.one (0 : M.F m r) = 0 :=
  M.ext_one (m:=m) (r:=r) (M.piece m r).zero_mem

lemma one_prim (x : M.F m (r+1)) :
    M.table.K (M.one x) = M.one (M.K m r x) := by
  have a := M.ext_one (M.pred_prim (M.degree_one x))
  have b : M.table.K (M.one x) m r = M.K m r x := congrArg (M.K m r) (M.one_here x)
  rw [b] at a
  exact a.symm

lemma one_face (x : M.F (m+1) r) (i : ℕ) :
    M.table.D i (M.one x) = M.one (M.D m r i x) := by
  have a := M.ext_one (M.pred_face (M.degree_one x) i)
  have b : M.table.D i (M.one x) m r = M.D m r i x := congrArg (M.D m r i) (M.one_here x)
  rw [b] at a
  exact a.symm

lemma no_face (x : M.F 0 r) (i : ℕ) : M.table.D i (M.one x) = 0 := by
  funext a b
  change M.D a b i (M.one x (a+1) b) = 0
  rw [M.one_else _ (Or.inl (by omega)),map_zero]
end Bundle
end

section
open OMA.S_wp_hodge_conjecture

section

namespace Bundle
variable {E : Type} [TopologicalSpace E] {F : Family E} {M : Bundle}

lemma closed_one {m : ℕ} {v : M.F m p} (h : M.d m p v=0) :
    M.table.d (M.one v)=0 := by
  funext i j
  cases j with
  | zero => rfl
  | succ j =>
    change M.d i j (M.one v i j)=0
    by_cases e : i=m ∧ j=p
    · rcases e with ⟨rfl,rfl⟩
      rwa [M.one_here]
    rw [M.one_else _ (show i≠m ∨ j≠p by tauto),map_zero]

structure Pull (M : Bundle) (F : Family E) (p : ℕ) where
  val : ∀ n, ↥(F.set n) → M.F n p
  closed : ∀ n s, M.d n p (val n s)=0
  face : ∀ n (s : ↥(F.set (n+1))) (i : Fin (n+2)),
    M.D n p i.val (val (n+1) s) = val n ⟨simplexFace s.val i,F.stable n _ s.property _⟩

namespace Pull
variable (x : Pull M F p)

def total (s : F.Cell) : M.Full := M.one (x.val s.1 s.2)

lemma natural (i : ℕ) :
    (M.table.grid F.shape).D i x.total = F.shape.L M.Full i x.total := by
  funext s
  obtain ⟨n,s⟩ := s
  change M.table.D i (M.one (x.val n s)) = _
  cases n with
  | zero =>
    rw [M.no_face,F.shape.L_no
      (show ¬F.shape.valid ⟨0,s⟩ i from fun h => Nat.lt_irrefl _ h.1)]
  | succ n =>
    rw [M.one_face]
    by_cases h : i<n+2
    · rw [F.shape.L_yes (show F.shape.valid ⟨n+1,s⟩ i from ⟨Nat.zero_lt_succ _,Nat.le_of_lt_succ h⟩)]
      change _ = x.total (F.cut ⟨n+1,s⟩ i)
      rw [F.cut_of _ _ h]
      exact congrArg M.one (x.face n s ⟨i,h⟩)
    rw [F.shape.L_no (show ¬F.shape.valid ⟨n+1,s⟩ i from fun u => h (Nat.lt_succ_of_le u.2)),
      M.out _ _ _ (by omega),M.one_zero]

lemma form : Grading.Form M.grading F.shape p x.total := by
  refine ⟨fun s => ?_,x.natural,fun s => closed_one (x.closed _ _)⟩
  rw [Nat.sub_zero]
  exact M.degree_one _
end Pull
end Bundle
end

section

namespace Bundle
variable {E : Type} [TopologicalSpace E] {F : Family E} {M : Bundle}

structure Test (M : Bundle) (F : Family E) (q : ℕ) where
  top : F.Cell → ℂ
  w : ∀ m, ↥(F.set m) → ∀ r, M.F m r →+ ℂ
  local_rule : ∀ m (s : ↥(F.set (m+1))) r, m+1=r+1+q → ∀ u : M.F (m+1) (r+1),
    M.d (m+1) (r+1) u = 0 →
      w (m+1) s (r+1) u =
      ∑ i : Fin (m+2), sign i.val •
        w m ⟨simplexFace s.val i,F.stable m _ s.property _⟩ r
          (M.D m r i.val (M.K (m+1) r u))
  factor : ∀ s x, M.d q 0 x=0 → w q s 0 x = M.eval q x * top ⟨q,s⟩

namespace Test
variable (R : Test M F q)

def read (s : F.Cell) : M.Full →+ ℂ where
  toFun x := ∑ i ∈ range (s.1+1), R.w s.1 s.2 i (x s.1 i)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

lemma read_one {m r : ℕ} (s : ↥(F.set m)) (v : M.F m r) (t : r ≤ m) :
    R.read ⟨m,s⟩ (M.one v) = R.w m s r v := by
  change ∑ i ∈ range (m+1), R.w m s i (M.one v m i) = _
  rw [Finset.sum_eq_single_of_mem r (mem_range.mpr (Nat.lt_succ_of_le t))]
  · rw [M.one_here]
  intro j _ h
  rw [M.one_else _ (Or.inr h),map_zero]

lemma read_face {m r : ℕ} (s : ↥(F.set (m+1))) (u : M.F (m+1) (r+1))
    (t : r ≤ m) (i : Fin (m+2)) :
    R.read (F.shape.face ⟨m+1,s⟩ i.val) (M.table.D i.val (M.table.K (M.one u))) =
      R.w m ⟨simplexFace s.val i,F.stable m _ s.property _⟩ r
        (M.D m r i.val (M.K (m+1) r u)) := by
  rw [M.one_prim,M.one_face]
  change R.read (F.cut ⟨m+1,s⟩ i.val) _ = _
  rw [F.cut_of _ _ i.isLt,R.read_one _ _ t]
end Test
end Bundle
end

section

namespace Bundle
variable {E : Type} [TopologicalSpace E] {F : Family E} {M : Bundle}

namespace Test
variable (R : Test M F q)

lemma stokes (r : ℕ) (s : F.Cell) (e : F.shape.size s=r+1+q)
    (x : M.Full) (h : x ∈ M.grading.degree (F.shape.size s) (r+1))
    (c : M.table.d x = 0) : M.table.Local F.shape R.read s x := by
  obtain ⟨m,s⟩ := s
  change m=r+1+q at e
  cases m with
  | zero => omega
  | succ m =>
    change x ∈ M.piece (m+1) (r+1) at h
    have a := R.local_rule m s r e _ (M.closed_at c (m+1) (r+1))
    rw [← M.ext_one h,Table.Local,if_pos (show 0<F.shape.size ⟨m+1,s⟩ from
      Nat.zero_lt_succ m),R.read_one _ _ (by omega),a]
    rw [show F.shape.size ⟨m+1,s⟩ = m+1 from rfl,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun y : ℂ => sign i.val • y)
      (R.read_face s _ (by omega) i).symm)

lemma scalar_at (s : F.Cell) (e : F.shape.size s=q) (x : M.Full)
    (h : x ∈ M.grading.degree q 0) (c : M.table.d x = 0) :
    R.read s x = M.scalar.value q x * R.top s := by
  obtain ⟨m,s⟩ := s
  change m=q at e
  subst m
  change x ∈ M.piece q 0 at h
  conv_lhs => rw [← M.ext_one h,R.read_one s _ (Nat.zero_le q)]
  exact R.factor _ _ (M.closed_at c q 0)

def reader : Grading.Reader M.grading F.shape M.scalar q where
  b := R.read
  top := R.top
  stokes := R.stokes
  factor := R.scalar_at
end Test
end Bundle
end

section

namespace Bundle
variable {E : Type} [TopologicalSpace E] {F : Family E} {M : Bundle}
variable {F : Family (HSpace n)}

lemma applies {a : AmbientForm (HSpace n) (p+q)}
    (x : Pull M F p) (R : Test M F q)
    (g : ∀ s, R.w (p+q) s p (x.val (p+q) s) = simplexPeriod a s.val)
    (s : F.Cell) (l : F.shape.size s=p+q) :
    R.reader.b s (x.total s) = Family.value (F:=F) a s := by
  obtain ⟨m,s⟩ := s
  change m=p+q at l
  subst m
  exact (R.read_one s (x.val _ _) (by omega)).trans ((g s).trans (Family.value_on s.property).symm)

theorem compare (x : Pull M F p) (R : Test M F q) (U : Test M F 0)
    {a : AmbientForm (HSpace n) p} {b : AmbientForm (HSpace n) q}
    {w : AmbientForm (HSpace n) (p+q)}
    (t : ∀ s, U.top ⟨0,s⟩=1)
    (g : ∀ s, R.w (p+q) s p (x.val (p+q) s) = simplexPeriod w s.val)
    (u : ∀ s, U.w p s p (x.val p s) = simplexPeriod a s.val)
    (v : ∀ s, R.top ⟨q,s⟩ = simplexPeriod b s.val)
    {z : Chain (p+q) (HSpace n)} (y : ∀ s, z s ≠ 0 → s ∈ F.set (p+q)) (c : IsCycle z) :
    period w z = Family.cupPair F a b z := by
  refine Family.homogeneous (F:=F) (n:=n) (p:=p) (q:=q) (a:=a) (b:=b) (w:=w)
    (x:=x.total) (G:=M.grading) (R:=R.reader) (U:=U.reader) x.form ?_
    (applies (a:=w) (p:=p) (q:=q) x R g) (applies (p:=p) (q:=0) (a:=a) x U u) ?_ y c
  · rintro ⟨m,s⟩ h
    change m=0 at h
    subst m
    exact t s
  rintro ⟨m,s⟩ h
  change m=q at h
  subst m
  exact (v s).trans (Family.value_on s.property).symm
end Bundle
end
end
end Route04.Az
end

noncomputable section

namespace Route04.Kr
open OMA.S_wp_hodge_conjecture Set Function MeasureTheory Filter ContinuousAlternatingMap
open scoped Classical BigOperators ContDiff Topology
variable {m n p q : ℕ}

section
variable {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

section

abbrev interval := Icc (0:ℝ) 1

def avg (F : H × ℝ → Y) (x : H) := ∫ t in interval, F (x,t)

def spatial (F : H × ℝ → Y) (z : H × ℝ) : H →L[ℝ] Y :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H ℝ)

def time (F : H × ℝ → Y) (z : H × ℝ) : Y :=
  fderiv ℝ F z (0,1)
variable {F : H × ℝ → Y}

lemma spatial_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (spatial F) :=
  (contDiff_infty_iff_fderiv.mp h).2.clm_comp contDiff_const

lemma time_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (time F) :=
  (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const

lemma spatial_has (h : ContDiff ℝ ∞ F) (x : H) (t : ℝ) :
    HasFDerivAt (fun y => F (y,t)) (spatial F (x,t)) x := by
  have g : HasFDerivAt (fun y : H => (y,t)) (ContinuousLinearMap.inl ℝ H ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact ((h.differentiable (by simp) (x,t)).hasFDerivAt).comp x g

lemma time_has (h : ContDiff ℝ ∞ F) (x : H) (t : ℝ) :
    HasDerivAt (fun u => F (x,u)) (time F (x,t)) t := by
  have g : HasDerivAt (fun u : ℝ => (x,u)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact ((h.differentiable (by simp) (x,t)).hasFDerivAt).comp_hasDerivAt t g
end

section
variable {F : H × ℝ → Y}

lemma slice_cont (h : Continuous F) (x : H) : Continuous (fun t => F (x,t)) :=
  h.comp (continuous_const.prodMk continuous_id)

lemma slice_integrable (h : Continuous F) (x : H) :
    IntegrableOn (fun t => F (x,t)) interval :=
  (slice_cont h x).continuousOn.integrableOn_compact isCompact_Icc
variable [FiniteDimensional ℝ H]

lemma bounded {F : H × ℝ → Y} (h : Continuous F) (x : H) :
    ∃ M : ℝ, ∀ t ∈ interval, ∀ y ∈ Metric.closedBall x 1, ‖F (y,t)‖ ≤ M := by
  let S := Metric.closedBall x 1 ×ˢ interval
  have c : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have n : S.Nonempty := ⟨(x,0),Metric.mem_closedBall_self (by norm_num),
    ⟨le_rfl,by norm_num⟩⟩
  obtain ⟨z,_,a⟩ := c.exists_isMaxOn n h.norm.continuousOn
  exact ⟨‖F z‖,fun _ t _ y => a ⟨y,t⟩⟩

lemma avg_deriv (h : ContDiff ℝ ∞ F) (x : H) :
    HasFDerivAt (avg F) (avg (spatial F) x) x := by
  have c := (spatial_smooth h).continuous
  obtain ⟨M,l⟩ := bounded c x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ:=volume.restrict interval) (𝕜:=ℝ) (F:=fun y t => F (y,t))
    (F':=fun y t => spatial F (y,t)) (bound:=fun _ => M)
    (Metric.closedBall_mem_nhds x zero_lt_one) ?_
    (slice_integrable h.continuous x) (slice_cont c x).aestronglyMeasurable
    ?_ ?_ (Eventually.of_forall (fun t y _ => spatial_has h y t))
  · exact Eventually.of_forall fun y => (slice_cont h.continuous y).aestronglyMeasurable
  · exact (ae_restrict_mem measurableSet_Icc).mono l
  · exact (continuous_const : Continuous (fun _ : ℝ => M)).continuousOn.integrableOn_compact
      isCompact_Icc

lemma avg_fderiv (h : ContDiff ℝ ∞ F) :
    fderiv ℝ (avg F) = avg (spatial F) :=
  funext fun x => (avg_deriv h x).fderiv

lemma avg_nat (h : ContDiff ℝ ∞ F) (r : ℕ) :
    ContDiff ℝ r (avg F) := by
  induction r generalizing Y with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ (avg F) from
      fun x => (avg_deriv h x).differentiableAt).continuous
  | succ r b =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,avg_fderiv h]
    exact ⟨fun x => (avg_deriv h x).differentiableAt,by simp,b (spatial_smooth h)⟩

theorem avg_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (avg F) :=
  contDiff_infty.mpr (avg_nat h)
end

section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Y]
    {F : H × ℝ → Y}

lemma through [CompleteSpace Z] (h : Continuous F) (L : Y →L[ℝ] Z) (x : H) :
    L (avg F x) = avg (fun z => L (F z)) x :=
  (L.integral_comp_comm (slice_integrable h x)).symm

lemma fund (h : ContDiff ℝ ∞ F) (x : H) :
    avg (time F) x = F (x,1) - F (x,0) := by
  rw [avg,interval,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => time_has h x t) ((slice_cont (time_smooth h).continuous x).intervalIntegrable _ _)

lemma avg_congr {U : H × ℝ → Y} (x : H) (h : ∀ t ∈ interval, F (x,t) = U (x,t)) :
    avg F x = avg U x :=
  setIntegral_congr_fun measurableSet_Icc h

lemma pass {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ H]
    [CompleteSpace A] {F : H × ℝ → A} {U : H × ℝ → Y}
    (L : (H →L[ℝ] A) →L[ℝ] Y) (h : ContDiff ℝ ∞ F) (u : ContDiff ℝ ∞ U)
    (x : H) (g : ∀ t ∈ interval, L (spatial F (x,t)) = time U (x,t)) :
    L (fderiv ℝ (avg F) x) = U (x,1) - U (x,0) := by
  rw [avg_fderiv h,through (spatial_smooth h).continuous,← fund u x]
  exact avg_congr x g
end
end

section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

section

abbrev Form (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (n : ℕ) :=
  H [⋀^Fin n]→L[ℝ] ℂ

def space (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (n : ℕ) :
    Form (H × ℝ) n →L[ℝ] Form H n :=
  compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ H ℝ)

def insert (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (n : ℕ) :
    Form (H × ℝ) (n+1) →L[ℝ] Form H n :=
  (space H n).comp ((ContinuousLinearMap.apply ℝ (Form (H × ℝ) n) ((0,1) : H × ℝ)).comp
    curryLeftLI.toContinuousLinearMap)

def append (v : Fin n → H) : Fin (n+1) → H × ℝ :=
  Matrix.vecCons (0,1) (fun i => (v i,0))

lemma append_zero (v : Fin n → H) : append v 0 = (0,1) := by simp [append]

lemma append_succ (v : Fin n → H) (i : Fin n) : append v i.succ=(v i,0) := by simp [append]

lemma remove_zero (v : Fin n → H) :
    (0:Fin (n+1)).removeNth (append v) = (fun i => (v i,0)) := by
  funext i
  simp [Fin.removeNth,append_succ]

lemma remove_succ (v : Fin (n+1) → H) (i : Fin (n+1)) :
    i.succ.removeNth (append v) = append (i.removeNth v) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Fin.removeNth,append_zero]
  | succ j => simp [Fin.removeNth,Fin.succ_succAbove_succ,append_succ]
end

section

def wedgeD (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (n : ℕ) :
    (H →L[ℝ] Form H n) →L[ℝ] Form H (n+1) :=
  alternatizeUncurryFinCLM ℝ H ℂ

def spatialPart (u : (H × ℝ) →L[ℝ] Form (H × ℝ) (n+1)) :=
  (insert H n).comp (u.comp (ContinuousLinearMap.inl ℝ H ℝ))

lemma alternating (u : (H × ℝ) →L[ℝ] Form (H × ℝ) (n+1)) (v : Fin (n+1) → H) :
    wedgeD (H × ℝ) (n+1) u (append v) =
      space H (n+1) (u (0,1)) v - wedgeD H n (spatialPart u) v := by
  simp only [wedgeD,alternatizeUncurryFinCLM_apply,alternatizeUncurryFin_apply]
  rw [Fin.sum_univ_succ,append_zero,remove_zero,Fin.val_zero,pow_zero,one_smul,sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Fin.val_succ,pow_succ,mul_neg_one,neg_smul,append_succ,remove_succ]
  rfl

lemma identity (u : (H × ℝ) →L[ℝ] Form (H × ℝ) (n+1))
    (h : wedgeD (H × ℝ) (n+1) u = 0) :
    wedgeD H n (spatialPart u) = space H (n+1) (u (0,1)) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have a := alternating u v
  rw [h] at a
  change 0 = _ at a
  exact (sub_eq_zero.mp a.symm).symm
end

section
variable {a : AmbientForm (H × ℝ) (n+1)}

def horizontal (a : AmbientForm (H × ℝ) (n+1)) : H × ℝ → Form H (n+1) :=
  space H (n+1) ∘ a

def vertical (a : AmbientForm (H × ℝ) (n+1)) : H × ℝ → Form H n :=
  insert H n ∘ a

lemma closed_spatial (s : H × ℝ) (d : DifferentiableAt ℝ a s) (h : extDeriv a s = 0) :
    wedgeD H n (spatial (vertical a) s) = time (horizontal a) s := by
  have g : fderiv ℝ (vertical a) s = (insert H n).comp (fderiv ℝ a s) :=
    ((insert H n).hasFDerivAt.comp s d.hasFDerivAt).fderiv
  have r : fderiv ℝ (horizontal a) s = (space H (n+1)).comp (fderiv ℝ a s) :=
    ((space H (n+1)).hasFDerivAt.comp s d.hasFDerivAt).fderiv
  rw [spatial,g,time,r]
  exact identity (fderiv ℝ a s) h
variable [FiniteDimensional ℝ H]

lemma cylinder (s : H) (d : ContDiff ℝ ∞ a) (h : ∀ t ∈ interval, extDeriv a (s,t) = 0) :
    extDeriv (avg (vertical a)) s = horizontal a (s,1) - horizontal a (s,0) :=
  pass (wedgeD H n) ((insert H n).contDiff.comp d) ((space H (n+1)).contDiff.comp d)
    s (fun t b => closed_spatial _ (d.differentiable (by simp) _) (h t b))
end

section
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

lemma evaluate (f : T → Form H n) (a : ContDiff ℝ ∞ f)
    (v : Fin n → T → H) (b : ∀ i, ContDiff ℝ ∞ (v i)) :
    ContDiff ℝ ∞ (fun x => f x (fun i => v i x)) := by
  induction n with
  | zero =>
    let D : ℂ ≃ₗᵢ[ℝ] Form H 0 := constOfIsEmptyLIE ℝ H ℂ (Fin 0)
    have u (x : T) : f x (fun i => v i x) = D.symm (f x) := by
      conv_lhs => rw [← D.apply_symm_apply (f x)]
      rfl
    simp_rw [u]
    exact D.symm.contDiff.comp a
  | succ n h =>
    let g : T → Form H n := fun x => (f x).curryLeft (v 0 x)
    have y : ContDiff ℝ ∞ (fun x => (f x).curryLeft) := by
      let L : Form H (n+1) →L[ℝ] H →L[ℝ] Form H n :=
        (curryLeftLI (𝕜:=ℝ) (E:=H) (F:=ℂ) (n:=n)).toContinuousLinearMap
      have u := (ContinuousLinearMap.contDiff (E:=Form H (n+1)) (F:=H →L[ℝ] Form H n) L).comp a
      exact u
    have e : ContDiff ℝ ∞ g := y.clm_apply (b 0)
    have w (x : T) : f x (fun i => v i x) = g x (fun i => v i.succ x) := by
      change _ = (f x).curryLeft _ _
      rw [curryLeft_apply_apply]
      apply congrArg (f x)
      funext i
      cases i using Fin.cases <;> simp
    simp_rw [w]
    exact h g e (fun i => v i.succ) (fun i => b i.succ)

lemma by_vectors [FiniteDimensional ℝ H] (f : T → Form H n)
    (h : ∀ v : Fin n → H, ContDiff ℝ ∞ fun x => f x v) :
    ContDiff ℝ ∞ f := by
  induction n with
  | zero =>
    let D : ℂ ≃ₗᵢ[ℝ] Form H 0 := constOfIsEmptyLIE ℝ H ℂ (Fin 0)
    have g : f = fun x => D (f x 0) := by
      funext x
      apply ContinuousAlternatingMap.ext
      intro v
      rw [Subsingleton.elim v 0]
      rfl
    rw [g]
    exact D.contDiff.comp (h 0)
  | succ n u =>
    have b : ContDiff ℝ ∞ (fun x => (f x).curryLeft) := by
      rw [contDiff_clm_apply_iff]
      intro y
      exact u _ (fun v => h (Matrix.vecCons y v))
    let c := ((n+1:ℕ) : ℝ)
    have z : c ≠ 0 := by unfold c; positivity
    have g : f = fun x => c⁻¹ • (wedgeD H n) ((f x).curryLeft) := by
      funext x
      simp only [wedgeD,alternatizeUncurryFinCLM_apply,alternatizeUncurryFin_curryLeft]
      rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ z]
    rw [g]
    have t := (wedgeD H n).contDiff.comp b
    have v := (contDiff_const (c:=c⁻¹)).smul t
    exact v
end
end

section
variable {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def pull (f : H → Y) (a : AmbientForm Y n) : AmbientForm H n :=
  fun x => (a (f x)).compContinuousLinearMap (fderiv ℝ f x)

lemma pull_smooth [FiniteDimensional ℝ H] {f : H → Y} {a : AmbientForm Y n}
    (h : ContDiff ℝ ∞ f) (u : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (pull f a) := by
  apply by_vectors
  intro v
  exact evaluate (fun x => a (f x)) (u.comp h)
    (fun i x => fderiv ℝ f x (v i)) (fun _ =>
      (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const)

lemma d_pull {f : H → Y} {a : AmbientForm Y n}
    (h : ContDiff ℝ ∞ f) (u : ContDiff ℝ ∞ a) (x : H) :
    extDeriv (pull f a) x = pull f (extDeriv a) x :=
  extDeriv_pullback (u.differentiable (by simp) _) h.contDiffAt (by simp; decide)

lemma zero_pull {f : H → Y} {a : AmbientForm Y n} {x : H}
    (l : a (f x)=0) : pull f a x=0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [pull,l]
  rfl

lemma pull_comp {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : H → Y} {g : Y → Z} (a : AmbientForm Z n)
    (h : ContDiff ℝ ∞ f) (u : ContDiff ℝ ∞ g) :
    pull f (pull g a) = pull (g ∘ f) a := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [pull,pull,pull,fderiv_comp _ (u.differentiable (by simp) _)
    (h.differentiable (by simp) _)]
  rfl
end

section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

section

def shrink (z : H × ℝ) : H := z.2 • z.1

lemma shrink_smooth : ContDiff ℝ ∞ (shrink : H × ℝ → H) :=
  contDiff_snd.smul contDiff_fst

lemma shrink_deriv (x v : H) (t u : ℝ) :
    fderiv ℝ shrink (x,t) (v,u) = t • v + u • x := by
  unfold shrink
  rw [fderiv_fun_smul differentiableAt_snd differentiableAt_fst,fderiv_fst,fderiv_snd]
  rfl

def K (a : AmbientForm H (n+1)) : AmbientForm H n :=
  avg (vertical (pull shrink a))

lemma scale (a : AmbientForm H (n+1)) (x : H) (t : ℝ) :
    horizontal (pull shrink a) (x,t) = t^(n+1) • a (t • x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change a (t • x) (fun i => fderiv ℝ shrink (x,t) (v i,0)) =
    t^(n+1) • a (t • x) v
  simp only [shrink_deriv,zero_smul,add_zero]
  rw [(a (t • x)).map_smul_univ (fun _ => t) v]
  simp

lemma contract (a : AmbientForm H (n+1)) (x : H) (t : ℝ) :
    vertical (pull shrink a) (x,t) = t^n • (a (t • x)).curryLeft x := by
  apply ContinuousAlternatingMap.ext
  intro v
  have e : (fun i => fderiv ℝ shrink (x,t) (append v i)) =
      Matrix.vecCons x (fun j => t • v j) := by
    funext i
    cases i using Fin.cases <;> simp [append_zero,append_succ,shrink_deriv]
  change a (t • x) (fun i => fderiv ℝ shrink (x,t) (append v i)) =
    t^n • (a (t • x)).curryLeft x v
  rw [e,← curryLeft_apply_apply,
    ((a (t • x)).curryLeft x).map_smul_univ (fun _ => t) v]
  simp
end

section
variable [FiniteDimensional ℝ H] {a : AmbientForm H (n+1)}

lemma K_smooth (h : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (K a) :=
  avg_smooth ((insert H n).contDiff.comp (pull_smooth shrink_smooth h))

theorem K_closed (h : ContDiff ℝ ∞ a) (x : H)
    (e : ∀ t ∈ interval, extDeriv a (t • x)=0) : extDeriv (K a) x = a x := by
  have l : ∀ t ∈ interval, extDeriv (pull shrink a) (x,t)=0 := by
    intro t u
    rw [d_pull shrink_smooth h]
    exact zero_pull (f:=shrink) (e t u)
  rw [K,cylinder _ (pull_smooth shrink_smooth h) l,scale,scale]
  simp

lemma radial {x : Param m} (e : x ∈ OMA.S_wp_hodge_conjecture.stdSimplex m) {t : ℝ} (v : t ∈ interval) :
    t • x ∈ OMA.S_wp_hodge_conjecture.stdSimplex m := by
  refine ⟨fun i => mul_nonneg v.1 (e.1 i),?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact (mul_le_of_le_one_right v.1 e.2).trans v.2

theorem primitive {u : AmbientForm (Param m) (n+1)}
    (h : ContDiff ℝ ∞ u) (e : ∀ x ∈ OMA.S_wp_hodge_conjecture.stdSimplex m, extDeriv u x = 0) :
    ContDiff ℝ ∞ (K u) ∧ ∀ x ∈ OMA.S_wp_hodge_conjecture.stdSimplex m, extDeriv (K u) x = u x :=
  ⟨K_smooth h,fun x m => K_closed h x (fun t b => e _ (radial m b))⟩
end
end

section
variable {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma linear_pull (L : H →L[ℝ] Y) (a : AmbientForm Y n) (x : H) :
    pull L a x = (a (L x)).compContinuousLinearMap L := by
  rw [pull,L.fderiv]

lemma natural_at (L : H →L[ℝ] Y) (a : AmbientForm Y (n+1)) (x : H) (t : ℝ) :
    (vertical (pull shrink a) (L x,t)).compContinuousLinearMap L =
      vertical (pull shrink (pull L a)) (x,t) := by
  rw [contract,contract,linear_pull,map_smul,curryLeft_compContinuousLinearMap]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl
variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ Y]

lemma K_linear (L : H →L[ℝ] Y) {a : AmbientForm Y (n+1)} (h : ContDiff ℝ ∞ a) :
    pull L (K a) = K (pull L a) := by
  funext x
  rw [linear_pull]
  have c : Continuous (vertical (pull shrink a)) :=
    ((insert Y n).contDiff.comp (pull_smooth shrink_smooth h)).continuous
  change compContinuousLinearMapCLM L (avg (vertical (pull shrink a)) (L x)) = _
  rw [through c]
  unfold K
  apply setIntegral_congr_fun measurableSet_Icc
  exact fun t _ => natural_at L a x t

lemma K_congr {a b : AmbientForm H (n+1)} {x : H}
    (e : ∀ t ∈ interval, a (t • x) = b (t • x)) : K a x = K b x := by
  refine avg_congr x ?_
  intro t l
  rw [contract,contract,e t l]

lemma K_zero : K (0 : AmbientForm H (n+1)) = 0 := by
  funext x
  rw [K,avg]
  have b (t : ℝ) : vertical (pull shrink (0 : AmbientForm H (n+1))) (x,t) = 0 := by
    rw [contract]
    simp
  simp_rw [b]
  simp
end

section
open OMA.S_wp_hodge_conjecture
variable {j : ℕ}

lemma affine {t : Param j} (i : t ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    ∃ p : BarySimplex j, (fun k => p.val k.succ) = t := by
  exact ⟨VerifiedStokes.W863SimplexInterior.bary t i,
    VerifiedStokes.W863SimplexInterior.affine_bary t i⟩

lemma compact_dom (j : ℕ) : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex j) :=
  VerifiedStokes.W863SimplexSlice.compact_domain j

lemma dom_convex (j : ℕ) : Convex ℝ (OMA.S_wp_hodge_conjecture.stdSimplex j) :=
  VerifiedStokes.SimplexStokes.convex_domain

lemma dom_unique (j : ℕ) : UniqueDiffOn ℝ (OMA.S_wp_hodge_conjecture.stdSimplex j) :=
  Wedge.uniq j
end

section

abbrev Raw (m n : ℕ) := AmbientForm (Param m) n

def regular (m n : ℕ) : AddSubgroup (↥(OMA.S_wp_hodge_conjecture.stdSimplex m) → Form (Param m) n) where
  carrier := {v | ∃ f : Raw m n, ContDiff ℝ ∞ f ∧ ∀ x : ↥(OMA.S_wp_hodge_conjecture.stdSimplex m), f x = v x}
  zero_mem' := ⟨0,contDiff_zero_fun,fun _ => rfl⟩
  add_mem' := by
    rintro x y ⟨a,u,v⟩ ⟨b,h,g⟩
    exact ⟨a+b,u.add h,fun t => congrArg₂ (· + ·) (v t) (g t)⟩
  neg_mem' := by
    rintro x ⟨a,u,v⟩
    exact ⟨-a,u.neg,fun t => congrArg Neg.neg (v t)⟩

abbrev Restricted (m n : ℕ) := ↥(regular m n)

def keep (a : Raw m n) (h : ContDiff ℝ ∞ a) : Restricted m n :=
  ⟨fun x => a x,⟨a,h,fun _ => rfl⟩⟩

def rep (x : Restricted m n) := x.property.choose

lemma smooth (x : Restricted m n) : ContDiff ℝ ∞ (rep x) := x.property.choose_spec.1

lemma rep_on (x : Restricted m n) {y : Param m} (h : y ∈ OMA.S_wp_hodge_conjecture.stdSimplex m) :
    rep x y = x.val ⟨y,h⟩ := x.property.choose_spec.2 ⟨y,h⟩

lemma rep_keep {a : Raw m n} {t : ContDiff ℝ ∞ a} :
    EqOn (rep (keep a t)) a (OMA.S_wp_hodge_conjecture.stdSimplex m) := fun _ i => rep_on _ i

lemma rep_add (x y : Restricted m n) :
    EqOn (rep (x+y)) (rep x + rep y) (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
  intro t h
  rw [rep_on _ h,Pi.add_apply,rep_on _ h,rep_on _ h]
  rfl

lemma rep_zero : EqOn (rep (0 : Restricted m n)) 0 (OMA.S_wp_hodge_conjecture.stdSimplex m) :=
  fun _ i => rep_on _ i
end

section

lemma same_deriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : Param m → Y}
    (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) (e : EqOn f g (OMA.S_wp_hodge_conjecture.stdSimplex m)) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
  intro t h
  have u : f =ᶠ[𝓝[OMA.S_wp_hodge_conjecture.stdSimplex m] t] g :=
    mem_of_superset self_mem_nhdsWithin (fun _ i => e i)
  have l := u.fderivWithin_eq_of_mem (𝕜:=ℝ) h
  rwa [fderivWithin_eq_fderiv (dom_unique m _ h) (a.differentiable (by simp) _),
    fderivWithin_eq_fderiv (dom_unique m _ h) (b.differentiable (by simp) _)] at l

lemma same_ext {a b : Raw m n} (h : ContDiff ℝ ∞ a) (g : ContDiff ℝ ∞ b)
    (e : EqOn a b (OMA.S_wp_hodge_conjecture.stdSimplex m)) : EqOn (extDeriv a) (extDeriv b) (OMA.S_wp_hodge_conjecture.stdSimplex m) :=
  fun _ i => congrArg (wedgeD (Param m) n) (same_deriv h g e i)

lemma d_smooth {a : Raw m n} (t : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (extDeriv a) :=
  by
    have v := (wedgeD (Param m) n).contDiff.comp (contDiff_infty_iff_fderiv.mp t).2
    exact v

def d (m n : ℕ) : Restricted m n →+ Restricted m (n+1) where
  toFun x := keep _ (d_smooth (smooth x))
  map_zero' := by
    apply Subtype.ext
    funext t
    have h := same_ext (smooth (0 : Restricted m n)) contDiff_zero_fun rep_zero t.property
    change extDeriv (rep (0 : Restricted m n)) t = 0
    rw [h]
    simp [extDeriv]
    exact map_zero (wedgeD (Param m) n)
  map_add' x y := by
    apply Subtype.ext
    funext t
    change extDeriv (rep (x+y)) t = extDeriv (rep x) t + extDeriv (rep y) t
    rw [same_ext (smooth _) ((smooth x).add (smooth y)) (rep_add x y) t.property]
    exact extDeriv_add ((smooth x).differentiable (by simp) _)
        ((smooth y).differentiable (by simp) _)

lemma d_keep {a : Raw m n} (h : ContDiff ℝ ∞ a) :
    d m n (keep a h) = keep _ (d_smooth h) := by
  apply Subtype.ext
  funext t
  exact same_ext (smooth _) h rep_keep t.property

lemma closed {x : Restricted m n} (h : d m n x = 0) :
    ∀ t ∈ OMA.S_wp_hodge_conjecture.stdSimplex m, extDeriv (rep x) t = 0 :=
  fun t i => congrFun (congrArg Subtype.val h) ⟨t,i⟩
end

section

def primitiveMap (m n : ℕ) (x : Restricted m (n+1)) : Restricted m n :=
  keep _ (K_smooth (smooth x))

lemma map_keep {a : Raw m (n+1)} (h : ContDiff ℝ ∞ a) :
    primitiveMap m n (keep a h) = keep _ (K_smooth h) := by
  apply Subtype.ext
  funext x
  exact K_congr (x:=x.val) (fun t b => rep_keep (radial x.property b))

lemma primitive_zero (m n : ℕ) : primitiveMap m n 0 = 0 := by
  apply Subtype.ext
  funext x
  change K (rep (0 : Restricted m (n+1))) x = 0
  rw [K_congr (b:=(0 : Raw m (n+1))) (x:=x.val) (fun t b => rep_zero (radial x.property b)),
    K_zero]
  rfl

lemma local_closed (x : Restricted m (n+1)) (h : d m (n+1) x=0) :
    d m n (primitiveMap m n x) = x := by
  rw [primitiveMap,d_keep]
  apply Subtype.ext
  funext t
  exact ((primitive (smooth x) (closed h)).2 _ t.property).trans (rep_on x t.property)

lemma keep_eq {a b : Raw m n} {h : ContDiff ℝ ∞ a} {g : ContDiff ℝ ∞ b}
    (e : EqOn a b (OMA.S_wp_hodge_conjecture.stdSimplex m)) : keep a h=keep b g :=
  Subtype.ext (funext (fun t => e t.property))

lemma keep_rep (x : Restricted m n) : keep (rep x) (smooth x) = x :=
  Subtype.ext (funext (fun t => rep_on x t.property))
end

section

def coords (x : BarySimplex m) : Param m := fun i => x.val i.succ

lemma coords_in (x : BarySimplex m) : coords x ∈ OMA.S_wp_hodge_conjecture.stdSimplex m := by
  refine ⟨fun i => x.property.1 _,?_⟩
  have h := x.property.2
  rw [Fin.sum_univ_succ] at h
  exact le_trans (le_add_of_nonneg_left (x.property.1 _)) h.le

def forget (m : ℕ) : Param (m+1) →ₗ[ℝ] Param m where
  toFun x i := x i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def center (m : ℕ) : Param m →ₗ[ℝ] Param (m+1) where
  toFun x := Fin.cons (-(∑ k, x k)) x
  map_add' x y := by
    funext i
    cases i using Fin.cases <;> simp [Finset.sum_add_distrib,neg_add,add_comm]
  map_smul' c x := by
    funext i
    cases i using Fin.cases <;> simp [smul_eq_mul,Finset.mul_sum]

def origin (m : ℕ) : Param (m+1) := Pi.single 0 1

lemma decomposition (x : BarySimplex m) : center m (coords x) + origin m = x.val := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have h := x.property.2
    rw [Fin.sum_univ_succ] at h
    simp [center,coords,origin]
    linarith
  | succ i => simp [center,coords,origin]

def affinePart (i : Fin (m+2)) : Param m →L[ℝ] Param (m+1) :=
  ((forget (m+1)).comp ((FunOnFinite.linearMap ℝ ℝ i.succAbove).comp
    (center m))).toContinuousLinearMap

def translation (i : Fin (m+2)) : Param (m+1) :=
  forget (m+1) (FunOnFinite.linearMap ℝ ℝ i.succAbove (origin m))

def cut (i : Fin (m+2)) (t : Param m) := affinePart i t + translation i

lemma cut_smooth (i : Fin (m+2)) : ContDiff ℝ ∞ (cut i) :=
  (affinePart i).contDiff.add contDiff_const

lemma positive (i : Fin (m+1)) : cut i.succ = affinePart i.succ := by
  have a : translation i.succ = 0 := by
    rw [translation,origin,FunOnFinite.linearMap_piSingle,Fin.succ_succAbove_zero]
    funext j
    simp [forget]
  funext t
  rw [cut,a,add_zero]
end

section

lemma cut_coord (i : Fin (m+2)) (x : BarySimplex m) :
    cut i (coords x) = coords (_root_.stdSimplex.map i.succAbove x) := by
  change forget (m+1) (FunOnFinite.linearMap ℝ ℝ i.succAbove (center m (coords x))) +
    forget (m+1) (FunOnFinite.linearMap ℝ ℝ i.succAbove (origin m)) =
    forget (m+1) (FunOnFinite.linearMap ℝ ℝ i.succAbove x.val)
  rw [← map_add,← map_add,decomposition]

lemma cut_in (i : Fin (m+2)) : MapsTo (cut i) (OMA.S_wp_hodge_conjecture.stdSimplex m) (OMA.S_wp_hodge_conjecture.stdSimplex (m+1)) := by
  intro t h
  obtain ⟨x,rfl⟩ := affine h
  change cut i (coords x) ∈ OMA.S_wp_hodge_conjecture.stdSimplex (m+1)
  rw [cut_coord]
  exact coords_in _

lemma zero_law (i : Fin (m+2)) :
    EqOn (cut (0 : Fin (m+3)) ∘ cut i) (cut i.succ ∘ cut 0) (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
  intro t h
  obtain ⟨x,rfl⟩ := affine h
  change cut _ (cut i (coords x)) = cut i.succ (cut _ (coords x))
  have e : (0:Fin (m+3)).succAbove ∘ i.succAbove =
      i.succ.succAbove ∘ (0:Fin (m+2)).succAbove := by
    funext j
    simp [Fin.succ_succAbove_succ]
  rw [cut_coord,cut_coord,cut_coord,cut_coord,
    _root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply,e]

lemma cut_precompose {E : Type} [TopologicalSpace E] (f : Param (m+1) → E)
    {s : Simplex (m+1) E} (h : ∀ y, f (coords y) = s y)
    (i : Fin (m+2)) (y : BarySimplex m) :
    (f ∘ cut i) (coords y) = simplexFace s i y := by
  rw [comp_apply,cut_coord,h]
  rfl
end

section

lemma pull_eq {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : Param m → Y} (h : ContDiff ℝ ∞ f) (u : ContDiff ℝ ∞ g)
    (t : EqOn f g (OMA.S_wp_hodge_conjecture.stdSimplex m)) (a : AmbientForm Y n) : EqOn (pull f a) (pull g a) (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
  intro x i
  rw [pull,pull,t i,same_deriv h u t i]

lemma pull_value {f : Param m → Param p} (e : MapsTo f (OMA.S_wp_hodge_conjecture.stdSimplex m) (OMA.S_wp_hodge_conjecture.stdSimplex p))
    {a b : Raw p n} (t : EqOn a b (OMA.S_wp_hodge_conjecture.stdSimplex p)) :
    EqOn (pull f a) (pull f b) (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
  intro x i
  rw [pull,pull,t (e i)]

def act (f : Param m → Param p) (h : ContDiff ℝ ∞ f)
    (e : MapsTo f (OMA.S_wp_hodge_conjecture.stdSimplex m) (OMA.S_wp_hodge_conjecture.stdSimplex p)) (n : ℕ) : Restricted p n →+ Restricted m n where
  toFun x := keep _ (pull_smooth h (smooth x))
  map_zero' := by
    apply Subtype.ext
    funext t
    exact zero_pull (f:=f) (rep_zero (e t.property))
  map_add' x y := by
    apply Subtype.ext
    funext t
    change pull f (rep (x+y)) t = pull f (rep x) t + pull f (rep y) t
    rw [pull_value e (rep_add x y) t.property]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl

lemma act_keep {f : Param m → Param p} {h : ContDiff ℝ ∞ f}
    {e : MapsTo f (OMA.S_wp_hodge_conjecture.stdSimplex m) (OMA.S_wp_hodge_conjecture.stdSimplex p)} {a : Raw p n} (u : ContDiff ℝ ∞ a) :
    act f h e n (keep a u) = keep _ (pull_smooth h u) :=
  keep_eq (h:=pull_smooth h (smooth (keep a u))) (pull_value e rep_keep)

def face (i : Fin (m+2)) (n : ℕ) := act (cut i) (cut_smooth i) (cut_in i) n

lemma face_keep {a : Raw (m+1) n} (u : ContDiff ℝ ∞ a) (i : Fin (m+2)) :
    face i n (keep a u) = keep _ (pull_smooth (cut_smooth i) u) :=
  act_keep u
end

section

lemma high (l : m<n) (x : Restricted m n) : x = 0 := by
  apply Subtype.ext
  funext t
  apply ContinuousAlternatingMap.ext
  intro v
  exact (x.val t).toAlternatingMap.map_linearDependent v (fun a =>
    l.not_ge (by simpa [Param] using a.fintype_card_le_finrank))

lemma d0 {a : Raw m 0} {x : Param m} (h : extDeriv a x=0) :
    fderiv ℝ a x=0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousAlternatingMap.ext
  intro u
  let w : Fin 1 → Param m := fun _ => v
  have b : extDeriv a x w=0 := by rw [h]; rfl
  rw [extDeriv,alternatizeUncurryFin_apply,Fin.sum_univ_one] at b
  simp only [Fin.val_zero,pow_zero,one_smul] at b
  rw [Subsingleton.elim u ((0:Fin 1).removeNth w)]
  exact b

lemma constant {a : Restricted m 0} (h : d m 0 a=0)
    {x y : Param m} (u : x ∈ OMA.S_wp_hodge_conjecture.stdSimplex m) (v : y ∈ OMA.S_wp_hodge_conjecture.stdSimplex m) :
    rep a x = rep a y := by
  have p := (smooth a).differentiable (by simp)
  refine (dom_convex m).is_const_of_fderivWithin_eq_zero p.differentiableOn ?_ u v
  intro z t
  rw [fderivWithin_eq_fderiv (dom_unique m z t) (p z)]
  exact d0 (closed h z t)

lemma zero_in (m : ℕ) : (0:Param m) ∈ OMA.S_wp_hodge_conjecture.stdSimplex m := by
  constructor <;> simp

def scalar (m : ℕ) (x : Restricted m 0) : ℂ := rep x 0 0

lemma scalar_face (x : Restricted (m+1) 0) (h : d (m+1) 0 x=0) (i : Fin (m+2)) :
    scalar (m+1) x = scalar m (face i 0 x) := by
  rw [scalar,scalar,constant h (zero_in _) (cut_in i (zero_in _))]
  have b : rep (face i 0 x) 0 = pull (cut i) (rep x) 0 := rep_on _ (zero_in _)
  rw [b,pull]
  change rep x _ 0 = rep x _ _
  exact congrArg (rep x _) (Subsingleton.elim _ _)
end

section

lemma d_face (i : Fin (m+2)) (x : Restricted (m+1) n) :
    d m n (face i n x) = face i (n+1) (d (m+1) n x) := by
  rw [← keep_rep x,face_keep,d_keep,d_keep,face_keep]
  exact keep_eq fun y _ => d_pull (cut_smooth i) (smooth x) y

lemma positive_face (i : Fin (m+1)) (x : Restricted (m+1) (n+1)) :
    face i.succ n (primitiveMap (m+1) n x) =
      primitiveMap m n (face i.succ (n+1) x) := by
  rw [← keep_rep x,map_keep,face_keep,face_keep,map_keep]
  refine keep_eq ?_
  rw [positive,K_linear _ (smooth x)]
  exact fun _ _ => rfl

lemma commute_zero (i : Fin (m+2)) (x : Restricted (m+2) n) :
    face i n (face 0 n x) = face 0 n (face i.succ n x) := by
  rw [← keep_rep x,face_keep,face_keep,face_keep,face_keep]
  refine keep_eq ?_
  rw [pull_comp _ (cut_smooth i) (cut_smooth _),pull_comp _ (cut_smooth _) (cut_smooth _)]
  exact pull_eq ((cut_smooth _).comp (cut_smooth _)) ((cut_smooth _).comp (cut_smooth _))
    (zero_law i) _
end

section

def D (m n i : ℕ) : Restricted (m+1) n →+ Restricted m n :=
  if h : i < m+2 then face ⟨i,h⟩ n else 0

lemma D_valid (i : Fin (m+2)) (n : ℕ) : D m n i.val = face i n :=
  dif_pos i.isLt

lemma D_out (i n : ℕ) (h : m+1 < i) : D m n i=0 :=
  dif_neg (by omega)

lemma D_first (i : ℕ) (x : Restricted (m+2) n) :
    D m n i (D (m+1) n 0 x) = D m n 0 (D (m+1) n (i+1) x) := by
  by_cases h : i< m+2
  · let k : Fin (m+2) := ⟨i,h⟩
    simp only [D,dif_pos h,dif_pos (show 0 < m+2 by omega),
      dif_pos (show 0 < (m+1)+2 by omega),dif_pos (show i+1 < (m+1)+2 by omega)]
    exact commute_zero k x
  rw [D_out _ _ (by omega),D_out (m:=m+1) (i+1) _ (by omega),
    AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,_root_.map_zero]

lemma D_positive (i : ℕ) (x : Restricted (m+1) (n+1)) :
    D m n (i+1) (primitiveMap (m+1) n x) =
    primitiveMap m n (D m (n+1) (i+1) x) := by
  by_cases h : i< m+1
  · let k : Fin (m+1) := ⟨i,h⟩
    simp only [D,dif_pos (show i+1 < m+2 by omega)]
    exact positive_face k _
  rw [D_out _ _ (by omega),D_out _ _ (by omega),
    AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,primitive_zero]

lemma D_down (i : ℕ) (x : Restricted (m+1) n) :
    d m n (D m n i x)=D m (n+1) i (d (m+1) n x) := by
  by_cases h : i< m+2
  · rw [D_valid ⟨i,h⟩,D_valid ⟨i,h⟩]
    exact d_face _ _
  rw [D_out _ _ (by omega),D_out _ _ (by omega),
    AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,_root_.map_zero]

def bundle : Az.Bundle where
  F := Restricted
  high := fun _ _ => high
  D := D
  out m n i h x := by rw [D_out _ _ h]; rfl
  K := primitiveMap
  zero := primitive_zero
  d := d
  first _ _ := D_first
  positive _ _ := D_positive
  down _ _ := D_down
  closed _ _ := local_closed
  eval := scalar
  constancy m x h i l := by
    let k : Fin (m+2) := ⟨i,by omega⟩
    rw [D_valid k]
    exact scalar_face x h k
end

section
variable {X : Set (HSpace n)}

section

def cells (X : Set (HSpace n)) : Az.Family (HSpace n) where
  set m := {s | IsSmoothSimplex s ∧ ∀ x, s x ∈ X}
  stable := by
    rintro m s ⟨⟨f,h,b⟩,t⟩ i
    exact ⟨⟨f ∘ cut i,contDiff_infty.mp ((contDiff_infty.mpr h).comp (cut_smooth i)),
      cut_precompose f b i⟩,fun _ => t _⟩

abbrev Cell (X : Set (HSpace n)) (m : ℕ) := ↥((cells X).set m)

def side (x : Cell X (m+1)) (i : Fin (m+2)) : Cell X m :=
  ⟨simplexFace x.val i,(cells X).stable m _ x.property _⟩

def plot (x : Cell X m) := simplexExtension x.val

lemma plot_props (x : Cell X m) :
    ContDiff ℝ ∞ (plot x) ∧ ∀ y, plot x (coords y) = x.val y := by
  rw [plot,simplexExtension,dif_pos x.property.1]
  exact ⟨contDiff_infty.mpr x.property.1.choose_spec.1,x.property.1.choose_spec.2⟩

lemma plot_smooth (x : Cell X m) : ContDiff ℝ ∞ (plot x) := (plot_props x).1

lemma plot_in (x : Cell X m) : MapsTo (plot x) (OMA.S_wp_hodge_conjecture.stdSimplex m) X := by
  intro t b
  obtain ⟨y,rfl⟩ := affine b
  change plot x (coords y) ∈ X
  rw [(plot_props x).2]
  exact x.property.2 _

lemma plot_side (x : Cell X (m+1)) (i : Fin (m+2)) :
    EqOn (plot x ∘ cut i) (plot (side x i)) (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
  intro t b
  obtain ⟨y,rfl⟩ := affine b
  exact (cut_precompose _ (plot_props x).2 i y).trans ((plot_props (side x i)).2 y).symm
end

section

structure ClosedForm (X : Set (HSpace n)) (p : ℕ) where
  val : AmbientForm (HSpace n) p
  cont : ContDiff ℝ ∞ val
  closed : ∀ m (s : Cell X m), EqOn (pull (plot s) (extDeriv val)) 0 (OMA.S_wp_hodge_conjecture.stdSimplex m)

namespace ClosedForm
variable (a : ClosedForm X p)

def restrict (m : ℕ) (s : Cell X m) : Restricted m p :=
  keep _ (pull_smooth (plot_smooth s) a.cont)

lemma down (s : Cell X m) : d m p (a.restrict m s)=0 := by
  rw [restrict,d_keep]
  apply Subtype.ext
  funext t
  change extDeriv (pull (plot s) a.val) t = 0
  exact (d_pull (plot_smooth s) a.cont t).trans (a.closed _ _ t.property)

lemma sides (s : Cell X (m+1)) (i : Fin (m+2)) :
    D m p i.val (a.restrict (m+1) s) = a.restrict m (side s i) := by
  rw [D_valid,restrict,restrict,face_keep]
  refine keep_eq ?_
  rw [pull_comp _ (cut_smooth i) (plot_smooth s)]
  exact pull_eq ((plot_smooth s).comp (cut_smooth i)) (plot_smooth _)
    (plot_side s i) _

def start : Az.Bundle.Pull bundle (cells X) p where
  val := a.restrict
  closed _ := a.down
  face _ := a.sides
end ClosedForm
end

section
open VerifiedStokes

section

def Tangential (X : Set (HSpace n)) (d : ℕ) (a : AmbientForm (HSpace n) p) : Prop :=
  ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → Fin (n+1) → ℂ),
    HolLiftInto X U g → ∀ u ∈ U, ∀ v : Fin (p+1) → HChartSpace d,
      extDeriv a (projPt (g u)) (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) = 0

lemma at_plot {d : ℕ} (h : SmoothProj n d X)
    {a : AmbientForm (HSpace n) p} (c : Tangential X d a) (s : Cell X m) :
    EqOn (pull (plot s) (extDeriv a)) 0 (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
  obtain ⟨R,t,r,U,o,e,w⟩ := W863ProjectiveRetraction.exists_retraction h
  let f := R ∘ plot s
  have u : ContDiff ℝ ∞ f := t.comp (plot_smooth s)
  have b : EqOn f (plot s) (OMA.S_wp_hodge_conjecture.stdSimplex m) := fun _ i => r _ (plot_in s i)
  intro x i
  have g : ∀ᶠ z in 𝓝 x, f z ∈ X := by
    filter_upwards [(plot_smooth s).continuous.continuousAt (o.mem_nhds (e (plot_in s i)))]
      with z hz
    exact w hz
  obtain ⟨V,l,k,y,z,L,M,N⟩ := SimplexStokes.tangent_lift h u.contDiffAt g
  rw [← pull_eq u (plot_smooth s) b (extDeriv a) i]
  apply ContinuousAlternatingMap.ext
  intro v
  change extDeriv a (f x) (fun j => fderiv ℝ f x (v j))=0
  rw [← L,N]
  exact c V l k y z (fun j => M (v j))

def make {d : ℕ} (h : SmoothProj n d X) (a : AmbientForm (HSpace n) p)
    (u : ContDiff ℝ ∞ a) (c : Tangential X d a) : ClosedForm X p :=
  ⟨a,u,fun _ => at_plot h c⟩
end

section
open VerifiedStokes.SimplexStokes

section

def amount (a : Raw m m) := ∫ t in OMA.S_wp_hodge_conjecture.stdSimplex m, a t basisVec

lemma amount_eq {a b : Raw m m} (e : EqOn a b (OMA.S_wp_hodge_conjecture.stdSimplex m)) : amount a = amount b := by
  apply setIntegral_congr_fun (compact_dom _).measurableSet
  exact fun x j => congrArg (fun z : Form (Param m) m => z basisVec) (e j)

lemma integrable {a : Raw m m} (h : ContDiff ℝ ∞ a) :
    IntegrableOn (fun t => a t basisVec) (OMA.S_wp_hodge_conjecture.stdSimplex m) :=
  (evaluate a h (fun i _ => basisVec i) (fun _ => contDiff_const)).continuous.continuousOn.integrableOn_compact (compact_dom _)

def area (m : ℕ) : Restricted m m →+ ℂ where
  toFun x := amount (rep x)
  map_zero' := by rw [amount_eq rep_zero]; simp [amount]
  map_add' x y := by
    rw [amount_eq (rep_add x y)]
    exact integral_add (integrable (smooth x)) (integrable (smooth y))

lemma area_keep {a : Raw m m} (g : ContDiff ℝ ∞ a) :
    area m (keep a g) = amount a :=
  amount_eq rep_keep

lemma amount_pull (a : AmbientForm (HSpace n) m) (s : Cell X m) :
    amount (pull (plot s) a) = simplexPeriod a s.val := rfl

lemma area_plot (a : ClosedForm X p) (s : Cell X p) :
    area p (a.restrict p s) = simplexPeriod a.val s.val := by
  rw [ClosedForm.restrict,area_keep,amount_pull]

lemma amount_factor {a b : Raw m m} (z : ℂ)
    (e : ∀ t ∈ OMA.S_wp_hodge_conjecture.stdSimplex m, a t basisVec = z*b t basisVec) :
    amount a = z * amount b := by
  unfold amount
  rw [← integral_const_mul]
  exact setIntegral_congr_fun (compact_dom _).measurableSet (fun _ u => e _ u)
end

section

lemma edge_val {a : Raw (m+1) m} (i : Fin (m+2)) {f : Param m → Param (m+1)}
    (h : ContDiff ℝ ∞ f) (l : ∀ t : BarySimplex m, coords (_root_.stdSimplex.map
      i.succAbove t) = f (coords t)) {v : Fin m → Param (m+1)}
    (t : ∀ x j, fderiv ℝ f x (basisVec j) = v j) :
    amount (pull (cut i) a) = ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex m, a (f x) v := by
  have e : EqOn (cut i) f (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
    intro x y
    obtain ⟨p,rfl⟩ := affine y
    exact (cut_coord i p).trans (l p)
  rw [amount_eq (pull_eq (cut_smooth i) h e a)]
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (a (f x)) (funext (t x))

lemma raw_stokes {a : Raw (m+1) m} (h : ContDiff ℝ ∞ a) :
    amount (extDeriv a) =
    ∑ i : Fin (m+2), Az.sign i.val • amount (pull (cut i) a) := by
  have d := stokes_domain (h.differentiable (by simp)) (fun v =>
    (evaluate _ h (fun i _ => v i) (fun _ => contDiff_const)).of_le (by simp))
  conv_rhs => rw [Fin.sum_univ_succ]
  rw [show amount (extDeriv a) = _ from d,
    edge_val 0 smooth_top top_affine dt]
  simp only [Az.sign,Fin.val_zero,pow_zero,one_smul,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [edge_val i.succ (smooth_base i) (fun x => base_affine x i) (fun x => db x i)]
  simp [zsmul_eq_mul,pow_succ,neg_mul]

theorem stokes (x : Restricted (m+1) m) :
    area (m+1) (d (m+1) m x) =
      ∑ i : Fin (m+2), Az.sign i.val • area m (D m m i.val x) := by
  rw [← keep_rep x,d_keep,area_keep,raw_stokes (smooth x)]
  exact Finset.sum_congr rfl fun i _ => by rw [D_valid,face_keep,area_keep]
end
end
end
end

section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

section

def scalarL (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (p : ℕ) :
    ℂ →L[ℝ] Form H p →L[ℝ] Form H p :=
  ContinuousLinearMap.lsmul ℝ (E:=Form H p) ℂ

def scalar0 (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Form H 0 →L[ℝ] ℂ :=
  ContinuousAlternatingMap.apply ℝ H ℂ (0 : Fin 0 → H)

lemma scalar0_value (a : Form H 0) : scalar0 H a = a 0 := by
  rfl

def coeff (p q : ℕ) : ℝ := (-1:ℝ)^p / (q+1:ℝ)

lemma coeff_id (p q : ℕ) : coeff p q * ((q:ℝ)+1) = (-1:ℝ)^p :=
  div_mul_cancel₀ _ (by positivity)

lemma coeff_succ (p q : ℕ) : coeff (p+1) q = -coeff p q := by
  simp [coeff,pow_succ,neg_div]

abbrev Pair (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (p q m : ℕ) :=
  Form H p →L[ℝ] Form H q →L[ℝ] Form H m

def step (M : Pair H p q m) : Pair H p (q+1) (m+1) :=
  let U := ContinuousLinearMap.precompR H M
  let V := (U.flip.comp (curryLeftLI.toContinuousLinearMap)).flip
  coeff p q • ((ContinuousLinearMap.compL ℝ _ _ _ (wedgeD H m)).comp V)

lemma step_eq (M : Pair H p q m) (a : Form H p) (b : Form H (q+1)) :
    step M a b = coeff p q • wedgeD H m ((M a).comp b.curryLeft) := rfl

def times (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (p : ℕ) :
    ∀ q, Pair H p q (p+q)
  | 0 => ((scalarL H p).comp (scalar0 H)).flip
  | q+1 => step (times H p q)

def wedge (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : m=p+q) : Pair H p q m := e.symm ▸ times H p q

lemma wedge_zero (a : Form H p) (b : Form H 0) :
    wedge H (show p=p+0 by rfl) a b = b 0 • a := by
  change (scalar0 H b) • a = _
  rw [scalar0_value]

lemma wedge_succ (e : m=p+q) (a : Form H p) (b : Form H (q+1)) :
    wedge H (show m+1=p+(q+1) by omega) a b =
      coeff p q • wedgeD H m ((wedge H e a).comp b.curryLeft) := by
  subst m
  exact step_eq _ _ _
end

section

lemma scaleC (c : ℂ) (u : H →L[ℝ] Form H n) :
    wedgeD H n (c • u) = c • wedgeD H n u :=
  alternatizeUncurryFin_smul _ _

lemma restore (b : Form H (q+1)) :
    wedgeD H q b.curryLeft = ((q:ℝ)+1) • b := by
  simp only [wedgeD,alternatizeUncurryFinCLM_apply,alternatizeUncurryFin_curryLeft]
  rw [← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_add,Nat.cast_one]

lemma zero_left (a : Form H 0) (b : Form H q) :
    wedge H (show q=0+q by omega) a b = a 0 • b := by
  induction q with
  | zero =>
    rw [wedge_zero]
    apply ContinuousAlternatingMap.ext
    intro v
    rw [Subsingleton.elim v 0]
    exact mul_comm _ _
  | succ q t =>
    have e : q=0+q := by omega
    rw [wedge_succ e]
    have h : (wedge H e a).comp b.curryLeft = a 0 • b.curryLeft :=
      ContinuousLinearMap.ext fun x => t (b.curryLeft x)
    rw [h,scaleC,restore,smul_comm _ (a 0),smul_smul,coeff_id,pow_zero,one_smul]

lemma wedgeC (a : Form H p) (b : Form H q) (e : m=p+q) (z w : ℂ) :
    wedge H e (z • a) (w • b) = (z*w) • wedge H e a b := by
  induction q generalizing m with
  | zero =>
    subst m
    rw [wedge_zero,wedge_zero]
    change (w * b 0) • (z • a) = _
    rw [smul_smul,smul_smul,mul_comm _ z,← mul_assoc]
  | succ q u =>
    subst m
    rw [wedge_succ rfl,wedge_succ rfl]
    have t : (wedge H (show p+q=p+q by rfl) (z • a)).comp (w • b).curryLeft =
        (z*w) • (wedge H rfl a).comp b.curryLeft :=
      ContinuousLinearMap.ext fun x => u (b.curryLeft x) rfl
    rw [t,scaleC,smul_comm _ (z*w)]
end
end

section
variable {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma pre_wedgeD (f : H →L[ℝ] Y) {u : Y →L[ℝ] Form Y n} {v : H →L[ℝ] Form H n}
    (e : ∀ x, (u (f x)).compContinuousLinearMap f = v x) :
    (wedgeD Y n u).compContinuousLinearMap f = wedgeD H n v := by
  apply ContinuousAlternatingMap.ext
  intro w
  change wedgeD Y n u (f ∘ w) = _
  simp only [wedgeD,alternatizeUncurryFinCLM_apply,alternatizeUncurryFin_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (((-1:ℤ)^i.val) • ·)
    (congrArg (fun a : Form H n => a (i.removeNth w)) (e (w i)))

lemma pre_wedge (f : H →L[ℝ] Y) (e : m=p+q)
    (a : Form Y p) (b : Form Y q) :
    (wedge Y e a b).compContinuousLinearMap f =
    wedge H e (a.compContinuousLinearMap f) (b.compContinuousLinearMap f) := by
  induction q generalizing m with
  | zero =>
    subst m
    rw [wedge_zero,wedge_zero]
    have t : b 0 = b (f ∘ (0 : Fin 0 → H)) := congrArg b (Subsingleton.elim _ _)
    rw [t]
    rfl
  | succ q u =>
    subst m
    rw [wedge_succ rfl,wedge_succ rfl]
    change coeff p q • (wedgeD Y _ _).compContinuousLinearMap f = _
    apply congrArg (coeff p q • ·)
    apply pre_wedgeD
    intro x
    simp only [ContinuousLinearMap.comp_apply,curryLeft_compContinuousLinearMap]
    exact u rfl _

def join (e : m=p+q) (a : AmbientForm H p) (b : AmbientForm H q) : AmbientForm H m :=
  fun x => wedge H e (a x) (b x)

lemma join_smooth {a : AmbientForm H p} {b : AmbientForm H q} (e : m=p+q)
    (h : ContDiff ℝ ∞ a) (g : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (join e a b) :=
  by
    have t := ((wedge H e).contDiff.comp h).clm_apply g
    exact t

lemma join_pull (e : m=p+q) (f : Y → H) (a : AmbientForm H p) (b : AmbientForm H q) :
    pull f (join e a b) = join e (pull f a) (pull f b) :=
  funext fun _ => pre_wedge _ _ _ _
end

section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

section

lemma alternate_swap (B : H →L[ℝ] H →L[ℝ] Form H q) :
    wedgeD H (q+1) ((wedgeD H q).comp B) =
      -wedgeD H (q+1) ((wedgeD H q).comp B.flip) := by
  have addition {V : Type} [NormedAddCommGroup V] {f g : H → V}
      (u : Continuous f) (t : Continuous g) : Continuous (fun x => f x + g x) := u.add t
  have c := addition (V:=H →L[ℝ] Form H q) B.continuous B.flip.continuous
  let U : H →L[ℝ] H →L[ℝ] Form H q := {
    toFun := fun x => B x + B.flip x
    map_add' := by intro x y; rw [map_add,map_add]; abel
    map_smul' := by
      intro t x
      change B (t • x) + B.flip (t • x) = t • (B x + B.flip x)
      rw [map_smul,map_smul]
      exact (smul_add t (B x) (B.flip x)).symm
    cont := c }
  have t : wedgeD H (q+1) ((wedgeD H q).comp U) = 0 :=
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
      (f:=U) (fun x y => add_comm (B x y) (B y x))
  have j : (wedgeD H q).comp U = (wedgeD H q).comp B + (wedgeD H q).comp B.flip := by
    apply ContinuousLinearMap.ext
    intro x
    exact _root_.map_add (wedgeD H q) (B x) (B.flip x)
  rw [j,_root_.map_add] at t
  exact eq_neg_of_add_eq_zero_left t

def iota (x : H) : Form H (q+1) →L[ℝ] Form H q :=
  (ContinuousLinearMap.apply ℝ (Form H q) x).comp curryLeftLI.toContinuousLinearMap

lemma cons_zero (x : H) (v : Fin q → H) :
    (0:Fin (q+1)).removeNth (Matrix.vecCons x v) = v := by
  funext j
  simp [Fin.removeNth]

lemma cons_succ (x : H) (v : Fin (q+1) → H) (i : Fin (q+1)) :
    i.succ.removeNth (Matrix.vecCons x v) = Matrix.vecCons x (i.removeNth v) := by
  funext j
  cases j using Fin.cases <;> simp [Fin.removeNth,Fin.succ_succAbove_succ]

lemma interior_wedgeD (B : H →L[ℝ] Form H (q+1)) (x : H) :
    (wedgeD H (q+1) B).curryLeft x = B x - wedgeD H q ((iota x).comp B) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [curryLeft_apply_apply]
  simp only [wedgeD,alternatizeUncurryFinCLM_apply,alternatizeUncurryFin_apply,ContinuousAlternatingMap.sub_apply]
  rw [Fin.sum_univ_succ,cons_zero,Matrix.cons_val_zero,Fin.val_zero,pow_zero,one_smul,sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_succ,pow_succ,mul_neg_one,neg_smul,cons_succ,Matrix.cons_val_succ]
  rfl
end

section

lemma left_alt (e : m=p+q) (A : H →L[ℝ] Form H p) (b : Form H q) :
    wedgeD H m (((wedge H e).flip b).comp A) =
      wedge H (show m+1=(p+1)+q by omega) (wedgeD H p A) b := by
  induction q generalizing m with
  | zero =>
    subst m
    have t : ((wedge H (show p=p+0 by rfl)).flip b).comp A =
        b 0 • A := ContinuousLinearMap.ext fun x => wedge_zero (A x) b
    rw [t,scaleC,wedge_zero]
    rfl
  | succ q u =>
    subst m
    let e : p+q=p+q := rfl
    let f : p+q+1=(p+1)+q := by omega
    let M : H →L[ℝ] H →L[ℝ] Form H (p+q) :=
      (wedge H e).bilinearComp A b.curryLeft
    have h : ((wedge H (show p+(q+1)=p+(q+1) by rfl)).flip b).comp A =
        coeff p q • (wedgeD H (p+q)).comp M :=
      ContinuousLinearMap.ext fun x => wedge_succ e (A x) b
    have t : (wedgeD H (p+q)).comp M.flip =
        (wedge H f (wedgeD H p A)).comp b.curryLeft :=
      ContinuousLinearMap.ext fun x => u e (b.curryLeft x)
    rw [h,map_smul]
    change coeff p q • wedgeD H (p+q+1) ((wedgeD H (p+q)).comp M) = _
    rw [alternate_swap M,t]
    rw [wedge_succ f,coeff_succ]
    have sn {V : Type} [AddCommGroup V] [Module ℝ V] (c : ℝ) (x : V) :
        c • (-x) = (-c) • x := by rw [neg_smul,smul_neg]
    exact sn (coeff p q) (wedgeD H (p+q+1) ((wedge H f (wedgeD H p A)).comp b.curryLeft))
end

section

lemma cancel_sign (p q : ℕ) : (-1:ℝ)^p * coeff p q = ((q:ℝ)+1)⁻¹ := by
  rw [coeff,← mul_div_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_div]

lemma collect {V : Type} [AddCommGroup V] [Module ℝ V] {T U : V}
    (h : T = coeff p q • (- ((-1:ℝ)^p • (T-U)))) :
    T = (-1:ℝ)^p • coeff p (q+1) • U := by
  have z : ((q:ℝ)+1) ≠ 0 := by positivity
  rw [← smul_neg,neg_sub,smul_smul,mul_comm,cancel_sign] at h
  have l : ((q:ℝ)+1) • T = U - T := by
    conv_lhs => arg 2; rw [h]
    rw [smul_inv_smul₀ z]
  have e : (((q+1:ℕ):ℝ)+1) • T = U := by
    rw [add_smul,Nat.cast_add,Nat.cast_one,l,one_smul,sub_add_cancel]
  rw [smul_smul,cancel_sign,← e,inv_smul_smul₀ (by positivity)]

lemma first_curry (B : H →L[ℝ] Form H 0) :
    (wedgeD H 0 B).curryLeft = B := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [curryLeft_apply_apply,wedgeD,alternatizeUncurryFinCLM_apply,
    alternatizeUncurryFin_apply,Fin.sum_univ_one,Matrix.cons_val_zero,cons_zero,
    Fin.val_zero,pow_zero,one_smul]

lemma right_base (a : Form H p) (B : H →L[ℝ] Form H 0) :
    wedgeD H p ((wedge H (show p=p+0 by rfl) a).comp B) =
    (-1:ℝ)^p • wedge H (show p+1=p+(0+1) by rfl) a (wedgeD H 0 B) := by
  have w := wedge_succ (p:=p) (q:=0) (m:=p) rfl a (wedgeD H 0 B)
  rw [first_curry] at w
  refine Eq.trans ?_ (congrArg (((-1:ℝ)^p) • ·) w.symm)
  have c0 {V : Type} [AddCommGroup V] [Module ℝ V] (x : V) :
      x = (-1:ℝ)^p • coeff p 0 • x := by
    rw [smul_smul,cancel_sign,Nat.cast_zero,zero_add,inv_one,one_smul]
  exact c0 (wedgeD H p ((wedge H (show p=p+0 by rfl) a).comp B))
end

section

lemma right_alt (e : m=p+q) (a : Form H p) (B : H →L[ℝ] Form H q) :
    wedgeD H m ((wedge H e a).comp B) =
    (-1:ℝ)^p • wedge H (show m+1=p+(q+1) by omega) a (wedgeD H q B) := by
  induction q generalizing m with
  | zero =>
    subst m
    exact right_base _ _
  | succ q u =>
    subst m
    let f : p+q=p+q := rfl
    let g : p+q+1=p+(q+1) := rfl
    let M : H →L[ℝ] H →L[ℝ] Form H (p+q) :=
      ((wedge H f a).postcomp H).comp (curryLeftLI.toContinuousLinearMap.comp B)
    have h : (wedge H g a).comp B = coeff p q • (wedgeD H (p+q)).comp M :=
      ContinuousLinearMap.ext fun x => wedge_succ f a (B x)
    have t : (wedgeD H (p+q)).comp M.flip =
        (-1:ℝ)^p • ((wedge H g a).comp B -
           (wedge H g a).comp (wedgeD H (q+1) B).curryLeft) := by
      apply ContinuousLinearMap.ext
      intro x
      change wedgeD H (p+q) ((wedge H f a).comp ((iota x).comp B)) =
        (-1:ℝ)^p • (wedge H g a (B x) - wedge H g a ((wedgeD H (q+1) B).curryLeft x))
      rw [u f,interior_wedgeD,map_sub,sub_sub_cancel]
    rw [wedge_succ g]
    refine collect (p:=p) (q:=q) (V:=Form H (p+q+2))
      (T:=wedgeD H (p+q+1) ((wedge H g a).comp B))
      (U:=wedgeD H (p+q+1) ((wedge H g a).comp (wedgeD H (q+1) B).curryLeft)) ?_
    conv_lhs => rw [h]
    rw [map_smul,alternate_swap M,t,map_smul]
    exact congrArg (fun w : Form H (p+q+2) => coeff p q • (- ((-1:ℝ)^p • w)))
      (_root_.map_sub (wedgeD H (p+q+1)) ((wedge H g a).comp B)
        ((wedge H g a).comp (wedgeD H (q+1) B).curryLeft))
end

section

lemma derivative_bilinear {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (M : A →L[ℝ] B →L[ℝ] C) {a : H → A} {b : H → B} {x : H}
    (t : DifferentiableAt ℝ a x) (u : DifferentiableAt ℝ b x) :
    fderiv ℝ (fun y => M (a y) (b y)) x =
      (M (a x)).comp (fderiv ℝ b x) + (M.flip (b x)).comp (fderiv ℝ a x) :=
  (M.hasFDerivAt_of_bilinear t.hasFDerivAt u.hasFDerivAt).fderiv

lemma fderiv_join (e : m=p+q) {a : AmbientForm H p} {b : AmbientForm H q} {x : H}
    (t : DifferentiableAt ℝ a x) (u : DifferentiableAt ℝ b x) :
    fderiv ℝ (join e a b) x =
      (wedge H e (a x)).comp (fderiv ℝ b x) +
      ((wedge H e).flip (b x)).comp (fderiv ℝ a x) :=
  derivative_bilinear (A:=Form H p) (B:=Form H q) (C:=Form H m) (wedge H e) t u

theorem leibniz (e : m=p+q) {a : AmbientForm H p} {b : AmbientForm H q} {x : H}
    (t : DifferentiableAt ℝ a x) (u : DifferentiableAt ℝ b x) :
    extDeriv (join e a b) x =
      wedge H (show m+1=(p+1)+q by omega) (extDeriv a x) (b x) +
      (-1:ℝ)^p • wedge H (show m+1=p+(q+1) by omega) (a x) (extDeriv b x) := by
  change wedgeD H m (fderiv ℝ (join e a b) x) = _
  rw [fderiv_join e t u,map_add,left_alt,right_alt]
  exact add_comm _ _

lemma pull_join_closed (e : m=p+q) {a : AmbientForm H p} {b : AmbientForm H q} {x : H}
    (t : DifferentiableAt ℝ a x) (u : DifferentiableAt ℝ b x)
    (c : extDeriv b x=0) :
    extDeriv (join e a b) x =
      join (show m+1=(p+1)+q by omega) (extDeriv a) b x := by
  rw [leibniz e t u,c,_root_.map_zero]
  have rem {V : Type} [AddCommGroup V] [Module ℝ V] (v : V) (z : ℝ) :
      v + z • (0 : V) = v := by rw [smul_zero,add_zero]
  exact rem (join (show m+1=(p+1)+q by omega) (extDeriv a) b x) ((-1:ℝ)^p)
end
end

section
variable {r : ℕ}

def mix (e : n=p+q) (x : Restricted m p) (y : Restricted m q) : Restricted m n :=
  keep _ (join_smooth e (smooth x) (smooth y))

lemma mix_eval (e : n=p+q) (x : Restricted m p) (y : Restricted m q)
    (t : ↥(OMA.S_wp_hodge_conjecture.stdSimplex m)) :
    (mix e x y).val t = wedge (Param m) e (x.val t) (y.val t) := by
  change wedge (Param m) e (rep x t) (rep y t) = _
  rw [rep_on _ t.property,rep_on _ t.property]

lemma mix_keep (e : n=p+q) {a : Raw m p} {b : Raw m q}
    (u : ContDiff ℝ ∞ a) (v : ContDiff ℝ ∞ b) :
    mix e (keep _ u) (keep _ v) = keep _ (join_smooth e u v) :=
  Subtype.ext (funext fun t => mix_eval e _ _ t)

def blend (e : n=p+q) (y : Restricted m q) : Restricted m p →+ Restricted m n where
  toFun x := mix e x y
  map_zero' := by
    apply Subtype.ext
    funext t
    rw [mix_eval]
    change wedge (Param m) e 0 _ = 0
    rw [_root_.map_zero]
    rfl
  map_add' x z := by
    apply Subtype.ext
    funext t
    change (mix e (x+z) y).val t = (mix e x y).val t + (mix e z y).val t
    rw [mix_eval,mix_eval,mix_eval]
    exact congrArg (fun L : Form (Param m) q →L[ℝ] Form (Param m) n => L (y.val t))
      (map_add (wedge (Param m) e) (x.val t) (z.val t))

lemma mix_face (e : n=p+q) (x : Restricted (m+1) p) (y : Restricted (m+1) q)
    (i : Fin (m+2)) :
    D m n i.val (mix e x y) = mix e (D m p i.val x) (D m q i.val y) := by
  rw [D_valid,D_valid,D_valid,← keep_rep x,← keep_rep y,mix_keep,
    face_keep,face_keep,face_keep,mix_keep]
  exact keep_eq fun x _ => congrFun (join_pull _ _ _ _) x

lemma mix_down (e : n=p+q) (x : Restricted m p) (y : Restricted m q)
    (h : d m q y=0) :
    d m n (mix e x y) = mix (show n+1=(p+1)+q by omega) (d m p x) y := by
  rw [← keep_rep x,← keep_rep y,mix_keep,d_keep,d_keep,mix_keep]
  exact keep_eq fun _ t => pull_join_closed _ ((smooth x).differentiable (by simp) _)
    ((smooth y).differentiable (by simp) _) (closed h _ t)
end

section
variable {X : Set (HSpace n)}

section

namespace ClosedForm
variable (b : ClosedForm X q)

def read (m : ℕ) (s : Cell X m) (r : ℕ) : Restricted m r →+ ℂ :=
  if e : m=r+q then (area m).comp (blend e (b.restrict m s)) else 0

lemma read_on {r : ℕ} (s : Cell X m) (e : m=r+q) (v : Restricted m r) :
    b.read m s r v = area m (mix e v (b.restrict m s)) := by
  rw [read,dif_pos e]
  rfl

lemma read_top (a : ClosedForm X p) (e : m=p+q) (s : Cell X m) :
    b.read m s p (a.restrict m s) = simplexPeriod (join e a.val b.val) s.val := by
  rw [b.read_on _ e,restrict,restrict,mix_keep,area_keep,← amount_pull,join_pull]

lemma read_local {r : ℕ} (s : Cell X (m+1)) (e : m+1=r+1+q)
    (u : Restricted (m+1) (r+1)) (t : d (m+1) (r+1) u=0) :
    b.read (m+1) s (r+1) u =
    ∑ i : Fin (m+2), Az.sign i.val • b.read m (side s i) r
        (D m r i.val (primitiveMap (m+1) r u)) := by
  have l : m=r+q := by omega
  have h : d (m+1) m (mix l (primitiveMap (m+1) r u) (b.restrict (m+1) s)) =
      mix e u (b.restrict (m+1) s) := by
    rw [mix_down _ _ _ (b.down _),local_closed u t]
  rw [b.read_on _ e,← h,stokes]
  exact Finset.sum_congr rfl fun i _ => by
    rw [b.read_on _ l,mix_face,b.sides]
end ClosedForm
end

section

namespace ClosedForm
variable (b : ClosedForm X q)

lemma read_constant (s : Cell X q) (x : Restricted q 0) (h : d q 0 x=0) :
    b.read q s 0 x = scalar q x * simplexPeriod b.val s.val := by
  have e : q=0+q := by omega
  rw [b.read_on _ e,← area_plot b s]
  change amount (rep _) = scalar q x * amount (rep (b.restrict q s))
  apply amount_factor
  intro y t
  rw [rep_on _ t,mix_eval,zero_left,rep_on _ t]
  have a : x.val ⟨y,t⟩ = rep x 0 :=
    (rep_on _ t).symm.trans (constant h t (zero_in _))
  rw [a]
  rfl

def test : Az.Bundle.Test bundle (cells X) q where
  top := Az.Family.value (F:=cells X) b.val
  w := b.read
  local_rule _ s _ e := b.read_local s e
  factor s x h := (b.read_constant s x h).trans
    (congrArg (scalar q x * ·) (Az.Family.value_on s.property).symm)

lemma top_on (s : Cell X q) :
    b.test.top ⟨q,s⟩ = simplexPeriod b.val s.val :=
  Az.Family.value_on s.property
end ClosedForm
end

section

def identityForm (X : Set (HSpace n)) : ClosedForm X 0 where
  val _ := constOfIsEmptyLIE ℝ (HSpace n) ℂ (Fin 0) 1
  cont := contDiff_const
  closed m s t _ := zero_pull (by ext; simp [extDeriv,alternatizeUncurryFin_apply])

lemma unit_top (s : Cell X 0) : (identityForm X).test.top ⟨0,s⟩ = 1 := by
  rw [ClosedForm.top_on]
  have e : OMA.S_wp_hodge_conjecture.stdSimplex 0 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    rw [Subsingleton.elim t 0]
    exact zero_in _
  change (∫ _ in OMA.S_wp_hodge_conjecture.stdSimplex 0, (1:ℂ)) = 1
  rw [e,Measure.restrict_univ,Measure.volume_pi_eq_dirac (0:Param 0)]
  simp

lemma unit_join (a : ClosedForm X p) :
    join (show p=p+0 by rfl) a.val (identityForm X).val = a.val := by
  funext x
  rw [join,wedge_zero]
  exact one_smul ℂ _

theorem compare (a : ClosedForm X p) (b : ClosedForm X q)
    {z : Chain (p+q) (HSpace n)} (y : ChainIn X z) (s : IsSmoothChain z)
    (c : IsCycle z) :
    period (join rfl a.val b.val) z = Az.Family.cupPair (cells X) a.val b.val z := by
  refine Az.Bundle.compare a.start b.test (identityForm X).test unit_top
    (b.read_top a rfl) ?_ b.top_on (fun w h => ⟨s w h,y w h⟩) c
  intro x
  have h := (identityForm X).read_top a (show p=p+0 by rfl) x
  rwa [unit_join] at h
end

section
open VerifiedStokes
open W863SupportClasses W863SingularHomology SimplexStokes SmoothReduction PeriodDescent

lemma boundary_in {Y : Type} [TopologicalSpace Y] {Z : Set Y}
    {v : Chain (p+1) Y} (i : ChainIn Z v) : ChainIn Z (boundary p v) := by
  apply (mem_supportedChains Z _).mp
  rw [boundary,Finsupp.linearCombination_apply]
  apply Submodule.sum_mem
  intro s j
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro k _
  apply (mem_supportedChains Z _).mpr
  intro a z t
  by_cases h : simplexFace s k=a
  · subst a
    exact i s (Finsupp.mem_support_iff.mp j) _
  exact (z (Finsupp.single_eq_of_ne (Ne.symm h))).elim

abbrev Coeff (Y : Type) [TopologicalSpace Y] (p : ℕ) :=
  Chain p Y →ₗ[ℚ] ℂ

structure Row (a : ClosedForm X p) where
  line : Coeff (HSpace n) p
  kills : ∀ b, ChainIn X b → line (boundary p b)=0
  agrees : ∀ c, IsSmoothChain c → line c = period a.val c

namespace ClosedForm
variable (a : ClosedForm X p)

lemma vanishes (s : Cell X (p+1)) : simplexPeriod (extDeriv a.val) s.val = 0 := by
  rw [← amount_pull (extDeriv a.val) s,amount_eq (a.closed _ s)]
  simp [amount]

lemma smooth_zero {b : Chain (p+1) (HSpace n)} (i : ChainIn X b) (s : IsSmoothChain b) :
    periods a.val (boundary p b) = 0 := by
  rw [stokes_chain (a.cont.of_le (by simp)) s,periods_eq,period]
  apply Finset.sum_eq_zero
  intro y t
  have h := Finsupp.mem_support_iff.mp t
  exact (congrArg (fun v => (b y:ℂ)*v)
    (a.vanishes ⟨y,⟨s y h,i y h⟩⟩)).trans (mul_zero _)

theorem row_exists {d : ℕ} (h : SmoothProj n d X) : Nonempty (Row a) := by
  let B := (supportedChains (p+1) X).map (boundary p)
  let S := smoothChains (HSpace n) p
  have c : ∀ v ∈ S, v ∈ B → periods a.val v = 0 := by
    intro v l t
    obtain ⟨w,j,rfl⟩ := Submodule.mem_map.mp t
    have k := (mem_supportedChains X _).mp j
    obtain ⟨b,i,s,e⟩ := replace_filling h (boundary_in k) ((mem_smooth _).mp l)
      (isCycle_boundary p w) k rfl
    rw [← e]
    exact a.smooth_zero i s
  obtain ⟨L,u,v⟩ := descend S B (periods a.val) c
  exact ⟨⟨L,fun b l => u _ (Submodule.mem_map.mpr ⟨b,
    (mem_supportedChains X _).mpr l,rfl⟩),fun x t =>
    (v x ((mem_smooth _).mpr t)).trans (periods_eq _ _)⟩⟩
end ClosedForm
end
end

section
variable {Y : Type} [TopologicalSpace Y]

section

def startInc (e : m=p+q) : Fin (p+1) → Fin (m+1) :=
  fun i => ⟨i.val,by omega⟩

def endInc (e : m=p+q) : Fin (q+1) → Fin (m+1) :=
  fun i => ⟨p+i.val,by omega⟩

def along (s : Simplex m Y) (u : Fin (p+1) → Fin (m+1)) : Simplex p Y :=
  s.comp ⟨_root_.stdSimplex.map u,_root_.stdSimplex.continuous_map u⟩

lemma along_comp (s : Simplex m Y) (u : Fin (p+1) → Fin (m+1)) (v : Fin (q+1) → Fin (p+1)) :
    along (along s u) v = along s (u ∘ v) := by
  apply ContinuousMap.ext
  intro x
  exact congrArg s (_root_.stdSimplex.map_comp_apply v u x)

lemma along_id (s : Simplex m Y) {u : Fin (m+1) → Fin (m+1)}
    (t : ∀ i, (u i).val=i.val) : along s u=s := by
  have h : u=id := funext fun i => Fin.ext (t i)
  subst u
  apply ContinuousMap.ext
  intro y
  change s (_root_.stdSimplex.map id y)=_
  simp

def lside (e : m=p+q) (s : Simplex m Y) := along s (startInc e)

def rside (e : m=p+q) (s : Simplex m Y) := along s (endInc e)

lemma lside_succ (e : m=p+q) (s : Simplex (m+1) Y) :
    lside (show m+1=p+(q+1) by omega) s = lside e (simplexFace s (Fin.last _)) := by
  change along s _ = along (along s (Fin.last (m+1)).succAbove) (startInc e)
  rw [along_comp]
  apply congrArg (along s)
  funext i
  apply Fin.ext
  simp [startInc]

lemma rside_succ (e : m=p+q) (s : Simplex (m+1) Y) :
    rside (show m+1=(p+1)+q by omega) s = rside e (simplexFace s 0) := by
  change along s _ = along (along s (0:Fin (m+2)).succAbove) (endInc e)
  rw [along_comp]
  apply congrArg (along s)
  funext i
  apply Fin.ext
  simp [endInc] <;> omega
end

section
variable (F : Az.Family Y)

lemma lside_in (e : m=p+q) (s : ↥(F.set m)) :
    ∃ h : lside e s.val ∈ F.set p,
      F.shape.front q ⟨m,s⟩ = ⟨p,⟨lside e s.val,h⟩⟩ := by
  induction q generalizing m with
  | zero =>
    subst m
    have g : lside (show p=p+0 by rfl) s.val = s.val := along_id _ (fun _ => rfl)
    refine ⟨g.symm ▸ s.property,?_⟩
    exact congrArg (fun v : ↥(F.set p) => (⟨p,v⟩ : F.Cell)) (Subtype.ext g.symm)
  | succ q u =>
    cases m with
    | zero => omega
    | succ m =>
      have t : m=p+q := by omega
      let i := Fin.last (m+1)
      obtain ⟨h,l⟩ := u t ⟨simplexFace s.val i,F.stable _ _ s.property _⟩
      rw [lside_succ t]
      refine ⟨h,?_⟩
      change F.shape.front q (F.cut ⟨m+1,s⟩ i.val) = _
      rw [F.cut_of _ _ i.isLt]
      exact l

lemma rside_in (e : m=p+q) (s : ↥(F.set m)) :
    ∃ h : rside e s.val ∈ F.set q,
      F.shape.tail p ⟨m,s⟩ = ⟨q,⟨rside e s.val,h⟩⟩ := by
  induction p generalizing m with
  | zero =>
    have g : m=q := by omega
    subst g
    have y : rside (show m=0+m by omega) s.val = s.val :=
      by
        apply along_id
        exact fun i => Nat.zero_add i.val
    refine ⟨y.symm ▸ s.property,?_⟩
    exact congrArg (fun v : ↥(F.set m) => (⟨m,v⟩ : F.Cell)) (Subtype.ext y.symm)
  | succ p u =>
    cases m with
    | zero => omega
    | succ m =>
      have t : m=p+q := by omega
      obtain ⟨h,l⟩ := u t ⟨simplexFace s.val 0,F.stable _ _ s.property _⟩
      rw [rside_succ t]
      refine ⟨h,?_⟩
      change F.shape.tail p (F.cut ⟨m+1,s⟩ 0) = _
      rw [F.cut_of _ _ (by omega)]
      exact l
end
end

section
variable {X : Set (HSpace n)}

section
variable {Y : Type} [TopologicalSpace Y]

def readOne (a : Coeff Y p) (s : Simplex p Y) := a (Finsupp.single s 1)

def cup (e : m=p+q) (a : Coeff Y p) (b : Coeff Y q) : Coeff Y m :=
  Finsupp.linearCombination ℚ (fun s => readOne a (lside e s) * readOne b (rside e s))

lemma cup_single (e : m=p+q) (a : Coeff Y p) (b : Coeff Y q) (s : Simplex m Y) :
    readOne (cup e a b) s = readOne a (lside e s) * readOne b (rside e s) := by
  simp [readOne,cup,Finsupp.linearCombination_single]

lemma read_smooth {a : ClosedForm X p} (A : Row a) (s : Simplex p (HSpace n))
    (t : IsSmoothSimplex s) :
    readOne A.line s = simplexPeriod a.val s := by
  have v : IsSmoothChain (Finsupp.single s (1:ℚ)) := by
    intro y e
    by_cases h : y=s
    · exact h.symm ▸ t
    exact (e (Finsupp.single_eq_of_ne h)).elim
  rw [readOne,A.agrees _ v,period,Finsupp.sum_single_index (by simp)]
  simp

lemma supported_eq {R : Type} [AddCommGroup R] [Module ℚ R] {z : Chain m Y}
    {a b : Chain m Y →ₗ[ℚ] R}
    (e : ∀ s, z s ≠ 0 → a (Finsupp.single s 1) = b (Finsupp.single s 1)) :
    a z = b z := by
  have t : z = ∑ s ∈ z.support, z s • Finsupp.single s (1:ℚ) := by
    simp only [Finsupp.smul_single_one]
    exact (Finsupp.sum_single z).symm
  rw [t,_root_.map_sum,_root_.map_sum]
  exact Finset.sum_congr rfl fun s i => by
    rw [_root_.map_smul,_root_.map_smul,e _ (Finsupp.mem_support_iff.mp i)]
end

section
variable {a : ClosedForm X p} {b : ClosedForm X q}

lemma realizes (A : Row a) (B : Row b) {z : Chain (p+q) (HSpace n)} (i : ChainIn X z)
    (h : IsSmoothChain z) :
    Az.Family.cupPair (cells X) a.val b.val z = cup rfl A.line B.line z := by
  let F := cells X
  let v := fun s : F.Cell => Az.Family.value (F:=F) a.val (F.shape.front q s) *
    Az.Family.value (F:=F) b.val (F.shape.tail p s)
  change F.test (p+q) v z = _
  apply supported_eq
  intro s hs
  let x : Cell X (p+q) := ⟨s,⟨h s hs,i s hs⟩⟩
  obtain ⟨l,u⟩ := lside_in F (show p+q=p+q by rfl) x
  obtain ⟨r,w⟩ := rside_in F (show p+q=p+q by rfl) x
  change _ = readOne (cup rfl A.line B.line) s
  rw [Az.Family.test,Finsupp.linearCombination_single,one_smul,
    Az.Family.onCell,dif_pos x.property,cup_single]
  change v ⟨p+q,x⟩ = readOne A.line (lside rfl x.val) * readOne B.line (rside rfl x.val)
  unfold v
  rw [u,w,Az.Family.value_on l,Az.Family.value_on r,read_smooth _ _ l.1,read_smooth _ _ r.1]

theorem period_cup (A : Row a) (B : Row b) (e : m=p+q)
    {z : Chain m (HSpace n)} (i : ChainIn X z) (h : IsSmoothChain z) (c : IsCycle z) :
    period (join e a.val b.val) z = cup e A.line B.line z := by
  subst m
  exact (compare a b i h c).trans (realizes A B i h)
end
end

section

abbrev Phi := ℂ →ₗ[ℚ] ℚ

lemma functional {z : ℂ} (h : z ≠ 0) : ∃ f : Phi, f z=1 := by
  obtain ⟨q,n⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℚ _).mp h)
  exact ⟨(q z)⁻¹ • q,by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ n]⟩
variable {I : Type} (s : Finset I) (a b : I → ℂ)

def eliminate (x : ℂ) (f : Phi) (b : I → ℂ) := fun i => b i - f (b i) • x

lemma adjust (x : ℂ) (f g : Phi) :
    ∑ i ∈ s, g (eliminate x f b i) • a i =
    ∑ i ∈ s, (g-g x • f) (b i) • a i := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [eliminate,map_sub,_root_.map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [mul_comm]

lemma adjust_sum (x : ℂ) (f : Phi) :
    ∑ i ∈ s, a i * eliminate x f b i =
    (∑ i ∈ s, a i * b i) - (∑ i ∈ s, f (b i) • a i) * x := by
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [eliminate,mul_sub,Rat.smul_def,Rat.smul_def]
  ring

lemma scalar_zero
    (h : ∀ g : Phi, ∑ i ∈ s, g (b i) • a i = 0) :
    ∑ i ∈ s, a i * b i = 0 := by
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert i s t u =>
    by_cases k : b i=0
    · rw [Finset.sum_insert t,k,mul_zero,zero_add]
      apply u
      intro g
      simpa only [Finset.sum_insert t,k,_root_.map_zero,zero_smul,zero_add] using h g
    obtain ⟨f,l⟩ := functional k
    have e : eliminate (b i) f b i = 0 := by simp [eliminate,l]
    have v : ∑ j ∈ Insert.insert i s, a j * eliminate (b i) f b j = 0 := by
      rw [Finset.sum_insert t,e,mul_zero,zero_add]
      apply u
      intro g
      have r := (adjust (Insert.insert i s) a b (b i) f g).trans (h _)
      simpa only [Finset.sum_insert t,e,_root_.map_zero,zero_smul,zero_add] using r
    rwa [adjust_sum,h,zero_mul,sub_zero] at v
end

section
variable {I : Type} (s : Finset I) (a b : I → ℂ) (x y : ℂ)

lemma scalar_pair
    (h : ∀ g : Phi, ∑ i ∈ s, g (b i) • a i = g y • x) :
    ∑ i ∈ s, a i * b i = x*y := by
  by_cases k : y=0
  · rw [k,mul_zero]
    exact scalar_zero s a b (fun g => by rw [h,k,_root_.map_zero,zero_smul])
  obtain ⟨f,l⟩ := functional k
  have z : ∑ i ∈ s, a i * eliminate y f b i = 0 := by
    apply scalar_zero
    intro g
    rw [adjust,h,LinearMap.sub_apply,LinearMap.smul_apply,l,smul_eq_mul,
      mul_one,sub_self,zero_smul]
  rwa [adjust_sum,h,l,one_smul,sub_eq_zero] at z

theorem complexify (c : I → ℚ)
    (h : ∀ f g : Phi, ∑ i ∈ s, c i * (f (a i) * g (b i)) = f x * g y) :
    ∑ i ∈ s, c i • (a i * b i) = x*y := by
  simp_rw [← smul_mul_assoc]
  apply scalar_pair
  intro g
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro f
  simp only [map_sub,_root_.map_sum,_root_.map_smul,smul_eq_mul,sub_eq_zero]
  rw [mul_comm (g y),← h f g]
  apply Finset.sum_congr rfl
  intro i _
  ring
end

section
variable {Y : Type} [TopologicalSpace Y]

abbrev QRow (Y : Type) [TopologicalSpace Y] (p : ℕ) := Chain p Y →ₗ[ℚ] ℚ

def rcup (e : m=p+q) (a : QRow Y p) (b : QRow Y q) : QRow Y m :=
  Finsupp.linearCombination ℚ (fun s =>
    a (Finsupp.single (lside e s) 1) * b (Finsupp.single (rside e s) 1))

lemma rcup_one (e : m=p+q) (a : QRow Y p) (b : QRow Y q) (s : Simplex m Y) :
    rcup e a b (Finsupp.single s 1) =
    a (Finsupp.single (lside e s) 1)*b (Finsupp.single (rside e s) 1) := by
  simp [rcup,Finsupp.linearCombination_single]

theorem from_rat (e : m=p+q) (a : Coeff Y p) (b : Coeff Y q)
    (z : Chain m Y) (u v : ℂ)
    (h : ∀ f g : Phi, rcup e (f.comp a) (g.comp b) z = f u * g v) :
    cup e a b z = u*v := by
  rw [cup,Finsupp.linearCombination_apply]
  apply complexify _ _ _ _ _ _
  intro f g
  simpa only [rcup,readOne,Finsupp.linearCombination_apply,Finsupp.sum,
    LinearMap.comp_apply,smul_eq_mul] using h f g
end
end Route04.Kr
end

noncomputable section

namespace Route04.Hb
open Set Function Module OMA.S_wp_hodge_conjecture
open Prism Weighted Cap PD Cp
open scoped Classical BigOperators ContDiff Topology
variable {N n d l k j r m p q i : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace l)}
    {Z : Set (HSpace k)} {f : C(HSpace n,HSpace l)} {g : C(HSpace n,HSpace k)}
    {x : Chain j (HSpace l)} {y : Chain r (HSpace k)} {z : Chain m (HSpace n)}

section
open Weight
variable {a b c h : ℕ}

lemma harmonics {A : Alt d p} {B : Alt d q} (e : m=p+q)
    (f : Character A a b) (g : Character B c h) :
    Character (Kr.wedge (CSpace d) e A B) (a+c) (b+h) := by
  intro z u v
  let J := z • ContinuousLinearMap.id ℝ (CSpace d)
  have t : A.compContinuousLinearMap J = (z^a*(star z)^b) • A :=
    ContinuousAlternatingMap.ext (f z u)
  have s : B.compContinuousLinearMap J = (z^c*(star z)^h) • B :=
    ContinuousAlternatingMap.ext (g z u)
  change ((Kr.wedge _ e A B).compContinuousLinearMap J) v = _
  rw [Kr.pre_wedge,t,s,Kr.wedgeC,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    pow_add,pow_add]
  ring
variable {α : AmbientForm (HSpace n) p} {β : AmbientForm (HSpace n) q}

lemma closed_zero {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {a : AmbientForm G p}
    (x : G) (L : H →L[ℝ] G)
    (u : ∀ v : Fin (p+1) → H, extDeriv a x (fun i => L (v i)) = 0) :
    (extDeriv a x).compContinuousLinearMap L = 0 :=
  ContinuousAlternatingMap.ext u

lemma pure_join (e : m=p+q)
    (s : IsPure (tangentData X d) a b α) (t : IsPure (tangentData X d) c h β) :
    IsPure (tangentData X d) (a+c) (b+h) (Kr.join e α β) := by
  refine ⟨contDiff_infty.mp (Kr.join_smooth e (contDiff_infty.mpr s.1)
    (contDiff_infty.mpr t.1)),?_⟩
  intro u i
  obtain ⟨f,F⟩ := s.2 u i
  obtain ⟨g,G⟩ := t.2 u i
  constructor
  · have W : (extDeriv (Kr.join e α β) u.1).compContinuousLinearMap u.2 = 0 := by
      rw [Kr.leibniz e ((s.1 1).differentiable one_ne_zero _)
        ((t.1 1).differentiable one_ne_zero _)]
      have plus (A B : Kr.Form (HSpace n) (m+1)) (z : ℝ) :
          (A + z • B).compContinuousLinearMap u.2 =
          A.compContinuousLinearMap u.2 + z • B.compContinuousLinearMap u.2 := rfl
      rw [plus]
      simp only [Kr.pre_wedge,
        closed_zero _ _ f,closed_zero _ _ g,map_zero,ContinuousLinearMap.zero_apply]
      have nil {V : Type} [AddCommGroup V] [Module ℝ V] (z : ℝ) : (0 : V)+z • (0:V)=0 := by simp
      exact nil _
    exact fun v => congrArg (fun A : Alt d (m+1) => A v) W
  rw [Kr.join,Kr.pre_wedge]
  exact harmonics e F G
end

section

structure Form (X : Set (HSpace n)) (d p a b : ℕ) where
  val : AmbientForm (HSpace n) p
  pure : IsPure (tangentData X d) a b val
variable {a b c h u v : ℕ}
variable (α : Form Y u p a b) (β : Form Z v q c h)

def Form.closed (s : SmoothProj l u Y) : Kr.ClosedForm Y p :=
  Kr.make s α.val (contDiff_infty.mpr α.pure.1)
    (fun V g w x i => (α.pure.2 _ ⟨V,g,w,x,i,rfl⟩).1)

def Form.line (s : SmoothProj l u Y) : Kr.Row (α.closed s) :=
  Classical.choice ((α.closed s).row_exists s)
end
end Route04.Hb
end

noncomputable section

namespace Route04.Hc
open Set Function Module OMA.S_wp_hodge_conjecture
open Prism Weighted Cap PD Cp Hb
open scoped Classical BigOperators ContDiff Topology
variable {N n d l k j r m p q i a b c h : ℕ} {X : Set (HSpace n)}
    {A : Chain (2*d) (HSpace n)} {x : Chain j (HSpace n)}
    {u v : Rows (HSpace n) j} {f g : Rows (HSpace n) p}

section

def Same (X : Set (HSpace n)) (u v : Rows (HSpace n) j) : Prop :=
  ∀ x, ChainIn X x → IsCycle x → u x=v x

def value (s : SmoothProj n d X) (α : Form X d j a b) : Rows (HSpace n) j :=
  (α.line s).line

lemma value_kills (s : SmoothProj n d X) (α : Form X d j a b) : Kills X (value s α) :=
  (α.line s).kills

lemma value_smooth (s : SmoothProj n d X) (α : Form X d j a b) (l : IsSmoothChain x) :
    value s α x = period α.val x :=
  (α.line s).agrees _ l

lemma same_of_smooth (s : SmoothProj n d X) (t : Kills X u) (r : Kills X v)
    (l : ∀ x, ChainIn X x → IsSmoothChain x → IsCycle x → u x=v x) :
    Same X u v := by
  intro x i z
  obtain ⟨_,e⟩ := VerifiedStokes.SmoothReduction.finite_reps s j
  obtain ⟨y,_,h,a,b,w,c,_,g⟩ := e x i z
  have p : Fills X (x-y) := ⟨w,c,g⟩
  exact (t.eq p).trans ((l y h a b).trans (r.eq p).symm)
end

section

lemma complex_cup (e : m=j+p) (z : Chain m (HSpace n)) :
    Cap.pairing e z f u = Kr.cup (e.trans (Nat.add_comm _ _)) f u z := by
  rw [← Prism.expand z,Cap.pairing,map_sum,map_sum,LinearMap.sum_apply,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,Cap.eval_point]
  exact congrArg (fun a : ℂ => (z v) • a) (Kr.cup_single (e.trans (Nat.add_comm _ _)) f u v).symm

lemma rat_cup (e : m=j+p) (a : RatRows (HSpace n) p) (b : RatRows (HSpace n) j) :
    Kr.rcup (e.trans (Nat.add_comm _ _)) a b = Hp.prod e a b := by
  apply Hp.row_ext
  intro s
  rw [Hp.prod_pt]
  exact Kr.rcup_one (e.trans (Nat.add_comm _ _)) a b s

lemma Same.project (t : Same X f g) (T : ℂ →ₗ[ℚ] ℚ) :
    Null X (T.comp (f-g)) := by
  intro x i z
  rw [LinearMap.comp_apply,LinearMap.sub_apply,t x i z,sub_self,map_zero]

lemma congr_left (e : m=j+p) {z : Chain m (HSpace n)} (i : ChainIn X z) (w : IsCycle z)
    (t : Same X f g) (l : Kills X u) :
    Cap.pairing e z f u = Cap.pairing e z g u := by
  rw [← sub_eq_zero,← LinearMap.sub_apply,← map_sub,complex_cup,← zero_mul (0:ℂ)]
  apply Kr.from_rat
  intro T G
  rw [map_zero,map_zero,mul_zero,rat_cup]
  exact Hp.vanish_left e (t.project T) (l.project G) z i w
end
end Route04.Hc
end

noncomputable section

namespace Route04.Kx
open Set Function Filter MeasureTheory Coeff OMA.S_wp_hodge_conjecture Sweep Ka
open Wedge hiding Alt
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {M : Geo.Projector X} {x : H} {j k p q m : ℕ}
    {α β : AmbientForm H j} {η θ : AmbientForm H (j+1)}

section

def create (v : H) : Alt H j →L[ℝ] Alt H (j+1) :=
  (alt H j).comp (ContinuousLinearMap.smulRightL ℝ H (Alt H j) (innerSL ℝ v))

lemma create_apply (v : H) (a : Alt H j) :
    create v a = alt H j ((innerSL ℝ v).smulRight a) := rfl

lemma cartan0 (v u : H) (a : Alt H 0) :
    ins u (create v a) = inner ℝ v u • a := by
  rw [create_apply,ins_alt0]
  rfl

lemma cartan (v u : H) (a : Alt H (j+1)) :
    ins u (create v a) = inner ℝ v u • a - create v (ins u a) := by
  rw [create_apply,ins_alt,create_apply]
  have h : (ins u).comp ((innerSL ℝ v).smulRight a) =
      (innerSL ℝ v).smulRight (ins u a) := by
    apply ContinuousLinearMap.ext
    intro z
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply,map_smul]
  rw [h]
  rfl

lemma scale_left (t : ℝ) (a b : Alt H j) : pair (t • a) b = t * pair a b := by
  rw [pair,pair,map_smul,real_inner_smul_left]

lemma scale_right (t : ℝ) (a b : Alt H j) : pair a (t • b) = t * pair a b := by
  rw [pair,pair,map_smul,real_inner_smul_right]

lemma adjoint (v : H) (a : Alt H j) (b : Alt H (j+1)) :
    pair (create v a) b = ((j:ℝ)+1) * pair a (ins v b) := by
  have h : ins v b = ∑ i, inner ℝ (vec H i) v • ins (vec H i) b :=
    Ka.expand (f:=fun u => ins u b)
      ⟨fun _ _ => map_add (cur H j b) _ _,fun _ _ => map_smul (cur H j b) _ _⟩ v
  rw [create_apply,pair_alt,h,pair_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.smulRight_apply,scale_left,scale_right,real_inner_comm]
  rfl
end

section

lemma create_linear (a : Alt H j) : IsLinearMap ℝ (fun v => create v a) := by
  constructor
  · intro x y
    rw [create_apply,create_apply,create_apply,← map_add]
    apply congrArg
    apply ContinuousLinearMap.ext
    intro z
    simp [add_smul]
  intro t x
  rw [create_apply,create_apply,← map_smul]
  apply congrArg
  apply ContinuousLinearMap.ext
  intro z
  simp [mul_smul]

def raising (A : H →L[ℝ] H) : Alt H j →L[ℝ] Alt H (j+2) :=
  ∑ i, (create (vec H i)).comp (create (A (vec H i)))

lemma raising_apply (A : H →L[ℝ] H) (a : Alt H j) :
    raising A a = ∑ i, create (vec H i) (create (A (vec H i)) a) := by
  rw [raising,sum_apply];rfl

lemma adjoint2 (A : H →L[ℝ] H) (a : Alt H j) (b : Alt H (j+2)) :
    pair (raising A a) b = (((j+1:ℕ):ℝ)+1) * ((j:ℝ)+1) * pair a (Ka.lower A b) := by
  rw [raising_apply,pair_symm,pair_sum,lower_apply,pair_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pair_symm,adjoint,adjoint,mul_assoc]

lemma number (b : Alt H (j+1)) :
    (∑ i, create (vec H i) (ins (vec H i) b)) = ((j:ℝ)+1) • b := by
  simp_rw [create_apply]
  rw [← map_sum]
  have e : (∑ i, (innerSL ℝ (vec H i)).smulRight (ins (vec H i) b)) = cur H j b := by
    apply ContinuousLinearMap.ext
    intro u
    rw [sum_apply]
    exact (Ka.expand (f:=fun x => ins x b)
      ⟨fun _ _ => map_add (cur H j b) _ _,fun _ _ => map_smul (cur H j b) _ _⟩ u).symm
  rw [e]
  exact Kr.restore b
end

section
variable (K : Parallel M) (h : x ∈ X)
include h

lemma turn_sum (v : H) (f : H → F) (l : IsLinearMap ℝ f) :
    (∑ i, (inner ℝ (vec H i) v • f (K.J x (vec H i)) -
        inner ℝ (K.J x (vec H i)) v • f (vec H i))) = f (K.J x v) + f (K.J x v) := by
  have g : IsLinearMap ℝ (fun u => f (K.J x u)) := by
    constructor
    · intro a b; rw [map_add,l.map_add]
    · intro a b; rw [map_smul,l.map_smul]
  rw [Finset.sum_sub_distrib,← Ka.expand g]
  simp_rw [K.skew h,neg_smul]
  rw [Finset.sum_neg_distrib,← Ka.expand l,sub_neg_eq_add]

lemma ins_raise0 (v : H) (a : Alt H 0) :
    ins v (raising (K.J x) a) = create (K.J x v) a + create (K.J x v) a := by
  rw [raising_apply,map_sum,← turn_sum K h v _ (create_linear a)]
  apply Finset.sum_congr rfl
  intro i _
  rw [cartan,cartan0,map_smul]

lemma ins_raise (v : H) (a : Alt H (j+1)) :
    ins v (raising (K.J x) a) =
      create (K.J x v) a + create (K.J x v) a + raising (K.J x) (ins v a) := by
  rw [raising_apply,map_sum,← turn_sum K h v _ (create_linear a),raising_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [cartan,cartan,map_sub,map_smul,sub_sub_eq_add_sub]
  abel
end

section
open Diverge

lemma trace_on (W : Geo.Space E X) (h : x ∈ X) :
    tr (W.M.p x) = (Module.finrank ℝ E : ℝ) := by
  obtain ⟨P,t⟩ := W.atlas ⟨x,h⟩
  have l := P.range (show x ∈ X ∩ P.V from ⟨h,t⟩)
  have w : (Diverge.lower W.M P (P.g x)).comp (fderiv ℝ P.f (P.g x)) = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [Diverge.lower,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      W.M.tangent _ l]
    exact DFunLike.congr_fun (P.derivative l) v
  have r : W.M.p x = W.M.p (P.f (P.g x)) := congrArg W.M.p (P.right ⟨h,t⟩).symm
  rw [r,← composite W.M l,tr_swap,w]
  exact LinearMap.trace_id ℝ E

lemma trace_projective {d : ℕ} (W : Geo.Space (Geo.Param d) X) (h : x ∈ X) :
    tr (W.M.p x) = 2 * (d:ℝ) := by
  rw [trace_on W h]
  unfold Geo.Param
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex]
  simp

lemma trace_J (K : Parallel M) (h : x ∈ X) :
    (∑ i, inner ℝ (K.J x (vec H i)) (K.J x (vec H i))) = tr (M.p x) := by
  rw [tr_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [K.skew h,K.sq h,inner_neg_right,neg_neg]
  rfl
end

section

lemma ins_proj (h : x ∈ X) (v : H) {b : Alt H (j+1)} (t : plug (M.p x) b = b) :
    ins (M.p x v) b = ins v b := by
  have e := ins_zero _ t (v-M.p x v) (by rw [map_sub,M.idem h,sub_self])
  change cur H j b (v-M.p x v) = 0 at e
  rw [map_sub,sub_eq_zero] at e
  exact e.symm

lemma switch (A B C : H →L[ℝ] H) (h : ∀ u v, inner ℝ (A u) v = inner ℝ u (B v))
    (b : Alt H (j+1)) :
    ∑ i, create (A (vec H i)) (ins (C (vec H i)) b) =
      ∑ i, create (vec H i) (ins (C (B (vec H i))) b) := by
  apply Ka.move A B h (fun u v => create u (ins (C v) b))
  · exact fun v => create_linear _
  intro u
  constructor
  · intro v w; simp only [ins,map_add,add_apply]
  · intro r v; simp only [ins,map_smul,smul_apply]

lemma J_number (K : Parallel M) (h : x ∈ X) {b : Alt H (j+1)} (t : plug (M.p x) b = b) :
    ∑ i, create (K.J x (vec H i)) (ins (K.J x (vec H i)) b) = ((j:ℝ)+1) • b := by
  rw [switch _ _ _ (K.adj h),← number]
  apply Finset.sum_congr rfl
  intro i _
  rw [neg_apply,map_neg,K.sq h,neg_neg,ins_proj h _ t]

lemma P_number (h : x ∈ X) {b : Alt H (j+1)} (t : plug (M.p x) b = b) :
    ∑ i, create (M.p x (vec H i)) (ins (vec H i) b) = ((j:ℝ)+1) • b := by
  have e := switch _ _ (ContinuousLinearMap.id ℝ H) (M.symm h) b
  simp only [ContinuousLinearMap.id_apply] at e
  rw [e,← number]
  apply Finset.sum_congr rfl
  intro i _
  rw [ins_proj h _ t]
end

section
variable (K : Parallel M) (h : x ∈ X)
include h

section

lemma diag0 (a : Alt H 0) :
    (∑ i, ins (K.J x (vec H i)) (create (K.J x (vec H i)) a)) = Diverge.tr (M.p x) • a := by
  simp_rw [cartan0]
  rw [← Finset.sum_smul,trace_J K h]

lemma diag {a : Alt H (j+1)} (t : plug (M.p x) a = a) :
    (∑ i, ins (K.J x (vec H i)) (create (K.J x (vec H i)) a)) =
      (Diverge.tr (M.p x) - ((j:ℝ)+1)) • a := by
  simp_rw [cartan]
  rw [Finset.sum_sub_distrib,← Finset.sum_smul,trace_J K h,J_number K h t]
  exact (_root_.sub_smul _ _ _).symm

lemma twice {a : Alt H (j+1)} (t : plug (M.p x) a = a) :
    (∑ i, create (K.J x (K.J x (vec H i))) (ins (vec H i) a)) =
      -(((j:ℝ)+1) • a) := by
  rw [← P_number h t,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [K.sq h]
  exact map_neg (IsLinearMap.mk' _ (create_linear (ins (vec H i) a))) _
end

section

lemma comm0 (a : Alt H 0) :
    Ka.lower (K.J x) (raising (K.J x) a) = (2 * Diverge.tr (M.p x)) • a := by
  rw [lower_apply]
  simp_rw [ins_raise0 K h,map_add]
  rw [Finset.sum_add_distrib,diag0 K h]
  module

lemma comm1 {a : Alt H 1} (t : plug (M.p x) a = a) :
    Ka.lower (K.J x) (raising (K.J x) a) = (2 * Diverge.tr (M.p x) - 4) • a := by
  rw [lower_apply]
  simp_rw [ins_raise K h,map_add,ins_raise0 K h]
  simp only [Finset.sum_add_distrib,diag K h t,twice K h t,Nat.cast_zero]
  module

theorem comm {a : Alt H (j+2)} (t : plug (M.p x) a = a) :
    Ka.lower (K.J x) (raising (K.J x) a) = raising (K.J x) (Ka.lower (K.J x) a) +
      (2 * Diverge.tr (M.p x) - 4*((j:ℝ)+2)) • a := by
  rw [lower_apply]
  simp_rw [ins_raise K h,map_add,ins_raise K h]
  simp only [Finset.sum_add_distrib,diag K h t,twice K h t,Nat.cast_succ]
  rw [lower_apply,map_sum]
  module
end
end

section

lemma ins_ext {a b : Alt H (j+1)} (z : ∀ v, ins v a = ins v b) : a=b := by
  apply ContinuousAlternatingMap.ext
  intro v
  have q := DFunLike.congr_fun (z (v 0)) (Fin.tail v)
  rw [ins_apply,ins_apply,show Matrix.vecCons (v 0) (Fin.tail v) = v from Fin.cons_self_tail v] at q
  exact q

lemma plug_create (P Q : H →L[ℝ] H) (w : ∀ a b, inner ℝ (P a) b = inner ℝ a (Q b))
    (v : H) (a : Alt H j) :
    plug P (create v a) = create (Q v) (plug P a) := by
  induction j with
  | zero =>
    apply ins_ext
    intro u
    rw [ins_plug,cartan0,cartan0,map_smul,real_inner_comm (P u),w,real_inner_comm u]
  | succ j ih =>
    apply ins_ext
    intro u
    rw [ins_plug,cartan,cartan,map_sub,map_smul,ih,ins_plug,
      real_inner_comm (P u),w,real_inner_comm u]
variable (K : Parallel M) (h : x ∈ X)
include h

lemma ins_tangent (v : H) {b : Alt H (j+1)} (t : plug (M.p x) b = b) :
    plug (M.p x) (ins v b) = ins v b := by
  have l := ins_plug v (M.p x) b
  rw [t,ins_proj h _ t] at l
  exact l.symm

lemma lower_tangent {b : Alt H (j+2)} (t : plug (M.p x) b = b) :
    plug (M.p x) (Ka.lower (K.J x) b) = Ka.lower (K.J x) b := by
  rw [lower_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => ins_tangent h _ (ins_tangent h _ t)

lemma raise_tangent {a : Alt H j} (t : plug (M.p x) a = a) :
    plug (M.p x) (raising (K.J x) a) = raising (K.J x) a := by
  rw [raising_apply,map_sum]
  simp_rw [plug_create _ _ (M.symm h),K.into h,t]
  have z := Ka.move _ _ (M.symm h) (fun u v => create u (create (K.J x v) a))
    (fun _ => create_linear _) (fun u => by
      constructor
      · intro v w; rw [map_add,(create_linear a).map_add,map_add]
      · intro r v; rw [map_smul,(create_linear a).map_smul,map_smul])
  simpa only [K.out h] using z
end

section

def rise (A : H →L[ℝ] H) (a : Alt H j) : (r : ℕ) → Alt H (j+2*r)
  | 0 => a
  | r+1 => raising A (rise A a r)

lemma rise_succ (A : H →L[ℝ] H) (a : Alt H j) (r : ℕ) :
    rise A a (r+1) = raising A (rise A a r) := rfl

lemma rise_zero (A : H →L[ℝ] H) (r : ℕ) : rise A (0 : Alt H j) r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [rise_succ,ih,map_zero]

lemma rise_tan (K : Parallel M) (h : x ∈ X) {a : Alt H j}
    (t : plug (M.p x) a = a) (r : ℕ) :
    plug (M.p x) (rise (K.J x) a r) = rise (K.J x) a r := by
  induction r with
  | zero => exact t
  | succ r ih => exact raise_tangent K h ih

lemma move_up (A : H →L[ℝ] H) {v : Alt H p} {w : Alt H q}
    (l : p=q) (e : HEq v w) : HEq (raising A v) (raising A w) := by
  subst q
  rw [eq_of_heq e]

lemma rise_head (A : H →L[ℝ] H) (a : Alt H j) (r : ℕ) :
    HEq (rise A (raising A a) r) (rise A a (r+1)) := by
  induction r with
  | zero => rfl
  | succ r ih => exact move_up (p:=j+2+2*r) (q:=j+2*(r+1)) A (by omega) ih

lemma heq_zero {v : Alt H p} {w : Alt H q}
    (l : p=q) (e : HEq v w) : v = 0 ↔ w = 0 := by
  subst q
  rw [eq_of_heq e]

lemma rise_shift (A : H →L[ℝ] H) (a : Alt H j) (r : ℕ) :
    rise A (raising A a) r = 0 ↔ rise A a (r+1) = 0 :=
  heq_zero (by omega) (rise_head A a r)
end

section

def rate (tr : ℝ) (j r : ℕ) := ((r:ℝ)+1) * (2*tr - 4*j - 4*r)

lemma rate_succ (t : ℝ) (j r : ℕ) :
    rate t j (r+1) = rate t j r + (2*t - 4*((↑(j+2*r):ℝ)+2)) := by
  simp only [rate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring

lemma comm_power (K : Parallel M) (h : x ∈ X) {a : Alt H j} (t : plug (M.p x) a = a)
    (b : Alt H j) (l : Ka.lower (K.J x) (raising (K.J x) a) =
      b + (2 * Diverge.tr (M.p x) - 4*(j:ℝ)) • a) (r : ℕ) :
    Ka.lower (K.J x) (raising (K.J x) (rise (K.J x) a r)) =
      rise (K.J x) b r + rate (Diverge.tr (M.p x)) j r • rise (K.J x) a r := by
  induction r with
  | zero => simpa [rise,rate] using l
  | succ r ih =>
    rw [rise_succ,rise_succ,comm K h (raise_tangent K h (rise_tan K h t r))]
    rw [ih,map_add,map_smul,rate_succ]
    module

lemma rate_nonzero {d j r : ℕ} {t : ℝ} (e : t=2*(d:ℝ)) (z : j+(r+1)≤d) :
    rate t j r ≠ 0 := by
  rw [e,rate]
  have h : (j:ℝ)+((r:ℝ)+1) ≤ d := by exact_mod_cast z
  exact mul_ne_zero (by positivity) (by linarith)
end

section
variable {d r : ℕ}

lemma reduce (K : Parallel M) (h : x ∈ X) (e : Diverge.tr (M.p x)=2*(d:ℝ))
    {a : Alt H j} (t : plug (M.p x) a = a)
    (b : Alt H j) (l : Ka.lower (K.J x) (raising (K.J x) a) =
      b + (2 * Diverge.tr (M.p x) - 4*(j:ℝ)) • a)
    (k : ∀ r, j+r≤d → rise (K.J x) b r = 0 → b = 0)
    (p : j+r≤d) (z : rise (K.J x) a r = 0) : a = 0 := by
  induction r with
  | zero => exact z
  | succ r ih =>
    have y := comm_power K h t b l r
    rw [rise_succ] at z
    rw [z,map_zero] at y
    have w := congrArg (raising (K.J x)) y
    rw [map_zero,map_add,map_smul,z] at w
    have w' : raising (K.J x) (rise (K.J x) b r) = 0 := by
      calc
        _ = raising (K.J x) (rise (K.J x) b r) + 0 := (add_zero _).symm
        _ = raising (K.J x) (rise (K.J x) b r) +
            rate (Diverge.tr (M.p x)) j r • (0 : Alt H (j+2*r+2)) :=
          congrArg (_ + ·) (by module)
        _ = 0 := w.symm
    have u := k (r+1) p w'
    rw [u,rise_zero,zero_add] at y
    exact ih (by omega) ((smul_eq_zero.mp y.symm).resolve_left (rate_nonzero e p))

theorem injective (K : Parallel M) (h : x ∈ X) (e : Diverge.tr (M.p x)=2*(d:ℝ))
    {a : Alt H j} (t : plug (M.p x) a = a)
    (p : j+r≤d) (z : rise (K.J x) a r = 0) : a = 0 := by
  induction j using Nat.twoStepInduction generalizing r with
  | zero =>
    exact reduce K h e t 0 (by simpa using comm0 K h a) (fun _ _ _ => rfl) p z
  | one =>
    exact reduce K h e t 0 (by simpa using comm1 K h t) (fun _ _ _ => rfl) p z
  | more j ih _ =>
    refine reduce K h e t (raising (K.J x) (Ka.lower (K.J x) a)) ?_ ?_ p z
    · simpa only [Nat.cast_add,Nat.cast_ofNat] using comm K h t
    intro r p l
    have b := ih (lower_tangent K h t) (r:=r+1) (by omega) ((rise_shift _ _ _).mp l)
    rw [b,map_zero]
end
end Route04.Kx
end

noncomputable section

namespace Route04.Kw
open Set Function Filter MeasureTheory Coeff OMA.S_wp_hodge_conjecture Sweep Ka Kx
open Wedge hiding Alt
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {M : Geo.Projector X} {x : H} {j k p q m : ℕ}
    {α β : AmbientForm H j} {η θ : AmbientForm H (j+1)}

section

lemma create_wedge (e : m=p+q) (a : Alt H p) (b : Alt H q) (v : H) :
    create v (Kr.wedge H e a b) = Kr.wedge H (show m+1=(p+1)+q by omega) (create v a) b := by
  have l : ((Kr.wedge H e).flip b).comp ((innerSL ℝ v).smulRight a) =
      (innerSL ℝ v).smulRight (Kr.wedge H e a b) := by
    apply ContinuousLinearMap.ext
    intro y
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,map_smul]
    rfl
  have h := Kr.left_alt e ((innerSL ℝ v).smulRight a) b
  rw [l] at h
  exact h

lemma raising_wedge (e : m=p+q) (a : Alt H p) (b : Alt H q) (A : H →L[ℝ] H) :
    raising A (Kr.wedge H e a b) =
      Kr.wedge H (show m+2=(p+2)+q by omega) (raising A a) b := by
  rw [raising_apply,raising_apply,map_sum,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [create_wedge,create_wedge]

def scalar (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Alt H 0 :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ H (Fin 0) (1:ℂ)

def omegaForm (A : H →L[ℝ] H) := raising A (scalar H)

lemma raise_eq (A : H →L[ℝ] H) (a : Alt H j) :
    raising A a = Kr.wedge H (show j+2=2+j by omega) (omegaForm A) a := by
  have e : j=0+j := by omega
  have l := raising_wedge e (scalar H) a A
  rw [Kr.zero_left,show scalar H 0 = 1 from rfl,one_smul] at l
  exact l
end

section

def raiseL : (H →L[ℝ] H) →L[ℝ] Alt H j →L[ℝ] Alt H (j+2) :=
  LinearMap.toContinuousLinearMap {
    toFun := raising
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      intro b
      rw [add_apply,raising_apply,raising_apply,raising_apply]
      simp only [add_apply,(create_linear b).map_add,map_add,Finset.sum_add_distrib]
    map_smul' := by
      intro r A
      apply ContinuousLinearMap.ext
      intro b
      rw [smul_apply,raising_apply,raising_apply,RingHom.id_apply]
      simp only [smul_apply,(create_linear b).map_smul,map_smul,Finset.smul_sum] }

lemma plug_raise (P A : H →L[ℝ] H) (w : ∀ u v, inner ℝ (P u) v = inner ℝ u (P v))
    (a : Alt H j) :
    plug P (raising A a) = raising (P.comp (A.comp P)) (plug P a) := by
  rw [raising_apply,map_sum,raising_apply]
  simp_rw [plug_create _ _ w]
  exact Ka.move P P w (fun u v => create u (create (P (A v)) (plug P a)))
    (fun _ => create_linear _) (fun u => by
      constructor
      · intro v t; rw [map_add,map_add,(create_linear (plug P a)).map_add,map_add]
      · intro r v; rw [map_smul,map_smul,(create_linear (plug P a)).map_smul,map_smul])

lemma plug_scalar (P : H →L[ℝ] H) : plug P (scalar H) = scalar H := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl
variable (K : Parallel M)

def omega (K : Parallel M) : AmbientForm H 2 := fun x => omegaForm (K.J x)

lemma cd_omega : ContDiff ℝ ∞ (omega K) :=
  cd_clm (G:=Alt H 2) ((raiseL (H:=H) (j:=0)).flip (scalar H)) K.cd

lemma tan_omega : Tangent M (omega K) :=
  fun x hx => raise_tangent K hx (plug_scalar _)

lemma raise_flat (h : x ∈ X) (a : Alt H j) (u : H) :
    plug (M.p x) (raising (fderiv ℝ K.J x (M.p x u)) a) = 0 := by
  rw [plug_raise _ _ (M.symm h)]
  have z : (M.p x).comp ((fderiv ℝ K.J x (M.p x u)).comp (M.p x)) = 0 :=
    ContinuousLinearMap.ext (K.flat h u)
  rw [z]
  change (raiseL (H:=H) (j:=j) 0) _ = _
  rw [map_zero,ContinuousLinearMap.zero_apply]

lemma closed_omega : Harm.Closed M (omega K) := by
  intro x h
  let A := ((raiseL (H:=H) (j:=0)).flip (scalar H))
  change plug (M.p x) (alt H 2 (fderiv ℝ (fun y => A (K.J y)) x)) = _
  rw [diff_clm (G:=Alt H 2) A K.cd x,plug_alt]
  have z : (plug (M.p x)).comp ((A.comp (fderiv ℝ K.J x)).comp (M.p x)) = 0 :=
    ContinuousLinearMap.ext (raise_flat K h (scalar H))
  rw [z,map_zero]
end

section

lemma plug_wedge (A : H →L[ℝ] H) (e : m=p+q) (a : Alt H p) (b : Alt H q) :
    plug A (Kr.wedge H e a b) = Kr.wedge H e (plug A a) (plug A b) :=
  Kr.pre_wedge A e a b

def lift (K : Parallel M) (α : AmbientForm H j) : AmbientForm H (j+2) :=
  fun x => raising (K.J x) (α x)
variable (K : Parallel M)

lemma lift_eq (α : AmbientForm H j) :
    lift K α = Kr.join (show j+2=2+j by omega) (omega K) α :=
  funext fun x => raise_eq _ _

lemma cd_lift (s : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (lift K α) :=
  (cd_clm (G:=Alt H j →L[ℝ] Alt H (j+2)) (raiseL (H:=H) (j:=j)) K.cd).clm_apply s

lemma tan_lift (t : Tangent M α) : Tangent M (lift K α) :=
  fun x h => raise_tangent K h (t x h)

lemma lift_d (s : ContDiff ℝ ∞ α) (h : x ∈ X) :
    field M (extDeriv (lift K α)) x = raising (K.J x) (field M (extDeriv α) x) := by
  have l : plug (M.p x) (extDeriv (omega K) x) = 0 := closed_omega K x h
  change plug (M.p x) _ = _
  rw [lift_eq,Kr.leibniz _ ((cd_omega K).differentiable (by simp) x)
    (s.differentiable (by simp) x),map_add,map_smul,plug_wedge,plug_wedge,l,
    map_zero,ContinuousLinearMap.zero_apply,zero_add,neg_one_sq,one_smul,
    show plug (M.p x) (omega K x) = omega K x from tan_omega K x h,raise_eq (K.J x)]
  rfl

lemma closed_lift (s : ContDiff ℝ ∞ α) (c : Harm.Closed M α) :
    Harm.Closed M (lift K α) := by
  intro x h
  rw [lift_d K s h,c x h,map_zero]

lemma omega_nonzero {d : ℕ} (W : Geo.Space (Geo.Param d) X) (J : Parallel W.M)
    (h : x ∈ X) (pd : 0<d) : omega J x ≠ 0 := by
  have s : scalar H ≠ 0 := by
    intro e
    have f := DFunLike.congr_fun e (0 : Fin 0 → H)
    exact one_ne_zero (α:=ℂ) f
  exact fun z => s (Kx.injective J h (trace_projective W h) (plug_scalar _)
    (r:=1) (by omega) z)
end

section

lemma pair_project (h : x ∈ X) {a : Alt H j} (t : plug (M.p x) a = a)
    (b : Alt H j) : pair a (plug (M.p x) b) = pair a b := by
  rw [← pair_move _ _ (M.symm h),t]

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

lemma co_orthogonal (v : Area.Volume E X) (s : ContDiff ℝ ∞ α)
    (q : EqOn (field W.M (K.twist α)) 0 X)
    (b : ContDiff ℝ ∞ η) (t : Tangent W.M η) :
    (∫ y : X, pair (α y.val) (K.co η y.val) ∂v.measure) = 0 := by
  let Y := fun z => K.J z (flux α η z)
  have e : (fun y : X => pair (α y.val) (K.co η y.val)) =
      fun y : X => div W.M Y y.val := by
    funext y
    have z : pair (K.twist α y.val) (η y.val) = 0 := by
      rw [pair_symm,← pair_project y.property (show plug (W.M.p y.val) (η y.val)=_ from t _ y.property),
        ← field,q y.property,Pi.zero_apply,pair,map_zero,inner_zero_right]
    have g := K.green s b t y.property
    rw [z,add_zero] at g
    exact mul_left_cancel₀ (by positivity : (j:ℝ)+1≠0) g.symm
  rw [e]
  exact divergence W v (K.cd.clm_apply (flux_smooth s b)) (fun _ m => K.into m _)
end

section
open Diverge
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
    {W : Geo.Space E X} {v : Area.Volume E X} {μ : Measure X}
    {γ : AmbientForm H (j+2)} (K : Parallel W.M)

lemma lin_zero (μ : Measure X) (f g h : X → ℝ) (n : ℝ)
    (a : Integrable f μ) (b : Integrable g μ)
    (u : (∫ x, f x ∂μ)=0) (w : (∫ x, g x ∂μ)=0)
    (e : h = fun y => n*(f y - 2*g y)) : (∫ x, h x ∂μ) = 0 := by
  rw [e,integral_const_mul,integral_sub a (b.const_mul 2),integral_const_mul,
    w,u,mul_zero,sub_zero,mul_zero]

lemma pair_integrable [CompactSpace X] [IsFiniteMeasure μ]
    (s : ContDiff ℝ ∞ α) (u : ContDiff ℝ ∞ β) :
    Integrable (fun y : X => pair (α y.val) (β y.val)) μ :=
  restrict_int μ ((cd_clm encode s).continuous.inner (cd_clm encode u).continuous)

lemma ortho (v : Area.Volume E X) (s : ContDiff ℝ ∞ α) (t : Tangent W.M α)
    (q : EqOn (field W.M (K.twist α)) 0 X)
    (b : ContDiff ℝ ∞ η) (g : Tangent W.M η) (u : ContDiff ℝ ∞ β)
    (o : (∫ y : X, pair (α y.val) (β y.val) ∂v.measure)=0)
    (e : ∀ y ∈ X, plug (W.M.p y) (Ka.lower (K.J y) (extDeriv η y)) =
      -plug (W.M.p y) (K.co η y) - plug (W.M.p y) (K.co η y) + β y) :
    (∫ y : X, pair (lift K α y.val) (field W.M (extDeriv η) y.val) ∂v.measure) = 0 := by
  let := isCompact_iff_compactSpace.mp W.compact
  let := v.finite
  let n : ℝ := (((j+1:ℕ):ℝ)+1) * ((j:ℝ)+1)
  have l : (fun y : X => pair (lift K α y.val) (field W.M (extDeriv η) y.val)) =
      fun y : X => n * (pair (α y.val) (β y.val) - 2 * pair (α y.val) (K.co η y.val)) := by
    funext y
    have ty : plug (W.M.p y.val) (α y.val)=α y.val := t _ y.property
    rw [field,pair_project y.property (show plug (W.M.p y.val) (lift K α y.val)=_ from
      tan_lift K t _ y.property),lift,adjoint2,
      ← pair_project y.property ty (Ka.lower _ _),e _ y.property]
    apply congrArg (n * ·)
    have f (a c d : Alt H j) :
        pair a (-c-c+d) = pair a d - 2 * pair a c := by
      simp only [pair,map_add,map_sub,map_neg,inner_add_right,inner_sub_right,inner_neg_right]
      ring
    rw [f,pair_project y.property ty]
  exact lin_zero v.measure _ _ _ n (pair_integrable s u) (pair_integrable s (K.cd_co b))
    o (co_orthogonal K v s q b g) l

lemma balanced_of_tan {M : Geo.Projector X} (μ : Measure X)
    (e : ∀ β : AmbientForm H j, ContDiff ℝ ∞ β → Tangent M β →
      (∫ y : X, pair (η y.val) (field M (extDeriv β) y.val) ∂μ) = 0) :
    Balanced M μ η := by
  intro β s
  have l := Harm.same_d s (cd_field M s) (fun _ h => (field_tangent M β _ h).symm)
  have a : (fun y : X => field M (extDeriv β) y.val) =
      fun y : X => field M (extDeriv (field M β)) y.val := funext fun y => l y.property
  simpa only [pair,← fun y : X => congrFun a y] using e (field M β) (cd_field M s) (field_tangent M β)
end

section

lemma twist_zero0 (K : Parallel M) {α : AmbientForm H 0} (c : Harm.Closed M α) :
    EqOn (field M (K.twist α)) 0 X := by
  intro x h
  have z : plug (M.p x) (alt H 0 (fderiv ℝ α x)) = 0 := c x h
  apply ins_ext
  intro u
  have l := congrArg (ins (K.J x u)) z
  rw [ins_plug,K.into h,ins_alt0,map_zero] at l
  rw [field,Parallel.twist,ins_plug,ins_alt0,ContinuousLinearMap.comp_apply,K.out h,
    l,Pi.zero_apply,map_zero]
open Diverge
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
    {W : Geo.Space E X} {v : Area.Volume E X} {μ : Measure X}
    {γ : AmbientForm H (j+2)} (K : Parallel W.M)

lemma harmonic_lift0 (v : Area.Volume E X) {α : AmbientForm H 0} (s : ContDiff ℝ ∞ α)
    (t : Tangent W.M α) (c : Harm.Closed W.M α) :
    Harm.Harmonic W.M v.measure (lift K α) := by
  refine ⟨cd_lift K s,tan_lift K t,closed_lift K s c,balanced_of_tan _ ?_⟩
  intro β b g
  refine ortho K v s t (twist_zero0 K c) b g (β:=fun _ => 0) contDiff_const ?_ ?_
  · simp only [Pi.zero_apply,pair,map_zero,inner_zero_right,integral_zero]
  intro y h
  change plug _ (Ka.lower _ (alt H 1 (fderiv ℝ β y))) = _
  rw [lower_alt1 K h,map_sub,map_neg,add_zero]
  rfl
end

section
open Diverge
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
    {W : Geo.Space E X} {v : Area.Volume E X} {μ : Measure X}
    {γ : AmbientForm H (j+2)} (K : Parallel W.M)

def Canon (M : Geo.Projector X) (μ : Measure X) : {i : ℕ} → AmbientForm H i → Prop
  | 0,a => ContDiff ℝ ∞ a ∧ Tangent M a ∧ Harm.Closed M a
  | _+1,a => Harm.Harmonic M μ a

lemma Canon.cd (h : Canon M μ α) : ContDiff ℝ ∞ α := by
  cases j with
  | zero => exact h.1
  | succ j => exact (show Harm.Harmonic M μ α from h).smooth

lemma Canon.tan (h : Canon M μ α) : Tangent M α := by
  cases j with
  | zero => exact h.2.1
  | succ j => exact (show Harm.Harmonic M μ α from h).tangent

lemma Canon.cl (h : Canon M μ α) : Harm.Closed M α := by
  cases j with
  | zero => exact h.2.2
  | succ j => exact (show Harm.Harmonic M μ α from h).closed

lemma standard (M : Geo.Projector X) (μ : Measure X) :
    Canon M μ (fun _ => scalar H) := by
  refine ⟨contDiff_const,fun _ _ => plug_scalar _,?_⟩
  intro y m
  change plug (M.p y) (alt H 0 (fderiv ℝ (fun _ : H => scalar H) y)) = 0
  rw [(hasFDerivAt_const (𝕜:=ℝ) (scalar H) y).fderiv,map_zero,map_zero]

theorem omega_harmonic (v : Area.Volume E X) :
    Harm.Harmonic W.M v.measure (omega K) := by
  have h := standard W.M v.measure
  exact harmonic_lift0 K v h.cd h.tan h.cl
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

lemma detect_pos (p : v.measure.IsOpenPosMeasure) (h : Harmonic W.M v.measure η)
    (z : NoPeriods X η) : EqOn η 0 X := by
  obtain ⟨β,b,e⟩ := exact_tan h.smooth h.tangent z
  have q := h.orthogonal β b
  have l (y : X) : field W.M (extDeriv β) y.val = η y.val := e y.property
  simp_rw [l,real_inner_self_eq_norm_sq] at q
  exact vanishing W v p h.smooth q
end
end Route04.Kw
end

noncomputable section

namespace Route04.Kg
open Set Function Filter MeasureTheory Coeff OMA.S_wp_hodge_conjecture Sweep Ka Kx Kw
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
end

section
open Geo Cap PD Cp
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

lemma tangent (N : Projector (Geo.copy Y)) (t : ContDiff ℝ ∞ a) (w : Harm.Closed N a) :
    Kr.Tangential Y d (drag (embed n) a) := by
  have l : Harm.Closed N (drag (embed n).symm (drag (embed n) a)) := by
    rw [drag_comp (embed n).symm.contDiff (embed n).contDiff,show (embed n) ∘
      (embed n).symm = id from funext (embed n).apply_symm_apply,drag_id]
    exact w
  intro U g h y m
  exact pullback_closed N (cd_drag (embed n).contDiff t) l _ ⟨U,g,h,y,m,rfl⟩
end

section

def form (s : SmoothProj n d Y) (N : Projector (Geo.copy Y))
    (t : ContDiff ℝ ∞ a) (w : Harm.Closed N a) : Kr.ClosedForm Y j :=
  Kr.make s _ (cd_drag (embed n).contDiff t) (tangent N t w)

lemma realize (s : SmoothProj n d Y) (N : Projector (Geo.copy Y))
    (t : ContDiff ℝ ∞ a) (w : Harm.Closed N a) :
    ∃ f, Kills Y f ∧ Rep Y a f := by
  obtain ⟨A⟩ := (form s N t w).row_exists s
  exact ⟨A.line,A.kills,fun x _ h _ => (read_period _ _).trans (A.agrees x h).symm⟩
end

section
variable {A : AmbientForm (Geo.Mat n) p} {F : Rows (HSpace n) p}

lemma kills_smul (z : ℂ) (t : Kills Y f) : Kills Y (z • f) := by
  intro x h
  rw [LinearMap.smul_apply,t x h,smul_zero]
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

lemma omega_restrict (s : SmoothProj n d Y) (t : SmoothProj n r Z) (l : Y ⊆ Z)
    (N : Projector (Geo.copy Y)) (B : Projector (Geo.copy Z)) :
    EqOn (field N (Kw.omega (J t B))) (field N (Kw.omega (J s N))) (Geo.copy Y) := by
  intro x h
  have a := nested N B (image_mono l) h
  have e : ((J t B).J x).comp (N.p x) = (J s N).J x := by
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.comp_apply,J,J,cpx_apply,cpx_apply,a]
  have f : (N.p x).comp ((J s N).J x) = (J s N).J x :=
    ContinuousLinearMap.ext ((J s N).into h)
  rw [tan_omega (J s N) x h,field,Kw.omega,omegaForm,plug_raise _ _ (N.symm h),e,f,plug_scalar]
  rfl

lemma Rep.restrict (l : Z ⊆ Y) (h : Rep Y a f) : Rep Z a f :=
  fun x i t z => h _ (fun σ k y => l (i σ k y)) t z

lemma Rep.restriction {f : Rows (HSpace n) 2}
    (s : SmoothProj n d Y) (t : SmoothProj n r Z) (l : Y ⊆ Z)
    (N : Projector (Geo.copy Y)) (B : Projector (Geo.copy Z))
    (q : Rep Z (Kw.omega (J t B)) f) : Rep Y (Kw.omega (J s N)) f :=
  (q.restrict l).congr (omega_restrict s t l N B)
end

section
open Projection
variable {q : RatRows (HSpace n) 2}

section

lemma hyper_pos (h : Hp.Hyper q) : 0<n := by
  by_contra p
  apply h.2
  intro x i z
  exact h.1.fills (above_space (by omega) i z)

lemma hyper_kills (s : SmoothProj n d Y) (h : Hp.Hyper q) : Kills Y q :=
  Hp.mono_closed h.1 (fun _ m => representation s.1 m)

lemma ratio {f : Rows (HSpace n) 2} (h : Hp.Hyper q) (t : Kills (Projection.space n) f) :
    ∃ c : ℂ, Hc.Same (Projection.space n) f (c • Cap.cx q) := by
  obtain ⟨x,g⟩ := Hp.basis (d:=1) (hyper_pos h)
  have ne : Cap.cx q x ≠ 0 := by
    change (q x : ℂ) ≠ 0
    exact_mod_cast g.test h.1 h.2
  let c := f x / Cap.cx q x
  have e : f x = c * Cap.cx q x := (div_mul_cancel₀ _ ne).symm
  refine ⟨c,?_⟩
  intro y i l
  obtain ⟨z,b⟩ := g.spans y i l
  have a := t.fills b
  have d := h.1.cx.fills b
  rw [map_sub,map_smul,sub_eq_zero] at a d
  rw [a,LinearMap.smul_apply,d,e,smul_eq_mul,mul_smul_comm]

theorem hyper_omega (h : Hp.Hyper q) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ {d} {Y : Set (HSpace n)} (s : SmoothProj n d Y)
      (N : Projector (Geo.copy Y)), Rep Y (Kw.omega (J s N)) (c • Cap.cx q) := by
  let t := space_smooth n
  obtain ⟨W⟩ := Geo.space t
  obtain ⟨v⟩ := Geo.has_volume t
  let K := J t W.M
  obtain ⟨f,b,e⟩ := realize t W.M (cd_omega K) (closed_omega K)
  obtain ⟨c,u⟩ := ratio h b
  have a : Rep (Projection.space n) (Kw.omega K) (c • Cap.cx q) :=
    fun x i l z => (e _ i l z).trans (u _ i z)
  refine ⟨c,?_,fun s N => a.restriction s t (fun _ m => representation s.1 m) N W.M⟩
  intro z
  have m := a.copy_zero (fun _ _ _ _ => by rw [z,zero_smul,LinearMap.zero_apply])
  have l := detect_pos (v.positive W.atlas) (omega_harmonic K v) m
  have p : (Projection.space n).Nonempty := by
    have j := hyper_pos h
    cases n with
    | zero => omega
    | succ n => exact ⟨pole n,pole_mem n⟩
  obtain ⟨y,r⟩ := p
  exact omega_nonzero W K (copy_emb r) (hyper_pos h) (l (copy_emb r))
end
end
end
end Route04.Kg
end

noncomputable section

namespace Route04.Kj
open Set Function Filter MeasureTheory Coeff OMA.S_wp_hodge_conjecture Sweep Ka Kx Kw
open Wedge hiding Alt
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {M : Geo.Projector X} {x : H} {j k p q m : ℕ}
    {α β : AmbientForm H j} {η θ : AmbientForm H (j+1)}
open scoped ComplexConjugate
variable {n d : ℕ} {Y : Set (HSpace n)}
    {φ ψ : AmbientForm (HSpace n) j} {Z : Chain (2*k) (HSpace n)}

section

theorem shift {f : ℂ → ℂ} (h : f ∈ Dc.H j) (z : ℂ) :
    (fun t => f (z*t)) ∈ Dc.H j := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,b,rfl,rfl⟩ := hf
    convert (Dc.H _).smul_mem (Dc.freq a b z) (Dc.freq_mem a b) using 1
    funext t
    simp only [Pi.smul_apply,smul_eq_mul,Dc.freq,map_mul,mul_pow]
    ring
  | zero => exact (Dc.H j).zero_mem
  | add x y _ _ a b => exact (Dc.H j).add_mem a b
  | smul c f _ a => exact (Dc.H j).smul_mem c a

theorem spun_pieces (z : ℂ) (φ : AmbientForm (HSpace n) j) :
    ∑ a : Fin (j+1), Dc.mode a z • Dc.piece a φ = Dc.spun z φ := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [Finset.sum_apply,ContinuousAlternatingMap.sum_apply,Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,Dc.piece_apply]
  have h := Dc.spun_freq φ x v
  simp_rw [← (Dc.expand h).2 _ z]
  simpa only [mul_one] using (Dc.expand (shift h z)).1

lemma period_csmul (z : ℂ) (φ : AmbientForm (HSpace n) j) (a : Chain j (HSpace n)) :
    period (z • φ) a = z * period φ a := by
  unfold period Finsupp.sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  have b : simplexPeriod (z • φ) s = z * simplexPeriod φ s := by
    change (∫ t in _, z * sampleValue φ s t) = _
    exact integral_const_mul z (sampleValue φ s)
  rw [b]
  ring
end

section
open Prism Weighted Harm
open VerifiedStokes.SmoothReduction VerifiedStokes.W863SingularHomology
open Geo Cap PD Cp
variable {N : Projector (Geo.copy Y)}
    {W : Geo.Space (Geo.Param d) (Geo.copy Y)} {v : Area.Volume (Geo.Param d) (Geo.copy Y)}
    {a b : AmbientForm (Geo.Mat n) j} {ξ : AmbientForm (HSpace n) j}
    {f g : Rows (HSpace n) j} {c : Chain j (HSpace n)} {u : RatRows (HSpace n) j}

lemma unembed (a : AmbientForm (Geo.Mat n) j) :
    drag (embed n).symm (drag (embed n) a) = a := by
  rw [drag_comp (embed n).symm.contDiff (embed n).contDiff,show (embed n) ∘
    (embed n).symm = id from funext (embed n).apply_symm_apply,drag_id]
end

section

lemma spin_raise (K : Parallel M) (h : x ∈ X) (a : Alt H j) :
    plug (K.J x) (raising (K.J x) a) = raising (K.J x) (plug (K.J x) a) := by
  have w : ∀ u v, inner ℝ (K.J x u) v = inner ℝ u ((-K.J x) v) := by
    intro u v
    rw [K.skew h,ContinuousLinearMap.neg_apply,inner_neg_right]
  have g : ∀ u v, inner ℝ ((-K.J x) u) v = inner ℝ u (K.J x v) := by
    intro u v
    rw [ContinuousLinearMap.neg_apply,inner_neg_left,K.skew h,neg_neg]
  have e : ∀ v, (-K.J x) (K.J x v) = M.p x v := by
    intro v
    rw [ContinuousLinearMap.neg_apply,K.sq h,neg_neg]
  rw [raising_apply,map_sum,raising_apply]
  simp_rw [plug_create _ _ w,e]
  have l := Ka.move (-K.J x) (K.J x) g
    (fun u v => create u (create (M.p x v) (plug (K.J x) a)))
    (fun _ => create_linear _) (fun u => by
      constructor
      · intro v t; rw [map_add,(create_linear (plug (K.J x) a)).map_add,map_add]
      · intro r v; rw [map_smul,(create_linear (plug (K.J x) a)).map_smul,map_smul])
  simp only [K.into h] at l
  exact l
end
end Route04.Kj
end

noncomputable section

namespace Route04.Kl
open Set Function Filter MeasureTheory Coeff OMA.S_wp_hodge_conjecture Sweep Ka Kx Kw
open Wedge hiding Alt
open scoped Classical ContDiff BigOperators Topology InnerProductSpace ENNReal
variable {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {X : Set H} {M : Geo.Projector X} {x : H} {j k p q m : ℕ}
    {α β : AmbientForm H j} {η θ : AmbientForm H (j+1)}
open scoped ComplexConjugate
variable {n d : ℕ} {Y : Set (HSpace n)}
    {φ ψ : AmbientForm (HSpace n) j} {Z : Chain (2*k) (HSpace n)}
variable {r : ℕ}

section

lemma central (φ : AmbientForm (HSpace n) 2) :
    (2:ℂ) • Dc.piece (1 : Fin 3) φ = φ + Dc.spun Complex.I φ := by
  have m : (∑ a : Fin 3, Dc.mode a Complex.I • Dc.piece a φ) = Dc.spun Complex.I φ :=
    Kj.spun_pieces Complex.I φ
  have h : (∑ a : Fin 3, Dc.piece a φ) = φ := Dc.sum_pieces φ
  have a₀ : Dc.mode (j:=2) 0 Complex.I = -1 := by
    simp [Dc.mode,Dc.freq,Complex.I_sq]
  have a₁ : Dc.mode (j:=2) 1 Complex.I = 1 := by
    norm_num [Dc.mode,Dc.freq,Complex.I_mul_I]
  have a₂ : Dc.mode (j:=2) 2 Complex.I = -1 := by
    norm_num [Dc.mode,Dc.freq,Complex.I_sq]
  rw [Fin.sum_univ_three,a₀,a₁,a₂] at m
  rw [Fin.sum_univ_three] at h
  nth_rw 2 [← h]
  rw [← m]
  module
end

section
open Prism Weighted Harm
open VerifiedStokes.SmoothReduction VerifiedStokes.W863SingularHomology

section
open Geo Cap PD Cp
variable {N : Projector (Geo.copy Y)}
    {W : Geo.Space (Geo.Param d) (Geo.copy Y)} {v : Area.Volume (Geo.Param d) (Geo.copy Y)}
    {a b : AmbientForm (Geo.Mat n) j} {ξ : AmbientForm (HSpace n) j}
    {f g : Rows (HSpace n) j} {c : Chain j (HSpace n)} {u : RatRows (HSpace n) j}
open Kj

lemma omega_spin (K : Parallel M) (h : x ∈ X) :
    K.spin (Kw.omega K) x = Kw.omega K x := by
  change plug (K.J x) (raising (K.J x) (scalar H)) = _
  rw [spin_raise K h,plug_scalar]
  rfl

theorem omega_pure (s : SmoothProj n d Y) (N : Geo.Projector (Geo.copy Y)) :
    ∃ α : Hb.Form Y d 2 1 1, Kg.Rep Y (Kw.omega (Kg.J s N)) (Hc.value s α) := by
  let K := Kg.J s N
  let eta := Kw.omega K
  let f := drag (embed n) eta
  have t := cd_drag (embed n).contDiff (cd_omega K)
  have c := pullback_closed (d:=d) N t (by rw [unembed]; exact closed_omega K)
  have w : Harm.Closed N (K.spin eta) := by
    apply Harm.Closed.congr (cd_omega K) (K.cd_spin (cd_omega K)) (closed_omega K)
    intro x h
    rw [field,field,omega_spin K h]
  have r := to_tangent s N t (by rw [unembed]; exact w)
  let α : Hb.Form Y d 2 1 1 :=
    ⟨Dc.piece (j:=2) 1 f,Dc.pure_piece t c r 1⟩
  refine ⟨α,?_⟩
  intro y i l z
  have q := spin_transport s N f
  unfold f at q
  rw [unembed] at q
  have e : period f y = period (Dc.spun Complex.I f) y := by
    rw [← read_period,← read_period]
    have j := Kg.read_tan N q (act_in (f:=Kg.pack n) (fun _ m => copy_emb m) i)
      (smooth_act (f:=Kg.pack n) (embed n).contDiff l)
    rw [← Kg.read_embed _ l,← Kg.read_embed _ l,
      drag_comp (embed n).contDiff (embed n).symm.contDiff,
      show (embed n).symm ∘ (embed n) = id from funext (embed n).symm_apply_apply,drag_id] at j
    refine Eq.trans ?_ j
    unfold f
    rw [Kg.read_embed _ l,Kg.read_embed _ l]
    apply Kg.read_tan N _ (act_in (f:=Kg.pack n) (fun _ m => copy_emb m) i)
      (smooth_act (f:=Kg.pack n) (embed n).contDiff l)
    intro x h
    change field N eta x = field N (K.spin eta) x
    rw [field,field,omega_spin K h]
  have a := period_mix (contDiff_infty.mp t 1) (contDiff_infty.mp (Dc.cd_spun Complex.I t) 1)
    1 y
  rw [one_smul,one_smul,← central,period_csmul] at a
  rw [read_period,Hc.value_smooth s α l]
  change period f y = period (Dc.piece (j:=2) 1 f) y
  change (2:ℂ) * period (Dc.piece (j:=2) 1 f) y =
    period f y + period (Dc.spun Complex.I f) y at a
  rw [← e] at a
  linear_combination -a/2
end
end
end Route04.Kl
end

noncomputable section
open OMA.S_wp_hodge_conjecture Set
namespace Route04.PureCap
open Cap
variable {n d l : ℕ} {X : Set (HSpace n)} {q : RatRows (HSpace n) 2}
  {x : Chain (2*l+2) (HSpace n)}

/-- A closed two-row on all of projective space reads either zero on
cycles or, up to a nonzero scalar, like a closed (1,1) form. -/
lemma projective_row (s : SmoothProj n d X) (h : Kills (Projection.space n) q) :
    Hc.Same X (Cap.cx q) 0 ∨
    ∃ (z : ℂ) (_ : z ≠ 0) (β : Hb.Form X d 2 1 1),
      Hc.Same X (Hc.value s β) (z • Cap.cx q) := by
  by_cases a : Cp.Null (Projection.space n) q
  · left
    have b := Hp.mono_null a (show X ⊆ Projection.space n from
      fun _ m => Projection.representation s.1 m)
    intro c i v
    rw [Cap.cx,LinearMap.comp_apply,b c i v,map_zero,LinearMap.zero_apply]
  right
  have t : Hp.Hyper q := ⟨h,a⟩
  obtain ⟨W⟩ := Geo.space s
  obtain ⟨β,w⟩ := Kl.omega_pure s W.M
  obtain ⟨z,hz,u⟩ := Kg.hyper_omega t
  refine ⟨z,hz,β,Hc.same_of_smooth s (Hc.value_kills _ _) (Kg.kills_smul z
    (Kg.hyper_kills s t).cx) ?_⟩
  exact fun c i r v => (w c i r v).symm.trans (u s W.M c i r v)

/-- The back face starts at vertex two. Its common vertex with the
front two-face is counted in both faces of the ordered cup. -/
lemma preserve (s : SmoothProj n d X) (h : Kills (Projection.space n) q)
    (g : Good X d (l+1) x) :
    Good X d l (clip (j:=2*l) rfl (row q) x) := by
  obtain ⟨i,r,v,p⟩ := g
  have b : Kills X q := Hp.mono_closed h (fun _ m => Projection.representation s.1 m)
  have m := clip_smooth (j:=2*l) rfl (row q) r
  refine ⟨clip_inside rfl _ i,m,clip_cycle rfl b.cocy i v,?_⟩
  intro η t
  obtain ⟨a,c,e,w,y⟩ := off_iff.mp t
  let α : Hb.Form X d (2*l) a c := ⟨η,y⟩
  change period α.val _ = 0
  rw [← Hc.value_smooth s α m,← Cap.pairing_rat]
  rcases projective_row s h with f|⟨z,hz,β,f⟩
  · rw [Hc.congr_left rfl i v f (Hc.value_kills s α),map_zero,LinearMap.zero_apply]
  let E : 2*l+2=2+2*l := Nat.add_comm _ _
  have off : OffDiagonalTest X d (l+1) (Kr.join E β.val α.val) :=
    off_iff.mpr ⟨1+a,1+c,by omega,by omega,Hb.pure_join E β.pure α.pure⟩
  have vanish : period (Kr.join E (β.closed s).val (α.closed s).val) x = 0 := p _ off
  rw [Kr.period_cup (β.line s) (α.line s) E i r v,
    ← Hc.complex_cup (j:=2*l) (p:=2) (show 2*l+2=2*l+2 from rfl) x] at vanish
  change Cap.pairing rfl x (Hc.value s β) (Hc.value s α) = 0 at vanish
  rw [Hc.congr_left rfl i v f (Hc.value_kills s α),map_smul,LinearMap.smul_apply] at vanish
  exact (smul_eq_zero.mp vanish).resolve_left hz

end Route04.PureCap

open Route04

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2.H3 := by
  intro n d X s
  dsimp only
  intro l q h x g
  have t := PureCap.preserve (l:=l) (q:=q) s h g
  refine ⟨t,fun c hc => mem_smoothHodge.mp ?_⟩
  exact (smoothHodge X d l).sub_mem (mem_smoothHodge.mpr hc) (mem_smoothHodge.mpr t)

end
