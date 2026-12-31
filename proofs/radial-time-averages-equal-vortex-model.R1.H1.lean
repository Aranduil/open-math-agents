import OMAReductions.R_radial_time_averages_equal_vortex_model_R1
import Mathlib

/-!
# Existence of the time-averaged empirical measure in the equal-vortex model

What is proved: for every N ≥ 4 and almost every collision-free initial configuration of N equal
point vortices in the plane, along every flow from it there is a probability measure μ such that
the averages (1/T) ∫₀ᵀ (1/N) ∑ᵢ φ(xᵢ(t)) dt tend to ∫ φ dμ for every bounded continuous φ. This is
the case H1 of the reduction.

Scope: the rotational invariance of μ about the centre of vorticity (H2) is not proved here, so
the conjecture of E. Caglioti and M. Cecchini is not settled.

Credit: the conjecture is stated in E. Caglioti and M. Cecchini, Stroboscopic Ergodic Averages and
Radial Symmetry in the Vortex Model (2026), where it is proved for N = 3 and
where Birkhoff's theorem is quoted for a related discrete average. Existence almost everywhere is
a standard consequence of classical tools, which are proved or used below: conservation of the moment of inertia and of the energy, Liouville's theorem on
volume preservation, and the pointwise ergodic theorem of G. D. Birkhoff (1931).
No priority is claimed.

Outline:
* The pointwise ergodic theorem is proved for bounded functions on a finite measure space by the
  maximal inequality.
* The time-one map of a bounded Lipschitz differentiable field with traceless derivative does not
  increase Lebesgue measure: it is the limit of Euler steps, whose Jacobians are close to one.
* The interaction 1/r² is replaced by a function that agrees with it for r² ≥ e and is linear in
  r² below. The regularized field satisfies these conditions and conserves the moment of inertia,
  so bounded continuous observables have time averages almost everywhere.
* Along a flow of the original system the energy and the moment of inertia are conserved, so the
  mutual distances have a positive lower bound and the flow solves a regularized system.
* A countable dense family of observables gives convergence for all continuous observables, and the
  Riesz-Markov-Kakutani theorem gives the measure.
-/

open MeasureTheory Filter Topology Set
open OMA.S_radial_time_averages_equal_vortex_model
namespace VortexAvg

section BirkPart
/-- Partial sums along an orbit. -/
def bsum {α : Type*} (T : α → α) (f : α → ℝ) (n : ℕ) (x : α) : ℝ :=
  ∑ k ∈ Finset.range n, f (T^[k] x)

/-- Running maximum of the partial sums, starting from zero. -/
def bmax {α : Type*} (T : α → α) (f : α → ℝ) : ℕ → α → ℝ
  | 0, _ => 0
  | n + 1, x => max 0 (f x + bmax T f n (T x))

section
variable {α : Type*} {T : α → α} {f : α → ℝ}

lemma bsum_succ (n : ℕ) (x : α) : bsum T f (n + 1) x = f x + bsum T f n (T x) := by
  unfold bsum
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ, Function.comp, Function.iterate_zero, id]
  ring

lemma bmax_nonneg (n : ℕ) (x : α) : 0 ≤ bmax T f n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

lemma bmax_mono_succ (n : ℕ) : ∀ x : α, bmax T f n x ≤ bmax T f (n + 1) x := by
  induction n with
  | zero => intro x; exact le_max_left _ _
  | succ n ih =>
    intro x
    exact max_le_max le_rfl (by linarith [ih (T x)])

lemma bsum_le_bmax (n : ℕ) : ∀ x : α, bsum T f n x ≤ bmax T f n x := by
  induction n with
  | zero => intro x; simp [bsum, bmax]
  | succ n ih =>
    intro x
    rw [bsum_succ]
    exact le_trans (by linarith [ih (T x)]) (le_max_right _ _)

lemma bmax_le (C : ℝ) (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) (n : ℕ) :
    ∀ x : α, bmax T f n x ≤ n * C := by
  induction n with
  | zero => intro x; simp [bmax]
  | succ n ih =>
    intro x
    have h1 := ih (T x)
    have h2 := (abs_le.1 (hf x)).2
    push_cast
    exact max_le (by positivity) (by linarith)
end

section
variable {α : Type*} [MeasurableSpace α] {T : α → α} {f : α → ℝ}

lemma bsum_meas (hT : Measurable T) (hf : Measurable f) (n : ℕ) : Measurable (bsum T f n) := by
  unfold bsum
  exact Finset.measurable_sum _ fun k _ => hf.comp (hT.iterate k)

lemma bmax_meas (hT : Measurable T) (hf : Measurable f) (n : ℕ) : Measurable (bmax T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hf.add (ih.comp hT))

/-- Maximal inequality at a finite level. -/
lemma max_ineq {μ : Measure α} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) (n : ℕ) :
    0 ≤ ∫ x in {x | 0 < bmax T f n x}, f x ∂μ := by
  have hm := bmax_meas hT.measurable hf n
  have hint : ∀ g : α → ℝ, Measurable g → (∃ K, ∀ x, |g x| ≤ K) → Integrable g μ := by
    rintro g hg ⟨K, hK⟩
    exact Integrable.of_bound hg.aestronglyMeasurable K (Eventually.of_forall hK)
  have i1 : Integrable (bmax T f n) μ := hint _ hm ⟨n * C, fun x => by
    rw [abs_of_nonneg (bmax_nonneg n x)]; exact bmax_le C hC hb n x⟩
  have i2 : Integrable (fun x => bmax T f n (T x)) μ := hint _ (hm.comp hT.measurable)
    ⟨n * C, fun x => by rw [abs_of_nonneg (bmax_nonneg n _)]; exact bmax_le C hC hb n _⟩
  have i3 : Integrable f μ := hint _ hf ⟨C, hb⟩
  have hs : MeasurableSet {x | 0 < bmax T f n x} := measurableSet_lt measurable_const hm
  have e1 : ∫ x in {x | 0 < bmax T f n x}, bmax T f n x ∂μ = ∫ x, bmax T f n x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact le_antisymm (not_lt.1 hx) (bmax_nonneg n x)
  have e2 : ∫ x, bmax T f n (T x) ∂μ = ∫ x, bmax T f n x ∂μ := by
    have := integral_map (μ := μ) hT.measurable.aemeasurable
      (f := bmax T f n) hm.aestronglyMeasurable
    rw [hT.map_eq] at this
    exact this.symm
  have e3 : ∫ x in {x | 0 < bmax T f n x}, bmax T f n (T x) ∂μ ≤ ∫ x, bmax T f n (T x) ∂μ :=
    setIntegral_le_integral i2 (Eventually.of_forall fun x => bmax_nonneg n _)
  have e4 : ∫ x in {x | 0 < bmax T f n x}, (bmax T f n x - bmax T f n (T x)) ∂μ
      ≤ ∫ x in {x | 0 < bmax T f n x}, f x ∂μ := by
    apply setIntegral_mono_on (i1.sub i2).integrableOn i3.integrableOn hs
    intro x hx
    have h := bmax_mono_succ (T := T) (f := f) n x
    have hx' : 0 < bmax T f n x := hx
    have h2 : bmax T f (n + 1) x = max 0 (f x + bmax T f n (T x)) := rfl
    change bmax T f n x - bmax T f n (T x) ≤ f x
    rcases max_cases (0 : ℝ) (f x + bmax T f n (T x)) with h3 | h3 <;> linarith [h3.1]
  rw [integral_sub i1.integrableOn i2.integrableOn, e1] at e4
  linarith

/-- Maximal inequality on a space where almost every orbit has a positive partial sum. -/
lemma max_ineq_all {μ : Measure α} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C)
    (hpos : ∀ᵐ x ∂μ, ∃ n, 0 < bsum T f n x) : 0 ≤ ∫ x, f x ∂μ := by
  have i3 : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hb)
  have hmono : Monotone fun n => {x | 0 < bmax T f n x} :=
    monotone_nat_of_le_succ fun n x hx => lt_of_lt_of_le hx (bmax_mono_succ n x)
  have ht := tendsto_setIntegral_of_monotone (μ := μ) (f := f)
    (fun n => measurableSet_lt measurable_const (bmax_meas hT.measurable hf n)) hmono
    i3.integrableOn
  have hu : ∫ x in ⋃ n, {x | 0 < bmax T f n x}, f x ∂μ = ∫ x, f x ∂μ := by
    rw [setIntegral_congr_set (t := univ), setIntegral_univ]
    filter_upwards [hpos] with x hx
    obtain ⟨n, hn⟩ := hx
    have : x ∈ ⋃ n, {x | 0 < bmax T f n x} :=
      mem_iUnion.2 ⟨n, lt_of_lt_of_le hn (bsum_le_bmax n x)⟩
    exact propext ⟨fun _ => trivial, fun _ => this⟩
  rw [hu] at ht
  exact ge_of_tendsto' ht fun n => max_ineq hT hf hC hb n

/-- Orbit averages. -/
noncomputable def bavg {α : Type*} (T : α → α) (f : α → ℝ) (n : ℕ) (x : α) : ℝ :=
  (n : ℝ)⁻¹ * bsum T f n x

lemma bavg_shift {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x : α) :
    Tendsto (fun n => bavg T f n (T x) - bavg T f n x) atTop (𝓝 0) := by
  have h : ∀ n, |bavg T f n (T x) - bavg T f n x| ≤ (n : ℝ)⁻¹ * (2 * C) := by
    intro n
    have h1 := bsum_succ (T := T) (f := f) n x
    have h2 : bsum T f (n + 1) x = bsum T f n x + f (T^[n] x) := Finset.sum_range_succ _ _
    unfold bavg
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h3 := abs_le.1 (hb x)
    have h4 := abs_le.1 (hb (T^[n] x))
    rw [abs_le]
    constructor <;> linarith
  apply squeeze_zero_norm h
  simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * C)

/-- The oscillation set. -/
def osc (T : α → α) (f : α → ℝ) (a b : ℝ) : Set α :=
  {x | (∃ q : ℚ, (q : ℝ) < a ∧ ∃ᶠ n in atTop, bavg T f n x < q) ∧
    ∃ q : ℚ, b < (q : ℝ) ∧ ∃ᶠ n in atTop, (q : ℝ) < bavg T f n x}

lemma osc_meas (hT : Measurable T) (hf : Measurable f) (a b : ℝ) :
    MeasurableSet (osc T f a b) := by
  have hm : ∀ n, Measurable (bavg T f n) := fun n => (bsum_meas hT hf n).const_mul _
  have h1 : osc T f a b = (⋃ q : ℚ, {x | (q : ℝ) < a ∧ ∃ᶠ n in atTop, bavg T f n x < q}) ∩
      ⋃ q : ℚ, {x | b < (q : ℝ) ∧ ∃ᶠ n in atTop, (q : ℝ) < bavg T f n x} := by
    ext x; simp [osc]
  rw [h1]
  refine (MeasurableSet.iUnion fun q => ?_).inter (MeasurableSet.iUnion fun q => ?_)
  · have h2 : {x | ∃ᶠ n in atTop, bavg T f n x < (q : ℝ)} =
        ⋂ m : ℕ, ⋃ n : ℕ, ⋃ _ : n ≥ m, {x | bavg T f n x < (q : ℝ)} := by
      ext x; simp [frequently_atTop]
    refine (MeasurableSet.const _).inter (s₂ := {x | ∃ᶠ n in atTop, bavg T f n x < (q : ℝ)}) ?_
    rw [h2]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      measurableSet_lt (hm n) measurable_const
  · have h2 : {x | ∃ᶠ n in atTop, (q : ℝ) < bavg T f n x} =
        ⋂ m : ℕ, ⋃ n : ℕ, ⋃ _ : n ≥ m, {x | (q : ℝ) < bavg T f n x} := by
      ext x; simp [frequently_atTop]
    refine (MeasurableSet.const _).inter (s₂ := {x | ∃ᶠ n in atTop, (q : ℝ) < bavg T f n x}) ?_
    rw [h2]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (hm n)

lemma osc_aux {u v : ℕ → ℝ} (h : Tendsto (fun n => u n - v n) atTop (𝓝 0)) {a b : ℝ}
    (hv : (∃ q : ℚ, (q : ℝ) < a ∧ ∃ᶠ n in atTop, v n < q) ∧
      ∃ q : ℚ, b < (q : ℝ) ∧ ∃ᶠ n in atTop, (q : ℝ) < v n) :
    (∃ q : ℚ, (q : ℝ) < a ∧ ∃ᶠ n in atTop, u n < q) ∧
      ∃ q : ℚ, b < (q : ℝ) ∧ ∃ᶠ n in atTop, (q : ℝ) < u n := by
  obtain ⟨⟨q, hq, h1⟩, r, hr, h2⟩ := hv
  constructor
  · obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hq
    refine ⟨q', hq2, (h1.and_eventually (h.eventually_lt_const (sub_pos.2 hq1))).mono ?_⟩
    rintro n ⟨h3, h4⟩; linarith
  · obtain ⟨r', hr1, hr2⟩ := exists_rat_btwn hr
    refine ⟨r', hr1, (h2.and_eventually
      (h.eventually_const_lt (neg_lt_zero.2 (sub_pos.2 hr2)))).mono ?_⟩
    rintro n ⟨h3, h4⟩; linarith

lemma osc_inv {C : ℝ} (hb : ∀ x, |f x| ≤ C) (a b : ℝ) : T ⁻¹' osc T f a b = osc T f a b := by
  ext x
  constructor
  · intro h
    refine osc_aux (v := fun n => bavg T f n (T x)) ?_ h
    simpa using (bavg_shift (T := T) hb x).neg
  · intro h
    exact osc_aux (v := fun n => bavg T f n x) (bavg_shift (T := T) hb x) h

lemma bsum_affine (c d : ℝ) (n : ℕ) (x : α) :
    bsum T (fun y => c * f y + d) n x = c * bsum T f n x + n * d := by
  simp [bsum, Finset.sum_add_distrib, Finset.mul_sum]

lemma osc_null {μ : Measure α} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) {a b : ℝ} (hab : a < b) :
    μ (osc T f a b) = 0 := by
  have hE := osc_meas hT.measurable hf a b
  have hR : MeasurePreserving T (μ.restrict (osc T f a b)) (μ.restrict (osc T f a b)) := by
    have := hT.restrict_preimage hE
    rwa [osc_inv hb] at this
  have hi : Integrable f (μ.restrict (osc T f a b)) :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hb)
  have key : ∀ c d : ℝ, (∀ x ∈ osc T f a b, ∃ n, 0 < bsum T (fun y => c * f y + d) n x) →
      0 ≤ c * (∫ x in osc T f a b, f x ∂μ) + μ.real (osc T f a b) * d := by
    intro c d h
    have := max_ineq_all hR ((hf.const_mul c).add_const d) (C := |c| * |C| + |d|) (by positivity)
      (fun x => (abs_add_le _ _).trans (by
        rw [abs_mul]
        have := (hb x).trans (le_abs_self C)
        gcongr)) ((ae_restrict_iff' hE).2 (Eventually.of_forall h))
    rwa [integral_add (hi.const_mul c) (integrable_const d), integral_const_mul,
      integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at this
  have h1 := key 1 (-b) (by
    rintro x ⟨-, q, hq, h⟩
    obtain ⟨n, hn, h⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
    refine ⟨n, ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast h
    rw [bsum_affine]
    have : b < (n : ℝ)⁻¹ * bsum T f n x := hq.trans hn
    rw [inv_mul_eq_div, lt_div_iff₀ hn'] at this
    linarith)
  have h2 := key (-1) a (by
    rintro x ⟨⟨q, hq, h⟩, -⟩
    obtain ⟨n, hn, h⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
    refine ⟨n, ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast h
    rw [bsum_affine]
    have : (n : ℝ)⁻¹ * bsum T f n x < a := lt_trans hn hq
    rw [inv_mul_eq_div, div_lt_iff₀ hn'] at this
    linarith)
  have h3 : 0 ≤ μ.real (osc T f a b) := measureReal_nonneg
  have h4 : μ.real (osc T f a b) = 0 := by nlinarith
  exact (measureReal_eq_zero_iff).1 h4

/-- Pointwise ergodic theorem of Birkhoff for bounded functions on a finite measure space. -/
theorem birkhoff {μ : Measure α} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂μ, ∃ l, Tendsto (fun n => bavg T f n x) atTop (𝓝 l) := by
  have h : ∀ᵐ x ∂μ, ∀ p : ℚ × ℚ, p.1 < p.2 → x ∉ osc T f p.1 p.2 := by
    rw [ae_all_iff]
    intro p
    by_cases hp : p.1 < p.2
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (osc_null hT hf hb (a := (p.1 : ℝ)) (b := p.2) (by exact_mod_cast hp))] with x hx _
      exact hx
    · exact Eventually.of_forall fun x h => absurd h hp
  filter_upwards [h] with x hx
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb x)
  have hbd : ∀ n, |bavg T f n x| ≤ C := by
    intro n
    unfold bavg bsum
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
    have h1 : |∑ k ∈ Finset.range n, f (T^[k] x)| ≤ n * C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => hb _).trans ?_
      simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hC
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [inv_mul_eq_div, div_le_iff₀ hn']
      linarith
  refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_
    (isBoundedUnder_of ⟨C, fun n => (abs_le.1 (hbd n)).2⟩)
    (isBoundedUnder_of ⟨-C, fun n => (abs_le.1 (hbd n)).1⟩)
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨h1, h2⟩
  obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn hab
  obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn ha2
  exact hx (a', b') (by exact_mod_cast hb1) ⟨⟨a, ha1, h1⟩, b, hb2, h2⟩
end
end BirkPart

section LiouPart
section det
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma det_diff : DifferentiableAt ℝ (fun A : E →L[ℝ] E => (1 + A).det) 0 := by
  classical
  let b := Module.finBasis ℝ E
  have h : (fun A : E →L[ℝ] E => (1 + A).det) = fun A : E →L[ℝ] E =>
      Matrix.det (1 + LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)) := by
    funext A
    have h1 : (1 + A).det = LinearMap.det ((1 + A : E →L[ℝ] E) : E →ₗ[ℝ] E) := rfl
    rw [h1, ← LinearMap.det_toMatrix b]
    congr 1
    have h2 : ((1 + A : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id + (A : E →ₗ[ℝ] E) := rfl
    rw [h2, map_add, LinearMap.toMatrix_id]
  rw [h]
  have hent : ∀ i j, ContDiff ℝ 1
      (fun A : E →L[ℝ] E => LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) i j) := by
    intro i j
    let l : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
      { toFun := fun A => LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) i j
        map_add' := fun A B => by simp
        map_smul' := fun c A => by simp }
    exact (LinearMap.toContinuousLinearMap l).contDiff
  simp only [Matrix.det_apply, Matrix.add_apply]
  apply Differentiable.differentiableAt
  apply Differentiable.fun_sum
  intro s _
  apply Differentiable.const_smul
  exact (contDiff_prod fun i _ => contDiff_const.add (hent _ _)).differentiable one_ne_zero

lemma det_line (A : E →L[ℝ] E) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)) 0 := by
  classical
  let b := Module.finBasis ℝ E
  have h : (fun t : ℝ => (1 + t • A).det) = fun t =>
      1 + Matrix.trace (LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)) * t +
        (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
          (LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)).map Polynomial.C)).divX.divX.eval t * t ^ 2 := by
    funext t
    rw [← Matrix.det_one_add_smul]
    have h1 : (1 + t • A).det = LinearMap.det ((1 + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) := rfl
    rw [h1, ← LinearMap.det_toMatrix b]
    congr 1
    have h2 : ((1 + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.id + t • (A : E →ₗ[ℝ] E) := rfl
    rw [h2, map_add, LinearMap.toMatrix_id, map_smul]
  rw [h, LinearMap.trace_eq_matrix_trace ℝ b]
  generalize (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
          (LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)).map Polynomial.C)).divX.divX = p
  generalize Matrix.trace (LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)) = c
  have h3 := (((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1).add
    ((p.hasDerivAt 0).mul ((hasDerivAt_id (0 : ℝ)).pow 2))
  exact h3.congr_deriv (by simp)

/-- For small traceless A, the absolute value of det (1 + A) is at least 1 - δ‖A‖. -/
lemma det_lower {δ : ℝ} (hδ : 0 < δ) : ∃ r > 0, ∀ A : E →L[ℝ] E, ‖A‖ < r →
    LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) = 0 → 1 - δ * ‖A‖ ≤ |(1 + A).det| := by
  have hD := (det_diff (E := E)).hasFDerivAt
  set D := fderiv ℝ (fun A : E →L[ℝ] E => (1 + A).det) 0
  have hDA : ∀ A : E →L[ℝ] E, D A = LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) := by
    intro A
    have h1 : HasDerivAt (fun t : ℝ => t • A) A 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const A
    have h2 : HasFDerivAt (fun A : E →L[ℝ] E => (1 + A).det) D ((0 : ℝ) • A) := by
      rw [zero_smul]; exact hD
    have h3 : HasDerivAt ((fun A : E →L[ℝ] E => (1 + A).det) ∘ fun t : ℝ => t • A) (D A) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun A : E →L[ℝ] E => (1 + A).det) (0 : ℝ) h2 h1
    exact h3.unique (det_line A)
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hD).def hδ
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 ho
  refine ⟨r, hr, fun A hA ht => ?_⟩
  have h1 := h (y := A) (by simpa using hA)
  have h0 : (1 + (0 : E →L[ℝ] E)).det = 1 := by
    rw [add_zero]
    exact LinearMap.det_id
  rw [hDA, ht, zero_add, h0, sub_zero, Real.norm_eq_abs] at h1
  have h2 := (abs_le.1 h1).1
  have h3 := le_abs_self (1 + A).det
  linarith
end det

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- One explicit Euler step. -/
noncomputable def eul (V : E → E) (h : ℝ) (x : E) : E := x + h • V x

lemma eul_step (μ : Measure E) [μ.IsAddHaarMeasure] {V : E → E} {V' : E → E →L[ℝ] E}
    {M : NNReal} (hV : ∀ x, HasFDerivAt V (V' x) x) (hL : LipschitzWith M V)
    {h c : ℝ} (hh : 0 ≤ h) (hhM : h * M < 1) (hc : ∀ x, c ≤ |(1 + h • V' x).det|)
    (S : Set E) (hS : MeasurableSet S) :
    ENNReal.ofReal c * μ (eul V h ⁻¹' S) ≤ μ S := by
  have hd : ∀ x ∈ (univ : Set E), HasFDerivWithinAt (eul V h) (1 + h • V' x) univ x := by
    intro x _
    exact ((hasFDerivAt_id x).add ((hV x).const_smul h)).hasFDerivWithinAt
  have hinj : InjOn (eul V h) univ := by
    intro x _ y _ hxy
    have h1 : x - y = h • (V y - V x) := by
      have : x + h • V x = y + h • V y := hxy
      rw [smul_sub, sub_eq_sub_iff_add_eq_add, this, add_comm]
    have h2 : ‖x - y‖ ≤ h * (M * ‖x - y‖) := by
      calc ‖x - y‖ = h * ‖V y - V x‖ := by rw [h1, norm_smul, Real.norm_of_nonneg hh]
        _ ≤ h * (M * ‖x - y‖) := by
          have := hL.dist_le_mul y x
          rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y x] at this
          gcongr
    have h3 : ‖x - y‖ = 0 := by
      have := norm_nonneg (x - y)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  have hcont : Continuous (eul V h) := continuous_id.add (hL.continuous.const_smul h)
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ MeasurableSet.univ hd hinj
    (S.indicator 1)
  have hpre : MeasurableSet (eul V h ⁻¹' S) := hcont.measurable hS
  calc ENNReal.ofReal c * μ (eul V h ⁻¹' S)
      = ∫⁻ x, ENNReal.ofReal c * (eul V h ⁻¹' S).indicator 1 x ∂μ := by
        rw [lintegral_const_mul _ (measurable_one.indicator hpre), lintegral_indicator_one hpre]
    _ ≤ ∫⁻ x in univ, ENNReal.ofReal |(1 + h • V' x).det| * S.indicator 1 (eul V h x) ∂μ := by
        rw [setLIntegral_univ]
        apply lintegral_mono
        intro x
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hc x)) le_rfl
    _ = ∫⁻ x in eul V h '' univ, S.indicator 1 x ∂μ := key.symm
    _ ≤ ∫⁻ x, S.indicator 1 x ∂μ := setLIntegral_le_lintegral _ _
    _ = μ S := lintegral_indicator_one hS

lemma eul_iter (μ : Measure E) [μ.IsAddHaarMeasure] {V : E → E} {V' : E → E →L[ℝ] E}
    {M : NNReal} (hV : ∀ x, HasFDerivAt V (V' x) x) (hL : LipschitzWith M V)
    {h c : ℝ} (hh : 0 ≤ h) (hhM : h * M < 1) (hc0 : 0 ≤ c)
    (hc : ∀ x, c ≤ |(1 + h • V' x).det|)
    (S : Set E) (hS : MeasurableSet S) (n : ℕ) :
    ENNReal.ofReal (c ^ n) * μ ((eul V h)^[n] ⁻¹' S) ≤ μ S := by
  have hcont : Continuous (eul V h) := continuous_id.add (hL.continuous.const_smul h)
  induction n with
  | zero => simp
  | succ n ih =>
    refine le_trans ?_ ih
    rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hc0 n), mul_assoc]
    apply mul_le_mul' le_rfl
    rw [Function.iterate_succ, preimage_comp]
    exact eul_step μ hV hL hh hhM hc _ ((hcont.iterate n).measurable hS)

/-- The Euler scheme converges to the solution at time one. -/
lemma eul_conv {V : E → E} {M : NNReal} (hL : LipschitzWith M V) {B : ℝ}
    (hB : ∀ x, ‖V x‖ ≤ B) {γ : ℝ → E}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (V (γ t)) (Icc 0 1) t) :
    Tendsto (fun n : ℕ => (eul V (n : ℝ)⁻¹)^[n] (γ 0)) atTop (𝓝 (γ 1)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ s - γ t‖ ≤ B * ‖s - t‖ := by
    intro s hs t ht
    exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hγ
      (fun x _ => hB _) ht hs
  have hstep : ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t + h ≤ 1 →
      ‖γ (t + h) - eul V h (γ t)‖ ≤ M * B * h ^ 2 := by
    intro t h ht hh hth
    have hsub : Icc t (t + h) ⊆ Icc 0 1 := Icc_subset_Icc ht hth
    have h1 : ∀ s ∈ Icc t (t + h), HasDerivWithinAt (fun s => γ s - s • V (γ t))
        (V (γ s) - V (γ t)) (Icc t (t + h)) s := by
      intro s hs
      have h2 := ((hasDerivAt_id s).smul_const (V (γ t))).hasDerivWithinAt (s := Icc t (t + h))
      rw [one_smul] at h2
      exact ((hγ s (hsub hs)).mono hsub).sub h2
    have h3 := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M * (B * h))
      h1 (fun s hs => by
        have h4 := hL.dist_le_mul (γ s) (γ t)
        rw [dist_eq_norm, dist_eq_norm] at h4
        refine h4.trans ?_
        gcongr
        refine (hlip s (hsub hs) t ⟨ht, by linarith⟩).trans ?_
        gcongr
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.2]) (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    have h5 : γ (t + h) - (t + h) • V (γ t) - (γ t - t • V (γ t)) =
        γ (t + h) - eul V h (γ t) := by
      unfold eul; rw [add_smul]; abel
    rw [h5] at h3
    refine h3.trans (le_of_eq ?_)
    rw [add_sub_cancel_left, Real.norm_of_nonneg hh]; ring
  have herr : ∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ n →
      ‖γ (k * (n : ℝ)⁻¹) - (eul V (n : ℝ)⁻¹)^[k] (γ 0)‖ ≤
        (1 + (n : ℝ)⁻¹ * M) ^ k * (k * (M * B * ((n : ℝ)⁻¹) ^ 2)) := by
    intro n hn k
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set h := (n : ℝ)⁻¹ with hdef
    have hh : 0 ≤ h := by positivity
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have hkn : (k : ℝ) * h + h ≤ 1 := by
        have : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
        push_cast at this
        rw [hdef, ← add_one_mul, ← div_eq_mul_inv, div_le_one hn']
        exact this
      have h1 := hstep (k * h) h (by positivity) hh hkn
      rw [Function.iterate_succ_apply']
      set y := (eul V h)^[k] (γ 0)
      have h2 : ‖eul V h (γ (k * h)) - eul V h y‖ ≤ (1 + h * M) * ‖γ (k * h) - y‖ := by
        have : eul V h (γ (k * h)) - eul V h y =
            (γ (k * h) - y) + h • (V (γ (k * h)) - V y) := by
          unfold eul; rw [smul_sub]; abel
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hh]
        have h4 := hL.dist_le_mul (γ (k * h)) y
        rw [dist_eq_norm, dist_eq_norm] at h4
        nlinarith [mul_le_mul_of_nonneg_left h4 hh]
      have h3 : ((k + 1 : ℕ) : ℝ) * h = k * h + h := by push_cast; ring
      rw [h3]
      have hE : 0 ≤ M * B * h ^ 2 := by positivity
      have hp : 1 ≤ (1 + h * M) ^ (k + 1) := one_le_pow₀ (by
        have : 0 ≤ h * M := by positivity
        linarith)
      calc ‖γ (k * h + h) - eul V h y‖
          ≤ ‖γ (k * h + h) - eul V h (γ (k * h))‖ + ‖eul V h (γ (k * h)) - eul V h y‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ M * B * h ^ 2 + (1 + h * M) * ((1 + h * M) ^ k * (k * (M * B * h ^ 2))) := by
            refine add_le_add h1 (h2.trans ?_)
            gcongr
        _ ≤ (1 + h * M) ^ (k + 1) * (M * B * h ^ 2) +
            (1 + h * M) * ((1 + h * M) ^ k * (k * (M * B * h ^ 2))) := by
            exact add_le_add (le_mul_of_one_le_left hE hp) le_rfl
        _ = _ := by push_cast; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (g := fun n : ℕ => Real.exp M * (M * B) * (n : ℝ)⁻¹)
    (Eventually.of_forall fun n => norm_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := herr n hn n le_rfl
    rw [mul_inv_cancel₀ hn'.ne'] at h1
    rw [norm_sub_rev]
    refine h1.trans ?_
    have h2 : (1 + (n : ℝ)⁻¹ * M) ^ n ≤ Real.exp M := by
      calc (1 + (n : ℝ)⁻¹ * M) ^ n ≤ (Real.exp ((n : ℝ)⁻¹ * M)) ^ n := by
            gcongr
            linarith [Real.add_one_le_exp ((n : ℝ)⁻¹ * M)]
        _ = Real.exp M := by
            rw [← Real.exp_nat_mul]; congr 1; field_simp
    have h3 : (n : ℝ) * (M * B * ((n : ℝ)⁻¹) ^ 2) = M * B * (n : ℝ)⁻¹ := by field_simp
    rw [h3, mul_assoc (Real.exp M)]
    gcongr
  · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.exp M * (M * B))

/-- Liouville's theorem for time one, as an inequality. -/
theorem liouville (μ : Measure E) [μ.IsAddHaarMeasure] {V : E → E} {V' : E → E →L[ℝ] E}
    {M : NNReal} (hV : ∀ x, HasFDerivAt V (V' x) x) (hL : LipschitzWith M V) {B : ℝ}
    (hB : ∀ x, ‖V x‖ ≤ B) (htr : ∀ x, LinearMap.trace ℝ E (V' x : E →ₗ[ℝ] E) = 0)
    {T : E → E}
    (hT : ∀ x, ∃ γ : ℝ → E, γ 0 = x ∧ γ 1 = T x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (V (γ t)) (Icc 0 1) t)
    (A : Set E) : μ (T ⁻¹' A) ≤ μ A := by
  have hcont : ∀ h, Continuous (eul V h) := fun h =>
    continuous_id.add (hL.continuous.const_smul h)
  have hVn : ∀ x, ‖V' x‖ ≤ M := fun x => (hV x).le_of_lipschitz hL
  have open_le : ∀ U : Set E, IsOpen U → ∀ δ : ℝ, 0 < δ → δ * M < 1 →
      ENNReal.ofReal (1 - δ * M) * μ (T ⁻¹' U) ≤ μ U := by
    intro U hU δ hδ hδM
    obtain ⟨r, hr, hdet⟩ := det_lower (E := E) hδ
    have hz : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * M) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (M : ℝ)
    obtain ⟨n0, hn0⟩ := eventually_atTop.1
      ((hz.eventually_lt_const (lt_min hr one_pos)).and (eventually_gt_atTop 0))
    have hP : ∀ n ≥ n0, ENNReal.ofReal (1 - δ * M) * μ ((eul V (n : ℝ)⁻¹)^[n] ⁻¹' U) ≤ μ U := by
      intro n hn
      obtain ⟨h1, h2⟩ := hn0 n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast h2
      have h3 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h2)
      have hδM0 : 0 ≤ δ * M := by positivity
      have hc0 : 0 ≤ 1 - δ * ((n : ℝ)⁻¹ * M) := by
        have : δ * ((n : ℝ)⁻¹ * M) = (n : ℝ)⁻¹ * (δ * M) := by ring
        rw [this]
        nlinarith
      refine le_trans ?_ (eul_iter μ hV hL (h := (n : ℝ)⁻¹) (c := 1 - δ * ((n : ℝ)⁻¹ * M))
        (by positivity) (h1.trans_le (min_le_right _ _)) hc0 (fun x => ?_) U hU.measurableSet n)
      · gcongr
        have h4 := one_add_mul_le_pow (a := -(δ * ((n : ℝ)⁻¹ * M))) (by linarith) n
        have h5 : (n : ℝ) * -(δ * ((n : ℝ)⁻¹ * M)) = -(δ * M) := by field_simp
        rw [h5] at h4
        simpa [sub_eq_add_neg] using h4
      · have h4 : ‖(n : ℝ)⁻¹ • V' x‖ ≤ (n : ℝ)⁻¹ * M := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
          exact hVn x
        refine le_trans ?_ (hdet ((n : ℝ)⁻¹ • V' x)
          (h4.trans_lt (h1.trans_le (min_le_left _ _))) ?_)
        · gcongr
        · rw [ContinuousLinearMap.toLinearMap_smul, map_smul, htr, smul_zero]
    let Q : ℕ → Set E := fun m => ⋂ n ≥ m, (eul V (n : ℝ)⁻¹)^[n] ⁻¹' U
    have hQm : Monotone Q := by
      intro m m' h x hx
      simp only [Q, mem_iInter] at hx ⊢
      exact fun n hn => hx n (le_trans h hn)
    have hsub : T ⁻¹' U ⊆ ⋃ m, Q m := by
      intro x hx
      obtain ⟨γ, h0, h1, h2⟩ := hT x
      have h3 := eul_conv hL hB h2
      rw [h0, h1] at h3
      obtain ⟨m, hm⟩ := eventually_atTop.1 (h3.eventually (hU.mem_nhds hx))
      exact mem_iUnion.2 ⟨m, mem_iInter₂.2 fun n hn => hm n hn⟩
    refine (mul_le_mul' le_rfl (measure_mono hsub)).trans ?_
    rw [hQm.measure_iUnion, ENNReal.mul_iSup]
    refine iSup_le fun m => ?_
    refine le_trans (mul_le_mul' le_rfl (measure_mono ?_)) (hP (max m n0) (le_max_right _ _))
    exact fun x hx => mem_iInter₂.1 hx (max m n0) (le_max_left _ _)
  have open_le' : ∀ U : Set E, IsOpen U → μ (T ⁻¹' U) ≤ μ U := by
    intro U hU
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal (1 - δ * M) * μ (T ⁻¹' U)) (𝓝[>] 0)
        (𝓝 (1 * μ (T ⁻¹' U))) := by
      apply ENNReal.Tendsto.mul_const _ (Or.inl one_ne_zero)
      have : Tendsto (fun δ : ℝ => ENNReal.ofReal (1 - δ * M)) (𝓝 0)
          (𝓝 (ENNReal.ofReal (1 - 0 * M))) :=
        (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto _
      simpa using this.mono_left nhdsWithin_le_nhds
    rw [one_mul] at h1
    refine le_of_tendsto h1 ?_
    have h2 : Tendsto (fun δ : ℝ => δ * M) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun δ : ℝ => δ * M) (𝓝 0) (𝓝 (0 * M)) :=
        (by fun_prop : Continuous fun δ : ℝ => δ * (M : ℝ)).tendsto _
      simpa using this.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h2.eventually_lt_const one_pos] with δ hδ h3
    exact open_le U hU δ hδ h3
  rw [A.measure_eq_iInf_isOpen μ]
  refine le_iInf₂ fun U hAU => le_iInf fun hU => ?_
  exact (measure_mono (preimage_mono hAU)).trans (open_le' U hU)
end
end LiouPart

section FlowPart
/-- A trajectory on the unit time interval. -/
def Traj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E) (γ : ℝ → E) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (V (γ t)) (Icc 0 1) t

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : E → E} {M B : NNReal}

lemma exists_traj (hL : LipschitzWith M V) (hB : ∀ x, ‖V x‖ ≤ B) (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ Traj V γ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h : IsPicardLindelof (fun _ : ℝ => V) (tmin := 0) (tmax := 1)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ x B 0 B M :=
    { lipschitzOnWith := fun _ _ => hL.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ y _ => hB y
      mul_max_le := by simp }
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

lemma Traj.cont {γ : ℝ → E} (h : Traj V γ) : ContinuousOn γ (Icc 0 1) :=
  fun t ht => (h t ht).continuousWithinAt

lemma Traj.right {γ : ℝ → E} (h : Traj V γ) :
    ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt γ (V (γ t)) (Ici t) t := by
  intro t ht
  exact (h t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))

lemma traj_unique (hL : LipschitzWith M V) {γ η : ℝ → E} (h : Traj V γ) (k : Traj V η)
    (h0 : γ 0 = η 0) : EqOn γ η (Icc 0 1) :=
  ODE_solution_unique (v := fun _ => V) (fun _ => hL) h.cont h.right k.cont k.right h0

lemma traj_dist (hL : LipschitzWith M V) {γ η : ℝ → E} (h : Traj V γ) (k : Traj V η) :
    ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) (η t) ≤ dist (γ 0) (η 0) * Real.exp M := by
  intro t ht
  refine (dist_le_of_trajectories_ODE (v := fun _ => V) (fun _ => hL) h.cont h.right
    k.cont k.right le_rfl t ht).trans ?_
  gcongr
  rw [sub_zero]
  exact mul_le_of_le_one_right M.2 ht.2

/-- Averages over real times follow from averages over integer times. -/
lemma cesaro {g : ℝ → ℝ} {C l : ℝ} (hC : ∀ t, |g t| ≤ C)
    (hg : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable g volume a b)
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..n, g t) atTop (𝓝 l)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, g t) atTop (𝓝 l) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h1 := h.comp (tendsto_nat_floor_atTop (α := ℝ))
  have h2 : Tendsto (fun T : ℝ => (⌊T⌋₊ : ℝ) / T) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have h3 := h1.mul h2
  rw [mul_one] at h3
  have h4 : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (⌊T⌋₊ : ℝ)..T, g t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun T : ℝ => T⁻¹ * C)
    · filter_upwards [eventually_gt_atTop 0] with T hT
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hT.le)]
      gcongr
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
        (fun t _ => hC t)).trans ?_
      have a1 := Nat.floor_le hT.le
      have a2 := Nat.lt_floor_add_one T
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    · simpa using tendsto_inv_atTop_zero.mul_const C
  have h5 := h3.add h4
  rw [add_zero] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hf : (0 : ℝ) < ⌊T⌋₊ := by exact_mod_cast Nat.floor_pos.2 hT
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg 0 _ le_rfl hf.le)
    (hg _ T hf.le hT0.le)]
  simp only [Function.comp]
  field_simp

variable [MeasurableSpace E] [BorelSpace E]

/-- Time averages of bounded continuous observables exist almost everywhere on an invariant set
of finite measure. -/
theorem flow_avg (μ : Measure E) [μ.IsAddHaarMeasure] {V' : E → E →L[ℝ] E}
    (hV : ∀ x, HasFDerivAt V (V' x) x) (hL : LipschitzWith M V)
    (hB : ∀ x, ‖V x‖ ≤ B) (htr : ∀ x, LinearMap.trace ℝ E (V' x : E →ₗ[ℝ] E) = 0)
    {K : Set E} (hK : MeasurableSet K) (hKf : μ K < ⊤)
    (hinv : ∀ γ, Traj V γ → (γ 1 ∈ K ↔ γ 0 ∈ K))
    {F : E → ℝ} (hF : Continuous F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∀ᵐ x ∂(μ.restrict K), ∃ l, ∀ X : ℝ → E, X 0 = x →
      (∀ t, 0 ≤ t → HasDerivAt X (V (X t)) t) →
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, F (X t)) atTop (𝓝 l) := by
  choose Φ hΦ0 hΦ using exists_traj hL hB
  have hdist : ∀ x y, ∀ t ∈ Icc (0 : ℝ) 1, dist (Φ x t) (Φ y t) ≤ dist x y * Real.exp M := by
    intro x y t ht
    have := traj_dist hL (hΦ x) (hΦ y) t ht
    rwa [hΦ0, hΦ0] at this
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, Continuous fun x => Φ x t := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul (K := ⟨Real.exp M, (Real.exp_pos _).le⟩)
      fun x y => ?_).continuous
    rw [mul_comm]
    exact hdist x y t ht
  set T : E → E := fun x => Φ x 1 with hTdef
  have hTc : Continuous T := hc 1 (right_mem_Icc.2 zero_le_one)
  have hle : ∀ A : Set E, μ (T ⁻¹' A) ≤ μ A := fun A =>
    liouville μ hV hL hB htr (T := T) (fun x => ⟨Φ x, hΦ0 x, rfl, hΦ x⟩) A
  have hTK : T ⁻¹' K = K := by
    ext x
    have := hinv (Φ x) (hΦ x)
    rwa [hΦ0] at this
  have hfin : IsFiniteMeasure (μ.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hmp : MeasurePreserving T (μ.restrict K) (μ.restrict K) := by
    refine ⟨hTc.measurable, ?_⟩
    have hf2 : IsFiniteMeasure (Measure.map T (μ.restrict K)) := inferInstance
    apply Measure.eq_of_le_of_measure_univ_eq
    · refine Measure.le_iff.2 fun A hA => ?_
      rw [Measure.map_apply hTc.measurable hA, Measure.restrict_apply (hTc.measurable hA),
        Measure.restrict_apply hA]
      calc μ (T ⁻¹' A ∩ K) = μ (T ⁻¹' (A ∩ K)) := by rw [preimage_inter, hTK]
        _ ≤ _ := hle _
    · rw [Measure.map_apply hTc.measurable MeasurableSet.univ, preimage_univ]
  set G : E → ℝ := fun x => ∫ s in (0 : ℝ)..1, F (Φ x s) with hGdef
  have hGc : Continuous G := by
    apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => C)
    · intro x
      rw [uIoc_of_le zero_le_one]
      exact ((hF.comp_continuousOn (hΦ x).cont).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
    · exact fun x => Eventually.of_forall fun t _ => hC _
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact hF.comp (hc t (Ioc_subset_Icc_self ht))
  have hGb : ∀ x, |G x| ≤ C := by
    intro x
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s => F (Φ x s)) (C := C) (fun t _ => hC _)
    simpa using this
  filter_upwards [birkhoff hmp hGc.measurable hGb] with x hx
  obtain ⟨l, hl⟩ := hx
  refine ⟨l, fun X hX0 hX => ?_⟩
  have hXc : ContinuousOn X (Ici 0) := fun t ht => (hX t ht).continuousAt.continuousWithinAt
  have hshift : ∀ n : ℕ, Traj V fun s => X (n + s) := by
    intro n t ht
    have h1 := (hX (n + t) (add_nonneg n.cast_nonneg ht.1)).scomp t
      ((hasDerivAt_id t).const_add (n : ℝ))
    rw [one_smul] at h1
    exact h1.hasDerivWithinAt
  have hstep : ∀ n : ℕ, X n = T^[n] x := by
    intro n
    induction n with
    | zero => simpa using hX0
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih]
      have := traj_unique hL (hshift n) (hΦ (X n)) (by simp [hΦ0]) (right_mem_Icc.2 zero_le_one)
      simpa using this
  have hII : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun t => F (X t)) volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    refine (hF.comp_continuousOn hXc).mono ?_
    intro t ht
    exact (le_min ha hb).trans ht.1
  have hint : ∀ n : ℕ, ∫ t in (0 : ℝ)..n, F (X t) = bsum T G n x := by
    intro n
    induction n with
    | zero => simp [bsum]
    | succ n ih =>
      have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
      have h1 : bsum T G (n + 1) x = bsum T G n x + G (T^[n] x) := Finset.sum_range_succ _ _
      rw [h1, ← ih, ← hstep n, Nat.cast_succ,
        ← intervalIntegral.integral_add_adjacent_intervals (hII 0 n le_rfl h0)
          (hII n (n + 1) h0 (by linarith))]
      congr 1
      have h2 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 1)
        (fun t => F (X t)) (n : ℝ)
      rw [add_zero] at h2
      rw [← h2]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have := traj_unique hL (hshift n) (hΦ (X n)) (by simp [hΦ0]) hs
      simp only at this ⊢
      rw [this]
  apply cesaro (fun t => hC _) hII
  simp only [hint]
  exact hl
end
end FlowPart

section FieldPart
/-- The plane. -/
abbrev P2 := EuclideanSpace ℝ (Fin 2)

/-- The function s ↦ 1/s, continued linearly below e. -/
noncomputable def cg (e s : ℝ) : ℝ := if e ≤ s then s⁻¹ else (2 * e - s) / e ^ 2

/-- Its derivative. -/
noncomputable def cg' (e s : ℝ) : ℝ := if e ≤ s then -(s ^ 2)⁻¹ else -(e ^ 2)⁻¹

lemma cg_deriv {e : ℝ} (he : 0 < e) (s : ℝ) : HasDerivAt (cg e) (cg' e s) s := by
  have hlin : ∀ s, HasDerivAt (fun s : ℝ => (2 * e - s) / e ^ 2) (-(e ^ 2)⁻¹) s := by
    intro s
    have := ((hasDerivAt_id s).const_sub (2 * e)).div_const (e ^ 2)
    simpa [neg_div] using this
  rcases lt_trichotomy s e with h | h | h
  · rw [cg', if_neg (not_le.2 h)]
    refine (hlin s).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    rw [cg, if_neg (not_le.2 hy)]
  · subst h
    rw [cg', if_pos le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := s)]
    apply HasDerivWithinAt.union
    · refine (hlin s).hasDerivWithinAt.congr_of_mem ?_ self_mem_Iic
      intro y hy
      rcases (mem_Iic.1 hy).lt_or_eq with h1 | h1
      · rw [cg, if_neg (not_le.2 h1)]
      · subst h1
        rw [cg, if_pos le_rfl]; field_simp; ring
    · refine (hasDerivAt_inv he.ne').hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
      intro y hy
      rw [cg, if_pos (mem_Ici.1 hy)]
  · rw [cg', if_pos h.le]
    refine (hasDerivAt_inv (he.trans h).ne').congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy
    rw [cg, if_pos hy.le]

lemma cg_bound {e : ℝ} (he : 0 < e) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ cg e s ∧ cg e s ≤ 2 / e ∧ cg e s * s ≤ 2 ∧ |cg' e s| * s ≤ 1 / e := by
  unfold cg cg'
  split_ifs with h
  · have h0 := he.trans_le h
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · rw [inv_eq_one_div]; gcongr; norm_num
    · rw [inv_mul_cancel₀ h0.ne']; norm_num
    · rw [abs_neg, abs_of_nonneg (by positivity)]
      have : (s ^ 2)⁻¹ * s = 1 / s := by field_simp
      rw [this]; gcongr
  · push Not at h
    have h1 : 0 ≤ 2 * e - s := by linarith
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) he]; nlinarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    · rw [abs_neg, abs_of_nonneg (by positivity), inv_mul_eq_div,
        div_le_div_iff₀ (by positivity) he]; nlinarith

/-- The quarter turn as a linear map. -/
noncomputable def pL : P2 →L[ℝ] P2 := LinearMap.toContinuousLinearMap
  { toFun := perp
    map_add' := fun x y => by
      ext i; fin_cases i <;> simp [perp]; ring
    map_smul' := fun c x => by
      ext i; fin_cases i <;> simp [perp] }

lemma pL_apply (x : P2) : pL x = perp x := rfl

lemma norm_perp (x : P2) : ‖perp x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [perp, Fin.sum_univ_two, add_comm]

lemma inner_perp (x y : P2) : inner ℝ x (perp y) = x 1 * y 0 - x 0 * y 1 := by
  simp [perp, PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma pL_norm : ‖pL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [pL_apply, norm_perp, one_mul]

/-- The regularized interaction. -/
noncomputable def cW (e : ℝ) (d : P2) : P2 := cg e (‖d‖ ^ 2) • perp d

/-- Its derivative. -/
noncomputable def cW' (e : ℝ) (d : P2) : P2 →L[ℝ] P2 :=
  cg e (‖d‖ ^ 2) • pL + (cg' e (‖d‖ ^ 2) • (2 : ℝ) • innerSL ℝ d).smulRight (pL d)

lemma cW_deriv {e : ℝ} (he : 0 < e) (d : P2) : HasFDerivAt (cW e) (cW' e d) d := by
  have h1 : HasFDerivAt (fun d : P2 => ‖d‖ ^ 2) ((2 : ℝ) • innerSL ℝ d) d := by
    refine (hasStrictFDerivAt_norm_sq d).hasFDerivAt.congr_fderiv ?_
    ext v
    simp
  exact ((cg_deriv he _).comp_hasFDerivAt d h1).smul pL.hasFDerivAt

lemma cW'_norm {e : ℝ} (he : 0 < e) (d : P2) : ‖cW' e d‖ ≤ 4 / e := by
  obtain ⟨h0, h1, -, h3⟩ := cg_bound he (sq_nonneg ‖d‖)
  unfold cW'
  refine (norm_add_le _ _).trans ?_
  have a1 : ‖cg e (‖d‖ ^ 2) • pL‖ ≤ 2 / e := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_right h0 pL_norm).trans h1
  have a2 : ‖(cg' e (‖d‖ ^ 2) • (2 : ℝ) • innerSL ℝ d).smulRight (pL d)‖ ≤ 2 / e := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul, pL_apply, norm_perp,
      innerSL_apply_norm, Real.norm_eq_abs, Real.norm_of_nonneg zero_le_two]
    have : |cg' e (‖d‖ ^ 2)| * (2 * ‖d‖) * ‖d‖ = 2 * (|cg' e (‖d‖ ^ 2)| * ‖d‖ ^ 2) := by ring
    rw [this, show (2 : ℝ) / e = 2 * (1 / e) by ring]
    gcongr
  have : (4 : ℝ) / e = 2 / e + 2 / e := by ring
  linarith

lemma cW_norm {e : ℝ} (he : 0 < e) (d : P2) : ‖cW e d‖ ≤ 1 + 4 / e := by
  obtain ⟨h0, h1, h2, -⟩ := cg_bound he (sq_nonneg ‖d‖)
  have h4 : ‖cW e d‖ = cg e (‖d‖ ^ 2) * ‖d‖ := by
    rw [cW, norm_smul, norm_perp, Real.norm_of_nonneg h0]
  have h5 : ‖cW e d‖ ^ 2 ≤ 4 / e := by
    rw [h4]
    calc (cg e (‖d‖ ^ 2) * ‖d‖) ^ 2 = cg e (‖d‖ ^ 2) * (cg e (‖d‖ ^ 2) * ‖d‖ ^ 2) := by ring
      _ ≤ 2 / e * 2 := by gcongr
      _ = 4 / e := by ring
  nlinarith [sq_nonneg (‖cW e d‖ - 1)]

lemma cW'_trace (e : ℝ) (d : P2) : LinearMap.trace ℝ P2 (cW' e d : P2 →ₗ[ℝ] P2) = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [Fin.sum_univ_two, cW', pL_apply, perp, PiLp.inner_apply]
  ring

variable {N : ℕ}

/-- The position of one vortex as a linear map. -/
noncomputable def pj (i : Fin N) : (Fin N → P2) →L[ℝ] P2 :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => P2) i

lemma pj_apply (i : Fin N) (x : Fin N → P2) : pj i x = x i := rfl

lemma card_erase_le (i : Fin N) : ((Finset.univ.erase i).card : ℝ) ≤ N := by
  have h : (Finset.univ.erase i).card ≤ N := (Finset.card_le_univ _).trans (by simp)
  exact_mod_cast h

/-- The regularized vortex field. -/
noncomputable def cV (e : ℝ) (x : Fin N → P2) : Fin N → P2 :=
  fun i => ∑ j ∈ Finset.univ.erase i, cW e (x i - x j)

/-- Its derivative. -/
noncomputable def cV' (e : ℝ) (x : Fin N → P2) : (Fin N → P2) →L[ℝ] (Fin N → P2) :=
  ContinuousLinearMap.pi fun i => ∑ j ∈ Finset.univ.erase i,
    (cW' e (x i - x j)).comp (pj i - pj j)

lemma cV_deriv {e : ℝ} (he : 0 < e) (x : Fin N → P2) : HasFDerivAt (cV e) (cV' e x) x := by
  rw [hasFDerivAt_pi']
  intro i
  have h : HasFDerivAt (fun x : Fin N → P2 => ∑ j ∈ Finset.univ.erase i, cW e (x i - x j))
      (∑ j ∈ Finset.univ.erase i,
        (cW' e (x i - x j)).comp (pj i - pj j)) x := by
    apply HasFDerivAt.fun_sum
    intro j _
    exact (cW_deriv he (x i - x j)).comp x
      ((pj i).hasFDerivAt.sub (pj j).hasFDerivAt)
  exact h

lemma cW_lip {e : ℝ} (he : 0 < e) : LipschitzWith (Real.toNNReal (4 / e)) (cW e) := by
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun d => (cW_deriv he d).differentiableAt)
  intro d
  rw [(cW_deriv he d).fderiv, ← NNReal.coe_le_coe, coe_nnnorm,
    Real.coe_toNNReal _ (by positivity)]
  exact cW'_norm he d

lemma cV_lip {e : ℝ} (he : 0 < e) : ∃ M : NNReal, LipschitzWith M (cV (N := N) e) := by
  refine ⟨Real.toNNReal (N * (4 / e * 2)), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_pi_le_iff (by positivity)]
  intro i
  rw [dist_eq_norm]
  unfold cV
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ j ∈ Finset.univ.erase i,
      ‖cW e (x i - x j) - cW e (y i - y j)‖ ≤ 4 / e * 2 * dist x y := by
    intro j _
    have := (cW_lip he).dist_le_mul (x i - x j) (y i - y j)
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm] at this
    refine this.trans ?_
    rw [mul_assoc]
    gcongr
    refine (dist_sub_sub_le _ _ _ _).trans ?_
    linarith [dist_le_pi_dist x y i, dist_le_pi_dist x y j]
  refine (norm_sum_le_of_le _ h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc (N : ℝ)]
  exact mul_le_mul_of_nonneg_right (card_erase_le i) (by positivity)

lemma cV_bdd {e : ℝ} (he : 0 < e) : ∃ B : NNReal, ∀ x : Fin N → P2, ‖cV e x‖ ≤ B := by
  refine ⟨Real.toNNReal (N * (1 + 4 / e)), fun x => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  refine (norm_sum_le_of_le _ fun j _ => cW_norm he _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_erase_le i) (by positivity)

lemma trace_pi (A : Fin N → ((Fin N → P2) →ₗ[ℝ] P2)) :
    LinearMap.trace ℝ (Fin N → P2) (LinearMap.pi A) =
      ∑ i, LinearMap.trace ℝ P2 ((A i).comp (LinearMap.single ℝ (fun _ => P2) i)) := by
  have h : LinearMap.pi A = ∑ i, (LinearMap.single ℝ (fun _ : Fin N => P2) i).comp (A i) := by
    apply LinearMap.ext
    intro x
    funext k
    simp [LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.trace_comp_comm' _ _

lemma cV'_trace (e : ℝ) (x : Fin N → P2) :
    LinearMap.trace ℝ (Fin N → P2) (cV' e x : (Fin N → P2) →ₗ[ℝ] (Fin N → P2)) = 0 := by
  have h : (cV' e x : (Fin N → P2) →ₗ[ℝ] (Fin N → P2)) = LinearMap.pi fun i =>
      ((∑ j ∈ Finset.univ.erase i, (cW' e (x i - x j)).comp
        (pj i - pj j) :
          (Fin N → P2) →L[ℝ] P2) : (Fin N → P2) →ₗ[ℝ] P2) := rfl
  rw [h, trace_pi]
  apply Finset.sum_eq_zero
  intro i _
  have h2 : ((∑ j ∈ Finset.univ.erase i, (cW' e (x i - x j)).comp
        (pj i - pj j) :
          (Fin N → P2) →L[ℝ] P2) : (Fin N → P2) →ₗ[ℝ] P2).comp
            (LinearMap.single ℝ (fun _ => P2) i) =
      ∑ j ∈ Finset.univ.erase i, (cW' e (x i - x j) : P2 →ₗ[ℝ] P2) := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sum_apply,
      LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    simp [hji, pj_apply]
  rw [h2, map_sum]
  exact Finset.sum_eq_zero fun j _ => cW'_trace e _
end FieldPart

section ConsPart
variable {N : ℕ}

/-- The moment of inertia, without normalization. -/
noncomputable def mom (x : Fin N → P2) : ℝ := ∑ i, ‖x i‖ ^ 2

lemma mom_cont : Continuous (mom (N := N)) := by
  unfold mom
  fun_prop

lemma le_mom (x : Fin N → P2) (i : Fin N) : ‖x i‖ ^ 2 ≤ mom x :=
  Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma mom_nonneg (x : Fin N → P2) : 0 ≤ mom x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma antisymm_sum (a : Fin N → Fin N → ℝ) (h : ∀ i j, a i j = -a j i) :
    ∑ i, ∑ j, a i j = 0 := by
  have h1 : ∑ i, ∑ j, a i j = ∑ i, ∑ j, a j i := Finset.sum_comm
  have h2 : ∑ i, ∑ j, a i j = -∑ i, ∑ j, a j i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => h i j
  linarith

lemma perp_zero : perp (0 : P2) = 0 := (pL_apply 0).symm.trans (map_zero pL)

lemma inner_field (y : P2) (w : Fin N → ℝ) (x : Fin N → P2) (i : Fin N) :
    inner ℝ y (∑ j ∈ Finset.univ.erase i, w j • perp (x i - x j)) =
      ∑ j, w j * inner ℝ y (perp (x i - x j)) := by
  rw [Finset.sum_erase _ (by rw [sub_self, perp_zero, smul_zero]), inner_sum]
  simp only [inner_smul_right]

lemma mom_zero (w : Fin N → Fin N → ℝ) (hw : ∀ i j, w i j = w j i) (x : Fin N → P2) :
    ∑ i, 2 * inner ℝ (x i) (∑ j ∈ Finset.univ.erase i, w i j • perp (x i - x j)) = 0 := by
  rw [← Finset.mul_sum]
  simp only [inner_field]
  rw [antisymm_sum, mul_zero]
  intro i j
  rw [hw i j, inner_perp, inner_perp]
  simp only [PiLp.sub_apply]
  ring

lemma const_of_deriv {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (h : ∀ t ∈ s, HasDerivWithinAt f 0 s t) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : f b = f a := by
  have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h (by simp) ha hb
  rw [zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma mom_const (w : (Fin N → P2) → Fin N → Fin N → ℝ) (hw : ∀ x i j, w x i j = w x j i)
    {X : ℝ → Fin N → P2} {s : Set ℝ} (hs : Convex ℝ s)
    (h : ∀ t ∈ s, ∀ i, HasDerivWithinAt (fun r => X r i)
      (∑ j ∈ Finset.univ.erase i, w (X t) i j • perp (X t i - X t j)) s t)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : mom (X b) = mom (X a) := by
  refine const_of_deriv (f := fun t => mom (X t)) hs (fun t ht => ?_) ha hb
  rw [← mom_zero (w (X t)) (hw _) (X t)]
  unfold mom
  exact HasDerivWithinAt.fun_sum fun i _ => (h t ht i).norm_sq

/-- The interaction energy, up to a factor. -/
noncomputable def ener (x : Fin N → P2) : ℝ := ∑ i, ∑ j, Real.log (‖x i - x j‖ ^ 2)

lemma ener_const {X : ℝ → Fin N → P2} (h : IsFlow N X) {t : ℝ} (ht : 0 ≤ t) :
    ener (X t) = ener (X 0) := by
  refine const_of_deriv (f := fun t => ener (X t)) (convex_Ici 0) (fun t ht => ?_)
    self_mem_Ici ht
  have ht : 0 ≤ t := ht
  apply HasDerivAt.hasDerivWithinAt
  set x := X t with hx
  set v : Fin N → P2 := fun i =>
    ∑ j ∈ Finset.univ.erase i, (‖x i - x j‖ ^ 2)⁻¹ • perp (x i - x j) with hv
  have h1 : HasDerivAt (fun t => ener (X t))
      (∑ i, ∑ j, 2 * inner ℝ (x i - x j) (v i - v j) / ‖x i - x j‖ ^ 2) t := by
    unfold ener
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simpa using hasDerivAt_const t (0 : ℝ)
    · have h2 : ‖X t i - X t j‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (h.1 t ht i j hij)))
      exact (((h.2 t ht i).sub (h.2 t ht j)).norm_sq).log h2
  have hself : ∀ i, ∑ j, (‖x i - x j‖ ^ 2)⁻¹ * inner ℝ (x i - x j) (v i) = 0 := by
    intro i
    have h3 : v i = perp (∑ j, (‖x i - x j‖ ^ 2)⁻¹ • (x i - x j)) := by
      rw [← pL_apply, map_sum, hv]
      simp only [map_smul, pL_apply]
      exact Finset.sum_erase _ (by rw [sub_self, perp_zero, smul_zero])
    have h4 : ∑ j, (‖x i - x j‖ ^ 2)⁻¹ * inner ℝ (x i - x j) (v i) =
        inner ℝ (∑ j, (‖x i - x j‖ ^ 2)⁻¹ • (x i - x j)) (v i) := by
      rw [sum_inner]
      simp only [real_inner_smul_left]
    rw [h4, h3, inner_perp]; ring
  have hz : ∑ i, ∑ j, 2 * inner ℝ (x i - x j) (v i - v j) / ‖x i - x j‖ ^ 2 = 0 := by
    have h5 : ∀ i j, 2 * inner ℝ (x i - x j) (v i - v j) / ‖x i - x j‖ ^ 2 =
        2 * ((‖x i - x j‖ ^ 2)⁻¹ * inner ℝ (x i - x j) (v i)) +
        2 * ((‖x j - x i‖ ^ 2)⁻¹ * inner ℝ (x j - x i) (v j)) := by
      intro i j
      rw [norm_sub_rev (x j) (x i), inner_sub_right, ← neg_sub (x i) (x j), inner_neg_left]
      ring
    simp only [h5, Finset.sum_add_distrib, ← Finset.mul_sum, hself]
    rw [Finset.sum_comm]
    simp only [hself]
    simp
  rw [hz] at h1
  exact h1

/-- Along a flow, mutual distances stay bounded away from zero. -/
lemma dist_lower {X : ℝ → Fin N → P2} (h : IsFlow N X) :
    ∃ e : ℝ, 0 < e ∧ ∀ t, 0 ≤ t → ∀ i j, i ≠ j → e ≤ ‖X t i - X t j‖ ^ 2 := by
  set Q := mom (X 0) with hQ
  have hmom : ∀ t, 0 ≤ t → mom (X t) = Q := fun t ht =>
    mom_const (fun x i j => (‖x i - x j‖ ^ 2)⁻¹) (fun x i j => by simp only [norm_sub_rev])
      (convex_Ici 0) (fun t ht i => (h.2 t ht i).hasDerivWithinAt) self_mem_Ici ht
  refine ⟨Real.exp (ener (X 0) - N * (N * (4 * Q))), Real.exp_pos _, fun t ht i j hij => ?_⟩
  have hpos : 0 < ‖X t i - X t j‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (h.1 t ht i j hij))) 2
  rw [← Real.le_log_iff_exp_le hpos]
  have hQ0 : 0 ≤ Q := mom_nonneg _
  have hu : ∀ k l, 0 ≤ 4 * Q - Real.log (‖X t k - X t l‖ ^ 2) := by
    intro k l
    have h1 := Real.log_le_self (sq_nonneg ‖X t k - X t l‖)
    have h2 := norm_sub_le (X t k) (X t l)
    have h3 := le_mom (X t) k
    have h4 := le_mom (X t) l
    rw [hmom t ht] at h3 h4
    have h5 : ‖X t k - X t l‖ ^ 2 ≤ (‖X t k‖ + ‖X t l‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖X t k‖ - ‖X t l‖)]
  have h1 : 4 * Q - Real.log (‖X t i - X t j‖ ^ 2) ≤
      ∑ k, ∑ l, (4 * Q - Real.log (‖X t k - X t l‖ ^ 2)) :=
    (Finset.single_le_sum (f := fun l => 4 * Q - Real.log (‖X t i - X t l‖ ^ 2))
      (fun l _ => hu i l) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k => ∑ l, (4 * Q - Real.log (‖X t k - X t l‖ ^ 2)))
      (fun k _ => Finset.sum_nonneg fun l _ => hu k l) (Finset.mem_univ i))
  have h2 : ∑ k, ∑ l, (4 * Q - Real.log (‖X t k - X t l‖ ^ 2)) =
      N * (N * (4 * Q)) - ener (X 0) := by
    rw [← ener_const h ht]
    simp [ener, Finset.sum_sub_distrib]
  linarith

/-- The regularized field equals the vortex field at separated configurations. -/
lemma cV_eq {e : ℝ} {x : Fin N → P2} (h : ∀ i j, i ≠ j → e ≤ ‖x i - x j‖ ^ 2) (i : Fin N) :
    cV e x i = ∑ j ∈ Finset.univ.erase i, (‖x i - x j‖ ^ 2)⁻¹ • perp (x i - x j) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [cW, cg, if_pos (h i j (Finset.mem_erase.1 hj).1.symm)]
end ConsPart

section MainPart
variable {N : ℕ}

/-- Radial retraction to a ball. -/
noncomputable def pr (R : ℝ) (x : P2) : P2 := (R / max R ‖x‖) • x

lemma pr_cont {R : ℝ} (hR : 0 < R) : Continuous (pr R) := by
  unfold pr
  refine Continuous.smul (continuous_const.div (continuous_const.max continuous_norm) ?_)
    continuous_id
  exact fun x => (hR.trans_le (le_max_left _ _)).ne'

lemma pr_mem {R : ℝ} (hR : 0 < R) (x : P2) : pr R x ∈ Metric.closedBall (0 : P2) R := by
  have h : 0 < max R ‖x‖ := hR.trans_le (le_max_left _ _)
  rw [mem_closedBall_zero_iff, pr, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

lemma pr_id {R : ℝ} (hR : 0 < R) {x : P2} (hx : ‖x‖ ≤ R) : pr R x = x := by
  rw [pr, max_eq_left hx, div_self hR.ne', one_smul]

/-- The empirical time average of an observable. -/
noncomputable def emp (X : ℝ → Fin N → P2) (φ : P2 → ℝ) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ i, φ (X t i)

/-- For almost every initial configuration, the averages along solutions of the regularized systems
converge for a countable family of observables composed with retractions to balls. -/
lemma good_ae : ∀ᵐ x : Fin N → P2, ∀ (n R k : ℕ), mom x ≤ ((R : ℝ) + 1) ^ 2 →
    ∃ l, ∀ X : ℝ → Fin N → P2, X 0 = x →
      (∀ t, 0 ≤ t → HasDerivAt X (cV (1 / ((n : ℝ) + 1)) (X t)) t) →
      Tendsto (emp X fun y => TopologicalSpace.denseSeq C(P2, ℝ) k (pr ((R : ℝ) + 1) y))
        atTop (𝓝 l) := by
  simp only [ae_all_iff]
  intro n R k
  have he : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hR : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  set ψ := TopologicalSpace.denseSeq C(P2, ℝ) k
  obtain ⟨M, hM⟩ := cV_lip (N := N) he
  obtain ⟨B, hB⟩ := cV_bdd (N := N) he
  have hK : IsClosed {x : Fin N → P2 | mom x ≤ ((R : ℝ) + 1) ^ 2} :=
    isClosed_le mom_cont continuous_const
  have hKb : volume {x : Fin N → P2 | mom x ≤ ((R : ℝ) + 1) ^ 2} < ⊤ := by
    apply Bornology.IsBounded.measure_lt_top
    refine Metric.isBounded_closedBall (x := (0 : Fin N → P2)) (r := (R : ℝ) + 1) |>.subset ?_
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR.le]
    intro i
    exact (sq_le_sq₀ (norm_nonneg _) hR.le).1 ((le_mom x i).trans hx)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : P2) ((R : ℝ) + 1)).exists_bound_of_continuousOn
    ψ.continuous.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (pr_mem hR 0))
  have hF : Continuous fun x : Fin N → P2 => (N : ℝ)⁻¹ * ∑ i, ψ (pr ((R : ℝ) + 1) (x i)) := by
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ψ.continuous.comp ((pr_cont hR).comp (continuous_apply i))
  have hFb : ∀ x : Fin N → P2, |(N : ℝ)⁻¹ * ∑ i, ψ (pr ((R : ℝ) + 1) (x i))| ≤
      (N : ℝ)⁻¹ * (N * C) := by
    intro x
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hC _ (pr_mem hR _)).trans ?_
    simp
  have hinv : ∀ γ : ℝ → Fin N → P2, Traj (cV (1 / ((n : ℝ) + 1))) γ →
      (γ 1 ∈ {x : Fin N → P2 | mom x ≤ ((R : ℝ) + 1) ^ 2} ↔
        γ 0 ∈ {x : Fin N → P2 | mom x ≤ ((R : ℝ) + 1) ^ 2}) := by
    intro γ hγ
    have h1 := mom_const (fun x i j => cg (1 / ((n : ℝ) + 1)) (‖x i - x j‖ ^ 2))
      (fun x i j => by simp only [norm_sub_rev]) (convex_Icc (0 : ℝ) 1)
      (fun t ht i => hasDerivWithinAt_pi.1 (hγ t ht) i)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    simp only [mem_ofPred_eq, h1]
  have h := flow_avg volume (cV_deriv he) hM hB (cV'_trace _) hK.measurableSet hKb hinv hF hFb
  exact (ae_restrict_iff' hK.measurableSet).1 h

section
variable {X : ℝ → Fin N → P2} {R : ℝ}

lemma emp_congr {φ ψ : P2 → ℝ} (hb : ∀ t, 0 ≤ t → ∀ i, ‖X t i‖ ≤ R)
    (h : ∀ x, ‖x‖ ≤ R → φ x = ψ x) {T : ℝ} (hT : 0 ≤ T) : emp X φ T = emp X ψ T := by
  unfold emp
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  simp only
  congr 1
  exact Finset.sum_congr rfl fun i _ => h _ (hb t ht.1 i)

lemma emp_int (hX : ∀ i, ContinuousOn (fun t => X t i) (Ici 0)) {φ : P2 → ℝ}
    (hφ : Continuous φ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => (N : ℝ)⁻¹ * ∑ i, φ (X t i)) volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hT]
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_)
  exact hφ.comp_continuousOn ((hX i).mono Icc_subset_Ici_self)

lemma emp_close (hN : 0 < N) (hX : ∀ i, ContinuousOn (fun t => X t i) (Ici 0))
    (hb : ∀ t, 0 ≤ t → ∀ i, ‖X t i‖ ≤ R) {φ ψ : P2 → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {δ : ℝ} (h : ∀ x, ‖x‖ ≤ R → |φ x - ψ x| ≤ δ) {T : ℝ} (hT : 0 < T) :
    |emp X φ T - emp X ψ T| ≤ δ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold emp
  rw [← mul_sub, ← intervalIntegral.integral_sub (emp_int hX hφ hT.le) (emp_int hX hψ hT.le),
    abs_mul, abs_of_nonneg (inv_nonneg.2 hT.le), inv_mul_eq_div, div_le_iff₀ hT]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T) (C := δ)
    (f := fun t => (N : ℝ)⁻¹ * ∑ i, φ (X t i) - (N : ℝ)⁻¹ * ∑ i, ψ (X t i)) (by
      intro t ht
      rw [uIoc_of_le hT.le] at ht
      rw [← mul_sub, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.2 hN'.le), inv_mul_eq_div, div_le_iff₀ hN']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => h _ (hb t ht.1.le i)).trans ?_
      simp [mul_comm])
  rwa [sub_zero, abs_of_pos hT] at this

/-- Convergence for a dense family gives convergence for all continuous observables. -/
lemma emp_conv (hN : 0 < N) (hX : ∀ i, ContinuousOn (fun t => X t i) (Ici 0))
    (hb : ∀ t, 0 ≤ t → ∀ i, ‖X t i‖ ≤ R)
    (h : ∀ k, ∃ l, Tendsto (emp X (TopologicalSpace.denseSeq C(P2, ℝ) k)) atTop (𝓝 l))
    (φ : C(P2, ℝ)) : ∃ l, Tendsto (emp X φ) atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hO : IsOpen {ψ : C(P2, ℝ) | MapsTo (ψ - φ) (Metric.closedBall 0 R)
      (Metric.ball (0 : ℝ) (ε / 4))} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_closedBall _ _) Metric.isOpen_ball).preimage
      (continuous_id.sub continuous_const)
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq C(P2, ℝ)).exists_mem_open hO
    ⟨φ, fun x _ => by simp; positivity⟩
  set ψ := TopologicalSpace.denseSeq C(P2, ℝ) k
  have hc : ∀ x : P2, ‖x‖ ≤ R → |φ x - ψ x| ≤ ε / 4 := by
    intro x hx
    have h1 := hk (mem_closedBall_zero_iff.2 hx)
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at h1
    rw [abs_sub_comm]
    exact h1.le
  obtain ⟨l, hl⟩ := h k
  obtain ⟨T0, hT0⟩ := Metric.cauchySeq_iff.1 hl.cauchySeq (ε / 4) (by positivity)
  refine ⟨max T0 1, fun S hS T hT => ?_⟩
  have h1 := hT0 S ((le_max_left _ _).trans hS) T ((le_max_left _ _).trans hT)
  have h2 := emp_close hN hX hb φ.continuous ψ.continuous hc
    (T := S) (by linarith [(le_max_right T0 1).trans hS])
  have h3 := emp_close hN hX hb φ.continuous ψ.continuous hc
    (T := T) (by linarith [(le_max_right T0 1).trans hT])
  rw [Real.dist_eq] at h1 ⊢
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h2 h3
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The limits of the averages are given by a probability measure. -/
lemma emp_measure (hN : 0 < N) (hR : 0 < R) (hX : ∀ i, ContinuousOn (fun t => X t i) (Ici 0))
    (hb : ∀ t, 0 ≤ t → ∀ i, ‖X t i‖ ≤ R)
    (h : ∀ φ : C(P2, ℝ), ∃ l, Tendsto (emp X φ) atTop (𝓝 l)) :
    ∃ μ : Measure P2, IsProbabilityMeasure μ ∧
      ∀ φ : P2 → ℝ, Continuous φ → Tendsto (emp X φ) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  choose L hL using h
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let p : C(P2, Metric.closedBall (0 : P2) R) :=
    ⟨fun x => ⟨pr R x, pr_mem hR x⟩, (pr_cont hR).subtype_mk _⟩
  have hadd : ∀ φ ψ : C(P2, ℝ), L (φ + ψ) = L φ + L ψ := by
    intro φ ψ
    refine tendsto_nhds_unique (hL (φ + ψ)) (((hL φ).add (hL ψ)).congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with T hT
    unfold emp
    rw [← mul_add, ← intervalIntegral.integral_add (emp_int hX φ.continuous hT)
      (emp_int hX ψ.continuous hT)]
    simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]
  have hsmul : ∀ (c : ℝ) (φ : C(P2, ℝ)), L (c • φ) = c * L φ := by
    intro c φ
    refine tendsto_nhds_unique (hL (c • φ)) (((hL φ).const_mul c).congr fun T => ?_)
    unfold emp
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]
  have hpos : ∀ φ : C(P2, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ L φ := by
    intro φ hφ
    refine ge_of_tendsto (hL φ) ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    refine mul_nonneg (inv_nonneg.2 hT) (intervalIntegral.integral_nonneg hT fun t _ => ?_)
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hφ _)
  let Λ0 : CompactlySupportedContinuousMap (Metric.closedBall (0 : P2) R) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun g => L (g.toContinuousMap.comp p)
      map_add' := fun g g' => hadd (g.toContinuousMap.comp p) (g'.toContinuousMap.comp p)
      map_smul' := fun c g => hsmul c (g.toContinuousMap.comp p) }
  let Λ : CompactlySupportedContinuousMap (Metric.closedBall (0 : P2) R) ℝ →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ Λ0 fun g hg => hpos _ fun x => hg (p x)
  set ν := RealRMK.rieszMeasure Λ with hν
  have hint : ∀ φ : P2 → ℝ, Continuous φ →
      Tendsto (emp X φ) atTop (𝓝 (∫ x, φ x ∂(ν.map Subtype.val))) := by
    intro φ hφ
    let g : CompactlySupportedContinuousMap (Metric.closedBall (0 : P2) R) ℝ :=
      ⟨⟨fun y => φ y, hφ.comp continuous_subtype_val⟩, HasCompactSupport.of_compactSpace _⟩
    have h1 : ∫ x, φ x ∂(ν.map Subtype.val) = Λ g := by
      rw [integral_map measurable_subtype_coe.aemeasurable hφ.aestronglyMeasurable]
      exact RealRMK.integral_rieszMeasure Λ g
    rw [h1]
    refine (hL (g.toContinuousMap.comp p)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    refine emp_congr hb (fun x hx => ?_) hT
    change φ (pr R x) = φ x
    rw [pr_id hR hx]
  refine ⟨ν.map Subtype.val, ⟨?_⟩, hint⟩
  have h1 := hint (fun _ => 1) continuous_const
  have h2 : Tendsto (emp X fun _ => 1) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp [emp, hN', hT.ne']
  have h3 := tendsto_nhds_unique h1 h2
  rw [integral_const, smul_eq_mul, mul_one] at h3
  exact (ENNReal.toReal_eq_one_iff _).1 h3
end

/-- Existence of the time-averaged empirical measure for almost every initial configuration. -/
theorem existence (hN : 0 < N) : ∀ᵐ X₀ : Fin N → P2, ∀ X : ℝ → Fin N → P2, X 0 = X₀ →
    IsFlow N X → ∃ μ : Measure P2, IsProbabilityMeasure μ ∧
      ∀ φ : P2 → ℝ, Continuous φ → Tendsto (emp X φ) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  filter_upwards [good_ae (N := N)] with X₀ hgood X hX0 hX
  obtain ⟨e, he, hsep⟩ := dist_lower hX
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  obtain ⟨R, hRm⟩ := exists_nat_ge (mom X₀)
  have hR : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  have hm : mom X₀ ≤ ((R : ℝ) + 1) ^ 2 := by nlinarith [(R.cast_nonneg : (0 : ℝ) ≤ R)]
  have hmom : ∀ t, 0 ≤ t → mom (X t) = mom (X 0) := fun t ht =>
    mom_const (fun x i j => (‖x i - x j‖ ^ 2)⁻¹) (fun x i j => by simp only [norm_sub_rev])
      (convex_Ici 0) (fun t ht i => (hX.2 t ht i).hasDerivWithinAt) self_mem_Ici ht
  have hb : ∀ t, 0 ≤ t → ∀ i, ‖X t i‖ ≤ (R : ℝ) + 1 := by
    intro t ht i
    refine (sq_le_sq₀ (norm_nonneg _) hR.le).1 ((le_mom (X t) i).trans ?_)
    rw [hmom t ht, hX0]
    exact hm
  have hXc : ∀ i, ContinuousOn (fun t => X t i) (Ici 0) := fun i t ht =>
    (hX.2 t ht i).continuousAt.continuousWithinAt
  have hode : ∀ t, 0 ≤ t → HasDerivAt X (cV (1 / ((n : ℝ) + 1)) (X t)) t := by
    intro t ht
    rw [hasDerivAt_pi]
    intro i
    rw [cV_eq fun i j hij => hn.le.trans (hsep t ht i j hij)]
    exact hX.2 t ht i
  apply emp_measure hN hR hXc hb
  apply emp_conv hN hXc hb
  intro k
  obtain ⟨l, hl⟩ := hgood n R k hm
  refine ⟨l, (hl X hX0 hode).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  exact emp_congr hb (fun x hx => by rw [pr_id hR hx]) hT
end MainPart

end VortexAvg

theorem OMA.solution : OMA.R_radial_time_averages_equal_vortex_model_R1.H1 := by
  intro N hN
  filter_upwards [VortexAvg.existence (N := N) (by omega)] with X₀ h _ X hX hF
  obtain ⟨μ, hμ, hlim⟩ := h X hX hF
  exact ⟨μ, hμ, fun φ hφ _ => hlim φ hφ⟩
