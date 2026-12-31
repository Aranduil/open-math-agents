import OMAStatements.S_arxiv_2609_34958_c2

-- Reduction arxiv-2609.34958-c2.R1 of Another sharp criterion for Dirac zero modes
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2609_34958_c2_R1

open MeasureTheory OMA.S_arxiv_2609_34958_c2
open scoped ContDiff ENNReal Pointwise

/-- Basic positivity of the critical Sobolev exponent 2n/(n-2) for n >= 3. -/
private lemma exponent_gt_two {n : ℕ} (hn : 3 ≤ n) : 2 < exponent n := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold exponent
  rw [lt_div_iff₀ (by linarith)]
  linarith

private lemma exponent_pos {n : ℕ} (hn : 3 ≤ n) : 0 < exponent n :=
  lt_trans zero_lt_two (exponent_gt_two hn)

/-- The sphere surface measure is finite. -/
private lemma surface_isFiniteMeasure (n : ℕ) : IsFiniteMeasure (surface n) := by
  unfold surface
  infer_instance

/-- Compactness of the unit sphere S^n in EuclideanSpace R (Fin (n+1)). -/
private lemma sphere_compactSpace (n : ℕ) : CompactSpace (Sphere n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space n) 1)

/-- Every continuous function on S^n belongs to L^p(surface n) for every p. -/
private lemma memLp_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (p : ℝ≥0∞) {v : Sphere n → E} (hv : Continuous v) :
    MemLp v p (surface n) := by
  have _ : IsFiniteMeasure (surface n) := surface_isFiniteMeasure n
  have _ : CompactSpace (Sphere n) := sphere_compactSpace n
  rcases isCompact_univ.exists_bound_of_continuousOn hv.continuousOn with ⟨C, hC⟩
  exact MemLp.of_bound hv.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ x))

/-- Unconditional Holder nonnegativity of the Sobolev defect for every u in L^{2*}(S^n). -/
private theorem defect_nonneg {n : ℕ} (hn : 3 ≤ n) {u : Sphere n → ℝ}
    (hu : MemLp u (ENNReal.ofReal (exponent n)) (surface n)) :
    0 ≤ defect u := by
  have _ : IsFiniteMeasure (surface n) := surface_isFiniteMeasure n
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  let p : ℝ := (n : ℝ) / ((n : ℝ) - 2)
  let q : ℝ := (n : ℝ) / 2
  have hp_gt1 : 1 < p := by
    dsimp [p]
    rw [one_lt_div hnm2]
    linarith
  have hp_pos : 0 < p := lt_trans zero_lt_one hp_gt1
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt1, ?_⟩
    dsimp [p, q]
    field_simp
    ring
  have h2p : 2 * p = exponent n := by
    dsimp [p, exponent]
    ring
  have hexp_pos : 0 < exponent n := exponent_pos hn
  have hf_mem : MemLp (fun x : Sphere n => (u x) ^ 2) (ENNReal.ofReal p) (surface n) := by
    refine ⟨hu.aestronglyMeasurable.pow 2, ?_⟩
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
    have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hexp_ne0 : ENNReal.ofReal (exponent n) ≠ 0 := by simp [hexp_pos]
    have hexp_netop : ENNReal.ofReal (exponent n) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_netop, ENNReal.toReal_ofReal hp_pos.le]
    have hu_lt : eLpNorm u (ENNReal.ofReal (exponent n)) (surface n) < ⊤ := hu.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hexp_ne0 hexp_netop,
      ENNReal.toReal_ofReal hexp_pos.le] at hu_lt
    have hlint_lt : ∫⁻ x : Sphere n, ‖u x‖ₑ ^ exponent n ∂(surface n) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hu_lt
      exact lt_irrefl ⊤ hu_lt
    have hlint_eq :
        (∫⁻ x : Sphere n, ‖(u x) ^ 2‖ₑ ^ p ∂(surface n)) =
          ∫⁻ x : Sphere n, ‖u x‖ₑ ^ exponent n ∂(surface n) := by
      refine lintegral_congr fun x => ?_
      rw [enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_cast
      rw [h2p]
    rw [hlint_eq]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint_lt.ne
  have hg_mem : MemLp (fun _ : Sphere n => (1 : ℝ)) (ENNReal.ofReal q) (surface n) :=
    memLp_const 1
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := surface n) hpq
    (Filter.Eventually.of_forall fun x => sq_nonneg (u x))
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    hf_mem hg_mem
  have hlhs : (∫ x : Sphere n, (u x) ^ 2 * 1 ∂(surface n)) =
      ∫ x : Sphere n, (u x) ^ 2 ∂(surface n) := by
    simp
  have hrhs1 : (∫ x : Sphere n, ((u x) ^ 2) ^ p ∂(surface n)) =
      ∫ x : Sphere n, |u x| ^ exponent n ∂(surface n) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← sq_abs (u x), ← Real.rpow_natCast |u x| 2, ← Real.rpow_mul (abs_nonneg (u x))]
    norm_cast
    rw [h2p]
  have hrhs2 : (∫ _ : Sphere n, (1 : ℝ) ^ q ∂(surface n)) = ((surface n) Set.univ).toReal := by
    simp [Measure.real]
  have h1p : 1 / p = 2 / exponent n := by
    dsimp [p, exponent]
    field_simp
  have h1q : 1 / q = 2 / (n : ℝ) := by
    dsimp [q]
    field_simp
  rw [hlhs, hrhs1, hrhs2, h1p, h1q] at hholder
  unfold defect
  linarith

/-- Antipodal involution on S^n. -/
private def antipodal (n : ℕ) : Sphere n → Sphere n :=
  fun x => ⟨-x.val, by simp [mem_sphere_zero_iff_norm.mp x.property]⟩

private lemma antipodal_involutive (n : ℕ) : Function.Involutive (antipodal n) := by
  intro x
  apply Subtype.ext
  change -(-x.val) = x.val
  exact neg_neg x.val

private lemma continuous_antipodal (n : ℕ) : Continuous (antipodal n) :=
  Continuous.subtype_mk (continuous_subtype_val.neg) _

private lemma measurableEmbedding_antipodal (n : ℕ) : MeasurableEmbedding (antipodal n) := by
  let e : Sphere n ≃ₜ Sphere n :=
    { toFun := antipodal n
      invFun := antipodal n
      left_inv := antipodal_involutive n
      right_inv := antipodal_involutive n
      continuous_toFun := continuous_antipodal n
      continuous_invFun := continuous_antipodal n }
  exact e.measurableEmbedding

/-- The sphere surface measure surface n = volume.toSphere is invariant under the antipodal map. -/
private theorem antipodal_measurePreserving (n : ℕ) :
    MeasurePreserving (antipodal n) (surface n) (surface n) := by
  refine ⟨(continuous_antipodal n).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_antipodal n).measurable hs]
  have hpre : MeasurableSet (antipodal n ⁻¹' s) := (continuous_antipodal n).measurable hs
  unfold surface
  rw [Measure.toSphere_apply' (volume : Measure (Space n)) hpre,
    Measure.toSphere_apply' (volume : Measure (Space n)) hs]
  congr 1
  have hset :
      Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (antipodal n ⁻¹' s)) =
        -(Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext y
    constructor
    · rintro ⟨r, hr, v, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨r, hr, -x.val, ⟨antipodal n x, hx, rfl⟩, ?_⟩
      change r • (-x.val) = -(r • x.val)
      exact smul_neg r x.val
    · rintro ⟨r, hr, v, ⟨x, hx, rfl⟩, hy⟩
      have hneg : y = -(r • x.val) := by
        have := congrArg Neg.neg hy
        simpa using this.symm
      refine ⟨r, hr, -x.val, ⟨antipodal n x, ?_, rfl⟩, ?_⟩
      · change antipodal n (antipodal n x) ∈ s
        rw [antipodal_involutive n x]
        exact hx
      · change r • (-x.val) = y
        rw [smul_neg, ← hneg]
  rw [hset, Measure.measure_neg]

/-- Every even function on S^n automatically satisfies the barycenter constraint. -/
private theorem barycenter_eq_zero_of_even (n : ℕ) {u : Sphere n → ℝ}
    (heven : ∀ x : Sphere n, u (antipodal n x) = u x) :
    (∫ x : Sphere n, (|u x| ^ exponent n) • x.val ∂(surface n)) = 0 := by
  let F : Sphere n → Space n := fun x => (|u x| ^ exponent n) • x.val
  have hcomp :
      ∫ x : Sphere n, F (antipodal n x) ∂(surface n) = ∫ x : Sphere n, F x ∂(surface n) :=
    (antipodal_measurePreserving n).integral_comp (measurableEmbedding_antipodal n) F
  have hodd : ∀ x : Sphere n, F (antipodal n x) = -F x := by
    intro x
    dsimp [F]
    rw [heven x]
    change (|u x| ^ exponent n) • (-x.val) = -((|u x| ^ exponent n) • x.val)
    rw [smul_neg]
  have hneg : ∫ x : Sphere n, F x ∂(surface n) = -(∫ x : Sphere n, F x ∂(surface n)) := by
    calc
      ∫ x : Sphere n, F x ∂(surface n)
          = ∫ x : Sphere n, F (antipodal n x) ∂(surface n) := hcomp.symm
      _ = ∫ x : Sphere n, -F x ∂(surface n) := by simp_rw [hodd]
      _ = -(∫ x : Sphere n, F x ∂(surface n)) := integral_neg F
  have h2 : (2 : ℝ) • (∫ x : Sphere n, F x ∂(surface n)) = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel (∫ x : Sphere n, F x ∂(surface n))]
    conv_lhs => rhs; rw [hneg]
  rcases smul_eq_zero.mp h2 with h2zero | hzero
  · norm_num at h2zero
  · exact hzero

/-- Smooth ambient functions have continuous tangential gradient on S^n. -/
private lemma continuous_tangentialGradient_of_contDiff {n : ℕ} {f : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) : Continuous (tangentialGradient f) := by
  have hgrad : Continuous (gradient f) := by
    have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    have hdu : Continuous (InnerProductSpace.toDual ℝ (Space n)).symm :=
      (InnerProductSpace.toDual ℝ (Space n)).symm.continuous
    have heq : gradient f = fun x => (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ f x) := by
      ext x
      rfl
    rw [heq]
    exact hdu.comp hfd
  have h1 : Continuous (fun x : Sphere n => gradient f x.val) := hgrad.comp continuous_subtype_val
  have h2 : Continuous (fun x : Sphere n => x.val) := continuous_subtype_val
  have h3 : Continuous (fun x : Sphere n => inner ℝ (gradient f x.val) x.val) := h1.inner h2
  exact h1.sub (h3.smul h2)

/-- Every smooth ambient function f on R^{n+1} automatically satisfies SobolevGraph on S^n
and lies in L^{2*}(S^n). -/
private theorem sobolevGraph_of_contDiff {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) :
    SobolevGraph (fun x : Sphere n => f x.val) (tangentialGradient f) := by
  refine ⟨memLp_of_continuous n 2 (hf.continuous.comp continuous_subtype_val),
    memLp_of_continuous n 2 (continuous_tangentialGradient_of_contDiff hf), ?_⟩
  intro ε hε
  refine ⟨f, hf, ?_⟩
  simp [hε]

/-- Coordinate projection v ↦ v 0 is smooth on Space n. -/
private lemma contDiff_coord_zero (n : ℕ) : ContDiff ℝ ∞ (fun v : Space n => v 0) := by
  let e0 : Space n := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have hfun : (fun v : Space n => v 0) = (InnerProductSpace.toDual ℝ (Space n) e0) := by
    ext v
    dsimp [e0]
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (Space n) e0).contDiff

/-- Exact gradient of an axisymmetric ambient function f(v) = phi(v 0). -/
private lemma axisymmetric_gradient {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : Space n) :
    gradient (fun w : Space n => φ (w 0)) v =
      (deriv φ (v 0)) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
  let e0 : Space n := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have hproj : ∀ w : Space n, w 0 = inner ℝ e0 w := by
    intro w
    dsimp [e0]
    rw [EuclideanSpace.inner_single_left]
    simp
  have hderiv : HasDerivAt φ (deriv φ (v 0)) (v 0) :=
    (hφ.differentiable (by simp) (v 0)).hasDerivAt
  have hlin : HasFDerivAt (fun w : Space n => w 0) (InnerProductSpace.toDual ℝ (Space n) e0) v := by
    have hfun : (fun w : Space n => w 0) = (InnerProductSpace.toDual ℝ (Space n) e0) := by
      ext w
      exact hproj w
    rw [hfun]
    exact (InnerProductSpace.toDual ℝ (Space n) e0).hasFDerivAt
  have hcomp :
      HasFDerivAt (fun w : Space n => φ (w 0))
        ((deriv φ (v 0)) • InnerProductSpace.toDual ℝ (Space n) e0) v :=
    hderiv.comp_hasFDerivAt v hlin
  have hgrad : HasGradientAt (fun w : Space n => φ (w 0)) ((deriv φ (v 0)) • e0) v := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hcomp
  exact hgrad.gradient

/-- Exact pointwise norm-squared of the tangential gradient for an axisymmetric function
f(v) = phi(v 0) on S^n: ||grad_T f(x)||^2 = (deriv phi (x 0))^2 * (1 - (x 0)^2). -/
private theorem axisymmetric_tangentialGradient_norm_sq {n : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Sphere n) :
    ‖tangentialGradient (fun w : Space n => φ (w 0)) x‖ ^ 2 =
      (deriv φ (x.val 0)) ^ 2 * (1 - (x.val 0) ^ 2) := by
  let e0 : Space n := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have hxnorm : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have he0norm : ‖e0‖ = 1 := by
    dsimp [e0]
    simp
  have hinner_e0x : inner ℝ e0 x.val = x.val 0 := by
    dsimp [e0]
    rw [EuclideanSpace.inner_single_left]
    simp
  have htg :
      tangentialGradient (fun w : Space n => φ (w 0)) x =
        (deriv φ (x.val 0)) • (e0 - (x.val 0) • x.val) := by
    unfold tangentialGradient
    dsimp only
    rw [axisymmetric_gradient hφ x.val, inner_smul_left, RCLike.conj_to_real, hinner_e0x,
      smul_sub, smul_smul]
  rw [htg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  rw [norm_sub_sq_real, he0norm, norm_smul, Real.norm_eq_abs, hxnorm, inner_smul_right,
    hinner_e0x]
  rw [mul_one, sq_abs]
  ring

/-- Exact algebraic equivalence between the lower-bound half of IsGLB (quotients n) c*_n and the
division-free sharp improved Sobolev inequality (certified unconditionally using defect_nonneg). -/
private theorem mem_lowerBounds_quotients_iff {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) * ((n : ℝ) - 2) / 4 * ((2 : ℝ) ^ (2 / (n : ℝ)) - 1)) ∈ lowerBounds (quotients n) ↔
      ∀ (u : Sphere n → ℝ) (g : Sphere n → Space n),
        SobolevGraph u g →
        MemLp u (ENNReal.ofReal (exponent n)) (surface n) →
        (∫ x : Sphere n, (|u x| ^ exponent n) • x.val ∂(surface n)) = 0 →
        (n : ℝ) * ((n : ℝ) - 2) / 4 * (2 : ℝ) ^ (2 / (n : ℝ)) * defect u ≤
          ∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n) := by
  constructor
  · intro hlb u g hsg hlp hbar
    have hdef_nonneg : 0 ≤ defect u := defect_nonneg hn hlp
    rcases lt_or_eq_of_le hdef_nonneg with hdef_pos | hdef_zero
    · have ha :
          ((∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n)) -
              ((n : ℝ) * ((n : ℝ) - 2) / 4) * defect u) / defect u ∈ quotients n :=
        ⟨u, g, hsg, hlp, hbar, hdef_pos, rfl⟩
      have hle := hlb ha
      rw [le_div_iff₀ hdef_pos] at hle
      linarith
    · rw [← hdef_zero, mul_zero]
      exact integral_nonneg fun x => sq_nonneg _
  · intro hsob a ha
    rcases ha with ⟨u, g, hsg, hlp, hbar, hdef_pos, rfl⟩
    have hle := hsob u g hsg hlp hbar
    rw [le_div_iff₀ hdef_pos]
    linarith

/-- H1: Sharp improved Sobolev inequality on S^n under a barycenter constraint (division-free
form of the open lower bound in Wang-Zhang Conjecture (7.2), exact equivalence with
c*_n in lowerBounds (quotients n) certified by mem_lowerBounds_quotients_iff). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (u : Sphere n → ℝ) (g : Sphere n → Space n),
      SobolevGraph u g →
      MemLp u (ENNReal.ofReal (exponent n)) (surface n) →
      (∫ x : Sphere n, (|u x| ^ exponent n) • x.val ∂(surface n)) = 0 →
      (n : ℝ) * ((n : ℝ) - 2) / 4 * (2 : ℝ) ^ (2 / (n : ℝ)) * defect u ≤
        ∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n)

/-- H2: Settled 1D even axisymmetric upper bound (antipodal two-bubble construction):
SobolevGraph, MemLp, tangentialGradient, multivariable gradient, and zero barycenter are all
discharged unconditionally in this file. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ ε : ℝ, 0 < ε →
      ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t : ℝ, φ (-t) = φ t) ∧
        0 < defect (fun x : Sphere n => φ (x.val 0)) ∧
        (∫ x : Sphere n, (deriv φ (x.val 0)) ^ 2 * (1 - (x.val 0) ^ 2) ∂(surface n)) <
          ((n : ℝ) * ((n : ℝ) - 2) / 4 * (2 : ℝ) ^ (2 / (n : ℝ)) + ε) *
            defect (fun x : Sphere n => φ (x.val 0))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_34958_c2.main := by
  intro h1 h2 n hn
  refine ⟨(mem_lowerBounds_quotients_iff hn).mpr (h1 n hn), ?_⟩
  intro b hb
  by_contra hlt
  push Not at hlt
  let cstar : ℝ := (n : ℝ) * ((n : ℝ) - 2) / 4 * ((2 : ℝ) ^ (2 / (n : ℝ)) - 1)
  have hε : 0 < b - cstar := sub_pos.mpr hlt
  rcases h2 n hn (b - cstar) hε with ⟨φ, hφ, heven, hdef_pos, hineq⟩
  let f : Space n → ℝ := fun v => φ (v 0)
  have hf : ContDiff ℝ ∞ f := hφ.comp (contDiff_coord_zero n)
  let u : Sphere n → ℝ := fun x => f x.val
  let g : Sphere n → Space n := tangentialGradient f
  have hsg : SobolevGraph u g := sobolevGraph_of_contDiff hf
  have hlp : MemLp u (ENNReal.ofReal (exponent n)) (surface n) :=
    memLp_of_continuous n (ENNReal.ofReal (exponent n)) (hf.continuous.comp continuous_subtype_val)
  have hbar : (∫ x : Sphere n, (|u x| ^ exponent n) • x.val ∂(surface n)) = 0 := by
    refine barycenter_eq_zero_of_even n fun x => ?_
    change φ ((-x.val) 0) = φ (x.val 0)
    have hneg0 : (-x.val) 0 = -(x.val 0) := rfl
    rw [hneg0, heven]
  have hgrad_int :
      (∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n)) =
        ∫ x : Sphere n, (deriv φ (x.val 0)) ^ 2 * (1 - (x.val 0) ^ 2) ∂(surface n) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact axisymmetric_tangentialGradient_norm_sq hφ x
  let a : ℝ :=
    ((∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n)) -
      ((n : ℝ) * ((n : ℝ) - 2) / 4) * defect u) / defect u
  have ha_mem : a ∈ quotients n := ⟨u, g, hsg, hlp, hbar, hdef_pos, rfl⟩
  have hba : b ≤ a := hb ha_mem
  have hab : a < b := by
    dsimp [a]
    rw [div_lt_iff₀ hdef_pos, hgrad_int]
    have hcalc :
        ((n : ℝ) * ((n : ℝ) - 2) / 4 * (2 : ℝ) ^ (2 / (n : ℝ)) + (b - cstar)) * defect u =
          b * defect u + ((n : ℝ) * ((n : ℝ) - 2) / 4) * defect u := by
      dsimp [cstar]
      ring
    linarith
  exact not_lt_of_ge hba hab

end OMA.R_arxiv_2609_34958_c2_R1
