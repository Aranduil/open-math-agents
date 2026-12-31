import OMAStatements.S_three_component_bivariate_gaussian_mixture_modes

/-!
# Eight modes for a three-component bivariate Gaussian mixture

Credit: @soyo-seoul. Developed with OpenAI Codex. The question is the
eight-mode lower bound following Kabata, Matsumoto and Okuno (arXiv:2608.01776).

We first work with unnormalized exponentials of negative definite quadratics.
Eight disjoint closed balls each have a larger value at the center than anywhere
on the boundary. These comparisons persist after a small linear tilt of all
three exponents. Sard's lemma for the logarithmic gradient gives a tilt with
discrete critical points. A radial estimate bounds all local maxima, so there
are only finitely many of them, as needed for Set.ncard.

The final certificate uses exact dyadic input and outward-rounded integer
intervals. Exponentials are bounded by linearizing at scale 2^(-200) with
a quadratic remainder, followed by 200 squarings. Gradient bounds at each center
and Hessian bounds on the whole surrounding box imply the boundary comparisons.
All integer tests use kernel reduction.
-/

namespace Eight
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev Params := Fin 3 → ℝ

def quad (r s a b c : ℝ) (x : E) : ℝ :=
  r * x 0 + s * x 1 - (a * (x 0)^2 + 2 * b * x 0 * x 1 + c * (x 1)^2) / 2

def dens (p r s a b c : Params) (x : E) : ℝ :=
  ∑ i : Fin 3, p i * Real.exp (quad (r i) (s i) (a i) (b i) (c i) x)

def good (p a b c : Params) : Prop :=
  ∀ i, 0 < p i ∧ 0 < a i ∧ (b i)^2 < a i * c i

def peaks (f : E → ℝ) : Prop :=
  ∃ (K : Fin 8 → Set E) (z : Fin 8 → E),
    (∀ i, IsCompact (K i)) ∧ (∀ i, z i ∈ K i) ∧
    (∀ i, ∀ x ∈ frontier (K i), f x < f (z i)) ∧
    Pairwise (fun i j => Disjoint (K i) (K j))

end
end Eight

namespace Eight
open OMA.S_three_component_bivariate_gaussian_mixture_modes

lemma precision_pos {a b c : ℝ} (ha : 0 < a) (h : b^2 < a*c) :
    (!![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro x hx
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  apply pos_of_mul_pos_right _ ha.le
  rw [show a * (x 0 * (a*x 0+b*x 1) + x 1 * (b*x 0+c*x 1)) =
    (a*x 0+b*x 1)^2 + (a*c-b^2)*(x 1)^2 by ring]
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      · exact h0
      · exact h1
    rw [h1]
    simp only [mul_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero h1))

lemma component (p r s a b c : ℝ) (hp : 0 < p) (ha : 0 < a) (h : b^2 < a*c) :
    ∃ (w : ℝ) (μ : E) (Cov : Matrix (Fin 2) (Fin 2) ℝ),
      0 < w ∧ Cov.PosDef ∧ ∀ x : E, w * gaussianDensity μ Cov x =
        p * Real.exp (quad r s a b c x) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;b,c]
  have hM : M.PosDef := precision_pos ha h
  let _ : Invertible M := hM.isUnit.invertible
  let u := (r*c-b*s)/(a*c-b^2)
  let v := (a*s-b*r)/(a*c-b^2)
  let μ : E := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u,v]
  have hd : 0 < a*c-b^2 := sub_pos.mpr h
  have hu : a*u+b*v = r := by
    unfold u v
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,div_eq_iff hd.ne']
    ring
  have hv : b*u+c*v = s := by
    unfold u v
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,div_eq_iff hd.ne']
    ring
  let d := (a*u^2+2*b*u*v+c*v^2)/2
  let Z := (2 * Real.pi)⁻¹ * M⁻¹.det ^ (-(1 : ℝ) / 2)
  have hZ : 0 < Z :=
    mul_pos (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos))
      (Real.rpow_pos_of_pos hM.inv.det_pos _)
  refine ⟨p * Real.exp d / Z, μ, M⁻¹, div_pos (mul_pos hp (Real.exp_pos _)) hZ, hM.inv, ?_⟩
  intro x
  have e : quad r s a b c x =
      d + -(1/2:ℝ) * ((x 0-u)*(a*(x 0-u)+b*(x 1-v)) +
        (x 1-v)*(b*(x 0-u)+c*(x 1-v))) := by
    unfold d quad
    linear_combination -(x 0)*hu - (x 1)*hv
  rw [e,Real.exp_add,gaussianDensity]
  simp only [Matrix.inv_inv_of_invertible,μ,Equiv.apply_symm_apply]
  change p * Real.exp d / Z * (Z * _) = _
  rw [←mul_assoc,div_mul_cancel₀ _ hZ.ne',mul_assoc]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,M]

theorem normalize (p r s a b c : Params) (hg : good p a b c) :
    ∃ (w : Params) (μ : Fin 3 → E) (Cov : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, (Cov i).PosDef) ∧
      0 < A ∧ ∀ x, mixtureDensity w μ Cov x = A * dens p r s a b c x := by
  choose t μ Cov ht hCov he using fun i =>
    component (p i) (r i) (s i) (a i) (b i) (c i) (hg i).1 (hg i).2.1 (hg i).2.2
  have hT : 0 < ∑ i, t i := Finset.sum_pos (fun i _ => ht i) Finset.univ_nonempty
  refine ⟨fun i => (∑ j, t j)⁻¹*t i, μ, Cov, (∑ j, t j)⁻¹,
    fun i => mul_pos (inv_pos.mpr hT) (ht i), ?_, hCov, inv_pos.mpr hT, ?_⟩
  · rw [←Finset.mul_sum,inv_mul_cancel₀ hT.ne']
  intro x
  rw [mixtureDensity,dens,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,he]
end Eight

namespace Eight

lemma radial_bound (r s a b c : ℝ) (ha : 0 < a) (h : b^2 < a*c) (x : E)
    (hx : 0 ≤ r*x 0+s*x 1-(a*(x 0)^2+2*b*x 0*x 1+c*(x 1)^2)) :
    ‖x‖ ≤ (a+c)*(|r|+|s|)/(a*c-b^2) := by
  have hc : 0 < c := pos_of_mul_pos_right ((sq_nonneg b).trans_lt h) ha.le
  have hd : 0 < a*c-b^2 := sub_pos.mpr h
  by_cases e : ‖x‖ = 0
  · rw [e]
    positivity
  have hn : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm e)
  have hl (i : Fin 2) (t : ℝ) : t*x i ≤ |t| * ‖x‖ := by
    have he := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at he
    exact (le_abs_self _).trans (by rw [abs_mul];gcongr)
  have hq : a*(x 0)^2+2*b*x 0*x 1+c*(x 1)^2 ≤ (|r|+|s|)*‖x‖ := by
    linarith only [hx,hl 0 r,hl 1 s]
  have he : ‖x‖^2 = (x 0)^2+(x 1)^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs]
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ a+c by positivity),
    sq_nonneg (a*x 0+b*x 1),sq_nonneg (b*x 0+c*x 1),
    congrArg (fun t => (a*c-b^2)*t) he]

lemma radial_deriv (r s a b c : ℝ) (x : E) :
    HasDerivAt (fun t : ℝ => quad r s a b c (t • x))
      (r*x 0+s*x 1-(a*(x 0)^2+2*b*x 0*x 1+c*(x 1)^2)) 1 := by
  let L := r*x 0+s*x 1
  let Q := a*(x 0)^2+2*b*x 0*x 1+c*(x 1)^2
  have e : (fun t : ℝ => quad r s a b c (t • x)) =
      fun t => t*L-t^2*(Q/2) := by
    funext t
    simp only [quad,L,Q,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [e]
  have u := hasDerivAt_id' (1:ℝ)
  convert (u.mul_const L).sub ((u.pow 2).mul_const (Q/2)) using 1
  all_goals first | rfl | (norm_num [L,Q];ring)

theorem boundedMax (p r s a b c : Params) (hg : good p a b c) :
    ∃ R : ℝ, ∀ x : E, IsLocalMax (dens p r s a b c) x → ‖x‖ ≤ R := by
  let B (i : Fin 3) := (a i+c i)*(|r i|+|s i|)/(a i*c i-(b i)^2)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ B Finset.univ_nonempty
  refine ⟨B j,?_⟩
  intro x hx
  let f (i : Fin 3) (t : ℝ) := p i * Real.exp (quad (r i) (s i) (a i) (b i) (c i) (t • x))
  let S (i : Fin 3) := r i*x 0+s i*x 1-(a i*(x 0)^2+2*b i*x 0*x 1+c i*(x 1)^2)
  let d (i : Fin 3) := p i * (Real.exp (quad (r i) (s i) (a i) (b i) (c i) ((1:ℝ) • x)) * S i)
  have hd : HasDerivAt (∑ i, f i) (∑ i, d i) (1:ℝ) := by
    apply HasDerivAt.sum
    intro i _
    exact ((radial_deriv (r i) (s i) (a i) (b i) (c i) x).exp.const_mul (p i))
  have H : IsLocalMax (∑ i, f i) (1:ℝ) := by
    have he : (∑ i, f i) = dens p r s a b c ∘ (fun t : ℝ => t • x) := by
      funext t
      simp only [Finset.sum_apply,f,Function.comp_apply,dens]
    rw [he]
    apply IsLocalMax.comp_continuous
    · simpa using hx
    · fun_prop
  have hz := H.hasDerivAt_eq_zero hd
  by_contra! hn
  apply (ne_of_lt (show ∑ i, d i < 0 from ?_)) hz
  refine Finset.sum_neg (fun i _ => ?_) Finset.univ_nonempty
  apply mul_neg_of_pos_of_neg (hg i).1
  apply mul_neg_of_pos_of_neg (Real.exp_pos _)
  by_contra! h
  exact hn.not_ge ((radial_bound _ _ _ _ _ (hg i).2.1 (hg i).2.2 x h).trans
    (hj i (Finset.mem_univ i)))

end Eight

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Eight
noncomputable section

theorem regular_dense (f : E → E) (hf : ContDiff ℝ 1 f)
    {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ v ∈ U, ∀ R : ℝ, (closedBall (0 : E) R ∩ {x : E | f x = v}).Finite := by
  let S := {x : E | (fderiv ℝ f x).det = 0}
  have hzero : volume (f '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x _ => ((hf.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt)
      (fun _ h => h)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨v, hv, hreg⟩ : ∃ v ∈ U, v ∉ f '' S := by
    by_contra! hall
    have hle := measure_mono (μ := volume) (hsub.trans (show U ⊆ f '' S from hall))
    exact (measure_ball_pos volume (0 : E) hr).not_ge (hle.trans hzero.le)
  refine ⟨v, hv, fun R => ?_⟩
  apply ((isCompact_closedBall (0 : E) R).inter_right (isClosed_eq hf.continuous continuous_const)).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  have he : f x = v := hx.2
  have hn : (fderiv ℝ f x).det ≠ 0 := fun e => hreg ⟨x, e, he⟩
  let L : E ≃L[ℝ] E :=
    ((fderiv ℝ f x).toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt f (L : E →L[ℝ] E) x := by
    exact hf.contDiffAt.hasStrictFDerivAt one_ne_zero
  let T := hd.toOpenPartialHomeomorph f
  have hsrc : x ∈ T.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨T.source, T.open_source, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hsrc, hx⟩, ?_⟩⟩
  intro y hy
  exact T.injOn hy.1 hsrc (show f y = f x from (show f y = v from hy.2.2).trans he.symm)

def dual : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
  (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv

theorem dual_apply (v x : E) : dual v x = v 0 * x 0 + v 1 * x 1 := by
  change ⟪v, x⟫ = _
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

end
end Eight

open Metric Set Topology Filter
namespace Eight
noncomputable section

/-- Strict boundary gaps in eight disjoint compact sets survive small perturbations. -/
theorem peaks_eventually {f : E → E → ℝ} (hc : Continuous (Function.uncurry f))
    (hp : peaks (f 0)) : ∀ᶠ v in 𝓝 (0 : E), peaks (f v) := by
  obtain ⟨K, z, hK, hz, hm, hd⟩ := hp
  have one (i : Fin 8) : ∀ᶠ v in 𝓝 (0 : E), ∀ x ∈ frontier (K i), f v x < f v (z i) := by
    have hk : IsCompact (frontier (K i)) :=
      (hK i).of_isClosed_subset isClosed_frontier (hK i).isClosed.frontier_subset
    let D := {t : E × E | f t.1 t.2 < f t.1 (z i)}
    have ho : IsOpen D :=
      isOpen_lt hc (hc.comp (continuous_fst.prodMk continuous_const))
    have hs : ({0} : Set E) ×ˢ frontier (K i) ⊆ D := by
      rintro ⟨v, x⟩ ⟨hv, hx⟩
      change v = 0 at hv
      subst v
      exact hm i x hx
    obtain ⟨u,w,hu,_,hu0,hw,hw'⟩ := generalized_tube_lemma isCompact_singleton hk ho hs
    filter_upwards [hu.mem_nhds (hu0 (mem_singleton 0))] with v hv x hx
    exact hw' (show (v, x) ∈ u ×ˢ w from ⟨hv, hw hx⟩)
  filter_upwards [eventually_all.mpr one] with v hv
  exact ⟨K, z, hK, hz, hv, hd⟩

theorem peaks_count {f : E → ℝ} (hc : Continuous f) (hp : peaks f)
    (hf : {x | IsLocalMax f x}.Finite) : 8 ≤ {x | IsLocalMax f x}.ncard := by
  obtain ⟨K,z,hK,hz,hm,hd⟩ := hp
  choose y hy hmax using fun i => (hK i).exists_isMaxOn ⟨z i,hz i⟩ hc.continuousOn
  have hl (i : Fin 8) : IsLocalMax f (y i) := by
    apply (hmax i).isLocalMax
    rw [← mem_interior_iff_mem_nhds]
    by_contra hn
    exact (hm i (y i) ⟨subset_closure (hy i), hn⟩).not_ge (hmax i (hz i))
  have hi : Function.Injective y := by
    intro i j e
    by_contra h
    exact Set.disjoint_left.mp (hd h) (hy i) (e.symm ▸ hy j)
  have h := Set.ncard_le_ncard (show Set.range y ⊆ {x | IsLocalMax f x} by
    rintro _ ⟨i,rfl⟩
    exact hl i) hf
  simpa [Set.ncard_range_of_injective hi] using h

end
end Eight

open Set Topology Filter Metric
open scoped ContDiff
namespace Eight
noncomputable section

lemma dens_pos (p r s a b c : Params) (hg : good p a b c) (x : E) : 0 < dens p r s a b c x :=
  Finset.sum_pos (fun i _ => mul_pos (hg i).1 (Real.exp_pos _)) Finset.univ_nonempty

lemma dens_smooth (p r s a b c : Params) : ContDiff ℝ 2 (dens p r s a b c) := by
  unfold dens quad
  fun_prop

def tilt (p r s a b c : Params) (v : E) : E → ℝ :=
  dens p (fun i => r i - v 0) (fun i => s i - v 1) a b c

lemma tilt_zero (p r s a b c : Params) : tilt p r s a b c 0 = dens p r s a b c := by
  simp [tilt]

lemma tilt_log (p r s a b c : Params) (hg : good p a b c) (v : E) :
    (fun x => Real.log (tilt p r s a b c v x)) =
    (fun x => Real.log (dens p r s a b c x) - dual v x) := by
  ext x
  have he : tilt p r s a b c v x = dens p r s a b c x * Real.exp (-dual v x) := by
    unfold tilt dens
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← Real.exp_add, dual_apply]
    unfold quad
    congr 2
    ring
  rw [he, Real.log_mul (dens_pos p r s a b c hg x).ne' (Real.exp_pos _).ne',
    Real.log_exp, sub_eq_add_neg]

/-- Arbitrarily small linear tilts of the exponent preserve the eight boundary
gaps. A regular value of the original logarithmic gradient makes the critical
points discrete. Only a bounded subset can contain maxima. -/
theorem finite_tilt (p r s a b c : Params) (hg : good p a b c)
    (hp : peaks (dens p r s a b c)) :
    ∃ r' s' : Params, 8 ≤ {x | IsLocalMax (dens p r' s' a b c) x}.ncard := by
  let f := fun x => Real.log (dens p r s a b c x)
  let G : E → E := fun x => dual.symm (fderiv ℝ f x)
  have hf : ContDiff ℝ 2 f :=
    (dens_smooth p r s a b c).log (fun x => (dens_pos p r s a b c hg x).ne')
  have hG : ContDiff ℝ 1 G :=
    dual.symm.contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))
  have ht : Continuous (Function.uncurry (tilt p r s a b c)) := by
    unfold Function.uncurry tilt dens quad
    fun_prop
  have ha : peaks (tilt p r s a b c 0) := by rwa [tilt_zero]
  obtain ⟨v, hv, hfin⟩ := regular_dense G hG
    (U := {v | peaks (tilt p r s a b c v)}) (peaks_eventually ht ha)
  let r' := fun i => r i - v 0
  let s' := fun i => s i - v 1
  refine ⟨r', s', peaks_count (dens_smooth p r' s' a b c).continuous hv ?_⟩
  obtain ⟨R, hR⟩ := boundedMax p r' s' a b c hg
  apply (hfin R).subset
  intro x hx
  refine ⟨mem_closedBall_zero_iff.mpr (hR x hx), ?_⟩
  have hm : IsLocalMax (fun z => Real.log (tilt p r s a b c v z)) x := by
    change IsLocalMax (tilt p r s a b c v) x at hx
    filter_upwards [hx] with y hy
    exact Real.log_le_log (dens_pos p r' s' a b c hg y) hy
  rw [tilt_log p r s a b c hg] at hm
  have hz := hm.fderiv_eq_zero
  change fderiv ℝ (fun z => f z - dual v z) x = 0 at hz
  rw [fderiv_fun_sub (hf.differentiable (by norm_num) x) (dual v).differentiableAt,
    (dual v).fderiv, sub_eq_zero] at hz
  change dual.symm (fderiv ℝ f x) = v
  rw [hz, ContinuousLinearEquiv.symm_apply_apply]

end
end Eight

/-!
# Eight disjoint regions of strict boundary decrease

A radial ray from a proposed center z to the boundary has direction v
of length ρ. Along the ray the second derivative is at most −lρ², and
the directional derivative at the center is strictly below lρ²/2.
Two applications of monotonicity give the strict comparison at t=1.
-/

namespace Eight
noncomputable section

def fx (p r s a b c : Params) (x : E) : ℝ :=
  ∑ i : Fin 3, p i * Real.exp (quad (r i) (s i) (a i) (b i) (c i) x) *
    (r i - a i * x 0 - b i * x 1)

def fy (p r s a b c : Params) (x : E) : ℝ :=
  ∑ i : Fin 3, p i * Real.exp (quad (r i) (s i) (a i) (b i) (c i) x) *
    (s i - b i * x 0 - c i * x 1)

def hxx (p r s a b c : Params) (x : E) : ℝ :=
  ∑ i : Fin 3, p i * Real.exp (quad (r i) (s i) (a i) (b i) (c i) x) *
    (a i - (r i - a i * x 0 - b i * x 1)^2)

def hxy (p r s a b c : Params) (x : E) : ℝ :=
  ∑ i : Fin 3, p i * Real.exp (quad (r i) (s i) (a i) (b i) (c i) x) *
    (b i - (r i - a i * x 0 - b i * x 1) * (s i - b i * x 0 - c i * x 1))

def hyy (p r s a b c : Params) (x : E) : ℝ :=
  ∑ i : Fin 3, p i * Real.exp (quad (r i) (s i) (a i) (b i) (c i) x) *
    (c i - (s i - b i * x 0 - c i * x 1)^2)

end
end Eight

namespace Eight
noncomputable section
open Finset

def raySlope (r s a b c : ℝ) (x v : E) :=
  (r-a*x 0-b*x 1)*v 0 + (s-b*x 0-c*x 1)*v 1

def rayQ (a b c : ℝ) (v : E) :=
  a*(v 0)^2 + 2*b*v 0*v 1 + c*(v 1)^2

lemma ray_coord (z v : E) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (z+u • v) i) (v i) t := by
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  simpa using (((hasDerivAt_id' t).mul_const (v i)).const_add (z i))

lemma ray_quad (r s a b c : ℝ) (z v : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => quad r s a b c (z+u • v))
      (raySlope r s a b c (z+t • v) v) t := by
  have x := ray_coord z v 0 t
  have y := ray_coord z v 1 t
  have e := ((x.const_mul r).add (y.const_mul s)).sub
    (((((x.pow 2).const_mul a).add ((x.const_mul (2*b)).mul y)).add
       ((y.pow 2).const_mul c)).div_const 2)
  unfold quad raySlope
  convert e using 1 <;> first | rfl | (dsimp only; ring)

lemma ray_slope (r s a b c : ℝ) (z v : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => raySlope r s a b c (z+u • v) v)
      (-rayQ a b c v) t := by
  have x := ray_coord z v 0 t
  have y := ray_coord z v 1 t
  have e := ((((x.const_mul a).const_sub r).sub (y.const_mul b)).mul_const (v 0)).add
    ((((x.const_mul b).const_sub s).sub (y.const_mul c)).mul_const (v 1))
  unfold raySlope rayQ
  convert e using 1 <;> first | rfl | (dsimp only; ring)

def rayGrad (p r s a b c : Params) (x v : E) : ℝ :=
  ∑ i : Fin 3, p i * Real.exp (quad (r i) (s i) (a i) (b i) (c i) x) *
    raySlope (r i) (s i) (a i) (b i) (c i) x v

lemma ray_first (p r s a b c : Params) (z v : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => dens p r s a b c (z+u • v))
      (rayGrad p r s a b c (z+t • v) v) t := by
  unfold dens rayGrad
  refine HasDerivAt.fun_sum (A:=fun (i : Fin 3) (u : ℝ) =>
    p i * Real.exp (quad (r i) (s i) (a i) (b i) (c i) (z+u • v))) ?_
  intro i _
  rw [mul_assoc]
  exact (ray_quad (r i) (s i) (a i) (b i) (c i) z v t).exp.const_mul (p i)

lemma ray_grad_eq (p r s a b c : Params) (x v : E) :
    rayGrad p r s a b c x v = fx p r s a b c x * v 0 + fy p r s a b c x * v 1 := by
  unfold rayGrad fx fy
  rw [sum_mul,sum_mul,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold raySlope; ring

lemma ray_second (p r s a b c : Params) (z v : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => rayGrad p r s a b c (z+u • v) v)
      (-rayQ (hxx p r s a b c (z+t • v)) (hxy p r s a b c (z+t • v))
        (hyy p r s a b c (z+t • v)) v) t := by
  unfold rayGrad rayQ hxx hxy hyy
  rw [mul_sum, sum_mul,sum_mul,sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib,←sum_neg_distrib]
  refine HasDerivAt.fun_sum (A:=fun (i : Fin 3) (u : ℝ) =>
    p i * Real.exp (quad (r i) (s i) (a i) (b i) (c i) (z+u • v)) *
      raySlope (r i) (s i) (a i) (b i) (c i) (z+u • v) v) ?_
  intro i _
  have e := ((ray_quad (r i) (s i) (a i) (b i) (c i) z v t).exp.const_mul (p i)).mul
    (ray_slope (r i) (s i) (a i) (b i) (c i) z v t)
  convert e using 1 <;> first | rfl | (dsimp only [raySlope,rayQ]; ring)

end
end Eight

namespace Eight
noncomputable section
open Set Metric

lemma ray_antitone {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (hneg : ∀ t ∈ Icc (0:ℝ) 1, g t ≤ 0) : AntitoneOn f (Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun t _ => (h t).continuousAt.continuousWithinAt
  · exact fun t _ => (h t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(h t).deriv]
    exact hneg t (interior_subset ht)

lemma ray_gap {f g h : ℝ → ℝ} {L : ℝ} (df : ∀ t, HasDerivAt f (g t) t)
    (dg : ∀ t, HasDerivAt g (h t) t)
    (hg : g 0 < L/2) (hh : ∀ t ∈ Icc (0:ℝ) 1, h t ≤ -L) : f 1 < f 0 := by
  have h1 : AntitoneOn (fun t => g t + L*t) (Icc (0:ℝ) 1) := by
    apply ray_antitone (g:=fun t => h t + L)
    · intro t
      convert (dg t).add ((hasDerivAt_id' t).const_mul L) using 1 <;> first | rfl | ring
    · intro t ht
      linarith only [hh t ht]
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h2 : AntitoneOn (fun t => f t - g 0*t + L/2*t^2) (Icc (0:ℝ) 1) := by
    apply ray_antitone (g:=fun t => g t - g 0 + L*t)
    · intro t
      have a := ((df t).sub ((hasDerivAt_id' t).const_mul (g 0))).add
        (((hasDerivAt_id' t).pow 2).const_mul (L/2))
      convert a using 1 <;> first | rfl | ring
    · intro t ht
      have b := h1 h0 ht ht.1
      dsimp only at b
      linarith only [b]
  have c := h2 h0 (right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only at c
  linarith only [c,hg]

lemma ray_pos (A B C l : ℝ) (hA : 0 < A-l) (hd : B^2 < (A-l)*(C-l)) (v : E) :
    l * ‖v‖^2 ≤ rayQ A B C v := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  unfold rayQ
  apply le_of_mul_le_mul_left _ hA
  linarith only [sq_nonneg ((A-l)*v 0+B*v 1),
    mul_le_mul_of_nonneg_right hd.le (sq_nonneg (v 1))]

lemma ray_norm (v : E) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

lemma ray_in (z v : E) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |(z+t • v) i-z i| ≤ ‖v‖ := by
  rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (ray_norm v i)

lemma ray_inner (x y : ℝ) (v : E) :
    x*v 0 + y*v 1 ≤ (|x|+|y|)*‖v‖ := by
  rw [add_mul]
  apply add_le_add
  · exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (ray_norm v 0) (abs_nonneg _))
  · exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (ray_norm v 1) (abs_nonneg _))

end
end Eight

namespace Eight
noncomputable section
open Set Metric

theorem peaks_of_bounds (p r s a b c : Params) (z : Fin 8 → E) (ρ l : ℝ)
    (hρ : 0 < ρ) (_hl : 0 < l)
    (hsep : ∀ i j, i ≠ j → 2*ρ < |z i 0 - z j 0|)
    (hgrad : ∀ i, |fx p r s a b c (z i)| + |fy p r s a b c (z i)| < ρ*l/2)
    (hcurv : ∀ i (x : E), |x 0 - z i 0| ≤ ρ → |x 1 - z i 1| ≤ ρ →
      0 < hxx p r s a b c x - l ∧
      (hxy p r s a b c x)^2 < (hxx p r s a b c x - l) * (hyy p r s a b c x - l)) :
    peaks (dens p r s a b c) := by
  refine ⟨fun i => closedBall (z i) ρ, z,fun i => isCompact_closedBall _ _,
    fun i => mem_closedBall_self hρ.le, ?_, ?_⟩
  · intro i x hx
    let v := x-z i
    have hv : ‖v‖ = ρ := by
      rw [show ‖v‖ = dist x (z i) from (dist_eq_norm _ _).symm]
      exact mem_sphere.mp (frontier_closedBall_subset_sphere hx)
    have h := ray_gap (L:=l*‖v‖^2) (ray_first p r s a b c (z i) v)
      (ray_second p r s a b c (z i) v)
    have h0 : rayGrad p r s a b c (z i+(0:ℝ) • v) v < l*‖v‖^2/2 := by
      rw [zero_smul,add_zero,ray_grad_eq]
      refine lt_of_le_of_lt (ray_inner _ _ v) ?_
      rw [hv]
      linarith only [mul_lt_mul_of_pos_right (hgrad i) hρ]
    specialize h h0 (by
      intro t ht
      obtain ⟨hA,hd⟩ := hcurv i (z i+t • v)
        ((ray_in (z i) v 0 ht).trans_eq hv) ((ray_in (z i) v 1 ht).trans_eq hv)
      exact neg_le_neg (ray_pos _ _ _ l hA hd v))
    have hz : z i+v=x := by rw [add_comm]; exact sub_add_cancel _ _
    simpa only [zero_smul,one_smul,add_zero,hz] using h
  · intro i j hij
    apply closedBall_disjoint_closedBall
    rw [dist_eq_norm,←two_mul]
    have e := ray_norm (z i-z j) 0
    rw [PiLp.sub_apply] at e
    exact lt_of_lt_of_le (hsep i j hij) e

end
end Eight

open Eight OMA.S_three_component_bivariate_gaussian_mixture_modes

theorem Eight.fromCertificate (p r s a b c : Params) (z : Fin 8 → E) (ρ l : ℝ)
    (hg : good p a b c) (hρ : 0 < ρ) (hl : 0 < l)
    (hsep : ∀ i j, i ≠ j → 2*ρ < |z i 0 - z j 0|)
    (hgrad : ∀ i, |fx p r s a b c (z i)| + |fy p r s a b c (z i)| < ρ*l/2)
    (hcurv : ∀ i (x : E), |x 0 - z i 0| ≤ ρ → |x 1 - z i 1| ≤ ρ →
      0 < hxx p r s a b c x - l ∧
      (hxy p r s a b c x)^2 < (hxx p r s a b c x - l) * (hyy p r s a b c x - l)) :
    ∃ (w : Fin 3 → ℝ) (μ : Fin 3 → E) (Cov : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, (Cov i).PosDef) ∧
      8 ≤ {x : E | IsLocalMax (mixtureDensity w μ Cov) x}.ncard := by
  obtain ⟨r',s',hcount⟩ := finite_tilt p r s a b c hg
    (peaks_of_bounds p r s a b c z ρ l hρ hl hsep hgrad hcurv)
  obtain ⟨w,μ,Cov,A,hw,hw',hcov,hA,he⟩ := normalize p r' s' a b c hg
  refine ⟨w,μ,Cov,hw,hw',hcov,?_⟩
  have hm : {x | IsLocalMax (mixtureDensity w μ Cov) x} =
      {x | IsLocalMax (dens p r' s' a b c) x} := by
    ext x
    change IsLocalMax _ _ ↔ IsLocalMax _ _
    constructor
    · intro h
      filter_upwards [h] with y hy
      change mixtureDensity w μ Cov y ≤ mixtureDensity w μ Cov x at hy
      rwa [he, he, mul_le_mul_iff_right₀ hA] at hy
    · intro h
      filter_upwards [h] with y hy
      change mixtureDensity w μ Cov y ≤ mixtureDensity w μ Cov x
      rw [he, he]
      exact mul_le_mul_of_nonneg_left hy hA.le
  rwa [hm]

namespace Eight.Cert
def denom : ℤ := 2^200
def scale : ℤ := denom^2
structure I where
  lo : ℤ
  hi : ℤ

def singleton (a : ℤ) : I := ⟨a,a⟩
def add (x y : I) : I := ⟨x.lo+y.lo,x.hi+y.hi⟩
def sub (x y : I) : I := ⟨x.lo-y.hi,x.hi-y.lo⟩
def mul (x y : I) : I :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d) / scale, max (max a b) (max c d) / scale + 1⟩
def half (x : I) : I := ⟨x.lo/2,x.hi/2+1⟩
def start (x : I) : I := ⟨scale + x.lo / denom - 1025, scale + x.hi / denom + 1025⟩
def doubleStep (x : I) : I :=
  ⟨((max 0 x.lo)^2)/scale, x.hi^2/scale+1⟩
def repeatStep : ℕ → I → I
  | 0, x => x
  | n+1, x => doubleStep (repeatStep n x)
def expI (x : I) := repeatStep 200 (start x)

def covers (x : I) (a : ℝ) : Prop :=
  (x.lo : ℝ) ≤ a * scale ∧ a * scale ≤ x.hi

theorem scale_pos : (0 : ℝ) < scale := by norm_num [scale,denom]
theorem denom_pos : (0 : ℝ) < denom := by norm_num [denom]
theorem denom_sq : (denom:ℝ)^2 = scale := by simp only [scale, Int.cast_pow]
end Eight.Cert

namespace Eight.Cert

private theorem divLo {a d : ℤ} {x : ℝ} (hd : 0 < (d:ℝ)) (ha : (a : ℝ) ≤ x * d) :
    ((a / d : ℤ) : ℝ) ≤ x := by
  apply (mul_le_mul_iff_left₀ hd).mp
  refine le_trans ?_ ha
  have h : 0 < d := by exact_mod_cast hd
  exact_mod_cast Int.ediv_mul_le a h.ne'

private theorem divHi {a d : ℤ} {x : ℝ} (hd : 0 < (d:ℝ)) (ha : x * d ≤ (a:ℝ)) :
    x ≤ ((a / d + 1 : ℤ) : ℝ) := by
  apply (mul_le_mul_iff_left₀ hd).mp
  refine le_trans ha ?_
  have h : 0 < d := by exact_mod_cast hd
  exact_mod_cast (Int.lt_ediv_add_one_mul_self a h).le

variable {x y : I} {a b : ℝ}

theorem covers.add (hx : covers x a) (hy : covers y b) :
    covers (add x y) (a+b) := by
  simp only [covers, Cert.add, Int.cast_add, add_mul]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem covers.sub (hx : covers x a) (hy : covers y b) :
    covers (sub x y) (a-b) := by
  simp only [covers, Cert.sub, Int.cast_sub, sub_mul]
  exact ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem covers.half (hx : covers x a) : covers (half x) (a/2) := by
  have h : (0:ℝ) < (↑(2:ℤ):ℝ) := by norm_num
  constructor
  · apply divLo h
    push_cast
    linarith only [hx.1]
  · apply divHi h
    push_cast
    linarith only [hx.2]

private theorem corners (a b c d x y : ℝ) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
    x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have aux (t : ℝ) : min (t*c) (t*d) ≤ t*y ∧ t*y ≤ max (t*c) (t*d) := by
    rcases le_total 0 t with h|h
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h),
        le_trans (mul_le_mul_of_nonneg_left hy.2 h) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 h),
        le_trans (mul_le_mul_of_nonpos_left hy.1 h) (le_max_left _ _)⟩
  rcases le_total 0 y with h|h
  · exact ⟨le_trans (min_le_left _ _) ((aux a).1.trans (mul_le_mul_of_nonneg_right hx.1 h)),
      le_trans (mul_le_mul_of_nonneg_right hx.2 h) ((aux b).2.trans (le_max_right _ _))⟩
  · exact ⟨le_trans (min_le_right _ _) ((aux b).1.trans (mul_le_mul_of_nonpos_right hx.2 h)),
      le_trans (mul_le_mul_of_nonpos_right hx.1 h) ((aux a).2.trans (le_max_left _ _))⟩

theorem covers.mul (hx : covers x a) (hy : covers y b) :
    covers (mul x y) (a*b) := by
  have hc := corners x.lo x.hi y.lo y.hi (a*scale) (b*scale) hx hy
  rw [show a*scale*(b*scale) = a*b*scale*scale by ring] at hc
  constructor
  · apply divLo scale_pos
    exact_mod_cast hc.1
  · apply divHi scale_pos
    exact_mod_cast hc.2

theorem covers.sq (hx : covers x a) : covers (Cert.mul x x) (a^2) := by
  rw [pow_two]
  exact hx.mul hx

theorem covers.doubleStep (hx : covers x a) (ha : 0 ≤ a) :
    covers (doubleStep x) (a*a) := by
  have hp := mul_nonneg ha scale_pos.le
  have h1 := pow_le_pow_left₀ (le_max_left (0:ℝ) x.lo) (max_le hp hx.1) 2
  have h2 := pow_le_pow_left₀ hp hx.2 2
  rw [show (a*scale)^2 = a*a*scale*scale by ring] at h1 h2
  constructor
  · apply divLo scale_pos
    exact_mod_cast h1
  · apply divHi scale_pos
    exact_mod_cast h2

theorem covers.repeat (hx : covers x (Real.exp a)) (n : ℕ) :
    covers (repeatStep n x) (Real.exp (a * 2^n)) := by
  induction n with
  | zero => simpa [repeatStep] using hx
  | succ n ih =>
    rw [repeatStep, pow_succ, ← mul_assoc, mul_two, Real.exp_add]
    exact ih.doubleStep (Real.exp_pos _).le

def safe (x : I) : Bool := decide (-32*scale ≤ x.lo ∧ x.hi ≤ 32*scale)

theorem covers.exp (hx : covers x a) (hs : safe x) : covers (expI x) (Real.exp a) := by
  have h := of_decide_eq_true hs
  have h1 : (-32:ℝ)*scale ≤ (x.lo:ℝ) := by exact_mod_cast h.1
  have h2 : (x.hi:ℝ) ≤ 32*(scale:ℝ) := by exact_mod_cast h.2
  have ha : |a| ≤ 32 := abs_le.mpr ⟨(mul_le_mul_iff_left₀ scale_pos).mp (h1.trans hx.1),
    (mul_le_mul_iff_left₀ scale_pos).mp (hx.2.trans h2)⟩
  have hd : (32:ℝ) ≤ denom := by norm_num [denom]
  have ht : |a / (denom:ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos denom_pos]
    exact (div_le_one denom_pos).mpr (ha.trans hd)
  have ht2 := Real.abs_exp_sub_one_sub_id_le ht
  have hh := mul_le_mul_of_nonneg_right ht2 scale_pos.le
  rw [div_pow,denom_sq, div_mul_cancel₀ _ scale_pos.ne',← abs_of_pos scale_pos,
    ← abs_mul] at hh
  have hb : a^2 ≤ 1024 := by nlinarith [sq_abs a,abs_nonneg a]
  have de := abs_le.mp (hh.trans hb)
  have eq : a / (denom:ℝ) * scale * denom = a * scale := by
    field_simp [denom_pos.ne']
  have hl := divLo denom_pos (hx.1.trans_eq eq.symm)
  have hu := divHi denom_pos (le_trans (le_of_eq eq) hx.2)
  have he : covers (start x) (Real.exp (a / denom)) := by
    unfold covers start
    push_cast at hu ⊢
    constructor <;> linarith only [hl, hu, de.1,de.2]
  have hr := he.repeat 200
  have ed : (denom:ℝ) = (2:ℝ)^200 := by norm_num [denom]
  rw [← ed,div_mul_cancel₀ _ denom_pos.ne'] at hr
  exact hr
end Eight.Cert

namespace Eight.Cert

noncomputable def val (n : ℤ) : ℝ := (n : ℝ) / (scale : ℝ)

def pp : Fin 3 → ℤ := ![
    467086652756610882065276570954432316217480747983674088878997156718363743541583734980296062922179204265260595874257674106,
    919922599044570875121947526706764600411072534429710455992488924659370331423169493256222722280804862601313240616866050166,
    1196242512119855130115024705452842749101404738303901627003798864792105855672724787712420388040113852883379472401481151599]

def rr : Fin 3 → ℤ := ![
    4301278275457881271987323679545025227618097598496301425122474068302185719051958837446340567304788928617429882903727982781,
    -2975294399626403536110407544627378112020039638088910477363676311711205207699483677104595496112061748003082208647590245146,
    608547913481762514691623886545282753495896165456990218014992873370894184451708095859384155944763425961811261054583209569]

def ss : Fin 3 → ℤ := ![
    3279395196609733388945891201445319975872292486487876312560288976470628067040519569212327868701776790090951408196227393982,
    1717632120240008206915599678621373802860127123917110975377715016144560997671788457846323137483030948612119248751181332722,
    -2601354041966930433573413073735783967124905406106963837833662978065577866352173830737717980858683076727243540659255429932]

def aa : Fin 3 → ℤ := ![
    2407735759583564017963881530860212632920462557766269548210434893861389762792111216477078600891713336505407716686271310278,
    1973925442085322200788060260463155391519768378817597336518248178017138970685125871184770180672970816040917244145055944129,
    3119142007011855967964314590275481693323447441407896549262526891039333664031786596148558690335221339791885290833568855603]

def bb : Fin 3 → ℤ := ![
    2266042626017406731937617411188596309897515331631816344186178549459392345249610300319180273066492563500200123552065541792,
    -1729682150867920985132693381188211343393577207331595588098107604668027576635124270876166340909799432641945223978478827854,
    443267063444097295090403111808839603384848340317478176034484815104542556756680275546617710489086453778852043052913643309]

def cc : Fin 3 → ℤ := ![
    2458220810445302486128998361493081211632853895455867895663658791160888448016802290861121711629514451390556249360699185452,
    2804399221393030956216121729050359908712252760513473626865564302299132014827610811832219607742541380103475975306185409778,
    2459922101719107501421340764800815565982040113354925359563743369848275846607327919102287175158102334945759690673696567610]

def xx : Fin 8 → ℤ := ![
    -93993895562363472663475457860909632225601290858983735867036000578079573441413019484519090859397017064266875459808008759,
    -70495421671772604497606593395682224169200968144237801900277000433559680081059764613389318144547762798200156594856006569,
    -46996947781181736331737728930454816112800645429491867933518000289039786720706509742259545429698508532133437729904004379,
    -23498473890590868165868864465227408056400322714745933966759000144519893360353254871129772714849254266066718864952002190,
    0,
    899533473695996861841569104797860247310037121329949389874170535031545935509727971692286366347199333338409945725407951122,
    964977995363792509778226723700464688251403019625302055310645955198645073341470407577641253440194459775032611257422499195,
    10327022666803558367247095952589636748290822332873185977583719461813232501285065506172498142507821869219542619189596205686]

def yy : Fin 8 → ℤ := ![
    -462196868208324795653001723577566310689127815594431928110110582094534935558883578143495037478395698934943960470334448,
    -259615918423087470472395382027890444964615172935632943316102313103141497350295654401912896005662471394819176226513005,
    -115160585350558752912106336336483511468241039893313457376636103780993888845505847577168801531198926532258589605047732,
    -28632865287684467657690786012931911526285862939245641164007086110715079938020000082992541157529507640064314142588136,
    170532419366781840337830933544577750504313248623213637016157827041664886991504354624102888732789335080991468105317,
    334408934478135709828162309295816282382370726199934051838826704821006595203398287119956023532173607447544767981967120536,
    -1143008213287768878598521305343701297182796866736076467891470757130386575567497407963033437251435713005714669040316800463,
    -6074441674278508858284322644747083892983399686959254979237439062798086514136331437513080795882476980171612539154750676385]

def rad : ℤ := 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280138
def curv : ℤ := 25822498780869085896559191720030118743297057928292235128306593565406476220168411946296453532801378314
noncomputable def center (i : Fin 8) : E := !₂[val (xx i), val (yy i)]

theorem center0 (i : Fin 8) : center i 0 = val (xx i) := by rfl
theorem center1 (i : Fin 8) : center i 1 = val (yy i) := by rfl

theorem rad_pos : 0 < val rad :=
  div_pos (by exact_mod_cast (by decide : 0 < rad)) scale_pos

theorem curv_pos : 0 < val curv :=
  div_pos (by exact_mod_cast (by decide : 0 < curv)) scale_pos

theorem good_inputs : good (val ∘ pp) (val ∘ aa) (val ∘ bb) (val ∘ cc) := by
  have he : ∀ i : Fin 3, 0 < pp i ∧ 0 < aa i ∧ (bb i)^2 < aa i * cc i := by decide
  intro i
  obtain ⟨hp,ha,hd⟩ := he i
  refine ⟨div_pos (by exact_mod_cast hp) scale_pos,
     div_pos (by exact_mod_cast ha) scale_pos,?_⟩
  simp only [Function.comp_apply,val,div_pow,div_mul_div_comm,←pow_two]
  exact div_lt_div_of_pos_right (by exact_mod_cast hd) (pow_pos scale_pos 2)

set_option maxHeartbeats 1200000 in
theorem apart : ∀ i j : Fin 8, i ≠ j → 2 * val rad < |center i 0 - center j 0| := by
  have he : ∀ i j : Fin 8, i ≠ j → 2 * rad < |xx i - xx j| := by decide
  intro i j hij
  rw [center0,center0,val,val,val,←sub_div,abs_div,abs_of_pos scale_pos,←mul_div_assoc]
  have ha := (Int.cast_lt (R:=ℝ)).mpr (he i j hij)
  rw [Int.cast_mul,Int.cast_ofNat,Int.cast_abs,Int.cast_sub] at ha
  exact div_lt_div_of_pos_right ha scale_pos

end Eight.Cert

namespace Eight.Cert
noncomputable section

theorem val_mul (m : ℤ) : val m * scale = m :=
  div_mul_cancel₀ _ scale_pos.ne'

theorem covers_val (m : ℤ) : covers (singleton m) (val m) := by
  simp [covers, singleton,val_mul]

def zone (m : ℤ) : I := ⟨m - rad, m + rad⟩

theorem covers_zone {a : ℝ} {m : ℤ} (h : |a-val m| ≤ val rad) : covers (zone m) a := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  have h3 := mul_le_mul_of_nonneg_right h1 scale_pos.le
  have h4 := mul_le_mul_of_nonneg_right h2 scale_pos.le
  rw [sub_mul,val_mul,neg_mul,val_mul] at h3
  rw [sub_mul,val_mul,val_mul] at h4
  unfold covers zone
  push_cast
  constructor <;> linarith

def lin (r a b : ℤ) (x y : I) : I :=
  sub (sub (singleton r) (mul (singleton a) x)) (mul (singleton b) y)

def exponent (i : Fin 3) (x y : I) : I :=
  sub (add (mul (singleton (rr i)) x) (mul (singleton (ss i)) y))
    (half (add (add (mul (singleton (aa i)) (mul x x))
      (mul (mul (add (singleton (bb i)) (singleton (bb i))) x) y))
      (mul (singleton (cc i)) (mul y y))))

def wt (i : Fin 3) (x y : I) : I := mul (singleton (pp i)) (expI (exponent i x y))

def uu (i : Fin 3) := lin (rr i) (aa i) (bb i)
def vv (i : Fin 3) := lin (ss i) (bb i) (cc i)
def hhxx (i : Fin 3) (x y : I) := sub (singleton (aa i)) (mul (uu i x y) (uu i x y))
def hhxy (i : Fin 3) (x y : I) := sub (singleton (bb i)) (mul (uu i x y) (vv i x y))
def hhyy (i : Fin 3) (x y : I) := sub (singleton (cc i)) (mul (vv i x y) (vv i x y))

def sum3 (f : Fin 3 → I) := add (add (f 0) (f 1)) (f 2)
def total (t : Fin 3 → I → I → I) (x y : I) :=
  sum3 (fun i => mul (wt i x y) (t i x y))
def inRange (x y : I) :=
  safe (exponent 0 x y) && safe (exponent 1 x y) && safe (exponent 2 x y)

theorem lin_spec {x y : I} {z : E} (hx : covers x (z 0)) (hy : covers y (z 1))
    (r a b : ℤ) :
    covers (lin r a b x y) (val r - val a * z 0 - val b * z 1) :=
  ((covers_val r).sub ((covers_val a).mul hx)).sub ((covers_val b).mul hy)

theorem exponent_spec {x y : I} {z : E} (hx : covers x (z 0)) (hy : covers y (z 1))
    (i : Fin 3) :
    covers (exponent i x y) (quad (val (rr i)) (val (ss i)) (val (aa i))
      (val (bb i)) (val (cc i)) z) := by
  unfold quad
  rw [two_mul]
  exact (((covers_val _).mul hx).add ((covers_val _).mul hy)).sub
    (((((covers_val _).mul hx.sq).add
      ((((covers_val _).add (covers_val _)).mul hx).mul hy)).add
      ((covers_val _).mul hy.sq)).half)

theorem total_spec {x y : I} {z : E} (hx : covers x (z 0)) (hy : covers y (z 1))
    (hs : inRange x y) (t : Fin 3 → I → I → I) (f : Fin 3 → ℝ)
    (ht : ∀ i, covers (t i x y) (f i)) :
    covers (total t x y) (∑ i : Fin 3, val (pp i) *
      Real.exp (quad (val (rr i)) (val (ss i)) (val (aa i)) (val (bb i)) (val (cc i)) z) *
      f i) := by
  have h (i : Fin 3) : safe (exponent i x y) := by
    simp only [inRange, Bool.and_eq_true] at hs
    fin_cases i
    · exact hs.1.1
    · exact hs.1.2
    · exact hs.2
  have hw (i : Fin 3) := ((covers_val (pp i)).mul
      ((exponent_spec hx hy i).exp (h i))).mul (ht i)
  rw [Fin.sum_univ_three]
  exact ((hw 0).add (hw 1)).add (hw 2)

def absTop (x : I) : ℤ := max (-x.lo) x.hi
def gradCheck (i : Fin 8) : Bool :=
  let x := singleton (xx i)
  let y := singleton (yy i)
  inRange x y && decide
    (2 * (absTop (total uu x y) + absTop (total vv x y)) * scale < rad * curv)

def hessCheck (i : Fin 8) : Bool :=
  let x := zone (xx i)
  let y := zone (yy i)
  let A := (total hhxx x y).lo - curv
  let B := absTop (total hhxy x y)
  let C := (total hhyy x y).lo - curv
  inRange x y && decide (0 < A ∧ B^2 < A*C)

theorem covers.absTop {x : I} {a : ℝ} (h : covers x a) :
    |a| * scale ≤ (absTop x : ℝ) := by
  rw [← abs_of_pos scale_pos, ← abs_mul]

  unfold Cert.absTop
  push_cast
  exact abs_le.mpr ⟨by linarith only [h.1, le_max_left (-(x.lo:ℝ)) (x.hi:ℝ)],
    h.2.trans (le_max_right _ _)⟩
end
end Eight.Cert

namespace Eight.Cert
noncomputable section

theorem gradBound {A B : I} {x y : ℝ}
    (ha : covers A x) (hb : covers B y)
    (h : 2 * (absTop A + absTop B) * scale < rad * curv) :
    |x| + |y| < val rad * val curv / 2 := by
  have hr : (2:ℝ) * ((absTop A:ℝ) + (absTop B:ℝ)) * scale < (rad:ℝ) * curv :=
    by exact_mod_cast h
  have h1 := add_le_add ha.absTop hb.absTop
  rw [← add_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)) scale_pos.le
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos scale_pos)).mp
  rw [← val_mul rad, ← val_mul curv] at hr
  linarith only [h2.trans_lt hr]

theorem hessBound {A B C : I} {u v w : ℝ} (ha : covers A u) (hb : covers B v)
    (hc : covers C w)
    (h : 0 < A.lo - curv ∧ absTop B ^ 2 < (A.lo - curv) * (C.lo - curv)) :
    0 < u - val curv ∧ v^2 < (u - val curv) * (w - val curv) := by
  have h1 : 0 < (A.lo:ℝ) - curv := by exact_mod_cast h.1
  have h2 : (absTop B : ℝ)^2 < ((A.lo:ℝ)-curv) * ((C.lo:ℝ)-curv) :=
    by exact_mod_cast h.2
  have h3 : 0 < (C.lo:ℝ)-curv :=
    pos_of_mul_pos_right ((sq_nonneg _).trans_lt h2) h1.le
  have la : (A.lo:ℝ)-curv ≤ (u - val curv) * scale := by
    rw [sub_mul,val_mul]; exact sub_le_sub ha.1 le_rfl
  have lc : (C.lo:ℝ)-curv ≤ (w - val curv) * scale := by
    rw [sub_mul,val_mul]; exact sub_le_sub hc.1 le_rfl
  have lb := pow_le_pow_left₀ (mul_nonneg (abs_nonneg v) scale_pos.le) hb.absTop 2
  rw [mul_pow,sq_abs] at lb
  refine ⟨pos_of_mul_pos_left (h1.trans_le la) scale_pos.le,?_⟩
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos scale_pos)).mp
  have hp := mul_le_mul la lc h3.le (h1.trans_le la).le
  linarith only [lb.trans_lt (h2.trans_le hp)]

theorem center_grad (i : Fin 8) (h : gradCheck i) :
    |fx (val ∘ pp) (val ∘ rr) (val ∘ ss) (val ∘ aa) (val ∘ bb) (val ∘ cc) (center i)| +
    |fy (val ∘ pp) (val ∘ rr) (val ∘ ss) (val ∘ aa) (val ∘ bb) (val ∘ cc) (center i)| <
      val rad * val curv / 2 := by
  have hx : covers (singleton (xx i)) (center i 0) := by rw [center0]; exact covers_val _
  have hy : covers (singleton (yy i)) (center i 1) := by rw [center1]; exact covers_val _
  simp only [gradCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have hu := total_spec hx hy h.1 uu
    (fun j => val (rr j) - val (aa j) * center i 0 - val (bb j) * center i 1)
    (fun j => lin_spec hx hy _ _ _)
  have hv := total_spec hx hy h.1 vv
    (fun j => val (ss j) - val (bb j) * center i 0 - val (cc j) * center i 1)
    (fun j => lin_spec hx hy _ _ _)
  exact gradBound hu hv h.2

theorem zone_hess (i : Fin 8) (h : hessCheck i) (z : E)
    (hx0 : |z 0 - center i 0| ≤ val rad) (hy0 : |z 1 - center i 1| ≤ val rad) :
    0 < hxx (val ∘ pp) (val ∘ rr) (val ∘ ss) (val ∘ aa) (val ∘ bb) (val ∘ cc) z - val curv ∧
    (hxy (val ∘ pp) (val ∘ rr) (val ∘ ss) (val ∘ aa) (val ∘ bb) (val ∘ cc) z)^2 <
      (hxx (val ∘ pp) (val ∘ rr) (val ∘ ss) (val ∘ aa) (val ∘ bb) (val ∘ cc) z - val curv) *
      (hyy (val ∘ pp) (val ∘ rr) (val ∘ ss) (val ∘ aa) (val ∘ bb) (val ∘ cc) z - val curv) := by
  rw [center0] at hx0
  rw [center1] at hy0
  have hx := covers_zone hx0
  have hy := covers_zone hy0
  simp only [hessCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  let U (j : Fin 3) := val (rr j) - val (aa j) * z 0 - val (bb j) * z 1
  let V (j : Fin 3) := val (ss j) - val (bb j) * z 0 - val (cc j) * z 1
  have hu (j : Fin 3) := lin_spec hx hy (rr j) (aa j) (bb j)
  have hv (j : Fin 3) := lin_spec hx hy (ss j) (bb j) (cc j)
  have hA := total_spec hx hy h.1 hhxx (fun j => val (aa j) - (U j)^2)
    (fun j => (covers_val (aa j)).sub (hu j).sq)
  have hB := total_spec hx hy h.1 hhxy (fun j => val (bb j) - U j * V j)
    (fun j => (covers_val (bb j)).sub ((hu j).mul (hv j)))
  have hC := total_spec hx hy h.1 hhyy (fun j => val (cc j) - (V j)^2)
    (fun j => (covers_val (cc j)).sub (hv j).sq)
  exact hessBound hA hB hC h.2

set_option maxHeartbeats 2400000 in
theorem gradOK : ∀ i : Fin 8, gradCheck i := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 2400000 in
theorem hessOK : ∀ i : Fin 8, hessCheck i := by
  intro i
  fin_cases i <;> decide +kernel

end
end Eight.Cert
namespace Eight
open Cert
theorem certified_data : ∃ (p r s a b c : Params) (z : Fin 8 → E) (ρ l : ℝ),
    good p a b c ∧ 0 < ρ ∧ 0 < l ∧ (∀ i j, i ≠ j → 2 * ρ < |z i 0 - z j 0|) ∧
    (∀ i, |fx p r s a b c (z i)| + |fy p r s a b c (z i)| < ρ*l/2) ∧
    ∀ i (x : E), |x 0 - z i 0| ≤ ρ → |x 1 - z i 1| ≤ ρ →
      0 < hxx p r s a b c x - l ∧
      (hxy p r s a b c x)^2 < (hxx p r s a b c x - l) * (hyy p r s a b c x - l) :=
  ⟨val ∘ pp,val ∘ rr,val ∘ ss,val ∘ aa,val ∘ bb,val ∘ cc,center,val rad,val curv,
   good_inputs,rad_pos,curv_pos,apart,fun i => center_grad i (gradOK i),
   fun i => zone_hess i (hessOK i)⟩
end Eight

theorem OMA.solution : type_of% @OMA.S_three_component_bivariate_gaussian_mixture_modes.main := by
  obtain ⟨p,r,s,a,b,c,z,ρ,l,hg,hρ,hl,hs,hg',hc⟩ := Eight.certified_data
  exact Eight.fromCertificate p r s a b c z ρ l hg hρ hl hs hg' hc
