import OMAStatements.S_l1_multipliers_of_a_d3_p_0101
import Mathlib

/-!
# A finite matrix formulation of Bourgain's tridisc multiplier question
Source: Astérisque 131 (1985), p. 283, https://numdam.org/item/AST_1985__131__279_0.pdf
Credit: @kumagi

The remaining question (H3) involves only real rectangular matrices.
For columns j in [0,n]³ and rows i in [0,2n]³ keep entries with i ≥ j
coordinatewise. Bound the bilinear form on pairs of sign vectors by 1.
Test nonnegative weights on the absolute sums along the diagonals i-j=a.
Does a bound of 1 for all such matrices force uniformly bounded square
mass for the weights? For fixed n the constraints on a matrix are a
finite list of linear inequalities.

* H1_holds uses Bessel on the cube, H2_holds uses Baire category.
* synthesize and read_diagonal construct bounded analytic polynomials.
* compression_test and compression_diag go back using two Fourier
  windows. The larger one accommodates every translate a+[0,n]³.
* counterexample combines finite obstructions without cancellation.
* matrix_iff establishes equivalence, including the passage to real signs.
  No dimension-independent estimate for H3 is claimed here.
-/

namespace OMA.R_l1_multipliers_of_a_d3_p_0101_R1
open OMA.S_l1_multipliers_of_a_d3_p_0101 MeasureTheory UnitAddTorus Finset
open scoped ComplexConjugate BoundedContinuousFunction
noncomputable section

private def idx (a : (Fin 3 → ℕ)) : (Fin 3 → ℤ) := fun i => a i
private def box (n : ℕ) := Finset.Iic (fun _ : Fin 3 => n)
private def test (n : ℕ) (M : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℂ) : Prop :=
  (∀ i ∈ box (2*n), ∀ j ∈ box n, ¬j ≤ i → M i j = 0) ∧
  ∀ u v : (Fin 3 → ℕ) → ℂ, (∀ i ∈ box (2*n), ‖u i‖ ≤ 1) → (∀ j ∈ box n, ‖v j‖ ≤ 1) →
    ‖∑ j ∈ box n, ∑ i ∈ box (2*n), M i j * u i * v j‖ ≤ 1
private def diag (n : ℕ) (M : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℂ) (a : (Fin 3 → ℕ)) :=
  ∑ j ∈ box n, M (a+j) j

private def signs (u : (Fin 3 → ℕ) → ℝ) : Prop := ∀ i, u i = 1 ∨ u i = -1
private def signTest (n : ℕ) (M : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℝ) : Prop :=
  (∀ i ∈ box (2*n), ∀ j ∈ box n, ¬j ≤ i → M i j = 0) ∧
  ∀ u v : (Fin 3 → ℕ) → ℝ, signs u → signs v →
    |∑ j ∈ box n, ∑ i ∈ box (2*n), M i j * u i * v j| ≤ 1

private def complexBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ w : (Fin 3 → ℕ) → ℝ, (∀ a ∈ box n, 0 ≤ w a) →
    (∀ M, test n M → ∑ a ∈ box n, w a * ‖diag n M a‖ ≤ 1) →
    ∑ a ∈ box n, (w a)^2 ≤ C

/-- Bessel bound in the cube convention. -/
def H1 : Prop := ∀ f : (Fin 3 → ℝ) → ℂ, Continuous f →
    Summable fun a : (Fin 3 → ℕ) => ‖coeff f (idx a)‖ ^ 2

/-- A single bound on every finite test against the unit ball. -/
def H2 : Prop := ∀ w : (Fin 3 → ℕ) → ℝ, (∀ a, 0 ≤ w a) →
    (∀ f ∈ A, Summable fun a => w a * ‖coeff f (idx a)‖) →
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ A, (∀ x, ‖f x‖ ≤ 1) →
      ∀ S : Finset (Fin 3 → ℕ), ∑ a ∈ S, w a * ‖coeff f (idx a)‖ ≤ C

/-- The open finite-dimensional estimate. All conditions on M and w
in the implication inspect only the displayed finite boxes. -/
def H3 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ w : (Fin 3 → ℕ) → ℝ, (∀ a ∈ box n, 0 ≤ w a) →
    (∀ M, signTest n M → ∑ a ∈ box n, w a * |∑ j ∈ box n, M (a+j) j| ≤ 1) →
    ∑ a ∈ box n, (w a)^2 ≤ C

private def wave (k : (Fin 3 → ℤ)) (x : (Fin 3 → ℝ)) : ℂ := mFourier k (fun i => (x i : UnitAddCircle))

theorem wave_norm (k : (Fin 3 → ℤ)) (x : (Fin 3 → ℝ)) : ‖wave k x‖ = 1 := by
  simp only [wave,mFourier,fourier_apply,ContinuousMap.coe_mk,norm_prod,Circle.norm_coe,
    prod_const_one]

private lemma wave_cont (k : (Fin 3 → ℤ)) : Continuous (wave k) :=
  (mFourier k).continuous.comp (by fun_prop : Continuous fun x : (Fin 3 → ℝ) =>
    fun i => (x i : UnitAddCircle))

private lemma wave_period (k : (Fin 3 → ℤ)) (x : (Fin 3 → ℝ)) (l : (Fin 3 → ℤ)) :
    wave k (x + fun i => (l i : ℝ)) = wave k x := by
  unfold wave
  congr 1
  ext i
  simp

private lemma wave_sub (k l : (Fin 3 → ℤ)) (x : (Fin 3 → ℝ)) :
    wave (k-l) x = wave k x * conj (wave l x) := by
  rw [sub_eq_add_neg]; simp only [wave,mFourier_add,mFourier_neg]

private lemma formula (f : (Fin 3 → ℝ) → ℂ) (k : (Fin 3 → ℤ)) :
    coeff f k = ∫ x in (Set.Icc (0 : (Fin 3 → ℝ)) 1), f x * conj (wave k x) := by
  unfold coeff
  congr 1
  ext x
  rw [show conj (wave k x) = wave (-k) x from mFourier_neg.symm]
  unfold wave mFourier
  simp only [ContinuousMap.coe_mk, fourier_coe_apply, Pi.neg_apply, Int.cast_neg,
    Complex.ofReal_one,div_one,← Complex.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 2
  apply sum_congr rfl
  intro i _
  push_cast
  ring

private lemma orth (k l : (Fin 3 → ℤ)) :
    coeff (wave k) l = if k = l then 1 else 0 := by
  rw [formula]
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 3))) l k
  simp only [mFourierLp,ContinuousMap.inner_toLp] at h
  rw [integral_preimage _ (0 : (Fin 3 → ℝ))] at h
  simp only [@eq_comm _ l k] at h
  have e := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))
    (f := (0 : (Fin 3 → ℝ))) (g := (1 : (Fin 3 → ℝ)))
  have a : {x : (Fin 3 → ℝ) | ∀ i, x i ∈ Set.Ioc ((0 : (Fin 3 → ℝ)) i) ((0 : (Fin 3 → ℝ)) i + 1)} =ᵐ[volume] (Set.Icc (0 : (Fin 3 → ℝ)) 1) := by
    simpa [Set.pi,Set.ofPred_forall] using! e
  rw [setIntegral_congr_set a] at h
  exact h

private lemma inj : Function.Injective idx := by
  intro a b h
  ext i
  simpa [idx] using congrFun h i

private lemma mem2 {f : (Fin 3 → ℝ) → ℂ} (h : Continuous f) : MemLp f 2 (volume.restrict (Set.Icc (0 : (Fin 3 → ℝ)) 1)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := (Set.Icc (0 : (Fin 3 → ℝ)) 1)) h.continuousOn
  let : IsFiniteMeasure (volume.restrict (Set.Icc (0 : (Fin 3 → ℝ)) 1)) := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  exact MemLp.of_bound h.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

private lemma inner_eq (k : (Fin 3 → ℤ)) {f : (Fin 3 → ℝ) → ℂ} (h : Continuous f) :
    inner ℂ ((mem2 (wave_cont k)).toLp _) ((mem2 h).toLp _) = coeff f k := by
  rw [formula,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(mem2 (wave_cont k)).coeFn_toLp,(mem2 h).coeFn_toLp] with x hx hy
  simp [hx,hy,RCLike.inner_apply]

theorem H1_holds : H1 := by
  intro f hf
  let U (a : (Fin 3 → ℕ)) := (mem2 (wave_cont (idx a))).toLp _
  have hu : Orthonormal ℂ U := by
    rw [orthonormal_iff_ite]
    intro i j
    unfold U
    rw [inner_eq _ (wave_cont _),orth]
    simp only [inj.eq_iff, @eq_comm _ j i]
  have h := hu.inner_products_summable ((mem2 hf).toLp _)
  exact h.congr fun i => by rw [show inner ℂ (U i) ((mem2 hf).toLp _) = coeff f (idx i) from inner_eq _ hf]

private lemma coef_add {f g : (Fin 3 → ℝ) → ℂ} (h : Continuous f) (j : Continuous g) (k : (Fin 3 → ℤ)) :
    coeff (fun x => f x + g x) k = coeff f k + coeff g k := by
  simp only [formula,add_mul]
  exact integral_add ((h.mul (wave_cont k).star).continuousOn.integrableOn_compact isCompact_Icc)
    ((j.mul (wave_cont k).star).continuousOn.integrableOn_compact isCompact_Icc)

private lemma coef_mul (c : ℂ) (f : (Fin 3 → ℝ) → ℂ) (k : (Fin 3 → ℤ)) :
    coeff (fun x => c * f x) k = c * coeff f k := by
  simp only [formula,mul_assoc,integral_const_mul]

private lemma coef_sum {ι : Type} (S : Finset ι) {f : ι → (Fin 3 → ℝ) → ℂ}
    (h : ∀ i ∈ S, Continuous (f i)) (k : (Fin 3 → ℤ)) :
    coeff (fun x => ∑ i ∈ S, f i x) k = ∑ i ∈ S, coeff (f i) k := by
  simp only [formula,sum_mul]
  exact integral_finsetSum _ fun i m =>
    (((h i m).mul (wave_cont k).star).continuousOn.integrableOn_compact isCompact_Icc)

private lemma coef_cont (k : (Fin 3 → ℤ)) : Continuous fun f : ((Fin 3 → ℝ) →ᵇ ℂ) => coeff f k := by
  simp only [formula]
  let : IsFiniteMeasure (volume.restrict (Set.Icc (0 : (Fin 3 → ℝ)) 1)) := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  apply LipschitzWith.continuous (K := ((volume.restrict (Set.Icc (0 : (Fin 3 → ℝ)) 1)) Set.univ).toNNReal)
  rw [lipschitzWith_iff_norm_sub_le]
  intro f g
  have hi (u : ((Fin 3 → ℝ) →ᵇ ℂ)) : Integrable (fun x => u x * conj (wave k x)) (volume.restrict (Set.Icc (0 : (Fin 3 → ℝ)) 1)) :=
    (u.continuous.mul (wave_cont k).star).continuousOn.integrableOn_compact isCompact_Icc
  rw [← integral_sub (hi f) (hi g)]
  rw [mul_comm]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with x
  rw [← sub_mul,norm_mul,RCLike.norm_conj,wave_norm,mul_one]
  exact (f-g).norm_coe_le_norm x

private lemma closed_A : IsClosed {f : ((Fin 3 → ℝ) →ᵇ ℂ) | (⇑f) ∈ A} := by
  let P (x : (Fin 3 → ℝ)) (k : (Fin 3 → ℤ)) := {f : ((Fin 3 → ℝ) →ᵇ ℂ) | f (x + fun i => (k i : ℝ)) = f x}
  let Z (k : (Fin 3 → ℤ)) := {f : ((Fin 3 → ℝ) →ᵇ ℂ) | (∃ i, k i < 0) → coeff f k = 0}
  have h (k : (Fin 3 → ℤ)) : IsClosed (Z k) := by
    by_cases e : ∃ i, k i < 0
    · unfold Z; simp only [e,true_implies]
      exact isClosed_eq (coef_cont k) continuous_const
    · unfold Z; simp only [e,false_implies]; exact isClosed_univ
  have eq : {f : ((Fin 3 → ℝ) →ᵇ ℂ) | (⇑f) ∈ A} = (⋂ x, ⋂ k, P x k) ∩ ⋂ k, Z k := by
    ext f; simp [A,f.continuous,P,Z]
  rw [eq]
  refine (isClosed_iInter fun x => isClosed_iInter fun k => ?_).inter (isClosed_iInter h)
  unfold P
  exact isClosed_eq (by fun_prop) (by fun_prop)

private lemma zero_A : (⇑(0 : ((Fin 3 → ℝ) →ᵇ ℂ))) ∈ A := by
  refine ⟨(0 : ((Fin 3 → ℝ) →ᵇ ℂ)).continuous,fun _ _ => rfl,fun k _ => ?_⟩
  simp [coeff]

private lemma perturb {f g : ((Fin 3 → ℝ) →ᵇ ℂ)} (hf : (⇑f) ∈ A) (hg : (⇑g) ∈ A) (c : ℂ) :
    (⇑(f + c • g)) ∈ A ∧ ∀ k, coeff (f + c • g : ((Fin 3 → ℝ) →ᵇ ℂ)) k = coeff f k + c * coeff g k := by
  have e (k : (Fin 3 → ℤ)) : coeff (f + c • g : ((Fin 3 → ℝ) →ᵇ ℂ)) k = coeff f k + c * coeff g k := by
    change coeff (fun x => f x + c * g x) k = _
    rw [coef_add (g := fun x => c * g x) f.continuous (continuous_const.mul g.continuous), coef_mul]
  refine ⟨⟨(f+c • g).continuous,?_,?_⟩,e⟩
  · intro x l
    change f _ + c * g _ = f x + c * g x
    rw [hf.2.1 x l,hg.2.1 x l]
  · intro k h
    rw [e,hf.2.2 k h,hg.2.2 k h,mul_zero,add_zero]

theorem H2_holds : H2 := by
  intro w hw hyp
  let D := {f : ((Fin 3 → ℝ) →ᵇ ℂ) | (⇑f) ∈ A}
  let : CompleteSpace D := closed_A.completeSpace_coe
  let : Nonempty D := ⟨⟨0,zero_A⟩⟩
  let F (f : D) (a : (Fin 3 → ℕ)) := w a * ‖coeff (f.val) (idx a)‖
  let E (n : ℕ) := {f : D | ∀ S : Finset (Fin 3 → ℕ), ∑ a ∈ S, F f a ≤ n}
  have hc (n : ℕ) : IsClosed (E n) := by
    rw [show E n = ⋂ S : Finset (Fin 3 → ℕ), {f : D | ∑ a ∈ S, F f a ≤ n} from Set.ofPred_forall _]
    exact isClosed_iInter fun S => isClosed_le
      (continuous_finsetSum _ fun a _ => continuous_const.mul
        (((coef_cont (idx a)).comp continuous_subtype_val).norm)) continuous_const
  have he : ⋃ n, E n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro f
    obtain ⟨n,hn⟩ := exists_nat_gt (∑' a, F f a)
    have s : Summable (F f) := hyp _ f.property
    exact Set.mem_iUnion.mpr ⟨n,fun S => (s.sum_le_tsum S
      (fun a _ => mul_nonneg (hw a) (norm_nonneg _))).trans hn.le⟩
  obtain ⟨n,f,hf⟩ := nonempty_interior_of_iUnion_of_closed hc he
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hf)
  let r := ε/2
  have hr : 0 < r := by unfold r; positivity
  refine ⟨(n+n+1 : ℝ)/r,by positivity,?_⟩
  intro g hg bound S
  let G : ((Fin 3 → ℝ) →ᵇ ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup g hg.1 1 bound
  have ub : ‖G‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr bound
  have p := perturb (f := f.val) (g := G) f.property hg (r:ℂ)
  let y : D := ⟨f.val + (r:ℂ) • G,p.1⟩
  have hy : y ∈ E n := by
    apply ball
    change dist (f.val + (r:ℂ) • G) f.val < ε
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le ub).trans_lt (half_lt_self hε)
  have h0 : f ∈ E n := interior_subset hf
  rw [le_div_iff₀ hr,Finset.sum_mul]
  refine le_trans (b := ∑ a ∈ S, (F y a + F f a)) (sum_le_sum ?_) ?_
  · intro a _
    have q := norm_sub_le (coeff y.val (idx a)) (coeff f.val (idx a))
    rw [show coeff y.val (idx a) = _ from p.2 (idx a),add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg hr.le] at q
    change w a * ‖coeff G (idx a)‖ * r ≤ w a * ‖coeff y.val (idx a)‖ + w a * _
    rw [p.2,← mul_add,mul_assoc,mul_comm _ r]
    exact mul_le_mul_of_nonneg_left q (hw a)
  · rw [sum_add_distrib]; linarith only [hy S,h0 S]

private def poly (n : ℕ) (M : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℂ) (x : (Fin 3 → ℝ)) :=
  ∑ j ∈ box n, ∑ i ∈ box (2*n), M i j * wave (idx i - idx j) x

private lemma poly_coeff (n : ℕ) (M : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℂ) (k : (Fin 3 → ℤ)) :
    coeff (poly n M) k =
    ∑ j ∈ box n, ∑ i ∈ box (2*n), M i j * (if idx i - idx j = k then 1 else 0) := by
  let g (j i : (Fin 3 → ℕ)) (x : (Fin 3 → ℝ)) := M i j * wave (idx i - idx j) x
  have h (j i : (Fin 3 → ℕ)) : Continuous (g j i) := continuous_const.mul (wave_cont _)
  unfold poly
  rw [coef_sum (f := fun j x => ∑ i ∈ box (2*n), g j i x)
    _ (fun j _ => continuous_finsetSum _ fun i _ => h j i)]
  refine sum_congr rfl fun j _ => ?_
  rw [coef_sum (f := g j) _ (fun i _ => h j i)]
  exact sum_congr rfl fun i _ => by unfold g; rw [coef_mul,orth]

private lemma add_box {n : ℕ} {a j : (Fin 3 → ℕ)} (ha : a ∈ box n) (hj : j ∈ box n) :
    a+j ∈ box (2*n) := by
  apply mem_Iic.mpr
  intro t
  have h : a t ≤ n := mem_Iic.mp ha t
  have e : j t ≤ n := mem_Iic.mp hj t
  change a t + j t ≤ 2*n
  omega

theorem read_diagonal (n : ℕ) (M : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℂ) (a : (Fin 3 → ℕ)) (ha : a ∈ box n) :
    coeff (poly n M) (idx a) = diag n M a := by
  rw [poly_coeff]
  unfold diag
  refine sum_congr rfl fun j hj => ?_
  have e (i : (Fin 3 → ℕ)) : idx i - idx j = idx a ↔ i = a + j := by
    rw [sub_eq_iff_eq_add,show idx a + idx j = idx (a+j) by ext; simp [idx],inj.eq_iff]
  simp_rw [e,mul_ite,mul_one,mul_zero]
  simp [add_box ha hj]

theorem synthesize {n : ℕ} {M : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℂ} (h : test n M) :
    poly n M ∈ A ∧ ∀ x, ‖poly n M x‖ ≤ 1 := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
      continuous_const.mul (wave_cont _)
  · intro x l; simp only [poly,wave_period]
  · rintro k ⟨t,ht⟩
    rw [poly_coeff]
    refine sum_eq_zero fun j hj => sum_eq_zero fun i hi => ?_
    by_cases e : idx i - idx j = k
    · have v := congrFun e t
      simp only [Pi.sub_apply,idx] at v
      have l : ¬j ≤ i := fun u => by have z : j t ≤ i t := u t; omega
      rw [h.1 i hi j hj l,zero_mul]
    · rw [if_neg e,mul_zero]
  · intro x
    simp only [poly,wave_sub,← mul_assoc]
    exact h.2 (fun i => wave (idx i) x) (fun j => conj (wave (idx j) x))
      (by intros; simp [wave_norm]) (by intros; simp [wave_norm])

private lemma box_covers (S : Finset (Fin 3 → ℕ)) : ∃ n, S ⊆ box n := by
  refine ⟨S.sup fun a => univ.sup a,?_⟩
  intro a ha
  exact mem_Iic.mpr fun i => (le_sup (f := a) (mem_univ i)).trans
    (le_sup (f := fun a : (Fin 3 → ℕ) => univ.sup a) ha)

theorem necessity (h2 : H2) (h3 : complexBound) (w : (Fin 3 → ℕ) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (h : ∀ f ∈ A, Summable fun a => w a * ‖coeff f (idx a)‖) :
    Summable fun a => w a ^ 2 := by
  obtain ⟨B,hB,hf⟩ := h2 w hw h
  obtain ⟨C,_,hc⟩ := h3
  apply summable_of_sum_le (c := C * B^2) (fun a => sq_nonneg _)
  intro S
  obtain ⟨n,hn⟩ := box_covers S
  have b := hc n (fun a => w a / B) (fun a _ => div_nonneg (hw a) hB.le)
  refine (sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [← div_le_iff₀ (by positivity : 0 < B^2),sum_div]
  simp_rw [← div_pow]
  apply b
  intro M hM
  obtain ⟨hm,hu⟩ := synthesize hM
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div,div_le_one hB]
  refine le_trans (le_of_eq ?_) (hf _ hm hu (box n))
  exact sum_congr rfl fun a ha => by rw [read_diagonal n M a ha]

theorem sufficiency (h1 : H1) (w : (Fin 3 → ℕ) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (s : Summable fun a => w a ^ 2) (f : (Fin 3 → ℝ) → ℂ) (hf : f ∈ A) :
    Summable fun a => w a * ‖coeff f (idx a)‖ := by
  refine Summable.of_nonneg_of_le (fun a => mul_nonneg (hw a) (norm_nonneg _)) ?_
    (s.add (h1 f hf.1))
  intro a
  nlinarith [sq_nonneg (w a - ‖coeff f (idx a)‖)]

/-! ## Rectangular compression for the reverse implication -/

private def packet (n : ℕ) (u : (Fin 3 → ℕ) → ℂ) (x : (Fin 3 → ℝ)) :=
  ∑ i ∈ box n, u i * wave (idx i) x

private lemma packet_cont (n : ℕ) (u : (Fin 3 → ℕ) → ℂ) : Continuous (packet n u) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (wave_cont _)

private lemma pairing (n : ℕ) (u : (Fin 3 → ℕ) → ℂ) {f : (Fin 3 → ℝ) → ℂ} (hf : Continuous f) :
    (∫ x in (Set.Icc (0 : (Fin 3 → ℝ)) 1), f x * conj (packet n u x)) =
      ∑ i ∈ box n, coeff f (idx i) * conj (u i) := by
  have e (x : (Fin 3 → ℝ)) : f x * conj (packet n u x) =
      ∑ i ∈ box n, f x * conj (wave (idx i) x) * conj (u i) := by
    simp only [packet,map_sum,map_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_finsetSum]
  · simp only [formula,integral_mul_const]
  · intro i _
    exact ((hf.mul (wave_cont _).star).mul continuous_const).continuousOn.integrableOn_compact
      isCompact_Icc

private lemma energy (n : ℕ) (u : (Fin 3 → ℕ) → ℂ) (hu : ∀ i ∈ box n, ‖u i‖ ≤ 1) :
    (∫ x in (Set.Icc (0 : (Fin 3 → ℝ)) 1), ‖packet n u x‖ ^ 2) ≤ ((box n).card : ℝ) := by
  have e (i : (Fin 3 → ℕ)) (hi : i ∈ box n) : coeff (packet n u) (idx i) = u i := by
    unfold packet
    rw [coef_sum (f := fun j x => u j * wave (idx j) x) _
      (fun j _ => continuous_const.mul (wave_cont _))]
    simp [coef_mul,orth,inj.eq_iff,hi]
  have a : (∫ x in (Set.Icc (0 : (Fin 3 → ℝ)) 1), ‖packet n u x‖ ^ 2) = ∑ i ∈ box n, ‖u i‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_sum]
    simp only [Complex.ofReal_pow,← Complex.mul_conj',pairing n u (packet_cont n u)]
    exact sum_congr rfl fun i hi => by rw [e i hi]
  rw [a]
  simpa using sum_le_sum (s := box n) (f := fun i => ‖u i‖^2) (g := fun _ => (1:ℝ))
    (fun i hi => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hu i hi) 2)

private lemma expand (n : ℕ) (u v : (Fin 3 → ℕ) → ℂ) {f : (Fin 3 → ℝ) → ℂ} (hf : Continuous f) :
    (∫ x in (Set.Icc (0 : (Fin 3 → ℝ)) 1), (f x * packet n v x) * conj (packet (2*n) (fun i => conj (u i)) x)) =
    ∑ j ∈ box n, ∑ i ∈ box (2*n), coeff f (idx i - idx j) * u i * v j := by
  rw [pairing _ _ (f := fun x => f x * packet n v x) (hf.mul (packet_cont n v)),sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [starRingEnd_self_apply]
  have h (j : (Fin 3 → ℕ)) :
      coeff (fun x => f x * (v j * wave (idx j) x)) (idx i) =
        coeff f (idx i - idx j) * v j := by
    rw [formula,formula,← integral_mul_const]
    congr 1
    ext x
    rw [wave_sub,map_mul,starRingEnd_self_apply]
    ring
  simp only [packet,mul_sum]
  rw [coef_sum (f := fun j x => f x * (v j * wave (idx j) x))
    _ (fun j _ => hf.mul (continuous_const.mul (wave_cont _))),sum_mul]
  exact sum_congr rfl fun j _ => by rw [h j];ring

private lemma size (n : ℕ) : (box n).card = (n+1)^3 := by
  simp [box,Pi.card_Iic]

private lemma count_size (n : ℕ) :
    ((box n).card : ℝ) + (box (2*n)).card ≤ 9 * (box n).card := by
  have h : (box (2*n)).card ≤ 8 * (box n).card := by
    rw [size,size]
    calc
      _ ≤ (2*(n+1))^3 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  exact_mod_cast (show (box n).card + (box (2*n)).card ≤ 9*(box n).card by omega)

private lemma bilinear (n : ℕ) (u v : (Fin 3 → ℕ) → ℂ) (hu : ∀ i ∈ box (2*n), ‖u i‖ ≤ 1)
    (hv : ∀ i ∈ box n, ‖v i‖ ≤ 1) {f : (Fin 3 → ℝ) → ℂ} (hf : Continuous f)
    {B : ℝ} (hb : 0 < B) (h : ∀ x ∈ (Set.Icc (0 : (Fin 3 → ℝ)) 1), ‖f x‖ ≤ B) :
    ‖∑ j ∈ box n, ∑ i ∈ box (2*n), coeff f (idx i - idx j) * u i * v j‖ ≤
      3 * B * (box n).card := by
  rw [← expand n u v hf]
  let p := packet n v
  let q := packet (2*n) (fun i => conj (u i))
  have ip : Integrable (fun x => ‖p x‖ ^ 2) (volume.restrict (Set.Icc (0 : (Fin 3 → ℝ)) 1)) :=
    ((packet_cont _ _).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have iq : Integrable (fun x => ‖q x‖ ^ 2) (volume.restrict (Set.Icc (0 : (Fin 3 → ℝ)) 1)) :=
    ((packet_cont _ _).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have z : (∫ x in (Set.Icc (0 : (Fin 3 → ℝ)) 1), ‖p x‖ ^ 2) ≤ ((box n).card : ℝ) := energy n v hv
  have t : (∫ x in (Set.Icc (0 : (Fin 3 → ℝ)) 1), ‖q x‖ ^ 2) ≤ ((box (2*n)).card : ℝ) :=
    energy (2*n) _ (fun i hi => by simpa using hu i hi)
  refine (norm_integral_le_of_norm_le
    (((ip.const_mul (9:ℝ)).add iq).const_mul (B/6)) ?_).trans ?_
  · refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_
    change ‖f x * p x * conj (q x)‖ ≤ B/6 * (9 * ‖p x‖ ^ 2 + ‖q x‖ ^ 2)
    rw [norm_mul,norm_mul,RCLike.norm_conj]
    calc
      _ ≤ B * ‖p x‖ * ‖q x‖ := by gcongr; exact h x hx
      _ ≤ _ := by nlinarith [mul_nonneg hb.le (sq_nonneg (3*‖p x‖ - ‖q x‖))]
  · simp only [Pi.add_apply,integral_const_mul]
    rw [integral_add (ip.const_mul 9) iq,integral_const_mul]
    have a : 9 * (∫ x in (Set.Icc (0 : (Fin 3 → ℝ)) 1), ‖p x‖ ^ 2) + (∫ x in (Set.Icc (0 : (Fin 3 → ℝ)) 1), ‖q x‖ ^ 2) ≤ 18 * (box n).card :=
      by linarith only [z,t,count_size n,Nat.cast_nonneg (α := ℝ) (box n).card]
    linarith only [mul_le_mul_of_nonneg_left a hb.le]

private def compression (n : ℕ) (f : (Fin 3 → ℝ) → ℂ) (B : ℝ) (i j : (Fin 3 → ℕ)) :=
  coeff f (idx i - idx j) / ((3 * B * (box n).card : ℝ) : ℂ)

theorem compression_test (n : ℕ) {f : (Fin 3 → ℝ) → ℂ} (hf : f ∈ A)
    {B : ℝ} (hb : 0 < B) (h : ∀ x ∈ (Set.Icc (0 : (Fin 3 → ℝ)) 1), ‖f x‖ ≤ B) : test n (compression n f B) := by
  constructor
  · intro i _ j _ bad
    have e : ∃ t, (idx i - idx j) t < 0 := by
      by_contra! ne
      apply bad
      intro t
      have v := ne t
      simp only [Pi.sub_apply,idx] at v
      change j t ≤ i t
      omega
    unfold compression
    rw [hf.2.2 _ e,zero_div]
  · intro u v hu hv
    have hp : 0 < ((box n).card : ℝ) := by rw [size];positivity
    have d : 0 < 3*B*(box n).card := by positivity
    simp only [compression,div_mul_eq_mul_div,← Finset.sum_div]
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg d.le,div_le_one d]
    exact bilinear n u v hu hv hf.1 hb h

theorem compression_diag (n : ℕ) (f : (Fin 3 → ℝ) → ℂ) {B : ℝ} (hb : 0 < B) (a : (Fin 3 → ℕ)) :
    ‖diag n (compression n f B) a‖ = ‖coeff f (idx a)‖ / (3*B) := by
  have hp : 0 < ((box n).card : ℝ) := by rw [size];positivity
  have d : 0 < 3*B*(box n).card := by positivity
  have e (j : (Fin 3 → ℕ)) : idx (a+j) - idx j = idx a := by ext; simp [idx]
  simp only [diag,compression,e,sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast,
    norm_div,Complex.norm_real,Real.norm_of_nonneg d.le]
  field_simp

private def unitWeight (n : ℕ) (w : (Fin 3 → ℕ) → ℝ) : Prop :=
  (∀ a ∈ box n, 0 ≤ w a) ∧
    ∀ M, test n M → ∑ a ∈ box n, w a * ‖diag n M a‖ ≤ 1

private def cut (n : ℕ) (w : (Fin 3 → ℕ) → ℝ) (a : (Fin 3 → ℕ)) := if a ∈ box n then w a else 0

private lemma cut_pos {n : ℕ} {w : (Fin 3 → ℕ) → ℝ} (u : unitWeight n w) (a : (Fin 3 → ℕ)) :
    0 ≤ cut n w a := by
  unfold cut
  split
  · exact u.1 _ ‹_›
  · exact le_rfl

theorem weighted_box {n : ℕ} {w : (Fin 3 → ℕ) → ℝ} (u : unitWeight n w) {f : (Fin 3 → ℝ) → ℂ} (hf : f ∈ A)
    {B : ℝ} (hb : 0 < B) (h : ∀ x ∈ (Set.Icc (0 : (Fin 3 → ℝ)) 1), ‖f x‖ ≤ B) (S : Finset (Fin 3 → ℕ)) :
    ∑ a ∈ S, cut n w a * ‖coeff f (idx a)‖ ≤ 3*B := by
  have z := u.2 _ (compression_test n hf hb h)
  simp_rw [compression_diag n f hb,← mul_div_assoc] at z
  rw [← Finset.sum_div,div_le_one (by positivity : 0 < 3*B)] at z
  have eq : ∑ a ∈ S, cut n w a * ‖coeff f (idx a)‖ =
      ∑ a ∈ S ∩ box n, w a * ‖coeff f (idx a)‖ := by
    rw [show S ∩ box n = S.filter (fun a => a ∈ box n) by ext; simp]
    simp [cut,Finset.sum_filter,ite_mul]
  rw [eq]
  exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun i m _ => mul_nonneg (u.1 i m) (norm_nonneg _))).trans z

private lemma cut_le {n : ℕ} {w : (Fin 3 → ℕ) → ℝ} (u : unitWeight n w) (a : (Fin 3 → ℕ)) :
    cut n w a ≤ 3 := by
  have ha : wave (idx a) ∈ A := by
    refine ⟨wave_cont _,wave_period _,?_⟩
    rintro k ⟨i,hi⟩
    rw [orth,if_neg]
    rintro rfl
    simp [idx] at hi; omega
  have b := weighted_box u ha zero_lt_one (fun x _ => (wave_norm _ _).le) {a}
  simpa [orth] using b

private def r (n : ℕ) : ℝ := (1/2:ℝ)^n

private lemma rp (n : ℕ) : 0 < r n := by unfold r; positivity
private lemma rs : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma large_tests (bad : ¬complexBound) (m : ℕ) :
    ∃ n w, unitWeight n w ∧ (m:ℝ) < ∑ a ∈ box n, (r m * cut n w a)^2 := by
  have e : ∀ C : ℝ, 0 < C → ∃ n w, unitWeight n w ∧ C < ∑ a ∈ box n, (w a)^2 := by
    intro C hC
    by_contra! g
    exact bad ⟨C,hC,fun n w p t => g n w ⟨p,t⟩⟩
  have d := rp m
  obtain ⟨n,w,u,l⟩ := e (((m:ℝ)+1)/r m^2) (by positivity)
  refine ⟨n,w,u,?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < r m ^ 2),mul_comm,Finset.mul_sum] at l
  apply lt_trans (by linarith : (m:ℝ) < m+1)
  refine l.trans_le (le_of_eq (sum_congr rfl ?_))
  intro a ha
  simp [cut,ha,mul_pow]

/-- Failure of the finite estimate gives a single counterexample by a
positive geometric superposition. The windows need not be disjoint. -/
theorem counterexample (bad : ¬complexBound) :
    ∃ w : (Fin 3 → ℕ) → ℝ, (∀ a, 0 ≤ w a) ∧
      (∀ f ∈ A, Summable fun a => w a * ‖coeff f (idx a)‖) ∧
      ¬ Summable fun a => w a ^ 2 := by
  choose n u hu hbig using large_tests bad
  let t (m : ℕ) (a : (Fin 3 → ℕ)) := r m * cut (n m) (u m) a
  have pos (m : ℕ) (a : (Fin 3 → ℕ)) : 0 ≤ t m a := mul_nonneg (rp m).le (cut_pos (hu m) a)
  have sm (a : (Fin 3 → ℕ)) : Summable fun m => t m a :=
    Summable.of_nonneg_of_le (fun m => pos m a)
      (fun m => mul_le_mul_of_nonneg_left (cut_le (hu m) a) (rp m).le) (rs.mul_right 3)
  let w (a : (Fin 3 → ℕ)) := ∑' m, t m a
  have hw (a : (Fin 3 → ℕ)) : 0 ≤ w a := tsum_nonneg fun m => pos m a
  refine ⟨w,hw,?_,?_⟩
  · intro f hf
    obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := (Set.Icc (0 : (Fin 3 → ℝ)) 1)) hf.1.continuousOn
    let B := |b|+1
    have hB : 0 < B := by unfold B; positivity
    have h (x : (Fin 3 → ℝ)) (hx : x ∈ (Set.Icc (0 : (Fin 3 → ℝ)) 1)) : ‖f x‖ ≤ B :=
      (hb x hx).trans ((le_abs_self b).trans (le_add_of_nonneg_right zero_le_one))
    let d (a : (Fin 3 → ℕ)) := ‖coeff f (idx a)‖
    have hh (a : (Fin 3 → ℕ)) : Summable fun m => t m a * d a := (sm a).mul_right _
    apply summable_of_sum_le (c := ∑' m, r m * (3*B))
      (fun a => mul_nonneg (hw a) (norm_nonneg _))
    intro S
    have q (m : ℕ) : ∑ a ∈ S, t m a * d a ≤ r m * (3*B) := by
      simp only [t,d,mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted_box (hu m) hf hB h S) (rp m).le
    have st : Summable fun m => ∑ a ∈ S, t m a * d a :=
      Summable.of_nonneg_of_le
        (fun m => sum_nonneg fun a _ => mul_nonneg (pos m a) (norm_nonneg _)) q
        (rs.mul_right (3*B))
    have z := st.tsum_le_tsum q (rs.mul_right (3*B))
    rw [Summable.tsum_finsetSum (f := fun a m => t m a * d a) (fun a _ => hh a)] at z
    simpa only [tsum_mul_right,d] using z
  · intro s
    obtain ⟨m,l⟩ := exists_nat_gt (∑' a, w a ^ 2)
    apply l.not_ge
    refine (hbig m).le.trans ((sum_le_sum ?_).trans
      (s.sum_le_tsum (box (n m)) fun a _ => sq_nonneg _))
    intro a _
    have y : t m a ≤ w a := (sm a).le_tsum m (fun j _ => pos j a)
    exact pow_le_pow_left₀ (pos m a) y 2

/-- Equivalence at the endpoint. The finite assertion does not require
one analytic function to majorize an entire prescribed coefficient array. -/
private lemma complex_iff : complexBound ↔ ∀ w : (Fin 3 → ℕ) → ℝ, (∀ a, 0 ≤ w a) →
    ((∀ f ∈ A, Summable fun a => w a * ‖coeff f (idx a)‖) ↔
      Summable fun a => w a ^ 2) := by
  constructor
  · intro h w hw
    exact ⟨necessity H2_holds h w hw,sufficiency H1_holds w hw⟩
  · intro h
    by_contra bad
    obtain ⟨w,hw,ok,no⟩ := counterexample bad
    exact no ((h w hw).mp ok)

/-! ## Only real matrices and sign vectors are needed -/

private lemma sign_bound (S : Finset (Fin 3 → ℕ)) (z : (Fin 3 → ℕ) → ℂ) (u : (Fin 3 → ℕ) → ℂ)
    {C : ℝ} (h : ∀ v : (Fin 3 → ℕ) → ℝ, signs v → ‖∑ i ∈ S, z i * v i‖ ≤ C)
    (hu : ∀ i ∈ S, ‖u i‖ ≤ 1) : ‖∑ i ∈ S, z i * u i‖ ≤ 2*C := by
  let s (f : ℂ → ℝ) (i : (Fin 3 → ℕ)) : ℝ := if 0 ≤ f (z i) then 1 else -1
  have hs (f : ℂ → ℝ) : signs (s f) := by intro i; unfold s; split <;> simp
  have re : ∑ i ∈ S, |(z i).re| ≤ C := by
    refine le_trans ?_ ((Complex.abs_re_le_norm _).trans (h _ (hs Complex.re)))
    rw [Complex.re_sum]
    apply le_trans _ (le_abs_self _)
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    simp [s,Complex.mul_re]
    split
    · exact abs_of_nonneg ‹_›
    · exact abs_of_neg (not_le.mp ‹_›)
  have im : ∑ i ∈ S, |(z i).im| ≤ C := by
    refine le_trans ?_ ((Complex.abs_im_le_norm _).trans (h _ (hs Complex.im)))
    rw [Complex.im_sum]
    apply le_trans _ (le_abs_self _)
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    simp [s,Complex.mul_im]
    split
    · exact abs_of_nonneg ‹_›
    · exact abs_of_neg (not_le.mp ‹_›)
  calc
    _ ≤ ∑ i ∈ S, ‖z i * u i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, (|(z i).re| + |(z i).im|) := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hu i hi)).trans
        (Complex.norm_le_abs_re_add_abs_im _)
    _ ≤ _ := by rw [sum_add_distrib,two_mul]; exact add_le_add re im

private lemma complexify {n : ℕ} {M : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℝ} (h : signTest n M) :
    test n (fun i j => (M i j : ℂ) / 4) := by
  refine ⟨fun i hi j hj e => by simp [h.1 i hi j hj e],?_⟩
  intro u v hu hv
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [norm_div,Complex.norm_ofNat,div_le_one (by norm_num : (0:ℝ) < 4)]
  have a (r : (Fin 3 → ℕ) → ℝ) (hr : signs r) :
      ‖∑ j ∈ box n, (∑ i ∈ box (2*n), (M i j : ℂ)*u i) * r j‖ ≤ 2*1 := by
    simp only [sum_mul]
    rw [sum_comm]
    have b := sign_bound (box (2*n)) (fun i => ∑ j ∈ box n, (M i j : ℂ)*r j) u
      (C := 1)
    simp only [sum_mul] at b
    simp_rw [mul_right_comm _ (u _) (↑(r _))]
    apply b _ hu
    intro p hp
    rw [sum_comm]
    simp_rw [mul_right_comm _ ((r _ : ℝ) : ℂ) ((p _ : ℝ) : ℂ)]
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
      using (show ‖((∑ j ∈ box n, ∑ i ∈ box (2*n), M i j * p i * r j : ℝ) : ℂ)‖ ≤ 1 by
        rw [Complex.norm_real,Real.norm_eq_abs]; exact h.2 p r hp hr)
  have b := sign_bound (box n) (fun j => ∑ i ∈ box (2*n), (M i j : ℂ)*u i) v a hv
  simpa only [sum_mul, show (2:ℝ)*(2*1) = 4 by norm_num] using b

private lemma to_complex (h : H3) : complexBound := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C * 4^2,by positivity,?_⟩
  intro n w hw p
  rw [← div_le_iff₀ (by norm_num : (0:ℝ) < 4^2),sum_div]
  simp_rw [← div_pow]
  apply hh n _ (fun a ha => div_nonneg (hw a ha) (by norm_num))
  intro M ht
  refine le_trans (le_of_eq ?_) (p _ (complexify ht))
  refine sum_congr rfl fun a _ => ?_
  simp only [diag,← sum_div,← Complex.ofReal_sum,norm_div,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs]
  ring

private lemma sign_norm {u : (Fin 3 → ℕ) → ℝ} (h : signs u) (i : (Fin 3 → ℕ)) : ‖(u i : ℂ)‖ ≤ 1 := by
  rcases h i with e|e <;> simp [e]

private lemma project {n : ℕ} {M : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℂ} (h : test n M) :
    signTest n (fun i j => (M i j).re) ∧ signTest n (fun i j => (M i j).im) := by
  have p (u v : (Fin 3 → ℕ) → ℝ) (hu : signs u) (hv : signs v) :=
    h.2 (fun i => u i) (fun j => v j) (fun i _ => sign_norm hu i) (fun j _ => sign_norm hv j)
  constructor
  · refine ⟨fun i hi j hj e => by simp [h.1 i hi j hj e],?_⟩
    intro u v hu hv
    simpa [Complex.re_sum] using (Complex.abs_re_le_norm _).trans (p u v hu hv)
  · refine ⟨fun i hi j hj e => by simp [h.1 i hi j hj e],?_⟩
    intro u v hu hv
    simpa [Complex.im_sum] using (Complex.abs_im_le_norm _).trans (p u v hu hv)

private lemma to_real (h : complexBound) : H3 := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C * 2^2,by positivity,?_⟩
  intro n w hw p
  rw [← div_le_iff₀ (by norm_num : (0:ℝ) < 2^2),sum_div]
  simp_rw [← div_pow]
  apply hh n _ (fun a ha => div_nonneg (hw a ha) (by norm_num))
  intro M ht
  obtain ⟨re,im⟩ := project ht
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  have b := add_le_add (p _ re) (p _ im)
  rw [← sum_add_distrib] at b
  refine le_trans (sum_le_sum ?_) (b.trans (by norm_num))
  intro a ha
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw a ha)
  simpa only [diag,Complex.re_sum,Complex.im_sum] using Complex.norm_le_abs_re_add_abs_im
    (diag n M a)

theorem matrix_iff : H3 ↔ ∀ w : (Fin 3 → ℕ) → ℝ, (∀ a, 0 ≤ w a) →
    ((∀ f ∈ A, Summable fun a => w a * ‖coeff f (idx a)‖) ↔
      Summable fun a => w a ^ 2) :=
  Iff.trans ⟨to_complex,to_real⟩ complex_iff

end
theorem main : H1 → H2 → H3 → type_of% @OMA.S_l1_multipliers_of_a_d3_p_0101.main := by
  intro h1 h2 h3 w hw
  exact ⟨necessity h2 (to_complex h3) w hw,sufficiency h1 w hw⟩

end OMA.R_l1_multipliers_of_a_d3_p_0101_R1
