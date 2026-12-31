-- Credit: @GusEllerm
-- Ported from openai/math (Apache-2.0 License, commit 25d68c071b4859f800ddbe07a3d51f37830104d2):
--   https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Exponential

import OMAReductions.R_oeis_a019609_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- === OAI.NumberTheory.Transcendence.Shared.TaylorSeries ===
section


/-!
# Taylor series (formal) of a holomorphic function

`OAI.NumberTheory.Transcendence.taylorSeries x f` is a `PowerSeries ℂ`, the series whose
evaluation at `z - x` is supposed to give `f z`. This is the same
convention as `HasFPowerSeriesAt`, in the case of scalar-valued functions
of one variable. This file establishes the connection with that Mathlib
API, and the basic algebra, differentiation, order, Cauchy bounds etc.
We provide e.g. `taylorSeries_mul` for multiplicativity on `AnalyticAt`
functions and also a bundled algebra morphism `taylorSeriesHom`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter PowerSeries Metric
open scoped Topology

/-- Taylor series at a point. Canonical interpretation for analytic functions. -/
def taylorSeries (x : ℂ) (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial

variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}

lemma coeff_taylorSeries (x f) (n : ℕ) :
    coeff n (taylorSeries x f) = iteratedDeriv n f x / n.factorial :=
  coeff_mk ..

@[simp] lemma constantCoeff_taylorSeries (x f) :
    constantCoeff (taylorSeries x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries]
  simp

@[simp] lemma coeff_one_taylorSeries (x f) :
    coeff 1 (taylorSeries x f) = deriv f x := by
  simp [coeff_taylorSeries]

lemma iteratedDeriv_eq_factorial_mul_coeff_taylorSeries (n : ℕ) (f) (x) :
    iteratedDeriv n f x = n.factorial * coeff n (taylorSeries x f) := by
  rw [coeff_taylorSeries]
  field_simp [Nat.factorial_ne_zero]

lemma taylorSeries_congr (h : f =ᶠ[𝓝 x] g) : taylorSeries x f = taylorSeries x g := by
  ext
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq]

@[simp] lemma taylorSeries_const (x c) :
    taylorSeries x (fun _ => c) = C c := by
  ext n
  cases n <;> simp [coeff_taylorSeries, coeff_C, iteratedDeriv_const]

@[simp] lemma taylorSeries_zero (x) : taylorSeries x 0 = 0 :=
  (taylorSeries_const x 0).trans (map_zero _)
@[simp] lemma taylorSeries_one (x) : taylorSeries x 1 = 1 :=
  (taylorSeries_const x 1).trans (map_one _)

@[simp] lemma taylorSeries_id (x) :
    taylorSeries x id = X + C x := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_id, map_add, coeff_X, coeff_C]
  match n with
  | 0 | 1 | _ + 2 => simp

@[simp] lemma taylorSeries_fun_id (x) :
    taylorSeries x (fun z => z) = X + C x := taylorSeries_id x

lemma taylorSeries_smul (x) (c : ℂ) (f) :
    taylorSeries x (c • f) = c • taylorSeries x f := by
  ext
  simp [coeff_taylorSeries, iteratedDeriv_const_smul_field, mul_div_assoc]

lemma taylorSeries_const_mul (x c f) :
    taylorSeries x (fun z => c * f z) = C c * taylorSeries x f := by
  rw [← smul_eq_C_mul]
  exact taylorSeries_smul ..

@[simp] lemma taylorSeries_neg (x f) :
    taylorSeries x (-f) = -taylorSeries x f := by simpa using taylorSeries_smul x (-1) f

lemma taylorSeries_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f + g) = taylorSeries x f + taylorSeries x g := by
  ext
  simp only [coeff_taylorSeries, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, map_add, add_div]

lemma taylorSeries_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f - g) = taylorSeries x f - taylorSeries x g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, taylorSeries_add hf hg.neg, taylorSeries_neg]

@[simp] lemma taylorSeries_fun_sub_center (x) :
    taylorSeries x (fun z => z - x) = X := by
  change taylorSeries x (id - fun _ => x) = X
  rw [taylorSeries_sub analyticAt_id analyticAt_const, taylorSeries_id,
    taylorSeries_const, add_sub_cancel_right]

lemma taylorSeries_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f * g) = taylorSeries x f * taylorSeries x g := by
  -- As in UpperHalfPlane.qExpansion_mul
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_taylorSeries, coeff_taylorSeries, Nat.cast_choose _
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]

lemma taylorSeries_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (f ^ n) = taylorSeries x f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, taylorSeries_mul (hf.pow n) hf, ih, pow_succ]

lemma taylorSeries_deriv (x f) :
    taylorSeries x (deriv f) = PowerSeries.derivative ℂ (taylorSeries x f) := by
  ext n
  rw [coeff_taylorSeries, coeff_derivative, coeff_taylorSeries, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, ← Nat.cast_succ]
  field_simp

lemma taylorSeries_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x f⁻¹ = (taylorSeries x f)⁻¹ := by
  apply left_inv_eq_right_inv _ (PowerSeries.mul_inv_cancel _ (by simpa))
  rw [← taylorSeries_mul (hf.inv hn) hf, ← taylorSeries_one x]
  refine taylorSeries_congr ?_
  filter_upwards [hf.continuousAt.eventually_ne hn] with _ h using inv_mul_cancel₀ h

lemma taylorSeries_div (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (f / g) = taylorSeries x f * (taylorSeries x g)⁻¹ := by
  rw [div_eq_mul_inv, taylorSeries_mul hf (hg.inv hn), taylorSeries_inv hg hn]

lemma taylorSeries_prod {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∏ i ∈ s, f i) = ∏ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      taylorSeries_mul h.1 (s.analyticAt_prod h.2), ih h.2]

lemma taylorSeries_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∑ i ∈ s, f i) = ∑ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      taylorSeries_add h.1 (s.analyticAt_sum h.2), ih h.2]


lemma taylorSeries_fun_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z + g z) = taylorSeries x f + taylorSeries x g :=
  taylorSeries_add hf hg

lemma taylorSeries_fun_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z * g z) = taylorSeries x f * taylorSeries x g :=
  taylorSeries_mul hf hg

lemma taylorSeries_fun_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (fun z => f z ^ n) = taylorSeries x f ^ n :=
  taylorSeries_pow hf n

lemma taylorSeries_fun_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z - g z) = taylorSeries x f - taylorSeries x g :=
  taylorSeries_sub hf hg

lemma taylorSeries_fun_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorSeries x (f i) := by
  have hfun : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by
    funext z; simp [Finset.sum_apply]
  rw [hfun]
  exact taylorSeries_sum h

/-- Functions analytic at a point, as a subalgebra of the function space. -/
def analyticAtSubalgebra (x : ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  algebraMap_mem' _ := analyticAt_const

@[simp] lemma mem_analyticAtSubalgebra : f ∈ analyticAtSubalgebra x ↔ AnalyticAt ℂ f x := .rfl

/-- Taylor series of a function analytic at a point. -/
def taylorSeriesHom (x : ℂ) : analyticAtSubalgebra x →ₐ[ℂ] PowerSeries ℂ where
  toFun f := taylorSeries x f
  map_one' := taylorSeries_one x
  map_zero' := taylorSeries_zero x
  map_mul' f g := taylorSeries_mul f.2 g.2
  map_add' f g := taylorSeries_add f.2 g.2
  commutes' r := taylorSeries_const x r

lemma taylorSeriesHom_apply (x f) : taylorSeriesHom x f = taylorSeries x f := rfl

lemma natCast_le_analyticOrderAt_iff_coeff_taylorSeries (hf : AnalyticAt ℂ f x) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f x ↔ ∀ i < n, coeff i (taylorSeries x f) = 0 := by
  simp [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf, coeff_taylorSeries,
    div_eq_zero_iff, Nat.factorial_ne_zero]

lemma order_taylorSeries (hf : AnalyticAt ℂ f x) :
    (taylorSeries x f).order = analyticOrderAt f x := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries hf]
  exact ⟨fun h i hi => coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h), nat_le_order _ _⟩

lemma taylorSeries_eq_zero_iff (hf : AnalyticAt ℂ f x) :
    taylorSeries x f = 0 ↔ f =ᶠ[𝓝 x] 0 := by
  rw [← order_eq_top, order_taylorSeries hf, analyticOrderAt_eq_top]
  rfl

lemma taylorSeries_eq_iff (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x f = taylorSeries x g ↔ f =ᶠ[𝓝 x] g := by
  rw [← sub_eq_zero, ← taylorSeries_sub hf hg, taylorSeries_eq_zero_iff (hf.sub hg)]
  simp [EventuallyEq, sub_eq_zero]

variable {r C₀ : ℝ}

lemma norm_coeff_taylorSeries_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    (hC : ∀ z ∈ sphere x r, ‖f z‖ ≤ C₀) (n : ℕ) :
    ‖coeff n (taylorSeries x f)‖ ≤ C₀ / r ^ n := by
  rw [coeff_taylorSeries, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity),
    ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC

lemma hasSum_taylorSeries (hf : DifferentiableOn ℂ f (ball x r)) {z : ℂ} (hz : z ∈ ball x r) :
    HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  simpa [coeff_taylorSeries, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.hasSum_taylorSeries_on_ball hf hz

open scoped NNReal ENNReal

variable {a : ℕ → ℂ}

/-- Holomorphy from a convergent scalar series on an open disk of positive radius. -/
lemma hasFPowerSeriesOnBall_of_hasSum {r : ℝ≥0} (hr : 0 < r)
    (h : ∀ z ∈ ball x (r : ℝ), HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) x r := by
  constructor
  · refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    apply FormalMultilinearSeries.le_radius_of_summable
    have hs' : x + s ∈ ball x (r : ℝ) := by simpa [mem_ball, dist_eq_norm] using hs
    simpa [FormalMultilinearSeries.ofScalars_norm] using (h _ hs').summable.norm
  · positivity
  · intro y hy
    have hy' : x + y ∈ ball x (r : ℝ) := by
      simpa [eball_coe, mem_ball, dist_eq_norm] using hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, add_sub_cancel_left]
      using h _ hy'

lemma analyticOnNhd_ball_of_hasSum
    (h : ∀ z ∈ ball x r, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticOnNhd ℂ f (ball x r) := by
  intro z hz
  have hr := pos_of_mem_ball hz
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr h).analyticOnNhd z (by rwa [eball_coe])

lemma eventually_hasSum_taylorSeries (hf : AnalyticAt ℂ f x) :
    ∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  obtain ⟨r, hr, ha⟩ := nhds_basis_ball.eventually_iff.mp hf.eventually_analyticAt
  exact mem_of_superset (ball_mem_nhds _ hr) fun z hz =>
    hasSum_taylorSeries (AnalyticOnNhd.differentiableOn ha) hz

lemma hasFPowerSeriesAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) x := by
  obtain ⟨r, hr, h⟩ := nhds_basis_ball.eventually_iff.mp h
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr (fun _ hz => h hz)).hasFPowerSeriesAt

lemma hasFPowerSeriesAt_taylorSeries (hf : AnalyticAt ℂ f x) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      (fun n => coeff n (taylorSeries x f))) x :=
  hasFPowerSeriesAt_of_eventually_hasSum (eventually_hasSum_taylorSeries hf)

lemma coeff_taylorSeries_of_hasFPowerSeriesAt {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (h : HasFPowerSeriesAt f p x) (n : ℕ) :
    coeff n (taylorSeries x f) = p.coeff n := by
  rw [h.eq_formalMultilinearSeries (hasFPowerSeriesAt_taylorSeries h.analyticAt),
    FormalMultilinearSeries.coeff_ofScalars]

lemma analyticAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticAt ℂ f x := (hasFPowerSeriesAt_of_eventually_hasSum h).analyticAt

lemma coeff_taylorSeries_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) (n : ℕ) :
    coeff n (taylorSeries x f) = a n := by
  rw [coeff_taylorSeries_of_hasFPowerSeriesAt (hasFPowerSeriesAt_of_eventually_hasSum h),
    FormalMultilinearSeries.coeff_ofScalars]

lemma eventually_hasSum_iff {p : PowerSeries ℂ} :
    (∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n p * (z - x) ^ n) (f z)) ↔
      AnalyticAt ℂ f x ∧ taylorSeries x f = p := by
  constructor
  · exact fun h => ⟨analyticAt_of_eventually_hasSum h,
      PowerSeries.ext (coeff_taylorSeries_of_eventually_hasSum h)⟩
  · rintro ⟨hf, rfl⟩
    exact eventually_hasSum_taylorSeries hf

lemma taylorSeries_comp_const_add (x c f) :
    taylorSeries x (fun z => f (c + z)) = taylorSeries (c + x) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_const_add]

lemma taylorSeries_comp_add_const (x c f) :
    taylorSeries x (fun z => f (z + c)) = taylorSeries (x + c) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_add_const]

lemma taylorSeries_zero_polynomial (p : Polynomial ℂ) :
    taylorSeries 0 (fun z => p.eval z) = p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    rw [taylorSeries_fun_add (AnalyticOnNhd.eval_polynomial p 0 trivial)
      (AnalyticOnNhd.eval_polynomial q 0 trivial), ip, iq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow (f := fun z => z) analyticAt_id]
    simp

lemma taylorSeries_polynomial (x) (p : Polynomial ℂ) :
    taylorSeries x (fun z => p.eval z) = Polynomial.taylor x p := by
  rw [← taylorSeries_zero_polynomial]
  simp_rw [Polynomial.taylor_eval]
  simpa using (taylorSeries_comp_add_const 0 x (fun z => p.eval z)).symm

/-! ## Composition -/

private lemma split_center (hf : AnalyticAt ℂ f x) :
    ∃ h, AnalyticAt ℂ h x ∧ f =ᶠ[𝓝 x] (fun z => f x + (z - x) * h z) := by
  have ha : AnalyticAt ℂ (fun z => f z - f x) x := hf.sub analyticAt_const
  have ho : (1 : ℕ) ≤ analyticOrderAt (fun z => f z - f x) x := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    simp
  obtain ⟨h, hh, eq⟩ := (natCast_le_analyticOrderAt ha).mp ho
  refine ⟨h, hh, ?_⟩
  simpa [EventuallyEq, sub_eq_iff_eq_add'] using eq

lemma taylorSeries_comp (hf : AnalyticAt ℂ f (g x)) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f ∘ g) =
      (taylorSeries (g x) f).subst (taylorSeries x g - C (g x)) := by
  let b := taylorSeries x g - C (g x)
  have b0 : constantCoeff b = 0 := by simp [b]
  have hb : HasSubst b := HasSubst.of_constantCoeff_zero b0
  change taylorSeries x (f ∘ g) = (taylorSeries (g x) f).subst b
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain ⟨h, hh, he⟩ := split_center hf
    have e1 : taylorSeries (g x) f =
        C (f (g x)) + X * taylorSeries (g x) h := by
      have ha : AnalyticAt ℂ (fun z => z - g x) (g x) := analyticAt_id.sub analyticAt_const
      rw [taylorSeries_congr he, taylorSeries_fun_add analyticAt_const (ha.fun_mul hh),
        taylorSeries_const, taylorSeries_fun_mul ha hh, taylorSeries_fun_sub_center]
    have e2 : taylorSeries x (f ∘ g) =
        C (f (g x)) + b * taylorSeries x (h ∘ g) := by
      have ha : AnalyticAt ℂ (fun z => g z - g x) x := hg.sub analyticAt_const
      rw [taylorSeries_congr (he.comp_tendsto hg.continuousAt)]
      change taylorSeries x (fun z => _ + _ * (h ∘ g) z) = _
      rw [taylorSeries_fun_add analyticAt_const (ha.fun_mul (hh.comp hg)),
        taylorSeries_const, taylorSeries_fun_mul ha (hh.comp hg),
        taylorSeries_fun_sub hg analyticAt_const, taylorSeries_const]
    have e3 : ((taylorSeries (g x) f).subst b : PowerSeries ℂ) =
        C (f (g x)) + b * ((taylorSeries (g x) h).subst b : PowerSeries ℂ) := by
      rw [e1, subst_add hb, subst_mul hb, subst_C, subst_X hb]
      rfl
    rw [e2, e3, map_add, map_add, coeff_mul, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hij
    have : i + j = n := by simpa using hij
    by_cases hi : i = 0
    · simp [hi, b0]
    · rw [ih j (by omega) hh]

lemma taylorSeries_comp_zero (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g x)
    (h : g x = 0) :
    taylorSeries x (f ∘ g) = (taylorSeries 0 f).subst (taylorSeries x g) := by
  rw [taylorSeries_comp (h.symm ▸ hf) hg, h, map_zero, sub_zero]

variable {R : Type*} [CommSemiring R] [Algebra R ℂ]

lemma taylorSeries_aeval_polynomial (hf : AnalyticAt ℂ f x) (p : Polynomial R) :
    taylorSeries x (fun z => Polynomial.aeval (f z) p) =
      Polynomial.aeval (taylorSeries x f) p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (hf.aeval_polynomial p) (hf.aeval_polynomial q), ip, iq]
  | monomial n c =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow hf, PowerSeries.algebraMap_apply]

lemma taylorSeries_aeval_mvPolynomial {f : ℂ → ι → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) x) (p : MvPolynomial ι R) :
    taylorSeries x (fun z => MvPolynomial.aeval (f z) p) =
      MvPolynomial.aeval (fun i => taylorSeries x (fun z => f z i)) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [PowerSeries.algebraMap_apply]
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (.aeval_mvPolynomial hf p) (.aeval_mvPolynomial hf q), ip, iq]
  | mul_X p i ih =>
    simp_rw [map_mul, MvPolynomial.aeval_X]
    rw [taylorSeries_fun_mul (.aeval_mvPolynomial hf p) (hf i), ih]

end OAI.NumberTheory.Transcendence
end

-- === OAI.NumberTheory.Transcendence.Exponential.Probe.Numeric ===
section


/-
# Probe scales

Here `s` is arbitrarily large, `b` a budget parameter polynomial in `s` but
at least a huge power of `s`. We multiply `b^100` primes together for the
throughput radix, and add two much smaller batches for slack. The signal-label
vs payload calculation is close to an exact dimension match; we allow a
relative deficit of `s⁻³⁰`. In the saving encoding we allow only `s⁻³⁰` nats
of *total* padding, achieved since each per-prime overhead is exponentially
small in `s`.

All primes chosen at a given scale will be in `[exp(s), exp(2s)]`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

open Filter
open Real (exp log)

/-- Prime input. -/
def Windows : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (D : ℕ),
    ∃ᶠ s : ℕ in atTop, ∃ S : Finset Nat.Primes, s^D ≤ S.card ∧
      ∀ p ∈ S, log (p : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) ∧ Nonempty (E →+* ℚ_[p])

namespace Board

def width (e : ℕ) : ℕ := 2 * e^2 + e + 1

theorem width_mono : Monotone width := fun _ _ h => by unfold width; gcongr

/-- Fixed thresholds on s. -/
structure Large (C s : ℕ) : Prop where
  abs : (10610 : ℝ) ≤ s
  coeff : 2*C ≤ s
  margin : (width C : ℝ) * 4 * C ≤ s * log 2
  room : ((s : ℝ)^C)^10610 ≤ exp s

theorem large (C : ℕ) : ∀ᶠ s in atTop, Large C s := by
  have t : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop 10610), eventually_ge_atTop (2*C),
    t.eventually (eventually_ge_atTop ((width C : ℝ) * 4 * C / log 2)),
    ((Real.tendsto_exp_div_pow_atTop (C*10610)).comp t).eventually (eventually_ge_atTop 1)]
    with s h1 h2 h3 h4
  change 10610 ≤ (s : ℝ) at h1
  have hs : 0 < (s : ℝ) := by linarith only [h1]
  refine ⟨h1,h2,(div_le_iff₀ (Real.log_pos (by norm_num))).mp h3,?_⟩
  rw [← pow_mul]
  exact (one_le_div (pow_pos hs _)).mp h4

/-- Internal numerical setup. Three prime batches: one of size b^100 for m,
two of size b^50 for the U and n increments. -/
structure Plan (B : Board) (C e d d' : ℕ) : Prop extends Model B C e d d', Large C B.s where
  row : B.r = 2 * B.b^10000
  col : B.c = B.b^500
  dvd : B.m ∣ B.n
  pay : log B.m ∈ Set.Icc ((B.b : ℝ)^100 * B.s) ((B.b : ℝ)^100 * (2 * B.s))
  rail : log B.U - log B.m ∈ Set.Icc ((B.b : ℝ)^50 * B.s) ((B.b : ℝ)^50 * (2 * B.s))
  last : log B.n - log B.U ∈ Set.Icc ((B.b : ℝ)^50 * B.s) ((B.b : ℝ)^50 * (2 * B.s))

abbrev Index (t : ℕ) :=
  (Fin (t^100) ⊕ Fin (t^50)) ⊕ Fin (t^50)

theorem card_index (t : ℕ) :
    (Nat.card (Index t) : ℝ) = (t : ℝ)^100 + (t : ℝ)^50 + (t : ℝ)^50 := by
  simp [Index, Nat.card_eq_fintype_card]

theorem card_index_le {t : ℕ} (ht : 3 ≤ (t : ℝ)) :
    (Nat.card (Index t) : ℝ) ≤ (t : ℝ)^101 := by
  have ht1 : 1 ≤ (t : ℝ) := by linarith
  rw [card_index, pow_succ (t : ℝ) 100]
  linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg (Nat.cast_nonneg t) 100),
    pow_le_pow_right₀ ht1 (show 50 ≤ 100 by decide)]

namespace Plan

variable {B : Board} {C e d d' : ℕ} (P : B.Plan C e d d')
include P


theorem s1 : 1 ≤ (B.s : ℝ) := by linarith only [P.abs]
theorem s0 : 0 < (B.s : ℝ) := zero_lt_one.trans_le P.s1

theorem sbPow {k : ℕ} (hk : k ≤ 100000000) : (B.s : ℝ)^k ≤ (B.b : ℝ) :=
  (pow_le_pow_right₀ P.s1 hk).trans (by exact_mod_cast P.b_low)

theorem sb : (B.s : ℝ) ≤ (B.b : ℝ) := (pow_one (B.s : ℝ)).symm.trans_le (P.sbPow (by decide))

theorem sb6 : 6 * (B.s : ℝ) ≤ (B.b : ℝ) := calc
  _ ≤ (B.s : ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [P.abs]) P.s0.le
  _ ≤ (B.b : ℝ) := P.sbPow (by decide)

theorem b1 : 1 ≤ (B.b : ℝ) := P.s1.trans P.sb
theorem b2 : 2 ≤ (B.b : ℝ) := by linarith only [P.abs, P.sb]
theorem b0 : 0 < (B.b : ℝ) := zero_lt_one.trans_le P.b1

theorem bmono {i j : ℕ} (h : i ≤ j) : (B.b : ℝ)^i ≤ (B.b : ℝ)^j := pow_le_pow_right₀ P.b1 h

theorem bExp : (B.b : ℝ)^10610 ≤ exp (B.s : ℝ) :=
  (pow_le_pow_left₀ P.b0.le (show (B.b : ℝ) ≤ (B.s : ℝ)^C by exact_mod_cast P.b_high) 10610).trans P.room

/- ### Modulus sizes -/

theorem pay_low : (B.b : ℝ)^100 ≤ log B.m :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.pay.1

theorem pay_pos : 0 < log B.m := (pow_pos P.b0 _).trans_le P.pay_low

theorem rail_low : (B.b : ℝ)^50 ≤ log B.U - log B.m :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.rail.1

theorem last_low : (B.b : ℝ)^50 ≤ log B.n - log B.U :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.last.1

theorem mu : log B.m < log B.U := sub_pos.mp ((pow_pos P.b0 _).trans_le P.rail_low)

theorem un : log B.U < log B.n := sub_pos.mp ((pow_pos P.b0 _).trans_le P.last_low)

theorem n_low : (B.b : ℝ)^100 ≤ log B.n := P.pay_low.trans (P.mu.trans P.un).le

theorem n_pos : 0 < log B.n := P.pay_pos.trans (P.mu.trans P.un)

theorem nHigh : log B.n ≤ (B.b : ℝ)^101 := calc
  _ ≤ (B.b : ℝ)^100 * (6 * (B.s : ℝ)) := by
    have h : (B.b : ℝ)^50 * (2 * (B.s : ℝ)) ≤ (B.b : ℝ)^100 * (2 * (B.s : ℝ)) :=
      mul_le_mul_of_nonneg_right (P.bmono (by decide)) (by positivity)
    linarith only [P.pay.2, P.rail.2, P.last.2, h]
  _ ≤ _ := by rw [pow_succ (B.b : ℝ) 100]; gcongr; exact P.sb6

theorem gap : log B.n - log B.m ≤ (B.b : ℝ)^60 := calc
  _ ≤ (B.b : ℝ)^50 * (4 * (B.s : ℝ)) := by linarith only [P.rail.2, P.last.2]
  _ ≤ (B.b : ℝ)^51 := by rw [pow_succ (B.b : ℝ) 50]; gcongr; linarith only [P.s1, P.sb6]
  _ ≤ _ := P.bmono (by decide)

theorem double : log B.n ≤ 2 * log B.m := by
  linarith only [P.gap, P.bmono (show 60 ≤ 100 by decide), P.pay_low]

/-- Close fit: per enlarged dimension of multiplicity d'. -/
theorem scalar :
    d' * log B.n ≤ d * log B.m * (1 + ((B.s : ℝ)^30)⁻¹) := by
  have hd : (d : ℝ) ≤ d' := by exact_mod_cast P.d_le
  have hd1 : ((d' : ℝ)-d) * (B.s : ℝ)^100 ≤ d := by
    rw [← Nat.cast_sub P.d_le]; exact_mod_cast P.d_gap
  have hs : (B.s : ℝ)^30 * 4 ≤ (B.s : ℝ)^100 := calc
    _ ≤ (B.s : ℝ)^31 := by rw [pow_succ (B.s : ℝ) 30]; gcongr; linarith only [P.abs]
    _ ≤ _ := pow_le_pow_right₀ P.s1 (by decide)
  have a : ((d' : ℝ)-d) * ((B.s : ℝ)^30*4) * log B.n ≤ d * (2 * log B.m) :=
    mul_le_mul ((mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hd)).trans hd1)
      P.double P.n_pos.le (by positivity)
  have g : (log B.n - log B.m) * (B.s : ℝ)^30 * 2 ≤ log B.m := calc
    _ ≤ (B.b : ℝ)^60 * (B.b : ℝ) * (B.b : ℝ) := by
      exact mul_le_mul (mul_le_mul P.gap (P.sbPow (by decide)) (pow_nonneg P.s0.le _)
        (pow_nonneg P.b0.le _)) P.b2 (by norm_num)
        (mul_nonneg (pow_nonneg P.b0.le _) P.b0.le)
    _ = (B.b : ℝ)^62 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.pay_low
  rw [mul_add, mul_one, ← div_eq_mul_inv, ← sub_le_iff_le_add']
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  linarith only [a, mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d)]

/- ### Counting payload -/


theorem width_room : (e+1) * d' ≤ Nat.card B.W := by
  rw [P.card_W]
  have he : 1 ≤ e^2 := one_le_pow₀ P.e_pos
  exact Nat.mul_le_mul_right _ (by omega)

theorem d_room : d ≤ B.b := calc
  _ ≤ (e+1) * d' := P.d_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))
  _ ≤ _ := P.width_room.trans P.width

theorem I_room (i : B.Island) : Nat.card (B.I i) ≤ B.b := by
  apply le_trans _ (P.width_room.trans P.width)
  cases i with
  | none => rw [P.card_A]; exact Nat.mul_le_mul_left _ P.d_le
  | some i => rw [P.card_B]; exact Nat.mul_le_mul (Nat.le_succ _) P.d_le

omit P in
theorem cells_eq : (Nat.card B.Cell : ℝ) = B.r * (B.c : ℝ) := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.cast_mul]

omit P in
theorem cells_ge : 1 ≤ (Nat.card B.Cell : ℝ) :=
  Nat.one_le_cast.mpr Nat.card_pos

theorem cells_le : (Nat.card B.Cell : ℝ) ≤ (B.b : ℝ)^10501 := by
  rw [cells_eq, P.row, P.col]
  push_cast
  rw [mul_assoc, ← pow_add, pow_succ' (B.b : ℝ) 10500]
  exact mul_le_mul_of_nonneg_right P.b2 (pow_nonneg P.b0.le _)

theorem card_args :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib =
      (Nat.card B.Cell : ℝ) * (width e * (d : ℝ)) := by
  rw [Nat.card_prod, Nat.card_sigma]
  simp_rw [Nat.card_prod, P.card_A, P.card_B]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, P.ib_eq, width]
  push_cast
  ring

omit P in
theorem args_ge :
    (Nat.card B.Cell : ℝ) ≤ (Nat.card B.Ia : ℝ) + Nat.card B.Ib := by
  apply le_trans _ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  conv_rhs => rw [Nat.card_prod, Nat.cast_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr Nat.card_pos)

theorem args_le :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib ≤ (B.b : ℝ)^10503 := by
  have hw : width e * d ≤ B.b + B.b := by
    unfold width
    rw [add_mul, one_mul]
    refine Nat.add_le_add ?_ P.d_room
    apply le_trans _ P.width
    rw [P.card_W]
    exact Nat.mul_le_mul_left _ P.d_le
  have hw' : width e * (d : ℝ) ≤ (B.b : ℝ) + (B.b : ℝ) := by exact_mod_cast hw
  have hh : (B.b : ℝ) + (B.b : ℝ) ≤ (B.b : ℝ)^2 := by rw [← two_mul, sq]; exact mul_le_mul_of_nonneg_right P.b2 P.b0.le
  rw [P.card_args, show 10503 = 10501 + 2 from rfl, pow_add]
  exact mul_le_mul P.cells_le (hw'.trans hh) (by positivity) (pow_nonneg P.b0.le _)

omit P in
theorem pay_eq :
    B.N = ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * log B.m := by
  rw [N, payloadA, payloadB, logCard_fun, logCard_fun, logCard_fin, add_mul]

theorem total_ge : (Nat.card B.Cell : ℝ) * (B.b : ℝ)^100 ≤ B.N := by
  rw [pay_eq]
  exact mul_le_mul args_ge P.pay_low (pow_nonneg P.b0.le _) (by positivity)

theorem total_pos : 0 < B.N :=
  (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (pow_pos P.b0 _)).trans_le P.total_ge

theorem total_s : (B.s : ℝ)^100000000 ≤ B.N :=
  (P.sbPow le_rfl).trans (calc
    _ ≤ (B.b : ℝ)^100 := le_self_pow₀ P.b1 (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (pow_nonneg P.b0.le _) cells_ge).trans P.total_ge)

theorem total_le : B.N ≤ (B.b : ℝ)^10610 := calc
  _ ≤ (B.b : ℝ)^10503 * (B.b : ℝ)^101 := by
    rw [pay_eq]
    exact mul_le_mul P.args_le ((P.mu.trans P.un).le.trans P.nHigh) P.pay_pos.le
      (pow_nonneg P.b0.le _)
  _ ≤ _ := by rw [← pow_add]; exact P.bmono (by decide)

theorem log_total : log B.N ≤ log B.n / (B.s : ℝ)^30 := by
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ 10610 * log (B.b : ℝ) * (B.s : ℝ)^30 := by
      have h := Real.log_le_log P.total_pos P.total_le
      rw [Real.log_pow, Nat.cast_ofNat] at h
      exact mul_le_mul_of_nonneg_right h (pow_nonneg P.s0.le _)
    _ ≤ (B.b : ℝ)*(B.b : ℝ)*(B.b : ℝ) :=
      mul_le_mul (mul_le_mul (P.abs.trans P.sb) (Real.log_le_self P.b0.le)
        (Real.log_nonneg P.b1) P.b0.le) (P.sbPow (by decide)) (pow_nonneg P.s0.le _)
        (mul_nonneg P.b0.le P.b0.le)
    _ = (B.b : ℝ)^3 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.n_low

/- ### Tiny headroom costs -/

theorem tiny {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : (B.b : ℝ)^50 ≤ log y - log x) {k : ℕ} (hk : k ≤ 100000000) :
    ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * x / y ≤ ((B.s : ℝ)^k)⁻¹ := by
  rw [← one_div, div_le_div_iff₀ hy (pow_pos P.s0 _), one_mul, mul_right_comm]
  apply (le_div_iff₀ hx).mp
  calc
    _ ≤ (B.b : ℝ)^10503 * (B.b : ℝ) :=
      mul_le_mul P.args_le (P.sbPow hk) (pow_nonneg P.s0.le _) (pow_nonneg P.b0.le _)
    _ ≤ exp (B.s : ℝ) := by rw [← pow_succ]; exact (P.bmono (by decide)).trans P.bExp
    _ ≤ _ := by
      rw [← Real.le_log_iff_exp_le (div_pos hy hx), Real.log_div hy.ne' hx.ne']
      exact P.sb.trans ((le_self_pow₀ P.b1 (by decide)).trans h)

/-- Signal space pays for all reads, up to a small relative loss. -/
theorem sig_le : logCard B.Sig ≤ B.N * (1 + ((B.s : ℝ)^30)⁻¹) := by
  rw [logCard_fun, logCard_prod, logCard_fun, logCard_fun, logCard_zmod,
    ← add_mul, pay_eq, P.card_args]
  have h : Nat.card B.W + Nat.card B.M ≤ width e * d' := by
    rw [P.card_W, P.card_M, width, add_mul _ 1, one_mul]
    exact Nat.add_le_add_left P.d_le _
  calc
    _ ≤ (Nat.card B.Cell : ℝ) * (width e * (d' : ℝ) * log B.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h) P.n_pos.le)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [mul_assoc] using P.scalar

theorem follows :
    (Nat.card B.Cell : ℝ) * ((Nat.card B.M + ((e*d' : ℕ) : ℝ)) * log B.n) ≤
      B.payloadA + B.N / (B.s : ℝ)^30 := by
  have room : B.payloadA ≤ B.N :=
    le_add_of_nonneg_right (logCard_nonneg B.PayloadB)
  rw [P.card_M, Nat.cast_mul]
  calc
    _ ≤ (Nat.card B.Cell : ℝ) * (((e:ℝ)+1) * d' * log B.n) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ P.n_pos.le
      rw [add_mul, one_mul, add_comm]
      gcongr
      exact P.d_le
    _ ≤ B.payloadA * (1 + ((B.s : ℝ)^30)⁻¹) := by
      have ha : B.payloadA = (Nat.card B.Cell : ℝ) * (((e:ℝ)+1) * d) * log B.m := by
        rw [payloadA, logCard_fun, Nat.card_prod, P.card_A, logCard_fin]
        push_cast
        rfl
      rw [ha]
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [mul_assoc] using P.scalar
    _ ≤ _ := by
      rw [mul_add, mul_one, ← div_eq_mul_inv]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right room (pow_nonneg P.s0.le _))

theorem valid : B.Valid := by
  have hn : 0 < (B.n : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : 0 < (B.m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hu : 0 < (B.U : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm2 : 1 < (B.m : ℝ) :=
    (Real.log_lt_log_iff zero_lt_one hm).mp (Real.log_one.trans_lt P.pay_pos)
  exact {
    s_low := by exact_mod_cast (show 2 ≤ (B.s : ℝ) by linarith only [P.abs])
    b_low := P.b_low
    L_eq := P.L_eq
    r_eq := P.row
    c_eq := P.col
    stride_low := P.stride_low
    stride_high := P.stride_high
    ib_le := P.ib_eq.trans_le ((Nat.mul_le_mul_left _ P.e_le).trans P.coeff)
    n_low := P.n_low
    n_high := P.nHigh
    m_dvd := P.dvd
    m_low := by change 1 < B.m; exact_mod_cast hm2
    m_lt_U := Nat.cast_lt.mp ((Real.log_lt_log_iff hm hu).mp P.mu)
    U_lt_n := Nat.cast_lt.mp ((Real.log_lt_log_iff hu hn).mp P.un)
    m_gap := P.gap
    U_gap := P.last_low
    m_U_gap := P.rail_low
    card_W := P.width
    card_M := P.card_M.trans_le P.d_room
    card_I := P.I_room
    T_le := P.T_le
    N_pos := P.total_pos
    N_s := P.total_s
    N_low := by
      rw [← cells_eq]
      exact le_trans (mul_le_mul_of_nonneg_left (P.bmono (by decide)) (Nat.cast_nonneg _))
        P.total_ge
    N_high := P.total_le
    log_N := P.log_total
    logCard_sig := by rw [zpow_neg, zpow_ofNat]; exact P.sig_le
    U_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hu hn P.last_low (by decide)
    m_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hm hu P.rail_low (by decide)
    log_U := P.un.le.trans P.double
  }

/- ### Charging encoding costs -/

theorem Cpos : 0 < (C : ℝ) := Nat.cast_pos.mpr (P.e_pos.trans_le P.e_le)

theorem saving_rate :
    (width e : ℝ) * (2*(B.s : ℝ)) ≤ ((C : ℝ)⁻¹ / 2 * log 2) * (B.s : ℝ)^2 := by
  have ht : width e * 4 * (C : ℝ) ≤ (B.s : ℝ) * log 2 := by
    apply le_trans _ P.margin
    gcongr
    exact width_mono P.e_le
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (C : ℝ) from mul_pos (by norm_num) P.Cpos)
  calc
    _ = (width e : ℝ) * 4 * C * (B.s : ℝ) := by ring
    _ ≤ (B.s : ℝ) * log 2 * (B.s : ℝ) := mul_le_mul_of_nonneg_right ht P.s0.le
    _ = 1 * log 2 * (B.s : ℝ)^2 := by ring
    _ = _ := by rw [← inv_mul_cancel₀ P.Cpos.ne']; ring

theorem saving :
    B.N / (B.s : ℝ)^2 ≤ (Nat.card B.Cell : ℝ) *
      ((Nat.card (Index B.b) * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) * log 2) := by
  have hc : (B.b : ℝ)^100 ≤ Nat.card (Index B.b) := by
    rw [card_index]
    exact (le_add_of_nonneg_right (pow_nonneg P.b0.le _)).trans
      (le_add_of_nonneg_right (pow_nonneg P.b0.le _))
  let r := (Nat.card (Index B.b) : ℝ)
  have hl : log B.m ≤ r * (2*(B.s : ℝ)) :=
    P.pay.2.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [pay_eq, P.card_args, P.card_M]
  apply (div_le_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ (Nat.card B.Cell : ℝ) * (width e * (d : ℝ)) * (r * (2*(B.s : ℝ))) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (Nat.card B.Cell : ℝ) * (r*d) * (width e * (2*(B.s : ℝ))) := by ring
    _ ≤ (Nat.card B.Cell : ℝ) * (r*d) * (((C : ℝ)⁻¹ / 2 * log 2) * (B.s : ℝ)^2) :=
      mul_le_mul_of_nonneg_left P.saving_rate (by unfold r; positivity)
    _ = _ := by unfold r; ring

omit P in
theorem charge {a a' c c' u u' v v' z z' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (ha' : a ≤ a') (hc' : c ≤ c') (hu' : u ≤ u') (hv' : v ≤ v') (hz' : z ≤ z') :
    a * (c * (u*v)) * z ≤ a' * (c' * (u'*v')) * z' := by
  have := ha.trans ha'
  have := hc.trans hc'
  have := hu.trans hu'
  have := hv.trans hv'
  gcongr

theorem pad_capacity :
    (Nat.card B.Cell : ℝ) * ((Nat.card (Index B.b) : ℝ) * (Nat.card B.M * 2)) * (B.s : ℝ)^30 ≤ exp (B.s : ℝ) := by
  have hc := card_index_le ((show 3 ≤ (B.s : ℝ) by linarith only [P.abs]).trans P.sb)
  calc
    _ ≤ (B.b : ℝ)^10501 * ((B.b : ℝ)^101 * ((B.b : ℝ)*(B.b : ℝ))) * (B.b : ℝ) := by
      have ht : (Nat.card B.M : ℝ) ≤ (B.b : ℝ) := by exact_mod_cast (P.card_M.trans_le P.d_room)
      exact charge (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by norm_num) (pow_nonneg P.s0.le _) P.cells_le hc ht P.b2 (P.sbPow (by decide))
    _ = (B.b : ℝ)^10605 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.bExp

theorem budget {p : Index B.b → Nat.Primes} (hp : ∀ i, (B.s : ℝ) ≤ log (p i : ℕ)) :
    B.Budget p C (e*d') := by
  have hlow i := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (p i).2.pos)).mp (hp i)
  refine {
    valid := P.valid
    even_cells := by
      rw [Nat.card_prod, Nat.card_fin, P.row, mul_assoc]
      exact even_two_mul _
    prime_low := fun i => by
      have hL : (B.L : ℝ) ≤ (B.b : ℝ) := by exact_mod_cast (P.L_eq.trans_le P.b_low)
      have hb : 1 < (B.b : ℝ) := (by norm_num : (1:ℝ)<2).trans_le P.b2
      have h : (B.b : ℝ) < (B.b : ℝ)^10610 := by
        simpa only [pow_one] using pow_lt_pow_right₀ hb (show 1 < 10610 by decide)
      exact_mod_cast (max_le P.b2 hL).trans_lt (h.trans_le (P.bExp.trans (hlow i)))
    width := by
      rw [P.card_M]
      apply le_trans _ P.width_room
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left P.d_le _
    padding := ?_
    follower := P.follows
    saving := P.saving
    cover := by
      rw [div_eq_mul_inv, ← mul_inv_rev]
      exact (inv_le_inv₀ P.s0 (mul_pos (by norm_num) P.Cpos)).mpr (by exact_mod_cast P.coeff)
  }
  calc
    _ ≤ (Nat.card B.Cell : ℝ) * (∑ _ : Index B.b, Nat.card B.M * (2 / exp (B.s : ℝ))) := by
      gcongr with i
      exact hlow i
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      simp only [← mul_div_assoc]
      rw [zpow_neg, zpow_ofNat, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos P.s0 _), one_mul]
      exact P.pad_capacity

end Plan

/- ### Allocating from batches of primes -/

theorem batch {s : ℝ} {k : ℕ} (p : Fin k → Nat.Primes)
    (h : ∀ i, log (p i : ℕ) ∈ Set.Icc s (2*s)) :
    0 < ∏ i, (p i : ℕ) ∧ log (∏ i, (p i : ℕ) : ℕ) ∈ Set.Icc (k*s) (k*(2*s)) := by
  refine ⟨Finset.prod_pos (fun i _ => (p i).2.pos), ?_⟩
  rw [Nat.cast_prod, Real.log_prod (fun i _ => (Nat.cast_pos.mpr (p i).2.pos).ne')]
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)

-- `B.expand` preserves large formal powers of symbolic bases definitionally;
-- raise the closed-eval threshold locally as base may be inspected second
-- (there is no large closed-power evaluation here).
theorem allocate {B : Board} {C e d d' : ℕ}
    (hL : Large C B.s) (h : B.Model C e d d') (p : Index B.b → Nat.Primes)
    (hp : ∀ i, log (p i : ℕ) ∈ Set.Icc (B.s : ℝ) (2*B.s)) :
    ∃ K : Kit, K.n = ∏ i, (p i : ℕ) ∧ (B.expand K).Budget p C (e*d') := by
  let m := ∏ i, (p (.inl (.inl i)) : ℕ)
  let x := ∏ i, (p (.inl (.inr i)) : ℕ)
  let y := ∏ i, (p (.inr i) : ℕ)
  obtain ⟨hm,hpm⟩ := batch (fun i => p (.inl (.inl i))) (fun _ => hp _)
  obtain ⟨hx,hpx⟩ := batch (fun i => p (.inl (.inr i))) (fun _ => hp _)
  obtain ⟨hy,hpy⟩ := batch (fun i => p (.inr i)) (fun _ => hp _)
  have hu : 0 < m*x := Nat.mul_pos hm hx
  rw [Nat.cast_pow] at hpm hpx hpy
  have hb := NeZero.pos B.b
  let K : Kit := {
    n := m*x*y
    m := m
    U := m*x
    r := 2 * B.b^10000
    c := B.b^500
    nz_n := ⟨(Nat.mul_pos hu hy).ne'⟩
    nz_m := ⟨hm.ne'⟩
    nz_U := ⟨hu.ne'⟩
    nz_r := ⟨(Nat.mul_pos (by decide) (pow_pos hb _)).ne'⟩
    nz_c := ⟨(pow_pos hb _).ne'⟩
  }
  have plan : (B.expand K).Plan C e d d' := {
    toModel := { h with }
    toLarge := hL
    row := rfl
    col := rfl
    dvd := dvd_mul_of_dvd_left (dvd_mul_right m x) y
    pay := hpm
    rail := by
      change log (m*x : ℕ) - log m ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr hx).ne',
        add_sub_cancel_left]
      exact hpx
    last := by
      change log (m*x*y : ℕ) - log (m*x : ℕ) ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hu).ne' (Nat.cast_pos.mpr hy).ne',
        add_sub_cancel_left]
      exact hpy
  }
  refine ⟨K, ?_, plan.budget (p := p) (fun i => (hp i).1)⟩
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]

end Board

theorem Supply.assemblyStep (primes : Windows) : Supply := by
  intro E _ C
  refine ((primes E (C*101)).and_eventually (Board.large C)).mono ?_
  rintro s ⟨⟨S,hS,hp⟩,hL⟩ B hs e d d' hm
  subst s
  let I := Board.Index B.b
  have hb : 3 ≤ (B.b : ℝ) := by
    have hs3 : 3 ≤ B.s := by exact_mod_cast ((by norm_num : (3:ℝ) ≤ 10610).trans hL.abs)
    exact_mod_cast hs3.trans ((Nat.le_self_pow (by decide) _).trans hm.b_low)
  have hcard : Nat.card I ≤ B.b ^ 101 := by exact_mod_cast Board.card_index_le hb
  have hr : Fintype.card I ≤ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [pow_mul] at hS
    exact hcard.trans ((Nat.pow_le_pow_left hm.b_high _).trans hS)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hr
  let p i := (f i).1
  obtain ⟨K,hK⟩ := Board.allocate hL hm p (fun i => (hp _ (f i).2).1)
  exact ⟨I,inferInstance,p,K, Subtype.val_injective.comp f.injective, fun i => hp _ (f i).2, hK⟩

end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Probe.Primes ===
section


/-
# The sparse prime input

Unlike the divisor-prime sweep we don't need a dense set of split primes;
just infinitely many sufficiently populated windows. Here is an elementary
way using polynomial values. Take a monic minimal polynomial of
an integral primitive element.
Its large primes of support are all suitable, by Hensel. Its values on the
positive integers are eventually positive, injective and of polynomial
growth, forcing some divergence at the primes via Euler products.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument

open Polynomial Filter
open Real (exp log)

section PolynomialValues

/-- Supported values growing slower than some power. -/
theorem values (F : ℤ[X]) (hm : F.Monic) (hd : 0 < F.natDegree) :
    ∃ (d k : ℕ) (m : ℕ → ℕ), 0 < d ∧ Function.Injective m ∧ ∀ n,
      0 < m n ∧ m n ≤ (n+k)^d ∧ (m n : ℤ) = F.eval ↑(n+k) := by
  let P := F.map (Int.castRingHom ℝ)
  have hl : P.leadingCoeff = 1 := hm.map _
  have hpd : 0 < P.natDegree := by unfold P; rwa [hm.natDegree_map]
  have hder : 0 < (derivative P).leadingCoeff := by
    rw [leadingCoeff_derivative, hl, one_mul]
    exact Nat.cast_pos.mpr hpd
  have hp : ∀ᶠ x in atTop, 0 < P.eval x :=
    P.isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos (hl.symm ▸ zero_lt_one) (pow_pos hx _))
  have hdp : ∀ᶠ x in atTop, 0 < (derivative P).eval x :=
    (derivative P).isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos hder (pow_pos hx _))
  let d := P.natDegree + 1
  have hbound : ∀ᶠ x in atTop, P.eval x ≤ x^d := by
    have ht := P.div_tendsto_atTop_zero_of_degree_lt (X^d) (by
      rw [degree_X_pow]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))
    filter_upwards [eventually_gt_atTop 0, ht.eventually (ge_mem_nhds zero_lt_one)] with x hx hu
    simpa [div_le_iff₀ (pow_pos hx d)] using hu
  obtain ⟨z,hz⟩ := eventually_atTop.mp (hp.and (hdp.and hbound))
  have hmono : StrictMonoOn (fun x => P.eval x) (Set.Ici z) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) P.continuous.continuousOn
    intro x hx
    rw [P.deriv]
    exact (hz x (interior_subset hx)).2.1
  obtain ⟨k,hk⟩ := exists_nat_gt z
  have hn (n : ℕ) : z ≤ ((n+k : ℕ) : ℝ) :=
    hk.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have ht (n : ℕ) :
      ((F.eval ↑(n+k : ℕ) : ℤ) : ℝ) = P.eval ↑(n+k : ℕ) :=
    (eval_natCast_map (Int.castRingHom ℝ) F _).symm
  let m n := (F.eval ↑(n+k : ℕ)).toNat
  have hme n : (m n : ℤ) = F.eval ↑(n+k : ℕ) :=
    Int.toNat_of_nonneg (Int.cast_nonneg_iff (R := ℝ) |>.mp (by rw [ht]; exact (hz _ (hn n)).1.le))
  have hmP n : (m n : ℝ) = P.eval ↑(n+k : ℕ) := by rw [← ht, ← hme, Int.cast_natCast]
  refine ⟨d,k,m,Nat.succ_pos _,?_,?_⟩
  · intro i j e
    have h : ((i+k : ℕ) : ℝ) = ((j+k : ℕ) : ℝ) :=
      hmono.injOn (hn i) (hn j) (by rw [← hmP, ← hmP, e])
    exact Nat.add_right_cancel (Nat.cast_injective h)
  · intro n
    rw [← Nat.cast_pos (α := ℝ), ← Nat.cast_le (α := ℝ), hmP, Nat.cast_pow]
    exact ⟨(hz _ (hn n)).1, (hz _ (hn n)).2.2, hme n⟩

end PolynomialValues

section Support

open IntermediateField

variable (E : Type*) [Field E] [NumberField E]

theorem generator : ∃ x : E, IsIntegral ℤ x ∧ ℚ⟮x⟯ = ⊤ := by
  obtain ⟨y,hy⟩ := Field.exists_primitive_element ℚ E
  have hai : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨a,ha,hx⟩ := hai.exists_integral_multiple
  refine ⟨a • y, hx, top_unique ?_⟩
  rw [← hy, adjoin_simple_le_iff]
  let K := ℚ⟮a • y⟯
  have h := K.div_mem (mem_adjoin_simple_self _ _) (K.intCast_mem a)
  rw [zsmul_eq_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr ha)] at h
  exact h

/-- All large prime divisors of values of one polynomial are good. -/
theorem support :
    ∃ (F : ℤ[X]) (B : ℕ), F.Monic ∧ 0 < F.natDegree ∧
      ∀ (p : ℕ) [Fact p.Prime], B < p → ∀ t, (p : ℤ) ∣ F.eval t → Nonempty (E →+* ℚ_[p]) := by
  obtain ⟨x,hx,hE⟩ := generator E
  let F := minpoly ℤ x
  let G := derivative F
  have hd : 0 < F.natDegree := minpoly.natDegree_pos hx
  have hmap : minpoly ℚ x = F.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  have hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) (G.map (algebraMap ℤ ℚ)) := by
    rw [← derivative_map, ← hmap]
    exact Algebra.IsSeparable.isSeparable ℚ x
  have hnz : F.resultant G ≠ 0 := by
    intro h
    apply resultant_ne_zero _ _ hcop
    have hi : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    rw [resultant_map_map, natDegree_map_eq_of_injective hi,
      natDegree_map_eq_of_injective hi, h, map_zero]
  refine ⟨F,(F.resultant G).natAbs, minpoly.monic hx, hd, ?_⟩
  intro p _ hp t ht
  have ht' : ¬ (p : ℤ) ∣ G.eval t := by
    obtain ⟨a,b,-,-,h⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl (Or.inl hd.ne')
    intro hg
    have hh := congrArg (eval t) h
    rw [eval_add, eval_mul, eval_mul, eval_C] at hh
    have hr : (p : ℤ) ∣ F.resultant G := by
      rw [← hh]
      exact dvd_add (dvd_mul_of_dvd_left ht _) (dvd_mul_of_dvd_left hg _)
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hnz)
      (Int.natAbs_dvd_natAbs.mpr hr))
  let u := algebraMap ℤ ℤ_[p] t
  have hh : ‖aeval u F‖ < ‖aeval u (derivative F)‖ ^ 2 := by
    have hu (H : ℤ[X]) : aeval u H = ↑(H.eval t) := eval₂_at_apply (algebraMap ℤ ℤ_[p]) t
    rw [hu, hu]
    exact ((PadicInt.norm_int_lt_one_iff_dvd _).mpr ht).trans_le (one_le_pow₀
      (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd _).mp ht')))
  obtain ⟨z,hz,-⟩ := hensels_lemma hh
  have hz' : aeval (algebraMap ℤ_[p] ℚ_[p] z) (minpoly ℚ x) = 0 := by
    rw [hmap, aeval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero]
  let ψ : AdjoinRoot (minpoly ℚ x) →+* ℚ_[p] :=
    AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) _ hz'
  have hadj : Nonempty (ℚ⟮x⟯ →+* ℚ_[p]) :=
    ⟨ψ.comp (adjoinRootEquivAdjoin ℚ (Algebra.IsIntegral.isIntegral x)).symm.toRingEquiv.toRingHom⟩
  rw [hE] at hadj
  exact ⟨hadj.some.comp topEquiv.symm.toRingEquiv.toRingHom⟩

end Support

section Euler

def weight (d : ℕ) : ℕ →* ℝ where
  toFun n := (n : ℝ)^(-(d : ℝ)⁻¹)
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

theorem weight_nn (d n : ℕ) : 0 ≤ weight d n := Real.rpow_nonneg (Nat.cast_nonneg _) _

variable {d : ℕ}

theorem weight_anti (d : ℕ) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    weight d y ≤ weight d x :=
  Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hxy)
    (neg_nonpos.mpr (by positivity))

theorem weight_lt (hd : 0 < d) {p : ℕ} (hp : 1 < p) : weight d p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (neg_lt_zero.mpr (by positivity))

theorem factor_le (hd : 0 < d) {p : ℕ} (hp : p.Prime) :
    (1 - weight d p)⁻¹ ≤ exp (weight d p / (1 - weight d 2)) := by
  have hpos := sub_pos.mpr (weight_lt hd hp.one_lt)
  calc
    _ = weight d p / (1 - weight d p) + 1 := by
      rw [← one_div, div_add_one hpos.ne', add_sub_cancel]
    _ ≤ weight d p / (1 - weight d 2) + 1 := by
      gcongr
      · exact weight_nn ..
      · exact sub_pos.mpr (weight_lt hd (by decide))
      · exact weight_anti _ (by decide) hp.two_le
    _ ≤ _ := Real.add_one_le_exp _

/-- A sequence of supported values forces unbounded prime subsums. -/
theorem mass (hd : 0 < d) (k : ℕ) (m : ℕ → ℕ) (hm : Function.Injective m)
    (hm' : ∀ n, 0 < m n ∧ m n ≤ (n+k)^d) (C : ℝ) :
    ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ ∃ n, p ∣ m n) ∧ C < ∑ p ∈ T, weight d p := by
  by_contra! H
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff k).mp
  apply summable_of_sum_le (c := exp (C / (1 - weight d 2))) (fun _ => by positivity)
  intro U
  let T := U.biUnion (fun n => (m n).primeFactors)
  have ht : ∀ p ∈ T, p.Prime ∧ ∃ n, p ∣ m n := by
    intro p hp
    obtain ⟨n,-,hn⟩ := Finset.mem_biUnion.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hn).1, n, (Nat.mem_primeFactors.mp hn).2.1⟩
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := weight d) (fun {p} hp => by
      rw [Real.norm_of_nonneg (weight_nn ..)]
      exact weight_lt hd hp.one_lt) T).2
  rw [Finset.filter_true_of_mem (fun p hp => (ht p hp).1)] at hs
  have hf (n : U) : m n ∈ Nat.factoredNumbers T := by
    refine Nat.mem_factoredNumbers.mpr ⟨(hm' n).1.ne', fun p hp => ?_⟩
    exact Finset.mem_biUnion.mpr ⟨n, n.2, List.mem_toFinset.mpr hp⟩
  let e : U ↪ Nat.factoredNumbers T :=
    ⟨fun n => ⟨m n, hf n⟩, fun _ _ h => Subtype.ext (hm (congrArg Subtype.val h))⟩
  calc
    _ ≤ ∑ n ∈ U, weight d (m n) := by
      refine Finset.sum_le_sum fun n _ => le_trans ?_ (weight_anti d (hm' n).1 (hm' n).2)
      change _ ≤ ((((n+k)^d : ℕ) : ℝ)) ^ (-(d : ℝ)⁻¹)
      rw [Real.rpow_neg (by positivity), Nat.cast_pow,
        Real.pow_rpow_inv_natCast (by positivity) hd.ne']
    _ ≤ ∏ p ∈ T, (1 - weight d p)⁻¹ := by
      have h := sum_le_hasSum (U.attach.map e) (fun _ _ => weight_nn ..) hs
      rw [Finset.sum_map] at h
      rwa [← Finset.sum_attach]
    _ ≤ ∏ p ∈ T, exp (weight d p / (1 - weight d 2)) :=
      Finset.prod_le_prod
        (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (weight_lt hd (ht p hp).1.one_lt).le))
        (fun p hp => factor_le hd (ht p hp).1)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.sum_div, Real.exp_le_exp]
      exact div_le_div_of_nonneg_right (H T ht)
        (sub_nonneg.mpr (weight_lt hd (by decide)).le)

end Euler

theorem windows : Windows := by
  intro E _ D
  obtain ⟨F,B,hm,hdF,hgood⟩ := support E
  obtain ⟨d,k,m,hd,hi,hvals⟩ := values F hm hdF
  apply frequently_atTop.mpr
  intro N
  let a (s : ℕ) := (s : ℝ)^D * exp (-(d : ℝ)⁻¹ * (s : ℝ))
  have ha : Summable a := Real.summable_pow_mul_exp_neg_nat_mul D (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (max (B : ℝ) (exp ((N+1 : ℕ) : ℝ)))
  obtain ⟨T,hT,hlarge⟩ := mass hd k m hi (fun n => ⟨(hvals n).1, (hvals n).2.1⟩)
    ((∑' s, a s) + ∑ p ∈ Finset.range L, weight d p)
  let U := T.filter (L ≤ ·)
  have hu : ∑' s, a s < ∑ p ∈ U, weight d p := by
    by_contra! h
    apply hlarge.not_ge
    rw [← Finset.sum_filter_add_sum_filter_not T (L ≤ ·)]
    refine add_le_add h (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => weight_nn ..))
    intro p hp
    exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2)
  let bin (p : ℕ) := ⌊log p⌋₊
  have hwin : ∑ s ∈ U.image bin, a s <
      ∑ s ∈ U.image bin, ∑ p ∈ U with bin p = s, weight d p := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem bin hp)]
    exact (ha.sum_le_tsum _ (by intro s _; unfold a; positivity)).trans_lt hu
  obtain ⟨s,hs,hf⟩ := Finset.exists_lt_of_sum_lt hwin
  have hslo : N+1 ≤ s := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hp,hpL⟩ := Finset.mem_filter.mp hp
    apply Nat.le_floor
    rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (hT p hp).1.pos)]
    exact (le_max_right ..).trans (hL.le.trans (Nat.cast_le.mpr hpL))
  have hs1 : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  let V := U.filter (fun p => bin p = s)
  have hVT {p} (hp : p ∈ V) : p ∈ T :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hlog {p} (hp : p ∈ V) : log p ∈ Set.Icc (s : ℝ) (2*s) := by
    have e : ⌊log p⌋₊ = s := (Finset.mem_filter.mp hp).2
    constructor
    · rw [← e]
      exact Nat.floor_le (Real.log_nonneg (by exact_mod_cast (hT p (hVT hp)).1.one_lt.le))
    · have h := Nat.lt_floor_add_one (log p)
      rw [e] at h
      linarith only [h,hs1]
  have hv : s^D ≤ V.card := by
    have hw : a s ≤ ∑ _p ∈ V, exp (-(d : ℝ)⁻¹ * s) := by
      apply hf.le.trans
      refine Finset.sum_le_sum fun p hp => ?_
      change (p : ℝ)^(-(d : ℝ)⁻¹) ≤ _
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (hT p (hVT hp)).1.pos), Real.exp_le_exp,
        mul_comm]
      exact mul_le_mul_of_nonpos_left (hlog hp).1 (neg_nonpos.mpr (by positivity))
    unfold a at hw
    rw [Finset.sum_const, nsmul_eq_mul, mul_le_mul_iff_left₀ (Real.exp_pos _)] at hw
    exact_mod_cast hw
  let e : V ↪ Nat.Primes := ⟨fun p => ⟨p,(hT p (hVT p.2)).1⟩, fun _ _ h =>
    Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩
  refine ⟨s, by omega, V.attach.map e, by simpa using hv, ?_⟩
  rintro p hp
  obtain ⟨p,-,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨-,n,hn⟩ := hT p (hVT p.2)
  have hBp : B < p :=
    (Nat.cast_lt.mp ((le_max_left ..).trans_lt hL)).trans_le
      (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2
  refine ⟨hlog p.2, hgood (e p) hBp ((n+k : ℕ) : ℤ) ?_⟩
  rw [← (hvals n).2.2]
  exact Int.natCast_dvd_natCast.mpr hn

end OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

theorem Windows.assemblyStep : Windows := PrimeArgument.windows

end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Readout.Decoder ===
section


/-
# Readout decoder

Here is the decoding calculation for *post-interpolation* diagonal gates.

Each state label has a digit $z$ for each probe; we want to share a
payload digit $k=k(z)$ with an intermediate site. On the input rail
$x$, our diagonal gate contributes a power $b(z)^x$, where
$\log|b(z)|=-2tk(z)$ and $t$ is large positive. The intermediate
site with putative payload $a$ multiplies by $e^{-ta^2}$ and
sends $x+a$ on its return rail. The endpoint divides out the
factor it would have gotten if the payload were correct, now using its
version $x'$ of the input, and requiring $x'+k$ to match the
received value. Thus (when the state index passes unchanged) we get
an entry of modulus

$$
  \exp(-t(a^2+2kx-k^2-2kx'))=\exp(-t(a-k)^2).
$$

So we approximately test payload equality *and* force $x'=x$
there. This works across all probes and both gates. The return rails
are very slightly wider; no wrap exceptions are needed at this step.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Readout

open Probe MatrixApprox

def send {m U : ℕ} {I : Type} (a : I → Fin m) (x : I → Fin U) : I → Fin (U + m) :=
  fun i => ⟨(x i).val + (a i).val, Nat.add_lt_add (x i).isLt (a i).isLt⟩

variable (B : Board)

abbrev plan (U : Type) [Fintype U] [Nonempty U] : Braid.Shape where
  A := B.PayloadA
  B := B.PayloadB
  U := U
  X := B.RailA
  Y := B.RailB
  R := B.Ia → Fin (B.U + B.m)
  V := B.Ib → Fin (B.U + B.m)
  sendA := send
  sendB := send

theorem plan_valid (hv : B.Valid) (U : Type) [Fintype U] [Nonempty U] :
    (plan B U).Valid B.s B.n := by
  have hs : (1:ℝ) ≤ B.s := by exact_mod_cast NeZero.one_le
  have hU : (0:ℝ) < B.U := Nat.cast_pos.mpr (NeZero.pos _)
  have ret (I : Type) [Finite I] (hI : Nat.card I ≤ Nat.card B.Ia + Nat.card B.Ib) :
      logCard (I → Fin (B.U + B.m)) ≤ logCard (I → Fin B.U) + (B.s : ℝ)^(-30 : ℤ) := by
    rw [← sub_le_iff_le_add', logCard_fun, logCard_fun, ← mul_sub,
      logCard_fin, logCard_fin, Nat.cast_add, ← Real.log_div (by positivity) hU.ne']
    refine le_trans ?_ (hv.m_tiny.trans (zpow_le_zpow_right₀ hs (by decide)))
    rw [mul_div_assoc]
    have h := Real.log_le_sub_one_of_pos (show 0 < ((B.U:ℝ)+B.m)/B.U by positivity)
    rw [add_div, div_self hU.ne', add_sub_cancel_left] at h
    rw [add_div, div_self hU.ne']
    exact mul_le_mul_of_nonneg (by exact_mod_cast hI) h (by positivity) (by positivity)
  refine ⟨?_, hv.log_N, ?_, ?_, ?_⟩
  · exact (pow_le_pow_right₀ hs (by decide : 30 ≤ 100000000)).trans hv.N_s
  · change _ ≤ 10 * B.N
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 10) hv.N_pos.le)
    simp only [Board.RailA, Board.RailB, Board.N, Board.payloadA, Board.payloadB,
      Board.PayloadA, Board.PayloadB, logCard_fun, logCard_fin, ← add_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv.log_U (by positivity)
  · exact ret _ (Nat.le_add_right ..)
  · exact ret _ (Nat.le_add_left ..)

/-- The slack coordinate contains `n/m` copies per digit, and the
extra state coordinate. -/
abbrev Idle (L Aux : Type) := (B.Ia → L) × (B.Ib → L) × Aux

section Labels

variable {B} {L Aux : Type} [Fintype L] [Nonempty L] [Fintype Aux] [Nonempty Aux]

/-- The payload projection (first coordinate of `e`) at all digits
gives the two payload blocks of a message. -/
def encode (e : ZMod B.n ≃ Fin B.m × L) :
    Slots B Aux ≃ (plan B (Idle B L Aux)).Msg where
  toFun s :=
    (fun j => (e (s.1 j)).1, fun j => (e (s.2.1 j)).1,
      fun j => (e (s.1 j)).2, fun j => (e (s.2.1 j)).2, s.2.2)
  invFun o :=
    (fun j => e.symm (o.1 j, o.2.2.1 j),
      fun j => e.symm (o.2.1 j, o.2.2.2.1 j), o.2.2.2.2)
  left_inv := by intro; simp
  right_inv := by intro; simp

end Labels

open Real (exp)

/- ## Weights and the equality filter -/

section Block

variable {m U : ℕ} {I : Type} [Fintype I]

def normCost (k : I → Fin m) : ℝ := ∑ i, ((k i).val:ℝ)^2

def cross (k : I → Fin m) (x : I → Fin U) : ℝ :=
  ∑ i, 2 * ((k i).val : ℝ) * (x i).val

/-- Cost cap per position. -/
def cap (m U : ℕ) : ℝ := (m:ℝ)^2 + 2 * m * U

theorem normCost_nonneg (k : I → Fin m) : 0 ≤ normCost k := by unfold normCost; positivity

theorem costs_le (k : I → Fin m) (x : I → Fin U) :
    normCost k + cross k x ≤ Nat.card I * cap m U := by
  rw [normCost, cross, ← Finset.sum_add_distrib, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have : ((k i).val:ℝ) ≤ m := by exact_mod_cast (k i).isLt.le
  have : ((x i).val:ℝ) ≤ U := by exact_mod_cast (x i).isLt.le
  unfold cap
  gcongr

def gap (a k : I → Fin m) : ℝ :=
  ∑ i, (((a i).val : ℝ) - (k i).val)^2

theorem gap_nonneg (a k : I → Fin m) : 0 ≤ gap a k := by unfold gap; positivity

theorem gap_ge {a k : I → Fin m} (h : a ≠ k) : 1 ≤ gap a k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  unfold gap
  apply le_trans _ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rcases lt_or_gt_of_ne hi with h|h
  · have : ((a i).val:ℝ)+1 ≤ (k i).val := by exact_mod_cast (show (a i).val+1 ≤ _ from h)
    nlinarith
  · have : ((k i).val:ℝ)+1 ≤ (a i).val := by exact_mod_cast (show (k i).val+1 ≤ _ from h)
    nlinarith

theorem cost_identity {a k : I → Fin m} {x x' : I → Fin U} (h : send a x = send k x') :
    normCost a + cross k x - (normCost k + cross k x') = gap a k := by
  simp only [normCost, cross, gap, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ((x i).val:ℝ) + (a i).val = (x' i).val + (k i).val := by
    exact_mod_cast (congrArg Fin.val (congrFun h i))
  linear_combination 2 * ((k i).val:ℝ) * he

omit [Fintype I] in
theorem send_injective (a : I → Fin m) : Function.Injective (send (U := U) a) :=
  fun _ _ h => funext fun i => Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun h i)))

def center (t : ℝ) (a : I → Fin m) : ℂ := exp (-t * normCost a)

theorem norm_center (t : ℝ) (a : I → Fin m) :
    ‖center t a‖ = exp (-t * normCost a) :=
  Complex.norm_of_nonneg (Real.exp_pos _).le

end Block

/-- Uniform bound, independent also of the idle coordinate. -/
def totalCap : ℝ := (Nat.card B.Ia + (Nat.card B.Ib : ℝ)) * cap B.m B.U

section Two

variable {B} {U : Type} [Fintype U] [Nonempty U] {t : ℝ}


def normProfile (t : ℝ) (φ : (Braid.Shape.Msg (plan B U)) → B.RailA → B.RailB → ℂ) : Prop :=
  ∀ o x y, ‖φ o x y‖ = exp (-t * (cross o.1 x + cross o.2.1 y))

def endpoint (t : ℝ) (φ : (Braid.Shape.Msg (plan B U)) → B.RailA → B.RailB → ℂ)
    (o : (Braid.Shape.Msg (plan B U))) (x : B.RailA) (y : B.RailB) : ℂ :=
  (center t o.1 * center t o.2.1 * φ o x y)⁻¹

variable {φ : (plan B U).Msg → B.RailA → B.RailB → ℂ}

theorem norm_endpoint (h : normProfile t φ) (o : (Braid.Shape.Msg (plan B U))) x y :
    ‖endpoint t φ o x y‖ =
      exp (t * (normCost o.1 + cross o.1 x + (normCost o.2.1 + cross o.2.1 y))) := by
  rw [endpoint, norm_inv, norm_mul, norm_mul, norm_center, norm_center, h,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
  congr 1; ring

theorem prefactor_le (ht : 0 ≤ t) (h : normProfile t φ)
    (a : B.PayloadA) (b : B.PayloadB) (o : (Braid.Shape.Msg (plan B U))) x y :
    ‖center t a * center t b * endpoint t φ o x y‖ ≤ exp (t * totalCap B) := by
  rw [norm_mul, norm_mul, norm_center, norm_center, norm_endpoint h,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  refine (add_le_of_nonpos_left (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (normCost_nonneg a))
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (normCost_nonneg b)))).trans ?_
  rw [totalCap, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (costs_le ..) (costs_le ..)) ht

open scoped Classical in
theorem decoder (ht : 0 ≤ t) (h : normProfile t φ)
    (a : B.PayloadA) (b : B.PayloadB) (o o' : (Braid.Shape.Msg (plan B U))) x x' y y'
    (hx : send a x = send o'.1 x') (hy : send b y = send o'.2.1 y') :
    ‖center t a * center t b * endpoint t φ o' x' y' *
        (if o = o' then φ o' x y else 0) -
      (if o = o' ∧ x = x' ∧ y = y' ∧ a = o.1 ∧ b = o.2.1 then 1 else 0)‖ ≤ exp (-t) := by
  by_cases hno : o ≠ o'
  · simpa [hno] using (Real.exp_pos (-t)).le
  push Not at hno
  subst o'
  rw [if_pos rfl]
  split
  · next hall =>
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hall
      rw [endpoint, mul_right_comm, mul_inv_cancel₀, sub_self, norm_zero]
      · exact (Real.exp_pos _).le
      rw [← norm_ne_zero_iff, norm_mul, norm_mul, norm_center, norm_center, h]
      positivity
  · next hn =>
      have hgap : 1 ≤ gap a o.1 + gap b o.2.1 := by
        by_cases ha : a = o.1
        · by_cases hb : b = o.2.1
          · subst a b
            exact False.elim (hn ⟨rfl, send_injective _ hx, send_injective _ hy, rfl, rfl⟩)
          exact (gap_ge hb).trans (le_add_of_nonneg_left (gap_nonneg ..))
        exact (gap_ge ha).trans (le_add_of_nonneg_right (gap_nonneg ..))
      rw [sub_zero, norm_mul, norm_mul, norm_mul, norm_center, norm_center, norm_endpoint h, h,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      rw [← cost_identity hx, ← cost_identity hy] at hgap
      linarith only [mul_le_mul_of_nonneg_left hgap ht]

end Two

section Pair

variable {S W X Y : Type} [Fintype S] [Fintype W] {r h : ℝ}

open Matrix

private theorem repair (gL gR : Coord W S ℂ)
    {A : Matrix S S ℂ} {A₀ : Matrix W W ℂ}
    (hA : Near r h (gL.change gR A) A₀) :
    ∃ A', LowRank r (A' - A) ∧ Near 0 h A₀ (gL.change gR A') := by
  classical
  obtain ⟨Z, e, d⟩ := hA.symm.corrected
  refine ⟨gL.inv * Z * gR.mat, ?_, ?_⟩
  · have h' := (d.mul_left gL.inv).mul_right gR.mat
    rwa [Matrix.mul_sub, Matrix.sub_mul, Coord.change, ← Matrix.mul_assoc gL.inv,
      ← Matrix.mul_assoc gL.inv, gL.inv_mat, Matrix.one_mul,
      Matrix.mul_assoc A, gR.inv_mat, Matrix.mul_one] at h'
  · rw [Coord.change, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gL.mat_inv, Matrix.one_mul,
      Matrix.mul_assoc, gR.mat_inv, Matrix.mul_one]
    exact e.near

private theorem pair_read
    {ga : X → Matrix S S ℂ} {gb : Y → Matrix S S ℂ}
    {a : X → Matrix W W ℂ} {b : Y → Matrix W W ℂ}
    (hh : h ≤ 0)
    (ha : ∀ x, MatSmall 0 (a x)) (hb : ∀ y, MatSmall 0 (b y))
    (g₀ g₁ g₂ : Coord W S ℂ)
    (hga : ∀ x, Near r h (g₁.change g₀ (ga x)) (a x))
    (hgb : ∀ y, Near r h (g₂.change g₁ (gb y)) (b y)) :
    ∃ (A : X → Matrix S S ℂ) (C : Y → Matrix S S ℂ),
      (∀ x, LowRank r (A x - ga x)) ∧
      (∀ y, LowRank r (C y - gb y)) ∧
      ∀ x y, MatSmall (h + logCard W + 2)
        (g₂.mat * C y * A x * g₀.inv - b y * a x) := by
  classical
  choose A ra ea using fun x => repair _ _ (hga x)
  choose C rc ec using fun y => repair _ _ (hgb y)
  refine ⟨A, C, ra, rc, fun x y => ?_⟩
  have h' := ((ec y).mul (ea x) (hb y) (ha x)).symm
  rw [add_zero, add_zero, zero_add, max_eq_left (show h + h ≤ h by linarith),
    max_self, Coord.change, Coord.change] at h'
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ g₁.inv,
    g₁.inv_mat, Matrix.mul_one] at h'
  rw [logCard_eq_log_fintype_card]
  exact h'.small

end Pair

section Reach

variable {B} {U : Type} [Fintype U] [Nonempty U] {t : ℝ}
variable {S W : Type} [Fintype S] [Fintype W] [DecidableEq W] {r h H : ℝ}

open Matrix

private theorem retarget {p : Prop} {d d' : Decidable p} {x : ℂ} {c : ℝ}
    (h : ‖x - @ite ℂ p d 1 0‖ ≤ c) : ‖x - @ite ℂ p d' 1 0‖ ≤ c :=
  Subsingleton.elim d d' ▸ h

omit [Fintype W] in
private theorem diagonal_bound {I : Type} [Fintype I] {k : W → I → Fin B.m}
    (ht : 0 ≤ t) {amp : (I → Fin B.U) → W → ℂ}
    (ha : ∀ x w, ‖amp x w‖ = exp (-t * cross (k w) x))
    (x : I → Fin B.U) : MatSmall 0 (diagonal (amp x)) := by
  apply MatSmall.diagonal
  intro w
  rw [ha, Real.exp_le_exp]
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
  unfold cross
  positivity

private theorem reach_aux (ht : 0 ≤ t) (hh : h ≤ 0)
    (hprec : -t + 1 ≤ H)
    (herr : t * totalCap B + (h + logCard W + 2) + 1 ≤ H)
    {ga : B.RailA → Matrix S S ℂ} {gb : B.RailB → Matrix S S ℂ}
    (e : W ≃ (plan B U).Msg)
    {a : B.RailA → W → ℂ} {b : B.RailB → W → ℂ}
    (ha : ∀ x w, ‖a x w‖ = exp (-t * cross (e w).1 x))
    (hb : ∀ y w, ‖b y w‖ = exp (-t * cross (e w).2.1 y))
    (g₀ g₁ g₂ : Coord W S ℂ)
    (hga : ∀ x, Near r h (g₁.change g₀ (ga x)) (diagonal (a x)))
    (hgb : ∀ y, Near r h (g₂.change g₁ (gb y)) (diagonal (b y))) :
    (plan B U).Reach r H ga gb := by
  classical
  obtain ⟨A, C, ra, rc, err⟩ := pair_read hh (diagonal_bound ht ha)
    (diagonal_bound ht hb) _ _ _ hga hgb
  let φ (o : (plan B U).Msg) (x : B.RailA) (y : B.RailB) :=
    b y (e.symm o) * a x (e.symm o)
  have profile : normProfile t φ := by
    intro o x y
    dsimp [φ]
    rw [ norm_mul, ha, hb, Equiv.apply_symm_apply, mul_add, Real.exp_add, mul_comm]
  refine ⟨A, C, ra, rc, center t, center t, endpoint t φ,
    g₀.inv.submatrix id e.symm, g₂.mat.submatrix e.symm id, ?_⟩
  intro o o' x x' y y' k l hx hy
  have herr' := err x y (e.symm o') (e.symm o)
  have entry :
      (diagonal (b y) * diagonal (a x)) (e.symm o') (e.symm o) =
        if o = o' then φ o' x y else 0 := by
    rw [diagonal_mul_diagonal, diagonal_apply]
    split
    · rename_i he
      rw [if_pos (e.symm.injective he).symm]
    · rename_i he
      rw [if_neg (fun hc => he (congrArg _ hc.symm))]
  rw [Matrix.sub_apply, entry] at herr'
  have bound := norm_add_le_exp
    (norm_mul_le_exp (prefactor_le ht profile k l o' x' y') herr')
    (decoder ht profile k l o o' _ _ _ _ hx hy)
  rw [mul_sub, ← add_sub_assoc, sub_add_cancel] at bound
  have hfinal := bound.trans (Real.exp_le_exp.mpr (show _ ≤ H by
    rw [← max_add_add_right]
    exact max_le herr hprec))
  exact retarget hfinal

end Reach

section Final

variable {B} {L Aux S : Type} [Fintype L] [Nonempty L]
  [Fintype Aux] [Nonempty Aux] [DecidableEq Aux] [Fintype S]

open Matrix

/-- Complete decoding from the post-interpolation gauge. Here `h` is the
available log error for each gate, `t` the tropical scale, and `H` the log
error the reachability predicate asks for. -/
theorem reach (e : ZMod B.n ≃ Fin B.m × L)
    {b : ZMod B.n → ℂ} {t h r H : ℝ}
    (hb : ∀ z, ‖b z‖ = exp (-t * (2 * (e z).1.val)))
    (ht : 0 ≤ t) (hh : h ≤ 0)
    (hprec : -t + 1 ≤ H)
    (herr : t * totalCap B + (h + logCard (Slots B Aux) + 2) + 1 ≤ H)
    {ga : B.RailA → Matrix S S ℂ} {gb : B.RailB → Matrix S S ℂ}
    (g₀ g₁ g₂ : Coord (Slots B Aux) S ℂ)
    (hga : ∀ x, Near r h (g₁.change g₀ (ga x))
      (diagonal (fun i => ∏ j, b (i.1 j) ^ (x j).val)))
    (hgb : ∀ y, Near r h (g₂.change g₁ (gb y))
      (diagonal (fun i => ∏ j, b (i.2.1 j) ^ (y j).val))) :
    (plan B (Idle B L Aux)).Reach r H ga gb := by
  refine reach_aux ht hh hprec herr (encode e) ?_ ?_ _ _ _ hga hgb
  all_goals
    intro x w
    rw [norm_prod, cross, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_pow, hb, ← Real.exp_nat_mul, mul_comm, mul_assoc]
    rfl

end Final

/- ## Choosing the nodes -/

open Grid

variable {ι : Type}

/-- Existence of a (not yet quantitative) bound for the initial fixed grid. -/
theorem exists_tame [Finite ι] {a : ι → ℂ}
    (hi : Function.Injective a) (ha : ∀ z, ‖a z‖ = 1) : ∃ h, Tame h a := by
  obtain ⟨h, hh⟩ := (Set.finite_range (fun p : ι × ι => -Real.log ‖a p.1 - a p.2‖)).bddAbove
  refine ⟨max h 0, le_max_right _ _, fun z => ?_, fun z z' hne => ?_⟩
  · rw [ha]
    exact Real.one_le_exp (le_max_right _ _)
  · have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne hne))
    rw [← Real.le_log_iff_exp_le hp]
    exact neg_le.mpr ((hh (Set.mem_range_self (z, z'))).trans (le_max_left _ _))

/-- A radial perturbation still has controlled separation. -/
private theorem sep_radial {r s : ℝ} {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r * ‖x - y‖ ≤ exp 1 * ‖r * x - s * y‖ := by
  have hr' := Complex.norm_of_nonneg hr
  have hs' := Complex.norm_of_nonneg hs
  rw [← hr', ← norm_mul, mul_sub]
  rw [hr']
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s * y) _).trans ?_
  have hh := abs_norm_sub_norm_le ((r:ℂ) * x) (s * y)
  rw [norm_mul, norm_mul, hr', hs', hx, hy, mul_one, mul_one] at hh
  rw [← sub_mul, norm_mul, hy, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_comm]
  exact (add_le_add_right hh _).trans (by
    rw [← two_mul]
    gcongr
    exact (one_add_one_eq_two).symm.le.trans (Real.add_one_le_exp 1))

theorem choose_nodes {a : ι → ℂ} {h t : ℝ} {m : ℕ}
    (ha : ∀ z, ‖a z‖ = 1) (htm : Tame h a) (ht : 0 ≤ t) (k : ι → Fin m) :
    ∃ b : ι → ℂ, Tame (h + 1 + t * (2 * m)) b ∧
      ∀ z, ‖b z‖ = exp (-t * (2 * (k z).val)) := by
  let e z := -t * (2 * (k z).val)
  let b z := (exp (e z) : ℂ) * a z
  have hb z : ‖b z‖ = exp (e z) := by
    dsimp [b]
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, ha, mul_one]
  have hh := htm.nonneg
  refine ⟨b, ⟨by positivity, fun z => ?_, fun z z' hne => ?_⟩, hb⟩
  · rw [hb, Real.exp_le_exp]
    refine le_trans (b := 0) ?_ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity)
  · rw [← mul_le_mul_iff_right₀ (Real.exp_pos 1)]
    refine le_trans ?_ (sep_radial (ha z) (ha z') (Real.exp_pos (e z)).le
      (Real.exp_pos (e z')).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (htm.sep _ _ hne) (Real.exp_pos _).le)
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    dsimp [e]
    have : ((k z).val:ℝ) ≤ m := by exact_mod_cast (k z).isLt.le
    linarith only [mul_le_mul_of_nonneg_left this ht]

end OAI.NumberTheory.Transcendence.Exponential.Readout
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Readout.Final ===
section


/-
# Interpolation and the final readout step

We deform the phase gates at a single reference embedding. Low-degree
monomials still act by shifts on all but a small fraction of coefficient
vectors when we move the interpolation nodes. This costs only rank.
A single gauge works for all gates, so we can move the nodes to the
scales needed by the decoder, trading a controlled loss of precision.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open MatrixApprox Matrix

section

variable {K Z : Type*} [Field K] [Fintype Z] [DecidableEq Z] {n : ℕ} {z w : Z → K}

lemma shift_vander (hc : Fintype.card Z = n) (hz : Function.Injective z)
    (k : ℕ) (i j : Fin n) (h : k + j.val < n) :
    let V := vanderCoord hc hz
    V.symm.change V.symm (diagonal fun s => z s ^ k) i j =
      (1 : Matrix (Fin n) (Fin n) K) i ⟨k + j.val, h⟩ := by
  intro V
  rw [← V.inv_mat, Coord.change, Matrix.mul_assoc, Coord.symm_mat,
    Coord.symm_inv, Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => congrArg (_ * ·) ?_
  rw [diagonal_mul]
  exact (pow_add (z s) k j.val).symm

theorem rank_deform (hc : Fintype.card Z = n) (hz : Function.Injective z)
    (hw : Function.Injective w) (k : ℕ) :
    let G := (vanderCoord hc hw).comp (vanderCoord hc hz).symm
    LowRank k (G.change G (diagonal fun s => z s ^ k) - diagonal fun s => w s ^ k) := by
  let V := vanderCoord hc hz
  let W := vanderCoord hc hw
  have hr : LowRank k
      (V.symm.change V.symm (diagonal fun s => z s ^ k) -
        W.symm.change W.symm (diagonal fun s => w s ^ k)) := by
    refine (LowRank.of_cols (fun j => n ≤ k + j.val) ?_).mono ?_
    · intro i j h
      rw [Matrix.sub_apply, shift_vander hc hz k i j (lt_of_not_ge h),
        shift_vander hc hw k i j (lt_of_not_ge h), sub_self]
    · rw [Nat.cast_le]
      let f (j : {j : Fin n // n ≤ k + j.val}) : Fin k := ⟨n - (j.1.val + 1), by omega⟩
      have hf : Function.Injective f := by
        intro i j e
        simp [f] at e
        exact Subtype.ext (Fin.ext (by omega))
      simpa using Fintype.card_le_of_injective f hf
  have hr' := hr.change W W
  rw [Coord.change_sub, W.change_symm_change, ← Coord.comp_change] at hr'
  exact hr'

end

section

variable {I X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Family of diagonal matrices simultaneously transported up to rank. -/
def Move (r h : ℝ) (a b : I → X → ℂ) : Prop :=
  ∃ G : Coord X X ℂ, G.Small h ∧
    ∀ i, LowRank (r * Fintype.card X) (G.change G (diagonal (a i)) - diagonal (b i))

variable {r r' h h' : ℝ} {a b : I → X → ℂ} {a' b' : I → Y → ℂ}

lemma Move.refl (a : I → X → ℂ) : Move 0 0 a a := by
  refine ⟨.refl .., Coord.refl_small, fun _ => ?_⟩
  rw [Coord.refl_change, sub_self, zero_mul]
  exact LowRank.zero

lemma Move.mono (H : Move r h a b) (hr : r ≤ r') (hh : h ≤ h') :
    Move r' h' a b := by
  obtain ⟨G, hg, he⟩ := H
  exact ⟨G, hg.mono hh, fun i => (he i).mono (by gcongr)⟩

lemma Move.prod (H : Move r h a b) (H' : Move r' h' a' b') :
    Move (r + r') (h + h')
      (fun i (p : X × Y) => a i p.1 * a' i p.2)
      (fun i p => b i p.1 * b' i p.2) := by
  obtain ⟨G, hg, he⟩ := H
  obtain ⟨G', hg', he'⟩ := H'
  refine ⟨G.kronecker G', hg.kronecker hg', fun i => ?_⟩
  rw [← diagonal_kronecker_diagonal, ← diagonal_kronecker_diagonal, Coord.kronecker_change]
  refine ((he i).kronecker_sub_kronecker (he' i)).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul]
  exact le_of_eq (by ring)

lemma Move.pi {J : Type*} [Fintype J] [DecidableEq J] {u v : J → I → X → ℂ}
    (H : ∀ j, Move r h (u j) (v j)) :
    Move (Nat.card J * r) (Nat.card J * h)
      (fun i (p : J → X) => ∏ j, u j i (p j)) (fun i p => ∏ j, v j i (p j)) := by
  choose G hg he using H
  refine ⟨Coord.piKronecker G, ?_, fun i => ?_⟩
  · simpa [Nat.card_eq_fintype_card] using Coord.piKronecker_small hg
  · beta_reduce
    rw [← show piKVec (fun j => u j i) = fun p => ∏ j, u j i (p j) from rfl,
      ← show piKVec (fun j => v j i) = fun p => ∏ j, v j i (p j) from rfl,
      ← piKronecker_diagonal, ← piKronecker_diagonal, Coord.piKronecker_change]
    simpa [Nat.card_eq_fintype_card] using piKronecker_lowRank_rel (fun j => he j i)

def cost (n : ℕ) (h h' : ℝ) : ℝ :=
  n * (2 * h' + 1) + n * (2 * h + 1) + Real.log n

lemma Move.power [Nonempty X] {z w : X → ℂ} {n U : ℕ}
    (hc : Fintype.card X = n) (hz : Tame h z) (hw : Tame h' w) (k : I → Fin U) :
    Move ((U : ℝ) / n) (cost n h h')
      (fun i s => z s ^ (k i).val) (fun i s => w s ^ (k i).val) := by
  refine ⟨_, ?_, fun i => (rank_deform hc hz.injective hw.injective (k i).val).mono ?_⟩
  · simpa [cost] using (hw.small_coord hc).comp (hz.small_coord hc).symm
  · rw [← hc, div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast (k i).isLt.le

end
end OAI.NumberTheory.Transcendence.Grid

namespace OAI.NumberTheory.Transcendence.Exponential.Readout

open Probe Grid MatrixApprox Matrix

section

variable (B : Board) {Aux : Type}

private def phases (a : ZMod B.n → ℂ) (i : B.RailA × B.RailB) (s : Slots B Aux) : ℂ :=
  (∏ j, a (s.1 j) ^ (i.1 j).val) * ∏ j, a (s.2.1 j) ^ (i.2 j).val

private def price (h h' : ℝ) : ℝ :=
  (Nat.card B.Ia + (Nat.card B.Ib : ℝ)) * cost B.n h h'

private theorem phases_move [Fintype Aux] [DecidableEq Aux] (hv : B.Valid)
    {a b : ZMod B.n → ℂ} {h h' : ℝ} (ha : Tame h a) (hb : Tame h' b) :
    Move ((B.s : ℝ) ^ (-3000000 : ℤ)) (price B h h')
      (phases (Aux := Aux) B a) (phases B b) := by
  have m := (Move.pi fun j => Move.power (ZMod.card _) ha hb
          (fun i : B.RailA × B.RailB => i.1 j)).prod
      ((Move.pi fun j => Move.power (ZMod.card _) ha hb
          (fun i : B.RailA × B.RailB => i.2 j)).prod
        (Move.refl fun _ (_ : Aux) => 1))
  simp only [mul_one, add_zero, ← add_mul] at m
  exact m.mono (by rw [← mul_div_assoc]; exact hv.U_tiny) le_rfl

private theorem phases_a (a : ZMod B.n → ℂ) (x : B.RailA) :
    phases (Aux := Aux) B a (x, 0) = fun i => ∏ j, a (i.1 j) ^ (x j).val := by
  funext i
  simp [phases]

private theorem phases_b (a : ZMod B.n → ℂ) (y : B.RailB) :
    phases (Aux := Aux) B a (0, y) = fun i => ∏ j, a (i.2.1 j) ^ (y j).val := by
  funext i
  simp [phases]

private theorem rank_room {s : ℝ} (hs : 2 ≤ s) {c : ℝ} (hc : 0 ≤ c) :
    s ^ (-2000000 : ℤ) * c + s ^ (-3000000 : ℤ) * c ≤ s ^ (-1000000 : ℤ) * c := by
  have hs1 : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 2).trans hs
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  calc
    _ ≤ s ^ (-2000000 : ℤ) + s ^ (-2000000 : ℤ) :=
      add_le_add le_rfl (zpow_le_zpow_right₀ hs1 (by decide))
    _ ≤ s ^ (-1999999 : ℤ) := by
      rw [← mul_two, show (-1999999 : ℤ) = -2000000 + 1 by decide, zpow_add_one₀ hs0.ne']
      exact mul_le_mul_of_nonneg_left hs (zpow_nonneg hs0.le _)
    _ ≤ _ := zpow_le_zpow_right₀ hs1 (by decide)

open Filter

private def T (D : ℝ) : ℝ := D ^ (0.1 : ℝ) + 1
private def fee (h D : ℝ) : ℝ := price B h (h + 1 + T D * (2 * B.m))

private def error (h D : ℝ) : ℝ :=
  2 * fee B h D - D ^ (0.9 : ℝ) + 2 * T D

private theorem absorb (K c : ℝ) :
    ∀ᶠ D : ℝ in atTop, K * T D + c ≤ D ^ (0.9 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.8)).eventually
      (eventually_ge_atTop (K + |K + c|))] with D hD h
  have h1 : 1 ≤ D ^ (0.1 : ℝ) := Real.one_le_rpow hD (by norm_num)
  unfold T
  rw [show (0.9:ℝ) = 0.8 + 0.1 by norm_num, Real.rpow_add (zero_lt_one.trans_le hD)]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (zero_le_one.trans h1))
  linarith [(le_abs_self (K+c)).trans (le_mul_of_one_le_right (abs_nonneg _) h1)]

private theorem room (h : ℝ) :
    ∀ᶠ D : ℝ in atTop,
      0 ≤ T D ∧ D ^ (0.0001 : ℝ) ≤ T D ∧ error B h D ≤ 0 ∧
      T D * totalCap B + (error B h D + T D + 2) + 1 ≤ -(D ^ (0.1 : ℝ)) := by
  let K : ℝ := (Nat.card B.Ia + (Nat.card B.Ib : ℝ)) * B.n * 4 * B.m
  let c := price B h (h + 1)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    absorb (totalCap B + 2 * K + 4) (2 * c + 2)] with D hD hb
  have he : fee B h D = K * T D + c := by
    unfold fee K c price cost
    ring
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hd : 0 ≤ D ^ (0.1 : ℝ) := by positivity
  have ht : 0 ≤ T D := by unfold T; positivity
  refine ⟨ht, (Real.rpow_le_rpow_of_exponent_le hD ?_).trans
    (le_add_of_nonneg_right zero_le_one), ?_⟩
  · norm_num
  · have hn : 0 ≤ T D * totalCap B := by unfold totalCap cap; positivity
    unfold error
    rw [he]
    unfold T at *
    constructor <;> linarith


private theorem retarget_final
    {S W : Type} [Fintype S] [Fintype W] {D h : ℝ}
    (hv : B.Valid) (hsize : logCard W ≤ T D)
    {G : Coord W W ℂ} (hg : G.Small (fee B h D))
    {M : Matrix S S ℂ} {g g' : Coord W S ℂ} {A A' : Matrix W W ℂ}
    (hp : Near ((B.s : ℝ) ^ (-2000000 : ℤ) * Nat.card S) (-(D ^ (0.9 : ℝ))) (g.change g' M) A)
    (hm : LowRank ((B.s : ℝ) ^ (-3000000 : ℤ) * Fintype.card W) (G.change G A - A')) :
    Near ((B.s : ℝ) ^ (-1000000 : ℤ) * Nat.card S) (error B h D)
      ((G.comp g).change (G.comp g') M) A' := by
  rw [Coord.comp_change]
  refine ((hp.change hg hg).trans_lowRank hm).mono ?_ ?_
  · rw [g.card, Nat.card_eq_fintype_card]
    exact rank_room (by exact_mod_cast hv.s_low) (Nat.cast_nonneg _)
  · rw [logCard, Nat.card_eq_fintype_card] at hsize
    unfold error
    linarith only [hsize]

end

open Filter

theorem assemblyStepReadout (hnb : Braid.NoBraid) : NoApprox := by
  filter_upwards [hnb] with s hs
  intro B eq hv a hi ha
  subst s
  obtain ⟨h, htame⟩ := exists_tame hi ha
  obtain ⟨ℓ, hℓ⟩ := hv.m_dvd
  have : NeZero ℓ := ⟨fun h0 => NeZero.ne B.n (by simpa [h0] using hℓ)⟩
  let e : ZMod B.n ≃ Fin B.m × Fin ℓ := Fintype.equivOfCardEq (by
    simpa [ZMod.card] using hℓ)
  filter_upwards [hs, room B h] with D hn ⟨ht, hd, he, hp⟩
  intro S _ _ hsize A C hA hC href
  obtain ⟨Aux, _, _, g₀, g₁, g₂, px, py⟩ := href
  have hc : Nat.card (Slots B Aux) = Nat.card S := by
    simpa [Nat.card_eq_fintype_card] using g₀.card
  have : Nonempty Aux := by
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp ((g₀.card).symm ▸ (Fintype.card_pos (α := S)) :
      0 < Fintype.card (Slots B Aux))
    exact ⟨u.2.2⟩
  refine hn B.n _ (plan_valid B hv (Idle B (Fin ℓ) Aux)) S
    (hc.symm.trans (Nat.card_congr (encode e))) hsize A C hA hC ?_
  obtain ⟨b, hb, hb'⟩ := choose_nodes ha htame ht (fun z => (e z).1)
  obtain ⟨G, hg, hm⟩ := phases_move B (Aux := Aux) hv htame hb
  have hw : logCard (Slots B Aux) ≤ T D := by
    rw [logCard, hc]
    exact hsize.trans hd
  refine reach e hb' ht he (by unfold T; linarith only) (le_trans (by gcongr) hp)
    (G.comp g₀) (G.comp g₁) (G.comp g₂) (fun x => ?_) (fun y => ?_)
  · apply retarget_final B hv hw hg (px x)
    simpa only [phases_a] using hm (x, 0)
  · apply retarget_final B hv hw hg (py y)
    simpa only [phases_b] using hm (0, y)

end OAI.NumberTheory.Transcendence.Exponential.Readout
end
end
end
-- === OAI.NumberTheory.Transcendence.MatrixApprox.Taylor ===
section


/-
# Low rank movement of an analytic matrix

For a matrix analytic on a large disc with a rank `r` factorization of
its derivative (even given just on the germ), a Taylor truncation at order
`N` approximates its movement from 0 to 1 by a rank at most `r * N` matrix.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix PowerSeries Metric Filter
open scoped Topology
open Real (exp log)

variable {R a : ℝ}

theorem taylor_error_one (hR : 2 ≤ R) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball 0 R)) (hb : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ exp a) (N : ℕ) :
    ‖f 1 - f 0 - ∑ k : Fin N, coeff (k.val + 1) (taylorSeries 0 f)‖ ≤
      exp (a - N * log R) := by
  have hR0 : 0 < R := by linarith
  have h : (1 : ℂ) ∈ ball 0 R := by simp; linarith
  have hs := hasSum_taylorSeries hf.differentiableOn h
  simp only [sub_zero, one_pow, mul_one] at hs
  have ht := (hasSum_nat_add_iff' (N + 1)).mpr hs
  rw [Finset.sum_range_succ', coeff_zero_eq_constantCoeff, constantCoeff_taylorSeries,
      ← Fin.sum_univ_eq_sum_range, add_comm _ (f 0), ← sub_sub] at ht
  have hg : HasSum (fun n => exp a / R^N / 2 * (1 / 2)^n) (exp (a - N * log R)) := by
    convert! (hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left
      (exp a / R^N / 2) using 1
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hR0]
    ring
  refine ht.norm_le_of_bounded hg fun n =>
    (norm_coeff_taylorSeries_le hR0 hf hb _).trans ?_
  rw [pow_add, pow_succ, mul_comm (R^n), ← div_div, ← div_div, one_div, inv_pow,
      ← div_eq_mul_inv]
  gcongr

variable {m n q : Type*} [Fintype n] [Fintype q]

theorem lowRank_taylor {K : Type*} [Field K] [CharZero K]
    {F : Matrix m n K⟦X⟧}
    (G : Matrix m q K⟦X⟧) (H : Matrix q n K⟦X⟧)
    (h : ∀ i j, PowerSeries.derivative K (F i j) = (G * H) i j) (N : ℕ) :
    LowRank (Fintype.card q * (N : ℝ))
      (Matrix.of (fun i j => ∑ k : Fin N, coeff (k.val + 1) (F i j))) := by
  let A : Matrix m (q × Fin N) K := Matrix.of fun i l =>
    ∑ k : Fin N, coeff k.val (G i l.1 * X ^ l.2.val) / (k.val + 1 : K)
  let B : Matrix (q × Fin N) n K := Matrix.of fun l j => coeff l.2.val (H l.1 j)
  suffices A * B = Matrix.of (fun i j => ∑ k : Fin N, coeff (k.val + 1) (F i j)) by
    rw [← this]
    simpa using LowRank.mul A B
  ext i j
  simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rewrite [div_eq_iff (by exact_mod_cast Nat.succ_ne_zero k.val), ← coeff_derivative, h,
      Matrix.mul_apply, map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (coeff_mul_jet N k (G i a) (H a j)).symm

theorem near_of_deriv {F : ℂ → Matrix m n ℂ}
    (hR : 2 ≤ R) (hf : ∀ i j, DiffContOnCl ℂ (fun z => F z i j) (ball 0 R))
    (hb : ∀ z ∈ sphere 0 R, MatSmall a (F z))
    {G : ℂ → Matrix m q ℂ} {H : ℂ → Matrix q n ℂ}
    (hG : ∀ i j, AnalyticAt ℂ (fun z => G z i j) 0)
    (hH : ∀ i j, AnalyticAt ℂ (fun z => H z i j) 0)
    (hd : ∀ i j, deriv (fun z => F z i j) =ᶠ[𝓝 0] fun z => (G z * H z) i j) (N : ℕ) :
    Near (Fintype.card q * (N : ℝ)) (a - N * log R) (F 1) (F 0) := by
  refine ⟨_, lowRank_taylor
    (F := Matrix.of fun i j => taylorSeries 0 (fun z => F z i j))
    (Matrix.of fun i j => taylorSeries 0 (fun z => G z i j))
    (Matrix.of fun i j => taylorSeries 0 (fun z => H z i j)) ?_ N,
    fun i j => taylor_error_one hR (hf i j) (fun z hz => hb z hz i j) N⟩
  intro i j
  rw [Matrix.of_apply, ← taylorSeries_deriv, taylorSeries_congr (hd i j)]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [taylorSeries_fun_sum (f := fun k z => G z i k * H z k j)
    (fun k _ => (hG i k).mul (hH k j))]
  exact Finset.sum_congr rfl fun k _ => taylorSeries_fun_mul (hG i k) (hH k j)

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel ===
section


/-
# Arithmetic changes of island

Exponential-jet instruction following paper 4 §18. Our isles will be consecutive
within a slot, with slots spaced very far apart; we arrange that even at infinity
the *pure* kernel is exponentially close to the identity. No mod-2 argument needed.

After twisting the instruction by actual exponentials, its difference from the pure
kernel comes from integrating a rank-one path. Taylor truncation thus gives very high
precision up to small rank.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel

open Matrix MatrixApprox
open Real (exp log)

/- ### Pascal normalization -/

def pascal (P : ℕ) : Matrix (Fin P) (Fin P) ℤ :=
  Matrix.of fun i j => (P + i.val + j.val).choose j.val

def tailTr (P : ℕ) (a : ℤ) : Matrix (Fin P) (Fin P) ℤ :=
  (translateMat (P + P) (P + P) a).submatrix (Fin.natAdd P) (Fin.natAdd P)

def pascalInv (P : ℕ) : Matrix (Fin P) (Fin P) ℤ :=
  tailTr P (-1) * (translateMat P P (-1))ᵀ

theorem tail_mul (P : ℕ) : tailTr P (-1) * tailTr P 1 = 1 := by
  have hh : translateMat (P + P) (P + P) (-1 : ℤ) * translateMat _ (P + P) 1 = 1 := by
    rw [translateMat_mul le_rfl, neg_add_cancel, translateMat_zero]
  ext i j
  have h := congrFun (congrFun hh (Fin.natAdd P i)) (Fin.natAdd P j)
  rw [Matrix.mul_apply, Fin.sum_univ_add, Finset.sum_eq_zero, zero_add] at h
  · simpa [Matrix.mul_apply, tailTr, Matrix.one_apply, Fin.ext_iff] using h
  · intro k _
    rw [translateMat_apply, Nat.choose_eq_zero_of_lt]
    · simp
    · simp; omega

theorem pascal_factor (P : ℕ) :
    pascal P = (translateMat P P 1)ᵀ * tailTr P 1 := by
  ext i j
  simp only [pascal, of_apply, Matrix.mul_apply, transpose_apply, tailTr, submatrix_apply,
    translateMat_apply, one_pow, mul_one, Fin.val_natAdd]
  norm_cast
  rw [add_comm P, add_assoc, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun k => i.val.choose k * (P + j.val).choose (P + k))]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono j.isLt) ?_ ?_
  · intro k hk
    have : j.val < k := by simpa [Nat.succ_le_iff] using (Finset.mem_sdiff.mp hk).2
    rw [Nat.choose_eq_zero_of_lt (by omega : P + j.val<P + k), mul_zero]
  · intro k hk
    have := Finset.mem_range.mp hk
    rw [← Nat.choose_symm (by omega : P + k ≤ P + j.val), Nat.add_sub_add_left]

theorem pascalInv_mul (P : ℕ) : pascalInv P * pascal P = 1 := by
  rw [pascal_factor, pascalInv, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (tailTr P 1),
      ← transpose_mul, translateMat_mul le_rfl, add_neg_cancel, translateMat_zero,
      transpose_one, Matrix.one_mul, tail_mul]

theorem choose_le_exp (n k : ℕ) : (n.choose k : ℝ) ≤ exp n := by
  calc
    _ ≤ (2 : ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n k
    _ ≤ exp 1 ^ n := by
      gcongr
      exact (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp _)
    _ = exp n := by rw [← Real.exp_nat_mul, mul_one]

theorem pascalInv_small (P : ℕ) :
    MatSmall (4 * P) ((pascalInv P).map (Int.castRingHom ℂ)) := by
  have h (n : ℕ) : MatSmall n ((translateMat n n (-1)).map (Int.castRingHom ℂ)) := by
    intro i j
    simp [translateMat_apply, norm_pow]
    exact (choose_le_exp ..).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr j.isLt.le))
  have hp : MatSmall ((P + P : ℕ) : ℝ) ((tailTr P (-1)).map (Int.castRingHom ℂ)) :=
    (h (P + P)).submatrix (Fin.natAdd P) (Fin.natAdd P)
  rw [pascalInv, Matrix.map_mul, transpose_map]
  refine (hp.mul (h P).transpose).mono ?_
  rw [Fintype.card_fin, Nat.cast_add]
  linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) P)]

/- ### Exponential Cauchy kernel entries -/

variable {F : Type*} [Field F]

def trunc (n : ℕ) (z : F) : F :=
  ∑ k ∈ Finset.range (n + 1), z ^ k / k.factorial

/-- Signed row variant of the kernel in the paper with island shift one.
`i` will be the output jet index shifted up, `j` the input jet index.
`d` is the difference of positions, `w` the frequency. -/
def entry (i j : ℕ) (d : ℤ) (w : F) : F :=
  (i + j).choose j * (d : F)⁻¹ ^ (i + j + 1) * trunc (i + j) (-d * w)

theorem trunc_zero (n : ℕ) : trunc n (0 : F) = 1 := by
  simp [trunc, Finset.sum_range_succ']

theorem trunc_succ (n : ℕ) (z : F) :
    trunc (n + 1) z = trunc n z + z^(n + 1) / (n + 1).factorial :=
  Finset.sum_range_succ _ _

theorem norm_trunc (n : ℕ) (z : ℂ) : ‖trunc n z‖ ≤ exp ‖z‖ := by
  apply (norm_sum_le _ _).trans
  simp only [norm_div, norm_pow, Complex.norm_natCast]
  exact Real.sum_le_exp_of_nonneg (norm_nonneg _) _

private theorem trunc_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (trunc n) (trunc n z - z^n / n.factorial) z := by
  induction n with
  | zero => unfold trunc; simpa using hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    rw [trunc_succ, add_sub_cancel_right]
    rw [show trunc (n + 1) = (fun x : ℂ => trunc n x + x^(n + 1) / (n + 1).factorial)
          from funext (trunc_succ n)]
    convert! ih.add ((hasDerivAt_pow (n + 1) z).div_const ((n + 1).factorial : ℂ)) using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    field_simp
    ring

private theorem entry_deriv (i j : ℕ) {d : ℤ} (hd : d ≠ 0) (z : ℂ) :
    HasDerivAt (fun w => Complex.exp (d * w) * entry i j d w)
      (Complex.exp (d * z) * ((-z)^i / i.factorial) * ((-z)^j / j.factorial)) z := by
  unfold entry
  have h (b : ℂ) : HasDerivAt (fun w => b * w) b z := by
    simpa using (hasDerivAt_id' z).const_mul b
  convert! (h d).cexp.mul (((trunc_deriv (i + j) _).comp z (h (-d))).const_mul
    ((i + j).choose j * (d : ℂ)⁻¹ ^ (i + j + 1))) using 1
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [Function.comp_apply, ← Nat.choose_symm_add, Nat.cast_add_choose]
  rw [inv_pow, pow_succ]
  field_simp [Nat.factorial_ne_zero]
  ring

theorem norm_entry (i j : ℕ) {d : ℤ} {a : ℝ} (hd : exp a ≤ |(d : ℝ)|) (w : ℂ) :
    ‖entry i j d w‖ ≤
      exp (i + j + (i + j + 1) * (-a) + ‖(d:ℂ) * w‖) := by
  apply norm_mul_le_exp
  · apply norm_mul_le_exp
    · rw [Complex.norm_natCast, ← Nat.cast_add i j]
      exact choose_le_exp ..
    · rw [norm_pow, norm_inv, Complex.norm_intCast, ← Nat.cast_add i j,
          ← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_neg]
      gcongr
  · exact (norm_trunc ..).trans_eq (by rw [neg_mul, norm_neg])

/- ### Slot matrices -/

variable {K : Type*} (u : K → ℕ)

/-- Target position minus source position. -/
def shift (k l : K) : ℤ := u k + 1 - (u l : ℤ)

theorem shift_self (k : K) : shift u k k = 1 := by unfold shift; ring

def Far : Prop := ∀ k l, k ≠ l → exp 20 ≤ |(shift u k l : ℝ)|

variable {u} in
theorem Far.abs (h : Far u) (k l : K) : exp 0 ≤ |(shift u k l : ℝ)| := by
  by_cases hk : k = l
  · simp [hk, shift_self]
  exact (Real.exp_le_exp.mpr (by norm_num : (0:ℝ) ≤ 20)).trans (h k l hk)

variable {u} in
theorem Far.ne (h : Far u) (k l : K) : shift u k l ≠ 0 := by
  intro he
  have := h.abs k l
  norm_num [he] at this

variable (P : ℕ)

abbrev Jet (K : Type*) (P : ℕ) := Fin P × K

/-- Unnormalized kernel. -/
def base (w : F) : Matrix (Jet K P) (Jet K P) F :=
  Matrix.of fun i j => entry (P + i.1.val) j.1.val (shift u i.2 j.2) w

/-- Arithmetic change-of-island instruction on the jet/slot registers. -/
def raw (w : F) : Matrix (Jet K P) (Jet K P) F :=
  Matrix.of fun i j => ∑ t, (pascalInv P i.1 t : F) * base u P w (t, i.2) j

/-- Effect of transition in flat coordinates. -/
def twist (w : ℂ) (A : Matrix (Jet K P) (Jet K P) ℂ) :
    Matrix (Jet K P) (Jet K P) ℂ :=
  Matrix.of fun i j => Complex.exp (shift u i.2 j.2 * w) * A i j

theorem twist_zero (A : Matrix (Jet K P) (Jet K P) ℂ) : twist u P 0 A = A := by
  ext; simp [twist]

theorem raw_map {L : Type*} [Field L] (σ : F →+* L) (w : F) :
    (raw u P w).map σ = raw u P (σ w) := by
  ext; simp [raw, base, entry, trunc]

section

variable [Fintype K] [DecidableEq K]

variable (K F) in
def normMat : Matrix (Jet K P) (Jet K P) F :=
  Matrix.blockDiagonal fun _ => (pascalInv P).map (Int.castRingHom F)

omit [Fintype K] in
theorem normMat_small : MatSmall (4 * P) (normMat ℂ K P) := by
  intro i j
  rw [normMat, Matrix.blockDiagonal_apply]
  split
  · exact pascalInv_small P _ _
  · simpa using (Real.exp_pos (4 * P)).le

theorem twist_raw (w : ℂ) :
    twist u P w (raw u P w) = normMat ℂ K P * twist u P w (base u P w) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Fintype.sum_eq_single i.2]
  · simp only [normMat, blockDiagonal_apply, twist, of_apply, raw, ↓reduceIte,
      Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · intro l hl
    simp [normMat, blockDiagonal_apply, Ne.symm hl]

end

/-- The pure transition (`w=0`) acts by identity on matching slots. -/
theorem raw_match (k : K) (i j : Fin P) :
    raw u P (0 : F) (i, k) (j, k) = if i = j then 1 else 0 := by
  have h := congrArg (fun M => (M i j : ℤ)) (pascalInv_mul P)
  apply_fun (Int.cast : ℤ → F) at h
  simpa [raw, base, shift_self, entry, trunc_zero, pascal, Matrix.one_apply,
    Matrix.mul_apply, apply_ite Int.cast] using h

theorem norm_base {a : ℝ} (ha : 0 ≤ a) (w : ℂ) (i j : Jet K P)
    (hd : exp a ≤ |(shift u i.2 j.2 : ℝ)|) :
    ‖base u P w i j‖ ≤ exp ((3 - a) * P + ‖shift u i.2 j.2 * w‖) := by
  apply (norm_entry (P + i.1.val) j.1.val hd w).trans
  apply Real.exp_le_exp.mpr
  push_cast
  have hi : (i.1.val : ℝ) ≤ P := Nat.cast_le.mpr i.1.isLt.le
  have hj : (j.1.val : ℝ) ≤ P := Nat.cast_le.mpr j.1.isLt.le
  nlinarith [Nat.cast_nonneg (α := ℝ) i.1.val, Nat.cast_nonneg (α := ℝ) j.1.val]

theorem norm_raw {a : ℝ} (ha : 0 ≤ a) (w : ℂ) (i j : Jet K P)
    (hd : exp a ≤ |(shift u i.2 j.2 : ℝ)|) :
    ‖raw u P w i j‖ ≤ exp ((8 - a) * P + ‖shift u i.2 j.2 * w‖) := by
  apply (norm_sum_le_exp (fun t => norm_mul_le_exp
    (b := (3 - a) * P + ‖shift u i.2 j.2 * w‖) (pascalInv_small P i.1 t)
    (norm_base u P ha w (t, i.2) j hd))).trans
  rw [Fintype.card_fin]
  apply Real.exp_le_exp.mpr
  linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) P)]

variable {u} in
theorem pure_small [DecidableEq K] (h : Far u) :
    MatSmall (-(P : ℝ)) (raw u P (0 : ℂ) - 1) := by
  rintro ⟨i, k⟩ ⟨j, l⟩
  rw [Matrix.sub_apply, Matrix.one_apply]
  by_cases hk : k = l
  · subst l
    simpa [raw_match] using (Real.exp_pos (-(P : ℝ))).le
  · rw [if_neg (by simp [hk]), sub_zero]
    apply (norm_raw u P (by norm_num : (0 : ℝ) ≤ 20) 0 (i, k) (j, l) (h k l hk)).trans
    rw [mul_zero, norm_zero, add_zero]
    exact Real.exp_le_exp.mpr (by linarith)

/- ### The low rank approximation -/

private def path (w z : ℂ) : Matrix (Jet K P) (Jet K P) ℂ :=
  twist u P (w * z) (base u P (w * z))

variable {u} in
private theorem path_deriv (h : Far u) (w : ℂ) (i j : Jet K P) (z : ℂ) :
    HasDerivAt (fun z => path u P w z i j)
      (Complex.exp (shift u i.2 j.2 * (w * z)) *
       ((-(w * z))^(P + i.1.val) / (P + i.1.val).factorial) *
       ((-(w * z))^j.1.val / j.1.val.factorial) * w) z :=
  (entry_deriv _ _ (h.ne _ _) (w * z)).comp z
    (show HasDerivAt (fun z => w * z) w z by simpa using (hasDerivAt_id' z).const_mul w)

variable {P u} [Fintype K]

private theorem near_path (h : Far u) (hp : 2 ≤ P) {w : ℂ} {c : ℝ}
    (hc : ∀ k l, ‖shift u k l * w‖ ≤ c) (N : ℕ) :
    Near N ((3 + 2 * c) * P - N * log P) (path u P w 1) (path u P w 0) := by
  let G (z : ℂ) : Matrix (Jet K P) Unit ℂ := Matrix.of fun i _ =>
    Complex.exp ((u i.2 + 1 : ℂ) * (w * z)) *
      ((-(w * z))^(P + i.1.val) / (P + i.1.val).factorial)
  let H (z : ℂ) : Matrix Unit (Jet K P) ℂ := Matrix.of fun _ j =>
    Complex.exp (-(u j.2 : ℂ) * (w * z)) *
      ((-(w * z))^j.1.val / j.1.val.factorial) * w
  nth_rw 1 [show (N : ℝ) = (Fintype.card Unit : ℝ) * N from by simp] -- only rank
  refine near_of_deriv (G := G) (H := H) (by exact_mod_cast hp) ?_ ?_ ?_ ?_ ?_ N
  · intro i j
    exact Differentiable.diffContOnCl (fun z => (path_deriv P h w i j z).differentiableAt)
  · intro z hz i j
    have hz' : ‖z‖ = P := by simpa using hz
    apply (norm_mul_le_exp (Complex.norm_exp_le_exp_norm _)
      (norm_base u P le_rfl (w * z) i j (h.abs ..))).trans
    rw [← mul_assoc, norm_mul, hz']
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (hc i.2 j.2) (Nat.cast_nonneg (α := ℝ) P)]
  · intro i j; dsimp [G]; fun_prop
  · intro i j; dsimp [H]; fun_prop
  · intro i j
    apply Filter.Eventually.of_forall
    intro z
    beta_reduce
    rw [(path_deriv P h w i j z).deriv, Matrix.mul_apply, Fintype.sum_unique]
    simp only [G, H, of_apply, shift]
    push_cast
    rw [sub_eq_add_neg, add_mul (_+1), Complex.exp_add]
    ring

/-- For fixed frequency and slot positions, the instruction has exponentially
bounded entries; after twisting it agrees with the pure kernel to precision
`N log P - O(P)`, up to rank `N`. -/
theorem analytic_bounds (h : Far u) (w : ℂ) :
    ∃ C : ℝ, ∀ P : ℕ, 2 ≤ P →
      MatSmall (C * P) (raw u P w) ∧ ∀ N : ℕ,
      Near N (C * P - N * log P) (twist u P w (raw u P w)) (raw u P 0) := by
  classical
  obtain ⟨c, hc⟩ := (Set.finite_range
    (fun x : K × K => ‖shift u x.1 x.2 * w‖)).bddAbove
  have hc' k l : ‖shift u k l * w‖ ≤ |c| :=
    (hc (Set.mem_range_self (k, l))).trans (le_abs_self _)
  refine ⟨8 + 2*|c| + Fintype.card K, fun P hp => ?_⟩
  constructor
  · intro i j
    apply (norm_raw u P le_rfl w i j (h.abs ..)).trans
    apply Real.exp_le_exp.mpr
    have : (2:ℝ) ≤ P := by exact_mod_cast hp
    nlinarith [hc' i.2 j.2, abs_nonneg c, Nat.cast_nonneg (α := ℝ) (Fintype.card K)]
  · intro N
    have hn := near_path h hp hc' N
    rw [path, path, mul_zero, mul_one] at hn
    rw [← twist_zero u P (raw u P 0), twist_raw, twist_raw]
    refine (hn.mul_left (normMat_small P)).mono le_rfl ?_
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith [Real.log_le_self (show 0 ≤ (P:ℝ) * Fintype.card K by positivity)]

end OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Instructions.KernelHeight ===
section


/-
# Height of the exponential kernel

The factorial denominator costs about `3 P log P`. All other costs are linear
in `P`, with constants allowed to depend on the fixed geometry and frequencies.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith Emb
open Real (exp log)

variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

/-- A common height budget for inverse factorials. -/
theorem Arith.Emb.Budget.exists_factorial (D : ℕ) :
    ∃ f : Emb F → ℝ, Budget f (D * log D) ∧
      ∀ v : Emb F, ∀ k ≤ D, v.abv (k.factorial : F)⁻¹ ≤ exp (f v) := by
  have ha : 0 ≤ D * log D := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  have hb (v : Emb F) (n : ℕ) (hn : n ≤ D.factorial) :
      v.abv n ≤ exp (v.arch (D * log D)) := by
    rw [← Int.cast_natCast]
    apply v.abv_intCast_le
    rw [Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast hn.trans (Nat.factorial_le_pow D))
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) D) (Real.le_exp_log _) _)
  refine ⟨_, (Budget.arch ha).sub_log (fun v => hb v D.factorial le_rfl), ?_⟩
  intro v k hk
  obtain ⟨n,hn⟩ := Nat.factorial_dvd_factorial hk
  have hle : n ≤ D.factorial := Nat.le_of_dvd D.factorial_pos (by rw [hn]; simp)
  have hd : (D.factorial : F) ≠ 0 := by exact_mod_cast D.factorial_ne_zero
  rw [show (k.factorial : F)⁻¹ = n / (D.factorial : F) by
    field_simp [Nat.factorial_ne_zero]
    rw [hn,Nat.cast_mul]]
  exact v.abv_div_le (hb v n hle) _

namespace Exponential.Instructions.Kernel

open MatrixApprox

variable {K W : Type*} [Finite K] [Finite W]

theorem height_bound (u : K → ℕ) (w : W → F) :
    ∃ C : ℝ, ∀ P : ℕ, 2 ≤ P →
      MatHeight (C * P + 3 * P * log P) (fun x => raw u P (w x)) := by
  let z (x : K × K) := (shift u x.1 x.2 : F)⁻¹
  let y (x : W × K × K) := -(shift u x.2.1 x.2.2 : F) * w x.1
  refine ⟨11 + 3 * (affineHeight z + affineHeight y + log 3), fun P hP => ?_⟩
  let D := 3 * P
  obtain ⟨f, hf, hfac⟩ := Budget.exists_factorial (F := F) D
  have hb := (Budget.logsAff (Set.finite_range z)).const_mul (Nat.cast_nonneg D)
  have ht := (Budget.logsAff (Set.finite_range y)).const_mul (Nat.cast_nonneg D)
  have hd := Budget.arch (K := F) (Nat.cast_nonneg D)
  have hg := (hd.add hb).add (hd.add (ht.add hf))
  refine ⟨_, ((Budget.arch (Nat.cast_nonneg P)).add
    ((Budget.arch (by positivity : 0 ≤ 4*(P : ℝ))).add hg)).mono ?_, ?_⟩
  · have : 0 < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    rw [show (D : ℝ) = 3*P from by simp [D], Real.log_mul (by norm_num) this.ne']
    exact le_of_eq (by ring)
  have he (r : ℝ) : r ≤ exp r := by linarith [Real.add_one_le_exp r]
  intro v x i j
  simp only [raw, base, entry, trunc, Matrix.of_apply]
  apply v.abv_sum_le_of_card
  · rw [Finset.card_univ,Fintype.card_fin]
    exact he _
  intro t _
  apply v.abv_mul_le
  · apply v.abv_intCast_le
    rw [← Complex.norm_intCast]
    exact pascalInv_small P i.1 t
  have hle : P + t.val + j.1.val + 1 ≤ D := by unfold D; omega
  apply v.abv_mul_le
  · apply v.abv_mul_le
    · rw [← Int.cast_natCast]
      apply v.abv_intCast_le
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      exact (choose_le_exp ..).trans (Real.exp_le_exp.mpr (by exact_mod_cast (Nat.le_of_succ_le hle)))
    · exact (v.abv_pow_le (v.abv_le_exp_logsAff (Set.finite_range z) (i.2,j.2)) _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
          (v.logsAff_nonneg (Set.finite_range z))))
  · apply v.abv_sum_le_of_card
    · rw [Finset.card_range]
      exact (Nat.cast_le.mpr hle).trans (he _)
    intro k hk
    have hk' := (Finset.mem_range.mp hk).le.trans hle
    rw [div_eq_mul_inv]
    exact v.abv_mul_le
      ((v.abv_pow_le (v.abv_le_exp_logsAff (Set.finite_range y) (x,i.2,j.2)) _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk')
          (v.logsAff_nonneg (Set.finite_range y)))))
      (hfac v k hk')

end Exponential.Instructions.Kernel

end OAI.NumberTheory.Transcendence
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Instructions.Scales ===
section


/-
# Parameters for compiling column instructions

Choose the jet size `P` depending on the arithmetic height scale `D` (after
fixing all board data, exponent, and possible weights). The key estimates are:

* `P` dominates the log precision `D^0.99` guaranteed for the columns at
  the reference place;
* `P log P` is comparable to `D`, controlling the arithmetic kernel height,
  and ensuring a low-rank approximation with log precision a large multiple
  of `D` at all places fixing `β`.

All other incurred costs are low order or made small against the main
parameters by choices at the board stage.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Instructions

open Probe MatrixApprox
open Real (exp log)

def delta (B : Board) : ℝ := ((B.b : ℝ)^500)⁻¹
def cap (B : Board) : ℝ := (B.s : ℝ)^2
def rate (B : Board) : ℝ := (B.s : ℝ)^3000000
def bandwidth (B : Board) : ℝ := (B.b : ℝ)^3000

def fee (D : ℝ) : ℝ := D ^ (0.0001 : ℝ)
def prec (D : ℝ) : ℝ := D ^ (0.99 : ℝ)
def share (B : Board) (D : ℝ) : ℝ := prec D / (2 * cap B)
def tiny (B : Board) (D : ℝ) : ℝ := D / (B.b : ℝ)^600

/-- Fixed positions of A columns in each slot. -/
def anchor (B : Board) (k : B.Slot) : ℕ := k.val * B.stride

structure Large (B : Board) : Prop extends B.Valid where
  s_large : (10000 : ℝ) ≤ B.s

structure Ready (B : Board) (β : qbar) (w : ℕ) (D : ℝ) (P : ℕ) : Prop extends Large B where
  D_one : 1 ≤ D
  P_two : 2 ≤ P
  prec_P : 2 * prec D ≤ P
  prec_lower : 2 * D ^ (0.9 : ℝ) ≤ prec D
  fee_lower : D ^ (0.00001 : ℝ) + log P + log B.L + 5 ≤ fee D
  fee_share : fee D ≤ delta B * share B D
  fee_tiny : fee D ≤ tiny B D
  flat_bound (k) (n : ℕ) : n ≤ B.ib →
    ‖(β : ℂ)‖ * ((anchor B k + n : ℕ) : ℝ) * w ≤ tiny B D
  kernel_height : MatHeight (10 * D)
    (fun a : Fin (w+1) => Kernel.raw (anchor B) P (β * a.val))
  kernel_approx {a : ℕ} : a ≤ w →
    let z := (β : ℂ) * a
    let κ := Kernel.raw (anchor B) P z
    MatSmall D κ ∧
    Near (10 * rate B * P) (-(4 * rate B * D))
      (Kernel.twist (anchor B) P z κ) (Kernel.raw (anchor B) P 0)

variable {B : Board}

theorem bs_one : (1 : ℝ) ≤ B.s := by exact_mod_cast (NeZero.one_le : 1 ≤ B.s)
theorem bb_one : (1 : ℝ) ≤ B.b := by exact_mod_cast (NeZero.one_le : 1 ≤ B.b)
theorem bs_pos : 0 < (B.s : ℝ) := one_pos.trans_le bs_one
theorem bb_pos : 0 < (B.b : ℝ) := one_pos.trans_le bb_one
theorem rate_one : 1 ≤ rate B := one_le_pow₀ bs_one
theorem rate_pos : 0 < rate B := lt_of_lt_of_le one_pos rate_one
theorem cap_one : 1 ≤ cap B := one_le_pow₀ bs_one
theorem cap_pos : 0 < cap B := lt_of_lt_of_le one_pos cap_one
theorem delta_pos : 0 < delta B := inv_pos.mpr (pow_pos bb_pos _)
theorem bandwidth_pos : 0 < bandwidth B := pow_pos bb_pos _
theorem delta_le : delta B ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ bb_one)

namespace Large
variable (h : Large B)
include h

theorem L_b : (B.L : ℝ) ≤ B.b := by
  exact_mod_cast h.L_eq.le.trans h.b_low

theorem rate_sq : rate B ^ 2 ≤ B.L := by
  rw [rate, ← pow_mul, h.L_eq, Nat.cast_pow]
  exact pow_le_pow_right₀ bs_one (by decide)

theorem rate_b : rate B ≤ B.b :=
  (le_self_pow₀ rate_one (by decide : 2 ≠ 0)).trans (h.rate_sq.trans h.L_b)

theorem s_b : (B.s : ℝ) ≤ B.b :=
  (le_self_pow₀ bs_one (by decide : 3000000 ≠ 0)).trans h.rate_b

theorem b_large : (10000 : ℝ) ≤ B.b := h.s_large.trans h.s_b

theorem far : Kernel.Far (anchor B) := by
  have he : exp 20 ≤ (3 : ℝ)^20 := by
    rw [← mul_one (20 : ℝ), ← Nat.cast_ofNat, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hb : exp 20 + 1 ≤ B.stride :=
    (add_le_add_left he 1).trans (by
      exact_mod_cast ((show 3^20 + 1 ≤ 10^20 by norm_num).trans (Nat.pow_le_pow_right (by decide) (by decide))).trans h.stride_low)
  have step (k l : B.Slot) (hk : k < l) :
      (anchor B k : ℝ) + B.stride ≤ anchor B l := by
    unfold anchor
    exact_mod_cast (Nat.succ_mul k.val B.stride).symm.le.trans
      (Nat.mul_le_mul_right B.stride (Fin.mk_lt_mk.mp hk))
  intro k l hkl
  unfold Kernel.shift
  push_cast
  rcases lt_or_gt_of_ne hkl with hk | hk
  · exact le_trans (by linarith [step _ _ hk]) (neg_le_abs _)
  · exact le_trans (by linarith [step _ _ hk]) (le_abs_self _)

end Large

open Filter

private def jetOrder (D : ℝ) : ℕ := ⌈D / log D⌉₊

private theorem log_small {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∀ᶠ D : ℝ in atTop, c * log D ≤ D ^ r := by
  filter_upwards [eventually_ge_atTop 0,
    ((isLittleO_log_rpow_atTop hr).const_mul_left c).eventuallyLE] with D hD h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hD r), Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

private theorem pow_small {r s : ℝ} (h : r < s) (c : ℝ) :
    ∀ᶠ D : ℝ in atTop, c * D ^ r ≤ D ^ s := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop c)]
      with D hD h
  rw [Real.rpow_sub hD] at h
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hD r)).mp h

private theorem jetOrder_bound (c : ℝ) :
    ∀ᶠ D : ℝ in atTop,
      let P := jetOrder D
      2 ≤ P ∧ 2 * prec D ≤ P ∧ (P : ℝ) ≤ D ∧ c * P ≤ D ∧
        D ≤ 2 * P * log P ∧ P * log P ≤ 2 * D := by
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*c)),
    log_small (show (0:ℝ) < 1 - 0.99 by norm_num) 2]
    with D hD hL hc hlog
  have dp : 0 < D := one_pos.trans_le hD
  have lp : 0 < log D := by linarith
  let P := jetOrder D
  have h1 : 1 ≤ prec D := Real.one_le_rpow hD (by norm_num)
  have h2 : D ≤ P * log D := (div_le_iff₀ lp).mp (Nat.le_ceil _)
  have hp : 2 * prec D ≤ P := by
    rw [Real.rpow_sub dp, Real.rpow_one, ← prec, le_div_iff₀ (by linarith)] at hlog
    exact le_of_mul_le_mul_right (by linarith) lp
  have hP : (2:ℝ) ≤ P := by linarith
  have pp : 0 < (P:ℝ) := by linarith
  have hu : P * log D ≤ 2 * D := by
    have : (P:ℝ) - 1 ≤ D / log D :=
      sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (div_nonneg dp.le lp.le)).le
    rw [le_div_iff₀ lp] at this
    linarith [Real.log_le_self dp.le]
  have hPD : (P:ℝ) ≤ D := by linarith [mul_le_mul_of_nonneg_left hL pp.le]
  refine ⟨by exact_mod_cast hP, hp, hPD, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hc pp.le]
  · have hh : prec D ≤ P := by linarith
    have hl := Real.log_le_log (by linarith) hh
    rw [prec, Real.log_rpow dp] at hl
    have : log D ≤ 2 * log P := by linarith
    linarith [mul_le_mul_of_nonneg_left this pp.le]
  · exact (mul_le_mul_of_nonneg_left (Real.log_le_log pp hPD) pp.le).trans hu

private theorem approx_ev (h : Large B) (z : ℂ) :
    ∀ᶠ D : ℝ in atTop,
      let P := jetOrder D
      let κ := Kernel.raw (anchor B) P z
      MatSmall D κ ∧
      Near (10 * rate B * P) (-(4 * rate B * D))
        (Kernel.twist (anchor B) P z κ) (Kernel.raw (anchor B) P 0) := by
  obtain ⟨c, hc⟩ := Kernel.analytic_bounds h.far z
  filter_upwards [eventually_ge_atTop 0, jetOrder_bound c] with D hD hP
  obtain ⟨hp, _, _, hcp, hl, -⟩ := hP
  let N : ℕ := 10 * B.s^3000000 * jetOrder D
  have he : (N : ℝ) = 10 * rate B * jetOrder D := by simp [N, rate]
  refine ⟨(hc _ hp).1.mono hcp, ((hc _ hp).2 N).mono he.le ?_⟩
  rw [he]
  linarith [mul_le_mul_of_nonneg_right (rate_one (B := B)) hD,
    mul_le_mul_of_nonneg_left hl (rate_pos (B := B)).le]

private theorem fee_ev (B : Board) :
    ∀ᶠ D : ℝ in atTop,
      D ^ (0.00001 : ℝ) + log D + log B.L + 5 ≤ fee D ∧
      fee D ≤ delta B * share B D ∧
      fee D ≤ tiny B D := by
  filter_upwards [
    pow_small (show (0.00001 : ℝ) < 0.0001 by norm_num) 3,
    log_small (show 0 < (0.0001 : ℝ) by norm_num) 3,
    (tendsto_rpow_atTop (show 0 < (0.0001 : ℝ) by norm_num)).eventually
      (eventually_ge_atTop (3 * (log B.L + 5))),
    pow_small (show (0.0001 : ℝ) < 0.99 by norm_num) (2 * cap B / delta B),
    pow_small (show (0.0001 : ℝ) < 1 by norm_num) ((B.b : ℝ)^600)]
    with D h1 h2 h3 h4 h5
  unfold fee share prec tiny
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · rw [← mul_div_assoc, le_div_iff₀ (mul_pos (by norm_num) cap_pos)]
    rw [div_mul_eq_mul_div, div_le_iff₀ delta_pos] at h4
    linarith
  · rw [le_div_iff₀ (pow_pos bb_pos _), mul_comm]
    rwa [Real.rpow_one] at h5

theorem Large.ready (h : Large B) (β : qbar) (w : ℕ) :
    ∀ᶠ D in atTop, ∃ P, Ready B β w D P := by
  obtain ⟨c, hc⟩ := Kernel.height_bound (anchor B) (fun a : Fin (w+1) => β * a.val)
  have hf : ∀ᶠ D in atTop, ∀ k n, n ≤ B.ib →
      ‖(β : ℂ)‖ * ((anchor B k + n : ℕ) : ℝ) * w ≤ tiny B D :=
    eventually_all.mpr fun k =>
      (eventually_all_finite (Set.finite_Iic B.ib)).mpr fun n _ =>
        (tendsto_id.atTop_div_const (pow_pos bb_pos 600)).eventually (eventually_ge_atTop _)
  have ha := eventually_all.mpr fun a : Fin (w+1) => approx_ev h ((β : ℂ) * a.val)
  filter_upwards [eventually_ge_atTop 1, jetOrder_bound c,
    pow_small (show (0.9 : ℝ) < 0.99 by norm_num) 2, fee_ev B, hf, ha]
    with D hD hj he hfee hflat happ
  obtain ⟨hp, hP, hPD, hcp, _, hu⟩ := hj
  refine ⟨jetOrder D, h, hD, hp, hP, he, ?_, hfee.2.1, hfee.2.2, hflat,
    (hc _ hp).mono ?_, fun {a} ha => happ ⟨a, Nat.lt_succ_of_le ha⟩⟩
  · have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hPD
    linarith only [hl, hfee.1]
  · linarith

namespace Large
variable (h : Large B)
include h

theorem log_slot : logCard B.Slot ≤ B.b := by
  rw [logCard, Nat.card_fin]
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans h.L_b

theorem delta_col : delta B * B.c = 1 := by
  rw [delta, h.c_eq, Nat.cast_pow, inv_mul_cancel₀ (pow_pos bb_pos _).ne']

theorem port_col :
    logCard B.Slot + (B.b : ℝ)^2000 ≤ delta B * bandwidth B := by
  have h₁ := h.log_slot.trans (le_self_pow₀ bb_one (by decide : 2000 ≠ 0))
  calc
    _ ≤ (B.b : ℝ) ^ 2000 * B.b := by nlinarith [h.b_large, pow_pos (bb_pos (B := B)) 2000]
    _ ≤ (B.b : ℝ) ^ 2500 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ bb_one (by decide)
    _ = _ := by
      rw [delta, bandwidth, eq_inv_mul_iff_mul_eq₀ (pow_pos bb_pos _).ne', ← pow_add]

theorem rank_col : rate B / (B.b : ℝ)^600 ≤ delta B := by
  rw [delta, ← one_div, div_le_div_iff₀ (pow_pos bb_pos _) (pow_pos bb_pos _), one_mul]
  calc
    _ ≤ (B.b : ℝ) * B.b^500 :=
      mul_le_mul_of_nonneg_right h.rate_b (pow_pos bb_pos _).le
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ bb_one (by decide)

theorem Nlower : 2 * (B.b : ℝ)^10599 ≤ B.N := by
  have hN := h.N_low
  rw [h.c_eq, h.r_eq] at hN
  push_cast at hN
  rwa [mul_assoc 2, ← pow_add, mul_assoc 2, ← pow_add] at hN

theorem port_last :
    cap B * bandwidth B ≤ √B.N / (B.s : ℝ)^30 := by
  rw [le_div_iff₀ (pow_pos bs_pos _)]
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ ((B.b : ℝ)^2 * B.b^3000 * B.b^30)^2 := by
      unfold cap bandwidth
      gcongr <;> exact_mod_cast h.s_b
    _ ≤ (B.b : ℝ)^10599 := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ bb_one (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans h.Nlower

theorem memory_last :
    logCard B.Slot + B.r * (B.b : ℝ)^200 ≤ B.N / (B.s : ℝ)^30 := by
  rw [h.r_eq, le_div_iff₀ (pow_pos bs_pos _)]
  push_cast
  rw [mul_assoc 2, ← pow_add]
  calc
    _ ≤ (B.b : ℝ)^10201 * B.b^30 := by
      gcongr
      · have hb := h.log_slot.trans (le_self_pow₀ bb_one (by decide : 10200 ≠ 0))
        rw [show 10000 + 200 = 10200 by rfl]
        linarith [mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ B.b by linarith [h.b_large])
          (pow_pos (bb_pos (B := B)) 10200).le]
      · exact_mod_cast h.s_b
    _ ≤ (B.b : ℝ)^10599 := by rw [← pow_add]; exact pow_le_pow_right₀ bb_one (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans h.Nlower

theorem margin : cap B + 20 + (B.s : ℝ)^2000000 ≤ rate B := by
  have h₁ := le_self_pow₀ (bs_one (B := B)) (by decide : 2000000 ≠ 0)
  have h₂ : cap B ≤ (B.s : ℝ)^2000000 := pow_le_pow_right₀ bs_one (by decide)
  have h₃ := mul_le_mul_of_nonneg_left h.s_large (pow_pos (bs_pos (B := B)) 2000000).le
  apply le_trans _ (show (B.s : ℝ)^2000001 ≤ rate B from pow_le_pow_right₀ bs_one (by decide))
  linarith [h.s_large]

theorem cap_extra : cap B + 20 ≤ (B.s : ℝ)^200 := by
  have h₁ := mul_le_mul_of_nonneg_left h.s_large (cap_pos (B := B)).le
  apply le_trans _ (show (B.s : ℝ)^3 ≤ (B.s : ℝ)^200 from pow_le_pow_right₀ bs_one (by decide))
  rw [pow_succ, ← cap]
  linarith [cap_one (B := B)]

end Large

namespace Ready
variable {β : qbar} {w P : ℕ} {D : ℝ} (h : Ready B β w D P)
include h

theorem Dpos : 0 < D := one_pos.trans_le h.D_one
theorem rate_mul : D ≤ rate B * D := le_mul_of_one_le_left h.Dpos.le rate_one
theorem tiny_pos : 0 < tiny B D := div_pos h.Dpos (pow_pos bb_pos _)
theorem tiny_D : tiny B D ≤ D := div_le_self h.Dpos.le (one_le_pow₀ bb_one)

theorem fee_D : fee D ≤ D := h.fee_tiny.trans h.tiny_D
theorem fee_one : 1 ≤ fee D := Real.one_le_rpow h.D_one (by norm_num)
theorem prec_one : 1 ≤ prec D := Real.one_le_rpow h.D_one (by norm_num)
theorem prec_D : prec D ≤ D := by
  nth_rw 2 [← Real.rpow_one D]
  exact Real.rpow_le_rpow_of_exponent_le h.D_one (by norm_num)

theorem share_pos : 0 < share B D :=
  div_pos (one_pos.trans_le h.prec_one) (mul_pos (by norm_num) cap_pos)

theorem share_ge : fee D ≤ share B D :=
  h.fee_share.trans (mul_le_of_le_one_left h.share_pos.le delta_le)

/-- Main room for column costs. -/
theorem room :
    (B.b + 1000) * tiny B D ≤ delta B * D := by
  calc
    _ ≤ (B.b : ℝ)^100 * tiny B D := by
      refine mul_le_mul_of_nonneg_right ?_ h.tiny_pos.le
      exact le_trans (by nlinarith [h.b_large])
        (pow_le_pow_right₀ bb_one (by decide : 2 ≤ 100))
    _ = _ := by
      rw [tiny, delta, show 600 = 100 + 500 by rfl, pow_add,
          mul_comm (_ ^ 100) (_ ^ 500), ← div_div, mul_div_cancel₀ _ (pow_pos bb_pos _).ne',
          inv_mul_eq_div]

theorem room' : 1000 * tiny B D ≤ delta B * D :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left bb_pos.le) h.tiny_pos.le).trans h.room

theorem tiny_D' : 1000 * tiny B D ≤ D :=
  h.room'.trans (mul_le_of_le_one_left h.Dpos.le delta_le)

end Ready

end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Instructions.Gates ===
set_option synthInstance.maxSize 1024 in
section


/-
# Column compiler: the model and gate invariant

We work with one `Model`: column input data satisfying the hypotheses,
scales fixed. Enlarge the column state space by jet and slot registers.
The model's gauges implement column basis changes at a given island,
multiplexed on the slot.

We carry one invariant through compilation. `Runs` asserts existence of an
arithmetic gate for one of the rails, realizing a phase instruction at the
reference embedding, admitting clean approximations at saving places. It has:

* initial and final gauges;
* an additive charge (pays for rank, precision loss, height, and port).

This invariant composes by matrix multiplication.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Instructions

open Probe MatrixApprox
open Real (exp log)

open Braid

structure Model (B : Board) where
  β : qbar
  w : ℕ
  D : ℝ
  P : ℕ
  h : Ready B β w D P
  C : Columns B
  valid : C.Valid β w D
  pad : B.Pad
  κ : (ZMod B.n)ˣ
  basis : C.Basis
  uniform : B.Reference pad
  basis_small : basis.Small (tiny B D)
  col_ref : ∀ i k c x, Near C.rankBudget (-prec D)
    (C.express β basis i k ((C.raw i k c x).map (fun a => (a : ℂ))))
    (C.ideal pad κ i k c x)


namespace Model
variable {B : Board} (M : Model B)

abbrev J := Kernel.Jet B.Slot M.P
abbrev State := M.C.S × M.J
abbrev Mark := M.C.Labels × M.J

instance nz_P : NeZero M.P := ⟨ne_of_gt (lt_of_lt_of_le (by decide) M.h.P_two)⟩

abbrev Aux := B.Slot × M.C.Aux
abbrev Spine := Fin M.P × M.C.Spine
abbrev PortMark := B.Sig × M.Aux × M.Spine

def shuffle : M.Mark ≃ M.PortMark where
  toFun
    | ((s,a,z),j,k) => (s,(k,a),j,z)
  invFun
    | (s,(k,a),j,z) => ((s,a,z),j,k)
  left_inv _ := rfl
  right_inv _ := rfl

def relabel (A : Matrix M.Mark M.Mark ℂ) : Matrix M.PortMark M.PortMark ℂ :=
  Matrix.reindex M.shuffle M.shuffle A

theorem relabel_mul (A C : Matrix M.Mark M.Mark ℂ) :
    M.relabel (A * C) = M.relabel A * M.relabel C := by
  exact MatrixApprox.reindex_mul M.shuffle M.shuffle M.shuffle A C

theorem relabel_one : M.relabel 1 = 1 := MatrixApprox.reindex_one _

abbrev Register (B : Board) := (i : B.Island) → B.Reads i

/-- Visible probes at reference embedding, per state. -/
def visible (m : M.Mark) : Register B :=
  fun i => B.reads M.pad i m.2.2 m.1.1

/-- Blockwise gauge, weighting according to slot, at island number `n`. -/
def gauge (G : M.C.Basis) (n : ℕ) : Coord M.Mark M.State ℂ :=
  Coord.blockDiagonal (fun j : M.J => M.C.gauge M.β G (anchor B j.2 + n))

def refEmb : qbar →+* ℂ := qbar.val.toRingHom

/-- Arithmetic gate in gauged coordinates. -/
def transform (e : qbar →+* ℂ) (G : M.C.Basis) (m n : ℕ)
    (A : Matrix M.State M.State qbar) : Matrix M.Mark M.Mark ℂ :=
  (M.gauge G n).change (M.gauge G m) (A.map e)

theorem transform_mul (e : qbar →+* ℂ) (G : M.C.Basis) (m n p : ℕ)
    (A C : Matrix M.State M.State qbar) :
    M.transform e G m p (A * C) = M.transform e G n p A * M.transform e G m n C := by
  unfold transform
  rw [Matrix.map_mul]
  exact Coord.change_mul ..

theorem transform_one (e : qbar →+* ℂ) (G : M.C.Basis) (m : ℕ) :
    M.transform e G m m 1 = 1 := by
  rw [transform, Matrix.map_one, Coord.change_one] <;> simp

structure Save where
  emb : qbar →+* ℂ
  basis : M.C.Basis
  pad : B.Pad
  fix : emb M.β = M.β
  small : basis.Small (tiny B M.D)
  raw_small : ∀ i k c x,
    MatSmall (tiny B M.D) ((M.C.raw i k c x).map emb)
  col : ∀ i k c, ∃ clean : B.Arg i → Matrix M.C.Labels M.C.Labels ℂ,
    Ported (fun _ => ()) (fun _ => B.reads pad i k) ((B.b : ℝ)^2000) clean ∧
    ∀ x, Near M.C.rankBudget (-((B.b : ℝ)^1000 * M.D))
      (M.C.express M.β basis i k ((M.C.raw i k c x).map emb))
      (clean x)

inductive Mode
  | front | back

variable {X : Type}

def allBack (pad : B.Pad) (z : B.Sig) (i : Fin B.ib) (k : B.Slot) :=
  B.reads pad (some i) k z

def Ports (pad : B.Pad) (mode : Mode) (b : ℝ)
    (clean : X → Matrix M.Mark M.Mark ℂ) : Prop :=
  match mode with
  | .front => Ported Prod.fst (B.reads pad none) b (fun x => M.relabel (clean x))
  | .back => Ported (fun _ => ()) (fun _ => allBack pad) b (fun x => M.relabel (clean x))

def rank : ℝ := Fintype.card M.State / rate B
def largeCost (c : ℝ) : ℝ := c * M.D - fee M.D
def refCost (c : ℝ) : ℝ := c * share B M.D - fee M.D

def diag (f : Register B → ℂ) : Matrix M.Mark M.Mark ℂ :=
  Matrix.diagonal (fun m => f (M.visible m))

def Runs (mode : Mode) (m n : ℕ) (f : X → Register B → ℂ) (c : ℝ) : Prop :=
  (∀ x, MatSmall (M.refCost c) (M.diag (f x))) ∧
  ∃ A : X → Matrix M.State M.State qbar,
    MatHeight (M.largeCost c) A ∧
    (∀ x, Near (c * M.rank) (M.refCost c - prec M.D)
      (M.transform refEmb M.basis m n (A x)) (M.diag (f x))) ∧
    ∀ s : M.Save,
      (∀ x, MatSmall (M.largeCost c) (M.transform s.emb s.basis m n (A x))) ∧
      ∃ clean : X → Matrix M.Mark M.Mark ℂ,
        M.Ports s.pad mode (c * bandwidth B) clean ∧
        ∀ x, Near (c * M.rank) (M.largeCost c - rate B * M.D)
          (M.transform s.emb s.basis m n (A x)) (clean x)

theorem rank_pos : 0 < M.rank :=
  div_pos (Nat.cast_pos.mpr Fintype.card_pos) rate_pos

theorem refCost_mono : Monotone M.refCost := fun _ _ h =>
  sub_le_sub_right (mul_le_mul_of_nonneg_right h M.h.share_pos.le) _

theorem largeCost_mono : Monotone M.largeCost := fun _ _ h =>
  sub_le_sub_right (mul_le_mul_of_nonneg_right h M.h.Dpos.le) _

theorem ref_delta : 0 ≤ M.refCost (delta B) :=
  sub_nonneg.mpr M.h.fee_share

theorem large_delta : 100 * tiny B M.D ≤ M.largeCost (delta B) := by
  unfold largeCost
  linarith [M.h.fee_tiny, M.h.room', M.h.tiny_pos]

theorem large_delta_nonneg : 0 ≤ M.largeCost (delta B) :=
  (mul_nonneg (by norm_num) M.h.tiny_pos.le).trans M.large_delta

theorem log_state :
    log (Fintype.card M.State) + 5 ≤ fee M.D := by
  rw [← Nat.card_eq_fintype_card, ← logCard, logCard_prod, logCard_prod]
  have hs := M.valid.size
  unfold logCard at *
  rw [Nat.card_fin, Nat.card_fin]
  linarith [M.h.fee_lower]

theorem log_mark : log (Fintype.card M.Mark) + 5 ≤ fee M.D := by
  rw [(M.gauge M.basis 0).card]
  exact M.log_state

theorem log_S : log (Fintype.card M.C.S) ≤ fee M.D := by
  have he : (Fintype.card M.C.S : ℝ) ≤ Fintype.card M.State := by
    rw [Fintype.card_prod]
    exact_mod_cast Nat.le_mul_of_pos_right _ Fintype.card_pos
  exact (Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) he).trans
    (by linarith [M.log_state])

theorem diag_mul (f g : Register B → ℂ) :
    M.diag (f * g) = M.diag f * M.diag g :=
  (Matrix.diagonal_mul_diagonal _ _).symm

theorem diag_one : M.diag 1 = 1 := Matrix.diagonal_one

variable {M} {mode : Mode}

namespace Ports
variable {pad : B.Pad} {a b : ℝ}
  {A C : X → Matrix M.Mark M.Mark ℂ}

theorem mono (h : M.Ports pad mode a A) (he : a ≤ b) : M.Ports pad mode b A := by
  cases mode <;> simp only [Model.Ports] at * <;> exact Ported.mono h he

theorem mul (h : M.Ports pad mode a A) (h' : M.Ports pad mode b C) :
    M.Ports pad mode (a + b) (fun x => A x * C x) := by
  cases mode <;> simp only [Model.Ports, relabel_mul] <;> exact Ported.mul h h'

theorem one : M.Ports pad mode 0 (fun _ : X => 1) := by
  cases mode <;> simp only [Model.Ports, relabel_one] <;> exact Ported.one

end Ports

namespace Runs
variable {m n p : ℕ} {a b : ℝ} {f g : X → Register B → ℂ}

theorem mono (h : M.Runs mode m n f a) (he : a ≤ b) : M.Runs mode m n f b := by
  have hr := mul_le_mul_of_nonneg_right he M.rank_pos.le
  have hs := M.largeCost_mono he
  have ht := M.refCost_mono he
  obtain ⟨hd,A,ha,href,hsv⟩ := h
  refine ⟨fun x => (hd x).mono ht, A, ha.mono hs,
    fun x => (href x).mono hr (sub_le_sub_right ht _), fun s => ?_⟩
  obtain ⟨hc,C,hp,h⟩ := hsv s
  exact ⟨fun x => (hc x).mono hs, C,
    hp.mono (mul_le_mul_of_nonneg_right he bandwidth_pos.le),
    fun x => (h x).mono hr (sub_le_sub_right hs _)⟩

theorem mul (h : M.Runs mode n p f a) (h' : M.Runs mode m n g b) :
    M.Runs mode m p (f * g) (a + b) := by
  obtain ⟨hd,A,ha,hr,hs⟩ := h
  obtain ⟨hd',C,ha',hr',hs'⟩ := h'
  refine ⟨fun x => ?_, fun x => A x * C x, (ha.mul ha').mono ?_, fun x => ?_, fun s => ?_⟩
  · rw [Pi.mul_apply, diag_mul]
    exact ((hd x).mul (hd' x)).mono (by unfold refCost; linarith only [M.log_mark])
  · unfold largeCost
    linarith only [M.log_state]
  · beta_reduce
    rw [add_mul, M.transform_mul _ _ _ n, Pi.mul_apply, diag_mul]
    refine ((hr x).symm.mul_precision (hr' x).symm (hd x) (hd' x)
      (zero_le_one.trans M.h.prec_one)).symm.mono le_rfl ?_
    unfold refCost
    linarith only [M.log_mark]
  · obtain ⟨hc,U,hp,h⟩ := hs s
    obtain ⟨hc',V,hp',h'⟩ := hs' s
    simp only [add_mul, M.transform_mul _ _ _ n]
    refine ⟨fun x => ((hc x).mul (hc' x)).mono ?_, _, hp.mul hp',
      fun x => ((h x).mul_precision (h' x) (hc x) (hc' x)
        (mul_nonneg rate_pos.le M.h.Dpos.le)).mono le_rfl ?_⟩
    all_goals unfold largeCost; linarith only [M.log_mark]

theorem one : M.Runs mode m m (1 : X → Register B → ℂ) (delta B) := by
  have hr := mul_nonneg (delta_pos (B := B)).le M.rank_pos.le
  refine ⟨fun x => ?_, fun _ => 1, MatHeight.one.mono M.large_delta_nonneg,
    fun x => ?_, fun s => ?_⟩
  · rw [Pi.one_apply, diag_one]
    exact MatSmall.one.mono M.ref_delta
  · simp only [transform_one, Pi.one_apply, diag_one]
    exact (Near.refl ..).mono hr le_rfl
  · simp only [transform_one]
    exact ⟨fun _ => MatSmall.one.mono M.large_delta_nonneg,
      _, Ports.one.mono (mul_nonneg delta_pos.le bandwidth_pos.le),
      fun _ => (Near.refl ..).mono hr le_rfl⟩

theorem prod {ι : Type} {f : ι → X → Register B → ℂ}
    (h : ∀ i, M.Runs mode m m (f i) a) (t : Finset ι) :
    M.Runs mode m m (∏ i ∈ t, f i) (t.card * a + delta B) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
        zero_add] using (one (X := X) (M := M) (mode := mode) (m := m))
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm _ a, add_assoc]
    exact (h i).mul ih

theorem chain {f : Fin n → X → Register B → ℂ}
    (h : ∀ i, M.Runs mode i.val (i.val + 1) (f i) a) :
    M.Runs mode 0 n (∏ i, f i) (n * a + delta B) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero, Nat.cast_zero, zero_mul, zero_add]
    exact one
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, mul_comm, Nat.cast_succ, add_mul, one_mul,
        add_comm _ a, add_assoc]
    exact (h (Fin.last n)).mul (ih fun i => h i.castSucc)

end Runs

variable (M)

theorem flat_small (k : B.Slot) {n : ℕ} (hn : n ≤ B.ib) :
    (flat M.β M.C.wt (anchor B k + n)).Small (tiny B M.D) := by
  let x := anchor B k + n
  let f (i : M.C.S) := (Complex.exp (M.β : ℂ) ^ x) ^ (M.C.wt i)
  have he (i : M.C.S) :
      ‖f i‖ = exp ((M.β : ℂ).re * x * M.C.wt i) := by
    rw [mul_comm _ (M.C.wt i : ℝ), mul_comm _ (x : ℝ), Real.exp_nat_mul, Real.exp_nat_mul]
    simp [f, Complex.norm_exp]
  have h (i : M.C.S) : |(M.β : ℂ).re * x * M.C.wt i| ≤ tiny B M.D := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ x by positivity),
        abs_of_nonneg (show (0:ℝ) ≤ M.C.wt i by positivity)]
    refine le_trans ?_ (M.h.flat_bound k n hn)
    gcongr
    · exact Complex.abs_re_le_norm _
    · exact M.valid.wt_le i
  constructor
  · exact MatSmall.diagonal (f := f) fun i => by
      rw [he]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (h i))
  · exact MatSmall.diagonal (f := fun i => (f i)⁻¹) fun i => by
      rw [norm_inv, he, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (h i))

theorem gauge_small {G : M.C.Basis} (h : G.Small (tiny B M.D)) {n : ℕ} (hn : n ≤ B.ib) :
    (M.gauge G n).Small (3 * tiny B M.D) :=
  Coord.blockDiagonal_small fun j => (h.comp (M.flat_small j.2 hn)).mono
    (by linarith [M.log_S, M.h.fee_tiny])

theorem transform_small {s : M.Save} {m n : ℕ} (hm : m ≤ B.ib) (hn : n ≤ B.ib)
    {A : Matrix M.State M.State qbar} {a : ℝ} (h : MatSmall a (A.map s.emb)) :
    MatSmall (a + 8 * tiny B M.D) (M.transform s.emb s.basis m n A) :=
  (h.change (M.gauge_small s.small hn) (M.gauge_small s.small hm)).mono
    (by linarith [M.log_state, M.h.fee_tiny])

/- ### Column instructions -/

def depth (i : B.Island) : ℕ := i.elim 0 (fun j => j.val + 1)
def route (i : B.Island) : Mode := i.elim .front (fun _ => .back)

theorem depth_le (i : B.Island) : depth i ≤ B.ib := by
  cases i with
  | none => exact Nat.zero_le _
  | some j => exact j.isLt

theorem ports_route {i : B.Island} {pad : B.Pad} {a : ℝ}
    {clean : X → Matrix M.Mark M.Mark ℂ}
    (h : Ported Prod.fst (B.reads pad i) a (fun x => M.relabel (clean x))) :
    M.Ports pad (route i) a clean := by
  cases i with
  | none => exact h
  | some j =>
    exact h.relax (slot' := fun _ => ()) (read' := fun _ => allBack pad)
      (fun _ _ _ => rfl) (fun _ _ _ he => congrFun (congrFun he j) _)

section Column

variable (i : B.Island) (c : B.Col)

def readCol (y : B.Arg i) : Matrix M.State M.State qbar :=
  Matrix.blockDiagonal (fun j : M.J => M.C.raw i j.2 c y)

theorem readCol_height : MatHeight (M.largeCost (delta B)) (M.readCol i c) := by
  have h k : MatHeight (tiny B M.D) (M.C.raw i k c) :=
    matHeight_iff.mpr (M.valid.height ..)
  refine (MatHeight.collect h ?_).mono ?_
  swap
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, largeCost]
    linarith only [M.h.room, M.h.fee_tiny, M.h.tiny_pos,
      mul_le_mul_of_nonneg_right M.h.L_b M.h.tiny_pos.le]
  · intro y u v
    rw [readCol, Matrix.blockDiagonal_apply]
    split
    · exact fun _ => ⟨_, _, _, _, rfl⟩
    · simp

theorem readCol_map (y : B.Arg i) (e : qbar →+* ℂ) :
    (M.readCol i c y).map e =
      Matrix.blockDiagonal (fun j : M.J => (M.C.raw i j.2 c y).map e) := by
  ext
  simp only [readCol, Matrix.map_apply, Matrix.blockDiagonal_apply]
  split <;> simp

theorem col_rank :
    ∑ _ : M.J, M.C.rankBudget ≤ delta B * M.rank := by
  rw [rank, Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Columns.rankBudget, ← mul_div_assoc (delta B), le_div_iff₀ rate_pos]
  have e := mul_le_mul_of_nonneg_right M.h.rank_col
    (show (0:ℝ) ≤ Fintype.card M.C.S * Fintype.card M.J by positivity)
  convert e using 1
  ring

theorem readCol_near {y : B.Arg i} {e : qbar →+* ℂ} {G : M.C.Basis} {a : ℝ}
    {clean : B.Slot → Matrix M.C.Labels M.C.Labels ℂ}
    (h : ∀ k, Near M.C.rankBudget a
      (M.C.express M.β G i k ((M.C.raw i k c y).map e))
      (clean k)) :
    Near (delta B * M.rank) a
      (M.transform e G (depth i) (depth i) (M.readCol i c y))
      (Matrix.blockDiagonal fun j : M.J => clean j.2) := by
  rw [transform, readCol_map, gauge, Coord.blockDiagonal_change]
  exact (Near.blockDiagonal (fun j : M.J => h j.2)).mono M.col_rank le_rfl

theorem runCol (arg : X → B.Arg i) :
    M.Runs (route i) (depth i) (depth i)
      (fun x r => colPhase M.κ i c (arg x) (r i)) (delta B) := by
  refine ⟨fun x => MatSmall.diagonal (fun m => ?_), _,
    (M.readCol_height i c).precomp arg, fun x => ?_, fun s => ?_⟩
  · simpa [colPhase, AddChar.norm_apply] using Real.one_le_exp M.ref_delta
  · have H := M.readCol_near i c (e := refEmb) (fun k => M.col_ref i k c (arg x))
    unfold Columns.ideal at H
    rw [Matrix.blockDiagonal_diagonal] at H
    exact H.mono le_rfl (by linarith only [M.ref_delta])
  · choose clean hPort hNear using fun k => s.col i k c
    refine ⟨fun x => ?_,
      fun x => Matrix.blockDiagonal fun j => clean j.2 (arg x),
      M.ports_route ?_, fun x => ?_⟩
    · have ht : MatSmall (tiny B M.D) ((M.readCol i c (arg x)).map s.emb) := by
        rw [readCol_map]
        exact MatSmall.blockDiagonal (fun _ => s.raw_small _ _ _ _)
      exact (M.transform_small (depth_le i) (depth_le i) ht).mono
        (by linarith [M.large_delta, M.h.tiny_pos])
    · refine (Ported.mux (fun k => (hPort k).precomp arg) ?_).mono M.h.port_col
      intro x a' k' m' j' z' a k m j z
      change Matrix.blockDiagonal (fun j : M.J => clean j.2 (arg x))
        ((a',m',z'),j',k') ((a,m,z),j,k) = _
      by_cases hk : k' = k <;>
        simp [Matrix.blockDiagonal_apply, hk]
    · refine (M.readCol_near i c (fun k => hNear k (arg x))).mono le_rfl ?_
      have h : rate B ≤ (B.b : ℝ)^1000 := M.h.rate_b.trans (le_self_pow₀ bb_one (by decide))
      linarith only [mul_le_mul_of_nonneg_right h M.h.Dpos.le, M.large_delta_nonneg]

end Column
end Model
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Instructions.Stitch ===
set_option synthInstance.maxSize 1024 in
section


/-
# Moving the gauge from one island to the next

A key simplification: the stride and near-island locations let us replace the
pure exponential kernel by identity up to an archimedean error, good enough
at the reference place (there is no need for 2-adic inversion). At saving
places we still work with the pure kernel: it is harmless for port bounds since
it acts just on the slot/jet.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Instructions

open Probe MatrixApprox
open Real (exp log)

open Braid
open scoped Kronecker


namespace Model
variable {B : Board} (M : Model B)

section multiplex

variable {S J K : Type} [DecidableEq S] [Zero K]

/-- Multiplex controlled by `S`. -/
def mux (f : S → Matrix J J K) : Matrix (S × J) (S × J) K :=
  Matrix.reindex (Equiv.prodComm J S) (Equiv.prodComm J S) (Matrix.blockDiagonal f)

theorem mux_apply (f : S → Matrix J J K) (i j : S × J) :
    mux f i j = if i.1 = j.1 then f i.1 i.2 j.2 else 0 :=
  Matrix.blockDiagonal_apply f i.swap j.swap

end multiplex

/-- Jet transition gate from island number `n` to `n+1`. -/
def step : Matrix M.State M.State qbar :=
  mux (fun i => Kernel.raw (anchor B) M.P (M.β * M.C.wt i))

/-- Place-independent target after gauge change. -/
def jump : Matrix M.Mark M.Mark ℂ :=
  (1 : Matrix M.C.Labels M.C.Labels ℂ) ⊗ₖ (Kernel.raw (anchor B) M.P 0)

theorem step_height : SmallHeight (10 * M.D) M.step := by
  change MatHeight _ _
  refine M.h.kernel_height.restrict ?_
  intro _ i j
  rw [step, mux_apply]
  split
  · exact fun _ => ⟨⟨_, Nat.lt_succ_of_le (M.valid.wt_le i.1)⟩, _, _, rfl⟩
  · simp

def freq (i : M.C.S) : ℂ := (M.β : ℂ) * M.C.wt i

def radial (n : ℕ) : Coord M.State M.State ℂ :=
  Coord.diagonal (fun i => Complex.exp ((anchor B i.2.2 + n) * M.freq i.1))
    (fun _ => Complex.exp_ne_zero _)

def level (G : M.C.Basis) : Coord M.Mark M.State ℂ :=
  G.kronecker (Coord.refl ℂ M.J)

theorem gauge_factor (G : M.C.Basis) (n : ℕ) :
    M.gauge G n = (M.level G).comp (M.radial n) := by
  have he (j : M.J) : flat (M.β : ℂ) M.C.wt (anchor B j.2 + n) =
      Coord.diagonal (fun i => Complex.exp ((anchor B j.2 + n) * M.freq i))
      (fun _ => Complex.exp_ne_zero _) := by
    apply Coord.ext
    dsimp [flat, Coord.diagonal]
    congr 1
    funext i
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Nat.cast_add, freq]
    congr 1
    ring
  unfold gauge Columns.gauge level radial
  simp_rw [he]
  rw [Coord.kronecker_refl, Coord.blockDiagonal_comp, Coord.blockDiagonal_diagonal]

variable {e : qbar →+* ℂ}

theorem step_map (he : e M.β = M.β) :
    M.step.map e = mux (fun i => Kernel.raw (anchor B) M.P (M.freq i)) := by
  ext i j
  rw [Matrix.map_apply, step, mux_apply, mux_apply]
  split
  · rw [← Matrix.map_apply (f := e), Kernel.raw_map, map_mul, map_natCast, he, freq]
  · exact map_zero e

theorem step_small (he : e M.β = M.β) : MatSmall M.D (M.step.map e) := by
  rw [M.step_map he]
  exact (MatSmall.blockDiagonal
    (fun i => (M.h.kernel_approx (M.valid.wt_le i)).1)).reindex _ _

def twisted (i : M.C.S) : Matrix M.J M.J ℂ :=
  Kernel.twist (anchor B) M.P (M.freq i)
    (Kernel.raw (anchor B) M.P (M.freq i))

theorem radial_step (n : ℕ) (he : e M.β = M.β) :
    (M.radial (n+1)).change (M.radial n) (M.step.map e) = mux M.twisted := by
  rw [M.step_map he]
  ext ⟨i,j⟩ ⟨i',j'⟩
  unfold radial
  rw [Coord.diagonal_change_apply, mux_apply, mux_apply]
  dsimp only
  split
  next h =>
    subst i'
    rw [mul_right_comm, ← Complex.exp_neg, ← Complex.exp_add, twisted,
        Kernel.twist, Matrix.of_apply, Kernel.shift]
    push_cast
    congr 2
    ring
  · simp

theorem step_rank :
    ∑ _ : M.C.S, (10 * rate B * M.P) ≤ 10 * M.rank := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rank,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_mul, ← mul_div_assoc 10, le_div_iff₀ rate_pos]
  convert mul_le_mul_of_nonneg_left M.h.rate_sq
    (show 0 ≤ (Fintype.card M.C.S : ℝ) * 10 * M.P by positivity) using 1 <;> ring

theorem twisted_near :
    Near (10 * M.rank) (-(4 * rate B * M.D)) (mux M.twisted)
      ((1 : Matrix M.C.S M.C.S ℂ) ⊗ₖ (Kernel.raw (anchor B) M.P 0)) := by
  have he : ((1 : Matrix M.C.S M.C.S ℂ) ⊗ₖ (Kernel.raw (anchor B) M.P 0)) =
      mux (fun _ => Kernel.raw (anchor B) M.P 0) := by
    ext i j
    simp [mux_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [he]
  have h (i : M.C.S) :
      Near (10 * rate B * M.P) (-(4 * rate B * M.D))
        (M.twisted i) (Kernel.raw (anchor B) M.P 0) :=
    (M.h.kernel_approx (M.valid.wt_le i)).2
  exact ((Near.blockDiagonal h).reindex _ _).mono M.step_rank le_rfl

theorem step_near (n : ℕ) (he : e M.β = M.β) {G : M.C.Basis} (hG : G.Small (tiny B M.D)) :
    Near (100 * M.rank) (-(2 * rate B * M.D))
      (M.transform e G n (n+1) M.step) M.jump := by
  have hL : (M.level G).Small (tiny B M.D) := by
    rw [level, Coord.kronecker_refl]
    exact Coord.blockDiagonal_small fun _ => hG
  have h := M.twisted_near.change hL hL
  rw [level, Coord.kronecker_change, Coord.change_one, Coord.refl_change] at h
  rw [transform, M.gauge_factor, M.gauge_factor, Coord.comp_change, M.radial_step _ he]
  exact h.mono (by linarith [M.rank_pos]) (by
    linarith only [M.log_state, M.h.fee_tiny, M.h.tiny_D', M.h.rate_mul, M.h.D_one])

theorem jump_near : Near 0 (-(M.P : ℝ)) M.jump 1 := by
  apply MatSmall.near
  intro i j
  rw [Matrix.sub_apply, jump, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.one_apply]
  have h := Kernel.pure_small M.P M.h.far i.2 j.2
  rw [Matrix.sub_apply, Matrix.one_apply] at h
  by_cases hij : i.1 = j.1
  · simpa [Prod.ext_iff, hij] using h
  · simp [Prod.ext_iff, hij, (Real.exp_pos _).le]

theorem step_reference (n : ℕ) :
    Near (100 * M.rank) (-prec M.D)
      (M.transform refEmb M.basis n (n+1) M.step) 1 := by
  have h := (M.step_near n (e := refEmb) rfl M.basis_small).trans M.jump_near
  rw [add_zero] at h
  refine h.mono le_rfl ?_
  rw [← le_sub_iff_add_le]
  apply max_le
  · linarith only [M.h.rate_mul, M.h.prec_D, M.h.D_one]
  · linarith only [M.h.prec_P, M.h.prec_one]

variable {X : Type}

theorem jump_ports (pad : B.Pad) :
    M.Ports pad .back (100 * bandwidth B) (fun _ : X => M.jump) := by
  let v : Matrix (B.Slot × M.Spine) (B.Slot × M.Spine) ℂ :=
    Matrix.of fun i j => if i.2.2 = j.2.2 then
      Kernel.raw (anchor B) M.P 0 (i.2.1,i.1) (j.2.1,j.1) else 0
  simp only [Ports]
  refine (Ported.shift v ?_).mono ?_
  · rintro _ s' k' a' ⟨j',z'⟩ s k a ⟨j,z⟩
    change M.jump ((s',a',z'),j',k') ((s,a,z),j,k) = _
    rw [jump, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hz : z' = z <;> simp [hz,v]
  · have hb : (B.b : ℝ) ≤ bandwidth B := le_self_pow₀ bb_one (by decide)
    linarith [M.h.log_slot, M.h.b_large]

theorem runStep {n : ℕ} (hn : n < B.ib) :
    M.Runs .back n (n+1) (1 : X → Register B → ℂ) 100 := by
  have href : 0 ≤ M.refCost 100 := M.ref_delta.trans (M.refCost_mono
    (delta_le.trans (by norm_num)))
  have hlarge : 10 * M.D ≤ M.largeCost 100 := by
    unfold largeCost
    linarith [M.h.fee_D, M.h.D_one]
  refine ⟨fun _ => ?_, fun _ => M.step, M.step_height.const.mono hlarge,
    fun _ => ?_, fun s => ?_⟩
  · rw [Pi.one_apply, M.diag_one]
    exact MatSmall.one.mono href
  · rw [Pi.one_apply, M.diag_one]
    exact (M.step_reference n).mono le_rfl (by linarith)
  · refine ⟨fun _ => (M.transform_small hn.le hn (M.step_small s.fix)).mono ?_,
      _, M.jump_ports _, fun _ => (M.step_near n s.fix s.small).mono le_rfl ?_⟩
    · linarith [M.h.tiny_D, M.h.D_one]
    · linarith [M.h.rate_mul, M.h.D_one]

/- ### Compile the two rails -/

def rootPhase {n : ℕ} [NeZero n] (κ : (ZMod n)ˣ) (x : ZMod n) : ℂ :=
  ZMod.stdAddChar (κ.val * x)

theorem rootPhase_norm {n : ℕ} [NeZero n] (κ : (ZMod n)ˣ) (x : ZMod n) :
    ‖rootPhase κ x‖ = 1 := AddChar.norm_apply _ _

def query (i : B.Island) (x : B.Cell × B.I i → Fin B.U) (r : Register B) : ℂ :=
  ∏ j, rootPhase M.κ (r i j.1 j.2) ^ (x j).val

theorem query_eq (i : B.Island) (x : B.Cell × B.I i → Fin B.U) (r : Register B) :
    M.query i x r = ∏ c, colPhase M.κ i c (Function.curry x) (r i) := by
  rw [query, Fintype.prod_prod_type, Fintype.prod_prod_type, Finset.prod_comm]
  have h {T : Type} (s : Finset T) (f : T → ZMod B.n) :
      ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    classical
    induction s using Finset.induction_on <;> simp_all [AddChar.map_add_eq_mul]
  simp only [colPhase, Finset.mul_sum, Function.curry, rootPhase, h,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_left_comm]

theorem rootPhase_inj {n : ℕ} [NeZero n] (κ : (ZMod n)ˣ) : Function.Injective (rootPhase κ) :=
  fun _ _ h => κ.isUnit.mul_right_inj.mp (ZMod.injective_stdAddChar h)

theorem runQuery (i : B.Island) (f : X → B.Cell × B.I i → Fin B.U) :
    M.Runs (route i) (depth i) (depth i) (fun x => M.query i (f x)) 2 := by
  let arg x := Function.curry (f x)
  let inst c x (r : Register B) := colPhase M.κ i c (arg x) (r i)
  have e : (fun x => M.query i (f x)) = ∏ c, inst c := by
    funext x r
    simp [Finset.prod_apply, query_eq, inst, arg]
  rw [e]
  refine (Runs.prod (fun c => M.runCol i c arg) Finset.univ).mono ?_
  rw [Finset.card_univ, Fintype.card_fin, mul_comm, M.h.delta_col]
  linarith [delta_le (B := B)]

def valsA (r : Register B) (j : B.Ia) := r none j.1 j.2
def valsB (r : Register B) (j : B.Ib) := r (some j.1) j.2.1 j.2.2

def phaseA (x : B.RailA) (r : Register B) : ℂ :=
  ∏ j, rootPhase M.κ (valsA r j) ^ (x j).val

def phaseB (x : B.RailB) (r : Register B) : ℂ :=
  ∏ j, rootPhase M.κ (valsB r j) ^ (x j).val

theorem runA : M.Runs .front 0 0 M.phaseA (cap B) :=
  (M.runQuery none (fun x => x)).mono (by unfold cap; nlinarith [M.h.s_large])

theorem runB : M.Runs .back 0 B.ib M.phaseB (cap B) := by
  let arg (i : Fin B.ib) (x : B.RailB) := fun j => x ⟨i,j⟩
  let inst i x := M.query (some i) (arg i x)
  have e : M.phaseB = ∏ i, inst i := by
    funext x r
    rw [phaseB, Fintype.prod_sigma, Finset.prod_apply, Finset.prod_apply]
    rfl
  have h (i : Fin B.ib) : M.Runs .back i.val (i.val+1) (inst i) (2+100) := by
    rw [← mul_one (inst i)]
    exact Runs.mul (M.runQuery (some i) (arg i)) (M.runStep i.isLt)
  rw [e]
  apply (Runs.chain h).mono
  have hib : (B.ib : ℝ) ≤ B.s := by exact_mod_cast M.h.ib_le
  unfold cap
  nlinarith [M.h.s_large, delta_le (B := B)]

end Model
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Instructions.Obstruction ===
set_option synthInstance.maxSize 1024 in
section


/-
# Column obstruction

A column instance gives two arithmetic gates. Applying the readout obstruction
completes this part of the exponential argument.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe Braid Readout MatrixApprox


namespace Model
variable {B : Board} (M : Model B)

abbrev Raw := Matrix M.State M.State qbar
abbrev Gate := Matrix M.Mark M.Mark ℂ

theorem rank_le :
    cap B * M.rank ≤ (B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State := by
  rw [rank, ← mul_div_assoc, Nat.card_eq_fintype_card, zpow_neg,
      zpow_ofNat, inv_mul_eq_div, div_le_div_iff₀ rate_pos (pow_pos bs_pos _),
      mul_comm (cap B), mul_assoc, cap, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bs_one (by decide)) (Nat.cast_nonneg _)

theorem refCost_le :
    M.refCost (cap B) - prec M.D ≤ -(M.D ^ (0.9 : ℝ)) := by
  rw [refCost, share, ← div_div, mul_div_cancel₀ _ cap_pos.ne']
  linarith [M.h.prec_lower, M.h.fee_one]

theorem largeCost_le :
    M.largeCost (cap B) ≤ (B.s : ℝ)^100 * M.D :=
  sub_le_self _ (zero_le_one.trans M.h.fee_one) |>.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ bs_one (by decide)) M.h.Dpos.le)

/- ### The reference labeling -/

def glue (a : B.Ia → ZMod B.n) (b : B.Ib → ZMod B.n) : Register B
  | none, c, i => a (c,i)
  | some j, c, i => b ⟨j,c,i⟩

theorem glue_vals (r : Register B) : glue (valsA r) (valsB r) = r := by
  funext i
  cases i <;> rfl

def group {t : ℕ} (e : B.Slot → B.Sig ≃ Register B × Fin t) :
    M.Mark ≃ Slots B (M.C.Aux × M.C.Spine × M.J × Fin t) where
  toFun
    | ((s,a,z),j) =>
      let r := e j.2 s
      (valsA r.1, valsB r.1, a, z, j, r.2)
  invFun
    | (x,y,a,z,j,u) => (((e j.2).symm (glue x y, u), a, z), j)
  left_inv := by
    rintro ⟨⟨s,a,z⟩, j⟩
    simp [glue_vals]
  right_inv := by
    rintro ⟨x,y,a,z,j,u⟩
    simp
    exact ⟨rfl,rfl⟩

def rename {T : Type} [Fintype T] (e : M.Mark ≃ T) (G : M.C.Basis) (n : ℕ) :
    Coord T M.State ℂ := (Coord.perm ℂ e).comp (M.gauge G n)

def refNear (n : ℕ) (A : M.Raw) (f : Register B → ℂ) : Prop :=
  Near (cap B * M.rank) (M.refCost (cap B) - prec M.D)
    (M.transform refEmb M.basis 0 n A) (M.diag f)

theorem ref_rename {T : Type} [Fintype T] [DecidableEq T] (e : M.Mark ≃ T)
    {n : ℕ} {A : M.Raw} {f : Register B → ℂ} (h : M.refNear n A f)
    {d : T → ℂ} (hd : ∀ m, f (M.visible m) = d (e m)) :
    Near ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State) (-(M.D ^ (0.9 : ℝ)))
      ((M.rename e M.basis n).change (M.rename e M.basis 0) (A.map refEmb))
      (Matrix.diagonal d) := by
  have he : Matrix.reindex e e (M.diag f) = Matrix.diagonal d := by
    ext
    simp [diag, Matrix.diagonal_apply, hd]
  rw [← he, rename, rename, Coord.comp_change, Coord.perm_change]
  exact (Near.reindex h e e).mono M.rank_le M.refCost_le

theorem reference {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : ∀ x, M.refNear 0 (A x) (M.phaseA x))
    (hc : ∀ y, M.refNear B.ib (C y) (M.phaseB y)) :
    Reference B (rootPhase M.κ) M.D
      (fun x => (A x).map refEmb) (fun y => (C y).map refEmb) := by
  obtain ⟨t, _, he⟩ := M.uniform
  choose e he using he
  have hr (m : M.Mark) : M.visible m = (e m.2.2 m.1.1).1 :=
    funext fun i => (he _ _ i).symm
  let g := M.rename (M.group e) M.basis
  refine ⟨_, inferInstance, inferInstance, g 0, g 0, g B.ib,
    fun x => M.ref_rename _ (ha x) ?_, fun y => M.ref_rename _ (hc y) ?_⟩
  all_goals intro m; rw [hr]; rfl

/- ### Save transfer -/

def saving (s : M.Save) {X : Type} (mode : Mode) (n : ℕ)
    (A : X → M.Raw) : Prop :=
  (∀ x, MatSmall (M.largeCost (cap B)) (M.transform s.emb s.basis 0 n (A x))) ∧
  ∃ clean : X → M.Gate,
    M.Ports s.pad mode (cap B * bandwidth B) clean ∧
    ∀ x, Near (cap B * M.rank) (M.largeCost (cap B) - rate B * M.D)
      (M.transform s.emb s.basis 0 n (A x)) (clean x)

theorem untransform_small (s : M.Save) {n : ℕ} (hn : n ≤ B.ib)
    {A : M.Raw}
    (h : MatSmall (M.largeCost (cap B)) (M.transform s.emb s.basis 0 n A)) :
    MatSmall ((B.s : ℝ)^200 * M.D) (A.map s.emb) := by
  have h' := h.change (M.gauge_small s.small hn).symm
    (M.gauge_small s.small (Nat.zero_le _)).symm
  rw [transform, Coord.symm_change_change] at h'
  refine h'.mono ?_
  unfold largeCost
  linarith only [M.log_mark, M.h.tiny_D, M.h.fee_D, M.h.D_one,
    mul_le_mul_of_nonneg_right M.h.cap_extra M.h.Dpos.le]

def renamed (s : M.Save) := M.rename M.shuffle s.basis

theorem untransform_near (s : M.Save) {n : ℕ} (hn : n ≤ B.ib)
    {A : M.Raw} {C : M.Gate}
    (h : Near (cap B * M.rank) (M.largeCost (cap B) - rate B * M.D)
      (M.transform s.emb s.basis 0 n A) C) :
    Near ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State)
      (-((B.s : ℝ)^2000000 * M.D))
      (A.map s.emb)
      ((M.renamed s n).inv * M.relabel C * (M.renamed s 0).mat) := by
  have h' := h.change (M.gauge_small s.small hn).symm
    (M.gauge_small s.small (Nat.zero_le _)).symm
  rw [transform, Coord.symm_change_change] at h'
  have eq : (M.gauge s.basis n).symm.change (M.gauge s.basis 0).symm C =
      (M.renamed s n).symm.change (M.renamed s 0).symm (M.relabel C) := by
    rw [← Coord.change_eq_iff]
    unfold renamed rename
    rw [Coord.comp_change, Coord.change_symm_change, Coord.perm_change]
    rfl
  rw [eq] at h'
  refine h'.mono M.rank_le ?_
  unfold largeCost
  linarith only [M.log_mark, M.h.tiny_D, M.h.fee_D, M.h.D_one,
    mul_le_mul_of_nonneg_right M.h.margin M.h.Dpos.le]

theorem save (s : M.Save) (hs : B.Masked s.pad)
    {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : M.saving s .front 0 A)
    (hc : M.saving s .back B.ib C) :
    Readout.Save B M.D
      (fun x => (A x).map s.emb) (fun y => (C y).map s.emb) := by
  obtain ⟨mask, hv, hf, hb⟩ := hs
  obtain ⟨ha, a, pa, ra⟩ := ha
  obtain ⟨hc, c, pc, rc⟩ := hc
  have hz := Nat.zero_le B.ib
  refine ⟨fun x => M.untransform_small s hz (ha x),
    fun y => M.untransform_small s le_rfl (hc y),
    B.Sig, M.Aux, M.Spine, B.Slot, inferInstance, inferInstance, inferInstance,
    Prod.fst, mask, M.h.logCard_sig, ?_, hv,
    fun x => M.relabel (a x), fun y => M.relabel (c y),
    M.renamed s 0, M.renamed s 0, M.renamed s B.ib, ?_, ?_,
    fun x => M.untransform_near s hz (ra x),
    fun y => M.untransform_near s le_rfl (rc y)⟩
  · rw [logCard_prod]
    exact (add_le_add le_rfl M.valid.aux_size).trans M.h.memory_last
  · simp only [Ports] at pa
    exact (pa.mono M.h.port_last).relax (fun _ _ h => h)
      (fun _ _ _ h => hf _ _ _ h)
  · simp only [Ports] at pc
    exact (pc.mono M.h.port_last).relax (fun _ _ h => h)
      (fun _ _ _ h => funext fun i => funext fun k => hb i k _ _ h)

theorem save_often {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : ∀ s, M.saving s .front 0 A) (hc : ∀ s, M.saving s .back B.ib C) :
    Arith.Often (1 / B.s) (fun σ => Readout.Save B M.D
      (fun x => (A x).map (fun z => (σ z : ℂ))) (fun y => (C y).map (fun z => (σ z : ℂ)))) := by
  refine M.valid.saving.mono le_rfl ?_
  rintro σ ⟨hfix, hraw, pad, G, hp, hg, hcol⟩
  let s : M.Save :=
    ⟨refEmb.comp σ.toRingEquiv.toRingHom, G, pad,
      congrArg (fun z : qbar => (z : ℂ)) hfix, hg, hraw, hcol⟩
  exact M.save s hp (ha s) (hc s)

theorem size : logCard M.State ≤ M.D ^ (0.0001 : ℝ) := by
  rw [logCard, Nat.card_eq_fintype_card, ← fee]
  linarith [M.log_state]

end Model

open Filter Model

theorem NoColumn.assemblyStep (stop : Readout.NoApprox) : NoColumn := by
  unfold Readout.NoApprox at stop
  unfold NoColumn
  filter_upwards [stop, eventually_ge_atTop 10000] with s hs hsize
  rintro B rfl hB β w
  have large : Large B := ⟨hB, by exact_mod_cast hsize⟩
  have hu := eventually_all.mpr (fun κ : (ZMod B.n)ˣ =>
    hs B rfl hB _ (rootPhase_inj κ) (rootPhase_norm κ))
  filter_upwards [hu, large.ready β w] with D hd hr
  intro C hv
  obtain ⟨P,hp⟩ := hr
  obtain ⟨pad,κ,G,h1,h2,h3⟩ := hv.reference
  let M : Model B := ⟨β,w,D,P,hp,C,hv,pad,κ,G,h1,h2,h3⟩
  obtain ⟨_,a,ha,ra,sa⟩ := M.runA
  obtain ⟨_,b,hb,rb,sb⟩ := M.runB
  have : NeZero P := M.nz_P
  exact hd M.κ M.State M.size a b
    (ha.mono M.largeCost_le).affineHeight_le
    (hb.mono M.largeCost_le).affineHeight_le
    (M.reference ra rb)
    (M.save_often sa sb)

end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end

theorem OMA.solution : OMA.R_oeis_a019609_R1_H1_R1_H3_R1_H3_R1.H3 :=
  fun hNB =>
    OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assemblyStep
      (OAI.NumberTheory.Transcendence.Exponential.Readout.assemblyStepReadout hNB)
