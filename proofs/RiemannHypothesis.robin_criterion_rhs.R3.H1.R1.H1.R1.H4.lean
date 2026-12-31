import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R3_H1_R1_H1_R1

-- Credit: @s618392
-- The statement of RiemannHypothesis.robin_criterion_rhs.R3.H1.R1.H1.R1.H4 is word for word the statement of ERH.extended_riemann_hypothesis.R1.H2.R4.H2.R1.H2.R2.H1.R1.H4;
-- the merged proof of that step (by @laurilehtinen) is reused here with only the names changed.

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Kernel ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate
variable {v : ℝ}
def density (v x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * v)) / Real.sqrt (2 * π * v)
lemma density_nonneg (v x : ℝ) : 0 ≤ density v x := by
  unfold density
  positivity
lemma continuous_density (v : ℝ) : Continuous (density v) := by
  unfold density
  fun_prop
lemma integral_density (hv : 0 < v) : ∫ x, density v x = 1 := by
  unfold density
  rw [integral_div,
    show (fun x => Real.exp (-x ^ 2 / (2 * v))) =
      (fun x => Real.exp (-(1 / (2 * v)) * x ^ 2)) by funext; congr 1; ring,
    integral_gaussian, show π / (1 / (2 * v)) = 2 * π * v by field_simp,
    div_self (by positivity)]
lemma integrable_density (hv : 0 < v) : Integrable (density v) := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans (integral_density hv))
lemma density_le_exp (hv : 1 ≤ v) (x : ℝ) :
    density v x ≤ Real.exp (-x ^ 2 / (2 * v)) := by
  apply div_le_self (by positivity)
  rw [Real.one_le_sqrt]
  nlinarith [Real.two_le_pi]
lemma density_le_one (hv : 1 ≤ v) (x : ℝ) : density v x ≤ 1 := by
  refine (density_le_exp hv x).trans ?_
  exact Real.exp_le_one_iff.mpr <|
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by linarith)
def kernel (v t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((z - 1) * t + (v : ℂ) / 2 * (z - 1) ^ 2)
lemma differentiable_kernel (v t : ℝ) : Differentiable ℂ (kernel v t) := by
  unfold kernel
  fun_prop
lemma norm_kernel (v t : ℝ) (z : ℂ) :
    ‖kernel v t z‖ = Real.exp ((z.re - 1) * t +
      v / 2 * ((z.re - 1) ^ 2 - z.im ^ 2)) := by
  simp [kernel, Complex.norm_exp, pow_two]
open Complex (I)
private lemma normalization (hv : 0 < v) :
    ((π : ℂ) / -(- (v : ℂ) / 2)) ^ ((1 : ℂ) / 2) =
      (2 * π : ℂ) / Real.sqrt (2 * π * v) := by
  have h : Real.sqrt (π / -(-v / 2)) = (2 * π) / Real.sqrt (2 * π * v) := by
    rw [show π / -(-v / 2) = (2 * π) ^ 2 / (2 * π * v) by field_simp,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs := congrArg Complex.ofReal h
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by rw [neg_div, neg_neg]; positivity)] at hs
  push_cast at hs
  exact hs
lemma inversion (hv : 0 < v) (t x : ℝ) :
    (∫ y : ℝ, Complex.exp ((1 - (2 + y * I)) * x) * kernel v t (2 + y * I)) =
      (2 * π : ℂ) * density v (x - t) := by
  have hexp (y : ℝ) :
      Complex.exp ((1 - (2 + y * I)) * x) * kernel v t (2 + y * I) =
        Complex.exp ((-(v : ℂ) / 2) * y ^ 2 +
          ((t : ℂ) - x + v) * I * y + ((t : ℂ) - x + (v : ℂ) / 2)) := by
    rw [kernel, ← Complex.exp_add]
    congr 1
    linear_combination (v : ℂ) / 2 * (y : ℂ) ^ 2 * Complex.I_sq
  simp_rw [hexp]
  rw [integral_cexp_quadratic (by simp; linarith), normalization hv, density]
  push_cast
  rw [mul_pow, Complex.I_sq, div_mul_eq_mul_div, mul_div_assoc]
  congr 3
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp
  ring
def weight (b v x : ℝ) : ℝ := ∫ y in (0 : ℝ)..b, density v (x - y)
lemma weight_nonneg {b : ℝ} (hb : 0 ≤ b) (v x : ℝ) : 0 ≤ weight b v x :=
  intervalIntegral.integral_nonneg hb (fun _ _ => density_nonneg _ _)
lemma weight_eq (b v x : ℝ) :
    weight b v x = ∫ y in x - b..x, density v y := by
  simp [weight]
lemma weight_lipschitz (hv : 1 ≤ v) (b x y : ℝ) :
    |weight b v x - weight b v y| ≤ |x - y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this y x (le_of_not_ge h)
  have hi := (continuous_density v).intervalIntegrable (μ := volume)
  have bound {s t : ℝ} (hst : s ≤ t) :
      (∫ u in s..t, density v u) ∈ Icc 0 (t - s) := by
    refine ⟨intervalIntegral.integral_nonneg hst (fun _ _ => density_nonneg _ _), ?_⟩
    simpa using intervalIntegral.integral_mono_on hst (hi _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun _ _ => density_le_one hv _)
  rw [weight_eq, weight_eq,
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
    abs_of_nonpos (sub_nonpos.mpr h)]
  obtain ⟨h₁, h₂⟩ := bound h
  obtain ⟨h₃, h₄⟩ := bound (sub_le_sub_right h b)
  rw [abs_le]
  constructor <;> linarith
lemma weight_periodic_sum {b : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (x : ℝ) (s : Finset ℤ) :
    ∑ k ∈ s, weight b v (x + k * b) ≤ 1 := by
  let I (k : ℤ) := Ioc (x + k * b - b) (x + k * b)
  have hw (k : ℤ) : weight b v (x + k * b) = ∫ y in I k, density v y := by
    rw [weight_eq, intervalIntegral.integral_of_le (sub_le_self _ hb)]
  have hd {i j : ℤ} (hij : i < j) : Disjoint (I i) (I j) := by
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    linarith [hyi.2, hyj.1, mul_le_mul_of_nonneg_right h hb]
  have hi := integrable_density hv
  simp_rw [hw]
  rw [← integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) ?_
      (fun _ _ => hi.integrableOn), ← integral_density hv]
  · exact setIntegral_le_integral hi (Eventually.of_forall (density_nonneg v))
  · intro i _ j _ hij
    exact (lt_or_gt_of_ne hij).elim hd fun h => (hd h).symm
def intervalFactor (b : ℝ) (z : ℂ) : ℂ := ∫ y : ℝ in 0..b, Complex.exp ((z - 1) * y)
lemma intervalFactor_one (b : ℝ) : intervalFactor b 1 = b := by
  simp [intervalFactor]
lemma intervalFactor_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.re < 1) :
    intervalFactor b z ≠ 0 := by
  have h : z - 1 ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e] at hz; simp at hz)
  rw [intervalFactor, integral_exp_mul_complex h, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]
  refine div_ne_zero (sub_ne_zero.mpr ?_) h
  have hlt : ‖Complex.exp ((z - 1) * b)‖ < 1 := by
    simpa [Complex.norm_exp] using mul_neg_of_neg_of_pos (sub_neg.mpr hz) hb
  intro e
  simp [e] at hlt
lemma intervalFactor_conj {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    intervalFactor b (conj z) = conj (intervalFactor b z) := by
  simp [intervalFactor, intervalIntegral.integral_of_le hb, ← integral_conj, ← Complex.exp_conj]
lemma intervalFactor_pos {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.im = 0) :
    0 < (intervalFactor b z).re := by
  change 0 < Complex.reCLM (intervalFactor b z)
  rw [intervalFactor, ← Complex.reCLM.intervalIntegral_comp_comm]
  · apply intervalIntegral.integral_pos hb (by fun_prop)
    · intro x _
      simpa [Complex.exp_re, hz] using (Real.exp_pos ((z.re - 1) * x)).le
    · exact ⟨0, left_mem_Icc.mpr hb.le, by simp⟩
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
lemma integral_residue_kernel (b v t : ℝ) (z r : ℂ) :
    ∫ y in (0 : ℝ)..b, (r * kernel v (t + y) z).re =
      (r * intervalFactor b z * kernel v t z).re := by
  change ∫ y in (0 : ℝ)..b, Complex.reCLM (r * kernel v (t + y) z) =
    Complex.reCLM (r * intervalFactor b z * kernel v t z)
  rw [Complex.reCLM.intervalIntegral_comp_comm]
  · congr 1
    rw [intervalFactor, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [kernel, kernel, mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
    ring_nf
  · refine Continuous.intervalIntegrable ?_ _ _
    unfold kernel
    fun_prop
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Bounds ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate
def err (δ T : ℝ) : ℝ := Real.exp ((-1 / 2 + 3 * δ) * T)
lemma err_nonneg (δ T : ℝ) : 0 ≤ err δ T := (Real.exp_pos _).le
structure Window (δ c T t : ℝ) : Prop where
  pos : 0 < δ
  small : δ < 1 / 1000
  cpos : 0 < c
  narrow : c ≤ δ ^ 2 / 10 ^ 12
  large : 2 ≤ c * T
  near : |t - T| ≤ 2 * δ * T
namespace Window
variable {δ c T t : ℝ} (h : Window δ c T t)
include h
lemma Tpos : 0 < T :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h.large) h.cpos.le
lemma tpos : 0 < t := by
  nlinarith [h.small, h.Tpos, (abs_le.mp h.near).1]
lemma t_le : t ≤ 3 / 2 * T := by
  nlinarith [h.small, h.Tpos, (abs_le.mp h.near).2]
lemma thin : c ≤ δ := by nlinarith [h.narrow, h.pos, h.small]
lemma var_pos : 0 < c * T := mul_pos h.cpos h.Tpos
lemma density_tail (x : ℝ) (hx : δ * T / 20000 ≤ |x - t|) :
    density (c * T) (x - t) ≤ Real.exp (-x) * err δ T := by
  have hd : 0 ≤ δ * T := mul_nonneg h.pos.le h.Tpos.le
  have ha : 32 * c * T ^ 2 ≤ (x - t) ^ 2 := calc
    _ ≤ (δ * T / 20000) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right h.narrow (sq_nonneg T),
        mul_nonneg h.cpos.le (sq_nonneg T)]
    _ ≤ _ := by simpa using pow_le_pow_left₀ (by positivity) hx 2
  refine (density_le_exp (by linarith [h.large]) _).trans ?_
  rw [err, ← Real.exp_add, Real.exp_le_exp,
    div_le_iff₀ (mul_pos (by norm_num) h.var_pos)]
  have hc : c ≤ 1 := by linarith [h.thin, h.small]
  linarith only [ha, sq_nonneg (x - t - 2 * c * T),
    mul_le_mul_of_nonneg_left h.t_le h.var_pos.le,
    mul_le_mul_of_nonneg_right hc (mul_nonneg h.cpos.le (sq_nonneg T)),
    mul_nonneg hd h.var_pos.le, mul_nonneg h.cpos.le (sq_nonneg T)]
lemma left {z : ℂ} (hz : z.re ∈ Icc (1 / 2) (1 / 2 + δ)) :
    ‖kernel (c * T) t z‖ ≤ err δ T := by
  have hs : (z.re - 1) ^ 2 - z.im ^ 2 ≤ 1 := by
    nlinarith [hz.1, hz.2, h.small, sq_nonneg z.im]
  rw [norm_kernel, err, Real.exp_le_exp]
  linarith only [
    mul_le_mul_of_nonneg_left hs h.var_pos.le,
    mul_le_mul_of_nonneg_right h.thin h.Tpos.le,
    mul_le_mul_of_nonneg_right hz.2 h.tpos.le,
    mul_le_mul_of_nonneg_left h.t_le h.pos.le, (abs_le.mp h.near).1]
lemma high {z : ℂ} (hz : z.re ∈ Icc (1 / 2) 2) (hi : 32 ≤ c * z.im ^ 2) :
    ‖kernel (c * T) t z‖ ≤ err δ T * Real.exp (-(1 / 2) * z.im ^ 2) := by
  have hs : (z.re - 1) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  rw [norm_kernel, err, ← Real.exp_add, Real.exp_le_exp]
  linarith only [
    mul_le_mul_of_nonneg_left hs h.var_pos.le,
    mul_le_mul_of_nonneg_right h.thin h.Tpos.le,
    mul_le_mul_of_nonneg_right hz.2 h.tpos.le,
    h.t_le,
    mul_le_mul_of_nonneg_right h.large (sq_nonneg z.im),
    mul_le_mul_of_nonneg_right hi h.Tpos.le,
    h.Tpos, mul_pos h.pos h.Tpos]
end Window
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Mellin ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate
open Complex (I)
def vertical (f : ℂ → ℂ) : ℂ := (∫ y : ℝ, f (2 + y * I)) / (2 * π)
lemma integrable_norm_kernel {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Integrable (fun y : ℝ => ‖kernel v t (2 + y * I)‖) := by
  have he (y : ℝ) : ‖kernel v t (2 + y * I)‖ =
      Real.exp (t + v / 2) * Real.exp (-(v / 2) * y ^ 2) := by
    rw [norm_kernel, ← Real.exp_add]
    congr 1
    simp
    ring
  simp_rw [he]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
def AtTwo (F : ℂ → ℂ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ z : ℂ, z.re = 2 →
    HasSum (fun p => w p * Complex.exp ((1 - z) * Real.log p.val)) (F z)
def massTwo (w : Nat.Primes → ℝ) : ℝ :=
  ∑' p, |w p| * Real.exp (-Real.log p.val)
lemma massTwo_nonneg (w : Nat.Primes → ℝ) : 0 ≤ massTwo w :=
  tsum_nonneg (fun _ => by positivity)
variable {F : ℂ → ℂ} {w : Nat.Primes → ℝ}
private lemma norm_term (p : Nat.Primes) {z : ℂ} (hz : z.re = 2) :
    ‖(w p : ℂ) * Complex.exp ((1 - z) * Real.log p.val)‖ =
      |w p| * Real.exp (-Real.log p.val) := by
  generalize Real.log p.val = x
  norm_num [Complex.norm_exp, hz]
lemma AtTwo.mass (h : AtTwo F w) :
    HasSum (fun p => |w p| * Real.exp (-Real.log p.val)) (massTwo w) := by
  have hs := (h 2 (by norm_num)).summable.norm
  exact (hs.congr fun p => norm_term p (by norm_num)).hasSum
lemma AtTwo.bound (h : AtTwo F w) {z : ℂ} (hz : z.re = 2) :
    ‖F z‖ ≤ massTwo w :=
  (h z hz).norm_le_of_bounded h.mass fun p => (norm_term p hz).le
lemma AtTwo.hasSum_density (h : AtTwo F w) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasSum (fun p => w p * density v (Real.log p.val - t))
      (vertical (fun z => F z * kernel v t z)).re := by
  have rz (y : ℝ) : (2 + y * I).re = 2 := by simp
  have hs : HasSum
      (fun p : Nat.Primes => ∫ y : ℝ,
        (w p : ℂ) * Complex.exp ((1 - (2 + y * I)) * Real.log p.val) *
          kernel v t (2 + y * I))
      (∫ y : ℝ, F (2 + y * I) * kernel v t (2 + y * I)) := by
    apply hasSum_integral_of_dominated_convergence
      (fun p (y : ℝ) => |w p| * Real.exp (-Real.log p.val) * ‖kernel v t (2 + y * I)‖)
    · intro p
      unfold kernel
      fun_prop
    · intro p
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul, norm_term _ (rz y)]
    · exact Eventually.of_forall fun _ => h.mass.summable.mul_right _
    · simp_rw [tsum_mul_right]
      exact (integrable_norm_kernel hv t).const_mul _
    · exact Eventually.of_forall fun y => (h _ (rz y)).mul_right _
  refine (Complex.hasSum_re (hs.div_const (2 * π))).congr_fun fun p => ?_
  simp_rw [mul_assoc, integral_const_mul, inversion hv]
  rw [mul_left_comm, mul_div_cancel_left₀ _
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
lemma AtTwo.integrable_vertical (h : AtTwo F w) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Integrable (fun y : ℝ => F (2 + y * I) * kernel v t (2 + y * I)) := by
  have hc : Continuous (fun y : ℝ => F (2 + y * I)) := by
    have he (y : ℝ) := (h (2 + y * I) (by simp)).tsum_eq
    simp_rw [← he]
    exact continuous_tsum (fun _ => by fun_prop) h.mass.summable
      (fun p y => (norm_term p (by simp)).le)
  refine ((integrable_norm_kernel hv t).const_mul (massTwo w)).mono' ?_ ?_
  · unfold kernel
    exact (hc.mul (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h.bound (by simp)) (norm_nonneg _)
lemma AtTwo.vertical_le (h : AtTwo F w) {v t E : ℝ}
    (hv : 0 < v) (hE : 0 ≤ E) (s : Finset Nat.Primes)
    (hout : ∀ p ∉ s, density v (Real.log p.val - t) ≤ Real.exp (-Real.log p.val) * E) :
    (vertical (fun z => F z * kernel v t z)).re ≤
      (∑ p ∈ s, w p * density v (Real.log p.val - t)) + massTwo w * E := by
  let f (p : Nat.Primes) := w p * density v (Real.log p.val - t)
  have hs : HasSum (fun p => if p ∈ s then f p else 0) (∑ p ∈ s, f p) := by
    rw [show ∑ p ∈ s, f p = ∑ p ∈ s, if p ∈ s then f p else 0 from
      Finset.sum_congr rfl (fun _ hp => (if_pos hp).symm)]
    exact hasSum_sum_of_ne_finset_zero (fun _ hp => if_neg hp)
  refine hasSum_le ?_ (h.hasSum_density hv t) (hs.add (h.mass.mul_right E))
  intro p
  split
  · exact le_add_of_nonneg_right (by positivity)
  · rename_i hp
    rw [zero_add, mul_assoc]
    exact mul_le_mul (le_abs_self _) (hout p hp) (density_nonneg _ _) (abs_nonneg _)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Spec ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter
open scoped Topology ComplexConjugate
def Explicit {G : Type} (w : G → Nat.Primes → ℝ) (r : G → ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 1000 →
    ∀ ρ : ℂ, 1 / 2 + 10 * δ < ρ.re → ρ.re < 1 → (∃ g, r g ρ ≠ 0) →
    ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ),
    ∃ S : Finset ℂ, ρ ∈ S ∧
      (∀ z ∈ S, conj z ∈ S) ∧
      (∀ z ∈ S, 1 / 2 < z.re ∧ z.re < 1) ∧
      (∀ z ∈ S, ∃ g, r g z ≠ 0) ∧
      ∀ b : ℝ, 0 < b →
      ∃ A : ℂ → ℂ, (∀ z ∈ S, A z ≠ 0) ∧
        (∀ z ∈ S, A (conj z) = conj (A z)) ∧
        (∀ z ∈ S, z.im = 0 → 0 < (A z).re) ∧
        ∀ᶠ T : ℝ in atTop, ∃ W : ℝ → ℝ,
          (∀ x, 0 ≤ W x) ∧
          (∀ x y, W x ≤ W y + |x - y|) ∧
          (∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * b) ≤ 1) ∧
          ∀ g : G, ∀ u R : ℝ, |u| ≤ δ * T → δ * T / 10000 ≤ R →
            b * (r g 1).re +
                ∑ z ∈ S, (r g z * A z * Complex.exp
                  ((z - 1) * ((T : ℂ) - u) + (c : ℂ) * T / 2 * (z - 1) ^ 2)).re
              - Real.exp ((-1 / 2 + 5 * δ) * T) ≤
            ∑' p : Nat.Primes, w g p * (if |Real.log p.val - T + u| ≤ R then
              W (Real.log p.val - T + u) else 0)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Choice ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open Finset Real
variable {ι κ τ : Type*}
private theorem potential_step (T : Finset τ) (u x : τ → ℝ) {M : ℝ} (hM : M ≤ 1)
    (hx : ∀ t ∈ T, |x t| ≤ M) (h : ∑ t ∈ T, exp (u t) * x t ≤ 0) :
    ∑ t ∈ T, exp (x t + u t) ≤ (∑ t ∈ T, exp (u t)) * exp (M ^ 2) := by
  calc
    _ ≤ ∑ t ∈ T, exp (u t) * (exp (M ^ 2) + x t) := by
      apply sum_le_sum
      intro t ht
      rw [add_comm, exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have hs : x t ^ 2 ≤ M ^ 2 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hx t ht) 2
      have hb := (abs_le.mp (abs_exp_sub_one_sub_id_le ((hx t ht).trans hM))).2
      linarith [add_one_le_exp (M ^ 2)]
    _ ≤ _ := by
      simp_rw [mul_add]
      rwa [sum_add_distrib, ← sum_mul, add_le_iff_nonpos_right]
private theorem potential (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (loss : ι → κ → τ → ℝ) {M : ℝ} (hM : M ≤ 1)
    (hx : ∀ i, ∀ k ∈ K, ∀ t ∈ T, |loss i k t| ≤ M)
    (hresp : ∀ i (w : τ → ℝ), (∀ t, 0 ≤ w t) →
      ∃ k ∈ K, ∑ t ∈ T, w t * loss i k t ≤ 0)
    (I : Finset ι) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧
      ∑ t ∈ T, exp (∑ i ∈ I, loss i (a i) t) ≤ T.card * exp (I.card * M ^ 2) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨k, hk⟩ := hK
    exact ⟨fun _ ↦ k, fun _ ↦ hk, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨a, ha, h⟩ := ih
    let u t := ∑ j ∈ I, loss j (a j) t
    obtain ⟨k, hk, hresp'⟩ := hresp i (fun t ↦ exp (u t)) (fun _ ↦ (exp_pos _).le)
    let a' j := if j = i then k else a j
    refine ⟨a', ?_, ?_⟩
    · intro j
      dsimp [a']
      split
      · exact hk
      · exact ha j
    · have hsum (t : τ) :
          ∑ j ∈ insert i I, loss j (a' j) t = loss i k t + u t := by
        rw [sum_insert hi, show a' i = k by simp [a'], add_right_inj]
        refine sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := by rintro rfl; exact hi hj
        simp [a', hji]
      simp only [hsum, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul, exp_add, ← mul_assoc]
      apply (potential_step T u (loss i k) hM (hx i k hk) hresp').trans
      exact mul_le_mul_of_nonneg_right h (exp_pos _).le
private theorem average_le (K : Finset κ) {p f : κ → ℝ} {y : ℝ}
    (hp : ∀ k ∈ K, 0 ≤ p k) (hprob : ∑ k ∈ K, p k ≤ 1) (hy : 0 ≤ y)
    (hf : ∀ k ∈ K, f k ≤ y) :
    ∑ k ∈ K, p k * f k ≤ y :=
  calc
    _ ≤ ∑ k ∈ K, p k * y :=
      sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hf k hk) (hp k hk)
    _ ≤ y := by rw [← sum_mul]; exact mul_le_of_le_one_left hy hprob
theorem choose_options [Fintype ι] (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (score : ι → κ → τ → ℝ) (p : ι → κ → ℝ)
    (hp : ∀ i, ∀ k ∈ K, 0 ≤ p i k)
    (hprob : ∀ i, ∑ k ∈ K, p i k ≤ 1)
    {M θ ε : ℝ} (hM : 0 ≤ M)
    (hs : ∀ i, ∀ k ∈ K, ∀ t ∈ T, score i k t ∈ Set.Icc 0 M)
    (hθ : 0 < θ) (hsmall : θ * M ≤ 1)
    (hunion : T.card ≤ exp (θ * ε - Fintype.card ι * (θ * M) ^ 2)) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧ ∀ t ∈ T,
      ∑ i, ∑ k ∈ K, p i k * score i k t ≤ (∑ i, score i (a i) t) + ε := by
  let base i t := ∑ k ∈ K, p i k * score i k t
  let loss i k t := θ * (base i t - score i k t)
  have hx (i : ι) (k : κ) (hk : k ∈ K) (t : τ) (ht : t ∈ T) :
      |loss i k t| ≤ θ * M := by
    have h0 : 0 ≤ base i t := sum_nonneg fun j hj ↦
      mul_nonneg (hp i j hj) (hs i j hj t ht).1
    have h1 : base i t ≤ M :=
      average_le K (hp i) (hprob i) hM (fun j hj ↦ (hs i j hj t ht).2)
    dsimp [loss]
    rw [abs_mul, abs_of_pos hθ]
    obtain ⟨h2, h3⟩ := hs i k hk t ht
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hθ.le <;> linarith
  have resp (i : ι) (w : τ → ℝ) (hw : ∀ t, 0 ≤ w t) :
      ∃ k ∈ K, ∑ t ∈ T, w t * loss i k t ≤ 0 := by
    let total k := ∑ t ∈ T, w t * score i k t
    obtain ⟨k, hk, hk'⟩ := K.exists_max_image total hK
    have htotal : 0 ≤ total k := sum_nonneg fun t ht ↦
      mul_nonneg (hw t) (hs i k hk t ht).1
    refine ⟨k, hk, ?_⟩
    suffices ∑ t ∈ T, w t * base i t ≤ total k by
      calc
        _ = θ * ((∑ t ∈ T, w t * base i t) - total k) := by
          dsimp [loss, total]
          rw [← sum_sub_distrib, mul_sum]
          apply sum_congr rfl
          intros; ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le (sub_nonpos.mpr this)
    calc
      _ = ∑ j ∈ K, p i j * total j := by
        simp only [base, total, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun t _ ↦ mul_left_comm _ _ _
      _ ≤ total k := average_le K (hp i) (hprob i) htotal hk'
  obtain ⟨a, ha, H⟩ := potential T hK loss hsmall hx resp univ
  refine ⟨a, ha, fun t ht ↦ ?_⟩
  have h : ∑ i, loss i (a i) t ≤ θ * ε := by
    apply exp_le_exp.mp
    refine le_trans ?_ (H.trans ?_)
    · exact single_le_sum (fun t _ ↦ (exp_pos (∑ i, loss i (a i) t)).le) ht
    · rw [card_univ]
      rwa [← le_div_iff₀ (exp_pos _), ← exp_sub]
  rw [show ∑ i, loss i (a i) t = θ * ∑ i, (base i t - score i (a i) t)
        by rw [mul_sum], sum_sub_distrib] at h
  rw [add_comm _ ε, ← sub_le_iff_le_add]
  exact le_of_mul_le_mul_left h hθ
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open Finset
noncomputable section
section
structure Mesh (B : ℝ) (N : ℕ) where
  period_pos : 0 < B
  size_pos : 0 < N
  cut : ℕ → ℝ
  zero : cut 0 = 0
  last : cut N = B
  mono : Monotone cut
  width (i : Fin N) : cut (i.val + 1) - cut i.val ∈ Set.Icc (B / N / 2) (2 * (B / N))
namespace Mesh
variable {B : ℝ} {N : ℕ} (g : Mesh B N)
def left (i : Fin N) (k : ℤ) : ℝ := g.cut i.val + k * B
def right (i : Fin N) (k : ℤ) : ℝ := g.cut (i.val + 1) + k * B
theorem bounds (i : Fin N) (k : ℤ) :
    k * B ≤ g.left i k ∧ g.right i k ≤ k * B + B := by
  constructor
  · have : 0 ≤ g.cut i := g.zero ▸ g.mono (Nat.zero_le _)
    exact le_add_of_nonneg_left this
  · unfold right
    rw [add_comm _ B]
    exact add_le_add_left ((g.mono i.isLt).trans_eq g.last) _
theorem length (i : Fin N) (k : ℤ) :
    g.right i k - g.left i k ∈ Set.Icc (B / N / 2) (2 * (B / N)) := by
  simpa [left, right] using g.width i
private theorem ordered {k l : ℤ} (i j : Fin N) (h : k < l) :
    g.right i k ≤ g.left j l := by
  have : k * B + B ≤ l * B := by
    rw [← add_one_mul]
    refine mul_le_mul_of_nonneg_right ?_ g.period_pos.le
    exact_mod_cast Int.add_one_le_iff.mpr h
  exact ((g.bounds i k).2.trans this).trans (g.bounds j l).1
theorem separated {i j : Fin N} (hne : i ≠ j) (k l : ℤ) :
    g.right i k ≤ g.left j l ∨ g.right j l ≤ g.left i k := by
  rcases lt_trichotomy k l with h | rfl | h
  · left; exact g.ordered _ _ h
  · rcases lt_or_gt_of_ne hne with h | h
    · left; exact add_le_add_left (g.mono h) _
    · right; exact add_le_add_left (g.mono h) _
  · right; exact g.ordered _ _ h
theorem right_eq_left (i : Fin N) (k : ℤ) :
    ∃ j l, (l = k ∨ l = k + 1) ∧ g.right i k = g.left j l := by
  rcases (show i.val + 1 ≤ N from i.isLt).lt_or_eq with h | h
  · exact ⟨⟨_, h⟩, k, Or.inl rfl, rfl⟩
  · refine ⟨⟨0, g.size_pos⟩, k + 1, Or.inr rfl, ?_⟩
    simp [left, right, h, g.last, g.zero]
    ring
theorem cover (x : ℝ) : ∃ i k, g.left i k ≤ x ∧ x ≤ g.right i k := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico g.period_pos x 0
  rw [zero_add, zsmul_eq_mul] at hk
  have H : ∃ n, x - k * B < g.cut n := ⟨N, by rw [g.last]; exact hk.2⟩
  have hright := Nat.find_spec H
  have hle : Nat.find H ≤ N := Nat.find_min' H (show x - k * B < g.cut N by
    rw [g.last]; exact hk.2)
  rcases Nat.eq_zero_or_pos (Nat.find H) with h | h
  · rw [h, g.zero] at hright
    exact False.elim (not_lt_of_ge hk.1 hright)
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have hleft := Nat.find_min H (m := i) (by omega)
    rw [hi] at hright hle
    exact ⟨⟨i, hle⟩, k, le_sub_iff_add_le.mp (not_lt.mp hleft),
      sub_le_iff_le_add.mp hright.le⟩
end Mesh
end
private theorem avoid {ι : Type*} (I : Finset ι) (f : ι → ℝ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Set.Icc a (a + I.card * (3 * r)), ∀ i ∈ I, r < |x - f i| := by
  by_contra! h
  have h' (n : ℕ) : ∃ i ∈ I, n ≤ I.card → |a + n * (3 * r) - f i| ≤ r := by
    let j := min n I.card
    obtain ⟨i, hi, hij⟩ := h (a + j * (3 * r)) (by
      refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (min_le_right ..)) (by positivity)) _)
    refine ⟨i, hi, fun hn ↦ ?_⟩
    rwa [show j = n from min_eq_left hn] at hij
  choose k hk hk' using h'
  obtain ⟨n, hn, m, hm, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show I.card < (range (I.card + 1)).card by simp)
    (f := k) (fun j _ ↦ hk j)
  wlog hnm : n < m generalizing n m
  · exact this m hm n hn hne.symm he.symm ((not_lt.mp hnm).lt_of_ne hne.symm)
  have hu : n + 1 ≤ (m : ℝ) := by exact_mod_cast hnm
  have hnk := (abs_le.mp (hk' n (Nat.le_of_lt_succ (mem_range.mp hn)))).1
  have hmk := (abs_le.mp (hk' m (Nat.le_of_lt_succ (mem_range.mp hm)))).2
  rw [he] at hnk
  linarith [mul_le_mul_of_nonneg_right hu hr.le]
variable {B : ℝ} {N : ℕ}
private theorem fixedWidthMesh (hB : 0 < B) (hN : 0 < N) (d : ℝ)
    (hd : B / N / 2 ≤ d) (hdef : B - B / N ≤ N * d) (hd' : d ≤ B / N) :
    ∃ g : Mesh B N, ∀ i : Fin N, g.cut i = i.val * d := by
  have hd0 : 0 ≤ d := (by positivity : 0 ≤ B / N / 2).trans hd
  have hNd : N * d ≤ B := (le_div_iff₀' (by positivity : 0 < (N : ℝ))).mp hd'
  let cut : ℕ → ℝ := fun i ↦ if i < N then i * d else B
  refine ⟨⟨hB, hN, cut, by simp [cut, hN], by simp [cut], ?_, ?_⟩,
    fun i ↦ if_pos i.isLt⟩
  · intro i j hij
    unfold cut
    split_ifs with hi hj hj
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd0
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hd0).trans hNd
    · omega
    · exact le_rfl
  · intro i
    have : cut i = i.val * d := if_pos i.isLt
    rw [this]
    rcases (show i.val + 1 ≤ N from i.isLt).lt_or_eq with h | h
    · have : cut (i.val + 1) = (i.val + 1) * d := by simp [cut, h]
      rw [this]; constructor <;> linarith
    · rw [h, show cut N = B by simp [cut]]
      have he : (i.val : ℝ) = N - 1 := eq_sub_of_add_eq (by exact_mod_cast h)
      rw [he]
      constructor <;> linarith
def Mesh.Disperses {ι : Type*} (g : Mesh B N)
    (P : Finset ι) (x : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ (t : ℝ) (k : ℤ), ∀ p ∈ P, ∀ q ∈ P, ∀ i j,
    |x p + t - g.left i k| ≤ 3 * δ → |x q + t - g.left j k| ≤ 3 * δ → p = q
theorem exists_dispersing_mesh {ι : Type*} (hB : 0 < B) (hN : 0 < N)
    (P : Finset ι) (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 6 * δ < |x p - x q|)
    (hroom : (N * (P.card * P.card) : ℝ) * (18 * δ) ≤ (B / N / 2) / N) :
    ∃ g : Mesh B N, g.Disperses P x δ := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨d, ⟨hlo, hhi⟩, hd⟩ := avoid ((range N) ×ˢ (P ×ˢ P))
    (fun j ↦ (x j.2.1 - x j.2.2) / j.1)
    (B / N - B / N / 2 / N) (by positivity : 0 < 6 * δ)
  have hn0 : 0 < (N : ℝ) := by positivity
  have hlo' : B / N / 2 ≤ d := by
    linarith only [hlo, div_le_self (by positivity : 0 ≤ B / N / 2) hn]
  have hdef : B - B / N ≤ N * d := by
    have : (N : ℝ) * (B / N - B / N / 2 / N) = B - B / N / 2 := by field_simp
    linarith only [this, mul_le_mul_of_nonneg_left hlo hn0.le,
      show 0 ≤ B / N by positivity]
  have hhi' : d ≤ B / N := by
    simp only [card_product, card_range, Nat.cast_mul] at hhi
    linarith only [hhi, hroom]
  obtain ⟨g, hg⟩ := fixedWidthMesh hB hN d hlo' hdef hhi'
  refine ⟨g, ?_⟩
  intro t k p hp q hq i j hpi hqj
  obtain rfl | hne := eq_or_ne i j
  · by_contra h
    apply not_le.mpr (hspace p hp q hq h)
    rw [abs_le]
    obtain ⟨hp₁, hp₂⟩ := abs_le.mp hpi
    obtain ⟨hq₁, hq₂⟩ := abs_le.mp hqj
    constructor <;> linarith
  wlog hji : j < i generalizing p q i j
  · exact (this q hq p hp j i hqj hpi hne.symm ((not_lt.mp hji).lt_of_ne hne)).symm
  let n := i.val - j.val
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have he : (n : ℝ) = i.val - (j.val : ℝ) := Nat.cast_sub (show j.val ≤ i.val from hji.le)
  have hnear : |(n : ℝ) * d - (x p - x q)| ≤ 6 * δ := by
    rw [he, abs_le]
    simp only [Mesh.left, hg, abs_le] at hpi hqj
    constructor <;> linarith only [hpi.1, hpi.2, hqj.1, hqj.2]
  have havoid : 6 * δ < |d - (x p - x q) / n| :=
    hd (n, p, q) (mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_product.mpr ⟨hp, hq⟩⟩)
  exfalso
  apply not_le.mpr havoid
  rw [← mul_div_cancel_left₀ d hn'.ne', ← sub_div, abs_div, abs_of_pos hn']
  exact (div_le_self (abs_nonneg _) hn1).trans hnear
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Sampling ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open Finset Real
variable {ι : Type*} {B R : ℝ} {N : ℕ}
theorem sum_ite_le_unique {I : Finset ι} {p : ι → Prop} [DecidablePred p]
    {f : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ I, p i → f i ≤ M)
    (hu : ∀ i ∈ I, p i → ∀ j ∈ I, p j → i = j) :
    (∑ i ∈ I, if p i then f i else 0) ≤ M := by
  by_cases h : ∃ i ∈ I, p i
  · obtain ⟨i, hi, hpi⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · simpa [hpi] using hf i hi hpi
    · intro j hj hne
      exact if_neg (fun hpj ↦ hne (hu _ hj hpj _ hi hpi))
  · push Not at h
    rw [sum_eq_zero (fun i hi ↦ if_neg (h i hi))]
    exact hM
private def periods (B R : ℝ) : Finset ℤ :=
  Icc ⌈-R / B⌉ ⌊(R - B) / B⌋
private theorem mem_periods (hB : 0 < B) (k : ℤ) :
    k ∈ periods B R ↔ -R ≤ k * B ∧ k * B + B ≤ R := by
  rw [periods, mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hB, le_div_iff₀ hB,
    le_sub_iff_add_le]
private theorem zero_mem_periods (hB : 0 < B) (hR : 4 * B ≤ R) : 0 ∈ periods B R := by
  rw [mem_periods hB]
  push_cast
  constructor <;> linarith
private theorem card_periods (hB : 0 < B) (hR : 4 * B ≤ R) :
    ((periods B R).card : ℝ) ≤ 2 * R / B := by
  have hlo := (mem_Icc.mp (zero_mem_periods hB hR))
  have h := congrArg (fun v : ℤ ↦ (v : ℝ)) (Int.card_Icc_of_le _ _ (show
    ⌈-R / B⌉ ≤ ⌊(R - B) / B⌋ + 1 by omega))
  push_cast at h
  rw [periods, h]
  have : (R - B) / B = R / B - 1 := by rw [sub_div, div_self hB.ne']
  calc
    _ ≤ (R - B) / B + 1 - -R / B :=
      sub_le_sub (add_le_add_left (Int.floor_le _) _) (Int.le_ceil _)
    _ = _ := by rw [this]; ring
namespace Mesh
def score (g : Mesh B N) (P : Finset ι) (x w : ι → ℝ) (r : ℝ)
    (i : Fin N) (k : ℤ) (t : ℝ) : ℝ :=
  ∑ p ∈ P, if g.left i k + r ≤ x p + t ∧ x p + t ≤ g.right i k - r then w p else 0
private def inclusion (g : Mesh B N) (W : ℝ → ℝ) (R r y : ℝ) : ℝ :=
  ∑ i, ∑ k ∈ periods B R,
    if g.left i k + r ≤ y ∧ y ≤ g.right i k - r then W (g.left i k) else 0
private def boundaryCharge (g : Mesh B N) (R r y : ℝ) : ℝ :=
  ∑ k ∈ periods B R, if ∃ i, |y - g.left i k| ≤ r then 1 else 0
variable {P : Finset ι} {x w : ι → ℝ} {W : ℝ → ℝ} {δ M : ℝ}
private theorem inclusion_bound (g : Mesh B N) (hR : 4 * B ≤ R)
    (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a - b|) (r y : ℝ) :
    (if |y| ≤ R / 2 then W y else 0) ≤
      g.inclusion W R r y + (g.boundaryCharge R r y + 2 * (B / N)) := by
  have hB := g.period_pos
  have hw : 0 ≤ 2 * (B / N) := by positivity
  have hrow (i : Fin N) :
      0 ≤ ∑ k ∈ periods B R,
        if g.left i k + r ≤ y ∧ y ≤ g.right i k - r then W (g.left i k) else 0 :=
    sum_nonneg fun _ _ ↦ by split <;> [apply hW; exact le_rfl]
  have hi : 0 ≤ g.inclusion W R r y := sum_nonneg fun i _ ↦ hrow i
  have hc : 0 ≤ g.boundaryCharge R r y := sum_nonneg fun _ _ ↦ by split <;> norm_num
  by_cases hy : |y| ≤ R / 2
  swap
  · rw [if_neg hy]
    exact add_nonneg hi (add_nonneg hc hw)
  rw [if_pos hy]
  obtain ⟨i, k, hl, hr⟩ := g.cover y
  have hk : k ∈ periods B R := by
    rw [mem_periods hB]
    obtain ⟨hu, hv⟩ := abs_le.mp hy
    obtain ⟨hl', hr'⟩ := g.bounds i k
    constructor <;> linarith
  by_cases h : g.left i k + r ≤ y ∧ y ≤ g.right i k - r
  · have hcost : W (g.left i k) ≤ g.inclusion W R r y := by
      apply le_trans _ (single_le_sum (fun i _ ↦ hrow i) (mem_univ i))
      rw [← if_pos h (t := W (g.left i k)) (e := 0)]
      exact single_le_sum (f := fun l : ℤ ↦
        if g.left i l + r ≤ y ∧ y ≤ g.right i l - r then W (g.left i l) else 0)
        (fun _ _ ↦ by split <;> [apply hW; exact le_rfl]) hk
    have hvalue := hlip y (g.left i k)
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hvalue
    linarith [(g.length i k).2]
  · obtain ⟨l, hlk, hl'⟩ : ∃ l ∈ periods B R, ∃ j, |y - g.left j l| ≤ r := by
      by_cases h' : g.left i k + r ≤ y
      · have : g.right i k - r < y := not_le.mp fun hn ↦ h ⟨h', hn⟩
        obtain ⟨j, l, hl', he⟩ := g.right_eq_left i k
        refine ⟨l, ?_, j, by rw [← he, abs_le]; constructor <;> linarith⟩
        rcases hl' with rfl | rfl
        · exact hk
        · rw [mem_periods hB]
          push_cast
          obtain ⟨hu, hv⟩ := abs_le.mp hy
          obtain ⟨hl'', hr''⟩ := g.bounds i k
          constructor <;> linarith
      · exact ⟨k, hk, i, by rw [abs_le]; constructor <;> linarith⟩
    have : 1 ≤ g.boundaryCharge R r y := by
      have := single_le_sum
        (f := fun l : ℤ ↦ if ∃ j, |y - g.left j l| ≤ r then (1 : ℝ) else 0)
        (fun _ _ ↦ by split <;> norm_num) hlk
      rwa [if_pos hl'] at this
    linarith [hW' y]
private theorem expected_bound (g : Mesh B N) (hR : 4 * B ≤ R)
    (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a - b|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hdisp : g.Disperses P x δ) (t : ℝ) :
    (∑ p ∈ P, w p * if |x p + t| ≤ R / 2 then W (x p + t) else 0) ≤
      (∑ i, ∑ k ∈ periods B R, W (g.left i k) * g.score P x w (3 * δ) i k t)
        + (2 * R / B * M + P.card * (M * (2 * (B / N)))) := by
  have hB := g.period_pos
  have hexp : (∑ p ∈ P, w p * g.inclusion W R (3 * δ) (x p + t)) =
      (∑ i, ∑ k ∈ periods B R, W (g.left i k) * g.score P x w (3 * δ) i k t) := by
    simp only [inclusion, score, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun p _ ↦ ?_
    split <;> ring
  have hbdry : (∑ p ∈ P, w p * g.boundaryCharge R (3 * δ) (x p + t)) ≤ 2 * R / B * M := by
    simp only [boundaryCharge, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (card_periods hB hR) hM)
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro k _
    refine sum_ite_le_unique hM (fun p hp _ ↦ (hw p hp).2) ?_
    rintro p hp ⟨i, hi⟩ q hq ⟨j, hj⟩
    exact hdisp t k p hp q hq i j hi hj
  calc
    _ ≤ ∑ p ∈ P, w p * (g.inclusion W R (3 * δ) (x p + t) +
        (g.boundaryCharge R (3 * δ) (x p + t) + 2 * (B / N))) :=
      sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
        (g.inclusion_bound hR hW hW' hlip _ _) (hw p hp).1
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, hexp]
      refine add_le_add le_rfl (add_le_add hbdry ?_)
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p hp ↦
        mul_le_mul_of_nonneg_right (hw p hp).2 (by positivity)
private theorem bounded_score (g : Mesh B N)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (B / N) < |x p - x q|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin N) (k : ℤ) (t : ℝ) :
    g.score P x w r i k t ∈ Set.Icc 0 M := by
  constructor
  · exact sum_nonneg fun p hp ↦ by split <;> [exact (hw p hp).1; exact le_rfl]
  refine sum_ite_le_unique hM (fun p hp _ ↦ (hw p hp).2) ?_
  rintro p hp ⟨hp₁, hp₂⟩ q hq ⟨hq₁, hq₂⟩
  by_contra h
  apply (hspace p hp q hq h).not_ge
  rw [abs_le]
  constructor <;> linarith [(g.length i k).2]
private theorem score_mono (g : Mesh B N) (hw : ∀ p ∈ P, 0 ≤ w p) (i : Fin N) (k : ℤ)
    {r r' t t' : ℝ} (h : |t - t'| ≤ r - r') :
    g.score P x w r i k t ≤ g.score P x w r' i k t' := by
  obtain ⟨ht, ht'⟩ := abs_le.mp h
  apply sum_le_sum
  intro p hp
  split
  · rename_i hh
    rw [if_pos (by constructor <;> linarith [hh.1, hh.2])]
  · split <;> [exact hw p hp; exact le_rfl]
private theorem exists_net (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ T : Finset ℝ, T.card ≤ 2 * R / δ + 1 ∧
      ∀ t : ℝ, |t| ≤ R → ∃ y ∈ T, |t - y| ≤ δ := by
  refine ⟨(range (⌊2 * R / δ⌋₊ + 1)).image (fun i : ℕ ↦ i * δ - R), ?_, ?_⟩
  · apply le_trans (Nat.cast_le.mpr card_image_le)
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  · intro t ht
    obtain ⟨ht₀, ht₁⟩ := abs_le.mp ht
    refine ⟨⌊(t + R) / δ⌋₊ * δ - R, ?_, ?_⟩
    · apply mem_image_of_mem
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
    · have h₀ := Nat.floor_le (div_nonneg (show 0 ≤ t + R by linarith) hδ.le)
      have h₁ := Nat.lt_floor_add_one ((t + R) / δ)
      rw [le_div_iff₀ hδ] at h₀
      rw [div_lt_iff₀ hδ] at h₁
      rw [abs_le]
      constructor <;> linarith
theorem sample (g : Mesh B N) (hdisp : g.Disperses P x δ)
    (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a - b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z + k * B) ≤ 1)
    (hR : 4 * B ≤ R) (hδ : 0 < δ)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (B / N) < |x p - x q|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    {θ ε : ℝ} (hθ : 0 < θ) (hsmall : θ * M ≤ 1)
    (hunion : 2 * R / δ + 1 ≤ exp (θ * ε - N * (θ * M) ^ 2)) :
    ∃ a : Fin N → ℤ, (∀ i, -R ≤ g.left i (a i) ∧ g.right i (a i) ≤ R) ∧
      ∀ t : ℝ, |t| ≤ R →
        (∑ p ∈ P, w p * if |x p + t| ≤ R / 2 then W (x p + t) else 0) ≤
          ((∑ i, g.score P x w δ i (a i) t) + ε) +
          (2 * R / B * M + P.card * (M * (2 * (B / N)))) := by
  have hB := g.period_pos
  have hw' : ∀ p ∈ P, 0 ≤ w p := fun p hp ↦ (hw p hp).1
  have hW' : ∀ z, W z ≤ 1 := fun z ↦ by simpa using hprob z {0}
  obtain ⟨T, hcard, hnet⟩ := exists_net (show 0 ≤ R by linarith) hδ
  obtain ⟨a, ha, hround⟩ := choose_options (ε := ε) T ⟨0, zero_mem_periods hB hR⟩
    (g.score P x w (2 * δ)) (fun i k ↦ W (g.left i k))
    (fun _ _ _ ↦ hW _) (fun _ ↦ hprob _ _) hM
    (fun _ _ _ _ _ ↦ g.bounded_score hspace hM hw (by positivity) _ _ _)
    hθ hsmall (by simpa using hcard.trans hunion)
  refine ⟨a, ?_, ?_⟩
  · intro i
    have ⟨h₀, h₁⟩ := (mem_periods hB _).mp (ha i)
    have ⟨h₀', h₁'⟩ := g.bounds i (a i)
    exact ⟨h₀.trans h₀', h₁'.trans h₁⟩
  · intro t ht
    obtain ⟨y, hy, hty⟩ := hnet t ht
    apply (g.expected_bound hR hW hW' hlip hM hw hdisp t).trans
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ ((hround y hy).trans ?_)
    ·
      refine sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (g.score_mono hw' i k (by linarith)) (hW _)
    ·
      refine add_le_add ?_ le_rfl
      apply sum_le_sum
      intro i _
      exact g.score_mono hw' i (a i) (by rw [abs_sub_comm]; linarith)
end Mesh
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.BandLift ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh
open Finset Real
variable {B : ℝ} {N : ℕ}
private def Encodes (g : Mesh B N) (a : Fin N → ℤ) (r : ℝ) (L : Band) : Prop :=
  ∀ x, x ∈ L.carrier ↔ ∃ i,
    exp (g.left i (a i) + r) ≤ x ∧ x ≤ exp (g.right i (a i) - r)
private theorem exists_band (g : Mesh B N) (a : Fin N → ℤ) {r : ℝ} (hr : 0 ≤ r)
    (hsmall : 2 * r < B / N / 2) :
    ∃ L, g.Encodes a r L ∧ L.card ≤ N ∧ L.logLength = B - N * (2 * r) := by
  let I (i : Fin N) := (exp (g.left i (a i) + r), exp (g.right i (a i) - r))
  have hlt (i : Fin N) : (I i).1 < (I i).2 := by
    apply exp_lt_exp.mpr
    linarith [(g.length i (a i)).1]
  have hsep (i j) (hne : i ≠ j) :
      (I i).2 ≤ (I j).1 ∨ (I j).2 ≤ (I i).1 := by
    rcases g.separated hne (a i) (a j) with h | h
    · left; apply exp_le_exp.mpr; linarith
    · right; apply exp_le_exp.mpr; linarith
  let L : Band := {
    intervals := univ.image I
    pos := by
      intro J hJ
      obtain ⟨_, -, rfl⟩ := mem_image.mp hJ
      exact exp_pos _
    lt := by
      intro J hJ
      obtain ⟨_, -, rfl⟩ := mem_image.mp hJ
      apply hlt
    separated := by
      intro J hJ K hK hne
      obtain ⟨i, -, rfl⟩ := mem_image.mp hJ
      obtain ⟨j, -, rfl⟩ := mem_image.mp hK
      exact hsep _ _ (fun he ↦ hne (congrArg I he))
  }
  refine ⟨L, ?_, ?_, ?_⟩
  · intro x; simp [L.mem_carrier, L, I]
  · exact card_image_le.trans (by simp)
  · have hinj : Function.Injective I := by
      intro i j he
      by_contra h
      rcases hsep _ _ h with hj | hj <;> rw [he] at hj <;>
        exact (hlt j).not_ge hj
    change ∑ J ∈ univ.image I, (log J.2 - log J.1) = _
    rw [sum_image hinj.injOn]
    calc
      _ = ∑ i : Fin N, ((g.cut (i.val + 1) - g.cut i.val) - 2 * r) := by
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [I, log_exp, left, right]
        ring
      _ = _ := by
        rw [sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun n ↦ g.cut (n + 1) - g.cut n),
          sum_range_sub, g.last, g.zero]
        simp
private theorem covers {q : ℝ} (hq : 0 < q) {g : Mesh (log q) N} {a : Fin N → ℤ} {L : Band}
    (h : g.Encodes a 0 L) : L.Covers q := by
  intro x hx
  obtain ⟨i, k, hl, hr⟩ := g.cover (log x)
  refine ⟨a i - k, (h _).mpr ⟨i, ?_, ?_⟩⟩
  · rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp,
      log_mul hx.ne' (by positivity), log_zpow]
    push_cast
    unfold left at hl ⊢
    linarith
  · rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp,
      log_mul hx.ne' (by positivity), log_zpow]
    push_cast
    unfold right at hr ⊢
    linarith
private theorem exp_gap {r : ℝ} (hr : 0 ≤ r) {c s : ℝ} (hs : c ≤ exp s) :
    r * c ≤ exp (s + r) - exp s := by
  rw [exp_add]
  calc
    _ ≤ r * exp s := mul_le_mul_of_nonneg_left hs hr
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left (add_one_le_exp r) (exp_pos s).le]
private theorem buffer {g : Mesh B N} {a : Fin N → ℤ} {L core : Band} {δ c : ℝ}
    (hδ : 0 ≤ δ) (hL : g.Encodes a 0 L) (hcore : g.Encodes a δ core)
    (hleft : ∀ i, c ≤ exp (g.left i (a i)))
    {x y : ℝ} (hx : x ∈ core.carrier) (hy : |y - x| < δ * c) :
    y ∈ interior L.carrier := by
  obtain ⟨i, hl, hr⟩ := (hcore x).mp hx
  have hright : c ≤ exp (g.right i (a i) - δ) := by
    apply (hleft i).trans
    exact le_trans (exp_le_exp.mpr (le_add_of_nonneg_right hδ)) (hl.trans hr)
  have hgap := exp_gap hδ hright
  rw [sub_add_cancel] at hgap
  have hint : Set.Icc (exp (g.left i (a i))) (exp (g.right i (a i))) ⊆ L.carrier := by
    intro z hz
    exact (hL z).mpr ⟨i, by rw [add_zero, sub_zero]; exact hz⟩
  apply interior_mono hint
  rw [interior_Icc]
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy
  constructor <;> linarith [exp_gap hδ (hleft i)]
private theorem score_le_weight {g : Mesh B N} {a : Fin N → ℤ}
    {core : Band} {δ : ℝ} (hδ : 0 < δ) (hcore : g.Encodes a δ core)
    (P : Finset Nat.Primes) {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p)
    {s X : ℝ} (hs : 0 < s) (hX : 0 < X) :
    (∑ i, g.score P (fun p ↦ log p.val - log X) w δ i (a i) (log s)) ≤
      core.weight (s / X) w := by
  unfold score
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ P, if p ∈ core.primes (s / X) then w p else 0 := by
      apply sum_le_sum
      intro p _
      refine sum_ite_le_unique ?_ ?_ ?_
      · split <;> [apply hw; exact le_rfl]
      · rintro i _ ⟨hl, hr⟩
        have he : (s / X) * p.val = exp (log p.val - log X + log s) := by
          rw [exp_add, exp_sub, exp_log (by exact_mod_cast p.property.pos), exp_log hX, exp_log hs]
          ring
        have : p ∈ core.primes (s / X) := by
          rw [core.mem_primes, he]
          exact (hcore _).mpr ⟨i, exp_le_exp.mpr hl, exp_le_exp.mpr hr⟩
        rw [if_pos this]
      · rintro i _ ⟨hil, hir⟩ j _ ⟨hjl, hjr⟩
        by_contra h
        rcases g.separated h (a i) (a j) with h | h <;> linarith
    _ ≤ _ := by
      rw [← sum_filter]
      unfold Band.weight
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun p _ _ ↦ hw p)
theorem realize {b m q : ℕ} (hb : 0 < (b : ℝ)) (hq : 0 < (q : ℝ))
    (g : Mesh (log q) N) {a : Fin N → ℤ}
    (ha : ∀ i, -log b ≤ g.left i (a i) ∧ g.right i (a i) ≤ log b)
    (hN : N ≤ m ^ 100) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : 2 * δ < log q / N / 2)
    (hbuffer : 1 / (m : ℝ) ^ 100 < δ * (1 / (b : ℝ)))
    (hloss : N * (2 * δ) ≤ 1 / (m : ℝ) ^ 3) :
    ∃ L core, RegularL b m q L core ∧
      ∀ (P : Finset Nat.Primes) {w : Nat.Primes → ℝ}, (∀ p, 0 ≤ w p) →
        ∀ {s X : ℝ}, 0 < s → 0 < X →
          (∑ i, g.score P (fun p ↦ log p.val - log X) w δ i (a i) (log s)) ≤
            core.weight (s / X) w := by
  obtain ⟨L, hL, hc, hl⟩ := g.exists_band a (show 0 ≤ (0 : ℝ) from le_rfl) (by linarith)
  obtain ⟨core, hcore, -, hcl⟩ := g.exists_band a hδ.le hsmall
  have hleft (i) : 1 / (b : ℝ) ≤ exp (g.left i (a i)) := by
    simpa [exp_neg, exp_log hb] using exp_le_exp.mpr (ha i).1
  refine ⟨L, core, ?_, ?_⟩
  · refine {
      subset := ?_
      card_le := hc.trans hN
      fundamental := ⟨covers hq hL, by simpa using hl⟩
      core_subset := ?_
      buffer := fun _ hx _ hy ↦ buffer hδ.le hL hcore hleft hx (hy.trans_lt hbuffer)
      core_length := by rw [hcl]; exact sub_le_sub_left hloss _
    }
    · intro x hx
      obtain ⟨i, hx₀, hx₁⟩ := (hL x).mp hx
      rw [add_zero] at hx₀
      rw [sub_zero] at hx₁
      exact ⟨(hleft i).trans hx₀,
        hx₁.trans ((exp_le_exp.mpr (ha i).2).trans_eq (exp_log hb))⟩
    · intro x hx
      apply interior_subset
      refine buffer hδ.le hL hcore hleft hx ?_
      rw [sub_self, abs_zero]
      positivity
  · intro P w hw s X hs hX
    exact score_le_weight hδ hcore P hw hs hX
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Numerics ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open Real Filter
structure Fits (B b m U M n δ : ℝ) : Prop where
  one_lt : 1 < b
  m_pos : 0 < m
  n_pos : 0 < n
  trim_pos : 0 < δ
  log_bound : log U ≤ b
  window : 4 * B ≤ log b
  width : 2 * (B / n) < 1 / U
  spaced : 6 * δ < 1 / U
  room : n * (U * U) * (18 * δ) ≤ (B / n / 2) / n
  tilt : m * M ≤ 1
  union_bd : 2 * log b / δ + 1 ≤ exp (m * (b / m / 2) - n * (m * M) ^ 2)
  errors : 2 * log b / B * M + U * (M * (2 * (B / n))) ≤ b / m / 2
  count : n ≤ m ^ 100
  small : 2 * δ < B / n / 2
  buffer : 1 / m ^ 100 < δ * (1 / b)
  loss : n * (2 * δ) ≤ 1 / m ^ 3
private theorem fit {B b m U M n δ : ℝ}
    (hB : 0 < B) (hb : 1 < b) (hm : 0 < m) (hU : 0 < U) (hM : 0 < M) (hn : 0 < n) (hδ : 0 < δ)
    (hwindow : 4 * B ≤ log b)
    (hBlo : -log b ≤ log B)
    (hlarge : 100 ≤ log b)
    (hmlo : 1000 * log b ≤ log m)
    (hmhi : 1000 * log m ≤ b)
    (hUlog : log U = 2 * log m + 102 * log b)
    (hMlog : log M = -(2 * log m + 97 * log b))
    (hnlog : log n = 2 * log m + 104 * log b)
    (hδlog : log δ = -(32 * log m)) :
    Fits B b m U M n δ := by
  have hb' : 0 < b := zero_lt_one.trans hb
  have hlog : 0 < log b := log_pos hb
  have hb2 := log_le_self hlog.le
  have hBhi := log_le_self hB.le
  have h2 := log_le_self (by norm_num : (0 : ℝ) ≤ 2)
  have h6 := log_le_self (by norm_num : (0 : ℝ) ≤ 6)
  have h18 := log_le_self (by norm_num : (0 : ℝ) ≤ 18)
  refine {
    one_lt := hb
    m_pos := hm
    n_pos := hn
    trim_pos := hδ
    log_bound := by linarith
    window := hwindow
    width := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    spaced := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    room := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    tilt := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    union_bd := ?_
    errors := ?_
    count := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    small := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    buffer := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    loss := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
  }
  · have hv : n * (m * M) ^ 2 ≤ 1 := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    rw [show m * (b / m / 2) = b / 2 by field_simp]
    apply le_trans _ (exp_le_exp.mpr (show b / 2 - 1 ≤ _ from sub_le_sub_left hv _))
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    · ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    · ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
  · refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    · ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    · ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
private theorem instantiate {B b m : ℝ} (hB : 0 < B) (hb : 1 < b) (hm : 0 < m)
    (hwindow : 4 * B ≤ log b) (hBlo : -log b ≤ log B) (hlarge : 100 ≤ log b)
    (hmlo : 1000 * log b ≤ log m) (hmhi : 1000 * log m ≤ b) :
    let X := m ^ 2 * b ^ 100
    Fits B b m (X * b ^ 2) (b ^ 3 / X) (m ^ 2 * b ^ 104) (1 / m ^ 32) := by
  have hb' : 0 < b := zero_lt_one.trans hb
  dsimp
  refine fit hB hb hm (by positivity) (by positivity) (by positivity) (by positivity)
    hwindow hBlo hlarge hmlo hmhi ?_ ?_ ?_ ?_
  all_goals
    simp (disch := positivity) only [log_pow, log_div, log_mul, log_one]
    push_cast
    ring
private theorem eventually_log_mul_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, c * log b ≤ b := by
  filter_upwards [eventually_gt_atTop 1,
    isLittleO_log_id_atTop.bound (one_div_pos.mpr hc)] with b hb h
  have hb' : 0 < b := zero_lt_one.trans hb
  rw [norm_of_nonneg (log_pos hb).le, id_eq, norm_of_nonneg hb'.le, one_div, ← div_eq_inv_mul] at h
  exact (le_div_iff₀' hc).mp h
theorem eventually_fits {B : ℝ} (hB : 0 < B) {J : ℕ} (hJ : 100000 ≤ J) :
    ∀ᶠ b : ℕ in atTop,
      let m := b ^ J
      ∃ (N : ℕ) (δ : ℝ), Fits B b m (Xval b m * (b : ℝ) ^ 2) ((b : ℝ) ^ 3 / Xval b m) N δ := by
  have hb : Tendsto (fun b : ℕ ↦ (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun b : ℕ ↦ log b) atTop atTop := tendsto_log_atTop.comp hb
  have hj : (1000 : ℝ) ≤ J := by exact_mod_cast (by omega : 1000 ≤ J)
  filter_upwards [hb.eventually (eventually_gt_atTop 1),
    hl.eventually (eventually_ge_atTop (4 * B)),
    hl.eventually (eventually_ge_atTop (-log B)),
    hl.eventually (eventually_ge_atTop 100),
    hb.eventually (eventually_log_mul_le (1000 * J) (by positivity))]
    with b hb hwindow hBlo hlarge hmhi
  have hb' : 0 < (b : ℝ) := zero_lt_one.trans hb
  refine ⟨(b ^ J) ^ 2 * b ^ 104, 1 / ((b : ℝ) ^ J) ^ 32, ?_⟩
  unfold Xval
  push_cast
  refine instantiate hB hb (by positivity) hwindow (by linarith) hlarge ?_ ?_
  · rw [log_pow]; exact mul_le_mul_of_nonneg_right hj (log_pos hb).le
  · rw [log_pow, ← mul_assoc]; exact hmhi
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter Real
def Smoothed (b m q : ℕ) (H : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∃ W : ℝ → ℝ,
    (∀ x, 0 ≤ W x) ∧
    (∀ x y, W x ≤ W y + |x - y|) ∧
    (∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * log q) ≤ 1) ∧
    ∀ s ∈ H.carrier,
      log q / d + 2 * ((b : ℝ) / m) ≤ ∑' p, w p *
        (if |log p.val - log (Xval b m) + log s| ≤ log b / 2 then
          W (log p.val - log (Xval b m) + log s)
        else 0)
def RoundStatement : Prop :=
  ∀ q J : ℕ, 1 < q → 100000 ≤ J →
    ∀ᶠ b : ℕ in atTop,
      let m := b ^ J
      ∀ (H : Band) (d : ℕ) (w : Nat.Primes → ℝ),
        H.carrier ⊆ Set.Icc (1 / (b : ℝ)) b →
        (∀ p, 0 ≤ w p) →
        (∀ p, w p ≤ log p.val / p.val) →
        Smoothed b m q H d w →
        ∃ L core, RegularL b m q L core ∧ BandExcess b m q H core d w
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Proof ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter Real
namespace Round
open Finset
private theorem primeWindow {b X : ℝ} (hb : 0 < b) (hX : 0 < X) :
    ∃ P : Finset Nat.Primes, P.card ≤ X * b ^ 2 ∧
      ∀ p : Nat.Primes, p ∈ P ↔ X / b ^ 2 ≤ p.val ∧ p.val ≤ X * b ^ 2 := by
  let s := Icc 1 ⌊X * b ^ 2⌋₊
  refine ⟨(s.preimage (fun p : Nat.Primes ↦ p.val) Nat.Primes.coe_nat_injective.injOn).filter
    (fun p ↦ X / b ^ 2 ≤ p.val), ?_, ?_⟩
  · apply le_trans _ (Nat.floor_le (by positivity))
    rw [Nat.cast_le]
    have hc : s.card = ⌊X * b ^ 2⌋₊ := by simp [s]
    refine le_trans ?_ hc.le
    exact card_le_card_of_injOn (fun p : Nat.Primes ↦ p.val)
      (fun _ hp ↦ mem_preimage.mp (mem_filter.mp hp).1) Nat.Primes.coe_nat_injective.injOn
  · intro p
    have hp : 1 ≤ p.val := p.property.pos
    erw [mem_filter, mem_preimage]
    simp [s, hp, Nat.le_floor_iff (by positivity : 0 ≤ X * b ^ 2), and_comm]
private theorem log_separation {U : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpu : p ≤ U) (hqu : q ≤ U) (hne : p ≠ q) :
    1 / U ≤ |log p - log q| := by
  wlog h : q < p
  · rw [abs_sub_comm]
    exact this hq hp hqu hpu hne.symm ((not_lt.mp h).lt_of_ne hne)
  have hp' : 0 < (p : ℝ) := by positivity
  calc
    _ ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le hp' hpu
    _ ≤ 1 - (p / (q : ℝ))⁻¹ := by
      rw [inv_div, one_sub_div hp'.ne']
      exact div_le_div_of_nonneg_right (le_sub_iff_add_le'.mpr (by exact_mod_cast h)) hp'.le
    _ ≤ log (p / (q : ℝ)) := one_sub_inv_le_log_of_pos (by positivity)
    _ ≤ _ := by rw [log_div hp'.ne' (by positivity)]; exact le_abs_self _
private theorem smooth_support {b X t v : ℝ} (hb : 1 < b) (hX : 0 < X) (ht : |t| ≤ log b)
    (hv : 0 < v) (hs : |log v - log X + t| ≤ log b / 2) :
    X / b ^ 2 ≤ v ∧ v ≤ X * b ^ 2 := by
  have hb' : 0 < b := zero_lt_one.trans hb
  obtain ⟨ht₀, ht₁⟩ := abs_le.mp ht
  obtain ⟨hs₀, hs₁⟩ := abs_le.mp hs
  constructor
  · rw [← log_le_log_iff (by positivity) hv, log_div hX.ne' (by positivity), log_pow]
    push_cast; linarith
  · rw [← log_le_log_iff hv (by positivity), log_mul hX.ne' (by positivity), log_pow]
    push_cast; linarith
private theorem weight_bound {b X v : ℝ} (hb : 0 < b) (hX : 0 < X)
    (hlog : log (X * b ^ 2) ≤ b) (h : X / b ^ 2 ≤ v ∧ v ≤ X * b ^ 2) :
    log v / v ≤ b ^ 3 / X := by
  have hv : 0 < v := (show 0 < X / b ^ 2 by positivity).trans_le h.1
  calc
    _ ≤ b / (X / b ^ 2) := div_le_div₀ hb.le ((log_le_log hv h.2).trans hlog)
      (by positivity) h.1
    _ = _ := by field_simp
private theorem roundScale {b m q N : ℕ} {δ : ℝ} (hq : 1 < (q : ℝ))
    (hf : Fits (log q) b m (Xval b m * (b : ℝ) ^ 2) ((b : ℝ) ^ 3 / Xval b m) N δ)
    (H : Band) (d : ℕ) (w : Nat.Primes → ℝ)
    (hH : H.carrier ⊆ Set.Icc (1 / (b : ℝ)) b)
    (hw : ∀ p, 0 ≤ w p)
    (hw' : ∀ p, w p ≤ log p.val / p.val)
    (h : Smoothed b m q H d w) :
    ∃ L core, RegularL b m q L core ∧ BandExcess b m q H core d w := by
  obtain ⟨W, hW, hlip, hprob, hsmooth⟩ := h
  let X := Xval b m
  let U := X * (b : ℝ) ^ 2
  let M := (b : ℝ) ^ 3 / X
  let x (p : Nat.Primes) := log p.val - log X
  have hb : 0 < (b : ℝ) := zero_lt_one.trans hf.one_lt
  have hX : 0 < X := mul_pos (pow_pos hf.m_pos _) (pow_pos hb _)
  have hU : 0 < U := by unfold U; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hN : 0 < N := by exact_mod_cast hf.n_pos
  have hB : 0 < log q := log_pos hq
  have hδ := hf.trim_pos
  obtain ⟨P, hcard, hP⟩ := primeWindow hb hX
  have hspace : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 1 / U ≤ |x p - x p'| := by
    intro p hp p' hp' hne
    unfold x
    rw [sub_sub_sub_cancel_right]
    exact log_separation p.property.pos p'.property.pos ((hP _).mp hp).2 ((hP _).mp hp').2
      (fun he ↦ hne (Nat.Primes.coe_nat_injective he))
  have hbound : ∀ p ∈ P, w p ∈ Set.Icc 0 M := fun p hp ↦ ⟨hw p,
    (hw' p).trans (weight_bound hb hX hf.log_bound ((hP _).mp hp))⟩
  have hmcard : N ≤ m ^ 100 := by exact_mod_cast hf.count
  have room : ((N : ℝ) * (P.card * P.card)) * (18 * δ) ≤ (log q / N / 2) / N := by
    refine le_trans ?_ hf.room
    gcongr
  obtain ⟨g, hdisp⟩ := exists_dispersing_mesh hB hN P x hδ
    (fun p hp p' hp' hne ↦ hf.spaced.trans_le (hspace p hp p' hp' hne)) room
  obtain ⟨a, ha, hsample⟩ := g.sample hdisp hW hlip hprob hf.window hδ
    (fun p hp p' hp' hne ↦ hf.width.trans_le (hspace p hp p' hp' hne))
    hM hbound hf.m_pos hf.tilt hf.union_bd
  obtain ⟨L, core, hreg, hscore⟩ := g.realize hb (zero_lt_one.trans hq) ha hmcard hδ
    hf.small hf.buffer hf.loss
  refine ⟨L, core, hreg, ?_⟩
  intro s hs
  have hs0 := H.pos_of_mem hs
  have ht : |log s| ≤ log b := by
    obtain ⟨hs₀, hs₁⟩ := hH hs
    refine abs_le.mpr ⟨?_, log_le_log hs0 hs₁⟩
    simpa using log_le_log (by positivity) hs₀
  have hsm := hsmooth s hs
  rw [tsum_eq_sum (s := P)] at hsm
  swap
  · intro p hp
    rw [if_neg, mul_zero]
    intro hv
    exact hp ((hP p).mpr (smooth_support hf.one_lt hX ht (by exact_mod_cast p.property.pos) hv))
  have herr : 2 * log b / log q * M + P.card * (M * (2 * (log q / N))) ≤
      (b : ℝ) / m / 2 := by
    refine le_trans ?_ hf.errors
    gcongr
  have Hfin := hsm.trans ((hsample _ ht).trans
    (add_le_add (add_le_add_left (hscore P hw hs0 hX) _) herr))
  change _ ≤ core.weight (s / X) w
  linarith only [Hfin]
end Round
theorem round_statement : RoundStatement := by
  intro q J hq hJ
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  filter_upwards [Round.eventually_fits (log_pos hq') hJ] with b h
  obtain ⟨_, _, hf⟩ := h
  exact Round.roundScale hq' hf
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Dominance ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection
noncomputable section
open Filter Real Set Topology
open scoped ComplexConjugate
def phase (c T u : ℝ) (z : ℂ) : ℂ :=
  (z - 1) * (T - u) + c * T / 2 * (z - 1) ^ 2
def score (c : ℝ) (z : ℂ) (v : ℝ) : ℝ :=
  (z.re - 1) * (1 - v) + c / 2 * ((z.re - 1) ^ 2 - z.im ^ 2)
variable {c : ℝ} {S : Finset ℂ}
lemma re_phase (c T u : ℝ) (z : ℂ) (hT : T ≠ 0) :
    (phase c T u z).re = score c z (u / T) * T := by
  simp [phase, score, pow_two]
  field_simp
lemma score_cont (c : ℝ) (z : ℂ) : Continuous (score c z) := by
  unfold score
  fun_prop
lemma scores_tie (hc : 0 < c) :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ z ∈ S, ∀ w ∈ S,
      score c z v = score c w v → z = w ∨ z = conj w := by
  rw [S.eventually_all]
  intro z _
  rw [S.eventually_all]
  intro w _
  by_cases h : score c z 0 = score c w 0
  · filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v) using by
      intro hv'
      unfold score at h hv'
      have hreal : z.re = w.re := mul_right_cancel₀ hv.ne' (by linarith)
      rw [hreal] at h
      have him : z.im ^ 2 = w.im ^ 2 := mul_left_cancel₀ hc.ne' (by linarith)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with hi | hi
      · left; exact Complex.ext hreal hi
      · right; exact Complex.ext hreal hi
  · have h' := ((score_cont c z).sub (score_cont c w)).continuousAt.eventually_ne
      (show (score c z 0 - score c w 0) ≠ 0 from sub_ne_zero.mpr h)
    filter_upwards [h'.filter_mono nhdsWithin_le_nhds] using fun v hv e =>
      (sub_ne_zero.mp hv e).elim
lemma leading_score (hc : 0 < c) {B radius : ℝ} (hr : 0 < radius)
    {ρ : ℂ} (hρ : ρ ∈ S) (hB : B < score c ρ 0) :
    ∃ z ∈ S, ∃ a b gap, 0 < a ∧ a < b ∧ b < radius ∧ 0 < gap ∧
      ∀ v ∈ Icc a b, B + gap ≤ score c z v ∧
        ∀ w ∈ S, w ≠ z → w ≠ conj z → score c w v + gap ≤ score c z v := by
  have hy : ∀ᶠ y in 𝓝[>] (0 : ℝ), B < score c ρ y :=
    ((score_cont c ρ).continuousAt.eventually (lt_mem_nhds hB)).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, hy, ⟨hy₀, hyr⟩, hsep⟩ :=
    (hy.and ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).and (scores_tie (S := S) hc))).exists
  obtain ⟨z, hz, hmax⟩ := S.exists_max_image (fun z => score c z y) ⟨ρ, hρ⟩
  have htop : ∀ᶠ v in 𝓝 y, B + (v - y) < score c z v :=
    (continuousAt_const.add (continuousAt_id.sub continuousAt_const)).eventually_lt
      (score_cont c z).continuousAt (by simpa using hy.trans_le (hmax _ hρ))
  have hrest : ∀ᶠ v in 𝓝 y, ∀ w ∈ S, w ≠ z → w ≠ conj z →
      score c w v + (v - y) < score c z v := by
    rw [S.eventually_all]
    intro w hw
    rw [eventually_all]
    intro hwz
    rw [eventually_all]
    intro hwz'
    apply ((score_cont c w).continuousAt.add
      (continuousAt_id.sub continuousAt_const)).eventually_lt (score_cont c z).continuousAt
    have : score c w y < score c z y := (hmax w hw).lt_of_ne (by
      intro e
      exact (hsep w hw z hz e).elim hwz hwz')
    simpa
  obtain ⟨b, hyb, hb⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds ((eventually_lt_nhds hyr).and (htop.and hrest)))
  obtain ⟨a, hya, hab⟩ := exists_between hyb
  refine ⟨z, hz, a, b, a - y, hy₀.trans hya, hab, (hb (right_mem_Icc.mpr hyb.le)).1,
    sub_pos.mpr hya, ?_⟩
  rintro v ⟨hav, hvb⟩
  obtain ⟨_, htop', hrest'⟩ := hb ⟨hya.le.trans hav, hvb⟩
  exact ⟨by linarith, fun w hw hwz hwz' => by linarith [hrest' w hw hwz hwz']⟩
lemma cos_interval_pos {γ : ℝ} (hγ : 0 < γ) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ θ t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), 1 / 2 ≤ cos (θ - γ * u) := by
  have h : ∀ᶠ v in 𝓝 (0 : ℝ), 1 / 2 < cos (-γ * v) :=
    (show ContinuousAt (fun v => cos (-γ * v)) 0 from by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  obtain ⟨ℓ, hℓ, hinterval⟩ :=
    mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds h)
  have hperiod : 0 < 2 * π / γ := by positivity
  refine ⟨2 * π / γ + ℓ, ℓ, add_pos hperiod hℓ, hℓ, fun θ t => ?_⟩
  obtain ⟨n, ⟨hn, hn'⟩, _⟩ := existsUnique_add_zsmul_mem_Ico hperiod (θ / γ) t
  let x := θ / γ + n • (2 * π / γ)
  refine ⟨x, hn, by simpa [x, add_assoc] using add_le_add_left hn'.le ℓ, ?_⟩
  rintro u ⟨hu, hu'⟩
  have he : θ - γ * u = -γ * (u - x) - n * (2 * π) := by
    simp only [x, zsmul_eq_mul]
    field_simp
    ring
  rw [he, cos_sub_int_mul_two_pi]
  have : 1 / 2 < cos (-γ * (u - x)) := hinterval ⟨by linarith, by linarith⟩
  exact this.le
lemma phase_windows (c : ℝ) (z A : ℂ) (harg : z.im = 0 → A.arg = 0) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), 1 / 2 ≤ cos (A.arg + (phase c T u z).im) := by
  have lin (T u : ℝ) :
      A.arg + (phase c T u z).im = A.arg + (phase c T 0 z).im - z.im * u := by
    simp [phase]
    ring
  rcases lt_trichotomy 0 z.im with h | h | h
  · obtain ⟨L, ℓ, hL, hℓ, hw⟩ := cos_interval_pos h
    refine ⟨L, ℓ, hL, hℓ, fun T t => ?_⟩
    obtain ⟨x, lo, hi, hx⟩ := hw (A.arg + (phase c T 0 z).im) t
    exact ⟨x, lo, hi, fun u hu => by rw [lin]; exact hx _ hu⟩
  · refine ⟨1, 1, one_pos, one_pos, fun T t => ⟨t, le_rfl, le_rfl, fun u _ => ?_⟩⟩
    norm_num [phase, harg h.symm, ← h, pow_two]
  · obtain ⟨L, ℓ, hL, hℓ, hw⟩ := cos_interval_pos (neg_pos.mpr h)
    refine ⟨L, ℓ, hL, hℓ, fun T t => ?_⟩
    obtain ⟨x, lo, hi, hx⟩ := hw (-(A.arg + (phase c T 0 z).im)) t
    refine ⟨x, lo, hi, fun u hu => ?_⟩
    rw [lin, ← cos_neg]
    convert hx u hu using 2
    ring
lemma leading_term (A e : ℂ) (hcos : 1 / 2 ≤ cos (A.arg + e.im)) :
    (‖A‖ / 2) * exp e.re ≤ (A * Complex.exp e).re := by
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I A, mul_assoc, ← Complex.exp_add]
  simpa [Complex.exp_re, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hcos (mul_nonneg (norm_nonneg A) (exp_pos e.re).le)
lemma sum_lower_bound {z : ℂ} (hz : z ∈ S) (C : ℂ → ℂ) (hnz : C z ≠ 0)
    (hconj : C (conj z) = conj (C z)) {B gap : ℝ} (hgap : 0 < gap) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      B + gap ≤ score c z (u / T) →
      (∀ w ∈ S, w ≠ z → w ≠ conj z → score c w (u / T) + gap ≤ score c z (u / T)) →
      1 / 2 ≤ cos ((C z).arg + (phase c T u z).im) →
      exp (B * T) ≤ ∑ w ∈ S, (C w * Complex.exp (phase c T u w)).re := by
  classical
  let K := ∑ w ∈ S.erase z, ‖C w‖
  have hsmall : ∀ᶠ T in atTop, (1 + K) * exp (-gap * T) ≤ ‖C z‖ / 2 := by
    have hl : Tendsto (fun T => exp (-gap * T)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hgap))
    exact (hl.const_mul (1 + K)).eventually (ge_mem_nhds (by rw [mul_zero]; positivity))
  filter_upwards [hsmall, eventually_gt_atTop 0] with T hsmall hT u hB hrest hcos
  let lead := exp (phase c T u z).re
  let minor := exp (-gap * T) * lead
  have lead_nn : 0 ≤ lead := (exp_pos _).le
  have minor_nn : 0 ≤ minor := by unfold minor; positivity
  have hlead : ‖C z‖ / 2 * lead ≤ (C z * Complex.exp (phase c T u z)).re :=
    leading_term _ _ hcos
  have minor_bound {s} (hs : s + gap ≤ score c z (u / T)) : exp (s * T) ≤ minor := by
    unfold minor lead
    rw [← exp_add, re_phase _ _ _ _ hT.ne', exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hs hT.le]
  have htail : -(K * minor) ≤
      ∑ w ∈ S.erase z, (C w * Complex.exp (phase c T u w)).re := by
    dsimp only [K]
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    rcases eq_or_ne w (conj z) with rfl | hwz
    · have hphase : phase c T u (conj z) = conj (phase c T u z) := by simp [phase, map_ofNat]
      rw [hphase, hconj, Complex.exp_conj, ← map_mul, Complex.conj_re]
      exact (neg_nonpos.mpr (by positivity)).trans (le_trans (by positivity) hlead)
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
    rw [neg_le]
    apply le_trans (le_trans (neg_le_abs _) (Complex.abs_re_le_norm _))
    rw [norm_mul, Complex.norm_exp, re_phase _ _ _ _ hT.ne']
    exact mul_le_mul_of_nonneg_left (minor_bound (hrest _ hmem hne hwz)) (norm_nonneg _)
  have hlast : minor + K * minor ≤ ‖C z‖ / 2 * lead := by
    simpa [minor, mul_assoc, add_mul] using mul_le_mul_of_nonneg_right hsmall lead_nn
  rw [← Finset.add_sum_erase _ _ hz]
  linarith [minor_bound hB]
variable {G : Type*} [Fintype G]
lemma choose_coefficient {z : ℂ} (C : G → ℂ → ℂ) (hnz : ∃ g, C g z ≠ 0)
    (hconj : ∀ g, C g (conj z) = conj (C g z)) (hsum : z.im = 0 → ∑ g, C g z = 0) :
    ∃ g, C g z ≠ 0 ∧ (z.im = 0 → (C g z).arg = 0) := by
  obtain ⟨g, hg⟩ := hnz
  by_cases h : z.im = 0
  swap
  · exact ⟨g, hg, fun H => (h H).elim⟩
  have him (k) : (C k z).im = 0 := Complex.conj_eq_iff_im.mp (by
    rw [← hconj, Complex.conj_eq_iff_im.mpr h])
  have hpos : ∃ k, 0 < (C k z).re := by
    by_contra! hnonpos
    have : ∑ k, (C k z).re < 0 :=
      Finset.sum_neg' (fun _ _ => hnonpos _) ⟨g, Finset.mem_univ _, (hnonpos g).lt_of_ne
        (fun e => hg (Complex.ext e (him _)))⟩
    rw [← Complex.re_sum, hsum h, Complex.zero_re] at this
    exact lt_irrefl _ this
  obtain ⟨k, hk⟩ := hpos
  exact ⟨k, fun e => by simp [e] at hk, fun _ => Complex.arg_eq_zero_iff.mpr ⟨hk.le, him _⟩⟩
theorem dominant_windows (hc : 0 < c) {B radius : ℝ} (hr : 0 < radius)
    {ρ : ℂ} (hρ : ρ ∈ S) (hB : B < score c ρ 0)
    (C : G → ℂ → ℂ) (hnz : ∀ z ∈ S, ∃ g, C g z ≠ 0)
    (hconj : ∀ z ∈ S, ∀ g, C g (conj z) = conj (C g z))
    (hsum : ∀ z ∈ S, z.im = 0 → ∑ g, C g z = 0) :
    ∃ g : G, ∃ a b L ℓ : ℝ, 0 < a ∧ a < b ∧ b < radius ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ᶠ T in atTop, ∀ t, a * T ≤ t → t + L ≤ b * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ),
          exp (B * T) ≤ ∑ z ∈ S, (C g z * Complex.exp (phase c T u z)).re := by
  obtain ⟨z, hz, a, b, gap, ha, hab, hb, hgap, hs⟩ := leading_score hc hr hρ hB
  obtain ⟨g, hnz', harg⟩ := choose_coefficient C (hnz z hz) (hconj z hz) (hsum z hz)
  obtain ⟨L, ℓ, hL, hℓ, hwin⟩ := phase_windows c z (C g z) harg
  refine ⟨g, a, b, L, ℓ, ha, hab, hb, hL, hℓ, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    sum_lower_bound (c := c) (B := B) hz (C g) hnz' (hconj z hz g) hgap] with T hT hsum' t ht ht'
  obtain ⟨x, hx, hx', hw⟩ := hwin T t
  refine ⟨x, hx, hx', fun u hu => ?_⟩
  have hinter : u / T ∈ Icc a b :=
    ⟨(le_div_iff₀ hT).mpr ((ht.trans hx).trans hu.1),
     (div_le_iff₀ hT).mpr ((hu.2.trans hx').trans ht')⟩
  exact hsum' u (hs _ hinter).1 (hs _ hinter).2 (hw _ hu)
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter
open scoped ComplexConjugate
def Selects : Prop :=
  ∀ {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ},
    Gaussian.Explicit w r →
    (∀ g, r g 1 = 1 / (d : ℂ)) →
    (∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z)) →
    (∀ x : ℝ, 1 / 2 < x → x < 1 → ∑ g, r g x = 0) →
    (∃ (g : G) (z : ℂ), 1 / 2 < z.re ∧ z.re < 1 ∧ r g z ≠ 0) →
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q →
      ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        let m := b ^ J
        ∃ H, RegularH b m c H ∧ Smoothed b m q H d (w g)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Proof ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Selection
noncomputable section
open Filter Real Set Topology
def delta (J : ℕ) : ℝ := 50 / (2 * J + 100)
lemma delta_pos (J : ℕ) : 0 < delta J := by
  unfold delta
  positivity
lemma delta_limit : Tendsto delta atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_add_const_right _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
lemma error_margin {b m T δ : ℝ} (hb : 4 ≤ b) (hm : 0 < m)
    (hb' : δ * T = 50 * log b) (hm' : log m = (1 / 2 - δ) * T) :
    2 * (b / m) + exp ((-1 / 2 + 5 * δ) * T) ≤ exp ((-1 / 2 + 6 * δ) * T) := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 0 < log b := log_pos (by linarith)
  have hsurplus : 4 ≤ exp (δ * T) :=
    le_trans hb ((log_le_iff_le_exp hb₀).mp (by linarith))
  have hbase : b / m ≤ exp ((-1 / 2 + 5 * δ) * T) := by
    rw [← log_le_iff_le_exp (by positivity), log_div hb₀.ne' hm.ne']
    linarith
  rw [show (-1 / 2 + 6 * δ) * T = δ * T + (-1 / 2 + 5 * δ) * T by ring, exp_add]
  exact le_trans (by linarith [exp_pos ((-1 / 2 + 5 * δ) * T)])
    (mul_le_mul_of_nonneg_right hsurplus (exp_pos _).le)
lemma scale_logs (J : ℕ) (b : ℕ) :
    let m := b ^ J
    let T := log (Xval b m)
    delta J * T = 50 * log b ∧ log m = (1 / 2 - delta J) * T := by
  simp only [delta, Xval, Nat.cast_pow, ← pow_mul, ← pow_add, log_pow]
  constructor <;> push_cast <;> field_simp
  ring
lemma scale_limit (J : ℕ) :
    Tendsto (fun b : ℕ => log (Xval b (b ^ J))) atTop atTop := by
  refine tendsto_log_atTop.comp ?_
  simpa only [Function.comp_def, Xval, Nat.cast_pow, ← pow_mul, ← pow_add] using
    (tendsto_pow_atTop (α := ℝ) (show J * 2 + 100 ≠ 0 by omega)).comp
      tendsto_natCast_atTop_atTop
lemma pack {lo hi L ℓ : ℝ} (hlo : 0 < lo) (hwidth : lo < hi) (hL : 0 < L) (hℓ : 0 < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (b m : ℕ) (T : ℝ) (P : ℝ → Prop), 1 ≤ b →
      1 / c ≤ log m → log m ≤ T → hi * T ≤ log b →
      (∀ t, lo * T ≤ t → t + L ≤ hi * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ), P u) →
      ∃ H, RegularH b m c H ∧
        ∀ s ∈ H.carrier, log s ∈ Icc 0 (log b) ∧ P (log s) := by
  classical
  obtain ⟨c, hc, hc₁, hcℓ, hcL⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ c ≤ ℓ ∧ c ≤ (hi - lo) / (2 * L) :=
    ⟨min _ (min _ _), by positivity, min_le_left ..,
      (min_le_right ..).trans (min_le_left ..), (min_le_right ..).trans (min_le_right ..)⟩
  refine ⟨c, hc, ?_⟩
  intro b m T P hb hm hmT hTb hblock
  have hlogm : 0 < log m := lt_of_lt_of_le (by positivity) hm
  have hT := hlogm.trans_le hmT
  let n := ⌈c * log m⌉₊
  have hn : (n : ℝ) ≤ 2 * c * log m := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ c * log m by positivity),
      (div_le_iff₀ hc).mp hm]
  have hfit : lo * T + n * L ≤ hi * T := by
    calc
      _ ≤ lo * T + 2 * c * T * L := by gcongr; exact hn.trans (by gcongr)
      _ ≤ lo * T + (hi - lo) * T := by
        rw [show 2 * c * T * L = (c * (2 * L)) * T by ring]
        gcongr
        exact (le_div_iff₀ (by positivity)).mp hcL
      _ = _ := by ring
  let t (i : Fin n) := lo * T + (i.val : ℝ) * L
  have htlo (i : Fin n) : lo * T ≤ t i := le_add_of_nonneg_right (by positivity)
  have hthi (i : Fin n) : t i + L ≤ hi * T := by
    have hin : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    unfold t
    linarith [mul_le_mul_of_nonneg_right hin hL.le]
  choose x hlo' hhi' hP using fun i => hblock (t i) (htlo i) (hthi i)
  let p (i : Fin n) := (exp (x i), exp (x i + ℓ))
  have hlt (i) : (p i).1 < (p i).2 := exp_lt_exp.mpr (lt_add_of_pos_right _ hℓ)
  have hsep {i j} (h : i < j) : (p i).2 ≤ (p j).1 := by
    apply exp_le_exp.mpr
    refine (hhi' i).trans (le_trans ?_ (hlo' j))
    have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    unfold t
    linarith [mul_le_mul_of_nonneg_right this hL.le]
  have hmono : StrictMono (fun i => (p i).1) := fun _ _ h => (hlt _).trans_le (hsep h)
  let emb : Fin n ↪ ℝ × ℝ :=
    ⟨p, fun _ _ e => hmono.injective (congrArg Prod.fst e)⟩
  let H : Band :=
    { intervals := Finset.univ.map emb
      pos := by
        intro z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        exact exp_pos _
      lt := by
        intro z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        exact hlt _
      separated := by
        intro z hz z' hz' h
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hz'
        exact (lt_or_gt_of_ne (ne_of_apply_ne _ h)).imp hsep hsep }
  have hcard : H.card = n := by simp [Band.card, H]
  have hgood : ∀ s ∈ H.carrier, log s ∈ Icc 0 (log b) ∧ P (log s) := by
    intro s hs
    have hpos := H.pos_of_mem hs
    obtain ⟨z, hz, hs₁, hs₂⟩ := H.mem_carrier.mp hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    have hinter : log s ∈ Icc (x i) (x i + ℓ) :=
      ⟨(le_log_iff_exp_le hpos).mpr hs₁, (log_le_iff_le_exp hpos).mpr hs₂⟩
    exact ⟨⟨le_trans (by positivity) (((htlo i).trans (hlo' i)).trans hinter.1),
      ((hinter.2.trans (hhi' i)).trans (hthi i)).trans hTb⟩, hP _ _ hinter⟩
  refine ⟨H, ⟨?_, ?_, ?_, ?_⟩, hgood⟩
  · intro s hs
    have hb₁ : 1 ≤ (b : ℝ) := by exact_mod_cast hb
    have hpos := H.pos_of_mem hs
    obtain ⟨⟨hs₁, hs₂⟩, -⟩ := hgood s hs
    exact ⟨(div_le_one_of_le₀ hb₁ (by linarith)).trans ((log_nonneg_iff hpos).mp hs₁),
      (log_le_log_iff hpos (by linarith)).mp hs₂⟩
  · rw [hcard]
    exact Nat.le_ceil _
  · rw [hcard]
    refine hn.trans (mul_le_mul_of_nonneg_right ?_ hlogm.le)
    exact le_trans (by linarith) ((one_le_inv₀ hc).mpr (by linarith))
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    change c ≤ log (exp (x i + ℓ)) - log (exp (x i))
    simpa
end
end Selection
open Selection Filter Real Set Topology
theorem selects : Selects := by
  intro G _ w r d hexp hmain hconj hreal hpole
  obtain ⟨g₀, ρ, hρ₀, hρ₁, hρ⟩ := hpole
  have hsmall := delta_limit.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))
  have hsmall' := delta_limit.eventually
    (gt_mem_nhds (div_pos (sub_pos.mpr hρ₀) (show (0 : ℝ) < 10 by norm_num)))
  filter_upwards [eventually_gt_atTop 0, hsmall, hsmall'] with J hJ hδ₁ hδ₂ q hq
  let δ := delta J
  have hδ := delta_pos J
  have hρδ : 1 / 2 + 10 * δ < ρ.re := by
    change δ < _ at hδ₂
    linarith
  let B := -1 / 2 + 6 * δ
  have hnear : ∀ᶠ c in 𝓝[>] (0 : ℝ), B < score c ρ 0 := by
    have hc : Continuous (fun c => score c ρ 0) := by unfold score; fun_prop
    have : B < score 0 ρ 0 := by unfold score B; linarith
    exact (hc.continuousAt.eventually (lt_mem_nhds this)).filter_mono nhdsWithin_le_nhds
  specialize hexp δ hδ hδ₁ ρ hρδ hρ₁ ⟨g₀, hρ⟩
  obtain ⟨c, hc, hscore, S, hρS, _, hS, hnz, hexp⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hnear.and hexp)).exists
  obtain ⟨A, hA, hAc, _, hexp⟩ := hexp (log q) (log_pos (by exact_mod_cast hq))
  let C (g : G) (z : ℂ) := r g z * A z
  have hd := dominant_windows hc (div_pos hδ (show (0 : ℝ) < 50 by norm_num)) hρS hscore C
    (fun z hz => (hnz z hz).imp fun g hg => mul_ne_zero hg (hA _ hz))
    (by
      intro z hz g
      unfold C
      rw [map_mul, hconj _ _ (hS _ hz).1, hAc _ hz])
    (by
      intro z hz him
      have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
      have h := hreal z.re (hS z hz).1 (hS z hz).2
      simp only [he] at h
      simp only [C, ← Finset.sum_mul, h, zero_mul])
  obtain ⟨g, lo, hi, L, ℓ, hlo, hwidth, hhi, hL, hℓ, hd⟩ := hd
  obtain ⟨k, hk, hpack⟩ := pack hlo hwidth hL hℓ
  refine ⟨g, k, hk, ?_⟩
  have hm : Tendsto (fun b : ℕ => log ((b ^ J : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop hJ.ne'))
  filter_upwards [eventually_ge_atTop 4, hm.eventually (eventually_ge_atTop (1 / k)),
    (scale_limit J).eventually hd, (scale_limit J).eventually hexp] with b hb hm₁ hd hexp
  let m := b ^ J
  let T := log (Xval b m)
  obtain ⟨hscale, hm₂⟩ := scale_logs J b
  have hb' : 1 < (b : ℝ) := by exact_mod_cast show 1 < b from by omega
  have hlog := log_pos hb'
  have hT : 0 < T := pos_of_mul_pos_right (by rw [hscale]; positivity) hδ.le
  have hmT : log m ≤ T := by
    rw [hm₂]
    exact mul_le_of_le_one_left hT.le (by linarith)
  have hhiT : hi * T ≤ log b := by
    linarith [mul_le_mul_of_nonneg_right hhi.le hT.le]
  obtain ⟨H, hH, hgood⟩ := hpack b m T _ (by omega) hm₁ hmT hhiT hd
  obtain ⟨W, hW, hlip, hper, hbound⟩ := hexp
  refine ⟨H, hH, W, hW, hlip, hper, ?_⟩
  intro s hs
  obtain ⟨⟨hs₀, hslog⟩, hsum⟩ := hgood s hs
  refine le_trans ?_ (hbound g (log s) _ (by rw [abs_of_nonneg hs₀]; linarith) (by linarith))
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast pow_pos (show 0 < b by omega) J
  have hmarg := error_margin (by exact_mod_cast hb) hm₀ hscale hm₂
  have hmain' : log q / d = log q * (r g 1).re := by
    rw [hmain, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, mul_one_div]
  rw [hmain', add_sub_assoc]
  exact add_le_add le_rfl (le_sub_iff_add_le.mpr (hmarg.trans hsum))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle ===
section
noncomputable section
open scoped Real Topology
open Complex Set Filter MeasureTheory
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
def xy (x y : ℝ) : ℂ := x + y * I
@[simp] lemma xy_re (x y : ℝ) : (xy x y).re = x := by simp [xy]
@[simp] lemma xy_im (x y : ℝ) : (xy x y).im = y := by simp [xy]
def verticalEdge (f : ℂ → ℂ) (x c d : ℝ) : ℂ :=
  (∫ t in c..d, f (xy x t)) / (2 * π)
def horizontalEdge (f : ℂ → ℂ) (y a b : ℝ) : ℂ :=
  (∫ t in a..b, f (xy t y)) / (2 * π * I)
def boundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  verticalEdge f b c d - verticalEdge f a c d + (horizontalEdge f c a b - horizontalEdge f d a b)
def closedRect (a b c d : ℝ) : Set ℂ := (uIcc a b) ×ℂ (uIcc c d)
def innerRect (a b c d : ℝ) : Set ℂ := (Ioo a b) ×ℂ (Ioo c d)
variable {f g : ℂ → ℂ} {a b c d x y : ℝ}
def edges (a b c d : ℝ) := closedRect a b c d \ innerRect a b c d
private lemma mem_verticalEdge (hx : x = a ∨ x = b) (hy : y ∈ uIcc c d) : xy x y ∈ edges a b c d := by
  rcases hx with rfl|rfl <;> simp [edges, closedRect, innerRect, mem_reProdIm, hy]
private lemma mem_horizontalEdge (hy : y = c ∨ y = d) (hx : x ∈ uIcc a b) : xy x y ∈ edges a b c d := by
  rcases hy with rfl|rfl <;> simp [edges, closedRect, innerRect, mem_reProdIm, hx]
lemma verticalEdge_sub (hf : ContinuousOn (fun y => f (xy x y)) (uIcc c d))
    (hg : ContinuousOn (fun y => g (xy x y)) (uIcc c d)) :
    verticalEdge (fun z => f z - g z) x c d = verticalEdge f x c d - verticalEdge g x c d := by
  rw [verticalEdge, verticalEdge, verticalEdge, intervalIntegral.integral_sub hf.intervalIntegrable
    hg.intervalIntegrable, sub_div]
lemma horizontalEdge_sub (hf : ContinuousOn (fun x => f (xy x y)) (uIcc a b))
    (hg : ContinuousOn (fun x => g (xy x y)) (uIcc a b)) :
    horizontalEdge (fun z => f z - g z) y a b = horizontalEdge f y a b - horizontalEdge g y a b := by
  rw [horizontalEdge, horizontalEdge, horizontalEdge, intervalIntegral.integral_sub hf.intervalIntegrable
    hg.intervalIntegrable, sub_div]
lemma verticalEdge_continuousOn {s : Set ℂ} (hf : ContinuousOn f s)
    (hx : ∀ ⦃y⦄, y ∈ uIcc c d → xy x y ∈ s) :
    ContinuousOn (fun y => f (xy x y)) (uIcc c d) :=
  hf.comp' (by unfold xy; fun_prop) hx
lemma horizontalEdge_continuousOn {s : Set ℂ} (hf : ContinuousOn f s)
    (hy : ∀ ⦃x⦄, x ∈ uIcc a b → xy x y ∈ s) :
    ContinuousOn (fun x => f (xy x y)) (uIcc a b) :=
  hf.comp' (by unfold xy; fun_prop) hy
lemma boundaryIntegral_sub (hf : ContinuousOn f (edges a b c d)) (hg : ContinuousOn g (edges a b c d)) :
    boundaryIntegral (fun z => f z - g z) a b c d = boundaryIntegral f a b c d - boundaryIntegral g a b c d := by
  unfold boundaryIntegral
  have V (x : ℝ) (h : x = a ∨ x = b) := verticalEdge_sub (verticalEdge_continuousOn hf (fun ⦃_⦄ => mem_verticalEdge h))
    (verticalEdge_continuousOn hg (fun ⦃_⦄ => mem_verticalEdge h))
  have H (y : ℝ) (h : y = c ∨ y = d) := horizontalEdge_sub (horizontalEdge_continuousOn hf (fun ⦃_⦄ => mem_horizontalEdge h))
    (horizontalEdge_continuousOn hg (fun ⦃_⦄ => mem_horizontalEdge h))
  rw [V b (.inr rfl), V a (.inl rfl), H c (.inl rfl), H d (.inr rfl)]
  abel
lemma boundaryIntegral_mul (m : ℂ) :
    boundaryIntegral (fun z => m * f z) a b c d = m * boundaryIntegral f a b c d := by
  unfold boundaryIntegral verticalEdge horizontalEdge
  simp only [intervalIntegral.integral_const_mul]
  ring
lemma verticalEdge_congr (h : ∀ y ∈ uIcc c d, f (xy x y) = g (xy x y)) :
    verticalEdge f x c d = verticalEdge g x c d := by
  unfold verticalEdge; congr 1; exact intervalIntegral.integral_congr h
lemma horizontalEdge_congr (h : ∀ x ∈ uIcc a b, f (xy x y) = g (xy x y)) :
    horizontalEdge f y a b = horizontalEdge g y a b := by
  unfold horizontalEdge; congr 1; exact intervalIntegral.integral_congr h
lemma boundaryIntegral_congr (h : EqOn f g (edges a b c d)) : boundaryIntegral f a b c d = boundaryIntegral g a b c d :=
  congrArg₂ (·+·) (congrArg₂ (·-·)
    (verticalEdge_congr fun _ hy => h (mem_verticalEdge (.inr rfl) hy))
    (verticalEdge_congr fun _ hy => h (mem_verticalEdge (.inl rfl) hy)))
    (congrArg₂ (·-·)
    (horizontalEdge_congr fun _ hx => h (mem_horizontalEdge (.inl rfl) hx))
    (horizontalEdge_congr fun _ hx => h (mem_horizontalEdge (.inr rfl) hx)))
lemma boundaryIntegral_zero (h : DifferentiableOn ℂ f (closedRect a b c d)) :
    boundaryIntegral f a b c d = 0 := by
  have T := integral_boundary_rect_eq_zero_of_differentiableOn f
    (xy a c) (xy b d) (by simpa only [xy_re, xy_im])
  simp only [xy_re, xy_im, smul_eq_mul] at T
  unfold boundaryIntegral verticalEdge horizontalEdge
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  unfold xy
  linear_combination T
private lemma int_log {l : ℝ → ℂ} (v : ℂ) {m : ℂ} (hm : m ≠ 0)
    (hl : ∀ t, HasDerivAt l v t) (hs : ∀ t, m * l t ∈ slitPlane) :
    v * (∫ t in a..b, (l t)⁻¹) = log (m * l b) - log (m * l a) := by
  have hne (t) := right_ne_zero_of_mul (slitPlane_ne_zero (hs t))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log (m * l t)) ?_ ?_
  · intro t _
    have e := (hasDerivAt_log (hs t)).scomp t ((hl t).const_mul m)
    rw [smul_eq_mul, show m * v * (m * l t)⁻¹ = v * (l t)⁻¹ by field_simp] at e
    exact e
  · refine Continuous.intervalIntegrable (continuous_const.mul ?_) _ _
    exact (continuous_iff_continuousAt.mpr (fun t => (hl t).continuousAt)).inv₀ hne
private lemma log_neg_pos {z : ℂ} (h : 0 < z.im) : log (-z) = log z - π * I := by
  simp only [log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h, ofReal_sub]
  ring
private lemma log_neg_neg {z : ℂ} (h : z.im < 0) : log (-z) = log z + π * I := by
  simp only [log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h, ofReal_add]
  ring
lemma boundaryIntegral_inv {p : ℂ} (hp : p ∈ innerRect a b c d) :
    boundaryIntegral (fun z => (z-p)⁻¹) a b c d = 1 := by
  obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ := mem_reProdIm.mp hp
  have co (t : ℝ) : HasDerivAt ofReal 1 t := by simpa using! ofRealCLM.hasDerivAt (x := t)
  have H (y t) : HasDerivAt (fun s => xy s y - p) 1 t :=
    ((co t).add_const _).sub_const _
  have V (x t) : HasDerivAt (fun s => xy x s - p) I t := by
    unfold xy
    simpa only [one_mul] using ((((co t).mul_const I).const_add (x : ℂ)).sub_const p)
  have C := int_log (a := a) (b := b) 1 one_ne_zero (H c)
    (fun _ => Or.inr (by simpa using sub_ne_zero.mpr hc.ne))
  have D := int_log (a := a) (b := b) 1 one_ne_zero (H d)
    (fun _ => Or.inr (by simpa using sub_ne_zero.mpr hd.ne'))
  have B := int_log (a := c) (b := d) I one_ne_zero (V b)
    (fun _ => Or.inl (by simpa using sub_pos.mpr hb))
  have A := int_log (a := c) (b := d) I (neg_ne_zero.mpr one_ne_zero) (V a)
    (fun _ => Or.inl (by simpa using sub_pos.mpr ha))
  simp only [one_mul, neg_mul] at A B C D
  rw [log_neg_pos (by simpa), log_neg_neg (by simpa)] at A
  unfold boundaryIntegral verticalEdge horizontalEdge
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  simp only [one_div]
  linear_combination B - A + C - D
lemma rect_nhds {p : ℂ} (hp : p ∈ innerRect a b c d) :
    closedRect a b c d ∈ 𝓝 p := by
  refine mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hp) ?_
  intro z hz
  obtain ⟨hx, hy⟩ := mem_reProdIm.mp hz
  exact mem_reProdIm.mpr ⟨Icc_subset_uIcc (Ioo_subset_Icc_self hx),
    Icc_subset_uIcc (Ioo_subset_Icc_self hy)⟩
lemma residues {s : Finset ℂ} {r : ℂ → ℂ} (hs : ∀ p ∈ s, p ∈ innerRect a b c d)
    (hf : DifferentiableOn ℂ f (closedRect a b c d \ s))
    (hr : ∀ p ∈ s, Tendsto (fun z => f z * (z-p)) (𝓝[≠] p) (𝓝 (r p))) :
    boundaryIntegral f a b c d = ∑ p ∈ s, r p := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty]
    exact boundaryIntegral_zero (by simpa using hf)
  | @insert p s hp ih =>
    have hi := hs p (Finset.mem_insert_self ..)
    let j := fun z => r p * (z-p)⁻¹
    let g := fun z => f z - j z
    let u := closedRect a b c d \ s
    let G := Function.update g p ((𝓝[≠] p).limUnder g)
    have dj (z : ℂ) (hz : z ≠ p) : DifferentiableAt ℂ j z := by
      have := sub_ne_zero.mpr hz
      unfold j
      fun_prop
    have dG : DifferentiableOn ℂ G u := by
      apply differentiableOn_update_limUnder_of_isLittleO
      · exact inter_mem (rect_nhds hi) (s.finite_toSet.isClosed.isOpen_compl.mem_nhds hp)
      · refine (hf.mono ?_).sub (fun z hz => (dj z hz.2).differentiableWithinAt)
        intro z hz
        exact ⟨hz.1.1, fun h => (Finset.mem_insert.mp h).elim hz.2 hz.1.2⟩
      · rw [Asymptotics.isLittleO_iff_tendsto]
        · have hz : Tendsto (fun z : ℂ => z - p) (𝓝[≠] p) (𝓝 (p-p)) :=
            tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const p)
          have hh := ((hr p (Finset.mem_insert_self ..)).sub_const (r p)).sub
            (hz.const_mul (g p))
          simp only [sub_self, mul_zero] at hh
          refine hh.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz'
          have := sub_ne_zero.mpr (show z ≠ p from hz')
          dsimp [g, j]
          field_simp
        · simp [sub_eq_zero]
    have rest : boundaryIntegral G a b c d = ∑ q ∈ s, r q := by
      refine ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) dG ?_
      intro q hq
      have hqp : q ≠ p := ne_of_mem_of_not_mem hq hp
      have hj := tendsto_nhdsWithin_of_tendsto_nhds (s := {q}ᶜ)
        ((dj q hqp).continuousAt.tendsto.mul (tendsto_id.sub_const q))
      have t := (hr q (Finset.mem_insert_of_mem hq)).sub hj
      simp only [id_eq, sub_self, mul_zero, sub_zero] at t
      refine t.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds hqp)]
        with z (hz : z ≠ p)
      simp [G, hz, g, sub_mul]
    have outside {z} (hz : z ∈ edges a b c d) : z ≠ p :=
      fun e => hz.2 (e.symm ▸ hi)
    have eg : EqOn G g (edges a b c d) := fun _ hz => Function.update_of_ne (outside hz) ..
    have cf : ContinuousOn f (edges a b c d) := hf.continuousOn.mono fun _ hz =>
      ⟨hz.1, fun hm => hz.2 (hs _ hm)⟩
    have cj : ContinuousOn j (edges a b c d) := fun z hz =>
      (dj z (outside hz)).continuousAt.continuousWithinAt
    rw [Finset.sum_insert hp, ← rest, boundaryIntegral_congr eg, boundaryIntegral_sub cf cj]
    unfold j
    rw [boundaryIntegral_mul, boundaryIntegral_inv hi, mul_one]
    abel
end OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Contour ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate
structure GoodBox (F r : ℂ → ℂ) (S : Finset ℂ) (δ c a H : ℝ) : Prop where
  left : a ∈ Icc (1 / 2) (1 / 2 + δ)
  width : a < 2
  pos : 0 < H
  high : 32 ≤ c * H ^ 2
  interior (z : ℂ) (hz : z ∈ S) : z.re ∈ Ioo a 2 ∧ z.im ∈ Ioo (-H) H
  regular (z : ℂ) (hx : z.re ∈ Icc a 2) (hy : z.im ∈ Icc (-H) H) (hz : z ∉ S) :
    DifferentiableAt ℂ F z
  residue (z : ℂ) (hz : z ∈ S) :
    Tendsto (fun s => F s * (s - z)) (𝓝[≠] z) (𝓝 (r z))
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
open Complex (I)
variable {F r : ℂ → ℂ} {S : Finset ℂ} {δ c a H T t : ℝ}
private lemma GoodBox.eval (B : GoodBox F r S δ c a H) (v t : ℝ) :
    boundaryIntegral (fun z => F z * kernel v t z) a 2 (-H) H = ∑ z ∈ S, r z * kernel v t z := by
  apply residues
  · intro z hz
    exact Complex.mem_reProdIm.mpr (B.interior z hz)
  · intro z hz
    have hm := Complex.mem_reProdIm.mp hz.1
    rw [uIcc_of_le B.width.le, uIcc_of_le (by linarith [B.pos] : -H ≤ H)] at hm
    exact ((B.regular z hm.1 hm.2 hz.2).mul (differentiable_kernel _ _ z)).differentiableWithinAt
  · intro z hz
    refine ((B.residue z hz).mul
      ((differentiable_kernel _ _ z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    exact Eventually.of_forall fun s => mul_right_comm (F s) _ _
private lemma edge {p q : ℝ} (hpq : p ≤ q) (z : ℝ → ℂ) (d : ℂ)
    (hz : Continuous z)
    (hF : ∀ x ∈ Icc p q, DifferentiableAt ℂ F (z x))
    (hk : ∀ T t : ℝ, Window δ c T t → ∀ x ∈ Icc p q,
      ‖kernel (c * T) t (z x)‖ ≤ err δ T) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖(∫ x in p..q, F (z x) * kernel (c * T) t (z x)) / d‖ ≤ C * err δ T := by
  have hc : ContinuousOn (fun x => F (z x)) (Icc p q) :=
    fun x hx => ((hF x hx).continuousAt.comp hz.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨M * |q - p| / ‖d‖, fun T t ht => ?_⟩
  rw [norm_div, div_mul_eq_mul_div, mul_right_comm M]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le hpq] at hx
  have hx' := Ioc_subset_Icc_self hx
  rw [norm_mul]
  exact mul_le_mul (hM x hx') (hk T t ht x hx') (norm_nonneg _)
    ((norm_nonneg _).trans (hM x hx'))
private lemma GoodBox.bound_verticalEdge (B : GoodBox F r S δ c a H) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖verticalEdge (fun z => F z * kernel (c * T) t z) a (-H) H‖ ≤ C * err δ T := by
  refine edge (by linarith [B.pos] : -H ≤ H) (xy a) _ (by unfold xy; fun_prop) ?_ ?_
  · intro y hy
    apply B.regular _ (by simp [B.width.le]) (by simpa)
    intro h
    simpa using (B.interior _ h).1.1
  · intro T t ht y _
    exact ht.left (by simpa using B.left)
private lemma GoodBox.bound_horizontalEdge (B : GoodBox F r S δ c a H) {y : ℝ} (hy : |y| = H) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖horizontalEdge (fun z => F z * kernel (c * T) t z) y a 2‖ ≤ C * err δ T := by
  refine edge B.width.le (fun x => xy x y) _ (by unfold xy; fun_prop) ?_ ?_
  · intro x hx
    apply B.regular _ (by simpa) (by simpa using abs_le.mp hy.le)
    intro h
    exact hy.not_lt (abs_lt.mpr (by simpa using (B.interior _ h).2))
  · intro T t ht x hx
    refine (ht.high ?_ ?_).trans (mul_le_of_le_one_right (err_nonneg _ _) ?_)
    · simpa using (show x ∈ Icc (1 / 2) 2 from ⟨B.left.1.trans hx.1, hx.2⟩)
    · rw [xy_im, ← sq_abs, hy]
      exact B.high
    · rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
variable {w : Nat.Primes → ℝ}
private lemma AtTwo.bound_tails (h : AtTwo F w) (hp : 0 < H) (hH : 32 ≤ c * H ^ 2) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖vertical (fun z => F z * kernel (c * T) t z) -
        verticalEdge (fun z => F z * kernel (c * T) t z) 2 (-H) H‖ ≤ C * err δ T := by
  refine ⟨(∫ y in (Ioc (-H) H)ᶜ, massTwo w * Real.exp (-(1 / 2) * y ^ 2)) /
    ‖(2 * π : ℂ)‖, fun T t ht => ?_⟩
  unfold vertical verticalEdge xy
  simp only [Complex.ofReal_ofNat]
  rw [intervalIntegral.integral_of_le (by linarith),
    ← integral_add_compl (measurableSet_Ioc (a := -H) (b := H))
      (h.integrable_vertical ht.var_pos t),
    ← sub_div, add_sub_cancel_left, norm_div, div_mul_eq_mul_div, ← integral_mul_const]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine norm_integral_le_of_norm_le
    (((integrable_exp_neg_mul_sq ?_).const_mul _).mul_const _).restrict ?_
  · norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with y hy
    have hy' : H ≤ |y| := le_of_not_gt (fun hlt =>
      hy (Ioo_subset_Ioc_self (abs_lt.mp hlt)))
    rw [norm_mul, mul_right_comm, mul_assoc]
    refine mul_le_mul (h.bound (by simp)) ?_ (norm_nonneg _) (massTwo_nonneg w)
    have hi : 32 ≤ c * y ^ 2 := hH.trans <|
      mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ hp.le hy' 2) ht.cpos.le
    simpa using ht.high (z := 2 + y * I) (by norm_num) (by simpa)
lemma GoodBox.shift (B : GoodBox F r S δ c a H) (h : AtTwo F w) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖(∑ z ∈ S, r z * kernel (c * T) t z) -
        vertical (fun z => F z * kernel (c * T) t z)‖ ≤ C * err δ T := by
  obtain ⟨L, hL⟩ := B.bound_verticalEdge
  obtain ⟨P, hP⟩ := B.bound_horizontalEdge (abs_of_pos B.pos)
  obtain ⟨N, hN⟩ := B.bound_horizontalEdge ((abs_neg H).trans (abs_of_pos B.pos))
  obtain ⟨R, hR⟩ := h.bound_tails (δ := δ) B.pos B.high
  refine ⟨(R + L) + (N + P), fun T t ht => ?_⟩
  rw [← B.eval, boundaryIntegral, add_sub_right_comm, sub_right_comm, add_mul, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ?_ (hL T t ht)))
    ((norm_sub_le _ _).trans (add_le_add (hN T t ht) (hP T t ht))))
  rw [norm_sub_rev]
  exact hR T t ht
lemma GoodBox.lower (B : GoodBox F r S δ c a H) (h : AtTwo F w) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t → ∀ s : Finset Nat.Primes,
      (∀ p ∉ s, δ * T / 20000 ≤ |Real.log p.val - t|) →
      ∑ z ∈ S, (r z * kernel (c * T) t z).re ≤
        (∑ p ∈ s, w p * density (c * T) (Real.log p.val - t)) + C * err δ T := by
  obtain ⟨C, hC⟩ := B.shift h
  refine ⟨massTwo w + C, fun T t ht s hs => ?_⟩
  have hreal := (Complex.re_le_norm _).trans (hC T t ht)
  rw [Complex.sub_re, Complex.re_sum, sub_le_iff_le_add'] at hreal
  rw [add_mul, ← add_assoc]
  exact hreal.trans (add_le_add_left (h.vertical_le ht.var_pos (err_nonneg _ _) s
    (fun p hp => ht.density_tail _ (hs p hp))) _)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Smoothing ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate
private lemma integrate {w : Nat.Primes → ℝ} {r : ℂ → ℂ}
    {S : Finset ℂ} {s : Finset Nat.Primes} {v t E b : ℝ}
    (hb : 0 ≤ b)
    (h : ∀ y ∈ Icc 0 b,
      ∑ z ∈ S, (r z * kernel v (t + y) z).re ≤
        (∑ p ∈ s, w p * density v (Real.log p.val - (t + y))) + E) :
    ∑ z ∈ S, (r z * intervalFactor b z * kernel v t z).re ≤
      (∑ p ∈ s, w p * weight b v (Real.log p.val - t)) + b * E := by
  have hi (z : ℂ) : IntervalIntegrable (fun y => (r z * kernel v (t + y) z).re)
      volume 0 b := Continuous.intervalIntegrable (by unfold kernel; fun_prop) _ _
  have hd (p : Nat.Primes) : IntervalIntegrable
      (fun y => w p * density v (Real.log p.val - (t + y))) volume 0 b :=
    Continuous.intervalIntegrable
      (continuous_const.mul ((continuous_density v).comp' (by fun_prop))) _ _
  have his : IntervalIntegrable (fun y => ∑ z ∈ S, (r z * kernel v (t + y) z).re)
      volume 0 b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum S (fun z _ => hi z)
  have hds : IntervalIntegrable
      (fun y => ∑ p ∈ s, w p * density v (Real.log p.val - (t + y))) volume 0 b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum s (fun p _ => hd p)
  have hx := intervalIntegral.integral_mono_on hb his (hds.add intervalIntegrable_const) h
  rw [intervalIntegral.integral_finsetSum (fun z _ => hi z),
    intervalIntegral.integral_add hds intervalIntegrable_const,
    intervalIntegral.integral_finsetSum (fun p _ => hd p)] at hx
  simp_rw [integral_residue_kernel] at hx
  simpa only [intervalIntegral.integral_const_mul, ← sub_sub, weight,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hx
private lemma finite_cutoff (t R : ℝ) :
    ∃ s : Finset Nat.Primes, ∀ p, p ∈ s ↔ |Real.log p.val - t| ≤ R := by
  have hfin : {p : Nat.Primes | |Real.log p.val - t| ≤ R}.Finite := by
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    refine (finite_Iic ⌈Real.exp (R + t)⌉₊).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    have h : Real.log p.val ≤ R + t := sub_le_iff_le_add.mp (abs_le.mp hp).2
    exact mem_Iic.mpr (by exact_mod_cast (Real.le_exp_of_log_le h).trans (Nat.le_ceil _))
  exact ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩
private lemma absorb {δ : ℝ} (hδ : 0 < δ) (b C : ℝ) :
    ∀ᶠ T : ℝ in atTop, b * (C * err δ T) ≤ Real.exp ((-1 / 2 + 5 * δ) * T) := by
  have ht : Tendsto (fun T => Real.exp (2 * δ * T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [ht.eventually (eventually_ge_atTop (b * C))] with T hT
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hT (err_nonneg _ _)).trans ?_
  rw [err, ← Real.exp_add]
  exact le_of_eq (by congr 1; ring)
lemma GoodBox.smoothed {F r : ℂ → ℂ} {w : Nat.Primes → ℝ}
    {S : Finset ℂ} {δ c a H : ℝ}
    (B : GoodBox F r S δ c a H)
    (h : AtTwo F w)
    (hδ : 0 < δ) (hδ' : δ < 1 / 1000)
    (hc : 0 < c) (hc' : c ≤ δ ^ 2 / 10 ^ 12)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, ∀ u R : ℝ, |u| ≤ δ * T → δ * T / 10000 ≤ R →
      ∑ z ∈ S, (r z * intervalFactor b z * kernel (c * T) (T - u) z).re -
        Real.exp ((-1 / 2 + 5 * δ) * T) ≤
      ∑' p : Nat.Primes, w p * (if |Real.log p.val - T + u| ≤ R then
        weight b (c * T) (Real.log p.val - T + u) else 0) := by
  obtain ⟨C, hC⟩ := B.lower h
  filter_upwards [absorb hδ b C,
    (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 2),
    (tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (20000 * b))]
    with T hE hvar hbuf u R hu hR
  obtain ⟨s, hs⟩ := finite_cutoff (T - u) R
  simp only [id_eq] at hvar hbuf
  simp_rw [show ∀ x : ℝ, x - T + u = x - (T - u) by intro; ring]
  rw [tsum_eq_sum (s := s)]
  · simp_rw [← hs]
    apply sub_le_iff_le_add.mpr
    refine (integrate (s := s) (w := w) hb.le ?_).trans (add_le_add ?_ hE)
    · intro y hy
      have hw : Window δ c T (T - u + y) := by
        refine ⟨hδ, hδ', hc, hc', hvar, abs_le.mpr ?_⟩
        constructor <;> linarith [hy.1, hy.2, (abs_le.mp hu).1, (abs_le.mp hu).2]
      apply hC T _ hw
      intro p hp
      have hf : R < |Real.log p.val - (T - u)| := not_le.mp (mt (hs p).mpr hp)
      have ht := abs_sub_le (Real.log p.val) (T - u + y) (T - u)
      rw [add_sub_cancel_left, abs_of_nonneg hy.1] at ht
      linarith [hy.2]
    · exact Finset.sum_le_sum fun p hp => by rw [if_pos hp]
  · intro p hp
    rw [if_neg (mt (hs p).mpr hp), mul_zero]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Proof ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter Set
open scoped Topology ComplexConjugate
variable {δ c : ℝ}
private lemma avoid {s : Set ℝ} (hs : s.Finite) {x y : ℝ} (hxy : x < y) :
    ∃ z ∈ Ioo x y, z ∉ s := by
  by_contra! h
  exact (Ioo_infinite hxy) (hs.subset h)
private lemma rectangle (s : Set ℂ) (ρ : ℂ)
    (hδ : 0 < δ) (hc : 0 < c)
    (hf : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, 1 / 2 < z.re) → (K ∩ s).Finite) :
    ∃ a ∈ Ioo (1 / 2) (1 / 2 + δ), ∃ H > |ρ.im|, 32 ≤ c * H ^ 2 ∧
    ∃ S : Finset ℂ,
      (∀ z ∈ S, a < z.re ∧ |z.im| < H) ∧
      ∀ z, z ∈ S ↔ a ≤ z.re ∧ z.re < 1 ∧ |z.im| ≤ H ∧ z ∈ s := by
  obtain ⟨x, hx₁, hx₂⟩ := exists_between (show (1 : ℝ) / 2 < 1 / 2 + δ by linarith)
  let L := max |ρ.im| (Real.sqrt (32 / c))
  let K := (Icc x 1) ×ℂ (Icc (-(L + 1)) (L + 1))
  have hK := hf K (isCompact_Icc.reProdIm isCompact_Icc)
    (fun z hz => hx₁.trans_le (Complex.mem_reProdIm.mp hz).1.1)
  obtain ⟨a, ha, hn⟩ := avoid (hK.image Complex.re) hx₂
  obtain ⟨H, hH, hm⟩ := avoid (hK.image (fun z => |z.im|)) (show L < L + 1 by linarith)
  refine ⟨a, ⟨hx₁.trans ha.1, ha.2⟩, H, (le_max_left _ _).trans_lt hH.1, ?_, ?_⟩
  · rw [← div_le_iff₀' hc]
    calc
      _ = Real.sqrt (32 / c) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hH.1.le) _
  · let t := {z : ℂ | a ≤ z.re ∧ z.re < 1 ∧ |z.im| ≤ H ∧ z ∈ s}
    have hsub : t ⊆ K ∩ s := by
      rintro z ⟨hle, hlt, hy, hs⟩
      exact ⟨Complex.mem_reProdIm.mpr
        ⟨⟨ha.1.le.trans hle, hlt.le⟩, abs_le.mp (hy.trans hH.2.le)⟩, hs⟩
    have ht := hK.subset hsub
    refine ⟨ht.toFinset, ?_, fun _ => ht.mem_toFinset⟩
    intro z hz
    have hz' := ht.mem_toFinset.mp hz
    exact ⟨hz'.1.lt_of_ne (fun e => hn ⟨z, hsub hz', e.symm⟩),
      hz'.2.2.1.lt_of_ne (fun e => hm ⟨z, hsub hz', e⟩)⟩
private lemma exists_goodBox
    {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ}
    (h : PrimeAnalytic w r d)
    (hδ : δ < 1 / 1000)
    {a H : ℝ} (ha : a ∈ Ioo (1 / 2) (1 / 2 + δ))
    (hH : 0 < H) (hhigh : 32 ≤ c * H ^ 2)
    {S : Finset ℂ}
    (hint : ∀ z ∈ S, z.re ∈ Ioo a 1 ∧ |z.im| < H)
    (hS : ∀ z : ℂ, a ≤ z.re → z.re < 1 → |z.im| ≤ H → r z ≠ 0 → z ∈ S) :
    ∃ F : ℂ → ℂ, AtTwo F w ∧ GoodBox F r (insert 1 S) δ c a H := by
  classical
  obtain ⟨F, han, hr⟩ := h.hasResidues
  have inside (z : ℂ) (hz : z ∈ insert 1 S) :
      z.re ∈ Ioo a 2 ∧ z.im ∈ Ioo (-H) H := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simpa [hH] using (show a < 1 by linarith [ha.2])
    · exact ⟨⟨(hint z hz).1.1, (hint z hz).1.2.trans (by norm_num)⟩,
        abs_lt.mp (hint z hz).2⟩
  refine ⟨F, fun z hz => (hr z (by rw [hz]; norm_num)).2, Ioo_subset_Icc_self ha,
    by linarith [ha.2], hH, hhigh, inside, ?_, ?_⟩
  · intro z hx hy hz
    rw [Finset.mem_insert, not_or] at hz
    have hzero : r z = 0 := by
      rcases lt_trichotomy z.re 1 with lt | eq | gt
      · by_contra ne
        exact hz.2 (hS z hx.1 lt (abs_le.mpr hy) ne)
      · rw [h.boundary z eq, if_neg hz.1]
      · exact (hr z gt).1
    simpa [hzero] using (han z (ha.1.trans_le hx.1)).differentiableAt
  · intro z hz
    have hz' := ha.1.trans (inside z hz).1.1
    simpa only [mul_comm] using HasResidues.tendsto_residue (han z hz')
theorem explicit {G : Type} [Finite G]
    {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ}
    (h : ∀ g, PrimeAnalytic (w g) (r g) d) :
    Explicit w r := by
  classical
  intro δ hδ hδ' ρ hρ hρ' hρpole
  filter_upwards [Ioc_mem_nhdsGT (show 0 < δ ^ 2 / 10 ^ 12 by positivity)] with c hc
  let s := ⋃ g, Function.support (r g)
  have hf (K : Set ℂ) (hK : IsCompact K) (hRe : ∀ z ∈ K, 1 / 2 < z.re) :
      (K ∩ s).Finite := by
    rw [show K ∩ s = ⋃ g, K ∩ Function.support (r g) from inter_iUnion K _]
    exact finite_iUnion (fun g => (h g).hasResidues.finite hK hRe)
  obtain ⟨a, ha, H, hH, hhigh, S, hlo, hS⟩ := rectangle s ρ hδ hc.1 hf
  have hi (z : ℂ) (hz : z ∈ S) : z.re ∈ Ioo a 1 ∧ |z.im| < H :=
    ⟨⟨(hlo z hz).1, ((hS z).mp hz).2.1⟩, (hlo z hz).2⟩
  have hr (z : ℂ) (hz : z ∈ S) : ∃ g, r g z ≠ 0 :=
    mem_iUnion.mp ((hS z).mp hz).2.2.2
  refine ⟨S, (hS ρ).mpr ⟨by linarith [ha.2], hρ', hH.le, mem_iUnion.mpr hρpole⟩, ?_,
    fun z hz => ⟨ha.1.trans (hi z hz).1.1, (hi z hz).1.2⟩, hr, ?_⟩
  · intro z hz
    obtain ⟨g, hg⟩ := hr z hz
    refine (hS _).mpr ⟨(hi z hz).1.1.le, (hi z hz).1.2, by simpa using (hi z hz).2.le,
      mem_iUnion.mpr ⟨g, ?_⟩⟩
    rw [Function.mem_support, (h g).conj (ha.1.trans (hi z hz).1.1)]
    simpa
  intro b hb
  refine ⟨intervalFactor b, fun z hz => intervalFactor_ne_zero hb (hi z hz).1.2,
    fun z _ => intervalFactor_conj hb.le z, fun _ _ him => intervalFactor_pos hb him, ?_⟩
  choose F hF box using fun g =>
    exists_goodBox (h g) hδ' ha ((abs_nonneg _).trans_lt hH) hhigh hi
      (fun z hz hz' hy hn => (hS z).mpr ⟨hz, hz', hy, mem_iUnion.mpr ⟨g, hn⟩⟩)
  filter_upwards [
    eventually_all.mpr (fun g => (box g).smoothed (hF g) hδ hδ' hc.1 hc.2 hb),
    (tendsto_id.const_mul_atTop hc.1).eventually (eventually_ge_atTop 1)] with T hT hv
  refine ⟨weight b (c * T), weight_nonneg hb.le _,
    fun x y => sub_le_iff_le_add'.mp (abs_le.mp (weight_lipschitz hv b x y)).2,
    weight_periodic_sum hb.le (lt_of_lt_of_le zero_lt_one hv), ?_⟩
  intro g u R hu hR
  specialize hT g u R hu hR
  have h1 : (1 : ℂ) ∉ S := fun hn => (by simpa using (hi 1 hn).1.2)
  have lone : (r g 1 * intervalFactor b 1 * kernel (c * T) (T - u) 1).re =
      b * (r g 1).re := by simp [intervalFactor_one, kernel, mul_comm]
  rw [Finset.sum_insert h1, lone] at hT
  simpa only [kernel, Complex.ofReal_mul, Complex.ofReal_sub] using hT
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.RiemannReal ===
section
noncomputable section
open Complex Filter Set Asymptotics Topology MeasureTheory
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {s : ℂ}
private def integrand (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-s - 1) * (t - ⌊t⌋₊)
private def remainder (s : ℂ) := ∫ t in Ioi 1, integrand s t
private theorem regularity (hs : 0 < s.re) :
    IntegrableOn (integrand s) (Ioi 1) ∧ DifferentiableAt ℂ remainder s := by
  let f := (Ioi (1 : ℝ)).indicator (fun t ↦ (t : ℂ) - ⌊t⌋₊)
  have bound (t : ℝ) : ‖f t‖ ≤ 1 := by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · have h : 0 ≤ t - ⌊t⌋₊ := sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans ht.le))
      unfold f
      rw [indicator_of_mem ht, ← ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_of_nonneg h]
      linarith [Nat.lt_floor_add_one t]
    · simp [f, ht]
  have hloc : LocallyIntegrableOn f (Ioi 0) volume := by
    have hm : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ioi
    exact ((locallyIntegrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by simpa using bound t)).locallyIntegrableOn _
  have htop : f =O[atTop] fun t ↦ t ^ (-(0 : ℝ)) :=
    .of_bound 1 (Eventually.of_forall fun t ↦ by simpa using bound t)
  obtain ⟨b, hb⟩ := exists_lt (-s).re
  have hbot : f =O[𝓝[>] 0] fun t ↦ t ^ (-b) := by
    apply IsBigO.of_bound 0
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one)] with t ht
    simp [f, ht.not_gt]
  have hi (z : ℂ) : (fun t : ℝ ↦ (t : ℂ) ^ (-z - 1) • f t) =
      (Ioi (1 : ℝ)).indicator (integrand z) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [f, integrand, ht]
  constructor
  · have := mellinConvergent_of_isBigO_rpow hloc htop (by simpa) hbot hb
    rw [MellinConvergent, hi, integrableOn_indicator_iff measurableSet_Ioi] at this
    simpa using this
  · have heq : remainder = fun z ↦ mellin f (-z) := by
      funext z
      rw [mellin, hi, setIntegral_indicator measurableSet_Ioi]
      simp [remainder]
    rw [heq]
    exact (mellin_differentiableAt_of_isBigO_rpow hloc htop
      (by simpa) hbot hb).comp s differentiableAt_id.neg
private theorem formula_right (hs : 1 < s.re) :
    riemannZeta₁ s = s * (1 + (1 - s) * remainder s) := by
  have h : (-s).re < -1 := by simpa
  have hsum : riemannZeta s =
      s * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) - integrand s t := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs]
    · refine congrArg (s * ·) (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_)
      have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have ht'' : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-s - 1) * t := by
        rw [cpow_sub _ _ ht', cpow_one, div_mul_cancel₀ _ ht']
      rw [ht'', integrand, mul_sub, sub_sub_cancel, neg_add']
      simp [mul_comm]
    · simpa using isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop
  have hs' : s ≠ 1 := by rintro rfl; simp at hs
  rw [integral_sub (integrableOn_Ioi_cpow_of_lt h zero_lt_one)
    (regularity (zero_lt_one.trans hs)).1, integral_Ioi_cpow_of_lt h zero_lt_one,
    ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq,
    riemannZeta_eq_inv_sub_mul hs', inv_mul_eq_iff_eq_mul₀ (sub_ne_zero.mpr hs')] at hsum
  rw [hsum, remainder]
  field_simp
  ring
private theorem formula (hs : 0 < s.re) :
    riemannZeta₁ s = s * (1 + (1 - s) * remainder s) := by
  have ha : AnalyticOnNhd ℂ (fun z ↦ z * (1 + (1 - z) * remainder z)) {z | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
      (isOpen_lt continuous_const continuous_re)
    have := (regularity hz).2
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ ↦ differentiable_riemannZeta₁.analyticAt z) ha
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by norm_num)
    (eventually_one_lt_re.mono fun _ ↦ formula_right) hs
theorem riemannZeta_real_ne_zero {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    riemannZeta x ≠ 0 := by
  let I := ∫ t in Ioi (1 : ℝ), t ^ (-x - 1) * (t - ⌊t⌋₊)
  have hI : 0 ≤ I := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have ht' : 0 ≤ t := zero_le_one.trans ht.le
    exact mul_nonneg (Real.rpow_nonneg ht' _) (sub_nonneg.mpr (Nat.floor_le ht'))
  have heq : (I : ℂ) = remainder x := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp [integrand, ofReal_cpow (zero_le_one.trans ht.le)]
  have h1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx'.ne
  rw [riemannZeta_eq_inv_sub_mul h1, formula hx, ← heq]
  apply mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h1))
  have hpos : 0 < x * (1 + (1 - x) * I) :=
    mul_pos hx (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hx'.le) hI))
  exact_mod_cast hpos.ne'
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.Summable ===
section
section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
lemma FinPlace.summable_absNorm {s : ℝ} (hs : 1 < s) :
    Summable (fun v : FinPlace K => (v.asIdeal.absNorm : ℝ) ^ (-s)) := by
  have h := (Real.summable_nat_rpow.mpr (neg_lt_neg hs)).mul_left (Module.finrank ℚ K : ℝ)
  let p (v : FinPlace K) := v.resPrime.val
  refine summable_of_sum_le (fun v => Real.rpow_nonneg (by positivity) _) fun S =>
    le_trans ?_ (h.sum_le_tsum (S.image p) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image p) (g := p)
    (fun _ hv => Finset.mem_image_of_mem _ hv)]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hq
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((p w : ℝ) ^ (-s)) ?_) ?_
  · intro v hv
    rw [← (Finset.mem_filter.mp hv).2, v.absNorm_eq]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr v.resPrime.property.pos)
      (Nat.cast_le.mpr (Nat.le_self_pow v.f_pos.ne' _)) (neg_nonpos.mpr (zero_le_one.trans hs.le))
  · rw [nsmul_eq_mul]
    have : Fact (p w).Prime := ⟨w.resPrime.property⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card (fun _ hv => mem_pPlaces.mpr (Finset.mem_filter.mp hv).2)).trans
        (card_pPlaces_le K (p w)))) (by positivity)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.Tauberian ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian
open Filter MeasureTheory FourierTransform
open scoped Topology ComplexConjugate SchwartzMap
structure Pair where
  K : ℝ → ℝ
  g : ℝ → ℂ
  nn (t) : 0 ≤ K t
  int : Integrable K
  pos : 0 < ∫ t, K t
  cts : Continuous g
  cpt : HasCompactSupport g
  fourier (t) : 𝓕 g t = K t
theorem kernel : Nonempty Pair := by
  obtain ⟨b, _, bp, bc, br, b0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (x := (0 : ℝ)) univ_mem
  have cp := bp.comp_left Complex.ofReal_zero
  let h := cp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bc)
  have hp : HasCompactSupport (⇑h) := cp
  have hh (x) : h x = b x := rfl
  let j := fun x => h (-x)
  have jp : HasCompactSupport j := hp.comp_homeomorph (Homeomorph.neg ℝ)
  have jc : Continuous j := h.continuous.comp continuous_neg
  have ji : Integrable j := jc.integrable_of_hasCompactSupport jp
  have fj (t) : 𝓕 j t = conj (𝓕 (⇑h) t) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_neg_eq_self, ← integral_conj]
    simp [j, hh, smul_eq_mul, ← Complex.exp_conj, map_ofNat]
  let K (t) := ‖(𝓕 h) t‖ ^ 2
  have nn t : 0 ≤ K t := sq_nonneg _
  have hi : Integrable K := ((𝓕 h).memLp _ volume).integrable_norm_pow (by norm_num)
  refine ⟨K, convolution (⇑h) j (ContinuousLinearMap.mul ℂ ℂ) volume, nn, hi, ?_,
    jp.continuous_convolution_right _ h.integrable.locallyIntegrable jc,
    hp.convolution _ jp, ?_⟩
  · apply integral_pos_of_integrable_nonneg_nonzero ((𝓕 h).continuous.norm.pow 2) hi nn (x := 0)
    have hb : 0 < ∫ t, b t := integral_pos_of_integrable_nonneg_nonzero bc.continuous
      (bc.continuous.integrable_of_hasCompactSupport bp)
      (fun t => (br ⟨t, rfl⟩).1) (x := 0) (by rw [b0]; simp)
    have : (𝓕 h) 0 = ((∫ t, b t : ℝ) : ℂ) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
      simp [hh, integral_complex_ofReal]
    simp [K, this, hb.ne']
  · intro t
    rw [Real.fourier_mul_convolution_eq h.integrable ji, fj,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
theorem swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ x, 𝓕 f x * g x = ∫ y, f y * 𝓕 g y := by
  simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg)
structure Data (f : ℝ → ℝ) (B : ℝ) (L : ℂ → ℂ) : Prop where
  meas : Measurable f
  bound (t) : |f t| ≤ B
  neg (t) : t < 0 → f t = 0
  cts : ContinuousOn L {s | 0 ≤ s.re}
  laplace (s : ℂ) : 0 < s.re →
    L s = ∫ t : ℝ, Complex.exp (-s * t) * f t
variable {f : ℝ → ℝ} {B : ℝ} {L : ℂ → ℂ} (d : Data f B L)
def damp (f : ℝ → ℝ) (ε t : ℝ) := Complex.exp (-(ε:ℂ) * t) * f t
def z (ε c y : ℝ) : ℂ := ε + 2 * Real.pi * Complex.I * (y / c : ℝ)
theorem z_cts (c : ℝ) : Continuous (fun p : ℝ × ℝ => z p.1 c p.2) := by
  unfold z
  fun_prop
theorem z_re (ε c y) : (z ε c y).re = ε := by simp [z, Complex.div_re]
namespace Data
include d
theorem Bnn : 0 ≤ B := (abs_nonneg _).trans (d.bound 0)
theorem damp_norm {ε} (h : 0 ≤ ε) (t : ℝ) : ‖damp f ε t‖ ≤ B := by
  by_cases ht : t < 0
  · simpa [damp, d.neg t ht] using d.Bnn
  rw [damp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans (d.bound t)
  simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (not_lt.mp ht)
theorem damp_meas (ε) : Measurable (damp f ε) := by
  unfold damp
  have := d.meas
  fun_prop
theorem damp_int {ε} (h : 0 < ε) : Integrable (damp f ε) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) (-1)).integrable_indicator
    measurableSet_Ioi
  apply (hi.mul_const B).mono' (d.damp_meas _).aestronglyMeasurable
  filter_upwards with t
  by_cases ht : -1 < t
  · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
    rw [damp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left (d.bound t) (Real.exp_pos (-ε*t)).le
  · simp [damp, d.neg t (by linarith), ht]
theorem transformed {ε c : ℝ} (h : 0 < ε) (hc : c ≠ 0) (x y : ℝ) :
    𝓕 (fun t => damp f ε (x + c * t)) y =
    Complex.exp ((↑(-2 * Real.pi * y * (-(x/c))) : ℂ) * Complex.I) *
      ((|c⁻¹|:ℝ) • L (z ε c y)) := by
  rw [d.laplace _ (by rwa [z_re]), ← integral_add_left_eq_self _ x,
    ← Measure.integral_comp_mul_left, ← integral_const_mul,
    Real.fourier_real_eq_integral_exp_smul]
  congr with t
  rw [damp, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  suffices (↑(-2 * Real.pi * t * y) : ℂ) * Complex.I + -(ε:ℂ) * ↑(x+c*t) =
      (↑(-2 * Real.pi * y * (-(x/c))) : ℂ) * Complex.I + -z ε c y * ↑(x+c*t) by rw [this]
  unfold z
  push_cast
  have : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp
  ring
variable (p : Pair)
theorem prelimit {ε c : ℝ} (h : 0 < ε) (hc : c ≠ 0) (x : ℝ) :
    ∫ t, (p.K t : ℂ) * damp f ε (x + c*t) =
    𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z ε c y))) (-(x/c)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [← p.fourier]
  rw [swap (p.cts.integrable_of_hasCompactSupport p.cpt)
    (((d.damp_int h).comp_add_left x).comp_mul_left' hc)]
  congr with y
  rw [d.transformed h hc, smul_eq_mul, mul_left_comm]
theorem limit {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    ((∫ t, p.K t * f (x + c*t) : ℝ) : ℂ) =
    𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z 0 c y))) (-(x/c)) := by
  have hl : Tendsto (fun ε => ∫ t, (p.K t : ℂ) * damp f ε (x + c*t))
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t, p.K t * f (x + c*t) : ℝ) : ℂ)) := by
    rw [← integral_complex_ofReal]
    apply tendsto_integral_filter_of_dominated_convergence (fun t => p.K t * B)
    · exact Eventually.of_forall fun ε => (p.int.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
        ((d.damp_meas ε).comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε h
      filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nn t)]
      exact mul_le_mul_of_nonneg_left (d.damp_norm (le_of_lt h) _) (p.nn t)
    · exact p.int.mul_const B
    · filter_upwards with t
      have : ContinuousWithinAt (fun ε => (p.K t : ℂ) * damp f ε (x+c*t)) (Set.Ioi 0) 0 := by
        unfold damp
        fun_prop
      simpa [ContinuousWithinAt, damp] using this
  have hr : ContinuousOn
      (fun ε => 𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z ε c y))) (-(x/c))) (Set.Ici 0) := by
    simp_rw [Real.fourier_real_eq_integral_exp_smul]
    apply continuousOn_integral_of_compact_support p.cpt
    · have hc' : ContinuousOn (fun w : ℝ × ℝ => L (z w.1 c w.2))
          (Set.Ici 0 ×ˢ Set.univ) := d.cts.comp' (z_cts c).continuousOn fun _ hw =>
            Set.mem_ofPred.mpr (by rw [z_re]; exact hw.1)
      have ce : Continuous (fun w : ℝ × ℝ =>
          Complex.exp ((↑(-2 * Real.pi * w.2 * (-(x/c))) : ℂ) * Complex.I)) := by fun_prop
      exact ce.continuousOn.smul ((p.cts.comp continuous_snd).continuousOn.mul
        ((continuousOn_const (c := |c⁻¹|)).smul hc'))
    · intro ε t _ ht
      rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, smul_zero]
  apply tendsto_nhds_unique hl
  apply ((hr 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact (d.prelimit p h hc x).symm
def test (p : Pair) (f : ℝ → ℝ) (c x : ℝ) : ℝ := ∫ t, p.K t * f (x + c*t)
theorem tendsto_test {c : ℝ} (hc : 0 < c) :
    Tendsto (test p f c) atTop (𝓝 0) := by
  have : Tendsto (fun x => (test p f c x : ℂ)) atTop (𝓝 0) := by
    simp_rw [test, d.limit p hc.ne']
    exact (Real.zero_at_infty_fourier _).comp <| Tendsto.mono_right
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hc)) atBot_le_cocompact
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp this
theorem int_test (c x : ℝ) :
    Integrable (fun t => p.K t * f (x + c*t)) := by
  refine (p.int.mul_const B).mono'
    (p.int.aestronglyMeasurable.mul (d.meas.comp (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nn t)]
  exact mul_le_mul_of_nonneg_left (d.bound _) (p.nn t)
theorem visits {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (s : ℝ) (hs : |s| = 1) :
    ∀ᶠ x in atTop, ∃ y : ℝ, |y - x| < δ ∧ s * f y < ε := by
  obtain ⟨p⟩ := kernel
  let w (c t : ℝ) := if |c*t| < δ then ε else -B
  have wm c : Measurable (w c) := by
    unfold w
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  have hm c : AEStronglyMeasurable (fun t => p.K t * w c t) volume :=
    p.int.aestronglyMeasurable.mul (wm c).aestronglyMeasurable
  have hb c t : ‖p.K t * w c t‖ ≤ p.K t * (ε + B) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nn t)]
    apply mul_le_mul_of_nonneg_left _ (p.nn t)
    unfold w
    rw [abs_le]
    split <;> constructor <;> linarith [d.Bnn]
  have ht : Tendsto (fun c => ∫ t, p.K t * w c t)
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t, p.K t) * ε)) := by
    rw [← integral_mul_const]
    apply tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hm)
      (Eventually.of_forall fun c => Eventually.of_forall (hb c))
      (p.int.mul_const _)
    filter_upwards with t
    have hw : Tendsto (fun c => |c*t|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have tt : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (tt.mul_const t).abs
    apply tendsto_const_nhds.congr'
    filter_upwards [hw.eventually (gt_mem_nhds hδ)] with c (hc : |c*t| < δ)
    simp only [w, if_pos hc]
  obtain ⟨c,hpos,hc⟩ := ((ht.eventually (lt_mem_nhds (mul_pos p.pos hε))).and self_mem_nhdsWithin).exists
  have htt : Tendsto (fun x => s * test p f c x) atTop (𝓝 0) := by
    simpa using (d.tendsto_test p hc).const_mul s
  filter_upwards [htt.eventually (gt_mem_nhds hpos)] with x hx
  by_contra! h
  apply not_le.mpr hx
  rw [test, ← integral_const_mul]
  apply integral_mono
    ((p.int.mul_const _).mono' (hm c) (Eventually.of_forall (hb c)))
    ((d.int_test p c x).const_mul _)
  intro t
  dsimp only
  rw [mul_left_comm s]
  apply mul_le_mul_of_nonneg_left _ (p.nn t)
  unfold w
  split
  · exact h _ (by rwa [add_sub_cancel_left])
  · apply (abs_le.mp ?_).1
    simpa [abs_mul, hs] using d.bound (x+c*t)
end Data
theorem tendsto_of_slowDecrease
    (meas : Measurable f)
    (bound : ∀ t, |f t| ≤ B)
    (neg : ∀ t, t < 0 → f t = 0)
    (cts : ContinuousOn L {s | 0 ≤ s.re})
    (laplace : ∀ s : ℂ, 0 < s.re → L s = ∫ t : ℝ, Complex.exp (-s * t) * f t)
    (slow : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ x + δ → f x ≤ f y + ε) :
    Tendsto f atTop (𝓝 0) := by
  have d : Data f B L := ⟨meas, bound, neg, cts, laplace⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := slow _ (half_pos hε)
  have v := d.visits (half_pos hδ) (half_pos hε)
  filter_upwards [eventually_ge_atTop δ,
    (tendsto_atTop_add_const_right atTop (δ/2) tendsto_id).eventually (v 1 (by simp)),
    (tendsto_atTop_add_const_right atTop (-(δ/2)) tendsto_id).eventually (v (-1) (by simp))]
    with x hx h₁ h₂
  obtain ⟨y,hxy,hy⟩ := h₁
  obtain ⟨z,hxz,hz⟩ := h₂
  simp only [id_eq, abs_lt] at hxy hxz
  rw [Real.dist_0_eq_abs, abs_lt]
  constructor
  · linarith [h z x (by linarith) (by linarith) (by linarith)]
  · linarith [h x y (by linarith) (by linarith) (by linarith)]
end OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian
namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open Filter MeasureTheory
open scoped Topology
open Real (log exp)
def primes (n : ℕ) : Finset Nat.Primes :=
  (Finset.range (n+1)).subtype _
theorem mem_primes {p : Nat.Primes} {n} : p ∈ primes n ↔ p.val ≤ n := by
  rw [primes]
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)
def Boundary (m : Nat.Primes → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, ContinuousOn F {s | 1 ≤ s.re} ∧
    ∀ s : ℂ, 1 < s.re → HasSum (fun p : Nat.Primes =>
      (m p * log p.val : ℝ) * Complex.exp (-s * log p.val)) (F s + 1 / (s - 1))
namespace Tauberian
theorem val_primes (n : ℕ) :
    (primes n).map (Function.Embedding.subtype _) = n.primesLE := by
  ext p
  erw [Nat.mem_primesLE, Finset.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨mem_primes.mp hq, q.prop⟩
  · rintro ⟨hp,hp'⟩
    exact ⟨⟨p,hp'⟩,mem_primes.mpr hp,rfl⟩
theorem cheb_eq (x : ℝ) : Chebyshev.theta x = ∑ p ∈ primes ⌊x⌋₊, log p.val := by
  erw [Chebyshev.theta_eq_sum_primesLE, ← val_primes, Finset.sum_map]
  rfl
theorem card_primes (n : ℕ) : (primes n).card = n.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← val_primes]
  exact (Finset.card_map _).symm
theorem log_nn (p : Nat.Primes) : 0 ≤ log p.val := Real.log_nonneg (by
  exact_mod_cast p.prop.pos)
def theta (m : Nat.Primes → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ primes ⌊x⌋₊, m p * log p.val
structure Weight (m : Nat.Primes → ℝ) (C : ℝ) : Prop where
  nn (p) : 0 ≤ m p
  bound (p) : m p ≤ C
  c : 0 ≤ C
namespace Weight
variable {m : Nat.Primes → ℝ} {C : ℝ} (w : Weight m C)
include w
theorem summand_nn (p) : 0 ≤ m p * log p.val := mul_nonneg (w.nn p) (log_nn p)
theorem theta_nn (x) : 0 ≤ theta m x := Finset.sum_nonneg fun _ _ => w.summand_nn _
theorem theta_mono : Monotone (theta m) := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_primes.mpr ((mem_primes.mp hp).trans (Nat.floor_mono hxy)))
    (fun _ _ _ => w.summand_nn _)
theorem theta_le {x} (hx : 0 ≤ x) : theta m x ≤ C * log 4 * x := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hx) w.c)
  rw [cheb_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (w.bound _) (log_nn _)
def g (m : Nat.Primes → ℝ) (t : ℝ) := theta m (exp t) * exp (-t)
def error (m : Nat.Primes → ℝ) (t : ℝ) :=
  g m t - (Set.Ici (0:ℝ)).indicator (fun _ => 1) t
omit w in
theorem cutoff {p : Nat.Primes} {t} : p ∈ primes ⌊exp t⌋₊ ↔ log p.val ≤ t := by
  rw [mem_primes, Nat.le_floor_iff (Real.exp_pos t).le,
    Real.log_le_iff_le_exp (Nat.cast_pos.mpr p.prop.pos)]
omit w in
theorem negative {t} (ht : t < 0) : error m t = 0 := by
  have h : theta m (exp t) = 0 := Finset.sum_eq_zero fun p hp =>
    (not_le.mpr ht ((log_nn p).trans (cutoff.mp hp))).elim
  simp [error, g, h, ht.not_ge]
theorem g_nn (t) : 0 ≤ g m t := mul_nonneg (w.theta_nn _) (Real.exp_pos _).le
theorem g_le (t) : g m t ≤ C * log 4 := by
  rw [g, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact w.theta_le (Real.exp_pos _).le
theorem upper_nn : 0 ≤ C * log 4 := (w.g_nn 0).trans (w.g_le 0)
theorem error_bound (t) : |error m t| ≤ C * log 4 + 1 := by
  rw [error, Set.indicator, abs_le]
  split <;> constructor <;> linarith [w.g_nn t, w.g_le t]
theorem error_meas : Measurable (error m) :=
  ((w.theta_mono.measurable.comp Real.measurable_exp).mul
    (Real.measurable_exp.comp measurable_id.neg)).sub
      (measurable_const.indicator measurableSet_Ici)
theorem slow (ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ x + δ → error m x ≤ error m y + ε := by
  have : ContinuousWithinAt (fun δ => C * log 4 * (exp δ - 1)) (Set.Ioi 0) 0 := by fun_prop
  obtain ⟨δ,hδ,hh⟩ := ((eventually_mem_nhdsWithin).and (this.tendsto.eventually
    (gt_mem_nhds (show C * log 4 * (exp 0 - 1) < ε by simpa)))).exists
  change C * log 4 * (exp δ - 1) < ε at hh
  refine ⟨δ,hδ,fun x y hx hxy hyd => ?_⟩
  have hb : g m x ≤ g m y * exp δ := by
    rw [g, g, mul_assoc, ← Real.exp_add]
    exact mul_le_mul (w.theta_mono (Real.exp_le_exp.mpr hxy)) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (w.theta_nn _)
  simp [error, hx, hx.trans hxy]
  have h := mul_le_mul_of_nonneg_right (w.g_le y)
    (sub_nonneg.mpr (Real.one_le_exp (show 0 < δ from hδ).le))
  linarith
def cut (m : Nat.Primes → ℝ) (S : Finset Nat.Primes) := (S : Set Nat.Primes).indicator m
theorem cut_weight (S) : Weight (cut m S) C := by
  refine ⟨fun p => ?_, fun p => ?_, w.c⟩
  · rw [cut, Set.indicator]; split
    · exact w.nn p
    · exact le_rfl
  rw [cut, Set.indicator]; split
  · exact w.bound p
  · exact w.c
def ray (s : ℂ) (a : ℝ) : ℝ → ℂ :=
  (Set.Ici a).indicator (fun t => Complex.exp (-s * t))
omit w in
theorem ray_int {s : ℂ} (hs : 0 < s.re) (a) : Integrable (ray s a) :=
  IntegrableOn.integrable_indicator
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) a)) measurableSet_Ici
omit w in
theorem integral_ray {s : ℂ} (hs : 0 < s.re) (a) :
    ∫ t, ray s a t = Complex.exp (-s * a) / s := by
  rw [ray, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi (by simpa), neg_div_neg_eq]
omit w in
theorem cut_theta (S) (t) :
    theta (cut m S) (exp t) =
    ∑ p ∈ S, if log p.val ≤ t then m p * log p.val else 0 := by
  simp only [theta, cut, Set.indicator, Finset.mem_coe, ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext
  simp [cutoff, and_comm]
omit w in
theorem cut_error (S) (s : ℂ) (t : ℝ) :
    Complex.exp (-s * t) * error (cut m S) t =
    ∑ p ∈ S, (m p * log p.val : ℝ) * ray (s+1) (log p.val) t - ray s 0 t := by
  rw [error, g, cut_theta, Complex.ofReal_sub, mul_sub]
  congr 1
  · rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : log p.val ≤ t
    · rw [if_pos h, ray, Set.indicator_of_mem (Set.mem_Ici.mpr h)]
      rw [show -(s+1) * (t:ℂ) = -s*t + ↑(-t) by push_cast; ring, Complex.exp_add, Complex.ofReal_exp]
      ring
    · simp [h, ray]
  · by_cases h : 0 ≤ t <;> simp [ray,h]
omit w in
theorem cut_integral (S) {s : ℂ} (hs : 0 < s.re) :
    ∫ t : ℝ, Complex.exp (-s * t) * error (cut m S) t =
    (∑ p ∈ S, (m p * log p.val : ℝ) * Complex.exp (-(s+1) * log p.val)) / (s+1) - 1 / s := by
  have hp : 0 < (s+1).re := by simp; linarith
  simp_rw [cut_error]
  rw [integral_sub _ (ray_int hs _), integral_finsetSum _ (fun _ _ => (ray_int hp _).const_mul _)]
  · simp_rw [integral_const_mul, integral_ray hp, integral_ray hs, ← mul_div_assoc]
    rw [← Finset.sum_div]
    simp
  · exact integrable_finsetSum _ (fun _ _ => (ray_int hp _).const_mul _)
theorem integral_limit {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun S => ∫ t : ℝ, Complex.exp (-s * t) * error (cut m S) t)
      atTop (𝓝 (∫ t : ℝ, Complex.exp (-s * t) * error m t)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖ray s 0 t‖ * (C * log 4 + 1))
  · filter_upwards with S
    apply Measurable.aestronglyMeasurable
    exact Measurable.mul (by fun_prop) (Complex.measurable_ofReal.comp (w.cut_weight S).error_meas)
  · filter_upwards with S
    filter_upwards with t
    by_cases h : 0 ≤ t
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ray,
        Set.indicator_of_mem (Set.mem_Ici.mpr h)]
      exact mul_le_mul_of_nonneg_left ((w.cut_weight S).error_bound _) (norm_nonneg _)
    · simp [negative (lt_of_not_ge h), ray, h]
  · exact (ray_int hs _).norm.mul_const _
  · filter_upwards with t
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (primes ⌊exp t⌋₊)] with S hS
    have : theta (cut m S) (exp t) = theta m (exp t) :=
      Finset.sum_congr rfl fun p hp => by
        rw [cut, Set.indicator_of_mem (show p ∈ (S : Set Nat.Primes) from hS hp)]
    simp [error, g, this]
theorem error_tendsto (h : Boundary m) : Tendsto (error m) atTop (𝓝 0) := by
  obtain ⟨F,hF,hS⟩ := h
  have hr {s : ℂ} (hs : 0 ≤ s.re) : 1 ≤ (s+1).re := by simpa
  have hn {s : ℂ} (hs : 0 ≤ s.re) : s+1 ≠ 0 := by
    have := hr hs
    intro e
    norm_num [e] at this
  let L (s : ℂ) := (F (s+1) - 1) / (s+1)
  refine tendsto_of_slowDecrease (L := L) w.error_meas w.error_bound (fun _ => negative)
    ?_ ?_ w.slow
  · exact ((hF.comp' (continuousOn_id.add continuousOn_const)
      (fun _ hs => hr hs)).sub continuousOn_const).div
        (continuousOn_id.add continuousOn_const) (fun _ hs => hn hs)
  intro s hs
  have hl := w.integral_limit hs
  simp_rw [cut_integral _ hs] at hl
  refine tendsto_nhds_unique ?_ hl
  have nz := hn hs.le
  have sn : s ≠ 0 := by rintro rfl; simp at hs
  rw [show L s = (F (s+1) + 1/(s+1-1))/(s+1) - 1/s by
    unfold L; rw [add_sub_cancel_right]; field_simp; ring]
  exact (Tendsto.div_const (hS (s+1) (by simpa)) _).sub_const _
theorem theta_tendsto (h : Boundary m) :
    Tendsto (fun x => theta m x / x) atTop (𝓝 1) := by
  have hl := ((w.error_tendsto h).comp Real.tendsto_log_atTop).add_const 1
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp [error, g, div_eq_mul_inv, Real.log_nonneg hx,
    Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hx)]
def diff (m : Nat.Primes → ℝ) (x : ℝ) :=
  (∑ p ∈ primes ⌊x⌋₊, m p) * log x - theta m x
omit w in
theorem diff_unit :
    Tendsto (fun x => diff (fun _ => 1) x / x) atTop (𝓝 0) := by
  apply Chebyshev.integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hp : 0 < x := by linarith
  have hl := Real.log_pos (show 1 < x by linarith)
  simp [diff, theta, card_primes, ← cheb_eq]
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
  field_simp
  ring
theorem diff_tendsto :
    Tendsto (fun x => diff m x / x) atTop (𝓝 0) := by
  have he (m' : Nat.Primes → ℝ) x :
      diff m' x = ∑ p ∈ primes ⌊x⌋₊, m' p * (log x - log p.val) := by
    simp [diff, theta, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hp {x : ℝ} (hx : 0 ≤ x) {p} (hp : p ∈ primes ⌊x⌋₊) :
      0 ≤ log x - log p.val :=
    sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr p.prop.pos)
      ((Nat.le_floor_iff hx).mp (mem_primes.mp hp)))
  have h := diff_unit.const_mul C
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [he]
    exact div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (w.nn _) (hp hx h)) hx
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [he, he, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hx
    apply Finset.sum_le_sum
    intro p h
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (w.bound _) (hp hx h)
end Tauberian.Weight
def HasMean (m : Nat.Primes → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => log n / n * ∑ p ∈ primes n, m p) atTop (𝓝 a)
theorem Boundary.hasMean {m : Nat.Primes → ℝ} {C : ℝ} (h : Boundary m)
    (nn : ∀ p, 0 ≤ m p) (bound : ∀ p, m p ≤ C) :
    HasMean m 1 := by
  have w : Tauberian.Weight m C := ⟨nn, bound, (nn ⟨2,Nat.prime_two⟩).trans (bound _)⟩
  have hl := ((w.theta_tendsto h).add w.diff_tendsto).comp tendsto_natCast_atTop_atTop
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards with n
  simp only [Function.comp_apply, Tauberian.Weight.diff, Nat.floor_natCast]
  ring
end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebotarevProof ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter Real
open scoped Topology
open OAI.NumberTheory.Transcendence.Arith.Prime.PIT
namespace ChebAux
variable {w : Nat.Primes → ℝ} {a b t s : ℝ}
def segment (s a : ℝ) : Finset Nat.Primes :=
  primes ⌊a / s⌋₊
lemma mem_segment {p : Nat.Primes} (hs : 0 < s) :
    p ∈ segment s a ↔ s * (p.val : ℝ) ≤ a := by
  rw [segment, mem_primes, Nat.le_floor_iff' p.prop.ne_zero, le_div_iff₀' hs]
lemma segment_mono (hs : 0 < s) (h : a ≤ b) :
    segment s a ⊆ segment s b :=
  fun _ hp ↦ (mem_segment hs).mpr (((mem_segment hs).mp hp).trans h)
structure DensityOne (w : Nat.Primes → ℝ) : Prop where
  nn : ∀ p, 0 ≤ w p
  limit {a : ℝ} : 0 < a →
    Tendsto (fun s ↦ ∑ p ∈ segment s a, s * p.val * w p) (𝓝[>] 0) (𝓝 a)
lemma DensityOne.of_boundary (nn : ∀ p, 0 ≤ w p)
    {m : Nat.Primes → ℝ} {C : ℝ} (hm : Tauberian.Weight m C)
    (eq : ∀ p, (p.val : ℝ) * w p = m p * log p.val)
    (bd : Boundary m) : DensityOne w where
  nn := nn
  limit {a} ha := by
    have tendsto : Tendsto (fun s ↦ a / s) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop ha
    have h := ((hm.theta_tendsto bd).comp tendsto).const_mul a
    rw [mul_one] at h
    apply h.congr'
    filter_upwards with s
    simp only [Function.comp_apply, div_div_eq_mul_div, Tauberian.theta,
      segment, mul_assoc, eq, ← Finset.mul_sum]
    field_simp
lemma DensityOne.short (hw : DensityOne w) (ha : 0 < a) (hab : a < b) (ht : b * t ≤ a) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), t * (log b - log a) ≤
      ∑ p ∈ segment s b, w p - ∑ p ∈ segment s a, w p := by
  have hb := ha.trans hab
  have hlog : b * (t * (log b - log a)) < b - a := by
    rw [← mul_assoc]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht
      (sub_nonneg.mpr (log_le_log ha hab.le)))
    rw [← log_div hb.ne' ha.ne', ← lt_div_iff₀' ha, sub_div, div_self ha.ne']
    exact log_lt_sub_one_of_pos (div_pos hb ha) ((one_lt_div ha).mpr hab).ne'
  filter_upwards [self_mem_nhdsWithin, ((hw.limit hb).sub (hw.limit ha)).eventually
    (lt_mem_nhds hlog)] with s hs hs'
  rw [← mul_le_mul_iff_right₀ hb]
  apply le_trans (le_of_lt hs')
  rw [← Finset.sum_sdiff_eq_sub (segment_mono hs hab.le),
    ← Finset.sum_sdiff_eq_sub (segment_mono hs hab.le), Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right
    ((mem_segment hs).mp (Finset.mem_sdiff.mp hp).1) (hw.nn p)
lemma DensityOne.interval (hw : DensityOne w) (ha : 0 < a) (hab : a < b) (ht : t < 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), t * (log b - log a) ≤
      ∑ p ∈ segment s b, w p - ∑ p ∈ segment s a, w p := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ha (ha.trans hab)) ht
  rw [lt_div_iff₀' (ha.trans hab)] at hn
  induction n generalizing b with
  | zero => simp [not_lt_of_ge hab.le] at hn
  | succ n ih =>
    rcases le_or_gt (b * t) a with h | h
    · exact hw.short ha hab h
    have h' : b * t < b := mul_lt_of_lt_one_right (ha.trans hab) ht
    rw [pow_succ', ← mul_assoc] at hn
    filter_upwards [ih h hn, hw.short (ha.trans h) h' le_rfl] with _ h1 h2
    linarith only [h1, h2]
variable {d : ℕ} {r : ℂ → ℂ}
lemma densityOne (hd : 0 < d) (hw : PrimeAnalytic w r d) :
    DensityOne (fun p ↦ d * w p) := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have pp (p : Nat.Primes) : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.prop.pos
  have lp (p : Nat.Primes) : 0 < log p.val := log_pos (by exact_mod_cast p.prop.one_lt)
  let m (p : Nat.Primes) := p.val * (d * w p) / log p.val
  have eq (p : Nat.Primes) : m p * log p.val = p.val * (d * w p) :=
    div_mul_cancel₀ _ (lp p).ne'
  have nn (p : Nat.Primes) : 0 ≤ d * w p := mul_nonneg dp.le (hw.nonneg _)
  have hm : Tauberian.Weight m d := by
    refine ⟨fun p ↦ div_nonneg (mul_nonneg (pp p).le (nn p)) (lp p).le,
      fun p ↦ (div_le_iff₀ (lp p)).mpr ?_, dp.le⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (pp p)).mp (hw.le p)) dp.le
  apply DensityOne.of_boundary nn hm (fun p ↦ (eq p).symm)
  obtain ⟨F, hF, hsum⟩ := hw.hasResidues
  have r1 : r 1 = 1 / d := (hw.boundary 1 rfl).trans (if_pos rfl)
  refine ⟨fun z ↦ d * (F z - r 1 / (z - 1)), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · change 1 ≤ z.re at hz
    have h := (hF z ((by norm_num : (1 : ℝ) / 2 < 1).trans_le hz)).continuousAt
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.const_mul
    by_cases e : z = 1
    · subst z; exact h
    have rz : r z = 0 := by
      rcases hz.eq_or_lt with hz | hz
      · exact (hw.boundary z hz.symm).trans (if_neg e)
      exact (hsum z hz).1
    simp only [rz, zero_div, sub_zero] at h
    exact h.sub (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr e))
  · have hdz : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    dsimp only
    rw [mul_sub, ← mul_div_assoc, r1, mul_one_div_cancel hdz, sub_add_cancel]
    apply ((hsum z hz).2.mul_left (d : ℂ)).congr_fun
    intro p
    rw [eq, sub_eq_add_neg, add_mul, one_mul, Complex.exp_add, ← Complex.ofReal_exp,
      exp_log (pp p), Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast d]
    ring
lemma exists_aux_prime (hd : 0 < d) (hw : PrimeAnalytic w r d) :
    ∀ᶠ x in atTop, ∃ p : Nat.Primes, x ≤ log p.val ∧ log p.val ≤ 2 * x ∧ w p ≠ 0 := by
  have he := one_lt_exp_iff.mpr (show (0 : ℝ) < 1 from zero_lt_one)
  have hint := (densityOne hd hw).interval zero_lt_one he
    (show (1 : ℝ) / 2 < 1 from one_half_lt_one)
  have ht : Tendsto (fun x ↦ exp (-x)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero,
      .of_forall fun _ ↦ exp_pos _⟩
  filter_upwards [eventually_ge_atTop 1, ht.eventually hint] with x hx h
  have hs := exp_pos (-x)
  rw [log_exp, log_one, ← Finset.sum_sdiff_eq_sub (segment_mono hs he.le)] at h
  obtain ⟨p, hp, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((lt_of_lt_of_le (by norm_num) h).ne')
  rw [Finset.mem_sdiff, mem_segment hs, mem_segment hs, not_le] at hp
  have lower := log_pos hp.2
  have upper := log_le_log (zero_lt_one.trans hp.2) hp.1
  rw [log_mul hs.ne' (Nat.cast_ne_zero.mpr p.prop.ne_zero), log_exp] at lower upper
  rw [log_exp] at upper
  exact ⟨p, by linarith, by linarith, right_ne_zero_of_mul hw⟩
lemma band (hd : 0 < d) (hw : PrimeAnalytic w r d) (B : Band)
    {c : ℝ} (hc : c < B.logLength / d) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s w := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨t, ht, hct⟩ : ∃ t : ℝ, t < 1 ∧ d * c < t * B.logLength := by
    have hlim : Tendsto (fun t ↦ t * B.logLength) (𝓝[<] 1) (𝓝 B.logLength) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto id (𝓝 (1 : ℝ)) _ from tendsto_id) (s := Set.Iio 1)).mul_const B.logLength
    exact (eventually_mem_nhdsWithin.and
      (hlim.eventually (lt_mem_nhds ((lt_div_iff₀' dp).mp hc)))).exists
  have dens := densityOne hd hw
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset B.intervals).mpr
    fun i hi ↦ dens.interval (B.pos i hi) (B.lt i hi) ht] with s hs h
  let U (i : ℝ × ℝ) := segment s i.2 \ segment s i.1
  have mem {i} {p} (hp : p ∈ U i) :
      s * p.val ∈ Set.Ioc i.1 i.2 :=
    ⟨lt_of_not_ge (fun h ↦ (Finset.mem_sdiff.mp hp).2 ((mem_segment hs).mpr h)),
      (mem_segment hs).mp (Finset.mem_sdiff.mp hp).1⟩
  have disj : (B.intervals : Set _).PairwiseDisjoint U := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_
    rcases B.separated i hi j hj hij with h | h
    · exact (mem hpj).1.not_ge ((mem hpi).2.trans h)
    · exact (mem hpi).1.not_ge ((mem hpj).2.trans h)
  apply (mul_le_mul_iff_right₀ dp).mp
  calc
    d * c ≤ t * B.logLength := hct.le
    _ ≤ ∑ p ∈ B.intervals.biUnion U, d * w p := by
      rw [Band.logLength, Finset.mul_sum, Finset.sum_biUnion disj]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      dsimp only [U]
      rw [Finset.sum_sdiff_eq_sub (segment_mono hs (B.lt i hi).le)]
      exact h i hi
    _ ≤ d * B.weight s w := by
      rw [Band.weight, Finset.mul_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p _ _ ↦ dens.nn p)
      obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
      exact B.mem_primes.mpr (B.interval_subset hi (Set.Ioc_subset_Icc_self (mem hp)))
end ChebAux
theorem chebotarev (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : FrobAnalytic K) : Chebotarev K where
  band g B := by
    obtain ⟨r, hr⟩ := h g
    exact ChebAux.band Module.finrank_pos hr B
  auxPrime := by
    obtain ⟨r, hr⟩ := h 1
    filter_upwards [(tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).eventually
      (ChebAux.exists_aux_prime Module.finrank_pos hr)] with m hm
    obtain ⟨p, h₁, h₂, hp⟩ := hm
    refine ⟨p, h₁, h₂, ?_⟩
    by_contra hsplit
    exact hp (by rw [primeWeight, mass_one, if_neg hsplit, zero_mul])
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.RingOfIntegers ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField
instance {K L : Type*} [Field K] [Field L] [Algebra K L] :
    SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) where
  smul_comm g a x := by
    simp only [Algebra.smul_def]
    apply RingOfIntegers.coe_injective
    change g (algebraMap K L (a : K) * (x : L)) =
      algebraMap K L (a : K) * g (x : L)
    rw [map_mul, AlgEquiv.commutes]
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobRestrict ===
section
open Filter NumberField OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]
variable (K) in
lemma eventually_unramified :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v ∈ pPlaces K p.val, v.e = 1 := by
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_gt_atTop (discr K).natAbs)] with p hp v hv
  have hnd : ¬ (p.val : ℤ) ∣ discr K := by
    rw [Int.natCast_dvd]
    exact fun he => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) he)
  have hun := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp p.property)).mp hnd
  exact hun.ramificationIdx_eq_one ⟨by rw [v.under_int, mem_pPlaces_iff.mp hv]⟩
variable [IsGalois ℚ K] {v : FinPlace K} {g h : Gal(K/ℚ)}
lemma exists_isFrob (hv : v.e = 1) :
    ∃ g, IsFrob v g := by
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  exact ⟨g, hv, hg⟩
lemma IsFrob.unique (hg : IsFrob v g) (hh : IsFrob v h) :
    g = h := by
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal := Ideal.ramificationIdx_eq_one_iff.mp hg.1
  have hg' : IsArithFrobAt ℤ g v.asIdeal := hg.2
  have hh' : IsArithFrobAt ℤ h v.asIdeal := hh.2
  have he := hg'.eq_of_isUnramifiedAt hh' (v.asIdeal.primeCompl_le_nonZeroDivisors)
  have : FaithfulSMul Gal(K/ℚ) (𝓞 K) := IsGaloisGroup.faithful ℤ
  exact FaithfulSMul.eq_of_smul_eq_smul fun x : 𝓞 K => DFunLike.congr_fun he x
lemma IsFrob.eq_relative [Algebra k K] [IsGalois k K] (hg : IsFrob v g)
    (hf : (v.comap (algebraMap k K)).f = 1)
    (x : Gal(K/k)) (hx : IsArithFrobAt (𝓞 k) x v.asIdeal) :
    g = x.restrictScalars ℚ := by
  have hc : Nat.card (𝓞 k ⧸ v.asIdeal.under (𝓞 k)) = v.resPrime.val := by
    change Ideal.absNorm (v.comap (algebraMap k K)).asIdeal = _
    rw [FinPlace.absNorm_eq, hf, FinPlace.resPrime_comap, pow_one]
  refine hg.unique ⟨hg.1, fun y => ?_⟩
  rw [← hc]
  exact hx y
lemma IsFrob.fixes_iff (hg : IsFrob v g) (i : k →+* K) :
    (∀ x, g (i x) = i x) ↔ (v.comap i).f = 1 := by
  constructor
  · intro h
    rw [← pow_fixed_iff]
    intro x
    rw [FinPlace.resPrime_comap, FinPlace.mem_comap_asIdeal, map_sub, map_pow]
    let y := RingOfIntegers.mapRingHom i x
    have he : g • y = y := Subtype.ext (h _)
    simpa only [he] using hg.2 y
  · intro hf
    let := i.toAlgebra
    have : IsGalois k K := IsGalois.tower_top_of_isGalois ℚ k K
    have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    obtain ⟨g', hg'⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 k) Gal(K/k) v.asIdeal
    rw [hg.eq_relative hf g' hg']
    exact fun x => g'.commutes x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open Filter
open scoped Topology Classical
universe u
variable (K : Type u) [Field K] [NumberField K]
def ones (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (fun v => v.f = 1)
namespace Analytic
def L : ℂ → ℂ := (1 : CFT.Hecke K).L ∅
variable {K}
def normReal (v : FinPlace K) : ℝ := v.asIdeal.absNorm
theorem norm_eq (v : FinPlace K) :
    normReal v = (v.resPrime.val : ℝ) ^ v.f := by
  rw [normReal, v.absNorm_eq, Nat.cast_pow]
theorem norm_two (v : FinPlace K) : 2 ≤ normReal v := by
  unfold normReal
  exact_mod_cast (show 2 ≤ v.asIdeal.absNorm from NumberField.HeightOneSpectrum.one_lt_absNorm v)
theorem norm_pos (v : FinPlace K) : 0 < normReal v :=
  lt_of_lt_of_le (by norm_num) (norm_two v)
def x (v : FinPlace K) (s : ℂ) := Complex.exp (-s * Real.log (normReal v))
def d (v : FinPlace K) (s : ℂ) := 1 + -x v s
theorem d_eq (v : FinPlace K) (s : ℂ) :
    d v s = (1 : CFT.Hecke K).eulerDen v s := by
  rw [CFT.Hecke.eulerDen, CFT.Hecke.euler_one, ← Complex.ofReal_natCast]
  change _ = 1 - _ * (normReal v : ℂ) ^ (-s)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (norm_pos v).ne'),
    ← Complex.ofReal_log (norm_pos v).le, mul_comm _ (-s)]
  simp [d, x, sub_eq_add_neg]
theorem x_bound (v : FinPlace K) {s : ℂ} {r : ℝ} (h : r ≤ s.re) :
    ‖x v s‖ ≤ normReal v ^ (-r) := by
  rw [x, Complex.norm_exp, Real.rpow_def_of_pos (norm_pos v), Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re]
  rw [mul_comm]
  gcongr
  exact Real.log_nonneg (by linarith [norm_two v])
theorem x_small (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖x v s‖ ≤ (normReal v)⁻¹ := by
  simpa [Real.rpow_neg (norm_pos v).le] using x_bound v hs
theorem d_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    1/2 ≤ ‖d v s‖ := by
  have hx := (x_small v hs).trans (inv_anti₀ (by norm_num) (norm_two v))
  have h := norm_add_le (d v s) (x v s)
  rw [show d v s + x v s = 1 by simp [d], norm_one] at h
  linarith
theorem d_ne (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    d v s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (d_bound v hs))
variable (K) in
theorem logDerivative [Thesis.LTheory.{u}] {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v : FinPlace K => logDeriv (d v) s) (logDeriv (L K)⁻¹ s) := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  let U := {z : ℂ | r < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hm : MultipliableLocallyUniformlyOn (d (K := K)) U :=
    Summable.multipliableLocallyUniformlyOn_one_add hU (FinPlace.summable_absNorm K hr)
      (Eventually.of_forall fun v z hz => by simpa [normReal] using x_bound v (le_of_lt hz))
      (fun _ => by unfold x; fun_prop)
  have hn (z : ℂ) (hz : z ∈ U) : L K z ≠ 0 :=
    CFT.Hecke.L_ne_zero _ _ (hr.trans hz)
  have h : HasProdLocallyUniformlyOn (d (K := K)) (L K)⁻¹ U := by
    apply TendstoLocallyUniformlyOn.congr_right hm.hasProdLocallyUniformlyOn
    intro z hz
    apply HasProd.tprod_eq
    have h' : HasProd (fun v : FinPlace K => (d v z)⁻¹) (L K z) := by
      simp_rw [d_eq]
      exact CFT.Hecke.L_empty_hasProd _ (hr.trans hz)
    refine (Tendsto.inv₀ h' (hn z hz)).congr fun t => ?_
    simp
  refine (Complex.logDeriv_tendsto hU hrs h
    (Eventually.of_forall fun t => by unfold d x; fun_prop)
    (inv_ne_zero (hn s hrs))).congr fun t => ?_
  exact logDeriv_prod (f := d (K := K)) (fun v _ => d_ne v hs.le)
    (fun _ _ => by unfold d x; fun_prop)
def main (v : FinPlace K) (s : ℂ) : ℂ :=
  if v.f = 1 then Real.log (normReal v) * x v s else 0
def error (v : FinPlace K) (s : ℂ) : ℂ :=
  Real.log (normReal v) * (x v s) ^ (if v.f = 1 then 2 else 1 : ℕ) / d v s
theorem diff (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    logDeriv (d v) s - error v s = main v s := by
  have hd : HasDerivAt (d v) (x v s * Real.log (normReal v)) s := by
    unfold d x
    simpa using (((((hasDerivAt_id' s).neg.mul_const
      (Real.log (normReal v) : ℂ)).cexp).neg).const_add 1)
  rw [logDeriv, Pi.div_apply, hd.deriv, error, main]
  split
  · field_simp [d_ne v hs]; unfold d; ring
  · ring
theorem error_cts (v : FinPlace K) :
    ContinuousOn (error v) {s | 1 ≤ s.re} := by
  unfold error
  exact .div (by unfold x; fun_prop) (by unfold d x; fun_prop) (fun _ => d_ne v)
def R (p : Nat.Primes) := 8 * (p.val : ℝ) ^ (-(3/2 : ℝ))
theorem R_sum : Summable R :=
  ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).subtype _).mul_left 8
theorem error_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖error v s‖ ≤ R v.resPrime := by
  let j : ℕ := if v.f = 1 then 2 else 1
  have nh := norm_pos v
  have ph : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [error, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_two v]))]
  calc
    _ ≤ normReal v ^ (1/4 : ℝ) / (1/4) * ((normReal v) ^ (-1 : ℝ)) ^ j / (1/2) := by
      gcongr
      · exact Real.log_le_rpow_div nh.le (by norm_num)
      · exact x_bound v hs
      · exact d_bound v hs
    _ = 8 * normReal v ^ (1/4 + -1 * (j : ℝ)) := by
      rw [Real.rpow_add nh, Real.rpow_mul_natCast nh.le]; ring
    _ ≤ R v.resPrime := by
      rw [norm_eq, ← Real.rpow_natCast_mul (by positivity), R]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ph.le ?_) (by norm_num)
      unfold j
      split
      · next h => rw [h]; norm_num
      · have : 2 ≤ (v.f : ℝ) := by exact_mod_cast (show 2 ≤ v.f by have := v.f_pos; omega)
        push_cast
        linarith
def fiberEquiv (K : Type u) [Field K] [NumberField K] :
    ((p : Nat.Primes) × ↥(pPlaces K p.val)) ≃ FinPlace K :=
  (Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ =>
    mem_pPlaces.trans Subtype.ext_iff.symm).trans (Equiv.sigmaFiberEquiv FinPlace.resPrime)
theorem fiberSum {f : FinPlace K → ℂ} {z} (h : HasSum f z) :
    HasSum (fun p : Nat.Primes => ∑ v ∈ pPlaces K p.val, f v) z := by
  refine ((fiberEquiv K).hasSum_iff.mpr h).sigma fun p => ?_
  rw [← Finset.sum_attach]
  exact hasSum_fintype _
variable (K)
theorem card_bound (p : Nat.Primes) :
    ((pPlaces K p.val).card : ℝ) ≤ Module.finrank ℚ K := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  exact_mod_cast card_pPlaces_le K p.val
def term (p : Nat.Primes) (s : ℂ) := ∑ v ∈ pPlaces K p.val, error v s
theorem term_bound (p : Nat.Primes) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖term K p s‖ ≤ Module.finrank ℚ K * R p := by
  refine (norm_sum_le_of_le _ (n := fun _ => R p) (fun v hv => ?_)).trans ?_
  · have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
    exact he ▸ error_bound v hs
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_bound K p) (by unfold R; positivity)
def E (s : ℂ) := ∑' p, term K p s
theorem E_cts : ContinuousOn (E K) {s | 1 ≤ s.re} :=
  continuousOn_tsum (fun _ => continuousOn_finsetSum _ (fun _ _ => error_cts _))
    (R_sum.mul_left _) (term_bound K)
def F (s : ℂ) := logDeriv (L K)⁻¹ s - E K s
def w (p : Nat.Primes) : ℝ := (ones K p).card
def summand (p : Nat.Primes) (s : ℂ) :=
  (w K p * Real.log p.val : ℝ) * Complex.exp (-s * Real.log p.val)
variable [Thesis.LTheory.{u}]
theorem F_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p => summand K p s) (F K s) := by
  have he : Summable (fun p => term K p s) :=
    (R_sum.mul_left _).of_norm_bounded (fun p => term_bound K p s hs.le)
  refine ((fiberSum (logDerivative K hs)).sub he.hasSum).congr_fun ?_
  intro p
  simp only [term, ← Finset.sum_sub_distrib, diff _ hs.le, main,
    ← Finset.sum_filter]
  rw [summand, w, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
    ones, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
  rw [x, norm_eq, mem_pPlaces.mp h1, h2, pow_one]
omit [Thesis.LTheory.{u}] in
theorem expansion {f : ℂ → ℂ} {s : ℂ} (h : MeromorphicAt f s)
    {m : ℤ} (hm : meromorphicOrderAt f s = (m : WithTop ℤ)) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv f z = m / (z-s) + g z := by
  obtain ⟨a, ha, hn, he⟩ := (meromorphicOrderAt_eq_int_iff h).mp hm
  change f =ᶠ[𝓝[≠] s] (fun z => (z-s) ^ m * a z) at he
  refine ⟨logDeriv a, (ha.deriv.div ha hn).continuousAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.2 he,
    ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (ha.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
    with z hz he hd hn
  have hz' : z - s ≠ 0 := sub_ne_zero.mpr hz
  have he' : f =ᶠ[𝓝 z] (fun t => (t-s)^m * a t) := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hz)] at he
  rw [logDeriv_apply, he'.deriv_eq, he'.self_of_nhds, ← logDeriv_apply,
    logDeriv_mul (f := fun t => (t-s)^m) z (zpow_ne_zero _ hz') hn _ hd.differentiableAt,
    logDeriv_fun_zpow (by fun_prop)]
  · simp [logDeriv_apply, div_eq_mul_inv]
  · fun_prop (disch := exact Or.inl hz')
theorem order_one : meromorphicOrderAt (L K) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  simpa [L] using (1 : CFT.Hecke K).L_order_one ∅
def res (s : ℂ) : ℤ := -(meromorphicOrderAt (L K) s).untop₀
theorem res_one : res K 1 = 1 := by simp [res, order_one]
theorem order_eq (s : ℂ) :
    meromorphicOrderAt (L K) s = ((-res K s : ℤ) : WithTop ℤ) := by
  rw [res, neg_neg, WithTop.coe_untop₀_of_ne_top]
  have hm : MeromorphicOn (L K) Set.univ := CFT.Hecke.L_meromorphicOn _ _
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ s) (by rw [order_one]; simp)
theorem res_nonpos {s} (h : s ≠ 1) : res K s ≤ 0 := by
  have ha : AnalyticAt ℂ (L K) s := CFT.Hecke.L_analyticAt _ _ (fun _ => h)
  have hp := ha.meromorphicOrderAt_nonneg
  rw [order_eq, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg] at hp
  exact hp
theorem pole (s : ℂ) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv (L K)⁻¹ z = res K s / (z-s) + g z := by
  have hm : MeromorphicAt (L K) s := CFT.Hecke.L_meromorphicAt _ _ _
  refine expansion hm.inv ?_
  rw [meromorphicOrderAt_inv, order_eq]
  simp
theorem limit {s : ℂ} (hs : 1 ≤ s.re) :
    Tendsto (fun r : ℝ => r * (F K (s+r)).re) (𝓝[>] 0) (𝓝 (res K s)) := by
  obtain ⟨g, hg, he⟩ := pole K s
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hz := ht.const_add s
  rw [add_zero] at hz
  have hw := tendsto_nhdsWithin_iff.mpr ⟨hz, show ∀ᶠ r : ℝ in 𝓝[>] 0, s + r ∈ ({s} : Set ℂ)ᶜ from by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa using hr.ne'⟩
  have hE := (E_cts K s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact show 1 ≤ (s + r).re by simp; linarith⟩)
  have hl := (Complex.continuous_re.tendsto _).comp
    ((ht.mul ((hg.tendsto.comp hz).sub hE)).const_add (res K s : ℂ))
  rw [zero_mul, add_zero, Complex.intCast_re] at hl
  apply hl.congr'
  filter_upwards [hw.eventually he, self_mem_nhdsWithin] with r hr (hp : 0 < r)
  simp only [Function.comp_apply, F, hr, add_sub_cancel_left]
  rw [← Complex.re_ofReal_mul]
  congr 1
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring
theorem combo {s : ℂ} (hs : s.re = 1) {r : ℝ} (hr : 0 < r) :
    0 ≤ 3 * (F K (1+r)).re + 4 * (F K (s+r)).re + (F K ((2*s-1)+r)).re := by
  let h (t : ℂ) (ht : t.re = 1) := Complex.hasSum_re (F_sum K
    (show 1 < (t+r).re by simpa [ht] using hr))
  refine HasSum.nonneg ?_ (((h 1 rfl).mul_left 3).add ((h s hs).mul_left 4) |>.add
    (h (2*s-1) (by simp [hs]; norm_num)))
  intro p
  have hw : 0 ≤ w K p := by unfold w; positivity
  have hp : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  have hs' : 0 ≤ w K p * Real.log p.val * Real.exp (-((1+r)*Real.log p.val)) *
      (2 * (1 + Real.cos (s.im * Real.log p.val)) ^ 2) := by positivity
  simp only [summand]
  generalize Real.log (p.val : ℝ) = x at hs' ⊢
  simp [Complex.exp_re, hs]
  rw [mul_assoc 2, Real.cos_two_mul]
  refine hs'.trans_eq ?_
  ring_nf
theorem edge {s : ℂ} (hs : s.re = 1) (hn : s ≠ 1) :
    res K s = 0 := by
  have ht : 1 ≤ (2*s-1).re := by norm_num [hs]
  have hp : (0 : ℝ) ≤ 3 * res K 1 + 4 * res K s + res K (2*s-1) := by
    refine ge_of_tendsto (((limit K le_rfl).const_mul 3).add
      ((limit K hs.ge).const_mul 4) |>.add (limit K ht)) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine (mul_nonneg hr.le (combo K hs hr)).trans_eq ?_
    ring
  rw [res_one] at hp
  norm_cast at hp
  have ht' : 2*s-1 ≠ 1 := fun he => hn (by linear_combination he / 2)
  have := res_nonpos K hn
  have := res_nonpos K ht'
  omega
theorem nonvanishing {s : ℂ} (hs : 1 ≤ s.re) (hn : s ≠ 1) :
    L K s ≠ 0 := by
  rcases hs.lt_or_eq with hs|hs
  · exact CFT.Hecke.L_ne_zero _ _ hs
  have hm : MeromorphicNFAt (L K) s := CFT.Hecke.L_meromorphicNFAt _ _ _
  apply hm.meromorphicOrderAt_eq_zero_iff.mp
  simp [order_eq, edge K hs.symm hn]
theorem boundary : Boundary (w K) := by
  obtain ⟨g, hg, he⟩ := pole K 1
  let f (s : ℂ) := logDeriv (L K)⁻¹ s - 1/(s-1)
  let G (s : ℂ) := if s = 1 then g s else f s
  have hc (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt G s := by
    by_cases hn : s = 1
    · subst s
      apply hg.congr
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with z hz
      unfold G
      split
      · rfl
      · next h => simp [f, hz h, res_one]
    have ha : AnalyticAt ℂ (L K) s := CFT.Hecke.L_analyticAt _ _ (fun _ => hn)
    have h := nonvanishing K hs hn
    have hi := ha.inv h
    have hf : ContinuousAt f s :=
      ((hi.deriv.div hi (inv_ne_zero h)).continuousAt).sub
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hn))
    apply hf.congr
    filter_upwards [eventually_ne_nhds hn] with z hz
    simp [G, hz]
  refine ⟨fun s => G s - E K s, ContinuousOn.sub
    (fun _ hs => (hc _ hs).continuousWithinAt) (E_cts K), ?_⟩
  intro s hs
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [show G s - E K s + 1/(s-1) = F K s by
    simp only [F, G, if_neg hn, f]; ring]
  exact F_sum K hs
end Analytic
theorem hasMean_ones [Thesis.LTheory.{u}] :
    HasMean (fun p => ((ones K p).card : ℝ)) 1 :=
  (Analytic.boundary K).hasMean (fun _ => Nat.cast_nonneg _)
    (fun p => le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Analytic.card_bound K p))
end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobZeta ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Finset Filter Module OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open scoped Classical
variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]
  [IsGalois ℚ K] [Fintype Gal(K/ℚ)]
lemma eventually_sum_ones (i : k →+* K)
    (C : Gal(K/ℚ) → ℂ) (W : FinPlace k → ℂ)
    (h : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ v ∈ pPlaces K p.val, ∀ g, IsFrob v g →
        C g = if (v.comap i).f = 1 then W (v.comap i) else 0) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∑ u ∈ ones k p, W u = finrank ℚ k * ∑ g, C g * mass g p := by
  filter_upwards [h, eventually_unramified K, eventually_unramified k] with p hp hK hk
  let F := fun u : FinPlace k => if u.f = 1 then W u else 0
  have hsum : ∑ g, C g * mass g p =
      ∑ v ∈ pPlaces K p.val, (v.place.weight : ℂ) * F (v.comap i) := by
    simp only [mass, frobPlaces, Complex.ofReal_sum, mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨g, hg⟩ := exists_isFrob (hK v hv)
    rw [sum_eq_single g, if_pos hg, mul_comm, hp v hv g hg]
    · intro g' _ hne
      have : ¬IsFrob v g' := fun hf => hne (hf.unique hg)
      simp [this]
    · simp
  rw [hsum, weight_push, mul_sum, ones, sum_filter]
  refine sum_congr rfl fun u hu => ?_
  unfold F
  split
  · rename_i hf
    rw [← mul_assoc]
    have hd : (finrank ℚ k : ℂ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
    simp [Place.weight, FinPlace.deg, hk u hu, hf, hd]
  · simp
theorem frobZeta (i : k →+* K)
    {r : Gal(K/ℚ) → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (finrank ℚ K)) :
    HasResidues (fun p => ((ones k p).card : ℂ) * dLog p)
      (fun s => finrank ℚ k * ∑ g, if ∀ x, g (i x) = i x then r g s else 0) := by
  let C (g : Gal(K/ℚ)) : ℂ := if ∀ x, g (i x) = i x then 1 else 0
  have hsum := eventually_sum_ones i C (fun _ => 1)
    (Eventually.of_forall fun _ v _ g hg => by simp only [C, hg.fixes_iff i])
  have h : HasResidues (fun p => finrank ℚ k * ∑ g, C g * primeWeight g p)
      (fun s => finrank ℚ k * ∑ g, C g * r g s) :=
    (HasResidues.sum fun g _ => (hr g).hasResidues.mul (C g)).mul _
  have he (g) (s) : C g * r g s = if ∀ x, g (i x) = i x then r g s else 0 := by
    simp [C]
  simp only [he] at h
  refine h.congr_cofinite ?_
  filter_upwards [hsum] with p hp
  simp only [sum_const, nsmul_eq_mul, mul_one] at hp
  simp only [primeWeight, Complex.ofReal_mul, hp, mul_assoc, sum_mul]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter NumberField
private lemma violating_field (_hEC : ExistsContinuation) (h : ¬ CriticalLine) :
    ∃ (k : Type) (_ : Field k) (_ : NumberField k) (g : ℂ → ℂ) (ρ : ℂ),
      IsContinuation k g ∧ 1 / 2 < ρ.re ∧ ρ.re < 1 ∧ g ρ = 0 := by
  by_contra h'
  apply h
  intro k _ _
  obtain ⟨g, hg, hrefl⟩ := _hEC k
  refine ⟨g, hg.entire, hg.one_ne_zero, hg.eqOn, ?_⟩
  intro s h0 h1 hz
  rcases lt_trichotomy s.re (1 / 2) with hl | he | hr
  · exfalso
    apply h'
    refine ⟨k, inferInstance, inferInstance, g, 1 - s, hg, ?_, ?_, hrefl s h0 h1 hz⟩ <;>
      simp only [Complex.sub_re, Complex.one_re] <;> linarith
  · exact he
  · exact (h' ⟨k, inferInstance, inferInstance, g, s, hg, hr, h1, hz⟩).elim
open IntermediateField in
private lemma exists_top_field (k : Type) [Field k] [NumberField k] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ IsGalois ℚ K ∧
      Nonempty (k →+* K) := by
  let K := normalClosure ℚ k ℂ
  have : IsNormalClosure ℚ k K :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : Normal ℚ K := IsNormalClosure.normal (K := k)
  exact ⟨K, of_module_finite ℚ K, ⟨⟩,
    ⟨((normalClosure.algHomEquiv ℚ k ℂ).symm IsAlgClosed.lift).toRingHom⟩⟩
variable {K : Type} [Field K] [NumberField K]
private lemma frequently_of_smoothed
    (q : ℕ) (hq : 1 < q) (P : ScaleParams) (g : Gal(K/ℚ))
    {r : ℂ → ℂ} (hr : PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K))
    (hs : ∀ᶠ b : ℕ in atTop, ∃ H, RegularH b (b ^ P.J) P.c H ∧
      Smoothed b (b ^ P.J) q H (Module.finrank ℚ K) (primeWeight g)) :
    ∃ᶠ s in Scale.large q P, s.Excess g⁻¹ := by
  rw [Scale.large, frequently_comap, frequently_atTop]
  intro b₀
  obtain ⟨t, ⟨⟨h₀, h₂⟩, H, hH, hsm⟩, hround⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually <|
      (((eventually_ge_atTop b₀).and (eventually_ge_atTop 2)).and hs).and
        (round_statement q P.J hq P.J_large)).exists
  obtain ⟨L, core, hL, hex⟩ := hround H _ _ hH.subset hr.nonneg hr.le hsm
  refine ⟨_, h₀, ⟨_, _, t * P.J, h₂, rfl, (pow_mul ..).symm, L, core, H, hL, hH⟩, rfl, ?_⟩
  rwa [Scale.Excess, inv_inv]
variable [IsGalois ℚ K] {k : Type} [Field k] [NumberField k]
open scoped Classical in
private lemma residue_sum_zero_iff (_hZR : ∀ (K : Type) [Field K] [NumberField K] {g : ℂ → ℂ}, IsContinuation K g → HasResidues (fun p => (((OAI.NumberTheory.Transcendence.Arith.pPlaces K p.val).filter (fun v => v.f = 1)).card : ℂ) * dLog p) (fun s => -((meromorphicOrderAt (meromorphicZeta g) s).untop₀ : ℂ))) [Fintype Gal(K/ℚ)]
    {r : Gal(K/ℚ) → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (Module.finrank ℚ K))
    (i : k →+* K) {f : ℂ → ℂ} (hf : IsContinuation k f)
    {z : ℂ} (hz : 1 / 2 < z.re) :
    (∑ g, if ∀ x, g (i x) = i x then r g z else 0) = 0 ↔ meromorphicZeta f z ≠ 0 := by
  have h := congrArg (· = 0) ((frobZeta i hr).unique (_hZR k hf) hz)
  have hd : Module.finrank ℚ k ≠ 0 := Module.finrank_pos.ne'
  simpa [hd, WithTop.untop₀_eq_zero, hf.order_ne_top,
    (hf.meromorphicNFAt z).meromorphicOrderAt_eq_zero_iff, eq_iff_iff] using h
private lemma excess_of_zero (_hEC : ExistsContinuation) (_hZR : ∀ (K : Type) [Field K] [NumberField K] {g : ℂ → ℂ}, IsContinuation K g → HasResidues (fun p => (((OAI.NumberTheory.Transcendence.Arith.pPlaces K p.val).filter (fun v => v.f = 1)).card : ℂ) * dLog p) (fun s => -((meromorphicOrderAt (meromorphicZeta g) s).untop₀ : ℂ)))
    (i : k →+* K) (ha : FrobAnalytic K)
    {f : ℂ → ℂ} (hf : IsContinuation k f) {ρ : ℂ}
    (hl : 1 / 2 < ρ.re) (hu : ρ.re < 1) (hz : f ρ = 0)
    (q : ℕ) (hq : 1 < q) :
    ∃ (h : Gal(K/ℚ)) (P : ScaleParams), ∃ᶠ s in Scale.large q P, s.Excess h := by
  classical
  let := Fintype.ofFinite Gal(K/ℚ)
  choose r hr using ha
  have hpole : ∃ g, r g ρ ≠ 0 := by
    by_contra! h
    exact (residue_sum_zero_iff _hZR hr i hf hl).mp (by simp [h]) (by simp [meromorphicZeta, hz])
  obtain ⟨g, hpole⟩ := hpole
  have hsum (x : ℝ) (hx : 1 / 2 < x) (hx' : x < 1) : ∑ g, r g x = 0 := by
    obtain ⟨G, hG, -⟩ := _hEC ℚ
    have h : meromorphicZeta G x ≠ 0 := by
      rw [hG.meromorphicZeta_eq_riemannZeta (by exact_mod_cast hx'.ne)]
      exact riemannZeta_real_ne_zero (by linarith) hx'
    simpa using (residue_sum_zero_iff _hZR hr (algebraMap ℚ K) hG (z := ↑x) hx).mpr h
  have hs := selects (d := Module.finrank ℚ K) (Gaussian.explicit hr)
    (fun g => by rw [(hr g).boundary 1 rfl, if_pos rfl])
    (fun g _ => (hr g).conj) hsum ⟨g, ρ, hl, hu, hpole⟩
  obtain ⟨J, hJ, h⟩ := ((eventually_ge_atTop 100000).and hs).exists
  obtain ⟨g', c, hc, h⟩ := h q hq
  exact ⟨g'⁻¹, ⟨J, hJ, c, hc⟩, frequently_of_smoothed q hq _ _ (hr g') h⟩
theorem primeTarget_of (_hFA : ∀ (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K], FrobAnalytic K) (_hEC : ExistsContinuation) (_hZR : ∀ (K : Type) [Field K] [NumberField K] {g : ℂ → ℂ}, IsContinuation K g → HasResidues (fun p => (((OAI.NumberTheory.Transcendence.Arith.pPlaces K p.val).filter (fun v => v.f = 1)).card : ℂ) * dLog p) (fun s => -((meromorphicOrderAt (meromorphicZeta g) s).untop₀ : ℂ))) : PrimeTarget := by
  intro h
  obtain ⟨k, _, _, f, ρ, hf, hl, hu, hz⟩ := violating_field _hEC h
  obtain ⟨K, _, _, i⟩ := exists_top_field k
  have ha := _hFA K
  exact ⟨K, inferInstance, inferInstance, inferInstance, chebotarev K ha,
    fun q hq => excess_of_zero _hEC _hZR i.some ha hf hl hu hz q hq.one_lt⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end


theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R3_H1_R1_H1_R1.H4 :=
  fun hFA hEC hZR => OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeTarget_of hFA hEC hZR
