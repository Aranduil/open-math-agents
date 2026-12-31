import OMAReductions.R_wp_birch_tate_conjecture_R1_H2_R1
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-
Proof of `wp-birch-tate-conjecture.R1.H2.R1.H2`:
Holomorphic continuation of the Dedekind zeta function `NumberField.dedekindZeta F`
to `ℂ \ {1}` for every totally real number field `F` of degree `> 2`
(Hecke's 1917 theta-function proof).

Author: Xavier Butler (with AI research assistance).
-/

namespace BirchTateHeckeSub2

open Complex MeasureTheory Filter Topology Real
open scoped FourierTransform BigOperators nonZeroDivisors

/- ============================================================================
Section 1: Multivariate Gaussian Poisson Summation via Schur Complements
============================================================================ -/

section Poisson

private lemma rpow_neg_two_bound_exp {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x : ℝ => Real.exp (-(Real.pi * a * (x + b) ^ 2))) =O[cocompact ℝ]
      (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  have hpa : 0 < Real.pi * a := mul_pos Real.pi_pos ha
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 / (Real.pi * a), ?_⟩
  rw [Filter.hasBasis_cocompact.eventually_iff]
  refine ⟨Metric.closedBall 0 (max 1 (2 * |b|)), isCompact_closedBall 0 _, fun x hx => ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
  have hxb : 2 * |b| < |x| := lt_of_le_of_lt (le_max_right _ _) hx
  have hxb' : |x| / 2 ≤ |x + b| := by
    have htri : |x| ≤ |x + b| + |b| := by
      have := abs_add_le (x + b) (-b)
      simpa using this
    linarith
  have hsq : |x| ^ 2 / 4 ≤ (x + b) ^ 2 := by
    have h1 : (|x| / 2) ^ 2 ≤ |x + b| ^ 2 := by gcongr
    rw [div_pow, sq_abs, sq_abs] at h1
    rw [sq_abs]
    linarith
  have hpos : 0 < Real.pi * a * |x| ^ 2 / 4 := by
    have hx1 : 1 < |x| := lt_of_le_of_lt (le_max_left _ _) hx
    positivity
  have hexp : Real.exp (-(Real.pi * a * (x + b) ^ 2)) ≤ (Real.pi * a * |x| ^ 2 / 4)⁻¹ := by
    calc Real.exp (-(Real.pi * a * (x + b) ^ 2))
        ≤ Real.exp (-(Real.pi * a * |x| ^ 2 / 4)) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hsq hpa.le])
      _ = (Real.exp (Real.pi * a * |x| ^ 2 / 4))⁻¹ := Real.exp_neg _
      _ ≤ (Real.pi * a * |x| ^ 2 / 4)⁻¹ :=
          inv_anti₀ hpos (by linarith [Real.add_one_le_exp (Real.pi * a * |x| ^ 2 / 4)])
  have hrpow : |x| ^ (-(2 : ℝ)) = (|x| ^ 2)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg x), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    hrpow]
  calc Real.exp (-(Real.pi * a * (x + b) ^ 2))
      ≤ (Real.pi * a * |x| ^ 2 / 4)⁻¹ := hexp
    _ = 4 / (Real.pi * a) * (|x| ^ 2)⁻¹ := by field_simp

private lemma fourier_shifted_gaussian {a : ℝ} (ha : 0 < a) (b c w : ℝ) :
    𝓕 (fun x : ℝ => Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((x : ℂ) + (b : ℂ)) ^ 2 +
      2 * (Real.pi : ℂ) * I * (c : ℂ) * ((x : ℂ) + (b : ℂ)))) w =
      ((Real.sqrt a : ℂ))⁻¹ *
        Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((w : ℂ) - (c : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * I * (w : ℂ) * (b : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hshift :
      (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * w) * I) •
          Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((v : ℂ) + (b : ℂ)) ^ 2 +
            2 * (Real.pi : ℂ) * I * (c : ℂ) * ((v : ℂ) + (b : ℂ)))) =
      ∫ y : ℝ, Complex.exp ((-(Real.pi : ℂ) * (a : ℂ)) * (y : ℂ) ^ 2 +
          (2 * (Real.pi : ℂ) * I * ((c : ℂ) - (w : ℂ))) * (y : ℂ) +
          (2 * (Real.pi : ℂ) * I * (w : ℂ) * (b : ℂ))) := by
    rw [← MeasureTheory.integral_sub_right_eq_self _ b]
    congr 1; ext y
    rw [smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hshift]
  have hre : (-(Real.pi : ℂ) * (a : ℂ)).re < 0 := by
    have : (-(Real.pi : ℂ) * (a : ℂ)) = ((-(Real.pi * a) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
    nlinarith [Real.pi_pos]
  rw [integral_cexp_quadratic hre]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hsqrt : ((Real.pi : ℂ) / -(-(Real.pi : ℂ) * (a : ℂ))) ^ (1 / 2 : ℂ) =
      ((Real.sqrt a : ℂ))⁻¹ := by
    have hdiv : (Real.pi : ℂ) / -(-(Real.pi : ℂ) * (a : ℂ)) = ((a⁻¹ : ℝ) : ℂ) := by
      push_cast; field_simp
    have hhalf : ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, hhalf, ← Complex.ofReal_cpow (inv_nonneg.mpr ha.le), ← Real.sqrt_eq_rpow,
      Real.sqrt_inv, Complex.ofReal_inv]
  rw [hsqrt]
  congr 2
  have hsq : (2 * (Real.pi : ℂ) * I * ((c : ℂ) - (w : ℂ))) ^ 2 =
      -4 * (Real.pi : ℂ) ^ 2 * ((c : ℂ) - (w : ℂ)) ^ 2 := by
    linear_combination 4 * (Real.pi : ℂ) ^ 2 * ((c : ℂ) - (w : ℂ)) ^ 2 * Complex.I_sq
  rw [hsq]
  field_simp [hpi_ne, ha_ne]
  ring

private lemma poisson_gaussian_1d {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((m : ℂ) + (b : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * I * (c : ℂ) * ((m : ℂ) + (b : ℂ))) =
      ((Real.sqrt a : ℂ))⁻¹ *
        ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((k : ℂ) - (c : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * I * (k : ℂ) * (b : ℂ)) := by
  let f : ℝ → ℂ := fun x =>
    Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((x : ℂ) + (b : ℂ)) ^ 2 +
      2 * (Real.pi : ℂ) * I * (c : ℂ) * ((x : ℂ) + (b : ℂ)))
  have hcont : Continuous f := by fun_prop
  have hnorm_f : ∀ x : ℝ, ‖f x‖ = Real.exp (-(Real.pi * a * (x + b) ^ 2)) := by
    intro x
    rw [Complex.norm_exp]
    congr 1
    have h1 : (-(Real.pi : ℂ) * (a : ℂ) * ((x : ℂ) + (b : ℂ)) ^ 2) =
        ((-(Real.pi * a * (x + b) ^ 2) : ℝ) : ℂ) := by push_cast; ring
    have h2 : (2 * (Real.pi : ℂ) * I * (c : ℂ) * ((x : ℂ) + (b : ℂ))) =
        ((2 * Real.pi * c * (x + b) : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero]
  have hdec_f : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    rw [← Asymptotics.isBigO_norm_left]
    simp_rw [hnorm_f]
    exact rpow_neg_two_bound_exp ha b
  have hFf : ∀ w : ℝ, 𝓕 f w = ((Real.sqrt a : ℂ))⁻¹ *
      Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((w : ℂ) - (c : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * I * (w : ℂ) * (b : ℂ)) := fun w => fourier_shifted_gaussian ha b c w
  have hdec_Ff : (𝓕 f) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    rw [← Asymptotics.isBigO_norm_left]
    have hnorm_Ff : ∀ w : ℝ, ‖𝓕 f w‖ = (Real.sqrt a)⁻¹ *
        Real.exp (-(Real.pi * a⁻¹ * (w + (-c)) ^ 2)) := by
      intro w
      rw [hFf w, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_exp]
      congr 2
      have h1 : (-(Real.pi : ℂ) / (a : ℂ) * ((w : ℂ) - (c : ℂ)) ^ 2) =
          ((-(Real.pi * a⁻¹ * (w + (-c)) ^ 2) : ℝ) : ℂ) := by
        push_cast; field_simp; ring
      have h2 : (2 * (Real.pi : ℂ) * I * (w : ℂ) * (b : ℂ)) =
          ((2 * Real.pi * w * b : ℝ) : ℂ) * I := by push_cast; ring
      rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
    simp_rw [hnorm_Ff]
    exact (rpow_neg_two_bound_exp (inv_pos.mpr ha) (-c)).const_mul_left _
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont (by norm_num : (1 : ℝ) < 2)
    hdec_f hdec_Ff 0
  have h0 : ∀ n : ℤ, fourier n ((0 : ℝ) : UnitAddCircle) = 1 := fun n => by simp
  simp_rw [zero_add, h0, mul_one, hFf, tsum_mul_left] at hpois
  simpa [f] using hpois

/-- Explicit equivalence `(Fin (n + 1) → α) ≃ α × (Fin n → α)`. -/
private def finConsEquiv {α : Type*} (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun m := (m 0, fun i => m i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv m := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by ext <;> simp

private lemma finConsEquiv_symm_zero {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) :
    (finConsEquiv n).symm (a, f) 0 = a := rfl

private lemma finConsEquiv_symm_succ {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) (i : Fin n) :
    (finConsEquiv n).symm (a, f) i.succ = f i := rfl

/-- Symmetric positive-definite real `n × n` matrix. -/
private def IsSymmPosDef {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.IsSymm ∧ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x (M.mulVec x)

private lemma isSymmPosDef_lower_bound {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSymmPosDef M) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * ∑ i, (x i) ^ 2 ≤ dotProduct x (M.mulVec x) := by
  cases n with
  | zero => exact ⟨1, one_pos, fun x => by simp⟩
  | succ m =>
    let S : Set (Fin (m + 1) → ℝ) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_nonempty : S.Nonempty := by
      refine ⟨Pi.single (0 : Fin (m + 1)) (1 : ℝ), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single]
      norm_num
    let q : (Fin (m + 1) → ℝ) → ℝ := fun x => dotProduct x (M.mulVec x)
    have hq_cont : Continuous q := by
      change Continuous (fun x : Fin (m + 1) → ℝ => ∑ i, x i * ∑ j, M i j * x j)
      fun_prop
    obtain ⟨x₀, hx₀S, hx₀_min⟩ := hS_comp.exists_isMinOn hS_nonempty hq_cont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      simp [S, h0] at hx₀S
    have hc_pos : 0 < q x₀ := hM.2 x₀ hx₀_ne
    refine ⟨q x₀ / (m + 1 : ℝ), div_pos hc_pos (by positivity), fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : Fin (m + 1) → ℝ := ‖x‖⁻¹ • x
      have huS : u ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right]
        simp [u, norm_smul, inv_mul_cancel₀ hnx_pos.ne']
      have hqu : q x₀ ≤ q u := hx₀_min huS
      have hq_hom : q x = ‖x‖ ^ 2 * q u := by
        have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnx_pos.ne']
        conv_lhs => rw [hx_eq]
        simp only [q, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      have hsum_le : ∑ i : Fin (m + 1), (x i) ^ 2 ≤ (m + 1 : ℝ) * ‖x‖ ^ 2 := by
        calc ∑ i : Fin (m + 1), (x i) ^ 2
            ≤ ∑ _i : Fin (m + 1), ‖x‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hi : |x i| ≤ ‖x‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
              nlinarith [sq_abs (x i), abs_nonneg (x i), norm_nonneg x]
          _ = (m + 1 : ℝ) * ‖x‖ ^ 2 := by simp
      calc q x₀ / (m + 1 : ℝ) * ∑ i, (x i) ^ 2
          ≤ q x₀ / (m + 1 : ℝ) * ((m + 1 : ℝ) * ‖x‖ ^ 2) := by gcongr
        _ = ‖x‖ ^ 2 * q x₀ := by field_simp
        _ ≤ ‖x‖ ^ 2 * q u := by gcongr
        _ = q x := hq_hom.symm

private lemma summable_exp_neg_pi_mul_sq {c : ℝ} (hc : 0 < c) (b : ℝ) :
    Summable fun m : ℤ => Real.exp (-(Real.pi * c * ((m : ℝ) + b) ^ 2)) :=
  summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    ((rpow_neg_two_bound_exp hc b).comp_tendsto Int.tendsto_coe_cofinite)

private lemma summable_prod_mul_nonneg {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable fun p : α × β => f p.1 * g p.2 := by
  classical
  refine summable_of_sum_le (fun p => mul_nonneg (hf0 p.1) (hg0 p.2))
    (c := (∑' a, f a) * (∑' b, g b)) fun s => ?_
  calc ∑ p ∈ s, f p.1 * g p.2
      ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f p.1 * g p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩)
          (fun p _ _ => mul_nonneg (hf0 p.1) (hg0 p.2))
    _ = (∑ a ∈ s.image Prod.fst, f a) * (∑ b ∈ s.image Prod.snd, g b) := by
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    _ ≤ (∑' a, f a) * (∑' b, g b) :=
        mul_le_mul (hf.sum_le_tsum _ fun _ _ => hf0 _) (hg.sum_le_tsum _ fun _ _ => hg0 _)
          (Finset.sum_nonneg fun _ _ => hg0 _) (tsum_nonneg hf0)

private lemma summable_fin_prod_nonneg (n : ℕ) :
    ∀ (f : Fin n → ℤ → ℝ),
      (∀ i k, 0 ≤ f i k) → (∀ i, Summable (f i)) →
      Summable fun m : Fin n → ℤ => ∏ i : Fin n, f i (m i) := by
  induction n with
  | zero =>
    intro _ _ _
    exact Summable.of_finite
  | succ n ih =>
    intro f hnn hsum
    have hIH := ih (fun i : Fin n => f i.succ)
      (fun i k => hnn i.succ k) (fun i => hsum i.succ)
    have hprod : Summable fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) :=
      summable_prod_mul_nonneg (fun k : ℤ => f 0 k) (fun m' : Fin n → ℤ => ∏ i : Fin n, f i.succ (m' i))
        (hsum 0) hIH (fun k => hnn 0 k)
        (fun m' => Finset.prod_nonneg fun i _ => hnn i.succ (m' i))
    have hfun : (fun m : Fin (n + 1) → ℤ => ∏ i : Fin (n + 1), f i (m i)) =
        (fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) ∘
          finConsEquiv (α := ℤ) n :=
      funext fun m => Fin.prod_univ_succ fun i => f i (m i)
    rw [hfun]
    exact ((finConsEquiv (α := ℤ) n).summable_iff).mpr hprod

private lemma summable_exp_neg_pi_quad {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSymmPosDef M) (b : Fin n → ℝ) :
    Summable fun m : Fin n → ℤ =>
      Real.exp (-(Real.pi * dotProduct (fun i => (m i : ℝ) + b i)
        (M.mulVec (fun i => (m i : ℝ) + b i)))) := by
  obtain ⟨c, hc, hlb⟩ := isSymmPosDef_lower_bound hM
  have hprod : Summable fun m : Fin n → ℤ =>
      ∏ i : Fin n, Real.exp (-(Real.pi * c * ((m i : ℝ) + b i) ^ 2)) :=
    summable_fin_prod_nonneg n (fun i k => Real.exp (-(Real.pi * c * ((k : ℝ) + b i) ^ 2)))
      (fun _ _ => Real.exp_nonneg _) (fun i => summable_exp_neg_pi_mul_sq hc (b i))
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun m => ?_) hprod
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hle := hlb (fun i => (m i : ℝ) + b i)
  have hsum : ∑ i : Fin n, -(Real.pi * c * ((m i : ℝ) + b i) ^ 2) =
      -(Real.pi * (c * ∑ i : Fin n, ((m i : ℝ) + b i) ^ 2)) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  rw [hsum]
  nlinarith [Real.pi_pos]

private lemma isSymmPosDef_schur {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsSymmPosDef M) :
    0 < M 0 0 ∧
      IsSymmPosDef (Matrix.of fun i j : Fin n =>
        M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M j.succ 0) := by
  have ha : 0 < M 0 0 := by
    let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
    have h0 : e0 ≠ 0 := by
      intro h; have := congr_fun h 0; simp [e0] at this
    have hpos := hM.2 e0 h0
    have hev : dotProduct e0 (M.mulVec e0) = M 0 0 := by
      simp only [dotProduct, Matrix.mulVec]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp [e0]
        · intro j _ hj; simp [e0, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; simp [e0, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  refine ⟨ha, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have hsym : M j.succ i.succ = M i.succ j.succ := congr_fun (congr_fun hM.1 i.succ) j.succ
    rw [hsym]; ring
  · intro y hy
    let v : Fin n → ℝ := fun i => M i.succ 0
    let x : Fin (n + 1) → ℝ := Fin.cons (-(M 0 0)⁻¹ * dotProduct v y) y
    have hx : x ≠ 0 := by
      intro h0
      apply hy; ext i
      have := congr_fun h0 i.succ
      simpa [x] using this
    have hpos := hM.2 x hx
    have hsym0 : ∀ j : Fin n, M 0 j.succ = M j.succ 0 :=
      fun j => congr_fun (congr_fun hM.1 j.succ) 0
    have heq : dotProduct x (M.mulVec x) =
        dotProduct y ((Matrix.of fun i j : Fin n =>
          M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M j.succ 0).mulVec y) := by
      have ha_ne : M 0 0 ≠ 0 := ha.ne'
      have hof : ∀ i j : Fin n, (Matrix.of fun i j : Fin n =>
          M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M j.succ 0) i j =
          M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M j.succ 0 := fun _ _ => rfl
      change ∑ i : Fin (n + 1), x i * ∑ j : Fin (n + 1), M i j * x j =
        ∑ i : Fin n, y i * ∑ j : Fin n, (M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M j.succ 0) * y j
      rw [Fin.sum_univ_succ]
      simp only [x, Fin.cons_zero, Fin.cons_succ]
      have hrow0 : ∑ j : Fin (n + 1), M 0 j * Fin.cons (α := fun _ => ℝ) (-(M 0 0)⁻¹ * dotProduct v y) y j =
          M 0 0 * (-(M 0 0)⁻¹ * dotProduct v y) + ∑ j : Fin n, M j.succ 0 * y j := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hsym0 j]
      have hrowi : ∀ i : Fin n,
          ∑ j : Fin (n + 1), M i.succ j * Fin.cons (α := fun _ => ℝ) (-(M 0 0)⁻¹ * dotProduct v y) y j =
          M i.succ 0 * (-(M 0 0)⁻¹ * dotProduct v y) + ∑ j : Fin n, M i.succ j.succ * y j := by
        intro i; rw [Fin.sum_univ_succ]; simp
      have hL : ∑ i : Fin n, y i * ∑ j : Fin (n + 1), M i.succ j *
            Fin.cons (α := fun _ => ℝ) (-(M 0 0)⁻¹ * dotProduct v y) y j =
          -((M 0 0)⁻¹ * (∑ i : Fin n, M i.succ 0 * y i) ^ 2) +
            ∑ i : Fin n, y i * ∑ j : Fin n, M i.succ j.succ * y j := by
        have hvy : dotProduct v y = ∑ i : Fin n, M i.succ 0 * y i := rfl
        calc ∑ i : Fin n, y i * ∑ j : Fin (n + 1), M i.succ j *
                Fin.cons (α := fun _ => ℝ) (-(M 0 0)⁻¹ * dotProduct v y) y j
            = ∑ i : Fin n, (y i * (M i.succ 0 * (-(M 0 0)⁻¹ * dotProduct v y)) +
                y i * ∑ j : Fin n, M i.succ j.succ * y j) :=
                Finset.sum_congr rfl fun i _ => by rw [hrowi i, mul_add]
          _ = (∑ i : Fin n, y i * (M i.succ 0 * (-(M 0 0)⁻¹ * dotProduct v y))) +
                ∑ i : Fin n, y i * ∑ j : Fin n, M i.succ j.succ * y j :=
                Finset.sum_add_distrib
          _ = _ := by
                congr 1; rw [hvy, sq]
                have : ∑ i : Fin n, y i * (M i.succ 0 * (-(M 0 0)⁻¹ * ∑ j : Fin n, M j.succ 0 * y j)) =
                    (∑ i : Fin n, M i.succ 0 * y i) * (-(M 0 0)⁻¹ * ∑ j : Fin n, M j.succ 0 * y j) := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
                rw [this]; ring
      have hR : ∑ i : Fin n, y i * ∑ j : Fin n, (M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M j.succ 0) * y j =
          (∑ i : Fin n, y i * ∑ j : Fin n, M i.succ j.succ * y j) -
            (M 0 0)⁻¹ * (∑ i : Fin n, M i.succ 0 * y i) ^ 2 := by
        calc ∑ i : Fin n, y i * ∑ j : Fin n, (M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M j.succ 0) * y j
            = ∑ i : Fin n, (y i * ∑ j : Fin n, M i.succ j.succ * y j -
                y i * ∑ j : Fin n, (M 0 0)⁻¹ * M i.succ 0 * M j.succ 0 * y j) :=
                Finset.sum_congr rfl fun i _ => by
                  rw [← mul_sub, ← Finset.sum_sub_distrib]
                  congr 1; exact Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ i : Fin n, y i * ∑ j : Fin n, M i.succ j.succ * y j) -
                ∑ i : Fin n, y i * ∑ j : Fin n, (M 0 0)⁻¹ * M i.succ 0 * M j.succ 0 * y j :=
                Finset.sum_sub_distrib _ _
          _ = _ := by
                congr 1; rw [sq, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
      have h3 : (-(M 0 0)⁻¹ * dotProduct v y) *
            (M 0 0 * (-(M 0 0)⁻¹ * dotProduct v y) + ∑ j : Fin n, M j.succ 0 * y j) = 0 := by
        have hvy : dotProduct v y = ∑ i : Fin n, M i.succ 0 * y i := rfl
        rw [hvy]; field_simp [ha_ne]; ring
      rw [hrow0, hL, hR, h3, zero_add]
      ring
    linarith

private lemma det_schur {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : M 0 0 ≠ 0) :
    M.det = M 0 0 * (Matrix.of fun i j : Fin n =>
      M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M 0 j.succ).det := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j =>
      if i = j then 1
      else if j = 0 then -(M 0 0)⁻¹ * M i 0
      else 0
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [L]
    · intro i j hij
      have hne : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := by
        intro h0; subst h0; exact (Fin.not_lt_zero i) hij
      simp [L, hne, hj0]
  let U := L * M
  have hU_det : U.det = M.det := by rw [Matrix.det_mul, hL_det, one_mul]
  have hU00 : U 0 0 = M 0 0 := by
    simp only [U, Matrix.mul_apply, Fin.sum_univ_succ]
    have hL00 : L 0 0 = 1 := by simp [L]
    have hL0s : ∀ x : Fin n, L 0 x.succ = 0 := by
      intro x; simp [L, (Fin.succ_ne_zero x).symm, Fin.succ_ne_zero x]
    simp [hL00, hL0s]
  have hUi0 : ∀ i : Fin n, U i.succ 0 = 0 := by
    intro i
    simp only [U, Matrix.mul_apply, Fin.sum_univ_succ]
    have hLi0 : L i.succ 0 = -(M 0 0)⁻¹ * M i.succ 0 := by simp [L, Fin.succ_ne_zero i]
    have hLis : ∀ x : Fin n, L i.succ x.succ * M x.succ 0 = if i = x then M x.succ 0 else 0 := by
      intro x
      by_cases hix : i = x
      · subst hix; simp [L]
      · have hne : i.succ ≠ x.succ := fun h => hix (Fin.succ_inj.mp h)
        simp [L, hix, hne, Fin.succ_ne_zero x]
    rw [hLi0]
    simp_rw [hLis]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [ha]; ring
  have hUij : ∀ i j : Fin n, U i.succ j.succ =
      M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M 0 j.succ := by
    intro i j
    simp only [U, Matrix.mul_apply, Fin.sum_univ_succ]
    have hLi0 : L i.succ 0 = -(M 0 0)⁻¹ * M i.succ 0 := by simp [L, Fin.succ_ne_zero i]
    have hLis : ∀ x : Fin n, L i.succ x.succ * M x.succ j.succ =
        if i = x then M x.succ j.succ else 0 := by
      intro x
      by_cases hix : i = x
      · subst hix; simp [L]
      · have hne : i.succ ≠ x.succ := fun h => hix (Fin.succ_inj.mp h)
        simp [L, hix, hne, Fin.succ_ne_zero x]
    rw [hLi0]
    simp_rw [hLis]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  rw [← hU_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, hU00, hUi0, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero]
  congr 2
  ext i j
  exact hUij i j

private lemma isSymmPosDef_det_pos :
    ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}, IsSymmPosDef M → 0 < M.det
  | 0, _, _ => by simp
  | n + 1, M, hM => by
    obtain ⟨ha, hS⟩ := isSymmPosDef_schur hM
    have hsym0 : ∀ j : Fin n, M 0 j.succ = M j.succ 0 :=
      fun j => congr_fun (congr_fun hM.1 j.succ) 0
    rw [det_schur ha.ne']
    have hS_eq : (Matrix.of fun i j : Fin n => M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M 0 j.succ) =
        (Matrix.of fun i j : Fin n => M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M j.succ 0) := by
      ext i j; simp [hsym0]
    rw [hS_eq]
    exact mul_pos ha (isSymmPosDef_det_pos hS)

private lemma isSymmPosDef_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSymmPosDef M) : IsSymmPosDef M⁻¹ := by
  have hdet : IsUnit M.det := (isSymmPosDef_det_pos hM).ne'.isUnit
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM.1]
  · intro y hy
    let x := M⁻¹.mulVec y
    have hx : x ≠ 0 := by
      intro h0
      apply hy
      calc y = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec y := (Matrix.one_mulVec y).symm
        _ = (M * M⁻¹).mulVec y := by rw [hmul]
        _ = M.mulVec x := (Matrix.mulVec_mulVec y M M⁻¹).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hpos := hM.2 x hx
    have hMx : M.mulVec x = y := by
      change M.mulVec (M⁻¹.mulVec y) = y
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    have heq : dotProduct y (M⁻¹.mulVec y) = dotProduct x (M.mulVec x) := by
      change dotProduct y x = dotProduct x (M.mulVec x)
      rw [hMx, dotProduct_comm]
    rw [heq]; exact hpos

private lemma schur_block_inv {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsSymmPosDef M) :
    let a := M 0 0
    let v : Fin n → ℝ := fun i => M i.succ 0
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => M i.succ j.succ - a⁻¹ * v i * v j
    ∀ u : Fin (n + 1) → ℝ,
      dotProduct u (M⁻¹.mulVec u) =
        a⁻¹ * (u 0) ^ 2 +
          dotProduct (fun i => u i.succ - a⁻¹ * u 0 * v i)
            (S⁻¹.mulVec (fun i => u i.succ - a⁻¹ * u 0 * v i)) := by
  intro a v S u
  obtain ⟨ha, hS⟩ := isSymmPosDef_schur hM
  have ha_ne : a ≠ 0 := ha.ne'
  have hSdet : IsUnit S.det := (isSymmPosDef_det_pos hS).ne'.isUnit
  have hMdet : IsUnit M.det := (isSymmPosDef_det_pos hM).ne'.isUnit
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hSinv_sym : S⁻¹.IsSymm := (isSymmPosDef_inv hS).1
  have hsym0 : ∀ j : Fin n, M 0 j.succ = v j :=
    fun j => congr_fun (congr_fun hM.1 j.succ) 0
  let w : Fin n → ℝ := S⁻¹.mulVec v
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j =>
      Fin.cases (Fin.cases (a⁻¹ + a⁻¹ ^ 2 * dotProduct v w) (fun j' => -a⁻¹ * w j') j)
        (fun i' => Fin.cases (-a⁻¹ * w i') (fun j' => S⁻¹ i' j') j) i
  have hMN : M * N = 1 := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Matrix.mul_apply, Fin.sum_univ_succ, N, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, Matrix.one_apply_eq, hsym0]
      have hvw : ∑ x : Fin n, v x * (-a⁻¹ * w x) = -a⁻¹ * dotProduct v w := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hvw]; change a * (a⁻¹ + a⁻¹ ^ 2 * dotProduct v w) + -a⁻¹ * dotProduct v w = 1
      field_simp [ha_ne]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_succ, N, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm, hsym0]
      have h1 : ∑ x : Fin n, v x * S⁻¹ x j' = w j' := by
        have hsym : ∀ x, S⁻¹ x j' = S⁻¹ j' x := fun x => congr_fun (congr_fun hSinv_sym j') x
        simp_rw [hsym, mul_comm (v _)]; rfl
      rw [h1]; change a * (-a⁻¹ * w j') + w j' = 0
      field_simp [ha_ne]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_succ, N, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, Matrix.one_apply_ne (Fin.succ_ne_zero i')]
      have hM_eq : ∀ x : Fin n, M i'.succ x.succ = S i' x + a⁻¹ * v i' * v x := by
        intro x; simp [S, v]
      simp_rw [hM_eq]
      have hSw : ∑ x : Fin n, S i' x * w x = v i' := by
        have h1 : S.mulVec (S⁻¹.mulVec v) i' = v i' := by
          rw [Matrix.mulVec_mulVec, hSS, Matrix.one_mulVec]
        exact h1
      have hsum : ∑ x : Fin n, (S i' x + a⁻¹ * v i' * v x) * (-a⁻¹ * w x) =
          -a⁻¹ * v i' - a⁻¹ ^ 2 * v i' * dotProduct v w := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        have hA : ∑ x : Fin n, S i' x * (-a⁻¹ * w x) = -a⁻¹ * v i' := by
          rw [← hSw, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        have hB : ∑ x : Fin n, a⁻¹ * v i' * v x * (-a⁻¹ * w x) =
            -(a⁻¹ ^ 2 * v i' * dotProduct v w) := by
          simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hA, hB]; ring
      rw [hsum]
      change v i' * (a⁻¹ + a⁻¹ ^ 2 * dotProduct v w) + (-a⁻¹ * v i' - a⁻¹ ^ 2 * v i' * dotProduct v w) = 0
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_succ, N, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ]
      have hM_eq : ∀ x : Fin n, M i'.succ x.succ = S i' x + a⁻¹ * v i' * v x := by
        intro x; simp [S, v]
      simp_rw [hM_eq, add_mul, Finset.sum_add_distrib]
      have hSSij : ∑ x : Fin n, S i' x * S⁻¹ x j' = (1 : Matrix (Fin n) (Fin n) ℝ) i' j' := by
        simpa [Matrix.mul_apply] using congr_fun (congr_fun hSS i') j'
      have h1 : ∑ x : Fin n, a⁻¹ * v i' * v x * S⁻¹ x j' = a⁻¹ * v i' * w j' := by
        have hsym : ∀ x, S⁻¹ x j' = S⁻¹ j' x := fun x => congr_fun (congr_fun hSinv_sym j') x
        have hw : w j' = ∑ x : Fin n, S⁻¹ j' x * v x := rfl
        rw [hw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [hsym x]; ring
      rw [hSSij, h1]
      change v i' * (-a⁻¹ * w j') + ((1 : Matrix (Fin n) (Fin n) ℝ) i' j' + a⁻¹ * v i' * w j') =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i'.succ j'.succ
      have hone : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i'.succ j'.succ =
          (1 : Matrix (Fin n) (Fin n) ℝ) i' j' := by
        simp [Matrix.one_apply, Fin.succ_inj]
      rw [hone]; ring
  have hMinv : M⁻¹ = N := by
    calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M⁻¹ * (M * N) := by rw [hMN]
      _ = (M⁻¹ * M) * N := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * N := by rw [Matrix.nonsing_inv_mul M hMdet]
      _ = N := Matrix.one_mul _
  rw [hMinv]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, N, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ]
  have hsym : ∀ i j : Fin n, S⁻¹ i j = S⁻¹ j i :=
    fun i j => congr_fun (congr_fun hSinv_sym j) i
  have h1 : ∑ i : Fin n, u i.succ * (-a⁻¹ * w i * u 0 + ∑ j : Fin n, S⁻¹ i j * u j.succ) =
      -a⁻¹ * u 0 * (∑ i : Fin n, u i.succ * w i) +
        ∑ i : Fin n, u i.succ * ∑ j : Fin n, S⁻¹ i j * u j.succ := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ j : Fin n, -a⁻¹ * w j * u j.succ = -a⁻¹ * ∑ i : Fin n, u i.succ * w i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  have hR : ∑ i : Fin n, (u i.succ - a⁻¹ * u 0 * v i) *
      ∑ j : Fin n, S⁻¹ i j * (u j.succ - a⁻¹ * u 0 * v j) =
      (∑ i : Fin n, u i.succ * ∑ j : Fin n, S⁻¹ i j * u j.succ) -
        2 * a⁻¹ * u 0 * (∑ i : Fin n, u i.succ * w i) +
        a⁻¹ ^ 2 * (u 0) ^ 2 * (∑ i : Fin n, v i * w i) := by
    have hinner : ∀ i : Fin n, ∑ j : Fin n, S⁻¹ i j * (u j.succ - a⁻¹ * u 0 * v j) =
        (∑ j : Fin n, S⁻¹ i j * u j.succ) - a⁻¹ * u 0 * w i := by
      intro i
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      change ∑ j : Fin n, S⁻¹ i j * (a⁻¹ * u 0 * v j) = a⁻¹ * u 0 * ∑ j : Fin n, S⁻¹ i j * v j
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hinner, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have hcross : ∑ i : Fin n, a⁻¹ * u 0 * v i * ∑ j : Fin n, S⁻¹ i j * u j.succ =
        a⁻¹ * u 0 * ∑ j : Fin n, u j.succ * w j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ∑ i : Fin n, a⁻¹ * u 0 * v i * (S⁻¹ i j * u j.succ) =
        a⁻¹ * u 0 * (u j.succ * ∑ i : Fin n, S⁻¹ j i * v i)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hsym i j]; ring
    have hcross2 : ∑ i : Fin n, u i.succ * (a⁻¹ * u 0 * w i) =
        a⁻¹ * u 0 * ∑ i : Fin n, u i.succ * w i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hdiag : ∑ i : Fin n, a⁻¹ * u 0 * v i * (a⁻¹ * u 0 * w i) =
        a⁻¹ ^ 2 * (u 0) ^ 2 * ∑ i : Fin n, v i * w i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hcross, hcross2, hdiag]; ring
  rw [hR]
  ring

private lemma norm_cexp_neg_pi_quad_phase (q r : ℝ) :
    ‖Complex.exp (-(Real.pi : ℂ) * (q : ℂ) + 2 * (Real.pi : ℂ) * I * (r : ℂ))‖ =
      Real.exp (-(Real.pi * q)) := by
  rw [Complex.norm_exp]
  have h1 : -(Real.pi : ℂ) * (q : ℂ) = ((-(Real.pi * q) : ℝ) : ℂ) := by push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero]

private lemma summable_cexp_neg_pi_quad {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSymmPosDef M) (b c : Fin n → ℝ) :
    Summable fun m : Fin n → ℤ =>
      Complex.exp (-(Real.pi : ℂ) *
          (dotProduct (fun i => (m i : ℝ) + b i) (M.mulVec (fun i => (m i : ℝ) + b i)) : ℝ) +
        2 * (Real.pi : ℂ) * I * (dotProduct c (fun i => (m i : ℝ) + b i) : ℝ)) := by
  refine Summable.of_norm ?_
  simp_rw [norm_cexp_neg_pi_quad_phase]
  exact summable_exp_neg_pi_quad hM b

private lemma schur_quad_decomp {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsSymmPosDef M) (x : Fin (n + 1) → ℝ) :
    let a := M 0 0
    let v : Fin n → ℝ := fun i => M i.succ 0
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => M i.succ j.succ - a⁻¹ * v i * v j
    let x' : Fin n → ℝ := fun i => x i.succ
    dotProduct x (M.mulVec x) =
      dotProduct x' (S.mulVec x') + a * (x 0 + a⁻¹ * dotProduct v x') ^ 2 := by
  intro a v S x'
  have ha : a ≠ 0 := (isSymmPosDef_schur hM).1.ne'
  have hsym0 : ∀ j : Fin n, M 0 j.succ = v j :=
    fun j => congr_fun (congr_fun hM.1 j.succ) 0
  change ∑ i : Fin (n + 1), x i * ∑ j : Fin (n + 1), M i j * x j =
    (∑ i : Fin n, x i.succ * ∑ j : Fin n, (M i.succ j.succ - a⁻¹ * v i * v j) * x j.succ) +
      a * (x 0 + a⁻¹ * ∑ i : Fin n, v i * x i.succ) ^ 2
  rw [Fin.sum_univ_succ]
  have hrow0 : ∑ j : Fin (n + 1), M 0 j * x j = a * x 0 + ∑ j : Fin n, v j * x j.succ := by
    rw [Fin.sum_univ_succ]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hsym0 j]
  have hrowi : ∀ i : Fin n, ∑ j : Fin (n + 1), M i.succ j * x j =
      v i * x 0 + ∑ j : Fin n, M i.succ j.succ * x j.succ := fun i => Fin.sum_univ_succ _
  have h1 : ∑ i : Fin n, x i.succ * ∑ j : Fin (n + 1), M i.succ j * x j =
      x 0 * ∑ i : Fin n, v i * x i.succ +
        ∑ i : Fin n, x i.succ * ∑ j : Fin n, M i.succ j.succ * x j.succ := by
    calc ∑ i : Fin n, x i.succ * ∑ j : Fin (n + 1), M i.succ j * x j
        = ∑ i : Fin n, (x i.succ * (v i * x 0) + x i.succ * ∑ j : Fin n, M i.succ j.succ * x j.succ) :=
            Finset.sum_congr rfl fun i _ => by rw [hrowi i, mul_add]
      _ = (∑ i : Fin n, x i.succ * (v i * x 0)) +
            ∑ i : Fin n, x i.succ * ∑ j : Fin n, M i.succ j.succ * x j.succ :=
            Finset.sum_add_distrib
      _ = _ := by
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin n, x i.succ * ∑ j : Fin n, (M i.succ j.succ - a⁻¹ * v i * v j) * x j.succ =
      (∑ i : Fin n, x i.succ * ∑ j : Fin n, M i.succ j.succ * x j.succ) -
        a⁻¹ * (∑ i : Fin n, v i * x i.succ) ^ 2 := by
    calc ∑ i : Fin n, x i.succ * ∑ j : Fin n, (M i.succ j.succ - a⁻¹ * v i * v j) * x j.succ
        = ∑ i : Fin n, (x i.succ * ∑ j : Fin n, M i.succ j.succ * x j.succ -
            x i.succ * ∑ j : Fin n, a⁻¹ * v i * v j * x j.succ) :=
            Finset.sum_congr rfl fun i _ => by
              rw [← mul_sub, ← Finset.sum_sub_distrib]
              congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i : Fin n, x i.succ * ∑ j : Fin n, M i.succ j.succ * x j.succ) -
            ∑ i : Fin n, x i.succ * ∑ j : Fin n, a⁻¹ * v i * v j * x j.succ :=
            Finset.sum_sub_distrib _ _
      _ = _ := by
            congr 1; rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
  rw [hrow0, h1, h2]
  field_simp [ha]
  ring

private lemma posDef_poisson_term_factor {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsSymmPosDef M) (b c : Fin (n + 1) → ℝ) (m₀ : ℤ) (m' : Fin n → ℤ) :
    let a := M 0 0
    let v : Fin n → ℝ := fun i => M i.succ 0
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => M i.succ j.succ - a⁻¹ * v i * v j
    let b' : Fin n → ℝ := fun i => b i.succ
    let c' : Fin n → ℝ := fun i => c i.succ
    let x' : Fin n → ℝ := fun i => (m' i : ℝ) + b' i
    let bt : ℝ := b 0 + a⁻¹ * dotProduct v x'
    Complex.exp (-(Real.pi : ℂ) *
        (dotProduct (fun i => ((finConsEquiv (α := ℤ) n).symm (m₀, m') i : ℝ) + b i)
          (M.mulVec (fun i => ((finConsEquiv (α := ℤ) n).symm (m₀, m') i : ℝ) + b i)) : ℝ) +
      2 * (Real.pi : ℂ) * I *
        (dotProduct c (fun i => ((finConsEquiv (α := ℤ) n).symm (m₀, m') i : ℝ) + b i) : ℝ)) =
    Complex.exp (-(Real.pi : ℂ) * (dotProduct x' (S.mulVec x') : ℝ) +
      2 * (Real.pi : ℂ) * I * (dotProduct (fun i => c' i - a⁻¹ * c 0 * v i) x' : ℝ)) *
    Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((m₀ : ℂ) + (bt : ℂ)) ^ 2 +
      2 * (Real.pi : ℂ) * I * (c 0 : ℂ) * ((m₀ : ℂ) + (bt : ℂ))) := by
  intro a v S b' c' x' bt
  rw [← Complex.exp_add]
  congr 1
  have hq : dotProduct (fun i => ((finConsEquiv (α := ℤ) n).symm (m₀, m') i : ℝ) + b i)
        (M.mulVec (fun i => ((finConsEquiv (α := ℤ) n).symm (m₀, m') i : ℝ) + b i)) =
      dotProduct x' (S.mulVec x') + a * ((m₀ : ℝ) + bt) ^ 2 := by
    have h := schur_quad_decomp hM (fun i => ((finConsEquiv (α := ℤ) n).symm (m₀, m') i : ℝ) + b i)
    have htail : (fun i : Fin n => ((finConsEquiv (α := ℤ) n).symm (m₀, m') i.succ : ℝ) + b i.succ) = x' := rfl
    have hhead : ((finConsEquiv (α := ℤ) n).symm (m₀, m') 0 : ℝ) + b 0 = (m₀ : ℝ) + b 0 := rfl
    dsimp only at h
    rw [htail, hhead, add_assoc] at h
    exact h
  have hlin : dotProduct c (fun i => ((finConsEquiv (α := ℤ) n).symm (m₀, m') i : ℝ) + b i) =
      dotProduct (fun i => c' i - a⁻¹ * c 0 * v i) x' + c 0 * ((m₀ : ℝ) + bt) := by
    simp only [dotProduct, Fin.sum_univ_succ, finConsEquiv_symm_zero,
      finConsEquiv_symm_succ, x', bt, b', c']
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin n, a⁻¹ * c 0 * v i * ((m' i : ℝ) + b i.succ) =
        c 0 * (a⁻¹ * ∑ i : Fin n, v i * ((m' i : ℝ) + b i.succ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]; ring
  rw [hq, hlin]; push_cast; ring

private lemma posDef_poisson_swap_summable {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsSymmPosDef M) (b c : Fin (n + 1) → ℝ) :
    let a := M 0 0
    let v : Fin n → ℝ := fun i => M i.succ 0
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => M i.succ j.succ - a⁻¹ * v i * v j
    let b' : Fin n → ℝ := fun i => b i.succ
    let c' : Fin n → ℝ := fun i => c i.succ
    Summable fun p : (Fin n → ℤ) × ℤ =>
      Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((p.2 : ℂ) - (c 0 : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * I * (p.2 : ℂ) * (b 0 : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (p.1 i : ℝ) + b' i)
              (S.mulVec (fun i => (p.1 i : ℝ) + b' i)) : ℝ) +
          2 * (Real.pi : ℂ) * I *
            (dotProduct (fun i => c' i + a⁻¹ * ((p.2 : ℝ) - c 0) * v i)
              (fun i => (p.1 i : ℝ) + b' i) : ℝ)) := by
  intro a v S b' c'
  obtain ⟨ha, hS⟩ := isSymmPosDef_schur hM
  refine Summable.of_norm ?_
  have hnorm : ∀ p : (Fin n → ℤ) × ℤ,
      ‖Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((p.2 : ℂ) - (c 0 : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * I * (p.2 : ℂ) * (b 0 : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (p.1 i : ℝ) + b' i)
              (S.mulVec (fun i => (p.1 i : ℝ) + b' i)) : ℝ) +
          2 * (Real.pi : ℂ) * I *
            (dotProduct (fun i => c' i + a⁻¹ * ((p.2 : ℝ) - c 0) * v i)
              (fun i => (p.1 i : ℝ) + b' i) : ℝ))‖ =
      Real.exp (-(Real.pi * dotProduct (fun i => (p.1 i : ℝ) + b' i)
        (S.mulVec (fun i => (p.1 i : ℝ) + b' i)))) *
      Real.exp (-(Real.pi * a⁻¹ * ((p.2 : ℝ) + (-c 0)) ^ 2)) := by
    intro p
    rw [norm_mul, norm_cexp_neg_pi_quad_phase, mul_comm]
    congr 1
    rw [Complex.norm_exp]
    have h1 : -(Real.pi : ℂ) / (a : ℂ) * ((p.2 : ℂ) - (c 0 : ℂ)) ^ 2 =
        ((-(Real.pi * a⁻¹ * ((p.2 : ℝ) + (-c 0)) ^ 2) : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    have h2 : 2 * (Real.pi : ℂ) * I * (p.2 : ℂ) * (b 0 : ℂ) =
        ((2 * Real.pi * (p.2 : ℝ) * b 0 : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero]
  simp_rw [hnorm]
  exact summable_prod_mul_nonneg
    (fun m' : Fin n → ℤ => Real.exp (-(Real.pi * dotProduct (fun i => (m' i : ℝ) + b' i)
      (S.mulVec (fun i => (m' i : ℝ) + b' i)))))
    (fun k₀ : ℤ => Real.exp (-(Real.pi * a⁻¹ * ((k₀ : ℝ) + (-c 0)) ^ 2)))
    (summable_exp_neg_pi_quad hS b')
    (summable_exp_neg_pi_mul_sq (inv_pos.mpr ha) (-c 0))
    (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)

private lemma posDef_poisson_1d_inner {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsSymmPosDef M) (b c : Fin (n + 1) → ℝ) (m' : Fin n → ℤ) :
    let a := M 0 0
    let v : Fin n → ℝ := fun i => M i.succ 0
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => M i.succ j.succ - a⁻¹ * v i * v j
    let b' : Fin n → ℝ := fun i => b i.succ
    let c' : Fin n → ℝ := fun i => c i.succ
    ∑' m₀ : ℤ, Complex.exp (-(Real.pi : ℂ) *
        (dotProduct (fun i => ((finConsEquiv (α := ℤ) n).symm (m₀, m') i : ℝ) + b i)
          (M.mulVec (fun i => ((finConsEquiv (α := ℤ) n).symm (m₀, m') i : ℝ) + b i)) : ℝ) +
      2 * (Real.pi : ℂ) * I *
        (dotProduct c (fun i => ((finConsEquiv (α := ℤ) n).symm (m₀, m') i : ℝ) + b i) : ℝ)) =
    ((Real.sqrt a : ℂ))⁻¹ * ∑' k₀ : ℤ,
      Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((k₀ : ℂ) - (c 0 : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * I * (k₀ : ℂ) * (b 0 : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (m' i : ℝ) + b' i)
              (S.mulVec (fun i => (m' i : ℝ) + b' i)) : ℝ) +
          2 * (Real.pi : ℂ) * I *
            (dotProduct (fun i => c' i + a⁻¹ * ((k₀ : ℝ) - c 0) * v i)
              (fun i => (m' i : ℝ) + b' i) : ℝ)) := by
  intro a v S b' c'
  obtain ⟨ha, _⟩ := isSymmPosDef_schur hM
  have hfac := fun m₀ : ℤ => posDef_poisson_term_factor hM b c m₀ m'
  dsimp only at hfac
  simp_rw [hfac, tsum_mul_left]
  rw [poisson_gaussian_1d ha (b 0 + a⁻¹ * dotProduct v (fun i => (m' i : ℝ) + b' i)) (c 0)]
  rw [← mul_assoc, mul_comm _ (((Real.sqrt a : ℂ))⁻¹), mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun k₀ => ?_
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hdot : dotProduct (fun i => c' i + a⁻¹ * ((k₀ : ℝ) - c 0) * v i)
        (fun i => (m' i : ℝ) + b' i) =
      dotProduct (fun i => c' i - a⁻¹ * c 0 * v i) (fun i => (m' i : ℝ) + b' i) +
        (k₀ : ℝ) * (a⁻¹ * dotProduct v (fun i => (m' i : ℝ) + b' i)) := by
    simp only [dotProduct]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdot]; push_cast; ring

private lemma posDef_poisson_step_swap {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsSymmPosDef M) (b c : Fin (n + 1) → ℝ) :
    let a := M 0 0
    let v : Fin n → ℝ := fun i => M i.succ 0
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => M i.succ j.succ - a⁻¹ * v i * v j
    let b' : Fin n → ℝ := fun i => b i.succ
    let c' : Fin n → ℝ := fun i => c i.succ
    (∑' m : Fin (n + 1) → ℤ,
      Complex.exp (-(Real.pi : ℂ) *
          (dotProduct (fun i => (m i : ℝ) + b i) (M.mulVec (fun i => (m i : ℝ) + b i)) : ℝ) +
        2 * (Real.pi : ℂ) * I * (dotProduct c (fun i => (m i : ℝ) + b i) : ℝ))) =
    ((Real.sqrt a : ℂ))⁻¹ *
      ∑' k₀ : ℤ,
        Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((k₀ : ℂ) - (c 0 : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * I * (k₀ : ℂ) * (b 0 : ℂ)) *
        ∑' m' : Fin n → ℤ,
          Complex.exp (-(Real.pi : ℂ) *
              (dotProduct (fun i => (m' i : ℝ) + b' i)
                (S.mulVec (fun i => (m' i : ℝ) + b' i)) : ℝ) +
            2 * (Real.pi : ℂ) * I *
              (dotProduct (fun i => c' i + a⁻¹ * ((k₀ : ℝ) - c 0) * v i)
                (fun i => (m' i : ℝ) + b' i) : ℝ)) := by
  intro a v S b' c'
  let e := finConsEquiv (α := ℤ) n
  let F : ℤ × (Fin n → ℤ) → ℂ := fun p =>
    Complex.exp (-(Real.pi : ℂ) *
        (dotProduct (fun i => (e.symm p i : ℝ) + b i)
          (M.mulVec (fun i => (e.symm p i : ℝ) + b i)) : ℝ) +
      2 * (Real.pi : ℂ) * I * (dotProduct c (fun i => (e.symm p i : ℝ) + b i) : ℝ))
  let G : (Fin n → ℤ) × ℤ → ℂ := fun p =>
    Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((p.2 : ℂ) - (c 0 : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * I * (p.2 : ℂ) * (b 0 : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) *
          (dotProduct (fun i => (p.1 i : ℝ) + b' i)
            (S.mulVec (fun i => (p.1 i : ℝ) + b' i)) : ℝ) +
        2 * (Real.pi : ℂ) * I *
          (dotProduct (fun i => c' i + a⁻¹ * ((p.2 : ℝ) - c 0) * v i)
            (fun i => (p.1 i : ℝ) + b' i) : ℝ))
  have hsum_e : Summable F :=
    (summable_cexp_neg_pi_quad hM b c).comp_injective e.symm.injective
  have hg_sum : Summable G := posDef_poisson_swap_summable hM b c
  calc (∑' m : Fin (n + 1) → ℤ,
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (m i : ℝ) + b i) (M.mulVec (fun i => (m i : ℝ) + b i)) : ℝ) +
          2 * (Real.pi : ℂ) * I * (dotProduct c (fun i => (m i : ℝ) + b i) : ℝ)))
      = ∑' p : ℤ × (Fin n → ℤ), F p := (Equiv.tsum_eq e.symm _).symm
    _ = ∑' m₀ : ℤ, ∑' m' : Fin n → ℤ, F (m₀, m') :=
          Summable.tsum_prod' hsum_e (fun m₀ => hsum_e.comp_injective (Prod.mk_right_injective m₀))
    _ = ∑' m' : Fin n → ℤ, ∑' m₀ : ℤ, F (m₀, m') :=
          (Summable.tsum_comm' (f := fun m₀ m' => F (m₀, m')) hsum_e
            (fun m₀ => hsum_e.comp_injective (Prod.mk_right_injective m₀))
            (fun m' => hsum_e.comp_injective (Prod.mk_left_injective m'))).symm
    _ = ∑' m' : Fin n → ℤ, ((Real.sqrt a : ℂ))⁻¹ * ∑' k₀ : ℤ, G (m', k₀) :=
          tsum_congr fun m' => posDef_poisson_1d_inner hM b c m'
    _ = ((Real.sqrt a : ℂ))⁻¹ * ∑' m' : Fin n → ℤ, ∑' k₀ : ℤ, G (m', k₀) := tsum_mul_left
    _ = ((Real.sqrt a : ℂ))⁻¹ * ∑' k₀ : ℤ, ∑' m' : Fin n → ℤ, G (m', k₀) := by
          congr 1
          exact (Summable.tsum_comm' (f := fun m' k₀ => G (m', k₀)) hg_sum
            (fun m' => hg_sum.comp_injective (Prod.mk_right_injective m'))
            (fun k₀ => hg_sum.comp_injective (Prod.mk_left_injective k₀))).symm
    _ = _ := by
          congr 1
          exact tsum_congr fun k₀ => by dsimp only [G]; exact tsum_mul_left

private lemma posDef_poisson_summation_shift :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ), IsSymmPosDef M →
      ∀ (b c : Fin n → ℝ),
        ∑' m : Fin n → ℤ,
          Complex.exp (-(Real.pi : ℂ) *
              (dotProduct (fun i => (m i : ℝ) + b i) (M.mulVec (fun i => (m i : ℝ) + b i)) : ℝ) +
            2 * (Real.pi : ℂ) * I * (dotProduct c (fun i => (m i : ℝ) + b i) : ℝ)) =
        ((Real.sqrt M.det : ℂ))⁻¹ *
          ∑' k : Fin n → ℤ,
            Complex.exp (-(Real.pi : ℂ) *
                (dotProduct (fun i => (k i : ℝ) - c i) (M⁻¹.mulVec (fun i => (k i : ℝ) - c i)) : ℝ) +
              2 * (Real.pi : ℂ) * I * (dotProduct (fun i => (k i : ℝ)) b : ℝ))
  | 0, M, _, b, c => by
    have hdet : M.det = 1 := Matrix.det_fin_zero
    rw [tsum_fintype, tsum_fintype, hdet]
    simp
  | n + 1, M, hM, b, c => by
    obtain ⟨ha, hS⟩ := isSymmPosDef_schur hM
    let a := M 0 0
    let v : Fin n → ℝ := fun i => M i.succ 0
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => M i.succ j.succ - a⁻¹ * v i * v j
    let b' : Fin n → ℝ := fun i => b i.succ
    let c' : Fin n → ℝ := fun i => c i.succ
    have hsym0 : ∀ j : Fin n, M 0 j.succ = v j :=
      fun j => congr_fun (congr_fun hM.1 j.succ) 0
    rw [posDef_poisson_step_swap hM b c]
    have hIH : ∀ k₀ : ℤ,
        (∑' m' : Fin n → ℤ,
          Complex.exp (-(Real.pi : ℂ) *
              (dotProduct (fun i => (m' i : ℝ) + b' i)
                (S.mulVec (fun i => (m' i : ℝ) + b' i)) : ℝ) +
            2 * (Real.pi : ℂ) * I *
              (dotProduct (fun i => c' i + a⁻¹ * ((k₀ : ℝ) - c 0) * v i)
                (fun i => (m' i : ℝ) + b' i) : ℝ))) =
        ((Real.sqrt S.det : ℂ))⁻¹ *
          ∑' k' : Fin n → ℤ,
            Complex.exp (-(Real.pi : ℂ) *
                (dotProduct (fun i => (k' i : ℝ) - (c' i + a⁻¹ * ((k₀ : ℝ) - c 0) * v i))
                  (S⁻¹.mulVec (fun i => (k' i : ℝ) - (c' i + a⁻¹ * ((k₀ : ℝ) - c 0) * v i))) : ℝ) +
              2 * (Real.pi : ℂ) * I * (dotProduct (fun i => (k' i : ℝ)) b' : ℝ)) :=
      fun k₀ => posDef_poisson_summation_shift S hS b' (fun i => c' i + a⁻¹ * ((k₀ : ℝ) - c 0) * v i)
    have hpull :
        (∑' k₀ : ℤ,
          Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((k₀ : ℂ) - (c 0 : ℂ)) ^ 2 +
            2 * (Real.pi : ℂ) * I * (k₀ : ℂ) * (b 0 : ℂ)) *
          ∑' m' : Fin n → ℤ,
            Complex.exp (-(Real.pi : ℂ) *
                (dotProduct (fun i => (m' i : ℝ) + b' i)
                  (S.mulVec (fun i => (m' i : ℝ) + b' i)) : ℝ) +
              2 * (Real.pi : ℂ) * I *
                (dotProduct (fun i => c' i + a⁻¹ * ((k₀ : ℝ) - c 0) * v i)
                  (fun i => (m' i : ℝ) + b' i) : ℝ))) =
        ((Real.sqrt S.det : ℂ))⁻¹ *
          ∑' k₀ : ℤ,
            Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((k₀ : ℂ) - (c 0 : ℂ)) ^ 2 +
              2 * (Real.pi : ℂ) * I * (k₀ : ℂ) * (b 0 : ℂ)) *
            ∑' k' : Fin n → ℤ,
              Complex.exp (-(Real.pi : ℂ) *
                  (dotProduct (fun i => (k' i : ℝ) - (c' i + a⁻¹ * ((k₀ : ℝ) - c 0) * v i))
                    (S⁻¹.mulVec (fun i => (k' i : ℝ) - (c' i + a⁻¹ * ((k₀ : ℝ) - c 0) * v i))) : ℝ) +
                2 * (Real.pi : ℂ) * I * (dotProduct (fun i => (k' i : ℝ)) b' : ℝ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k₀ => ?_
      rw [hIH k₀, ← mul_assoc, mul_comm _ (((Real.sqrt S.det : ℂ))⁻¹), mul_assoc]
    rw [hpull, ← mul_assoc]
    have hdet_eq : M.det = a * S.det := by
      have hS_eq : (Matrix.of fun i j : Fin n => M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M 0 j.succ) = S := by
        ext i j
        exact congrArg (fun t => M i.succ j.succ - a⁻¹ * v i * t) (hsym0 j)
      rw [det_schur ha.ne', hS_eq]
    have hsqrt_prod : ((Real.sqrt a : ℂ))⁻¹ * ((Real.sqrt S.det : ℂ))⁻¹ =
        ((Real.sqrt M.det : ℂ))⁻¹ := by
      rw [hdet_eq, Real.sqrt_mul ha.le, Complex.ofReal_mul, mul_inv]
    rw [hsqrt_prod]
    congr 1
    let e := finConsEquiv (α := ℤ) n
    have hsum_rhs : Summable fun k : Fin (n + 1) → ℤ =>
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (k i : ℝ) - c i) (M⁻¹.mulVec (fun i => (k i : ℝ) - c i)) : ℝ) +
          2 * (Real.pi : ℂ) * I * (dotProduct (fun i => (k i : ℝ)) b : ℝ)) := by
      refine Summable.of_norm ?_
      simp_rw [norm_cexp_neg_pi_quad_phase, sub_eq_add_neg]
      exact summable_exp_neg_pi_quad (isSymmPosDef_inv hM) (fun i => -c i)
    have hsum_re : Summable (fun p : ℤ × (Fin n → ℤ) =>
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (e.symm p i : ℝ) - c i)
              (M⁻¹.mulVec (fun i => (e.symm p i : ℝ) - c i)) : ℝ) +
          2 * (Real.pi : ℂ) * I * (dotProduct (fun i => (e.symm p i : ℝ)) b : ℝ))) :=
      hsum_rhs.comp_injective e.symm.injective
    rw [← Equiv.tsum_eq e.symm,
      Summable.tsum_prod' hsum_re (fun k₀ => hsum_re.comp_injective (Prod.mk_right_injective k₀))]
    refine tsum_congr fun k₀ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun k' => ?_
    rw [← Complex.exp_add]
    congr 1
    have hblk := schur_block_inv hM (fun i => (e.symm (k₀, k') i : ℝ) - c i)
    have hsub_eq : (fun i : Fin n => (e.symm (k₀, k') i.succ : ℝ) - c i.succ -
        a⁻¹ * ((e.symm (k₀, k') 0 : ℝ) - c 0) * v i) =
        (fun i : Fin n => (k' i : ℝ) - (c' i + a⁻¹ * ((k₀ : ℝ) - c 0) * v i)) := by
      ext i; simp only [e, finConsEquiv_symm_zero, finConsEquiv_symm_succ, c']; ring
    rw [hblk, hsub_eq]
    have hlin_k : dotProduct (fun i => (e.symm (k₀, k') i : ℝ)) b =
        (k₀ : ℝ) * b 0 + dotProduct (fun i => (k' i : ℝ)) b' := by
      change ∑ i : Fin (n + 1), (e.symm (k₀, k') i : ℝ) * b i =
        (k₀ : ℝ) * b 0 + ∑ i : Fin n, (k' i : ℝ) * b i.succ
      rw [Fin.sum_univ_succ]; rfl
    rw [hlin_k]
    have hk0_eq : (e.symm (k₀, k') 0 : ℝ) = (k₀ : ℝ) := rfl
    rw [hk0_eq]
    push_cast
    rw [div_eq_mul_inv]
    ring

/-- Real `n`-dimensional Gaussian Poisson summation for any invertible lattice matrix `A`
and positive diagonal weights `t`. -/
private lemma lattice_gaussian_poisson {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) :
    ∑' m : Fin n → ℤ,
        Real.exp (-(Real.pi * ∑ i : Fin n, t i * (A.mulVec (fun j => (m j : ℝ)) i) ^ 2)) =
      (|A.det| * ∏ i : Fin n, Real.sqrt (t i))⁻¹ *
        ∑' k : Fin n → ℤ,
          Real.exp (-(Real.pi *
            ∑ i : Fin n, (t i)⁻¹ * ((Matrix.transpose A⁻¹).mulVec (fun j => (k j : ℝ)) i) ^ 2)) := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal t
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.transpose A * D * A
  have hM_quad : ∀ x : Fin n → ℝ,
      dotProduct x (M.mulVec x) = ∑ i : Fin n, t i * (A.mulVec x i) ^ 2 := by
    intro x
    have h1 : dotProduct x (M.mulVec x) = dotProduct (A.mulVec x) (D.mulVec (A.mulVec x)) := by
      calc dotProduct x (M.mulVec x)
          = dotProduct x ((Matrix.transpose A * (D * A)).mulVec x) := by
              change dotProduct x ((Matrix.transpose A * D * A).mulVec x) = _
              rw [Matrix.mul_assoc]
        _ = dotProduct x ((Matrix.transpose A).mulVec ((D * A).mulVec x)) := by
              rw [Matrix.mulVec_mulVec]
        _ = dotProduct (Matrix.vecMul x (Matrix.transpose A)) ((D * A).mulVec x) :=
              Matrix.dotProduct_mulVec x (Matrix.transpose A) ((D * A).mulVec x)
        _ = dotProduct (A.mulVec x) (D.mulVec (A.mulVec x)) := by
              rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    rw [h1]
    simp only [dotProduct, D, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hA_unit : IsUnit A.det := hA.isUnit
  have hA_inj : Function.Injective A.mulVec := by
    intro x y hxy
    have := congr_arg A⁻¹.mulVec hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_unit] using this
  have hM : IsSymmPosDef M := by
    refine ⟨?_, ?_⟩
    · simp only [Matrix.IsSymm, M, Matrix.transpose_mul, Matrix.transpose_transpose,
        D, Matrix.diagonal_transpose, Matrix.mul_assoc]
    · intro x hx
      rw [hM_quad]
      have hAx : A.mulVec x ≠ 0 := by
        intro h0; exact hx (hA_inj (by simpa [Matrix.mulVec_zero] using h0))
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, A.mulVec x i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hAx (funext hall)
      refine Finset.sum_pos' (fun i _ => mul_nonneg (ht i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (ht i₀) (sq_pos_of_ne_zero hi₀)⟩
  have hMinv : M⁻¹ = A⁻¹ * Matrix.diagonal (fun i => (t i)⁻¹) * Matrix.transpose A⁻¹ := by
    have hMdet : IsUnit M.det := (isSymmPosDef_det_pos hM).ne'.isUnit
    have hprod : M * (A⁻¹ * Matrix.diagonal (fun i => (t i)⁻¹) * Matrix.transpose A⁻¹) = 1 := by
      have hD : D * Matrix.diagonal (fun i => (t i)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; simp [(ht i).ne']
        · simp [hij]
      have hAt : Matrix.transpose A * Matrix.transpose A⁻¹ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hA_unit, Matrix.transpose_one]
      calc M * (A⁻¹ * Matrix.diagonal (fun i => (t i)⁻¹) * Matrix.transpose A⁻¹)
          = Matrix.transpose A * D * (A * A⁻¹) * Matrix.diagonal (fun i => (t i)⁻¹) * Matrix.transpose A⁻¹ := by
              simp only [M, Matrix.mul_assoc]
        _ = Matrix.transpose A * (D * Matrix.diagonal (fun i => (t i)⁻¹)) * Matrix.transpose A⁻¹ := by
              rw [Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Matrix.transpose A * Matrix.transpose A⁻¹ := by rw [hD, Matrix.mul_one]
        _ = 1 := hAt
    calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M⁻¹ * (M * (A⁻¹ * Matrix.diagonal (fun i => (t i)⁻¹) * Matrix.transpose A⁻¹)) := by rw [hprod]
      _ = (M⁻¹ * M) * (A⁻¹ * Matrix.diagonal (fun i => (t i)⁻¹) * Matrix.transpose A⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (A⁻¹ * Matrix.diagonal (fun i => (t i)⁻¹) * Matrix.transpose A⁻¹) := by
            rw [Matrix.nonsing_inv_mul M hMdet]
      _ = _ := Matrix.one_mul _
  have hMinv_quad : ∀ y : Fin n → ℝ,
      dotProduct y (M⁻¹.mulVec y) = ∑ i : Fin n, (t i)⁻¹ * ((Matrix.transpose A⁻¹).mulVec y i) ^ 2 := by
    intro y
    have h1 : dotProduct y (M⁻¹.mulVec y) =
        dotProduct ((Matrix.transpose A⁻¹).mulVec y)
          ((Matrix.diagonal (fun i => (t i)⁻¹)).mulVec ((Matrix.transpose A⁻¹).mulVec y)) := by
      let D' := Matrix.diagonal (fun i => (t i)⁻¹)
      calc dotProduct y (M⁻¹.mulVec y)
          = dotProduct y ((A⁻¹ * (D' * Matrix.transpose A⁻¹)).mulVec y) := by
              rw [hMinv, Matrix.mul_assoc]
        _ = dotProduct y (A⁻¹.mulVec ((D' * Matrix.transpose A⁻¹).mulVec y)) := by
              rw [Matrix.mulVec_mulVec]
        _ = dotProduct (Matrix.vecMul y A⁻¹) ((D' * Matrix.transpose A⁻¹).mulVec y) :=
              Matrix.dotProduct_mulVec y A⁻¹ _
        _ = dotProduct ((Matrix.transpose A⁻¹).mulVec y) (D'.mulVec ((Matrix.transpose A⁻¹).mulVec y)) := by
              have hvec : Matrix.vecMul y A⁻¹ = (Matrix.transpose A⁻¹).mulVec y :=
                (Matrix.mulVec_transpose A⁻¹ y).symm
              rw [hvec, Matrix.mulVec_mulVec]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hdet : Real.sqrt M.det = |A.det| * ∏ i : Fin n, Real.sqrt (t i) := by
    have hMdet : M.det = A.det ^ 2 * ∏ i : Fin n, t i := by
      simp only [M, D, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
      ring
    rw [hMdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      Real.sqrt_prod _ (fun i _ => (ht i).le)]
  have hpois := congr_arg Complex.re (posDef_poisson_summation_shift M hM 0 0)
  have hlhs : (∑' m : Fin n → ℤ,
      Complex.exp (-(Real.pi : ℂ) *
          (dotProduct (fun i => (m i : ℝ) + (0 : Fin n → ℝ) i)
            (M.mulVec (fun i => (m i : ℝ) + (0 : Fin n → ℝ) i)) : ℝ) +
        2 * (Real.pi : ℂ) * I *
          (dotProduct (0 : Fin n → ℝ) (fun i => (m i : ℝ) + (0 : Fin n → ℝ) i) : ℝ))).re =
      ∑' m : Fin n → ℤ,
        Real.exp (-(Real.pi * ∑ i : Fin n, t i * (A.mulVec (fun j => (m j : ℝ)) i) ^ 2)) := by
    have hsimp : ∀ m : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (m i : ℝ) + (0 : Fin n → ℝ) i)
              (M.mulVec (fun i => (m i : ℝ) + (0 : Fin n → ℝ) i)) : ℝ) +
          2 * (Real.pi : ℂ) * I *
            (dotProduct (0 : Fin n → ℝ) (fun i => (m i : ℝ) + (0 : Fin n → ℝ) i) : ℝ)) =
        (Real.exp (-(Real.pi * ∑ i : Fin n, t i * (A.mulVec (fun j => (m j : ℝ)) i) ^ 2)) : ℂ) := by
      intro m
      rw [Complex.ofReal_exp]
      congr 1
      have h0 : (fun i : Fin n => (m i : ℝ) + (0 : Fin n → ℝ) i) = (fun i : Fin n => (m i : ℝ)) := by
        ext i; simp
      rw [h0, zero_dotProduct, hM_quad]
      push_cast; ring
    rw [tsum_congr hsimp, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hrhs : (((Real.sqrt M.det : ℂ))⁻¹ *
      ∑' k : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (k i : ℝ) - (0 : Fin n → ℝ) i)
              (M⁻¹.mulVec (fun i => (k i : ℝ) - (0 : Fin n → ℝ) i)) : ℝ) +
          2 * (Real.pi : ℂ) * I * (dotProduct (fun i => (k i : ℝ)) (0 : Fin n → ℝ) : ℝ))).re =
      (|A.det| * ∏ i : Fin n, Real.sqrt (t i))⁻¹ *
        ∑' k : Fin n → ℤ,
          Real.exp (-(Real.pi *
            ∑ i : Fin n, (t i)⁻¹ * ((Matrix.transpose A⁻¹).mulVec (fun j => (k j : ℝ)) i) ^ 2)) := by
    have hsimp : ∀ k : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (k i : ℝ) - (0 : Fin n → ℝ) i)
              (M⁻¹.mulVec (fun i => (k i : ℝ) - (0 : Fin n → ℝ) i)) : ℝ) +
          2 * (Real.pi : ℂ) * I * (dotProduct (fun i => (k i : ℝ)) (0 : Fin n → ℝ) : ℝ)) =
        (Real.exp (-(Real.pi * ∑ i : Fin n, (t i)⁻¹ * ((Matrix.transpose A⁻¹).mulVec (fun j => (k j : ℝ)) i) ^ 2)) : ℂ) := by
      intro k
      rw [Complex.ofReal_exp]
      congr 1
      have h0 : (fun i : Fin n => (k i : ℝ) - (0 : Fin n → ℝ) i) = (fun i : Fin n => (k i : ℝ)) := by
        ext i; simp
      rw [h0, dotProduct_zero, hMinv_quad]
      push_cast; ring
    rw [tsum_congr hsimp, ← Complex.ofReal_tsum, hdet, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [hlhs, hrhs] at hpois
  exact hpois

end Poisson

/- ============================================================================
Section 2: Entire Reciprocal Gamma Factor & Totally Real Number Field Setup
============================================================================ -/

section GammaAndTotallyReal

private noncomputable def invGammaℝDslope (s : ℂ) : ℂ :=
  dslope (fun z : ℂ => (Complex.Gammaℝ z)⁻¹) 0 s

private lemma differentiable_invGammaℝDslope : Differentiable ℂ invGammaℝDslope := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => (Complex.Gammaℝ z)⁻¹) Set.univ :=
    Complex.differentiable_Gammaℝ_inv.differentiableOn
  have hd : DifferentiableOn ℂ invGammaℝDslope Set.univ :=
    (Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ (0 : ℂ)))).mpr hdiff
  exact differentiableOn_univ.mp hd

private lemma mul_invGammaℝDslope {s : ℂ} (hs : s ≠ 0) :
    s * invGammaℝDslope s = (Complex.Gammaℝ s)⁻¹ := by
  have h0 : (Complex.Gammaℝ 0)⁻¹ = 0 := by
    have : Complex.Gammaℝ 0 = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
    rw [this, inv_zero]
  rw [invGammaℝDslope, dslope_of_ne _ hs, slope_def_field, h0, sub_zero, sub_zero,
    mul_div_cancel₀ _ hs]

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma card_infinitePlace_eq_finrank :
    Fintype.card (NumberField.InfinitePlace F) = Module.finrank ℚ F := by
  classical
  rw [NumberField.IsTotallyReal.finrank F, NumberField.InfinitePlace.nrRealPlaces]
  exact (Fintype.card_of_subtype _ (fun w => by simp [NumberField.IsTotallyReal.isReal w])).symm

private lemma rank_add_one_eq_finrank :
    NumberField.Units.rank F + 1 = Module.finrank ℚ F := by
  rw [NumberField.Units.rank, card_infinitePlace_eq_finrank F]
  exact Nat.sub_add_cancel Module.finrank_pos

private noncomputable def placeEquiv :
    NumberField.InfinitePlace F ≃ Fin (Module.finrank ℚ F) :=
  Fintype.equivFinOfCardEq (card_infinitePlace_eq_finrank F)

/-- The `i`-th real embedding `F →+* ℝ` of a totally real number field `F`. -/
private noncomputable def realEmb (i : Fin (Module.finrank ℚ F)) : F →+* ℝ :=
  NumberField.InfinitePlace.embedding_of_isReal
    (NumberField.IsTotallyReal.isReal ((placeEquiv F).symm i))

private lemma abs_realEmb_eq_place (i : Fin (Module.finrank ℚ F)) (x : F) :
    |realEmb F i x| = ((placeEquiv F).symm i) x := by
  simpa [realEmb, Real.norm_eq_abs] using
    NumberField.InfinitePlace.norm_embedding_of_isReal
      (NumberField.IsTotallyReal.isReal ((placeEquiv F).symm i)) x

private lemma realEmb_ne_zero (i : Fin (Module.finrank ℚ F)) {x : F} (hx : x ≠ 0) :
    realEmb F i x ≠ 0 :=
  map_ne_zero_iff (realEmb F i) (RingHom.injective _) |>.mpr hx

private lemma realEmb_complex_equiv :
    Function.Bijective (fun i : Fin (Module.finrank ℚ F) =>
      ((placeEquiv F).symm i).embedding) := by
  have hinj : Function.Injective (fun i : Fin (Module.finrank ℚ F) =>
      ((placeEquiv F).symm i).embedding) := by
    intro i j hij
    have hmk : NumberField.InfinitePlace.mk ((placeEquiv F).symm i).embedding =
        NumberField.InfinitePlace.mk ((placeEquiv F).symm j).embedding :=
      congrArg NumberField.InfinitePlace.mk hij
    rw [NumberField.InfinitePlace.mk_embedding, NumberField.InfinitePlace.mk_embedding] at hmk
    exact (placeEquiv F).symm.injective hmk
  have hcard : Fintype.card (Fin (Module.finrank ℚ F)) = Fintype.card (F →+* ℂ) := by
    rw [Fintype.card_fin, NumberField.Embeddings.card F ℂ]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

private lemma prod_abs_realEmb_eq_abs_norm (x : F) :
    ∏ i : Fin (Module.finrank ℚ F), |realEmb F i x| = |(Algebra.norm ℚ x : ℝ)| := by
  classical
  have hprod : ∏ w : NumberField.InfinitePlace F, w x = |(Algebra.norm ℚ x : ℝ)| := by
    have h := NumberField.InfinitePlace.prod_eq_abs_norm (K := F) x
    have hmult : ∀ w : NumberField.InfinitePlace F, w x ^ w.mult = w x := fun w => by
      rw [NumberField.IsTotallyReal.mult_eq w, pow_one]
    simpa [hmult] using h
  calc ∏ i : Fin (Module.finrank ℚ F), |realEmb F i x|
      = ∏ i : Fin (Module.finrank ℚ F), ((placeEquiv F).symm i) x :=
          Finset.prod_congr rfl fun i _ => abs_realEmb_eq_place F i x
    _ = ∏ w : NumberField.InfinitePlace F, w x :=
          Equiv.prod_comp (placeEquiv F).symm (fun w => w x)
    _ = |(Algebra.norm ℚ x : ℝ)| := hprod

private lemma prod_abs_realEmb_int (x : NumberField.RingOfIntegers F) :
    ∏ i : Fin (Module.finrank ℚ F), |realEmb F i (x : F)| =
      ((Algebra.norm ℤ x).natAbs : ℝ) := by
  rw [prod_abs_realEmb_eq_abs_norm F (x : F),
    NumberField.RingOfIntegers.coe_eq_algebraMap, ← Algebra.coe_norm_int,
    Rat.cast_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private lemma prod_abs_realEmb_unit (u : (NumberField.RingOfIntegers F)ˣ) :
    ∏ i : Fin (Module.finrank ℚ F), |realEmb F i (u : F)| = 1 := by
  rw [prod_abs_realEmb_int F (u : NumberField.RingOfIntegers F)]
  have h1 : (Algebra.norm ℤ (u : NumberField.RingOfIntegers F)).natAbs = 1 := by
    have hu : IsUnit (Algebra.norm ℤ (u : NumberField.RingOfIntegers F)) :=
      u.isUnit.map (Algebra.norm ℤ)
    exact Int.isUnit_iff_natAbs_eq.mp hu
  simp [h1]

private lemma sum_realEmb_eq_trace (x : F) :
    ∑ i : Fin (Module.finrank ℚ F), realEmb F i x = (Algebra.trace ℚ F x : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have h1 : ∀ i : Fin (Module.finrank ℚ F),
      (realEmb F i x : ℂ) = ((placeEquiv F).symm i).embedding x := fun i =>
    NumberField.InfinitePlace.embedding_of_isReal_apply
      (NumberField.IsTotallyReal.isReal ((placeEquiv F).symm i)) x
  simp_rw [h1]
  let eC : Fin (Module.finrank ℚ F) ≃ (F →+* ℂ) :=
    Equiv.ofBijective _ (realEmb_complex_equiv F)
  have h2 : ∑ i : Fin (Module.finrank ℚ F), ((placeEquiv F).symm i).embedding x =
      ∑ φ : F →+* ℂ, φ x :=
    Equiv.sum_comp eC (fun φ : F →+* ℂ => φ x)
  rw [h2]
  have htr := trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x)
  have hrat : (algebraMap ℚ ℂ) (Algebra.trace ℚ F x) = ((Algebra.trace ℚ F x : ℝ) : ℂ) := by
    simp
  rw [← hrat, htr]
  exact Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x) (fun _ => rfl)

/-- For a totally real field, the only roots of unity in `(𝓞 F)ˣ` are `1` and `-1`. -/
private lemma mem_torsion_iff_eq_one_or_neg_one (u : (NumberField.RingOfIntegers F)ˣ) :
    u ∈ NumberField.Units.torsion F ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro hu
    have hfin : IsOfFinOrder u := hu
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    let i0 : Fin (Module.finrank ℚ F) := ⟨0, Module.finrank_pos⟩
    have hreal : (realEmb F i0 (u : F)) ^ k = 1 := by
      have h1 : ((u ^ k : (NumberField.RingOfIntegers F)ˣ) : F) = 1 := by rw [hpow]; simp
      have h2 : ((u : F) ^ k) = 1 := by simpa using h1
      rw [← map_pow, h2, map_one]
    have habs : |realEmb F i0 (u : F)| = 1 := by
      have hpow_abs : |realEmb F i0 (u : F)| ^ k = 1 := by
        rw [← abs_pow, hreal, abs_one]
      have hnn : 0 ≤ |realEmb F i0 (u : F)| := abs_nonneg _
      nlinarith [pow_eq_one_iff_of_nonneg hnn hk.ne' |>.mp hpow_abs]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | hm1
    · left
      apply Units.ext
      apply NumberField.RingOfIntegers.coe_injective
      apply (realEmb F i0).injective
      simpa using h1
    · right
      apply Units.ext
      apply NumberField.RingOfIntegers.coe_injective
      apply (realEmb F i0).injective
      simpa using hm1
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by simp⟩

/-- A free `ℤ`-basis of any nonzero integral ideal `J ⊆ 𝓞 F` indexed by `Fin (finrank ℚ F)`. -/
private noncomputable def idealZBasis (J : (Ideal (NumberField.RingOfIntegers F))⁰) :
    Module.Basis (Fin (Module.finrank ℚ F)) ℤ J.1 := by
  classical
  haveI : Module.Free ℤ J.1 :=
    Module.free_of_finite_type_torsion_free' (R := ℤ) (M := J.1)
  have hfin : Module.finrank ℤ J.1 = Module.finrank ℚ F := by
    have hle : Module.finrank ℤ J.1 ≤ Module.finrank ℤ (NumberField.RingOfIntegers F) :=
      Submodule.finrank_le (J.1.restrictScalars ℤ)
    have hge : Module.finrank ℤ (NumberField.RingOfIntegers F) ≤ Module.finrank ℤ J.1 := by
      let m : ℕ := Ideal.absNorm J.1
      have hm_pos : 0 < m := Ideal.absNorm_pos_of_nonZeroDivisors J
      have hm_mem : (m : NumberField.RingOfIntegers F) ∈ J.1 := Ideal.absNorm_mem J.1
      let f : NumberField.RingOfIntegers F →ₗ[ℤ] J.1 :=
        { toFun := fun x => ⟨(m : NumberField.RingOfIntegers F) * x, J.1.mul_mem_right x hm_mem⟩
          map_add' := fun x y => Subtype.ext (mul_add _ x y)
          map_smul' := fun c x => Subtype.ext (by simp [zsmul_eq_mul]; ring) }
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have h1 : (m : NumberField.RingOfIntegers F) * x = (m : NumberField.RingOfIntegers F) * y :=
          congrArg Subtype.val hxy
        have hm0 : (m : NumberField.RingOfIntegers F) ≠ 0 := by exact_mod_cast hm_pos.ne'
        exact mul_left_cancel₀ hm0 h1
      exact LinearMap.finrank_le_finrank_of_injective hf_inj
    have hO : Module.finrank ℤ (NumberField.RingOfIntegers F) = Module.finrank ℚ F :=
      NumberField.RingOfIntegers.rank F
    omega
  let b0 := Module.Free.chooseBasis ℤ J.1
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ J.1) = Module.finrank ℚ F := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hfin]
  exact b0.reindex (Fintype.equivFinOfCardEq hcard)

/-- Embedding matrix `A_J i j = σ_i(b_j)` for a nonzero integral ideal `J`. -/
private noncomputable def idealMatrix (J : (Ideal (NumberField.RingOfIntegers F))⁰) :
    Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ :=
  Matrix.of fun i j => realEmb F i ((idealZBasis F J j : NumberField.RingOfIntegers F) : F)

private lemma idealMatrix_det_ne_zero (J : (Ideal (NumberField.RingOfIntegers F))⁰) :
    (idealMatrix F J).det ≠ 0 := by
  let bZ := idealZBasis F J
  let v : Fin (Module.finrank ℚ F) → F := fun j => ((bZ j : NumberField.RingOfIntegers F) : F)
  have hv_lin : LinearIndependent ℚ v := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    -- Clear denominators of `g`
    let D : ℕ := ∏ j ∈ s, (g j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ => (g j).pos
    have hmul_int : ∀ j ∈ s, ∃ c : ℤ, (D : ℚ) * g j = (c : ℚ) := by
      intro j hj
      have hdvd : (g j).den ∣ D := Finset.dvd_prod_of_mem _ hj
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(g j).num * (q : ℤ), ?_⟩
      rw [hq, Nat.cast_mul, mul_comm ((g j).den : ℚ), mul_assoc, Rat.den_mul_eq_num,
        Int.cast_mul, Int.cast_natCast, mul_comm]
    choose c hc using hmul_int
    have hsumZ : ∑ j ∈ s.attach, c j.1 j.2 • bZ j.1 = 0 := by
      apply Subtype.ext
      apply NumberField.RingOfIntegers.coe_injective
      rw [ZeroMemClass.coe_zero, map_zero]
      have h0 : (D : ℚ) • (∑ j ∈ s, g j • v j) = 0 := by rw [hsum, smul_zero]
      rw [Finset.smul_sum] at h0
      rw [← h0, AddSubmonoidClass.coe_finsetSum, map_sum,
        ← Finset.sum_attach s (fun j => (D : ℚ) • (g j • v j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcoe : (((c j.1 j.2 • bZ j.1 : J.1) : NumberField.RingOfIntegers F) : F) =
          c j.1 j.2 • v j.1 := by
        simp [v]
      rw [← NumberField.RingOfIntegers.coe_eq_algebraMap, hcoe, smul_smul, hc j.1 j.2,
        Int.cast_smul_eq_zsmul ℚ]
    have hlinZ := bZ.linearIndependent
    rw [linearIndependent_iff'] at hlinZ
    have hci : c i hi = 0 := by
      have hsumZ' : ∑ j ∈ s, (if hj : j ∈ s then c j hj else 0) • bZ j = 0 := by
        rw [← Finset.sum_attach s]
        convert hsumZ using 2 with j
        simp [j.2]
      have := hlinZ s (fun j => if hj : j ∈ s then c j hj else 0) hsumZ' i hi
      simpa [hi] using this
    have hDg : (D : ℚ) * g i = 0 := by rw [hc i hi, hci, Int.cast_zero]
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    exact (mul_eq_zero.mp hDg).resolve_left hD0
  have : Nonempty (Fin (Module.finrank ℚ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  let bQ : Module.Basis (Fin (Module.finrank ℚ F)) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank hv_lin (Fintype.card_fin _)
  have htr : Matrix.transpose (idealMatrix F J) * idealMatrix F J =
      (Algebra.traceMatrix ℚ bQ).map (algebraMap ℚ ℝ) := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, idealMatrix, Matrix.of_apply,
      Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    have hbQ : ∀ idx : Fin (Module.finrank ℚ F), bQ idx = ((bZ idx : NumberField.RingOfIntegers F) : F) :=
      fun idx => coe_basisOfLinearIndependentOfCardEqFinrank hv_lin (Fintype.card_fin _) ▸ rfl
    rw [hbQ j, hbQ k]
    have hprod : ∀ i : Fin (Module.finrank ℚ F),
        realEmb F i ((bZ j : NumberField.RingOfIntegers F) : F) *
          realEmb F i ((bZ k : NumberField.RingOfIntegers F) : F) =
        realEmb F i (((bZ j : NumberField.RingOfIntegers F) : F) *
          ((bZ k : NumberField.RingOfIntegers F) : F)) := fun i => (map_mul _ _ _).symm
    exact (Finset.sum_congr rfl fun i _ => hprod i).trans (sum_realEmb_eq_trace F _)
  have hdet : ((idealMatrix F J).det) ^ 2 = (Algebra.discr ℚ bQ : ℝ) := by
    have h1 := congrArg Matrix.det htr
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at h1
    rw [h1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Algebra.discr_def]
    rfl
  have hdiscr : (Algebra.discr ℚ bQ : ℝ) ≠ 0 := by
    exact_mod_cast Algebra.discr_not_zero_of_basis ℚ bQ
  intro h0
  rw [h0, zero_pow two_ne_zero] at hdet
  exact hdiscr hdet.symm

/-- Unit log matrix `L i j = 2 * log |σ_i(ε_j)|` for the fundamental unit system `ε_j`. -/
private noncomputable def unitLogMatrix :
    Matrix (Fin (Module.finrank ℚ F)) (Fin (NumberField.Units.rank F)) ℝ :=
  Matrix.of fun i j =>
    2 * Real.log |realEmb F i ((NumberField.Units.fundSystem F j : NumberField.RingOfIntegers F) : F)|

private lemma sum_unitLogMatrix_col (j : Fin (NumberField.Units.rank F)) :
    ∑ i : Fin (Module.finrank ℚ F), unitLogMatrix F i j = 0 := by
  let u := NumberField.Units.fundSystem F j
  have hpos : ∀ i : Fin (Module.finrank ℚ F), |realEmb F i (u : F)| ≠ 0 := fun i =>
    abs_ne_zero.mpr (realEmb_ne_zero F i (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero))
  have hlog_prod : ∑ i : Fin (Module.finrank ℚ F), Real.log |realEmb F i (u : F)| = 0 := by
    rw [← Real.log_prod (fun i _ => hpos i), prod_abs_realEmb_unit F u, Real.log_one]
  simp only [unitLogMatrix, Matrix.of_apply, ← Finset.mul_sum]
  rw [hlog_prod, mul_zero]

/-- The linear map `T : ℝ × (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ)` sending
`(w, y) ↦ (w / n + ∑_j L_{ij} y_j)_i`. -/
private noncomputable def logCoordMap :
    (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) →ₗ[ℝ] (Fin (Module.finrank ℚ F) → ℝ) where
  toFun p i := p.1 / (Module.finrank ℚ F : ℝ) +
    ∑ j : Fin (NumberField.Units.rank F), unitLogMatrix F i j * p.2 j
  map_add' p q := by
    ext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    have h : ∑ j, unitLogMatrix F i j * (p.2 j + q.2 j) =
        (∑ j, unitLogMatrix F i j * p.2 j) + ∑ j, unitLogMatrix F i j * q.2 j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
    rw [add_div, h]; ring
  map_smul' c p := by
    ext i; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
    have h : ∑ j, unitLogMatrix F i j * (c * p.2 j) =
        c * ∑ j, unitLogMatrix F i j * p.2 j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [mul_div_assoc, h]; ring

private lemma sum_logCoordMap (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ)) :
    ∑ i : Fin (Module.finrank ℚ F), logCoordMap F p i = p.1 := by
  simp only [logCoordMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [mul_div_cancel₀ _ hn]
  have h2 : ∑ i : Fin (Module.finrank ℚ F),
      ∑ j : Fin (NumberField.Units.rank F), unitLogMatrix F i j * p.2 j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, sum_unitLogMatrix_col F j, zero_mul]
  rw [h2, add_zero]

private lemma logCoordMap_injective : Function.Injective (logCoordMap F) := by
  rw [injective_iff_map_eq_zero]
  intro ⟨w, y⟩ h0
  have hw : w = 0 := by
    have hsum := sum_logCoordMap F (w, y)
    rw [h0] at hsum
    simpa using hsum.symm
  subst hw
  have hy_eq : ∀ i : Fin (Module.finrank ℚ F),
      ∑ j : Fin (NumberField.Units.rank F), unitLogMatrix F i j * y j = 0 := by
    intro i
    have hi := congr_fun h0 i
    simpa [logCoordMap] using hi
  -- Compare with `basisUnitLattice` in `logSpace F`
  classical
  let B := Module.Basis.ofZLatticeBasis ℝ (NumberField.Units.unitLattice F)
    (NumberField.Units.basisUnitLattice F)
  have hB_sum : ∑ j : Fin (NumberField.Units.rank F), y j • B j = 0 := by
    ext ⟨v, hv⟩
    rw [Finset.sum_apply, Pi.zero_apply]
    let i := placeEquiv F v
    have hv_eq : (placeEquiv F).symm i = v := (placeEquiv F).symm_apply_apply v
    have hcomp : ∀ j : Fin (NumberField.Units.rank F),
        (y j • B j) ⟨v, hv⟩ = (1 / 2 : ℝ) * (unitLogMatrix F i j * y j) := by
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, B, Module.Basis.ofZLatticeBasis_apply]
      have hlog : ((NumberField.Units.basisUnitLattice F j :
          NumberField.Units.unitLattice F) :
          NumberField.Units.dirichletUnitTheorem.logSpace F) ⟨v, hv⟩ =
          Real.log |realEmb F i ((NumberField.Units.fundSystem F j :
            NumberField.RingOfIntegers F) : F)| := by
        rw [← NumberField.Units.logEmbedding_fundSystem F j]
        rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
        rw [NumberField.IsTotallyReal.mult_eq v, Nat.cast_one, one_mul,
          abs_realEmb_eq_place F i, hv_eq]
      rw [hlog]
      simp only [unitLogMatrix, Matrix.of_apply]
      ring
    simp_rw [hcomp, ← Finset.mul_sum, hy_eq i, mul_zero]
  have hy : y = 0 := by
    have hlin := B.linearIndependent
    rw [Fintype.linearIndependent_iff] at hlin
    exact funext fun j => hlin y hB_sum j
  exact Prod.ext rfl hy

/-- Linear isomorphism `ℝ × (Fin r → ℝ) ≃L[ℝ] (Fin n → ℝ)`. -/
private noncomputable def logCoordEquiv :
    (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) ≃L[ℝ] (Fin (Module.finrank ℚ F) → ℝ) := by
  have hdim : Module.finrank ℝ (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) =
      Module.finrank ℝ (Fin (Module.finrank ℚ F) → ℝ) := by
    have hr := rank_add_one_eq_finrank F
    simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin]
    omega
  let eLin : (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) ≃ₗ[ℝ] (Fin (Module.finrank ℚ F) → ℝ) :=
    (LinearEquiv.ofInjective (logCoordMap F) (logCoordMap_injective F)).trans
      ((LinearEquiv.ofEq _ ⊤ (Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj (logCoordMap_injective F)).trans hdim))).trans
      Submodule.topEquiv)
  exact eLin.toContinuousLinearEquiv

private lemma logCoordEquiv_apply (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ)) :
    logCoordEquiv F p = logCoordMap F p := by
  simp [logCoordEquiv]

end GammaAndTotallyReal

/- ============================================================================
Section 3: Haar Change of Variables, Gamma Factorization & Orbit Unfolding
============================================================================ -/

section HeckeUnfolding

/-- The 1D exponential-Gamma integral `∫ z : ℝ, exp(-π c e^z) * exp((s / 2) * z) dz = Γ_ℝ(s) c^(-s/2)`. -/
private lemma integral_exp_neg_pi_mul_exp {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    ∫ z : ℝ, (Real.exp (-(Real.pi * c * Real.exp z)) : ℂ) *
        Complex.exp ((s / 2) * (z : ℂ)) =
      Complex.Gammaℝ s * (c : ℂ) ^ (-s / 2) := by
  have hs2 : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]; linarith
  have hpc : 0 < Real.pi * c := mul_pos Real.pi_pos hc
  have hgam := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s / 2) (r := Real.pi * c) hs2 hpc
  -- Substitute `t = Real.exp z` (`ℝ → Set.Ioi 0`)
  have himg : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := Real.exp) (f' := Real.exp) (s := Set.univ) MeasurableSet.univ
    (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun t : ℝ => (t : ℂ) ^ (s / 2 - 1) * Complex.exp (-((Real.pi * c : ℝ) * (t : ℂ))))
  rw [himg, MeasureTheory.setIntegral_univ] at hch
  have hsub : ∀ z : ℝ,
      |Real.exp z| • ((Real.exp z : ℂ) ^ (s / 2 - 1) *
        Complex.exp (-((Real.pi * c : ℝ) * (Real.exp z : ℂ)))) =
      (Real.exp (-(Real.pi * c * Real.exp z)) : ℂ) * Complex.exp ((s / 2) * (z : ℂ)) := by
    intro z
    rw [abs_of_pos (Real.exp_pos z), Complex.real_smul]
    have hpow : (Real.exp z : ℂ) ^ (s / 2 - 1) = Complex.exp ((s / 2 - 1) * (z : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos z).ne'),
        ← Complex.ofReal_log (Real.exp_pos z).le, Real.log_exp, mul_comm]
    rw [hpow, Complex.ofReal_exp, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add,
      mul_comm (Complex.exp _)]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; ring
  have hch' : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) *
        Complex.exp (-((Real.pi * c : ℝ) * (t : ℂ))) =
      ∫ z : ℝ, (Real.exp (-(Real.pi * c * Real.exp z)) : ℂ) *
        Complex.exp ((s / 2) * (z : ℂ)) := by
    rw [hch]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsub)
  rw [← hch', hgam, Complex.Gammaℝ_def]
  have hcp : (1 / ((Real.pi * c : ℝ) : ℂ)) ^ (s / 2) =
      (Real.pi : ℂ) ^ (-s / 2) * (c : ℂ) ^ (-s / 2) := by
    rw [one_div, ← Complex.ofReal_inv,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hpc.ne')),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
      ← Complex.exp_add, ← Complex.ofReal_log (inv_nonneg.mpr hpc.le),
      ← Complex.ofReal_log Real.pi_pos.le, ← Complex.ofReal_log hc.le,
      Real.log_inv, Real.log_mul Real.pi_ne_zero hc.ne']
    congr 1; push_cast; ring
  rw [hcp]; ring

private lemma integrable_exp_neg_pi_mul_exp {c : ℝ} (hc : 0 < c) {σ : ℝ} (hσ : 0 < σ) :
    Integrable fun z : ℝ => Real.exp (-(Real.pi * c * Real.exp z) + (σ / 2) * z) := by
  have hpc : 0 < Real.pi * c := mul_pos Real.pi_pos hc
  have hgam_int : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (σ / 2 - 1))
      (Set.Ioi (0 : ℝ)) volume := Real.GammaIntegral_convergent (s := σ / 2) (by linarith)
  let f : ℝ → ℝ := fun z => Real.pi * c * Real.exp z
  have hf_img : f '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, f]
    constructor
    · rintro ⟨z, rfl⟩; exact mul_pos hpc (Real.exp_pos z)
    · intro ht
      refine ⟨Real.log (t / (Real.pi * c)), ?_⟩
      rw [Real.exp_log (div_pos ht hpc), mul_div_cancel₀ _ hpc.ne']
  have hf_deriv : ∀ z ∈ (Set.univ : Set ℝ), HasDerivWithinAt f (f z) Set.univ z := fun z _ => by
    exact ((Real.hasDerivAt_exp z).const_mul (Real.pi * c)).hasDerivWithinAt
  have hf_inj : Set.InjOn f Set.univ := fun z₁ _ z₂ _ h =>
    Real.exp_injective (mul_left_cancel₀ hpc.ne' h)
  rw [← hf_img] at hgam_int
  have hint := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ hf_deriv hf_inj (g := fun t => Real.exp (-t) * t ^ (σ / 2 - 1))).mp hgam_int
  rw [MeasureTheory.integrableOn_univ] at hint
  have hsc := hint.const_mul ((Real.pi * c) ^ (-(σ / 2)))
  refine hsc.congr (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hf_pos : 0 < f z := mul_pos hpc (Real.exp_pos z)
  rw [abs_of_pos hf_pos, smul_eq_mul]
  have h1 : f z * (Real.exp (-f z) * (f z) ^ (σ / 2 - 1)) =
      Real.exp (-f z) * (f z) ^ (σ / 2) := by
    rw [mul_left_comm, ← Real.rpow_one_add' hf_pos.le (by linarith)]
    congr 2; ring
  rw [h1, mul_left_comm]
  have h2 : (Real.pi * c) ^ (-(σ / 2)) * (f z) ^ (σ / 2) = Real.exp ((σ / 2) * z) := by
    simp only [f]
    rw [Real.mul_rpow hpc.le (Real.exp_pos z).le, ← mul_assoc, ← Real.rpow_add hpc,
      neg_add_cancel, Real.rpow_zero, one_mul, ← Real.exp_mul, mul_comm]
  rw [h2, ← Real.exp_add]

private lemma lintegral_exp_neg_pi_mul_exp {c : ℝ} (hc : 0 < c) {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-(Real.pi * c * Real.exp z) + (σ / 2) * z)) =
      ENNReal.ofReal ((Complex.Gammaℝ (σ : ℂ)).re * c ^ (-(σ / 2))) := by
  have hint := integrable_exp_neg_pi_mul_exp hc hσ
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
  congr 1
  have hC := congrArg Complex.re (integral_exp_neg_pi_mul_exp hc (s := (σ : ℂ)) (by simpa using hσ))
  have hL : (∫ z : ℝ, (Real.exp (-(Real.pi * c * Real.exp z)) : ℂ) *
      Complex.exp (((σ : ℂ) / 2) * (z : ℂ))).re =
      ∫ z : ℝ, Real.exp (-(Real.pi * c * Real.exp z) + (σ / 2) * z) := by
    have hfun : ∀ z : ℝ, (Real.exp (-(Real.pi * c * Real.exp z)) : ℂ) *
        Complex.exp (((σ : ℂ) / 2) * (z : ℂ)) =
        Complex.ofRealCLM (Real.exp (-(Real.pi * c * Real.exp z) + (σ / 2) * z)) := by
      intro z
      rw [Complex.ofRealCLM_apply, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2; push_cast; ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hfun),
      Complex.ofRealCLM.integral_comp_comm hint]
    rfl
  have hR : (Complex.Gammaℝ (σ : ℂ) * (c : ℂ) ^ (-(σ : ℂ) / 2)).re =
      (Complex.Gammaℝ (σ : ℂ)).re * c ^ (-(σ / 2)) := by
    have hcp : (c : ℂ) ^ (-(σ : ℂ) / 2) = ((c ^ (-(σ / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hc.le]; congr 1; push_cast; ring
    rw [hcp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hL, hR] at hC
  exact hC

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The fundamental unit cube `[0, 1)^r` in `Fin (Units.rank F) → ℝ`. -/
private def unitBox : Set (Fin (NumberField.Units.rank F) → ℝ) :=
  Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1

omit [NumberField.IsTotallyReal F] in
private lemma measurableSet_unitBox : MeasurableSet (unitBox F) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

omit [NumberField.IsTotallyReal F] in
private lemma volume_unitBox : volume (unitBox F) = 1 := by
  change Measure.pi (fun _ => (volume : Measure ℝ)) (Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Ico]

omit [NumberField.IsTotallyReal F] in
private lemma unitBox_iUnion_translates :
    ⋃ k : Fin (NumberField.Units.rank F) → ℤ,
      ((fun y : Fin (NumberField.Units.rank F) → ℝ => y + fun j => (k j : ℝ)) '' unitBox F) =
    Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  refine ⟨fun j => ⌊y j⌋, fun j => y j - (⌊y j⌋ : ℝ), ?_, ?_⟩
  · intro j _
    exact ⟨sub_nonneg.mpr (Int.floor_le (y j)),
      by linarith [Int.lt_floor_add_one (y j)]⟩
  · ext j; simp

omit [NumberField.IsTotallyReal F] in
private lemma unitBox_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint fun k : Fin (NumberField.Units.rank F) → ℤ =>
      (fun y : Fin (NumberField.Units.rank F) → ℝ => y + fun j => (k j : ℝ)) '' unitBox F) := by
  intro k₁ k₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
  apply hne; ext j
  have hj := congr_fun hEq j
  have h1 := hy₁ j (Set.mem_univ j)
  have h2 := hy₂ j (Set.mem_univ j)
  have hfl1 : ⌊y₁ j + (k₁ j : ℝ)⌋ = k₁ j := by
    rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr h1, zero_add]
  have hfl2 : ⌊y₂ j + (k₂ j : ℝ)⌋ = k₂ j := by
    rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr h2, zero_add]
  have hfl : ⌊y₁ j + (k₁ j : ℝ)⌋ = ⌊y₂ j + (k₂ j : ℝ)⌋ := by
    have : y₁ j + (k₁ j : ℝ) = y₂ j + (k₂ j : ℝ) := by simpa using hj.symm
    rw [this]
  linarith

omit [NumberField.IsTotallyReal F] in
private lemma lintegral_eq_tsum_unitBox (f : (Fin (NumberField.Units.rank F) → ℝ) → ENNReal)
    (_hf : Measurable f) :
    ∫⁻ y : Fin (NumberField.Units.rank F) → ℝ, f y =
      ∑' k : Fin (NumberField.Units.rank F) → ℤ,
        ∫⁻ y in unitBox F, f (y + fun j => (k j : ℝ)) := by
  rw [← MeasureTheory.setLIntegral_univ, ← unitBox_iUnion_translates F]
  rw [MeasureTheory.lintegral_iUnion]
  · refine tsum_congr fun k => ?_
    let tr : (Fin (NumberField.Units.rank F) → ℝ) → (Fin (NumberField.Units.rank F) → ℝ) :=
      fun y => y + fun j => (k j : ℝ)
    have hmp : MeasurePreserving tr volume volume :=
      MeasureTheory.measurePreserving_add_right volume (fun j => (k j : ℝ))
    have hemb : MeasurableEmbedding tr :=
      (Homeomorph.addRight (fun j => (k j : ℝ))).measurableEmbedding
    have hpre : tr ⁻¹' (tr '' unitBox F) = unitBox F :=
      Set.preimage_image_eq _ (add_left_injective _)
    rw [← hmp.setLIntegral_comp_preimage_emb hemb f (tr '' unitBox F), hpre]
  · intro k
    exact (Homeomorph.addRight (fun j => (k j : ℝ))).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_unitBox F)
  · exact unitBox_pairwise_disjoint F

/-- Measure-preserving linear equivalence `(Fin n → ℝ) ≃L[ℝ] ℝ × (Fin r → ℝ)`. -/
private noncomputable def coordSplitEquiv :
    (Fin (Module.finrank ℚ F) → ℝ) ≃L[ℝ] (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) := by
  let eFin : Fin (NumberField.Units.rank F + 1) ≃ Fin (Module.finrank ℚ F) :=
    finCongr (rank_add_one_eq_finrank F)
  let e1 : (Fin (Module.finrank ℚ F) → ℝ) ≃L[ℝ] (Fin (NumberField.Units.rank F + 1) → ℝ) :=
    { toFun := fun v i => v (eFin i)
      invFun := fun v i => v (eFin.symm i)
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun i => continuous_apply (eFin i)
      continuous_invFun := continuous_pi fun i => continuous_apply (eFin.symm i) }
  let e2 : (Fin (NumberField.Units.rank F + 1) → ℝ) ≃L[ℝ]
      (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) :=
    { toFun := fun v => (v 0, fun j => v j.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun v => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := fun p => by ext <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        rw [continuous_pi_iff]
        intro i; refine Fin.cases ?_ (fun j => ?_) i
        · exact continuous_fst
        · exact (continuous_apply j).comp continuous_snd }
  exact e1.trans e2

private lemma volume_preserving_coordSplitEquiv :
    MeasurePreserving (coordSplitEquiv F) volume volume := by
  let eFin : Fin (NumberField.Units.rank F + 1) ≃ Fin (Module.finrank ℚ F) :=
    finCongr (rank_add_one_eq_finrank F)
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Module.finrank ℚ F) => ℝ) eFin)
      volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) eFin
  have h1' : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Module.finrank ℚ F) => ℝ) eFin).symm
      volume volume := h1.symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (NumberField.Units.rank F + 1) => ℝ) 0)
      volume volume :=
    MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (NumberField.Units.rank F + 1) => (volume : Measure ℝ)) 0
  have hcomp := h2.comp h1'
  have heq : ⇑((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eFin).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)) = ⇑(coordSplitEquiv F) := by
    ext v <;> rfl
  exact heq ▸ hcomp

/-- Positive Jacobian determinant `|det (logCoordEquiv ∘ coordSplitEquiv)| > 0`. -/
private noncomputable def logCoordDet : ℝ :=
  |((coordSplitEquiv F).trans (logCoordEquiv F)).toLinearMap.det|

private lemma logCoordDet_pos : 0 < logCoordDet F := by
  rw [logCoordDet, abs_pos]
  let L := ((coordSplitEquiv F).trans (logCoordEquiv F)).toLinearEquiv
  have h1 : L.toLinearMap.det * L.symm.toLinearMap.det = 1 := by
    rw [← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.det_id]
  intro h0
  rw [show ((coordSplitEquiv F).trans (logCoordEquiv F)).toLinearMap = L.toLinearMap from rfl,
    h0, zero_mul] at h1
  norm_num at h1

private lemma lintegral_comp_logCoordEquiv (f : (Fin (Module.finrank ℚ F) → ℝ) → ENNReal) :
    ∫⁻ p : ℝ × (Fin (NumberField.Units.rank F) → ℝ), f (logCoordEquiv F p) =
      (ENNReal.ofReal (logCoordDet F))⁻¹ * ∫⁻ z : Fin (Module.finrank ℚ F) → ℝ, f z := by
  let L := (coordSplitEquiv F).trans (logCoordEquiv F)
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    volume MeasurableSet.univ (f := L) (f' := fun _ => L.toContinuousLinearMap)
    (fun x _ => L.hasFDerivAt.hasFDerivWithinAt) L.injective.injOn f
  have himg : L '' Set.univ = Set.univ := by rw [Set.image_univ]; exact L.surjective.range_eq
  rw [himg, MeasureTheory.setLIntegral_univ, MeasureTheory.setLIntegral_univ] at hjac
  have hdet_eq : |(L : (Fin (Module.finrank ℚ F) → ℝ) →L[ℝ] (Fin (Module.finrank ℚ F) → ℝ)).det| =
      logCoordDet F := rfl
  rw [hdet_eq, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hjac
  have hmp := (volume_preserving_coordSplitEquiv F).lintegral_comp_emb
    (coordSplitEquiv F).toHomeomorph.measurableEmbedding (fun p => f (logCoordEquiv F p))
  change ∫⁻ x, f (L x) = ∫⁻ p, f (logCoordEquiv F p) at hmp
  rw [hmp] at hjac
  have hne0 : ENNReal.ofReal (logCoordDet F) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (logCoordDet_pos F)).ne'
  rw [hjac, ← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]

private lemma integral_comp_logCoordEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin (Module.finrank ℚ F) → ℝ) → E) :
    ∫ p : ℝ × (Fin (NumberField.Units.rank F) → ℝ), f (logCoordEquiv F p) =
      (logCoordDet F)⁻¹ • ∫ z : Fin (Module.finrank ℚ F) → ℝ, f z := by
  let L := (coordSplitEquiv F).trans (logCoordEquiv F)
  have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    volume MeasurableSet.univ (f := L) (f' := fun _ => L.toContinuousLinearMap)
    (fun x _ => L.hasFDerivAt.hasFDerivWithinAt) L.injective.injOn f
  have himg : L '' Set.univ = Set.univ := by rw [Set.image_univ]; exact L.surjective.range_eq
  rw [himg, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ] at hjac
  have hdet_eq : |(L : (Fin (Module.finrank ℚ F) → ℝ) →L[ℝ] (Fin (Module.finrank ℚ F) → ℝ)).det| =
      logCoordDet F := rfl
  rw [hdet_eq, MeasureTheory.integral_smul] at hjac
  have hmp := (volume_preserving_coordSplitEquiv F).integral_comp
    (coordSplitEquiv F).toHomeomorph.measurableEmbedding (fun p => f (logCoordEquiv F p))
  change ∫ x, f (L x) = ∫ p, f (logCoordEquiv F p) at hmp
  rw [hmp] at hjac
  rw [hjac, smul_smul, inv_mul_cancel₀ (logCoordDet_pos F).ne', one_smul]

/-- Single-orbit `lintegral` evaluation for any nonzero `α : 𝓞 F` and `0 < σ`. -/
private lemma lintegral_orbit_eval {α : NumberField.RingOfIntegers F} (hα : α ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ p : ℝ × (Fin (NumberField.Units.rank F) → ℝ),
      ENNReal.ofReal (Real.exp (-(Real.pi * ∑ i : Fin (Module.finrank ℚ F),
          Real.exp (logCoordEquiv F p i) * (realEmb F i (α : F)) ^ 2) + (σ / 2) * p.1)) =
    ENNReal.ofReal ((logCoordDet F)⁻¹ *
      (Complex.Gammaℝ (σ : ℂ)).re ^ Module.finrank ℚ F *
      ((Algebra.norm ℤ α).natAbs : ℝ) ^ (-σ)) := by
  have hαF : (α : F) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hα
  have hc_pos : ∀ i : Fin (Module.finrank ℚ F), 0 < (realEmb F i (α : F)) ^ 2 :=
    fun i => sq_pos_of_ne_zero (realEmb_ne_zero F i hαF)
  have hrew : ∀ p : ℝ × (Fin (NumberField.Units.rank F) → ℝ),
      ENNReal.ofReal (Real.exp (-(Real.pi * ∑ i : Fin (Module.finrank ℚ F),
          Real.exp (logCoordEquiv F p i) * (realEmb F i (α : F)) ^ 2) + (σ / 2) * p.1)) =
      ∏ i : Fin (Module.finrank ℚ F),
        ENNReal.ofReal (Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 *
          Real.exp (logCoordEquiv F p i)) + (σ / 2) * logCoordEquiv F p i)) := by
    intro p
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum]
    congr 2
    have hsum_p : ∑ i : Fin (Module.finrank ℚ F), logCoordEquiv F p i = p.1 := by
      rw [logCoordEquiv_apply]; exact sum_logCoordMap F p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_p, Finset.sum_neg_distrib,
      Finset.mul_sum]
    congr 2; refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hrew]
  rw [lintegral_comp_logCoordEquiv F (fun z => ∏ i, ENNReal.ofReal (Real.exp
    (-(Real.pi * (realEmb F i (α : F)) ^ 2 * Real.exp (z i)) + (σ / 2) * z i)))]
  have hprod_int :
      ∫⁻ z : Fin (Module.finrank ℚ F) → ℝ,
        ∏ i : Fin (Module.finrank ℚ F),
          ENNReal.ofReal (Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 *
            Real.exp (z i)) + (σ / 2) * z i)) =
      ∏ i : Fin (Module.finrank ℚ F),
        ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 *
          Real.exp z) + (σ / 2) * z)) := by
    have hint_i : ∀ i : Fin (Module.finrank ℚ F),
        Integrable fun z : ℝ => Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 *
          Real.exp z) + (σ / 2) * z) :=
      fun i => integrable_exp_neg_pi_mul_exp (hc_pos i) hσ
    have hint_prod : Integrable fun z : Fin (Module.finrank ℚ F) → ℝ =>
        ∏ i : Fin (Module.finrank ℚ F),
          Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 * Real.exp (z i)) + (σ / 2) * z i) :=
      Integrable.fintype_prod hint_i
    have hL : (∫⁻ z : Fin (Module.finrank ℚ F) → ℝ,
        ∏ i : Fin (Module.finrank ℚ F),
          ENNReal.ofReal (Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 *
            Real.exp (z i)) + (σ / 2) * z i))) =
        ENNReal.ofReal (∫ z : Fin (Module.finrank ℚ F) → ℝ,
          ∏ i : Fin (Module.finrank ℚ F),
            Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 *
              Real.exp (z i)) + (σ / 2) * z i)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_prod
        (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)]
      refine MeasureTheory.lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    have hR : (∏ i : Fin (Module.finrank ℚ F),
        ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 *
          Real.exp z) + (σ / 2) * z))) =
        ENNReal.ofReal (∏ i : Fin (Module.finrank ℚ F),
          ∫ z : ℝ, Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 *
            Real.exp z) + (σ / 2) * z)) := by
      rw [ENNReal.ofReal_prod_of_nonneg
        (fun i _ => MeasureTheory.integral_nonneg fun _ => Real.exp_nonneg _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint_i i)
        (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)).symm
    rw [hL, hR]
    congr 1
    exact MeasureTheory.integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
      (fun i z => Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 * Real.exp z) + (σ / 2) * z))
  rw [hprod_int]
  simp_rw [fun i => lintegral_exp_neg_pi_mul_exp (hc_pos i) hσ]
  have hgam_nn : 0 ≤ (Complex.Gammaℝ (σ : ℂ)).re := by
    have hC := integral_exp_neg_pi_mul_exp one_pos (s := (σ : ℂ)) (by simpa using hσ)
    have hint1 := integrable_exp_neg_pi_mul_exp one_pos hσ
    have h1 : (Complex.Gammaℝ (σ : ℂ)).re =
        ∫ z : ℝ, Real.exp (-(Real.pi * 1 * Real.exp z) + (σ / 2) * z) := by
      have hre := congrArg Complex.re hC
      simp only [Complex.ofReal_one, Complex.one_cpow, mul_one] at hre
      rw [← hre]
      have hfun : ∀ z : ℝ, (Real.exp (-(Real.pi * Real.exp z)) : ℂ) *
          Complex.exp (((σ : ℂ) / 2) * (z : ℂ)) =
          Complex.ofRealCLM (Real.exp (-(Real.pi * 1 * Real.exp z) + (σ / 2) * z)) := by
        intro z
        rw [Complex.ofRealCLM_apply, Real.exp_add, Complex.ofReal_mul]
        congr 1
        · rw [mul_one]
        · rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hfun),
        Complex.ofRealCLM.integral_comp_comm hint1]
      rfl
    rw [h1]
    exact MeasureTheory.integral_nonneg fun _ => Real.exp_nonneg _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg hgam_nn (Real.rpow_nonneg (hc_pos i).le _)),
    ← ENNReal.ofReal_inv_of_pos (logCoordDet_pos F),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (logCoordDet_pos F).le)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  congr 1
  have hprod_c : ∏ i : Fin (Module.finrank ℚ F), ((realEmb F i (α : F)) ^ 2) ^ (-(σ / 2)) =
      ((Algebra.norm ℤ α).natAbs : ℝ) ^ (-σ) := by
    have h1 : ∀ i : Fin (Module.finrank ℚ F),
        ((realEmb F i (α : F)) ^ 2) ^ (-(σ / 2)) = |realEmb F i (α : F)| ^ (-σ) := by
      intro i
      rw [← sq_abs, ← Real.rpow_natCast |realEmb F i (α : F)| 2,
        ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    calc ∏ i : Fin (Module.finrank ℚ F), ((realEmb F i (α : F)) ^ 2) ^ (-(σ / 2))
        = ∏ i : Fin (Module.finrank ℚ F), |realEmb F i (α : F)| ^ (-σ) :=
            Finset.prod_congr rfl fun i _ => h1 i
      _ = (∏ i : Fin (Module.finrank ℚ F), |realEmb F i (α : F)|) ^ (-σ) :=
            (Real.finsetProd_rpow _ _ (fun i _ => abs_nonneg _) (-σ))
      _ = ((Algebra.norm ℤ α).natAbs : ℝ) ^ (-σ) := by rw [prod_abs_realEmb_int F α]
  rw [hprod_c]

/-- Single-orbit complex Bochner integral evaluation for any nonzero `α : 𝓞 F` and `0 < s.re`. -/
private lemma integral_orbit_eval {α : NumberField.RingOfIntegers F} (hα : α ≠ 0)
    {s : ℂ} (hs : 0 < s.re) :
    ∫ p : ℝ × (Fin (NumberField.Units.rank F) → ℝ),
      (Real.exp (-(Real.pi * ∑ i : Fin (Module.finrank ℚ F),
          Real.exp (logCoordEquiv F p i) * (realEmb F i (α : F)) ^ 2)) : ℂ) *
        Complex.exp ((s / 2) * (p.1 : ℂ)) =
    ((logCoordDet F)⁻¹ : ℝ) •
      (Complex.Gammaℝ s ^ Module.finrank ℚ F *
        (((Algebra.norm ℤ α).natAbs : ℕ) : ℂ) ^ (-s)) := by
  have hαF : (α : F) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hα
  have hc_pos : ∀ i : Fin (Module.finrank ℚ F), 0 < (realEmb F i (α : F)) ^ 2 :=
    fun i => sq_pos_of_ne_zero (realEmb_ne_zero F i hαF)
  have hrew : ∀ p : ℝ × (Fin (NumberField.Units.rank F) → ℝ),
      (Real.exp (-(Real.pi * ∑ i : Fin (Module.finrank ℚ F),
          Real.exp (logCoordEquiv F p i) * (realEmb F i (α : F)) ^ 2)) : ℂ) *
        Complex.exp ((s / 2) * (p.1 : ℂ)) =
      ∏ i : Fin (Module.finrank ℚ F),
        (Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 *
          Real.exp (logCoordEquiv F p i))) : ℂ) *
          Complex.exp ((s / 2) * (logCoordEquiv F p i : ℂ)) := by
    intro p
    rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, ← Complex.exp_sum]
    congr 2
    · congr 1; rw [Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    · have hsum_p : ∑ i : Fin (Module.finrank ℚ F), logCoordEquiv F p i = p.1 := by
        rw [logCoordEquiv_apply]; exact sum_logCoordMap F p
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum_p]
  simp_rw [hrew]
  rw [integral_comp_logCoordEquiv F (fun z => ∏ i,
    (Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 * Real.exp (z i))) : ℂ) *
      Complex.exp ((s / 2) * (z i : ℂ)))]
  congr 1
  have hpi : ∫ z : Fin (Module.finrank ℚ F) → ℝ,
      ∏ i : Fin (Module.finrank ℚ F),
        (Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 * Real.exp (z i))) : ℂ) *
          Complex.exp ((s / 2) * (z i : ℂ)) =
      ∏ i : Fin (Module.finrank ℚ F),
        ∫ z : ℝ, (Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 * Real.exp z)) : ℂ) *
          Complex.exp ((s / 2) * (z : ℂ)) := by
    exact MeasureTheory.integral_fintype_prod_volume_eq_prod (𝕜 := ℂ)
      (fun i z => (Real.exp (-(Real.pi * (realEmb F i (α : F)) ^ 2 * Real.exp z)) : ℂ) *
        Complex.exp ((s / 2) * (z : ℂ)))
  rw [hpi]
  simp_rw [fun i => integral_exp_neg_pi_mul_exp (hc_pos i) hs]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hprod_c : ∏ i : Fin (Module.finrank ℚ F), (((realEmb F i (α : F)) ^ 2 : ℝ) : ℂ) ^ (-s / 2) =
      (((Algebra.norm ℤ α).natAbs : ℕ) : ℂ) ^ (-s) := by
    have h1 : ∀ i : Fin (Module.finrank ℚ F),
        (((realEmb F i (α : F)) ^ 2 : ℝ) : ℂ) ^ (-s / 2) =
          ((|realEmb F i (α : F)| : ℝ) : ℂ) ^ (-s) := by
      intro i
      have hpos : 0 < |realEmb F i (α : F)| := abs_pos.mpr (realEmb_ne_zero F i hαF)
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hc_pos i).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
        ← Complex.ofReal_log (hc_pos i).le, ← Complex.ofReal_log hpos.le,
        ← sq_abs (realEmb F i (α : F)), Real.log_pow]
      congr 1; push_cast; ring
    simp_rw [h1]
    have hlog_sum : ∀ i : Fin (Module.finrank ℚ F),
        ((|realEmb F i (α : F)| : ℝ) : ℂ) ^ (-s) =
          Complex.exp ((Real.log |realEmb F i (α : F)| : ℂ) * (-s)) := fun i => by
      have hpos : 0 < |realEmb F i (α : F)| := abs_pos.mpr (realEmb_ne_zero F i hαF)
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
        ← Complex.ofReal_log hpos.le]
    simp_rw [hlog_sum, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    have hnorm_pos : 0 < ((Algebra.norm ℤ α).natAbs : ℝ) := by
      rw [← prod_abs_realEmb_int F α]
      exact Finset.prod_pos fun i _ => abs_pos.mpr (realEmb_ne_zero F i hαF)
    rw [← Real.log_prod (fun i _ => abs_ne_zero.mpr (realEmb_ne_zero F i hαF)),
      prod_abs_realEmb_int F α,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hnorm_pos.ne'),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hnorm_pos.le]
  exact hprod_c

/- ============================================================================
Section 4: Theta Decay, Entire Mellin Integrals & Poisson Split
============================================================================ -/

/-- Individual term of the lattice theta series at `(w, y)` with sign `sgn ∈ {1, -1}`. -/
private noncomputable def thetaTerm (B : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ)
    (sgn : ℝ) (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ))
    (m : Fin (Module.finrank ℚ F) → ℤ) : ℝ :=
  Real.exp (-(Real.pi * ∑ i : Fin (Module.finrank ℚ F),
    Real.exp (p.1 / (Module.finrank ℚ F : ℝ) +
      sgn * ∑ j : Fin (NumberField.Units.rank F), unitLogMatrix F i j * p.2 j) *
      (B.mulVec (fun j => (m j : ℝ)) i) ^ 2))

/-- Zero-removed lattice theta series `Θ_B(w, y) - 1`. -/
private noncomputable def thetaZero (B : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ)
    (sgn : ℝ) (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ)) : ℝ :=
  ∑' m : {m : Fin (Module.finrank ℚ F) → ℤ // m ≠ 0}, thetaTerm F B sgn p m.1

private lemma thetaTerm_nonneg (B : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ)
    (sgn : ℝ) (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ))
    (m : Fin (Module.finrank ℚ F) → ℤ) : 0 ≤ thetaTerm F B sgn p m :=
  Real.exp_nonneg _

private lemma thetaZero_nonneg (B : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ)
    (sgn : ℝ) (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ)) : 0 ≤ thetaZero F B sgn p :=
  tsum_nonneg fun _ => thetaTerm_nonneg F B sgn p _

private lemma thetaTerm_zero (B : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ)
    (sgn : ℝ) (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ)) :
    thetaTerm F B sgn p 0 = 1 := by
  unfold thetaTerm
  have h0 : (fun j : Fin (Module.finrank ℚ F) => ((0 : Fin (Module.finrank ℚ F) → ℤ) j : ℝ)) = 0 := by
    ext j; simp
  rw [h0, Matrix.mulVec_zero]
  simp

private lemma measurable_thetaTerm (B : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ)
    (sgn : ℝ) (m : Fin (Module.finrank ℚ F) → ℤ) :
    Measurable (fun p => thetaTerm F B sgn p m) := by
  unfold thetaTerm
  fun_prop

private lemma measurable_thetaZero (B : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ)
    (sgn : ℝ) : Measurable (thetaZero F B sgn) := by
  unfold thetaZero
  exact Measurable.tsum fun m => measurable_thetaTerm F B sgn m.1

private lemma symmPosDef_transpose_mul_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) : IsSymmPosDef (Matrix.transpose B * B) := by
  have hBu : IsUnit B.det := hB.isUnit
  have hBinj : Function.Injective B.mulVec := by
    intro x y hxy
    have := congrArg B⁻¹.mulVec hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hBu] using this
  refine ⟨?_, ?_⟩
  · simp [Matrix.IsSymm, Matrix.transpose_mul]
  · intro x hx
    have hq : dotProduct x ((Matrix.transpose B * B).mulVec x) =
        ∑ i : Fin n, (B.mulVec x i) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    rw [hq]
    have hBx : B.mulVec x ≠ 0 := fun h0 => hx (hBinj (by simpa [Matrix.mulVec_zero] using h0))
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, B.mulVec x i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hBx (funext hall)
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

private lemma summable_thetaTerm (B : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ)
    (hB : B.det ≠ 0) (sgn : ℝ) (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ)) :
    Summable (fun m : Fin (Module.finrank ℚ F) → ℤ => thetaTerm F B sgn p m) := by
  let t : Fin (Module.finrank ℚ F) → ℝ := fun i =>
    Real.exp (p.1 / (Module.finrank ℚ F : ℝ) +
      sgn * ∑ j : Fin (NumberField.Units.rank F), unitLogMatrix F i j * p.2 j)
  have ht : ∀ i, 0 < t i := fun i => Real.exp_pos _
  let M : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ :=
    Matrix.transpose B * Matrix.diagonal t * B
  have hM_quad : ∀ x : Fin (Module.finrank ℚ F) → ℝ,
      dotProduct x (M.mulVec x) = ∑ i, t i * (B.mulVec x i) ^ 2 := by
    intro x
    have h1 : dotProduct x (M.mulVec x) =
        dotProduct (B.mulVec x) ((Matrix.diagonal t).mulVec (B.mulVec x)) := by
      calc dotProduct x (M.mulVec x)
          = dotProduct x ((Matrix.transpose B * (Matrix.diagonal t * B)).mulVec x) := by
              change dotProduct x ((Matrix.transpose B * Matrix.diagonal t * B).mulVec x) = _
              rw [Matrix.mul_assoc]
        _ = dotProduct x ((Matrix.transpose B).mulVec ((Matrix.diagonal t * B).mulVec x)) := by
              rw [Matrix.mulVec_mulVec]
        _ = dotProduct (Matrix.vecMul x (Matrix.transpose B)) ((Matrix.diagonal t * B).mulVec x) :=
              Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct (B.mulVec x) ((Matrix.diagonal t).mulVec (B.mulVec x)) := by
              rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    rw [h1]; simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hBu : IsUnit B.det := hB.isUnit
  have hBinj : Function.Injective B.mulVec := by
    intro x y hxy
    have := congrArg B⁻¹.mulVec hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hBu] using this
  have hM : IsSymmPosDef M := by
    refine ⟨?_, ?_⟩
    · simp only [Matrix.IsSymm, M, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    · intro x hx
      rw [hM_quad]
      have hBx : B.mulVec x ≠ 0 := fun h0 => hx (hBinj (by simpa [Matrix.mulVec_zero] using h0))
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, B.mulVec x i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hBx (funext hall)
      exact Finset.sum_pos' (fun i _ => mul_nonneg (ht i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (ht i₀) (sq_pos_of_ne_zero hi₀)⟩
  have hs := summable_exp_neg_pi_quad hM 0
  refine hs.congr fun m => ?_
  have h0 : (fun i : Fin (Module.finrank ℚ F) => (m i : ℝ) + (0 : Fin (Module.finrank ℚ F) → ℝ) i) =
      fun i => (m i : ℝ) := by ext i; simp
  rw [h0, hM_quad]; rfl

private lemma tsum_thetaTerm_eq_one_add_thetaZero
    (B : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ)
    (hB : B.det ≠ 0) (sgn : ℝ) (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ)) :
    ∑' m : Fin (Module.finrank ℚ F) → ℤ, thetaTerm F B sgn p m =
      1 + thetaZero F B sgn p := by
  have hs := summable_thetaTerm F B hB sgn p
  have hsplit := hs.tsum_eq_add_tsum_ite (0 : Fin (Module.finrank ℚ F) → ℤ)
  rw [hsplit, thetaTerm_zero F B sgn p]
  congr 1
  unfold thetaZero
  rw [← tsum_subtype_eq_of_support_subset (s := {m : Fin (Module.finrank ℚ F) → ℤ | m ≠ 0})]
  · refine tsum_congr fun m => ?_
    exact if_neg m.2
  · intro m hm
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hm ⊢
    intro h0; subst h0; simp at hm

/-- Uniform super-exponential decay `thetaZero B sgn (w, y) ≤ C * exp(-κ * exp(w / n))`
for `w ≥ 0` and `y ∈ unitBox F`. -/
private lemma thetaZero_le_exp_neg_exp
    (B : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ)
    (hB : B.det ≠ 0) (sgn : ℝ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ p : ℝ × (Fin (NumberField.Units.rank F) → ℝ),
        0 ≤ p.1 → p.2 ∈ unitBox F →
        thetaZero F B sgn p ≤
          C * Real.exp (-(κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)))) := by
  obtain ⟨cB, hcB, hlb⟩ := isSymmPosDef_lower_bound (symmPosDef_transpose_mul_self B hB)
  have hqB : ∀ x : Fin (Module.finrank ℚ F) → ℝ,
      cB * ∑ j, (x j) ^ 2 ≤ ∑ i, (B.mulVec x i) ^ 2 := by
    intro x
    have h1 := hlb x
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h1
    simpa only [dotProduct, sq] using h1
  let M_L : ℝ := ∑ i : Fin (Module.finrank ℚ F), ∑ j : Fin (NumberField.Units.rank F),
    |unitLogMatrix F i j|
  have hML : ∀ (i : Fin (Module.finrank ℚ F)) (y : Fin (NumberField.Units.rank F) → ℝ),
      y ∈ unitBox F → |∑ j, unitLogMatrix F i j * y j| ≤ M_L := by
    intro i y hy
    calc |∑ j, unitLogMatrix F i j * y j|
        ≤ ∑ j, |unitLogMatrix F i j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |unitLogMatrix F i j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hj := hy j (Set.mem_univ j)
          have h1 : |y j| ≤ 1 := by rw [abs_of_nonneg hj.1]; exact hj.2.le
          nlinarith [abs_nonneg (unitLogMatrix F i j)]
      _ ≤ M_L := Finset.single_le_sum (f := fun k => ∑ j, |unitLogMatrix F k j|)
          (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  let δ : ℝ := Real.exp (-(|sgn| * M_L)) * cB
  have hδ : 0 < δ := mul_pos (Real.exp_pos _) hcB
  let κ : ℝ := Real.pi * δ / 2
  have hκ : 0 < κ := by positivity
  have hsum_dom : Summable fun m : Fin (Module.finrank ℚ F) → ℤ =>
      Real.exp (-(κ * ∑ j : Fin (Module.finrank ℚ F), (m j : ℝ) ^ 2)) := by
    have hprod := summable_fin_prod_nonneg (Module.finrank ℚ F)
      (fun _ k => Real.exp (-(Real.pi * (δ / 2) * ((k : ℝ) + 0) ^ 2)))
      (fun _ _ => Real.exp_nonneg _)
      (fun _ => summable_exp_neg_pi_mul_sq (by positivity) 0)
    refine hprod.congr fun m => ?_
    rw [← Real.exp_sum]
    congr 1
    simp only [add_zero, Finset.sum_neg_distrib, ← Finset.mul_sum, κ]
    ring
  let C : ℝ := ∑' m : Fin (Module.finrank ℚ F) → ℤ,
    Real.exp (-(κ * ∑ j : Fin (Module.finrank ℚ F), (m j : ℝ) ^ 2))
  have hC : 0 < C := by
    have hle := hsum_dom.le_tsum (0 : Fin (Module.finrank ℚ F) → ℤ)
      (fun _ _ => Real.exp_nonneg _)
    have h0 : Real.exp (-(κ * ∑ j : Fin (Module.finrank ℚ F), ((0 : Fin (Module.finrank ℚ F) → ℤ) j : ℝ) ^ 2)) = 1 := by
      simp
    linarith
  refine ⟨C, κ, hC, hκ, fun p hp1 hp2 => ?_⟩
  have hge1 : 1 ≤ Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) :=
    Real.one_le_exp (div_nonneg hp1 (Nat.cast_nonneg _))
  have hterm_le : ∀ m : {m : Fin (Module.finrank ℚ F) → ℤ // m ≠ 0},
      thetaTerm F B sgn p m.1 ≤
        Real.exp (-(κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)))) *
          Real.exp (-(κ * ∑ j : Fin (Module.finrank ℚ F), (m.1 j : ℝ) ^ 2)) := by
    intro m
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm1 : 1 ≤ ∑ j : Fin (Module.finrank ℚ F), (m.1 j : ℝ) ^ 2 := by
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, m.1 j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact m.2 (funext hall)
      have hj1 : (1 : ℝ) ≤ (m.1 j₀ : ℝ) ^ 2 := by
        have h1 : (1 : ℤ) ≤ |m.1 j₀| := Int.one_le_abs hj₀
        have h2 : (1 : ℝ) ≤ |(m.1 j₀ : ℝ)| := by exact_mod_cast h1
        nlinarith [sq_abs (m.1 j₀ : ℝ)]
      exact hj1.trans (Finset.single_le_sum (f := fun j => (m.1 j : ℝ) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j₀))
    have hexp_lb : ∀ i : Fin (Module.finrank ℚ F),
        Real.exp (-(|sgn| * M_L)) * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) ≤
          Real.exp (p.1 / (Module.finrank ℚ F : ℝ) +
            sgn * ∑ j, unitLogMatrix F i j * p.2 j) := by
      intro i
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : -(|sgn| * M_L) ≤ sgn * ∑ j, unitLogMatrix F i j * p.2 j := by
        have habs : |sgn * ∑ j, unitLogMatrix F i j * p.2 j| ≤ |sgn| * M_L := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hML i p.2 hp2) (abs_nonneg _)
        linarith [neg_abs_le (sgn * ∑ j, unitLogMatrix F i j * p.2 j)]
      linarith
    have hsum_lb : δ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) *
          (∑ j, (m.1 j : ℝ) ^ 2) ≤
        ∑ i, Real.exp (p.1 / (Module.finrank ℚ F : ℝ) +
            sgn * ∑ j, unitLogMatrix F i j * p.2 j) *
          (B.mulVec (fun j => (m.1 j : ℝ)) i) ^ 2 := by
      calc δ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) * ∑ j, (m.1 j : ℝ) ^ 2
          = Real.exp (-(|sgn| * M_L)) * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) *
              (cB * ∑ j, (m.1 j : ℝ) ^ 2) := by simp only [δ]; ring
        _ ≤ Real.exp (-(|sgn| * M_L)) * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) *
              ∑ i, (B.mulVec (fun j => (m.1 j : ℝ)) i) ^ 2 :=
            mul_le_mul_of_nonneg_left (hqB (fun j => (m.1 j : ℝ))) (by positivity)
        _ = ∑ i, (Real.exp (-(|sgn| * M_L)) * Real.exp (p.1 / (Module.finrank ℚ F : ℝ))) *
              (B.mulVec (fun j => (m.1 j : ℝ)) i) ^ 2 := Finset.mul_sum _ _ _
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hexp_lb i) (sq_nonneg _)
    have hsplit_ineq :
        κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) + κ * ∑ j, (m.1 j : ℝ) ^ 2 ≤
          Real.pi * (δ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) * ∑ j, (m.1 j : ℝ) ^ 2) := by
      have h1 : Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) + ∑ j, (m.1 j : ℝ) ^ 2 ≤
          2 * (Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) * ∑ j, (m.1 j : ℝ) ^ 2) := by
        nlinarith
      have hpiδ : 0 ≤ Real.pi * δ / 2 := by positivity
      calc κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) + κ * ∑ j, (m.1 j : ℝ) ^ 2
          = (Real.pi * δ / 2) * (Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) +
              ∑ j, (m.1 j : ℝ) ^ 2) := by simp only [κ]; ring
        _ ≤ (Real.pi * δ / 2) * (2 * (Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) *
              ∑ j, (m.1 j : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left h1 hpiδ
        _ = Real.pi * (δ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)) *
              ∑ j, (m.1 j : ℝ) ^ 2) := by ring
    nlinarith [Real.pi_pos]
  have hsum_sub : Summable fun m : {m : Fin (Module.finrank ℚ F) → ℤ // m ≠ 0} =>
      Real.exp (-(κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)))) *
        Real.exp (-(κ * ∑ j : Fin (Module.finrank ℚ F), (m.1 j : ℝ) ^ 2)) :=
    (hsum_dom.subtype _).mul_left _
  have hsum_th : Summable fun m : {m : Fin (Module.finrank ℚ F) → ℤ // m ≠ 0} =>
      thetaTerm F B sgn p m.1 :=
    (summable_thetaTerm F B hB sgn p).subtype _
  calc thetaZero F B sgn p
      ≤ ∑' m : {m : Fin (Module.finrank ℚ F) → ℤ // m ≠ 0},
          Real.exp (-(κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)))) *
            Real.exp (-(κ * ∑ j : Fin (Module.finrank ℚ F), (m.1 j : ℝ) ^ 2)) :=
        hsum_th.tsum_le_tsum hterm_le hsum_sub
    _ = Real.exp (-(κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)))) *
          ∑' m : {m : Fin (Module.finrank ℚ F) → ℤ // m ≠ 0},
            Real.exp (-(κ * ∑ j : Fin (Module.finrank ℚ F), (m.1 j : ℝ) ^ 2)) := tsum_mul_left
    _ ≤ Real.exp (-(κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)))) * C := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        have hsub_eq : ∑' m : {m : Fin (Module.finrank ℚ F) → ℤ // m ≠ 0},
            Real.exp (-(κ * ∑ j : Fin (Module.finrank ℚ F), (m.1 j : ℝ) ^ 2)) =
            ∑' m : Fin (Module.finrank ℚ F) → ℤ,
              if m ≠ 0 then Real.exp (-(κ * ∑ j : Fin (Module.finrank ℚ F), (m j : ℝ) ^ 2)) else 0 := by
          rw [← tsum_subtype_eq_of_support_subset (s := {m : Fin (Module.finrank ℚ F) → ℤ | m ≠ 0})]
          · exact tsum_congr fun m => (if_pos m.2).symm
          · intro m hm
            simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hm ⊢
            intro h0; subst h0; simp at hm
        rw [hsub_eq]
        have hsum_ite : Summable (fun m : Fin (Module.finrank ℚ F) → ℤ =>
            if m ≠ 0 then Real.exp (-(κ * ∑ j : Fin (Module.finrank ℚ F), (m j : ℝ) ^ 2)) else 0) :=
          Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
            (fun m => by split_ifs; exact le_rfl; exact Real.exp_nonneg _) hsum_dom
        refine Summable.tsum_le_tsum (fun m => ?_) hsum_ite hsum_dom
        split_ifs
        · exact le_rfl
        · exact Real.exp_nonneg _
    _ = C * Real.exp (-(κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ)))) := mul_comm _ _

/-- Super-exponential tail `(1 + w) * exp(A w - κ * exp(w / n))` is integrable on `[0, ∞)`. -/
private lemma integrableOn_superexp_Ici {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 0 < n) (A : ℝ) :
    IntegrableOn (fun w : ℝ => (1 + w) * Real.exp (A * w - κ * Real.exp (w / (n : ℝ))))
      (Set.Ici (0 : ℝ)) volume := by
  let c : ℝ := κ / (4 * (n : ℝ) ^ 2)
  have hc : 0 < c := by positivity
  let M : ℝ := Real.exp (((|A| + 1) ^ 2) / (4 * c))
  have hdom : Integrable (fun w : ℝ => M * Real.exp (-(c * w ^ 2))) volume := by
    simpa [neg_mul] using (integrable_exp_neg_mul_sq hc).const_mul M
  refine (hdom.integrableOn).mono' (by fun_prop) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with w hw
  rw [Set.mem_Ici] at hw
  have hexp_sq : (w / (n : ℝ)) ^ 2 / 2 ≤ Real.exp (w / (n : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (div_nonneg hw (Nat.cast_nonneg n)) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith [div_nonneg hw (Nat.cast_nonneg n)]
  have h1w : 1 + w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
  have hnn : 0 ≤ (1 + w) * Real.exp (A * w - κ * Real.exp (w / (n : ℝ))) :=
    mul_nonneg (by linarith) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  calc (1 + w) * Real.exp (A * w - κ * Real.exp (w / (n : ℝ)))
      ≤ Real.exp w * Real.exp (A * w - κ * ((w / (n : ℝ)) ^ 2 / 2)) :=
        mul_le_mul h1w (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp ((A + 1) * w - 2 * c * w ^ 2) := by
        rw [← Real.exp_add]; congr 1
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        simp only [c]; field_simp [hn0]; ring
    _ ≤ Real.exp ((|A| + 1) * w - 2 * c * w ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [le_abs_self A]
    _ ≤ M * Real.exp (-(c * w ^ 2)) := by
        simp only [M, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsq : 0 ≤ c * (w - (|A| + 1) / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
        have hident : (|A| + 1) ^ 2 / (4 * c) + -(c * w ^ 2) - ((|A| + 1) * w - 2 * c * w ^ 2) =
            c * (w - (|A| + 1) / (2 * c)) ^ 2 := by
          field_simp [hc.ne']; ring
        linarith

/-- The half-line Mellin integral `I_{B, sgn}(s) = ∫_{w ≥ 0, y ∈ [0,1)^r} Θ_B^0(w, y) e^{(s/2) w}`. -/
private noncomputable def mellinPos
    (B : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ)
    (sgn : ℝ) (s : ℂ) : ℂ :=
  ∫ p in Set.Ici (0 : ℝ) ×ˢ unitBox F,
    (thetaZero F B sgn p : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ))

private lemma integrableOn_mellinPos_integrand
    (B : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ)
    (hB : B.det ≠ 0) (sgn : ℝ) (s : ℂ) :
    IntegrableOn (fun p : ℝ × (Fin (NumberField.Units.rank F) → ℝ) =>
      (thetaZero F B sgn p : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ)))
      (Set.Ici (0 : ℝ) ×ˢ unitBox F) volume := by
  obtain ⟨C, κ, hC, hκ, hbd⟩ := thetaZero_le_exp_neg_exp F B hB sgn
  have h1d := integrableOn_superexp_Ici hκ (Module.finrank_pos (R := ℚ) (M := F)) (s.re / 2)
  have hbox : IntegrableOn (fun _ : Fin (NumberField.Units.rank F) → ℝ => C) (unitBox F) volume :=
    integrableOn_const (by rw [volume_unitBox F]; exact ENNReal.one_ne_top)
  have hprod : IntegrableOn (fun p : ℝ × (Fin (NumberField.Units.rank F) → ℝ) =>
      (1 + p.1) * Real.exp ((s.re / 2) * p.1 - κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ))) * C)
      (Set.Ici (0 : ℝ) ×ˢ unitBox F) volume := by
    have hp := h1d.mul_prod hbox
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hp
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × (Fin (NumberField.Units.rank F) → ℝ) =>
        (thetaZero F B sgn p : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ)))
      (volume.restrict (Set.Ici (0 : ℝ) ×ˢ unitBox F)) := by
    refine Measurable.aestronglyMeasurable ?_
    exact (Complex.measurable_ofReal.comp (measurable_thetaZero F B sgn)).mul
      (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst)))
  refine hprod.mono' hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem
    (measurableSet_Ici.prod (measurableSet_unitBox F))] with p hp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (thetaZero_nonneg F B sgn p),
    Complex.norm_exp]
  have hre : ((s / 2) * (p.1 : ℂ)).re = (s.re / 2) * p.1 := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  rw [hre]
  have hle := hbd p hp.1 hp.2
  have h1p : (1 : ℝ) ≤ 1 + p.1 := by linarith [Set.mem_Ici.mp hp.1]
  calc thetaZero F B sgn p * Real.exp ((s.re / 2) * p.1)
      ≤ (C * Real.exp (-(κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ))))) *
          Real.exp ((s.re / 2) * p.1) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    _ = 1 * Real.exp ((s.re / 2) * p.1 - κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ))) * C := by
        rw [sub_eq_add_neg, add_comm, Real.exp_add]; ring
    _ ≤ (1 + p.1) * Real.exp ((s.re / 2) * p.1 - κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ))) * C := by
        gcongr

private lemma differentiable_mellinPos
    (B : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ)
    (hB : B.det ≠ 0) (sgn : ℝ) :
    Differentiable ℂ (mellinPos F B sgn) := by
  intro s₀
  obtain ⟨C, κ, hC, hκ, hbd⟩ := thetaZero_le_exp_neg_exp F B hB sgn
  let μ := volume.restrict (Set.Ici (0 : ℝ) ×ˢ unitBox F)
  let G : ℂ → (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) → ℂ :=
    fun s p => (thetaZero F B sgn p : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ))
  let G' : ℂ → (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) → ℂ :=
    fun s p => (thetaZero F B sgn p : ℂ) * (((p.1 : ℂ) / 2) * Complex.exp ((s / 2) * (p.1 : ℂ)))
  let bound : (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) → ℝ :=
    fun p => (1 + p.1) * Real.exp (((s₀.re + 1) / 2) * p.1 -
      κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ))) * C
  have hbound_int : Integrable bound μ := by
    have h1d := integrableOn_superexp_Ici hκ (Module.finrank_pos (R := ℚ) (M := F)) ((s₀.re + 1) / 2)
    have hbox : IntegrableOn (fun _ : Fin (NumberField.Units.rank F) → ℝ => C) (unitBox F) volume :=
      integrableOn_const (by rw [volume_unitBox F]; exact ENNReal.one_ne_top)
    have hp := h1d.mul_prod hbox
    change Integrable bound (volume.restrict (Set.Ici (0 : ℝ) ×ˢ unitBox F))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hp
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := G') (x₀ := s₀) (s := Metric.ball s₀ 1) (μ := μ)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s =>
      (integrableOn_mellinPos_integrand F B hB sgn s).aestronglyMeasurable)
    (integrableOn_mellinPos_integrand F B hB sgn s₀)
    (by
      refine Measurable.aestronglyMeasurable ?_
      exact (Complex.measurable_ofReal.comp (measurable_thetaZero F B sgn)).mul
        (((Complex.measurable_ofReal.comp measurable_fst).div_const 2).mul
          (Complex.measurable_exp.comp
            (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst)))))
    (by
      filter_upwards [MeasureTheory.ae_restrict_mem
        (measurableSet_Ici.prod (measurableSet_unitBox F))] with p hp s hs
      have hsre : s.re ≤ s₀.re + 1 := by
        have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        have h2 : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        linarith [le_abs_self (s.re - s₀.re)]
      have hp1 : 0 ≤ p.1 := Set.mem_Ici.mp hp.1
      have hre : ((s / 2) * (p.1 : ℂ)).re = (s.re / 2) * p.1 := by
        simp [Complex.mul_re, Complex.div_ofNat_re]
      rw [show ‖G' s p‖ = thetaZero F B sgn p * ((p.1 / 2) * Real.exp ((s.re / 2) * p.1)) by
        simp only [G', norm_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (thetaZero_nonneg F B sgn p), Real.norm_of_nonneg hp1,
          Complex.norm_ofNat, Complex.norm_exp, hre]]
      have hle := hbd p hp.1 hp.2
      calc thetaZero F B sgn p * ((p.1 / 2) * Real.exp ((s.re / 2) * p.1))
          ≤ (C * Real.exp (-(κ * Real.exp (p.1 / (Module.finrank ℚ F : ℝ))))) *
              ((1 + p.1) * Real.exp (((s₀.re + 1) / 2) * p.1)) := by
            apply mul_le_mul hle _ (by positivity) (by positivity)
            apply mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith))
              (Real.exp_nonneg _) (by linarith)
        _ = bound p := by
            simp only [bound, sub_eq_add_neg, add_comm, Real.exp_add]; ring)
    hbound_int
    (Filter.Eventually.of_forall fun p s _ => by
      have h1 : HasDerivAt (fun z : ℂ => (z / 2) * (p.1 : ℂ)) ((p.1 : ℂ) / 2) s := by
        have h := ((hasDerivAt_id s).div_const (2 : ℂ)).mul_const (p.1 : ℂ)
        rw [show (1 : ℂ) / 2 * (p.1 : ℂ) = (p.1 : ℂ) / 2 by ring] at h
        exact h
      have h2 := (h1.cexp.const_mul (thetaZero F B sgn p : ℂ))
      rw [show (thetaZero F B sgn p : ℂ) *
          (Complex.exp ((s / 2) * (p.1 : ℂ)) * ((p.1 : ℂ) / 2)) = G' s p by
        simp only [G']; ring] at h2
      exact h2)
  exact hdiff.2.differentiableAt

/-- Elementary complex exponential integral `∫_{w > 0} exp(-a w) dw = a⁻¹` for `0 < a.re`. -/
private lemma integral_cexp_neg_mul_Ioi {a : ℂ} (ha : 0 < a.re) :
    ∫ w in Set.Ioi (0 : ℝ), Complex.exp (-(a * (w : ℂ))) = a⁻¹ := by
  have ha0 : a ≠ 0 := fun h => by rw [h, Complex.zero_re] at ha; exact lt_irrefl 0 ha
  have h1 := integral_exp_mul_complex_Ioi (a := -a) (c := (0 : ℝ)) (by simpa using ha)
  have heq : (fun w : ℝ => Complex.exp (-(a * (w : ℂ)))) =
      (fun w : ℝ => Complex.exp (-a * (w : ℂ))) := by ext w; congr 1; ring
  rw [heq, h1]
  simp

/-- Poisson transformation of the negative half-line integral `w < 0` for `1 < s.re`. -/
private lemma integral_thetaZero_Iio (J : (Ideal (NumberField.RingOfIntegers F))⁰)
    {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun p : ℝ × (Fin (NumberField.Units.rank F) → ℝ) =>
      (thetaZero F (idealMatrix F J) 1 p : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ)))
      (Set.Iio (0 : ℝ) ×ˢ unitBox F) volume ∧
    ∫ p in Set.Iio (0 : ℝ) ×ˢ unitBox F,
      (thetaZero F (idealMatrix F J) 1 p : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ)) =
      ((|(idealMatrix F J).det|⁻¹ : ℝ) : ℂ) *
        mellinPos F (Matrix.transpose (idealMatrix F J)⁻¹) (-1) (1 - s) +
      ((|(idealMatrix F J).det|⁻¹ : ℝ) : ℂ) * (2 / (s - 1)) - 2 / s := by
  let A := idealMatrix F J
  have hA : A.det ≠ 0 := idealMatrix_det_ne_zero F J
  let B := Matrix.transpose A⁻¹
  have hB : B.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hA
  -- Pointwise Poisson identity for `w > 0`:
  have hpois : ∀ p : ℝ × (Fin (NumberField.Units.rank F) → ℝ),
      thetaZero F A 1 (-p.1, p.2) =
        |A.det|⁻¹ * Real.exp (p.1 / 2) * thetaZero F B (-1) p +
        |A.det|⁻¹ * Real.exp (p.1 / 2) - 1 := by
    intro ⟨w, y⟩
    let t : Fin (Module.finrank ℚ F) → ℝ := fun i =>
      Real.exp ((-w) / (Module.finrank ℚ F : ℝ) +
        1 * ∑ j : Fin (NumberField.Units.rank F), unitLogMatrix F i j * y j)
    have ht : ∀ i, 0 < t i := fun i => Real.exp_pos _
    have hprod_sqrt : ∏ i : Fin (Module.finrank ℚ F), Real.sqrt (t i) = Real.exp (-(w / 2)) := by
      have hsq : ∀ i, Real.sqrt (t i) =
          Real.exp (((-w) / (Module.finrank ℚ F : ℝ) +
            1 * ∑ j, unitLogMatrix F i j * y j) / 2) := fun i => by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      simp_rw [hsq, ← Real.exp_sum, ← Finset.sum_div]
      congr 1
      have hsum := sum_logCoordMap F (-w, y)
      simp only [logCoordMap, LinearMap.coe_mk, AddHom.coe_mk] at hsum
      have h1 : ∑ i : Fin (Module.finrank ℚ F),
          (-w / (Module.finrank ℚ F : ℝ) + 1 * ∑ j, unitLogMatrix F i j * y j) = -w := by
        simpa [one_mul] using hsum
      rw [h1]; ring
    have ht_inv : ∀ i, (t i)⁻¹ =
        Real.exp (w / (Module.finrank ℚ F : ℝ) +
          (-1) * ∑ j : Fin (NumberField.Units.rank F), unitLogMatrix F i j * y j) := fun i => by
      simp only [t, ← Real.exp_neg]; congr 1; ring
    have hL : ∑' m : Fin (Module.finrank ℚ F) → ℤ,
        Real.exp (-(Real.pi * ∑ i, t i * (A.mulVec (fun j => (m j : ℝ)) i) ^ 2)) =
        1 + thetaZero F A 1 (-w, y) :=
      tsum_thetaTerm_eq_one_add_thetaZero F A hA 1 (-w, y)
    have hR : ∑' k : Fin (Module.finrank ℚ F) → ℤ,
        Real.exp (-(Real.pi * ∑ i, (t i)⁻¹ * (B.mulVec (fun j => (k j : ℝ)) i) ^ 2)) =
        1 + thetaZero F B (-1) (w, y) := by
      have h1 : ∀ k : Fin (Module.finrank ℚ F) → ℤ,
          Real.exp (-(Real.pi * ∑ i, (t i)⁻¹ * (B.mulVec (fun j => (k j : ℝ)) i) ^ 2)) =
          thetaTerm F B (-1) (w, y) k := fun k => by
        simp only [thetaTerm, ht_inv]
      simp_rw [h1]
      exact tsum_thetaTerm_eq_one_add_thetaZero F B hB (-1) (w, y)
    have hp := lattice_gaussian_poisson A hA t ht
    rw [hL, hR, hprod_sqrt, mul_inv, Real.exp_neg, inv_inv] at hp
    linarith
  -- Measure-preserving flip `(w, y) ↦ (-w, y)` between `Iio 0 × unitBox` and `Ioi 0 × unitBox`
  let flip : ℝ × (Fin (NumberField.Units.rank F) → ℝ) →
      ℝ × (Fin (NumberField.Units.rank F) → ℝ) := Prod.map Neg.neg id
  have hflip_mp : MeasurePreserving flip volume volume := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure (Fin (NumberField.Units.rank F) → ℝ)))
    exact h1
  have hflip_emb : MeasurableEmbedding flip :=
    ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl _)).measurableEmbedding
  have hflip_pre : flip ⁻¹' (Set.Iio (0 : ℝ) ×ˢ unitBox F) = Set.Ioi (0 : ℝ) ×ˢ unitBox F := by
    ext ⟨w, y⟩; simp [flip]
  -- Decomposed function on `Ioi 0 ×ˢ unitBox F`
  let g₁ : ℝ × (Fin (NumberField.Units.rank F) → ℝ) → ℂ := fun p =>
    ((|A.det|⁻¹ : ℝ) : ℂ) * ((thetaZero F B (-1) p : ℂ) * Complex.exp (((1 - s) / 2) * (p.1 : ℂ)))
  let g₂ : ℝ × (Fin (NumberField.Units.rank F) → ℝ) → ℂ := fun p =>
    ((|A.det|⁻¹ : ℝ) : ℂ) * Complex.exp (((1 - s) / 2) * (p.1 : ℂ))
  let g₃ : ℝ × (Fin (NumberField.Units.rank F) → ℝ) → ℂ := fun p =>
    Complex.exp (-(s / 2) * (p.1 : ℂ))
  have hcomp_eq : ∀ p : ℝ × (Fin (NumberField.Units.rank F) → ℝ),
      (thetaZero F A 1 (flip p) : ℂ) * Complex.exp ((s / 2) * ((flip p).1 : ℂ)) =
        g₁ p + g₂ p - g₃ p := by
    rintro ⟨w, y⟩
    have hp : thetaZero F A 1 (-w, y) =
        |A.det|⁻¹ * Real.exp (w / 2) * thetaZero F B (-1) (w, y) +
          |A.det|⁻¹ * Real.exp (w / 2) - 1 := hpois (w, y)
    have hflip_val : flip (w, y) = (-w, y) := rfl
    rw [hflip_val, hp]
    simp only [g₁, g₂, g₃]
    have h1 : Complex.exp ((w : ℂ) / 2) * Complex.exp ((s / 2) * (-(w : ℂ))) =
        Complex.exp (((1 - s) / 2) * (w : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp ((s / 2) * (-(w : ℂ))) = Complex.exp (-(s / 2) * (w : ℂ)) := by
      congr 1; ring
    push_cast
    linear_combination ((|A.det| : ℝ) : ℂ)⁻¹ * (thetaZero F B (-1) (w, y) : ℂ) * h1 +
      ((|A.det| : ℝ) : ℂ)⁻¹ * h1 - h2
  -- Integrability of `g₁, g₂, g₃` on `Ioi 0 ×ˢ unitBox F`
  have hae_eq : (Set.Ioi (0 : ℝ) ×ˢ unitBox F : Set _) =ᵐ[volume]
      (Set.Ici (0 : ℝ) ×ˢ unitBox F : Set _) := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioi_ae_eq_Ici Filter.EventuallyEq.rfl
  have hg₁_int : IntegrableOn g₁ (Set.Ioi (0 : ℝ) ×ˢ unitBox F) volume := by
    rw [MeasureTheory.integrableOn_congr_set_ae hae_eq]
    exact (integrableOn_mellinPos_integrand F B hB (-1) (1 - s)).const_mul _
  have hre1 : 0 < ((s - 1) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re]; linarith
  have hre2 : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]; linarith
  have hint_e1 : IntegrableOn (fun w : ℝ => Complex.exp (((1 - s) / 2) * (w : ℂ)))
      (Set.Ioi (0 : ℝ)) volume := by
    have h := integrableOn_exp_mul_complex_Ioi (a := (1 - s) / 2) (c := (0 : ℝ)) (by
      rw [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re]; linarith)
    exact h
  have hint_e2 : IntegrableOn (fun w : ℝ => Complex.exp (-(s / 2) * (w : ℂ)))
      (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_complex_Ioi (a := -(s / 2)) (c := (0 : ℝ)) (by
      rw [Complex.neg_re, Complex.div_ofNat_re]; linarith)
  have hbox_1 : IntegrableOn (fun _ : Fin (NumberField.Units.rank F) → ℝ => (1 : ℂ))
      (unitBox F) volume :=
    integrableOn_const (by rw [volume_unitBox F]; exact ENNReal.one_ne_top)
  have hg₂_int : IntegrableOn g₂ (Set.Ioi (0 : ℝ) ×ˢ unitBox F) volume := by
    have hp := (hint_e1.const_mul ((|A.det|⁻¹ : ℝ) : ℂ)).mul_prod hbox_1
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa [g₂] using hp
  have hg₃_int : IntegrableOn g₃ (Set.Ioi (0 : ℝ) ×ˢ unitBox F) volume := by
    have hp := hint_e2.mul_prod hbox_1
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa [g₃] using hp
  have hcomp_int : IntegrableOn (fun p => (thetaZero F A 1 (flip p) : ℂ) *
      Complex.exp ((s / 2) * ((flip p).1 : ℂ))) (Set.Ioi (0 : ℝ) ×ˢ unitBox F) volume := by
    refine ((hg₁_int.add hg₂_int).sub hg₃_int).congr (Filter.Eventually.of_forall fun p => ?_)
    exact (hcomp_eq p).symm
  have hIio_int : IntegrableOn (fun p => (thetaZero F A 1 p : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ)))
      (Set.Iio (0 : ℝ) ×ˢ unitBox F) volume := by
    rw [← hflip_mp.integrableOn_comp_preimage hflip_emb, hflip_pre]
    exact hcomp_int
  refine ⟨hIio_int, ?_⟩
  rw [← hflip_mp.setIntegral_preimage_emb hflip_emb, hflip_pre]
  have hcongr : ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitBox F,
      (thetaZero F A 1 (flip p) : ℂ) * Complex.exp ((s / 2) * ((flip p).1 : ℂ)) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitBox F, (g₁ p + g₂ p - g₃ p) :=
    MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod (measurableSet_unitBox F))
      fun p _ => hcomp_eq p
  rw [hcongr,
    MeasureTheory.integral_sub (f := fun p => g₁ p + g₂ p) (g := g₃) (hg₁_int.add hg₂_int) hg₃_int,
    MeasureTheory.integral_add (f := g₁) (g := g₂) hg₁_int hg₂_int]
  have hI1 : ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitBox F, g₁ p =
      ((|A.det|⁻¹ : ℝ) : ℂ) * mellinPos F B (-1) (1 - s) := by
    rw [MeasureTheory.setIntegral_congr_set hae_eq]
    simp only [g₁, MeasureTheory.integral_const_mul, mellinPos]
  have hI2 : ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitBox F, g₂ p =
      ((|A.det|⁻¹ : ℝ) : ℂ) * (2 / (s - 1)) := by
    have hprod := MeasureTheory.setIntegral_prod_mul
      (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin (NumberField.Units.rank F) → ℝ)))
      (f := fun w : ℝ => ((|A.det|⁻¹ : ℝ) : ℂ) * Complex.exp (((1 - s) / 2) * (w : ℂ)))
      (g := fun _ : Fin (NumberField.Units.rank F) → ℝ => (1 : ℂ))
      (Set.Ioi (0 : ℝ)) (unitBox F)
    have hg2_eq : ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitBox F, g₂ p =
        (∫ w in Set.Ioi (0 : ℝ), ((|A.det|⁻¹ : ℝ) : ℂ) * Complex.exp (((1 - s) / 2) * (w : ℂ))) *
          (∫ _y in unitBox F, (1 : ℂ)) := by
      simpa [g₂, Measure.volume_eq_prod] using hprod
    rw [hg2_eq, MeasureTheory.setIntegral_const, Measure.real_def, volume_unitBox F,
      ENNReal.toReal_one, one_smul, mul_one, MeasureTheory.integral_const_mul]
    congr 1
    have hrew : (fun w : ℝ => Complex.exp (((1 - s) / 2) * (w : ℂ))) =
        fun w : ℝ => Complex.exp (-(((s - 1) / 2) * (w : ℂ))) := by
      ext w; congr 1; ring
    rw [hrew, integral_cexp_neg_mul_Ioi hre1, inv_div]
  have hI3 : ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitBox F, g₃ p = 2 / s := by
    have hprod := MeasureTheory.setIntegral_prod_mul
      (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin (NumberField.Units.rank F) → ℝ)))
      (f := fun w : ℝ => Complex.exp (-(s / 2) * (w : ℂ)))
      (g := fun _ : Fin (NumberField.Units.rank F) → ℝ => (1 : ℂ))
      (Set.Ioi (0 : ℝ)) (unitBox F)
    have hg3_eq : ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitBox F, g₃ p =
        (∫ w in Set.Ioi (0 : ℝ), Complex.exp (-(s / 2) * (w : ℂ))) *
          (∫ _y in unitBox F, (1 : ℂ)) := by
      simpa [g₃, Measure.volume_eq_prod] using hprod
    rw [hg3_eq, MeasureTheory.setIntegral_const, Measure.real_def, volume_unitBox F,
      ENNReal.toReal_one, one_smul, mul_one]
    have hrew : (fun w : ℝ => Complex.exp (-(s / 2) * (w : ℂ))) =
        fun w : ℝ => Complex.exp (-((s / 2) * (w : ℂ))) := by
      ext w; congr 1; ring
    rw [hrew, integral_cexp_neg_mul_Ioi hre2, inv_div]
  rw [hI1, hI2, hI3]

end HeckeUnfolding

/- ============================================================================
Section 5: Ideal Class Orbit Bijection, Hecke Unfolding & Holomorphic Continuation
============================================================================ -/

section HeckeAssembly

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Single lattice-point Gaussian term `exp(-π ∑_i exp(logCoordEquiv p i) * (σ_i α)^2)`. -/
private noncomputable def orbTerm (α : NumberField.RingOfIntegers F)
    (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ)) : ℝ :=
  Real.exp (-(Real.pi * ∑ i : Fin (Module.finrank ℚ F),
    Real.exp (logCoordEquiv F p i) * (realEmb F i (α : F)) ^ 2))

private lemma orbTerm_nonneg (α : NumberField.RingOfIntegers F)
    (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ)) : 0 ≤ orbTerm F α p :=
  Real.exp_nonneg _

private lemma measurable_orbTerm (α : NumberField.RingOfIntegers F) :
    Measurable (orbTerm F α) := by
  unfold orbTerm
  have hcont : Continuous (logCoordEquiv F) := (logCoordEquiv F).continuous
  refine Real.continuous_exp.measurable.comp ?_
  refine Measurable.neg ?_
  refine measurable_const.mul ?_
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  exact (Real.continuous_exp.measurable.comp ((continuous_apply i).measurable.comp hcont.measurable)).mul
    measurable_const

private lemma orbTerm_neg (α : NumberField.RingOfIntegers F)
    (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ)) :
    orbTerm F (-α) p = orbTerm F α p := by
  unfold orbTerm
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_neg, map_neg, neg_sq,
    ← NumberField.RingOfIntegers.coe_eq_algebraMap]

/-- Product of integer powers of the fundamental units. -/
private noncomputable def unitPow (k : Fin (NumberField.Units.rank F) → ℤ) :
    (NumberField.RingOfIntegers F)ˣ :=
  ∏ j : Fin (NumberField.Units.rank F), (NumberField.Units.fundSystem F j) ^ (k j)

private lemma realEmb_unitPow_sq (k : Fin (NumberField.Units.rank F) → ℤ)
    (i : Fin (Module.finrank ℚ F)) :
    (realEmb F i ((unitPow F k : NumberField.RingOfIntegers F) : F)) ^ 2 =
      Real.exp (∑ j : Fin (NumberField.Units.rank F), unitLogMatrix F i j * (k j : ℝ)) := by
  have hmap : realEmb F i ((unitPow F k : NumberField.RingOfIntegers F) : F) =
      ∏ j : Fin (NumberField.Units.rank F),
        (realEmb F i ((NumberField.Units.fundSystem F j : NumberField.RingOfIntegers F) : F)) ^ (k j) := by
    have hcoe : ((unitPow F k : NumberField.RingOfIntegers F) : F) =
        ∏ j : Fin (NumberField.Units.rank F),
          (((NumberField.Units.fundSystem F j : NumberField.RingOfIntegers F) : F) ^ (k j)) := by
      unfold unitPow
      let φ : (NumberField.RingOfIntegers F) →* F :=
        (algebraMap (NumberField.RingOfIntegers F) F).toMonoidHom
      have h1 : (((∏ j : Fin (NumberField.Units.rank F),
          (NumberField.Units.fundSystem F j) ^ (k j) : (NumberField.RingOfIntegers F)ˣ) :
          NumberField.RingOfIntegers F) : F) =
          (Units.coeHom F) (Units.map φ
            (∏ j : Fin (NumberField.Units.rank F), (NumberField.Units.fundSystem F j) ^ (k j))) := rfl
      rw [h1, map_prod, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_zpow, Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
      rfl
    rw [hcoe, map_prod]
    refine Finset.prod_congr rfl fun j _ => map_zpow₀ (realEmb F i) _ (k j)
  rw [hmap, ← Finset.prod_pow, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hne : realEmb F i ((NumberField.Units.fundSystem F j : NumberField.RingOfIntegers F) : F) ≠ 0 := by
    apply realEmb_ne_zero F i
    exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero _)
  have habs_pos : 0 < |realEmb F i ((NumberField.Units.fundSystem F j : NumberField.RingOfIntegers F) : F)| :=
    abs_pos.mpr hne
  simp only [unitLogMatrix, Matrix.of_apply]
  have hsq : (realEmb F i ((NumberField.Units.fundSystem F j : NumberField.RingOfIntegers F) : F) ^ (k j)) ^ 2 =
      (|realEmb F i ((NumberField.Units.fundSystem F j : NumberField.RingOfIntegers F) : F)| ^ (2 : ℝ)) ^ (k j : ℝ) := by
    rw [← zpow_natCast _ 2, ← zpow_mul, mul_comm (k j) ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast,
      ← sq_abs, Real.rpow_intCast, Real.rpow_two]
  rw [hsq, ← Real.rpow_mul habs_pos.le, Real.rpow_def_of_pos habs_pos]
  congr 1
  ring

private lemma orbTerm_unitPow_mul (k : Fin (NumberField.Units.rank F) → ℤ)
    (α : NumberField.RingOfIntegers F) (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ)) :
    orbTerm F ((unitPow F k : NumberField.RingOfIntegers F) * α) p =
      orbTerm F α (p.1, p.2 + fun j => (k j : ℝ)) := by
  unfold orbTerm
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul,
    ← NumberField.RingOfIntegers.coe_eq_algebraMap, ← NumberField.RingOfIntegers.coe_eq_algebraMap,
    map_mul, mul_pow, realEmb_unitPow_sq F k i, ← mul_assoc, ← Real.exp_add]
  congr 2
  rw [logCoordEquiv_apply, logCoordEquiv_apply]
  simp only [logCoordMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Bijection between nonzero `ℤ`-coordinate vectors and nonzero elements of an integral ideal `J`. -/
private noncomputable def idealZBasisEquiv (J : (Ideal (NumberField.RingOfIntegers F))⁰) :
    {m : Fin (Module.finrank ℚ F) → ℤ // m ≠ 0} ≃
      {α : NumberField.RingOfIntegers F // α ∈ J.1 ∧ α ≠ 0} where
  toFun m :=
    ⟨((idealZBasis F J).equivFun.symm m.1 : NumberField.RingOfIntegers F),
      ((idealZBasis F J).equivFun.symm m.1).2,
      fun h0 => m.2 (by
        have h1 : (idealZBasis F J).equivFun.symm m.1 = 0 := Subtype.ext h0
        have h2 := congrArg (idealZBasis F J).equivFun h1
        rw [LinearEquiv.apply_symm_apply, map_zero] at h2
        exact h2)⟩
  invFun α :=
    ⟨(idealZBasis F J).equivFun ⟨α.1, α.2.1⟩,
      fun h0 => α.2.2 (by
        have h1 := congrArg (idealZBasis F J).equivFun.symm h0
        rw [LinearEquiv.symm_apply_apply, map_zero] at h1
        exact congrArg Subtype.val h1)⟩
  left_inv m := Subtype.ext ((idealZBasis F J).equivFun.apply_symm_apply m.1)
  right_inv α := by
    apply Subtype.ext
    exact congrArg (Subtype.val : J.1 → NumberField.RingOfIntegers F)
      ((idealZBasis F J).equivFun.symm_apply_apply ⟨α.1, α.2.1⟩)

private lemma idealMatrix_mulVec_eq_realEmb (J : (Ideal (NumberField.RingOfIntegers F))⁰)
    (m : {m : Fin (Module.finrank ℚ F) → ℤ // m ≠ 0}) (i : Fin (Module.finrank ℚ F)) :
    (idealMatrix F J).mulVec (fun j => (m.1 j : ℝ)) i =
      realEmb F i ((idealZBasisEquiv F J m).1 : F) := by
  have hsum : ((idealZBasisEquiv F J m).1 : NumberField.RingOfIntegers F) =
      ∑ j : Fin (Module.finrank ℚ F),
        (m.1 j : NumberField.RingOfIntegers F) * (idealZBasis F J j : NumberField.RingOfIntegers F) := by
    change (((idealZBasis F J).equivFun.symm m.1 : J.1) : NumberField.RingOfIntegers F) = _
    rw [Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [zsmul_eq_mul]
  rw [hsum, NumberField.RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum]
  simp only [Matrix.mulVec, dotProduct, idealMatrix, Matrix.of_apply, map_mul, map_intCast,
    ← NumberField.RingOfIntegers.coe_eq_algebraMap]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma thetaTerm_idealMatrix_eq_orbTerm (J : (Ideal (NumberField.RingOfIntegers F))⁰)
    (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ))
    (m : {m : Fin (Module.finrank ℚ F) → ℤ // m ≠ 0}) :
    thetaTerm F (idealMatrix F J) 1 p m.1 = orbTerm F (idealZBasisEquiv F J m).1 p := by
  unfold thetaTerm orbTerm
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [idealMatrix_mulVec_eq_realEmb F J m i, logCoordEquiv_apply]
  simp only [logCoordMap, LinearMap.coe_mk, AddHom.coe_mk, one_mul]

/-- Nonzero integral ideals in the class inverse to `ClassGroup.mk0 J`. -/
private abbrev ClassIdeals (J : (Ideal (NumberField.RingOfIntegers F))⁰) : Type :=
  {I : (Ideal (NumberField.RingOfIntegers F))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹}

omit [NumberField.IsTotallyReal F] in
private lemma exists_repGen (J : (Ideal (NumberField.RingOfIntegers F))⁰) (I : ClassIdeals F J) :
    ∃ α : NumberField.RingOfIntegers F, α ≠ 0 ∧ J.1 * I.1.1 = Ideal.span {α} := by
  obtain ⟨α, hα, hspan⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp I.2
  exact ⟨α, hα, by simpa [mul_comm] using hspan⟩

/-- Chosen generator `α_I ∈ J` with `J * I = (α_I)`. -/
private noncomputable def repGen (J : (Ideal (NumberField.RingOfIntegers F))⁰)
    (I : ClassIdeals F J) : NumberField.RingOfIntegers F :=
  Classical.choose (exists_repGen F J I)

omit [NumberField.IsTotallyReal F] in
private lemma repGen_ne_zero (J : (Ideal (NumberField.RingOfIntegers F))⁰) (I : ClassIdeals F J) :
    repGen F J I ≠ 0 :=
  (Classical.choose_spec (exists_repGen F J I)).1

omit [NumberField.IsTotallyReal F] in
private lemma repGen_span (J : (Ideal (NumberField.RingOfIntegers F))⁰) (I : ClassIdeals F J) :
    J.1 * I.1.1 = Ideal.span {repGen F J I} :=
  (Classical.choose_spec (exists_repGen F J I)).2

omit [NumberField.IsTotallyReal F] in
private lemma repGen_mem (J : (Ideal (NumberField.RingOfIntegers F))⁰) (I : ClassIdeals F J) :
    repGen F J I ∈ J.1 := by
  have hle : Ideal.span {repGen F J I} ≤ J.1 := by
    rw [← repGen_span F J I]
    exact Ideal.mul_le_left
  exact (Ideal.span_singleton_le_iff_mem J.1).mp hle

omit [NumberField.IsTotallyReal F] in
private lemma repGen_norm_natAbs (J : (Ideal (NumberField.RingOfIntegers F))⁰)
    (I : ClassIdeals F J) :
    (Algebra.norm ℤ (repGen F J I)).natAbs = Ideal.absNorm J.1 * Ideal.absNorm I.1.1 := by
  have hspan_norm : Ideal.absNorm (Ideal.span ({repGen F J I} : Set (NumberField.RingOfIntegers F))) =
      (Algebra.norm ℤ (repGen F J I)).natAbs :=
    Ideal.absNorm_span_singleton (repGen F J I)
  rw [← hspan_norm, ← repGen_span F J I, map_mul]

/-- Underlying map for the unit-orbit bijection `ClassIdeals J × Bool × (Fin r → ℤ) → (J \ {0})`. -/
private noncomputable def orbitEquivFun (J : (Ideal (NumberField.RingOfIntegers F))⁰)
    (q : ClassIdeals F J × Bool × (Fin (NumberField.Units.rank F) → ℤ)) :
    {α : NumberField.RingOfIntegers F // α ∈ J.1 ∧ α ≠ 0} :=
  let u : (NumberField.RingOfIntegers F)ˣ := (if q.2.1 then 1 else -1) * unitPow F q.2.2
  ⟨(u : NumberField.RingOfIntegers F) * repGen F J q.1,
    J.1.mul_mem_left _ (repGen_mem F J q.1),
    mul_ne_zero (Units.ne_zero u) (repGen_ne_zero F J q.1)⟩

/-- Unit-orbit bijection `ClassIdeals J × Bool × (Fin r → ℤ) ≃ (J \ {0})`. -/
private noncomputable def orbitEquiv (J : (Ideal (NumberField.RingOfIntegers F))⁰) :
    ClassIdeals F J × Bool × (Fin (NumberField.Units.rank F) → ℤ) ≃
      {α : NumberField.RingOfIntegers F // α ∈ J.1 ∧ α ≠ 0} := by
  classical
  have hbij : Function.Bijective (orbitEquivFun F J) := by
    constructor
    · rintro ⟨I₁, b₁, k₁⟩ ⟨I₂, b₂, k₂⟩ h
      have hval : (((if b₁ then (1 : (NumberField.RingOfIntegers F)ˣ) else -1) * unitPow F k₁ :
            NumberField.RingOfIntegers F) * repGen F J I₁) =
          (((if b₂ then (1 : (NumberField.RingOfIntegers F)ˣ) else -1) * unitPow F k₂ :
            NumberField.RingOfIntegers F) * repGen F J I₂) := congrArg Subtype.val h
      have hspan : Ideal.span {repGen F J I₁} = Ideal.span {repGen F J I₂} := by
        rw [Ideal.span_singleton_eq_span_singleton]
        let u₁ : (NumberField.RingOfIntegers F)ˣ :=
          (if b₁ then 1 else -1) * unitPow F k₁
        let u₂ : (NumberField.RingOfIntegers F)ˣ :=
          (if b₂ then 1 else -1) * unitPow F k₂
        have hu12 : (u₁ : NumberField.RingOfIntegers F) * repGen F J I₁ =
            (u₂ : NumberField.RingOfIntegers F) * repGen F J I₂ := by
          simp only [u₁, u₂, Units.val_mul]
          exact hval
        refine ⟨u₂⁻¹ * u₁, ?_⟩
        calc repGen F J I₁ * ((u₂⁻¹ * u₁ : (NumberField.RingOfIntegers F)ˣ) : NumberField.RingOfIntegers F)
            = ((u₂⁻¹ : (NumberField.RingOfIntegers F)ˣ) : NumberField.RingOfIntegers F) *
                ((u₁ : NumberField.RingOfIntegers F) * repGen F J I₁) := by
                rw [Units.val_mul]; ring
          _ = ((u₂⁻¹ : (NumberField.RingOfIntegers F)ˣ) : NumberField.RingOfIntegers F) *
                ((u₂ : NumberField.RingOfIntegers F) * repGen F J I₂) := by
                rw [hu12]
          _ = repGen F J I₂ := by
                rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have hI : I₁ = I₂ := by
        apply Subtype.ext
        apply Subtype.ext
        have hmul : J.1 * I₁.1.1 = J.1 * I₂.1.1 := by
          rw [repGen_span F J I₁, repGen_span F J I₂, hspan]
        exact mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero J) hmul
      subst hI
      have hu_eq : (if b₁ then (1 : (NumberField.RingOfIntegers F)ˣ) else -1) * unitPow F k₁ =
          (if b₂ then (1 : (NumberField.RingOfIntegers F)ˣ) else -1) * unitPow F k₂ := by
        apply Units.ext
        exact mul_right_cancel₀ (repGen_ne_zero F J I₁) hval
      let ζ₁ : NumberField.Units.torsion F :=
        ⟨if b₁ then 1 else -1, (mem_torsion_iff_eq_one_or_neg_one F _).mpr (by cases b₁ <;> simp)⟩
      let ζ₂ : NumberField.Units.torsion F :=
        ⟨if b₂ then 1 else -1, (mem_torsion_iff_eq_one_or_neg_one F _).mpr (by cases b₂ <;> simp)⟩
      have huniq := (NumberField.Units.exist_unique_eq_mul_prod F
        ((if b₁ then (1 : (NumberField.RingOfIntegers F)ˣ) else -1) * unitPow F k₁)).unique
        (y₁ := (ζ₁, k₁)) (y₂ := (ζ₂, k₂)) rfl hu_eq
      have hk : k₁ = k₂ := congrArg Prod.snd huniq
      have hζ : (ζ₁ : (NumberField.RingOfIntegers F)ˣ) = (ζ₂ : (NumberField.RingOfIntegers F)ˣ) :=
        congrArg (fun p => (p.1 : (NumberField.RingOfIntegers F)ˣ)) huniq
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · exfalso
          have h1 : (-1 : NumberField.RingOfIntegers F) = 1 := congrArg Units.val hζ
          have h2 : (-1 : F) = 1 := by
            simpa using congrArg (algebraMap (NumberField.RingOfIntegers F) F) h1
          exact two_ne_zero (by linear_combination -h2 : (2 : F) = 0)
        · exfalso
          have h1 : (1 : NumberField.RingOfIntegers F) = -1 := congrArg Units.val hζ
          have h2 : (1 : F) = -1 := by
            simpa using congrArg (algebraMap (NumberField.RingOfIntegers F) F) h1
          exact two_ne_zero (by linear_combination h2 : (2 : F) = 0)
        · rfl
      rw [hb, hk]
    · rintro ⟨α, hαJ, hα0⟩
      obtain ⟨I₀, hmul⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J.1).mpr hαJ)
      have hI₀ : I₀ ≠ 0 := by
        intro h0
        rw [h0, mul_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hmul
        exact hα0 hmul
      let Isub : (Ideal (NumberField.RingOfIntegers F))⁰ :=
        ⟨I₀, mem_nonZeroDivisors_iff_ne_zero.mpr hI₀⟩
      have hclass : ClassGroup.mk0 Isub = (ClassGroup.mk0 J)⁻¹ := by
        exact ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨α, hα0, by rw [mul_comm]; exact hmul.symm⟩
      let I : ClassIdeals F J := ⟨Isub, hclass⟩
      have hspan : Ideal.span {repGen F J I} = Ideal.span {α} := by
        rw [← repGen_span F J I]
        exact hmul.symm
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
      obtain ⟨⟨⟨ζ, hζ⟩, k⟩, huk, _⟩ := NumberField.Units.exist_unique_eq_mul_prod F u
      rcases (mem_torsion_iff_eq_one_or_neg_one F ζ).mp hζ with rfl | rfl
      · refine ⟨(I, true, k), Subtype.ext ?_⟩
        change ((((1 : (NumberField.RingOfIntegers F)ˣ) * unitPow F k :
          (NumberField.RingOfIntegers F)ˣ) : NumberField.RingOfIntegers F) * repGen F J I) = α
        rw [show (1 : (NumberField.RingOfIntegers F)ˣ) * unitPow F k = u from huk.symm, mul_comm, hu]
      · refine ⟨(I, false, k), Subtype.ext ?_⟩
        change ((((-1 : (NumberField.RingOfIntegers F)ˣ) * unitPow F k :
          (NumberField.RingOfIntegers F)ˣ) : NumberField.RingOfIntegers F) * repGen F J I) = α
        rw [show (-1 : (NumberField.RingOfIntegers F)ˣ) * unitPow F k = u from huk.symm, mul_comm, hu]
  exact Equiv.ofBijective (orbitEquivFun F J) hbij

private lemma orbitEquiv_apply (J : (Ideal (NumberField.RingOfIntegers F))⁰)
    (q : ClassIdeals F J × Bool × (Fin (NumberField.Units.rank F) → ℤ)) :
    (orbitEquiv F J q).1 =
      (((if q.2.1 then (1 : (NumberField.RingOfIntegers F)ˣ) else -1) * unitPow F q.2.2 :
        NumberField.RingOfIntegers F) * repGen F J q.1) := by
  unfold orbitEquiv
  exact congrArg Subtype.val (Equiv.ofBijective_apply (orbitEquivFun F J) _ q)

private lemma countable_classIdeals (J : (Ideal (NumberField.RingOfIntegers F))⁰) :
    Countable (ClassIdeals F J) := by
  let e := (idealZBasisEquiv F J).trans (orbitEquiv F J).symm
  have : Countable (ClassIdeals F J × Bool × (Fin (NumberField.Units.rank F) → ℤ)) :=
    e.symm.injective.countable
  exact Function.Injective.countable
    (f := fun I : ClassIdeals F J => (I, true, (0 : Fin (NumberField.Units.rank F) → ℤ)))
    (fun _ _ h => congrArg Prod.fst h)

private lemma thetaZero_eq_tsum_orbit (J : (Ideal (NumberField.RingOfIntegers F))⁰)
    (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ)) :
    thetaZero F (idealMatrix F J) 1 p =
      ∑' q : ClassIdeals F J × Bool × (Fin (NumberField.Units.rank F) → ℤ),
        orbTerm F (repGen F J q.1) (p.1, p.2 + fun j => (q.2.2 j : ℝ)) := by
  unfold thetaZero
  let e := (idealZBasisEquiv F J).trans (orbitEquiv F J).symm
  rw [← e.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [thetaTerm_idealMatrix_eq_orbTerm F J p m]
  set q := e m
  have hα : (idealZBasisEquiv F J m).1 = (orbitEquiv F J q).1 := by
    simp [q, e]
  rw [hα, orbitEquiv_apply F J q]
  cases hb : q.2.1
  · simp only [Bool.false_eq_true, ↓reduceIte, Units.val_neg, Units.val_one,
      neg_mul, one_mul, orbTerm_neg]
    exact orbTerm_unitPow_mul F q.2.2 (repGen F J q.1) p
  · simp only [↓reduceIte, Units.val_one, one_mul]
    exact orbTerm_unitPow_mul F q.2.2 (repGen F J q.1) p

/-- Full-line integral `w ∈ ℝ` of `thetaZero` over `ℝ × unitBox F` equals the meromorphic RHS. -/
private lemma integral_thetaZero_univ (J : (Ideal (NumberField.RingOfIntegers F))⁰)
    {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun p : ℝ × (Fin (NumberField.Units.rank F) → ℝ) =>
      (thetaZero F (idealMatrix F J) 1 p : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ)))
      (Set.univ ×ˢ unitBox F) volume ∧
    ∫ p in Set.univ ×ˢ unitBox F,
      (thetaZero F (idealMatrix F J) 1 p : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ)) =
      mellinPos F (idealMatrix F J) 1 s +
      ((|(idealMatrix F J).det|⁻¹ : ℝ) : ℂ) *
        mellinPos F (Matrix.transpose (idealMatrix F J)⁻¹) (-1) (1 - s) +
      ((|(idealMatrix F J).det|⁻¹ : ℝ) : ℂ) * (2 / (s - 1)) - 2 / s := by
  have hpos := integrableOn_mellinPos_integrand F (idealMatrix F J) (idealMatrix_det_ne_zero F J) 1 s
  obtain ⟨hneg, hneg_eq⟩ := integral_thetaZero_Iio F J hs
  have hunion : (Set.Ici (0 : ℝ) ×ˢ unitBox F) ∪ (Set.Iio (0 : ℝ) ×ˢ unitBox F) =
      Set.univ ×ˢ unitBox F := by
    ext ⟨w, y⟩
    simp only [Set.mem_union, Set.mem_prod, Set.mem_Ici, Set.mem_Iio, Set.mem_univ, true_and]
    constructor
    · rintro (⟨_, hy⟩ | ⟨_, hy⟩) <;> exact hy
    · intro hy
      rcases le_or_gt 0 w with hw | hw
      · exact Or.inl ⟨hw, hy⟩
      · exact Or.inr ⟨hw, hy⟩
  have hdisj : Disjoint (Set.Ici (0 : ℝ) ×ˢ unitBox F) (Set.Iio (0 : ℝ) ×ˢ unitBox F) := by
    rw [Set.disjoint_left]
    rintro ⟨w, y⟩ ⟨hw1, _⟩ ⟨hw2, _⟩
    exact not_lt_of_ge (Set.mem_Ici.mp hw1) (Set.mem_Iio.mp hw2)
  refine ⟨?_, ?_⟩
  · rw [← hunion]
    exact hpos.union hneg
  · rw [← hunion, MeasureTheory.setIntegral_union hdisj (measurableSet_Iio.prod (measurableSet_unitBox F))
      hpos hneg, hneg_eq]
    simp only [mellinPos]
    ring

/-- Unfolding a single nonzero ideal's unit-orbit integral over `ℝ × unitBox F` to `ℝ × ℝ^r`. -/
private lemma tsum_integral_orbTerm_translate {α : NumberField.RingOfIntegers F} (hα : α ≠ 0)
    {s : ℂ} (hs : 0 < s.re) :
    ∑' k : Fin (NumberField.Units.rank F) → ℤ,
      ∫ p in Set.univ ×ˢ unitBox F,
        (orbTerm F α (p.1, p.2 + fun j => (k j : ℝ)) : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ)) =
      ((logCoordDet F)⁻¹ : ℝ) •
        (Complex.Gammaℝ s ^ Module.finrank ℚ F *
          (((Algebra.norm ℤ α).natAbs : ℕ) : ℂ) ^ (-s)) := by
  let f : ℝ × (Fin (NumberField.Units.rank F) → ℝ) → ℂ := fun p =>
    (orbTerm F α p : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ))
  have hf_meas : Measurable f :=
    (Complex.measurable_ofReal.comp (measurable_orbTerm F α)).mul
      (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst)))
  have hf_int : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have hnorm : ∀ p : ℝ × (Fin (NumberField.Units.rank F) → ℝ),
        ‖f p‖ₑ = ENNReal.ofReal (Real.exp (-(Real.pi * ∑ i : Fin (Module.finrank ℚ F),
          Real.exp (logCoordEquiv F p i) * (realEmb F i (α : F)) ^ 2) + (s.re / 2) * p.1)) := by
      intro p
      have hre : ((s / 2) * (p.1 : ℂ)).re = (s.re / 2) * p.1 := by
        simp [Complex.mul_re, Complex.div_ofNat_re]
      rw [← ofReal_norm]
      congr 1
      simp only [f, orbTerm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_exp, hre, Real.exp_add]
    simp_rw [HasFiniteIntegral, hnorm]
    rw [lintegral_orbit_eval F hα hs]
    exact ENNReal.ofReal_lt_top
  let S : (Fin (NumberField.Units.rank F) → ℤ) → Set (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) :=
    fun k => Set.univ ×ˢ ((fun y : Fin (NumberField.Units.rank F) → ℝ =>
      y + fun j => (k j : ℝ)) '' unitBox F)
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k =>
    MeasurableSet.univ.prod ((Homeomorph.addRight (fun j => (k j : ℝ))).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_unitBox F))
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨w, y⟩ ⟨_, hy1⟩ ⟨_, hy2⟩
    exact Set.disjoint_left.mp (unitBox_pairwise_disjoint F hne) hy1 hy2
  have hS_union : (⋃ k, S k) = Set.univ := by
    ext ⟨w, y⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_prod, true_and]
    have hy : y ∈ ⋃ k : Fin (NumberField.Units.rank F) → ℤ,
        (fun z => z + fun j => (k j : ℝ)) '' unitBox F := by
      rw [unitBox_iUnion_translates F]; trivial
    simpa [Set.mem_iUnion] using hy
  have hshift : ∀ k : Fin (NumberField.Units.rank F) → ℤ,
      ∫ p in Set.univ ×ˢ unitBox F,
          (orbTerm F α (p.1, p.2 + fun j => (k j : ℝ)) : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ)) =
        ∫ p in S k, f p := by
    intro k
    let τ : ℝ × (Fin (NumberField.Units.rank F) → ℝ) →
        ℝ × (Fin (NumberField.Units.rank F) → ℝ) :=
      Prod.map id (fun y => y + fun j => (k j : ℝ))
    have hτ_mp : MeasurePreserving τ volume volume :=
      (MeasurePreserving.id (volume : Measure ℝ)).prod
        (MeasureTheory.measurePreserving_add_right volume (fun j => (k j : ℝ)))
    have hτ_emb : MeasurableEmbedding τ :=
      ((Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight (fun j => (k j : ℝ)))).measurableEmbedding
    have hpre : τ ⁻¹' S k = Set.univ ×ˢ unitBox F := by
      ext ⟨w, y⟩
      simp only [Set.mem_preimage, S, τ, Prod.map_apply, id_eq, Set.mem_prod, Set.mem_univ,
        true_and, Set.mem_image]
      constructor
      · rintro ⟨z, hz, hzy⟩
        have h1 : z = y := add_right_cancel hzy
        rwa [← h1]
      · intro hy
        exact ⟨y, hy, rfl⟩
    rw [← hτ_mp.setIntegral_preimage_emb hτ_emb f (S k), hpre]
    rfl
  simp_rw [hshift]
  have hiu := MeasureTheory.integral_iUnion hS_meas hS_disj (by rw [hS_union]; exact hf_int.integrableOn)
  rw [← hiu, hS_union, MeasureTheory.setIntegral_univ]
  exact integral_orbit_eval F hα hs

private lemma summable_orbTerm_orbit (J : (Ideal (NumberField.RingOfIntegers F))⁰)
    (p : ℝ × (Fin (NumberField.Units.rank F) → ℝ)) :
    Summable (fun q : ClassIdeals F J × Bool × (Fin (NumberField.Units.rank F) → ℤ) =>
      orbTerm F (repGen F J q.1) (p.1, p.2 + fun j => (q.2.2 j : ℝ))) := by
  let e := (idealZBasisEquiv F J).trans (orbitEquiv F J).symm
  have h1 : Summable (fun m : {m : Fin (Module.finrank ℚ F) → ℤ // m ≠ 0} =>
      thetaTerm F (idealMatrix F J) 1 p m.1) :=
    (summable_thetaTerm F (idealMatrix F J) (idealMatrix_det_ne_zero F J) 1 p).subtype _
  have h2 : Summable (fun q : ClassIdeals F J × Bool × (Fin (NumberField.Units.rank F) → ℤ) =>
      thetaTerm F (idealMatrix F J) 1 p (e.symm q).1) :=
    h1.comp_injective e.symm.injective
  refine h2.congr fun q => ?_
  have hm := thetaTerm_idealMatrix_eq_orbTerm F J p (e.symm q)
  have hα : (idealZBasisEquiv F J (e.symm q)).1 = (orbitEquiv F J q).1 := by
    simp [e]
  rw [hm, hα, orbitEquiv_apply F J q]
  cases hb : q.2.1
  · simp only [Bool.false_eq_true, ↓reduceIte, Units.val_neg, Units.val_one,
      neg_mul, one_mul, orbTerm_neg]
    exact orbTerm_unitPow_mul F q.2.2 (repGen F J q.1) p
  · simp only [↓reduceIte, Units.val_one, one_mul]
    exact orbTerm_unitPow_mul F q.2.2 (repGen F J q.1) p

private lemma integral_thetaZero_eq_tsum_orbit (J : (Ideal (NumberField.RingOfIntegers F))⁰)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun q : ClassIdeals F J × Bool × (Fin (NumberField.Units.rank F) → ℤ) =>
      ∫ p in (Set.univ : Set ℝ) ×ˢ unitBox F,
        (orbTerm F (repGen F J q.1) (p.1, p.2 + fun j => (q.2.2 j : ℝ)) : ℂ) *
          Complex.exp ((s / 2) * (p.1 : ℂ))) ∧
    ∫ p in (Set.univ : Set ℝ) ×ˢ unitBox F,
      (thetaZero F (idealMatrix F J) 1 p : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ)) =
      ∑' q : ClassIdeals F J × Bool × (Fin (NumberField.Units.rank F) → ℤ),
        ∫ p in (Set.univ : Set ℝ) ×ˢ unitBox F,
          (orbTerm F (repGen F J q.1) (p.1, p.2 + fun j => (q.2.2 j : ℝ)) : ℂ) *
            Complex.exp ((s / 2) * (p.1 : ℂ)) := by
  have : Countable (ClassIdeals F J) := countable_classIdeals F J
  have hint_univ := (integral_thetaZero_univ F J hs).1
  let μ : Measure (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) :=
    volume.restrict ((Set.univ : Set ℝ) ×ˢ unitBox F)
  let Q := ClassIdeals F J × Bool × (Fin (NumberField.Units.rank F) → ℤ)
  let g : Q → (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) → ℂ := fun q p =>
    (orbTerm F (repGen F J q.1) (p.1, p.2 + fun j => (q.2.2 j : ℝ)) : ℂ) *
      Complex.exp ((s / 2) * (p.1 : ℂ))
  have hg_meas : ∀ q : Q, Measurable (g q) := fun q => by
    have hshift_m : Measurable (fun p : ℝ × (Fin (NumberField.Units.rank F) → ℝ) =>
        (p.1, p.2 + fun j => (q.2.2 j : ℝ))) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    exact (Complex.measurable_ofReal.comp ((measurable_orbTerm F (repGen F J q.1)).comp hshift_m)).mul
      (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst)))
  have hnorm_sum : ∀ p : ℝ × (Fin (NumberField.Units.rank F) → ℝ),
      (∑' q : Q, ‖g q p‖ₑ) =
        ‖(thetaZero F (idealMatrix F J) 1 p : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ))‖ₑ := by
    intro p
    have hre : ((s / 2) * (p.1 : ℂ)).re = (s.re / 2) * p.1 := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have hterm : ∀ q : Q, ‖g q p‖ₑ =
        ENNReal.ofReal (orbTerm F (repGen F J q.1) (p.1, p.2 + fun j => (q.2.2 j : ℝ)) *
          Real.exp ((s.re / 2) * p.1)) := fun q => by
      rw [← ofReal_norm]
      congr 1
      simp only [g, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (orbTerm_nonneg F _ _), Complex.norm_exp, hre]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun q => mul_nonneg (orbTerm_nonneg F _ _) (Real.exp_nonneg _))
      ((summable_orbTerm_orbit F J p).mul_right _),
      tsum_mul_right, ← thetaZero_eq_tsum_orbit F J p, ← ofReal_norm]
    congr 1
    simp only [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (thetaZero_nonneg F _ _ _), Complex.norm_exp, hre]
  have hfin_tsum : (∑' q : Q, ∫⁻ p, ‖g q p‖ₑ ∂μ) ≠ ⊤ := by
    rw [← MeasureTheory.lintegral_tsum (fun q => (hg_meas q).enorm.aemeasurable)]
    simp_rw [hnorm_sum]
    exact hint_univ.2.ne
  have hq_norm_sum : Summable (fun q : Q => ‖∫ p, g q p ∂μ‖) := by
    have htoReal : Summable (fun q : Q => (∫⁻ p, ‖g q p‖ₑ ∂μ).toReal) :=
      ENNReal.summable_toReal hfin_tsum
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) htoReal
    have hq_fin : ∫⁻ p, ‖g q p‖ₑ ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_tsum (ENNReal.le_tsum q)
    have hq_int : Integrable (g q) μ := ⟨(hg_meas q).aestronglyMeasurable, lt_top_iff_ne_top.mpr hq_fin⟩
    calc ‖∫ p, g q p ∂μ‖
        ≤ ∫ p, ‖g q p‖ ∂μ := MeasureTheory.norm_integral_le_integral_norm _
      _ = (∫⁻ p, ‖g q p‖ₑ ∂μ).toReal := by
          rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            hq_int.norm.aestronglyMeasurable]
          congr 1
          exact MeasureTheory.lintegral_congr fun p => ofReal_norm (g q p)
  refine ⟨hq_norm_sum.of_norm, ?_⟩
  have hpointwise : ∀ p : ℝ × (Fin (NumberField.Units.rank F) → ℝ),
      (thetaZero F (idealMatrix F J) 1 p : ℂ) * Complex.exp ((s / 2) * (p.1 : ℂ)) =
        ∑' q : Q, g q p := fun p => by
    rw [thetaZero_eq_tsum_orbit F J p, Complex.ofReal_tsum, ← tsum_mul_right]
  simp_rw [hpointwise]
  exact MeasureTheory.integral_tsum (fun q => (hg_meas q).aestronglyMeasurable) hfin_tsum

/-- Hecke's partial zeta identity on `1 < s.re` for an ideal class represented by `J⁻¹`. -/
private lemma hecke_partial_zeta_identity (J : (Ideal (NumberField.RingOfIntegers F))⁰)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : ClassIdeals F J => ((Ideal.absNorm I.1.1 : ℕ) : ℂ) ^ (-s)) ∧
    (2 * ((logCoordDet F)⁻¹ : ℂ) * Complex.Gammaℝ s ^ Module.finrank ℚ F *
        ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s)) *
      (∑' I : ClassIdeals F J, ((Ideal.absNorm I.1.1 : ℕ) : ℂ) ^ (-s)) =
      mellinPos F (idealMatrix F J) 1 s +
      ((|(idealMatrix F J).det|⁻¹ : ℝ) : ℂ) *
        mellinPos F (Matrix.transpose (idealMatrix F J)⁻¹) (-1) (1 - s) +
      ((|(idealMatrix F J).det|⁻¹ : ℝ) : ℂ) * (2 / (s - 1)) - 2 / s := by
  have hs0 : 0 < s.re := by linarith
  have huniv_eq := (integral_thetaZero_univ F J hs).2
  obtain ⟨hq_sum, htsum_eq⟩ := integral_thetaZero_eq_tsum_orbit F J hs
  let μ : Measure (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) :=
    volume.restrict ((Set.univ : Set ℝ) ×ˢ unitBox F)
  let Q := ClassIdeals F J × Bool × (Fin (NumberField.Units.rank F) → ℤ)
  let g : Q → (ℝ × (Fin (NumberField.Units.rank F) → ℝ)) → ℂ := fun q p =>
    (orbTerm F (repGen F J q.1) (p.1, p.2 + fun j => (q.2.2 j : ℝ)) : ℂ) *
      Complex.exp ((s / 2) * (p.1 : ℂ))
  have hsplit1 : (∑' q : Q, ∫ p, g q p ∂μ) =
      ∑' I : ClassIdeals F J, ∑' bk : Bool × (Fin (NumberField.Units.rank F) → ℤ),
        ∫ p, g (I, bk) p ∂μ :=
    hq_sum.tsum_prod' fun I => hq_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  have hinner_bk : ∀ I : ClassIdeals F J,
      (∑' bk : Bool × (Fin (NumberField.Units.rank F) → ℤ), ∫ p, g (I, bk) p ∂μ) =
        2 * (((logCoordDet F)⁻¹ : ℂ) *
          (Complex.Gammaℝ s ^ Module.finrank ℚ F *
            (((Algebra.norm ℤ (repGen F J I)).natAbs : ℕ) : ℂ) ^ (-s))) := by
    intro I
    have hbk_sum : Summable (fun bk : Bool × (Fin (NumberField.Units.rank F) → ℤ) =>
        ∫ p, g (I, bk) p ∂μ) :=
      hq_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
    rw [hbk_sum.tsum_prod' (fun b => hbk_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
    have hconst : ∀ b : Bool,
        (∑' k : Fin (NumberField.Units.rank F) → ℤ, ∫ p, g (I, b, k) p ∂μ) =
          ((logCoordDet F)⁻¹ : ℂ) *
            (Complex.Gammaℝ s ^ Module.finrank ℚ F *
              (((Algebra.norm ℤ (repGen F J I)).natAbs : ℕ) : ℂ) ^ (-s)) := fun _ => by
      have h := tsum_integral_orbTerm_translate F (repGen_ne_zero F J I) hs0
      simpa [g, μ, Complex.real_smul] using h
    simp_rw [hconst]
    rw [tsum_fintype, Fintype.sum_bool]
    ring
  have hnorm_factor : ∀ I : ClassIdeals F J,
      (((Algebra.norm ℤ (repGen F J I)).natAbs : ℕ) : ℂ) ^ (-s) =
        ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s) * ((Ideal.absNorm I.1.1 : ℕ) : ℂ) ^ (-s) := by
    intro I
    rw [repGen_norm_natAbs F J I, Nat.cast_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hC_ne : (2 * ((logCoordDet F)⁻¹ : ℂ) * Complex.Gammaℝ s ^ Module.finrank ℚ F *
      ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s)) ≠ 0 := by
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hd : ((logCoordDet F)⁻¹ : ℂ) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (logCoordDet_pos F).ne')
    have hgam : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
    have hJ : ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne')]
      exact Complex.exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hd) (pow_ne_zero _ hgam)) hJ
  have hI_sum_scaled : Summable (fun I : ClassIdeals F J =>
      (2 * ((logCoordDet F)⁻¹ : ℂ) * Complex.Gammaℝ s ^ Module.finrank ℚ F *
        ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s)) *
      ((Ideal.absNorm I.1.1 : ℕ) : ℂ) ^ (-s)) := by
    have h1 := hq_sum.prod
    refine h1.congr fun I => ?_
    rw [hinner_bk I, hnorm_factor I]
    ring
  have hI_sum : Summable (fun I : ClassIdeals F J => ((Ideal.absNorm I.1.1 : ℕ) : ℂ) ^ (-s)) := by
    have h1 := hI_sum_scaled.mul_left
      (2 * ((logCoordDet F)⁻¹ : ℂ) * Complex.Gammaℝ s ^ Module.finrank ℚ F *
        ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s))⁻¹
    exact h1.congr fun I => by rw [← mul_assoc, inv_mul_cancel₀ hC_ne, one_mul]
  refine ⟨hI_sum, ?_⟩
  rw [← huniv_eq, htsum_eq, hsplit1]
  simp_rw [hinner_bk, hnorm_factor]
  rw [← tsum_mul_left]
  refine tsum_congr fun I => by ring

/-- Holomorphic continuation of the partial Dedekind zeta function of ideal class `J⁻¹` to `ℂ \ {1}`. -/
private noncomputable def partialZetaCont (J : (Ideal (NumberField.RingOfIntegers F))⁰) (s : ℂ) : ℂ :=
  ((logCoordDet F / 2 : ℝ) : ℂ) * ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ s *
    ((Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F * mellinPos F (idealMatrix F J) 1 s +
     (Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F * ((|(idealMatrix F J).det|⁻¹ : ℝ) : ℂ) *
       mellinPos F (Matrix.transpose (idealMatrix F J)⁻¹) (-1) (1 - s) +
     (Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F * ((|(idealMatrix F J).det|⁻¹ : ℝ) : ℂ) *
       (2 / (s - 1)) -
     (Complex.Gammaℝ s)⁻¹ ^ (Module.finrank ℚ F - 1) * invGammaℝDslope s * 2)

private lemma differentiableOn_partialZetaCont (J : (Ideal (NumberField.RingOfIntegers F))⁰) :
    DifferentiableOn ℂ (partialZetaCont F J) ({1} : Set ℂ)ᶜ := by
  let A := idealMatrix F J
  let B := Matrix.transpose A⁻¹
  have hA : A.det ≠ 0 := idealMatrix_det_ne_zero F J
  have hB : B.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hA
  have hJ_ne : ((Ideal.absNorm J.1 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne'
  have hcpow : Differentiable ℂ (fun s : ℂ => ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ s) := by
    have heq : (fun s : ℂ => ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ s) =
        fun s : ℂ => Complex.exp (Complex.log ((Ideal.absNorm J.1 : ℕ) : ℂ) * s) := by
      ext s; exact Complex.cpow_def_of_ne_zero hJ_ne s
    rw [heq]
    exact Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)
  have hgam : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) :=
    Complex.differentiable_Gammaℝ_inv
  have hmp1 : Differentiable ℂ (mellinPos F A 1) :=
    differentiable_mellinPos F A hA 1
  have hmp2 : Differentiable ℂ (fun s : ℂ => mellinPos F B (-1) (1 - s)) :=
    (differentiable_mellinPos F B hB (-1)).comp ((differentiable_const (1 : ℂ)).sub differentiable_id)
  have hpole : DifferentiableOn ℂ (fun s : ℂ => (2 : ℂ) / (s - 1)) ({1} : Set ℂ)ᶜ := by
    refine DifferentiableOn.div (differentiableOn_const 2)
      (differentiableOn_id.sub (differentiableOn_const 1)) fun s hs => ?_
    exact sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs)
  have h1 : DifferentiableOn ℂ (fun s : ℂ =>
      ((logCoordDet F / 2 : ℝ) : ℂ) * ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ s) ({1} : Set ℂ)ᶜ :=
    (differentiableOn_const _).mul hcpow.differentiableOn
  have h2 : DifferentiableOn ℂ (fun s : ℂ =>
      (Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F * mellinPos F A 1 s) ({1} : Set ℂ)ᶜ :=
    (hgam.pow _).differentiableOn.mul hmp1.differentiableOn
  have h3 : DifferentiableOn ℂ (fun s : ℂ =>
      (Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F * ((|A.det|⁻¹ : ℝ) : ℂ) *
        mellinPos F B (-1) (1 - s)) ({1} : Set ℂ)ᶜ :=
    ((hgam.pow _).differentiableOn.mul (differentiableOn_const _)).mul hmp2.differentiableOn
  have h4 : DifferentiableOn ℂ (fun s : ℂ =>
      (Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F * ((|A.det|⁻¹ : ℝ) : ℂ) *
        (2 / (s - 1))) ({1} : Set ℂ)ᶜ :=
    ((hgam.pow _).differentiableOn.mul (differentiableOn_const _)).mul hpole
  have h5 : DifferentiableOn ℂ (fun s : ℂ =>
      (Complex.Gammaℝ s)⁻¹ ^ (Module.finrank ℚ F - 1) * invGammaℝDslope s * 2) ({1} : Set ℂ)ᶜ :=
    (((hgam.pow _).differentiableOn.mul differentiable_invGammaℝDslope.differentiableOn).mul
      (differentiableOn_const _))
  exact h1.mul (((h2.add h3).add h4).sub h5)

private lemma partialZetaCont_eq_tsum (J : (Ideal (NumberField.RingOfIntegers F))⁰)
    {s : ℂ} (hs : 1 < s.re) :
    partialZetaCont F J s =
      ∑' I : ClassIdeals F J, ((Ideal.absNorm I.1.1 : ℕ) : ℂ) ^ (-s) := by
  obtain ⟨_, hid⟩ := hecke_partial_zeta_identity F J hs
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
  have hre0 : 0 < s.re := by linarith
  have hgam : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre0
  have hd : (logCoordDet F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (logCoordDet_pos F).ne'
  have hJ_ne : ((Ideal.absNorm J.1 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne'
  have hJ_mul : ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ s * ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ hJ_ne, add_neg_cancel, Complex.cpow_zero]
  have hdslope : (Complex.Gammaℝ s)⁻¹ ^ (Module.finrank ℚ F - 1) * invGammaℝDslope s * 2 =
      (Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F * (2 / s) := by
    have hn : Module.finrank ℚ F - 1 + 1 = Module.finrank ℚ F :=
      Nat.sub_add_cancel Module.finrank_pos
    have hinv : invGammaℝDslope s = (Complex.Gammaℝ s)⁻¹ / s := by
      rw [eq_div_iff hs0, mul_comm]
      exact mul_invGammaℝDslope hs0
    rw [hinv]
    conv_rhs => rw [← hn, pow_succ]
    field_simp [hs0]
  unfold partialZetaCont
  rw [hdslope]
  have hfactor :
      ((Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F * mellinPos F (idealMatrix F J) 1 s +
       (Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F * ((|(idealMatrix F J).det|⁻¹ : ℝ) : ℂ) *
         mellinPos F (Matrix.transpose (idealMatrix F J)⁻¹) (-1) (1 - s) +
       (Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F * ((|(idealMatrix F J).det|⁻¹ : ℝ) : ℂ) *
         (2 / (s - 1)) -
       (Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F * (2 / s)) =
      (Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F *
        (mellinPos F (idealMatrix F J) 1 s +
         ((|(idealMatrix F J).det|⁻¹ : ℝ) : ℂ) *
           mellinPos F (Matrix.transpose (idealMatrix F J)⁻¹) (-1) (1 - s) +
         ((|(idealMatrix F J).det|⁻¹ : ℝ) : ℂ) * (2 / (s - 1)) - 2 / s) := by ring
  rw [hfactor, ← hid]
  have hgam_inv : (Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F *
      Complex.Gammaℝ s ^ Module.finrank ℚ F = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hgam, one_pow]
  have hlog : ((logCoordDet F / 2 : ℝ) : ℂ) * (2 * ((logCoordDet F)⁻¹ : ℂ)) = 1 := by
    push_cast
    field_simp [hd]
  calc ((logCoordDet F / 2 : ℝ) : ℂ) * ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ s *
        ((Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F *
          (2 * ((logCoordDet F)⁻¹ : ℂ) * Complex.Gammaℝ s ^ Module.finrank ℚ F *
              ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s) *
            ∑' I : ClassIdeals F J, ((Ideal.absNorm I.1.1 : ℕ) : ℂ) ^ (-s)))
      = (((logCoordDet F / 2 : ℝ) : ℂ) * (2 * ((logCoordDet F)⁻¹ : ℂ))) *
        (((Complex.Gammaℝ s)⁻¹ ^ Module.finrank ℚ F * Complex.Gammaℝ s ^ Module.finrank ℚ F)) *
        (((Ideal.absNorm J.1 : ℕ) : ℂ) ^ s * ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s)) *
        (∑' I : ClassIdeals F J, ((Ideal.absNorm I.1.1 : ℕ) : ℂ) ^ (-s)) := by ring
    _ = ∑' I : ClassIdeals F J, ((Ideal.absNorm I.1.1 : ℕ) : ℂ) ^ (-s) := by
        rw [hlog, hgam_inv, hJ_mul, one_mul, one_mul, one_mul]

/-- Representative integral ideal `J_C` with `ClassGroup.mk0 J_C = C⁻¹`. -/
private noncomputable def repIdeal (C : ClassGroup (NumberField.RingOfIntegers F)) :
    (Ideal (NumberField.RingOfIntegers F))⁰ :=
  Classical.choose (ClassGroup.mk0_surjective C⁻¹)

omit [NumberField.IsTotallyReal F] in
private lemma repIdeal_spec (C : ClassGroup (NumberField.RingOfIntegers F)) :
    ClassGroup.mk0 (repIdeal F C) = C⁻¹ :=
  Classical.choose_spec (ClassGroup.mk0_surjective C⁻¹)

private lemma summable_sigma_fintype {α : Type*} [Fintype α] {β : α → Type*}
    {f : (Σ a, β a) → ℂ} (hf : ∀ a, Summable (fun b => f ⟨a, b⟩)) :
    Summable f := by
  classical
  have hpiece : ∀ a : α, Summable (fun p : Σ a, β a => if p.1 = a then f p else 0) := fun a => by
    have hinj : Function.Injective (fun b : β a => (⟨a, b⟩ : Σ x, β x)) :=
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
    rw [← hinj.summable_iff]
    · exact (hf a).congr fun b => by simp
    · intro p hp
      simp only [Set.mem_range, not_exists] at hp
      rw [if_neg]
      intro hpa
      cases p with | mk a' b =>
      dsimp at hpa; subst hpa
      exact hp b rfl
  have hsum : Summable (fun p : Σ a, β a => ∑ a : α, if p.1 = a then f p else 0) :=
    summable_sum fun a _ => hpiece a
  refine hsum.congr fun p => ?_
  simp

/-- Holomorphic continuation of `NumberField.dedekindZeta F` to `ℂ \ {1}`. -/
private noncomputable def dedekindZetaCont (s : ℂ) : ℂ :=
  ∑ C : ClassGroup (NumberField.RingOfIntegers F), partialZetaCont F (repIdeal F C) s

private lemma differentiableOn_dedekindZetaCont :
    DifferentiableOn ℂ (dedekindZetaCont F) ({1} : Set ℂ)ᶜ := by
  unfold dedekindZetaCont
  exact DifferentiableOn.fun_sum fun C _ => differentiableOn_partialZetaCont F (repIdeal F C)

omit [NumberField.IsTotallyReal F] in
private noncomputable def idealClassEquiv :
    (Ideal (NumberField.RingOfIntegers F))⁰ ≃
      Σ C : ClassGroup (NumberField.RingOfIntegers F), ClassIdeals F (repIdeal F C) where
  toFun I := ⟨ClassGroup.mk0 I, ⟨I, by rw [repIdeal_spec F, inv_inv]⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := fun ⟨C, ⟨I, hI⟩⟩ => by
    have hC : ClassGroup.mk0 I = C := by rw [hI, repIdeal_spec F, inv_inv]
    subst hC
    rfl

omit [NumberField.IsTotallyReal F] in
private lemma tsum_eq_tsum_class (g : (Ideal (NumberField.RingOfIntegers F))⁰ → ℂ)
    (hsum_class : ∀ C : ClassGroup (NumberField.RingOfIntegers F),
      Summable (fun I : ClassIdeals F (repIdeal F C) => g I.1)) :
    Summable g ∧
      (∑ C : ClassGroup (NumberField.RingOfIntegers F),
        ∑' I : ClassIdeals F (repIdeal F C), g I.1) = ∑' I, g I := by
  have hsum_sigma : Summable (fun p : Σ C : ClassGroup (NumberField.RingOfIntegers F),
      ClassIdeals F (repIdeal F C) => g p.2.1) :=
    summable_sigma_fintype hsum_class
  have hsum_all : Summable g :=
    hsum_sigma.comp_injective (idealClassEquiv F).injective
  refine ⟨hsum_all, ?_⟩
  have hfin_tsum :
      (∑ C : ClassGroup (NumberField.RingOfIntegers F),
        ∑' I : ClassIdeals F (repIdeal F C), g I.1) =
      ∑' C : ClassGroup (NumberField.RingOfIntegers F),
        ∑' I : ClassIdeals F (repIdeal F C), g I.1 :=
    (tsum_fintype (L := SummationFilter.unconditional _) _).symm
  rw [hfin_tsum, ← hsum_sigma.tsum_sigma' hsum_class]
  exact ((idealClassEquiv F).tsum_eq (fun p => g p.2.1)).symm

private lemma dedekindZetaCont_eq_tsum_ideals {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : (Ideal (NumberField.RingOfIntegers F))⁰ =>
      ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) ∧
    dedekindZetaCont F s =
      ∑' I : (Ideal (NumberField.RingOfIntegers F))⁰, ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
  obtain ⟨hsum_all, hsum_eq⟩ := tsum_eq_tsum_class F
    (fun I : (Ideal (NumberField.RingOfIntegers F))⁰ => ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s))
    (fun C => (hecke_partial_zeta_identity F (repIdeal F C) hs).1)
  refine ⟨hsum_all, ?_⟩
  unfold dedekindZetaCont
  simp_rw [fun C => partialZetaCont_eq_tsum F (repIdeal F C) hs]
  exact hsum_eq

private lemma tsum_eq_tsum_fiber {α : Type*} (norm : α → ℕ) (hpos : ∀ a, norm a ≠ 0)
    (hfin : ∀ n : ℕ, Finite {a : α // norm a = n})
    (g : ℕ → ℂ) (hsum : Summable (fun a : α => g (norm a))) :
    (∑' a : α, g (norm a)) =
      ∑' n : {n : ℕ // n ≠ 0}, (Nat.card {a : α // norm a = n.1} : ℂ) * g n.1 := by
  let e : α ≃ Σ n : {n : ℕ // n ≠ 0}, {a : α // norm a = n.1} :=
    { toFun := fun a => ⟨⟨norm a, hpos a⟩, ⟨a, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun p => by
        rcases p with ⟨⟨n, hn⟩, ⟨a, ha⟩⟩
        dsimp at ha
        subst ha
        rfl }
  have hsum_sig : Summable (fun p : Σ n : {n : ℕ // n ≠ 0}, {a : α // norm a = n.1} =>
      g (norm p.2.1)) :=
    hsum.comp_injective e.symm.injective
  have hsum_fib : ∀ n : {n : ℕ // n ≠ 0},
      Summable (fun a : {a : α // norm a = n.1} => g (norm a.1)) := fun n => by
    have : Finite {a : α // norm a = n.1} := hfin n.1
    exact Summable.of_finite
  have hts : (∑' a : α, g (norm a)) =
      ∑' p : Σ n : {n : ℕ // n ≠ 0}, {a : α // norm a = n.1}, g (norm p.2.1) :=
    e.tsum_eq (fun p => g (norm p.2.1))
  rw [hts, hsum_sig.tsum_sigma' hsum_fib]
  refine tsum_congr fun n => ?_
  have : Finite {a : α // norm a = n.1} := hfin n.1
  let _ : Fintype {a : α // norm a = n.1} := Fintype.ofFinite _
  have hconst : ∀ a : {a : α // norm a = n.1}, g (norm a.1) = g n.1 := fun a => by rw [a.2]
  simp_rw [hconst]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]

omit [NumberField.IsTotallyReal F] in
private lemma card_nonZeroDivisors_absNorm_eq (n : ℕ) (hn : n ≠ 0) :
    Nat.card {I : (Ideal (NumberField.RingOfIntegers F))⁰ // Ideal.absNorm I.1 = n} =
      Nat.card {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = n} := by
  refine Nat.card_congr
    { toFun := fun I => ⟨I.1.1, I.2⟩
      invFun := fun I =>
        ⟨⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 => hn (by rw [← I.2, h0, map_zero]))⟩,
          I.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }

omit [NumberField.IsTotallyReal F] in
private lemma tsum_ideals_eq_dedekindZeta {s : ℂ}
    (hsum_all : Summable (fun I : (Ideal (NumberField.RingOfIntegers F))⁰ =>
      ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s))) :
    (∑' I : (Ideal (NumberField.RingOfIntegers F))⁰, ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) =
      NumberField.dedekindZeta F s := by
  have hfin : ∀ n : ℕ, Finite {I : (Ideal (NumberField.RingOfIntegers F))⁰ // Ideal.absNorm I.1 = n} :=
    fun n => by
      have : Finite {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      exact Finite.of_injective
        (fun I : {I : (Ideal (NumberField.RingOfIntegers F))⁰ // Ideal.absNorm I.1 = n} =>
          (⟨I.1.1, I.2⟩ : {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = n}))
        (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = n} → _) h)))
  rw [tsum_eq_tsum_fiber (fun I : (Ideal (NumberField.RingOfIntegers F))⁰ => Ideal.absNorm I.1)
    (fun I => (Ideal.absNorm_pos_of_nonZeroDivisors I).ne') hfin
    (fun k : ℕ => ((k : ℕ) : ℂ) ^ (-s)) hsum_all]
  have hterm : ∀ n : {n : ℕ // n ≠ 0},
      (Nat.card {I : (Ideal (NumberField.RingOfIntegers F))⁰ // Ideal.absNorm I.1 = n.1} : ℂ) *
        ((n.1 : ℕ) : ℂ) ^ (-s) =
      LSeries.term (fun k => (Nat.card {I : Ideal (NumberField.RingOfIntegers F) //
        Ideal.absNorm I = k} : ℂ)) s n.1 := fun n => by
    rw [card_nonZeroDivisors_absNorm_eq F n.1 n.2, LSeries.term_def, if_neg n.2, Complex.cpow_neg,
      div_eq_mul_inv]
  simp_rw [hterm]
  unfold NumberField.dedekindZeta LSeries
  exact tsum_subtype_eq_of_support_subset (s := {n : ℕ | n ≠ 0}) fun n hn => by
    intro h0
    rw [Function.mem_support, h0, LSeries.term_zero] at hn
    exact hn rfl

private lemma dedekindZetaCont_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaCont F s = NumberField.dedekindZeta F s := by
  obtain ⟨hsum, hstep1⟩ := dedekindZetaCont_eq_tsum_ideals F hs
  exact hstep1.trans (tsum_ideals_eq_dedekindZeta F hsum)

end HeckeAssembly

end BirchTateHeckeSub2

theorem OMA.solution : OMA.R_wp_birch_tate_conjecture_R1_H2_R1.H2 := by
  intro F _ _ _ _
  exact ⟨BirchTateHeckeSub2.dedekindZetaCont F (-1),
    BirchTateHeckeSub2.dedekindZetaCont F,
    BirchTateHeckeSub2.differentiableOn_dedekindZetaCont F,
    fun s hs => BirchTateHeckeSub2.dedekindZetaCont_eq_dedekindZeta F hs,
    rfl⟩
