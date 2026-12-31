import OMAReductions.R_oeis_a349229_R1_H2_R1_H1_R1_H1_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
section
open Finset Filter
open scoped Classical ComplexConjugate Topology
def Qal : Prop :=
  let L:=Real.log
  let E:=Real.exp
  ∃ C B:ℝ,0< C ∧ 1< B ∧ ∀ (x H:ℝ) (P:Finset ℕ),B≤ H→
  (∀ p∈P,p.Prime ∧ x<(p:ℝ) ∧ (p:ℝ)≤ x+H)→(P.card:ℝ)≤ C*H/L H
end
namespace OAI
namespace TPC
open Complex MeasureTheory Set
noncomputable def Qat (T ω t : ℝ) : ℂ :=
  (Real.exp (-|t| / T) : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I)
lemma Qcp {T : ℝ} (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Qat T ω t =
      Complex.exp ((((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
  simp only [Qat, abs_of_nonneg ht,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_one]
  congr 1
  ring
lemma Qco {T : ℝ} (ω : ℝ) {t : ℝ} (ht : t ≤ 0) :
    Qat T ω t =
      Complex.exp ((((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
  simp only [Qat, abs_of_nonpos ht, neg_neg,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_one]
  congr 1
  ring
lemma Qbg {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    Integrable (Qat T ω) := by
  have hr : IntegrableOn (Qat T ω) (Ioi 0) := by
    apply (integrableOn_exp_mul_complex_Ioi
      (a := ((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
      (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
    simpa using (Qcp ω ht.le).symm
  have hl : IntegrableOn (Qat T ω) (Iic 0) := by
    apply (integrableOn_exp_mul_complex_Iic
      (a := ((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
      (by simpa using one_div_pos.mpr hT) 0).congr_fun
        (fun t ht => ?_) measurableSet_Iic
    exact (Qco ω ht).symm
  simpa only [Iic_union_Ioi, integrableOn_univ] using hl.union hr
theorem Qe1 {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    (∫ t : ℝ, Qat T ω t) =
      ((2 * T / (1 + T ^ 2 * ω ^ 2) : ℝ) : ℂ) := by
  have hi := Qbg hT ω
  have hr : (∫ t in Ioi (0 : ℝ), Qat T ω t) =
      -1 / (((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), Complex.exp
          ((((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simpa using Qcp ω ht.le
      _ = _ := by
        simpa using integral_exp_mul_complex_Ioi
          (a := ((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
          (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0
  have hl : (∫ t in Iic (0 : ℝ), Qat T ω t) =
      1 / (((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
    calc
      _ = ∫ t in Iic (0 : ℝ), Complex.exp
          ((((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        exact Qco ω ht
      _ = _ := by
        simpa using integral_exp_mul_complex_Iic
          (a := ((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
          (by simpa using one_div_pos.mpr hT) 0
  rw [← integral_add_compl measurableSet_Iic hi, compl_Iic, hl, hr]
  have hTp : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hp : (((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    have he : (1 / T : ℝ) = 0 := by simpa using this
    exact (one_div_pos.mpr hT).ne' he
  have hm : (((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    have he : -(1 / T : ℝ) = 0 := by simpa using this
    exact (neg_lt_zero.mpr (one_div_pos.mpr hT)).ne he
  have hp1 : (1 + (T : ℂ) * (ω : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hm1 : (-1 + (T : ℂ) * (ω : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hd : (1 + T ^ 2 * ω ^ 2 : ℝ) ≠ 0 := by positivity
  have hdc : (1 + (T : ℂ) ^ 2 * (ω : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd
  push_cast
  field_simp
  ring_nf
  field_simp [hp1, hm1, hdc]
  ring_nf
  simp only [Complex.I_sq]
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped BigOperators
lemma QfU {R : ℝ} (hR : 0 < R) (N : ℕ) :
    (∑ k ∈ Ioc 0 N, (1 + ((k : ℝ) / R) ^ 2)⁻¹) ≤ 2 * R + 1 := by
  let K := Nat.ceil R
  let M := max K N
  have hK : 0 < K := Nat.ceil_pos.mpr hR
  have hRK : R ≤ (K : ℝ) := Nat.le_ceil R
  have hKR : (K : ℝ) < R + 1 := Nat.ceil_lt_add_one hR.le
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hKM : K ≤ M := le_max_left _ _
  have hsplit : Ioc 0 M = Ioc 0 K ∪ Ioc K M := by
    ext k
    simp only [mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Ioc 0 K) (Ioc K M) := by
    rw [disjoint_left]
    simp only [mem_Ioc]
    omega
  have hnear : (∑ k ∈ Ioc 0 K, (1 + ((k : ℝ) / R) ^ 2)⁻¹) ≤ (K : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ Ioc 0 K, (1 : ℝ) := by
        apply sum_le_sum
        intro k _
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((k : ℝ) / R)])
      _ = _ := by simp
  have hfar : (∑ k ∈ Ioc K M, (1 + ((k : ℝ) / R) ^ 2)⁻¹) ≤ R := by
    calc
      _ ≤ ∑ k ∈ Ioc K M, R ^ 2 * ((k : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro k hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (hK.trans (mem_Ioc.mp hk).1)
        calc
          _ ≤ (((k : ℝ) / R) ^ 2)⁻¹ := by
            apply inv_anti₀ (sq_pos_of_pos (div_pos hk0 hR))
            linarith
          _ = _ := by field_simp
      _ = R ^ 2 * ∑ k ∈ Ioc K M, ((k : ℝ) ^ 2)⁻¹ := (mul_sum _ _ _).symm
      _ ≤ R ^ 2 * ((K : ℝ)⁻¹ - (M : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (α := ℝ) hK.ne' hKM)
          (sq_nonneg R)
      _ ≤ R ^ 2 * (K : ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg M))
      _ ≤ R := by
        rw [← div_eq_mul_inv, div_le_iff₀ hK0]
        nlinarith
  calc
    _ ≤ ∑ k ∈ Ioc 0 M, (1 + ((k : ℝ) / R) ^ 2)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [mem_Ioc] at hk ⊢
        exact ⟨hk.1, hk.2.trans (le_max_right _ _)⟩
      · intro k _ _
        positivity
    _ = (∑ k ∈ Ioc 0 K, (1 + ((k : ℝ) / R) ^ 2)⁻¹) +
        ∑ k ∈ Ioc K M, (1 + ((k : ℝ) / R) ^ 2)⁻¹ := by rw [hsplit, sum_union hd]
    _ ≤ (K : ℝ) + R := add_le_add hnear hfar
    _ ≤ 2 * R + 1 := by linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Finset Set
open scoped BigOperators ComplexConjugate
noncomputable def Qac {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ S, a i * Complex.exp ((freq i * t : ℝ) * Complex.I)
lemma mrt_phase_pair (x y : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) *
        conj (Complex.exp ((y : ℂ) * Complex.I)) =
      Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I, ofReal_sub]
  ring
lemma QcA {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (T t : ℝ) :
    ((Real.exp (-|t| / T) * ‖Qac S a freq t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S,
        (a i * conj (a j)) * Qat T (freq i - freq j) t := by
  rw [ofReal_mul, ofReal_pow, ← Complex.mul_conj']
  simp only [Qac, map_sum, sum_mul, mul_sum]
  rw [sum_comm (s := S) (t := S)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [map_mul]
  have hp := mrt_phase_pair (freq i * t) (freq j * t)
  have he : (((freq i - freq j) * t : ℝ) : ℂ) * Complex.I =
      ((freq i * t - freq j * t : ℝ) : ℂ) * Complex.I := by congr 1; push_cast; ring
  dsimp only [Qat]
  rw [he, ← hp]
  ring
lemma Qf8 {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ => Real.exp (-|t| / T) *
      ‖Qac S a freq t‖ ^ 2) := by
  have hi : Integrable (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
      (a i * conj (a j)) * Qat T (freq i - freq j) t) := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (Qbg hT (freq i - freq j)).const_mul _
  have he : (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
      (a i * conj (a j)) * Qat T (freq i - freq j) t) =
      fun t => ((Real.exp (-|t| / T) *
        ‖Qac S a freq t‖ ^ 2 : ℝ) : ℂ) := by
    funext t
    exact (QcA S a freq T t).symm
  rw [he] at hi
  simpa only [RCLike.re_to_complex, ofReal_re] using hi.re
theorem Qf5 {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖Qac S a freq t‖ ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)).re *
        (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
  have he : (∫ t : ℝ, ((Real.exp (-|t| / T) *
      ‖Qac S a freq t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)) *
        ((2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2) : ℝ) : ℂ) := by
    simp_rw [QcA]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro j _
        rw [integral_const_mul, Qe1 hT]
      · intro j _
        exact (Qbg hT (freq i - freq j)).const_mul _
    · intro i _
      apply integrable_finsetSum
      intro j _
      exact (Qbg hT (freq i - freq j)).const_mul _
  rw [integral_complex_ofReal] at he
  have hr := congrArg Complex.re he
  simpa only [ofReal_re, Complex.re_sum, mul_re, ofReal_im, mul_zero, sub_zero] using hr
lemma Qf6 {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖Qac S a freq t‖ ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖a i‖ * ‖a j‖ *
        (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
  rw [Qf5 S a freq hT]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [norm_mul, norm_conj] using Complex.re_le_norm (a i * conj (a j))
lemma Qfq {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) : Continuous (Qac S a freq) := by
  unfold Qac
  fun_prop
lemma Qf4 {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qac S a freq t‖ ^ 2) ≤
      Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖Qac S a freq t‖ ^ 2 := by
  have hf := (Qfq S a freq).norm.pow 2
  have hi := Qf8 S a freq hT
  have hc : Continuous (fun t : ℝ => Real.exp (-|t| / T) *
      ‖Qac S a freq t‖ ^ 2) := by
    exact (Real.continuous_exp.comp (continuous_abs.neg.div_const T)).mul hf
  have hb : -T ≤ T := by linarith
  calc
    _ ≤ ∫ t in -T..T, Real.exp 1 * (Real.exp (-|t| / T) *
        ‖Qac S a freq t‖ ^ 2) := by
      apply intervalIntegral.integral_mono_on hb (hf.intervalIntegrable (-T) T)
        ((continuous_const.mul hc).intervalIntegrable (-T) T)
      intro t ht
      have hat : |t| ≤ T := abs_le.mpr ht
      have hh : 0 ≤ 1 + -|t| / T := by
        have := (div_le_one hT).mpr hat
        rw [neg_div]
        linarith
      have he : 1 ≤ Real.exp 1 * Real.exp (-|t| / T) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp hh
      change ‖Qac S a freq t‖ ^ 2 ≤
        Real.exp 1 * (Real.exp (-|t| / T) * ‖Qac S a freq t‖ ^ 2)
      nlinarith [sq_nonneg ‖Qac S a freq t‖]
    _ = Real.exp 1 * ∫ t in -T..T, Real.exp (-|t| / T) *
        ‖Qac S a freq t‖ ^ 2 := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [intervalIntegral.integral_of_le hb]
      exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => by positivity)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Finset
open scoped BigOperators Classical
lemma QeU {ι : Type*} (S : Finset ι)
    (K : ι → ι → ℝ) (w v : ι → ℝ) (C : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hK : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (hsymm : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, w j * K i j ≤ C) :
    (∑ i ∈ S, ∑ j ∈ S, (v i * w i) * (v j * w j) * K i j) ≤
      C * ∑ i ∈ S, (v i) ^ 2 * w i := by
  have he : (∑ i ∈ S, ∑ j ∈ S,
      ((v i) ^ 2 + (v j) ^ 2) / 2 * (w i * w j * K i j)) =
      ∑ i ∈ S, (v i) ^ 2 * w i * ∑ j ∈ S, w j * K i j := by
    simp only [add_div, add_mul, sum_add_distrib]
    rw [sum_comm (s := S) (t := S)
      (f := fun i j => (v j) ^ 2 / 2 * (w i * w j * K i j))]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hsymm j hj i hi]
    ring
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S,
        ((v i) ^ 2 + (v j) ^ 2) / 2 * (w i * w j * K i j) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have hv : v i * v j ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
        nlinarith [sq_nonneg (v i - v j)]
      convert! mul_le_mul_of_nonneg_right hv
        (mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hK i hi j hj)) using 1; ring
    _ = _ := he
    _ ≤ ∑ i ∈ S, (v i) ^ 2 * w i * C := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg (sq_nonneg _) (hw i hi))
    _ = _ := by rw [← sum_mul, mul_comm]
theorem QeT {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (w freq : ι → ℝ) {T C : ℝ} (hT : 0 < T)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hrow : ∀ i ∈ S,
      ∑ j ∈ S, w j * (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ C) :
    (∫ t : ℝ, Real.exp (-|t| / T) *
      ‖Qac S (fun i => a i * (w i : ℂ)) freq t‖ ^ 2) ≤
      C * ∑ i ∈ S, ‖a i‖ ^ 2 * w i := by
  apply (Qf6 S _ freq hT).trans
  have hn (i : ι) (hi : i ∈ S) : ‖a i * (w i : ℂ)‖ = ‖a i‖ * w i := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  have he : (∑ i ∈ S, ∑ j ∈ S, ‖a i * (w i : ℂ)‖ * ‖a j * (w j : ℂ)‖ *
      (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2))) =
      ∑ i ∈ S, ∑ j ∈ S, (‖a i‖ * w i) * (‖a j‖ * w j) *
      (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hn i hi, hn j hj]
  rw [he]
  apply QeU S _ w (fun i => ‖a i‖) C hw
    (fun _ _ _ _ => by positivity) _ hrow
  intro i _ j _
  rw [show (freq i - freq j) ^ 2 = (freq j - freq i) ^ 2 by ring]
theorem QbW {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (w freq : ι → ℝ) {T C : ℝ} (hT : 0 < T)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hrow : ∀ i ∈ S,
      ∑ j ∈ S, w j * (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ C) :
    (∫ t in -T..T,
      ‖Qac S (fun i => a i * (w i : ℂ)) freq t‖ ^ 2) ≤
      Real.exp 1 * C * ∑ i ∈ S, ‖a i‖ ^ 2 * w i := by
  apply (Qf4 S _ freq hT).trans
  calc
    _ ≤ Real.exp 1 * (C * ∑ i ∈ S, ‖a i‖ ^ 2 * w i) :=
      mul_le_mul_of_nonneg_left
        (QeT S a w freq hT hw hrow) (Real.exp_pos _).le
    _ = _ := by ring
end TPC
end OAI
namespace OAI
open scoped BigOperators
namespace TPC
def Multiplicative (f : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n
def OneBounded (f : ℕ → ℂ) : Prop := ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1
end TPC
end OAI
namespace OAI
namespace TPC
open scoped ComplexConjugate
open Filter Finset
def primesUpTo (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
noncomputable def squaredDistance (f g : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, (1 - (f p * conj (g p)).re) / (p : ℝ)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped BigOperators ComplexConjugate
lemma QfO {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖(1 - z)⁻¹‖ ≤ Real.exp (z.re + ‖z‖ ^ 2) := by
  have hz1 : ‖z‖ < 1 := by linarith
  have hnz : 1 - z ≠ 0 := by
    intro h
    have he : z = 1 := (sub_eq_zero.mp h).symm
    simp only [he, norm_one] at hz1
    exact lt_irrefl _ hz1
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - ‖z‖)).mpr
    linarith
  have hrem : ‖Complex.log (1 - z)⁻¹ - z‖ ≤ ‖z‖ ^ 2 := by
    apply (Complex.norm_log_one_sub_inv_sub_self_le hz1).trans
    calc
      _ ≤ ‖z‖ ^ 2 * 2 / 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hre : (Complex.log (1 - z)⁻¹).re ≤ z.re + ‖z‖ ^ 2 := by
    have h := (Complex.re_le_norm (Complex.log (1 - z)⁻¹ - z)).trans hrem
    rw [Complex.sub_re] at h
    linarith
  calc
    _ = Real.exp (Complex.log (1 - z)⁻¹).re := by
      rw [← Complex.norm_exp, Complex.exp_log (inv_ne_zero hnz)]
    _ ≤ _ := Real.exp_le_exp.mpr hre
noncomputable def Qaa (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
lemma QaR (t : ℝ) (n : ℕ) :
    ‖Qaa t n‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _
noncomputable def Qaz (b : ℕ → ℂ) (t : ℝ) (p : ℕ) : ℂ :=
  (b p * conj (Qaa t p)) / (p : ℂ)
lemma Qbx (b : ℕ → ℂ) (t : ℝ) {p : ℕ}
    (_hp : 0 < p) (hb : ‖b p‖ ≤ 1) :
    ‖Qaz b t p‖ ≤ (1 : ℝ) / p := by
  rw [Qaz, norm_div, norm_mul, norm_conj,
    QaR, mul_one, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg p)
lemma Qfw (b : ℕ → ℂ) (t : ℝ) (p : ℕ) :
    (Qaz b t p).re = (b p * conj (Qaa t p)).re / p := by
  change (b p * conj (Qaa t p) / ((p : ℝ) : ℂ)).re = _
  rw [Complex.div_ofReal_re]
theorem QfL (b : ℕ → ℂ)
    (hb : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ 1) (t : ℝ) (N : ℕ) :
    ‖∏ p ∈ primesUpTo N, (1 - Qaz b t p)⁻¹‖ ≤
      Real.exp ((∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
        squaredDistance b (Qaa t) N +
        ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) := by
  have hz (p : ℕ) (hp : p ∈ primesUpTo N) : ‖Qaz b t p‖ ≤ 1 / 2 := by
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    exact (Qbx b t hprime.pos (hb p hprime.pos)).trans
      (one_div_le_one_div_of_le (by norm_num) hp2)
  have hs : (∑ p ∈ primesUpTo N,
      ((Qaz b t p).re + (1 : ℝ) / (p : ℝ) ^ 2)) =
      (∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
        squaredDistance b (Qaa t) N +
          ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [sum_add_distrib, squaredDistance, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro p _
    rw [Qfw]
    ring
  rw [norm_prod, ← hs, Real.exp_sum]
  apply prod_le_prod
  · intro p _
    exact norm_nonneg _
  · intro p hp
    apply (QfO (hz p hp)).trans
    apply Real.exp_le_exp.mpr
    apply add_le_add le_rfl
    have hprime : p.Prime := (mem_filter.mp hp).2
    calc
      _ ≤ ((1 : ℝ) / p) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (Qbx b t hprime.pos
          (hb p hprime.pos)) 2
      _ = _ := by simp
theorem Qcv (b twist : ℕ → ℂ) (mask : ℕ → ℝ) (N : ℕ)
    (hb : ∀ p ∈ primesUpTo N, ‖b p‖ ≤ 1)
    (htwist : ∀ p ∈ primesUpTo N, ‖twist p‖ ≤ 1)
    (hmask : ∀ p ∈ primesUpTo N, 0 ≤ mask p ∧ mask p ≤ 1) :
    squaredDistance b twist N ≤
      2 * squaredDistance (fun p => b p * (mask p : ℂ)) twist N := by
  unfold squaredDistance
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
  have hz : ‖b p * conj (twist p)‖ ≤ 1 := by
    rw [norm_mul, norm_conj]
    exact (mul_le_mul (hb p hp) (htwist p hp) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hx1 : (b p * conj (twist p)).re ≤ 1 := (Complex.re_le_norm _).trans hz
  have hx0 : -1 ≤ (b p * conj (twist p)).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm (b p * conj (twist p)))).1
    linarith
  have he : (b p * (mask p : ℂ) * conj (twist p)).re =
      mask p * (b p * conj (twist p)).re := by
    rw [show b p * (mask p : ℂ) * conj (twist p) =
      (mask p : ℂ) * (b p * conj (twist p)) by ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [he, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp0.le
  rcases hmask p hp with ⟨hg0, hg1⟩
  by_cases hx : 0 ≤ (b p * conj (twist p)).re
  · have := mul_le_mul_of_nonneg_right hg1 hx
    nlinarith
  · have := mul_nonpos_of_nonneg_of_nonpos hg0 (le_of_lt (lt_of_not_ge hx))
    linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qap (P : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ P, if p ∣ n then 1 else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical BigOperators
def mrtPrimeAvoids (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ n
noncomputable def mrtPrimeMask (P : Finset ℕ) (n : ℕ) : ℝ :=
  if mrtPrimeAvoids P n then 1 else 0
def mrtTypical {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ) (n : ℕ) : Prop :=
  ∀ j ∈ J, ∃ p ∈ P j, p ∣ n
lemma QaY (P : Finset ℕ) (n : ℕ) :
    0 ≤ mrtPrimeMask P n ∧ mrtPrimeMask P n ≤ 1 := by
  unfold mrtPrimeMask
  split_ifs <;> norm_num
lemma Qfv (P Q : Finset ℕ) (n : ℕ) :
    mrtPrimeAvoids (P ∪ Q) n ↔ mrtPrimeAvoids P n ∧ mrtPrimeAvoids Q n := by
  simp only [mrtPrimeAvoids, mem_union]
  aesop
lemma QfA (P Q : Finset ℕ) (n : ℕ) :
    mrtPrimeMask (P ∪ Q) n = mrtPrimeMask P n * mrtPrimeMask Q n := by
  simp only [mrtPrimeMask, Qfv]
  by_cases hp : mrtPrimeAvoids P n <;> by_cases hq : mrtPrimeAvoids Q n <;> simp [hp, hq]
lemma Qfu (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m n : ℕ) :
    mrtPrimeAvoids P (m * n) ↔ mrtPrimeAvoids P m ∧ mrtPrimeAvoids P n := by
  simp only [mrtPrimeAvoids]
  constructor
  · intro h
    exact ⟨fun p hp hpm => h p hp (dvd_mul_of_dvd_left hpm n),
      fun p hp hpn => h p hp (dvd_mul_of_dvd_right hpn m)⟩
  · rintro ⟨hm, hn⟩ p hp hdiv
    exact ((hP p hp).dvd_mul.mp hdiv).elim (hm p hp) (hn p hp)
lemma Qfy (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m n : ℕ) :
    mrtPrimeMask P (m * n) = mrtPrimeMask P m * mrtPrimeMask P n := by
  simp only [mrtPrimeMask, Qfu P hP]
  by_cases hm : mrtPrimeAvoids P m <;> by_cases hn : mrtPrimeAvoids P n <;> simp [hm, hn]
lemma Qfz (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    mrtPrimeMask P 1 = 1 := by
  unfold mrtPrimeMask
  apply if_pos
  intro p hp hdiv
  exact (hP p hp).ne_one (Nat.eq_one_of_dvd_one hdiv)
lemma Qfx {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ) (n : ℕ) :
    mrtPrimeMask (J.biUnion P) n = ∏ j ∈ J, mrtPrimeMask (P j) n := by
  induction J using Finset.induction_on with
  | empty => simp [mrtPrimeMask, mrtPrimeAvoids]
  | @insert j J hj ih =>
    rw [biUnion_insert, QfA, prod_insert hj, ih]
lemma mrtTypical_prod {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ) (n : ℕ) :
    (∏ j ∈ J, (1 - mrtPrimeMask (P j) n)) = if mrtTypical J P n then 1 else 0 := by
  induction J using Finset.induction_on with
  | empty => simp [mrtTypical]
  | @insert j J hj ih =>
    rw [prod_insert hj, ih]
    have he : mrtTypical (insert j J) P n ↔
        (¬ mrtPrimeAvoids (P j) n) ∧ mrtTypical J P n := by
      simp only [mrtTypical, mem_insert, mrtPrimeAvoids]
      push Not
      aesop
    rw [he]
    by_cases ha : mrtPrimeAvoids (P j) n <;> by_cases ht : mrtTypical J P n <;>
      simp [mrtPrimeMask, ha, ht]
theorem QfC {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (n : ℕ) :
    (∑ I ∈ J.powerset, (-1 : ℝ) ^ I.card * mrtPrimeMask (I.biUnion P) n) =
      if mrtTypical J P n then 1 else 0 := by
  rw [← mrtTypical_prod, prod_sub]
  apply sum_congr rfl
  intro I _
  rw [prod_const_one, mul_one, Qfx]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical BigOperators
lemma Qcq (F : ℕ → ℂ)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (s : ℂ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    LSeries.term F s (m * n) = LSeries.term F s m * LSeries.term F s n := by
  rw [LSeries.term_of_ne_zero (Nat.mul_pos hm hn).ne', LSeries.term_of_ne_zero hm.ne',
    LSeries.term_of_ne_zero hn.ne', hF m n hm hn, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow, div_mul_div_comm]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Finset
open scoped BigOperators
lemma Qcu (b : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    LSeries.term b (1 + (t : ℂ) * Complex.I) n =
      b n / (n : ℂ) * Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
    Complex.cpow_add _ _ hnC, Complex.cpow_neg_one,
    Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  rw [div_eq_mul_inv, mul_assoc]
  congr 1
  congr 1
  push_cast
  ring_nf
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical ComplexConjugate
lemma QfM (F : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    LSeries.term F (1 + (t : ℂ) * Complex.I) n = Qaz F t n := by
  have he : conj (Qaa t n) =
      Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
    rw [Qaa, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [Qcu F hn t, Qaz, he]
  ring
lemma QfE (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (s : ℂ) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    LSeries.term F s (p ^ k) = (LSeries.term F s p) ^ k := by
  induction k with
  | zero => simp [LSeries.term, hF1]
  | succ k ih =>
    calc
      _ = LSeries.term F s (p ^ k * p) := by rw [pow_succ]
      _ = LSeries.term F s (p ^ k) * LSeries.term F s p :=
        Qcq F hF s (pow_pos hp k) hp
      _ = _ := by rw [ih, pow_succ]
lemma QfD (F : ℕ → ℂ)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (s : ℂ) {m n : ℕ} (_h : m.Coprime n) :
    LSeries.term F s (m * n) = LSeries.term F s m * LSeries.term F s n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  exact Qcq F hF s (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)
lemma Qcw (F : ℕ → ℂ) (hF : OneBounded F)
    (t : ℝ) {p : ℕ} (hp : p.Prime) : ‖Qaz F t p‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc
    _ ≤ (1 : ℝ) / p := Qbx F t hp.pos (hF p hp.pos)
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    _ < 1 := by norm_num
theorem Qcz (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (hFb : OneBounded F) (N : ℕ) (t : ℝ) :
    Summable (fun n : Nat.smoothNumbers (N + 1) =>
      ‖LSeries.term F (1 + (t : ℂ) * Complex.I) n‖) ∧
    HasSum (fun n : Nat.smoothNumbers (N + 1) =>
      LSeries.term F (1 + (t : ℂ) * Complex.I) n)
      (∏ p ∈ primesUpTo N, (1 - Qaz F t p)⁻¹) := by
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  have h1 : LSeries.term F s 1 = 1 := by simp [LSeries.term, hF1]
  have hlocal (p : ℕ) (hp : p.Prime) (k : ℕ) :
      LSeries.term F s (p ^ k) = (Qaz F t p) ^ k := by
    rw [QfE F hF1 hF s hp.pos k,
      QfM F hp.ne_zero t]
  have hnorm : ∀ {p : ℕ}, p.Prime →
      Summable (fun k : ℕ => ‖LSeries.term F s (p ^ k)‖) := by
    intro p hp
    simpa only [hlocal p hp, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg _)
        (Qcw F hFb t hp))
  obtain ⟨hs, he⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    h1 (fun {_ _} h => QfD F hF s h) hnorm (N + 1)
  have hprod : (∏ p ∈ (N + 1).primesBelow, ∑' k : ℕ, LSeries.term F s (p ^ k)) =
      ∏ p ∈ primesUpTo N, (1 - Qaz F t p)⁻¹ := by
    change (∏ p ∈ primesUpTo N, ∑' k : ℕ, LSeries.term F s (p ^ k)) = _
    apply prod_congr rfl
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    calc
      _ = ∑' k : ℕ, (Qaz F t p) ^ k := tsum_congr (hlocal p hprime)
      _ = _ := (hasSum_geometric_of_norm_lt_one
        (Qcw F hFb t hprime)).tsum_eq
  rw [hprod] at he
  exact ⟨hs, he⟩
theorem Qf1 (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (hFb : OneBounded F) (N : ℕ) (t : ℝ) :
    ‖∑' n : Nat.smoothNumbers (N + 1), LSeries.term F (1 + (t : ℂ) * Complex.I) n‖ ≤
      Real.exp ((∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
        squaredDistance F (Qaa t) N +
        ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) := by
  rw [(Qcz F hF1 hF hFb N t).2.tsum_eq]
  exact QfL F hFb t N
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime
def QcJ : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    |(∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ)) - Real.log (Real.log y)| ≤ C
lemma QaZ (y : ℝ) (p : ℕ) (hp : p ∈ sievePrimesUpTo y) :
    Nat.Prime p := (mem_filter.mp hp).2
lemma QcE (y : ℝ) (hy : 0 ≤ y) (p : ℕ)
    (hp : p ∈ sievePrimesUpTo y) : (p : ℝ) ≤ y := by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)
end TPC
end OAI
namespace Erdos970
namespace Real
open _root_.Real _root_.Filter _root_.Asymptotics
end Real
section Issue1584
open _root_.MeasureTheory _root_.Set _root_.Filter _root_.Topology
end Issue1584
namespace Mertens
open _root_.Real Erdos970.Real _root_.Finset _root_.Filter _root_.Asymptotics _root_.Topology
open ArithmeticFunction hiding log
lemma Qbh {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert! MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
theorem QcF {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    QcF ▸ sum_log_ge hx
  _ = _ := by ring
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, QcF]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
theorem QcG (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind
theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity
theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]
noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
private lemma QbA :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]
private lemma Qa9 :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma Qcf :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith
private lemma QcI :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma Qce :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' Qcf Qa9 QcI
private lemma Qe0 :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' Qcf Qa9 QcI]
  ring_nf
private lemma Qge :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact QbA.summable_of_integrableOn_Ioi_zero Qce Qa9
private lemma Qgb :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact QbA.tsum_add_one_le_integral Qce Qa9
  _ = _ := by
    exact Qe0
theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact Qge.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [Qgb]
    ring_nf
    rfl
theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg
theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p
theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]
theorem QcH {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ QcH  hx⟩
lemma Qbz {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [Qbh hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← Qbz (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← Qbz (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← Qbz (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
private theorem Qa8 {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)
private theorem QaX {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (Qa8 c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field
lemma Qe2 {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
lemma Qe3 {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
private theorem Qcd {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (Qa8 c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
section
open MeasureTheory Set
namespace LogZetaInteg
private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)
private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x
end LogZetaInteg
end
section
open MeasureTheory Set
end
noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
theorem Qgc (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring
theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← Qbh (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, Qbh (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [QcG]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [Qbh (Nat.le_floor (by grind)) (by simp), ← sum_filter, QcG]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [Qe2 hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (QaX (by rfl)) (QaX hx)]
      ring
  · exact Qe3 hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact QaX (x := 2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (Qa8 (-2 - E₁) hx)
            (QaX hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := Qcd (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (QaX hx)
            (Qa8 (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := Qcd (log 4 + 4) hx
    grw [this]
    grind
theorem Qgd : ∃ C, ∀ x, 2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)| ≤ C := by
    use |M| + (log 4 + 6 + E₁) / log 2
    intro x hx
    rw [Qgc]
    calc
      _ = |M + E₂p x| := by ring_nf
      _ ≤ |M| + (log 4 + 6 + E₁) / log x := by grw [abs_add_le, E₂p.abs_le hx]
      _ ≤ _ := by
        gcongr
        have : 0 < log 4 := by apply log_pos; norm_num
        linarith [E₁.nonneg]
end Mertens
end Erdos970
namespace OAI
namespace TPC
open Finset
lemma QcD (x : ℝ) :
    sievePrimesUpTo x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [sievePrimesUpTo, mem_filter, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨⟨hprime.pos, hp⟩, hprime⟩
  · rintro ⟨⟨_, hp⟩, hprime⟩
    exact ⟨hp, hprime⟩
theorem QcC : QcJ := by
  obtain ⟨C, hC⟩ := Erdos970.Mertens.Qgd
  refine ⟨C, fun x hx => ?_⟩
  rw [QcD]
  exact hC x hx
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qcy (N : ℕ) : sievePrimesUpTo (N : ℝ) = primesUpTo N := by
  ext p
  simp only [sievePrimesUpTo, primesUpTo, mem_filter, mem_Iic, Nat.floor_natCast,
    mem_range, Nat.lt_succ_iff]
lemma QfT (N : ℕ) :
    (∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 2 := by
  have hs : primesUpTo N ⊆ Ioo 0 (N + 1) := by
    intro p hp
    exact mem_Ioo.mpr ⟨(mem_filter.mp hp).2.pos, mem_range.mp (mem_filter.mp hp).1⟩
  calc
    _ ≤ ∑ n ∈ Ioo 0 (N + 1), ((n : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ 2 := by simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1))
theorem Qf0 : ∃ C : ℝ, 0 < C ∧
    ∀ (F : ℕ → ℂ), F 1 = 1 →
      (∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n) → OneBounded F →
      ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ,
      ‖∑' n : Nat.smoothNumbers (N + 1), LSeries.term F (1 + (t : ℂ) * Complex.I) n‖ ≤
        C * Real.log N * Real.exp (-squaredDistance F (Qaa t) N) := by
  obtain ⟨C, hC⟩ := QcC
  refine ⟨Real.exp (C + 2), Real.exp_pos _, ?_⟩
  intro F hF1 hF hFb N hN t
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hm := hC (N : ℝ) hN2
  rw [Qcy] at hm
  have hmass := (abs_le.mp hm).2
  have hsq := QfT N
  calc
    _ ≤ Real.exp ((∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
        squaredDistance F (Qaa t) N +
        ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) :=
      Qf1 F hF1 hF hFb N t
    _ ≤ Real.exp (C + 2 + Real.log (Real.log N) +
        (-squaredDistance F (Qaa t) N)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hlog]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtPrimeBand (P Q : ℝ) : Finset ℕ :=
  sievePrimesUpTo Q \ sievePrimesUpTo P
lemma Qcx {P Q : ℝ} (hPQ : P ≤ Q) :
    sievePrimesUpTo P ⊆ sievePrimesUpTo Q := by
  intro p hp
  rcases mem_filter.mp hp with ⟨hp, hprime⟩
  exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hp).trans (Nat.floor_mono hPQ)), hprime⟩
lemma QaM {P Q : ℝ} {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : p.Prime :=
  QaZ Q p (mem_sdiff.mp hp).1
lemma Qbw {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : P < p ∧ (p : ℝ) ≤ Q := by
  have hpQ := (mem_sdiff.mp hp).1
  have hpP := (mem_sdiff.mp hp).2
  refine ⟨?_, QcE Q hQ p hpQ⟩
  by_contra hnot
  have hple : (p : ℝ) ≤ P := le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    QaM hp⟩)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qab : ℝ := Real.log 4 + 4
lemma QaJ : 0 ≤ Qab := by
  unfold Qab
  positivity
lemma Qa6 {x : ℝ} (hx : 1 ≤ x) :
    |(∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) - Real.log x| ≤
      Qab := by
  rw [QcD]
  exact Erdos970.Mertens.QcH hx
lemma QdY {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) =
      (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
        ∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => Real.log (p : ℝ) / p)
    (Qcx hPQ)
lemma QdZ {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    |(∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) -
        (Real.log Q - Real.log P)| ≤ 2 * Qab := by
  rw [QdY hPQ]
  have he : (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
      (∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) -
      (Real.log Q - Real.log P) =
      ((∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) - Real.log Q) -
      ((∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) - Real.log P) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by
    linarith [Qa6 hP, Qa6 (hP.trans hPQ)])
lemma Qa7 {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) ≤
      Real.log x + Qab := by
  linarith [(abs_le.mp (Qa6 hx)).2]
lemma Qb2 {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) ≤
      Real.log Q - Real.log P + 2 * Qab := by
  linarith [(abs_le.mp (QdZ hP hPQ)).2]
lemma QeQ {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ mrtPrimeBand (x / 2) x, Real.log (p : ℝ) / p) ≤
      Real.log 2 + 2 * Qab := by
  have hx0 : 0 < x := by linarith
  have hm := Qb2 (P := x / 2) (Q := x)
    (by linarith) (by linarith)
  rw [Real.log_div (ne_of_gt hx0) (by norm_num)] at hm
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem QdJ (f : ℕ → ℂ)
    (hf : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) (n : ℕ) :
    f n * (Real.log (n : ℝ) : ℂ) =
      ∑ d ∈ n.divisors,
        (ArithmeticFunction.vonMangoldt d : ℂ) * f d * f (n / d) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hterm (d : ℕ) (hd : d ∈ n.divisors) :
      (ArithmeticFunction.vonMangoldt d : ℂ) * f d * f (n / d) =
        (ArithmeticFunction.vonMangoldt d : ℂ) * f n := by
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
    have hquot : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hdpos
    rw [mul_assoc, ← hf d (n / d) hdpos hquot, Nat.mul_div_cancel' hdn]
  calc
    _ = (∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d : ℂ)) * f n := by
      rw [← Complex.ofReal_sum, ArithmeticFunction.vonMangoldt_sum]
      ring
    _ = _ := by rw [sum_mul]; exact sum_congr rfl hterm |>.symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def halaszHyperbola (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N).product (Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)
theorem Qbs (F : ℕ → ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, F p.1 p.2) =
      ∑ p ∈ halaszHyperbola N, F p.1 p.2 := by
  rw [sum_sigma' (Icc 1 N) (fun n => n.divisorsAntidiagonal) (fun _ p => F p.1 p.2)]
  apply sum_bij (fun x _ => x.2)
  · intro x hx
    obtain ⟨hn, hp⟩ := mem_sigma.mp hx
    obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hpos : 0 < x.2.1 * x.2.2 := by rw [hmul]; exact (mem_Icc.mp hn).1
    have h₁ : 1 ≤ x.2.1 := Nat.pos_of_mul_pos_right hpos
    have h₂ : 1 ≤ x.2.2 := Nat.pos_of_mul_pos_left hpos
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h₁, ?_⟩, mem_Icc.mpr ⟨h₂, ?_⟩⟩, ?_⟩
    · calc
        _ ≤ x.2.1 * x.2.2 := Nat.le_mul_of_pos_right _ h₂
        _ = x.1 := hmul
        _ ≤ N := (mem_Icc.mp hn).2
    · calc
        _ ≤ x.2.1 * x.2.2 := Nat.le_mul_of_pos_left _ h₁
        _ = x.1 := hmul
        _ ≤ N := (mem_Icc.mp hn).2
    · exact hmul ▸ (mem_Icc.mp hn).2
  · intro x hx y hy hxy
    obtain ⟨_, hpx⟩ := mem_sigma.mp hx
    obtain ⟨_, hpy⟩ := mem_sigma.mp hy
    have hxprod := (Nat.mem_divisorsAntidiagonal.mp hpx).1
    have hyprod := (Nat.mem_divisorsAntidiagonal.mp hpy).1
    have hn : x.1 = y.1 := by rw [← hxprod, ← hyprod, hxy]
    cases x
    cases y
    simp_all
  · intro p hp
    obtain ⟨hp, hprod⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    have hpos : 0 < p.1 * p.2 := Nat.mul_pos (mem_Icc.mp h₁).1 (mem_Icc.mp h₂).1
    refine ⟨⟨p.1 * p.2, p⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos, hprod⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hpos⟩⟩, rfl⟩
  · intro x _
    rfl
theorem QdM (f : ℕ → ℂ)
    (hf : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) =
      ∑ p ∈ halaszHyperbola N,
        (ArithmeticFunction.vonMangoldt p.1 : ℂ) * f p.1 * f p.2 := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.vonMangoldt p.1 : ℂ) * f p.1 * f p.2 := by
      apply sum_congr rfl
      intro n _
      rw [Nat.sum_divisorsAntidiagonal (fun a b =>
        (ArithmeticFunction.vonMangoldt a : ℂ) * f a * f b)]
      exact QdJ f hf n
    _ = _ := Qbs
      (fun a b => (ArithmeticFunction.vonMangoldt a : ℂ) * f a * f b) N
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qbn (F : ℕ → ℕ → ℂ) (N : ℕ) :
    (∑ p ∈ halaszHyperbola N, F p.1 p.2) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), F d m := by
  classical
  simp only [halaszHyperbola, sum_filter, Finset.product_eq_sprod]
  rw [sum_product (Icc 1 N) (Icc 1 N)
    (fun p : ℕ × ℕ => if p.1 * p.2 ≤ N then F p.1 p.2 else 0)]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter]
  apply sum_congr ?_ (fun _ _ => rfl)
  ext m
  have hdpos := (mem_Icc.mp hd).1
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hm, _⟩, hprod⟩
    refine ⟨hm, (Nat.le_div_iff_mul_le hdpos).mpr ?_⟩
    simpa only [Nat.mul_comm] using hprod
  · rintro ⟨hm, hquot⟩
    refine ⟨⟨hm, hquot.trans (Nat.div_le_self N d)⟩, ?_⟩
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hdpos).mp hquot
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qaw (n : ℕ) : ℝ :=
  if n.Prime then 0 else ArithmeticFunction.vonMangoldt n
lemma Qbk (n : ℕ) : 0 ≤ Qaw n := by
  unfold Qaw
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg
lemma QcQ :
    Summable (fun n : ℕ => Qaw n / (n : ℝ)) := by
  have hh := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
    (0 : ZMod 1)
  convert! hh using 1
  funext n
  simp only [Qaw, ArithmeticFunction.vonMangoldt.residueClass]
  have he : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [he]
noncomputable def QaB : ℝ :=
  ∑' n : ℕ, Qaw n / (n : ℝ)
lemma Qbj : 0 ≤ QaB :=
  tsum_nonneg (fun n => div_nonneg (Qbk n) (Nat.cast_nonneg _))
lemma Qa4 (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, f n‖ ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) :=
      sum_le_sum (fun n hn => hf n (mem_Icc.mp hn).1)
    _ = _ := by simp
theorem Qej (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ) :
    ‖∑ d ∈ Icc 1 N, (Qaw d : ℂ) * f d *
      (∑ m ∈ Icc 1 (N / d), f m)‖ ≤ (N : ℝ) * QaB := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ Icc 1 N, (N : ℝ) * (Qaw d / (d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hdpos := (mem_Icc.mp hd).1
      have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
      have hw := Qbk d
      have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        apply (le_div_iff₀ hdr).mpr
        exact_mod_cast Nat.div_mul_le_self N d
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      calc
        _ ≤ Qaw d * 1 * ((N / d : ℕ) : ℝ) := by
          gcongr
          · exact hf d hdpos
          · exact Qa4 f hf (N / d)
        _ ≤ Qaw d * ((N : ℝ) / (d : ℝ)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv hw
        _ = _ := by ring
    _ = (N : ℝ) * ∑ d ∈ Icc 1 N, Qaw d / (d : ℝ) :=
      (mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact QcQ.sum_le_tsum _
        (fun d _ => div_nonneg (Qbk d) (Nat.cast_nonneg _))
end TPC
end OAI
namespace Erdos970
open _root_.Complex BigOperators Nat Classical Real Topology Filter
open _root_.Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}
noncomputable def QaI (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)
noncomputable abbrev Qag (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * Real.pi * I)) • QaI f σ
end Erdos970
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbf (F : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  F n / (n : ℂ) * Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I)
noncomputable def Qas (P : Finset ℕ) (F : ℕ → ℂ)
    (N : ℕ) (a t : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 (4 * N),
    if (N : ℝ) < a * m ∧ a * m ≤ 2 * N then
      Qbf F m t / ((Qap P m + 1 : ℕ) : ℂ)
    else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def QaN {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  if mrtTypical J P n then F n else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def mrtCountMask (P : Finset ℕ) (u : ℝ) (n : ℕ) : ℝ :=
  u ^ Qap P n
lemma QcN (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Qap P 1 = 0 := by
  unfold Qap
  apply sum_eq_zero
  intro p hp
  apply if_neg
  intro hd
  exact (hP p hp).ne_one (Nat.eq_one_of_dvd_one hd)
lemma Qfo (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (u : ℝ) :
    mrtCountMask P u 1 = 1 := by
  simp only [mrtCountMask, QcN P hP, pow_zero]
lemma Qbe (P : Finset ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    0 ≤ mrtCountMask P u n ∧ mrtCountMask P u n ≤ 1 :=
  ⟨pow_nonneg hu _, pow_le_one₀ hu hu1⟩
noncomputable def Qam (F : ℕ → ℂ) (P : Finset ℕ)
    (u : ℝ) (n : ℕ) : ℂ := F n * (mrtCountMask P u n : ℂ)
lemma QcM (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (m n : ℕ) (hcop : m.Coprime n) :
    Qap P (m * n) =
      Qap P m + Qap P n := by
  unfold Qap
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hprime := hP p hp
  have hboth : ¬(p ∣ m ∧ p ∣ n) := by
    rintro ⟨hm, hn⟩
    exact hprime.ne_one (Nat.eq_one_of_dvd_coprimes hcop hm hn)
  simp only [hprime.dvd_mul]
  by_cases hm : p ∣ m <;> by_cases hn : p ∣ n <;> simp_all
lemma Qfn (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (u : ℝ) (m n : ℕ) (hcop : m.Coprime n) :
    mrtCountMask P u (m * n) = mrtCountMask P u m * mrtCountMask P u n := by
  simp only [mrtCountMask, QcM P hP m n hcop, pow_add]
lemma Multiplicative.Qam {F : ℕ → ℂ} (hF : Multiplicative F)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (u : ℝ) :
    Multiplicative (Qam F P u) := by
  intro m n hm hn hcop
  simp only [TPC.Qam, hF m n hm hn hcop,
    Qfn P hP u m n hcop, Complex.ofReal_mul]
  ring
lemma OneBounded.Qam {F : ℕ → ℂ} (hF : OneBounded F)
    (P : Finset ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    OneBounded (Qam F P u) := by
  intro n hn
  rw [TPC.Qam, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Qbe P hu hu1 n).1]
  exact (mul_le_mul (hF n hn) (Qbe P hu hu1 n).2
    (Qbe P hu hu1 n).1 zero_le_one).trans_eq (mul_one 1)
lemma Qfm (P : Finset ℕ) (n : ℕ) :
    (∫ u in (0 : ℝ)..1, mrtCountMask P u n) =
      1 / ((Qap P n : ℝ) + 1) := by
  simp [mrtCountMask, integral_pow]
lemma Qfp (F : ℕ → ℂ) (P : Finset ℕ) (n : ℕ) :
    (∫ u in (0 : ℝ)..1, Qam F P u n) =
      F n / ((Qap P n : ℂ) + 1) := by
  simp only [Qam, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, Qfm, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_natCast]
  ring
theorem QfW (S P : Finset ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ S, a n / ((Qap P n : ℂ) + 1)) =
      ∫ u in (0 : ℝ)..1, ∑ n ∈ S, Qam a P u n := by
  have hc (n : ℕ) : Continuous (fun u : ℝ => Qam a P u n) := by
    unfold Qam mrtCountMask
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hc n).intervalIntegrable _ _)]
  exact sum_congr rfl (fun n _ => (Qfp a P n).symm)
theorem QfX (S P : Finset ℕ) (a : ℕ → ℂ)
    (B : ℝ) (hB : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ‖∑ n ∈ S, Qam a P u n‖ ≤ B) :
    ‖∑ n ∈ S, a n / ((Qap P n : ℂ) + 1)‖ ≤ B := by
  rw [QfW]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := B)
    (f := fun u => ∑ n ∈ S, Qam a P u n) (fun u hu => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      exact hB u hu.1.le hu.2)
  simpa using hb
theorem QfP (F twist : ℕ → ℂ) (Q P : Finset ℕ)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (N : ℕ)
    (hF : ∀ p ∈ primesUpTo N, ‖F p‖ ≤ 1)
    (htwist : ∀ p ∈ primesUpTo N, ‖twist p‖ ≤ 1) :
    squaredDistance F twist N ≤ 2 * squaredDistance
      (Qam (fun n => F n * (mrtPrimeMask Q n : ℂ)) P u) twist N := by
  have hm (p : ℕ) : 0 ≤ mrtPrimeMask Q p * mrtCountMask P u p ∧
      mrtPrimeMask Q p * mrtCountMask P u p ≤ 1 := by
    have hq := QaY Q p
    have hp := Qbe P hu hu1 p
    exact ⟨mul_nonneg hq.1 hp.1,
      (mul_le_mul hq.2 hp.2 hp.1 zero_le_one).trans_eq (mul_one 1)⟩
  have hb := Qcv F twist
    (fun n => mrtPrimeMask Q n * mrtCountMask P u n) N hF htwist (fun p _ => hm p)
  convert! hb using 1
  congr 2
  funext n
  simp only [Qam, Complex.ofReal_mul, mul_assoc]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QdP {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : ℕ} (hp : p.Prime) (hap : a < p) (hpb : (p : ℝ) ≤ b) :
    p ∈ mrtPrimeBand a b := by
  apply mem_sdiff.mpr
  constructor
  · exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hb).mpr hpb), hp⟩
  · intro h
    have hpa := (Nat.le_floor_iff ha).mp (mem_Iic.mp (mem_filter.mp h).1)
    linarith
lemma Qbo {X v : ℝ} (hX : 0 < X)
    {p : ℕ} (hp : p.Prime)
    (hlo : v ≤ Real.log (X / p)) (hhi : Real.log (X / p) < 2 * v) :
    X / Real.exp (2 * v) < p ∧ (p : ℝ) ≤ X / Real.exp v := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hxquot : 0 < X / p := div_pos hX hp0
  have hexlo : Real.exp v ≤ X / p := (Real.le_log_iff_exp_le hxquot).mp hlo
  have hexhi : X / p < Real.exp (2 * v) := (Real.log_lt_iff_lt_exp hxquot).mp hhi
  constructor
  · apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    have h := (div_lt_iff₀ hp0).mp hexhi
    nlinarith
  · apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have h := (le_div_iff₀ hp0).mp hexlo
    nlinarith
theorem QdF {X v : ℝ} (hX : 0 < X) (hv : 0 < v)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧
      v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) :
    (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ v + 2 * Qab := by
  let a := max 1 (X / Real.exp (2 * v))
  let b := X / Real.exp v
  have hb0 : 0 < b := div_pos hX (Real.exp_pos _)
  by_cases hb : 1 ≤ b
  · have hlower : X / Real.exp (2 * v) ≤ b :=
      div_le_div_of_nonneg_left hX.le (Real.exp_pos _)
        (Real.exp_le_exp.mpr (by linarith))
    have ha : 1 ≤ a := le_max_left _ _
    have hab : a ≤ b := max_le hb hlower
    have hsub : P ⊆ mrtPrimeBand a b := by
      intro p hp
      obtain ⟨hprime, hlo, hhi⟩ := hP p hp
      obtain ⟨hpa, hpb⟩ := Qbo hX hprime hlo hhi
      exact QdP (by dsimp [a]; positivity) hb0.le hprime
        (max_lt (by exact_mod_cast hprime.one_lt) hpa) hpb
    have hsum := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ) / p)
      hsub (fun p hp _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (QaM hp).one_le))
        (Nat.cast_nonneg _))
    have hlog : Real.log b - Real.log a ≤ v := by
      have hloga : Real.log (X / Real.exp (2 * v)) ≤ Real.log a :=
        Real.log_le_log (div_pos hX (Real.exp_pos _)) (le_max_right _ _)
      rw [Real.log_div hX.ne' (Real.exp_ne_zero _), Real.log_exp] at hloga
      dsimp [b]
      rw [Real.log_div hX.ne' (Real.exp_ne_zero _), Real.log_exp]
      linarith
    exact hsum.trans ((Qb2 ha hab).trans (by linarith))
  · have hempty : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hprime, hlo, hhi⟩ := hP p hp
      have hpb := (Qbo hX hprime hlo hhi).2
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
      linarith
    rw [hempty, sum_empty]
    exact add_nonneg hv.le (mul_nonneg (by norm_num) QaJ)
theorem Qbp {X v : ℝ} (hX : 0 < X) (hv : Real.log 2 ≤ v)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧
      v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) :
    (∑ p ∈ P, Real.log (p : ℝ) / p) ≤
      (1 + 2 * Qab / Real.log 2) * v := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (QdF hX (htwo.trans_le hv) P hP).trans
  have hm := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 2 * Qab / Real.log 2 from
      div_nonneg (mul_nonneg (by norm_num) QaJ) htwo.le)
  rw [div_mul_cancel₀ _ htwo.ne'] at hm
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped BigOperators Classical
noncomputable def Qa1 {ι : Type*} (S : Finset ι)
    (freq : ι → ℝ) (T u : ℝ) (k : ℕ) : Finset ι :=
  S.filter (fun i => Nat.floor (T * |freq i - u|) = k)
lemma Qeu (M : ℕ) :
    (∑ k ∈ range (M + 1), (1 + (k : ℝ) ^ 2)⁻¹) ≤ 4 := by
  have he : range (M + 1) = insert 0 (Ioc 0 M) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  rw [he, sum_insert (by simp)]
  have hh := QfU (R := 1) (by norm_num) M
  norm_num only [div_one] at hh
  norm_num only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), add_zero, inv_one]
  linarith
theorem Qdv {ι : Type*} (S : Finset ι)
    (freq w : ι → ℝ) (u : ℝ) {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hshell : ∀ k : ℕ, ∑ i ∈ Qa1 S freq T u k, w i ≤ B / T) :
    (∑ i ∈ S, w i * (2 * T / (1 + T ^ 2 * (freq i - u) ^ 2))) ≤ 8 * B := by
  classical
  let bin : ι → ℕ := fun i => Nat.floor (T * |freq i - u|)
  let M := S.sup bin
  have hmaps : ∀ i ∈ S, bin i ∈ range (M + 1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := bin) hi))
  have hpoint (i : ι) :
      2 * T / (1 + T ^ 2 * (freq i - u) ^ 2) ≤
        2 * T * (1 + (bin i : ℝ) ^ 2)⁻¹ := by
    have hfloor : (bin i : ℝ) ≤ T * |freq i - u| :=
      Nat.floor_le (mul_nonneg hT.le (abs_nonneg _))
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (bin i)) hfloor 2
    rw [mul_pow, sq_abs] at hsq
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact inv_anti₀ (by positivity) (add_le_add le_rfl hsq)
  have hgroup : (∑ i ∈ S, w i * (2 * T * (1 + (bin i : ℝ) ^ 2)⁻¹)) =
      ∑ k ∈ range (M + 1), (2 * T * (1 + (k : ℝ) ^ 2)⁻¹) *
        ∑ i ∈ Qa1 S freq T u k, w i := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have he := (mem_filter.mp hi).2
    change bin i = k at he
    rw [he]
    ring
  calc
    _ ≤ ∑ i ∈ S, w i * (2 * T * (1 + (bin i : ℝ) ^ 2)⁻¹) := by
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hpoint i) (hw i hi))
    _ = _ := hgroup
    _ ≤ ∑ k ∈ range (M + 1), (2 * T * (1 + (k : ℝ) ^ 2)⁻¹) * (B / T) := by
      exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hshell k) (by positivity))
    _ = 2 * B * ∑ k ∈ range (M + 1), (1 + (k : ℝ) ^ 2)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      field_simp
    _ ≤ 2 * B * 4 :=
      mul_le_mul_of_nonneg_left (Qeu M) (by positivity)
    _ = _ := by ring
lemma Qex {ι : Type*} (S : Finset ι)
    (freq w : ι → ℝ) (u : ℝ) {T A : ℝ} (hT : 0 < T)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hwindow : ∀ v : ℝ,
      (∑ i ∈ S.filter (fun i => v ≤ freq i ∧ freq i ≤ v + 1 / T), w i) ≤ A / T)
    (k : ℕ) :
    (∑ i ∈ Qa1 S freq T u k, w i) ≤ 2 * A / T := by
  classical
  let Q := Qa1 S freq T u k
  let R := Q.filter (fun i => u ≤ freq i)
  let L := Q.filter (fun i => ¬u ≤ freq i)
  have he : Q = R ∪ L := by
    ext i
    simp only [R, L, mem_union, mem_filter]
    tauto
  have hd : Disjoint R L := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have hgap (i : ι) (hi : i ∈ Q) :
      (k : ℝ) / T ≤ |freq i - u| ∧ |freq i - u| ≤ ((k : ℝ) + 1) / T := by
    have heq := (mem_filter.mp hi).2
    change Nat.floor (T * |freq i - u|) = k at heq
    have hlo := Nat.floor_le (mul_nonneg hT.le (abs_nonneg (freq i - u)))
    have hhi := Nat.lt_floor_add_one (T * |freq i - u|)
    rw [heq] at hlo hhi
    constructor
    · exact (div_le_iff₀ hT).mpr (by linarith)
    · exact (le_div_iff₀ hT).mpr (by linarith)
  have hR : R ⊆ S.filter (fun i =>
      u + (k : ℝ) / T ≤ freq i ∧ freq i ≤ u + (k : ℝ) / T + 1 / T) := by
    intro i hi
    obtain ⟨hiQ, hiu⟩ := mem_filter.mp hi
    have hg := hgap i hiQ
    rw [abs_of_nonneg (sub_nonneg.mpr hiu)] at hg
    refine mem_filter.mpr ⟨(mem_filter.mp hiQ).1, ?_⟩
    simp only [add_div] at hg ⊢
    constructor <;> linarith
  have hL : L ⊆ S.filter (fun i =>
      u - ((k : ℝ) + 1) / T ≤ freq i ∧
        freq i ≤ u - ((k : ℝ) + 1) / T + 1 / T) := by
    intro i hi
    obtain ⟨hiQ, hiu⟩ := mem_filter.mp hi
    have hg := hgap i hiQ
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hiu))] at hg
    refine mem_filter.mpr ⟨(mem_filter.mp hiQ).1, ?_⟩
    simp only [add_div] at hg ⊢
    constructor <;> linarith
  have hbR : (∑ i ∈ R, w i) ≤ A / T := by
    apply (sum_le_sum_of_subset_of_nonneg hR ?_).trans (hwindow _)
    intro i hi _
    exact hw i (mem_filter.mp hi).1
  have hbL : (∑ i ∈ L, w i) ≤ A / T := by
    apply (sum_le_sum_of_subset_of_nonneg hL ?_).trans (hwindow _)
    intro i hi _
    exact hw i (mem_filter.mp hi).1
  change (∑ i ∈ Q, w i) ≤ _
  rw [he, sum_union hd]
  calc
    _ ≤ A / T + A / T := add_le_add hbR hbL
    _ = _ := by ring
theorem QbR {ι : Type*} (S : Finset ι)
    (freq w : ι → ℝ) (u : ℝ) {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hwindow : ∀ v : ℝ,
      (∑ i ∈ S.filter (fun i => v ≤ freq i ∧ freq i ≤ v + 1 / T), w i) ≤ A / T) :
    (∑ i ∈ S, w i * (2 * T / (1 + T ^ 2 * (freq i - u) ^ 2))) ≤ 16 * A := by
  have hh := Qdv S freq w u hT (mul_nonneg (by norm_num) hA)
    hw (Qex S freq w u hT hw hwindow)
  convert! hh using 1; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped BigOperators
lemma Qdr {T : ℝ} (hT : 2 ≤ T) :
    Real.exp (1 / T) ≤ 1 + 2 / T := by
  have hTp : 0 < T := by linarith
  have hinv : 0 ≤ 1 / T := by positivity
  have hi1 : 1 / T ≤ 1 := (div_le_one hTp).mpr (by linarith)
  have he := Real.abs_exp_sub_one_le (x := 1 / T) (by rwa [abs_of_nonneg hinv])
  rw [abs_of_nonneg hinv] at he
  have hh := (le_abs_self (Real.exp (1 / T) - 1)).trans he
  simp only [div_eq_mul_inv, one_mul] at hh ⊢
  linarith
lemma Qet {T u : ℝ} (hT : 2 ≤ T)
    (hscale : T ^ 2 ≤ Real.exp u) :
    u / 2 ≤ Real.log (4 * Real.exp u / T) := by
  have hTp : 0 < T := by linarith
  have hl := Real.log_le_log (sq_pos_of_pos hTp) hscale
  rw [Real.log_pow, Real.log_exp] at hl
  norm_num at hl
  rw [Real.log_div (by positivity) hTp.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne',
    Real.log_exp]
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  linarith
theorem Qed [Fact Qal] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (T u : ℝ) (P : Finset ℕ), B ≤ T → 1 ≤ u → T ^ 2 ≤ Real.exp u →
      (∀ p ∈ P, p.Prime ∧ u ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ u + 1 / T) →
      (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤ C / T := by
  obtain ⟨C, B, hC, hB, hcount⟩ := (Fact.out (p := Qal))
  refine ⟨16 * C, max 2 B, by positivity, le_max_left _ _, ?_⟩
  intro T u P hBT hu hscale hP
  have hT : 2 ≤ T := (le_max_left _ _).trans hBT
  have hTB : B ≤ T := (le_max_right _ _).trans hBT
  have hTp : 0 < T := by linarith
  have hu0 : 0 < u := by linarith
  have he : 0 < Real.exp u := Real.exp_pos _
  let H := 4 * Real.exp u / T
  have hHT : T ≤ H := by
    dsimp [H]
    apply (le_div_iff₀ hTp).mpr
    nlinarith
  have hlog : u / 2 ≤ Real.log H := Qet hT hscale
  have hlogp : 0 < Real.log H := lt_of_lt_of_le (by positivity) hlog
  have hupper : Real.exp (u + 1 / T) ≤ Real.exp u + 2 * Real.exp u / T := by
    rw [Real.exp_add]
    have hh := mul_le_mul_of_nonneg_left (Qdr hT) he.le
    calc
      _ ≤ Real.exp u * (1 + 2 / T) := hh
      _ = _ := by ring
  have hp_bounds (p : ℕ) (hp : p ∈ P) :
      Real.exp u ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (u + 1 / T) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1.pos
    constructor
    · simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr (hP p hp).2.1
    · simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr (hP p hp).2.2
  have hcard : (P.card : ℝ) ≤ C * H / Real.log H := by
    apply hcount (Real.exp u - Real.exp u / T) H P (hTB.trans hHT)
    intro p hp
    have hb := hp_bounds p hp
    refine ⟨(hP p hp).1, ?_, ?_⟩
    · have hdiv : 0 < Real.exp u / T := div_pos he hTp
      linarith
    · dsimp [H]
      have hh := hb.2.trans hupper
      simp only [div_eq_mul_inv] at hh ⊢
      nlinarith [inv_pos.mpr hTp]
  have hweight : (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤
      (P.card : ℝ) * ((u + 1 / T) / Real.exp u) := by
    calc
      _ ≤ ∑ _p ∈ P, (u + 1 / T) / Real.exp u := by
        apply sum_le_sum
        intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1.pos
        calc
          _ ≤ (u + 1 / T) / (p : ℝ) :=
            div_le_div_of_nonneg_right (hP p hp).2.2 hp0.le
          _ ≤ (u + 1 / T) / Real.exp u :=
            div_le_div_of_nonneg_left (by positivity) he (hp_bounds p hp).1
      _ = _ := by simp
  have hiu : 1 / T ≤ u := by
    have hi1 : 1 / T ≤ 1 := (div_le_one hTp).mpr (by linarith)
    exact hi1.trans hu
  have hratio : (u + 1 / T) / Real.log H ≤ 4 := by
    apply (div_le_iff₀ hlogp).mpr
    linarith
  calc
    _ ≤ (P.card : ℝ) * ((u + 1 / T) / Real.exp u) := hweight
    _ ≤ (C * H / Real.log H) * ((u + 1 / T) / Real.exp u) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (4 * C / T) * ((u + 1 / T) / Real.log H) := by dsimp [H]; field_simp
    _ ≤ (4 * C / T) * 4 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 16 * C / T := by ring
theorem Qb8 [Fact Qal] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (T : ℝ) (P : Finset ℕ), B ≤ T →
      (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ)) → ∀ u : ℝ,
      (∑ p ∈ P.filter (fun (p : ℕ) =>
        u ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ u + 1 / T),
          Real.log (p : ℝ) / (p : ℝ)) ≤ C / T := by
  classical
  obtain ⟨C, B, hC, hB, hwindow⟩ := Qed
  refine ⟨C, B, hC, hB, ?_⟩
  intro T P hBT hP u
  have hT : 2 ≤ T := hB.trans hBT
  have hTp : 0 < T := by linarith
  have hi : 1 / T ≤ 1 / 2 := by
    exact one_div_le_one_div_of_le (by norm_num) hT
  have hl := Real.one_sub_inv_le_log_of_pos hTp
  have hl1 : 1 ≤ 2 * Real.log T := by
    rw [← one_div] at hl
    linarith
  let v := max u (2 * Real.log T)
  have hv : 1 ≤ v := hl1.trans (le_max_right _ _)
  have hscale : T ^ 2 ≤ Real.exp v := by
    calc
      T ^ 2 = Real.exp (Real.log (T ^ 2)) := (Real.exp_log (sq_pos_of_pos hTp)).symm
      _ = Real.exp (2 * Real.log T) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.exp v := Real.exp_le_exp.mpr (le_max_right _ _)
  apply hwindow T v _ hBT hv hscale
  intro p hp
  obtain ⟨hpP, hlo, hhi⟩ := mem_filter.mp hp
  have hlog := Real.log_le_log (sq_pos_of_pos hTp) (hP p hpP).2
  rw [Real.log_pow] at hlog
  refine ⟨(hP p hpP).1, max_le hlo hlog, ?_⟩
  exact hhi.trans (add_le_add (le_max_left _ _) le_rfl)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped BigOperators
theorem Qee [Fact Qal] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (T : ℝ) (P : Finset ℕ), B ≤ T →
      (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ)) → ∀ a : ℕ → ℂ,
      (∫ t in -T..T,
        ‖Qac P
          (fun p => a p * ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ))
          (fun p => -Real.log (p : ℝ)) t‖ ^ 2) ≤
        C * ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / (p : ℝ)) := by
  obtain ⟨C, B, hC, hB, hwindow⟩ := Qb8
  refine ⟨Real.exp 1 * (16 * C), B, by positivity, hB, ?_⟩
  intro T P hBT hP a
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) (hB.trans hBT)
  have hw : ∀ p ∈ P, 0 ≤ Real.log (p : ℝ) / (p : ℝ) := by
    intro p hp
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).1.one_le))
      (Nat.cast_nonneg _)
  have hrow : ∀ p ∈ P,
      (∑ q ∈ P, (Real.log (q : ℝ) / (q : ℝ)) *
        (2 * T / (1 + T ^ 2 * (-Real.log (p : ℝ) - -Real.log (q : ℝ)) ^ 2))) ≤
          16 * C := by
    intro p hp
    have hh := QbR P (fun q => Real.log (q : ℝ))
      (fun q => Real.log (q : ℝ) / (q : ℝ)) (Real.log (p : ℝ)) hT hC.le hw
      (hwindow T P hBT hP)
    convert! hh using 1
    apply sum_congr rfl
    intro q _
    rw [show (-Real.log (p : ℝ) - -Real.log (q : ℝ)) ^ 2 =
      (Real.log (q : ℝ) - Real.log (p : ℝ)) ^ 2 by ring]
  exact QbW P a
    (fun p => Real.log (p : ℝ) / (p : ℝ)) (fun p => -Real.log (p : ℝ)) hT hw hrow
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
lemma QdX {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (u t : ℝ) :
    Qac S
      (fun i => a i * Complex.exp (((freq i * u : ℝ) : ℂ) * Complex.I)) freq t =
      Qac S a freq (t + u) := by
  unfold Qac
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring
lemma QaW {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) : Continuous (Qac S a freq) := by
  unfold Qac
  fun_prop
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qea [Fact Qal] : ∃ R B : ℝ, 0 < R ∧ 2 ≤ B ∧
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ u : ℝ,
      (∑ p ∈ P, (Real.log (p : ℝ) / p) *
        (2 * B / (1 + B ^ 2 * (Real.log (p : ℝ) - u) ^ 2))) ≤ R := by
  obtain ⟨C, B, hC, hB, hwindow⟩ := Qb8
  let M := Real.log (B ^ 2) + Qab
  have hBp : 0 < B := by linarith
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hM : 0 ≤ M := add_nonneg (Real.log_nonneg hB2) QaJ
  refine ⟨16 * C + 2 * B * M, B, by positivity, hB, ?_⟩
  intro P hP u
  let L := P.filter (fun p : ℕ => B ^ 2 ≤ (p : ℝ))
  let S := P \ L
  let w := fun p : ℕ => Real.log (p : ℝ) / p
  let K := fun p : ℕ => 2 * B / (1 + B ^ 2 * (Real.log (p : ℝ) - u) ^ 2)
  have hLP : L ⊆ P := filter_subset _ _
  have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ w p :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _)
  have hlarge : ∑ p ∈ L, w p * K p ≤ 16 * C := by
    exact QbR L (fun p => Real.log (p : ℝ)) w u hBp hC.le
      (fun p hp => hw p (hLP hp))
      (hwindow B L le_rfl (fun p hp => ⟨hP p (hLP hp), (mem_filter.mp hp).2⟩))
  have hsmall : ∑ p ∈ S, w p ≤ M := by
    have hsub : S ⊆ sievePrimesUpTo (B ^ 2) := by
      intro p hp
      obtain ⟨hpP, hpL⟩ := mem_sdiff.mp hp
      have hpB : (p : ℝ) < B ^ 2 := by
        by_contra! hn
        exact hpL (mem_filter.mpr ⟨hpP, hn⟩)
      exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (by positivity)).mpr hpB.le), hP p hpP⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (QaZ _ p hp).one_le))
        (Nat.cast_nonneg _))).trans (Qa7 hB2)
  have hK (p : ℕ) : K p ≤ 2 * B := by
    apply div_le_self (by positivity)
    nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg (Real.log (p : ℝ) - u))]
  have hsmallrow : ∑ p ∈ S, w p * K p ≤ 2 * B * M := by
    calc
      _ ≤ ∑ p ∈ S, w p * (2 * B) :=
        sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hK p) (hw p (mem_sdiff.mp hp).1))
      _ = 2 * B * ∑ p ∈ S, w p := by rw [← sum_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  have he : (∑ p ∈ P, w p * K p) = (∑ p ∈ L, w p * K p) + ∑ p ∈ S, w p * K p := by
    dsimp [S]
    rw [sum_sdiff_eq_sub hLP]
    ring
  change (∑ p ∈ P, w p * K p) ≤ _
  rw [he]
  exact add_le_add hlarge hsmallrow
theorem Qb4 [Fact Qal] : ∃ C : ℝ, 0 < C ∧
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ (a : ℕ → ℂ) (u : ℝ),
      (∫ t in (u - 1 / 2)..(u + 1 / 2),
        ‖Qac P
          (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ))
          (fun p => -Real.log (p : ℝ)) t‖ ^ 2) ≤
        C * ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p) := by
  obtain ⟨R, B, hR, hB, hrows⟩ := Qea
  refine ⟨Real.exp 1 * R, by positivity, ?_⟩
  intro P hP a u
  let w := fun p : ℕ => Real.log (p : ℝ) / p
  let freq := fun p : ℕ => -Real.log (p : ℝ)
  let phase := fun p => Complex.exp (((freq p * u : ℝ) : ℂ) * Complex.I)
  let D := Qac P (fun p => a p * (w p : ℂ)) freq
  have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ w p :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _)
  have hr : ∀ p ∈ P,
      (∑ q ∈ P, w q * (2 * B / (1 + B ^ 2 * (freq p - freq q) ^ 2))) ≤ R := by
    intro p _
    convert! hrows P hP (Real.log (p : ℝ)) using 1
    apply sum_congr rfl
    intro q _
    dsimp [freq]
    ring
  have hm := QbW P (fun p => a p * phase p) w freq
    (by linarith : 0 < B) hw hr
  have he (t : ℝ) : Qac P (fun p => (a p * phase p) * (w p : ℂ))
      freq t = D (t + u) := by
    dsimp only [D]
    rw [← QdX]
    unfold Qac
    apply sum_congr rfl
    intro p _
    dsimp [phase]
    ring
  have hp (p : ℕ) : ‖a p * phase p‖ = ‖a p‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [he, hp] at hm
  have ht := intervalIntegral.integral_comp_add_right (fun t => ‖D t‖ ^ 2) u
    (a := -B) (b := B)
  rw [ht] at hm
  have hmono : (∫ t in (u - 1 / 2)..(u + 1 / 2), ‖D t‖ ^ 2) ≤
      ∫ t in (-B + u)..(B + u), ‖D t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t => sq_nonneg _))
    exact ((QaW P _ freq).norm.pow 2).intervalIntegrable _ _
  exact hmono.trans hm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QbZ {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) :
    ‖Qac S a freq t‖ ≤ ∑ i ∈ S, ‖a i‖ := by
  unfold Qac
  exact (norm_sum_le _ _).trans (by
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl])
lemma QbF {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) :
    Integrable (fun t : ℝ => ‖Qac S a freq t‖ ^ 2 * (1 + t ^ 2)⁻¹) := by
  have hc : Continuous (fun t : ℝ =>
      ‖Qac S a freq t‖ ^ 2 * (1 + t ^ 2)⁻¹) := by
    apply ((QaW S a freq).norm.pow 2).mul
    exact (continuous_const.add (continuous_id.pow 2)).inv₀
      (fun t => ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2))
  apply (integrable_inv_one_add_sq.const_mul ((∑ i ∈ S, ‖a i‖) ^ 2)).mono'
    hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (QbZ S a freq t) 2)
    (by positivity)
lemma Qc3 : Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹) := by
  have hsingle : Summable (fun k : ℤ => if k = 0 then (1 : ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    simp only [mem_singleton] at hk
    simp [hk]
  have hp := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).add hsingle
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ hp
  intro k
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk, add_zero]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_ne_zero hk0)
      (show (k : ℝ) ^ 2 ≤ 1 + (k : ℝ) ^ 2 by linarith)
lemma Qc5 {k t : ℝ} (ht : t ∈ Set.Icc (k - 1 / 2) (k + 1 / 2)) :
    (1 + t ^ 2)⁻¹ ≤ 2 * (1 + k ^ 2)⁻¹ := by
  have hgap : (k - t) ^ 2 ≤ 1 / 4 := by
    have hp := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    nlinarith
  have hden : 1 + k ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (2 * t - k)]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hkpos : 0 < 1 + k ^ 2 := by positivity
  simpa only [div_eq_mul_inv, one_mul] using
    (div_le_div_iff₀ hpos hkpos).mpr (show (1 : ℝ) * (1 + k ^ 2) ≤ 2 * (1 + t ^ 2) by nlinarith)
theorem Qef [Fact Qal] : ∃ C : ℝ, 0 < C ∧
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ a : ℕ → ℂ,
      (∫ t : ℝ, ‖Qac P
        (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ))
        (fun p => -Real.log (p : ℝ)) t‖ ^ 2 * (1 + t ^ 2)⁻¹) ≤
        C * ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p) := by
  obtain ⟨C, hC, hm⟩ := Qb4
  let W := ∑' k : ℤ, (1 + (k : ℝ) ^ 2)⁻¹
  have hW : 0 ≤ W := tsum_nonneg (fun _ => by positivity)
  refine ⟨C * (1 + 2 * W), by positivity, ?_⟩
  intro P hP a
  let D := Qac P
    (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ)) (fun p => -Real.log (p : ℝ))
  let M := ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)
  have hM : 0 ≤ M := sum_nonneg (fun p hp => mul_nonneg (sq_nonneg _)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _)))
  have hi : Integrable (fun t : ℝ => ‖D t‖ ^ 2 * (1 + t ^ 2)⁻¹) :=
    QbF P _ _
  have hs := hi.hasSum_intervalIntegral (-(1 / 2 : ℝ))
  have hb (k : ℤ) : (∫ t in (-(1 / 2 : ℝ) + k)..(-(1 / 2 : ℝ) + k + 1),
      ‖D t‖ ^ 2 * (1 + t ^ 2)⁻¹) ≤ (2 * C * M) * (1 + (k : ℝ) ^ 2)⁻¹ := by
    have he1 : -(1 / 2 : ℝ) + k = (k : ℝ) - 1 / 2 := by ring
    have he2 : -(1 / 2 : ℝ) + k + 1 = (k : ℝ) + 1 / 2 := by ring
    rw [he2, he1]
    have hc := (QaW P
      (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ))
      (fun p => -Real.log (p : ℝ))).norm.pow 2
    calc
      _ ≤ ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2),
          (2 * (1 + (k : ℝ) ^ 2)⁻¹) * ‖D t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on (by linarith) hi.intervalIntegrable
          ((hc.const_mul _).intervalIntegrable _ _)
        intro t ht
        simpa only [D, Pi.pow_apply, mul_comm] using mul_le_mul_of_nonneg_left
          (Qc5 ht) (sq_nonneg ‖D t‖)
      _ = (2 * (1 + (k : ℝ) ^ 2)⁻¹) *
          ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), ‖D t‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (2 * (1 + (k : ℝ) ^ 2)⁻¹) * (C * M) :=
        mul_le_mul_of_nonneg_left (hm P hP a k) (by positivity)
      _ = _ := by ring
  have hsum := hs.summable.tsum_le_tsum hb (Qc3.mul_left (2 * C * M))
  rw [hs.tsum_eq, tsum_mul_left] at hsum
  change _ ≤ _
  change _ ≤ C * (1 + 2 * W) * M
  change _ ≤ 2 * C * M * W at hsum
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
lemma QbS {a b : ℝ} (hab : a ≤ b) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) :
    (∫ t in a..b, f t * g t) ≤
      Real.sqrt (∫ t in a..b, f t ^ 2) * Real.sqrt (∫ t in a..b, g t ^ 2) := by
  let μ := volume.restrict (Set.Ioc a b)
  have hfm : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g μ := hg.aestronglyMeasurable
  have hfs : Integrable (fun t => f t ^ 2) μ :=
    ((hf.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hgs : Integrable (fun t => g t ^ 2) μ :=
    ((hg.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hfl : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfm).mpr hfs
  have hgl : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgm).mpr hgs
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0)
    (by simpa using hfl) (by simpa using hgl)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  simpa only [intervalIntegral.integral_of_le hab, μ] using h
lemma QeS {a b : ℝ} (hab : a ≤ b)
    (P Q : ℝ → ℂ) (hP : Continuous P) (hQ : Continuous Q) :
    (∫ t in a..b, ‖P t‖ * ‖Q t‖ / Real.sqrt (1 + t ^ 2)) ≤
      Real.sqrt (∫ t in a..b, ‖P t‖ ^ 2) *
        Real.sqrt (∫ t in a..b, ‖Q t‖ ^ 2 * (1 + t ^ 2)⁻¹) := by
  have hg : Continuous (fun t => ‖Q t‖ / Real.sqrt (1 + t ^ 2)) := by
    exact hQ.norm.div ((continuous_const.add (continuous_id.pow 2)).sqrt)
      (fun t => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have h := QbS hab (fun t => ‖P t‖)
    (fun t => ‖Q t‖ / Real.sqrt (1 + t ^ 2)) hP.norm hg (fun _ => norm_nonneg _)
    (fun _ => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  have he (t : ℝ) : (‖Q t‖ / Real.sqrt (1 + t ^ 2)) ^ 2 =
      ‖Q t‖ ^ 2 * (1 + t ^ 2)⁻¹ := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    rfl
  simp_rw [he] at h
  simpa only [mul_div_assoc] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical Topology
def ModFivePrime (one : Bool) (p : ℕ) : Prop :=
  p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1
noncomputable def modFiveDensity (one : Bool) : ℝ := if one then 1 / 4 else 3 / 4
noncomputable def Qba (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p then Real.log p else 0
noncomputable def modFiveTheta (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, Qba one p
def Qao : Prop :=
  let L:=Real.log
  let E:=Real.exp
  ∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ x:ℝ,2≤ x→|(∑ n∈Icc 0 ⌊x⌋₊,if n.Prime then L n else 0)-x|≤ C*x*E (-c*Real.sqrt (L x))
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
noncomputable def Qad (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s / (s * (s + 1))
lemma Qfd {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    (1 + t ^ 2) / 4 ≤
      ‖((σ : ℂ) + (t : ℂ) * Complex.I) *
        ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖ := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hnorm : ‖z‖ ≤ ‖z + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, z, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hnorm (norm_nonneg z)
  rw [← sq, Complex.sq_norm] at hm
  have hz : Complex.normSq z = σ ^ 2 + t ^ 2 := by
    simp [Complex.normSq_apply, z]
    ring
  rw [hz] at hm
  rw [norm_mul]
  change (1 + t ^ 2) / 4 ≤ ‖z‖ * ‖z + 1‖
  nlinarith [sq_nonneg t, sq_nonneg (σ - 1 / 2)]
lemma Qbu {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    ‖Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * x ^ σ / (1 + t ^ 2) := by
  have hp : 0 < (1 + t ^ 2) / 4 := by positivity
  have hd := Qfd hσ t
  rw [Qad, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
  exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) hp hd).trans_eq (by
    field_simp)
lemma Qbb {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    MeasureTheory.Integrable (fun t : ℝ =>
      Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have h0 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro t ht
    have he := congrArg Complex.re ht
    norm_num at he
    linarith
  have h1 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I + 1 ≠ 0 := by
    intro t ht
    have he := congrArg Complex.re ht
    norm_num at he
    linarith
  have hcont : Continuous (fun t : ℝ =>
      Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    unfold Qad
    apply Continuous.div
    · exact (show Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) by
        fun_prop).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    · fun_prop
    · intro t
      exact mul_ne_zero (h0 t) (h1 t)
  have hmaj : MeasureTheory.Integrable (fun t : ℝ => 4 * x ^ σ / (1 + t ^ 2)) := by
    simpa only [div_eq_mul_inv] using
      (integrable_inv_one_add_sq.const_mul (4 * x ^ σ))
  apply hmaj.mono' hcont.aestronglyMeasurable
  exact Filter.Eventually.of_forall (Qbu hx hσ)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
noncomputable def Qah (x δ : ℝ) (s : ℂ) : ℂ :=
  (((1 + δ : ℝ) : ℂ) * Qad ((1 + δ) * x) s -
    Qad x s) / (δ : ℂ)
lemma Qds {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) :
    ‖Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) * (Real.log (1 + δ) : ℂ)) - 1‖ ≤
      δ * (3 + |t|) := by
  have hy : 0 < 1 + δ := by linarith
  have hlog0 : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have hlog : Real.log (1 + δ) ≤ δ := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hy
  let z := Complex.exp (((t * Real.log (1 + δ) : ℝ) : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz1 : ‖z - 1‖ ≤ |t| * Real.log (1 + δ) := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * Real.log (1 + δ))
    simpa only [z, mul_comm Complex.I, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog0] using h
  have he : Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) *
      (Real.log (1 + δ) : ℂ)) = (((1 + δ) ^ 2 : ℝ) : ℂ) * z := by
    rw [show ((2 : ℂ) + (t : ℂ) * Complex.I) * (Real.log (1 + δ) : ℂ) =
      ((2 * Real.log (1 + δ) : ℝ) : ℂ) +
        (((t * Real.log (1 + δ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp]
    congr 1
    exact_mod_cast (show Real.exp (2 * Real.log (1 + δ)) = (1 + δ) ^ 2 by
      simpa only [Nat.cast_ofNat, Real.exp_log hy] using Real.exp_nat_mul (Real.log (1 + δ)) 2)
  rw [he, show (((1 + δ) ^ 2 : ℝ) : ℂ) * z - 1 =
    (((1 + δ) ^ 2 - 1 : ℝ) : ℂ) * z + (z - 1) by push_cast; ring]
  calc
    _ ≤ ‖(((1 + δ) ^ 2 - 1 : ℝ) : ℂ) * z‖ + ‖z - 1‖ := norm_add_le _ _
    _ ≤ ((1 + δ) ^ 2 - 1) + |t| * Real.log (1 + δ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one,
        abs_of_nonneg (by nlinarith : 0 ≤ (1 + δ) ^ 2 - 1)]
      exact add_le_add le_rfl hz1
    _ ≤ δ * (3 + |t|) := by
      have hm := mul_le_mul_of_nonneg_left hlog (abs_nonneg t)
      nlinarith
lemma QdU {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (s : ℂ) :
    Qah x δ s =
      (x : ℂ) ^ s * (Complex.exp ((s + 1) * (Real.log (1 + δ) : ℂ)) - 1) /
        ((δ : ℂ) * s * (s + 1)) := by
  have hy : 0 < 1 + δ := by linarith
  have hyexp : ((1 + δ : ℝ) : ℂ) * ((1 + δ : ℝ) : ℂ) ^ s =
      Complex.exp ((s + 1) * (Real.log (1 + δ) : ℂ)) := by
    calc
      _ = ((1 + δ : ℝ) : ℂ) ^ (s + 1) := by
        rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'), Complex.cpow_one]
        ring
      _ = _ := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_log hy.le]
        congr 1
        ring
  unfold Qah Qad
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hy.le hx.le]
  calc
    _ = (x : ℂ) ^ s *
        (((1 + δ : ℝ) : ℂ) * ((1 + δ : ℝ) : ℂ) ^ s - 1) /
          ((δ : ℂ) * s * (s + 1)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [hyexp]
theorem QbY {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (t : ℝ) :
    ‖Qah x δ (1 + (t : ℂ) * Complex.I)‖ ≤
      4 * x / ‖1 + (t : ℂ) * Complex.I‖ := by
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  have hs : 1 ≤ ‖s‖ := by simpa [s] using Complex.abs_re_le_norm s
  have hs1 : 2 ≤ ‖s + 1‖ := by
    have h := Complex.abs_re_le_norm (s + 1)
    norm_num [s] at h
    exact h
  have ht : |t| ≤ ‖s + 1‖ := by simpa [s] using Complex.abs_im_le_norm (s + 1)
  have hs0 : 0 < ‖s‖ := by linarith
  have hs10 : 0 < ‖s + 1‖ := by linarith
  have he : ‖Complex.exp ((s + 1) * (Real.log (1 + δ) : ℂ)) - 1‖ ≤
      δ * (4 * ‖s + 1‖) := by
    have he := Qds hδ hδ1 t
    have hshape : s + 1 = (2 : ℂ) + (t : ℂ) * Complex.I := by dsimp [s]; ring
    rw [hshape]
    apply he.trans
    have hnorm : 3 + |t| ≤ 4 * ‖s + 1‖ := by linarith
    rw [← hshape]
    exact mul_le_mul_of_nonneg_left hnorm hδ.le
  rw [QdU hx hδ, norm_div, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  change x ^ s.re * ‖Complex.exp ((s + 1) * (Real.log (1 + δ) : ℂ)) - 1‖ /
    ‖(δ : ℂ) * s * (s + 1)‖ ≤ 4 * x / ‖s‖
  have hre : s.re = 1 := by simp [s]
  rw [hre, Real.rpow_one, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hδ]
  calc
    _ ≤ x * (δ * (4 * ‖s + 1‖)) / (δ * ‖s‖ * ‖s + 1‖) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hx.le) (by positivity)
    _ = _ := by field_simp [ne_of_gt hδ, ne_of_gt hs0, ne_of_gt hs10]
theorem QdV {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (t : ℝ) :
    ‖Qah x δ (1 + (t : ℂ) * Complex.I)‖ ≤
      20 * x / (δ * (1 + t ^ 2)) := by
  have hy : 0 < 1 + δ := by linarith
  have hk1 := Qbu (mul_pos hy hx) (by norm_num : (1 / 2 : ℝ) ≤ 1) t
  have hk0 := Qbu hx (by norm_num : (1 / 2 : ℝ) ≤ 1) t
  simp only [Real.rpow_one] at hk1 hk0
  unfold Qah
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  apply (div_le_div_of_nonneg_right (norm_sub_le _ _) hδ.le).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  have htop : (1 + δ) * ‖Qad ((1 + δ) * x)
      (1 + (t : ℂ) * Complex.I)‖ + ‖Qad x (1 + (t : ℂ) * Complex.I)‖ ≤
      20 * x / (1 + t ^ 2) := by
    calc
      _ ≤ (1 + δ) * (4 * ((1 + δ) * x) / (1 + t ^ 2)) + 4 * x / (1 + t ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hk1 hy.le) hk0
      _ ≤ _ := by
        have hδ2 : (1 + δ) ^ 2 ≤ 4 := by nlinarith
        have hnum : (1 + δ) * (4 * ((1 + δ) * x)) + 4 * x ≤ 20 * x := by
          nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hδ2)]
        calc
          _ = ((1 + δ) * (4 * ((1 + δ) * x)) + 4 * x) / (1 + t ^ 2) := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
  exact (div_le_div_of_nonneg_right htop hδ.le).trans_eq (by
    field_simp [ne_of_gt hδ, show (1 + t ^ 2 : ℝ) ≠ 0 by positivity])
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Finset
lemma Qcc (t : ℝ) :
    ‖(1 : ℂ) + (t : ℂ) * I‖ = Real.sqrt (1 + t ^ 2) := by
  rw [Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply, pow_two]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Set MeasureTheory
open scoped Classical
noncomputable def modFiveTriangle (x : ℝ) : ℂ :=
  ((max (1 - x) 0 : ℝ) : ℂ)
lemma Qbt {s : ℂ} (hs : 0 < s.re) :
    HasMellin modFiveTriangle s (1 / (s * (s + 1))) := by
  have h0 := hasMellin_one_Ioc hs
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simpa using (show 0 < s.re + 1 by linarith))
  have hd := hasMellin_sub h0.1 h1.1
  rw [h0.2, h1.2] at hd
  have he : ∀ t ∈ Ioi (0 : ℝ), modFiveTriangle t =
      (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
        (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
      simp [modFiveTriangle, indicator_of_mem hm, max_eq_left (sub_nonneg.mpr ht1)]
    · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => ht1 h.2
      simp [modFiveTriangle, indicator_of_notMem hm, max_eq_right (by linarith : 1 - t ≤ 0)]
  have hc : MellinConvergent modFiveTriangle s := by
    exact hd.1.congr_fun (fun t ht => by rw [he t ht]) measurableSet_Ioi
  refine ⟨hc, ?_⟩
  calc
    mellin modFiveTriangle s = mellin
        (fun t => (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
          (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t) s := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [he t ht]
    _ = 1 / s - 1 / (s + 1) := hd.2
    _ = _ := by
      have hs0 : s ≠ 0 := by intro h; simp [h] at hs
      have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      field_simp
      ring
lemma Qe9 : Continuous modFiveTriangle := by
  unfold modFiveTriangle
  fun_prop
lemma Qfa {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Complex.VerticalIntegrable (mellin modFiveTriangle) σ := by
  have hi := Qbb (by norm_num : (0 : ℝ) < 1) hσ
  apply hi.congr
  filter_upwards [] with t
  have hs : 0 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simpa using (show 0 < σ by linarith)
  rw [(Qbt hs).2]
  simp [Qad]
theorem Qch {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Erdos970.Qag (Qad x) σ = modFiveTriangle (1 / x) := by
  have hsp : 0 < σ := by linarith
  have hi := mellinInv_mellin_eq σ modFiveTriangle (one_div_pos.mpr hx)
    (Qbt (by simpa using hsp)).1
    (Qfa hσ) (Qe9.continuousAt)
  have hpoint : ∀ t : ℝ,
      ((1 / x : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        mellin modFiveTriangle ((σ : ℂ) + (t : ℂ) * Complex.I) =
          Qad x ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    rw [show (1 / x : ℝ) = x⁻¹ by ring, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg hx.le, Complex.cpow_neg, inv_inv,
      (Qbt (by simpa using hsp)).2]
    unfold Qad
    ring
  have hconst : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [← hi]
  simp only [Erdos970.Qag, Erdos970.QaI, mellinInv,
    smul_eq_mul, ← mul_assoc, hconst]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => (hpoint t).symm
lemma Qe4 {x σ : ℝ} (hx : 1 < x) (hσ : 1 / 2 ≤ σ) :
    Erdos970.Qag (Qad x) σ = 1 - 1 / (x : ℂ) := by
  rw [Qch (zero_lt_one.trans hx) hσ]
  have hi : (1 : ℝ) / x ≤ 1 := (div_le_one (zero_lt_one.trans hx)).mpr hx.le
  rw [modFiveTriangle, max_eq_left (sub_nonneg.mpr hi)]
  push_cast
  rfl
lemma Qe5 {x σ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hσ : 1 / 2 ≤ σ) :
    Erdos970.Qag (Qad x) σ = 0 := by
  rw [Qch hx hσ]
  have hi : (1 : ℝ) ≤ 1 / x := (le_div_iff₀ hx).mpr (by simpa using hx1.le)
  rw [modFiveTriangle, max_eq_right (sub_nonpos.mpr hi)]
  rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Erdos970
open scoped BigOperators
lemma Qci (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x : ℝ} (hx : 0 < x) (s : ℂ) :
    LSeries.term a s n * Qad x s =
      a n * Qad (x / (n : ℝ)) s := by
  rw [LSeries.term_of_ne_zero hn]
  unfold Qad
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n)]
  push_cast
  ring
lemma Qe7 (a : ℕ → ℂ) (n : ℕ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp_rw [Qci a hn hx]
    exact (Qbb (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
      hσ).const_mul (a n)
lemma Qe8 (a : ℕ → ℂ) (n : ℕ) (x σ t : ℝ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖LSeries.term a (σ : ℂ) n‖ *
        ‖Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  rw [norm_mul]
  congr 1
  simp [LSeries.norm_term_eq]
theorem Qe6 (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ)) :
    Qag (fun s => LSeries a s * Qad x s) σ =
      ∑' n : ℕ, Qag
        (fun s => LSeries.term a s n * Qad x s) σ := by
  have hi := Qbb hx hσ
  have hterms := fun n => Qe7 a n hx hσ
  have hnorm : Summable (fun n : ℕ => ∫ t : ℝ,
      ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
        Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    simp_rw [Qe8, integral_const_mul]
    exact ha.norm.mul_right _
  have he := integral_tsum_of_summable_integral_norm hterms hnorm
  simp only [Qag, QaI, smul_eq_mul]
  rw [tsum_mul_left, tsum_mul_left, he]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => tsum_mul_right.symm
lemma Qcj (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (hxn : x ≠ (n : ℝ)) :
    Qag (fun s => LSeries.term a s n * Qad x s) σ =
      if (n : ℝ) < x then a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) else 0 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hk : (fun s => LSeries.term a s n * Qad x s) =
      fun s => a n * Qad (x / (n : ℝ)) s := by
    funext s
    exact Qci a hn hx s
  rw [hk]
  have hconst : Qag (fun s => a n * Qad (x / (n : ℝ)) s) σ =
      a n * Qag (Qad (x / (n : ℝ))) σ := by
    simp only [Qag, QaI, smul_eq_mul, integral_const_mul]
    ring
  rw [hconst]
  by_cases hnlt : (n : ℝ) < x
  · rw [if_pos hnlt]
    have hp := Qe4 ((one_lt_div hn').mpr hnlt) hσ
    change Qag (Qad (x / (n : ℝ))) σ = _ at hp
    rw [hp]
    congr 1
    push_cast
    field_simp
  · rw [if_neg hnlt]
    have hlt : x < (n : ℝ) := lt_of_le_of_ne (le_of_not_gt hnlt) hxn
    have hp := Qe5 (div_pos hx hn') ((div_lt_one hn').mpr hlt) hσ
    change Qag (Qad (x / (n : ℝ))) σ = 0 at hp
    rw [hp, mul_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Finset Erdos970
open scoped BigOperators Classical
theorem Qcg (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ))
    (hxnat : ∀ n : ℕ, x ≠ (n : ℝ)) :
    Qag (fun s => LSeries a s * Qad x s) σ =
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) := by
  rw [Qe6 a hx hσ ha]
  have hz : ∀ n ∉ Icc 1 ⌊x⌋₊,
      Qag (fun s => LSeries.term a s n * Qad x s) σ = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp [Qag, QaI]
    · rw [Qcj a hn0 hx hσ (hxnat n)]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hnlarge : ⌊x⌋₊ < n := by
        by_contra! h
        exact hn (mem_Icc.mpr ⟨hn1, h⟩)
      have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hnlarge
      exact if_neg (not_lt.mpr hxn.le)
  rw [tsum_eq_sum hz]
  apply sum_congr rfl
  intro n hn
  have hn1 := (mem_Icc.mp hn).1
  have hn0 : n ≠ 0 := by omega
  rw [Qcj a hn0 hx hσ (hxnat n)]
  have hnle : (n : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hx.le)
  have hnlt : (n : ℝ) < x := lt_of_le_of_ne hnle (hxnat n).symm
  rw [if_pos hnlt]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex MeasureTheory Erdos970
open scoped Classical
noncomputable def Qai (f : ℕ → ℂ) (N n : ℕ) : ℂ :=
  if n ∈ Nat.smoothNumbers (N + 1) then f n else 0
noncomputable def Qan (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ P then a n else 0
lemma Qca (f : ℕ → ℂ) (N : ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term (Qai f N) s n =
      (Nat.smoothNumbers (N + 1)).indicator (LSeries.term f s) n := by
  by_cases hn : n ∈ Nat.smoothNumbers (N + 1) <;>
    simp [LSeries.term, Qai, hn]
lemma Qb9 (f : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    LSeries (Qai f N) s =
      ∑' n : Nat.smoothNumbers (N + 1), LSeries.term f s n := by
  rw [LSeries, _root_.tsum_subtype (Nat.smoothNumbers (N + 1)) (LSeries.term f s)]
  exact tsum_congr (Qca f N s)
lemma Qbr (f : ℕ → ℂ) (hf1 : f 1 = 1)
    (hf : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n)
    (hbound : OneBounded f) (N : ℕ) (t : ℝ) :
    LSeriesSummable (Qai f N) (1 + (t : ℂ) * Complex.I) := by
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  have hs : Summable (fun n : Nat.smoothNumbers (N + 1) => LSeries.term f s n) :=
    (Qcz f hf1 hf hbound N t).1.of_norm
  have hi : Summable ((Nat.smoothNumbers (N + 1)).indicator (LSeries.term f s)) :=
    (summable_subtype_iff_indicator (s := Nat.smoothNumbers (N + 1))).mp hs
  change Summable (LSeries.term (Qai f N) s)
  have he : LSeries.term (Qai f N) s =
      (Nat.smoothNumbers (N + 1)).indicator (LSeries.term f s) :=
    funext (Qca f N s)
  rw [he]
  exact hi
lemma Qey {f : ℕ → ℂ} {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    Qai f N n = f n := by
  exact if_pos (Nat.mem_smoothNumbers_of_lt hn (Nat.lt_succ_of_le hnN))
lemma Qbm (P : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term (Qan P a) s n =
      if n ∈ P then LSeries.term a s n else 0 := by
  by_cases hn : n ∈ P <;> simp [Qan, LSeries.term, hn]
lemma QaV (P : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable (Qan P a) s := by
  apply summable_of_ne_finset_zero (s := P)
  intro n hn
  simp only [Qbm, hn, ite_false]
lemma QbP (P : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) :
    LSeries (Qan P a) s = ∑ n ∈ P, LSeries.term a s n := by
  unfold LSeries
  rw [tsum_eq_sum (s := P) (fun n hn => by simp [Qbm, hn])]
  exact sum_congr rfl (fun n hn => by simp [Qbm, hn])
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
noncomputable def QaP (P : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  Qac P
    (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ)) (fun p => -Real.log (p : ℝ)) t
lemma Qb6 (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) (t : ℝ) :
    (∑ p ∈ P, LSeries.term (fun p => (Real.log (p : ℝ) : ℂ) * a p)
      (1 + (t : ℂ) * I) p) = QaP P a t := by
  unfold QaP Qac
  apply sum_congr rfl
  intro p hp
  rw [Qcu _ (hP p hp).ne_zero t]
  push_cast
  ring
lemma Qei (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) (t : ℝ) :
    ‖QaP P a t‖ ≤ ∑ p ∈ P, ‖a p‖ * (Real.log (p : ℝ) / p) := by
  apply (QbZ P _ _ t).trans_eq
  apply sum_congr rfl
  intro p hp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _)
lemma Qb5 (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) {R : ℝ} (ha : ∀ p ∈ P, ‖a p‖ ≤ R) (t : ℝ) :
    ‖QaP P a t‖ ≤ R * ∑ p ∈ P, Real.log (p : ℝ) / p := by
  apply (Qei P a hP t).trans
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_right (ha p hp)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _))
lemma Qb3 (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) {R : ℝ} (ha : ∀ p ∈ P, ‖a p‖ ≤ R) :
    (∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)) ≤
      R ^ 2 * ∑ p ∈ P, Real.log (p : ℝ) / p := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha p hp) 2)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _))
lemma QbC (f : ℕ → ℂ) (hf : OneBounded f)
    {X v : ℝ} (hv : 0 < v) {p : ℕ} (hp : 0 < p)
    (hlog : v ≤ Real.log (X / p)) :
    ‖f p / (Real.log (X / p) : ℂ)‖ ≤ v⁻¹ := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv.trans_le hlog)]
  exact (div_le_div_of_nonneg_right (hf p hp) (hv.le.trans hlog)).trans
    (by simpa only [one_div] using one_div_le_one_div_of_le hv hlog)
lemma halasz_finite_prime_mangoldt_bound (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) {R : ℝ} (hR : 0 ≤ R) (ha : ∀ p ∈ P, ‖a p‖ ≤ R) (n : ℕ) :
    ‖Qan P (fun p => (Real.log (p : ℝ) : ℂ) * a p) n‖ ≤
      R * ArithmeticFunction.vonMangoldt n := by
  by_cases hn : n ∈ P
  · rw [Qan, if_pos hn, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (hP n hn).one_le)),
      ArithmeticFunction.vonMangoldt_apply_prime (hP n hn)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (ha n hn)
      (Real.log_nonneg (by exact_mod_cast (hP n hn).one_le))
  · rw [Qan, if_neg hn, norm_zero]
    exact mul_nonneg hR ArithmeticFunction.vonMangoldt_nonneg
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qb7 {Y : ℝ} (hY : 1 ≤ Y) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ Y) :
    (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ Real.log Y + Qab := by
  have hsub : Q ⊆ sievePrimesUpTo Y := by
    intro q hq
    exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (by linarith)).mpr (hQ q hq).2),
      (hQ q hq).1⟩
  exact (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => Real.log (q : ℝ) / q)
    hsub (fun q hq _ => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (QaZ Y q hq).one_le))
      (Nat.cast_nonneg _))).trans (Qa7 hY)
theorem QcX : ∃ K : ℝ, 0 < K ∧
    ∀ (f : ℕ → ℂ), OneBounded f → ∀ (X v : ℝ), 0 < X → Real.log 2 ≤ v →
    ∀ (P Q : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) →
      (∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ Real.exp (2 * v)) →
      Real.sqrt (∑ p ∈ P, ‖f p / (Real.log (X / p) : ℂ)‖ ^ 2 *
        (Real.log (p : ℝ) / p)) *
        Real.sqrt (∑ q ∈ Q, ‖f q‖ ^ 2 * (Real.log (q : ℝ) / q)) ≤ K := by
  let C₁ := 1 + 2 * Qab / Real.log 2
  let C₂ := 2 + Qab / Real.log 2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM := QaJ
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨Real.sqrt (C₁ * C₂), Real.sqrt_pos.mpr (mul_pos hC₁ hC₂), ?_⟩
  intro f hf X v hX hv P Q hP hQ
  have hv0 : 0 < v := htwo.trans_le hv
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hQl : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1
  have hpMass : (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ C₁ * v :=
    Qbp hX hv P hP
  have hqMass : (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ C₂ * v := by
    have hm := Qb7 (Y := Real.exp (2 * v))
      (Real.one_le_exp_iff.mpr (by linarith)) Q hQ
    rw [Real.log_exp] at hm
    have hh := mul_le_mul_of_nonneg_left hv
      (show 0 ≤ Qab / Real.log 2 from div_nonneg hM htwo.le)
    rw [div_mul_cancel₀ _ htwo.ne'] at hh
    dsimp [C₂]
    linarith
  let A := ∑ p ∈ P, ‖f p / (Real.log (X / p) : ℂ)‖ ^ 2 * (Real.log (p : ℝ) / p)
  let B := ∑ q ∈ Q, ‖f q‖ ^ 2 * (Real.log (q : ℝ) / q)
  have hA0 : 0 ≤ A := sum_nonneg (fun p hp => mul_nonneg (sq_nonneg _)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hPl p hp).one_le)) (Nat.cast_nonneg _)))
  have hB0 : 0 ≤ B := sum_nonneg (fun q hq => mul_nonneg (sq_nonneg _)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hQl q hq).one_le)) (Nat.cast_nonneg _)))
  have hA : A ≤ C₁ / v := by
    calc
      _ ≤ (v⁻¹) ^ 2 * ∑ p ∈ P, Real.log (p : ℝ) / p :=
        Qb3 P _ hPl
          (fun p hp => QbC f hf hv0 (hPl p hp).pos (hP p hp).2.1)
      _ ≤ (v⁻¹) ^ 2 * (C₁ * v) := mul_le_mul_of_nonneg_left hpMass (sq_nonneg _)
      _ = _ := by field_simp
  have hB : B ≤ C₂ * v := by
    have hb := Qb3 Q f hQl (fun q hq => hf q (hQl q hq).pos)
    simpa only [one_pow, one_mul] using hb.trans (by simpa only [one_pow, one_mul] using hqMass)
  have hAB : A * B ≤ C₁ * C₂ := by
    calc
      _ ≤ (C₁ / v) * (C₂ * v) := mul_le_mul hA hB hB0 (by positivity)
      _ = _ := by field_simp
  have hs := Real.sqrt_le_sqrt hAB
  rw [Real.sqrt_mul hA0] at hs
  exact hs
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
noncomputable def Qar (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((1 - (n : ℝ) / x : ℝ) : ℂ)
lemma Qcb (a : ℕ → ℂ) {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) * Qar a x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ) := by
  rw [Qar, mul_sum]
  apply sum_congr rfl
  intro n _
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  push_cast
  field_simp
lemma QeD (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (((x + m : ℝ) : ℂ) * Qar a (x + m) -
      (x : ℂ) * Qar a x) =
      (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, a n) +
        ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), a n * ((x + m - (n : ℝ) : ℝ) : ℂ) := by
  rw [Qcb a (by positivity), Qcb a hx.ne',
    Nat.floor_add_natCast hx.le]
  have hsplit (f : ℕ → ℂ) :
      (∑ n ∈ Icc 1 (⌊x⌋₊ + m), f n) =
      (∑ n ∈ Icc 1 ⌊x⌋₊, f n) + ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), f n := by
    simpa only [Ico_add_one_right_eq_Icc] using
      (sum_Ico_consecutive f (by omega : 1 ≤ ⌊x⌋₊ + 1)
        (by omega : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ + m) + 1)).symm
  rw [hsplit]
  have he : (∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((x + m - (n : ℝ) : ℝ) : ℂ)) -
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)) =
      (m : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊, a n := by
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  linear_combination he
lemma QeE (a : ℕ → ℂ) {x B : ℝ} (hx : 0 < x) (m : ℕ)
    (hB : ∀ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), ‖a n‖ ≤ B) :
    ‖∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), a n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤
      B * (m : ℝ) ^ 2 := by
  have hp (n : ℕ) (hn : n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) :
      ‖a n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤ B * m := by
    obtain ⟨hnlo, hnhi⟩ := mem_Icc.mp hn
    have hnx : x < (n : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hnlo)
    have hny : (n : ℝ) ≤ x + m := by
      have hf := Nat.floor_le hx.le
      have hn' : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) + m := by exact_mod_cast hnhi
      linarith
    have hw0 : 0 ≤ x + m - (n : ℝ) := by linarith
    have hwm : x + m - (n : ℝ) ≤ (m : ℝ) := by linarith
    have hBn := hB n (mem_Icc.mpr ⟨hnlo, hnhi⟩)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact mul_le_mul hBn hwm hw0 ((norm_nonneg _).trans hBn)
  have hc : #(Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) = m := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        ‖a n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), B * m := sum_le_sum hp
    _ = _ := by rw [sum_const, hc, nsmul_eq_mul]; ring
theorem QeP (a : ℕ → ℂ) {x B : ℝ} (hx : 0 < x)
    (m : ℕ) (hm : 0 < m)
    (hB : ∀ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), ‖a n‖ ≤ B) :
    ‖(((x + m : ℝ) : ℂ) * Qar a (x + m) -
        (x : ℂ) * Qar a x) / (m : ℂ) -
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n‖ ≤ B * m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  rw [QeD a hx m, add_div, mul_div_cancel_left₀ _ hmC,
    add_sub_cancel_left, norm_div, Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right (QeE a hx m hB) hmR.le).trans_eq
    (by field_simp)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Erdos970 Finset
lemma QcS (a : ℕ → ℂ) (ha : LSeriesSummable a 1) :
    Continuous (fun t : ℝ => LSeries a (1 + (t : ℂ) * I)) := by
  change Continuous (fun t : ℝ => ∑' n, LSeries.term a (1 + (t : ℂ) * I) n)
  refine continuous_tsum (u := fun n => ‖LSeries.term a 1 n‖) ?_ ha.norm ?_
  · intro n
    by_cases hn : n = 0
    · subst n
      simp only [LSeries.term_zero]
      exact continuous_const
    · simp_rw [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ) * I) by
          fun_prop).const_cpow (Or.inl (by exact_mod_cast hn))
      · intro t
        exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn))
  · intro n t
    simp [LSeries.norm_term_eq]
lemma QcR (a : ℕ → ℂ) (ha : LSeriesSummable a 1) (t : ℝ) :
    ‖LSeries a (1 + (t : ℂ) * I)‖ ≤ ∑' n, ‖LSeries.term a 1 n‖ := by
  apply tsum_of_norm_bounded ha.norm.hasSum
  intro n
  simp [LSeries.norm_term_eq]
lemma Qa3 (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => LSeries a (1 + (t : ℂ) * I) *
      Qad x (1 + (t : ℂ) * I)) := by
  have hk := Qbb hx (by norm_num : (1 / 2 : ℝ) ≤ 1)
  simp only [Complex.ofReal_one] at hk
  apply (hk.norm.const_mul (∑' n, ‖LSeries.term a 1 n‖)).mono'
    ((QcS a ha).aestronglyMeasurable.mul hk.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro t
  simp only [Pi.mul_apply]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (QcR a ha t) (norm_nonneg _)
lemma QcT (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Integrable (fun t : ℝ => LSeries a (1 + (t : ℂ) * I) *
      Qah x δ (1 + (t : ℂ) * I)) := by
  have hy : 0 < (1 + δ) * x := mul_pos (by linarith) hx
  have hi := (((Qa3 a ha hy).const_mul
    ((1 + δ : ℝ) : ℂ)).sub (Qa3 a ha hx)).div_const (δ : ℂ)
  apply hi.congr
  apply Filter.Eventually.of_forall
  intro t
  simp only [Pi.sub_apply]
  unfold Qah
  ring
theorem QeX (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hxnat : ∀ n : ℕ, x ≠ (n : ℝ))
    (hynat : ∀ n : ℕ, (1 + δ) * x ≠ (n : ℝ)) :
    Qag (fun s => LSeries a s * Qah x δ s) 1 =
      (((1 + δ : ℝ) : ℂ) * Qar a ((1 + δ) * x) -
        Qar a x) / (δ : ℂ) := by
  have hy : 0 < (1 + δ) * x := mul_pos (by linarith) hx
  have hxI := Qa3 a ha hx
  have hyI := Qa3 a ha hy
  have hxP := Qcg a hx (by norm_num : (1 / 2 : ℝ) ≤ 1) ha hxnat
  have hyP := Qcg a hy (by norm_num : (1 / 2 : ℝ) ≤ 1) ha hynat
  change _ = (((1 + δ : ℝ) : ℂ) * _ - _) / (δ : ℂ)
  rw [Qar, Qar, ← hxP, ← hyP]
  simp only [Qag, QaI, smul_eq_mul, Complex.ofReal_one]
  have he (t : ℝ) : LSeries a (1 + (t : ℂ) * I) *
      Qah x δ (1 + (t : ℂ) * I) =
      (((1 + δ : ℝ) : ℂ) * (LSeries a (1 + (t : ℂ) * I) *
        Qad ((1 + δ) * x) (1 + (t : ℂ) * I)) -
        LSeries a (1 + (t : ℂ) * I) * Qad x (1 + (t : ℂ) * I)) /
          (δ : ℂ) := by unfold Qah; ring
  simp_rw [he]
  rw [integral_div, integral_sub (hyI.const_mul _) hxI, integral_const_mul]
  ring
theorem QeY (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x B : ℝ} (hx : 0 < x) (m : ℕ) (hm : 0 < m)
    (hxnat : ∀ n : ℕ, x ≠ (n : ℝ))
    (hB : ∀ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), ‖a n‖ ≤ B) :
    ‖Qag (fun s => LSeries a s * Qah x (m / x) s) 1 -
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n‖ ≤ B * m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have he : (1 + (m : ℝ) / x) * x = x + m := by field_simp
  have hynat (n : ℕ) : (1 + (m : ℝ) / x) * x ≠ (n : ℝ) := by
    rw [he]
    intro h
    by_cases hmn : m ≤ n
    · apply hxnat (n - m)
      rw [Nat.cast_sub hmn]
      linarith
    · have hnm : (n : ℝ) < m := by exact_mod_cast (Nat.lt_of_not_ge hmn)
      linarith
  rw [QeX a ha hx (div_pos hmR hx) hxnat hynat, he]
  have hscale : (((1 + (m : ℝ) / x : ℝ) : ℂ) * Qar a (x + m) -
      Qar a x) / ((m : ℝ) / x : ℝ) =
      (((x + m : ℝ) : ℂ) * Qar a (x + m) -
        (x : ℂ) * Qar a x) / (m : ℂ) := by
    push_cast
    field_simp [hx.ne', Nat.ne_of_gt hm]
  rw [hscale]
  exact QeP a hx m hm hB
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
lemma QbG {T : ℝ} (hT : 0 < T) :
    (∫ t in Set.Ioi T, (1 + t ^ 2)⁻¹) ≤ T⁻¹ := by
  rw [integral_Ioi_inv_one_add_sq, ← Real.arctan_inv_of_pos hT]
  simpa using Real.le_tan (Real.arctan_nonneg.mpr (show 0 ≤ T⁻¹ by positivity)) (Real.arctan_lt_pi_div_two _)
lemma Qc4 {T : ℝ} (hT : 0 < T) :
    (∫ t in Set.Iic (-T), (1 + t ^ 2)⁻¹) ≤ T⁻¹ := by
  rw [integral_Iic_inv_one_add_sq, Real.arctan_neg]
  have h := QbG hT
  rw [integral_Ioi_inv_one_add_sq] at h
  linarith
theorem QdA (f : ℝ → ℂ) (hf : Integrable f)
    {T D : ℝ} (hT : 0 < T) (hD : 0 ≤ D)
    (hbound : ∀ t, ‖f t‖ ≤ D * (1 + t ^ 2)⁻¹) :
    ‖∫ t : ℝ, f t‖ ≤ ‖∫ t in -T..T, f t‖ + 2 * D / T := by
  have hmajor := integrable_inv_one_add_sq.const_mul D
  have hleft : ‖∫ t in Set.Iic (-T), f t‖ ≤ D / T := by
    calc
      _ ≤ ∫ t in Set.Iic (-T), D * (1 + t ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le hmajor.restrict (Filter.Eventually.of_forall hbound)
      _ = D * ∫ t in Set.Iic (-T), (1 + t ^ 2)⁻¹ := integral_const_mul _ _
      _ ≤ D * T⁻¹ := mul_le_mul_of_nonneg_left (Qc4 hT) hD
      _ = _ := by rw [div_eq_mul_inv]
  have hright : ‖∫ t in Set.Ioi T, f t‖ ≤ D / T := by
    calc
      _ ≤ ∫ t in Set.Ioi T, D * (1 + t ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le hmajor.restrict (Filter.Eventually.of_forall hbound)
      _ = D * ∫ t in Set.Ioi T, (1 + t ^ 2)⁻¹ := integral_const_mul _ _
      _ ≤ D * T⁻¹ := mul_le_mul_of_nonneg_left (QbG hT) hD
      _ = _ := by rw [div_eq_mul_inv]
  have hsplit : (∫ t : ℝ, f t) = (∫ t in Set.Iic (-T), f t) +
      (∫ t in -T..T, f t) + ∫ t in Set.Ioi T, f t := by
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.restrict hf.restrict,
      add_sub_cancel, intervalIntegral.integral_Iic_add_Ioi hf.restrict hf.restrict]
  rw [hsplit]
  have hn := (norm_add_le ((∫ t in Set.Iic (-T), f t) + ∫ t in -T..T, f t)
    (∫ t in Set.Ioi T, f t)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
  rw [mul_div_assoc]
  linarith
theorem QeV (P Q F : ℝ → ℂ)
    {x δ T U V W : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : 0 < T) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hP : ∀ t, ‖P t‖ ≤ U) (hQ : ∀ t, ‖Q t‖ ≤ V) (hF : ∀ t, ‖F t‖ ≤ W)
    (hint : Integrable (fun t : ℝ => P t * Q t * F t *
      Qah x δ (1 + (t : ℂ) * Complex.I))) :
    ‖∫ t : ℝ, P t * Q t * F t *
      Qah x δ (1 + (t : ℂ) * Complex.I)‖ ≤
      ‖∫ t in -T..T, P t * Q t * F t *
        Qah x δ (1 + (t : ℂ) * Complex.I)‖ +
        40 * x * U * V * W / (δ * T) := by
  refine (QdA _ hint hT
    (show 0 ≤ U * V * W * (20 * x / δ) by positivity) ?_).trans_eq ?_
  · intro t
    rw [norm_mul, norm_mul, norm_mul]
    calc
      _ ≤ U * V * W * (20 * x / (δ * (1 + t ^ 2))) := by
        exact mul_le_mul
          (mul_le_mul (mul_le_mul (hP t) (hQ t) (norm_nonneg _) hU)
            (hF t) (norm_nonneg _) (mul_nonneg hU hV))
          (QdV hx hδ hδ1 t) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hU hV) hW)
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  · congr 1
    ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QdN (a f : ℕ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ n, ‖a n‖ ≤ c * ArithmeticFunction.vonMangoldt n) (hf : OneBounded f) (n : ℕ) :
    ‖(LSeries.convolution a f) n‖ ≤ c * Real.log (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [LSeries.convolution_def]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, c * ArithmeticFunction.vonMangoldt p.1 := by
      apply sum_le_sum
      intro p hp
      have hp0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).2
      rw [norm_mul]
      exact (mul_le_mul (ha p.1) (hf p.2 (Nat.pos_of_ne_zero hp0)) (norm_nonneg _)
        (mul_nonneg hc ArithmeticFunction.vonMangoldt_nonneg)).trans_eq (mul_one _)
    _ = c * Real.log (n : ℝ) := by
      rw [Nat.sum_divisorsAntidiagonal (fun a _ => c * ArithmeticFunction.vonMangoldt a),
        ← mul_sum, ArithmeticFunction.vonMangoldt_sum]
lemma QeF (a b f : ℕ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ n, ‖a n‖ ≤ c * ArithmeticFunction.vonMangoldt n)
    (hb : ∀ n, ‖b n‖ ≤ ArithmeticFunction.vonMangoldt n) (hf : OneBounded f) (n : ℕ) :
    ‖(LSeries.convolution a (LSeries.convolution b f)) n‖ ≤ c * (Real.log (n : ℝ)) ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hnpos)
  have hinner (m : ℕ) : ‖(LSeries.convolution b f) m‖ ≤ Real.log (m : ℝ) := by
    simpa only [one_mul] using QdN b f (c := 1)
      (by norm_num) (fun n => by simpa using hb n) hf m
  rw [LSeries.convolution_def]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal,
        c * ArithmeticFunction.vonMangoldt p.1 * Real.log (n : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hpmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hp0 := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
      have hp2pos := Nat.pos_of_ne_zero hp0.2
      have hp2le : p.2 ≤ n := by
        rw [← hpmul]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hp0.1)
      have hlog : Real.log (p.2 : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp2pos) (by exact_mod_cast hp2le)
      rw [norm_mul]
      exact (mul_le_mul (ha p.1) (hinner p.2) (norm_nonneg _)
        (mul_nonneg hc ArithmeticFunction.vonMangoldt_nonneg)).trans
        (mul_le_mul_of_nonneg_left hlog (mul_nonneg hc ArithmeticFunction.vonMangoldt_nonneg))
    _ = c * Real.log (n : ℝ) ^ 2 := by
      rw [Nat.sum_divisorsAntidiagonal
        (fun a _ => c * ArithmeticFunction.vonMangoldt a * Real.log (n : ℝ)),
        ← sum_mul, ← mul_sum, ArithmeticFunction.vonMangoldt_sum]
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QeB (N : ℕ) :
    (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) = Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring
lemma QeC (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, (Real.log (N : ℝ) - Real.log (n : ℝ))) ≤ N := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, QeB]
  have hst := Stirling.le_log_factorial_stirling (Nat.ne_zero_of_lt hN)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlogpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  simp only [Nat.add_sub_cancel] at *
  linarith
lemma QbV (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) (hN : 1 ≤ N) :
    ‖(∑ n ∈ Icc 1 N, f n) * (Real.log (N : ℝ) : ℂ) -
      ∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)‖ ≤ (N : ℝ) := by
  let S := ∑ n ∈ Icc 1 N, f n
  let W := ∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)
  have he : S * (Real.log (N : ℝ) : ℂ) - W =
      ∑ n ∈ Icc 1 N, f n * ((Real.log (N : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) := by
    dsimp [S, W]
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum ?_).trans (QeC N hN)
  intro n hn
  have hn' := mem_Icc.mp hn
  have hlog : 0 ≤ Real.log (N : ℝ) - Real.log (n : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  exact mul_le_of_le_one_left hlog (hf n hn'.1)
theorem QdK (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)‖ + N := by
  let S := ∑ n ∈ Icc 1 N, f n
  let W := ∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)
  have hgap := QbV f hf N hN
  have hh := norm_add_le W (S * (Real.log (N : ℝ) : ℂ) - W)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hnorm : ‖S * (Real.log (N : ℝ) : ℂ)‖ = Real.log (N : ℝ) * ‖S‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogN, mul_comm]
  rw [add_sub_cancel, hnorm] at hh
  exact hh.trans (add_le_add le_rfl hgap)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qaf (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ p ∈ (Icc 1 N).filter Nat.Prime,
    (Real.log (p : ℝ) : ℂ) * f p * (∑ m ∈ Icc 1 (N / p), f m)
lemma QdI (f : ℕ → ℂ)
    (hf : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) =
      ∑ d ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt d : ℂ) * f d *
        (∑ m ∈ Icc 1 (N / d), f m) := by
  rw [QdM f hf N, Qbn
    (fun a b => (ArithmeticFunction.vonMangoldt a : ℂ) * f a * f b) N]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]
lemma Qd3 (f : ℕ → ℂ)
    (hf : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) - Qaf f N =
      ∑ d ∈ Icc 1 N, (Qaw d : ℂ) * f d *
        (∑ m ∈ Icc 1 (N / d), f m) := by
  rw [QdI f hf N, Qaf, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.Prime
  · simp [hd, Qaw, ArithmeticFunction.vonMangoldt_apply_prime hd]
  · simp [hd, Qaw]
theorem QbU (f : ℕ → ℂ) (hbound : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) (N : ℕ) :
    ‖(∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) - Qaf f N‖ ≤
      (N : ℝ) * QaB := by
  rw [Qd3 f hmul N]
  exact Qej f hbound N
theorem Qd5 (f : ℕ → ℂ) (hbound : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖Qaf f N‖ + (QaB + 1) * (N : ℝ) := by
  have he := QbU f hbound hmul N
  have ht := norm_add_le (Qaf f N)
    ((∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) - Qaf f N)
  rw [add_sub_cancel] at ht
  have hh := QdK f hbound N hN
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def halaszPrimeTerm (f : ℕ → ℂ) (N p : ℕ) : ℂ :=
  (Real.log (p : ℝ) : ℂ) * f p * (∑ m ∈ Icc 1 (N / p), f m)
noncomputable def QaQ (f : ℕ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ p ∈ sievePrimesUpTo x, halaszPrimeTerm f N p
noncomputable def QaA (f : ℕ → ℂ) (N : ℕ) (L U : ℝ) : ℂ :=
  ∑ p ∈ mrtPrimeBand L U, halaszPrimeTerm f N p
lemma Qen (f : ℕ → ℂ) (hf : OneBounded f)
    (N p : ℕ) (hp : p.Prime) :
    ‖halaszPrimeTerm f N p‖ ≤ (N : ℝ) * (Real.log (p : ℝ) / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
    apply (le_div_iff₀ hp0).mpr
    exact_mod_cast Nat.div_mul_le_self N p
  unfold halaszPrimeTerm
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  calc
    _ ≤ Real.log (p : ℝ) * 1 * ((N / p : ℕ) : ℝ) := by
      gcongr
      · exact hf p hp.pos
      · exact Qa4 f hf (N / p)
    _ ≤ Real.log (p : ℝ) * ((N : ℝ) / p) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv hlog
    _ = _ := by ring
lemma Qbq (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ‖∑ p ∈ P, halaszPrimeTerm f N p‖ ≤
      (N : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / p := by
  apply (norm_sum_le _ _).trans
  rw [mul_sum]
  exact sum_le_sum (fun p hp => Qen f hf N p (hP p hp))
lemma Qel (f : ℕ → ℂ) (N : ℕ) :
    QaQ f N N = Qaf f N := by
  have he : sievePrimesUpTo (N : ℝ) = (Icc 1 N).filter Nat.Prime := by
    ext p
    simp only [sievePrimesUpTo, Nat.floor_natCast, mem_filter, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  simp only [QaQ, he, Qaf, halaszPrimeTerm]
lemma Qb0 (f : ℕ → ℂ) (N : ℕ) {L U : ℝ} (hLU : L ≤ U) :
    QaA f N L U =
      QaQ f N U - QaQ f N L := by
  exact sum_sdiff_eq_sub (f := halaszPrimeTerm f N) (Qcx hLU)
lemma Qek (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖QaQ f N x‖ ≤ (N : ℝ) * (Real.log x + Qab) := by
  exact (Qbq f hf N _ (QaZ x)).trans
    (mul_le_mul_of_nonneg_left (Qa7 hx) (Nat.cast_nonneg _))
theorem Qep (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) (hLN : L ≤ (N : ℝ) / 2) :
    ‖Qaf f N - QaA f N L ((N : ℝ) / 2)‖ ≤
      (N : ℝ) * (Real.log L + Real.log 2 + 3 * Qab) := by
  have hN : (2 : ℝ) ≤ N := by linarith
  have hhalf : (N : ℝ) / 2 ≤ N := by linarith
  have he : Qaf f N -
      QaA f N L ((N : ℝ) / 2) =
      QaQ f N L +
        QaA f N ((N : ℝ) / 2) N := by
    rw [Qb0 f N hLN, Qb0 f N hhalf,
      Qel]
    ring
  rw [he]
  calc
    _ ≤ ‖QaQ f N L‖ +
        ‖QaA f N ((N : ℝ) / 2) N‖ := norm_add_le _ _
    _ ≤ (N : ℝ) * (Real.log L + Qab) +
        (N : ℝ) * (Real.log 2 + 2 * Qab) := by
      apply add_le_add (Qek f hf N hL)
      exact (Qbq f hf N _ (fun _ hp => QaM hp)).trans
        (mul_le_mul_of_nonneg_left (QeQ hN) (Nat.cast_nonneg _))
    _ = _ := by ring
theorem QeG (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) (hLN : L ≤ (N : ℝ) / 2) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖QaA f N L ((N : ℝ) / 2)‖ +
        (N : ℝ) * (Real.log L + Real.log 2 + 3 * Qab +
          QaB + 1) := by
  have hN : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have ht := Qep f hf N hL hLN
  have hm := Qd5 f hf hmul N hN
  have hn := norm_add_le (QaA f N L ((N : ℝ) / 2))
    (Qaf f N - QaA f N L ((N : ℝ) / 2))
  rw [add_sub_cancel] at hn
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qeb (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (M : ℕ) (hM : 1 ≤ M) :
    ‖(∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
      Qaf f M‖ ≤ (QaB + 1) * (M : ℝ) := by
  have he := QbV f hf M hM
  have hp := QbU f hf hmul M
  have ht := norm_add_le
    ((∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
      ∑ n ∈ Icc 1 M, f n * (Real.log (n : ℝ) : ℂ))
    ((∑ n ∈ Icc 1 M, f n * (Real.log (n : ℝ) : ℂ)) -
      Qaf f M)
  rw [sub_add_sub_cancel] at ht
  linarith
noncomputable def Qav : ℝ :=
  QaB + 1 + Real.log 2
lemma Qa2 : 0 ≤ Qav := by
  unfold Qav
  have hC := Qbj
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith
lemma Qew (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (M : ℕ) (hM : 1 ≤ M) {x : ℝ} (hMx : (M : ℝ) ≤ x) (hxM : x ≤ 2 * M) :
    ‖(∑ n ∈ Icc 1 M, f n) * (Real.log x : ℂ) -
      Qaf f M‖ ≤ Qav * x := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hx0 : 0 < x := hM0.trans_le hMx
  have hlog0 : 0 ≤ Real.log x - Real.log (M : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log hM0 hMx)
  have hlog2 : Real.log x - Real.log (M : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_log hx0 hxM
    rw [Real.log_mul (by norm_num) hM0.ne'] at h
    linarith
  have he : (∑ n ∈ Icc 1 M, f n) * (Real.log x : ℂ) -
      Qaf f M =
      (∑ n ∈ Icc 1 M, f n) * ((Real.log x - Real.log (M : ℝ) : ℝ) : ℂ) +
      ((∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
        Qaf f M) := by push_cast; ring
  rw [he]
  calc
    _ ≤ ‖(∑ n ∈ Icc 1 M, f n) * ((Real.log x - Real.log (M : ℝ) : ℝ) : ℂ)‖ +
        ‖(∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
          Qaf f M‖ := norm_add_le _ _
    _ ≤ (M : ℝ) * Real.log 2 + (QaB + 1) * M := by
      apply add_le_add _ (Qeb f hf hmul M hM)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
      exact mul_le_mul (Qa4 f hf M) hlog2 hlog0 (Nat.cast_nonneg _)
    _ = Qav * (M : ℝ) := by unfold Qav; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hMx Qa2
lemma Qev (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (M : ℕ) (hM : 1 ≤ M) {x : ℝ} (hx : 1 < x)
    (hMx : (M : ℝ) ≤ x) (hxM : x ≤ 2 * M) :
    ‖(∑ n ∈ Icc 1 M, f n) - Qaf f M / (Real.log x : ℂ)‖ ≤
      Qav * x / Real.log x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hc : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hlog
  have he : (∑ n ∈ Icc 1 M, f n) - Qaf f M / (Real.log x : ℂ) =
      ((∑ n ∈ Icc 1 M, f n) * (Real.log x : ℂ) -
        Qaf f M) / (Real.log x : ℂ) := by field_simp
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog]
  exact div_le_div_of_nonneg_right (Qew f hf hmul M hM hMx hxM)
    hlog.le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaD (f : ℕ → ℂ) (N : ℕ) (L : ℝ) : ℂ :=
  ∑ p ∈ mrtPrimeBand L ((N : ℝ) / 2),
    (Real.log (p : ℝ) : ℂ) * f p *
      (Qaf f (N / p) / (Real.log ((N : ℝ) / p) : ℂ))
lemma Qdh {N p : ℕ} (hp : 0 < p) (hpN : 2 * p ≤ N) :
    1 ≤ N / p ∧ ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p ∧
      (N : ℝ) / p ≤ 2 * ((N / p : ℕ) : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hM : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  refine ⟨hM, ?_, ?_⟩
  · apply (le_div_iff₀ hp0).mpr
    exact_mod_cast Nat.div_mul_le_self N p
  · have hmod : ((N % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt N hp
    have hid : ((N % p : ℕ) : ℝ) + (p : ℝ) * ((N / p : ℕ) : ℝ) = N := by
      exact_mod_cast Nat.mod_add_div N p
    have hM1 : (1 : ℝ) ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast hM
    apply (div_le_iff₀ hp0).mpr
    nlinarith
theorem Qdi (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ‖QaA f N L ((N : ℝ) / 2) -
        QaD f N L‖ ≤
      Qav * (N : ℝ) *
        ∑ p ∈ mrtPrimeBand L ((N : ℝ) / 2),
          Real.log (p : ℝ) / ((p : ℝ) * Real.log ((N : ℝ) / p)) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hL0 : 0 ≤ L := by linarith
  unfold QaA QaD halaszPrimeTerm
  rw [← sum_sub_distrib, mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  have hprime := QaM hp
  have hb := Qbw hL0 (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2) hp
  have hpN : 2 * p ≤ N := by exact_mod_cast (show 2 * (p : ℝ) ≤ N by linarith)
  obtain ⟨hM, hMx, hxM⟩ := Qdh hprime.pos hpN
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hx : 1 < (N : ℝ) / p := by
    have hh : (2 : ℝ) ≤ (N : ℝ) / p := (le_div_iff₀ hp0).mpr (by linarith)
    linarith
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
  rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hlog]
  calc
    _ ≤ Real.log (p : ℝ) * 1 *
        (Qav * ((N : ℝ) / p) / Real.log ((N : ℝ) / p)) := by
      gcongr
      · exact hf p hprime.pos
      · exact Qev f hf hmul (N / p) hM hx hMx hxM
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QbK (a b : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (LSeries.convolution a b) n) =
      ∑ p ∈ Icc 1 N, a p * ∑ m ∈ Icc 1 (N / p), b m := by
  simp_rw [LSeries.convolution_def]
  rw [Qbs (fun p m => a p * b m) N,
    Qbn (fun p m => a p * b m) N]
  exact sum_congr rfl (fun p _ => (mul_sum _ _ _).symm)
lemma Qdu (P : Finset ℕ) (a b : ℕ → ℂ) (N : ℕ)
    (hP : P ⊆ Icc 1 N) :
    (∑ n ∈ Icc 1 N, (LSeries.convolution (Qan P a) b) n) =
      ∑ p ∈ P, a p * ∑ m ∈ Icc 1 (N / p), b m := by
  rw [QbK]
  rw [← sum_subset hP (fun p _ hp => by simp [Qan, hp])]
  apply sum_congr rfl
  intro p hp
  simp [Qan, hp]
lemma Qem (f : ℕ → ℂ) (N M : ℕ) (hMN : M ≤ N)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ q, q.Prime → q ≤ M → q ∈ Q) :
    (∑ n ∈ Icc 1 M,
      (LSeries.convolution (Qan Q (fun q => (Real.log (q : ℝ) : ℂ) * f q)) (Qai f N)) n) = Qaf f M := by
  rw [QbK, Qaf, sum_filter]
  apply sum_congr rfl
  intro p hp
  have hpM := (mem_Icc.mp hp).2
  have hs : (∑ m ∈ Icc 1 (M / p), Qai f N m) =
      ∑ m ∈ Icc 1 (M / p), f m := by
    apply sum_congr rfl
    intro m hm
    exact Qey (mem_Icc.mp hm).1
      (((mem_Icc.mp hm).2.trans (Nat.div_le_self M p)).trans hMN)
  rw [hs]
  by_cases hprime : p.Prime
  · simp [Qan, hcover p hprime hpM, hprime]
  · have hpQ : p ∉ Q := fun h => hprime (hQ p h)
    simp [Qan, hpQ, hprime]
theorem Qdz (f : ℕ → ℂ) (N : ℕ) (P Q : Finset ℕ)
    (hP : P ⊆ Icc 1 N) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ p ∈ P, ∀ q, q.Prime → q ≤ N / p → q ∈ Q) :
    (∑ n ∈ Icc 1 N,
      (LSeries.convolution (Qan P
          (fun p => (Real.log (p : ℝ) : ℂ) * f p / (Real.log ((N : ℝ) / p) : ℂ))) (LSeries.convolution (Qan Q (fun q => (Real.log (q : ℝ) : ℂ) * f q)) (Qai f N))) n) =
      ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * f p *
        (Qaf f (N / p) / (Real.log ((N : ℝ) / p) : ℂ)) := by
  rw [Qdu P _ _ N hP]
  apply sum_congr rfl
  intro p hp
  rw [Qem f N (N / p) (Nat.div_le_self N p) Q hQ (hcover p hp)]
  ring
lemma Qez (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ) :
    OneBounded (Qai f N) := by
  intro n hn
  unfold Qai
  split_ifs
  · exact hf n hn
  · simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex MeasureTheory
open _root_.Erdos970 (QaI Qag)
open scoped Classical
lemma QeR (G : ℂ → ℂ) :
    ‖Qag G 1‖ ≤ ‖∫ t : ℝ, G (1 + (t : ℂ) * I)‖ := by
  have hnorm : ‖(1 / (2 * Real.pi * I) : ℂ)‖ ≤ 1 := by
    have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    simp only [norm_div, norm_one, norm_mul, norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
    exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr hp
  simp only [Qag, QaI, smul_eq_mul, norm_mul, norm_I,
    one_mul, Complex.ofReal_one]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg (∫ t : ℝ, G (1 + (t : ℂ) * I)))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
noncomputable def QaL (f : ℕ → ℂ) (N : ℕ) (P : Finset ℕ) : ℂ :=
  ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * f p *
    (Qaf f (N / p) / (Real.log ((N : ℝ) / p) : ℂ))
lemma Qd6 (f : ℕ → ℂ) (hf : OneBounded f)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖Qaf f N‖ ≤ (N : ℝ) * (Real.log N + Qab) := by
  have hp := Qbq f hf N ((Icc 1 N).filter Nat.Prime)
    (fun p hp => (mem_filter.mp hp).2)
  have hs : (Icc 1 N).filter Nat.Prime = sievePrimesUpTo (N : ℝ) := by
    ext p
    simp only [sievePrimesUpTo, Nat.floor_natCast, mem_filter, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩
  change ‖Qaf f N‖ ≤ _ at hp
  rw [hs] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    (Qa7 (by exact_mod_cast hN)) (Nat.cast_nonneg _))
lemma Qd4 (f : ℕ → ℂ) (hf : OneBounded f)
    {M : ℕ} {y : ℝ} (hy : 2 ≤ y) (hMy : (M : ℝ) ≤ y) :
    ‖Qaf f M / (Real.log y : ℂ)‖ ≤
      (1 + Qab / Real.log 2) * y := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hly : 0 < Real.log y := htwo.trans_le hlog
  have hMertens := QaJ
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hly]
  by_cases hM : M = 0
  · subst M
    simp only [Qaf, Icc_eq_empty_of_lt (by omega : 0 < 1),
      filter_empty, sum_empty, norm_zero, zero_div]
    positivity
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
    have hLM : Real.log (M : ℝ) ≤ Real.log y :=
      Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hM)) hMy
    calc
      _ ≤ ((M : ℝ) * (Real.log M + Qab)) / Real.log y :=
        div_le_div_of_nonneg_right (Qd6 f hf hM1) hly.le
      _ ≤ (y * (Real.log y + Qab)) / Real.log y := by
        apply div_le_div_of_nonneg_right _ hly.le
        exact mul_le_mul hMy (add_le_add hLM le_rfl)
          (add_nonneg (Real.log_nonneg (by exact_mod_cast hM1)) hMertens) (by linarith)
      _ = (1 + Qab / Real.log y) * y := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact add_le_add le_rfl (div_le_div_of_nonneg_left hMertens htwo hlog)
theorem Qdy : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℕ → ℂ), OneBounded f → ∀ (N : ℕ) (v : ℝ), 0 < N → Real.log 2 ≤ v →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧
      v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v) →
      ‖QaL f N P‖ ≤ C * N * v := by
  let K := 1 + Qab / Real.log 2
  let L := 1 + 2 * Qab / Real.log 2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM := QaJ
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨K * L, mul_pos hK hL, ?_⟩
  intro f hf N v hN hv P hP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm := Qbp hN0 hv P hP
  have hp (p : ℕ) (hp : p ∈ P) :
      ‖(Real.log (p : ℝ) : ℂ) * f p *
        (Qaf f (N / p) / (Real.log ((N : ℝ) / p) : ℂ))‖ ≤
        K * N * (Real.log (p : ℝ) / p) := by
    have hprime := (hP p hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hy0 : 0 < (N : ℝ) / p := div_pos hN0 hp0
    have hy : (2 : ℝ) ≤ (N : ℝ) / p :=
      (Real.log_le_log_iff (by norm_num) hy0).mp (hv.trans (hP p hp).2.1)
    have hquot : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le))]
    calc
      _ ≤ Real.log (p : ℝ) * 1 * (K * ((N : ℝ) / p)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hf p hprime.pos) (by positivity))
          (Qd4 f hf hy hquot) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [K]; ring
  calc
    _ ≤ ∑ p ∈ P, ‖(Real.log (p : ℝ) : ℂ) * f p *
        (Qaf f (N / p) / (Real.log ((N : ℝ) / p) : ℂ))‖ := norm_sum_le _ _
    _ ≤ K * N * ∑ p ∈ P, Real.log (p : ℝ) / p := by rw [mul_sum]; exact sum_le_sum hp
    _ ≤ K * N * (L * v) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qfc (N : ℕ) :
    ∀ n : ℕ, (N : ℝ) + 1 / 2 ≠ (n : ℝ) := by
  intro n he
  have hh : (2 : ℝ) * (N : ℝ) + 1 = 2 * (n : ℝ) := by linarith
  have hn : 2 * N + 1 = 2 * n := by exact_mod_cast hh
  omega
lemma Qfb (N : ℕ) :
    ⌊(N : ℝ) + 1 / 2⌋₊ = N := by
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor <;> linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def halaszBandIndex (y : ℝ) : ℕ := Nat.log 2 ⌊y / Real.log 2⌋₊
noncomputable def halaszBandScale (j : ℕ) : ℝ := Real.log 2 * 2 ^ j
lemma QbD {y : ℝ} (hy : Real.log 2 ≤ y) :
    halaszBandScale (halaszBandIndex y) ≤ y ∧
      y < 2 * halaszBandScale (halaszBandIndex y) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy0 : 0 ≤ y / Real.log 2 := div_nonneg (htwo.le.trans hy) htwo.le
  have hfloor : 1 ≤ ⌊y / Real.log 2⌋₊ :=
    (Nat.le_floor_iff hy0).mpr ((le_div_iff₀ htwo).mpr (by simpa using hy))
  have hlow := Nat.pow_log_le_self 2 (by omega : ⌊y / Real.log 2⌋₊ ≠ 0)
  have hhigh := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊y / Real.log 2⌋₊
  have hlowR : (2 : ℝ) ^ halaszBandIndex y ≤ (⌊y / Real.log 2⌋₊ : ℝ) := by
    exact_mod_cast hlow
  have hhighR : (⌊y / Real.log 2⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (halaszBandIndex y + 1) := by
    exact_mod_cast hhigh
  constructor
  · have h := hlowR.trans (Nat.floor_le hy0)
    have hh := (le_div_iff₀ htwo).mp h
    simpa only [halaszBandScale, mul_comm] using hh
  · have h := (Nat.lt_floor_add_one (y / Real.log 2)).trans_le hhighR
    have hh := (div_lt_iff₀ htwo).mp h
    simpa only [halaszBandScale, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hh
lemma QcU {y Y : ℝ} (hyY : y ≤ Y) :
    halaszBandIndex y ≤ halaszBandIndex Y := by
  apply Nat.log_mono_right
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right hyY (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
noncomputable def QaK (P : Finset ℕ) (X : ℝ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p : ℕ => halaszBandIndex (Real.log (X / p)) = j)
lemma Qd0 (P : Finset ℕ) {X : ℝ} {j p : ℕ}
    (hP : ∀ p ∈ P, Real.log 2 ≤ Real.log (X / p))
    (hp : p ∈ QaK P X j) :
    halaszBandScale j ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * halaszBandScale j := by
  obtain ⟨hpP, hpj⟩ := mem_filter.mp hp
  simpa only [hpj] using QbD (hP p hpP)
theorem Qd1 (P : Finset ℕ) {X Y : ℝ}
    (hP : ∀ p ∈ P, Real.log (X / p) ≤ Y) (a : ℕ → ℂ) :
    (∑ p ∈ P, a p) =
      ∑ j ∈ range (halaszBandIndex Y + 1), ∑ p ∈ QaK P X j, a p := by
  symm
  apply sum_fiberwise_of_maps_to
  intro p hp
  exact mem_range.mpr (Nat.lt_succ_of_le (QcU (hP p hp)))
lemma Qc1 (j : ℕ) : Real.log 2 ≤ halaszBandScale j := by
  have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  simpa only [mul_one, halaszBandScale] using
    mul_le_mul_of_nonneg_left hp (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qc2 (J : ℕ) :
    (∑ j ∈ range J, halaszBandScale j) = Real.log 2 * ((2 : ℝ) ^ J - 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [sum_range_succ, ih]
      simp only [halaszBandScale, pow_succ]
      ring
lemma QbE (J : ℕ) :
    (∑ j ∈ range J, halaszBandScale j) ≤ halaszBandScale J := by
  rw [Qc2]
  dsimp [halaszBandScale]
  have htwo := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  nlinarith
lemma QcV (J : ℕ) :
    (∑ j ∈ range J, (halaszBandScale j)⁻¹) =
      (2 / Real.log 2) * (1 - ((2 : ℝ)⁻¹) ^ J) := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [sum_range_succ, ih]
      simp only [halaszBandScale, mul_inv_rev, inv_pow, pow_succ]
      ring
lemma QcW (J : ℕ) :
    (∑ j ∈ range J, (halaszBandScale j)⁻¹) ≤ 2 / Real.log 2 := by
  rw [QcV]
  have htwo : 0 ≤ 2 / Real.log 2 := by positivity
  have hp : 0 ≤ ((2 : ℝ)⁻¹) ^ J := by positivity
  nlinarith
lemma QcY {A : ℝ} (_hA : 0 ≤ A) (J k : ℕ) (hk : k ≤ J) :
    (∑ j ∈ range J, min A (halaszBandScale j)) ≤
      halaszBandScale k + (J - k : ℕ) * A := by
  rw [← sum_range_add_sum_Ico _ hk]
  have hfirst : (∑ j ∈ range k, min A (halaszBandScale j)) ≤ halaszBandScale k :=
    (sum_le_sum (fun j _ => min_le_right _ _)).trans (QbE k)
  have hlast : (∑ j ∈ Ico k J, min A (halaszBandScale j)) ≤ (J - k : ℕ) * A := by
    apply (sum_le_sum (fun j _ => min_le_left _ _)).trans_eq
    simp
  exact add_le_add hfirst hlast
theorem Qc0 : ∃ C : ℝ, 0 < C ∧
    ∀ (J : ℕ) (V M : ℝ), 0 ≤ V → 0 ≤ M → halaszBandScale J ≤ 2 * V →
      (∑ j ∈ range J, min (V * Real.exp (-M)) (halaszBandScale j)) ≤
        C * V * (M + 1) * Real.exp (-M) := by
  let C := 1 / Real.log 2 + 3
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro J V M hV hM htop
  let r : ℕ := ⌈M / Real.log 2⌉₊
  let A := V * Real.exp (-M)
  have hA : 0 ≤ A := mul_nonneg hV (Real.exp_pos _).le
  have hrlo : M / Real.log 2 ≤ (r : ℝ) := Nat.le_ceil _
  have hrhi : (r : ℝ) < M / Real.log 2 + 1 := Nat.ceil_lt_add_one (div_nonneg hM htwo.le)
  have hpow : Real.exp M ≤ (2 : ℝ) ^ r := by
    have h := Real.exp_le_exp.mpr ((div_le_iff₀ htwo).mp hrlo)
    simpa only [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h
  have hsum : (∑ j ∈ range J, min A (halaszBandScale j)) ≤ ((r : ℝ) + 2) * A := by
    by_cases hrJ : r ≤ J
    · have hscale : halaszBandScale (J - r) ≤ 2 * A := by
        have hmul : halaszBandScale (J - r) * (2 : ℝ) ^ r = halaszBandScale J := by
          dsimp [halaszBandScale]
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hrJ]
        calc
          _ = halaszBandScale J / (2 : ℝ) ^ r := by rw [← hmul]; field_simp
          _ ≤ 2 * V / (2 : ℝ) ^ r := div_le_div_of_nonneg_right htop (by positivity)
          _ ≤ 2 * V / Real.exp M := div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hpow
          _ = 2 * A := by dsimp [A]; rw [Real.exp_neg]; ring
      have hs := QcY hA J (J - r) (Nat.sub_le _ _)
      have hcard : J - (J - r) = r := Nat.sub_sub_self hrJ
      rw [hcard] at hs
      nlinarith
    · have hcount : (J : ℝ) ≤ r := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hrJ))
      have hs : (∑ j ∈ range J, min A (halaszBandScale j)) ≤ (J : ℝ) * A := by
        apply (sum_le_sum (fun j _ => min_le_left _ _)).trans_eq
        simp
      nlinarith
  have hlinear : (r : ℝ) + 2 ≤ C * (M + 1) := by
    have hi : 0 ≤ 1 / Real.log 2 := by positivity
    dsimp [C]
    rw [div_eq_mul_inv] at hrhi
    simp only [one_div] at hi ⊢
    nlinarith
  calc
    _ ≤ ((r : ℝ) + 2) * A := hsum
    _ ≤ (C * (M + 1)) * A := mul_le_mul_of_nonneg_right hlinear hA
    _ = _ := by dsimp [A]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qae (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, c n
theorem QcK (c : ℕ → ℝ) (α a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ t in a..b, f t) =
      f b * (Qae c b - α * b) -
      f a * (Qae c a - α * a) -
      ∫ t in a..b, deriv f t * (Qae c t - α * t) := by
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    hdf.intervalIntegrable_of_Icc hab
  have hdmain : IntervalIntegrable (fun t => deriv f t * t) volume a b :=
    hdfi.mul_continuousOn continuous_id.continuousOn
  have hsum : IntervalIntegrable
      (fun t => deriv f t * Qae c t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc c ha
      (hdf.integrableOn_Icc)
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha hab hf hdf.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  change (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) =
    f b * Qae c b - f a * Qae c a -
      ∫ t in a..b, deriv f t * Qae c t at hAbel
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx => (hf x (by simpa [Set.uIcc_of_le hab] using hx)).hasDerivAt)
    (fun x (_ : x ∈ Set.uIcc a b) => hasDerivAt_id x) hdfi intervalIntegrable_const
  simp only [id_eq] at hparts
  have hsplit : (∫ t in a..b, deriv f t * t + f t * 1) =
      (∫ t in a..b, deriv f t * t) + ∫ t in a..b, f t := by
    simp only [mul_one]
    exact intervalIntegral.integral_add hdmain hfi
  rw [hsplit] at hparts
  have herr : (∫ t in a..b, deriv f t * (Qae c t - α * t)) =
      (∫ t in a..b, deriv f t * Qae c t) -
        α * (∫ t in a..b, deriv f t * t) := by
    simp only [mul_sub, show ∀ t, deriv f t * (α * t) = α * (deriv f t * t) by
      intro t; ring]
    rw [intervalIntegral.integral_sub hsum (hdmain.const_mul α),
      intervalIntegral.integral_const_mul]
  rw [herr, hAbel]
  linear_combination -α * hparts
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qax (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) / n else 0
lemma Qer (x : ℝ) :
    Qae Qax x =
      ∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p := by
  have he : Icc 0 ⌊x⌋₊ = Iic ⌊x⌋₊ := by ext n; simp
  simp only [Qae, he, sievePrimesUpTo, Qax, sum_filter]
lemma Qeq (f : ℝ → ℝ) {a b : ℝ} :
    (∑ p ∈ mrtPrimeBand a b, f p * (Real.log (p : ℝ) / p)) =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * Qax n := by
  have he : mrtPrimeBand a b = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext n
    simp only [mrtPrimeBand, sievePrimesUpTo, mem_sdiff, mem_filter, mem_Iic, mem_Ioc]
    by_cases hn : n.Prime <;> simp [hn, not_le, and_comm]
  rw [he, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : n.Prime <;> simp [Qax, hn]
theorem Qeg (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ p ∈ mrtPrimeBand a b, f p * (Real.log (p : ℝ) / p)) -
        (∫ t in a..b, f t / t) =
      f b * (Qae Qax b - Real.log b) -
      f a * (Qae Qax a - Real.log a) -
      ∫ t in a..b, deriv f t *
        (Qae Qax t - Real.log t) := by
  have hxn : ∀ x ∈ Set.Icc a b, x ≠ 0 := fun x hx => (ha.trans_le hx.1).ne'
  have hclog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b := hdf.intervalIntegrable_of_Icc hab
  have hlogi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b :=
    (continuousOn_id.inv₀ hxn).intervalIntegrable_of_Icc hab
  have hfi : IntervalIntegrable (fun x => f x / x) volume a b :=
    (hfc.div continuousOn_id hxn).intervalIntegrable_of_Icc hab
  have hdmain : IntervalIntegrable (fun x => deriv f x * Real.log x) volume a b :=
    (hdf.mul hclog).intervalIntegrable_of_Icc hab
  have hsum : IntervalIntegrable
      (fun t => deriv f t * Qae Qax t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc Qax ha.le hdf.integrableOn_Icc
  have hAbel := sum_mul_eq_sub_sub_integral_mul Qax ha.le hab hf
    hdf.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab, ← Qeq f] at hAbel
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx => (hf x (by simpa [Set.uIcc_of_le hab] using hx)).hasDerivAt)
    (fun x hx => Real.hasDerivAt_log (hxn x (by simpa [Set.uIcc_of_le hab] using hx)))
    hdfi hlogi
  have hsplit : (∫ t in a..b, deriv f t * Real.log t + f t * t⁻¹) =
      (∫ t in a..b, deriv f t * Real.log t) + ∫ t in a..b, f t / t := by
    simp only [← div_eq_mul_inv]
    exact intervalIntegral.integral_add hdmain hfi
  rw [hsplit] at hparts
  have herr : (∫ t in a..b, deriv f t *
      (Qae Qax t - Real.log t)) =
      (∫ t in a..b, deriv f t * Qae Qax t) -
      ∫ t in a..b, deriv f t * Real.log t := by
    simp only [mul_sub]
    exact intervalIntegral.integral_sub hsum hdmain
  rw [herr, hAbel]
  dsimp [Qae] at *
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
noncomputable def Qau (X x : ℝ) : ℝ :=
  (Real.log X - Real.log x)⁻¹
lemma QaT {X x : ℝ} (hx : 0 < x) (hxX : x < X) :
    0 < Real.log X - Real.log x := sub_pos.mpr (Real.log_lt_log hx hxX)
lemma Qbl {X x : ℝ} (hx : 0 < x) (hxX : x < X) :
    HasDerivAt (Qau X)
      (x⁻¹ / (Real.log X - Real.log x) ^ 2) x := by
  have hg := (hasDerivAt_const x (Real.log X)).sub (Real.hasDerivAt_log hx.ne')
  have hd := hg.inv (ne_of_gt (QaT hx hxX))
  convert! hd using 1
  · simp only [Pi.sub_apply, zero_sub, neg_neg]
lemma Qdg {X x : ℝ} (hx : 0 < x) (hxX : x < X) :
    HasDerivAt (fun y => -Real.log (Real.log X - Real.log y))
      (Qau X x / x) x := by
  have hg := (hasDerivAt_const x (Real.log X)).sub (Real.hasDerivAt_log hx.ne')
  have hd := ((Real.hasDerivAt_log (ne_of_gt (QaT hx hxX))).comp x hg).neg
  convert! hd using 1
  · simp only [zero_sub, Qau]
    ring
lemma Qdc {X a b : ℝ} (ha : 0 < a)
    (hbX : b < X) : ContinuousOn (deriv (Qau X)) (Set.Icc a b) := by
  have hxn (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
  have hgap (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log X - Real.log x ≠ 0 :=
    (QaT (ha.trans_le hx.1) (hx.2.trans_lt hbX)).ne'
  have hlog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
  apply ContinuousOn.congr (f := fun x => x⁻¹ / (Real.log X - Real.log x) ^ 2)
  · exact (continuousOn_id.inv₀ hxn).div
      ((continuousOn_const.sub hlog).pow 2) (fun x hx => pow_ne_zero 2 (hgap x hx))
  · intro x hx
    exact (Qbl (ha.trans_le hx.1) (hx.2.trans_lt hbX)).deriv
lemma Qdd {X a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbX : b < X) :
    (∫ t in a..b, Qau X t / t) =
      Real.log (Real.log X - Real.log a) - Real.log (Real.log X - Real.log b) := by
  have hf : ContinuousOn (fun t => Qau X t / t) (Set.Icc a b) := by
    have hxn (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
    have hgap (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log X - Real.log x ≠ 0 :=
      (QaT (ha.trans_le hx.1) (hx.2.trans_lt hbX)).ne'
    have hlog : ContinuousOn Real.log (Set.Icc a b) :=
      fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
    exact ((continuousOn_const.sub hlog).inv₀ hgap).div continuousOn_id hxn
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => Qdg
      (ha.trans_le (show x ∈ Set.Icc a b from by simpa [Set.uIcc_of_le hab] using hx).1)
      ((show x ∈ Set.Icc a b from by simpa [Set.uIcc_of_le hab] using hx).2.trans_lt hbX))
    (hf.intervalIntegrable_of_Icc hab)
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qde {X a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbX : b < X) :
    (∑ p ∈ mrtPrimeBand a b,
      Qau X p * (Real.log (p : ℝ) / p)) ≤
      Real.log (Real.log X - Real.log a) - Real.log (Real.log X - Real.log b) +
        2 * Qab * Qau X b := by
  let w := Qau X
  let E := fun x => Qae Qax x - Real.log x
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hxpos (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := ha0.trans_le hx.1
  have hxX (x : ℝ) (hx : x ∈ Set.Icc a b) : x < X := hx.2.trans_lt hbX
  have hwpos (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 ≤ w x :=
    inv_nonneg.mpr (QaT (hxpos x hx) (hxX x hx)).le
  have hE (x : ℝ) (hx : x ∈ Set.Icc a b) : |E x| ≤ Qab := by
    dsimp [E]
    rw [Qer]
    exact Qa6 (ha.trans hx.1)
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt w (deriv w x) x :=
    (Qbl (hxpos x hx) (hxX x hx)).differentiableAt.hasDerivAt
  have hdc : ContinuousOn (deriv w) (Set.Icc a b) :=
    Qdc ha0 hbX
  have hdi : IntervalIntegrable (deriv w) volume a b := hdc.intervalIntegrable_of_Icc hab
  have hint : (∫ x in a..b, deriv w x) = w b - w a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (by simpa [Set.uIcc_of_le hab] using hx)) hdi
  have hi : |∫ x in a..b, deriv w x * E x| ≤ Qab * (w b - w a) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun x => deriv w x * E x) (g := fun x => Qab * deriv w x) hab
      (Filter.Eventually.of_forall (fun x hx => by
        have hxi : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
        have hd0 : 0 ≤ deriv w x := by
          rw [(Qbl (hxpos x hxi) (hxX x hxi)).deriv]
          exact div_nonneg (inv_nonneg.mpr (hxpos x hxi).le) (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd0]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hE x hxi) hd0))
      (hdi.const_mul Qab)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, hint] at hb
    exact hb
  have hAbel := Qeg a b ha0 hab w
    (fun x hx => (hd x hx).differentiableAt) hdc
  rw [Qdd ha0 hab hbX] at hAbel
  change _ = w b * E b - w a * E a - _ at hAbel
  have heb := mul_le_mul_of_nonneg_left (abs_le.mp (hE b ⟨hab, le_rfl⟩)).2
    (hwpos b ⟨hab, le_rfl⟩)
  have hea := mul_le_mul_of_nonneg_left (abs_le.mp (hE a ⟨le_rfl, hab⟩)).1
    (hwpos a ⟨le_rfl, hab⟩)
  have hilow := (abs_le.mp hi).1
  dsimp [w] at *
  linarith
theorem Qdf {X L : ℝ} (hL : 1 ≤ L) (hLX : L ≤ X / 2) :
    (∑ p ∈ mrtPrimeBand L (X / 2),
      Real.log (p : ℝ) / ((p : ℝ) * Real.log (X / p))) ≤
      Real.log (Real.log X) - Real.log (Real.log 2) +
        2 * Qab / Real.log 2 := by
  have hX : 2 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hhX : X / 2 < X := by linarith
  have he : Real.log X - Real.log (X / 2) = Real.log 2 := by
    rw [Real.log_div hX0.ne' (by norm_num)]
    ring
  have hgap := QaT hL0 (lt_of_le_of_lt hLX hhX)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hmain := Real.log_le_log hgap (show Real.log X - Real.log L ≤ Real.log X by linarith)
  have hb := Qde hL hLX hhX
  have hsum : (∑ p ∈ mrtPrimeBand L (X / 2),
      Real.log (p : ℝ) / ((p : ℝ) * Real.log (X / p))) =
      ∑ p ∈ mrtPrimeBand L (X / 2),
        Qau X p * (Real.log (p : ℝ) / p) := by
    apply sum_congr rfl
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (QaM hp).pos
    rw [Real.log_div hX0.ne' hp0.ne', Qau]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hsum]
  dsimp [Qau]
  simp only [Qau, he, ← div_eq_mul_inv] at hb
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def QaO : ℝ :=
  -Real.log (Real.log 2) + 2 * Qab / Real.log 2
theorem Qdk (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) (hLN : L ≤ (N : ℝ) / 2) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖QaD f N L‖ + (N : ℝ) *
        (Real.log L + Real.log 2 + 3 * Qab +
          QaB + 1 + Qav *
            (Real.log (Real.log N) + QaO)) := by
  have hmass := Qdf hL hLN
  have hm := Qdi f hf hmul N hL
  have hC : 0 ≤ Qav * (N : ℝ) :=
    mul_nonneg Qa2 (Nat.cast_nonneg _)
  have herr : ‖QaA f N L ((N : ℝ) / 2) -
      QaD f N L‖ ≤
      Qav * (N : ℝ) *
        (Real.log (Real.log N) + QaO) := by
    apply hm.trans
    apply mul_le_mul_of_nonneg_left _ hC
    simpa only [QaO, sub_eq_add_neg, add_assoc] using hmass
  have hn := norm_add_le (QaD f N L)
    (QaA f N L ((N : ℝ) / 2) - QaD f N L)
  rw [add_sub_cancel] at hn
  have ht := QeG f hf hmul N hL hLN
  nlinarith
noncomputable def QaS : ℝ :=
  4 + (Real.log 2 + 3 * Qab + QaB + 1) +
    Qav * (1 + |QaO|)
lemma QcP : 0 ≤ QaS := by
  have hm := QaJ
  have hp := Qbj
  have hi := Qa2
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold QaS
  positivity
theorem Qdl (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) (hlog : 1 ≤ Real.log (Real.log (N : ℝ)))
    (hL : 1 ≤ Real.log (N : ℝ) ^ 16)
    (hLN : Real.log (N : ℝ) ^ 16 ≤ (N : ℝ) / 2) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖QaD f N (Real.log (N : ℝ) ^ 16)‖ +
        (QaS + 12) * (N : ℝ) * Real.log (Real.log N) := by
  have hb := Qdk f hf hmul N hL hLN
  have hpow : Real.log (Real.log (N : ℝ) ^ 16) = 16 * Real.log (Real.log (N : ℝ)) := by
    rw [Real.log_pow]
    norm_num
  rw [hpow] at hb
  have hA : 0 ≤ Real.log 2 + 3 * Qab + QaB + 1 := by
    have hm := QaJ
    have hp := Qbj
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hi := Qa2
  have hsmall := mul_le_mul_of_nonneg_left hlog hA
  have hD : QaO ≤ |QaO| *
      Real.log (Real.log (N : ℝ)) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlog)
  have hprod := mul_le_mul_of_nonneg_left hD hi
  have hscalar : 16 * Real.log (Real.log (N : ℝ)) + Real.log 2 +
      3 * Qab + QaB + 1 +
      Qav * (Real.log (Real.log N) + QaO) ≤
      (QaS + 12) * Real.log (Real.log N) := by
    unfold QaS
    nlinarith
  have hmulN := mul_le_mul_of_nonneg_left hscalar (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qdn (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, 3 ≤ x ∧ 1 ≤ Real.log (Real.log x) ∧
      2 ≤ Real.log x ^ 4 ∧ Real.log x ^ 16 ≤ x / 2 ∧ B ≤ Real.log x ^ 8 := by
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 16)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 B))
  have hloglog := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_ge_atTop (3 : ℝ), hlog, hloglog, hsmall] with x hx hl hll hs
  have hl2 : 2 ≤ Real.log x := (le_max_left _ _).trans hl
  have hl1 : 1 ≤ Real.log x := by linarith
  dsimp only [id] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log x) 16),
    Real.norm_eq_abs, abs_of_pos (by linarith : 0 < x)] at hs
  refine ⟨hx, hll, ?_, by linarith, ?_⟩
  · exact hl2.trans (le_self_pow₀ hl1 (by norm_num : (4 : ℕ) ≠ 0))
  · exact ((le_max_right _ _).trans hl).trans (le_self_pow₀ hl1 (by norm_num : (8 : ℕ) ≠ 0))
lemma QeA {N : ℕ} (hN : 2 ≤ N)
    (hlog : 2 ≤ Real.log (N : ℝ) ^ 4) (hsmall : Real.log (N : ℝ) ^ 4 ≤ N) :
    let m := ⌈(N : ℝ) / Real.log (N : ℝ) ^ 4⌉₊
    0 < m ∧ m ≤ N ∧ (N : ℝ) / Real.log (N : ℝ) ^ 4 ≤ m ∧
      (m : ℝ) ≤ 2 * ((N : ℝ) / Real.log (N : ℝ) ^ 4) ∧
      ((N : ℝ) + 1 / 2) / m ≤ 2 * Real.log (N : ℝ) ^ 4 := by
  let L := Real.log (N : ℝ) ^ 4
  let m := ⌈(N : ℝ) / L⌉₊
  have hL : 0 < L := by dsimp [L]; linarith
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hratio : 1 ≤ (N : ℝ) / L := (le_div_iff₀ hL).mpr (by simpa [L] using hsmall)
  have hratioHigh : (N : ℝ) / L ≤ (N : ℝ) / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog
  have hmlo : (N : ℝ) / L ≤ m := Nat.le_ceil _
  have hmhi : (m : ℝ) < (N : ℝ) / L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmp : (0 : ℝ) < m := by linarith
  have hmNat : 0 < m := by exact_mod_cast hmp
  have hmN : m ≤ N := by exact_mod_cast (show (m : ℝ) ≤ N by linarith)
  refine ⟨hmNat, hmN, hmlo, by linarith, ?_⟩
  apply (div_le_iff₀ hmp).mpr
  have hmul : (N : ℝ) ≤ (m : ℝ) * L := (div_le_iff₀ hL).mp hmlo
  dsimp [L] at hmul ⊢
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
lemma QdS {N m : ℕ} {C H : ℝ}
    (hN : 3 ≤ N) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hlog : 1 ≤ Real.log (N : ℝ)) (hm : 0 < m)
    (hml : (m : ℝ) ≤ 2 * ((N : ℝ) / Real.log (N : ℝ) ^ 4))
    (hmu : ((N : ℝ) + 1 / 2) / m ≤ 2 * Real.log (N : ℝ) ^ 4) :
    C * N * (H * Real.log N) * Real.log N /
        (((m : ℝ) / ((N : ℝ) + 1 / 2)) * Real.log N ^ 8) +
      C * m * Real.log (3 * N) ^ 2 ≤ (2 * C * H + 8 * C) * N := by
  let ℓ := Real.log (N : ℝ)
  have hℓ : 1 ≤ ℓ := hlog
  have hℓ0 : 0 < ℓ := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hfac : ℓ ^ 2 * (((N : ℝ) + 1 / 2) / m) ≤ 2 * ℓ ^ 8 := by
    calc
      _ ≤ ℓ ^ 2 * (2 * ℓ ^ 4) := mul_le_mul_of_nonneg_left hmu (sq_nonneg _)
      _ = 2 * ℓ ^ 6 := by ring
      _ ≤ 2 * ℓ ^ 8 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hℓ (by norm_num : (6 : ℕ) ≤ 8)) (by norm_num)
  have hfacdiv : ℓ ^ 2 * (((N : ℝ) + 1 / 2) / m) / ℓ ^ 8 ≤ 2 :=
    (div_le_iff₀ (pow_pos hℓ0 8)).mpr hfac
  have htail : C * N * (H * ℓ) * ℓ /
      (((m : ℝ) / ((N : ℝ) + 1 / 2)) * ℓ ^ 8) ≤ 2 * C * H * N := by
    calc
      _ = (C * N * H) * (ℓ ^ 2 * (((N : ℝ) + 1 / 2) / m) / ℓ ^ 8) := by
        field_simp
      _ ≤ (C * N * H) * 2 := mul_le_mul_of_nonneg_left hfacdiv (by positivity)
      _ = _ := by ring
  have hlog3 : 0 ≤ Real.log (3 * (N : ℝ)) := by
    apply Real.log_nonneg
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlog3u : Real.log (3 * (N : ℝ)) ≤ 2 * ℓ := by
    rw [Real.log_mul (by norm_num) hN0.ne']
    have : Real.log 3 ≤ ℓ := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    linarith
  have hboundary : C * m * Real.log (3 * (N : ℝ)) ^ 2 ≤ 8 * C * N := by
    calc
      _ ≤ C * (2 * ((N : ℝ) / ℓ ^ 4)) * (2 * ℓ) ^ 2 := by gcongr
      _ = 8 * C * N / ℓ ^ 2 := by field_simp; ring
      _ ≤ 8 * C * N := div_le_self (by positivity) (one_le_pow₀ hℓ)
  change C * N * (H * ℓ) * ℓ /
      (((m : ℝ) / ((N : ℝ) + 1 / 2)) * ℓ ^ 8) +
      C * m * Real.log (3 * (N : ℝ)) ^ 2 ≤ _
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
lemma QbM (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ) (t : ℝ) :
    0 ≤ squaredDistance f (Qaa t) N := by
  unfold squaredDistance
  apply sum_nonneg
  intro p hp
  apply div_nonneg _ (Nat.cast_nonneg _)
  have hprime : p.Prime := (mem_filter.mp hp).2
  have hn : ‖f p * star (Qaa t p)‖ ≤ 1 := by
    simpa only [norm_mul, norm_star, QaR, mul_one] using hf p hprime.pos
  exact sub_nonneg.mpr ((Complex.re_le_norm _).trans hn)
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def fromPrimePowers (F : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  n.factorization.prod F
@[simp] theorem Qa0 (F : ℕ → ℕ → ℂ) : fromPrimePowers F 1 = 1 := by
  simp [fromPrimePowers]
theorem Qbi (F : ℕ → ℕ → ℂ) :
    Multiplicative (fromPrimePowers F) := by
  intro m n hm hn hcop
  unfold fromPrimePowers
  rw [Nat.factorization_mul hm.ne' hn.ne']
  apply Finsupp.prod_add_index_of_disjoint
  simpa only [Nat.support_factorization] using hcop.disjoint_primeFactors
theorem QcO (F : ℕ → ℕ → ℂ)
    (hF : ∀ p k, Nat.Prime p → 0 < k → ‖F p k‖ ≤ 1) :
    OneBounded (fromPrimePowers F) := by
  intro n hn
  unfold fromPrimePowers Finsupp.prod
  rw [norm_prod]
  apply Finset.prod_le_one
  · intro p hp
    exact norm_nonneg _
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    have hk : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    exact hF p _ hprime hk
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtCompletePart (f : ℕ → ℂ) : ℕ → ℂ :=
  fromPrimePowers (fun p k => f p ^ k)
noncomputable def Qay (f : ℕ → ℂ) (p k : ℕ) : ℂ :=
  if k = 0 then 1 else f (p ^ k) - f p * f (p ^ (k - 1))
noncomputable def mrtCorrection (f : ℕ → ℂ) : ℕ → ℂ :=
  fromPrimePowers (Qay f)
lemma QbB (F : ℕ → ℕ → ℂ)
    (hF : ∀ p, F p 0 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    fromPrimePowers F (p ^ k) = F p k := by
  unfold fromPrimePowers
  rw [hp.factorization_pow]
  exact Finsupp.prod_single_index (hF p)
lemma Qcl (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    mrtCompletePart f (p ^ k) = f p ^ k :=
  QbB _ (fun _ => pow_zero _) hp k
lemma Qfe (f : ℕ → ℂ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    mrtCompletePart f (m * n) = mrtCompletePart f m * mrtCompletePart f n := by
  unfold mrtCompletePart fromPrimePowers
  rw [Nat.factorization_mul hm.ne' hn.ne']
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
lemma Qck (f : ℕ → ℂ) (hf : OneBounded f) :
    OneBounded (mrtCompletePart f) := by
  apply QcO
  intro p k hp _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hf p hp.pos)
@[simp] lemma Qfi (f : ℕ → ℂ) (p : ℕ) :
    Qay f p 0 = 1 := by
  simp [Qay]
@[simp] lemma Qfg (f : ℕ → ℂ) (h1 : f 1 = 1) (p : ℕ) :
    Qay f p 1 = 0 := by
  simp [Qay, h1]
lemma Qfh (f : ℕ → ℂ) (p k : ℕ) :
    Qay f p (k + 1) = f (p ^ (k + 1)) - f p * f (p ^ k) := by
  simp [Qay]
lemma Qcn (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    mrtCorrection f (p ^ k) = Qay f p k :=
  QbB _ (Qfi f) hp k
lemma Qcm (f : ℕ → ℂ) (hf : OneBounded f)
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ‖Qay f p k‖ ≤ 2 := by
  rw [Qay, if_neg hk.ne']
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have hpow := hf (p ^ k) (pow_pos hp.pos k)
  have hprev := hf (p ^ (k - 1)) (pow_pos hp.pos (k - 1))
  have hmul := mul_le_mul (hf p hp.pos) hprev (norm_nonneg _) zero_le_one
  nlinarith
lemma QfN (f : ℕ → ℂ) (h1 : f 1 = 1) (p k : ℕ) :
    (∑ i ∈ range (k + 1), f p ^ i * Qay f p (k - i)) =
      f (p ^ k) := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, one_mul, Qfh,
      Nat.add_sub_add_right, pow_succ']
    simp only [mul_assoc]
    rw [← mul_sum, ih]
    ring
noncomputable def mrtArithmetic (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else f n, by simp⟩
@[simp] lemma QaC (f : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    mrtArithmetic f n = f n := if_neg hn.ne'
lemma Qbc (f : ℕ → ℂ) (hf : Multiplicative f)
    (h1 : f 1 = 1) : (mrtArithmetic f).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [h1], ?_⟩
  intro m n hm hn hcop
  simp only [QaC _ (Nat.pos_of_ne_zero hm),
    QaC _ (Nat.pos_of_ne_zero hn),
    QaC _ (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))]
  exact hf m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hcop
theorem QfR (f : ℕ → ℂ) (hf : Multiplicative f)
    (h1 : f 1 = 1) :
    mrtArithmetic (mrtCompletePart f) * mrtArithmetic (mrtCorrection f) =
      mrtArithmetic f := by
  have hc : (mrtArithmetic (mrtCompletePart f)).IsMultiplicative :=
    Qbc _ (Qbi _) (Qa0 _)
  have hh : (mrtArithmetic (mrtCorrection f)).IsMultiplicative :=
    Qbc _ (Qbi _) (Qa0 _)
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (hc.mul hh)
    _ (Qbc f hf h1)).mpr
  intro p k hp
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun a b => mrtArithmetic (mrtCompletePart f) a * mrtArithmetic (mrtCorrection f) b),
    Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ i ∈ range (k + 1), f p ^ i * Qay f p (k - i) := by
      apply sum_congr rfl
      intro i hi
      have hik : i ≤ k := by have := mem_range.mp hi; omega
      rw [Nat.pow_div hik hp.pos, QaC _ (pow_pos hp.pos i),
        QaC _ (pow_pos hp.pos (k - i)),
        Qcl f hp, Qcn f hp]
    _ = _ := by rw [QfN f h1, QaC _ (pow_pos hp.pos k)]
theorem QfS (f : ℕ → ℂ) (hf : Multiplicative f)
    (h1 : f 1 = 1) {n : ℕ} (hn : 0 < n) :
    f n = ∑ d ∈ n.divisors, mrtCorrection f d * mrtCompletePart f (n / d) := by
  have he := congrArg (fun a : ArithmeticFunction ℂ => a n)
    (QfR f hf h1)
  rw [mul_comm, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => mrtArithmetic (mrtCorrection f) a * mrtArithmetic (mrtCompletePart f) b)] at he
  rw [QaC _ hn] at he
  rw [← he]
  apply sum_congr rfl
  intro d hd
  rcases Nat.mem_divisors.mp hd with ⟨hdn, hn0⟩
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  have hquot : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd0
  rw [QaC _ hd0, QaC _ hquot]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical BigOperators
theorem Qf2 (a : ℕ → ℝ)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (ha : ∀ n, 0 ≤ a n)
    (hmul : ∀ {m n}, m.Coprime n → a (m * n) = a m * a n)
    (hloc : ∀ p : ℕ, p.Prime → Summable (fun k : ℕ => a (p ^ k)))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime →
      (∑' k : ℕ, a (p ^ k)) ≤ Real.exp (C * (p : ℝ) ^ (-(3 / 2 : ℝ)))) :
    Summable a ∧
      (∑' n : ℕ, a n) ≤ Real.exp (C * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hpseries : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    exact Real.summable_nat_rpow.mpr (by norm_num)
  have hprefix (N : ℕ) :
      (∑ n ∈ range N, a n) ≤ Real.exp (C * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have hlocnorm : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖a (p ^ k)‖) := by
      intro p hp
      simpa only [Real.norm_eq_abs, abs_of_nonneg (ha _)] using hloc p hp
    obtain ⟨_, hprod⟩ :=
      EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum ha1 hmul hlocnorm N
    have hi := hasSum_subtype_iff_indicator.mp hprod
    have hsum : (∑ n ∈ range N, a n) =
        ∑ n ∈ range N, (Nat.smoothNumbers N).indicator a n := by
      apply sum_congr rfl
      intro n hn
      by_cases hn0 : n = 0
      · simp [hn0, ha0, Set.indicator_apply]
      · exact (Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt
          (Nat.pos_of_ne_zero hn0) (mem_range.mp hn)) a).symm
    rw [hsum]
    calc
      _ ≤ ∏ p ∈ N.primesBelow, ∑' k : ℕ, a (p ^ k) := by
        rw [← hi.tsum_eq]
        apply hi.summable.sum_le_tsum
        intro n _
        exact Set.indicator_nonneg (fun n _ => ha n) n
      _ ≤ ∏ p ∈ N.primesBelow, Real.exp (C * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
        apply prod_le_prod
        · intro p _
          exact tsum_nonneg (fun _ => ha _)
        · intro p hp
          exact hbound p (Nat.prime_of_mem_primesBelow hp)
      _ = Real.exp (C * ∑ p ∈ N.primesBelow, (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [mul_sum, Real.exp_sum]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hC
        exact hpseries.sum_le_tsum _ (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact ⟨summable_of_sum_range_le ha hprefix, Real.tsum_le_of_sum_range_le ha hprefix⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical BigOperators
noncomputable def Qaj (f : ℕ → ℂ) (n : ℕ) : ℝ :=
  ‖mrtArithmetic (mrtCorrection f) n‖ * (n : ℝ) ^ (-(3 / 4 : ℝ))
noncomputable def QaU : ℝ :=
  2 / (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))
noncomputable def QaG : ℝ :=
  Real.exp (QaU * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)))
lemma Qbd (f : ℕ → ℂ) (n : ℕ) :
    0 ≤ Qaj f n := by
  exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
lemma Qfl (f : ℕ → ℂ) : Qaj f 0 = 0 := by
  simp [Qaj]
lemma Qfk (f : ℕ → ℂ) : Qaj f 1 = 1 := by
  simp [Qaj, mrtCorrection, mrtArithmetic]
lemma Qfj (f : ℕ → ℂ) {m n : ℕ} (hcop : m.Coprime n) :
    Qaj f (m * n) = Qaj f m * Qaj f n := by
  have hmult : (mrtArithmetic (mrtCorrection f)).IsMultiplicative :=
    Qbc _ (Qbi _) (Qa0 _)
  unfold Qaj
  rw [hmult.map_mul_of_coprime hcop, norm_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring
lemma Qbv (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Qaj f (p ^ k) =
      ‖Qay f p k‖ * ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ k := by
  unfold Qaj
  rw [QaC _ (pow_pos hp.pos k), Qcn f hp,
    Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg p)]
lemma Qff : 0 ≤ QaU := by
  have hlt : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact div_nonneg (by norm_num) (sub_nonneg.mpr hlt.le)
lemma Qcs (f : ℕ → ℂ) (hf : OneBounded f)
    {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => Qaj f (p ^ k)) := by
  let r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast hp.one_lt) (by norm_num)
  apply Summable.of_nonneg_of_le (fun k => Qbd f (p ^ k))
    (f := fun k => 2 * r ^ k)
  · intro k
    rw [Qbv f hp]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 k)
    rcases k with _ | k
    · simp
    · exact Qcm f hf hp (Nat.succ_pos k)
  · exact (summable_geometric_of_lt_one hr0 hr1).mul_left 2
lemma QfI (f : ℕ → ℂ) (hf : OneBounded f) (h1 : f 1 = 1)
    {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, Qaj f (p ^ k)) ≤
      Real.exp (QaU * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
  let r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))
  let rho : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hrho : rho < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrle : r ≤ rho := Real.rpow_le_rpow_of_nonpos (by norm_num)
    (by exact_mod_cast hp.two_le) (by norm_num)
  have hr1 : r < 1 := hrle.trans_lt hrho
  have hsum := Qcs f hf hp
  have htail := (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * r ^ 2)
  have ht : (∑' k : ℕ, Qaj f (p ^ (k + 2))) ≤
      (2 * r ^ 2) * (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1, ← tsum_mul_left]
    apply (hsum.comp_injective (fun _ _ h => Nat.add_right_cancel h)).tsum_le_tsum
      (fun k => ?_) htail
    change Qaj f (p ^ (k + 2)) ≤ _
    rw [Qbv f hp, pow_add]
    have hb := Qcm f hf hp (by omega : 0 < k + 2)
    calc
      _ ≤ 2 * (r ^ k * r ^ 2) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring
  have hs : (∑' k : ℕ, Qaj f (p ^ k)) ≤
      1 + (2 * r ^ 2) * (1 - r)⁻¹ := by
    calc
      _ = 1 + ∑' k : ℕ, Qaj f (p ^ (k + 2)) := by
        simpa [sum_range_succ, Qbv f hp,
          Qfg f h1] using (hsum.sum_add_tsum_nat_add 2).symm
      _ ≤ _ := add_le_add le_rfl ht
  have hinv : (1 - r)⁻¹ ≤ (1 - rho)⁻¹ :=
    inv_anti₀ (sub_pos.mpr hrho) (sub_le_sub_left hrle 1)
  have hsq : r ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1
    norm_num
  calc
    _ ≤ 1 + (2 * r ^ 2) * (1 - r)⁻¹ := hs
    _ ≤ 1 + (2 * r ^ 2) * (1 - rho)⁻¹ := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hinv
        (show 0 ≤ 2 * r ^ 2 by positivity))
    _ = 1 + QaU * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [hsq]
      unfold QaU
      dsimp [rho]
      ring
    _ ≤ _ := by
      simpa only [add_comm] using (Real.add_one_le_exp
        (QaU * (p : ℝ) ^ (-(3 / 2 : ℝ))))
theorem QfJ (f : ℕ → ℂ) (hf : OneBounded f) (h1 : f 1 = 1) :
    Summable (Qaj f) ∧
      (∑' n : ℕ, Qaj f n) ≤ QaG := by
  exact Qf2 _ (Qfl f)
    (Qfk f) (Qbd f)
    (Qfj f) (fun _ hp => Qcs f hf hp)
    _ Qff
    (fun _ hp => QfI f hf h1 hp)
theorem Qct (f : ℕ → ℂ) (hf : OneBounded f) (h1 : f 1 = 1)
    {W : ℕ} (hW : 0 < W) (S : Finset ℕ) (hS : ∀ n ∈ S, W ≤ n) :
    (∑ n ∈ S, ‖mrtCorrection f n‖ / (n : ℝ)) ≤
      QaG * (W : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hsum := QfJ f hf h1
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  calc
    _ ≤ ∑ n ∈ S, Qaj f n * (W : ℝ) ^ (-(1 / 4 : ℝ)) := by
      apply sum_le_sum
      intro n hn
      have hn0 : 0 < n := hW.trans_le (hS n hn)
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
      have hid : ‖mrtCorrection f n‖ / (n : ℝ) =
          Qaj f n * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        unfold Qaj
        rw [QaC _ hn0, mul_assoc, ← Real.rpow_add hnr]
        norm_num
        rw [Real.rpow_neg_one, div_eq_mul_inv]
      rw [hid]
      apply mul_le_mul_of_nonneg_left _ (Qbd f n)
      exact Real.rpow_le_rpow_of_nonpos hWr (by exact_mod_cast hS n hn) (by norm_num)
    _ = (∑ n ∈ S, Qaj f n) * (W : ℝ) ^ (-(1 / 4 : ℝ)) :=
      (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((hsum.1.sum_le_tsum S (fun n _ => Qbd f n)).trans hsum.2)
      (Real.rpow_nonneg hWr.le _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qc8 (f : ℕ → ℂ) (hf : Multiplicative f) (hf1 : f 1 = 1)
    (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n) =
      ∑ d ∈ Icc 1 N, mrtCorrection f d * ∑ n ∈ Icc 1 (N / d), mrtCompletePart f n := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
        mrtCorrection f p.1 * mrtCompletePart f p.2 := by
      apply sum_congr rfl
      intro n hn
      rw [Nat.sum_divisorsAntidiagonal (fun d m => mrtCorrection f d * mrtCompletePart f m)]
      exact QfS f hf hf1 (mem_Icc.mp hn).1
    _ = _ := by
      rw [Qbs (fun d n => mrtCorrection f d * mrtCompletePart f n),
        Qbn (fun d n => mrtCorrection f d * mrtCompletePart f n)]
      exact sum_congr rfl (fun d _ => (mul_sum _ _ _).symm)
theorem Qc7 (f : ℕ → ℂ) (hf : Multiplicative f)
    (hbound : OneBounded f) (hf1 : f 1 = 1) (N W : ℕ) (hW : 0 < W)
    (A : ℝ) (hA : 0 ≤ A)
    (hmean : ∀ d ∈ Icc 1 N, d ≤ W →
      ‖∑ n ∈ Icc 1 (N / d), mrtCompletePart f n‖ ≤ A * ((N / d : ℕ) : ℝ)) :
    ‖∑ n ∈ Icc 1 N, f n‖ ≤
      QaG * N * (A + (W : ℝ) ^ (-(1 / 4 : ℝ))) := by
  let S := (Icc 1 N).filter (fun d => d ≤ W)
  let U := (Icc 1 N).filter (fun d => ¬d ≤ W)
  let a := fun d : ℕ => mrtCorrection f d * ∑ n ∈ Icc 1 (N / d), mrtCompletePart f n
  have hsplit : (∑ n ∈ Icc 1 N, f n) = (∑ d ∈ S, a d) + ∑ d ∈ U, a d := by
    rw [Qc8 f hf hf1]
    exact (sum_filter_add_sum_filter_not (Icc 1 N) (fun d => d ≤ W) a).symm
  have hs : ‖∑ d ∈ S, a d‖ ≤ (A * N) * ∑ d ∈ S, ‖mrtCorrection f d‖ / (d : ℝ) := by
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨hdN, hdW⟩ := mem_filter.mp hd
    rw [show a d = mrtCorrection f d * ∑ n ∈ Icc 1 (N / d), mrtCompletePart f n from rfl, norm_mul]
    calc
      _ ≤ ‖mrtCorrection f d‖ * (A * ((N / d : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hmean d hdN hdW) (norm_nonneg _)
      _ ≤ ‖mrtCorrection f d‖ * (A * ((N : ℝ) / d)) := by
        gcongr
        exact Nat.cast_div_le
      _ = _ := by ring
  have hu : ‖∑ d ∈ U, a d‖ ≤ (N : ℝ) * ∑ d ∈ U, ‖mrtCorrection f d‖ / (d : ℝ) := by
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    rw [show a d = mrtCorrection f d * ∑ n ∈ Icc 1 (N / d), mrtCompletePart f n from rfl, norm_mul]
    calc
      _ ≤ ‖mrtCorrection f d‖ * ((N / d : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Qa4 _ (Qck f hbound) _) (norm_nonneg _)
      _ ≤ ‖mrtCorrection f d‖ * ((N : ℝ) / d) :=
        mul_le_mul_of_nonneg_left Nat.cast_div_le (norm_nonneg _)
      _ = _ := by ring
  have hsmass : (∑ d ∈ S, ‖mrtCorrection f d‖ / (d : ℝ)) ≤ QaG := by
    simpa using Qct f hbound hf1 (W := 1) (by norm_num) S
      (fun d hd => (mem_Icc.mp (mem_filter.mp hd).1).1)
  have humass := Qct f hbound hf1 hW U
    (fun d hd => Nat.le_of_lt (Nat.lt_of_not_ge (mem_filter.mp hd).2))
  calc
    _ ≤ ‖∑ d ∈ S, a d‖ + ‖∑ d ∈ U, a d‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ (A * N) * (∑ d ∈ S, ‖mrtCorrection f d‖ / (d : ℝ)) +
        (N : ℝ) * (∑ d ∈ U, ‖mrtCorrection f d‖ / (d : ℝ)) := add_le_add hs hu
    _ ≤ (A * N) * QaG +
        (N : ℝ) * (QaG * (W : ℝ) ^ (-(1 / 4 : ℝ))) := by gcongr
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qdm (X₀ : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      let W := ⌈Real.log x ^ 4⌉₊
      2 ≤ W ∧ X₀ ≤ (W : ℝ) ∧ (W : ℝ) ^ 2 ≤ x ∧
      (W : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / Real.log x ∧
      2 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) := by
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 8)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 X₀))
  have hll := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall, hlog, hll] with x hx hs hl hll
  let ℓ := Real.log x
  let W := ⌈ℓ ^ 4⌉₊
  have hℓ2 : 2 ≤ ℓ := (le_max_left _ _).trans hl
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hp : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ1
  have hlow : ℓ ^ 4 ≤ (W : ℝ) := Nat.le_ceil _
  have hhigh : (W : ℝ) ≤ 2 * ℓ ^ 4 := by
    have hh : (W : ℝ) < ℓ ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hℓle : ℓ ≤ ℓ ^ 4 := le_self_pow₀ hℓ1 (by norm_num : (4 : ℕ) ≠ 0)
  have hW2 : 2 ≤ W := by exact_mod_cast hℓ2.trans (hℓle.trans hlow)
  have hWX : X₀ ≤ (W : ℝ) := ((le_max_right _ _).trans hl).trans (hℓle.trans hlow)
  dsimp only [id] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hℓ0.le 8),
    Real.norm_eq_abs, abs_of_pos hx] at hs
  have hWs : (W : ℝ) ^ 2 ≤ x := by
    calc
      _ ≤ (2 * ℓ ^ 4) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hhigh 2
      _ = 4 * ℓ ^ 8 := by ring
      _ ≤ x := by linarith
  have htail : (W : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / ℓ := by
    calc
      _ ≤ (ℓ ^ 4) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hℓ0 4) hlow (by norm_num)
      _ = 1 / ℓ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]
        norm_num
        rw [Real.rpow_neg_one]
  exact ⟨hW2, hWX, hWs, htail, hℓ2, hll⟩
lemma Qc9 {N W d : ℕ} (hW : 2 ≤ W) (hd : 0 < d)
    (hdW : d ≤ W) (hWN : W ^ 2 ≤ N) :
    W ≤ N / d ∧ N / d ≤ N ∧ N ≤ (N / d) ^ 3 := by
  have hWpos : 0 < W := by omega
  have hWd : W * d ≤ N := (Nat.mul_le_mul_left W hdW).trans (by simpa [pow_two] using hWN)
  have hWq : W ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr hWd
  have hq : 2 ≤ N / d := hW.trans hWq
  have hdq : d ≤ N / d := hdW.trans hWq
  have hn := Nat.lt_mul_div_succ N hd
  refine ⟨hWq, Nat.div_le_self N d, ?_⟩
  have htwo : N / d + 1 ≤ (N / d) ^ 2 := by nlinarith
  calc
    N ≤ d * (N / d + 1) := hn.le
    _ ≤ (N / d) * ((N / d) ^ 2) := Nat.mul_le_mul hdq htwo
    _ = (N / d) ^ 3 := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped ComplexConjugate
lemma Qd9 {n N : ℕ} (hn : n ≤ N) : primesUpTo n ⊆ primesUpTo N := by
  intro p hp
  obtain ⟨hp, hprime⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hp; omega), hprime⟩
theorem Qa5 : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (f : ℕ → ℂ), OneBounded f → ∀ (n N : ℕ), 2 ≤ n → n ≤ N → N ≤ n ^ 3 →
    ∀ t : ℝ, squaredDistance f (Qaa t) N ≤
      squaredDistance f (Qaa t) n + K := by
  obtain ⟨C, hC⟩ := QcC
  let K := 2 * (Real.log 3 + 2 * |C|)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro f hf n N hn hnN hNcube t
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlNn : Real.log (N : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    have h := Real.log_le_log hN0 (show (N : ℝ) ≤ (n : ℝ) ^ 3 by exact_mod_cast hNcube)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hll : Real.log (Real.log (N : ℝ)) - Real.log (Real.log (n : ℝ)) ≤ Real.log 3 := by
    have h := Real.log_le_log hlN hlNn
    rw [Real.log_mul (by norm_num) hln.ne'] at h
    linarith
  have hmN := hC (N : ℝ) (by exact_mod_cast (show 2 ≤ N by omega))
  have hmn := hC (n : ℝ) (by exact_mod_cast hn)
  rw [Qcy] at hmN hmn
  have hmass : (∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
      (∑ p ∈ primesUpTo n, (1 : ℝ) / p) ≤ Real.log 3 + 2 * |C| := by
    have ha := (abs_le.mp hmN).2
    have hb := (abs_le.mp hmn).1
    linarith [le_abs_self C]
  let P := primesUpTo N \ primesUpTo n
  have hsub := Qd9 hnN
  have hterm (p : ℕ) (hp : p ∈ P) :
      (1 - (f p * conj (Qaa t p)).re) / (p : ℝ) ≤ 2 * (1 / (p : ℝ)) := by
    have hprime : p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2
    have hnrm : ‖f p * conj (Qaa t p)‖ ≤ 1 := by
      simpa only [norm_mul, norm_conj, QaR, mul_one] using hf p hprime.pos
    have hre := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hnrm)
    have hnum : 1 - (f p * conj (Qaa t p)).re ≤ 2 := by linarith
    simpa only [mul_one_div] using div_le_div_of_nonneg_right hnum (Nat.cast_nonneg p)
  have hs := sum_le_sum (fun p hp => hterm p hp)
  rw [← mul_sum] at hs
  have heDist := sum_sdiff hsub (f := fun p : ℕ =>
    (1 - (f p * conj (Qaa t p)).re) / (p : ℝ))
  have heMass := sum_sdiff hsub (f := fun p : ℕ => (1 : ℝ) / p)
  change (∑ p ∈ P, (1 - (f p * conj (Qaa t p)).re) / (p : ℝ)) +
    squaredDistance f (Qaa t) n = squaredDistance f (Qaa t) N at heDist
  change (∑ p ∈ P, (1 : ℝ) / p) + (∑ p ∈ primesUpTo n, (1 : ℝ) / p) =
    (∑ p ∈ primesUpTo N, (1 : ℝ) / p) at heMass
  dsimp [K]
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qdb {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) :
    (max 0 (M - K) + 1) * Real.exp (-max 0 (M - K)) ≤
      Real.exp K * ((M + 1) * Real.exp (-M)) := by
  by_cases hMK : M ≤ K
  · rw [max_eq_left (by linarith : M - K ≤ 0)]
    simp only [zero_add, neg_zero, Real.exp_zero, mul_one]
    have he : 1 ≤ Real.exp K * Real.exp (-M) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ M + 1 by linarith)
      (mul_nonneg (Real.exp_nonneg K) (Real.exp_nonneg (-M)))
    nlinarith
  · rw [max_eq_right (by linarith : 0 ≤ M - K)]
    have he : Real.exp (-(M - K)) = Real.exp K * Real.exp (-M) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_right (show M - K + 1 ≤ M + 1 by linarith)
      (mul_nonneg (Real.exp_nonneg K) (Real.exp_nonneg (-M)))
    nlinarith
lemma QbT {n N : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N)
    (hNc : N ≤ n ^ 3) (hllN : 0 ≤ Real.log (Real.log (N : ℝ))) :
    Real.log (Real.log (n : ℝ)) / Real.log n ≤
      3 * (Real.log (Real.log (N : ℝ)) / Real.log N) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlnN : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hn0 (by exact_mod_cast hnN)
  have hln3 : Real.log (N : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    have h := Real.log_le_log hN0 (show (N : ℝ) ≤ (n : ℝ) ^ 3 by exact_mod_cast hNc)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  calc
    _ ≤ Real.log (Real.log (N : ℝ)) / Real.log n :=
      div_le_div_of_nonneg_right (Real.log_le_log hln hlnN) hln.le
    _ ≤ 3 * (Real.log (Real.log (N : ℝ)) / Real.log N) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hln hlN).mpr
      nlinarith [mul_le_mul_of_nonneg_left hln3 hllN]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
lemma Qc6 (f : ℕ → ℂ) (g : ℕ → ℂ) (N : ℕ) :
    squaredDistance (mrtCompletePart f) g N = squaredDistance f g N := by
  unfold squaredDistance
  apply sum_congr rfl
  intro p hp
  have hprime : p.Prime := (mem_filter.mp hp).2
  have he : mrtCompletePart f p = f p := by
    simpa using Qcl f hprime 1
  rw [he]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped ComplexConjugate
lemma QeH (t u : ℝ) (n : ℕ) :
    Qaa (t + u) n = Qaa t n * Qaa u n := by
  simp only [Qaa, add_mul, Complex.ofReal_add, Complex.exp_add]
lemma QeI (t : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Qaa t (a * b) = Qaa t a * Qaa t b := by
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  simp only [Qaa, Nat.cast_mul, Real.log_mul har.ne' hbr.ne',
    mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
noncomputable def QaF (f : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  f n * conj (Qaa t n)
lemma QeM (f : ℕ → ℂ) (hf : f 1 = 1) (t : ℝ) :
    QaF f t 1 = 1 := by simp [QaF, Qaa, hf]
lemma QeN (f : ℕ → ℂ) (hf : OneBounded f) (t : ℝ) :
    OneBounded (QaF f t) := by
  intro n hn
  simpa only [QaF, norm_mul, norm_conj, QaR, mul_one]
    using hf n hn
lemma QeK (f : ℕ → ℂ) (t u : ℝ) (N : ℕ) :
    squaredDistance (QaF f t) (Qaa u) N =
      squaredDistance f (Qaa (t + u)) N := by
  unfold squaredDistance
  apply sum_congr rfl
  intro p _
  simp only [QaF, QeH, map_mul, mul_assoc]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped ComplexConjugate
lemma QeL (f : ℕ → ℂ) (hf : Multiplicative f) (t : ℝ) :
    Multiplicative (QaF f t) := by
  intro a b ha hb hab
  simp only [QaF, hf a b ha hb hab, QeI t ha hb, map_mul]
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped ComplexConjugate Classical
noncomputable def Qak (F : ℕ → ℂ) (Q : Finset ℕ)
    (n : ℕ) : ℂ := F n * (mrtPrimeMask Q n : ℂ)
lemma Qfs (F : ℕ → ℂ) (hF : F 1 = 1)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    Qak F Q 1 = 1 := by
  simp only [Qak, hF, Qfz Q hQ, Complex.ofReal_one, mul_one]
lemma Qfr (F : ℕ → ℂ) (hF : Multiplicative F)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    Multiplicative (Qak F Q) := by
  intro m n hm hn hcop
  simp only [Qak, hF m n hm hn hcop,
    Qfy Q hQ, Complex.ofReal_mul]
  ring
lemma Qft (F : ℕ → ℂ) (hF : OneBounded F)
    (Q : Finset ℕ) : OneBounded (Qak F Q) := by
  intro n hn
  rw [Qak, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (QaY Q n).1]
  exact (mul_le_mul (hF n hn) (QaY Q n).2
    (QaY Q n).1 zero_le_one).trans_eq (mul_one 1)
lemma QfQ (F : ℕ → ℂ) (hF : F 1 = 1)
    (Q P : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (hP : ∀ p ∈ P, p.Prime) (u : ℝ) :
    Qam (Qak F Q) P u 1 = 1 := by
  simp only [Qam, Qfs F hF Q hQ,
    Qfo P hP, Complex.ofReal_one, mul_one]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QfV (F : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range (n + 1), if i = 0 then 0 else F i) = ∑ i ∈ Icc 1 n, F i := by
  rw [Nat.range_succ_eq_Icc_zero,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp only [ite_true, zero_add]
  have he : Ioc 0 n = Icc 1 n := by ext i; simp only [mem_Ioc, mem_Icc]; omega
  rw [he]
  apply sum_congr rfl
  intro i hi
  rw [if_neg (by have := (mem_Icc.mp hi).1; omega)]
lemma QfZ (F : ℕ → ℂ) {m n : ℕ} (hmn : m < n) :
    (∑ i ∈ Ioc m n, F i / (i : ℂ)) =
      ((1 / (n : ℝ) : ℝ) : ℂ) * (∑ i ∈ Icc 1 n, F i) -
      ((1 / (m + 1 : ℕ) : ℝ) : ℂ) * (∑ i ∈ Icc 1 m, F i) -
      ∑ i ∈ Ioc m (n - 1),
        (((1 / (i + 1 : ℕ) : ℝ) : ℂ) - ((1 / (i : ℝ) : ℝ) : ℂ)) *
          (∑ j ∈ Icc 1 i, F j) := by
  have he := sum_Ioc_by_parts
    (fun i : ℕ => ((1 / (i : ℝ) : ℝ) : ℂ))
    (fun i : ℕ => if i = 0 then (0 : ℂ) else F i) hmn
  simp only [smul_eq_mul, QfV] at he
  convert! he using 1
  apply sum_congr rfl
  intro i hi
  have hi0 : i ≠ 0 := by have := (mem_Ioc.mp hi).1; omega
  simp only [if_neg hi0, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast]
  ring
lemma QfY {i : ℕ} (hi : 0 < i) :
    |1 / ((i + 1 : ℕ) : ℝ) - 1 / (i : ℝ)| * i =
      1 / ((i + 1 : ℕ) : ℝ) := by
  have hiR : (0 : ℝ) < i := by exact_mod_cast hi
  have hle : 1 / ((i + 1 : ℕ) : ℝ) ≤ 1 / (i : ℝ) :=
    one_div_le_one_div_of_le hiR (by norm_num)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  push_cast
  field_simp
  ring
theorem Qf7 (F : ℕ → ℂ) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (hn3 : n ≤ 3 * m)
    {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ k ∈ Icc m n, ‖∑ i ∈ Icc 1 k, F i‖ ≤ A * k) :
    ‖∑ i ∈ Ioc m n, F i / (i : ℂ)‖ ≤ 5 * A := by
  by_cases he : m = n
  · subst n
    simp only [Ioc_eq_empty_of_le le_rfl, sum_empty, norm_zero]
    positivity
  have hmn' : m < n := lt_of_le_of_ne hmn he
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast (hm.trans_le hmn)
  have htop : ‖((1 / (n : ℝ) : ℝ) : ℂ) * (∑ i ∈ Icc 1 n, F i)‖ ≤ A := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc
      _ ≤ (1 / (n : ℝ)) * (A * n) :=
        mul_le_mul_of_nonneg_left (hF n (mem_Icc.mpr ⟨hmn, le_rfl⟩)) (by positivity)
      _ = _ := by field_simp
  have hbot : ‖((1 / (m + 1 : ℕ) : ℝ) : ℂ) * (∑ i ∈ Icc 1 m, F i)‖ ≤ A := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc
      _ ≤ (1 / ((m + 1 : ℕ) : ℝ)) * (A * m) :=
        mul_le_mul_of_nonneg_left (hF m (mem_Icc.mpr ⟨le_rfl, hmn⟩)) (by positivity)
      _ ≤ A := by
        rw [one_div, inv_mul_eq_div]
        apply (div_le_iff₀ (by positivity : (0 : ℝ) < (m + 1 : ℕ))).mpr
        push_cast
        nlinarith
  have hterm (i : ℕ) (hi : i ∈ Ioc m (n - 1)) :
      ‖(((1 / (i + 1 : ℕ) : ℝ) : ℂ) - ((1 / (i : ℝ) : ℝ) : ℂ)) *
        (∑ j ∈ Icc 1 i, F j)‖ ≤ A / (m : ℝ) := by
    have hi0 : 0 < i := hm.trans (mem_Ioc.mp hi).1
    have hin : i ≤ n := (mem_Ioc.mp hi).2.trans (Nat.sub_le _ _)
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |1 / ((i + 1 : ℕ) : ℝ) - 1 / (i : ℝ)| * (A * i) :=
        mul_le_mul_of_nonneg_left (hF i (mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le, hin⟩))
          (abs_nonneg _)
      _ = A * (1 / ((i + 1 : ℕ) : ℝ)) := by
        rw [mul_left_comm, QfY hi0]
      _ ≤ A * (1 / (m : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hA
        apply one_div_le_one_div_of_le hmR
        exact_mod_cast (show m ≤ i + 1 by have := (mem_Ioc.mp hi).1; omega)
      _ = _ := by ring
  have hsum : ‖∑ i ∈ Ioc m (n - 1),
      (((1 / (i + 1 : ℕ) : ℝ) : ℂ) - ((1 / (i : ℝ) : ℝ) : ℂ)) *
        (∑ j ∈ Icc 1 i, F j)‖ ≤ 3 * A := by
    calc
      _ ≤ ∑ i ∈ Ioc m (n - 1), A / (m : ℝ) :=
        (norm_sum_le _ _).trans (sum_le_sum hterm)
      _ = ((Ioc m (n - 1)).card : ℝ) * (A / (m : ℝ)) := by simp
      _ ≤ (n : ℝ) * (A / (m : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hA hmR.le)
        exact_mod_cast (show (Ioc m (n - 1)).card ≤ n by rw [Nat.card_Ioc]; omega)
      _ ≤ (3 * (m : ℝ)) * (A / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn3) (div_nonneg hA hmR.le)
      _ = _ := by field_simp
  rw [QfZ F hmn']
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ (A + A) + 3 * A :=
      add_le_add ((norm_sub_le _ _).trans (add_le_add htop hbot)) hsum
    _ = 5 * A := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical ComplexConjugate
lemma QfH (N : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    ((Icc 1 (4 * N)).filter (fun m : ℕ => (N : ℝ) < a * (m : ℝ) ∧ a * (m : ℝ) ≤ 2 * N)) =
      Ioc ⌊(N : ℝ) / a⌋₊ ⌊(2 * N : ℝ) / a⌋₊ := by
  have ha0 : 0 < a := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hfloor : ⌊(2 * N : ℝ) / a⌋₊ ≤ 4 * N := by
    apply Nat.floor_le_of_le
    have hdiv : (2 * N : ℝ) / a ≤ 2 * N := div_le_self (by positivity) ha
    push_cast
    linarith
  ext m
  constructor
  · intro hm
    obtain ⟨hm, hlo, hhi⟩ := mem_filter.mp hm
    apply mem_Ioc.mpr
    constructor
    · apply (Nat.floor_lt (div_nonneg hN0 ha0.le)).mpr
      apply (div_lt_iff₀ ha0).mpr
      simpa only [mul_comm] using hlo
    · apply Nat.le_floor
      apply (le_div_iff₀ ha0).mpr
      simpa only [mul_comm] using hhi
  · intro hm
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
    have hloR := (Nat.floor_lt (div_nonneg hN0 ha0.le)).mp hlo
    have hhiR : (m : ℝ) ≤ (2 * N : ℝ) / a :=
      (Nat.le_floor_iff (by positivity)).mp hhi
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega, hhi.trans hfloor⟩, ?_⟩
    constructor
    · simpa only [mul_comm] using (div_lt_iff₀ ha0).mp hloR
    · simpa only [mul_comm] using (le_div_iff₀ ha0).mp hhiR
lemma Qcr (N : ℕ) {a : ℝ} (ha : 0 < a)
    (hx : 2 ≤ (N : ℝ) / a) :
    0 < ⌊(N : ℝ) / a⌋₊ ∧
      ⌊(N : ℝ) / a⌋₊ ≤ ⌊(2 * N : ℝ) / a⌋₊ ∧
      ⌊(2 * N : ℝ) / a⌋₊ ≤ 3 * ⌊(N : ℝ) / a⌋₊ := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hm2 : 2 ≤ ⌊(N : ℝ) / a⌋₊ := Nat.le_floor (by exact hx)
  have hlow := Nat.lt_floor_add_one ((N : ℝ) / a)
  have hhigh := Nat.floor_le (show 0 ≤ (2 * N : ℝ) / a by positivity)
  have hdouble : (N : ℝ) / a ≤ (2 * N : ℝ) / a := by
    calc
      _ ≤ 2 * ((N : ℝ) / a) := by linarith
      _ = _ := by ring
  refine ⟨by omega, Nat.floor_le_floor hdouble, ?_⟩
  have hid : (2 * N : ℝ) / a = 2 * ((N : ℝ) / a) := by ring
  conv at hhigh => rhs; rw [hid]
  have hm2R : (2 : ℝ) ≤ ⌊(N : ℝ) / a⌋₊ := by exact_mod_cast hm2
  have hu : (⌊(2 * N : ℝ) / a⌋₊ : ℝ) ≤ 3 * (⌊(N : ℝ) / a⌋₊ : ℝ) := by linarith
  exact_mod_cast hu
lemma QfK (F : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    Qbf F n t = (F n * conj (Qaa t n)) / (n : ℂ) := by
  have he : conj (Qaa t n) =
      Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
    rw [Qaa, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
      Complex.ofReal_mul]
    ring
  rw [Qbf, he]
  ring
lemma QfG (P : Finset ℕ) (F : ℕ → ℂ)
    (N : ℕ) {a : ℝ} (ha : 1 ≤ a) (t : ℝ) :
    Qas P F N a t =
      ∑ n ∈ Ioc ⌊(N : ℝ) / a⌋₊ ⌊(2 * N : ℝ) / a⌋₊,
        ((F n * conj (Qaa t n)) /
          ((Qap P n : ℂ) + 1)) / (n : ℂ) := by
  unfold Qas
  rw [← sum_filter, QfH N ha]
  apply sum_congr rfl
  intro n _
  rw [QfK]
  push_cast
  ring
theorem QfF (P : Finset ℕ) (F : ℕ → ℂ)
    (N : ℕ) {a : ℝ} (ha : 1 ≤ a) (hx : 2 ≤ (N : ℝ) / a)
    (t : ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hprefix : ∀ k ∈ Icc ⌊(N : ℝ) / a⌋₊ ⌊(2 * N : ℝ) / a⌋₊,
      ‖∑ n ∈ Icc 1 k, (F n * conj (Qaa t n)) /
        ((Qap P n : ℂ) + 1)‖ ≤ A * k) :
    ‖Qas P F N a t‖ ≤ 5 * A := by
  rw [QfG P F N ha]
  obtain ⟨hm, hmn, hn3⟩ := Qcr N (by linarith : 0 < a) hx
  exact Qf7 _ hm hmn hn3 hA hprefix
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def mrtBandLower (P Q : ℝ) (j : ℕ) : ℝ :=
  Real.exp ((j : ℝ) ^ (4 * j) * (Real.log Q) ^ (j - 1) * Real.log P)
noncomputable def mrtBandUpper (Q : ℝ) (j : ℕ) : ℝ :=
  Real.exp ((j : ℝ) ^ (4 * j + 2) * (Real.log Q) ^ j)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped ComplexConjugate
lemma QeJ (t s : ℝ) (n : ℕ) :
    ‖Qaa t n + Qaa s n‖ =
      2 * |Real.cos ((t - s) * Real.log (n : ℝ) / 2)| := by
  let u := (t + s) / 2
  let v := (t - s) * Real.log (n : ℝ) / 2
  have he : Qaa t n + Qaa s n =
      Qaa u n * ((2 : ℂ) * (Real.cos v : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.two_cos, mul_add]
    unfold Qaa
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> dsimp [u, v] <;> push_cast <;> ring
  rw [he, norm_mul, QaR, one_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
theorem QeO (F : ℕ → ℂ) (hF : OneBounded F)
    (N : ℕ) (t s : ℝ) :
    2 * (∑ p ∈ primesUpTo N,
      (1 - |Real.cos ((t - s) * Real.log (p : ℝ) / 2)|) / (p : ℝ)) ≤
      squaredDistance F (Qaa t) N +
        squaredDistance F (Qaa s) N := by
  unfold squaredDistance
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  have hp0 := (mem_filter.mp hp).2.pos
  have hre : (F p * conj (Qaa t p)).re +
      (F p * conj (Qaa s p)).re ≤
        ‖Qaa t p + Qaa s p‖ := by
    calc
      _ = (F p * conj (Qaa t p + Qaa s p)).re := by
        simp only [map_add, mul_add, Complex.add_re]
      _ ≤ ‖F p * conj (Qaa t p + Qaa s p)‖ :=
        Complex.re_le_norm _
      _ = ‖F p‖ * ‖Qaa t p + Qaa s p‖ := by
        rw [norm_mul, Complex.norm_conj]
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (hF p hp0)
  rw [QeJ] at hre
  linarith
lemma QbL (F : ℕ → ℂ) (hF : OneBounded F)
    (N : ℕ) (t t₁ : ℝ)
    (hmin : squaredDistance F (Qaa t₁) N ≤
      squaredDistance F (Qaa t) N) :
    (∑ p ∈ primesUpTo N,
      (1 - |Real.cos ((t - t₁) * Real.log (p : ℝ) / 2)|) / (p : ℝ)) ≤
        squaredDistance F (Qaa t) N := by
  have h := QeO F hF N t t₁
  linarith
lemma Qd8 (F : ℕ → ℂ) (hF : OneBounded F)
    (N : ℕ) (Y t t₁ : ℝ)
    (hmin : squaredDistance F (Qaa t₁) N ≤
      squaredDistance F (Qaa t) N) :
    (∑ p ∈ (primesUpTo N).filter (fun p : ℕ => Y < (p : ℝ)),
      (1 - |Real.cos ((t - t₁) * Real.log (p : ℝ) / 2)|) / (p : ℝ)) ≤
        squaredDistance F (Qaa t) N := by
  apply le_trans _ (QbL F hF N t t₁ hmin)
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro p _ _
  exact div_nonneg (sub_nonneg.mpr (Real.abs_cos_le_one _)) (Nat.cast_nonneg p)
lemma QdO (F : ℕ → ℂ) (hF : OneBounded F)
    (Q : Finset ℕ) (N : ℕ) (Y t t₁ : ℝ)
    (hmin : squaredDistance F (Qaa t₁) N ≤
      squaredDistance F (Qaa t) N) :
    (∑ p ∈ (primesUpTo N).filter (fun p : ℕ => Y < (p : ℝ)),
      (1 - |Real.cos ((t - t₁) * Real.log (p : ℝ) / 2)|) / (p : ℝ)) ≤
        2 * squaredDistance (Qak F Q) (Qaa t) N := by
  apply (Qd8 F hF N Y t t₁ hmin).trans
  exact Qcv F (Qaa t) (mrtPrimeMask Q) N
    (fun p hp => hF p (mem_filter.mp hp).2.pos)
    (fun p _ => (QaR t p).le)
    (fun p _ => QaY Q p)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QcL (c x : ℝ) (hc : 0 < c) (hx : 1 < x) :
    Real.exp (-c * Real.sqrt (Real.log x)) ≤ 24 / (c ^ 4 * Real.log x ^ 2) := by
  have hl : 0 < Real.log x := Real.log_pos hx
  have hsq := Real.sq_sqrt hl.le
  have hpow : (c * Real.sqrt (Real.log x)) ^ 4 = c ^ 4 * Real.log x ^ 2 := by
    calc
      _ = c ^ 4 * ((Real.sqrt (Real.log x)) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hsq]
  have he := Real.pow_div_factorial_le_exp (c * Real.sqrt (Real.log x))
    (mul_nonneg hc.le (Real.sqrt_nonneg (Real.log x))) 4
  norm_num at he
  rw [hpow] at he
  have hmul := mul_le_mul_of_nonneg_right he
    (Real.exp_pos (-c * Real.sqrt (Real.log x))).le
  have hexp : Real.exp (c * Real.sqrt (Real.log x)) *
      Real.exp (-c * Real.sqrt (Real.log x)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hexp] at hmul
  apply (le_div_iff₀ (by positivity : 0 < c ^ 4 * Real.log x ^ 2)).mpr
  nlinarith [hmul]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def reciprocalLog (x : ℝ) : ℝ := x⁻¹ / Real.log x
lemma Qby {x : ℝ} (hx : 1 < x) :
    HasDerivAt reciprocalLog
      (-(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hh := (hasDerivAt_inv hx0).div (Real.hasDerivAt_log hx0) hl0
  convert! hh using 1
  · field_simp
    ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
theorem Qgf (c : ℕ → ℝ) (α K F D a b : ℝ)
    (hK : 0 ≤ K) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hsize : ∀ x ∈ Set.Icc a b, |f x| ≤ F / x)
    (hdsize : ∀ x ∈ Set.Icc a b, |deriv f x| ≤ D / x ^ 2)
    (hE : ∀ x ∈ Set.Icc a b,
      |Qae c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ x in a..b, f x)| ≤
      (2 * F + D) * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hb1 : 1 < b := ha1.trans_le hab
  have hla : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlap : 0 < Real.log a := Real.log_pos ha1
  have hxp (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := ha0.trans_le hx.1
  have hlx (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x :=
    hla.trans (Real.log_le_log ha0 hx.1)
  have hln (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log x ≠ 0 :=
    (zero_lt_one.trans_le (hlx x hx)).ne'
  have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |f x * (Qae c x - α * x)| ≤ F * K / Real.log a := by
    have hx0 := hxp x hx
    have hl0 := hln x hx
    rw [abs_mul]
    calc
      _ ≤ (F / x) * (K * x / Real.log x ^ 2) :=
        mul_le_mul (hsize x hx) (hE x hx) (abs_nonneg _) (by positivity)
      _ = F * K / Real.log x ^ 2 := by field_simp
      _ ≤ F * K / Real.log a := by
        apply div_le_div_of_nonneg_left (mul_nonneg hF hK) hlap
        have hm := Real.log_le_log ha0 hx.1
        nlinarith [sq_nonneg (Real.log x - 1), hlx x hx]
  have hderror (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |deriv f x * (Qae c x - α * x)| ≤
        (D * K) * (x⁻¹ / Real.log x ^ 2) := by
    have hx0 := hxp x hx
    have hl0 := hln x hx
    rw [abs_mul]
    calc
      _ ≤ (D / x ^ 2) * (K * x / Real.log x ^ 2) :=
        mul_le_mul (hdsize x hx) (hE x hx) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hclog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxp x hx).ne').continuousWithinAt
  have hg : IntervalIntegrable (fun x : ℝ => (D * K) * (x⁻¹ / Real.log x ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    exact ((continuousOn_id.inv₀ (fun x hx => (hxp x hx).ne')).div
      (hclog.pow 2) (fun x hx => pow_ne_zero 2 (hln x hx))).const_mul (D * K)
  have hi : |∫ x in a..b, deriv f x * (Qae c x - α * x)| ≤
      D * K / Real.log a := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hderror x ⟨hx.1.le, hx.2⟩)) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq ha1 hb1] at hh
    apply hh.trans
    have hbnonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb1).le
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (mul_nonneg hD hK) hbnonneg]
  rw [QcK c α a b ha0.le hab f hf hdf]
  calc
    _ ≤ |f b * (Qae c b - α * b)| +
        |f a * (Qae c a - α * a)| +
        |∫ t in a..b, deriv f t * (Qae c t - α * t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ F * K / Real.log a + F * K / Real.log a + D * K / Real.log a :=
      add_le_add (add_le_add (hbound b ⟨hab, le_rfl⟩) (hbound a ⟨le_rfl, hab⟩)) hi
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qaq (t x : ℝ) : ℝ :=
  (1 - Real.cos (t * Real.log x)) * reciprocalLog x
lemma Qga {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |reciprocalLog x| ≤ 1 / x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl0 : 0 < Real.log x := zero_lt_one.trans_le hl
  unfold reciprocalLog
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hl0).mpr
  have hh := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hx0.le)
  simpa only [mul_one, one_div] using hh
lemma Qf9 {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |deriv reciprocalLog x| ≤ 2 / x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl0 : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [(Qby hx).deriv, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < Real.log x + 1),
    abs_of_pos (by positivity : 0 < x ^ 2 * Real.log x ^ 2)]
  calc
    _ ≤ (2 * Real.log x ^ 2) / (x ^ 2 * Real.log x ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (Real.log x - 1)]
    _ = _ := by field_simp
lemma QcB (t x : ℝ) (hx : 1 < x) :
    HasDerivAt (Qaq t)
      ((t * Real.sin (t * Real.log x) / x) * reciprocalLog x +
        (1 - Real.cos (t * Real.log x)) * deriv reciprocalLog x) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hg := ((Real.hasDerivAt_cos (t * Real.log x)).comp x
    ((Real.hasDerivAt_log hx0).const_mul t)).const_sub 1
  have hh := hg.mul (Qby hx)
  convert! hh using 1
  · rw [(Qby hx).deriv]
    simp only [div_eq_mul_inv, Function.comp_def]
    ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QbX (t x : ℝ) (hx : 1 < x)
    (hl : 1 ≤ Real.log x) :
    |Qaq t x| ≤ 2 / x ∧
      |deriv (Qaq t) x| ≤ (|t| + 4) / x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hg : |1 - Real.cos (t * Real.log x)| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (t * Real.log x)]
  have hs : |t * Real.sin (t * Real.log x) / x| ≤ |t| / x := by
    rw [abs_div, abs_mul, abs_of_pos hx0]
    apply div_le_div_of_nonneg_right _ hx0.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.abs_sin_le_one (t * Real.log x)) (abs_nonneg t)
  have hrec := Qga hx hl
  have hdrec := Qf9 hx hl
  constructor
  · unfold Qaq
    rw [abs_mul]
    calc
      _ ≤ 2 * (1 / x) := mul_le_mul hg hrec (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  · rw [(QcB t x hx).deriv]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (|t| / x) * (1 / x) + 2 * (2 / x ^ 2) :=
        add_le_add (mul_le_mul hs hrec (abs_nonneg _) (by positivity))
          (mul_le_mul hg hdrec (abs_nonneg _) (by norm_num))
      _ = _ := by ring
theorem QdT (c : ℕ → ℝ) (α K a b t : ℝ)
    (hK : 0 ≤ K) (ha : Real.exp 1 ≤ a) (hab : a ≤ b)
    (hE : ∀ x ∈ Set.Icc a b,
      |Qae c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Qaq t n * c n) -
      α * (∫ x in a..b, Qaq t x)| ≤
        (8 + |t|) * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have hx1 (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < x := ha1.trans_le hx.1
  have hl (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (ha.trans hx.1)
  have hh := Qgf c α K 2 (|t| + 4) a b hK (by norm_num)
    (by positivity) ha hab (Qaq t)
    (fun x hx => (QcB t x (hx1 x hx)).differentiableAt)
    (fun x hx => ?_)
    (fun x hx => (QbX t x (hx1 x hx) (hl x hx)).1)
    (fun x hx => (QbX t x (hx1 x hx) (hl x hx)).2) hE
  · convert! hh using 1
    ring
  · have hxn : x ≠ 0 := (zero_lt_one.trans (hx1 x hx)).ne'
    have hln : Real.log x ≠ 0 := (Real.log_pos (hx1 x hx)).ne'
    have hc : ContDiffAt ℝ 2 (Qaq t) x := by
      unfold Qaq reciprocalLog
      fun_prop (disch := assumption)
    exact (hc.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
lemma Qda (x : ℝ) :
    (1 - Real.cos (2 * x)) / 4 ≤ 1 - |Real.cos x| := by
  have hc := Real.abs_cos_le_one x
  have hn := sq_nonneg (1 - |Real.cos x|)
  rw [Real.cos_two_mul]
  nlinarith [sq_abs (Real.cos x)]
lemma Qd7 (N : ℕ) (Y t : ℝ) :
    (∑ p ∈ (primesUpTo N).filter (fun p : ℕ => Y < (p : ℝ)),
      (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ)) ≤
      4 * ∑ p ∈ (primesUpTo N).filter (fun p : ℕ => Y < (p : ℝ)),
        (1 - |Real.cos (t * Real.log (p : ℝ) / 2)|) / (p : ℝ) := by
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  have h := Qda (t * Real.log (p : ℝ) / 2)
  have he : 2 * (t * Real.log (p : ℝ) / 2) = t * Real.log (p : ℝ) := by ring
  rw [he] at h
  have h' : 1 - Real.cos (t * Real.log (p : ℝ)) ≤
      4 * (1 - |Real.cos (t * Real.log (p : ℝ) / 2)|) := by linarith
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h' (Nat.cast_nonneg p)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
lemma Qdt {L N a : ℝ} (hL : 0 ≤ L)
    (hlog : 1000 ≤ Real.log L) (ha : 0 < a)
    (haU : a ≤ Real.exp (L/Real.log L)) (hN : Real.exp L ≤ N) :
    Real.exp ((999/1000:ℝ)*L) ≤ N/a := by
  have hlog0 : 0 < Real.log L := by linarith
  have hq : L/Real.log L ≤ L/1000 :=
    div_le_div_of_nonneg_left hL (by norm_num) hlog
  apply (le_div_iff₀ ha).mpr
  calc
    _ ≤ Real.exp ((999/1000:ℝ)*L)*Real.exp (L/1000) :=
      mul_le_mul_of_nonneg_left (haU.trans (Real.exp_le_exp.mpr hq)) (Real.exp_pos _).le
    _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ N := hN
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaE (n : ℕ) : ℝ :=
  if n.Prime then Real.log n else 0
lemma Qec (n : ℕ) :
    QaE n = Qba true n + Qba false n := by
  by_cases hn : n.Prime <;> by_cases hr : n % 5 = 1 <;>
    simp [QaE, Qba, ModFivePrime, hn, hr]
lemma Qgg (x : ℝ) :
    Qae QaE x = modFiveTheta true x + modFiveTheta false x := by
  unfold Qae modFiveTheta
  simp_rw [Qec, sum_add_distrib]
theorem Qao.halasz_prime_tail_error (hP : Qao) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ a x : ℝ, 2 ≤ a → a ≤ x →
      |Qae QaE x - x| ≤
        (K * Real.exp (-c * Real.sqrt (Real.log a))) * x / Real.log x ^ 2 := by
  obtain ⟨c, C, hc, hC, htheta⟩ := hP
  refine ⟨c / 2, 48 * C / (c / 2) ^ 4, by positivity, by positivity, ?_⟩
  intro a x ha hax
  have hx : 2 ≤ x := ha.trans hax
  have hxp : 0 < x := by linarith
  have hap : 0 < a := by linarith
  have hx1 : 1 < x := by linarith
  have hsum : |Qae QaE x - x| ≤
      2 * C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have h := htheta x hx
    unfold Qae QaE
    exact h.trans (by nlinarith [show 0 ≤ C*x*Real.exp (-c*Real.sqrt (Real.log x)) by positivity])
  have hhalf : 0 < c / 2 := by positivity
  have hpoly := QcL (c / 2) x hhalf hx1
  have hmono : Real.exp (-(c / 2) * Real.sqrt (Real.log x)) ≤
      Real.exp (-(c / 2) * Real.sqrt (Real.log a)) := by
    apply Real.exp_le_exp.mpr
    have hs := Real.sqrt_le_sqrt (Real.log_le_log hap hax)
    nlinarith
  have hexp : Real.exp (-c * Real.sqrt (Real.log x)) =
      Real.exp (-(c / 2) * Real.sqrt (Real.log x)) *
        Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply hsum.trans
  rw [hexp]
  have hb := mul_le_mul hpoly hmono (Real.exp_pos _).le (by positivity)
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * C * x by positivity)
  convert! hh using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
open scoped Classical
lemma QeZ (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (y ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) ((y ^ 2)⁻¹) y := by
    intro y hy
    have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    have hy0 : y ≠ 0 := (ha.trans_le hy'.1).ne'
    convert! (hasDerivAt_inv hy0).neg using 1
    simp
  have hc : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Icc a b) := by
    intro y hy
    have hy0 : y ≠ 0 := (ha.trans_le hy.1).ne'
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hy0)).continuousWithinAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hc.intervalIntegrable_of_Icc hab)
  linarith
lemma cosine_log_tail (T a b : ℝ) (hT : 0 < T) (ha : 0 < a) (hab : a ≤ b)
    (hTa : 1 ≤ T * a) :
    |∫ y in a..b, Real.cos (T * y) / y| ≤ 3 := by
  have hb : 0 < b := ha.trans_le hab
  have hpos (y : ℝ) (hy : y ∈ Set.Icc a b) : 0 < y := ha.trans_le hy.1
  have hu (y : ℝ) : HasDerivAt (fun y => Real.sin (T * y) / T) (Real.cos (T * y)) y := by
    have hh := ((Real.hasDerivAt_sin (T * y)).comp y ((hasDerivAt_id y).const_mul T)).div_const T
    convert! hh using 1
    · field_simp
  have hv (y : ℝ) (hy : y ∈ Set.uIcc a b) :
      HasDerivAt (fun y : ℝ => y⁻¹) (-(y ^ 2)⁻¹) y := by
    apply hasDerivAt_inv
    have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    exact (ha.trans_le hy'.1).ne'
  have hcos : IntervalIntegrable (fun y => Real.cos (T * y) / y) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (by fun_prop (disch := exact (hpos y hy).ne') :
      ContinuousAt (fun y => Real.cos (T * y) / y) y).continuousWithinAt
  have htail : IntervalIntegrable (fun y => Real.sin (T * y) / (T * y ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    have hy0 := (hpos y hy).ne'
    exact (by fun_prop (disch := positivity) :
      ContinuousAt (fun y => Real.sin (T * y) / (T * y ^ 2)) y).continuousWithinAt
  have hvin : IntervalIntegrable (fun y : ℝ => -(y ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos y hy).ne')).neg).continuousWithinAt
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun y (_ : y ∈ Set.uIcc a b) => hu y) hv
    ((by fun_prop : Continuous (fun y => Real.cos (T * y))).intervalIntegrable a b) hvin
  have heq : (∫ y in a..b, Real.cos (T * y) / y) -
      (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)) =
      Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a) := by
    rw [← intervalIntegral.integral_sub hcos htail]
    convert! hparts using 1
    · apply intervalIntegral.integral_congr
      intro y _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · field_simp
  have hendpoint (y : ℝ) (hy : a ≤ y) : |Real.sin (T * y) / (T * y)| ≤ 1 := by
    have hy0 : 0 < y := ha.trans_le hy
    rw [abs_div, abs_of_pos (mul_pos hT hy0)]
    apply (div_le_one (mul_pos hT hy0)).mpr
    exact (Real.abs_sin_le_one _).trans (hTa.trans (mul_le_mul_of_nonneg_left hy hT.le))
  have hg : IntervalIntegrable (fun y : ℝ => T⁻¹ * (y ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos y hy).ne')).const_mul _).continuousWithinAt
  have hi : |∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)| ≤ 1 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun y : ℝ => Real.sin (T * y) / (T * y ^ 2))
      (g := fun y : ℝ => T⁻¹ * (y ^ 2)⁻¹) hab
      (Filter.Eventually.of_forall (fun y hy => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hT (sq_pos_of_pos (hpos y ⟨hy.1.le, hy.2⟩)))]
        calc
          _ ≤ 1 / (T * y ^ 2) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
            (mul_nonneg hT.le (sq_nonneg y))
          _ = _ := by simp [div_eq_mul_inv, mul_inv_rev, mul_comm])) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, QeZ a b ha hab] at hh
    have hsmall : T⁻¹ * a⁻¹ ≤ 1 := by
      rw [← mul_inv_rev]
      exact (inv_le_one₀ (mul_pos ha hT)).mpr (by nlinarith)
    have hnonneg : 0 ≤ T⁻¹ * b⁻¹ := by positivity
    nlinarith
  have htriangle := abs_sub (Real.sin (T * b) / (T * b)) (Real.sin (T * a) / (T * a))
  have htriangle' := abs_add_le
    (Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a))
    (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2))
  have hformula : (∫ y in a..b, Real.cos (T * y) / y) =
      (Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a)) +
      (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)) := by linarith
  rw [hformula]
  linarith [hendpoint a le_rfl, hendpoint b hab]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qb1 (a b : ℝ) :
    mrtPrimeBand a b = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
  ext p
  simp only [mrtPrimeBand, sievePrimesUpTo, mem_sdiff, mem_filter, mem_Iic, mem_Ioc]
  by_cases hp : p.Prime <;> simp only [hp, and_true, and_false, not_false_eq_true]
  omega
lemma Qeh (a b t : ℝ) :
    (∑ p ∈ mrtPrimeBand a b, (1 - Real.cos (t * Real.log p)) / p) =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Qaq t n * QaE n := by
  rw [Qb1, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime
  · rw [if_pos hp, QaE, if_pos hp]
    have hl : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    unfold Qaq reciprocalLog
    field_simp
  · simp [QaE, hp]
theorem Qao.halasz_prime_phase_error (hP : Qao) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ a b t : ℝ, Real.exp 1 ≤ a → a ≤ b →
      |(∑ p ∈ mrtPrimeBand a b, (1 - Real.cos (t * Real.log p)) / p) -
        (∫ x in a..b, Qaq t x)| ≤
          (8 + |t|) * K * Real.exp (-c * Real.sqrt (Real.log a)) / Real.log a := by
  obtain ⟨c, K, hc, hK, htail⟩ := hP.halasz_prime_tail_error
  refine ⟨c, K, hc, hK, ?_⟩
  intro a b t ha hab
  have ha2 : 2 ≤ a := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hh := QdT QaE 1
    (K * Real.exp (-c * Real.sqrt (Real.log a))) a b t (by positivity) ha hab
    (fun x hx => by simpa only [one_mul] using htail a x ha2 hx.1)
  rw [← Qeh, one_mul] at hh
  convert! hh using 1
  ring
lemma QdH (a b t : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    (∫ x in a..b, Qaq t x) =
      ∫ y in Real.log a..Real.log b, (1 - Real.cos (t * y)) / y := by
  have hxp (x : ℝ) (hx : x ∈ Set.uIcc a b) : 0 < x := by
    rw [Set.uIcc_of_le hab] at hx
    exact (zero_lt_one.trans ha).trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ Set.uIcc a b) := Real.hasDerivAt_log (hxp x hx).ne'
  have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc a b) :=
    continuousOn_id.inv₀ (fun x hx => (hxp x hx).ne')
  have hg : ContinuousOn (fun y : ℝ => (1 - Real.cos (t * y)) / y)
      (Real.log '' Set.uIcc a b) := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : a ≤ x := by rw [Set.uIcc_of_le hab] at hx; exact hx.1
    have hn : Real.log x ≠ 0 := (Real.log_pos (ha.trans_le hx')).ne'
    exact (by fun_prop (disch := assumption) :
      ContinuousAt (fun y : ℝ => (1 - Real.cos (t * y)) / y) (Real.log x)).continuousWithinAt
  rw [← intervalIntegral.integral_comp_mul_deriv' hd hc hg]
  apply intervalIntegral.integral_congr
  intro x _
  unfold Qaq reciprocalLog
  simp only [Function.comp_def, div_eq_mul_inv]
  ring
lemma QdG (a b t : ℝ) (ha : 1 < a) (hab : a ≤ b)
    (ht : 1 ≤ |t| * Real.log a) :
    Real.log (Real.log b / Real.log a) - 3 ≤
      ∫ x in a..b, Qaq t x := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log (zero_lt_one.trans ha) hab
  have hlb : 0 < Real.log b := hla.trans_le hlab
  have ht0 : 0 < |t| := by
    by_contra hn
    have hz : |t| = 0 := le_antisymm (le_of_not_gt hn) (abs_nonneg t)
    rw [hz, zero_mul] at ht
    norm_num at ht
  have hcos (y : ℝ) : Real.cos (|t| * y) = Real.cos (t * y) := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, Real.cos_neg]
  have htail := (abs_le.mp (cosine_log_tail |t| (Real.log a) (Real.log b)
    ht0 hla hlab ht)).2
  simp_rw [hcos] at htail
  rw [QdH a b t ha hab]
  have hi₁ : IntervalIntegrable (fun y : ℝ => 1 / y) volume (Real.log a) (Real.log b) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlab
    intro y hy
    exact (continuousAt_const.div continuousAt_id (hla.trans_le hy.1).ne').continuousWithinAt
  have hi₂ : IntervalIntegrable (fun y : ℝ => Real.cos (t * y) / y)
      volume (Real.log a) (Real.log b) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlab
    intro y hy
    have hn := (hla.trans_le hy.1).ne'
    exact (by fun_prop (disch := assumption) :
      ContinuousAt (fun y : ℝ => Real.cos (t * y) / y) y).continuousWithinAt
  have he : (∫ y in Real.log a..Real.log b, (1 - Real.cos (t * y)) / y) =
      Real.log (Real.log b / Real.log a) -
        ∫ y in Real.log a..Real.log b, Real.cos (t * y) / y := by
    rw [← integral_one_div_of_pos hla hlb, ← intervalIntegral.integral_sub hi₁ hi₂]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  rw [he]
  linarith
lemma Qd2 (N : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    mrtPrimeBand Y N = (primesUpTo N).filter (fun p : ℕ => Y < (p : ℝ)) := by
  rw [Qb1]
  ext p
  simp only [mem_filter, mem_Ioc, Nat.floor_natCast, primesUpTo, mem_range]
  rw [Nat.floor_lt hY]
  rw [Nat.lt_succ_iff]
  tauto
theorem Qao.halasz_prime_phase_lower (hP : Qao) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ a b t : ℝ,
      Real.exp 1 ≤ a → a ≤ b → 1 ≤ |t| * Real.log a →
      Real.log (Real.log b / Real.log a) - 3 -
          (8 + |t|) * K * Real.exp (-c * Real.sqrt (Real.log a)) / Real.log a ≤
        ∑ p ∈ mrtPrimeBand a b, (1 - Real.cos (t * Real.log p)) / p := by
  obtain ⟨c, K, hc, hK, hh⟩ := hP.halasz_prime_phase_error
  refine ⟨c, K, hc, hK, ?_⟩
  intro a b t ha hab ht
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have hi := QdG a b t ha1 hab ht
  have he := (abs_le.mp (hh a b t ha hab)).1
  linarith
theorem Qao.halasz_masked_phase_lower (hP : Qao) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (F : ℕ → ℂ), OneBounded F →
      ∀ (Q : Finset ℕ) (N : ℕ) (Y t t₁ : ℝ),
      Real.exp 1 ≤ Y → Y ≤ N → 1 ≤ |t - t₁| * Real.log Y →
      squaredDistance F (Qaa t₁) N ≤
        squaredDistance F (Qaa t) N →
      (Real.log (Real.log N / Real.log Y) - 3 -
        (8 + |t - t₁|) * K * Real.exp (-c * Real.sqrt (Real.log Y)) / Real.log Y) / 8 ≤
          squaredDistance (Qak F Q) (Qaa t) N := by
  obtain ⟨c, K, hc, hK, hh⟩ := hP.halasz_prime_phase_lower
  refine ⟨c, K, hc, hK, ?_⟩
  intro F hF Q N Y t t₁ hY hYN ht hmin
  have hY0 : 0 ≤ Y := (Real.exp_pos 1).le.trans hY
  have hphase := hh Y N (t - t₁) hY hYN ht
  rw [Qd2 N Y hY0] at hphase
  have hcos := Qd7 N Y (t - t₁)
  have hdist := QdO F hF Q N Y t t₁ hmin
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Topology
lemma QdW (c K : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, (8 + y ^ 80) * K * Real.exp (-c * y) ≤ 1 := by
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
  have h80 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (80 : ℕ) c hc
  simp only [Real.rpow_natCast] at h80
  have hh := ((h0.const_mul 8).add h80).mul_const K
  have hlim : Tendsto (fun y : ℝ => (8 + y ^ 80) * K * Real.exp (-c * y))
      atTop (𝓝 0) := by
    convert! hh using 1
    · ext y
      simp only [Real.rpow_zero, one_mul]
      ring
    · norm_num
  exact (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono
    (fun _ h => h.le)
lemma QdL (N : ℕ) (y : ℝ) (hy : 1 < y)
    (hN : Real.log N = y ^ 4) :
    Real.exp 1 ≤ Real.exp (y ^ 2) ∧ Real.exp (y ^ 2) ≤ N ∧
      Real.log (Real.log N / Real.log (Real.exp (y ^ 2))) =
        Real.log (Real.log N) / 2 := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hy2 : 1 < y ^ 2 := by nlinarith
  have hNp : 0 < (N : ℝ) := by
    have hh : 1 < (N : ℝ) := (Real.log_pos_iff (Nat.cast_nonneg N)).mp
      (by rw [hN]; positivity)
    linarith
  refine ⟨Real.exp_le_exp.mpr hy2.le, ?_, ?_⟩
  · rw [← Real.exp_log hNp, hN]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (y ^ 2 - 1)]
  · rw [Real.log_exp, hN, Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    ring
theorem QdR [Fact Qao] :
    ∀ᶠ y : ℝ in atTop, ∀ (F : ℕ → ℂ), OneBounded F →
      ∀ (Q : Finset ℕ) (N : ℕ) (t t₁ : ℝ), Real.log N = y ^ 4 →
      1 ≤ |t - t₁| * y ^ 2 → |t - t₁| ≤ y ^ 80 →
      squaredDistance F (Qaa t₁) N ≤
        squaredDistance F (Qaa t) N →
      Real.log (Real.log N) / 16 - 1 / 2 ≤
        squaredDistance (Qak F Q) (Qaa t) N := by
  obtain ⟨c, K, hc, hK, hphase⟩ := (Fact.out (p := Qao)).halasz_masked_phase_lower
  filter_upwards [eventually_gt_atTop (1 : ℝ), QdW c K hc]
    with y hy herr
  intro F hF Q N t t₁ hN htlo hthi hmin
  obtain ⟨hlo, hhi, hlog⟩ := QdL N y hy hN
  have hh := hphase F hF Q N (Real.exp (y ^ 2)) t t₁ hlo hhi
    (by simpa only [Real.log_exp] using htlo) hmin
  rw [hlog, Real.log_exp, Real.sqrt_sq (by linarith : 0 ≤ y)] at hh
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hnum : (8 + |t - t₁|) * K * Real.exp (-c * y) ≤ 1 := by
    apply le_trans _ herr
    gcongr
  have herr' : (8 + |t - t₁|) * K * Real.exp (-c * y) / y ^ 2 ≤ 1 := by
    exact (div_le_one (by positivity : 0 < y ^ 2)).mpr (hnum.trans hy2)
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem QdQ [Fact Qao] :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), OneBounded F →
      ∀ (Q : Finset ℕ) (t t₁ : ℝ),
      1/2 ≤ |t - t₁| →
      |t - t₁| ≤ (Real.log N) ^ 20 →
      squaredDistance F (Qaa t₁) N ≤
        squaredDistance F (Qaa t) N →
      (31 / 500 : ℝ) * Real.log (Real.log N) ≤
        squaredDistance (Qak F Q) (Qaa t) N := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hroot : Tendsto (fun N : ℕ => Real.sqrt (Real.sqrt (Real.log N)))
      atTop atTop := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hlog)
  have hll := (Real.tendsto_log_atTop.comp hlog).eventually
    (eventually_ge_atTop (1000 : ℝ))
  filter_upwards [hroot.eventually QdR,
    hlog.eventually (eventually_ge_atTop (4 : ℝ)), hll] with N hN hl hllN
  dsimp only [Function.comp_def] at hllN
  intro F hF Q t t₁ htlo hthi hmin
  have hl0 : 0 ≤ Real.log N := by linarith
  have hs : Real.sqrt (Real.sqrt (Real.log N)) ^ 2 = Real.sqrt (Real.log N) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hfour : Real.sqrt (Real.sqrt (Real.log N)) ^ 4 = Real.log N := by
    calc
      _ = (Real.sqrt (Real.sqrt (Real.log N)) ^ 2) ^ 2 := by ring
      _ = Real.log N := by rw [hs, Real.sq_sqrt hl0]
  have h80 : Real.sqrt (Real.sqrt (Real.log N)) ^ 80 = (Real.log N) ^ 20 := by
    calc
      _ = (Real.sqrt (Real.sqrt (Real.log N)) ^ 4) ^ 20 := by rw [← pow_mul]
      _ = _ := by rw [hfour]
  have hs2 : 2 ≤ Real.sqrt (Real.log N) := by
    have hsq := Real.sq_sqrt hl0
    have hn := Real.sqrt_nonneg (Real.log N)
    nlinarith
  have ht : 1 ≤ |t - t₁| * Real.sqrt (Real.log N) := by nlinarith
  have hh := hN F hF Q N t t₁ hfour.symm
    (by simpa only [hs] using ht) (by simpa only [h80] using hthi) hmin
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
lemma Qdo (c t : ℝ)
    (ht : t ∈ Set.Ioc (c-1/2) (c+1/2)) :
    1/Real.sqrt (1+t^2) ≤ 3/(1+|c|) := by
  have hs : 0 < Real.sqrt (1+t^2) := Real.sqrt_pos.mpr (by positivity)
  have hs1 : 1 ≤ Real.sqrt (1+t^2) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith
  have hst : |t| ≤ Real.sqrt (1+t^2) := by
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs]
    linarith
  have hdiff : |c-t| ≤ 1/2 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hc : |c| ≤ 1/2+|t| := by
    have hh := abs_add_le (c-t) t
    rw [sub_add_cancel] at hh
    linarith
  apply (div_le_div_iff₀ hs (by positivity : 0 < 1+|c|)).mpr
  nlinarith
theorem QeW {x δ T A W c : ℝ}
    (hx : 0 < x) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (P Q F : ℝ → ℂ) (hP : Continuous P) (hQ : Continuous Q)
    (hi : IntegrableOn (fun t => P t*Q t*F t*
      Qah x δ (1+(t:ℂ)*Complex.I)) (Set.Ioc (-T) T))
    (hF : ∀ t ∈ Set.Ioc (-T) T, t ∉ Set.Ioc (c-1/2) (c+1/2) → ‖F t‖ ≤ A)
    (hFW : ∀ t ∈ Set.Ioc (-T) T, ‖F t‖ ≤ W) :
    ‖∫ t in -T..T, P t*Q t*F t*
      Qah x δ (1+(t:ℂ)*Complex.I)‖ ≤
      (4*x*A)*(Real.sqrt (∫ t in -T..T, ‖P t‖^2)*
        Real.sqrt (∫ t in -T..T, ‖Q t‖^2*(1+t^2)⁻¹)) +
      (12*x*W/(1+|c|))*(Real.sqrt (∫ t in (c-1/2)..(c+1/2), ‖P t‖^2)*
        Real.sqrt (∫ t in (c-1/2)..(c+1/2), ‖Q t‖^2)) := by
  let D := Set.Ioc (-T) T
  let E := Set.Ioc (c-1/2) (c+1/2)
  let I := fun t => P t*Q t*F t*Qah x δ (1+(t:ℂ)*Complex.I)
  let G := fun t => ‖P t‖*‖Q t‖/Real.sqrt (1+t^2)
  let J := fun t => ‖P t‖*‖Q t‖
  have hG : Continuous G := (hP.norm.mul hQ.norm).div
    ((continuous_const.add (continuous_id.pow 2)).sqrt)
    (fun t => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hJ : Continuous J := hP.norm.mul hQ.norm
  have hGD : IntegrableOn G D :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -T ≤ T)).mp
      (hG.intervalIntegrable _ _)
  have hJE : IntegrableOn J E :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : c-1/2 ≤ c+1/2)).mp
      (hJ.intervalIntegrable _ _)
  have hsmall : ‖∫ t in D \ E, I t‖ ≤ (4*x*A)*∫ t in D, G t := by
    calc
      _ ≤ ∫ t in D \ E, (4*x*A)*G t := by
        apply norm_integral_le_of_norm_le ((hGD.mono_set Set.sdiff_subset).const_mul _)
        apply (ae_restrict_mem (measurableSet_Ioc.diff measurableSet_Ioc)).mono
        intro t ht
        have hk := QbY hx hδ hδ1 t
        rw [Qcc] at hk
        dsimp [I,G]
        simp only [norm_mul]
        calc
          _ ≤ (‖P t‖*‖Q t‖*A)*(4*x/Real.sqrt (1+t^2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hF t ht.1 ht.2) (by positivity))
              hk (norm_nonneg _) (by positivity)
          _ = _ := by ring
      _ ≤ ∫ t in D, (4*x*A)*G t := setIntegral_mono_set
        (hGD.const_mul _) (Filter.Eventually.of_forall (fun t => by dsimp [G]; positivity))
        (Filter.Eventually.of_forall Set.sdiff_subset)
      _ = _ := integral_const_mul _ _
  have hlarge : ‖∫ t in D ∩ E, I t‖ ≤ (12*x*W/(1+|c|))*∫ t in E, J t := by
    calc
      _ ≤ ∫ t in D ∩ E, (12*x*W/(1+|c|))*J t := by
        apply norm_integral_le_of_norm_le ((hJE.mono_set Set.inter_subset_right).const_mul _)
        apply (ae_restrict_mem (measurableSet_Ioc.inter measurableSet_Ioc)).mono
        intro t ht
        have hk := QbY hx hδ hδ1 t
        rw [Qcc] at hk
        have hw := Qdo c t ht.2
        have hkernel : ‖Qah x δ (1+(t:ℂ)*Complex.I)‖ ≤
            12*x/(1+|c|) := by
          apply hk.trans
          have hh := mul_le_mul_of_nonneg_left hw (show 0 ≤ 4*x by positivity)
          convert! hh using 1 <;> ring
        dsimp [I,J]
        simp only [norm_mul]
        calc
          _ ≤ (‖P t‖*‖Q t‖*W)*(12*x/(1+|c|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hFW t ht.1) (by positivity))
              hkernel (norm_nonneg _) (by positivity)
          _ = _ := by ring
      _ ≤ ∫ t in E, (12*x*W/(1+|c|))*J t := setIntegral_mono_set
        (hJE.const_mul _) (Filter.Eventually.of_forall (fun t => by dsimp [J]; positivity))
        (Filter.Eventually.of_forall Set.inter_subset_right)
      _ = _ := integral_const_mul _ _
  have hsplit := integral_inter_add_sdiff (f := I) (s := D) (t := E) measurableSet_Ioc hi
  have hnorm := norm_add_le (∫ t in D ∩ E, I t) (∫ t in D \ E, I t)
  rw [hsplit] at hnorm
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  apply (hnorm.trans (add_le_add hlarge hsmall)).trans
  have hcs := QeS (by linarith : -T ≤ T) P Q hP hQ
  have hce := QbS (by linarith : c-1/2 ≤ c+1/2)
    (fun t => ‖P t‖) (fun t => ‖Q t‖) hP.norm hQ.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)] at hcs
  rw [intervalIntegral.integral_of_le (by linarith : c-1/2 ≤ c+1/2)] at hce
  change (∫ t in D, G t) ≤ _ at hcs
  change (∫ t in E, J t) ≤ _ at hce
  nlinarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ 4*x*A by positivity),
    mul_le_mul_of_nonneg_left hce (show 0 ≤ 12*x*W/(1+|c|) by positivity)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
theorem Qes [Fact Qal] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (x δ T A W c : ℝ), 0 < x → 0 < δ → δ ≤ 1 → B ≤ T → 0 ≤ A → 0 ≤ W →
    ∀ (P Q : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T^2 ≤ (p:ℝ)) →
      (∀ q ∈ Q, q.Prime) → ∀ (a b : ℕ → ℂ) (F : ℝ → ℂ),
      let P₁ := Qac P
        (fun p => a p*((Real.log (p:ℝ)/p:ℝ):ℂ)) (fun p => -Real.log (p:ℝ))
      let Q₁ := Qac Q
        (fun q => b q*((Real.log (q:ℝ)/q:ℝ):ℂ)) (fun q => -Real.log (q:ℝ))
      IntegrableOn (fun t => P₁ t*Q₁ t*F t*
        Qah x δ (1+(t:ℂ)*Complex.I)) (Set.Ioc (-T) T) →
      (∀ t ∈ Set.Ioc (-T) T, t ∉ Set.Ioc (c-1/2) (c+1/2) → ‖F t‖ ≤ A) →
      (∀ t ∈ Set.Ioc (-T) T, ‖F t‖ ≤ W) →
      ‖∫ t in -T..T, P₁ t*Q₁ t*F t*
        Qah x δ (1+(t:ℂ)*Complex.I)‖ ≤
      (C*x*(A+W/(1+|c|)))*
        (Real.sqrt (∑ p ∈ P, ‖a p‖^2*(Real.log (p:ℝ)/p))*
          Real.sqrt (∑ q ∈ Q, ‖b q‖^2*(Real.log (q:ℝ)/q))) := by
  obtain ⟨C₁,B,hC₁,hB,hfirst⟩ := Qee
  obtain ⟨C₂,hC₂,hsecond⟩ := Qef
  obtain ⟨C₃,hC₃,hunit⟩ := Qb4
  let C := 4*Real.sqrt C₁*Real.sqrt C₂+12*C₃
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,B,hC,hB,?_⟩
  intro x δ T A W c hx hδ hδ1 hBT hA hW P Q hP hQ a b F
  dsimp only
  intro hi hFA hFW
  let P₁ := Qac P
    (fun p => a p*((Real.log (p:ℝ)/p:ℝ):ℂ)) (fun p => -Real.log (p:ℝ))
  let Q₁ := Qac Q
    (fun q => b q*((Real.log (q:ℝ)/q:ℝ):ℂ)) (fun q => -Real.log (q:ℝ))
  let Mp := ∑ p ∈ P, ‖a p‖^2*(Real.log (p:ℝ)/p)
  let Mq := ∑ q ∈ Q, ‖b q‖^2*(Real.log (q:ℝ)/q)
  have hT : 0 ≤ T := (show (0:ℝ) ≤ B by linarith).trans hBT
  have hp : (∫ t in -T..T, ‖P₁ t‖^2) ≤ C₁*Mp := hfirst T P hBT hP a
  have hqi := QbF Q
    (fun q => b q*((Real.log (q:ℝ)/q:ℝ):ℂ)) (fun q => -Real.log (q:ℝ))
  have hq : (∫ t in -T..T, ‖Q₁ t‖^2*(1+t^2)⁻¹) ≤ C₂*Mq := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    exact (setIntegral_le_integral hqi (Filter.Eventually.of_forall (fun t => by positivity))).trans
      (hsecond Q hQ b)
  have hpu : (∫ t in (c-1/2)..(c+1/2), ‖P₁ t‖^2) ≤ C₃*Mp :=
    hunit P (fun p hp => (hP p hp).1) a c
  have hqu : (∫ t in (c-1/2)..(c+1/2), ‖Q₁ t‖^2) ≤ C₃*Mq := hunit Q hQ b c
  have hmid := QeW hx hδ hδ1 hT hA hW P₁ Q₁ F
    (QaW P _ _) (QaW Q _ _) hi hFA hFW
  apply hmid.trans
  calc
    _ ≤ (4*x*A)*(Real.sqrt (C₁*Mp)*Real.sqrt (C₂*Mq)) +
        (12*x*W/(1+|c|))*(Real.sqrt (C₃*Mp)*Real.sqrt (C₃*Mq)) := by
      gcongr
    _ = (4*Real.sqrt C₁*Real.sqrt C₂*x*A+12*C₃*x*(W/(1+|c|)))*
        (Real.sqrt Mp*Real.sqrt Mq) := by
      simp only [Real.sqrt_mul hC₁.le,Real.sqrt_mul hC₂.le,Real.sqrt_mul hC₃.le]
      conv_rhs => rw [← Real.sq_sqrt hC₃.le]
      ring
    _ ≤ (C*x*(A+W/(1+|c|)))*(Real.sqrt Mp*Real.sqrt Mq) := by
      have hmain : 4*Real.sqrt C₁*Real.sqrt C₂ ≤ C :=
        le_add_of_nonneg_right (by positivity)
      have hbad : 12*C₃ ≤ C := le_add_of_nonneg_left (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hmain (show 0 ≤ x*A by positivity),
        mul_le_mul_of_nonneg_right hbad (show 0 ≤ x*(W/(1+|c|)) by positivity)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex MeasureTheory
open _root_.Erdos970 (QaI Qag)
open scoped Classical
theorem Qeo [Fact Qal] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n) → OneBounded f →
    ∀ (N : ℕ) (x T A W τ R : ℝ) (m : ℕ), 0 < x → 0 < m → (m : ℝ) ≤ x →
      (∀ n : ℕ, x ≠ (n : ℝ)) → B ≤ T → 0 ≤ A → 0 ≤ W → 0 ≤ R →
    ∀ (P Q : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ)) →
      (∀ q ∈ Q, q.Prime) → ∀ a b : ℕ → ℂ,
      (∀ p ∈ P, ‖a p‖ ≤ R) → (∀ q ∈ Q, ‖b q‖ ≤ 1) →
      (∀ t ∈ Set.Ioc (-T) T, t ∉ Set.Ioc (τ-1/2) (τ+1/2) →
        ‖LSeries (Qai f N) (1 + (t : ℂ) * I)‖ ≤ A) →
      (∀ t : ℝ, ‖LSeries (Qai f N) (1 + (t : ℂ) * I)‖ ≤ W) →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊,
      (LSeries.convolution (Qan P (fun p => (Real.log (p : ℝ) : ℂ) * a p)) (LSeries.convolution (Qan Q (fun q => (Real.log (q : ℝ) : ℂ) * b q)) (Qai f N))) n‖ ≤
      (C * x * (A+W/(1+|τ|))) *
        (Real.sqrt (∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)) *
          Real.sqrt (∑ q ∈ Q, ‖b q‖ ^ 2 * (Real.log (q : ℝ) / q))) +
      40 * x * (R * ∑ p ∈ P, Real.log (p : ℝ) / p) *
        (∑ q ∈ Q, Real.log (q : ℝ) / q) * W / ((m / x) * T) +
      R * Real.log (x + m) ^ 2 * m := by
  obtain ⟨C, B, hC, hB, hmid⟩ := Qes
  refine ⟨C, B, hC, hB, ?_⟩
  intro f hf1 hf hbound N x T A W τ R m hx hm hmx hxnat hBT hA hW hR P Q hP hQ a b ha hb hFA hFW
  let c : ℕ → ℂ := LSeries.convolution (Qan P (fun p => (Real.log (p : ℝ) : ℂ) * a p)) (LSeries.convolution (Qan Q (fun q => (Real.log (q : ℝ) : ℂ) * b q)) (Qai f N))
  let D := QaP P a
  let E := QaP Q b
  let F := fun t : ℝ => LSeries (Qai f N) (1 + (t : ℂ) * I)
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hsum (t : ℝ) : LSeriesSummable c (1 + (t : ℂ) * I) :=
    (QaV P _ _).convolution
      ((QaV Q _ _).convolution
        (Qbr f hf1 hf hbound N t))
  have hc : LSeriesSummable c 1 := by simpa using hsum 0
  have hline (t : ℝ) : LSeries c (1 + (t : ℂ) * I) = D t * E t * F t := by
    dsimp only [c]
    rw [LSeries_convolution' (QaV P _ _)
      ((QaV Q _ _).convolution
        (Qbr f hf1 hf hbound N t)),
      LSeries_convolution' (QaV Q _ _)
        (Qbr f hf1 hf hbound N t),
      QbP, QbP,
      Qb6 P a hPl t, Qb6 Q b hQ t]
    dsimp [D, E, F]
    ring
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 < (m : ℝ) / x := div_pos hmR hx
  have hδ1 : (m : ℝ) / x ≤ 1 := (div_le_one hx).mpr hmx
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < B) hBT
  have hpMass : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) / p := sum_nonneg (fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPl p hp).one_le)) (Nat.cast_nonneg _))
  have hqMass : 0 ≤ ∑ q ∈ Q, Real.log (q : ℝ) / q := sum_nonneg (fun q hq =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hQ q hq).one_le)) (Nat.cast_nonneg _))
  have hint : Integrable (fun t : ℝ => D t * E t * F t *
      Qah x (m / x) (1 + (t : ℂ) * I)) := by
    simpa only [hline] using QcT c hc hx hδ
  have htail := QeV D E F hx hδ hδ1 hT
    (mul_nonneg hR hpMass) hqMass hW
    (Qb5 P a hPl ha)
    (fun t => by simpa only [one_mul] using Qb5 Q b hQ hb t)
    hFW hint
  have hmiddle := hmid x (m / x) T A W τ hx hδ hδ1 hBT hA hW P Q hP hQ a b F
    hint.integrableOn hFA (fun t _ => hFW t)
  have hcoeff (n : ℕ) : ‖c n‖ ≤ R * Real.log (n : ℝ) ^ 2 :=
    QeF _ _ _ hR
      (halasz_finite_prime_mangoldt_bound P a hPl hR ha)
      (fun n : ℕ => by simpa only [one_mul] using
        halasz_finite_prime_mangoldt_bound Q b hQ (R := 1) (by norm_num) hb n)
      (Qez f hbound N) n
  have hboundary (n : ℕ) (hn : n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) :
      ‖c n‖ ≤ R * Real.log (x + m) ^ 2 := by
    have hn0 : 0 < n := by have := (mem_Icc.mp hn).1; omega
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hnle : (n : ℝ) ≤ x + m := by
      have hh : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) + m := by exact_mod_cast (mem_Icc.mp hn).2
      linarith [Nat.floor_le hx.le]
    exact (hcoeff n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg hn1)
        (Real.log_le_log (by positivity) hnle) 2) hR)
  have hunsmooth := QeY c hc hx m hm hxnat hboundary
  have hnorm := QeR
    (fun s => LSeries c s * Qah x (m / x) s)
  simp_rw [hline] at hnorm
  have hcompare := norm_add_le
    (Qag (fun s => LSeries c s * Qah x (m / x) s) 1)
    ((∑ n ∈ Icc 1 ⌊x⌋₊, c n) -
      Qag (fun s => LSeries c s * Qah x (m / x) s) 1)
  rw [add_sub_cancel, norm_sub_rev] at hcompare
  change ‖∑ n ∈ Icc 1 ⌊x⌋₊, c n‖ ≤ _
  dsimp only [D, E, QaP] at htail hnorm
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
theorem Qdx [Fact Qal] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n) → OneBounded f →
    ∀ (N m : ℕ) (v T A W τ : ℝ), 2 ≤ N → 0 < m → m ≤ N → Real.log 2 ≤ v →
      B ≤ T → 0 ≤ A → 0 ≤ W →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ) ∧
      v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v) →
      (∀ t ∈ Set.Ioc (-T) T, t ∉ Set.Ioc (τ-1/2) (τ+1/2) →
        ‖LSeries (Qai f N) (1 + (t : ℂ) * I)‖ ≤ A) →
      (∀ t : ℝ, ‖LSeries (Qai f N) (1 + (t : ℂ) * I)‖ ≤ W) →
      ‖QaL f N P‖ ≤ C * N * (A+W/(1+|τ|)) +
        C * N * v * W / (((m : ℝ) / ((N : ℝ) + 1 / 2)) * T) +
        (m : ℝ) / v * Real.log (3 * N) ^ 2 := by
  obtain ⟨C₀, B, hC₀, hB, htriple⟩ := Qeo
  obtain ⟨K, hK, hweights⟩ := QcX
  let U := 1 + 2 * Qab / Real.log 2
  let V := 2 + Qab / Real.log 2
  let C := 2 * C₀ * K + 80 * U * V
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM := QaJ
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, B, hC, hB, ?_⟩
  intro f hf1 hf hbound N m v T A W τ hN hm hmN hv hBT hA hW P hP hFA hFW
  let x : ℝ := (N : ℝ) + 1 / 2
  let Q := sievePrimesUpTo (Real.exp (2 * v))
  let a := fun p : ℕ => f p / (Real.log ((N : ℝ) / p) : ℂ)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx : 0 < x := by dsimp [x]; positivity
  have hxle : x ≤ 2 * N := by
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [x]
    linarith
  have hv0 : 0 < v := htwo.trans_le hv
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < B) hBT
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmle : (m : ℝ) ≤ x := by
    have hmr : (m : ℝ) ≤ N := by exact_mod_cast hmN
    dsimp [x]
    linarith
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hPb : ∀ p ∈ P, p.Prime ∧ v ≤ Real.log ((N : ℝ) / p) ∧
      Real.log ((N : ℝ) / p) < 2 * v := fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩
  have hQl : ∀ q ∈ Q, q.Prime := fun q hq => QaZ _ q hq
  have hQb : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ Real.exp (2 * v) := fun q hq =>
    ⟨hQl q hq, QcE _ (Real.exp_pos _).le q hq⟩
  have hPsub : P ⊆ Icc 1 N := by
    intro p hp
    have he := (Qbo hN0 (hPl p hp) (hP p hp).2.2.1 (hP p hp).2.2.2).2
    have hdiv : (N : ℝ) / Real.exp v ≤ N :=
      div_le_self hN0.le (Real.one_le_exp_iff.mpr hv0.le)
    exact mem_Icc.mpr ⟨(hPl p hp).pos, by exact_mod_cast he.trans hdiv⟩
  have hcover : ∀ p ∈ P, ∀ q, q.Prime → q ≤ N / p → q ∈ Q := by
    intro p hp q hq hqN
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPl p hp).pos
    have hcut : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    have hy0 : 0 < (N : ℝ) / p := div_pos hN0 hp0
    have hupper := (Real.log_lt_iff_lt_exp hy0).mp (hP p hp).2.2.2
    have hqr : (q : ℝ) ≤ Real.exp (2 * v) := (by exact_mod_cast hqN : (q : ℝ) ≤ ((N / p : ℕ) : ℝ)).trans
      (hcut.trans hupper.le)
    exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mpr hqr), hq⟩
  have ha : ∀ p ∈ P, ‖a p‖ ≤ v⁻¹ := fun p hp =>
    QbC f hbound hv0 (hPl p hp).pos (hP p hp).2.2.1
  have hb : ∀ q ∈ Q, ‖f q‖ ≤ 1 := fun q hq => hbound q (hQl q hq).pos
  have hestimate := htriple f hf1 hf hbound N x T A W τ (v⁻¹) m hx hm hmle
    (Qfc N) hBT hA hW (inv_nonneg.mpr hv0.le) P Q
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hQl a f ha hb hFA hFW
  have heqa : (fun p : ℕ => (Real.log (p : ℝ) : ℂ) * a p) =
      fun p : ℕ => (Real.log (p : ℝ) : ℂ) * f p / (Real.log ((N : ℝ) / p) : ℂ) := by
    funext p
    dsimp [a]
    ring
  rw [show ⌊x⌋₊ = N from Qfb N, heqa,
    Qdz f N P Q hPsub hQl hcover] at hestimate
  have hweight := hweights f hbound N v hN0 hv P Q hPb hQb
  have hpMass : (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ U * v :=
    Qbp hN0 hv P hPb
  have hqMass : (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ V * v := by
    have hq := Qb7 (Y := Real.exp (2 * v))
      (Real.one_le_exp_iff.mpr (by linarith)) Q hQb
    rw [Real.log_exp] at hq
    have hscale := mul_le_mul_of_nonneg_left hv
      (show 0 ≤ Qab / Real.log 2 from div_nonneg hM htwo.le)
    rw [div_mul_cancel₀ _ htwo.ne'] at hscale
    dsimp [V]
    linarith
  have hp0 : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) / p := sum_nonneg (fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPl p hp).one_le)) (Nat.cast_nonneg _))
  have hq0 : 0 ≤ ∑ q ∈ Q, Real.log (q : ℝ) / q := sum_nonneg (fun q hq =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hQl q hq).one_le)) (Nat.cast_nonneg _))
  have hsmall : v⁻¹ * (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ U := by
    apply (mul_le_mul_of_nonneg_left hpMass (inv_nonneg.mpr hv0.le)).trans_eq
    field_simp
  have hprod : (v⁻¹ * ∑ p ∈ P, Real.log (p : ℝ) / p) *
      (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ U * (V * v) :=
    mul_le_mul hsmall hqMass hq0 hU.le
  have hlog : Real.log (x + m) ^ 2 ≤ Real.log (3 * N) ^ 2 := by
    have hmr : (m : ℝ) ≤ N := by exact_mod_cast hmN
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    apply pow_le_pow_left₀ (Real.log_nonneg (by dsimp [x]; linarith))
    exact Real.log_le_log (by positivity) (by dsimp [x]; linarith)
  have hcmain : 2 * C₀ * K ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 80 * U * V by positivity]
  have hctail : 80 * U * V ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 2 * C₀ * K by positivity]
  change ‖QaL f N P‖ ≤ _ at hestimate ⊢
  calc
    _ ≤ _ := hestimate
    _ ≤ (C₀ * (2 * N) * (A+W/(1+|τ|))) * K +
        40 * (2 * N) * (U * (V * v)) * W / ((m / x) * T) +
        v⁻¹ * Real.log (3 * N) ^ 2 * m := by
      apply add_le_add
      · apply add_le_add
        · calc
            _ ≤ (C₀ * x * (A+W/(1+|τ|))) * K := mul_le_mul_of_nonneg_left hweight (by positivity)
            _ ≤ _ := by gcongr
        · calc
            _ = (40 * x * W / ((m / x) * T)) *
                ((v⁻¹ * ∑ p ∈ P, Real.log (p : ℝ) / p) *
                  (∑ q ∈ Q, Real.log (q : ℝ) / q)) := by ring
            _ ≤ (40 * x * W / ((m / x) * T)) * (U * (V * v)) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
            _ ≤ (40 * (2 * N) * W / ((m / x) * T)) * (U * (V * v)) := by
              gcongr
            _ = _ := by ring
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hv0.le)) (Nat.cast_nonneg m)
    _ ≤ C * N * (A+W/(1+|τ|)) + C * N * v * W / ((m / x) * T) +
        (m : ℝ) / v * Real.log (3 * N) ^ 2 := by
      have hfirst := mul_le_mul_of_nonneg_right hcmain (show 0 ≤ (N : ℝ) * (A+W/(1+|τ|)) by positivity)
      have hlast := mul_le_mul_of_nonneg_right hctail
        (show 0 ≤ (N : ℝ) * v * W / ((m / x) * T) by positivity)
      ring_nf at hfirst hlast ⊢
      linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
theorem Qdj [Fact Qal] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b) → OneBounded f →
    ∀ (N m : ℕ) (L T V W M₀ τ : ℝ), 2 ≤ N → 0 < m → m ≤ N →
      1 ≤ L → T ^ 2 ≤ L → B ≤ T → Real.log N ≤ V → 0 ≤ W → 0 ≤ M₀ →
      (∀ t ∈ Set.Ioc (-T) T, t ∉ Set.Ioc (τ-1/2) (τ+1/2) →
        ‖LSeries (Qai f N) (1 + (t : ℂ) * I)‖ ≤ V * Real.exp (-M₀)) →
      (∀ t : ℝ, ‖LSeries (Qai f N) (1 + (t : ℂ) * I)‖ ≤ W) →
      ‖QaD f N L‖ ≤
        C * N * (V+W) * (min M₀ (Real.log (1+|τ|)) + 1) *
          Real.exp (-min M₀ (Real.log (1+|τ|))) +
        C * N * W * Real.log N / (((m : ℝ) / ((N : ℝ) + 1 / 2)) * T) +
        C * m * Real.log (3 * N) ^ 2 := by
  obtain ⟨C₁, B, hC₁, hB, hanalytic⟩ := Qdx
  obtain ⟨C₂, hC₂, htrivial⟩ := Qdy
  obtain ⟨G, hG, hgeometric⟩ := Qc0
  let D := C₁ + C₂
  let C := 1 + D * G + 2 * D + 2 / Real.log 2
  have hD : 0 < D := add_pos hC₁ hC₂
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, B, hC, hB, ?_⟩
  intro f hf1 hf hbound N m L T V W M₀ τ hN hm hmN hL hTL hBT hNV hW hM₀ hFA hFW
  let P := mrtPrimeBand L ((N : ℝ) / 2)
  let J := halaszBandIndex (Real.log (N : ℝ)) + 1
  let M := min M₀ (Real.log (1+|τ|))
  let A₀ := V * Real.exp (-M₀)
  let A := (V+W) * Real.exp (-M)
  let δ := (m : ℝ) / ((N : ℝ) + 1 / 2)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNlog : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlog0 : 0 < Real.log (N : ℝ) := htwo.trans_le hNlog
  have hV : 0 ≤ V := hlog0.le.trans hNV
  have hM : 0 ≤ M := le_min hM₀ (Real.log_nonneg (by linarith [abs_nonneg τ]))
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have heffective : A₀+W/(1+|τ|) ≤ A := by
    have h1 : Real.exp (-M₀) ≤ Real.exp (-M) :=
      Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))
    have h2 : 1/(1+|τ|) ≤ Real.exp (-M) := by
      have hh := Real.exp_le_exp.mpr (neg_le_neg (min_le_right M₀ (Real.log (1+|τ|))))
      rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 1+|τ|)] at hh
      simpa only [one_div,M] using hh
    dsimp [A₀,A]
    have hv := mul_le_mul_of_nonneg_left h1 hV
    have hw := mul_le_mul_of_nonneg_left h2 hW
    calc
      _ ≤ V*Real.exp (-M)+W*Real.exp (-M) :=
        add_le_add hv (by simpa only [mul_one_div] using hw)
      _ = _ := by ring
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < B) hBT
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC₁D : C₁ ≤ D := by dsimp [D]; linarith
  have hC₂D : C₂ ≤ D := by dsimp [D]; linarith
  have hPl (p : ℕ) (hp : p ∈ P) : p.Prime := QaM hp
  have hpbounds (p : ℕ) (hp : p ∈ P) : Real.log 2 ≤ Real.log ((N : ℝ) / p) ∧
      Real.log ((N : ℝ) / p) ≤ Real.log (N : ℝ) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPl p hp).pos
    have hb := Qbw (show 0 ≤ L by linarith) (by positivity) hp
    have hquot : (2 : ℝ) ≤ (N : ℝ) / p := (le_div_iff₀ hp0).mpr (by linarith)
    exact ⟨Real.log_le_log (by norm_num) hquot,
      Real.log_le_log (div_pos hN0 hp0) (div_le_self hN0.le (by exact_mod_cast (hPl p hp).one_le))⟩
  have hpart : QaD f N L =
      ∑ j ∈ range J, QaL f N (QaK P N j) := by
    exact Qd1 P (fun p hp => (hpbounds p hp).2) _
  have hpiece (j : ℕ) : ‖QaL f N (QaK P N j)‖ ≤
      D * N * min A (halaszBandScale j) +
      D * N * halaszBandScale j * W / (δ * T) +
      (m : ℝ) / halaszBandScale j * Real.log (3 * N) ^ 2 := by
    let v := halaszBandScale j
    have hv : Real.log 2 ≤ v := Qc1 j
    have hv0 : 0 < v := htwo.trans_le hv
    have hPb : ∀ p ∈ QaK P N j, p.Prime ∧
        v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v := by
      intro p hp
      exact ⟨hPl p (mem_filter.mp hp).1,
        Qd0 P (fun p hp => (hpbounds p hp).1) hp⟩
    have hPbig : ∀ p ∈ QaK P N j, p.Prime ∧ T ^ 2 ≤ (p : ℝ) ∧
        v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v := by
      intro p hp
      have hpp := (mem_filter.mp hp).1
      have hb := Qbw (show 0 ≤ L by linarith) (by positivity) hpp
      exact ⟨(hPb p hp).1, hTL.trans hb.1.le, (hPb p hp).2⟩
    have ht := htrivial f hbound N v (by omega) hv _ hPb
    have ha := hanalytic f hf1 hf hbound N m v T A₀ W τ hN hm hmN hv hBT hA₀ hW _ hPbig hFA hFW
    have htD : ‖QaL f N (QaK P N j)‖ ≤ D * N * v :=
      ht.trans (by gcongr)
    have haD : ‖QaL f N (QaK P N j)‖ ≤
        D * N * A + D * N * v * W / (δ * T) + (m : ℝ) / v * Real.log (3 * N) ^ 2 :=
      ha.trans (by gcongr)
    change ‖QaL f N (QaK P N j)‖ ≤
      D * N * min A v + D * N * v * W / (δ * T) + (m : ℝ) / v * Real.log (3 * N) ^ 2
    by_cases hvA : v ≤ A
    · rw [min_eq_right hvA]
      have herr : 0 ≤ D * N * v * W / (δ * T) + (m : ℝ) / v * Real.log (3 * N) ^ 2 := by positivity
      linarith
    · rw [min_eq_left (le_of_not_ge hvA)]
      exact haD
  have htop : halaszBandScale J ≤ 2 * Real.log (N : ℝ) := by
    have hb := (QbD hNlog).1
    have he : halaszBandScale J = 2 * halaszBandScale (halaszBandIndex (Real.log (N : ℝ))) := by
      dsimp [J, halaszBandScale]
      rw [pow_succ]
      ring
    rw [he]
    linarith
  have hmin := hgeometric J (V+W) M (add_nonneg hV hW) hM (htop.trans (by linarith))
  have hscales := (QbE J).trans htop
  have hinverses := QcW J
  have hsum : ‖QaD f N L‖ ≤
      (D * N) * (∑ j ∈ range J, min A (halaszBandScale j)) +
      (D * N * W / (δ * T)) * (∑ j ∈ range J, halaszBandScale j) +
      ((m : ℝ) * Real.log (3 * N) ^ 2) * (∑ j ∈ range J, (halaszBandScale j)⁻¹) := by
    rw [hpart]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun j _ => hpiece j)).trans_eq
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hc1 : D * G ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 2 / Real.log 2 by positivity]
  have hc2 : 2 * D ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ D * G by positivity, show 0 ≤ 2 / Real.log 2 by positivity]
  have hc3 : 2 / Real.log 2 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ D * G by positivity]
  calc
    _ ≤ _ := hsum
    _ ≤ (D * N) * (G * (V+W) * (M + 1) * Real.exp (-M)) +
        (D * N * W / (δ * T)) * (2 * Real.log (N : ℝ)) +
        ((m : ℝ) * Real.log (3 * N) ^ 2) * (2 / Real.log 2) := by
      gcongr
    _ = (D * G) * N * (V+W) * (M + 1) * Real.exp (-M) +
        (2 * D) * N * W * Real.log N / (δ * T) +
        (2 / Real.log 2) * m * Real.log (3 * N) ^ 2 := by ring
    _ ≤ _ := by gcongr
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
theorem Qdq [Fact Qal] : ∃ C X₀ : ℝ, 0 < C ∧
    ∀ (N : ℕ), X₀ ≤ N →
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b) → OneBounded f →
    ∀ (M τ : ℝ), 0 ≤ M →
      (∀ t ∈ Set.Ioc (-(Real.log (N : ℝ) ^ 8)) (Real.log (N : ℝ) ^ 8),
        t ∉ Set.Ioc (τ-1/2) (τ+1/2) → M ≤ squaredDistance f (Qaa t) N) →
      ‖∑ n ∈ Icc 1 N, f n‖ ≤ C * N *
        ((min M (Real.log (1+|τ|)) + 1) * Real.exp (-min M (Real.log (1+|τ|))) +
          Real.log (Real.log N) / Real.log N) := by
  obtain ⟨C₁, B, hC₁, hB, hdouble⟩ := Qdj
  obtain ⟨H₀, hH₀, hEuler⟩ := Qf0
  let H := max 1 H₀
  let D := 2 * C₁ * H + 8 * C₁ + (QaS + 12)
  let C := 1 + 2 * C₁ * H + D
  have hH : 1 ≤ H := le_max_left _ _
  have hH₀H : H₀ ≤ H := le_max_right _ _
  have hD : 0 ≤ D := by
    dsimp [D]
    have := QcP
    positivity
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Qdn B)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨C, max X₀ X₁, hC, ?_⟩
  intro N hXN f hf1 hf hbound M τ hM hdist
  obtain ⟨hNr, hll, hl4, hl16, hBT⟩ := hX₀ N ((le_max_left _ _).trans hXN)
  have hN : 3 ≤ N := by exact_mod_cast hNr
  have hN2 : 2 ≤ N := by omega
  have hℓ2 : 2 ≤ Real.log (N : ℝ) := hX₁ N ((le_max_right _ _).trans hXN)
  have hℓ : 1 ≤ Real.log (N : ℝ) := by linarith
  have hℓ0 : 0 < Real.log (N : ℝ) := by linarith
  have hl4N : Real.log (N : ℝ) ^ 4 ≤ N :=
    (pow_le_pow_right₀ hℓ (by norm_num : (4 : ℕ) ≤ 16)).trans (by linarith)
  let m := ⌈(N : ℝ) / Real.log (N : ℝ) ^ 4⌉₊
  obtain ⟨hm, hmN, _, hml, hmu⟩ := QeA hN2 hl4 hl4N
  have hglobal (t : ℝ) :
      ‖LSeries (Qai f N) (1 + (t : ℂ) * Complex.I)‖ ≤
        H * Real.log N := by
    rw [Qb9]
    have he := hEuler f hf1 hf hbound N hN2 t
    have hd := QbM f hbound N t
    have hx : Real.exp (-squaredDistance f (Qaa t) N) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    calc
      _ ≤ H₀ * Real.log N * Real.exp (-squaredDistance f (Qaa t) N) := he
      _ ≤ H₀ * Real.log N := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ H₀ * Real.log (N : ℝ))
      _ ≤ H * Real.log N := mul_le_mul_of_nonneg_right hH₀H hℓ0.le
  have hcentral (t : ℝ)
      (ht : t ∈ Set.Ioc (-(Real.log (N : ℝ) ^ 8)) (Real.log (N : ℝ) ^ 8))
      (hout : t ∉ Set.Ioc (τ-1/2) (τ+1/2)) :
      ‖LSeries (Qai f N) (1 + (t : ℂ) * Complex.I)‖ ≤
        (H * Real.log N) * Real.exp (-M) := by
    rw [Qb9]
    apply (hEuler f hf1 hf hbound N hN2 t).trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right hH₀H hℓ0.le
    · exact Real.exp_le_exp.mpr (neg_le_neg (hdist t ht hout))
    · positivity
    · positivity
  have hb := hdouble f hf1 hf hbound N m (Real.log N ^ 16) (Real.log N ^ 8)
    (H * Real.log N) (H * Real.log N) M τ hN2 hm hmN
    (one_le_pow₀ hℓ) (by rw [← pow_mul]) hBT
    (le_mul_of_one_le_left hℓ0.le hH) (by positivity) hM hcentral hglobal
  let M₁ := min M (Real.log (1+|τ|))
  have hM₁ : 0 ≤ M₁ := le_min hM (Real.log_nonneg (by linarith [abs_nonneg τ]))
  have herr := QdS hN hC₁.le (by linarith : 0 ≤ H) hℓ hm hml hmu
  have hreduce := Qdl f hbound hf N hll (one_le_pow₀ hℓ) hl16
  have hsmall : (2 * C₁ * H + 8 * C₁) * N ≤
      (2 * C₁ * H + 8 * C₁) * N * Real.log (Real.log N) :=
    le_mul_of_one_le_right (by positivity) hll
  have hmain : Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      2 * C₁ * N * (H * Real.log N) * (M₁ + 1) * Real.exp (-M₁) +
        D * N * Real.log (Real.log N) := by
    dsimp [D]
    linarith
  have hdiv := div_le_div_of_nonneg_right hmain hℓ0.le
  have heq : (2 * C₁ * N * (H * Real.log N) * (M₁ + 1) * Real.exp (-M₁) +
      D * N * Real.log (Real.log N)) / Real.log N =
      2 * C₁ * H * N * ((M₁ + 1) * Real.exp (-M₁)) +
        D * N * (Real.log (Real.log N) / Real.log N) := by
    field_simp
  rw [mul_div_cancel_left₀ _ hℓ0.ne', heq] at hdiv
  have hC₁H : 2 * C₁ * H ≤ C := by dsimp [C]; linarith
  have hDC : D ≤ C := by dsimp [C]; linarith [show 0 ≤ C₁ * H by positivity]
  calc
    _ ≤ 2 * C₁ * H * N * ((M₁ + 1) * Real.exp (-M₁)) +
        D * N * (Real.log (Real.log N) / Real.log N) := hdiv
    _ ≤ C * N * ((M₁ + 1) * Real.exp (-M₁)) +
        C * N * (Real.log (Real.log N) / Real.log N) := by gcongr
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
theorem Qdw [Fact Qal] : ∃ C X₀ : ℝ, 0 < C ∧
    ∀ (N : ℕ), X₀ ≤ N →
    ∀ (f : ℕ → ℂ), f 1 = 1 → Multiplicative f → OneBounded f →
    ∀ (M₀ τ : ℝ), 0 ≤ M₀ →
      (∀ t ∈ Set.Ioc (-(Real.log (N : ℝ) ^ 8)) (Real.log (N : ℝ) ^ 8),
        t ∉ Set.Ioc (τ-1/2) (τ+1/2) → M₀ ≤ squaredDistance f (Qaa t) N) →
      ‖∑ n ∈ Icc 1 N, f n‖ ≤ C * N *
        ((min M₀ (Real.log (1+|τ|)) + 1) * Real.exp (-min M₀ (Real.log (1+|τ|))) +
          Real.log (Real.log N) / Real.log N) := by
  obtain ⟨C₀, Y₀, hC₀, hmean⟩ := Qdq
  obtain ⟨K, hK, hcut⟩ := Qa5
  let D := C₀ * Real.exp K + 3 * C₀ + 1
  let C := QaG * D
  have hCorr : 0 < QaG := Real.exp_pos _
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := mul_pos hCorr hD
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Qdm Y₀)
  refine ⟨C, X₀, hC, ?_⟩
  intro N hXN f hf1 hf hb M₀ τ hM₀ hd
  obtain ⟨hW, hWY, hWN, htail, hlog, hll⟩ := hX₀ N hXN
  let W := ⌈Real.log (N : ℝ) ^ 4⌉₊
  let M := min M₀ (Real.log (1+|τ|))
  have hM : 0 ≤ M := le_min hM₀ (Real.log_nonneg (by linarith [abs_nonneg τ]))
  have hMM₀ : M ≤ M₀ := min_le_left _ _
  let M' := max 0 (M - K)
  let E := (M + 1) * Real.exp (-M)
  let R := Real.log (Real.log (N : ℝ)) / Real.log N
  let A := C₀ * (Real.exp K * E + 3 * R)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hNlog : 0 < Real.log (N : ℝ) := by linarith
  have hprefix (d : ℕ) (hdN : d ∈ Icc 1 N) (hdW : d ≤ W) :
      ‖∑ n ∈ Icc 1 (N / d), mrtCompletePart f n‖ ≤ A * ((N / d : ℕ) : ℝ) := by
    have hd0 : 0 < d := (mem_Icc.mp hdN).1
    have hWNnat : W ^ 2 ≤ N := by exact_mod_cast hWN
    obtain ⟨hWq, hqN, hNq⟩ := Qc9 hW hd0 hdW hWNnat
    have hq2 : 2 ≤ N / d := hW.trans hWq
    have hqY : Y₀ ≤ ((N / d : ℕ) : ℝ) :=
      hWY.trans (by exact_mod_cast hWq)
    have hlnq : 0 < Real.log ((N / d : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N / d by omega))
    have hlogqN : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < N / d by omega)) (by exact_mod_cast hqN)
    have hheight : Real.log ((N / d : ℕ) : ℝ) ^ 8 ≤ Real.log (N : ℝ) ^ 8 :=
      pow_le_pow_left₀ hlnq.le hlogqN 8
    have hdist (t : ℝ) (ht : t ∈ Set.Ioc
        (-(Real.log ((N / d : ℕ) : ℝ) ^ 8)) (Real.log ((N / d : ℕ) : ℝ) ^ 8))
        (hout : t ∉ Set.Ioc (τ-1/2) (τ+1/2)) :
        M' ≤ squaredDistance (mrtCompletePart f) (Qaa t) (N / d) := by
      rw [Qc6]
      apply max_le
      · exact QbM f hb _ t
      · have hl := hcut f hb (N / d) N hq2 hqN hNq t
        have hu := hd t ⟨by linarith [ht.1], ht.2.trans hheight⟩ hout
        linarith
    have hm := hmean (N / d) hqY (mrtCompletePart f) (Qa0 _)
      (fun a b ha hb => Qfe f ha hb) (Qck f hb)
      M' τ (le_max_left _ _) hdist
    have hMlog : M' ≤ Real.log (1+|τ|) := by
      have hm : M ≤ Real.log (1+|τ|) := min_le_right _ _
      exact max_le (Real.log_nonneg (by linarith [abs_nonneg τ])) (by linarith)
    rw [min_eq_left hMlog] at hm
    have hdec := Qdb hM hK
    have herr := QbT hq2 hqN hNq (by linarith)
    calc
      _ ≤ C₀ * ((N / d : ℕ) : ℝ) *
          ((M' + 1) * Real.exp (-M') +
            Real.log (Real.log ((N / d : ℕ) : ℝ)) / Real.log ((N / d : ℕ) : ℝ)) := hm
      _ ≤ C₀ * ((N / d : ℕ) : ℝ) * (Real.exp K * E + 3 * R) := by gcongr
      _ = _ := by ring
  have hc := Qc7 f hf hb hf1 N W (by omega) A hA hprefix
  have hRtail : (W : ℝ) ^ (-(1 / 4 : ℝ)) ≤ R := by
    apply htail.trans
    exact div_le_div_of_nonneg_right hll hNlog.le
  have hsmall : A + (W : ℝ) ^ (-(1 / 4 : ℝ)) ≤ D * (E + R) := by
    dsimp [A, D]
    have hCE : 0 ≤ C₀ * Real.exp K * R := by positivity
    have h3E : 0 ≤ 3 * C₀ * E := by positivity
    nlinarith
  calc
    _ ≤ QaG * N * (A + (W : ℝ) ^ (-(1 / 4 : ℝ))) := hc
    _ ≤ QaG * N * (D * (E + R)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by dsimp [C, E, R]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical ComplexConjugate
theorem QdE [Fact Qal] : ∃ C X₀ : ℝ, 0 < C ∧
    ∀ N : ℕ, X₀ ≤ N →
    ∀ F : ℕ → ℂ, F 1 = 1 → Multiplicative F → OneBounded F →
    ∀ Q P : Finset ℕ, (∀ p ∈ Q, p.Prime) → (∀ p ∈ P, p.Prime) →
    ∀ t τ M : ℝ, 0 ≤ M →
      (∀ v : ℝ, |v-t| ≤ Real.log (N:ℝ)^8 →
        1/2 ≤ |v-τ| → 2*M ≤ squaredDistance F (Qaa v) N) →
      ‖∑ n ∈ Icc 1 N, (Qak F Q n * conj (Qaa t n)) /
        ((Qap P n : ℂ)+1)‖ ≤
      C*N*((min M (Real.log (1+|τ-t|))+1)*Real.exp (-min M (Real.log (1+|τ-t|)))+
          Real.log (Real.log N)/Real.log N) := by
  obtain ⟨C, X₀, hC, hmean⟩ := Qdw
  refine ⟨C, X₀, hC, ?_⟩
  intro N hN F hF1 hFm hFb Q P hQ hP t τ M hM hd
  apply QfX (Icc 1 N) P
    (fun n => Qak F Q n * conj (Qaa t n))
  intro u hu hu1
  let G := Qam (Qak F Q) P u
  have hG1 : G 1 = 1 := QfQ F hF1 Q P hQ hP u
  have hGm : Multiplicative G :=
    (Qfr F hFm Q hQ).Qam P hP u
  have hGb : OneBounded G :=
    (Qft F hFb Q).Qam P hu hu1
  have hh := hmean N hN (QaF G t)
    (QeM G hG1 t) (QeL G hGm t)
    (QeN G hGb t) M (τ-t) hM (by
      intro v hv hvout
      rw [QeK]
      have hv' : |(t+v)-t| ≤ Real.log (N:ℝ)^8 := by
        simpa only [add_sub_cancel_left] using abs_le.mpr ⟨hv.1.le,hv.2⟩
      have haway : 1/2 ≤ |(t+v)-τ| := by
        by_contra! hh
        have he : |v-(τ-t)| = |(t+v)-τ| := by congr 1; ring
        rw [← he] at hh
        have hb := abs_lt.mp hh
        exact hvout ⟨by linarith [hb.1],by linarith [hb.2]⟩
      have hl := hd (t+v) hv' haway
      have hm := QfP F (Qaa (t+v)) Q P hu hu1 N
        (fun p hp => hFb p ((mem_filter.mp hp).2.pos))
        (fun p _ => by rw [QaR])
      change squaredDistance F (Qaa (t+v)) N ≤
        2*squaredDistance G (Qaa (t+v)) N at hm
      linarith)
  convert! hh using 1
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [QaF, G, Qam]
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QfB {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    QaN J P F n =
      ∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card *
        Qak F (I.biUnion P) n := by
  have he := congrArg (fun r : ℝ => (r : ℂ))
    (QfC J P n)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one] at he
  calc
    _ = F n * (∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card *
        (mrtPrimeMask (I.biUnion P) n : ℂ)) := by
      rw [he]
      by_cases h : mrtTypical J P n <;>
        simp [QaN, h]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro I _
      unfold Qak
      ring
lemma Qf3 {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (Q : Finset ℕ) (F : ℕ → ℂ)
    (N : ℕ) (a t : ℝ) :
    Qas Q (QaN J P F) N a t =
      ∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card *
        Qas Q (Qak F (I.biUnion P)) N a t := by
  unfold Qas
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  by_cases hc : (N : ℝ) < a * n ∧ a * n ≤ 2 * N
  · simp only [if_pos hc]
    unfold Qbf
    rw [QfB]
    simp only [sum_mul, sum_div]
    apply sum_congr rfl
    intro I _
    ring
  · simp only [if_neg hc, mul_zero, sum_const_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical ComplexConjugate
theorem Qdp [Fact Qal] :
    ∃ C K X₀ : ℝ, 0 < C ∧ 0 ≤ K ∧
    ∀ (N : ℕ) (a : ℝ), 1 ≤ a → X₀ ≤ (⌊(N : ℝ) / a⌋₊ : ℝ) →
    ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
    ∀ (Q P : Finset ℕ), (∀ p ∈ Q, p.Prime) → (∀ p ∈ P, p.Prime) →
    ∀ (t τ M : ℝ), 0 ≤ M →
      (∀ v : ℝ, |v-t| ≤ Real.log (⌊(2 * N : ℝ) / a⌋₊ : ℝ) ^ 8 →
        1/2 ≤ |v-τ| → 2 * M + K ≤ squaredDistance F (Qaa v) ⌊(2 * N : ℝ) / a⌋₊) →
      ‖Qas P (Qak F Q) N a t‖ ≤ C *
        ((min M (Real.log (1+|τ-t|)) + 1) * Real.exp (-min M (Real.log (1+|τ-t|))) +
          Real.log (Real.log (⌊(2 * N : ℝ) / a⌋₊ : ℝ)) /
            Real.log (⌊(2 * N : ℝ) / a⌋₊ : ℝ)) := by
  obtain ⟨C, X₁, hC, hmean⟩ := QdE
  obtain ⟨K, hK, hcut⟩ := Qa5
  refine ⟨15 * C, K, max X₁ (Real.exp 2), by positivity, hK, ?_⟩
  intro N a ha hX F hF1 hFm hFb Q P hQ hP t τ M hM hd
  let m := ⌊(N : ℝ) / a⌋₊
  let n := ⌊(2 * N : ℝ) / a⌋₊
  have hmX : X₁ ≤ (m : ℝ) := (le_max_left _ _).trans hX
  have hme : Real.exp 2 ≤ (m : ℝ) := (le_max_right _ _).trans hX
  have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hm2 : 2 ≤ m := by exact_mod_cast (he2.trans hme)
  have ha0 : 0 < a := by linarith
  have hx : 2 ≤ (N : ℝ) / a :=
    (he2.trans hme).trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg N) ha0.le))
  obtain ⟨hm0, hmn, hn3⟩ := Qcr N ha0 hx
  change 0 < m at hm0
  change m ≤ n at hmn
  change n ≤ 3 * m at hn3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hm0.trans_le hmn
  have hln : 2 ≤ Real.log (n : ℝ) := by
    apply (Real.le_log_iff_exp_le hn0).mpr
    exact hme.trans (by exact_mod_cast hmn)
  have hlln : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
  let D := (min M (Real.log (1+|τ-t|)) + 1) * Real.exp (-min M (Real.log (1+|τ-t|)))
  let E := Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
  have hmin : 0 ≤ min M (Real.log (1+|τ-t|)) :=
    le_min hM (Real.log_nonneg (by linarith [abs_nonneg (τ-t)]))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := div_nonneg hlln (by linarith)
  have hbound := QfF P (Qak F Q) N ha hx t
    (A := 3 * C * (D + E)) (by positivity) ?_
  · change ‖Qas P (Qak F Q) N a t‖ ≤
      (15 * C) * (D + E)
    exact hbound.trans_eq (by ring)
  · intro k hk
    change k ∈ Icc m n at hk
    obtain ⟨hmk, hkn⟩ := mem_Icc.mp hk
    have hk2 : 2 ≤ k := hm2.trans hmk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkn3 : n ≤ k ^ 3 := by
      have hkSq : 3 ≤ k ^ 2 := by nlinarith
      calc
        n ≤ 3 * m := hn3
        _ ≤ 3 * k := Nat.mul_le_mul_left 3 hmk
        _ ≤ k * k ^ 2 := by nlinarith
        _ = k ^ 3 := by ring
    have hlog : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hk0 (by exact_mod_cast hkn)
    have hlog0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hdk : ∀ v : ℝ, |v-t| ≤ Real.log (k:ℝ)^8 →
        1/2 ≤ |v-τ| → 2*M ≤ squaredDistance F (Qaa v) k := by
      intro v hv haway
      have hdist := hcut F hFb k n hk2 hkn hkn3 v
      have hlow := hd v (hv.trans (pow_le_pow_left₀ hlog0 hlog 8)) haway
      change 2*M+K ≤ squaredDistance F (Qaa v) n at hlow
      linarith
    have hpref := hmean k (hmX.trans (by exact_mod_cast hmk)) F hF1 hFm hFb Q P hQ hP
      t τ M hM hdk
    have herror := QbT hk2 hkn hkn3 hlln
    change Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) ≤ 3 * E at herror
    calc
      _ ≤ C * k * (D + Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) := hpref
      _ ≤ C * k * (D + 3 * E) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl herror) (by positivity)
      _ ≤ C * k * (3 * (D + E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ = (3 * C * (D + E)) * k := by ring
theorem QbO [Fact Qal] :
    ∃ C K X₀ : ℝ, 0 < C ∧ 0 ≤ K ∧
    ∀ (N : ℕ) (a : ℝ), 1 ≤ a → X₀ ≤ (⌊(N : ℝ) / a⌋₊ : ℝ) →
    ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
    ∀ (ι : Type*) (J : Finset ι) (P : ι → Finset ℕ) (Q : Finset ℕ),
      (∀ j ∈ J, ∀ p ∈ P j, p.Prime) → (∀ p ∈ Q, p.Prime) →
    ∀ (t τ M : ℝ), 0 ≤ M →
      (∀ v : ℝ, |v-t| ≤ Real.log (⌊(2 * N : ℝ) / a⌋₊ : ℝ) ^ 8 →
        1/2 ≤ |v-τ| → 2 * M + K ≤ squaredDistance F (Qaa v) ⌊(2 * N : ℝ) / a⌋₊) →
      ‖Qas Q (QaN J P F) N a t‖ ≤
        (2 : ℝ) ^ J.card * C * ((min M (Real.log (1+|τ-t|)) + 1) * Real.exp (-min M (Real.log (1+|τ-t|))) +
          Real.log (Real.log (⌊(2 * N : ℝ) / a⌋₊ : ℝ)) /
            Real.log (⌊(2 * N : ℝ) / a⌋₊ : ℝ)) := by
  obtain ⟨C, K, X₀, hC, hK, hb⟩ := Qdp
  refine ⟨C, K, X₀, hC, hK, ?_⟩
  intro N a ha hN F hF1 hFm hFb ι J P Q hP hQ t τ M hM hd
  rw [Qf3]
  calc
    _ ≤ ∑ I ∈ J.powerset,
        ‖(-1 : ℂ) ^ I.card *
          Qas Q (Qak F (I.biUnion P)) N a t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ I ∈ J.powerset, C * ((min M (Real.log (1+|τ-t|)) + 1) * Real.exp (-min M (Real.log (1+|τ-t|))) +
        Real.log (Real.log (⌊(2 * N : ℝ) / a⌋₊ : ℝ)) /
          Real.log (⌊(2 * N : ℝ) / a⌋₊ : ℝ)) := by
      apply sum_le_sum
      intro I hI
      rw [norm_mul, norm_pow]
      simp only [norm_neg, norm_one, one_pow, one_mul]
      apply hb N a ha hN F hF1 hFm hFb (I.biUnion P) Q _ hQ t τ M hM hd
      intro p hp
      obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp
      exact hP j ((mem_powerset.mp hI) hj) p hpj
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem QcZ :
    ∀ᶠ L : ℝ in atTop, ∀ (Q : ℝ) (J : ℕ), 1 ≤ Real.log Q →
      Real.log (mrtBandUpper Q J) ≤ 2*Real.sqrt L →
      (2:ℝ)^J ≤ L^(1/1000:ℝ) := by
  filter_upwards [eventually_ge_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1000*Real.exp 1000))]
    with L hL hlogL
  intro Q J hQ hU
  have hL0 : 0 < L := by linarith
  have hsqrt : 2*Real.sqrt L ≤ L := by
    have hh : Real.sqrt L ≤ L/2 := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
    linarith
  have hlog2u : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hJ : (J:ℝ)*Real.log 2 ≤ Real.log L/1000 := by
    by_cases hj : (J:ℝ) ≤ Real.exp 1000
    · calc
        _ ≤ (J:ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2u
        _ ≤ Real.exp 1000 := hj
        _ ≤ _ := by linarith
    · have hjbig : Real.exp 1000 ≤ (J:ℝ) := le_of_not_ge hj
      have hj0 : (0:ℝ) < J := (Real.exp_pos _).trans_le hjbig
      have hj1 : (1:ℝ) ≤ J :=
        (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1000)).trans hjbig
      have hjlog : 1000 ≤ Real.log (J:ℝ) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1000) hjbig
      have hjpow : (J:ℝ)^J ≤ Real.log (mrtBandUpper Q J) := by
        rw [mrtBandUpper,Real.log_exp]
        calc
          _ ≤ (J:ℝ)^(4*J+2) := pow_le_pow_right₀ hj1 (by omega)
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hQ)
      have hJlog : (J:ℝ)*Real.log (J:ℝ) ≤ Real.log L := by
        have hh := Real.log_le_log (pow_pos hj0 J)
          (hjpow.trans (hU.trans hsqrt))
        simpa only [Real.log_pow] using hh
      have hh := mul_le_mul_of_nonneg_left hjlog (Nat.cast_nonneg J : (0:ℝ) ≤ J)
      nlinarith
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.rpow_def_of_pos hL0]
  apply Real.exp_le_exp.mpr
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem QbN (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ B u : ℝ, 0 ≤ B → B ≤ L^(1/1000:ℝ) →
      L^(1/16:ℝ)/2 ≤ |u| →
      C*B*((min ((3/100:ℝ)*Real.log L) (Real.log (1+|u|))+1)*
        Real.exp (-min ((3/100:ℝ)*Real.log L) (Real.log (1+|u|)))+Real.log L/L) ≤
      L^(-1/40:ℝ) := by
  have hK : 0 < C+1 := by linarith
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/250 by norm_num)).bound
    (show (0:ℝ)<1/(4*(C+1)) by positivity)
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<1/250 by norm_num)).eventually
    (eventually_ge_atTop (4*(C+1)))
  filter_upwards [hb,hp,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))]
    with L hb hp hL hlog
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 ≤ Real.log L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg hlog0,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hb
  have hlogbound : (C+1)*Real.log L ≤ (1/4:ℝ)*L^(1/250:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hb hK.le
    field_simp at hh
    nlinarith
  have hconst : C+1 ≤ (1/4:ℝ)*L^(1/250:ℝ) := by linarith
  have hcommon : C*((3/100:ℝ)*Real.log L+1) ≤ (1/2:ℝ)*L^(1/250:ℝ) := by
    have hh : C*((3/100:ℝ)*Real.log L+1) ≤ (C+1)*(Real.log L+1) := by nlinarith
    nlinarith
  have hlogC : C*Real.log L ≤ (1/2:ℝ)*L^(1/250:ℝ) := by nlinarith
  intro B u hB hBL hu
  have hbase : 0 < L^(1/16:ℝ)/2 := by positivity
  have hlogu := Real.log_le_log hbase (hu.trans (by linarith : |u| ≤ 1+|u|))
  rw [Real.log_div (by positivity : L^(1/16:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_rpow hL0] at hlogu
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hmin : min ((3/100:ℝ)*Real.log L) (Real.log (1+|u|)) =
      (3/100:ℝ)*Real.log L := min_eq_left (by linarith)
  rw [hmin]
  have he : Real.exp (-((3/100:ℝ)*Real.log L)) = L^(-3/100:ℝ) := by
    rw [Real.rpow_def_of_pos hL0]
    congr 1
    ring
  rw [he]
  have hprod : L^(1/1000:ℝ)*L^(-3/100:ℝ) = L^(-29/1000:ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hquot : L^(1/1000:ℝ)/L = L^(-999/1000:ℝ) := by
    rw [div_eq_mul_inv,← Real.rpow_neg_one,← Real.rpow_add hL0]
    norm_num
  calc
    _ ≤ C*L^(1/1000:ℝ)*(((3/100:ℝ)*Real.log L+1)*L^(-3/100:ℝ)+Real.log L/L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBL hC) (by positivity)
    _ = C*((3/100:ℝ)*Real.log L+1)*(L^(1/1000:ℝ)*L^(-3/100:ℝ))+
        (C*Real.log L)*(L^(1/1000:ℝ)/L) := by ring
    _ = C*((3/100:ℝ)*Real.log L+1)*L^(-29/1000:ℝ)+
        (C*Real.log L)*L^(-999/1000:ℝ) := by rw [hprod,hquot]
    _ ≤ ((1/2:ℝ)*L^(1/250:ℝ))*L^(-29/1000:ℝ)+
        ((1/2:ℝ)*L^(1/250:ℝ))*L^(-999/1000:ℝ) := by gcongr
    _ = (1/2:ℝ)*L^(-1/40:ℝ)+(1/2:ℝ)*L^(-199/200:ℝ) := by
      simp only [mul_assoc,← Real.rpow_add hL0]
      norm_num
    _ ≤ L^(-1/40:ℝ) := by
      have hh := Real.rpow_le_rpow_of_exponent_le hL (show (-199/200:ℝ) ≤ -1/40 by norm_num)
      linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
def QaH : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ u : ℝ, (Real.log X)^20 ≤ |u| → |u| ≤ 2*X →
    (1/10:ℝ)*Real.log (Real.log X) ≤
      ∑ p ∈ primesUpTo X, (1-|Real.cos (u*Real.log (p:ℝ)/2)|)/(p:ℝ)
theorem QaH.distance_off_unit [Fact Qao] (hhigh : QaH) :
    ∀ᶠ X : ℕ in atTop, ∀ (F : ℕ → ℂ), OneBounded F →
      ∀ v τ : ℝ, |v| ≤ X → |τ| ≤ X → 1/2 ≤ |v-τ| →
      squaredDistance F (Qaa τ) X ≤
        squaredDistance F (Qaa v) X →
      (31/500:ℝ)*Real.log (Real.log X) ≤
        squaredDistance F (Qaa v) X := by
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hhigh,QdQ,
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with X hhigh hmoderate hlogX
  intro F hF v τ hv hτ hsep hmin
  by_cases hu : |v-τ| ≤ (Real.log X)^20
  · have hh := hmoderate F hF ∅ v τ hsep hu hmin
    have he : Qak F ∅ = F := by
      funext n
      simp [Qak,mrtPrimeMask,mrtPrimeAvoids]
    simpa only [he] using hh
  · have hupper : |v-τ| ≤ 2*X := by
      have hh := abs_sub v τ
      linarith
    have hh := hhigh (v-τ) (le_of_not_ge hu) hupper
    have hd := QbL F hF X v τ hmin
    have hll : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hlogX
    linarith
theorem QaH.distance_cutoff [Fact Qao] (hhigh : QaH) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, n ≤ X → X ≤ n^3 →
      ∀ (F : ℕ → ℂ), OneBounded F → ∀ v τ : ℝ,
      |v| ≤ X → |τ| ≤ X → 1/2 ≤ |v-τ| →
      squaredDistance F (Qaa τ) X ≤
        squaredDistance F (Qaa v) X →
      2*((3/100:ℝ)*Real.log (Real.log n))+K ≤
        squaredDistance F (Qaa v) n := by
  obtain ⟨K₀,hK₀,hcut⟩ := Qa5
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hhigh.distance_off_unit
  have hll := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (500*(K+K₀)))
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 2,hll]
    with n hn hn2 hlln
  intro X hnX hX F hF v τ hv hτ hsep hmin
  have hrep := hn₀ X (hn.trans hnX) F hF v τ hv hτ hsep hmin
  have hlogn : 0 < Real.log (n:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1< n by omega))
  have hlog : Real.log (n:ℝ) ≤ Real.log (X:ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0< n by omega)) (by exact_mod_cast hnX)
  have hllmono := Real.log_le_log hlogn hlog
  have hc := hcut F hF n X hn2 hnX hX v
  dsimp only [Function.comp_def] at hlln
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
theorem QbH :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, n ≤ X → X ≤ n^3 →
      ∀ (Q : ℝ) (J : ℕ), 1 ≤ Real.log Q →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log X)) →
      (2:ℝ)^(Icc 1 J).card ≤ (Real.log n)^(1/1000:ℝ) := by
  have hlog : Tendsto (fun n:ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually QcZ,eventually_ge_atTop 2]
    with n hcost hn
  intro X hnX hX Q J hQ hband
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0< n by omega)
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0< X by omega)
  have hln : 0 ≤ Real.log (n:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1≤ n by omega))
  have hlogX : Real.log (X:ℝ) ≤ 3*Real.log (n:ℝ) := by
    have hh := Real.log_le_log hX0 (show (X:ℝ) ≤ (n:ℝ)^3 by exact_mod_cast hX)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  have hsqrt : Real.sqrt (Real.log (X:ℝ)) ≤ 2*Real.sqrt (Real.log (n:ℝ)) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hln]
  have hupper : Real.log (mrtBandUpper Q J) ≤ 2*Real.sqrt (Real.log (n:ℝ)) := by
    have hpos : 0 < mrtBandUpper Q J := by unfold mrtBandUpper; positivity
    have hh := Real.log_le_log hpos hband
    rw [Real.log_exp] at hh
    exact hh.trans hsqrt
  have hh := hcost Q J hQ hupper
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
theorem QaH.actual_cofactor [Fact Qao] [Fact Qal] (hhigh : QaH) :
    ∃ X₀ : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ (N : ℕ) (a : ℝ), 1 ≤ a → X₀ ≤ (⌊(N:ℝ)/a⌋₊:ℝ) →
      n = ⌊(2*N:ℝ)/a⌋₊ → ∀ X : ℕ, n ≤ X → X ≤ n^3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (P Q : ℝ) (J : ℕ), 1 ≤ Real.log Q →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) → ∀ t τ : ℝ,
      |τ| ≤ X →
      (∀ v : ℝ, |v| ≤ X → squaredDistance F (Qaa τ) X ≤
        squaredDistance F (Qaa v) X) →
      |t|+(Real.log n)^8 ≤ X → (Real.log n)^(1/16:ℝ)/2 ≤ |t-τ| →
      ‖Qas A (QaN (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N a t‖ ≤
        (Real.log n)^(-1/40:ℝ) := by
  obtain ⟨C,K,X₀,hC,hK,hcofactor⟩ := QbO
  refine ⟨X₀,?_⟩
  have hlog : Tendsto (fun n:ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hhigh.distance_cutoff K,QbH,
    hlog.eventually (QbN C hC.le),
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with n hcut hcount hdec hln
  intro N a ha hbase hn X hnX hX F hF1 hFm hFb P Q J hQ hband A hA t τ hτ hmin ht haway
  have hM : 0 ≤ (3/100:ℝ)*Real.log (Real.log n) :=
    mul_nonneg (by norm_num) (Real.log_nonneg hln)
  have hd : ∀ v:ℝ, |v-t| ≤ (Real.log n)^8 → 1/2 ≤ |v-τ| →
      2*((3/100:ℝ)*Real.log (Real.log n))+K ≤
        squaredDistance F (Qaa v) n := by
    intro v hv hunit
    have hvX : |v| ≤ X := by
      have hh := abs_add_le (v-t) t
      rw [sub_add_cancel] at hh
      linarith
    exact hcut X hnX hX F hFb v τ hvX hτ hunit (hmin v hvX)
  have hb := hcofactor N a ha hbase F hF1 hFm hFb ℕ (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) A
    (fun _ _ _ hp => QaM hp) hA t τ
    ((3/100:ℝ)*Real.log (Real.log n)) hM (by simpa only [← hn] using hd)
  have hsave := hdec ((2:ℝ)^(Icc 1 J).card) (τ-t) (by positivity)
    (hcount X hnX hX Q J hQ hband) (by simpa only [abs_sub_comm] using haway)
  apply hb.trans
  simpa only [← hn,mul_comm C] using hsave
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem QbI (X₀ : ℝ) (n₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℝ, 1 ≤ a →
      a ≤ Real.exp (Real.log N/Real.log (Real.log N)) →
      let m := ⌊(N:ℝ)/a⌋₊
      let n := ⌊(2*N:ℝ)/a⌋₊
      X₀ ≤ (m:ℝ) ∧ n₀ ≤ n ∧ n ≤ 2*N ∧ 2*N ≤ n^3 ∧
      Real.log N/2 ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) ≤ 2*Real.log N ∧
      Real.log (n:ℝ)^8 ≤ N := by
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb := (isLittleO_pow_exp_pos_mul_atTop 8 (b := 1) (by norm_num)).bound
    (show (0:ℝ)<1/256 by norm_num)
  filter_upwards [hlog.eventually hb,
    hlog.eventually (eventually_ge_atTop (10+2*|X₀|+2*(n₀:ℝ))),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (1000:ℝ)),
    eventually_ge_atTop 2] with N hb hL hLL hN
  intro a ha haU
  let L := Real.log (N:ℝ)
  let m := ⌊(N:ℝ)/a⌋₊
  let n := ⌊(2*N:ℝ)/a⌋₊
  have hL0 : 0 < L := by dsimp [L]; nlinarith [abs_nonneg X₀,Nat.cast_nonneg (α:=ℝ) n₀]
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0< N by omega)
  have ha0 : 0 < a := by linarith
  have hlen := Qdt hL0.le hLL ha0 haU
    (show Real.exp L ≤ N by rw [Real.exp_log hN0])
  have hbig : X₀+1 ≤ Real.exp ((999/1000:ℝ)*L) ∧
      (n₀:ℝ) ≤ Real.exp ((999/1000:ℝ)*L) ∧ 2 ≤ Real.exp ((999/1000:ℝ)*L) := by
    have he := Real.add_one_le_exp ((999/1000:ℝ)*L)
    have hx := le_abs_self X₀
    dsimp [L] at he
    constructor
    · nlinarith [abs_nonneg X₀,Nat.cast_nonneg (α:=ℝ) n₀]
    · constructor <;> nlinarith [abs_nonneg X₀,Nat.cast_nonneg (α:=ℝ) n₀]
  have hx : 2 ≤ (N:ℝ)/a := hbig.2.2.trans hlen
  have hmX : X₀ ≤ (m:ℝ) := by
    have hf := Nat.lt_floor_add_one ((N:ℝ)/a)
    change (N:ℝ)/a < (m:ℝ)+1 at hf
    linarith [hbig.1.trans hlen]
  have hnlow : (N:ℝ)/a ≤ (n:ℝ) := by
    have hf := Nat.lt_floor_add_one ((2*N:ℝ)/a)
    change (2*N:ℝ)/a < (n:ℝ)+1 at hf
    have he : (2*N:ℝ)/a=2*((N:ℝ)/a) := by ring
    rw [he] at hf
    linarith [abs_nonneg X₀,Nat.cast_nonneg (α:=ℝ) n₀]
  have hnscale := hlen.trans hnlow
  have hnlarge : n₀ ≤ n := by exact_mod_cast hbig.2.1.trans hnscale
  have hnupper : n ≤ 2*N := by
    apply Nat.floor_le_of_le
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      div_le_self (show (0:ℝ) ≤ 2*N by positivity) ha
  have hn0 : 0 < (n:ℝ) := (Real.exp_pos _).trans_le hnscale
  have hloglow : (999/1000:ℝ)*L ≤ Real.log (n:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hnscale
  have hlogupper : Real.log (n:ℝ) ≤ 2*L := by
    have hh := Real.log_le_log hn0
      (show (n:ℝ) ≤ 2*(N:ℝ) by exact_mod_cast hnupper)
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hN0.ne'] at hh
    have htwo := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    dsimp [L]
    linarith [abs_nonneg X₀,Nat.cast_nonneg (α:=ℝ) n₀]
  have hncube : 2*N ≤ n^3 := by
    have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hpow := pow_le_pow_left₀ (Real.exp_pos ((999/1000:ℝ)*L)).le hnscale 3
    have hNexp : (N:ℝ)^2=Real.exp (2*L) := by
      rw [show 2*L=L+L by ring,Real.exp_add,Real.exp_log hN0]
      ring
    have hexp : Real.exp (2*L) ≤ (Real.exp ((999/1000:ℝ)*L))^3 := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      norm_num
      nlinarith
    have hh : 2*(N:ℝ) ≤ (n:ℝ)^3 := by nlinarith
    exact_mod_cast hh
  have hwidth : Real.log (n:ℝ)^8 ≤ N := by
    have hnlog0 : 0 ≤ Real.log (n:ℝ) := by nlinarith
    have hp := pow_le_pow_left₀ hnlog0 hlogupper 8
    change ‖L^8‖ ≤ (1/256:ℝ)*‖Real.exp (1*L)‖ at hb
    rw [one_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ L^8),
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos L),Real.exp_log hN0] at hb
    norm_num [mul_pow] at hp
    nlinarith
  exact ⟨hmX,hnlarge,hnupper,hncube,by nlinarith,hlogupper,hwidth⟩
lemma QbJ {L l : ℝ} (hL : 0 < L)
    (hlow : L/2 ≤ l) (hupp : l ≤ 2*L) :
    l^(1/16:ℝ)/2 ≤ L^(1/16:ℝ) ∧ l^(-1/40:ℝ) ≤ 2*L^(-1/40:ℝ) := by
  have hl : 0 < l := by linarith
  have hp1 : (2:ℝ)^(1/16:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ)≤2 by norm_num) (show (1/16:ℝ)≤1 by norm_num)
  have hp2 : (2:ℝ)^(1/40:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ)≤2 by norm_num) (show (1/40:ℝ)≤1 by norm_num)
  constructor
  · have hh := Real.rpow_le_rpow hl.le hupp (show (0:ℝ)≤1/16 by norm_num)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hL.le] at hh
    nlinarith [mul_le_mul_of_nonneg_right hp1 (Real.rpow_nonneg hL.le (1/16))]
  · have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0< L/2) hlow
      (show (-1/40:ℝ)≤0 by norm_num)
    have he : (2:ℝ)^(-1/40:ℝ)=((2:ℝ)^(1/40:ℝ))⁻¹ := by
      rw [show (-1/40:ℝ)=-(1/40:ℝ) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    rw [Real.div_rpow hL.le (by norm_num : (0:ℝ)≤2),he,div_inv_eq_mul] at hh
    exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hp2 (Real.rpow_nonneg hL.le (-1/40))])
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
theorem QaH.extra_cofactor [Fact Qao] [Fact Qal] (hhigh : QaH) :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (P Q : ℝ) (J : ℕ), 1 ≤ Real.log Q →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log N)) →
      ∀ (A : Finset ℕ), (∀ p ∈ A, p.Prime) →
      ∀ a : ℝ, 1 ≤ a → a ≤ Real.exp (Real.log N/Real.log (Real.log N)) →
      ∀ t τ : ℝ, |t| ≤ N → |τ| ≤ 2*N →
      (∀ v : ℝ, |v| ≤ 2*N → squaredDistance F (Qaa τ) (2*N) ≤
        squaredDistance F (Qaa v) (2*N)) →
      (Real.log N)^(1/16:ℝ) ≤ |t-τ| →
      ‖Qas A (QaN (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N a t‖ ≤
        2*(Real.log N)^(-1/40:ℝ) := by
  obtain ⟨X₀,hcofactor⟩ := hhigh.actual_cofactor
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hcofactor
  filter_upwards [QbI X₀ n₀,eventually_ge_atTop 2]
    with N hscale hN
  intro F hF1 hFm hFb P Q J hQ hband A hA a ha haU t τ ht hτ hmin haway
  let n := ⌊(2*N:ℝ)/a⌋₊
  obtain ⟨hbase,hnlarge,hnupper,hncube,hloglow,hlogupper,hwidth⟩ := hscale a ha haU
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0< N by omega)
  have hLN : 0 < Real.log (N:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1< N by omega))
  have hdec := QbJ hLN hloglow hlogupper
  have hband' : mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log (2*N:ℕ))) := by
    apply hband.trans
    apply Real.exp_le_exp.mpr
    apply Real.sqrt_le_sqrt
    apply Real.log_le_log hN0
    exact_mod_cast (show N≤2*N by omega)
  have ht' : |t|+Real.log (n:ℝ)^8 ≤ (2*N:ℕ) := by
    push_cast
    linarith
  have hτ' : |τ| ≤ (2*N:ℕ) := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hτ
  have hmin' : ∀ v:ℝ, |v| ≤ (2*N:ℕ) →
      squaredDistance F (Qaa τ) (2*N) ≤
        squaredDistance F (Qaa v) (2*N) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hmin
  have hh := hn₀ n hnlarge N a ha hbase rfl (2*N) hnupper hncube
    F hF1 hFm hFb P Q J hQ hband' A hA t τ hτ' hmin' ht' (hdec.1.trans haway)
  exact hh.trans hdec.2
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
lemma QdC (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, n ≤ X → X ≤ n^3 →
      ∀ (F : ℕ → ℂ), OneBounded F → ∀ v : ℝ,
      (1/10:ℝ)*Real.log (Real.log X) ≤ squaredDistance F (Qaa v) X →
      2*((3/100:ℝ)*Real.log (Real.log n))+K ≤
        squaredDistance F (Qaa v) n := by
  obtain ⟨K₀,hK₀,hcut⟩ := Qa5
  have hll := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (25*(K+K₀)))
  filter_upwards [eventually_ge_atTop 2,hll] with n hn2 hlln
  intro X hnX hX F hF v hv
  have hlogn : 0 < Real.log (n:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1< n by omega))
  have hlog : Real.log (n:ℝ) ≤ Real.log (X:ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0< n by omega)) (by exact_mod_cast hnX)
  have hllmono := Real.log_le_log hlogn hlog
  have hc := hcut F hF n X hn2 hnX hX v
  dsimp only [Function.comp_def] at hlln
  linarith
theorem QdB [Fact Qal] :
    ∃ X₀ : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ (N : ℕ) (a : ℝ), 1 ≤ a → X₀ ≤ (⌊(N:ℝ)/a⌋₊:ℝ) →
      n = ⌊(2*N:ℝ)/a⌋₊ → ∀ X : ℕ, n ≤ X → X ≤ n^3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ v : ℝ, |v| ≤ X → (1/10:ℝ)*Real.log (Real.log X) ≤
        squaredDistance F (Qaa v) X) →
      ∀ (P Q : ℝ) (J : ℕ), 1 ≤ Real.log Q →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) → ∀ t : ℝ,
      |t|+(Real.log n)^8 ≤ X →
      ‖Qas A (QaN (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N a t‖ ≤
        (Real.log n)^(-1/40:ℝ) := by
  obtain ⟨C,K,X₀,hC,hK,hcofactor⟩ := QbO
  refine ⟨X₀,?_⟩
  have hlog : Tendsto (fun n:ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [QdC K,QbH,
    hlog.eventually (QbN C hC.le),
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with n hcut hcount hdec hln
  intro N a ha hbase hn X hnX hX F hF1 hFm hFb hmin P Q J hQ hband A hA t ht
  let R := (Real.log n)^(1/16:ℝ)
  have hR : 0 ≤ R := Real.rpow_nonneg (by linarith) _
  have hM : 0 ≤ (3/100:ℝ)*Real.log (Real.log n) :=
    mul_nonneg (by norm_num) (Real.log_nonneg hln)
  have hd : ∀ v:ℝ, |v-t| ≤ (Real.log n)^8 → 1/2 ≤ |v-(t+R)| →
      2*((3/100:ℝ)*Real.log (Real.log n))+K ≤
        squaredDistance F (Qaa v) n := by
    intro v hv _
    have hvX : |v| ≤ X := by
      have hh := abs_add_le (v-t) t
      rw [sub_add_cancel] at hh
      linarith
    exact hcut X hnX hX F hFb v (hmin v hvX)
  have hb := hcofactor N a ha hbase F hF1 hFm hFb ℕ (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) A
    (fun _ _ _ hp => QaM hp) hA t (t+R)
    ((3/100:ℝ)*Real.log (Real.log n)) hM (by simpa only [← hn] using hd)
  have haway : (Real.log n)^(1/16:ℝ)/2 ≤ |(t+R)-t| := by
    rw [add_sub_cancel_left,abs_of_nonneg hR]
    change R/2 ≤ R
    linarith
  have hsave := hdec ((2:ℝ)^(Icc 1 J).card) ((t+R)-t) (by positivity)
    (hcount X hnX hX Q J hQ hband) haway
  apply hb.trans
  simpa only [← hn,mul_comm C] using hsave
theorem QdD [Fact Qal] :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ v : ℝ, |v| ≤ 2*N → (1/10:ℝ)*Real.log (Real.log (2*N:ℕ)) ≤
        squaredDistance F (Qaa v) (2*N)) →
      ∀ (P Q : ℝ) (J : ℕ), 1 ≤ Real.log Q →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log N)) →
      ∀ (A : Finset ℕ), (∀ p ∈ A, p.Prime) →
      ∀ a : ℝ, 1 ≤ a → a ≤ Real.exp (Real.log N/Real.log (Real.log N)) →
      ∀ t : ℝ, |t| ≤ N →
      ‖Qas A (QaN (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N a t‖ ≤
        2*(Real.log N)^(-1/40:ℝ) := by
  obtain ⟨X₀,hcofactor⟩ := QdB
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hcofactor
  filter_upwards [QbI X₀ n₀,eventually_ge_atTop 2]
    with N hscale hN
  intro F hF1 hFm hFb hmin P Q J hQ hband A hA a ha haU t ht
  let n := ⌊(2*N:ℝ)/a⌋₊
  obtain ⟨hbase,hnlarge,hnupper,hncube,hloglow,hlogupper,hwidth⟩ := hscale a ha haU
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0< N by omega)
  have hLN : 0 < Real.log (N:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1< N by omega))
  have hdec := QbJ hLN hloglow hlogupper
  have hband' : mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log (2*N:ℕ))) := by
    apply hband.trans
    apply Real.exp_le_exp.mpr
    apply Real.sqrt_le_sqrt
    apply Real.log_le_log hN0
    exact_mod_cast (show N≤2*N by omega)
  have ht' : |t|+Real.log (n:ℝ)^8 ≤ (2*N:ℕ) := by
    push_cast
    linarith
  have hmin' : ∀ v:ℝ, |v| ≤ (2*N:ℕ) →
      (1/10:ℝ)*Real.log (Real.log (2*N:ℕ)) ≤
        squaredDistance F (Qaa v) (2*N) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hmin
  have hh := hn₀ n hnlarge N a ha hbase rfl (2*N) hnupper hncube
    F hF1 hFm hFb hmin' P Q J hQ hband' A hA t ht'
  exact hh.trans hdec.2
end TPC
end OAI
open OAI.TPC
theorem OMA.solution : OMA.R_oeis_a349229_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h hi
  letI : Fact Qal := ⟨h.1⟩
  letI : Fact Qao := ⟨h.2⟩
  exact ⟨QaH.extra_cofactor hi, QdD⟩
