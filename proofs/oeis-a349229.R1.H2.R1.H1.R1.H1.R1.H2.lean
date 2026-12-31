import OMAReductions.R_oeis_a349229_R1_H2_R1_H1_R1_H1_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
section
open Finset Filter
open scoped Classical ComplexConjugate Topology
def Qau : Prop :=
  let L:=Real.log
  let E:=Real.exp
  ∃ C B:ℝ,0< C ∧ 1< B ∧ ∀ (x H:ℝ) (P:Finset ℕ),B≤ H→
  (∀ p∈P,p.Prime ∧ x<(p:ℝ) ∧ (p:ℝ)≤ x+H)→(P.card:ℝ)≤ C*H/L H
end
namespace OAI
namespace TPC
open Complex MeasureTheory Set
noncomputable def Qax (T ω t : ℝ) : ℂ :=
  (Real.exp (-|t| / T) : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I)
lemma Qcl {T : ℝ} (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Qax T ω t =
      Complex.exp ((((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
  simp only [Qax, abs_of_nonneg ht,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_one]
  congr 1
  ring
lemma Qck {T : ℝ} (ω : ℝ) {t : ℝ} (ht : t ≤ 0) :
    Qax T ω t =
      Complex.exp ((((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
  simp only [Qax, abs_of_nonpos ht, neg_neg,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_one]
  congr 1
  ring
lemma Qbd {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    Integrable (Qax T ω) := by
  have hr : IntegrableOn (Qax T ω) (Ioi 0) := by
    apply (integrableOn_exp_mul_complex_Ioi
      (a := ((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
      (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
    simpa using (Qcl ω ht.le).symm
  have hl : IntegrableOn (Qax T ω) (Iic 0) := by
    apply (integrableOn_exp_mul_complex_Iic
      (a := ((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
      (by simpa using one_div_pos.mpr hT) 0).congr_fun
        (fun t ht => ?_) measurableSet_Iic
    exact (Qck ω ht).symm
  simpa only [Iic_union_Ioi, integrableOn_univ] using hl.union hr
theorem Qfp {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    (∫ t : ℝ, Qax T ω t) =
      ((2 * T / (1 + T ^ 2 * ω ^ 2) : ℝ) : ℂ) := by
  have hi := Qbd hT ω
  have hr : (∫ t in Ioi (0 : ℝ), Qax T ω t) =
      -1 / (((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), Complex.exp
          ((((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simpa using Qcl ω ht.le
      _ = _ := by
        simpa using integral_exp_mul_complex_Ioi
          (a := ((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
          (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0
  have hl : (∫ t in Iic (0 : ℝ), Qax T ω t) =
      1 / (((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
    calc
      _ = ∫ t in Iic (0 : ℝ), Complex.exp
          ((((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        exact Qck ω ht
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
lemma Qgg {R : ℝ} (hR : 0 < R) (N : ℕ) :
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
noncomputable def Qae {ι : Type*} (S : Finset ι)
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
lemma Qcz {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (T t : ℝ) :
    ((Real.exp (-|t| / T) * ‖Qae S a freq t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S,
        (a i * conj (a j)) * Qax T (freq i - freq j) t := by
  rw [ofReal_mul, ofReal_pow, ← Complex.mul_conj']
  simp only [Qae, map_sum, sum_mul, mul_sum]
  rw [sum_comm (s := S) (t := S)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [map_mul]
  have hp := mrt_phase_pair (freq i * t) (freq j * t)
  have he : (((freq i - freq j) * t : ℝ) : ℂ) * Complex.I =
      ((freq i * t - freq j * t : ℝ) : ℂ) * Complex.I := by congr 1; push_cast; ring
  dsimp only [Qax]
  rw [he, ← hp]
  ring
lemma Qgt {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ => Real.exp (-|t| / T) *
      ‖Qae S a freq t‖ ^ 2) := by
  have hi : Integrable (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
      (a i * conj (a j)) * Qax T (freq i - freq j) t) := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (Qbd hT (freq i - freq j)).const_mul _
  have he : (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
      (a i * conj (a j)) * Qax T (freq i - freq j) t) =
      fun t => ((Real.exp (-|t| / T) *
        ‖Qae S a freq t‖ ^ 2 : ℝ) : ℂ) := by
    funext t
    exact (Qcz S a freq T t).symm
  rw [he] at hi
  simpa only [RCLike.re_to_complex, ofReal_re] using hi.re
theorem Qgq {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖Qae S a freq t‖ ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)).re *
        (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
  have he : (∫ t : ℝ, ((Real.exp (-|t| / T) *
      ‖Qae S a freq t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)) *
        ((2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2) : ℝ) : ℂ) := by
    simp_rw [Qcz]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro j _
        rw [integral_const_mul, Qfp hT]
      · intro j _
        exact (Qbd hT (freq i - freq j)).const_mul _
    · intro i _
      apply integrable_finsetSum
      intro j _
      exact (Qbd hT (freq i - freq j)).const_mul _
  rw [integral_complex_ofReal] at he
  have hr := congrArg Complex.re he
  simpa only [ofReal_re, Complex.re_sum, mul_re, ofReal_im, mul_zero, sub_zero] using hr
lemma Qgr {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖Qae S a freq t‖ ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖a i‖ * ‖a j‖ *
        (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
  rw [Qgq S a freq hT]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [norm_mul, norm_conj] using Complex.re_le_norm (a i * conj (a j))
lemma Qbw {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) : Continuous (Qae S a freq) := by
  unfold Qae
  fun_prop
lemma Qgp {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qae S a freq t‖ ^ 2) ≤
      Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖Qae S a freq t‖ ^ 2 := by
  have hf := (Qbw S a freq).norm.pow 2
  have hi := Qgt S a freq hT
  have hc : Continuous (fun t : ℝ => Real.exp (-|t| / T) *
      ‖Qae S a freq t‖ ^ 2) := by
    exact (Real.continuous_exp.comp (continuous_abs.neg.div_const T)).mul hf
  have hb : -T ≤ T := by linarith
  calc
    _ ≤ ∫ t in -T..T, Real.exp 1 * (Real.exp (-|t| / T) *
        ‖Qae S a freq t‖ ^ 2) := by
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
      change ‖Qae S a freq t‖ ^ 2 ≤
        Real.exp 1 * (Real.exp (-|t| / T) * ‖Qae S a freq t‖ ^ 2)
      nlinarith [sq_nonneg ‖Qae S a freq t‖]
    _ = Real.exp 1 * ∫ t in -T..T, Real.exp (-|t| / T) *
        ‖Qae S a freq t‖ ^ 2 := intervalIntegral.integral_const_mul _ _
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
lemma Qfj {ι : Type*} (S : Finset ι)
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
theorem Qfi {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (w freq : ι → ℝ) {T C : ℝ} (hT : 0 < T)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hrow : ∀ i ∈ S,
      ∑ j ∈ S, w j * (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ C) :
    (∫ t : ℝ, Real.exp (-|t| / T) *
      ‖Qae S (fun i => a i * (w i : ℂ)) freq t‖ ^ 2) ≤
      C * ∑ i ∈ S, ‖a i‖ ^ 2 * w i := by
  apply (Qgr S _ freq hT).trans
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
  apply Qfj S _ w (fun i => ‖a i‖) C hw
    (fun _ _ _ _ => by positivity) _ hrow
  intro i _ j _
  rw [show (freq i - freq j) ^ 2 = (freq j - freq i) ^ 2 by ring]
theorem QbR {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (w freq : ι → ℝ) {T C : ℝ} (hT : 0 < T)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hrow : ∀ i ∈ S,
      ∑ j ∈ S, w j * (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ C) :
    (∫ t in -T..T,
      ‖Qae S (fun i => a i * (w i : ℂ)) freq t‖ ^ 2) ≤
      Real.exp 1 * C * ∑ i ∈ S, ‖a i‖ ^ 2 * w i := by
  apply (Qgp S _ freq hT).trans
  calc
    _ ≤ Real.exp 1 * (C * ∑ i ∈ S, ‖a i‖ ^ 2 * w i) :=
      mul_le_mul_of_nonneg_left
        (Qfi S a w freq hT hw hrow) (Real.exp_pos _).le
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
lemma Qgc {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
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
noncomputable def Qab (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
lemma QaT (t : ℝ) (n : ℕ) :
    ‖Qab t n‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _
noncomputable def Qap (b : ℕ → ℂ) (t : ℝ) (p : ℕ) : ℂ :=
  (b p * conj (Qab t p)) / (p : ℂ)
lemma QaY (b : ℕ → ℂ) (t : ℝ) {p : ℕ}
    (_hp : 0 < p) (hb : ‖b p‖ ≤ 1) :
    ‖Qap b t p‖ ≤ (1 : ℝ) / p := by
  rw [Qap, norm_div, norm_mul, norm_conj,
    QaT, mul_one, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg p)
lemma QfM (b : ℕ → ℂ) (t : ℝ) (p : ℕ) :
    (Qap b t p).re = (b p * conj (Qab t p)).re / p := by
  change (b p * conj (Qab t p) / ((p : ℝ) : ℂ)).re = _
  rw [Complex.div_ofReal_re]
theorem Qga (b : ℕ → ℂ)
    (hb : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ 1) (t : ℝ) (N : ℕ) :
    ‖∏ p ∈ primesUpTo N, (1 - Qap b t p)⁻¹‖ ≤
      Real.exp ((∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
        squaredDistance b (Qab t) N +
        ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) := by
  have hz (p : ℕ) (hp : p ∈ primesUpTo N) : ‖Qap b t p‖ ≤ 1 / 2 := by
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    exact (QaY b t hprime.pos (hb p hprime.pos)).trans
      (one_div_le_one_div_of_le (by norm_num) hp2)
  have hs : (∑ p ∈ primesUpTo N,
      ((Qap b t p).re + (1 : ℝ) / (p : ℝ) ^ 2)) =
      (∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
        squaredDistance b (Qab t) N +
          ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [sum_add_distrib, squaredDistance, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro p _
    rw [QfM]
    ring
  rw [norm_prod, ← hs, Real.exp_sum]
  apply prod_le_prod
  · intro p _
    exact norm_nonneg _
  · intro p hp
    apply (Qgc (hz p hp)).trans
    apply Real.exp_le_exp.mpr
    apply add_le_add le_rfl
    have hprime : p.Prime := (mem_filter.mp hp).2
    calc
      _ ≤ ((1 : ℝ) / p) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (QaY b t hprime.pos
          (hb p hprime.pos)) 2
      _ = _ := by simp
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
lemma Qbx (P : Finset ℕ) (n : ℕ) :
    0 ≤ mrtPrimeMask P n ∧ mrtPrimeMask P n ≤ 1 := by
  unfold mrtPrimeMask
  split_ifs <;> norm_num
lemma QfL (P Q : Finset ℕ) (n : ℕ) :
    mrtPrimeAvoids (P ∪ Q) n ↔ mrtPrimeAvoids P n ∧ mrtPrimeAvoids Q n := by
  simp only [mrtPrimeAvoids, mem_union]
  aesop
lemma QfO (P Q : Finset ℕ) (n : ℕ) :
    mrtPrimeMask (P ∪ Q) n = mrtPrimeMask P n * mrtPrimeMask Q n := by
  simp only [mrtPrimeMask, QfL]
  by_cases hp : mrtPrimeAvoids P n <;> by_cases hq : mrtPrimeAvoids Q n <;> simp [hp, hq]
lemma QfJ (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m n : ℕ) :
    mrtPrimeAvoids P (m * n) ↔ mrtPrimeAvoids P m ∧ mrtPrimeAvoids P n := by
  simp only [mrtPrimeAvoids]
  constructor
  · intro h
    exact ⟨fun p hp hpm => h p hp (dvd_mul_of_dvd_left hpm n),
      fun p hp hpn => h p hp (dvd_mul_of_dvd_right hpn m)⟩
  · rintro ⟨hm, hn⟩ p hp hdiv
    exact ((hP p hp).dvd_mul.mp hdiv).elim (hm p hp) (hn p hp)
lemma Qcn (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m n : ℕ) :
    mrtPrimeMask P (m * n) = mrtPrimeMask P m * mrtPrimeMask P n := by
  simp only [mrtPrimeMask, QfJ P hP]
  by_cases hm : mrtPrimeAvoids P m <;> by_cases hn : mrtPrimeAvoids P n <;> simp [hm, hn]
lemma Qco (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    mrtPrimeMask P 1 = 1 := by
  unfold mrtPrimeMask
  apply if_pos
  intro p hp hdiv
  exact (hP p hp).ne_one (Nat.eq_one_of_dvd_one hdiv)
lemma Qby (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {p : ℕ} (hp : p.Prime) : mrtPrimeMask P p = if p ∈ P then 0 else 1 := by
  have he : mrtPrimeAvoids P p ↔ p ∉ P := by
    constructor
    · intro h hmem
      exact h p hmem (dvd_refl p)
    · intro h q hq hqp
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp hqp
      exact h (heq ▸ hq)
  simp only [mrtPrimeMask, he]
  split_ifs <;> simp_all
lemma QfN {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ) (n : ℕ) :
    mrtPrimeMask (J.biUnion P) n = ∏ j ∈ J, mrtPrimeMask (P j) n := by
  induction J using Finset.induction_on with
  | empty => simp [mrtPrimeMask, mrtPrimeAvoids]
  | @insert j J hj ih =>
    rw [biUnion_insert, QfO, prod_insert hj, ih]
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
theorem Qcp {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (n : ℕ) :
    (∑ I ∈ J.powerset, (-1 : ℝ) ^ I.card * mrtPrimeMask (I.biUnion P) n) =
      if mrtTypical J P n then 1 else 0 := by
  rw [← mrtTypical_prod, prod_sub]
  apply sum_congr rfl
  intro I _
  rw [prod_const_one, mul_one, QfN]
theorem QfS {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime) {d : ℕ}
    (hd : mrtPrimeAvoids (J.biUnion P) d) (n : ℕ) :
    mrtTypical J P (d * n) ↔ mrtTypical J P n := by
  constructor
  · intro h j hj
    obtain ⟨p, hp, hpdn⟩ := h j hj
    refine ⟨p, hp, ?_⟩
    exact ((hP j hj p hp).dvd_mul.mp hpdn).resolve_left
      (hd p (mem_biUnion.mpr ⟨j, hj, hp⟩))
  · intro h j hj
    obtain ⟨p, hp, hpn⟩ := h j hj
    exact ⟨p, hp, dvd_mul_of_dvd_right hpn d⟩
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
noncomputable def Qas (b : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  Qae (Ioc N (2 * N))
    (fun n => b n / (n : ℂ)) (fun n => -Real.log (n : ℝ)) t
lemma Qct (b : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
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
lemma Qgb (F : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    LSeries.term F (1 + (t : ℂ) * Complex.I) n = Qap F t n := by
  have he : conj (Qab t n) =
      Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
    rw [Qab, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [Qct F hn t, Qap, he]
  ring
lemma QfU (F : ℕ → ℂ) (hF1 : F 1 = 1)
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
lemma QfT (F : ℕ → ℂ)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (s : ℂ) {m n : ℕ} (_h : m.Coprime n) :
    LSeries.term F s (m * n) = LSeries.term F s m * LSeries.term F s n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  exact Qcq F hF s (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)
lemma Qcv (F : ℕ → ℂ) (hF : OneBounded F)
    (t : ℝ) {p : ℕ} (hp : p.Prime) : ‖Qap F t p‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc
    _ ≤ (1 : ℝ) / p := QaY F t hp.pos (hF p hp.pos)
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    _ < 1 := by norm_num
theorem Qcx (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (hFb : OneBounded F) (N : ℕ) (t : ℝ) :
    Summable (fun n : Nat.smoothNumbers (N + 1) =>
      ‖LSeries.term F (1 + (t : ℂ) * Complex.I) n‖) ∧
    HasSum (fun n : Nat.smoothNumbers (N + 1) =>
      LSeries.term F (1 + (t : ℂ) * Complex.I) n)
      (∏ p ∈ primesUpTo N, (1 - Qap F t p)⁻¹) := by
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  have h1 : LSeries.term F s 1 = 1 := by simp [LSeries.term, hF1]
  have hlocal (p : ℕ) (hp : p.Prime) (k : ℕ) :
      LSeries.term F s (p ^ k) = (Qap F t p) ^ k := by
    rw [QfU F hF1 hF s hp.pos k,
      Qgb F hp.ne_zero t]
  have hnorm : ∀ {p : ℕ}, p.Prime →
      Summable (fun k : ℕ => ‖LSeries.term F s (p ^ k)‖) := by
    intro p hp
    simpa only [hlocal p hp, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg _)
        (Qcv F hFb t hp))
  obtain ⟨hs, he⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    h1 (fun {_ _} h => QfT F hF s h) hnorm (N + 1)
  have hprod : (∏ p ∈ (N + 1).primesBelow, ∑' k : ℕ, LSeries.term F s (p ^ k)) =
      ∏ p ∈ primesUpTo N, (1 - Qap F t p)⁻¹ := by
    change (∏ p ∈ primesUpTo N, ∑' k : ℕ, LSeries.term F s (p ^ k)) = _
    apply prod_congr rfl
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    calc
      _ = ∑' k : ℕ, (Qap F t p) ^ k := tsum_congr (hlocal p hprime)
      _ = _ := (hasSum_geometric_of_norm_lt_one
        (Qcv F hFb t hprime)).tsum_eq
  rw [hprod] at he
  exact ⟨hs, he⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime
def QcF : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    |(∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ)) - Real.log (Real.log y)| ≤ C
lemma QaZ (y : ℝ) (p : ℕ) (hp : p ∈ sievePrimesUpTo y) :
    Nat.Prime p := (mem_filter.mp hp).2
lemma Qbf (y : ℝ) (hy : 0 ≤ y) (p : ℕ)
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
lemma Qbg {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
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
theorem QcB {x : ℝ} :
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
    QcB ▸ sum_log_ge hx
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
    rw [Finset.sum_add_distrib, QcB]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
theorem QcC (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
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
private lemma QbD :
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
private lemma Qba :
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
private lemma QcE :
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
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' Qcf Qba QcE
private lemma Qfo :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' Qcf Qba QcE]
  ring_nf
private lemma Qgx :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact QbD.summable_of_integrableOn_Ioi_zero Qce Qba
private lemma Qgu :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact QbD.tsum_add_one_le_integral Qce Qba
  _ = _ := by
    exact Qfo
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
    · exact Qgx.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [Qgu]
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
theorem QcD {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ QcD  hx⟩
lemma QbC {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [Qbg hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← QbC (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← QbC (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← QbC (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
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
private theorem Qa9 {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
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
  apply MeasureTheory.Integrable.mono (Qa9 c hx)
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
lemma Qfq {x : ℝ} (hx : 2 ≤ x) :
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
lemma Qfr {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
private theorem Qcd {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (Qa9 c hx) ?_ using 1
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
theorem Qgv (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring
theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← Qbg (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, Qbg (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [QcC]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [Qbg (Nat.le_floor (by grind)) (by simp), ← sum_filter, QcC]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [Qfq hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (QaX (by rfl)) (QaX hx)]
      ring
  · exact Qfr hx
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
          apply MeasureTheory.setIntegral_mono_on (Qa9 (-2 - E₁) hx)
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
            (Qa9 (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := Qcd (log 4 + 4) hx
    grw [this]
    grind
theorem Qgw : ∃ C, ∀ x, 2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)| ≤ C := by
    use |M| + (log 4 + 6 + E₁) / log 2
    intro x hx
    rw [Qgv]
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
lemma QcA (x : ℝ) :
    sievePrimesUpTo x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [sievePrimesUpTo, mem_filter, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨⟨hprime.pos, hp⟩, hprime⟩
  · rintro ⟨⟨_, hp⟩, hprime⟩
    exact ⟨hp, hprime⟩
theorem QbB : QcF := by
  obtain ⟨C, hC⟩ := Erdos970.Mertens.Qgw
  refine ⟨C, fun x hx => ?_⟩
  rw [QcA]
  exact hC x hx
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QbA (N : ℕ) : sievePrimesUpTo (N : ℝ) = primesUpTo N := by
  ext p
  simp only [sievePrimesUpTo, primesUpTo, mem_filter, mem_Iic, Nat.floor_natCast,
    mem_range, Nat.lt_succ_iff]
lemma Qcw (N : ℕ) :
    (∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 2 := by
  have hs : primesUpTo N ⊆ Ioo 0 (N + 1) := by
    intro p hp
    exact mem_Ioo.mpr ⟨(mem_filter.mp hp).2.pos, mem_range.mp (mem_filter.mp hp).1⟩
  calc
    _ ≤ ∑ n ∈ Ioo 0 (N + 1), ((n : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ 2 := by simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtPrimeBand (P Q : ℝ) : Finset ℕ :=
  sievePrimesUpTo Q \ sievePrimesUpTo P
lemma Qbe {P Q : ℝ} (hPQ : P ≤ Q) :
    sievePrimesUpTo P ⊆ sievePrimesUpTo Q := by
  intro p hp
  rcases mem_filter.mp hp with ⟨hp, hprime⟩
  exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hp).trans (Nat.floor_mono hPQ)), hprime⟩
lemma QaC {P Q : ℝ} {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : p.Prime :=
  QaZ Q p (mem_sdiff.mp hp).1
lemma QaF {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : P < p ∧ (p : ℝ) ≤ Q := by
  have hpQ := (mem_sdiff.mp hp).1
  have hpP := (mem_sdiff.mp hp).2
  refine ⟨?_, Qbf Q hQ p hpQ⟩
  by_contra hnot
  have hple : (p : ℝ) ≤ P := le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    QaC hp⟩)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qad : ℝ := Real.log 4 + 4
lemma Qaz : 0 ≤ Qad := by
  unfold Qad
  positivity
lemma Qa5 {x : ℝ} (hx : 1 ≤ x) :
    |(∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) - Real.log x| ≤
      Qad := by
  rw [QcA]
  exact Erdos970.Mertens.QcD hx
lemma Qea {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) =
      (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
        ∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => Real.log (p : ℝ) / p)
    (Qbe hPQ)
lemma Qeb {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    |(∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) -
        (Real.log Q - Real.log P)| ≤ 2 * Qad := by
  rw [Qea hPQ]
  have he : (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
      (∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) -
      (Real.log Q - Real.log P) =
      ((∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) - Real.log Q) -
      ((∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) - Real.log P) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by
    linarith [Qa5 hP, Qa5 (hP.trans hPQ)])
lemma Qa6 {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) ≤
      Real.log x + Qad := by
  linarith [(abs_le.mp (Qa5 hx)).2]
lemma QbZ {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) ≤
      Real.log Q - Real.log P + 2 * Qad := by
  linarith [(abs_le.mp (Qeb hP hPQ)).2]
lemma Qfe {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ mrtPrimeBand (x / 2) x, Real.log (p : ℝ) / p) ≤
      Real.log 2 + 2 * Qad := by
  have hx0 : 0 < x := by linarith
  have hm := QbZ (P := x / 2) (Q := x)
    (by linarith) (by linarith)
  rw [Real.log_div (ne_of_gt hx0) (by norm_num)] at hm
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def halaszHyperbola (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N).product (Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)
theorem Qa7 (F : ℕ → ℕ → ℂ) (N : ℕ) :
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qa2 (F : ℕ → ℕ → ℂ) (N : ℕ) :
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
noncomputable def QaH (n : ℕ) : ℝ :=
  if n.Prime then 0 else ArithmeticFunction.vonMangoldt n
lemma Qbi (n : ℕ) : 0 ≤ QaH n := by
  unfold QaH
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg
lemma QcJ :
    Summable (fun n : ℕ => QaH n / (n : ℝ)) := by
  have hh := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
    (0 : ZMod 1)
  convert! hh using 1
  funext n
  simp only [QaH, ArithmeticFunction.vonMangoldt.residueClass]
  have he : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [he]
noncomputable def Qav : ℝ :=
  ∑' n : ℕ, QaH n / (n : ℝ)
lemma QaR : 0 ≤ Qav :=
  tsum_nonneg (fun n => div_nonneg (Qbi n) (Nat.cast_nonneg _))
lemma QbI (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, f n‖ ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) :=
      sum_le_sum (fun n hn => hf n (mem_Icc.mp hn).1)
    _ = _ := by simp
end TPC
end OAI
namespace Erdos970
open _root_.Complex BigOperators Nat Classical Real Topology Filter
open _root_.Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}
noncomputable def QaL (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)
noncomputable abbrev Qal (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * Real.pi * I)) • QaL f σ
end Erdos970
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qaj {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  if mrtTypical J P n then F n else 0
lemma QfR {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F) :
    OneBounded (Qaj J P F) := by
  intro n hn
  unfold Qaj
  split_ifs
  · exact hF n hn
  · simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qdq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : ℕ} (hp : p.Prime) (hap : a < p) (hpb : (p : ℝ) ≤ b) :
    p ∈ mrtPrimeBand a b := by
  apply mem_sdiff.mpr
  constructor
  · exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hb).mpr hpb), hp⟩
  · intro h
    have hpa := (Nat.le_floor_iff ha).mp (mem_Iic.mp (mem_filter.mp h).1)
    linarith
lemma Qbn {X v : ℝ} (hX : 0 < X)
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
theorem Qdi {X v : ℝ} (hX : 0 < X) (hv : 0 < v)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧
      v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) :
    (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ v + 2 * Qad := by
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
      obtain ⟨hpa, hpb⟩ := Qbn hX hprime hlo hhi
      exact Qdq (by dsimp [a]; positivity) hb0.le hprime
        (max_lt (by exact_mod_cast hprime.one_lt) hpa) hpb
    have hsum := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ) / p)
      hsub (fun p hp _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (QaC hp).one_le))
        (Nat.cast_nonneg _))
    have hlog : Real.log b - Real.log a ≤ v := by
      have hloga : Real.log (X / Real.exp (2 * v)) ≤ Real.log a :=
        Real.log_le_log (div_pos hX (Real.exp_pos _)) (le_max_right _ _)
      rw [Real.log_div hX.ne' (Real.exp_ne_zero _), Real.log_exp] at hloga
      dsimp [b]
      rw [Real.log_div hX.ne' (Real.exp_ne_zero _), Real.log_exp]
      linarith
    exact hsum.trans ((QbZ ha hab).trans (by linarith))
  · have hempty : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hprime, hlo, hhi⟩ := hP p hp
      have hpb := (Qbn hX hprime hlo hhi).2
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
      linarith
    rw [hempty, sum_empty]
    exact add_nonneg hv.le (mul_nonneg (by norm_num) Qaz)
theorem Qbo {X v : ℝ} (hX : 0 < X) (hv : Real.log 2 ≤ v)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧
      v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) :
    (∑ p ∈ P, Real.log (p : ℝ) / p) ≤
      (1 + 2 * Qad / Real.log 2) * v := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (Qdi hX (htwo.trans_le hv) P hP).trans
  have hm := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 2 * Qad / Real.log 2 from
      div_nonneg (mul_nonneg (by norm_num) Qaz) htwo.le)
  rw [div_mul_cancel₀ _ htwo.ne'] at hm
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped BigOperators Classical
noncomputable def Qa0 {ι : Type*} (S : Finset ι)
    (freq : ι → ℝ) (T u : ℝ) (k : ℕ) : Finset ι :=
  S.filter (fun i => Nat.floor (T * |freq i - u|) = k)
lemma Qer (M : ℕ) :
    (∑ k ∈ range (M + 1), (1 + (k : ℝ) ^ 2)⁻¹) ≤ 4 := by
  have he : range (M + 1) = insert 0 (Ioc 0 M) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  rw [he, sum_insert (by simp)]
  have hh := Qgg (R := 1) (by norm_num) M
  norm_num only [div_one] at hh
  norm_num only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), add_zero, inv_one]
  linarith
theorem Qdf {ι : Type*} (S : Finset ι)
    (freq w : ι → ℝ) (u : ℝ) {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hshell : ∀ k : ℕ, ∑ i ∈ Qa0 S freq T u k, w i ≤ B / T) :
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
        ∑ i ∈ Qa0 S freq T u k, w i := by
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
      mul_le_mul_of_nonneg_left (Qer M) (by positivity)
    _ = _ := by ring
lemma Qey {ι : Type*} (S : Finset ι)
    (freq w : ι → ℝ) (u : ℝ) {T A : ℝ} (hT : 0 < T)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hwindow : ∀ v : ℝ,
      (∑ i ∈ S.filter (fun i => v ≤ freq i ∧ freq i ≤ v + 1 / T), w i) ≤ A / T)
    (k : ℕ) :
    (∑ i ∈ Qa0 S freq T u k, w i) ≤ 2 * A / T := by
  classical
  let Q := Qa0 S freq T u k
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
theorem QbQ {ι : Type*} (S : Finset ι)
    (freq w : ι → ℝ) (u : ℝ) {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hwindow : ∀ v : ℝ,
      (∑ i ∈ S.filter (fun i => v ≤ freq i ∧ freq i ≤ v + 1 / T), w i) ≤ A / T) :
    (∑ i ∈ S, w i * (2 * T / (1 + T ^ 2 * (freq i - u) ^ 2))) ≤ 16 * A := by
  have hh := Qdf S freq w u hT (mul_nonneg (by norm_num) hA)
    hw (Qey S freq w u hT hw hwindow)
  convert! hh using 1; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped BigOperators
lemma Qdc {T : ℝ} (hT : 2 ≤ T) :
    Real.exp (1 / T) ≤ 1 + 2 / T := by
  have hTp : 0 < T := by linarith
  have hinv : 0 ≤ 1 / T := by positivity
  have hi1 : 1 / T ≤ 1 := (div_le_one hTp).mpr (by linarith)
  have he := Real.abs_exp_sub_one_le (x := 1 / T) (by rwa [abs_of_nonneg hinv])
  rw [abs_of_nonneg hinv] at he
  have hh := (le_abs_self (Real.exp (1 / T) - 1)).trans he
  simp only [div_eq_mul_inv, one_mul] at hh ⊢
  linarith
lemma Qep {T u : ℝ} (hT : 2 ≤ T)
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
theorem Qef [Fact Qau] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (T u : ℝ) (P : Finset ℕ), B ≤ T → 1 ≤ u → T ^ 2 ≤ Real.exp u →
      (∀ p ∈ P, p.Prime ∧ u ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ u + 1 / T) →
      (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤ C / T := by
  obtain ⟨C, B, hC, hB, hcount⟩ := (Fact.out (p := Qau))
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
  have hlog : u / 2 ≤ Real.log H := Qep hT hscale
  have hlogp : 0 < Real.log H := lt_of_lt_of_le (by positivity) hlog
  have hupper : Real.exp (u + 1 / T) ≤ Real.exp u + 2 * Real.exp u / T := by
    rw [Real.exp_add]
    have hh := mul_le_mul_of_nonneg_left (Qdc hT) he.le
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
theorem Qb6 [Fact Qau] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (T : ℝ) (P : Finset ℕ), B ≤ T →
      (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ)) → ∀ u : ℝ,
      (∑ p ∈ P.filter (fun (p : ℕ) =>
        u ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ u + 1 / T),
          Real.log (p : ℝ) / (p : ℝ)) ≤ C / T := by
  classical
  obtain ⟨C, B, hC, hB, hwindow⟩ := Qef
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
theorem Qeg [Fact Qau] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (T : ℝ) (P : Finset ℕ), B ≤ T →
      (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ)) → ∀ a : ℕ → ℂ,
      (∫ t in -T..T,
        ‖Qae P
          (fun p => a p * ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ))
          (fun p => -Real.log (p : ℝ)) t‖ ^ 2) ≤
        C * ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / (p : ℝ)) := by
  obtain ⟨C, B, hC, hB, hwindow⟩ := Qb6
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
    have hh := QbQ P (fun q => Real.log (q : ℝ))
      (fun q => Real.log (q : ℝ) / (q : ℝ)) (Real.log (p : ℝ)) hT hC.le hw
      (hwindow T P hBT hP)
    convert! hh using 1
    apply sum_congr rfl
    intro q _
    rw [show (-Real.log (p : ℝ) - -Real.log (q : ℝ)) ^ 2 =
      (Real.log (q : ℝ) - Real.log (p : ℝ)) ^ 2 by ring]
  exact QbR P a
    (fun p => Real.log (p : ℝ) / (p : ℝ)) (fun p => -Real.log (p : ℝ)) hT hw hrow
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
lemma Qd0 {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (u t : ℝ) :
    Qae S
      (fun i => a i * Complex.exp (((freq i * u : ℝ) : ℂ) * Complex.I)) freq t =
      Qae S a freq (t + u) := by
  unfold Qae
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring
lemma QaV {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) : Continuous (Qae S a freq) := by
  unfold Qae
  fun_prop
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qee [Fact Qau] : ∃ R B : ℝ, 0 < R ∧ 2 ≤ B ∧
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ u : ℝ,
      (∑ p ∈ P, (Real.log (p : ℝ) / p) *
        (2 * B / (1 + B ^ 2 * (Real.log (p : ℝ) - u) ^ 2))) ≤ R := by
  obtain ⟨C, B, hC, hB, hwindow⟩ := Qb6
  let M := Real.log (B ^ 2) + Qad
  have hBp : 0 < B := by linarith
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hM : 0 ≤ M := add_nonneg (Real.log_nonneg hB2) Qaz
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
    exact QbQ L (fun p => Real.log (p : ℝ)) w u hBp hC.le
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
        (Nat.cast_nonneg _))).trans (Qa6 hB2)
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
theorem Qei [Fact Qau] : ∃ C : ℝ, 0 < C ∧
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ (a : ℕ → ℂ) (u : ℝ),
      (∫ t in (u - 1 / 2)..(u + 1 / 2),
        ‖Qae P
          (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ))
          (fun p => -Real.log (p : ℝ)) t‖ ^ 2) ≤
        C * ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p) := by
  obtain ⟨R, B, hR, hB, hrows⟩ := Qee
  refine ⟨Real.exp 1 * R, by positivity, ?_⟩
  intro P hP a u
  let w := fun p : ℕ => Real.log (p : ℝ) / p
  let freq := fun p : ℕ => -Real.log (p : ℝ)
  let phase := fun p => Complex.exp (((freq p * u : ℝ) : ℂ) * Complex.I)
  let D := Qae P (fun p => a p * (w p : ℂ)) freq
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
  have hm := QbR P (fun p => a p * phase p) w freq
    (by linarith : 0 < B) hw hr
  have he (t : ℝ) : Qae P (fun p => (a p * phase p) * (w p : ℂ))
      freq t = D (t + u) := by
    dsimp only [D]
    rw [← Qd0]
    unfold Qae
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
    exact ((QaV P _ freq).norm.pow 2).intervalIntegrable _ _
  exact hmono.trans hm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QbV {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) :
    ‖Qae S a freq t‖ ≤ ∑ i ∈ S, ‖a i‖ := by
  unfold Qae
  exact (norm_sum_le _ _).trans (by
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl])
lemma QbJ {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) :
    Integrable (fun t : ℝ => ‖Qae S a freq t‖ ^ 2 * (1 + t ^ 2)⁻¹) := by
  have hc : Continuous (fun t : ℝ =>
      ‖Qae S a freq t‖ ^ 2 * (1 + t ^ 2)⁻¹) := by
    apply ((QaV S a freq).norm.pow 2).mul
    exact (continuous_const.add (continuous_id.pow 2)).inv₀
      (fun t => ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2))
  apply (integrable_inv_one_add_sq.const_mul ((∑ i ∈ S, ‖a i‖) ^ 2)).mono'
    hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (QbV S a freq t) 2)
    (by positivity)
lemma Qc0 : Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹) := by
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
lemma Qc2 {k t : ℝ} (ht : t ∈ Set.Icc (k - 1 / 2) (k + 1 / 2)) :
    (1 + t ^ 2)⁻¹ ≤ 2 * (1 + k ^ 2)⁻¹ := by
  have hgap : (k - t) ^ 2 ≤ 1 / 4 := by
    have hp := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    nlinarith
  have hden : 1 + k ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (2 * t - k)]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hkpos : 0 < 1 + k ^ 2 := by positivity
  simpa only [div_eq_mul_inv, one_mul] using
    (div_le_div_iff₀ hpos hkpos).mpr (show (1 : ℝ) * (1 + k ^ 2) ≤ 2 * (1 + t ^ 2) by nlinarith)
theorem Qeh [Fact Qau] : ∃ C : ℝ, 0 < C ∧
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ a : ℕ → ℂ,
      (∫ t : ℝ, ‖Qae P
        (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ))
        (fun p => -Real.log (p : ℝ)) t‖ ^ 2 * (1 + t ^ 2)⁻¹) ≤
        C * ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p) := by
  obtain ⟨C, hC, hm⟩ := Qei
  let W := ∑' k : ℤ, (1 + (k : ℝ) ^ 2)⁻¹
  have hW : 0 ≤ W := tsum_nonneg (fun _ => by positivity)
  refine ⟨C * (1 + 2 * W), by positivity, ?_⟩
  intro P hP a
  let D := Qae P
    (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ)) (fun p => -Real.log (p : ℝ))
  let M := ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)
  have hM : 0 ≤ M := sum_nonneg (fun p hp => mul_nonneg (sq_nonneg _)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _)))
  have hi : Integrable (fun t : ℝ => ‖D t‖ ^ 2 * (1 + t ^ 2)⁻¹) :=
    QbJ P _ _
  have hs := hi.hasSum_intervalIntegral (-(1 / 2 : ℝ))
  have hb (k : ℤ) : (∫ t in (-(1 / 2 : ℝ) + k)..(-(1 / 2 : ℝ) + k + 1),
      ‖D t‖ ^ 2 * (1 + t ^ 2)⁻¹) ≤ (2 * C * M) * (1 + (k : ℝ) ^ 2)⁻¹ := by
    have he1 : -(1 / 2 : ℝ) + k = (k : ℝ) - 1 / 2 := by ring
    have he2 : -(1 / 2 : ℝ) + k + 1 = (k : ℝ) + 1 / 2 := by ring
    rw [he2, he1]
    have hc := (QaV P
      (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ))
      (fun p => -Real.log (p : ℝ))).norm.pow 2
    calc
      _ ≤ ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2),
          (2 * (1 + (k : ℝ) ^ 2)⁻¹) * ‖D t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on (by linarith) hi.intervalIntegrable
          ((hc.const_mul _).intervalIntegrable _ _)
        intro t ht
        simpa only [D, Pi.pow_apply, mul_comm] using mul_le_mul_of_nonneg_left
          (Qc2 ht) (sq_nonneg ‖D t‖)
      _ = (2 * (1 + (k : ℝ) ^ 2)⁻¹) *
          ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), ‖D t‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (2 * (1 + (k : ℝ) ^ 2)⁻¹) * (C * M) :=
        mul_le_mul_of_nonneg_left (hm P hP a k) (by positivity)
      _ = _ := by ring
  have hsum := hs.summable.tsum_le_tsum hb (Qc0.mul_left (2 * C * M))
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
lemma Qdg {a b : ℝ} (hab : a ≤ b) (f g : ℝ → ℝ)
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
lemma Qfh {a b : ℝ} (hab : a ≤ b)
    (P Q : ℝ → ℂ) (hP : Continuous P) (hQ : Continuous Q) :
    (∫ t in a..b, ‖P t‖ * ‖Q t‖ / Real.sqrt (1 + t ^ 2)) ≤
      Real.sqrt (∫ t in a..b, ‖P t‖ ^ 2) *
        Real.sqrt (∫ t in a..b, ‖Q t‖ ^ 2 * (1 + t ^ 2)⁻¹) := by
  have hg : Continuous (fun t => ‖Q t‖ / Real.sqrt (1 + t ^ 2)) := by
    exact hQ.norm.div ((continuous_const.add (continuous_id.pow 2)).sqrt)
      (fun t => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have h := Qdg hab (fun t => ‖P t‖)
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
open Complex
noncomputable def Qah (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s / (s * (s + 1))
lemma QfC {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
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
lemma Qbv {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    ‖Qah x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * x ^ σ / (1 + t ^ 2) := by
  have hp : 0 < (1 + t ^ 2) / 4 := by positivity
  have hd := QfC hσ t
  rw [Qah, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
  exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) hp hd).trans_eq (by
    field_simp)
lemma Qbb {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    MeasureTheory.Integrable (fun t : ℝ =>
      Qah x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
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
      Qah x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    unfold Qah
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
  exact Filter.Eventually.of_forall (Qbv hx hσ)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
noncomputable def Qao (x δ : ℝ) (s : ℂ) : ℂ :=
  (((1 + δ : ℝ) : ℂ) * Qah ((1 + δ) * x) s -
    Qah x s) / (δ : ℂ)
lemma Qdd {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) :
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
lemma QdR {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (s : ℂ) :
    Qao x δ s =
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
  unfold Qao Qah
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hy.le hx.le]
  calc
    _ = (x : ℂ) ^ s *
        (((1 + δ : ℝ) : ℂ) * ((1 + δ : ℝ) : ℂ) ^ s - 1) /
          ((δ : ℂ) * s * (s + 1)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [hyexp]
theorem QdQ {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (t : ℝ) :
    ‖Qao x δ (1 + (t : ℂ) * Complex.I)‖ ≤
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
    have he := Qdd hδ hδ1 t
    have hshape : s + 1 = (2 : ℂ) + (t : ℂ) * Complex.I := by dsimp [s]; ring
    rw [hshape]
    apply he.trans
    have hnorm : 3 + |t| ≤ 4 * ‖s + 1‖ := by linarith
    rw [← hshape]
    exact mul_le_mul_of_nonneg_left hnorm hδ.le
  rw [QdR hx hδ, norm_div, norm_mul,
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
theorem QdS {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (t : ℝ) :
    ‖Qao x δ (1 + (t : ℂ) * Complex.I)‖ ≤
      20 * x / (δ * (1 + t ^ 2)) := by
  have hy : 0 < 1 + δ := by linarith
  have hk1 := Qbv (mul_pos hy hx) (by norm_num : (1 / 2 : ℝ) ≤ 1) t
  have hk0 := Qbv hx (by norm_num : (1 / 2 : ℝ) ≤ 1) t
  simp only [Real.rpow_one] at hk1 hk0
  unfold Qao
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  apply (div_le_div_of_nonneg_right (norm_sub_le _ _) hδ.le).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  have htop : (1 + δ) * ‖Qah ((1 + δ) * x)
      (1 + (t : ℂ) * Complex.I)‖ + ‖Qah x (1 + (t : ℂ) * Complex.I)‖ ≤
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
lemma Qfg (t : ℝ) :
    ‖(1 : ℂ) + (t : ℂ) * I‖ = Real.sqrt (1 + t ^ 2) := by
  rw [Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply, pow_two]
lemma Qfl {x δ T A : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (P Q F : ℝ → ℂ) (hP : Continuous P) (hQ : Continuous Q)
    (hF : ∀ t ∈ Set.Icc (-T) T, ‖F t‖ ≤ A) :
    ‖∫ t in -T..T, P t * Q t * F t *
      Qao x δ (1 + (t : ℂ) * I)‖ ≤
      (4 * x * A) * (Real.sqrt (∫ t in -T..T, ‖P t‖ ^ 2) *
        Real.sqrt (∫ t in -T..T, ‖Q t‖ ^ 2 * (1 + t ^ 2)⁻¹)) := by
  let G := fun t : ℝ => ‖P t‖ * ‖Q t‖ / Real.sqrt (1 + t ^ 2)
  have hG : Continuous G := by
    exact (hP.norm.mul hQ.norm).div ((continuous_const.add (continuous_id.pow 2)).sqrt)
      (fun t => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
      ‖P t * Q t * F t * Qao x δ (1 + (t : ℂ) * I)‖ ≤
        (4 * x * A) * G t := by
    rw [norm_mul, norm_mul, norm_mul]
    have hk := QdQ hx hδ hδ1 t
    rw [Qfg] at hk
    calc
      _ ≤ (‖P t‖ * ‖Q t‖ * A) * (4 * x / Real.sqrt (1 + t ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hF t ht) (by positivity)) hk
          (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [G]; ring
  calc
    _ ≤ ∫ t in -T..T, (4 * x * A) * G t := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Filter.Eventually.of_forall (fun t ht => hbound t ⟨ht.1.le, ht.2⟩))
        ((hG.const_mul _).intervalIntegrable _ _)
    _ = (4 * x * A) * ∫ t in -T..T, G t := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Qfh (by linarith) P Q hP hQ) (by positivity)
theorem Qeq [Fact Qau] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (x δ T A : ℝ), 0 < x → 0 < δ → δ ≤ 1 → B ≤ T → 0 ≤ A →
    ∀ (P Q : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ)) →
      (∀ q ∈ Q, q.Prime) → ∀ (a b : ℕ → ℂ) (F : ℝ → ℂ),
      (∀ t ∈ Set.Icc (-T) T, ‖F t‖ ≤ A) →
      ‖∫ t in -T..T,
        Qae P (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ))
          (fun p => -Real.log (p : ℝ)) t *
        Qae Q (fun q => b q * ((Real.log (q : ℝ) / q : ℝ) : ℂ))
          (fun q => -Real.log (q : ℝ)) t * F t *
        Qao x δ (1 + (t : ℂ) * I)‖ ≤
        (C * x * A) * (Real.sqrt (∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)) *
          Real.sqrt (∑ q ∈ Q, ‖b q‖ ^ 2 * (Real.log (q : ℝ) / q))) := by
  obtain ⟨C₁, B, hC₁, hB, hfirst⟩ := Qeg
  obtain ⟨C₂, hC₂, hsecond⟩ := Qeh
  refine ⟨4 * Real.sqrt C₁ * Real.sqrt C₂, B, by positivity, hB, ?_⟩
  intro x δ T A hx hδ hδ1 hBT hA P Q hP hQ a b F hF
  have hT : 0 ≤ T := (by linarith : (0 : ℝ) ≤ B).trans hBT
  let P₁ := Qae P
    (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ)) (fun p => -Real.log (p : ℝ))
  let Q₁ := Qae Q
    (fun q => b q * ((Real.log (q : ℝ) / q : ℝ) : ℂ)) (fun q => -Real.log (q : ℝ))
  have hp : (∫ t in -T..T, ‖P₁ t‖ ^ 2) ≤
      C₁ * ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p) := hfirst T P hBT hP a
  have hqi := QbJ Q
    (fun q => b q * ((Real.log (q : ℝ) / q : ℝ) : ℂ)) (fun q => -Real.log (q : ℝ))
  have hq : (∫ t in -T..T, ‖Q₁ t‖ ^ 2 * (1 + t ^ 2)⁻¹) ≤
      C₂ * ∑ q ∈ Q, ‖b q‖ ^ 2 * (Real.log (q : ℝ) / q) := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    exact (setIntegral_le_integral hqi (Filter.Eventually.of_forall (fun t => by positivity))).trans
      (hsecond Q hQ b)
  have hmid := Qfl hx hδ hδ1 hT hA P₁ Q₁ F
    (QaV P _ _) (QaV Q _ _) hF
  apply hmid.trans
  calc
    _ ≤ (4 * x * A) *
        (Real.sqrt (C₁ * ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)) *
          Real.sqrt (C₂ * ∑ q ∈ Q, ‖b q‖ ^ 2 * (Real.log (q : ℝ) / q))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hq)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by rw [Real.sqrt_mul hC₁.le, Real.sqrt_mul hC₂.le]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Set MeasureTheory
open scoped Classical
noncomputable def modFiveTriangle (x : ℝ) : ℂ :=
  ((max (1 - x) 0 : ℝ) : ℂ)
lemma Qbu {s : ℂ} (hs : 0 < s.re) :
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
lemma Qfy : Continuous modFiveTriangle := by
  unfold modFiveTriangle
  fun_prop
lemma Qfz {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Complex.VerticalIntegrable (mellin modFiveTriangle) σ := by
  have hi := Qbb (by norm_num : (0 : ℝ) < 1) hσ
  apply hi.congr
  filter_upwards [] with t
  have hs : 0 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simpa using (show 0 < σ by linarith)
  rw [(Qbu hs).2]
  simp [Qah]
theorem Qch {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Erdos970.Qal (Qah x) σ = modFiveTriangle (1 / x) := by
  have hsp : 0 < σ := by linarith
  have hi := mellinInv_mellin_eq σ modFiveTriangle (one_div_pos.mpr hx)
    (Qbu (by simpa using hsp)).1
    (Qfz hσ) (Qfy.continuousAt)
  have hpoint : ∀ t : ℝ,
      ((1 / x : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        mellin modFiveTriangle ((σ : ℂ) + (t : ℂ) * Complex.I) =
          Qah x ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    rw [show (1 / x : ℝ) = x⁻¹ by ring, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg hx.le, Complex.cpow_neg, inv_inv,
      (Qbu (by simpa using hsp)).2]
    unfold Qah
    ring
  have hconst : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [← hi]
  simp only [Erdos970.Qal, Erdos970.QaL, mellinInv,
    smul_eq_mul, ← mul_assoc, hconst]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => (hpoint t).symm
lemma Qft {x σ : ℝ} (hx : 1 < x) (hσ : 1 / 2 ≤ σ) :
    Erdos970.Qal (Qah x) σ = 1 - 1 / (x : ℂ) := by
  rw [Qch (zero_lt_one.trans hx) hσ]
  have hi : (1 : ℝ) / x ≤ 1 := (div_le_one (zero_lt_one.trans hx)).mpr hx.le
  rw [modFiveTriangle, max_eq_left (sub_nonneg.mpr hi)]
  push_cast
  rfl
lemma Qfu {x σ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hσ : 1 / 2 ≤ σ) :
    Erdos970.Qal (Qah x) σ = 0 := by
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
    LSeries.term a s n * Qah x s =
      a n * Qah (x / (n : ℝ)) s := by
  rw [LSeries.term_of_ne_zero hn]
  unfold Qah
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n)]
  push_cast
  ring
lemma Qfw (a : ℕ → ℂ) (n : ℕ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      Qah x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp_rw [Qci a hn hx]
    exact (Qbb (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
      hσ).const_mul (a n)
lemma Qfx (a : ℕ → ℂ) (n : ℕ) (x σ t : ℝ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      Qah x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖LSeries.term a (σ : ℂ) n‖ *
        ‖Qah x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  rw [norm_mul]
  congr 1
  simp [LSeries.norm_term_eq]
theorem Qfv (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ)) :
    Qal (fun s => LSeries a s * Qah x s) σ =
      ∑' n : ℕ, Qal
        (fun s => LSeries.term a s n * Qah x s) σ := by
  have hi := Qbb hx hσ
  have hterms := fun n => Qfw a n hx hσ
  have hnorm : Summable (fun n : ℕ => ∫ t : ℝ,
      ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
        Qah x ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    simp_rw [Qfx, integral_const_mul]
    exact ha.norm.mul_right _
  have he := integral_tsum_of_summable_integral_norm hterms hnorm
  simp only [Qal, QaL, smul_eq_mul]
  rw [tsum_mul_left, tsum_mul_left, he]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => tsum_mul_right.symm
lemma Qcj (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (hxn : x ≠ (n : ℝ)) :
    Qal (fun s => LSeries.term a s n * Qah x s) σ =
      if (n : ℝ) < x then a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) else 0 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hk : (fun s => LSeries.term a s n * Qah x s) =
      fun s => a n * Qah (x / (n : ℝ)) s := by
    funext s
    exact Qci a hn hx s
  rw [hk]
  have hconst : Qal (fun s => a n * Qah (x / (n : ℝ)) s) σ =
      a n * Qal (Qah (x / (n : ℝ))) σ := by
    simp only [Qal, QaL, smul_eq_mul, integral_const_mul]
    ring
  rw [hconst]
  by_cases hnlt : (n : ℝ) < x
  · rw [if_pos hnlt]
    have hp := Qft ((one_lt_div hn').mpr hnlt) hσ
    change Qal (Qah (x / (n : ℝ))) σ = _ at hp
    rw [hp]
    congr 1
    push_cast
    field_simp
  · rw [if_neg hnlt]
    have hlt : x < (n : ℝ) := lt_of_le_of_ne (le_of_not_gt hnlt) hxn
    have hp := Qfu (div_pos hx hn') ((div_lt_one hn').mpr hlt) hσ
    change Qal (Qah (x / (n : ℝ))) σ = 0 at hp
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
    Qal (fun s => LSeries a s * Qah x s) σ =
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) := by
  rw [Qfv a hx hσ ha]
  have hz : ∀ n ∉ Icc 1 ⌊x⌋₊,
      Qal (fun s => LSeries.term a s n * Qah x s) σ = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp [Qal, QaL]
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
noncomputable def Qak (f : ℕ → ℂ) (N n : ℕ) : ℂ :=
  if n ∈ Nat.smoothNumbers (N + 1) then f n else 0
noncomputable def Qar (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ P then a n else 0
lemma Qb8 (f : ℕ → ℂ) (N : ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term (Qak f N) s n =
      (Nat.smoothNumbers (N + 1)).indicator (LSeries.term f s) n := by
  by_cases hn : n ∈ Nat.smoothNumbers (N + 1) <;>
    simp [LSeries.term, Qak, hn]
lemma Qez (f : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    LSeries (Qak f N) s =
      ∑' n : Nat.smoothNumbers (N + 1), LSeries.term f s n := by
  rw [LSeries, _root_.tsum_subtype (Nat.smoothNumbers (N + 1)) (LSeries.term f s)]
  exact tsum_congr (Qb8 f N s)
lemma QeA (f : ℕ → ℂ) (hf1 : f 1 = 1)
    (hf : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n)
    (hbound : OneBounded f) (N : ℕ) (t : ℝ) :
    LSeriesSummable (Qak f N) (1 + (t : ℂ) * Complex.I) := by
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  have hs : Summable (fun n : Nat.smoothNumbers (N + 1) => LSeries.term f s n) :=
    (Qcx f hf1 hf hbound N t).1.of_norm
  have hi : Summable ((Nat.smoothNumbers (N + 1)).indicator (LSeries.term f s)) :=
    (summable_subtype_iff_indicator (s := Nat.smoothNumbers (N + 1))).mp hs
  change Summable (LSeries.term (Qak f N) s)
  have he : LSeries.term (Qak f N) s =
      (Nat.smoothNumbers (N + 1)).indicator (LSeries.term f s) :=
    funext (Qb8 f N s)
  rw [he]
  exact hi
lemma QeB {f : ℕ → ℂ} {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    Qak f N n = f n := by
  exact if_pos (Nat.mem_smoothNumbers_of_lt hn (Nat.lt_succ_of_le hnN))
lemma Qbm (P : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term (Qar P a) s n =
      if n ∈ P then LSeries.term a s n else 0 := by
  by_cases hn : n ∈ P <;> simp [Qar, LSeries.term, hn]
lemma QaU (P : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable (Qar P a) s := by
  apply summable_of_ne_finset_zero (s := P)
  intro n hn
  simp only [Qbm, hn, ite_false]
lemma QbO (P : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) :
    LSeries (Qar P a) s = ∑ n ∈ P, LSeries.term a s n := by
  unfold LSeries
  rw [tsum_eq_sum (s := P) (fun n hn => by simp [Qbm, hn])]
  exact sum_congr rfl (fun n hn => by simp [Qbm, hn])
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
noncomputable def QaO (P : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  Qae P
    (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ)) (fun p => -Real.log (p : ℝ)) t
lemma Qb3 (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) (t : ℝ) :
    (∑ p ∈ P, LSeries.term (fun p => (Real.log (p : ℝ) : ℂ) * a p)
      (1 + (t : ℂ) * I) p) = QaO P a t := by
  unfold QaO Qae
  apply sum_congr rfl
  intro p hp
  rw [Qct _ (hP p hp).ne_zero t]
  push_cast
  ring
lemma Qek (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) (t : ℝ) :
    ‖QaO P a t‖ ≤ ∑ p ∈ P, ‖a p‖ * (Real.log (p : ℝ) / p) := by
  apply (QbV P _ _ t).trans_eq
  apply sum_congr rfl
  intro p hp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _)
lemma Qb2 (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) {R : ℝ} (ha : ∀ p ∈ P, ‖a p‖ ≤ R) (t : ℝ) :
    ‖QaO P a t‖ ≤ R * ∑ p ∈ P, Real.log (p : ℝ) / p := by
  apply (Qek P a hP t).trans
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_right (ha p hp)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _))
lemma Qb0 (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) {R : ℝ} (ha : ∀ p ∈ P, ‖a p‖ ≤ R) :
    (∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)) ≤
      R ^ 2 * ∑ p ∈ P, Real.log (p : ℝ) / p := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha p hp) 2)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _))
lemma QbF (f : ℕ → ℂ) (hf : OneBounded f)
    {X v : ℝ} (hv : 0 < v) {p : ℕ} (hp : 0 < p)
    (hlog : v ≤ Real.log (X / p)) :
    ‖f p / (Real.log (X / p) : ℂ)‖ ≤ v⁻¹ := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv.trans_le hlog)]
  exact (div_le_div_of_nonneg_right (hf p hp) (hv.le.trans hlog)).trans
    (by simpa only [one_div] using one_div_le_one_div_of_le hv hlog)
lemma halasz_finite_prime_mangoldt_bound (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) {R : ℝ} (hR : 0 ≤ R) (ha : ∀ p ∈ P, ‖a p‖ ≤ R) (n : ℕ) :
    ‖Qar P (fun p => (Real.log (p : ℝ) : ℂ) * a p) n‖ ≤
      R * ArithmeticFunction.vonMangoldt n := by
  by_cases hn : n ∈ P
  · rw [Qar, if_pos hn, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (hP n hn).one_le)),
      ArithmeticFunction.vonMangoldt_apply_prime (hP n hn)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (ha n hn)
      (Real.log_nonneg (by exact_mod_cast (hP n hn).one_le))
  · rw [Qar, if_neg hn, norm_zero]
    exact mul_nonneg hR ArithmeticFunction.vonMangoldt_nonneg
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qb4 {Y : ℝ} (hY : 1 ≤ Y) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ Y) :
    (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ Real.log Y + Qad := by
  have hsub : Q ⊆ sievePrimesUpTo Y := by
    intro q hq
    exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (by linarith)).mpr (hQ q hq).2),
      (hQ q hq).1⟩
  exact (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => Real.log (q : ℝ) / q)
    hsub (fun q hq _ => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (QaZ Y q hq).one_le))
      (Nat.cast_nonneg _))).trans (Qa6 hY)
theorem QcT : ∃ K : ℝ, 0 < K ∧
    ∀ (f : ℕ → ℂ), OneBounded f → ∀ (X v : ℝ), 0 < X → Real.log 2 ≤ v →
    ∀ (P Q : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) →
      (∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ Real.exp (2 * v)) →
      Real.sqrt (∑ p ∈ P, ‖f p / (Real.log (X / p) : ℂ)‖ ^ 2 *
        (Real.log (p : ℝ) / p)) *
        Real.sqrt (∑ q ∈ Q, ‖f q‖ ^ 2 * (Real.log (q : ℝ) / q)) ≤ K := by
  let C₁ := 1 + 2 * Qad / Real.log 2
  let C₂ := 2 + Qad / Real.log 2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM := Qaz
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨Real.sqrt (C₁ * C₂), Real.sqrt_pos.mpr (mul_pos hC₁ hC₂), ?_⟩
  intro f hf X v hX hv P Q hP hQ
  have hv0 : 0 < v := htwo.trans_le hv
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hQl : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1
  have hpMass : (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ C₁ * v :=
    Qbo hX hv P hP
  have hqMass : (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ C₂ * v := by
    have hm := Qb4 (Y := Real.exp (2 * v))
      (Real.one_le_exp_iff.mpr (by linarith)) Q hQ
    rw [Real.log_exp] at hm
    have hh := mul_le_mul_of_nonneg_left hv
      (show 0 ≤ Qad / Real.log 2 from div_nonneg hM htwo.le)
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
        Qb0 P _ hPl
          (fun p hp => QbF f hf hv0 (hPl p hp).pos (hP p hp).2.1)
      _ ≤ (v⁻¹) ^ 2 * (C₁ * v) := mul_le_mul_of_nonneg_left hpMass (sq_nonneg _)
      _ = _ := by field_simp
  have hB : B ≤ C₂ * v := by
    have hb := Qb0 Q f hQl (fun q hq => hf q (hQl q hq).pos)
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
noncomputable def Qaw (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((1 - (n : ℝ) / x : ℝ) : ℂ)
lemma Qb9 (a : ℕ → ℂ) {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) * Qaw a x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ) := by
  rw [Qaw, mul_sum]
  apply sum_congr rfl
  intro n _
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  push_cast
  field_simp
lemma QeG (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (((x + m : ℝ) : ℂ) * Qaw a (x + m) -
      (x : ℂ) * Qaw a x) =
      (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, a n) +
        ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), a n * ((x + m - (n : ℝ) : ℝ) : ℂ) := by
  rw [Qb9 a (by positivity), Qb9 a hx.ne',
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
lemma QeH (a : ℕ → ℂ) {x B : ℝ} (hx : 0 < x) (m : ℕ)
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
theorem Qfd (a : ℕ → ℂ) {x B : ℝ} (hx : 0 < x)
    (m : ℕ) (hm : 0 < m)
    (hB : ∀ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), ‖a n‖ ≤ B) :
    ‖(((x + m : ℝ) : ℂ) * Qaw a (x + m) -
        (x : ℂ) * Qaw a x) / (m : ℂ) -
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n‖ ≤ B * m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  rw [QeG a hx m, add_div, mul_div_cancel_left₀ _ hmC,
    add_sub_cancel_left, norm_div, Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right (QeH a hx m hB) hmR.le).trans_eq
    (by field_simp)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Erdos970 Finset
lemma QcN (a : ℕ → ℂ) (ha : LSeriesSummable a 1) :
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
lemma QcM (a : ℕ → ℂ) (ha : LSeriesSummable a 1) (t : ℝ) :
    ‖LSeries a (1 + (t : ℂ) * I)‖ ≤ ∑' n, ‖LSeries.term a 1 n‖ := by
  apply tsum_of_norm_bounded ha.norm.hasSum
  intro n
  simp [LSeries.norm_term_eq]
lemma Qa1 (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => LSeries a (1 + (t : ℂ) * I) *
      Qah x (1 + (t : ℂ) * I)) := by
  have hk := Qbb hx (by norm_num : (1 / 2 : ℝ) ≤ 1)
  simp only [Complex.ofReal_one] at hk
  apply (hk.norm.const_mul (∑' n, ‖LSeries.term a 1 n‖)).mono'
    ((QcN a ha).aestronglyMeasurable.mul hk.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro t
  simp only [Pi.mul_apply]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (QcM a ha t) (norm_nonneg _)
lemma QcO (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Integrable (fun t : ℝ => LSeries a (1 + (t : ℂ) * I) *
      Qao x δ (1 + (t : ℂ) * I)) := by
  have hy : 0 < (1 + δ) * x := mul_pos (by linarith) hx
  have hi := (((Qa1 a ha hy).const_mul
    ((1 + δ : ℝ) : ℂ)).sub (Qa1 a ha hx)).div_const (δ : ℂ)
  apply hi.congr
  apply Filter.Eventually.of_forall
  intro t
  simp only [Pi.sub_apply]
  unfold Qao
  ring
theorem Qfm (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hxnat : ∀ n : ℕ, x ≠ (n : ℝ))
    (hynat : ∀ n : ℕ, (1 + δ) * x ≠ (n : ℝ)) :
    Qal (fun s => LSeries a s * Qao x δ s) 1 =
      (((1 + δ : ℝ) : ℂ) * Qaw a ((1 + δ) * x) -
        Qaw a x) / (δ : ℂ) := by
  have hy : 0 < (1 + δ) * x := mul_pos (by linarith) hx
  have hxI := Qa1 a ha hx
  have hyI := Qa1 a ha hy
  have hxP := Qcg a hx (by norm_num : (1 / 2 : ℝ) ≤ 1) ha hxnat
  have hyP := Qcg a hy (by norm_num : (1 / 2 : ℝ) ≤ 1) ha hynat
  change _ = (((1 + δ : ℝ) : ℂ) * _ - _) / (δ : ℂ)
  rw [Qaw, Qaw, ← hxP, ← hyP]
  simp only [Qal, QaL, smul_eq_mul, Complex.ofReal_one]
  have he (t : ℝ) : LSeries a (1 + (t : ℂ) * I) *
      Qao x δ (1 + (t : ℂ) * I) =
      (((1 + δ : ℝ) : ℂ) * (LSeries a (1 + (t : ℂ) * I) *
        Qah ((1 + δ) * x) (1 + (t : ℂ) * I)) -
        LSeries a (1 + (t : ℂ) * I) * Qah x (1 + (t : ℂ) * I)) /
          (δ : ℂ) := by unfold Qao; ring
  simp_rw [he]
  rw [integral_div, integral_sub (hyI.const_mul _) hxI, integral_const_mul]
  ring
theorem Qfn (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x B : ℝ} (hx : 0 < x) (m : ℕ) (hm : 0 < m)
    (hxnat : ∀ n : ℕ, x ≠ (n : ℝ))
    (hB : ∀ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), ‖a n‖ ≤ B) :
    ‖Qal (fun s => LSeries a s * Qao x (m / x) s) 1 -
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
  rw [Qfm a ha hx (div_pos hmR hx) hxnat hynat, he]
  have hscale : (((1 + (m : ℝ) / x : ℝ) : ℂ) * Qaw a (x + m) -
      Qaw a x) / ((m : ℝ) / x : ℝ) =
      (((x + m : ℝ) : ℂ) * Qaw a (x + m) -
        (x : ℂ) * Qaw a x) / (m : ℂ) := by
    push_cast
    field_simp [hx.ne', Nat.ne_of_gt hm]
  rw [hscale]
  exact Qfd a hx m hm hB
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
lemma QbK {T : ℝ} (hT : 0 < T) :
    (∫ t in Set.Ioi T, (1 + t ^ 2)⁻¹) ≤ T⁻¹ := by
  rw [integral_Ioi_inv_one_add_sq, ← Real.arctan_inv_of_pos hT]
  simpa using Real.le_tan (Real.arctan_nonneg.mpr (show 0 ≤ T⁻¹ by positivity)) (Real.arctan_lt_pi_div_two _)
lemma Qc1 {T : ℝ} (hT : 0 < T) :
    (∫ t in Set.Iic (-T), (1 + t ^ 2)⁻¹) ≤ T⁻¹ := by
  rw [integral_Iic_inv_one_add_sq, Real.arctan_neg]
  have h := QbK hT
  rw [integral_Ioi_inv_one_add_sq] at h
  linarith
theorem Qdh (f : ℝ → ℂ) (hf : Integrable f)
    {T D : ℝ} (hT : 0 < T) (hD : 0 ≤ D)
    (hbound : ∀ t, ‖f t‖ ≤ D * (1 + t ^ 2)⁻¹) :
    ‖∫ t : ℝ, f t‖ ≤ ‖∫ t in -T..T, f t‖ + 2 * D / T := by
  have hmajor := integrable_inv_one_add_sq.const_mul D
  have hleft : ‖∫ t in Set.Iic (-T), f t‖ ≤ D / T := by
    calc
      _ ≤ ∫ t in Set.Iic (-T), D * (1 + t ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le hmajor.restrict (Filter.Eventually.of_forall hbound)
      _ = D * ∫ t in Set.Iic (-T), (1 + t ^ 2)⁻¹ := integral_const_mul _ _
      _ ≤ D * T⁻¹ := mul_le_mul_of_nonneg_left (Qc1 hT) hD
      _ = _ := by rw [div_eq_mul_inv]
  have hright : ‖∫ t in Set.Ioi T, f t‖ ≤ D / T := by
    calc
      _ ≤ ∫ t in Set.Ioi T, D * (1 + t ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le hmajor.restrict (Filter.Eventually.of_forall hbound)
      _ = D * ∫ t in Set.Ioi T, (1 + t ^ 2)⁻¹ := integral_const_mul _ _
      _ ≤ D * T⁻¹ := mul_le_mul_of_nonneg_left (QbK hT) hD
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
theorem Qfk (P Q F : ℝ → ℂ)
    {x δ T U V W : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : 0 < T) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hP : ∀ t, ‖P t‖ ≤ U) (hQ : ∀ t, ‖Q t‖ ≤ V) (hF : ∀ t, ‖F t‖ ≤ W)
    (hint : Integrable (fun t : ℝ => P t * Q t * F t *
      Qao x δ (1 + (t : ℂ) * Complex.I))) :
    ‖∫ t : ℝ, P t * Q t * F t *
      Qao x δ (1 + (t : ℂ) * Complex.I)‖ ≤
      ‖∫ t in -T..T, P t * Q t * F t *
        Qao x δ (1 + (t : ℂ) * Complex.I)‖ +
        40 * x * U * V * W / (δ * T) := by
  refine (Qdh _ hint hT
    (show 0 ≤ U * V * W * (20 * x / δ) by positivity) ?_).trans_eq ?_
  · intro t
    rw [norm_mul, norm_mul, norm_mul]
    calc
      _ ≤ U * V * W * (20 * x / (δ * (1 + t ^ 2))) := by
        exact mul_le_mul
          (mul_le_mul (mul_le_mul (hP t) (hQ t) (norm_nonneg _) hU)
            (hF t) (norm_nonneg _) (mul_nonneg hU hV))
          (QdS hx hδ hδ1 t) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hU hV) hW)
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  · congr 1
    ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qdo (a f : ℕ → ℂ) {c : ℝ} (hc : 0 ≤ c)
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
lemma QeI (a b f : ℕ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ n, ‖a n‖ ≤ c * ArithmeticFunction.vonMangoldt n)
    (hb : ∀ n, ‖b n‖ ≤ ArithmeticFunction.vonMangoldt n) (hf : OneBounded f) (n : ℕ) :
    ‖(LSeries.convolution a (LSeries.convolution b f)) n‖ ≤ c * (Real.log (n : ℝ)) ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hnpos)
  have hinner (m : ℕ) : ‖(LSeries.convolution b f) m‖ ≤ Real.log (m : ℝ) := by
    simpa only [one_mul] using Qdo b f (c := 1)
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
lemma QeE (N : ℕ) :
    (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) = Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring
lemma QeF (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, (Real.log (N : ℝ) - Real.log (n : ℝ))) ≤ N := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, QeE]
  have hst := Stirling.le_log_factorial_stirling (Nat.ne_zero_of_lt hN)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlogpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  simp only [Nat.add_sub_cancel] at *
  linarith
lemma Qdm (f : ℕ → ℂ) (hf : OneBounded f)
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
  apply (sum_le_sum ?_).trans (QeF N hN)
  intro n hn
  have hn' := mem_Icc.mp hn
  have hlog : 0 ≤ Real.log (N : ℝ) - Real.log (n : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  exact mul_le_of_le_one_left hlog (hf n hn'.1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qda {N p : ℕ} (hp : 0 < p) (hpN : 2 * p ≤ N) :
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QbL (a b : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (LSeries.convolution a b) n) =
      ∑ p ∈ Icc 1 N, a p * ∑ m ∈ Icc 1 (N / p), b m := by
  simp_rw [LSeries.convolution_def]
  rw [Qa7 (fun p m => a p * b m) N,
    Qa2 (fun p m => a p * b m) N]
  exact sum_congr rfl (fun p _ => (mul_sum _ _ _).symm)
lemma Qde (P : Finset ℕ) (a b : ℕ → ℂ) (N : ℕ)
    (hP : P ⊆ Icc 1 N) :
    (∑ n ∈ Icc 1 N, (LSeries.convolution (Qar P a) b) n) =
      ∑ p ∈ P, a p * ∑ m ∈ Icc 1 (N / p), b m := by
  rw [QbL]
  rw [← sum_subset hP (fun p _ hp => by simp [Qar, hp])]
  apply sum_congr rfl
  intro p hp
  simp [Qar, hp]
lemma QeC (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ) :
    OneBounded (Qak f N) := by
  intro n hn
  unfold Qak
  split_ifs
  · exact hf n hn
  · simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex MeasureTheory
open _root_.Erdos970 (QaL Qal)
open scoped Classical
lemma Qff (G : ℂ → ℂ) :
    ‖Qal G 1‖ ≤ ‖∫ t : ℝ, G (1 + (t : ℂ) * I)‖ := by
  have hnorm : ‖(1 / (2 * Real.pi * I) : ℂ)‖ ≤ 1 := by
    have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    simp only [norm_div, norm_one, norm_mul, norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
    exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr hp
  simp only [Qal, QaL, smul_eq_mul, norm_mul, norm_I,
    one_mul, Complex.ofReal_one]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg (∫ t : ℝ, G (1 + (t : ℂ) * I)))
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QfB (N : ℕ) :
    ∀ n : ℕ, (N : ℝ) + 1 / 2 ≠ (n : ℝ) := by
  intro n he
  have hh : (2 : ℝ) * (N : ℝ) + 1 = 2 * (n : ℝ) := by linarith
  have hn : 2 * N + 1 = 2 * n := by exact_mod_cast hh
  omega
lemma QfA (N : ℕ) :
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
lemma QbG {y : ℝ} (hy : Real.log 2 ≤ y) :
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
lemma QcQ {y Y : ℝ} (hyY : y ≤ Y) :
    halaszBandIndex y ≤ halaszBandIndex Y := by
  apply Nat.log_mono_right
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right hyY (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
noncomputable def QaN (P : Finset ℕ) (X : ℝ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p : ℕ => halaszBandIndex (Real.log (X / p)) = j)
lemma Qec (P : Finset ℕ) {X : ℝ} {j p : ℕ}
    (hP : ∀ p ∈ P, Real.log 2 ≤ Real.log (X / p))
    (hp : p ∈ QaN P X j) :
    halaszBandScale j ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * halaszBandScale j := by
  obtain ⟨hpP, hpj⟩ := mem_filter.mp hp
  simpa only [hpj] using QbG (hP p hpP)
theorem Qed (P : Finset ℕ) {X Y : ℝ}
    (hP : ∀ p ∈ P, Real.log (X / p) ≤ Y) (a : ℕ → ℂ) :
    (∑ p ∈ P, a p) =
      ∑ j ∈ range (halaszBandIndex Y + 1), ∑ p ∈ QaN P X j, a p := by
  symm
  apply sum_fiberwise_of_maps_to
  intro p hp
  exact mem_range.mpr (Nat.lt_succ_of_le (QcQ (hP p hp)))
lemma QcX (j : ℕ) : Real.log 2 ≤ halaszBandScale j := by
  have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  simpa only [mul_one, halaszBandScale] using
    mul_le_mul_of_nonneg_left hp (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QcY (J : ℕ) :
    (∑ j ∈ range J, halaszBandScale j) = Real.log 2 * ((2 : ℝ) ^ J - 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [sum_range_succ, ih]
      simp only [halaszBandScale, pow_succ]
      ring
lemma QbH (J : ℕ) :
    (∑ j ∈ range J, halaszBandScale j) ≤ halaszBandScale J := by
  rw [QcY]
  dsimp [halaszBandScale]
  have htwo := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  nlinarith
lemma QcR (J : ℕ) :
    (∑ j ∈ range J, (halaszBandScale j)⁻¹) =
      (2 / Real.log 2) * (1 - ((2 : ℝ)⁻¹) ^ J) := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [sum_range_succ, ih]
      simp only [halaszBandScale, mul_inv_rev, inv_pow, pow_succ]
      ring
lemma QcS (J : ℕ) :
    (∑ j ∈ range J, (halaszBandScale j)⁻¹) ≤ 2 / Real.log 2 := by
  rw [QcR]
  have htwo : 0 ≤ 2 / Real.log 2 := by positivity
  have hp : 0 ≤ ((2 : ℝ)⁻¹) ^ J := by positivity
  nlinarith
lemma QcU {A : ℝ} (_hA : 0 ≤ A) (J k : ℕ) (hk : k ≤ J) :
    (∑ j ∈ range J, min A (halaszBandScale j)) ≤
      halaszBandScale k + (J - k : ℕ) * A := by
  rw [← sum_range_add_sum_Ico _ hk]
  have hfirst : (∑ j ∈ range k, min A (halaszBandScale j)) ≤ halaszBandScale k :=
    (sum_le_sum (fun j _ => min_le_right _ _)).trans (QbH k)
  have hlast : (∑ j ∈ Ico k J, min A (halaszBandScale j)) ≤ (J - k : ℕ) * A := by
    apply (sum_le_sum (fun j _ => min_le_left _ _)).trans_eq
    simp
  exact add_le_add hfirst hlast
theorem QcW : ∃ C : ℝ, 0 < C ∧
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
      have hs := QcU hA J (J - r) (Nat.sub_le _ _)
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
noncomputable def QaK (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, c n
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def QaA (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) / n else 0
lemma Qeo (x : ℝ) :
    QaK QaA x =
      ∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p := by
  have he : Icc 0 ⌊x⌋₊ = Iic ⌊x⌋₊ := by ext n; simp
  simp only [QaK, he, sievePrimesUpTo, QaA, sum_filter]
lemma Qen (f : ℝ → ℝ) {a b : ℝ} :
    (∑ p ∈ mrtPrimeBand a b, f p * (Real.log (p : ℝ) / p)) =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * QaA n := by
  have he : mrtPrimeBand a b = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext n
    simp only [mrtPrimeBand, sievePrimesUpTo, mem_sdiff, mem_filter, mem_Iic, mem_Ioc]
    by_cases hn : n.Prime <;> simp [hn, not_le, and_comm]
  rw [he, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : n.Prime <;> simp [QaA, hn]
theorem Qej (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ p ∈ mrtPrimeBand a b, f p * (Real.log (p : ℝ) / p)) -
        (∫ t in a..b, f t / t) =
      f b * (QaK QaA b - Real.log b) -
      f a * (QaK QaA a - Real.log a) -
      ∫ t in a..b, deriv f t *
        (QaK QaA t - Real.log t) := by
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
      (fun t => deriv f t * QaK QaA t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc QaA ha.le hdf.integrableOn_Icc
  have hAbel := sum_mul_eq_sub_sub_integral_mul QaA ha.le hab hf
    hdf.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab, ← Qen f] at hAbel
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
      (QaK QaA t - Real.log t)) =
      (∫ t in a..b, deriv f t * QaK QaA t) -
      ∫ t in a..b, deriv f t * Real.log t := by
    simp only [mul_sub]
    exact intervalIntegral.integral_sub hsum hdmain
  rw [herr, hAbel]
  dsimp [QaK] at *
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
noncomputable def Qay (X x : ℝ) : ℝ :=
  (Real.log X - Real.log x)⁻¹
lemma QaS {X x : ℝ} (hx : 0 < x) (hxX : x < X) :
    0 < Real.log X - Real.log x := sub_pos.mpr (Real.log_lt_log hx hxX)
lemma Qbk {X x : ℝ} (hx : 0 < x) (hxX : x < X) :
    HasDerivAt (Qay X)
      (x⁻¹ / (Real.log X - Real.log x) ^ 2) x := by
  have hg := (hasDerivAt_const x (Real.log X)).sub (Real.hasDerivAt_log hx.ne')
  have hd := hg.inv (ne_of_gt (QaS hx hxX))
  convert! hd using 1
  · simp only [Pi.sub_apply, zero_sub, neg_neg]
lemma Qc8 {X x : ℝ} (hx : 0 < x) (hxX : x < X) :
    HasDerivAt (fun y => -Real.log (Real.log X - Real.log y))
      (Qay X x / x) x := by
  have hg := (hasDerivAt_const x (Real.log X)).sub (Real.hasDerivAt_log hx.ne')
  have hd := ((Real.hasDerivAt_log (ne_of_gt (QaS hx hxX))).comp x hg).neg
  convert! hd using 1
  · simp only [zero_sub, Qay]
    ring
lemma Qc4 {X a b : ℝ} (ha : 0 < a)
    (hbX : b < X) : ContinuousOn (deriv (Qay X)) (Set.Icc a b) := by
  have hxn (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
  have hgap (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log X - Real.log x ≠ 0 :=
    (QaS (ha.trans_le hx.1) (hx.2.trans_lt hbX)).ne'
  have hlog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
  apply ContinuousOn.congr (f := fun x => x⁻¹ / (Real.log X - Real.log x) ^ 2)
  · exact (continuousOn_id.inv₀ hxn).div
      ((continuousOn_const.sub hlog).pow 2) (fun x hx => pow_ne_zero 2 (hgap x hx))
  · intro x hx
    exact (Qbk (ha.trans_le hx.1) (hx.2.trans_lt hbX)).deriv
lemma Qc5 {X a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbX : b < X) :
    (∫ t in a..b, Qay X t / t) =
      Real.log (Real.log X - Real.log a) - Real.log (Real.log X - Real.log b) := by
  have hf : ContinuousOn (fun t => Qay X t / t) (Set.Icc a b) := by
    have hxn (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
    have hgap (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log X - Real.log x ≠ 0 :=
      (QaS (ha.trans_le hx.1) (hx.2.trans_lt hbX)).ne'
    have hlog : ContinuousOn Real.log (Set.Icc a b) :=
      fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
    exact ((continuousOn_const.sub hlog).inv₀ hgap).div continuousOn_id hxn
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => Qc8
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
lemma Qc6 {X a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbX : b < X) :
    (∑ p ∈ mrtPrimeBand a b,
      Qay X p * (Real.log (p : ℝ) / p)) ≤
      Real.log (Real.log X - Real.log a) - Real.log (Real.log X - Real.log b) +
        2 * Qad * Qay X b := by
  let w := Qay X
  let E := fun x => QaK QaA x - Real.log x
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hxpos (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := ha0.trans_le hx.1
  have hxX (x : ℝ) (hx : x ∈ Set.Icc a b) : x < X := hx.2.trans_lt hbX
  have hwpos (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 ≤ w x :=
    inv_nonneg.mpr (QaS (hxpos x hx) (hxX x hx)).le
  have hE (x : ℝ) (hx : x ∈ Set.Icc a b) : |E x| ≤ Qad := by
    dsimp [E]
    rw [Qeo]
    exact Qa5 (ha.trans hx.1)
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt w (deriv w x) x :=
    (Qbk (hxpos x hx) (hxX x hx)).differentiableAt.hasDerivAt
  have hdc : ContinuousOn (deriv w) (Set.Icc a b) :=
    Qc4 ha0 hbX
  have hdi : IntervalIntegrable (deriv w) volume a b := hdc.intervalIntegrable_of_Icc hab
  have hint : (∫ x in a..b, deriv w x) = w b - w a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (by simpa [Set.uIcc_of_le hab] using hx)) hdi
  have hi : |∫ x in a..b, deriv w x * E x| ≤ Qad * (w b - w a) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun x => deriv w x * E x) (g := fun x => Qad * deriv w x) hab
      (Filter.Eventually.of_forall (fun x hx => by
        have hxi : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
        have hd0 : 0 ≤ deriv w x := by
          rw [(Qbk (hxpos x hxi) (hxX x hxi)).deriv]
          exact div_nonneg (inv_nonneg.mpr (hxpos x hxi).le) (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd0]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hE x hxi) hd0))
      (hdi.const_mul Qad)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, hint] at hb
    exact hb
  have hAbel := Qej a b ha0 hab w
    (fun x hx => (hd x hx).differentiableAt) hdc
  rw [Qc5 ha0 hab hbX] at hAbel
  change _ = w b * E b - w a * E a - _ at hAbel
  have heb := mul_le_mul_of_nonneg_left (abs_le.mp (hE b ⟨hab, le_rfl⟩)).2
    (hwpos b ⟨hab, le_rfl⟩)
  have hea := mul_le_mul_of_nonneg_left (abs_le.mp (hE a ⟨le_rfl, hab⟩)).1
    (hwpos a ⟨le_rfl, hab⟩)
  have hilow := (abs_le.mp hi).1
  dsimp [w] at *
  linarith
theorem Qc7 {X L : ℝ} (hL : 1 ≤ L) (hLX : L ≤ X / 2) :
    (∑ p ∈ mrtPrimeBand L (X / 2),
      Real.log (p : ℝ) / ((p : ℝ) * Real.log (X / p))) ≤
      Real.log (Real.log X) - Real.log (Real.log 2) +
        2 * Qad / Real.log 2 := by
  have hX : 2 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hhX : X / 2 < X := by linarith
  have he : Real.log X - Real.log (X / 2) = Real.log 2 := by
    rw [Real.log_div hX0.ne' (by norm_num)]
    ring
  have hgap := QaS hL0 (lt_of_le_of_lt hLX hhX)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hmain := Real.log_le_log hgap (show Real.log X - Real.log L ≤ Real.log X by linarith)
  have hb := Qc6 hL hLX hhX
  have hsum : (∑ p ∈ mrtPrimeBand L (X / 2),
      Real.log (p : ℝ) / ((p : ℝ) * Real.log (X / p))) =
      ∑ p ∈ mrtPrimeBand L (X / 2),
        Qay X p * (Real.log (p : ℝ) / p) := by
    apply sum_congr rfl
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (QaC hp).pos
    rw [Real.log_div hX0.ne' hp0.ne', Qay]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hsum]
  dsimp [Qay]
  simp only [Qay, he, ← div_eq_mul_inv] at hb
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def QaD : ℝ :=
  -Real.log (Real.log 2) + 2 * Qad / Real.log 2
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qdb (B : ℝ) :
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
lemma QeD {N : ℕ} (hN : 2 ≤ N)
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
lemma QdO {N m : ℕ} {C H : ℝ}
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
lemma QbN (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ) (t : ℝ) :
    0 ≤ squaredDistance f (Qab t) N := by
  unfold squaredDistance
  apply sum_nonneg
  intro p hp
  apply div_nonneg _ (Nat.cast_nonneg _)
  have hprime : p.Prime := (mem_filter.mp hp).2
  have hn : ‖f p * star (Qab t p)‖ ≤ 1 := by
    simpa only [norm_mul, norm_star, QaT, mul_one] using hf p hprime.pos
  exact sub_nonneg.mpr ((Complex.re_le_norm _).trans hn)
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def fromPrimePowers (F : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  n.factorization.prod F
@[simp] theorem QbE (F : ℕ → ℕ → ℂ) : fromPrimePowers F 1 = 1 := by
  simp [fromPrimePowers]
theorem Qbh (F : ℕ → ℕ → ℂ) :
    Multiplicative (fromPrimePowers F) := by
  intro m n hm hn hcop
  unfold fromPrimePowers
  rw [Nat.factorization_mul hm.ne' hn.ne']
  apply Finsupp.prod_add_index_of_disjoint
  simpa only [Nat.support_factorization] using hcop.disjoint_primeFactors
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QcG (F : ℕ → ℕ → ℂ)
    (hF : ∀ p, F p 0 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    fromPrimePowers F (p ^ k) = F p k := by
  unfold fromPrimePowers
  rw [hp.factorization_pow]
  exact Finsupp.prod_single_index (hF p)
noncomputable def mrtArithmetic (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else f n, by simp⟩
@[simp] lemma QaJ (f : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    mrtArithmetic f n = f n := if_neg hn.ne'
lemma Qbc (f : ℕ → ℂ) (hf : Multiplicative f)
    (h1 : f 1 = 1) : (mrtArithmetic f).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [h1], ?_⟩
  intro m n hm hn hcop
  simp only [QaJ _ (Nat.pos_of_ne_zero hm),
    QaJ _ (Nat.pos_of_ne_zero hn),
    QaJ _ (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))]
  exact hf m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hcop
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped ComplexConjugate
lemma Qb1 {n N : ℕ} (hn : n ≤ N) : primesUpTo n ⊆ primesUpTo N := by
  intro p hp
  obtain ⟨hp, hprime⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hp; omega), hprime⟩
theorem Qc9 : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (f : ℕ → ℂ), OneBounded f → ∀ (n N : ℕ), 2 ≤ n → n ≤ N → N ≤ n ^ 3 →
    ∀ t : ℝ, squaredDistance f (Qab t) N ≤
      squaredDistance f (Qab t) n + K := by
  obtain ⟨C, hC⟩ := QbB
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
  rw [QbA] at hmN hmn
  have hmass : (∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
      (∑ p ∈ primesUpTo n, (1 : ℝ) / p) ≤ Real.log 3 + 2 * |C| := by
    have ha := (abs_le.mp hmN).2
    have hb := (abs_le.mp hmn).1
    linarith [le_abs_self C]
  let P := primesUpTo N \ primesUpTo n
  have hsub := Qb1 hnN
  have hterm (p : ℕ) (hp : p ∈ P) :
      (1 - (f p * conj (Qab t p)).re) / (p : ℝ) ≤ 2 * (1 / (p : ℝ)) := by
    have hprime : p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2
    have hnrm : ‖f p * conj (Qab t p)‖ ≤ 1 := by
      simpa only [norm_mul, norm_conj, QaT, mul_one] using hf p hprime.pos
    have hre := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hnrm)
    have hnum : 1 - (f p * conj (Qab t p)).re ≤ 2 := by linarith
    simpa only [mul_one_div] using div_le_div_of_nonneg_right hnum (Nat.cast_nonneg p)
  have hs := sum_le_sum (fun p hp => hterm p hp)
  rw [← mul_sum] at hs
  have heDist := sum_sdiff hsub (f := fun p : ℕ =>
    (1 - (f p * conj (Qab t p)).re) / (p : ℝ))
  have heMass := sum_sdiff hsub (f := fun p : ℕ => (1 : ℝ) / p)
  change (∑ p ∈ P, (1 - (f p * conj (Qab t p)).re) / (p : ℝ)) +
    squaredDistance f (Qab t) n = squaredDistance f (Qab t) N at heDist
  change (∑ p ∈ P, (1 : ℝ) / p) + (∑ p ∈ primesUpTo n, (1 : ℝ) / p) =
    (∑ p ∈ primesUpTo N, (1 : ℝ) / p) at heMass
  dsimp [K]
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped ComplexConjugate
lemma QeJ (t u : ℝ) (n : ℕ) :
    Qab (t + u) n = Qab t n * Qab u n := by
  simp only [Qab, add_mul, Complex.ofReal_add, Complex.exp_add]
lemma Qca (t : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Qab t (a * b) = Qab t a * Qab t b := by
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  simp only [Qab, Nat.cast_mul, Real.log_mul har.ne' hbr.ne',
    mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
noncomputable def Qaf (f : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  f n * conj (Qab t n)
lemma Qbq (f : ℕ → ℂ) (hf : f 1 = 1) (t : ℝ) :
    Qaf f t 1 = 1 := by simp [Qaf, Qab, hf]
lemma QeM (f : ℕ → ℂ)
    (hf : ∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b)
    (t : ℝ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Qaf f t (a * b) = Qaf f t a * Qaf f t b := by
  simp only [Qaf, hf a b ha hb, Qca t ha hb, map_mul]
  ring
lemma Qcb (f : ℕ → ℂ) (hf : OneBounded f) (t : ℝ) :
    OneBounded (Qaf f t) := by
  intro n hn
  simpa only [Qaf, norm_mul, norm_conj, QaT, mul_one]
    using hf n hn
lemma QeK (f : ℕ → ℂ) (t u : ℝ) (N : ℕ) :
    squaredDistance (Qaf f t) (Qab u) N =
      squaredDistance f (Qab (t + u)) N := by
  unfold squaredDistance
  apply sum_congr rfl
  intro p _
  simp only [Qaf, QeJ, map_mul, mul_assoc]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped ComplexConjugate
lemma QeN (f : ℕ → ℂ) (hf : Multiplicative f) (t : ℝ) :
    Multiplicative (Qaf f t) := by
  intro a b ha hb hab
  simp only [Qaf, hf a b ha hb hab, Qca t ha hb, map_mul]
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped ComplexConjugate Classical
noncomputable def Qan (F : ℕ → ℂ) (Q : Finset ℕ)
    (n : ℕ) : ℂ := F n * (mrtPrimeMask Q n : ℂ)
lemma Qcm (F : ℕ → ℂ) (hF : F 1 = 1)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    Qan F Q 1 = 1 := by
  simp only [Qan, hF, Qco Q hQ, Complex.ofReal_one, mul_one]
lemma QfH (F : ℕ → ℂ) (hF : Multiplicative F)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    Multiplicative (Qan F Q) := by
  intro m n hm hn hcop
  simp only [Qan, hF m n hm hn hcop,
    Qcn Q hQ, Complex.ofReal_mul]
  ring
lemma QfI (F : ℕ → ℂ) (hF : OneBounded F)
    (Q : Finset ℕ) : OneBounded (Qan F Q) := by
  intro n hn
  rw [Qan, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Qbx Q n).1]
  exact (mul_le_mul (hF n hn) (Qbx Q n).2
    (Qbx Q n).1 zero_le_one).trans_eq (mul_one 1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qgh (F : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range (n + 1), if i = 0 then 0 else F i) = ∑ i ∈ Icc 1 n, F i := by
  rw [Nat.range_succ_eq_Icc_zero,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp only [ite_true, zero_add]
  have he : Ioc 0 n = Icc 1 n := by ext i; simp only [mem_Ioc, mem_Icc]; omega
  rw [he]
  apply sum_congr rfl
  intro i hi
  rw [if_neg (by have := (mem_Icc.mp hi).1; omega)]
lemma Qgj (F : ℕ → ℂ) {m n : ℕ} (hmn : m < n) :
    (∑ i ∈ Ioc m n, F i / (i : ℂ)) =
      ((1 / (n : ℝ) : ℝ) : ℂ) * (∑ i ∈ Icc 1 n, F i) -
      ((1 / (m + 1 : ℕ) : ℝ) : ℂ) * (∑ i ∈ Icc 1 m, F i) -
      ∑ i ∈ Ioc m (n - 1),
        (((1 / (i + 1 : ℕ) : ℝ) : ℂ) - ((1 / (i : ℝ) : ℝ) : ℂ)) *
          (∑ j ∈ Icc 1 i, F j) := by
  have he := sum_Ioc_by_parts
    (fun i : ℕ => ((1 / (i : ℝ) : ℝ) : ℂ))
    (fun i : ℕ => if i = 0 then (0 : ℂ) else F i) hmn
  simp only [smul_eq_mul, Qgh] at he
  convert! he using 1
  apply sum_congr rfl
  intro i hi
  have hi0 : i ≠ 0 := by have := (mem_Ioc.mp hi).1; omega
  simp only [if_neg hi0, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast]
  ring
lemma Qgi {i : ℕ} (hi : 0 < i) :
    |1 / ((i + 1 : ℕ) : ℝ) - 1 / (i : ℝ)| * i =
      1 / ((i + 1 : ℕ) : ℝ) := by
  have hiR : (0 : ℝ) < i := by exact_mod_cast hi
  have hle : 1 / ((i + 1 : ℕ) : ℝ) ≤ 1 / (i : ℝ) :=
    one_div_le_one_div_of_le hiR (by norm_num)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  push_cast
  field_simp
  ring
theorem Qgs (F : ℕ → ℂ) {m n : ℕ}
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
        rw [mul_left_comm, Qgi hi0]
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
  rw [Qgj F hmn']
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ (A + A) + 3 * A :=
      add_le_add ((norm_sub_le _ _).trans (add_le_add htop hbot)) hsum
    _ = 5 * A := by ring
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
lemma Qbz (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogQ : 1 ≤ Real.log Q) :
    2 ≤ mrtBandLower P Q j ∧ mrtBandLower P Q j ≤ mrtBandUpper Q j := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp0 : 0 < P := by linarith
  have hq0 : 0 < Q := hp0.trans_le hPQ
  have hlp : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hlpq : Real.log P ≤ Real.log Q := Real.log_le_log hp0 hPQ
  have hc : 1 ≤ (j : ℝ) ^ (4 * j) * Real.log Q ^ (j - 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj1) (one_le_pow₀ hlogQ)
  constructor
  · calc
      2 ≤ P := hP
      _ = Real.exp (Real.log P) := (Real.exp_log hp0).symm
      _ ≤ mrtBandLower P Q j := by
        apply Real.exp_le_exp.mpr
        nlinarith
  · apply Real.exp_le_exp.mpr
    have hpow : (Real.log Q) ^ j = (Real.log Q) ^ (j - 1) * Real.log Q := by
      rw [← pow_succ]
      congr 1
      omega
    calc
      (j : ℝ) ^ (4 * j) * Real.log Q ^ (j - 1) * Real.log P ≤
          (j : ℝ) ^ (4 * j) * Real.log Q ^ (j - 1) * Real.log Q :=
        mul_le_mul_of_nonneg_left hlpq (by positivity)
      _ = (j : ℝ) ^ (4 * j) * Real.log Q ^ j := by rw [hpow]; ring
      _ ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hj1 (by omega)) (by positivity)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qfs (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 2 * x := by
  have hh := Real.pow_div_factorial_le_exp (Real.log x) (Real.log_nonneg hx) 2
  norm_num at hh
  rw [Real.exp_log (zero_lt_one.trans_le hx)] at hh
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open scoped ComplexConjugate
lemma Qdk (u : ℝ) (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ u ^ 2 ∧ |Real.log (1 + u)| ≤ 3 / 2 * |u| := by
  have hp : 0 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hn : ‖(u : ℂ)‖ ≤ 1 / 2 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hu
  have he : Complex.log (1 + (u : ℂ)) = (Real.log (1 + u) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log hp]
  have hfirst := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hn (by norm_num))
  have hsecond := Complex.norm_log_one_add_half_le_self hn
  rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs] at hfirst
  rw [he, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at hsecond
  refine ⟨hfirst.trans ?_, hsecond⟩
  have hi : (1 - |u|)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - |u|)).mpr
    linarith
  rw [sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg u)]
lemma QdX (t u : ℝ) (hu : |u| ≤ 1 / 2)
    (htu : |t * u| ≤ 1 / 2) :
    ‖Complex.exp (((-t * Real.log (1 + u) : ℝ) : ℂ) * Complex.I) - 1 -
        (((-t * u : ℝ) : ℂ) * Complex.I)‖ ≤ 4 * (t ^ 2 + |t|) * u ^ 2 := by
  obtain ⟨hlog, hsize⟩ := Qdk u hu
  let a : ℝ := -t * Real.log (1 + u)
  let b : ℝ := -t * u
  have ha : |a| ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hsize (abs_nonneg t)
    rw [abs_mul] at htu
    dsimp [a]
    rw [abs_mul, abs_neg]
    nlinarith
  have hcn : ‖(a : ℂ) * Complex.I‖ ≤ 1 := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] using ha
  have hexp := Complex.norm_exp_sub_one_sub_id_le hcn
  have hab : |a - b| ≤ |t| * u ^ 2 := by
    have he : a - b = -t * (Real.log (1 + u) - u) := by dsimp [a, b]; ring
    rw [he, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hlog (abs_nonneg t)
  have ha2 : a ^ 2 ≤ 9 / 4 * t ^ 2 * u ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg (Real.log (1 + u))) hsize 2
    rw [sq_abs, mul_pow, sq_abs] at hh
    have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg t)
    dsimp [a]
    nlinarith
  have hsplit : Complex.exp ((a : ℂ) * Complex.I) - 1 - (b : ℂ) * Complex.I =
      (Complex.exp ((a : ℂ) * Complex.I) - 1 - (a : ℂ) * Complex.I) +
        ((a - b : ℝ) : ℂ) * Complex.I := by push_cast; ring
  change ‖Complex.exp ((a : ℂ) * Complex.I) - 1 - (b : ℂ) * Complex.I‖ ≤ _
  rw [hsplit]
  apply (norm_add_le _ _).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    sq_abs] at hexp ⊢
  have hn : 0 ≤ |t| * u ^ 2 := by positivity
  have hn2 : 0 ≤ t ^ 2 * u ^ 2 := by positivity
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Finset
noncomputable def Qaa (t x : ℝ) : ℂ :=
  Complex.exp (((-t * Real.log x : ℝ) : ℂ) * Complex.I)
@[simp] lemma Qa4 (t x : ℝ) : ‖Qaa t x‖ = 1 := by
  simp [Qaa, Complex.norm_exp, Complex.mul_re]
lemma Qd2 (t x y : ℝ) (hx : 0 < x) (hxy : 0 < x + y) :
    Qaa t (x + y) = Qaa t x *
      Complex.exp (((-t * Real.log (1 + y / x) : ℝ) : ℂ) * Complex.I) := by
  have he : x + y = x * (1 + y / x) := by field_simp
  have hp : 0 < 1 + y / x := by rw [← mul_pos_iff_of_pos_left hx, ← he]; exact hxy
  rw [Qaa, he, Real.log_mul hx.ne' hp.ne', mul_add,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl
lemma Qd3 (t x y : ℝ) (hx : 1 ≤ x)
    (ht : |t| ≤ x) (hy : |y| ≤ 1 / 2) :
    ‖Qaa t (x + y) -
      Qaa t x * (1 + (((-t * (y / x) : ℝ) : ℂ) * Complex.I))‖ ≤
      (t ^ 2 + |t|) / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hxy : 0 < x + y := by linarith [(abs_le.mp hy).1]
  have hratio : |y / x| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hx0]
    apply (div_le_iff₀ hx0).mpr
    linarith
  have htratio : |t * (y / x)| ≤ 1 / 2 := by
    rw [abs_mul, abs_div, abs_of_pos hx0]
    calc
      _ ≤ x * ((1 / 2) / x) := mul_le_mul ht
        (div_le_div_of_nonneg_right hy hx0.le) (by positivity) hx0.le
      _ = 1 / 2 := by field_simp
  have hh := QdX t (y / x) hratio htratio
  have he : Qaa t (x + y) -
      Qaa t x * (1 + (((-t * (y / x) : ℝ) : ℂ) * Complex.I)) =
      Qaa t x *
        (Complex.exp (((-t * Real.log (1 + y / x) : ℝ) : ℂ) * Complex.I) - 1 -
          (((-t * (y / x) : ℝ) : ℂ) * Complex.I)) := by
    rw [Qd2 t x y hx0 hxy]
    ring
  rw [he, norm_mul, Qa4, one_mul]
  apply hh.trans
  have hy2 : y ^ 2 ≤ 1 / 4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg y) hy 2
    norm_num [sq_abs] at hh
    exact hh
  rw [div_pow]
  calc
    _ ≤ 4 * (t ^ 2 + |t|) * ((1 / 4) / x ^ 2) := by gcongr
    _ = _ := by ring
lemma Qd4 (t x : ℝ) (hx : 1 ≤ x) (ht : |t| ≤ x) :
    ‖(∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Qaa t (x + y)) -
      Qaa t x‖ ≤ (t ^ 2 + |t|) / x ^ 2 := by
  let lin : ℝ → ℂ := fun y =>
    Qaa t x * (1 + (((-t * (y / x) : ℝ) : ℂ) * Complex.I))
  have hlin : Continuous lin := by dsimp [lin]; fun_prop
  have hf : ContinuousOn (fun y => Qaa t (x + y))
      (Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
    have hne : ∀ y ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ), x + y ≠ 0 := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num)] at hy
      have hp : 0 < x + y := by linarith [hy.1]
      exact hp.ne'
    unfold Qaa
    fun_prop (disch := assumption)
  have hli : (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), lin y) = Qaa t x := by
    dsimp [lin]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div, integral_id]
      norm_num
    · exact continuous_const.intervalIntegrable _ _
    · exact (by fun_prop : Continuous (fun y : ℝ =>
        (((-t * (y / x) : ℝ) : ℂ) * Complex.I))).intervalIntegrable _ _
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (f := fun y => Qaa t (x + y) - lin y)
    (C := (t ^ 2 + |t|) / x ^ 2) (fun y hy => by
      apply Qd3 t x y hx ht
      rw [Set.uIoc_of_le (by norm_num)] at hy
      exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
  rw [intervalIntegral.integral_sub hf.intervalIntegrable (hlin.intervalIntegrable _ _), hli] at hh
  norm_num at hh ⊢
  exact hh
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
lemma Qbp (t x : ℝ) (hx : 0 < x) :
    Qaa t x = (x : ℂ) ^ ((-t : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le]
  unfold Qaa
  congr 1
  push_cast
  ring
lemma QbW (t x : ℝ) (hx : 0 ≤ x) :
    (x : ℂ) ^ ((-t : ℂ) * Complex.I + 1) = (x : ℂ) * Qaa t x := by
  by_cases hx0 : x = 0
  · subst x
    simp only [Complex.ofReal_zero, zero_mul]
    apply Complex.zero_cpow
    intro h
    have hr := congrArg Complex.re h
    norm_num [Complex.mul_re] at hr
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    rw [Complex.cpow_add _ _ (by exact_mod_cast hx0), Complex.cpow_one,
      Qbp t x hxp, mul_comm]
lemma Qd6 (t a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ x in a..b, Qaa t x) =
      ((b : ℂ) * Qaa t b - (a : ℂ) * Qaa t a) /
        (1 + (-t : ℂ) * Complex.I) := by
  have he : (∫ x in a..b, Qaa t x) =
      ∫ x : ℝ in a..b, (x : ℂ) ^ ((-t : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    exact Qbp t x
      (lt_of_le_of_lt (le_min ha hb) hx.1)
  rw [he, integral_cpow (Or.inl (by norm_num [Complex.mul_re])),
    QbW t b hb,
    QbW t a ha, add_comm ((-t : ℂ) * Complex.I) 1]
lemma QaW (t a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (Qaa t) volume a b := by
  apply (intervalIntegral.intervalIntegrable_cpow' (r := (-t : ℂ) * Complex.I)
    (by norm_num [Complex.mul_re])).congr_uIoo
  intro x hx
  exact (Qbp t x
    (lt_of_le_of_lt (le_min ha hb) hx.1)).symm
lemma Qa3 (t a b : ℝ) :
    ‖∫ x in a..b, Qaa t x‖ ≤ |b - a| := by
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := 1) (f := Qaa t)
    (fun x _ => (Qa4 t x).le)
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Finset
lemma QdU (t : ℝ) (A N : ℕ) (hA : 1 ≤ A) (hAN : A ≤ N) :
    (∑ n ∈ Ioc A N, ∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2),
      Qaa t x) =
      ∫ x in ((A : ℝ) + 1 / 2)..((N : ℝ) + 1 / 2), Qaa t x := by
  induction N, hAN using Nat.le_induction with
  | base => simp
  | succ N hAN ih =>
    rw [sum_Ioc_succ_top hAN, ih]
    have he : ((N + 1 : ℕ) : ℝ) - 1 / 2 = (N : ℝ) + 1 / 2 := by push_cast; ring
    rw [he]
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact QaW t ((A : ℝ) + 1 / 2)
        ((N : ℝ) + 1 / 2) (by positivity) (by positivity)
    · exact QaW t ((N : ℝ) + 1 / 2)
        (((N + 1 : ℕ) : ℝ) + 1 / 2) (by positivity) (by positivity)
lemma QdT (t : ℝ) (A N : ℕ) (hA : 1 ≤ A)
    (hAN : A ≤ N) (ht : |t| ≤ (A : ℝ)) :
    ‖(∑ n ∈ Ioc A N, Qaa t n) -
      ∫ x in ((A : ℝ) + 1 / 2)..((N : ℝ) + 1 / 2), Qaa t x‖ ≤
      (t ^ 2 + |t|) / A := by
  rw [← QdU t A N hA hAN, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Ioc A N,
        ‖Qaa t n -
          ∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), Qaa t x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc A N, (t ^ 2 + |t|) / (n : ℝ) ^ 2 := by
      apply sum_le_sum
      intro n hn
      have hnA := (mem_Ioc.mp hn).1
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hA.trans hnA.le
      have htn : |t| ≤ (n : ℝ) := ht.trans (by exact_mod_cast hnA.le)
      have hh := Qd4 t n hn1 htn
      rw [intervalIntegral.integral_comp_add_left] at hh
      have he : (n : ℝ) + (-1 / 2) = (n : ℝ) - 1 / 2 := by ring
      rw [he] at hh
      simpa only [norm_sub_rev] using hh
    _ = (t ^ 2 + |t|) * ∑ n ∈ Ioc A N, ((n : ℝ) ^ 2)⁻¹ := by
      simp_rw [div_eq_mul_inv, mul_sum]
    _ ≤ (t ^ 2 + |t|) * ((A : ℝ)⁻¹ - (N : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (by omega : A ≠ 0) hAN) (by positivity)
    _ ≤ (t ^ 2 + |t|) / A := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
lemma QbY (t : ℝ) (N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, Qaa t n‖ ≤ N := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ‖Qaa t n‖ := norm_sum_le _ _
    _ = _ := by simp
theorem Qd7 (t : ℝ) (N : ℕ) :
    ‖(∑ n ∈ Ioc 0 N, Qaa t n) -
      ∫ x in (0 : ℝ)..(N : ℝ), Qaa t x‖ ≤ 8 * (1 + |t|) := by
  let A : ℕ := ⌈1 + |t|⌉₊
  have hAlo : 1 + |t| ≤ (A : ℝ) := Nat.le_ceil _
  have hAhi : (A : ℝ) < 2 + |t| := by
    have hh : (A : ℝ) < 1 + |t| + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hA1 : 1 ≤ A := by exact_mod_cast (show (1 : ℝ) ≤ A by linarith [abs_nonneg t])
  have hi (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :=
    QaW t a b ha hb
  have hb : ∀ M : ℕ,
      ‖(∑ n ∈ Ioc 0 M, Qaa t n) -
        ∫ x in (0 : ℝ)..(M : ℝ), Qaa t x‖ ≤ 2 * M := by
    intro M
    calc
      _ ≤ ‖∑ n ∈ Ioc 0 M, Qaa t n‖ +
          ‖∫ x in (0 : ℝ)..(M : ℝ), Qaa t x‖ := norm_sub_le _ _
      _ ≤ (M : ℝ) + M := add_le_add (QbY t M)
        (by simpa using Qa3 t 0 M)
      _ = _ := by ring
  by_cases hNA : N ≤ A
  · have hNr : (N : ℝ) ≤ A := by exact_mod_cast hNA
    exact (hb N).trans (by linarith [abs_nonneg t])
  · have hAN : A ≤ N := by omega
    have hs := sum_Ioc_consecutive (fun n : ℕ => Qaa t n)
      (Nat.zero_le A) hAN
    have hj := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 ((A : ℝ) + 1 / 2) (by norm_num) (by positivity))
      (hi ((A : ℝ) + 1 / 2) ((N : ℝ) + 1 / 2) (by positivity) (by positivity))
    have hk := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 N (by norm_num) (by positivity))
      (hi N ((N : ℝ) + 1 / 2) (by positivity) (by positivity))
    have he : (∑ n ∈ Ioc 0 N, Qaa t n) -
        ∫ x in (0 : ℝ)..(N : ℝ), Qaa t x =
        ((∑ n ∈ Ioc 0 A, Qaa t n) -
          ∫ x in (0 : ℝ)..((A : ℝ) + 1 / 2), Qaa t x) +
        ((∑ n ∈ Ioc A N, Qaa t n) -
          ∫ x in ((A : ℝ) + 1 / 2)..((N : ℝ) + 1 / 2), Qaa t x) +
        ∫ x in (N : ℝ)..((N : ℝ) + 1 / 2), Qaa t x := by
      rw [← hs]
      linear_combination hj - hk
    have hhead : ‖(∑ n ∈ Ioc 0 A, Qaa t n) -
        ∫ x in (0 : ℝ)..((A : ℝ) + 1 / 2), Qaa t x‖ ≤ 2 * A + 1 / 2 := by
      calc
        _ ≤ ‖∑ n ∈ Ioc 0 A, Qaa t n‖ +
            ‖∫ x in (0 : ℝ)..((A : ℝ) + 1 / 2), Qaa t x‖ := norm_sub_le _ _
        _ ≤ (A : ℝ) + ((A : ℝ) + 1 / 2) := add_le_add (QbY t A)
          (by
            have hh := Qa3 t 0 ((A : ℝ) + 1 / 2)
            rw [sub_zero, abs_of_nonneg (by positivity)] at hh
            exact hh)
        _ = _ := by ring
    have htail := QdT t A N hA1 hAN (by linarith)
    have hend : ‖∫ x in (N : ℝ)..((N : ℝ) + 1 / 2), Qaa t x‖ ≤ 1 / 2 := by
      simpa using Qa3 t N ((N : ℝ) + 1 / 2)
    have hratio : (t ^ 2 + |t|) / (A : ℝ) ≤ |t| := by
      apply (div_le_iff₀ (by exact_mod_cast (show 0 < A by omega))).mpr
      have hm := mul_le_mul_of_nonneg_left hAlo (abs_nonneg t)
      nlinarith [sq_abs t]
    rw [he]
    exact ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hhead htail)) hend)).trans
        (by linarith [abs_nonneg t])
theorem Qd8 (t x : ℝ) (hx : 0 ≤ x) :
    ‖(∑ n ∈ Icc 1 ⌊x⌋₊, Qaa t n) -
      (x : ℂ) * Qaa t x / (1 + (-t : ℂ) * Complex.I)‖ ≤
        9 * (1 + |t|) := by
  have hN : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hN' : x - (⌊x⌋₊ : ℝ) < 1 := by linarith [Nat.lt_floor_add_one x]
  have hj := intervalIntegral.integral_add_adjacent_intervals
    (QaW t 0 ⌊x⌋₊ (by norm_num) (by positivity))
    (QaW t ⌊x⌋₊ x (by positivity) hx)
  have he : (∑ n ∈ Icc 1 ⌊x⌋₊, Qaa t n) -
      ∫ y in (0 : ℝ)..x, Qaa t y =
      ((∑ n ∈ Icc 1 ⌊x⌋₊, Qaa t n) -
        ∫ y in (0 : ℝ)..(⌊x⌋₊ : ℝ), Qaa t y) -
      ∫ y in (⌊x⌋₊ : ℝ)..x, Qaa t y := by
    rw [← hj]
    ring
  have hset : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext n; simp; omega
  have hh := Qd7 t ⌊x⌋₊
  rw [← hset] at hh
  have ht : ‖∫ y in (⌊x⌋₊ : ℝ)..x, Qaa t y‖ ≤ 1 := by
    apply (Qa3 t ⌊x⌋₊ x).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hN)]
    exact hN'.le
  have h := ((norm_sub_le _ _).trans (add_le_add hh ht)).trans
    (show 8 * (1 + |t|) + 1 ≤ 9 * (1 + |t|) by linarith [abs_nonneg t])
  rw [← he, Qd6 t 0 x (by norm_num) hx] at h
  simpa using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaB (F : ℕ → ℂ) (p k : ℕ) : ℂ :=
  if k = 0 then 1 else F (p ^ k) - F (p ^ (k - 1))
noncomputable def Qac (F : ℕ → ℂ) : ℕ → ℂ :=
  fromPrimePowers (QaB F)
@[simp] lemma QcL (F : ℕ → ℂ) (p : ℕ) :
    QaB F p 0 = 1 := by simp [QaB]
lemma QcK (F : ℕ → ℂ) (p k : ℕ) :
    QaB F p (k + 1) = F (p ^ (k + 1)) - F (p ^ k) := by
  simp [QaB]
lemma Qbs (F : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Qac F (p ^ k) = QaB F p k :=
  QcG _ (QcL F) hp k
lemma Qe2 (F : ℕ → ℂ) (hF : F 1 = 1) (p k : ℕ) :
    (∑ i ∈ range (k + 1), QaB F p i) = F (p ^ k) := by
  induction k with
  | zero => simp [hF]
  | succ k ih =>
    rw [sum_range_succ, ih, QcK]
    ring
lemma Qe0 (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) :
    mrtArithmetic (Qac F) * mrtArithmetic (fun _ => 1) = mrtArithmetic F := by
  have hh : (mrtArithmetic (Qac F)).IsMultiplicative :=
    Qbc _ (Qbh _) (QbE _)
  have hu : (mrtArithmetic (fun _ => (1 : ℂ))).IsMultiplicative :=
    Qbc _ (fun _ _ _ _ _ => (one_mul (1 : ℂ)).symm) rfl
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (hh.mul hu)
    _ (Qbc F hF hF1)).mpr
  intro p k hp
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => mrtArithmetic (Qac F) a * mrtArithmetic (fun _ => 1) b),
    Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ i ∈ range (k + 1), QaB F p i := by
      apply sum_congr rfl
      intro i hi
      have hik : i ≤ k := by have := mem_range.mp hi; omega
      rw [QaJ _ (pow_pos hp.pos i), Nat.pow_div hik hp.pos,
        QaJ _ (pow_pos hp.pos (k - i)), mul_one,
        Qbs F hp]
    _ = _ := by rw [Qe2 F hF1,
      QaJ _ (pow_pos hp.pos k)]
lemma Qe1 (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) {n : ℕ} (hn : 0 < n) :
    F n = ∑ d ∈ n.divisors, Qac F d := by
  have he := congrArg (fun a : ArithmeticFunction ℂ => a n)
    (Qe0 F hF hF1)
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => mrtArithmetic (Qac F) a * mrtArithmetic (fun _ => 1) b),
    QaJ _ hn] at he
  rw [← he]
  apply sum_congr rfl
  intro d hd
  have hdn := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_dvd_of_pos hdn hn
  have hquot : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd0
  rw [QaJ _ hd0, QaJ _ hquot, mul_one]
lemma Qbr (F : ℕ → ℂ) (hF : OneBounded F)
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ‖QaB F p k‖ ≤ 2 := by
  rw [QaB, if_neg hk.ne']
  exact (norm_sub_le _ _).trans (by
    linarith [hF (p ^ k) (pow_pos hp.pos k), hF (p ^ (k - 1)) (pow_pos hp.pos _)])
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qaq (n : ℕ) : ℝ :=
  if IsPrimePow n then 2 * Real.log n else 0
lemma QcI (n : ℕ) : 0 ≤ Qaq n := by
  unfold Qaq
  split_ifs with h
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast h.one_lt.le))
  · exact le_rfl
lemma Qdj (n : ℕ) (hn : n ≠ 0) :
    Real.log n = ∑ p ∈ n.factorization.support, Real.log ((p ^ n.factorization p : ℕ) : ℝ) := by
  have he := Nat.prod_factorization_pow_eq_self hn
  calc
    _ = Real.log ((n.factorization.prod (fun p k => p ^ k) : ℕ) : ℝ) := by rw [he]
    _ = Real.log (∏ p ∈ n.factorization.support, ((p ^ n.factorization p : ℕ) : ℝ)) := by
      simp only [Finsupp.prod, Nat.cast_prod]
    _ = _ := Real.log_prod (fun p hp => by
      exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors
        (by simpa only [Nat.support_factorization] using hp)).ne_zero)
lemma Qe3 (F : ℕ → ℂ) (hF : OneBounded F) (n : ℕ) :
    ‖Qac F n‖ * Real.log n ≤
      ∑ d ∈ n.divisors, Qaq d * ‖Qac F (n / d)‖ := by
  by_cases hn : n = 0
  · subst n
    simp
  let S := n.factorization.support
  let v := fun p => p ^ n.factorization p
  have hp (p : ℕ) (h : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (by simpa only [S, Nat.support_factorization] using h)
  have hk (p : ℕ) (h : p ∈ S) : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
  have hpower (p : ℕ) (h : p ∈ S) : IsPrimePow (v p) :=
    ⟨p, n.factorization p, (hp p h).prime, hk p h, rfl⟩
  have hvpos (p : ℕ) (h : p ∈ S) : 0 < v p := pow_pos (hp p h).pos _
  have hnorm (p : ℕ) (h : p ∈ S) :
      ‖Qac F n‖ ≤ 2 * ‖Qac F (n / v p)‖ := by
    have hquot : 0 < n / v p := Nat.ordCompl_pos p hn
    have hcop := (Nat.coprime_ordCompl (hp p h) hn).pow_left (n.factorization p)
    have he := Qbh (QaB F)
      (v p) (n / v p) (hvpos p h) hquot hcop
    change Qac F (v p * (n / v p)) =
      Qac F (v p) * Qac F (n / v p) at he
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n p)] at he
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by rw [Qbs F (hp p h)];
          exact Qbr F hF (hp p h) (hk p h)) (norm_nonneg _)
  have hinj : Set.InjOn v (S : Set ℕ) := by
    intro p hpS q hqS he
    exact ((hp p hpS).pow_inj' (hp q hqS) (hk p hpS).ne' (hk q hqS).ne' he).1
  have hsub : S.image v ⊆ n.divisors.filter IsPrimePow := by
    intro d hd
    obtain ⟨p, hpS, rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.ordProj_dvd n p, hn⟩, hpower p hpS⟩
  calc
    _ = ∑ p ∈ S, ‖Qac F n‖ * Real.log (v p) := by
      rw [Qdj n hn, mul_sum]
    _ ≤ ∑ p ∈ S, Qaq (v p) * ‖Qac F (n / v p)‖ := by
      apply sum_le_sum
      intro p hpS
      rw [Qaq, if_pos (hpower p hpS)]
      have hl : 0 ≤ Real.log (v p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (hpower p hpS).one_lt.le)
      nlinarith [mul_le_mul_of_nonneg_right (hnorm p hpS) hl]
    _ = ∑ d ∈ S.image v, Qaq d * ‖Qac F (n / d)‖ :=
      (sum_image (f := fun d : ℕ => Qaq d * ‖Qac F (n / d)‖) hinj).symm
    _ ≤ ∑ d ∈ n.divisors.filter IsPrimePow,
        Qaq d * ‖Qac F (n / d)‖ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => mul_nonneg
        (QcI d) (norm_nonneg _))
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases hd : IsPrimePow d <;> simp [Qaq, hd]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qag : ℝ :=
  2 * Real.log 4 + 32 / Real.log 2
lemma Qdl (x : ℝ) (hx : 1 ≤ x) :
    Real.sqrt x * Real.log x ^ 2 ≤ 8 * x := by
  have hs1 : 1 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hx)
  have hh := Qfs (Real.sqrt x) hs1
  rw [Real.log_sqrt (by linarith : 0 ≤ x)] at hh
  have hm := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg x)
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x)]
lemma halasz_prime_power_log_term (N n : ℕ) (hN : 1 ≤ N)
    (hn : n ∈ Icc 1 N) :
    Qaq n ≤ (2 * Real.log N / Real.log 2) * ArithmeticFunction.vonMangoldt n := by
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hnpp : IsPrimePow n
  · have hn1 : n ≠ 1 := (ne_of_gt hnpp.one_lt)
    have hmin : 2 ≤ n.minFac := (Nat.minFac_prime hn1).two_le
    have hΛ : Real.log 2 ≤ ArithmeticFunction.vonMangoldt n := by
      rw [ArithmeticFunction.vonMangoldt_apply, if_pos hnpp]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hmin)
    have hln : Real.log (n : ℝ) ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1) (by exact_mod_cast (mem_Icc.mp hn).2)
    rw [Qaq, if_pos hnpp]
    have hh := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ 2 * Real.log N / Real.log 2 by positivity)
    have he : (2 * Real.log N / Real.log 2) * Real.log 2 = 2 * Real.log N := by field_simp
    rw [he] at hh
    linarith
  · rw [Qaq, if_neg hnpp]
    exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
lemma Qel (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, Qaq n) ≤ Qag * N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hset : Ioc 0 N = Icc 1 N := by ext n; simp only [mem_Ioc, mem_Icc]; omega
  have hsplit : (∑ n ∈ Icc 1 N, Qaq n) ≤
      2 * Chebyshev.theta N + (2 * Real.log N / Real.log 2) *
        (Chebyshev.psi N - Chebyshev.theta N) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.theta,
      Nat.floor_natCast, hset, mul_sum, mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    by_cases hp : n.Prime
    · simp [hp, Qaq, hp.prime.isPrimePow]
    · simpa only [hp, not_false_eq_true, ite_false, ite_true, zero_add] using
        halasz_prime_power_log_term N n hN hn
  have htheta := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (by positivity)
  have htail := Chebyshev.psi_sub_theta_le hNr
  have hsq := Qdl N hNr
  calc
    _ ≤ 2 * Chebyshev.theta N + (2 * Real.log N / Real.log 2) *
        (Chebyshev.psi N - Chebyshev.theta N) := hsplit
    _ ≤ 2 * (Real.log 4 * N) + (2 * Real.log N / Real.log 2) *
        (2 * Real.sqrt N * Real.log N) := by gcongr
    _ = 2 * (Real.log 4 * N) + (4 / Real.log 2) * (Real.sqrt N * Real.log N ^ 2) := by ring
    _ ≤ 2 * (Real.log 4 * N) + (4 / Real.log 2) * (8 * N) := by gcongr
    _ = _ := by unfold Qag; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped ComplexConjugate Classical
noncomputable def QaG (F : ℕ → ℂ) (t : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, ‖1 - F p * conj (Qab t p)‖ / p
lemma QdP {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1 - z‖ ^ 2 ≤ 2 * (1 - z.re) := by
  have hs : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im] at hs ⊢
  nlinarith
lemma Qb5 (F : ℕ → ℂ) (hF : OneBounded F)
    (t : ℝ) {N p : ℕ} (hp : p ∈ primesUpTo N) :
    ‖F p * conj (Qab t p)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj, QaT, mul_one]
  exact hF p (mem_filter.mp hp).2.pos
lemma Qdp (F : ℕ → ℂ) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (t : ℝ) (N : ℕ) :
    QaG (Qan F Q) t N =
      (∑ p ∈ (primesUpTo N).filter (fun p => p ∈ Q), (1 : ℝ) / p) +
      ∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),
        ‖1 - F p * conj (Qab t p)‖ / p := by
  unfold QaG
  rw [← sum_filter_add_sum_filter_not (primesUpTo N) (fun p => p ∈ Q)]
  congr 1 <;> apply sum_congr rfl
  · intro p hp
    obtain ⟨hpN, hpQ⟩ := mem_filter.mp hp
    rw [Qan, Qby Q hQ (mem_filter.mp hpN).2,
      if_pos hpQ]
    simp
  · intro p hp
    obtain ⟨hpN, hpQ⟩ := mem_filter.mp hp
    rw [Qan, Qby Q hQ (mem_filter.mp hpN).2,
      if_neg hpQ]
    simp
lemma QeZ (F : ℕ → ℂ) (hF : OneBounded F)
    (Q : Finset ℕ) (t : ℝ) (N : ℕ) :
    (∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),
      ‖1 - F p * conj (Qab t p)‖ / p) ^ 2 ≤
      2 * (∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q), (1 : ℝ) / p) *
        squaredDistance F (Qab t) N := by
  let S := (primesUpTo N).filter (fun p => p ∉ Q)
  have hdef (p : ℕ) (hp : p ∈ primesUpTo N) :
      0 ≤ 1 - (F p * conj (Qab t p)).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (Qb5 F hF t hp))
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun p => ‖1 - F p * conj (Qab t p)‖ / (p : ℝ))
    (f := fun p => (1 : ℝ) / p)
    (g := fun p => 2 * (1 - (F p * conj (Qab t p)).re) / p)
    (fun _ _ => by positivity)
    (fun p hp => div_nonneg (mul_nonneg (by norm_num) (hdef p (mem_filter.mp hp).1))
      (Nat.cast_nonneg p)) (fun p hp => ?_)
  · have hd : (∑ p ∈ S, (1 - (F p * conj (Qab t p)).re) / p) ≤
        squaredDistance F (Qab t) N := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp _
      exact div_nonneg (hdef p hp) (Nat.cast_nonneg p)
    have he : (∑ p ∈ S, 2 * (1 - (F p * conj (Qab t p)).re) / p) =
        2 * ∑ p ∈ S, (1 - (F p * conj (Qab t p)).re) / p := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    rw [he] at hh
    exact hh.trans (by
      have h := mul_le_mul_of_nonneg_left hd
        (show 0 ≤ 2 * ∑ p ∈ S, (1 : ℝ) / p by positivity)
      convert! h using 1
      ring)
  · have hsq := QdP (Qb5 F hF t (mem_filter.mp hp).1)
    rw [div_pow]
    apply (div_le_div_of_nonneg_right hsq (sq_nonneg (p : ℝ))).trans_eq
    ring
lemma QdI (L A B Z D : ℝ) (hL : 0 ≤ L)
    (hAB : A ≤ B)
    (hAhi : A ≤ 51 / 100 * L) (hBhi : B ≤ 101 / 100 * L)
    (hD : D ≤ L / 8) (hZsq : Z ^ 2 ≤ 2 * (B - A) * D) :
    A + Z ≤ 7 / 8 * L := by
  have hm := mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 2 * (B - A))
  have hprod : 0 ≤ (A - 51 / 100 * L) * (A - 99 / 100 * L) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  by_contra hh
  have hz : 7 / 8 * L - A < Z := by linarith
  have hz0 : 0 ≤ 7 / 8 * L - A := by linarith
  have hs := mul_self_lt_mul_self hz0 hz
  nlinarith
theorem QdM :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), OneBounded F →
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, squaredDistance F (Qab t) N ≤
        Real.log (Real.log N) / 8 →
      QaG (Qan F Q) t N ≤
        7 / 8 * Real.log (Real.log N) := by
  obtain ⟨C, hC⟩ := QbB
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := (Real.tendsto_log_atTop.comp hlog).eventually
    (eventually_ge_atTop (100 * |C|))
  filter_upwards [hlog.eventually (eventually_ge_atTop (4 : ℝ)), hll] with N hl hllN
  dsimp only [Function.comp_def] at hllN
  intro F hF Q hQ hcut t hD
  let L := Real.log (Real.log N)
  let A := ∑ p ∈ (primesUpTo N).filter (fun p => p ∈ Q), (1 : ℝ) / p
  let B := ∑ p ∈ primesUpTo N, (1 : ℝ) / p
  let Z := ∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),
    ‖1 - F p * conj (Qab t p)‖ / p
  have hL : 0 ≤ L := by dsimp [L]; linarith [abs_nonneg C]
  have hCsmall : C ≤ L / 100 := by dsimp [L]; linarith [le_abs_self C]
  have hN1 : 1 < (N : ℝ) := (Real.log_pos_iff (Nat.cast_nonneg N)).mp (by linarith)
  have hN2 : (2 : ℝ) ≤ N := by
    have : 2 ≤ N := by exact_mod_cast hN1
    exact_mod_cast this
  have hB : B ≤ 101 / 100 * L := by
    have hh := (abs_le.mp (hC N hN2)).2
    rw [QbA] at hh
    dsimp [B, L]
    linarith
  have hsqrt : 2 ≤ Real.sqrt (Real.log N) := by
    have hs := Real.sq_sqrt (by linarith : 0 ≤ Real.log N)
    have hn := Real.sqrt_nonneg (Real.log N)
    nlinarith
  have hY2 : 2 ≤ Real.exp (Real.sqrt (Real.log N)) := by
    linarith [Real.add_one_le_exp (Real.sqrt (Real.log N))]
  have hA : A ≤ 51 / 100 * L := by
    have hsub : (primesUpTo N).filter (fun p => p ∈ Q) ⊆
        sievePrimesUpTo (Real.exp (Real.sqrt (Real.log N))) := by
      intro p hp
      obtain ⟨hpN, hpQ⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (by positivity)).mpr
        (hcut p hpQ)), (mem_filter.mp hpN).2⟩
    have ha := sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p : ℕ => (1 : ℝ) / p) (by intros; positivity)
    have hb := (abs_le.mp (hC _ hY2)).2
    rw [Real.log_exp, Real.log_sqrt (by linarith : 0 ≤ Real.log N)] at hb
    dsimp [A, L] at *
    linarith
  have hmass : (∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q), (1 : ℝ) / p) = B - A := by
    have hh := sum_filter_add_sum_filter_not (primesUpTo N) (fun p => p ∈ Q)
      (fun p : ℕ => (1 : ℝ) / p)
    dsimp [A, B]
    linarith
  have hAB : A ≤ B := by
    have hh : 0 ≤ ∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q), (1 : ℝ) / p := by positivity
    rw [hmass] at hh
    linarith
  have hZ := QeZ F hF Q t N
  rw [hmass] at hZ
  have hh := QdI L A B Z
    (squaredDistance F (Qab t) N) hL hAB hA hB hD hZ
  simpa only [Qdp F Q hQ t N, A, Z] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qam (F : ℕ → ℂ) (n : ℕ) : ℝ :=
  ‖mrtArithmetic (Qac F) n‖ / (n : ℝ)
lemma Qa8 (F : ℕ → ℂ) (n : ℕ) :
    0 ≤ Qam F n := by unfold Qam; positivity
lemma Qe9 (F : ℕ → ℂ) : Qam F 1 = 1 := by
  simp [Qam, Qac, mrtArithmetic]
lemma Qe8 (F : ℕ → ℂ) {m n : ℕ} (hcop : m.Coprime n) :
    Qam F (m * n) = Qam F m * Qam F n := by
  have hh := Qbc (Qac F)
    (Qbh _) (QbE _)
  unfold Qam
  rw [hh.map_mul_of_coprime hcop, norm_mul, Nat.cast_mul, mul_div_mul_comm]
lemma Qbt (F : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Qam F (p ^ k) =
      ‖QaB F p k‖ * ((p : ℝ)⁻¹) ^ k := by
  unfold Qam
  rw [QaJ _ (pow_pos hp.pos k), Qbs F hp,
    Nat.cast_pow, div_eq_mul_inv, inv_pow]
lemma halasz_unit_reciprocal_local_summable (F : ℕ → ℂ) (hF : OneBounded F)
    {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => Qam F (p ^ k)) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hr : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hp1
  apply Summable.of_nonneg_of_le (fun k => Qa8 F (p ^ k))
    (f := fun k => 2 * ((p : ℝ)⁻¹) ^ k)
  · intro k
    rw [Qbt F hp]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rcases k with _ | k
    · simp
    · exact Qbr F hF hp (Nat.succ_pos k)
  · exact (summable_geometric_of_lt_one (by positivity) hr).mul_left 2
lemma Qe7 (F : ℕ → ℂ) (hF : OneBounded F)
    (hF1 : F 1 = 1) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, Qam F (p ^ k)) ≤
      Real.exp (‖1 - F p‖ / p + 4 / (p : ℝ) ^ 2) := by
  let r : ℝ := (p : ℝ)⁻¹
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hrhalf : r ≤ 1 / 2 := by simpa only [one_div] using inv_anti₀ (by norm_num) hp2
  have hr1 : r < 1 := by linarith
  have hs := halasz_unit_reciprocal_local_summable F hF hp
  have ht : (∑' k : ℕ, Qam F (p ^ (k + 2))) ≤
      2 * r ^ 2 * (1 - r)⁻¹ := by
    have hgeom := (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * r ^ 2)
    rw [← tsum_geometric_of_lt_one hr0 hr1, ← tsum_mul_left]
    apply (hs.comp_injective (fun _ _ h => Nat.add_right_cancel h)).tsum_le_tsum _ hgeom
    intro k
    change Qam F (p ^ (k + 2)) ≤ _
    rw [Qbt F hp]
    have hh := Qbr F hF hp (by omega : 0 < k + 2)
    calc
      _ ≤ 2 * r ^ (k + 2) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by rw [pow_add]; ring
  have he : (∑' k : ℕ, Qam F (p ^ k)) =
      1 + ‖1 - F p‖ / p + ∑' k : ℕ, Qam F (p ^ (k + 2)) := by
    have hh := (hs.sum_add_tsum_nat_add 2).symm
    simpa [sum_range_succ, Qbt F hp,
      QaB, hF1, norm_sub_rev, div_eq_mul_inv] using hh
  have hinv : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - r)).mpr
    linarith
  have htail : 2 * r ^ 2 * (1 - r)⁻¹ ≤ 4 / (p : ℝ) ^ 2 := by
    calc
      _ ≤ 2 * r ^ 2 * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by dsimp [r]; simp only [inv_pow, div_eq_mul_inv]; ring
  calc
    _ ≤ 1 + ‖1 - F p‖ / p + 4 / (p : ℝ) ^ 2 := by rw [he]; linarith
    _ ≤ _ := by
      have hh := Real.add_one_le_exp (‖1 - F p‖ / p + 4 / (p : ℝ) ^ 2)
      linarith
lemma Qfa (F : ℕ → ℂ) (hF : OneBounded F) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ‖Qac F n‖ / (n : ℝ)) ≤
      ∏ p ∈ (N + 1).primesBelow, ∑' k : ℕ, Qam F (p ^ k) := by
  have hlocal : ∀ {p : ℕ}, p.Prime →
      Summable (fun k : ℕ => ‖Qam F (p ^ k)‖) := by
    intro p hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Qa8 F _)] using
      halasz_unit_reciprocal_local_summable F hF hp
  obtain ⟨_, he⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := Qam F) (Qe9 F) (fun {_ _} h => Qe8 F h)
    hlocal (N + 1)
  have hi : HasSum ((Nat.smoothNumbers (N + 1)).indicator (Qam F))
      (∏ p ∈ (N + 1).primesBelow, ∑' k : ℕ, Qam F (p ^ k)) :=
    (hasSum_subtype_iff_indicator (f := Qam F)
      (s := Nat.smoothNumbers (N + 1))).mp he
  have hsum : (∑ n ∈ Icc 1 N, ‖Qac F n‖ / (n : ℝ)) =
      ∑ n ∈ Icc 1 N, (Nat.smoothNumbers (N + 1)).indicator (Qam F) n := by
    apply sum_congr rfl
    intro n hn
    have hn' := mem_Icc.mp hn
    rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hn'.1 (by omega))]
    unfold Qam
    rw [QaJ _ hn'.1]
  rw [hsum]
  have hfirst := hi.summable.sum_le_tsum (Icc 1 N)
    (fun n _ => Set.indicator_nonneg (fun n _ => Qa8 F n) n)
  rw [hi.tsum_eq] at hfirst
  exact hfirst
lemma Qfb (F : ℕ → ℂ) (hF : OneBounded F)
    (hF1 : F 1 = 1) (N : ℕ) :
    (∏ p ∈ primesUpTo N, ∑' k : ℕ, Qam F (p ^ k)) ≤
      Real.exp (QaG F 0 N + 8) := by
  calc
    _ ≤ ∏ p ∈ primesUpTo N, Real.exp (‖1 - F p‖ / p + 4 / (p : ℝ) ^ 2) := by
      apply prod_le_prod
      · intro p _
        exact tsum_nonneg (fun _ => Qa8 F _)
      · intro p hp
        exact Qe7 F hF hF1 (mem_filter.mp hp).2
    _ = Real.exp ((∑ p ∈ primesUpTo N, ‖1 - F p‖ / p) +
        4 * ∑ p ∈ primesUpTo N, 1 / (p : ℝ) ^ 2) := by
      rw [← Real.exp_sum, sum_add_distrib, mul_sum]
      congr 2
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ Real.exp ((∑ p ∈ primesUpTo N, ‖1 - F p‖ / p) + 8) := by
      apply Real.exp_le_exp.mpr
      linarith [Qcw N]
    _ = _ := by simp [QaG, Qab]
theorem Qe5 (F : ℕ → ℂ) (hF : OneBounded F)
    (hF1 : F 1 = 1) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ‖Qac F n‖ / (n : ℝ)) ≤
      Real.exp (QaG F 0 N + 8) :=
  (Qfa F hF N).trans
    (Qfb F hF hF1 N)
lemma QeO (F : ℕ → ℂ) (t : ℝ) (N : ℕ) :
    QaG (Qaf F t) 0 N =
      QaG F t N := by
  simp [QaG, Qaf, Qab]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qew (G : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, G p.1 p.2) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), G d m := by
  have hh := (Qa7 (fun d m => (G d m : ℂ)) N).trans
    (Qa2 (fun d m => (G d m : ℂ)) N)
  exact_mod_cast hh
lemma Qe6 (F : ℕ → ℂ) (hF : OneBounded F) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ‖Qac F n‖ * Real.log n) ≤
      Qag * N *
        ∑ n ∈ Icc 1 N, ‖Qac F n‖ / (n : ℝ) := by
  have hC : 0 ≤ Qag := by
    unfold Qag
    positivity
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors,
        Qaq d * ‖Qac F (n / d)‖ :=
      sum_le_sum (fun n _ => Qe3 F hF n)
    _ = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d),
        Qaq m * ‖Qac F d‖ := by
      calc
        _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
            Qaq p.2 * ‖Qac F p.1‖ := by
          apply sum_congr rfl
          intro n _
          exact (Nat.sum_divisorsAntidiagonal' (fun d m =>
            Qaq m * ‖Qac F d‖)).symm
        _ = _ := Qew (fun d m => Qaq m * ‖Qac F d‖) N
    _ ≤ ∑ d ∈ Icc 1 N, (Qag * N) *
        (‖Qac F d‖ / (d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hq : 1 ≤ N / d := (Nat.le_div_iff_mul_le hd0).mpr (by simpa using (mem_Icc.mp hd).2)
      rw [← sum_mul]
      calc
        _ ≤ (Qag * (N / d : ℕ)) * ‖Qac F d‖ :=
          mul_le_mul_of_nonneg_right (Qel (N / d) hq) (norm_nonneg _)
        _ ≤ (Qag * ((N : ℝ) / d)) * ‖Qac F d‖ := by
          gcongr
          exact Nat.cast_div_le
        _ = _ := by ring
    _ = _ := (mul_sum _ _ _).symm
lemma Qd1 (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (N : ℕ) (hN : 1 ≤ N) :
    Real.log N * (∑ n ∈ Icc 1 N, g n) ≤
      (∑ n ∈ Icc 1 N, g n * Real.log n) +
        (N : ℝ) * ∑ n ∈ Icc 1 N, g n / n := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hh := Real.log_le_sub_one_of_pos (div_pos hN0 hn0)
  rw [Real.log_div hN0.ne' hn0.ne'] at hh
  have hm := mul_le_mul_of_nonneg_left hh (hg n)
  have he : (N : ℝ) * (g n / n) = g n * ((N : ℝ) / n) := by ring
  rw [he]
  nlinarith [hg n]
theorem Qe4 (F : ℕ → ℂ) (hF : OneBounded F)
    (hF1 : F 1 = 1) (N : ℕ) (hN : 2 ≤ N) :
    (∑ n ∈ Icc 1 N, ‖Qac F n‖) ≤
      (Qag + 1) * N / Real.log N *
        Real.exp (QaG F 0 N + 8) := by
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 ≤ Qag + 1 := by
    unfold Qag
    positivity
  have hh := Qd1 (fun n => ‖Qac F n‖)
    (fun _ => norm_nonneg _) N (by omega)
  have hw := Qe6 F hF N
  have he := Qe5 F hF hF1 N
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hl).mpr
  have hmul := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (Qag + 1) * (N : ℝ) by positivity)
  calc
    _ ≤ (Qag + 1) * N *
        ∑ n ∈ Icc 1 N, ‖Qac F n‖ / (n : ℝ) := by nlinarith
    _ ≤ (Qag + 1) * N *
        Real.exp (QaG F 0 N + 8) := hmul
    _ = _ := by ring
theorem QdH :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → OneBounded F →
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, squaredDistance F (Qab t) N ≤
        Real.log (Real.log N) / 8 →
      (∑ n ∈ Icc 1 N,
        ‖Qac (Qaf (Qan F Q) t) n‖) ≤
          ((Qag + 1) * Real.exp 8) * N *
            (Real.log N) ^ (-1 / (8 : ℝ)) := by
  filter_upwards [QdM, Filter.eventually_ge_atTop 2]
    with N hN hN2
  intro F hF1 hF Q hQ hcut t hD
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 ≤ Qag + 1 := by
    unfold Qag
    positivity
  have hmean := Qe4 (Qaf (Qan F Q) t)
    (Qcb _ (QfI F hF Q) t)
    (Qbq _ (Qcm F hF1 Q hQ) t) N hN2
  rw [QeO] at hmean
  apply hmean.trans
  have hdis := hN F hF Q hQ hcut t hD
  have he : Real.exp (7 / 8 * Real.log (Real.log N) + 8) =
      Real.exp 8 * (Real.log N) ^ (7 / (8 : ℝ)) := by
    rw [Real.rpow_def_of_pos hl, ← Real.exp_add]
    congr 1
    ring
  have hp : (Real.log N) ^ (7 / (8 : ℝ)) / Real.log N =
      (Real.log N) ^ (-1 / (8 : ℝ)) := by
    calc
      _ = (Real.log N) ^ (7 / (8 : ℝ)) / (Real.log N) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = (Real.log N) ^ (7 / (8 : ℝ) - 1) := (Real.rpow_sub hl _ _).symm
      _ = _ := by norm_num
  calc
    _ ≤ (Qag + 1) * N / Real.log N *
        Real.exp (7 / 8 * Real.log (Real.log N) + 8) := by gcongr
    _ = ((Qag + 1) * Real.exp 8) * N *
        ((Real.log N) ^ (7 / (8 : ℝ)) / Real.log N) := by rw [he]; ring
    _ = _ := by rw [hp]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def halaszPhaseMean (F : ℕ → ℂ) (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 N, F n * Qaa t n
noncomputable def halaszUnitMain (F : ℕ → ℂ) (N : ℕ) : ℂ :=
  (N : ℂ) * ∑ d ∈ Icc 1 N, Qac F d / (d : ℂ)
lemma QbX (t x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Qaa t (x * y) = Qaa t x * Qaa t y := by
  simp only [Qaa, Real.log_mul hx.ne' hy.ne', mul_add,
    Complex.ofReal_add, add_mul, Complex.exp_add]
lemma QdV (t x : ℝ) :
    ‖Qaa t x / (1 + (-t : ℂ) * Complex.I)‖ ≤ 1 := by
  have hd : 1 ≤ ‖(1 : ℂ) + (-t : ℂ) * Complex.I‖ := by
    simpa [Complex.mul_re] using Complex.re_le_norm ((1 : ℂ) + (-t : ℂ) * Complex.I)
  rw [norm_div, Qa4]
  exact (div_le_one (by linarith)).mpr hd
lemma QdZ (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) (t : ℝ) (N : ℕ) :
    halaszPhaseMean F t N = ∑ d ∈ Icc 1 N,
      Qac F d * Qaa t d *
        ∑ m ∈ Icc 1 (N / d), Qaa t m := by
  unfold halaszPhaseMean
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
        Qac F p.1 * Qaa t (p.1 * p.2) := by
      apply sum_congr rfl
      intro n hn
      rw [Qe1 F hF hF1 (mem_Icc.mp hn).1, sum_mul,
        Nat.sum_divisorsAntidiagonal (fun a b =>
          Qac F a * Qaa t (a * b))]
      apply sum_congr rfl
      intro d hd
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    _ = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d),
        Qac F d * Qaa t (d * m) :=
      (Qa7 (fun d m =>
        Qac F d * Qaa t (d * m)) N).trans
          (Qa2 (fun d m =>
            Qac F d * Qaa t (d * m)) N)
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      rw [QbX t d m
        (by exact_mod_cast (mem_Icc.mp hd).1) (by exact_mod_cast (mem_Icc.mp hm).1)]
      ring
lemma QdY (t : ℝ) (N d : ℕ) (hd : 0 < d) :
    Qaa t d *
      (((N : ℝ) / d : ℝ) * Qaa t ((N : ℝ) / d) /
        (1 + (-t : ℂ) * Complex.I)) =
      (Qaa t N / (1 + (-t : ℂ) * Complex.I)) * (N : ℂ) / d := by
  by_cases hN : N = 0
  · subst N; simp
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN)
  have he := QbX t d ((N : ℝ) / d) hdp (div_pos hNp hdp)
  rw [mul_div_cancel₀ _ hdp.ne'] at he
  push_cast
  rw [he]
  ring
theorem QbU (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) (t : ℝ) (N : ℕ) :
    ‖halaszPhaseMean F t N -
      (Qaa t N / (1 + (-t : ℂ) * Complex.I)) * halaszUnitMain F N‖ ≤
      9 * (1 + |t|) * ∑ d ∈ Icc 1 N, ‖Qac F d‖ := by
  have he : halaszPhaseMean F t N -
      (Qaa t N / (1 + (-t : ℂ) * Complex.I)) * halaszUnitMain F N =
      ∑ d ∈ Icc 1 N, Qac F d * Qaa t d *
        ((∑ m ∈ Icc 1 (N / d), Qaa t m) -
          (((N : ℝ) / d : ℝ) * Qaa t ((N : ℝ) / d) /
            (1 + (-t : ℂ) * Complex.I))) := by
    rw [QdZ F hF hF1, halaszUnitMain, ← mul_assoc, mul_sum,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    have hh := QdY t N d (mem_Icc.mp hd).1
    calc
      _ = Qac F d * Qaa t d *
          (∑ m ∈ Icc 1 (N / d), Qaa t m) -
          Qac F d *
            ((Qaa t N / (1 + (-t : ℂ) * Complex.I)) * (N : ℂ) / d) := by ring
      _ = _ := by rw [← hh]; ring
  rw [he]
  calc
    _ ≤ ∑ d ∈ Icc 1 N, ‖Qac F d * Qaa t d *
        ((∑ m ∈ Icc 1 (N / d), Qaa t m) -
          (((N : ℝ) / d : ℝ) * Qaa t ((N : ℝ) / d) /
            (1 + (-t : ℂ) * Complex.I)))‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 N, ‖Qac F d‖ * (9 * (1 + |t|)) := by
      apply sum_le_sum
      intro d hd
      have hh := Qd8 t ((N : ℝ) / d) (by positivity)
      rw [Nat.floor_div_natCast, Nat.floor_natCast] at hh
      simpa only [norm_mul, Qa4, mul_one] using
        mul_le_mul_of_nonneg_left hh (norm_nonneg (Qac F d))
    _ = _ := by rw [← sum_mul]; ring
theorem Qfc (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) (t : ℝ) (N : ℕ) :
    ‖halaszPhaseMean F t N -
      (Qaa t N / (1 + (-t : ℂ) * Complex.I)) * halaszPhaseMean F 0 N‖ ≤
      18 * (1 + |t|) * ∑ d ∈ Icc 1 N, ‖Qac F d‖ := by
  have hzero : Qaa 0 N / (1 + (-(0 : ℝ) : ℂ) * Complex.I) = 1 := by
    simp [Qaa]
  have h0 := QbU F hF hF1 0 N
  rw [hzero, one_mul] at h0
  norm_num at h0
  have ht := QbU F hF hF1 t N
  have he : halaszPhaseMean F t N -
      (Qaa t N / (1 + (-t : ℂ) * Complex.I)) * halaszPhaseMean F 0 N =
      (halaszPhaseMean F t N -
        (Qaa t N / (1 + (-t : ℂ) * Complex.I)) * halaszUnitMain F N) +
      (Qaa t N / (1 + (-t : ℂ) * Complex.I)) *
        (halaszUnitMain F N - halaszPhaseMean F 0 N) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  have hh : ‖(Qaa t N / (1 + (-t : ℂ) * Complex.I)) *
        (halaszUnitMain F N - halaszPhaseMean F 0 N)‖ ≤
      9 * ∑ d ∈ Icc 1 N, ‖Qac F d‖ := by
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (QdV t N) (norm_nonneg _)).trans
      (by simpa using h0)
  have hmass : 0 ≤ ∑ d ∈ Icc 1 N, ‖Qac F d‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  nlinarith [abs_nonneg t]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
theorem QdN :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, squaredDistance F (Qab t) N ≤
        Real.log (Real.log N) / 8 →
      ∀ u : ℝ, |u| ≤ (Real.log N) ^ (1 / (16 : ℝ)) →
      let G := Qaf (Qan F Q) t
      ‖halaszPhaseMean G u N -
        (Qaa u N / (1 + (-u : ℂ) * Complex.I)) * halaszPhaseMean G 0 N‖ ≤
      (36 * (Qag + 1) * Real.exp 8) * N *
        (Real.log N) ^ (-1 / (16 : ℝ)) := by
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [QdH, hlog] with N hmean hlogN
  intro F hF1 hFm hFb Q hQ hcut t hD u hu
  dsimp only
  let G := Qaf (Qan F Q) t
  have hGm : Multiplicative G := QeN _
    (QfH F hFm Q hQ) t
  have hG1 : G 1 = 1 := Qbq _ (Qcm F hF1 Q hQ) t
  have hh := Qfc G hGm hG1 u N
  have hm := hmean F hF1 hFb Q hQ hcut t hD
  have hl : 0 < Real.log (N : ℝ) := by linarith
  have hp : 1 ≤ (Real.log N) ^ (1 / (16 : ℝ)) := Real.one_le_rpow hlogN (by norm_num)
  have hb : 18 * (1 + |u|) ≤ 36 * (Real.log N) ^ (1 / (16 : ℝ)) := by linarith
  have hc : 0 ≤ (Qag + 1) * Real.exp 8 := by
    unfold Qag
    positivity
  have he : (Real.log N) ^ (1 / (16 : ℝ)) * (Real.log N) ^ (-1 / (8 : ℝ)) =
      (Real.log N) ^ (-1 / (16 : ℝ)) := by
    rw [← Real.rpow_add hl]
    norm_num
  apply hh.trans
  calc
    _ ≤ (36 * (Real.log N) ^ (1 / (16 : ℝ))) *
        (((Qag + 1) * Real.exp 8) * N *
          (Real.log N) ^ (-1 / (8 : ℝ))) := by
      exact mul_le_mul hb hm (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    _ = (36 * (Qag + 1) * Real.exp 8) * N *
        ((Real.log N) ^ (1 / (16 : ℝ)) * (Real.log N) ^ (-1 / (8 : ℝ))) := by ring
    _ = _ := by rw [he]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
lemma Qbl (F : ℕ → ℂ) (N : ℕ) (u : ℝ) :
    Qas F N u =
      ∑ n ∈ Ioc N (2 * N), (F n * Qaa u n) / (n : ℂ) := by
  unfold Qas Qae
  apply sum_congr rfl
  intro n _
  have he : Complex.exp (((-Real.log (n : ℝ)) * u : ℝ) * Complex.I) =
      Qaa u n := by
    unfold Qaa
    congr 2
    push_cast
    ring
  rw [he]
  ring
lemma QdW (u : ℝ) :
    (‖(1 : ℂ) + (-u : ℂ) * Complex.I‖⁻¹) ^ 2 = 1 / (1 + u ^ 2) := by
  rw [inv_pow, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring
lemma QdJ (F : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (A E u : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hcenter : ∀ k ∈ Icc N (2 * N), ‖halaszPhaseMean F 0 k‖ ≤ A * k)
    (hnear : ∀ k ∈ Icc N (2 * N),
      ‖halaszPhaseMean F u k -
        (Qaa u k / (1 + (-u : ℂ) * Complex.I)) * halaszPhaseMean F 0 k‖ ≤ E * k) :
    ‖Qas F N u‖ ≤
      5 * (‖(1 : ℂ) + (-u : ℂ) * Complex.I‖⁻¹ * A + E) := by
  rw [Qbl]
  apply Qgs (fun n => F n * Qaa u n) hN
    (by omega) (by omega) (by positivity)
  intro k hk
  change ‖halaszPhaseMean F u k‖ ≤ _
  have hc := hcenter k hk
  have hn := hnear k hk
  let w := Qaa u k / (1 + (-u : ℂ) * Complex.I)
  have hw : ‖w‖ = ‖(1 : ℂ) + (-u : ℂ) * Complex.I‖⁻¹ := by
    simp [w]
  calc
    _ = ‖(halaszPhaseMean F u k - w * halaszPhaseMean F 0 k) +
        w * halaszPhaseMean F 0 k‖ := by congr 1; ring
    _ ≤ ‖halaszPhaseMean F u k - w * halaszPhaseMean F 0 k‖ +
        ‖w * halaszPhaseMean F 0 k‖ := norm_add_le _ _
    _ ≤ E * k + ‖w‖ * (A * k) := add_le_add hn
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hc (norm_nonneg w))
    _ = _ := by rw [hw]; ring
lemma QdL (F : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (A E u : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hcenter : ∀ k ∈ Icc N (2 * N), ‖halaszPhaseMean F 0 k‖ ≤ A * k)
    (hnear : ∀ k ∈ Icc N (2 * N),
      ‖halaszPhaseMean F u k -
        (Qaa u k / (1 + (-u : ℂ) * Complex.I)) * halaszPhaseMean F 0 k‖ ≤ E * k) :
    ‖Qas F N u‖ ^ 2 ≤ 50 * (A ^ 2 / (1 + u ^ 2) + E ^ 2) := by
  have hb := QdJ F hN A E u hA hE hcenter hnear
  have hs := pow_le_pow_left₀ (norm_nonneg (Qas F N u)) hb 2
  let K := ‖(1 : ℂ) + (-u : ℂ) * Complex.I‖⁻¹
  have he : K ^ 2 = 1 / (1 + u ^ 2) := QdW u
  have hsq : (K * A + E) ^ 2 ≤ 2 * (K ^ 2 * A ^ 2 + E ^ 2) := by
    nlinarith [sq_nonneg (K * A - E)]
  calc
    _ ≤ (5 * (K * A + E)) ^ 2 := hs
    _ ≤ 50 * (K ^ 2 * A ^ 2 + E ^ 2) := by nlinarith
    _ = _ := by rw [he]; ring
theorem QdK (F : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (A E U : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hU : 0 ≤ U)
    (hcenter : ∀ k ∈ Icc N (2 * N), ‖halaszPhaseMean F 0 k‖ ≤ A * k)
    (hnear : ∀ u ∈ Set.Icc (-U) U, ∀ k ∈ Icc N (2 * N),
      ‖halaszPhaseMean F u k -
        (Qaa u k / (1 + (-u : ℂ) * Complex.I)) * halaszPhaseMean F 0 k‖ ≤ E * k) :
    (∫ u in -U..U, ‖Qas F N u‖ ^ 2) ≤
      50 * Real.pi * A ^ 2 + 100 * U * E ^ 2 := by
  have hf : Continuous (fun u => ‖Qas F N u‖ ^ 2) :=
    (Qbw _ _ _).norm.pow 2
  have hg : Continuous (fun u : ℝ => 1 / (1 + u ^ 2)) := by
    fun_prop (disch := intro u; nlinarith [sq_nonneg u])
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -U ≤ U)
    (hf.intervalIntegrable _ _)
    (((hg.mul_const (A ^ 2)).add (continuous_const : Continuous (fun _ : ℝ => E ^ 2))).const_mul 50
      |>.intervalIntegrable (-U) U)
    (fun u hu => ?_)
  · simp only [Pi.add_apply] at hh
    have hi : (∫ u in -U..U, 50 * ((1 / (1 + u ^ 2)) * A ^ 2 + E ^ 2)) =
        50 * ((Real.arctan U - Real.arctan (-U)) * A ^ 2 + (2 * U) * E ^ 2) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hg.mul_const (A ^ 2)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_mul_const, integral_one_div_one_add_sq,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    rw [hi] at hh
    have ha := Real.arctan_lt_pi_div_two U
    rw [Real.arctan_neg] at hh
    have hm := mul_le_mul_of_nonneg_right (show 2 * Real.arctan U ≤ Real.pi by linarith) (sq_nonneg A)
    nlinarith
  · convert! QdL F hN A E u hA hE hcenter (hnear u hu) using 1
    dsimp only [Pi.add_apply]
    ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped ComplexConjugate
lemma Qd5 (t u x : ℝ) :
    Qaa (t + u) x = Qaa t x * Qaa u x := by
  simp only [Qaa, neg_add, add_mul, Complex.ofReal_add, Complex.exp_add]
lemma Qd9 (t : ℝ) (n : ℕ) :
    conj (Qab t n) = Qaa t n := by
  rw [Qab, ← Complex.exp_conj]
  unfold Qaa
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring
lemma QeL (F : ℕ → ℂ) (t u : ℝ) (N : ℕ) :
    Qas (Qaf F t) N u = Qas F N (t + u) := by
  rw [Qbl, Qbl]
  apply sum_congr rfl
  intro n _
  rw [Qaf, Qd9, Qd5]
  ring
lemma QeY {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (F : ℕ → ℂ) (t : ℝ) :
    Qaj J P (Qaf F t) =
      Qaf (Qaj J P F) t := by
  funext n
  by_cases ht : mrtTypical J P n <;>
    simp [Qaj, Qaf, ht]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped ComplexConjugate
lemma QbM (F : ℕ → ℂ) (hF : OneBounded F) (t : ℝ) :
    Monotone (fun N => squaredDistance F (Qab t) N) := by
  intro n N hnN
  unfold squaredDistance
  apply sum_le_sum_of_subset_of_nonneg (Qb1 hnN)
  intro p hp _
  have hp0 := (mem_filter.mp hp).2.pos
  have hn : ‖F p * conj (Qab t p)‖ ≤ 1 := by
    simpa only [norm_mul, Complex.norm_conj, QaT, mul_one] using hF p hp0
  exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans hn)) (Nat.cast_nonneg p)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical ComplexConjugate
lemma Qdn (N X : ℕ) (hN : 2 ≤ N) (hX2 : 2 ≤ X) (hX : X ≤ N ^ 3) :
    Real.log (Real.log X) ≤ Real.log (Real.log N) + Real.log 3 := by
  have hX1 : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hLN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hh := Real.log_le_log (zero_lt_one.trans hX1)
    (show (X : ℝ) ≤ (N : ℝ) ^ 3 by exact_mod_cast hX)
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hh' := Real.log_le_log (Real.log_pos hX1) hh
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hLN.ne'] at hh'
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QfP {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    Qaj J P F n =
      ∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card *
        Qan F (I.biUnion P) n := by
  have he := congrArg (fun r : ℝ => (r : ℂ))
    (Qcp J P n)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one] at he
  calc
    _ = F n * (∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card *
        (mrtPrimeMask (I.biUnion P) n : ℂ)) := by
      rw [he]
      by_cases h : mrtTypical J P n <;>
        simp [Qaj, h]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro I _
      unfold Qan
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem QcV :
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
open Finset
open scoped Classical
noncomputable def QaI (B : ℕ → ℂ) (N p : ℕ) : ℂ :=
  (Real.log (p:ℝ):ℂ) * ∑ m ∈ Icc 1 (N/p), B (p*m)
noncomputable def Qai (G B : ℕ → ℂ) (N : ℕ) (L U : ℝ) : ℂ :=
  ∑ p ∈ mrtPrimeBand L U,
    (Real.log (p:ℝ):ℂ)*G p*(∑ m ∈ Icc 1 (N/p), B m)
lemma Qes (B : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ)) =
      ∑ d ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt d:ℂ)*
        ∑ m ∈ Icc 1 (N/d), B (d*m) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.vonMangoldt p.1:ℂ)*B (p.1*p.2) := by
      apply sum_congr rfl
      intro n _
      rw [Nat.sum_divisorsAntidiagonal (fun a b =>
        (ArithmeticFunction.vonMangoldt a:ℂ)*B (a*b))]
      have he : (∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d:ℂ)*B n) =
          B n*(Real.log (n:ℝ):ℂ) := by
        rw [← sum_mul, ← Complex.ofReal_sum, ArithmeticFunction.vonMangoldt_sum]
        ring
      rw [← he]
      apply sum_congr rfl
      intro d hd
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    _ = ∑ p ∈ halaszHyperbola N,
        (ArithmeticFunction.vonMangoldt p.1:ℂ)*B (p.1*p.2) :=
      Qa7
        (fun a b => (ArithmeticFunction.vonMangoldt a:ℂ)*B (a*b)) N
    _ = _ := by
      rw [Qa2
        (fun a b => (ArithmeticFunction.vonMangoldt a:ℂ)*B (a*b)) N]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
lemma Qb7 (B : ℕ → ℂ) (hB : OneBounded B)
    (N d : ℕ) (hd : 0 < d) :
    ‖∑ m ∈ Icc 1 (N/d), B (d*m)‖ ≤ (N:ℝ)/d := by
  have hdiv : ((N/d:ℕ):ℝ) ≤ (N:ℝ)/d := by
    apply (le_div_iff₀ (show (0:ℝ)< d by exact_mod_cast hd)).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  calc
    _ ≤ ∑ _m ∈ Icc 1 (N/d), (1:ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum (fun m hm =>
        hB (d*m) (Nat.mul_pos hd (mem_Icc.mp hm).1)))
    _ = ((N/d:ℕ):ℝ) := by simp
    _ ≤ _ := hdiv
lemma Qev (B : ℕ → ℂ) (hB : OneBounded B)
    (N p : ℕ) (hp : p.Prime) :
    ‖QaI B N p‖ ≤ (N:ℝ)*(Real.log (p:ℝ)/p) := by
  have hl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  rw [QaI, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hl]
  calc
    _ ≤ Real.log (p:ℝ)*((N:ℝ)/p) :=
      mul_le_mul_of_nonneg_left (Qb7 B hB N p hp.pos) hl
    _ = _ := by ring
lemma Qeu (B : ℕ → ℂ) (hB : OneBounded B) (N : ℕ) :
    ‖(∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ)) -
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, QaI B N p‖ ≤
        (N:ℝ)*Qav := by
  rw [Qes, sum_filter, ← sum_sub_distrib]
  have he (d:ℕ) : (ArithmeticFunction.vonMangoldt d:ℂ)*
      (∑ m ∈ Icc 1 (N/d), B (d*m)) -
      (if d.Prime then QaI B N d else 0) =
      (QaH d:ℂ)*(∑ m ∈ Icc 1 (N/d), B (d*m)) := by
    by_cases hd : d.Prime
    · simp [hd,QaI,QaH,
        ArithmeticFunction.vonMangoldt_apply_prime hd]
    · simp [hd,QaH]
  simp_rw [he]
  calc
    _ ≤ ∑ d ∈ Icc 1 N, (N:ℝ)*(QaH d/d) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro d hd
      have hw := Qbi d
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      calc
        _ ≤ QaH d*((N:ℝ)/d) :=
          mul_le_mul_of_nonneg_left
            (Qb7 B hB N d (mem_Icc.mp hd).1) hw
        _ = _ := by ring
    _ = (N:ℝ)*∑ d ∈ Icc 1 N, QaH d/d := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (QcJ.sum_le_tsum _
        (fun d _ => div_nonneg (Qbi d) (Nat.cast_nonneg d)))
      (Nat.cast_nonneg N)
lemma Qet (B : ℕ → ℂ) (hB : OneBounded B)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) (hLN : L ≤ N) :
    ‖(∑ p ∈ (Icc 1 N).filter Nat.Prime, QaI B N p) -
      ∑ p ∈ mrtPrimeBand L N, QaI B N p‖ ≤
        (N:ℝ)*(Real.log L+Qad) := by
  have hnat : (Icc 1 N).filter Nat.Prime = sievePrimesUpTo (N:ℝ) := by
    ext p
    simp only [mem_filter,mem_Icc,sievePrimesUpTo,Nat.floor_natCast,mem_Iic]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  rw [hnat, mrtPrimeBand, sum_sdiff_eq_sub (Qbe hLN),
    sub_sub_cancel]
  calc
    _ ≤ (N:ℝ)*∑ p ∈ sievePrimesUpTo L, Real.log (p:ℝ)/p := by
      rw [mul_sum]
      exact (norm_sum_le _ _).trans (sum_le_sum (fun p hp =>
        Qev B hB N p (QaZ L p hp)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (Qa6 hL) (Nat.cast_nonneg N)
theorem QdA (G B : ℕ → ℂ) (hB : OneBounded B)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) (hLN : L ≤ N)
    (hmul : ∀ p : ℕ, p.Prime → L < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m) :
    ‖(∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ)) -
      Qai G B N L N‖ ≤
        (N:ℝ)*(Qav+Real.log L+Qad) := by
  have hmixed : (∑ p ∈ mrtPrimeBand L N, QaI B N p) =
      Qai G B N L N := by
    unfold Qai QaI
    apply sum_congr rfl
    intro p hp
    have hpl := (QaF (by linarith) (Nat.cast_nonneg N) hp).1
    rw [mul_assoc]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    exact hmul p (QaC hp) hpl m (mem_Icc.mp hm).1
  have hp := Qeu B hB N
  have hl := Qet B hB N hL hLN
  rw [hmixed] at hl
  have hh := norm_add_le
    ((∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ)) -
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, QaI B N p)
    ((∑ p ∈ (Icc 1 N).filter Nat.Prime, QaI B N p) -
      Qai G B N L N)
  rw [sub_add_sub_cancel] at hh
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QdB (G B : ℕ → ℂ) (hB : OneBounded B)
    (N : ℕ) (_hN : 1 ≤ N) {L : ℝ} (hL : 1 ≤ L)
    (hmul : ∀ p : ℕ, p.Prime → L < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m) :
    ‖(∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ)) -
      Qai G B N L N‖ ≤
        (N:ℝ)*(Qav+Real.log L+Qad) := by
  by_cases hLN : L ≤ (N:ℝ)
  · exact QdA G B hB N hL hLN hmul
  have hNL : (N:ℝ) < L := lt_of_not_ge hLN
  have hempty : mrtPrimeBand L N = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hb := QaF (by linarith : 0 ≤ L) (Nat.cast_nonneg N) hp
    linarith
  simp only [Qai,hempty,sum_empty,sub_zero]
  have hc := QaR
  have hm := Qaz
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  calc
    _ ≤ ∑ n ∈ Icc 1 N, Real.log L := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro n hn
      have hn1 := (mem_Icc.mp hn).1
      have hln : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hln]
      apply (mul_le_of_le_one_left hln (hB n hn1)).trans
      apply Real.log_le_log (by exact_mod_cast hn1)
      exact (show (n:ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn).2).trans hNL.le
    _ = (N:ℝ)*Real.log L := by simp
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α:=ℝ) N]
lemma QbS (G B : ℕ → ℂ) (hB : OneBounded B)
    (N : ℕ) (hN : 1 ≤ N) {L : ℝ} (hL : 1 ≤ L)
    (hmul : ∀ p : ℕ, p.Prime → L < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m) :
    ‖(∑ n ∈ Icc 1 N, B n)*(Real.log (N:ℝ):ℂ) -
      Qai G B N L N‖ ≤
        (Qav+Real.log L+Qad+1)*(N:ℝ) := by
  have he := Qdm B hB N hN
  have hp := QdB G B hB N hN hL hmul
  have ht := norm_add_le
    ((∑ n ∈ Icc 1 N, B n)*(Real.log (N:ℝ):ℂ) -
      ∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ))
    ((∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ)) -
      Qai G B N L N)
  rw [sub_add_sub_cancel] at ht
  nlinarith
lemma QdE (G B : ℕ → ℂ) (hB : OneBounded B)
    (N : ℕ) (hN : 1 ≤ N) {L : ℝ} (hL : 1 ≤ L)
    (hmul : ∀ p : ℕ, p.Prime → L < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m)
    {x : ℝ} (hNx : (N:ℝ) ≤ x) (hxN : x ≤ 2*N) :
    ‖(∑ n ∈ Icc 1 N, B n)*(Real.log x:ℂ) -
      Qai G B N L N‖ ≤
        (Qav+Real.log L+Qad+1+Real.log 2)*x := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 < x := hN0.trans_le hNx
  have hgap0 : 0 ≤ Real.log x-Real.log (N:ℝ) :=
    sub_nonneg.mpr (Real.log_le_log hN0 hNx)
  have hgap2 : Real.log x-Real.log (N:ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_log hx0 hxN
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hN0.ne'] at hh
    linarith
  have he : (∑ n ∈ Icc 1 N, B n)*(Real.log x:ℂ) -
      Qai G B N L N =
      (∑ n ∈ Icc 1 N, B n)*((Real.log x-Real.log (N:ℝ):ℝ):ℂ) +
      ((∑ n ∈ Icc 1 N, B n)*(Real.log (N:ℝ):ℂ) -
        Qai G B N L N) := by push_cast; ring
  have hC : 0 ≤ Qav+Real.log L+Qad+1+Real.log 2 := by
    have := QaR
    have := Qaz
    have := Real.log_nonneg hL
    positivity
  rw [he]
  calc
    _ ≤ ‖(∑ n ∈ Icc 1 N, B n)*((Real.log x-Real.log (N:ℝ):ℝ):ℂ)‖ +
        ‖(∑ n ∈ Icc 1 N, B n)*(Real.log (N:ℝ):ℂ) -
          Qai G B N L N‖ := norm_add_le _ _
    _ ≤ (N:ℝ)*Real.log 2 +
        (Qav+Real.log L+Qad+1)*(N:ℝ) := by
      apply add_le_add _ (QbS G B hB N hN hL hmul)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hgap0]
      exact mul_le_mul (QbI B hB N) hgap2 hgap0 (Nat.cast_nonneg N)
    _ = (Qav+Real.log L+Qad+1+Real.log 2)*(N:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hNx hC
lemma QdD (G B : ℕ → ℂ) (hB : OneBounded B)
    (N : ℕ) (hN : 1 ≤ N) {L : ℝ} (hL : 1 ≤ L)
    (hmul : ∀ p : ℕ, p.Prime → L < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m)
    {x : ℝ} (hx : 1 < x) (hNx : (N:ℝ) ≤ x) (hxN : x ≤ 2*N) :
    ‖(∑ n ∈ Icc 1 N, B n) - Qai G B N L N/(Real.log x:ℂ)‖ ≤
      (Qav+Real.log L+Qad+1+Real.log 2)*x/Real.log x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hlogC : (Real.log x:ℂ) ≠ 0 := by exact_mod_cast hlog.ne'
  have he : (∑ n ∈ Icc 1 N, B n) - Qai G B N L N/(Real.log x:ℂ) =
      ((∑ n ∈ Icc 1 N, B n)*(Real.log x:ℂ) -
        Qai G B N L N)/(Real.log x:ℂ) := by field_simp
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hlog]
  exact div_le_div_of_nonneg_right
    (QdE G B hB N hN hL hmul hNx hxN) hlog.le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
noncomputable def QaE (G B : ℕ → ℂ) (N : ℕ) (L : ℝ)
    (P : Finset ℕ) : ℂ :=
  ∑ p ∈ P, (Real.log (p:ℝ):ℂ)*G p*
    (Qai G B (N/p) L ((N/p:ℕ):ℝ)/(Real.log ((N:ℝ)/p):ℂ))
lemma QbT (G B : ℕ → ℂ) (hG : OneBounded G)
    (hB : OneBounded B) (N p : ℕ) (hp : p.Prime) :
    ‖(Real.log (p:ℝ):ℂ)*G p*(∑ m ∈ Icc 1 (N/p), B m)‖ ≤
      (N:ℝ)*(Real.log (p:ℝ)/p) := by
  have hp0 : (0:ℝ)< p := by exact_mod_cast hp.pos
  have hlog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hdiv : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p := by
    apply (le_div_iff₀ hp0).mpr
    exact_mod_cast Nat.div_mul_le_self N p
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
  calc
    _ ≤ Real.log (p:ℝ)*1*((N/p:ℕ):ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hG p hp.pos) hlog)
        (QbI B hB (N/p)) (norm_nonneg _) (by positivity)
    _ ≤ Real.log (p:ℝ)*((N:ℝ)/p) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv hlog
    _ = _ := by ring
lemma Qds (G B : ℕ → ℂ) (hG : OneBounded G)
    (hB : OneBounded B) {N : ℕ} (hN : 1 ≤ N) (L : ℝ) :
    ‖Qai G B N L N‖ ≤
      (N:ℝ)*(Real.log N+Qad) := by
  unfold Qai
  calc
    _ ≤ (N:ℝ)*∑ p ∈ mrtPrimeBand L N, Real.log (p:ℝ)/p := by
      rw [mul_sum]
      exact (norm_sum_le _ _).trans (sum_le_sum (fun p hp =>
        QbT G B hG hB N p (QaC hp)))
    _ ≤ (N:ℝ)*∑ p ∈ sievePrimesUpTo (N:ℝ), Real.log (p:ℝ)/p := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast
          (QaZ (N:ℝ) p hp).one_le)) (Nat.cast_nonneg p))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Qa6 (by exact_mod_cast hN)) (Nat.cast_nonneg N)
lemma Qdr (G B : ℕ → ℂ) (hG : OneBounded G)
    (hB : OneBounded B) (L : ℝ) {M : ℕ} {y : ℝ} (hy : 2 ≤ y) (hMy : (M:ℝ) ≤ y) :
    ‖Qai G B M L M/(Real.log y:ℂ)‖ ≤
      (1+Qad/Real.log 2)*y := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hly : 0 < Real.log y := htwo.trans_le hlog
  have hC := Qaz
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hly]
  by_cases hM : M = 0
  · subst M
    norm_num only [Nat.cast_zero]
    have he : mrtPrimeBand L 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hle := Qbf 0 (by norm_num) p (mem_sdiff.mp hp).1
      have hpos : (0:ℝ)< p := by exact_mod_cast (QaC hp).pos
      linarith
    rw [show Qai G B 0 L (0:ℝ) = 0 by
      simp only [Qai,he,sum_empty]]
    rw [norm_zero,zero_div]
    positivity
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
  have hLM : Real.log (M:ℝ) ≤ Real.log y :=
    Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hM)) hMy
  calc
    _ ≤ ((M:ℝ)*(Real.log M+Qad))/Real.log y :=
      div_le_div_of_nonneg_right (Qds G B hG hB hM1 L) hly.le
    _ ≤ (y*(Real.log y+Qad))/Real.log y := by
      apply div_le_div_of_nonneg_right _ hly.le
      exact mul_le_mul hMy (add_le_add hLM le_rfl)
        (add_nonneg (Real.log_nonneg (by exact_mod_cast hM1)) hC) (by linarith)
    _ = (1+Qad/Real.log y)*y := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (div_le_div_of_nonneg_left hC htwo hlog)) (by linarith)
theorem Qdz : ∃ C : ℝ, 0 < C ∧
    ∀ G B : ℕ → ℂ, OneBounded G → OneBounded B → ∀ (N : ℕ) (L v : ℝ),
      0 < N → Real.log 2 ≤ v → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ v ≤ Real.log ((N:ℝ)/p) ∧ Real.log ((N:ℝ)/p) < 2*v) →
      ‖QaE G B N L P‖ ≤ C*N*v := by
  let K := 1+Qad/Real.log 2
  let D := 1+2*Qad/Real.log 2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC := Qaz
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨K*D,mul_pos hK hD,?_⟩
  intro G B hG hB N L v hN hv P hP
  have hN0 : (0:ℝ)< N := by exact_mod_cast hN
  have hm := Qbo hN0 hv P hP
  have hp (p:ℕ) (hp:p∈P) :
      ‖(Real.log (p:ℝ):ℂ)*G p*
        (Qai G B (N/p) L ((N/p:ℕ):ℝ)/(Real.log ((N:ℝ)/p):ℂ))‖ ≤
        K*N*(Real.log (p:ℝ)/p) := by
    have hprime := (hP p hp).1
    have hp0 : (0:ℝ)< p := by exact_mod_cast hprime.pos
    have hy0 : 0 < (N:ℝ)/p := div_pos hN0 hp0
    have hy : (2:ℝ) ≤ (N:ℝ)/p :=
      (Real.log_le_log_iff (by norm_num) hy0).mp (hv.trans (hP p hp).2.1)
    have hquot : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p := by
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le))]
    calc
      _ ≤ Real.log (p:ℝ)*1*(K*((N:ℝ)/p)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hG p hprime.pos) (by positivity))
          (Qdr G B hG hB L hy hquot) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [K]; ring
  calc
    _ ≤ ∑ p ∈ P, ‖(Real.log (p:ℝ):ℂ)*G p*
        (Qai G B (N/p) L ((N/p:ℕ):ℝ)/(Real.log ((N:ℝ)/p):ℂ))‖ := norm_sum_le _ _
    _ ≤ K*N*∑ p ∈ P, Real.log (p:ℝ)/p := by rw [mul_sum]; exact sum_le_sum hp
    _ ≤ K*N*(D*v) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qbj (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) (t : ℝ) :
    LSeriesSummable (Qak f N) (1+(t:ℂ)*Complex.I) := by
  have hs := QeA (fun _ => (1:ℂ)) rfl
    (by intros; simp) (by intro n hn; simp) N t
  apply hs.norm.of_norm_bounded
  intro n
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term]
  by_cases hsm : n ∈ Nat.smoothNumbers (N+1)
  · simp only [LSeries.term, hn, ite_false, Qak, hsm, ite_true,
      norm_div, norm_one]
    exact div_le_div_of_nonneg_right (hf n (Nat.pos_of_ne_zero hn)) (norm_nonneg _)
  · simp [LSeries.term, hn, Qak, hsm]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex MeasureTheory
open _root_.Erdos970 (QaL Qal)
open scoped Classical
theorem QcZ [Fact Qau] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (f : ℕ → ℂ), OneBounded f →
    ∀ (N : ℕ) (x T A W R : ℝ) (m : ℕ), 0 < x → 0 < m → (m : ℝ) ≤ x →
      (∀ n : ℕ, x ≠ (n : ℝ)) → B ≤ T → 0 ≤ A → 0 ≤ W → 0 ≤ R →
    ∀ (P Q : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ)) →
      (∀ q ∈ Q, q.Prime) → ∀ a b : ℕ → ℂ,
      (∀ p ∈ P, ‖a p‖ ≤ R) → (∀ q ∈ Q, ‖b q‖ ≤ 1) →
      (∀ t ∈ Set.Icc (-T) T, ‖LSeries (Qak f N) (1 + (t : ℂ) * I)‖ ≤ A) →
      (∀ t : ℝ, ‖LSeries (Qak f N) (1 + (t : ℂ) * I)‖ ≤ W) →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊,
      (LSeries.convolution (Qar P (fun p => (Real.log (p : ℝ) : ℂ) * a p)) (LSeries.convolution (Qar Q (fun q => (Real.log (q : ℝ) : ℂ) * b q)) (Qak f N))) n‖ ≤
      (C * x * A) *
        (Real.sqrt (∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)) *
          Real.sqrt (∑ q ∈ Q, ‖b q‖ ^ 2 * (Real.log (q : ℝ) / q))) +
      40 * x * (R * ∑ p ∈ P, Real.log (p : ℝ) / p) *
        (∑ q ∈ Q, Real.log (q : ℝ) / q) * W / ((m / x) * T) +
      R * Real.log (x + m) ^ 2 * m := by
  obtain ⟨C, B, hC, hB, hmid⟩ := Qeq
  refine ⟨C, B, hC, hB, ?_⟩
  intro f hbound N x T A W R m hx hm hmx hxnat hBT hA hW hR P Q hP hQ a b ha hb hFA hFW
  let c : ℕ → ℂ := LSeries.convolution (Qar P (fun p => (Real.log (p : ℝ) : ℂ) * a p)) (LSeries.convolution (Qar Q (fun q => (Real.log (q : ℝ) : ℂ) * b q)) (Qak f N))
  let D := QaO P a
  let E := QaO Q b
  let F := fun t : ℝ => LSeries (Qak f N) (1 + (t : ℂ) * I)
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hsum (t : ℝ) : LSeriesSummable c (1 + (t : ℂ) * I) :=
    (QaU P _ _).convolution
      ((QaU Q _ _).convolution
        (Qbj f hbound N t))
  have hc : LSeriesSummable c 1 := by simpa using hsum 0
  have hline (t : ℝ) : LSeries c (1 + (t : ℂ) * I) = D t * E t * F t := by
    dsimp only [c]
    rw [LSeries_convolution' (QaU P _ _)
      ((QaU Q _ _).convolution
        (Qbj f hbound N t)),
      LSeries_convolution' (QaU Q _ _)
        (Qbj f hbound N t),
      QbO, QbO,
      Qb3 P a hPl t, Qb3 Q b hQ t]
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
      Qao x (m / x) (1 + (t : ℂ) * I)) := by
    simpa only [hline] using QcO c hc hx hδ
  have htail := Qfk D E F hx hδ hδ1 hT
    (mul_nonneg hR hpMass) hqMass hW
    (Qb2 P a hPl ha)
    (fun t => by simpa only [one_mul] using Qb2 Q b hQ hb t)
    hFW hint
  have hmiddle := hmid x (m / x) T A hx hδ hδ1 hBT hA P Q hP hQ a b F hFA
  have hcoeff (n : ℕ) : ‖c n‖ ≤ R * Real.log (n : ℝ) ^ 2 :=
    QeI _ _ _ hR
      (halasz_finite_prime_mangoldt_bound P a hPl hR ha)
      (fun n : ℕ => by simpa only [one_mul] using
        halasz_finite_prime_mangoldt_bound Q b hQ (R := 1) (by norm_num) hb n)
      (QeC f hbound N) n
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
  have hunsmooth := Qfn c hc hx m hm hxnat hboundary
  have hnorm := Qff
    (fun s => LSeries c s * Qao x (m / x) s)
  simp_rw [hline] at hnorm
  have hcompare := norm_add_le
    (Qal (fun s => LSeries c s * Qao x (m / x) s) 1)
    ((∑ n ∈ Icc 1 ⌊x⌋₊, c n) -
      Qal (fun s => LSeries c s * Qao x (m / x) s) 1)
  rw [add_sub_cancel, norm_sub_rev] at hcompare
  change ‖∑ n ∈ Icc 1 ⌊x⌋₊, c n‖ ≤ _
  dsimp only [D, E, QaO] at htail hnorm
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QdF (G B : ℕ → ℂ) (N M : ℕ) (hMN : M ≤ N)
    {R : ℝ} (hL : 0 ≤ R) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ q : ℕ, q.Prime → q ≤ M → (q ∈ Q ↔ R < (q:ℝ))) :
    (∑ n ∈ Icc 1 M,
      (LSeries.convolution (Qar Q (fun q => (Real.log (q:ℝ):ℂ)*G q)) (Qak B N)) n) = Qai G B M R M := by
  have hband : mrtPrimeBand R M = (Icc 1 M).filter (fun q => q∈Q) := by
    ext q
    constructor
    · intro hq
      have hp := QaC hq
      have hb := QaF hL (Nat.cast_nonneg M) hq
      have hqM : q ≤ M := by exact_mod_cast hb.2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hqM⟩,(hcover q hp hqM).mpr hb.1⟩
    · intro hq
      obtain ⟨hqM,hqQ⟩ := mem_filter.mp hq
      have hp := hQ q hqQ
      have hlarge := (hcover q hp (mem_Icc.mp hqM).2).mp hqQ
      apply mem_sdiff.mpr
      constructor
      · apply mem_filter.mpr
        exact ⟨by simpa only [Nat.floor_natCast,mem_Iic] using (mem_Icc.mp hqM).2,hp⟩
      · intro hsmall
        have hh := Qbf R hL q hsmall
        linarith
  rw [QbL,Qai,hband,sum_filter]
  apply sum_congr rfl
  intro q hq
  have hs : (∑ m ∈ Icc 1 (M/q), Qak B N m) =
      ∑ m ∈ Icc 1 (M/q), B m := by
    apply sum_congr rfl
    intro m hm
    exact QeB (mem_Icc.mp hm).1
      (((mem_Icc.mp hm).2.trans (Nat.div_le_self M q)).trans hMN)
  rw [hs]
  by_cases hqQ : q∈Q <;> simp [Qar,hqQ,mul_assoc]
lemma Qdy (G B : ℕ → ℂ) (N : ℕ)
    {R : ℝ} (hL : 0 ≤ R) (P Q : Finset ℕ) (hP : P ⊆ Icc 1 N)
    (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≤ N/p → (q∈Q ↔ R < (q:ℝ))) :
    (∑ n ∈ Icc 1 N,
      (LSeries.convolution (Qar P
        (fun p => (Real.log (p:ℝ):ℂ)*G p/(Real.log ((N:ℝ)/p):ℂ))) (LSeries.convolution (Qar Q (fun q => (Real.log (q:ℝ):ℂ)*G q)) (Qak B N))) n) = QaE G B N R P := by
  rw [Qde P _ _ N hP]
  unfold QaE
  apply sum_congr rfl
  intro p hp
  rw [QdF G B N (N/p) (Nat.div_le_self N p) hL Q hQ (hcover p hp)]
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
theorem Qdx [Fact Qau] : ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧
    ∀ (G B : ℕ → ℂ), OneBounded G → OneBounded B →
    ∀ (N m : ℕ) (R v T A W : ℝ), 0 ≤ R → 2 ≤ N → 0 < m → m ≤ N → Real.log 2 ≤ v →
      T₀ ≤ T → 0 ≤ A → 0 ≤ W →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ) ∧
      v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v) →
      (∀ t ∈ Set.Icc (-T) T, ‖LSeries (Qak B N) (1 + (t : ℂ) * I)‖ ≤ A) →
      (∀ t : ℝ, ‖LSeries (Qak B N) (1 + (t : ℂ) * I)‖ ≤ W) →
      ‖QaE G B N R P‖ ≤ C * N * A +
        C * N * v * W / (((m : ℝ) / ((N : ℝ) + 1 / 2)) * T) +
        (m : ℝ) / v * Real.log (3 * N) ^ 2 := by
  obtain ⟨C₀, T₀, hC₀, hT₀, htriple⟩ := QcZ
  obtain ⟨K, hK, hweights⟩ := QcT
  let U := 1 + 2 * Qad / Real.log 2
  let V := 2 + Qad / Real.log 2
  let C := 2 * C₀ * K + 80 * U * V
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM := Qaz
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, T₀, hC, hT₀, ?_⟩
  intro G B hG hB N m R v T A W hL hN hm hmN hv hBT hA hW P hP hFA hFW
  let x : ℝ := (N : ℝ) + 1 / 2
  let Q := mrtPrimeBand R (Real.exp (2 * v))
  let a := fun p : ℕ => G p / (Real.log ((N : ℝ) / p) : ℂ)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx : 0 < x := by dsimp [x]; positivity
  have hxle : x ≤ 2 * N := by
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [x]
    linarith
  have hv0 : 0 < v := htwo.trans_le hv
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < T₀) hBT
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmle : (m : ℝ) ≤ x := by
    have hmr : (m : ℝ) ≤ N := by exact_mod_cast hmN
    dsimp [x]
    linarith
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hPb : ∀ p ∈ P, p.Prime ∧ v ≤ Real.log ((N : ℝ) / p) ∧
      Real.log ((N : ℝ) / p) < 2 * v := fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩
  have hQl : ∀ q ∈ Q, q.Prime := fun _ hq => QaC hq
  have hQb : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ Real.exp (2 * v) := fun q hq =>
    ⟨hQl q hq, (QaF hL (Real.exp_pos _).le hq).2⟩
  have hPsub : P ⊆ Icc 1 N := by
    intro p hp
    have he := (Qbn hN0 (hPl p hp) (hP p hp).2.2.1 (hP p hp).2.2.2).2
    have hdiv : (N : ℝ) / Real.exp v ≤ N :=
      div_le_self hN0.le (Real.one_le_exp_iff.mpr hv0.le)
    exact mem_Icc.mpr ⟨(hPl p hp).pos, by exact_mod_cast he.trans hdiv⟩
  have hcover : ∀ p ∈ P, ∀ q, q.Prime → q ≤ N / p → (q ∈ Q ↔ R < (q:ℝ)) := by
    intro p hp q hq hqN
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPl p hp).pos
    have hcut : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    have hy0 : 0 < (N : ℝ) / p := div_pos hN0 hp0
    have hupper := (Real.log_lt_iff_lt_exp hy0).mp (hP p hp).2.2.2
    have hqr : (q : ℝ) ≤ Real.exp (2 * v) := (by exact_mod_cast hqN : (q : ℝ) ≤ ((N / p : ℕ) : ℝ)).trans
      (hcut.trans hupper.le)
    constructor
    · intro hmem
      exact (QaF hL (Real.exp_pos _).le hmem).1
    · intro hlarge
      apply mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨mem_Iic.mpr
        ((Nat.le_floor_iff (Real.exp_pos _).le).mpr hqr),hq⟩,?_⟩
      intro hsmall
      exact (not_le_of_gt hlarge) (Qbf R hL q hsmall)
  have ha : ∀ p ∈ P, ‖a p‖ ≤ v⁻¹ := fun p hp =>
    QbF G hG hv0 (hPl p hp).pos (hP p hp).2.2.1
  have hb : ∀ q ∈ Q, ‖G q‖ ≤ 1 := fun q hq => hG q (hQl q hq).pos
  have hestimate := htriple B hB N x T A W (v⁻¹) m hx hm hmle
    (QfB N) hBT hA hW (inv_nonneg.mpr hv0.le) P Q
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hQl a G ha hb hFA hFW
  have heqa : (fun p : ℕ => (Real.log (p : ℝ) : ℂ) * a p) =
      fun p : ℕ => (Real.log (p : ℝ) : ℂ) * G p / (Real.log ((N : ℝ) / p) : ℂ) := by
    funext p
    dsimp [a]
    ring
  rw [show ⌊x⌋₊ = N from QfA N, heqa,
    Qdy G B N hL P Q hPsub hQl hcover] at hestimate
  have hweight := hweights G hG N v hN0 hv P Q hPb hQb
  have hpMass : (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ U * v :=
    Qbo hN0 hv P hPb
  have hqMass : (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ V * v := by
    have hq := Qb4 (Y := Real.exp (2 * v))
      (Real.one_le_exp_iff.mpr (by linarith)) Q hQb
    rw [Real.log_exp] at hq
    have hscale := mul_le_mul_of_nonneg_left hv
      (show 0 ≤ Qad / Real.log 2 from div_nonneg hM htwo.le)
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
  change ‖QaE G B N R P‖ ≤ _ at hestimate ⊢
  calc
    _ ≤ _ := hestimate
    _ ≤ (C₀ * (2 * N) * A) * K +
        40 * (2 * N) * (U * (V * v)) * W / ((m / x) * T) +
        v⁻¹ * Real.log (3 * N) ^ 2 * m := by
      apply add_le_add
      · apply add_le_add
        · calc
            _ ≤ (C₀ * x * A) * K := mul_le_mul_of_nonneg_left hweight (by positivity)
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
    _ ≤ C * N * A + C * N * v * W / ((m / x) * T) +
        (m : ℝ) / v * Real.log (3 * N) ^ 2 := by
      have hfirst := mul_le_mul_of_nonneg_right hcmain (show 0 ≤ (N : ℝ) * A by positivity)
      have hlast := mul_le_mul_of_nonneg_right hctail
        (show 0 ≤ (N : ℝ) * v * W / ((m / x) * T) by positivity)
      ring_nf at hfirst hlast ⊢
      linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaM (G B : ℕ → ℂ) (N : ℕ) (R : ℝ) : ℂ :=
  QaE G B N R (mrtPrimeBand R ((N:ℝ)/2))
noncomputable def QaP (R : ℝ) : ℝ :=
  Qav+Real.log R+Qad+1+Real.log 2
lemma Qdw {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ QaP R := by
  have := QaR
  have := Qaz
  have := Real.log_nonneg hR
  unfold QaP
  positivity
theorem Qdt (G B : ℕ → ℂ) (hG : OneBounded G) (hB : OneBounded B)
    (N : ℕ) {R : ℝ} (hR : 1 ≤ R)
    (hmul : ∀ p : ℕ, p.Prime → R < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m) :
    ‖Qai G B N R ((N:ℝ)/2)-QaM G B N R‖ ≤
      QaP R*(N:ℝ)*∑ p ∈ mrtPrimeBand R ((N:ℝ)/2),
        Real.log (p:ℝ)/((p:ℝ)*Real.log ((N:ℝ)/p)) := by
  unfold Qai QaM QaE
  rw [← sum_sub_distrib,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  have hprime := QaC hp
  have hb := QaF (by linarith : 0 ≤ R) (by positivity : (0:ℝ)≤(N:ℝ)/2) hp
  have hpN : 2*p ≤ N := by exact_mod_cast (show 2*(p:ℝ)≤ N by linarith)
  obtain ⟨hM,hMx,hxM⟩ := Qda hprime.pos hpN
  have hp0 : (0:ℝ)< p := by exact_mod_cast hprime.pos
  have hx : 1 < (N:ℝ)/p := by
    have hh : (2:ℝ)≤(N:ℝ)/p := (le_div_iff₀ hp0).mpr (by linarith)
    linarith
  have hlog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
  rw [← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
  calc
    _ ≤ Real.log (p:ℝ)*1*(QaP R*((N:ℝ)/p)/Real.log ((N:ℝ)/p)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (hG p hprime.pos) hlog
      · exact QdD G B hB (N/p) hM hR hmul hx hMx hxM
      · exact norm_nonneg _
      · positivity
    _ = _ := by ring
lemma QdG (G B : ℕ → ℂ) (hG : OneBounded G)
    (hB : OneBounded B) (N : ℕ) {R : ℝ} (hR : 1 ≤ R) (hRN : R ≤ (N:ℝ)/2) :
    ‖Qai G B N R N-
      Qai G B N R ((N:ℝ)/2)‖ ≤
      (N:ℝ)*(Real.log 2+2*Qad) := by
  have hsub : mrtPrimeBand R ((N:ℝ)/2) ⊆ mrtPrimeBand R N := by
    apply sdiff_subset_sdiff_left
    exact Qbe (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have he : mrtPrimeBand R N \ mrtPrimeBand R ((N:ℝ)/2) = mrtPrimeBand ((N:ℝ)/2) N := by
    ext p
    simp only [mrtPrimeBand,mem_sdiff]
    have hRsub := Qbe hRN
    tauto
  unfold Qai
  rw [← sum_sdiff hsub,he,add_sub_cancel_right]
  calc
    _ ≤ (N:ℝ)*∑ p ∈ mrtPrimeBand ((N:ℝ)/2) N, Real.log (p:ℝ)/p := by
      rw [mul_sum]
      exact (norm_sum_le _ _).trans (sum_le_sum (fun p hp =>
        QbT G B hG hB N p (QaC hp)))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Qfe (by linarith : (2:ℝ)≤ N)) (Nat.cast_nonneg N)
theorem Qdv (G B : ℕ → ℂ) (hG : OneBounded G) (hB : OneBounded B)
    (N : ℕ) {R : ℝ} (hR : 1 ≤ R) (hRN : R ≤ (N:ℝ)/2)
    (hmul : ∀ p : ℕ, p.Prime → R < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m) :
    Real.log (N:ℝ)*‖∑ n ∈ Icc 1 N, B n‖ ≤ ‖QaM G B N R‖ +
      (N:ℝ)*((Qav+Real.log R+3*Qad+1+Real.log 2)+
        QaP R*(Real.log (Real.log N)-Real.log (Real.log 2)+
          2*Qad/Real.log 2)) := by
  have hN : 1 ≤ N := by exact_mod_cast (show (1:ℝ)≤ N by linarith)
  have hp := QbS G B hB N hN hR hmul
  have hu := QdG G B hG hB N hR hRN
  have hd := Qdt G B hG hB N hR hmul
  have hm := mul_le_mul_of_nonneg_left (Qc7 hR hRN)
    (mul_nonneg (Qdw hR) (Nat.cast_nonneg N))
  have hn := norm_add_le (QaM G B N R)
    (Qai G B N R ((N:ℝ)/2)-QaM G B N R)
  rw [add_sub_cancel] at hn
  have ht := norm_add_le (Qai G B N R ((N:ℝ)/2))
    (Qai G B N R N-Qai G B N R ((N:ℝ)/2))
  rw [add_sub_cancel] at ht
  have hs := norm_add_le (Qai G B N R N)
    ((∑ n ∈ Icc 1 N, B n)*(Real.log (N:ℝ):ℂ)-Qai G B N R N)
  rw [add_sub_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hN))] at hs
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
theorem Qdu [Fact Qau] : ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧
    ∀ (G B : ℕ → ℂ), OneBounded G → OneBounded B →
    ∀ (N m : ℕ) (R T V W M : ℝ), 2 ≤ N → 0 < m → m ≤ N →
      1 ≤ R → T ^ 2 ≤ R → T₀ ≤ T → Real.log N ≤ V → 0 ≤ W → 0 ≤ M →
      (∀ t ∈ Set.Icc (-T) T,
        ‖LSeries (Qak B N) (1 + (t : ℂ) * I)‖ ≤ V * Real.exp (-M)) →
      (∀ t : ℝ, ‖LSeries (Qak B N) (1 + (t : ℂ) * I)‖ ≤ W) →
      ‖QaM G B N R‖ ≤
        C * N * V * (M + 1) * Real.exp (-M) +
        C * N * W * Real.log N / (((m : ℝ) / ((N : ℝ) + 1 / 2)) * T) +
        C * m * Real.log (3 * N) ^ 2 := by
  obtain ⟨C₁, T₀, hC₁, hT₀, hanalytic⟩ := Qdx
  obtain ⟨C₂, hC₂, htrivial⟩ := Qdz
  obtain ⟨K, hK, hgeometric⟩ := QcW
  let D := C₁ + C₂
  let C := 1 + D * K + 2 * D + 2 / Real.log 2
  have hD : 0 < D := add_pos hC₁ hC₂
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, T₀, hC, hT₀, ?_⟩
  intro G B hG hB N m R T V W M hN hm hmN hR hTR hBT hNV hW hM hFA hFW
  let P := mrtPrimeBand R ((N : ℝ) / 2)
  let J := halaszBandIndex (Real.log (N : ℝ)) + 1
  let A := V * Real.exp (-M)
  let δ := (m : ℝ) / ((N : ℝ) + 1 / 2)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNlog : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlog0 : 0 < Real.log (N : ℝ) := htwo.trans_le hNlog
  have hV : 0 ≤ V := hlog0.le.trans hNV
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < T₀) hBT
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC₁D : C₁ ≤ D := by dsimp [D]; linarith
  have hC₂D : C₂ ≤ D := by dsimp [D]; linarith
  have hPl (p : ℕ) (hp : p ∈ P) : p.Prime := QaC hp
  have hpbounds (p : ℕ) (hp : p ∈ P) : Real.log 2 ≤ Real.log ((N : ℝ) / p) ∧
      Real.log ((N : ℝ) / p) ≤ Real.log (N : ℝ) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPl p hp).pos
    have hb := QaF (show 0 ≤ R by linarith) (by positivity) hp
    have hquot : (2 : ℝ) ≤ (N : ℝ) / p := (le_div_iff₀ hp0).mpr (by linarith)
    exact ⟨Real.log_le_log (by norm_num) hquot,
      Real.log_le_log (div_pos hN0 hp0) (div_le_self hN0.le (by exact_mod_cast (hPl p hp).one_le))⟩
  have hpart : QaM G B N R =
      ∑ j ∈ range J, QaE G B N R (QaN P N j) := by
    exact Qed P (fun p hp => (hpbounds p hp).2) _
  have hpiece (j : ℕ) : ‖QaE G B N R (QaN P N j)‖ ≤
      D * N * min A (halaszBandScale j) +
      D * N * halaszBandScale j * W / (δ * T) +
      (m : ℝ) / halaszBandScale j * Real.log (3 * N) ^ 2 := by
    let v := halaszBandScale j
    have hv : Real.log 2 ≤ v := QcX j
    have hv0 : 0 < v := htwo.trans_le hv
    have hPb : ∀ p ∈ QaN P N j, p.Prime ∧
        v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v := by
      intro p hp
      exact ⟨hPl p (mem_filter.mp hp).1,
        Qec P (fun p hp => (hpbounds p hp).1) hp⟩
    have hPbig : ∀ p ∈ QaN P N j, p.Prime ∧ T ^ 2 ≤ (p : ℝ) ∧
        v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v := by
      intro p hp
      have hpp := (mem_filter.mp hp).1
      have hb := QaF (show 0 ≤ R by linarith) (by positivity) hpp
      exact ⟨(hPb p hp).1, hTR.trans hb.1.le, (hPb p hp).2⟩
    have ht := htrivial G B hG hB N R v (by omega) hv _ hPb
    have ha := hanalytic G B hG hB N m R v T A W (by linarith) hN hm hmN hv hBT hA hW _ hPbig hFA hFW
    have htD : ‖QaE G B N R (QaN P N j)‖ ≤ D * N * v :=
      ht.trans (by gcongr)
    have haD : ‖QaE G B N R (QaN P N j)‖ ≤
        D * N * A + D * N * v * W / (δ * T) + (m : ℝ) / v * Real.log (3 * N) ^ 2 :=
      ha.trans (by gcongr)
    change ‖QaE G B N R (QaN P N j)‖ ≤
      D * N * min A v + D * N * v * W / (δ * T) + (m : ℝ) / v * Real.log (3 * N) ^ 2
    by_cases hvA : v ≤ A
    · rw [min_eq_right hvA]
      have herr : 0 ≤ D * N * v * W / (δ * T) + (m : ℝ) / v * Real.log (3 * N) ^ 2 := by positivity
      linarith
    · rw [min_eq_left (le_of_not_ge hvA)]
      exact haD
  have htop : halaszBandScale J ≤ 2 * Real.log (N : ℝ) := by
    have hb := (QbG hNlog).1
    have he : halaszBandScale J = 2 * halaszBandScale (halaszBandIndex (Real.log (N : ℝ))) := by
      dsimp [J, halaszBandScale]
      rw [pow_succ]
      ring
    rw [he]
    linarith
  have hmin := hgeometric J V M hV hM (htop.trans (by linarith))
  have hscales := (QbH J).trans htop
  have hinverses := QcS J
  have hsum : ‖QaM G B N R‖ ≤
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
  have hc1 : D * K ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 2 / Real.log 2 by positivity]
  have hc2 : 2 * D ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ D * K by positivity, show 0 ≤ 2 / Real.log 2 by positivity]
  have hc3 : 2 / Real.log 2 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ D * K by positivity]
  calc
    _ ≤ _ := hsum
    _ ≤ (D * N) * (K * V * (M + 1) * Real.exp (-M)) +
        (D * N * W / (δ * T)) * (2 * Real.log (N : ℝ)) +
        ((m : ℝ) * Real.log (3 * N) ^ 2) * (2 / Real.log 2) := by
      gcongr
    _ = (D * K) * N * V * (M + 1) * Real.exp (-M) +
        (2 * D) * N * W * Real.log N / (δ * T) +
        (2 / Real.log 2) * m * Real.log (3 * N) ^ 2 := by ring
    _ ≤ _ := by gcongr
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def QaQ : ℝ :=
  (Qav+3*Qad+1+Real.log 2+1)+
    (Qav+Qad+1+Real.log 2+1)*
      (1+|QaD|)
lemma QcH : 0 ≤ QaQ := by
  have := QaR
  have := Qaz
  have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold QaQ
  positivity
lemma QdC (G B : ℕ → ℂ) (hG : OneBounded G)
    (hB : OneBounded B) (N : ℕ) {R : ℝ} (hR : 1 ≤ R) (hRN : R ≤ (N:ℝ)/2)
    (hll : 1 ≤ Real.log (Real.log (N:ℝ)))
    (hmul : ∀ p : ℕ, p.Prime → R < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m) :
    Real.log (N:ℝ)*‖∑ n ∈ Icc 1 N, B n‖ ≤ ‖QaM G B N R‖ +
      QaQ*(N:ℝ)*(1+Real.log R)*Real.log (Real.log N) := by
  have hh := Qdv G B hG hB N hR hRN hmul
  let A := Qav+3*Qad+1+Real.log 2
  let E := Qav+Qad+1+Real.log 2
  let r := Real.log R
  let l := Real.log (Real.log (N:ℝ))
  have hA : 0 ≤ A := by
    dsimp [A]
    have := QaR
    have := Qaz
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hE : 0 ≤ E := by
    dsimp [E]
    have := QaR
    have := Qaz
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hr : 0 ≤ r := Real.log_nonneg hR
  have hl : 1 ≤ l := hll
  have hb : A+r ≤ (A+1)*(1+r)*l := by
    calc
      _ ≤ (A+1)*(1+r) := by nlinarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hl
  have he : E+r ≤ (E+1)*(1+r) := by nlinarith
  have hd : l+QaD ≤ (1+|QaD|)*l := by
    have ha := le_abs_self QaD
    have hb := le_mul_of_one_le_right (abs_nonneg QaD) hl
    nlinarith
  have hc : (E+r)*(l+QaD) ≤
      ((E+1)*(1+r))*((1+|QaD|)*l) := by
    calc
      _ ≤ (E+r)*((1+|QaD|)*l) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)
  have hs : A+r+(E+r)*(l+QaD) ≤
      QaQ*(1+r)*l := by
    dsimp [QaQ]
    change A+r+(E+r)*(l+QaD) ≤
      ((A+1)+(E+1)*(1+|QaD|))*(1+r)*l
    nlinarith
  have hn := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N : (0:ℝ)≤ N)
  dsimp [QaP] at hh
  dsimp [A,E,r,l,QaD] at hn
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped ComplexConjugate
lemma Qf9 : Monotone (fun x : ℝ => Real.exp x - x ^ 2) := by
  apply monotone_of_hasDerivAt_nonneg
    (f' := fun x => Real.exp x - 2 * x)
  · intro x
    convert! (Real.hasDerivAt_exp x).sub ((hasDerivAt_id x).pow 2) using 1 <;>
      first | rfl | norm_num
  · intro x
    exact sub_nonneg.mpr Real.two_mul_le_exp
theorem Qf5 (a θ : ℝ) :
    Real.exp a + Real.exp (-a) - 2 * Real.cos θ ≤
      Real.exp (Real.sqrt (a ^ 2 + θ ^ 2)) := by
  have hs : 0 ≤ a ^ 2 + θ ^ 2 := by positivity
  have ha : |a| ≤ Real.sqrt (a ^ 2 + θ ^ 2) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg θ])
  have hm := Qf9 ha
  change Real.exp |a| - |a| ^ 2 ≤
    Real.exp (Real.sqrt (a ^ 2 + θ ^ 2)) - Real.sqrt (a ^ 2 + θ ^ 2) ^ 2 at hm
  rw [sq_abs, Real.sq_sqrt hs] at hm
  have he : Real.exp a + Real.exp (-a) ≤ Real.exp |a| + 1 := by
    by_cases ha0 : 0 ≤ a
    · rw [abs_of_nonneg ha0]
      have hh : Real.exp (-a) ≤ 1 := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (by linarith : -a ≤ 0)
      linarith
    · rw [abs_of_neg (lt_of_not_ge ha0)]
      have hh : Real.exp a ≤ 1 := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (le_of_not_ge ha0)
      linarith
  have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
  linarith
lemma Qf7 (z : ℂ) :
    ‖Complex.exp (z / 2) - Complex.exp (-z / 2)‖ ^ 2 =
      Real.exp z.re + Real.exp (-z.re) - 2 * Real.cos z.im := by
  have hp : z / 2 + conj (-z / 2) = (z.im : ℂ) * Complex.I := by
    simp only [map_div₀, map_neg, map_ofNat]
    apply Complex.ext
    · simp
      ring
    · simp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.norm_exp, Complex.norm_exp, ← Complex.exp_conj, ← Complex.exp_add, hp]
  have h1 : Real.exp (z / 2).re ^ 2 = Real.exp z.re := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp
    ring
  have h2 : Real.exp (-z / 2).re ^ 2 = Real.exp (-z.re) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp
    ring
  rw [h1, h2]
  simp [Complex.exp_re]
theorem Qf6 (z : ℂ) :
    ‖Complex.exp (z / 2) - Complex.exp (-z / 2)‖ ≤ Real.exp (‖z‖ / 2) := by
  have hsq := Qf5 z.re z.im
  rw [← Complex.norm_eq_sqrt_sq_add_sq, ← Qf7] at hsq
  have he : Real.exp (‖z‖ / 2) ^ 2 = Real.exp ‖z‖ := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [← he] at hsq
  nlinarith [norm_nonneg (Complex.exp (z / 2) - Complex.exp (-z / 2)),
    Real.exp_pos (‖z‖ / 2)]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped ComplexConjugate
lemma Qcu {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 - z)⁻¹‖ ≤ ‖z‖ + ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := by linarith
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - ‖z‖)).mpr
    linarith
  have hr : ‖Complex.log (1 - z)⁻¹ - z‖ ≤ ‖z‖ ^ 2 := by
    apply (Complex.norm_log_one_sub_inv_sub_self_le hz1).trans
    calc
      _ ≤ ‖z‖ ^ 2 * 2 / 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  calc
    _ = ‖(Complex.log (1 - z)⁻¹ - z) + z‖ := by congr 1; ring
    _ ≤ ‖Complex.log (1 - z)⁻¹ - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ _ := by linarith
lemma Qf8 (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤
      Real.sqrt ‖Complex.exp z‖ * Real.exp (‖z‖ / 2) := by
  have hf : Complex.exp z - 1 = Complex.exp (z / 2) *
      (Complex.exp (z / 2) - Complex.exp (-z / 2)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show z / 2 + z / 2 = z by ring,
      show z / 2 + -z / 2 = 0 by ring, Complex.exp_zero]
  rw [hf, norm_mul]
  have he : ‖Complex.exp (z / 2)‖ = Real.sqrt ‖Complex.exp z‖ := by
    rw [Complex.norm_exp, Complex.norm_exp, Complex.div_ofNat_re, Real.exp_half]
  rw [he]
  exact mul_le_mul_of_nonneg_left (Qf6 z) (Real.sqrt_nonneg _)
lemma Qcs {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1 / 2) :
    Complex.exp (∑ i ∈ S, Complex.log (1 - z i)⁻¹) =
      ∏ i ∈ S, (1 - z i)⁻¹ := by
  rw [Complex.exp_sum]
  apply prod_congr rfl
  intro i hi
  apply Complex.exp_log
  apply inv_ne_zero
  intro he
  have hez : z i = 1 := (sub_eq_zero.mp he).symm
  have := hz i hi
  simp only [hez, norm_one] at this
  norm_num at this
theorem Qf3 {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1 / 2) :
    ‖(∏ i ∈ S, (1 - z i)⁻¹) - 1‖ ≤
      Real.sqrt ‖∏ i ∈ S, (1 - z i)⁻¹‖ *
        Real.exp ((∑ i ∈ S, (‖z i‖ + ‖z i‖ ^ 2)) / 2) := by
  have he := Qcs S z hz
  have hb := Qf8 (∑ i ∈ S, Complex.log (1 - z i)⁻¹)
  rw [he] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => Qcu (hz i hi))
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped Classical
lemma Qf2 {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1 / 2) :
    ‖∏ i ∈ S, (1 - z i)⁻¹‖ ≤
      Real.sqrt ‖∏ i ∈ S, (1 - z i)⁻¹‖ *
        Real.exp ((∑ i ∈ S, (‖z i‖ + ‖z i‖ ^ 2)) / 2) := by
  let L : ℂ := ∑ i ∈ S, Complex.log (1 - z i)⁻¹
  have he : Complex.exp L = ∏ i ∈ S, (1 - z i)⁻¹ := Qcs S z hz
  have hnorm : ‖∏ i ∈ S, (1 - z i)⁻¹‖ = Real.exp L.re := by
    rw [← he, Complex.norm_exp]
  have hL : L.re ≤ ∑ i ∈ S, (‖z i‖ + ‖z i‖ ^ 2) :=
    (Complex.re_le_norm L).trans ((norm_sum_le _ _).trans
      (sum_le_sum fun i hi => Qcu (hz i hi)))
  rw [hnorm, ← Real.exp_half, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)
theorem Qf1 {ι κ : Type*} (R : Finset ι) (J : Finset κ)
    (P : κ → Finset ι) (z : ι → ℂ)
    (hR : ∀ i ∈ R, ‖z i‖ ≤ 1 / 2)
    (hP : ∀ j ∈ J, ∀ i ∈ P j, ‖z i‖ ≤ 1 / 2) :
    ‖(∏ i ∈ R, (1 - z i)⁻¹) *
        ∏ j ∈ J, ((∏ i ∈ P j, (1 - z i)⁻¹) - 1)‖ ≤
      Real.sqrt ‖(∏ i ∈ R, (1 - z i)⁻¹) * ∏ j ∈ J, ∏ i ∈ P j, (1 - z i)⁻¹‖ *
        Real.exp (((∑ i ∈ R, (‖z i‖ + ‖z i‖ ^ 2)) +
          ∑ j ∈ J, ∑ i ∈ P j, (‖z i‖ + ‖z i‖ ^ 2)) / 2) := by
  have hb := Qf2 R z hR
  have hp := prod_le_prod
    (fun j (_ : j ∈ J) => norm_nonneg ((∏ i ∈ P j, (1 - z i)⁻¹) - 1))
    (fun j hj => Qf3 (P j) z (hP j hj))
  rw [norm_mul, norm_prod (f := fun j => (∏ i ∈ P j, (1 - z i)⁻¹) - 1)]
  calc
    _ ≤ (Real.sqrt ‖∏ i ∈ R, (1 - z i)⁻¹‖ *
          Real.exp ((∑ i ∈ R, (‖z i‖ + ‖z i‖ ^ 2)) / 2)) *
        ∏ j ∈ J, (Real.sqrt ‖∏ i ∈ P j, (1 - z i)⁻¹‖ *
          Real.exp ((∑ i ∈ P j, (‖z i‖ + ‖z i‖ ^ 2)) / 2)) := by
      exact mul_le_mul hb hp (prod_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    _ = _ := by
      rw [prod_mul_distrib, ← Real.sqrt_prod J (fun _ _ => norm_nonneg _),
        ← Real.exp_sum, ← norm_prod, norm_mul, Real.sqrt_mul (norm_nonneg _),
        ← sum_div]
      rw [show ((∑ i ∈ R, (‖z i‖ + ‖z i‖ ^ 2)) +
          ∑ j ∈ J, ∑ i ∈ P j, (‖z i‖ + ‖z i‖ ^ 2)) / 2 =
          (∑ i ∈ R, (‖z i‖ + ‖z i‖ ^ 2)) / 2 +
          (∑ j ∈ J, ∑ i ∈ P j, (‖z i‖ + ‖z i‖ ^ 2)) / 2 by ring,
        Real.exp_add]
      ring
theorem Qgf {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (J : Finset κ)
    (P : κ → Finset ι) (z : ι → ℂ)
    (hsub : ∀ j ∈ J, P j ⊆ S) (hdis : Set.PairwiseDisjoint (J : Set κ) P)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1 / 2) :
    ‖(∏ i ∈ S \ J.biUnion P, (1 - z i)⁻¹) *
        ∏ j ∈ J, ((∏ i ∈ P j, (1 - z i)⁻¹) - 1)‖ ≤
      Real.sqrt ‖∏ i ∈ S, (1 - z i)⁻¹‖ *
        Real.exp ((∑ i ∈ S, (‖z i‖ + ‖z i‖ ^ 2)) / 2) := by
  have hU : J.biUnion P ⊆ S := by
    intro i hi
    obtain ⟨j, hj, hip⟩ := mem_biUnion.mp hi
    exact hsub j hj hip
  have hp := Qf1 (S \ J.biUnion P) J P z
    (fun i hi => hz i (mem_sdiff.mp hi).1) (fun j hj i hi => hz i (hsub j hj hi))
  rw [← prod_biUnion hdis, prod_sdiff hU, ← sum_biUnion hdis, sum_sdiff hU] at hp
  exact hp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QfW {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (J I : Finset κ)
    (P : κ → Finset ι) (hI : I ⊆ J) (hsub : ∀ j ∈ J, P j ⊆ S)
    (hdis : Set.PairwiseDisjoint (J : Set κ) P) :
    S \ I.biUnion P = (S \ J.biUnion P) ∪ (J \ I).biUnion P := by
  ext p
  constructor
  · intro hp
    rcases mem_sdiff.mp hp with ⟨hpS, hpI⟩
    by_cases hpJ : p ∈ J.biUnion P
    · obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hpJ
      have hjI : j ∉ I := fun hi => hpI (mem_biUnion.mpr ⟨j, hi, hpj⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_sdiff.mpr ⟨hj, hjI⟩, hpj⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hpS, hpJ⟩)
  · intro hp
    rcases mem_union.mp hp with hp | hp
    · rcases mem_sdiff.mp hp with ⟨hpS, hpJ⟩
      refine mem_sdiff.mpr ⟨hpS, ?_⟩
      intro hpI
      obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hpI
      exact hpJ (mem_biUnion.mpr ⟨j, hI hj, hpj⟩)
    · obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp
      rcases mem_sdiff.mp hj with ⟨hjJ, hjI⟩
      refine mem_sdiff.mpr ⟨hsub j hjJ hpj, ?_⟩
      intro hpI
      obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hpI
      have hne : i ≠ j := fun he => hjI (he ▸ hi)
      exact Finset.disjoint_left.mp (hdis (hI hi) hjJ hne) hpi hpj
lemma QfX {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (J I : Finset κ)
    (P : κ → Finset ι) :
    Disjoint (S \ J.biUnion P) ((J \ I).biUnion P) := by
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp'
  exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨j, (mem_sdiff.mp hj).1, hpj⟩)
theorem QfY {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (J I : Finset κ)
    (P : κ → Finset ι) (a : ι → ℂ) (hI : I ⊆ J)
    (hsub : ∀ j ∈ J, P j ⊆ S) (hdis : Set.PairwiseDisjoint (J : Set κ) P) :
    (∏ p ∈ S \ I.biUnion P, a p) =
      (∏ p ∈ S \ J.biUnion P, a p) * ∏ j ∈ J \ I, ∏ p ∈ P j, a p := by
  rw [QfW S J I P hI hsub hdis,
    prod_union (QfX S J I P)]
  congr 1
  exact prod_biUnion (fun i hi j hj hij =>
    hdis (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hij)
theorem Qf4 {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (J : Finset κ)
    (P : κ → Finset ι) (a : ι → ℂ)
    (hsub : ∀ j ∈ J, P j ⊆ S) (hdis : Set.PairwiseDisjoint (J : Set κ) P) :
    (∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card * ∏ p ∈ S \ I.biUnion P, a p) =
      (∏ p ∈ S \ J.biUnion P, a p) *
        ∏ j ∈ J, ((∏ p ∈ P j, a p) - 1) := by
  rw [prod_sub, mul_sum]
  apply sum_congr rfl
  intro I hI
  rw [QfY S J I P a (mem_powerset.mp hI) hsub hdis,
    prod_const_one, mul_one]
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
noncomputable def Qat (F : ℕ → ℂ) (P : Finset ℕ) (n : ℕ) : ℂ :=
  F n * (mrtPrimeMask P n : ℂ)
lemma QfE (F : ℕ → ℂ) (hF : F 1 = 1)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : Qat F P 1 = 1 := by
  simp only [Qat, hF, Qco P hP, Complex.ofReal_one, mul_one]
lemma QfD (F : ℕ → ℂ)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Qat F P (m * n) =
      Qat F P m * Qat F P n := by
  simp only [Qat, hF m n hm hn, Qcn P hP,
    Complex.ofReal_mul]
  ring
lemma QfF (F : ℕ → ℂ) (hF : OneBounded F)
    (P : Finset ℕ) : OneBounded (Qat F P) := by
  intro n hn
  by_cases h : mrtPrimeAvoids P n
  · simpa [Qat, mrtPrimeMask, h] using hF n hn
  · simp [Qat, mrtPrimeMask, h]
lemma QfG (F : ℕ → ℂ) (P : Finset ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term (Qat F P) s n =
      (mrtPrimeMask P n : ℂ) * LSeries.term F s n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Qat]
  ring
theorem Qgd (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (hFb : OneBounded F) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) (t : ℝ) :
    HasSum (fun n : Nat.smoothNumbers (N + 1) =>
      LSeries.term (Qat F P) (1 + (t : ℂ) * Complex.I) n)
      (∏ p ∈ primesUpTo N \ P, (1 - Qap F t p)⁻¹) := by
  have hs := (Qcx (Qat F P)
    (QfE F hF1 P hP) (QfD F hF P hP)
    (QfF F hFb P) N t).2
  have he : (∏ p ∈ primesUpTo N,
      (1 - Qap (Qat F P) t p)⁻¹) =
      ∏ p ∈ primesUpTo N \ P, (1 - Qap F t p)⁻¹ := by
    have hset : primesUpTo N \ P = (primesUpTo N).filter (fun p => p ∉ P) := by
      ext p
      simp
    rw [hset, prod_filter]
    apply prod_congr rfl
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    by_cases hpP : p ∈ P <;>
      simp [Qap, Qat, Qby P hP hprime, hpP]
  rwa [he] at hs
theorem Qgn {ι : Type*} (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (hFb : OneBounded F) (N : ℕ) (t : ℝ) (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, P j ⊆ primesUpTo N) (hdis : Set.PairwiseDisjoint (J : Set ι) P) :
    HasSum (fun n : Nat.smoothNumbers (N + 1) =>
      if mrtTypical J P n then LSeries.term F (1 + (t : ℂ) * Complex.I) n else 0)
      ((∏ p ∈ primesUpTo N \ J.biUnion P, (1 - Qap F t p)⁻¹) *
        ∏ j ∈ J, ((∏ p ∈ P j, (1 - Qap F t p)⁻¹) - 1)) := by
  have hprime (I : Finset ι) (hI : I ∈ J.powerset) :
      ∀ p ∈ I.biUnion P, p.Prime := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp (hP j (mem_powerset.mp hI hj) hpj)).2
  have hs := hasSum_sum (s := J.powerset) (fun I hI =>
    (Qgd F hF1 hF hFb (I.biUnion P) (hprime I hI) N t).mul_left
      ((-1 : ℂ) ^ I.card))
  have hpoint (n : Nat.smoothNumbers (N + 1)) :
      (∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card *
        LSeries.term (Qat F (I.biUnion P))
          (1 + (t : ℂ) * Complex.I) n) =
      if mrtTypical J P n then LSeries.term F (1 + (t : ℂ) * Complex.I) n else 0 := by
    have hi : (∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card *
        (mrtPrimeMask (I.biUnion P) n : ℂ)) = if mrtTypical J P n then 1 else 0 := by
      have hh := congrArg Complex.ofRealHom (Qcp J P (n : ℕ))
      simpa only [map_sum, map_mul, map_pow, map_neg, map_one, apply_ite, map_zero,
        Complex.ofRealHom_eq_coe] using hh
    simp only [QfG, ← mul_assoc, ← sum_mul, hi]
    split_ifs <;> simp
  have hfun : (fun n : Nat.smoothNumbers (N + 1) =>
      ∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card *
        LSeries.term (Qat F (I.biUnion P))
          (1 + (t : ℂ) * Complex.I) n) =
      (fun n : Nat.smoothNumbers (N + 1) => if mrtTypical J P n then
        LSeries.term F (1 + (t : ℂ) * Complex.I) n else 0) := funext hpoint
  rw [hfun] at hs
  convert! hs using 1
  exact (Qf4 (primesUpTo N) J P
    (fun p => (1 - Qap F t p)⁻¹) hP hdis).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped Classical
theorem Qgo {ι : Type*} (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (hFb : OneBounded F) (N : ℕ) (t : ℝ) (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, P j ⊆ primesUpTo N) (hdis : Set.PairwiseDisjoint (J : Set ι) P) :
    ‖∑' n : Nat.smoothNumbers (N + 1),
      if mrtTypical J P n then LSeries.term F (1 + (t : ℂ) * Complex.I) n else 0‖ ≤
      Real.exp ((∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
        squaredDistance F (Qab t) N / 2 +
        ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) := by
  let z : ℕ → ℂ := Qap F t
  have hz (p : ℕ) (hp : p ∈ primesUpTo N) : ‖z p‖ ≤ 1 / 2 := by
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    exact (QaY F t hprime.pos (hFb p hprime.pos)).trans
      (one_div_le_one_div_of_le (by norm_num) hp2)
  rw [(Qgn F hF1 hF hFb N t J P hP hdis).tsum_eq]
  have he := Qgf (primesUpTo N) J P z hP hdis hz
  apply he.trans
  have hmass : (∑ p ∈ primesUpTo N, (‖z p‖ + ‖z p‖ ^ 2)) ≤
      (∑ p ∈ primesUpTo N, (1 : ℝ) / p) +
        ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hn := QaY F t hprime.pos (hFb p hprime.pos)
    apply add_le_add hn
    simpa only [one_div, inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hfull := Qga F hFb t N
  calc
    _ ≤ Real.sqrt (Real.exp ((∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
          squaredDistance F (Qab t) N +
          ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2)) *
        Real.exp (((∑ p ∈ primesUpTo N, (1 : ℝ) / p) +
          ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) / 2) := by
      exact mul_le_mul (Real.sqrt_le_sqrt hfull)
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hmass (by norm_num)))
        (Real.exp_pos _).le (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.exp_half, ← Real.exp_add]
      congr 1
      ring
theorem Qgm : ∃ C : ℝ, 0 < C ∧
    ∀ (F : ℕ → ℂ), F 1 = 1 →
      (∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n) → OneBounded F →
      ∀ (N : ℕ), 2 ≤ N → ∀ (t : ℝ) {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ),
      (∀ j ∈ J, P j ⊆ primesUpTo N) → Set.PairwiseDisjoint (J : Set ι) P →
      ‖∑' n : Nat.smoothNumbers (N + 1),
        if mrtTypical J P n then LSeries.term F (1 + (t : ℂ) * Complex.I) n else 0‖ ≤
        C * Real.log N * Real.exp (-squaredDistance F (Qab t) N / 2) := by
  obtain ⟨C, hC⟩ := QbB
  refine ⟨Real.exp (C + 2), Real.exp_pos _, ?_⟩
  intro F hF1 hF hFb N hN t ι J P hP hdis
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hm := hC (N : ℝ) hN2
  rw [QbA] at hm
  have hmass := (abs_le.mp hm).2
  have hsq := Qcw N
  calc
    _ ≤ Real.exp ((∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
        squaredDistance F (Qab t) N / 2 +
        ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) :=
      Qgo F hF1 hF hFb N t J P hP hdis
    _ ≤ Real.exp (C + 2 + Real.log (Real.log N) +
        (-squaredDistance F (Qab t) N / 2)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hlog]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QeX {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    LSeries (Qak (Qaj J P F) N) s =
      ∑' n : Nat.smoothNumbers (N+1), if mrtTypical J P n then LSeries.term F s n else 0 := by
  rw [Qez]
  apply tsum_congr
  intro n
  by_cases hn : mrtTypical J P n
  · simp [LSeries.term,Qaj,hn]
  · simp [LSeries.term,Qaj,hn]
theorem QeW : ∃ C : ℝ, 0 < C ∧
    ∀ F : ℕ → ℂ, F 1=1 →
      (∀ m n, 0 < m → 0 < n → F (m*n)=F m*F n) → OneBounded F →
      ∀ N : ℕ, 2 ≤ N → ∀ t : ℝ, ∀ {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ),
      (∀ j ∈ J, P j ⊆ primesUpTo N) → Set.PairwiseDisjoint (J : Set ι) P →
      ‖LSeries (Qak (Qaj J P F) N)
        (1+(t:ℂ)*Complex.I)‖ ≤
        C*Real.log N*Real.exp (-squaredDistance F (Qab t) N/2) := by
  obtain ⟨C,hC,hbound⟩ := Qgm
  refine ⟨C,hC,?_⟩
  intro F hF1 hF hFb N hN t ι J P hP hdis
  rw [QeX]
  exact hbound F hF1 hF hFb N hN t J P hP hdis
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QfK (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime) {p : ℕ} (hp : p.Prime) (hpout : p ∉ P) :
    mrtPrimeAvoids P p := by
  intro q hq hqp
  have he : q = p := (Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp hqp
  exact hpout (he ▸ hq)
theorem QfQ {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (havoid : mrtPrimeAvoids (J.biUnion P) d) :
    Qaj J P F (d * n) = F d * Qaj J P F n := by
  unfold Qaj
  rw [QfS J P hP havoid n]
  split_ifs
  · exact hF d n hd hn
  · simp only [mul_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem QeS [Fact Qau] : ∃ C X₀ : ℝ, 0  <  C ∧
    ∀ N : ℕ, X₀  ≤  N → ∀ F : ℕ → ℂ, F 1=1 →
      (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ),
      (∀ j ∈ J, P j  ⊆  primesUpTo N) → Set.PairwiseDisjoint (J : Set ι) P →
      ∀ R : ℝ, 1 ≤ R → Real.log (N:ℝ)^16 ≤ R → R ≤ (N:ℝ)/2 →
      (∀ j ∈ J, ∀ p ∈ P j, (p:ℝ) ≤ R) → ∀ M : ℝ, 0 ≤ M →
      (∀ t ∈ Set.Icc (-(Real.log (N:ℝ)^8)) (Real.log (N:ℝ)^8),
        M ≤ squaredDistance F (Qab t) N) →
      ‖∑ n ∈ Icc 1 N, Qaj J P F n‖  ≤  C*N*
        ((M+1)*Real.exp (-M/2)+(1+Real.log R)*Real.log (Real.log N)/Real.log N) := by
  obtain ⟨C₁,T₀,hC₁,hT₀,hdouble⟩ := Qdu
  obtain ⟨H₀,hH₀,hEuler⟩ := QeW
  let H := max 1 H₀
  let D := 2*C₁*H+8*C₁+QaQ
  let C := 1+C₁*H+D
  have hH : 1 ≤ H := le_max_left _ _
  have hH₀H : H₀ ≤ H := le_max_right _ _
  have hD : 0 ≤ D := by
    dsimp [D]
    have := QcH
    positivity
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp ((Qdb T₀).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))))
  refine ⟨C,X₀,hC,?_⟩
  intro N hXN F hF1 hFm hFb ι J P hP hdis R hR hRlo hRhi hupper M hM hdist
  obtain ⟨⟨hNr,hll,hl4,hl16,hBT⟩,hlog⟩ := hX₀ N hXN
  have hN : 3 ≤ N := by exact_mod_cast hNr
  have hN2 : 2 ≤ N := by omega
  have hlog0 : 0 < Real.log (N:ℝ) := by linarith
  have hl4N : Real.log (N:ℝ)^4 ≤ N :=
    (pow_le_pow_right₀ hlog (by norm_num : (4:ℕ) ≤ 16)).trans (by linarith)
  let B := Qaj J P F
  have hB : OneBounded B := QfR J P F hFb
  have hpr : ∀ j ∈ J, ∀ p ∈ P j, p.Prime := by
    intro j hj p hp
    exact (mem_filter.mp (hP j hj hp)).2
  have hmul : ∀ p : ℕ, p.Prime → R < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=F p*B m := by
    intro p hp hRp m hm
    have ha : mrtPrimeAvoids (J.biUnion P) p := by
      apply QfK _ (fun q hq => ?_) hp
      · intro hmem
        obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hmem
        exact (not_le_of_gt hRp) (hupper j hj p hpj)
      · obtain ⟨j,hj,hqj⟩ := mem_biUnion.mp hq
        exact hpr j hj q hqj
    exact QfQ J P hpr F hFm hp.pos hm ha
  let m := ⌈(N:ℝ)/Real.log (N:ℝ)^4⌉₊
  obtain ⟨hm,hmN,_,hml,hmu⟩ := QeD hN2 hl4 hl4N
  have hglobal (t : ℝ) : ‖LSeries (Qak B N) (1+(t:ℂ)*Complex.I)‖  ≤
      H*Real.log N := by
    have he := hEuler F hF1 hFm hFb N hN2 t J P hP hdis
    have hd := QbN F hFb N t
    have hx : Real.exp (-squaredDistance F (Qab t) N/2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    calc
      _  ≤  H₀*Real.log N*Real.exp (-squaredDistance F (Qab t) N/2) := he
      _  ≤  H₀*Real.log N := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ H₀*Real.log (N:ℝ))
      _  ≤  _ := mul_le_mul_of_nonneg_right hH₀H hlog0.le
  have hcentral (t : ℝ) (ht : t ∈ Set.Icc (-(Real.log (N:ℝ)^8)) (Real.log (N:ℝ)^8)) :
      ‖LSeries (Qak B N) (1+(t:ℂ)*Complex.I)‖  ≤
        (H*Real.log N)*Real.exp (-(M/2)) := by
    apply (hEuler F hF1 hFm hFb N hN2 t J P hP hdis).trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right hH₀H hlog0.le
    · apply Real.exp_le_exp.mpr
      linarith [hdist t ht]
    · positivity
    · positivity
  have hb := hdouble F B hFb hB N m R (Real.log N^8) (H*Real.log N)
    (H*Real.log N) (M/2) hN2 hm hmN hR
    (by rw [←pow_mul]; norm_num; exact hRlo) hBT
    (le_mul_of_one_le_left hlog0.le hH) (by positivity) (by positivity) hcentral hglobal
  have herr := QdO hN hC₁.le (by linarith : 0 ≤ H) hlog hm hml hmu
  have hr := Real.log_nonneg hR
  have hreduce := QdC F B hFb hB N hR hRhi hll hmul
  have hsmall : (2*C₁*H+8*C₁)*N  ≤
      (2*C₁*H+8*C₁)*N*(1+Real.log R)*Real.log (Real.log N) := by
    calc
      _ ≤ (2*C₁*H+8*C₁)*N*(1+Real.log R) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hll
  have hmain : Real.log (N:ℝ)*‖∑ n ∈ Icc 1 N, B n‖  ≤
      C₁*N*(H*Real.log N)*(M+1)*Real.exp (-M/2)+
        D*N*(1+Real.log R)*Real.log (Real.log N) := by
    have hmfac : C₁*N*(H*Real.log N)*(M/2+1)*Real.exp (-(M/2))  ≤
        C₁*N*(H*Real.log N)*(M+1)*Real.exp (-M/2) := by
      rw [show -(M/2) = -M/2 by ring]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    dsimp [D]
    nlinarith
  have hdiv := div_le_div_of_nonneg_right hmain hlog0.le
  have heq : (C₁*N*(H*Real.log N)*(M+1)*Real.exp (-M/2)+
      D*N*(1+Real.log R)*Real.log (Real.log N))/Real.log N =
      C₁*H*N*((M+1)*Real.exp (-M/2))+
        D*N*((1+Real.log R)*Real.log (Real.log N)/Real.log N) := by field_simp
  rw [mul_div_cancel_left₀ _ hlog0.ne',heq] at hdiv
  have hc1 : C₁*H ≤ C := by dsimp [C]; linarith
  have hc2 : D ≤ C := by dsimp [C]; linarith [show 0 ≤ C₁*H by positivity]
  calc
    _  ≤  C₁*H*N*((M+1)*Real.exp (-M/2))+
        D*N*((1+Real.log R)*Real.log (Real.log N)/Real.log N) := hdiv
    _  ≤  C*N*((M+1)*Real.exp (-M/2))+
        C*N*((1+Real.log R)*Real.log (Real.log N)/Real.log N) := by gcongr
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QeR {M : ℝ} (_hM : 0 ≤ M) :
    (M+1)*Real.exp (-M/2)  ≤  10*Real.exp (-2*M/5) := by
  have hh := Real.add_one_le_exp (M/10)
  have hm : M+1  ≤  10*Real.exp (M/10) := by linarith
  calc
    _  ≤  (10*Real.exp (M/10))*Real.exp (-M/2) :=
      mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc,←Real.exp_add]
      rw [show M/10 + -M/2 = -2*M/5 by ring]
lemma QeQ :
    ∀ᶠ N : ℕ in atTop,
      1 ≤ Real.exp (Real.sqrt (Real.log (N:ℝ))) ∧
      Real.log (N:ℝ)^16 ≤ Real.exp (Real.sqrt (Real.log (N:ℝ))) ∧
      Real.exp (Real.sqrt (Real.log (N:ℝ))) ≤ (N:ℝ)/2 ∧
      (1+Real.log (Real.exp (Real.sqrt (Real.log (N:ℝ)))))*
        Real.log (Real.log N)/Real.log N  ≤  (Real.log N)^(-1/4:ℝ) := by
  have hl : Tendsto (fun N:ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).bound
    (show (0:ℝ) < 1/32 by norm_num)
  filter_upwards [hl.eventually hsmall,
    hl.eventually (eventually_ge_atTop (max 16 (4*Real.log 2))),
    eventually_ge_atTop 2] with N hsmall hL hN
  let L := Real.log (N:ℝ)
  have hL16 : 16 ≤ L := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL1
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hp : 0 ≤ L^(1/4:ℝ) := Real.rpow_nonneg hL0.le _
  rw [Real.norm_eq_abs,abs_of_nonneg hlog,Real.norm_eq_abs,
    abs_of_nonneg hp] at hsmall
  have hquarter : L^(1/4:ℝ) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hroot : Real.sqrt L ≤ L/2 := by
    nlinarith [Real.sq_sqrt hL0.le,Real.sqrt_nonneg L]
  refine ⟨Real.one_le_exp (Real.sqrt_nonneg _),?_,?_,?_⟩
  · have hpos : 0 < L^16 := pow_pos hL0 16
    rw [←Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    dsimp [L] at hquarter hsmall ⊢
    linarith
  · apply (le_div_iff₀ (show (0:ℝ) < 2 by norm_num)).mpr
    change Real.exp (Real.sqrt L)*2 ≤ (N:ℝ)
    have hlog2 : 4*Real.log 2 ≤ L := (le_max_right _ _).trans hL
    calc
      _ = Real.exp (Real.sqrt L+Real.log 2) := by
        rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = _ := Real.exp_log hN0
  · rw [Real.log_exp]
    change (1+Real.sqrt L)*Real.log L/L ≤ L^(-1/4:ℝ)
    calc
      _  ≤  (2*Real.sqrt L)*((1/2:ℝ)*L^(1/4:ℝ))/L := by
        apply div_le_div_of_nonneg_right _ hL0.le
        apply mul_le_mul
        · linarith
        · linarith
        · exact hlog
        · positivity
      _ = L^(-1/4:ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have he : L^(1/2:ℝ)*L^(1/4:ℝ)/L=L^(-1/4:ℝ) := by
          rw [←Real.rpow_add hL0]
          calc
            _ = L^((1/2:ℝ)+1/4)/L^(1:ℝ) := by rw [Real.rpow_one]
            _ = L^((1/2:ℝ)+1/4-1) := (Real.rpow_sub hL0 _ _).symm
            _ = _ := by norm_num
        convert! he using 1
        ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem QeP [Fact Qau] : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, X ≤ N^3 →
      ∀ F : ℕ → ℂ, F 1=1 →
      (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ t T M : ℝ, 0 ≤ M → |t|+Real.log (2*N:ℕ)^8 ≤ T →
      (∀ u : ℝ, |u| ≤ T → M ≤ squaredDistance F (Qab u) X) →
      ∀ {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ),
      (∀ j ∈ J, ∀ p ∈ P j, p.Prime) → Set.PairwiseDisjoint (J : Set ι) P →
      (∀ j ∈ J, ∀ p ∈ P j, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean (Qaf (Qaj J P F) t) 0 k‖  ≤
        C*(Real.exp (-2*M/5)+(Real.log N)^(-1/4:ℝ))*k := by
  obtain ⟨C₀,X₀,hC₀,hmean⟩ := QeS
  obtain ⟨K,hK,hcut⟩ := Qc9
  let C := C₀*(10*Real.exp (2*K/5)+1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  obtain ⟨N₀,hscale⟩ := eventually_atTop.mp QeQ
  have hx : ∀ᶠ N : ℕ in atTop, X₀ ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X₀)
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop 2,hx,hl]
    with N hNN hN2 hXN hLN
  intro X hX F hF1 hFm hFb t T M _hM hT hdist ι J P hP hdis hupper k hk
  have hNk := (mem_Icc.mp hk).1
  have hk2 : 2 ≤ k := hN2.trans hNk
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlogk : Real.log (N:ℝ) ≤ Real.log (k:ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hNk)
  have hlk : 0 < Real.log (k:ℝ) := by linarith
  obtain ⟨hR,hRlo,hRhi,herr⟩ := hscale k (hNN.trans hNk)
  let G := Qaf F t
  let M' := max 0 (M-K)
  have hPk : ∀ j ∈ J, P j ⊆ primesUpTo k := by
    intro j hj p hp
    have hu := (hupper j hj p hp).trans
      (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hlogk))
    have hpN : (p:ℝ) ≤ k := hu.trans (hRhi.trans (by linarith))
    exact mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast (show (p:ℝ) < (k:ℝ)+1 by linarith)),hP j hj p hp⟩
  have hd : ∀ u ∈ Set.Icc (-(Real.log (k:ℝ)^8)) (Real.log (k:ℝ)^8),
      M' ≤ squaredDistance G (Qab u) k := by
    intro u hu
    rw [QeK]
    apply max_le
    · exact QbN F hFb k (t+u)
    · have hloghi : Real.log (k:ℝ) ≤ Real.log (2*N:ℕ) :=
        Real.log_le_log hk0 (by exact_mod_cast (mem_Icc.mp hk).2)
      have hheight : |t+u| ≤ T := calc
        |t+u| ≤ |t|+|u| := abs_add_le _ _
        _  ≤  |t|+Real.log (k:ℝ)^8 := add_le_add le_rfl (abs_le.mpr hu)
        _  ≤  |t|+Real.log (2*N:ℕ)^8 := by gcongr
        _  ≤  T := hT
      have hb := hdist (t+u) hheight
      by_cases hkX : k ≤ X
      · have hc := hcut F hFb k X hk2 hkX (hX.trans (by gcongr)) (t+u)
        linarith
      · have hc := QbM F hFb (t+u) (by omega : X ≤ k)
        linarith
  have hh := hmean k (hXN.trans (by exact_mod_cast hNk)) G
    (Qbq F hF1 t) (QeM F hFm t)
    (Qcb F hFb t) J P hPk hdis
    (Real.exp (Real.sqrt (Real.log (k:ℝ)))) hR hRlo hRhi
    (fun j hj p hp => (hupper j hj p hp).trans
      (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hlogk))) M' (le_max_left _ _) hd
  have hdec : (M'+1)*Real.exp (-M'/2) ≤
      10*Real.exp (2*K/5)*Real.exp (-2*M/5) := by
    apply (QeR (le_max_left 0 (M-K))).trans
    calc
      10*Real.exp (-2*M'/5) ≤ 10*Real.exp (-2*(M-K)/5) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have := le_max_right 0 (M-K)
        dsimp [M']
        linarith
      _ = _ := by
        rw [show -2*(M-K)/5 = 2*K/5 + (-2*M/5) by ring,Real.exp_add]
        ring
  have hpow : (Real.log (k:ℝ))^(-1/4:ℝ) ≤ (Real.log N)^(-1/4:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hlogk (by norm_num)
  have hfinal : C₀*((M'+1)*Real.exp (-M'/2)+
      (1+Real.log (Real.exp (Real.sqrt (Real.log (k:ℝ)))))*Real.log (Real.log k)/Real.log k)  ≤
      C*(Real.exp (-2*M/5)+(Real.log N)^(-1/4:ℝ)) := by
    have he : 0 ≤ Real.exp (-2*M/5) := (Real.exp_pos _).le
    have hp : 0 ≤ (Real.log N)^(-1/4:ℝ) := Real.rpow_nonneg (by linarith) _
    have hc : 0 ≤ 10*Real.exp (2*K/5) := by positivity
    calc
      _ ≤ C₀*(10*Real.exp (2*K/5)*Real.exp (-2*M/5)+(Real.log N)^(-1/4:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hdec (herr.trans hpow)) hC₀.le
      _ ≤ C₀*((10*Real.exp (2*K/5)+1)*(Real.exp (-2*M/5)+(Real.log N)^(-1/4:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hC₀.le
        nlinarith [mul_nonneg hc hp]
      _ = _ := by dsimp [C]; ring
  have heq : halaszPhaseMean (Qaf (Qaj J P F) t) 0 k =
      ∑ n ∈ Icc 1 k, Qaj J P G n := by
    rw [QeY]
    simp [halaszPhaseMean,Qaa]
  rw [heq]
  apply hh.trans
  calc
    _ = (C₀*((M'+1)*Real.exp (-M'/2)+
      (1+Real.log (Real.exp (Real.sqrt (Real.log (k:ℝ)))))*Real.log (Real.log k)/Real.log k))*k := by ring
    _  ≤  _ := mul_le_mul_of_nonneg_right hfinal hk0.le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
lemma QeU (B : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (C D L M : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (hcenter : ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean B 0 k‖ ≤ C*(Real.exp (-2*M/5)+L^(-1/4:ℝ))*k)
    (hnear : ∀ u ∈ Set.Icc (-(L^(1/16:ℝ))) (L^(1/16:ℝ)), ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean B u k-
        (Qaa u k/(1+(-u:ℂ)*Complex.I))*halaszPhaseMean B 0 k‖ ≤
          (D*L^(-3/50:ℝ))*k) :
    (∫ u in -(L^(1/16:ℝ))..(L^(1/16:ℝ)), ‖Qas B N u‖^2) ≤
      (100*Real.pi*C^2+100*D^2)*(Real.exp (-4*M/5)+L^(-1/32:ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hh := QdK B hN
    (C*(Real.exp (-2*M/5)+L^(-1/4:ℝ))) (D*L^(-3/50:ℝ)) (L^(1/16:ℝ))
    (by positivity) (by positivity) (by positivity) hcenter hnear
  apply hh.trans
  have he : Real.exp (-2*M/5)^2=Real.exp (-4*M/5) := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  have hp : (L^(-1/4:ℝ))^2 ≤ L^(-1/32:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have ha : (C*(Real.exp (-2*M/5)+L^(-1/4:ℝ)))^2 ≤
      2*C^2*(Real.exp (-4*M/5)+L^(-1/32:ℝ)) := by
    have hsum : (Real.exp (-2*M/5)+L^(-1/4:ℝ))^2 ≤
        2*(Real.exp (-4*M/5)+L^(-1/32:ℝ)) := by
      nlinarith [sq_nonneg (Real.exp (-2*M/5)-L^(-1/4:ℝ))]
    have hh := mul_le_mul_of_nonneg_left hsum (sq_nonneg C)
    nlinarith
  have hb : L^(1/16:ℝ)*(D*L^(-3/50:ℝ))^2 ≤ D^2*L^(-1/32:ℝ) := by
    have hpow : L^(1/16:ℝ)*(L^(-3/50:ℝ))^2=L^(-23/400:ℝ) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hL0.le,←Real.rpow_add hL0]
      norm_num
    calc
      _ = D^2*(L^(1/16:ℝ)*(L^(-3/50:ℝ))^2) := by ring
      _ = D^2*L^(-23/400:ℝ) := by rw [hpow]
      _  ≤  _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (sq_nonneg D)
  have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ 50*Real.pi by positivity)
  have hb' := mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 100 by norm_num)
  have hde := mul_nonneg (sq_nonneg D) (Real.exp_pos (-4*M/5)).le
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qcr (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandUpper Q j < mrtBandLower P Q (j + 1) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hpow : (j : ℝ) ^ (4 * j + 2) ≤ ((j : ℝ) + 1) ^ (4 * (j + 1)) := by
    calc
      _ ≤ ((j : ℝ) + 1) ^ (4 * j + 2) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  apply Real.exp_lt_exp.mpr
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hmul := mul_le_mul_of_nonneg_right hpow (pow_nonneg hlogQ.le j)
  have hp : 0 < (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j := by positivity
  nlinarith
lemma QfZ (P Q : ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandLower P Q i ≤ mrtBandLower P Q j := by
  have hlogQ : 1 ≤ Real.log Q :=
    hlogP.le.trans (Real.log_le_log (by linarith) hPQ)
  refine Nat.le_induction le_rfl (fun k hk ih => ?_) j hij
  exact ih.trans (((Qbz P Q k (hi.trans hk) hP hPQ hlogQ).2).trans
    (Qcr P Q k (hi.trans hk) hP hPQ hlogP).le)
lemma mrt_band_gap (P Q : ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandUpper Q i < mrtBandLower P Q j :=
  (Qcr P Q i hi hP hPQ hlogP).trans_le
    (QfZ P Q (i + 1) j (by omega) (by omega) hP hPQ hlogP)
theorem QfV (P Q : ℝ) (J : ℕ)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    Set.PairwiseDisjoint (Set.univ : Set {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)})
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi := mem_Icc.mp i.property
  have hj := mem_Icc.mp j.property
  have hn : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  have hlogQ : 1 ≤ Real.log Q :=
    hlogP.le.trans (Real.log_le_log (by linarith) hPQ)
  have hip := QaF
    ((Qbz P Q i hi.1 hP hPQ hlogQ).1.trans' (by norm_num))
    (Real.exp_pos _).le hpi
  have hjp := QaF
    ((Qbz P Q j hj.1 hP hPQ hlogQ).1.trans' (by norm_num))
    (Real.exp_pos _).le hpj
  change mrtBandLower P Q i < (p : ℝ) ∧ (p : ℝ) ≤ mrtBandUpper Q i at hip
  change mrtBandLower P Q j < (p : ℝ) ∧ (p : ℝ) ≤ mrtBandUpper Q j at hjp
  rcases lt_or_gt_of_ne hn with hij' | hji'
  · have hgap := mrt_band_gap P Q i j hi.1 hij' hP hPQ hlogP
    linarith
  · have hgap := mrt_band_gap P Q j i hj.1 hji' hP hPQ hlogP
    linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma QcP (P Q : ℝ) (J : ℕ)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    Set.PairwiseDisjoint (Icc 1 J : Set ℕ)
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) := by
  have hh := QfV P Q J hP hPQ hlogP
  intro i hi j hj hij
  exact @hh ⟨i, hi⟩ (Set.mem_univ _) ⟨j, hj⟩ (Set.mem_univ _)
    (fun he => hij (congrArg Subtype.val he))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qcy {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (t u : ℝ) (k : ℕ) :
    halaszPhaseMean (Qaf (Qaj J P F) t) u k =
      ∑ I ∈ J.powerset, (-1 : ℂ)^I.card *
        halaszPhaseMean (Qaf (Qan F (I.biUnion P)) t) u k := by
  unfold halaszPhaseMean Qaf
  simp_rw [QfP, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  ring
lemma Qgl {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (t u : ℝ) (k : ℕ) (E : ℝ)
    (hE : ∀ I ∈ J.powerset,
      ‖halaszPhaseMean (Qaf (Qan F (I.biUnion P)) t) u k -
        (Qaa u k / (1 + (-u : ℂ)*Complex.I)) *
          halaszPhaseMean (Qaf (Qan F (I.biUnion P)) t) 0 k‖ ≤ E) :
    ‖halaszPhaseMean (Qaf (Qaj J P F) t) u k -
      (Qaa u k / (1 + (-u : ℂ)*Complex.I)) *
        halaszPhaseMean (Qaf (Qaj J P F) t) 0 k‖ ≤
      (2 : ℝ)^J.card * E := by
  rw [Qcy, Qcy, mul_sum,
    ← sum_sub_distrib]
  calc
    _ ≤ ∑ I ∈ J.powerset, ‖(-1 : ℂ)^I.card *
        halaszPhaseMean (Qaf (Qan F (I.biUnion P)) t) u k -
      (Qaa u k / (1 + (-u : ℂ)*Complex.I)) *
        ((-1 : ℂ)^I.card *
          halaszPhaseMean (Qaf (Qan F (I.biUnion P)) t) 0 k)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ I ∈ J.powerset, E := by
      apply sum_le_sum
      intro I hI
      have he (a b c d : ℂ) : a*b-c*(a*d)=a*(b-c*d) := by ring
      rw [he, norm_mul, norm_pow]
      simpa only [norm_neg, norm_one, one_pow, one_mul] using hE I hI
    _ = _ := by simp [sum_const, nsmul_eq_mul, card_powerset]
theorem Qge :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, squaredDistance F (Qab t) (2*N) ≤
        Real.log (Real.log (2*N : ℕ))/10 →
      ∀ u : ℝ, |u| ≤ (Real.log N)^(1/(16:ℝ)) →
      ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean (Qaf (Qan F Q) t) u k -
        (Qaa u k / (1 + (-u : ℂ)*Complex.I)) *
          halaszPhaseMean (Qaf (Qan F Q) t) 0 k‖ ≤
        (36*(Qag+1)*Real.exp 8) *
          (Real.log N)^(-1/(16:ℝ)) * k := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp QdN
  have hLL : ∀ᶠ N : ℕ in atTop, 4*Real.log 3 ≤ Real.log (Real.log (N:ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
        (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 4,hLL] with N hNK hN4 hLLN
  intro F hF1 hFm hFb Q hQ hQcut t hD u hu k hk
  have hNk := (mem_Icc.mp hk).1
  have hk2 := (mem_Icc.mp hk).2
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0< N by omega)
  have hLN : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1< N by omega))
  have hLNk : Real.log (N:ℝ) ≤ Real.log k := Real.log_le_log hN0 (by exact_mod_cast hNk)
  have hLLNk : Real.log (Real.log (N:ℝ)) ≤ Real.log (Real.log k) :=
    Real.log_le_log hLN hLNk
  have hpow : 2*N ≤ N^3 := by
    have hs : 2 ≤ N^2 := by nlinarith
    calc
      2*N ≤ N^2*N := Nat.mul_le_mul_right N hs
      _ = N^3 := by ring
  have hLL2 := Qdn N (2*N) (by omega) (by omega) hpow
  have hDk : squaredDistance F (Qab t) k ≤ Real.log (Real.log k)/8 := by
    have hm := QbM F hFb t hk2
    linarith
  have hcut (p : ℕ) (hp : p ∈ Q) : (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log k)) :=
    (hQcut p hp).trans (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hLNk))
  have huk : |u| ≤ (Real.log k)^(1/(16:ℝ)) :=
    hu.trans (Real.rpow_le_rpow hLN.le hLNk (by norm_num))
  have hh := hK k (hNK.trans hNk) F hF1 hFm hFb Q hQ hcut t hDk u huk
  apply hh.trans
  have hr := Real.rpow_le_rpow_of_nonpos hLN hLNk (by norm_num : (-1/(16:ℝ))≤0)
  have hc : 0 ≤ 36*(Qag+1)*Real.exp 8 := by
    unfold Qag
    positivity
  calc
    _ ≤ (36*(Qag+1)*Real.exp 8) * k *
        (Real.log N)^(-1/(16:ℝ)) := by gcongr
    _ = _ := by ring
theorem Qgk :
    ∀ᶠ N : ℕ in atTop, ∀ {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ),
      (∀ j ∈ J, ∀ p ∈ P j, p.Prime) →
      (∀ j ∈ J, ∀ p ∈ P j, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ t : ℝ, squaredDistance F (Qab t) (2*N) ≤
        Real.log (Real.log (2*N : ℕ))/10 →
      ∀ u : ℝ, |u| ≤ (Real.log N)^(1/(16:ℝ)) →
      ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean (Qaf (Qaj J P F) t) u k -
        (Qaa u k / (1 + (-u : ℂ)*Complex.I)) *
          halaszPhaseMean (Qaf (Qaj J P F) t) 0 k‖ ≤
        (2:ℝ)^J.card * (36*(Qag+1)*Real.exp 8) *
          (Real.log N)^(-1/(16:ℝ)) * k := by
  filter_upwards [Qge] with N hn
  intro ι J P hP hcut F hF1 hFm hFb t hD u hu k hk
  have hh := Qgl J P F t u k
    ((36*(Qag+1)*Real.exp 8) * (Real.log N)^(-1/(16:ℝ)) * k) ?_
  · convert! hh using 1; ring
  intro I hI
  apply hn F hF1 hFm hFb (I.biUnion P) _ _ t hD u hu k hk
  · intro p hp
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    exact hP j (mem_powerset.mp hI hj) p hp
  · intro p hp
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    exact hcut j (mem_powerset.mp hI hj) p hp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qf0 :
    ∀ᶠ N : ℕ in atTop, ∀ P Q : ℝ, ∀ J : ℕ,
      1≤ Real.log Q → 1≤ J →
      (∀ j∈Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
      ∀ τ : ℝ, squaredDistance F (Qab τ) (2*N) ≤
        Real.log (Real.log (2*N:ℕ))/10 →
      ∀ u : ℝ, |u|≤(Real.log N)^(1/16:ℝ) → ∀ k∈Icc N (2*N),
      ‖halaszPhaseMean (Qaf (Qaj (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) τ) u k -
        (Qaa u k/(1+(-u:ℂ)*Complex.I))*
          halaszPhaseMean (Qaf (Qaj (Icc 1 J)
            (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) τ) 0 k‖ ≤
        (36*(Qag+1)*Real.exp 8) *
          (Real.log N)^(-3/50:ℝ)*k := by
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Qgk,hlog.eventually QcV,
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with N hnear hcost hLN
  intro P Q J hQ hJ hmax F hF1 hFm hFb τ hsmall u hu k hk
  have hupper : Real.log (mrtBandUpper Q J) ≤ 2*Real.sqrt (Real.log N) := by
    have hh := Real.log_le_log (show 0 < mrtBandUpper Q J from Real.exp_pos _)
      (hmax J (mem_Icc.mpr ⟨hJ,le_rfl⟩))
    rw [Real.log_exp] at hh
    linarith [Real.sqrt_nonneg (Real.log (N:ℝ))]
  have hcount : (2:ℝ)^(Icc 1 J).card ≤ (Real.log N)^(1/1000:ℝ) := by
    simpa using hcost Q J hQ hupper
  have hb : ∀ j∈Icc 1 J, ∀ p∈mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j),
      (p:ℝ)≤ Real.exp (Real.sqrt (Real.log N)) := by
    intro j hj p hp
    exact ((QaF (Real.exp_pos _).le (Real.exp_pos _).le hp).2).trans (hmax j hj)
  have hh := hnear (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))
    (fun _ _ _ hp => QaC hp) hb F hF1 hFm hFb τ hsmall u hu k hk
  have hL0 : 0< Real.log (N:ℝ) := by linarith
  have hc : 0≤36*(Qag+1)*Real.exp 8 := by
    unfold Qag
    positivity
  apply hh.trans
  calc
    _ ≤ (Real.log N)^(1/1000:ℝ) * (36*(Qag+1)*Real.exp 8) *
        (Real.log N)^(-1/16:ℝ)*k := by gcongr
    _ = (36*(Qag+1)*Real.exp 8) *
        ((Real.log N)^(1/1000:ℝ)*(Real.log N)^(-1/16:ℝ))*k := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hL0]
      have hp := Real.rpow_le_rpow_of_exponent_le hLN
        (show (1/1000:ℝ)+(-1/16:ℝ)≤(-3/50:ℝ) by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc) (Nat.cast_nonneg k)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter MeasureTheory
open scoped Classical
theorem QeT [Fact Qau] : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 < Real.log P → 1 ≤ J →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ F : ℕ → ℂ, F 1=1 →
      (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ (X : ℕ) (τ T M : ℝ), X ≤ N^3 → 0 ≤ M → |τ|+Real.log (2*N:ℕ)^8 ≤ T →
      (∀ v : ℝ, |v| ≤ T → M ≤ squaredDistance F (Qab v) X) →
      squaredDistance F (Qab τ) (2*N) ≤ Real.log (Real.log (2*N:ℕ))/10 →
      (∫ u in -((Real.log N)^(1/16:ℝ))..((Real.log N)^(1/16:ℝ)),
        ‖Qas (Qaj (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N (τ+u)‖^2) ≤
        C*(Real.exp (-4*M/5)+(Real.log N)^(-1/32:ℝ)) := by
  obtain ⟨C₀,hC₀,hcenter⟩ := QeP
  let D := 36*(Qag+1)*Real.exp 8
  refine ⟨100*Real.pi*C₀^2+100*D^2,by positivity,?_⟩
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hcenter,Qf0,hl,eventually_ge_atTop 2]
    with N hcenter hnear hL hN
  intro P Q J hP hPQ hlogP hJ hmax F hF1 hFm hFb X τ T M hX hM hT hd hsmall
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  let B := Qaf (Qaj (Icc 1 J) V F) τ
  have hQ : 1 ≤ Real.log Q := hlogP.le.trans (Real.log_le_log (by linarith) hPQ)
  have hpr : ∀ j ∈ Icc 1 J, ∀ p ∈ V j, p.Prime := fun _ _ _ hp => QaC hp
  have hupper : ∀ j ∈ Icc 1 J, ∀ p ∈ V j, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N)) := by
    intro j hj p hp
    exact ((QaF (Real.exp_pos _).le (Real.exp_pos _).le hp).2).trans (hmax j hj)
  have hc := hcenter X hX F hF1 hFm hFb τ T M hM hT hd (Icc 1 J) V hpr
    (QcP P Q J hP hPQ hlogP) hupper
  have hD : 0 ≤ D := by dsimp [D,Qag]; positivity
  have hn : ∀ u ∈ Set.Icc (-((Real.log N)^(1/16:ℝ))) ((Real.log N)^(1/16:ℝ)),
      ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean B u k-(Qaa u k/(1+(-u:ℂ)*Complex.I))*
        halaszPhaseMean B 0 k‖ ≤ (D*(Real.log N)^(-3/50:ℝ))*k := by
    intro u hu k hk
    exact hnear P Q J hQ hJ hmax F hF1 (fun a b ha hb _ => hFm a b ha hb) hFb
      τ hsmall u (abs_le.mpr hu) k hk
  have hh := QeU B (by omega) C₀ D (Real.log N) M hC₀.le hD hL hc hn
  simpa only [B,QeL] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Set
lemma Qex (b : ℕ → ℂ) (N : ℕ)
    (t U A : ℝ) (hU : 0 ≤ U)
    (hnear : (∫ u in -U..U, ‖Qas b N (t + u)‖^2) ≤ A)
    (E : Set ℝ) (hE : E ⊆ Ioc (t-U) (t+U)) :
    (∫ s in E, ‖Qas b N s‖^2) ≤ A := by
  have hc : Continuous (fun s => ‖Qas b N s‖^2) :=
    (Qbw _ _ _).norm.pow 2
  have hab : t-U ≤ t+U := by linarith
  have he : (∫ u in -U..U, ‖Qas b N (t + u)‖^2) =
      ∫ s in (t-U)..(t+U), ‖Qas b N s‖^2 := by
    simpa only [sub_eq_add_neg, add_comm] using
      (intervalIntegral.integral_comp_add_left
        (fun s => ‖Qas b N s‖^2) t (a := -U) (b := U))
  rw [he, intervalIntegral.integral_of_le hab] at hnear
  apply le_trans _ hnear
  exact setIntegral_mono_set
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (hc.intervalIntegrable _ _))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall hE)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter MeasureTheory
open scoped Classical
lemma Qc3 :
    ∀ᶠ N : ℕ in atTop,
      Real.log (2*N:ℕ)^8+(Real.log N)^(1/16:ℝ) ≤ (N:ℝ)/4 := by
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb := (isLittleO_pow_exp_pos_mul_atTop 8 (b := 1) (by norm_num)).bound
    (show (0:ℝ)<1/2048 by norm_num)
  filter_upwards [hlog.eventually hb,hlog.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop 2] with N hb hLN hN
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0< N by omega)
  have hLN0 : 0 ≤ Real.log (N:ℝ) := by linarith
  have hL2 : 0 ≤ Real.log (2*N:ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1≤2*N by omega))
  have hup : Real.log (2*N:ℕ) ≤ 2*Real.log (N:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num : (2:ℝ)≠0) hN0.ne']
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hp := pow_le_pow_left₀ hL2 hup 8
  norm_num [mul_pow] at hp
  have hpow : Real.log (N:ℝ) ≤ Real.log (N:ℝ)^8 := by
    simpa only [pow_one] using pow_le_pow_right₀ hLN (show 1≤8 by norm_num)
  have hr := Real.rpow_le_self_of_one_le hLN (show (1/16:ℝ)≤1 by norm_num)
  rw [one_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤ Real.log (N:ℝ)^8),
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_log hN0] at hb
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at ⊢
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter MeasureTheory
open scoped Classical
theorem QeV [Fact Qau] : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 < Real.log P → 1 ≤ J →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ X : ℕ, N ≤ 2*X → X ≤ N^3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → (∀ a b, 0< a → 0< b → F (a*b)=F a*F b) → OneBounded F →
      ∀ τ M : ℝ, 0 ≤ M →
      (∀ v:ℝ, |v| ≤ (N:ℝ)/2 → M ≤ squaredDistance F (Qab v) X) →
      squaredDistance F (Qab τ) (2*N) ≤
        Real.log (Real.log (2*N:ℕ))/10 →
      ∀ E : Set ℝ, E ⊆ Set.Ioc (-((N:ℝ)/4)) ((N:ℝ)/4) →
      E ⊆ Set.Ioc (τ-(Real.log N)^(1/16:ℝ)) (τ+(Real.log N)^(1/16:ℝ)) →
      (∫ t in E, ‖Qas (Qaj (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N t‖^2) ≤
        C*(Real.exp (-4*M/5)+(Real.log N)^(-1/32:ℝ)) := by
  obtain ⟨C,hC,hnear⟩ := QeT
  refine ⟨C,hC,?_⟩
  filter_upwards [hnear,Qc3,eventually_ge_atTop 2] with N hnear hroom hN2
  intro P Q J hP hPQ hlogP hJ hmax X _hNX hXN F hF1 hFm hFb τ M hM hd hsmall E hEN hEt
  by_cases hE : E.Nonempty
  · obtain ⟨t,ht⟩ := hE
    have hN := hEN ht
    have hT := hEt ht
    have hτ : |τ| ≤ (N:ℝ)/4+(Real.log N)^(1/16:ℝ) := by
      apply abs_le.mpr
      constructor <;> linarith [hN.1,hN.2,hT.1,hT.2]
    have hroom' : |τ|+Real.log (2*N:ℕ)^8 ≤ (N:ℝ)/2 := by linarith
    exact Qex _ N τ ((Real.log N)^(1/16:ℝ)) _
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤ N by omega))) _)
      (hnear P Q J hP hPQ hlogP hJ hmax F hF1 hFm hFb X τ ((N:ℝ)/2) M hXN hM hroom' hd hsmall) E hEt
  · rw [Set.not_nonempty_iff_eq_empty.mp hE]
    simp only [MeasureTheory.setIntegral_empty]
    positivity
end TPC
end OAI
open OAI.TPC
theorem OMA.solution : OMA.R_oeis_a349229_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h
  letI : Fact Qau := ⟨h⟩
  exact QeV
