import OMAReductions.R_oeis_a349229_R1_H2_R1_H1_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
namespace OAI
namespace TPC
open Complex MeasureTheory Set
noncomputable def Qao (T ω t : ℝ) : ℂ :=
  (Real.exp (-|t| / T) : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I)
lemma Qbz {T : ℝ} (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Qao T ω t =
      Complex.exp ((((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
  simp only [Qao, abs_of_nonneg ht,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_one]
  congr 1
  ring
lemma Qby {T : ℝ} (ω : ℝ) {t : ℝ} (ht : t ≤ 0) :
    Qao T ω t =
      Complex.exp ((((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
  simp only [Qao, abs_of_nonpos ht, neg_neg,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_one]
  congr 1
  ring
lemma QaR {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    Integrable (Qao T ω) := by
  have hr : IntegrableOn (Qao T ω) (Ioi 0) := by
    apply (integrableOn_exp_mul_complex_Ioi
      (a := ((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
      (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
    simpa using (Qbz ω ht.le).symm
  have hl : IntegrableOn (Qao T ω) (Iic 0) := by
    apply (integrableOn_exp_mul_complex_Iic
      (a := ((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
      (by simpa using one_div_pos.mpr hT) 0).congr_fun
        (fun t ht => ?_) measurableSet_Iic
    exact (Qby ω ht).symm
  simpa only [Iic_union_Ioi, integrableOn_univ] using hl.union hr
theorem Qci {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    (∫ t : ℝ, Qao T ω t) =
      ((2 * T / (1 + T ^ 2 * ω ^ 2) : ℝ) : ℂ) := by
  have hi := QaR hT ω
  have hr : (∫ t in Ioi (0 : ℝ), Qao T ω t) =
      -1 / (((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), Complex.exp
          ((((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simpa using Qbz ω ht.le
      _ = _ := by
        simpa using integral_exp_mul_complex_Ioi
          (a := ((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
          (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0
  have hl : (∫ t in Iic (0 : ℝ), Qao T ω t) =
      1 / (((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
    calc
      _ = ∫ t in Iic (0 : ℝ), Complex.exp
          ((((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        exact Qby ω ht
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
lemma mrt_log_gap {x y N : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyN : y ≤ N) :
    (y - x) / N ≤ Real.log y - Real.log x := by
  have hy : 0 < y := hx.trans_le hxy
  have hN : 0 < N := hy.trans_le hyN
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', inv_div] at hlog
  calc
    (y - x) / N ≤ (y - x) / y :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy hyN
    _ = 1 - x / y := by field_simp
    _ ≤ _ := hlog
lemma QeV {R : ℝ} (hR : 0 < R) (N : ℕ) :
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
lemma QeA (φ : ℕ → ℝ) (hφ : ∀ k, 0 ≤ φ k)
    {m N : ℕ} (hm : m ∈ Ioc 0 N) :
    (∑ n ∈ Ioc 0 N, φ (Nat.dist n m)) ≤
      φ 0 + 2 * ∑ k ∈ Ioc 0 N, φ k := by
  have hm' := mem_Ioc.mp hm
  have hsplit : Ioc 0 N = Ioc 0 m ∪ Ioc m N := by
    ext n
    simp only [mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Ioc 0 m) (Ioc m N) := by
    rw [disjoint_left]
    simp only [mem_Ioc]
    omega
  have hleft : (∑ n ∈ Ioc 0 m, φ (Nat.dist n m)) = ∑ k ∈ range m, φ k := by
    apply sum_bij (fun n _ => m - n)
    · intro n hn
      have hn' := mem_Ioc.mp hn
      simp only [mem_range]
      omega
    · intro n hn n' hn' he
      have h1 := mem_Ioc.mp hn
      have h2 := mem_Ioc.mp hn'
      omega
    · intro k hk
      have hk' := mem_range.mp hk
      refine ⟨m - k, mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro n hn
      rw [Nat.dist_eq_sub_of_le (mem_Ioc.mp hn).2]
  have hright : (∑ n ∈ Ioc m N, φ (Nat.dist n m)) = ∑ k ∈ Ioc 0 (N - m), φ k := by
    apply sum_bij (fun n _ => n - m)
    · intro n hn
      have hn' := mem_Ioc.mp hn
      simp only [mem_Ioc]
      omega
    · intro n hn n' hn' he
      have h1 := mem_Ioc.mp hn
      have h2 := mem_Ioc.mp hn'
      omega
    · intro k hk
      have hk' := mem_Ioc.mp hk
      refine ⟨m + k, mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro n hn
      rw [Nat.dist_eq_sub_of_le_right (mem_Ioc.mp hn).1.le]
  have hrange : range m = insert 0 (Ioc 0 (m - 1)) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  have hzero : 0 ∉ Ioc 0 (m - 1) := by simp
  conv_lhs => rw [hsplit, sum_union hd, hleft, hright, hrange, sum_insert hzero]
  have hL : (∑ k ∈ Ioc 0 (m - 1), φ k) ≤ ∑ k ∈ Ioc 0 N, φ k := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have hk' := mem_Ioc.mp hk
      exact mem_Ioc.mpr ⟨hk'.1, by omega⟩
    · intro k _ _
      exact hφ k
  have hR : (∑ k ∈ Ioc 0 (N - m), φ k) ≤ ∑ k ∈ Ioc 0 N, φ k := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have hk' := mem_Ioc.mp hk
      exact mem_Ioc.mpr ⟨hk'.1, by omega⟩
    · intro k _ _
      exact hφ k
  linarith
lemma mrt_log_nat_gap {m n N : ℕ} (hm : m ∈ Ioc 0 N) (hn : n ∈ Ioc 0 N) :
    (Nat.dist m n : ℝ) / (N : ℝ) ≤ |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
  have hm' := mem_Ioc.mp hm
  have hn' := mem_Ioc.mp hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm'.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'.1
  rcases le_total m n with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm0 (by exact_mod_cast h)))]
    exact mrt_log_gap hm0 (by exact_mod_cast h) (by exact_mod_cast hn'.2)
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn0 (by exact_mod_cast h)))]
    exact mrt_log_gap hn0 (by exact_mod_cast h) (by exact_mod_cast hm'.2)
theorem Qej {T : ℝ} (hT : 0 < T) {N m : ℕ}
    (hm : m ∈ Ioc 0 N) :
    (∑ n ∈ Ioc 0 N,
      2 * T / (1 + T ^ 2 * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2)) ≤
      8 * (T + (N : ℝ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (mem_Ioc.mp hm).1.trans_le (mem_Ioc.mp hm).2
  let R := (N : ℝ) / T
  have hR : 0 < R := div_pos hN hT
  have hterm (n : ℕ) (hn : n ∈ Ioc 0 N) :
      2 * T / (1 + T ^ 2 * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2) ≤
      2 * T * (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹ := by
    have hgap := mrt_log_nat_gap hn hm
    rw [abs_sub_comm] at hgap
    have hsq : ((Nat.dist n m : ℝ) / (N : ℝ)) ^ 2 ≤
        (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hgap 2
    have he : ((Nat.dist n m : ℝ) / R) ^ 2 =
        T ^ 2 * ((Nat.dist n m : ℝ) / (N : ℝ)) ^ 2 := by
      dsimp only [R]
      field_simp
    rw [he, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply inv_anti₀ (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (sq_nonneg T))
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, 2 * T * (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹ :=
      sum_le_sum hterm
    _ = 2 * T * ∑ n ∈ Ioc 0 N, (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹ :=
      (mul_sum _ _ _).symm
    _ ≤ 2 * T * (1 + 2 * (2 * R + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd := QeA (fun k => (1 + ((k : ℝ) / R) ^ 2)⁻¹)
        (fun _ => by positivity) hm
      have hd' : (∑ n ∈ Ioc 0 N, (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹) ≤
          1 + 2 * ∑ k ∈ Ioc 0 N, (1 + ((k : ℝ) / R) ^ 2)⁻¹ := by
        simpa only [Nat.cast_zero, zero_div, zero_pow (by decide : 2 ≠ 0), add_zero,
          inv_one] using hd
      exact hd'.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (QeV hR N)
          (by norm_num : (0 : ℝ) ≤ 2)))
    _ ≤ 8 * (T + (N : ℝ)) := by
      dsimp only [R]
      have hc : T * ((N : ℝ) / T) = N := mul_div_cancel₀ _ hT.ne'
      nlinarith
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
lemma Qcb {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (T t : ℝ) :
    ((Real.exp (-|t| / T) * ‖Qac S a freq t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S,
        (a i * conj (a j)) * Qao T (freq i - freq j) t := by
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
  dsimp only [Qao]
  rw [he, ← hp]
  ring
lemma Qfx {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ => Real.exp (-|t| / T) *
      ‖Qac S a freq t‖ ^ 2) := by
  have hi : Integrable (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
      (a i * conj (a j)) * Qao T (freq i - freq j) t) := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (QaR hT (freq i - freq j)).const_mul _
  have he : (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
      (a i * conj (a j)) * Qao T (freq i - freq j) t) =
      fun t => ((Real.exp (-|t| / T) *
        ‖Qac S a freq t‖ ^ 2 : ℝ) : ℂ) := by
    funext t
    exact (Qcb S a freq T t).symm
  rw [he] at hi
  simpa only [RCLike.re_to_complex, ofReal_re] using hi.re
theorem Qft {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖Qac S a freq t‖ ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)).re *
        (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
  have he : (∫ t : ℝ, ((Real.exp (-|t| / T) *
      ‖Qac S a freq t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)) *
        ((2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2) : ℝ) : ℂ) := by
    simp_rw [Qcb]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro j _
        rw [integral_const_mul, Qci hT]
      · intro j _
        exact (QaR hT (freq i - freq j)).const_mul _
    · intro i _
      apply integrable_finsetSum
      intro j _
      exact (QaR hT (freq i - freq j)).const_mul _
  rw [integral_complex_ofReal] at he
  have hr := congrArg Complex.re he
  simpa only [ofReal_re, Complex.re_sum, mul_re, ofReal_im, mul_zero, sub_zero] using hr
lemma Qfu {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖Qac S a freq t‖ ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖a i‖ * ‖a j‖ *
        (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
  rw [Qft S a freq hT]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [norm_mul, norm_conj] using Complex.re_le_norm (a i * conj (a j))
lemma Qfr {ι : Type*} (S : Finset ι) (K : ι → ι → ℝ)
    (v : ι → ℝ) (C : ℝ) (hK : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (hsymm : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, K i j ≤ C) :
    (∑ i ∈ S, ∑ j ∈ S, v i * v j * K i j) ≤ C * ∑ i ∈ S, (v i) ^ 2 := by
  have he : (∑ i ∈ S, ∑ j ∈ S, ((v i) ^ 2 + (v j) ^ 2) / 2 * K i j) =
      ∑ i ∈ S, (v i) ^ 2 * ∑ j ∈ S, K i j := by
    simp only [add_div, add_mul, sum_add_distrib]
    rw [sum_comm (s := S) (t := S) (f := fun i j => (v j) ^ 2 / 2 * K i j)]
    simp only [← mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hk : (∑ j ∈ S, K j i) = ∑ j ∈ S, K i j :=
      sum_congr rfl fun j hj => hsymm j hj i hi
    rw [hk]
    ring
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ((v i) ^ 2 + (v j) ^ 2) / 2 * K i j := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (hK i hi j hj)
      nlinarith [sq_nonneg (v i - v j)]
    _ = _ := he
    _ ≤ ∑ i ∈ S, (v i) ^ 2 * C := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, mul_comm]
theorem Qfv {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T C : ℝ} (hT : 0 < T)
    (hrow : ∀ i ∈ S, (∑ j ∈ S, 2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ C) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖Qac S a freq t‖ ^ 2) ≤
      C * ∑ i ∈ S, ‖a i‖ ^ 2 := by
  apply (Qfu S a freq hT).trans
  apply Qfr S _ (fun i => ‖a i‖) C
    (fun _ _ _ _ => by positivity) _ hrow
  intro i _ j _
  rw [show (freq i - freq j) ^ 2 = (freq j - freq i) ^ 2 by ring]
lemma Qal {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) : Continuous (Qac S a freq) := by
  unfold Qac
  fun_prop
lemma Qfs {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qac S a freq t‖ ^ 2) ≤
      Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖Qac S a freq t‖ ^ 2 := by
  have hf := (Qal S a freq).norm.pow 2
  have hi := Qfx S a freq hT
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
lemma QdS {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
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
noncomputable def Qa4 (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
end TPC
end OAI
namespace OAI
namespace TPC
open scoped BigOperators
open MeasureTheory
noncomputable def Qa2 (α : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I)
noncomputable def QaO (b : ℕ → ℂ) (H : ℕ) (α y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (Nat.floor y + 1) (Nat.floor (y + (H : ℝ))),
    b n * Qa2 α n
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma sum_Icc_shift (f : ℕ → ℂ) (v D : ℕ) :
    (∑ n ∈ Icc (v + 1) (v + D), f n) = ∑ m ∈ range D, f (v + m + 1) := by
  symm
  apply sum_bij (fun m _ => v + m + 1)
  · intro m hm
    simp only [mem_range] at hm
    simp only [mem_Icc]
    omega
  · intro m hm n hn he
    omega
  · intro n hn
    simp only [mem_Icc] at hn
    refine ⟨n - (v + 1), ?_, ?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro m _
    rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qae (P : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ P, if p ∣ n then 1 else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qa0 (d n : ℕ) : ℂ := if d ∣ n then 1 else 0
end TPC
end OAI
namespace OAI
namespace TPC
open scoped BigOperators
def positivePrefix (u : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ v ∈ Finset.range Y, u (v + 1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qa1 (F : ℕ → ℂ) (X : ℕ) :
    positivePrefix F X = ∑ n ∈ Icc 1 X, F n := by
  simpa only [Nat.zero_add, positivePrefix] using (sum_Icc_shift F 0 X).symm
theorem Qbr (F : ℕ → ℂ) (u X : ℕ) (hu : 0 < u) :
    positivePrefix (fun n => Qa0 u n * F n) X =
      positivePrefix (fun z => F (u * z)) (X / u) := by
  calc
    _ = ∑ n ∈ (Icc 1 X).filter (fun n => u ∣ n), F n := by
      rw [Qa1, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : u ∣ n <;> simp only [Qa0, hn, ite_true, ite_false,
        one_mul, zero_mul]
    _ = ∑ z ∈ Icc 1 (X / u), F (u * z) := by
      symm
      apply sum_bij (fun z _ => u * z)
      · intro z hz
        obtain ⟨hz₁, hzX⟩ := mem_Icc.mp hz
        apply mem_filter.mpr
        refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hu hz₁, ?_⟩, dvd_mul_right u z⟩
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hu).mp hzX
      · intro z _ w _ heq
        exact Nat.eq_of_mul_eq_mul_left hu heq
      · intro n hn
        obtain ⟨hnI, hdiv⟩ := mem_filter.mp hn
        obtain ⟨hn₁, hnX⟩ := mem_Icc.mp hnI
        refine ⟨n / u, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnX⟩, Nat.mul_div_cancel' hdiv⟩
        exact Nat.div_pos (Nat.le_of_dvd hn₁ hdiv) hu
      · intro z _
        rfl
    _ = _ := (Qa1 (fun z => F (u * z)) (X / u)).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qa3 (P : Finset ℕ) (n : ℕ) :
    Qae P n = (P.filter (fun p => p ∣ n)).card := by
  simp [Qae, sum_boole]
lemma Qcd {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) (n : ℕ) :
    Qae (insert p P) n =
      (if p ∣ n then 1 else 0) + Qae P n := by
  simp only [Qae, sum_insert hp]
lemma QaP {P : Finset ℕ} {p n : ℕ}
    (hp : p ∈ P) (hpn : p ∣ n) : 0 < Qae P n := by
  rw [Qa3, card_pos]
  exact ⟨p, mem_filter.mpr ⟨hp, hpn⟩⟩
theorem QbY (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hp : p ∈ P) (m : ℕ) :
    Qae P (p * m) =
      (if p ∣ m then 0 else 1) + Qae P m := by
  have hc (n : ℕ) : Qae P n =
      (if p ∣ n then 1 else 0) + Qae (P.erase p) n := by
    conv_lhs => rw [← insert_erase hp]
    exact Qcd (notMem_erase p P) n
  have he : Qae (P.erase p) (p * m) =
      Qae (P.erase p) m := by
    unfold Qae
    apply sum_congr rfl
    intro q hq
    have hq' := mem_erase.mp hq
    have hqprime := hP q hq'.2
    have hqp : ¬q ∣ p := by
      intro hdiv
      exact hq'.1 ((Nat.prime_dvd_prime_iff_eq hqprime (hP p hp)).mp hdiv)
    simp only [hqprime.dvd_mul, hqp, false_or]
  rw [hc (p * m), hc m, he]
  simp only [dvd_mul_right, ite_true]
  split_ifs <;> omega
lemma QeW (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    (∑ p ∈ P, if p ∣ n then F n / (Qae P n : ℂ) else 0) =
      if Qae P n = 0 then 0 else F n := by
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, ← Qa3]
  by_cases hn : Qae P n = 0
  · simp [hn]
  · rw [if_neg hn]
    have hn' : (Qae P n : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
theorem Qe1 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (n : ℕ) :
    (if Qae P n = 0 then 0 else F n) =
      ∑ p ∈ P, if p ∣ n then
        F (p * (n / p)) /
          (((if p ∣ n / p then 0 else 1) + Qae P (n / p) : ℕ) : ℂ)
        else 0 := by
  rw [← QeW P F n]
  apply sum_congr rfl
  intro p hp
  by_cases hpn : p ∣ n
  · simp only [hpn, ite_true]
    have he := Nat.mul_div_cancel' hpn
    have hc := QbY P hP hp (n / p)
    rw [he] at hc ⊢
    rw [hc]
  · simp only [hpn, ite_false]
lemma QdK {k : ℕ} (hk : 0 < k) :
    ‖(k : ℂ)⁻¹ - ((k + 1 : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hk1C : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have he : (k : ℂ)⁻¹ - ((k + 1 : ℕ) : ℂ)⁻¹ =
      ((1 / ((k : ℝ) * (k + 1)) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply (div_le_one (by positivity)).mpr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith
theorem Qe0 (P : Finset ℕ) {p m : ℕ}
    (hp : p ∈ P) (z : ℂ) :
    ‖z / (((if p ∣ m then 0 else 1) + Qae P m : ℕ) : ℂ) -
      z / ((Qae P m + 1 : ℕ) : ℂ)‖ ≤
        if p ∣ m then ‖z‖ else 0 := by
  by_cases hpm : p ∣ m
  · simp only [hpm, ite_true, zero_add]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, norm_mul]
    have hk := QaP hp hpm
    exact (mul_le_mul_of_nonneg_left (QdK hk)
      (norm_nonneg z)).trans_eq (mul_one _)
  · simp only [hpm, ite_false, Nat.add_comm 1, sub_self, norm_zero, le_refl]
lemma Qbd {p : ℕ} (hp : 0 < p) (N : ℕ) :
    (∑ m ∈ Icc 1 N, if p ∣ m then (1 : ℝ) else 0) = (N / p : ℕ) := by
  have he := Qbr (fun _ => (1 : ℂ)) p N hp
  simp only [Qa1, Qa0, mul_one,
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at he
  have hr := congrArg Complex.re he
  simpa only [Complex.re_sum, apply_ite, Complex.one_re, Complex.zero_re,
    Complex.natCast_re] using hr
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical BigOperators
def mrtPrimeAvoids (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ n
def mrtTypical {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ) (n : ℕ) : Prop :=
  ∀ j ∈ J, ∃ p ∈ P j, p ∣ n
theorem Qcr {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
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
lemma Qcq {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    {j : ι} (hj : j ∈ J) {n : ℕ} (hn : mrtTypical J P n) :
    0 < Qae (P j) n := by
  obtain ⟨p, hp, hpn⟩ := hn j hj
  exact QaP hp hpn
lemma Qcs {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    {p : ℕ} (hp : p ∈ P j) (m : ℕ) :
    mrtTypical J P (p * m) ↔ mrtTypical (J.erase j) P m := by
  have hnot (i : ι) (hi : i ∈ J.erase j) : p ∉ P i := by
    intro hpi
    exact Finset.disjoint_left.mp (hdis (mem_erase.mp hi).2 hj (mem_erase.mp hi).1)
      hpi hp
  have hd : mrtPrimeAvoids ((J.erase j).biUnion P) p := by
    intro q hq hqp
    obtain ⟨i, hi, hqi⟩ := mem_biUnion.mp hq
    have he : q = p := (Nat.prime_dvd_prime_iff_eq
      (hP i (mem_erase.mp hi).2 q hqi) (hP j hj p hp)).mp hqp
    exact hnot i hi (he ▸ hqi)
  have hmul := Qcr (J.erase j) P
    (fun i hi => hP i (mem_erase.mp hi).2) hd m
  constructor
  · intro h
    apply hmul.mp
    exact fun i hi => h i (mem_erase.mp hi).2
  · intro h i hi
    by_cases hij : i = j
    · subst i
      exact ⟨p, hp, dvd_mul_right p m⟩
    · exact hmul.mpr h i (mem_erase.mpr ⟨hij, hi⟩)
lemma Qct {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    {j : ι} (hj : j ∈ J) (F : ℕ → ℂ) (n : ℕ) :
    (if Qae (P j) n = 0 then 0 else
      if mrtTypical J P n then F n else 0) =
      if mrtTypical J P n then F n else 0 := by
  by_cases ht : mrtTypical J P n
  · have hpos := Qcq hj ht
    simp only [ht, ite_true, ne_of_gt hpos, ite_false]
  · simp only [ht, ite_false, ite_self]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Finset
open scoped BigOperators
theorem QaJ (S : Finset ℕ) {N : ℕ}
    (hS : S ⊆ Ioc 0 N) (a : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T,
      ‖Qac S a (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      8 * Real.exp 1 * (T + (N : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have hrow : ∀ m ∈ S,
      (∑ n ∈ S, 2 * T /
        (1 + T ^ 2 * (-Real.log (m : ℝ) - -Real.log (n : ℝ)) ^ 2)) ≤
          8 * (T + (N : ℝ)) := by
    intro m hm
    calc
      _ ≤ ∑ n ∈ Ioc 0 N, 2 * T /
          (1 + T ^ 2 * (-Real.log (m : ℝ) - -Real.log (n : ℝ)) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
      _ = ∑ n ∈ Ioc 0 N, 2 * T /
          (1 + T ^ 2 * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2) := by
        apply sum_congr rfl
        intro n _
        have he (a b : ℝ) : (-a - -b) ^ 2 = (a - b) ^ 2 := by ring
        simp only [he]
      _ ≤ _ := Qej hT (hS hm)
  calc
    _ ≤ Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖Qac S a (fun n => -Real.log (n : ℝ)) t‖ ^ 2 :=
      Qfs _ _ _ hT
    _ ≤ Real.exp 1 * (8 * (T + (N : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Qfv _ _ _ hT hrow)
        (Real.exp_pos _).le
    _ = _ := by ring
noncomputable def Qaa (b : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  Qac (Ioc N (2 * N))
    (fun n => b n / (n : ℂ)) (fun n => -Real.log (n : ℝ)) t
theorem Qda (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (2 * N), ‖b n‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qaa b N t‖ ^ 2) ≤
      16 * Real.exp 1 * (T / (N : ℝ) + 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : (∑ n ∈ Ioc N (2 * N), ‖b n / (n : ℂ)‖ ^ 2) ≤ (N : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ n ∈ Ioc N (2 * N), ((n : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hN.trans (mem_Ioc.mp hn).1
        rw [norm_div, Complex.norm_natCast]
        calc
          _ ≤ (1 / (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hb n hn) hn0.le) 2
          _ = _ := by simp
      _ ≤ (N : ℝ)⁻¹ - ((2 * N : ℕ) : ℝ)⁻¹ :=
        sum_Ioc_inv_sq_le_sub (α := ℝ) hN.ne' (by omega)
      _ ≤ _ := sub_le_self _ (by positivity)
  have hbound := QaJ (Ioc N (2 * N))
    (N := 2 * N) (by
      intro n hn
      have hn' := mem_Ioc.mp hn
      exact mem_Ioc.mpr ⟨by omega, hn'.2⟩)
    (fun n => b n / (n : ℂ)) hT
  change (∫ t in -T..T, ‖Qaa b N t‖ ^ 2) ≤ _ at hbound
  apply hbound.trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + ((2 * N : ℕ) : ℝ)) * (N : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 8 * Real.exp 1 * (T / (N : ℝ) + 2) := by
      push_cast
      field_simp
    _ ≤ _ := by nlinarith [div_nonneg hT.le hNr.le, Real.exp_pos 1]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime
lemma QfG (y : ℝ) (p : ℕ) (hp : p ∈ sievePrimesUpTo y) :
    Nat.Prime p := (mem_filter.mp hp).2
lemma QfF (y : ℝ) (hy : 0 ≤ y) (p : ℕ)
    (hp : p ∈ sievePrimesUpTo y) : (p : ℝ) ≤ y := by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtPrimeBand (P Q : ℝ) : Finset ℕ :=
  sievePrimesUpTo Q \ sievePrimesUpTo P
lemma QbA {P Q : ℝ} {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : p.Prime :=
  QfG Q p (mem_sdiff.mp hp).1
lemma Qa8 {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : P < p ∧ (p : ℝ) ≤ Q := by
  have hpQ := (mem_sdiff.mp hp).1
  have hpP := (mem_sdiff.mp hp).2
  refine ⟨?_, QfF Q hQ p hpQ⟩
  by_contra hnot
  have hple : (p : ℝ) ≤ P := le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    QbA hp⟩)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QeT {r : ℕ} (v w : Fin r → ℕ)
    (hv : ∀ i, (v i).Prime) (hw : ∀ i, (w i).Prime)
    (hprod : (∏ i, v i) = ∏ i, w i) : List.Perm (List.ofFn v) (List.ofFn w) := by
  have hpv := Nat.primeFactorsList_unique (List.prod_ofFn (f := v)) (by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hv i)
  have hpw := Nat.primeFactorsList_unique (List.prod_ofFn (f := w)) (by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hw i)
  rw [hprod] at hpv
  exact hpv.trans hpw.symm
lemma QeU {r : ℕ} (v w : Fin r → ℕ)
    (hv : ∀ i, (v i).Prime) (hw : ∀ i, (w i).Prime)
    (hprod : (∏ i, v i) = ∏ i, w i) :
    v ∘ Tuple.sort v = w ∘ Tuple.sort w := by
  have hp := ((Tuple.sort v).ofFn_comp_perm v).trans
    ((QeT v w hv hw hprod).trans ((Tuple.sort w).ofFn_comp_perm w).symm)
  exact List.ofFn_injective (hp.eq_of_pairwise'
    (Tuple.monotone_sort v).sortedLE_ofFn.pairwise
    (Tuple.monotone_sort w).sortedLE_ofFn.pairwise)
theorem QeK {r : ℕ} (S : Finset (Fin r → ℕ))
    (hS : ∀ v ∈ S, ∀ i, (v i).Prime) (n : ℕ) :
    (S.filter (fun v => (∏ i, v i) = n)).card ≤ r.factorial := by
  let T := S.filter (fun v => (∏ i, v i) = n)
  have hcard : T.card ≤ (univ : Finset (Equiv.Perm (Fin r))).card := by
    apply card_le_card_of_injOn Tuple.sort (fun _ _ => mem_univ _)
    intro v hv w hw he
    have hv' := mem_filter.mp hv
    have hw' := mem_filter.mp hw
    have hs := QeU v w (hS v hv'.1) (hS w hw'.1)
      (hv'.2.trans hw'.2.symm)
    funext i
    have hi := congrFun hs ((Tuple.sort v).symm i)
    rw [← he] at hi
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
  simpa only [card_univ, Fintype.card_perm, Fintype.card_fin] using hcard
lemma QbX {α : Type*} (S : Finset α) (a : α → ℂ) :
    ‖∑ i ∈ S, a i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖a i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ S, ‖a i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖a i‖)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped BigOperators Classical
lemma QeS {r : ℕ} (v : Fin r → ℕ)
    (hv : ∀ i, 0 < v i) (t : ℝ) :
    (∏ i, Complex.exp (((-Real.log (v i : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-Real.log ((∏ i, v i : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_sum]
  have hl : Real.log ((∏ i, v i : ℕ) : ℝ) = ∑ i, Real.log (v i : ℝ) := by
    push_cast
    exact Real.log_prod fun i _ => by exact_mod_cast (hv i).ne'
  rw [hl]
  congr 1
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg]
  rw [← sum_mul, ← sum_mul, sum_neg_distrib]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qay {F : ℝ → ℂ} (hF : Continuous F)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    IntegrableOn (fun t => ‖F t‖ ^ 2) E := by
  have hi : IntegrableOn (fun t => ‖F t‖ ^ 2) (Set.Ioc (-T) T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      ((hF.norm.pow 2).intervalIntegrable _ _)
  exact hi.mono_set hE
lemma Qbo {F : ℝ → ℂ} (hF : Continuous F)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖F t‖ ^ 2) ≤ ∫ t in -T..T, ‖F t‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  exact setIntegral_mono_set
    (Qay hF hT (Set.Subset.refl _))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall hE)
theorem Qfe {ι : Type*} (J : Finset ι)
    (Q R : ι → ℝ → ℂ) (hR : ∀ j ∈ J, Continuous (R j))
    (A : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hQ : ∀ j ∈ J, ∀ t ∈ E, ‖Q j t‖ ≤ A j) :
    (∫ t in E, ‖∑ j ∈ J, Q j t * R j t‖ ^ 2) ≤
      (J.card : ℝ) * ∑ j ∈ J, (A j) ^ 2 *
        (∫ t in -T..T, ‖R j t‖ ^ 2) := by
  have hi (j : ι) (hj : j ∈ J) := Qay (hR j hj) hT hE
  calc
    _ ≤ ∫ t in E, (J.card : ℝ) * ∑ j ∈ J, (A j) ^ 2 * ‖R j t‖ ^ 2 := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((integrable_finsetSum J (fun j hj => (hi j hj).const_mul ((A j) ^ 2))).const_mul _)
      intro t ht
      apply (QbX J (fun j => Q j t * R j t)).trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro j hj
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hQ j hj t ht) 2) (sq_nonneg _)
    _ = (J.card : ℝ) * ∑ j ∈ J, (A j) ^ 2 * (∫ t in E, ‖R j t‖ ^ 2) := by
      rw [integral_const_mul, integral_finsetSum J (fun j hj => (hi j hj).const_mul ((A j) ^ 2))]
      simp only [integral_const_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        (Qbo (hR j hj) hT hE) (sq_nonneg _)
theorem Qbn (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖F t‖ ^ 2) ≤
      2 * (∫ t in -T..T, ‖F t - G t‖ ^ 2) + 2 * (∫ t in E, ‖G t‖ ^ 2) := by
  have hiG := Qay hG hT hE
  have hiD : IntegrableOn (fun t => ‖F t - G t‖ ^ 2) E :=
    Qay (hF.sub hG) hT hE
  calc
    _ ≤ ∫ t in E, (2 * ‖F t - G t‖ ^ 2 + 2 * ‖G t‖ ^ 2) := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((hiD.const_mul 2).add (hiG.const_mul 2))
      intro t _
      change ‖F t‖ ^ 2 ≤ 2 * ‖F t - G t‖ ^ 2 + 2 * ‖G t‖ ^ 2
      have ht := norm_add_le (F t - G t) (G t)
      rw [sub_add_cancel] at ht
      nlinarith [sq_nonneg (‖F t - G t‖ - ‖G t‖), norm_nonneg (F t),
        norm_nonneg (F t - G t), norm_nonneg (G t)]
    _ = 2 * (∫ t in E, ‖F t - G t‖ ^ 2) + 2 * (∫ t in E, ‖G t‖ ^ 2) := by
      rw [integral_add (hiD.const_mul 2) (hiG.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      (Qbo (hF.sub hG) hT hE) (by norm_num)) le_rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtRamareWeight (P : Finset ℕ) (n p : ℕ) : ℝ :=
  if p ∣ n then 1 / ((Qae P (n / p) + 1 : ℕ) : ℝ) else 0
lemma Qba (P : Finset ℕ) (n p : ℕ) :
    0 ≤ mrtRamareWeight P n p := by
  unfold mrtRamareWeight
  split_ifs <;> positivity
lemma Qe2 (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {p n : ℕ} (hp : p ∈ P) (hpn : p ∣ n) :
    mrtRamareWeight P n p ≤ 1 / (Qae P n : ℝ) := by
  have hcount := QbY P hP hp (n / p)
  rw [Nat.mul_div_cancel' hpn] at hcount
  have hc : Qae P n ≤ Qae P (n / p) + 1 := by
    rw [hcount]
    split_ifs <;> omega
  have hpos : (0 : ℝ) < Qae P n := by
    exact_mod_cast QaP hp hpn
  rw [mrtRamareWeight, if_pos hpn]
  exact one_div_le_one_div_of_le hpos (by exact_mod_cast hc)
theorem Qb1 (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    (∑ p ∈ P, mrtRamareWeight P n p) ≤ 1 := by
  by_cases hc : Qae P n = 0
  · have hz : ∀ p ∈ P, ¬p ∣ n := by
      intro p hp hpn
      have := QaP hp hpn
      omega
    have hs : (∑ p ∈ P, mrtRamareWeight P n p) = 0 := by
      apply sum_eq_zero
      intro p hp
      simp only [mrtRamareWeight, if_neg (hz p hp)]
    rw [hs]
    norm_num
  · calc
      _ ≤ ∑ p ∈ P, if p ∣ n then 1 / (Qae P n : ℝ) else 0 := by
        apply sum_le_sum
        intro p hp
        by_cases hpn : p ∣ n
        · rw [if_pos hpn]
          exact Qe2 P hP hp hpn
        · simp only [mrtRamareWeight, if_neg hpn, le_refl]
      _ = 1 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, ← Qa3]
        exact mul_one_div_cancel (by exact_mod_cast hc)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
noncomputable def mrtBoundarySet (N : ℕ) (δ : ℝ) : Finset ℕ :=
  Ioc N ⌊δ * (N : ℝ)⌋₊ ∪ Ioc (2 * N) ⌊δ * (2 * N : ℕ)⌋₊
lemma Qek (N n : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) :
    n ∈ mrtBoundarySet N δ ↔
      (N < n ∧ (n : ℝ) ≤ δ * N) ∨
        (2 * N < n ∧ (n : ℝ) ≤ δ * (2 * N : ℕ)) := by
  have hδ0 : 0 ≤ δ := by linarith
  simp only [mrtBoundarySet, mem_union, mem_Ioc,
    Nat.le_floor_iff (mul_nonneg hδ0 (Nat.cast_nonneg N)),
    Nat.le_floor_iff (mul_nonneg hδ0 (Nat.cast_nonneg (2 * N)))]
lemma QbD (N : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) :
    ((Ioc N ⌊δ * (N : ℝ)⌋₊).card : ℝ) ≤ (δ - 1) * N := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hl : (N : ℝ) ≤ δ * N := by nlinarith
  have hf : N ≤ ⌊δ * (N : ℝ)⌋₊ := Nat.le_floor hl
  rw [Nat.card_Ioc, Nat.cast_sub hf]
  have hu := Nat.floor_le (show 0 ≤ δ * (N : ℝ) by positivity)
  nlinarith
theorem QcN (N : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) :
    ((mrtBoundarySet N δ).card : ℝ) ≤ 3 * (δ - 1) * N := by
  have hc := card_union_le (Ioc N ⌊δ * (N : ℝ)⌋₊)
    (Ioc (2 * N) ⌊δ * (2 * N : ℕ)⌋₊)
  have hc' : ((mrtBoundarySet N δ).card : ℝ) ≤
      ((Ioc N ⌊δ * (N : ℝ)⌋₊).card : ℝ) +
        ((Ioc (2 * N) ⌊δ * (2 * N : ℕ)⌋₊).card : ℝ) := by
    exact_mod_cast hc
  have h1 := QbD N hδ
  have h2 := QbD (2 * N) hδ
  conv at h2 => rhs; rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith
lemma QaU {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : δ ≤ 2)
    {n : ℕ} (hn : n ∈ mrtBoundarySet N δ) : N < n ∧ n ≤ 4 * N := by
  have hn' := mem_union.mp hn
  have hh : ∀ M : ℕ, ⌊δ * (M : ℝ)⌋₊ ≤ 2 * M := by
    intro M
    apply Nat.floor_le_of_le
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right hδ (show (0 : ℝ) ≤ M from Nat.cast_nonneg M)
  rcases hn' with hn' | hn'
  · have hd := mem_Ioc.mp hn'
    exact ⟨hd.1, (hd.2.trans (hh N)).trans (by omega)⟩
  · have hd := mem_Ioc.mp hn'
    have hu := hd.2.trans (hh (2 * N))
    exact ⟨by omega, by omega⟩
theorem QcO (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hb : ∀ n ∈ mrtBoundarySet N δ, ‖b n‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qac (mrtBoundarySet N δ)
      (fun n => b n / (n : ℂ)) (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      96 * Real.exp 1 * (T / (N : ℝ) + 1) * (δ - 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hrange : mrtBoundarySet N δ ⊆ Ioc 0 (4 * N) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := QaU hN hδ2 hn
    exact mem_Ioc.mpr ⟨by omega, hn2⟩
  have hcoeff : (∑ n ∈ mrtBoundarySet N δ, ‖b n / (n : ℂ)‖ ^ 2) ≤
      3 * (δ - 1) / (N : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ mrtBoundarySet N δ, (1 / (N : ℝ)) ^ 2 := by
        apply sum_le_sum
        intro n hn
        rw [norm_div, Complex.norm_natCast]
        apply pow_le_pow_left₀ (by positivity)
        exact div_le_div₀ (by norm_num) (hb n hn) hNr
          (by exact_mod_cast (QaU hN hδ2 hn).1.le)
      _ = ((mrtBoundarySet N δ).card : ℝ) * (1 / (N : ℝ)) ^ 2 := by simp
      _ ≤ (3 * (δ - 1) * N) * (1 / (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (QcN N hδ) (by positivity)
      _ = _ := by field_simp
  apply (QaJ (mrtBoundarySet N δ) hrange
    (fun n => b n / (n : ℂ)) hT).trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + (4 * N : ℕ)) * (3 * (δ - 1) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = 24 * Real.exp 1 * (T / (N : ℝ) + 4) * (δ - 1) := by
      push_cast
      field_simp; ring
    _ ≤ _ := by
      have hd : 0 ≤ Real.exp 1 * (δ - 1) := mul_nonneg (Real.exp_pos _).le (by linarith)
      have ht := mul_nonneg (div_nonneg hT.le hNr.le) hd
      nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaA (P : Finset ℕ) (L : ℕ → ℝ)
    (N n : ℕ) : ℝ :=
  ∑ p ∈ P, mrtRamareWeight P n p *
    if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then 1 else 0
lemma Qcj (P : Finset ℕ) (L : ℕ → ℝ) (N n : ℕ) :
    0 ≤ QaA P L N n := by
  apply sum_nonneg
  intro p _
  exact mul_nonneg (Qba P n p) (by split_ifs <;> norm_num)
lemma Qc0 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (L : ℕ → ℝ) (N n : ℕ) : QaA P L N n ≤ 1 := by
  apply le_trans _ (Qb1 P hP n)
  apply sum_le_sum
  intro p _
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]
    exact Qba P n p
lemma QbE {X δ a p m n : ℝ} (hδ : 1 ≤ δ)
    (hm : 0 ≤ m) (hl : a ≤ p) (hu : p ≤ δ * a) (hn : p * m = n)
    (hwindow : X < a * m ∧ a * m ≤ 2 * X) :
    X < n ∧ n ≤ 2 * δ * X := by
  have h1 := mul_le_mul_of_nonneg_right hl hm
  have h2 := mul_le_mul_of_nonneg_right hu hm
  have h3 := mul_le_mul_of_nonneg_left hwindow.2 (show 0 ≤ δ by linarith)
  constructor <;> nlinarith
lemma Qc2 {X δ a p m n : ℝ} (hδ : 1 ≤ δ)
    (hm : 0 ≤ m) (hl : a ≤ p) (hu : p ≤ δ * a) (hn : p * m = n)
    (hinterior : δ * X < n ∧ n ≤ 2 * X) :
    X < a * m ∧ a * m ≤ 2 * X := by
  have h1 := mul_le_mul_of_nonneg_right hl hm
  have h2 := mul_le_mul_of_nonneg_right hu hm
  have hd : 0 < δ := by linarith
  constructor
  · apply (mul_lt_mul_iff_right₀ hd).mp
    nlinarith
  · linarith
lemma Qc1 (P : Finset ℕ) (L : ℕ → ℝ) (N n : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (hn : ¬((N : ℝ) < n ∧ (n : ℝ) ≤ 2 * δ * N)) :
    QaA P L N n = 0 := by
  apply sum_eq_zero
  intro p hp
  by_cases hpn : p ∣ n
  · have hmul : (p : ℝ) * (n / p : ℕ) = n := by
      exact_mod_cast Nat.mul_div_cancel' hpn
    have hw : ¬((N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N) := by
      intro h
      exact hn (QbE hδ (Nat.cast_nonneg _) (hL p hp).1
        (hL p hp).2 hmul h)
    rw [if_neg hw, mul_zero]
  · simp only [mrtRamareWeight, if_neg hpn, zero_mul]
lemma QcZ (P : Finset ℕ) (L : ℕ → ℝ) (N n : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (hn : δ * N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) :
    QaA P L N n = ∑ p ∈ P, mrtRamareWeight P n p := by
  apply sum_congr rfl
  intro p hp
  by_cases hpn : p ∣ n
  · have hmul : (p : ℝ) * (n / p : ℕ) = n := by
      exact_mod_cast Nat.mul_div_cancel' hpn
    have hw := Qc2 hδ (Nat.cast_nonneg _) (hL p hp).1
      (hL p hp).2 hmul hn
    rw [if_pos hw, mul_one]
  · simp only [mrtRamareWeight, if_neg hpn, zero_mul]
noncomputable def Qau (P : Finset ℕ) (L : ℕ → ℝ)
    (N n : ℕ) : ℝ :=
  (if N < n ∧ n ≤ 2 * N then ∑ p ∈ P, mrtRamareWeight P n p else 0) -
    QaA P L N n
lemma QcR (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (L : ℕ → ℝ) (N n : ℕ) : |Qau P L N n| ≤ 1 := by
  have hc0 := Qcj P L N n
  have hc1 := Qc0 P hP L N n
  have hr0 : 0 ≤ ∑ p ∈ P, mrtRamareWeight P n p :=
    sum_nonneg fun p _ => Qba P n p
  have hr1 := Qb1 P hP n
  unfold Qau
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
theorem QcV (P : Finset ℕ) (L : ℕ → ℝ) (N n : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (hn : n ∉ mrtBoundarySet N δ) : Qau P L N n = 0 := by
  have hnot := mt (Qek N n hδ).mpr hn
  unfold Qau
  by_cases hwindow : N < n ∧ n ≤ 2 * N
  · have hi : δ * N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N := by
      constructor
      · by_contra h
        exact hnot (Or.inl ⟨hwindow.1, le_of_not_gt h⟩)
      · exact_mod_cast hwindow.2
    rw [if_pos hwindow, QcZ P L N n hδ hL hi, sub_self]
  · have ho : ¬((N : ℝ) < n ∧ (n : ℝ) ≤ 2 * δ * N) := by
      rintro ⟨hnN, hnU⟩
      have hnN' : N < n := by exact_mod_cast hnN
      have hn2 : 2 * N < n := by omega
      apply hnot
      right
      refine ⟨hn2, ?_⟩
      convert! hnU using 1
      push_cast
      ring
    rw [if_neg hwindow, Qc1 P L N n hδ hL ho, sub_self]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qaj (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ^ 2 ∣ n then 1 else 0
lemma Qa9 (P : Finset ℕ) (n : ℕ) :
    0 ≤ Qaj P n := by
  unfold Qaj
  exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
lemma QeQ (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ n ∈ Icc 1 N, (if p ^ 2 ∣ n then (1 : ℝ) else 0) *
      (if q ^ 2 ∣ n then (1 : ℝ) else 0)) ≤
      (N : ℝ) * ((if p = q then 1 / (p : ℝ) ^ 2 else 0) +
        (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2)) := by
  by_cases hpq : p = q
  · subst q
    have he (n : ℕ) : (if p ^ 2 ∣ n then (1 : ℝ) else 0) *
        (if p ^ 2 ∣ n then (1 : ℝ) else 0) =
        (if p ^ 2 ∣ n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    simp_rw [he]
    rw [Qbd (pow_pos hp.pos 2)]
    simp only [ite_true]
    calc
      _ ≤ (N : ℝ) / (p ^ 2 : ℕ) := Nat.cast_div_le
      _ = (N : ℝ) * (1 / (p : ℝ) ^ 2) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (Nat.cast_nonneg N)
  · have hc : Nat.Coprime (p ^ 2) (q ^ 2) := ((Nat.coprime_primes hp hq).mpr hpq).pow 2 2
    have hd (n : ℕ) : p ^ 2 * q ^ 2 ∣ n ↔ p ^ 2 ∣ n ∧ q ^ 2 ∣ n := by
      constructor
      · intro h
        exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
      · rintro ⟨h1, h2⟩
        exact hc.mul_dvd_of_dvd_of_dvd h1 h2
    have he (n : ℕ) : (if p ^ 2 ∣ n then (1 : ℝ) else 0) *
        (if q ^ 2 ∣ n then (1 : ℝ) else 0) =
        (if p ^ 2 * q ^ 2 ∣ n then (1 : ℝ) else 0) := by
      simp only [hd]
      split_ifs <;> simp_all
    simp_rw [he]
    rw [Qbd (Nat.mul_pos (pow_pos hp.pos 2) (pow_pos hq.pos 2)),
      if_neg hpq, zero_add]
    convert! (Nat.cast_div_le (m := N) (n := p ^ 2 * q ^ 2) :
      ((N / (p ^ 2 * q ^ 2) : ℕ) : ℝ) ≤ (N : ℝ) / (p ^ 2 * q ^ 2 : ℕ)) using 1
    push_cast
    ring
theorem Qb0 (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (Qaj P n) ^ 2) ≤
      (N : ℝ) * ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
        (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have he (n : ℕ) : (Qaj P n) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, (if p ^ 2 ∣ n then (1 : ℝ) else 0) *
        (if q ^ 2 ∣ n then (1 : ℝ) else 0) := by
    unfold Qaj
    rw [pow_two, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
  simp_rw [he]
  rw [sum_comm (s := Icc 1 N) (t := P)]
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Icc 1 N,
        (if p ^ 2 ∣ n then (1 : ℝ) else 0) *
        (if q ^ 2 ∣ n then (1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro p _
      exact sum_comm
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (N : ℝ) *
        ((if p = q then 1 / (p : ℝ) ^ 2 else 0) +
          (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2)) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      exact QeQ N p q (hP p hp) (hP q hq)
    _ = _ := by
      simp_rw [← mul_sum]
      congr 1
      simp only [sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro p hp
        simp [hp]
      · calc
          _ = ∑ p ∈ P, (1 / (p : ℝ) ^ 2) * (∑ q ∈ P, 1 / (q : ℝ) ^ 2) := by
            apply sum_congr rfl
            intro p _
            exact (mul_sum _ _ _).symm
          _ = _ := by rw [← sum_mul, pow_two]
theorem QeO (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (2 * N), ‖b n‖ ≤ Qaj P n) :
    (∑ n ∈ Ioc N (2 * N), ‖b n / (n : ℂ)‖ ^ 2) ≤
      (2 / (N : ℝ)) * ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
        (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ∑ n ∈ Ioc N (2 * N), ((Qaj P n) / (N : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro n hn
      rw [norm_div, Complex.norm_natCast]
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div₀ (Qa9 P n) (hb n hn) hNr
        (by exact_mod_cast (mem_Ioc.mp hn).1.le)
    _ = (N : ℝ)⁻¹ ^ 2 * ∑ n ∈ Ioc N (2 * N), (Qaj P n) ^ 2 := by
      simp_rw [div_eq_mul_inv, mul_pow]
      rw [← sum_mul, mul_comm]
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ∑ n ∈ Icc 1 (2 * N), (Qaj P n) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩
      · exact fun _ _ _ => sq_nonneg _
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ((2 * N : ℕ) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (Qb0 P hP (2 * N))
        (by positivity)
    _ = _ := by
      push_cast
      field_simp
theorem QeP (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (2 * N), ‖b n‖ ≤ Qaj P n)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qaa b N t‖ ^ 2) ≤
      32 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hm := QaJ (Ioc N (2 * N)) (N := 2 * N)
    (by intro n hn; exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega,
      (mem_Ioc.mp hn).2⟩) (fun n => b n / (n : ℂ)) hT
  apply hm.trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + (2 * N : ℕ)) * ((2 / (N : ℝ)) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (QeO P hP b hN hb)
        (by positivity)
    _ = 16 * Real.exp 1 * (T / (N : ℝ) + 2) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
      push_cast
      field_simp; ring
    _ ≤ _ := by
      have hc : 0 ≤ (∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2 := by positivity
      nlinarith [mul_nonneg (Real.exp_pos 1).le hc,
        mul_nonneg (div_nonneg hT.le hNr.le) (mul_nonneg (Real.exp_pos 1).le hc)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qax (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  (if Qae P n = 0 then 0 else F n) -
    ∑ p ∈ P, if p ∣ n then
      F n / ((Qae P (n / p) + 1 : ℕ) : ℂ) else 0
theorem QeX (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (F : ℕ → ℂ) (n : ℕ) :
    ‖Qax P F n‖ ≤ ‖F n‖ * Qaj P n := by
  unfold Qax
  rw [Qe1 P hP F n, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P, if p ^ 2 ∣ n then ‖F n‖ else 0 := by
      apply sum_le_sum
      intro p hp
      by_cases hpn : p ∣ n
      · simp only [hpn, ite_true, Nat.mul_div_cancel' hpn]
        have he : p ∣ n / p ↔ p ^ 2 ∣ n := by
          simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hpn : p ∣ n / p ↔ p * p ∣ n)
        simpa only [he] using Qe0 P hp (F n) (m := n / p)
      · have hs : ¬p ^ 2 ∣ n := by
          intro hn
          apply hpn
          exact dvd_trans (by simpa only [pow_two] using (dvd_mul_right p p)) hn
        simp only [hpn, hs, ite_false, sub_self, norm_zero, le_refl]
    _ = _ := by
      unfold Qaj
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> simp
theorem QeZ (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (F : ℕ → ℂ) (hF : OneBounded F)
    {n : ℕ} (hn : 0 < n) :
    ‖Qax P F n‖ ≤ Qaj P n := by
  apply (QeX P hP F n).trans
  exact (mul_le_mul_of_nonneg_right (hF n hn) (Qa9 P n)).trans_eq
    (one_mul _)
theorem QeY (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (F : ℕ → ℂ) (hF : OneBounded F)
    {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qaa (Qax P F) N t‖ ^ 2) ≤
      32 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  apply QeP P hP _ hN _ hT
  intro n hn
  exact QeZ P hP F hF (hN.trans (mem_Ioc.mp hn).1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def QaI (P : Finset ℕ) (F : ℕ → ℂ)
    (n : ℕ) : ℂ := F n * ((∑ p ∈ P, mrtRamareWeight P n p : ℝ) : ℂ)
noncomputable def Qav (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) (F : ℕ → ℂ) (t : ℝ) : ℂ :=
  Qac (Ioc 0 (4 * N))
    (fun n => F n * (QaA P L N n : ℂ) / (n : ℂ))
    (fun n => -Real.log (n : ℝ)) t
noncomputable def QaL (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) (δ : ℝ) (F : ℕ → ℂ) (t : ℝ) : ℂ :=
  Qac (mrtBoundarySet N δ)
    (fun n => F n * (Qau P L N n : ℂ) / (n : ℂ))
    (fun n => -Real.log (n : ℝ)) t
lemma Qdc (b : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    Qaa b N t =
      Qac (Ioc 0 (4 * N))
        (fun n => (if N < n ∧ n ≤ 2 * N then b n else 0) / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) t := by
  unfold Qaa Qac
  calc
    _ = ∑ n ∈ Ioc N (2 * N),
        ((if N < n ∧ n ≤ 2 * N then b n else 0) / (n : ℂ)) *
          Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
      apply sum_congr rfl
      intro n hn
      rw [if_pos (mem_Ioc.mp hn)]
    _ = _ := by
      apply sum_subset
      · intro n hn
        have hn' := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro n _ hn
        simp only [mem_Ioc] at hn
        rw [if_neg hn, zero_div, zero_mul]
theorem QcT (P : Finset ℕ) (L : ℕ → ℝ)
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (F : ℕ → ℂ) (t : ℝ) :
    Qaa (QaI P F) N t -
        Qav P L N F t =
      QaL P L N δ F t := by
  rw [Qdc]
  unfold Qav QaL Qac
  rw [← sum_sub_distrib]
  calc
    _ = ∑ n ∈ Ioc 0 (4 * N),
        (F n * (Qau P L N n : ℂ) / (n : ℂ)) *
          Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
      apply sum_congr rfl
      intro n _
      unfold QaI Qau
      by_cases hn : N < n ∧ n ≤ 2 * N
      · simp only [if_pos hn, Complex.ofReal_sub]
        ring
      · simp only [if_neg hn, Complex.ofReal_sub, Complex.ofReal_zero]
        ring
    _ = _ := by
      symm
      apply sum_subset
      · intro n hn
        obtain ⟨hn1, hn2⟩ := QaU hN hδ2 hn
        exact mem_Ioc.mpr ⟨by omega, hn2⟩
      · intro n _ hn
        dsimp only
        rw [QcV P L N n hδ hL hn,
          Complex.ofReal_zero, mul_zero, zero_div, zero_mul]
lemma QcS (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) (N : ℕ)
    (F : ℕ → ℂ) (hF : OneBounded F) {n : ℕ} (hn : 0 < n) :
    ‖F n * (Qau P L N n : ℂ)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (hF n hn) (QcR P hP L N n)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
theorem QcU (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (F : ℕ → ℂ) (hF : OneBounded F) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖QaL P L N δ F t‖ ^ 2) ≤
      96 * Real.exp 1 * (T / (N : ℝ) + 1) * (δ - 1) := by
  apply QcO
    (fun n => F n * (Qau P L N n : ℂ)) hN hδ hδ2 _ hT
  intro n hn
  exact QcS P hP L N F hF
    (hN.trans (QaU hN hδ2 hn).1)
lemma Qfw (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    (∑ p ∈ P, if p ∣ n then
      F n / ((Qae P (n / p) + 1 : ℕ) : ℂ) else 0) =
      QaI P F n := by
  unfold QaI
  rw [Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro p _
  unfold mrtRamareWeight
  by_cases hp : p ∣ n
  · simp only [hp, ite_true, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    ring
  · simp only [hp, ite_false, Complex.ofReal_zero, mul_zero]
noncomputable def QaG (P : Finset ℕ) (F : ℕ → ℂ)
    (n : ℕ) : ℂ := if Qae P n = 0 then 0 else F n
lemma Qfq (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    QaG P F n =
      Qax P F n + QaI P F n := by
  unfold QaG Qax
  rw [Qfw]
  ring
lemma Qdb (a b : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    Qaa (fun n => a n + b n) N t =
      Qaa a N t + Qaa b N t := by
  unfold Qaa Qac
  simp only [add_div, add_mul, sum_add_distrib]
theorem QcW (P : Finset ℕ) (L : ℕ → ℝ)
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (F : ℕ → ℂ) (t : ℝ) :
    Qaa (QaG P F) N t -
        Qav P L N F t =
      Qaa (Qax P F) N t +
        QaL P L N δ F t := by
  have hs : QaG P F =
      fun n => Qax P F n + QaI P F n :=
    funext (Qfq P F)
  rw [hs, Qdb]
  rw [← QcT P L hN hδ hδ2 hL F t]
  ring
theorem QcX (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (F : ℕ → ℂ) (hF : OneBounded F) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qaa (QaG P F) N t -
      Qav P L N F t‖ ^ 2) ≤
      192 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) := by
  let A := Qaa (Qax P F) N
  let B := QaL P L N δ F
  have hA : Continuous A := Qal _ _ _
  have hB : Continuous B := Qal _ _ _
  have ha : IntervalIntegrable (fun t => ‖A t‖ ^ 2) volume (-T) T :=
    (hA.norm.pow 2).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun t => ‖B t‖ ^ 2) volume (-T) T :=
    (hB.norm.pow 2).intervalIntegrable _ _
  have hab : IntervalIntegrable (fun t => ‖A t + B t‖ ^ 2) volume (-T) T :=
    ((hA.add hB).norm.pow 2).intervalIntegrable _ _
  have hmajor : (∫ t in -T..T, ‖A t + B t‖ ^ 2) ≤
      2 * (∫ t in -T..T, ‖A t‖ ^ 2) + 2 * (∫ t in -T..T, ‖B t‖ ^ 2) := by
    calc
      _ ≤ ∫ t in -T..T, (2 * ‖A t‖ ^ 2 + 2 * ‖B t‖ ^ 2) := by
        apply intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hab
          ((ha.const_mul 2).add (hb.const_mul 2))
        intro t _
        have hh := norm_add_le (A t) (B t)
        nlinarith [sq_nonneg (‖A t‖ - ‖B t‖), norm_nonneg (A t + B t),
          norm_nonneg (A t), norm_nonneg (B t)]
      _ = _ := by
        rw [intervalIntegral.integral_add (ha.const_mul 2) (hb.const_mul 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [QcW P L hN hδ hδ2 hL F]
  change (∫ t in -T..T, ‖A t + B t‖ ^ 2) ≤ _
  apply hmajor.trans
  have hma := QeY P hP F hF hN hT
  have hmb := QcU P hP L hN hδ hδ2 F hF hT
  change (∫ t in -T..T, ‖A t‖ ^ 2) ≤ _ at hma
  change (∫ t in -T..T, ‖B t‖ ^ 2) ≤ _ at hmb
  have hc : 0 ≤ Real.exp 1 * (T / (N : ℝ) + 1) := by positivity
  have hs : 0 ≤ (∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
      (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2 := by positivity
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qak (F : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  F n / (n : ℂ) * Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I)
noncomputable def Qai (P : Finset ℕ) (F : ℕ → ℂ)
    (N : ℕ) (a t : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 (4 * N),
    if (N : ℝ) < a * m ∧ a * m ≤ 2 * N then
      Qak F m t / ((Qae P m + 1 : ℕ) : ℂ)
    else 0
lemma Qc5 (F A B : ℕ → ℂ)
    {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hF : F (p * m) = A p * B m) (t : ℝ) :
    Qak F (p * m) t =
      Qak A p t * Qak B m t := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have he : Complex.exp (((-Real.log ((p * m : ℕ) : ℝ)) * t : ℝ) * Complex.I) =
      Complex.exp (((-Real.log (p : ℝ)) * t : ℝ) * Complex.I) *
        Complex.exp (((-Real.log (m : ℝ)) * t : ℝ) * Complex.I) := by
    rw [Nat.cast_mul, Real.log_mul hpR.ne' hmR.ne', neg_add, add_mul,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  unfold Qak
  rw [hF, Nat.cast_mul, he]
  ring
lemma QcY (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) (F : ℕ → ℂ) (t : ℝ) :
    Qav P L N F t =
      ∑ p ∈ P, ∑ n ∈ Icc 1 (4 * N),
        if p ∣ n then
          if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then
            Qak F n t /
              ((Qae P (n / p) + 1 : ℕ) : ℂ)
          else 0
        else 0 := by
  unfold Qav Qac QaA
  simp only [Complex.ofReal_sum, mul_sum, sum_div, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [show Ioc 0 (4 * N) = Icc 1 (4 * N) by ext n; simp only [mem_Ioc, mem_Icc]; omega]
  apply sum_congr rfl
  intro n _
  unfold mrtRamareWeight Qak
  by_cases hp : p ∣ n
  · by_cases hw : (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N
    · simp only [if_pos hp, if_pos hw, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      ring
    · simp only [if_pos hp, if_neg hw, mul_zero, Complex.ofReal_zero,
        zero_mul, zero_div]
  · simp only [if_neg hp, zero_mul, Complex.ofReal_zero, mul_zero, zero_div]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qah {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  if mrtTypical J P n then F n else 0
lemma QaH {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F) :
    OneBounded (Qah J P F) := by
  intro n hn
  unfold Qah
  split_ifs
  · exact hF n hn
  · simp
lemma Qcp {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) {j : ι} (hj : j ∈ J) (F : ℕ → ℂ) :
    QaG (P j) (Qah J P F) =
      Qah J P F := by
  funext n
  exact Qct J P hj F n
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qco {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (F : ℕ → ℂ) (hF : Multiplicative F)
    {p : ℕ} (hp : p ∈ P j) {m : ℕ} (hm : 0 < m) (hpm : ¬p ∣ m) :
    Qah J P F (p * m) =
      F p * Qah (J.erase j) P F m := by
  unfold Qah
  rw [Qcs J P hP hdis hj hp]
  split_ifs
  · exact hF p m (hP j hj p hp).pos hm ((hP j hj p hp).coprime_iff_not_dvd.mpr hpm)
  · simp
noncomputable def QaN (P : Finset ℕ)
    (active : ℕ → ℕ → Prop) (C A B : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P, if p ∣ n ∧ active p n then
    (C n - A p * B (n / p)) / ((Qae P (n / p) + 1 : ℕ) : ℂ)
  else 0
theorem QeJ (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (active : ℕ → ℕ → Prop) (C A B : ℕ → ℂ)
    (hC : OneBounded C) (hA : OneBounded A) (hB : OneBounded B)
    (hproduct : ∀ p ∈ P, ∀ m, 0 < m → ¬p ∣ m → C (p * m) = A p * B m)
    {n : ℕ} (hn : 0 < n) :
    ‖QaN P active C A B n‖ ≤ 2 * Qaj P n := by
  unfold QaN
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P, if p ^ 2 ∣ n then (2 : ℝ) else 0 := by
      apply sum_le_sum
      intro p hp
      by_cases hgate : p ∣ n ∧ active p n
      · rw [if_pos hgate]
        have hm : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hgate.1) (hP p hp).pos
        by_cases hsquare : p ^ 2 ∣ n
        · rw [if_pos hsquare, norm_div, Complex.norm_natCast]
          have hc : ‖C n - A p * B (n / p)‖ ≤ 2 := by
            apply (norm_sub_le _ _).trans
            rw [norm_mul]
            have hab := mul_le_mul (hA p (hP p hp).pos) (hB (n / p) hm)
              (norm_nonneg _) zero_le_one
            nlinarith [hC n hn]
          calc
            _ ≤ 2 / ((Qae P (n / p) + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hc (by positivity)
            _ ≤ 2 := div_le_self (by norm_num) (by norm_num)
        · have hnot : ¬p ∣ n / p := by
            intro hd
            apply hsquare
            simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hgate.1).mp hd
          have he : C n = A p * B (n / p) := by
            calc
              C n = C (p * (n / p)) := congrArg C (Nat.mul_div_cancel' hgate.1).symm
              _ = _ := hproduct p hp (n / p) hm hnot
          rw [he, sub_self, zero_div, norm_zero, if_neg hsquare]
      · rw [if_neg hgate, norm_zero]
        split_ifs <;> norm_num
    _ = _ := by
      unfold Qaj
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> norm_num
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
theorem QeM (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (4 * N), ‖b n‖ ≤ 2 * Qaj P n) :
    (∑ n ∈ Ioc N (4 * N), ‖b n / (n : ℂ)‖ ^ 2) ≤
      (16 / (N : ℝ)) * ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
        (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ∑ n ∈ Ioc N (4 * N), ((2 * Qaj P n) / (N : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro n hn
      rw [norm_div, Complex.norm_natCast]
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div₀ (mul_nonneg (by norm_num) (Qa9 P n))
        (hb n hn) hNr
        (by exact_mod_cast (mem_Ioc.mp hn).1.le)
    _ = (4 * (N : ℝ)⁻¹ ^ 2) * ∑ n ∈ Ioc N (4 * N), (Qaj P n) ^ 2 := by
      have he (n : ℕ) : ((2 * Qaj P n) / (N : ℝ)) ^ 2 =
          (4 * (N : ℝ)⁻¹ ^ 2) * (Qaj P n) ^ 2 := by ring
      simp_rw [he]
      rw [← mul_sum]
    _ ≤ (4 * (N : ℝ)⁻¹ ^ 2) * ∑ n ∈ Icc 1 (4 * N), (Qaj P n) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩
      · exact fun _ _ _ => sq_nonneg _
    _ ≤ (4 * (N : ℝ)⁻¹ ^ 2) * ((4 * N : ℕ) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (Qb0 P hP (4 * N))
        (by positivity)
    _ = _ := by
      push_cast
      field_simp
      ring
theorem QeN (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (4 * N), ‖b n‖ ≤ 2 * Qaj P n)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qac (Ioc N (4 * N))
      (fun n => b n / (n : ℂ)) (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      512 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hm := QaJ (Ioc N (4 * N)) (N := 4 * N)
    (by intro n hn; exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega,
      (mem_Ioc.mp hn).2⟩) (fun n => b n / (n : ℂ)) hT
  apply hm.trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + (4 * N : ℕ)) * ((16 / (N : ℝ)) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (QeM P hP b hN hb)
        (by positivity)
    _ = 128 * Real.exp 1 * (T / (N : ℝ) + 4) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
      push_cast
      field_simp
      ring
    _ ≤ _ := by
      have hc : 0 ≤ (∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2 := by positivity
      nlinarith [mul_nonneg (Real.exp_pos 1).le hc,
        mul_nonneg (div_nonneg hT.le hNr.le) (mul_nonneg (Real.exp_pos 1).le hc)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QeD (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) {δ : ℝ} (hδ : 1 ≤ δ)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (hδ2 : δ ≤ 2) {p : ℕ} (hp : p ∈ P) (hp0 : 0 < p)
    (A B : ℕ → ℂ) (t : ℝ) :
    Qak A p t * Qai P B N (L p) t =
      ∑ n ∈ Icc 1 (4 * N), if p ∣ n then
        if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then
          ((A p * B (n / p)) / (n : ℂ) *
            Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I)) /
              ((Qae P (n / p) + 1 : ℕ) : ℂ)
        else 0
      else 0 := by
  let F : ℕ → ℂ := fun n => A p * B (n / p)
  let G : ℕ → ℂ := fun n =>
    if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then
      Qak F n t / ((Qae P (n / p) + 1 : ℕ) : ℂ)
    else 0
  have he := Qbr G p (4 * N) hp0
  simp only [Qa1, Qa0, ite_mul, one_mul, zero_mul] at he
  change _ = ∑ n ∈ Icc 1 (4 * N), if p ∣ n then G n else 0
  rw [he]
  have hrange : Icc 1 (4 * N / p) ⊆ Icc 1 (4 * N) := by
    intro m hm
    exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (mem_Icc.mp hm).2.trans (Nat.div_le_self _ _)⟩
  have hf (m : ℕ) : F (p * m) = A p * B m := by
    dsimp [F]
    rw [Nat.mul_div_cancel_left m hp0]
  have hexpand : (∑ m ∈ Icc 1 (4 * N / p), G (p * m)) =
      ∑ m ∈ Icc 1 (4 * N), G (p * m) := by
    apply sum_subset hrange
    intro m hm hout
    dsimp only [G]
    rw [Nat.mul_div_cancel_left m hp0]
    apply if_neg
    intro hw
    have hpm := (QbE hδ (show (0 : ℝ) ≤ m by positivity)
      (hL p hp).1 (hL p hp).2 rfl hw).2
    have hmul : (p : ℝ) * m ≤ (4 * N : ℕ) := by
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      push_cast
      nlinarith
    have hnat : p * m ≤ 4 * N := by exact_mod_cast hmul
    exact hout (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (Nat.le_div_iff_mul_le hp0).mpr (by simpa only [Nat.mul_comm] using hnat)⟩)
  rw [hexpand]
  unfold Qai
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  dsimp only [G]
  rw [Nat.mul_div_cancel_left m hp0]
  by_cases hw : (N : ℝ) < L p * m ∧ L p * m ≤ 2 * N
  · rw [if_pos hw, if_pos hw,
      Qc5 F A B hp0 (mem_Icc.mp hm).1 (hf m)]
    ring
  · simp only [if_neg hw, mul_zero]
noncomputable def QaM (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) (C A B : ℕ → ℂ) : ℕ → ℂ :=
  QaN P
    (fun p n => (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N)
    C A B
lemma QeG (P : Finset ℕ) (L : ℕ → ℝ)
    (hL : ∀ p ∈ P, L p ≤ p) (N : ℕ) (C A B : ℕ → ℂ)
    {n : ℕ} (hn : n ≤ N) : QaM P L N C A B n = 0 := by
  unfold QaM QaN
  apply sum_eq_zero
  intro p hp
  apply if_neg
  rintro ⟨hd, hlo, _⟩
  have hprod : L p * (n / p : ℕ) ≤ (n : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (hL p hp) (show (0 : ℝ) ≤ (n / p : ℕ) by positivity)
    simpa only [← Nat.cast_mul, Nat.mul_div_cancel' hd] using hh
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hn
  linarith
theorem Qdz (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) (N : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (C A B : ℕ → ℂ) (t : ℝ) :
    Qav P L N C t -
      (∑ p ∈ P, Qak A p t * Qai P B N (L p) t) =
      Qac (Ioc N (4 * N))
        (fun n => QaM P L N C A B n / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) t := by
  have hex : (∑ p ∈ P, Qak A p t * Qai P B N (L p) t) =
      ∑ p ∈ P, ∑ n ∈ Icc 1 (4 * N), if p ∣ n then
        if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then
          ((A p * B (n / p)) / (n : ℂ) *
            Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I)) /
              ((Qae P (n / p) + 1 : ℕ) : ℂ)
        else 0
      else 0 := by
    apply sum_congr rfl
    intro p hp
    exact QeD P L N hδ hL hδ2 hp (hP p hp).pos A B t
  rw [QcY, hex, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  unfold Qac
  calc
    _ = ∑ n ∈ Icc 1 (4 * N),
        (QaM P L N C A B n / (n : ℂ)) *
          Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
      apply sum_congr rfl
      intro n _
      unfold QaM QaN
      rw [sum_div, sum_mul]
      apply sum_congr rfl
      intro p _
      by_cases hd : p ∣ n
      · by_cases hw : (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N
        · simp only [hd, hw, ite_true, and_self, Qak]
          ring
        · simp only [hd, hw, ite_true, ite_false, and_false, sub_self, zero_div, zero_mul]
      · simp only [hd, false_and, ite_false, sub_self, zero_div, zero_mul]
    _ = _ := by
      symm
      apply sum_subset
      · intro n hn
        exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩
      · intro n hn hnot
        have hnN : n ≤ N := by
          by_contra h
          exact hnot (mem_Ioc.mpr ⟨by omega, (mem_Icc.mp hn).2⟩)
        dsimp only
        rw [QeG P L (fun p hp => (hL p hp).1) N C A B hnN]
        simp
theorem QdA (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (C A B : ℕ → ℂ) (hC : OneBounded C) (hA : OneBounded A) (hB : OneBounded B)
    (hproduct : ∀ p ∈ P, ∀ m, 0 < m → ¬p ∣ m → C (p * m) = A p * B m)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qav P L N C t -
      (∑ p ∈ P, Qak A p t * Qai P B N (L p) t)‖ ^ 2) ≤
      512 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  simp_rw [Qdz P hP L N hδ hδ2 hL C A B]
  apply QeN P hP _ hN _ hT
  intro n hn
  exact QeJ P hP _ C A B hC hA hB hproduct
    (hN.trans (mem_Ioc.mp hn).1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qa5 (P : Finset ℕ) (F : ℕ → ℂ)
    (N : ℕ) (a : ℝ) : Continuous (Qai P F N a) := by
  unfold Qai
  apply continuous_finsetSum
  intro m _
  by_cases hw : (N : ℝ) < a * m ∧ a * m ≤ 2 * N
  · simp only [if_pos hw]
    unfold Qak
    fun_prop
  · simp only [if_neg hw]
    exact continuous_const
lemma QbG {κ : Type*} [DecidableEq κ]
    (K : Finset κ) (P : Finset ℕ) (bin : ℕ → κ)
    (hbin : ∀ p ∈ P, bin p ∈ K) (lower : κ → ℝ) (N : ℕ)
    (A B : ℕ → ℂ) (t : ℝ) :
    (∑ p ∈ P, Qak A p t * Qai P B N (lower (bin p)) t) =
      ∑ k ∈ K,
        Qac (P.filter (fun p => bin p = k))
          (fun p => A p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t *
        Qai P B N (lower k) t := by
  rw [← sum_fiberwise_of_maps_to hbin]
  apply sum_congr rfl
  intro k _
  unfold Qac
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  have hbp := (mem_filter.mp hp).2
  simp only [Qak, hbp]
theorem Qca {ι : Type*}
    (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (lower : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P j, lower p ≤ p ∧ (p : ℝ) ≤ δ * lower p)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T,
      ‖Qaa (Qah J P F) N t -
        ∑ p ∈ P j, Qak F p t *
          Qai (P j) (Qah (J.erase j) P F) N (lower p) t‖ ^ 2) ≤
      1408 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P j, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P j, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) := by
  let C := Qah J P F
  let B := Qah (J.erase j) P F
  let D := Qaa C N
  let G := Qav (P j) lower N C
  let H : ℝ → ℂ := fun t => ∑ p ∈ P j, Qak F p t *
    Qai (P j) B N (lower p) t
  have hD : Continuous D := Qal _ _ _
  have hG : Continuous G := Qal _ _ _
  have hR (p : ℕ) : Continuous (fun t => Qai (P j) B N (lower p) t) :=
    Qa5 (P j) B N (lower p)
  have hH : Continuous H := by
    apply continuous_finsetSum
    intro p _
    apply Continuous.mul _ (hR p)
    unfold Qak
    fun_prop
  have hboundary := QcX (P j) (hP j hj) lower
    hN hδ hδ2 hL C (QaH J P F hFb) hT
  rw [Qcp J P hj F] at hboundary
  change (∫ t in -T..T, ‖D t - G t‖ ^ 2) ≤ _ at hboundary
  have hproduct := QdA (P j) (hP j hj) lower hN hδ hδ2 hL
    C F B (QaH J P F hFb) hFb
    (QaH (J.erase j) P F hFb)
    (fun p hp m hm hpm => Qco J P hP hdis hj F hF hp hm hpm)
    hT
  change (∫ t in -T..T, ‖G t - H t‖ ^ 2) ≤ _ at hproduct
  have hproduct' : (∫ t in -T..T, ‖G t - H t‖ ^ 2) ≤
      512 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P j, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P j, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) := by
    apply hproduct.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (by linarith)
  have hs := Qbn (fun t => D t - H t) (fun t => G t - H t)
    (hD.sub hH) (hG.sub hH) hT.le (Set.Subset.refl (Set.Ioc (-T) T))
  have he (t : ℝ) : (D t - H t) - (G t - H t) = D t - G t := by ring
  simp only [he, ← intervalIntegral.integral_of_le (show -T ≤ T by linarith)] at hs
  apply hs.trans
  have hh := add_le_add
    (mul_le_mul_of_nonneg_left hboundary (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hproduct' (by norm_num : (0 : ℝ) ≤ 2))
  convert! hh using 1; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical ComplexConjugate
lemma QbF (N : ℕ) {a : ℝ} (ha : 1 ≤ a) :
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
lemma Qc4 (N : ℕ) {a : ℝ} (ha : 0 < a)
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QaV (P : Finset ℕ) (F : ℕ → ℂ)
    (N : ℕ) {a : ℝ} (ha : 1 ≤ a) (t : ℝ) :
    Qai P F N a t =
      Qac (Ioc ⌊(N : ℝ) / a⌋₊ ⌊(2 * N : ℝ) / a⌋₊)
        (fun n => (F n / ((Qae P n + 1 : ℕ) : ℂ)) / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) t := by
  unfold Qai
  rw [← sum_filter, QbF N ha]
  unfold Qac
  apply sum_congr rfl
  intro n _
  unfold Qak
  ring
lemma Qb2 (P : Finset ℕ) (F : ℕ → ℂ)
    (hF : OneBounded F) :
    OneBounded (fun n => F n / ((Qae P n + 1 : ℕ) : ℂ)) := by
  intro n hn
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_one (by positivity : (0 : ℝ) < (Qae P n + 1 : ℕ))).mpr
  exact (hF n hn).trans (by norm_num)
theorem Qc3 (P : Finset ℕ) (F : ℕ → ℂ)
    (hF : OneBounded F) (N : ℕ) {a : ℝ} (ha : 1 ≤ a)
    (hx : 2 ≤ (N : ℝ) / a) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qai P F N a t‖ ^ 2) ≤
      32 * Real.exp 1 * (T * a / (N : ℝ) + 1) := by
  let m := ⌊(N : ℝ) / a⌋₊
  let n := ⌊(2 * N : ℝ) / a⌋₊
  have ha0 : 0 < a := by linarith
  have hNr : (0 : ℝ) < N := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * a)
    ((le_div_iff₀ ha0).mp hx)
  obtain ⟨hm, hmn, _⟩ := Qc4 N ha0 hx
  change 0 < m at hm
  change m ≤ n at hmn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hlower : (N : ℝ) / a ≤ 2 * m := by
    have hfloor := Nat.lt_floor_add_one ((N : ℝ) / a)
    change (N : ℝ) / a < (m : ℝ) + 1 at hfloor
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hNm : (N : ℝ) ≤ 2 * a * m := by
    have hh := (div_le_iff₀ ha0).mp hlower
    nlinarith
  have hnR : (n : ℝ) ≤ 4 * m := by
    have hfloor := Nat.floor_le (show 0 ≤ (2 * N : ℝ) / a by positivity)
    change (n : ℝ) ≤ (2 * N : ℝ) / a at hfloor
    have he : (2 * N : ℝ) / a = 2 * ((N : ℝ) / a) := by ring
    rw [he] at hfloor
    linarith
  have hcoeff := Qb2 P F hF
  have hmass : (∑ k ∈ Ioc m n,
      ‖(F k / ((Qae P k + 1 : ℕ) : ℂ)) / (k : ℂ)‖ ^ 2) ≤
      (m : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ k ∈ Ioc m n, ((k : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro k hk
        have hk0 : 0 < k := hm.trans (mem_Ioc.mp hk).1
        have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
        rw [norm_div, Complex.norm_natCast]
        calc
          _ ≤ (1 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (hcoeff k hk0) hkR.le) 2
          _ = _ := by simp
      _ ≤ (m : ℝ)⁻¹ - (n : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub hm.ne' hmn
      _ ≤ _ := sub_le_self _ (by positivity)
  have hmean := QaJ (Ioc m n)
    (N := n) (by intro k hk; exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hk).1; omega,
      (mem_Ioc.mp hk).2⟩)
    (fun k => (F k / ((Qae P k + 1 : ℕ) : ℂ)) / (k : ℂ)) hT
  have hTm : T / (m : ℝ) ≤ 2 * (T * a / (N : ℝ)) := by
    apply (div_le_iff₀ hmR).mpr
    calc
      T = (T * (N : ℝ)) / N := by field_simp
      _ ≤ (T * (2 * a * m)) / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNm hT.le) hNr.le
      _ = (2 * (T * a / (N : ℝ))) * m := by ring
  have hnm : (n : ℝ) / m ≤ 4 := (div_le_iff₀ hmR).mpr hnR
  simp_rw [QaV P F N ha]
  change (∫ t in -T..T, ‖Qac (Ioc m n)
    (fun k => (F k / ((Qae P k + 1 : ℕ) : ℂ)) / (k : ℂ))
    (fun k => -Real.log (k : ℝ)) t‖ ^ 2) ≤ _
  apply hmean.trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + (n : ℝ)) * (m : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = 8 * Real.exp 1 * (T / (m : ℝ) + (n : ℝ) / m) := by ring
    _ ≤ 8 * Real.exp 1 * (2 * (T * a / (N : ℝ)) + 4) :=
      mul_le_mul_of_nonneg_left (add_le_add hTm hnm) (by positivity)
    _ ≤ _ := by
      have hp : 0 ≤ Real.exp 1 * (T * a / (N : ℝ)) := by positivity
      nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def mrtGcdTriple (v : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
  (Nat.gcd v.1 v.2, (v.1 / Nat.gcd v.1 v.2, v.2 / Nat.gcd v.1 v.2))
lemma QbL (v : ℕ × ℕ) :
    (mrtGcdTriple v).1 * (mrtGcdTriple v).2.1 = v.1 :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
lemma QbM (v : ℕ × ℕ) :
    (mrtGcdTriple v).1 * (mrtGcdTriple v).2.2 = v.2 :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
lemma Qdx : Function.Injective mrtGcdTriple := by
  intro v w h
  apply Prod.ext
  · rw [← QbL v, ← QbL w, h]
  · rw [← QbM v, ← QbM w, h]
lemma Qdy {d e : ℕ} (hd : 0 < d) :
    (mrtGcdTriple (d, e)).1 *
      ((mrtGcdTriple (d, e)).2.1 * (mrtGcdTriple (d, e)).2.2) = Nat.lcm d e := by
  change Nat.gcd d e * (d / Nat.gcd d e * (e / Nat.gcd d e)) = _
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left e hd)
  calc
    _ = (Nat.gcd d e * (d / Nat.gcd d e)) *
        (Nat.gcd d e * (e / Nat.gcd d e)) := by ring
    _ = d * e := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
    _ = Nat.gcd d e * Nat.lcm d e := (Nat.gcd_mul_lcm d e).symm
theorem Qc7 (S : Finset ℕ)
    (hS : ∀ d ∈ S, 0 < d)
    (hclosed : ∀ d ∈ S, ∀ e : ℕ, 0 < e → e ∣ d → e ∈ S) (n : ℕ) :
    ((S.filter (fun d => d ∣ n)).card) ^ 2 ≤
      ((S ×ˢ (S ×ˢ S)).filter (fun v => v.1 * (v.2.1 * v.2.2) ∣ n)).card := by
  let D := S.filter (fun d => d ∣ n)
  have hm : ∀ v ∈ D ×ˢ D,
      mrtGcdTriple v ∈ (S ×ˢ (S ×ˢ S)).filter
        (fun w => w.1 * (w.2.1 * w.2.2) ∣ n) := by
    rintro ⟨d, e⟩ hv
    obtain ⟨hd, he⟩ := mem_product.mp hv
    obtain ⟨hdS, hdn⟩ := mem_filter.mp hd
    obtain ⟨heS, hen⟩ := mem_filter.mp he
    have hd0 := hS d hdS
    have he0 := hS e heS
    have hg0 := Nat.gcd_pos_of_pos_left e hd0
    have hgd := Nat.gcd_dvd_left d e
    have hge := Nat.gcd_dvd_right d e
    have hqd : 0 < d / Nat.gcd d e := Nat.div_pos (Nat.le_of_dvd hd0 hgd) hg0
    have hqe : 0 < e / Nat.gcd d e := Nat.div_pos (Nat.le_of_dvd he0 hge) hg0
    apply mem_filter.mpr
    constructor
    · exact mem_product.mpr ⟨hclosed d hdS _ hg0 hgd, mem_product.mpr
        ⟨hclosed d hdS _ hqd (Nat.div_dvd_of_dvd hgd),
          hclosed e heS _ hqe (Nat.div_dvd_of_dvd hge)⟩⟩
    · rw [Qdy hd0]
      exact Nat.lcm_dvd hdn hen
  have hc := card_le_card_of_injOn mrtGcdTriple hm
    (fun _ _ _ _ h => Qdx h)
  simpa only [card_product, pow_two] using hc
theorem Qc6 (S : Finset ℕ)
    (hS : ∀ d ∈ S, 0 < d)
    (hclosed : ∀ d ∈ S, ∀ e : ℕ, 0 < e → e ∣ d → e ∈ S) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((S.filter (fun d => d ∣ n)).card : ℝ) ^ 2) ≤
      (N : ℝ) * (∑ d ∈ S, 1 / (d : ℝ)) ^ 3 := by
  let K := S ×ˢ (S ×ˢ S)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ v ∈ K,
        if v.1 * (v.2.1 * v.2.2) ∣ n then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro n _
      have hc := Qc7 S hS hclosed n
      have hcR : ((S.filter (fun d => d ∣ n)).card : ℝ) ^ 2 ≤
          (((S ×ˢ (S ×ˢ S)).filter
            (fun v => v.1 * (v.2.1 * v.2.2) ∣ n)).card : ℝ) := by exact_mod_cast hc
      simpa only [sum_boole] using hcR
    _ = ∑ v ∈ K, ∑ n ∈ Icc 1 N,
        if v.1 * (v.2.1 * v.2.2) ∣ n then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ v ∈ K, (N : ℝ) / (v.1 * (v.2.1 * v.2.2) : ℕ) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨h1, h23⟩ := mem_product.mp hv
      obtain ⟨h2, h3⟩ := mem_product.mp h23
      rw [Qbd (Nat.mul_pos (hS _ h1) (Nat.mul_pos (hS _ h2) (hS _ h3)))]
      exact Nat.cast_div_le
    _ = (N : ℝ) * (∑ d ∈ S, 1 / (d : ℝ)) ^ 3 := by
      simp only [K, sum_product, Nat.cast_mul, ← div_div]
      simp_rw [div_eq_mul_inv]
      simp only [← mul_sum, ← sum_mul]
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtFactoredUpTo (P : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => n ∈ Nat.factoredNumbers P)
lemma Qcl (P : Finset ℕ) (N : ℕ)
    {d : ℕ} (hd : d ∈ mrtFactoredUpTo P N) : 0 < d :=
  (mem_Icc.mp (mem_filter.mp hd).1).1
lemma Qck (P : Finset ℕ) (N : ℕ)
    {d : ℕ} (hd : d ∈ mrtFactoredUpTo P N)
    {e : ℕ} (he : 0 < e) (hed : e ∣ d) : e ∈ mrtFactoredUpTo P N := by
  obtain ⟨hdN, hdP⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨he, (Nat.le_of_dvd (mem_Icc.mp hdN).1 hed).trans (mem_Icc.mp hdN).2⟩,
    Nat.mem_factoredNumbers_of_dvd hdP hed⟩
lemma Qb3 {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => (1 : ℝ) / (p ^ k : ℕ)) (1 - (1 : ℝ) / p)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hi : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hp1
  simpa only [Nat.cast_pow, one_div, inv_pow] using
    hasSum_geometric_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹) hi
lemma Qe6 {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖(1 : ℝ) / (p ^ k : ℕ)‖) := by
  have he (k : ℕ) : ‖(1 : ℝ) / (p ^ k : ℕ)‖ = 1 / (p ^ k : ℕ) :=
    Real.norm_of_nonneg (by positivity)
  simpa only [he] using (Qb3 hp).summable
lemma Qdf (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    HasSum (fun n : Nat.factoredNumbers P => (1 : ℝ) / (n.val : ℕ))
      (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) := by
  have h1 : (1 : ℝ) / (1 : ℕ) = 1 := by norm_num
  have hm {m n : ℕ} (_h : m.Coprime n) :
      (1 : ℝ) / (m * n : ℕ) = (1 / (m : ℝ)) * (1 / (n : ℝ)) := by
    simp only [Nat.cast_mul, one_div, mul_inv_rev]
    ring
  obtain ⟨_, he⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fun n : ℕ => (1 : ℝ) / n) h1 (fun {_ _} h => hm h)
    (fun {_} h => Qe6 h) P
  have hf : P.filter Nat.Prime = P := filter_true_of_mem hP
  rw [hf] at he
  have hprod : (∏ p ∈ P, ∑' k : ℕ, (1 : ℝ) / (p ^ k : ℕ)) =
      ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ :=
    prod_congr rfl (fun p hp => (Qb3 (hP p hp)).tsum_eq)
  exact hprod ▸ he
theorem Qdg (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ d ∈ mrtFactoredUpTo P N, 1 / (d : ℝ)) ≤
      ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ := by
  have hi : HasSum ((Nat.factoredNumbers P).indicator (fun n : ℕ => (1 : ℝ) / n))
      (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) :=
    (hasSum_subtype_iff_indicator (s := Nat.factoredNumbers P)
      (f := fun n : ℕ => (1 : ℝ) / n)).mp (Qdf P hP)
  rw [← hi.tsum_eq]
  calc
    _ = ∑ d ∈ mrtFactoredUpTo P N,
        (Nat.factoredNumbers P).indicator (fun n : ℕ => (1 : ℝ) / n) d := by
      apply sum_congr rfl
      intro d hd
      exact (Set.indicator_of_mem (mem_filter.mp hd).2 (fun n : ℕ => (1 : ℝ) / n)).symm
    _ ≤ _ := hi.summable.sum_le_tsum _ (fun d _ =>
      Set.indicator_nonneg (fun n _ => by positivity) d)
lemma QeL {p : ℕ} (hp : p.Prime) :
    (1 - (1 : ℝ) / p)⁻¹ ≤ Real.exp (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hnon : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have hhalf : (1 : ℝ) / p ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hp2
  have hz : ‖(((1 : ℝ) / p : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon] using hhalf
  have he := QdS hz
  have hpos : 0 < 1 - (1 : ℝ) / p := by linarith
  have hn : ‖(1 - (((1 : ℝ) / p : ℝ) : ℂ))⁻¹‖ = (1 - (1 : ℝ) / p)⁻¹ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity :
        0 ≤ (1 - (1 : ℝ) / p)⁻¹)]
  simpa only [hn, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hnon] using he
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QeR {r : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (v : Fin r → ℕ)
    (hv : v ∈ Fintype.piFinset (fun _ : Fin r => P)) :
    (∏ i, v i) ∈ Nat.factoredNumbers P := by
  apply Nat.mem_factoredNumbers'.mpr
  intro p hp hdiv
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff v).mp hdiv
  have hvi := Fintype.mem_piFinset.mp hv i
  have he := (Nat.prime_dvd_prime_iff_eq hp (hP _ hvi)).mp hi
  exact he.symm ▸ hvi
noncomputable def QaD (P M : Finset ℕ) (r n : ℕ) :
    Finset ((Fin r → ℕ) × ℕ) :=
  ((Fintype.piFinset (fun _ : Fin r => P)) ×ˢ M).filter
    (fun v => (∏ i, v.1 i) * v.2 = n)
theorem Qer (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ℕ) {n U : ℕ} (hn : 0 < n) (hnU : n ≤ U) :
    (QaD P M r n).card ≤ r.factorial *
      (((mrtFactoredUpTo P U).filter (fun d => d ∣ n)).card) := by
  let V := Fintype.piFinset (fun _ : Fin r => P)
  let S := QaD P M r n
  let D := (mrtFactoredUpTo P U).filter (fun d => d ∣ n)
  have htuple (v : Fin r → ℕ) (hv : v ∈ V) : 0 < ∏ i, v i :=
    prod_pos (fun i _ => (hP _ (Fintype.mem_piFinset.mp hv i)).pos)
  have hmap : ∀ v ∈ S, (∏ i, v.1 i) ∈ D := by
    intro v hv
    obtain ⟨hvm, hprod⟩ := mem_filter.mp hv
    obtain ⟨hvP, _⟩ := mem_product.mp hvm
    have hd : (∏ i, v.1 i) ∣ n := hprod ▸ dvd_mul_right _ _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨htuple _ hvP, (Nat.le_of_dvd hn hd).trans hnU⟩,
      QeR P hP v.1 hvP⟩, hd⟩
  have hfiber (d : ℕ) : (S.filter (fun v => (∏ i, v.1 i) = d)).card ≤ r.factorial := by
    apply le_trans (card_le_card_of_injOn Prod.fst ?_ ?_)
      (QeK V (fun v hv i =>
        hP _ (Fintype.mem_piFinset.mp hv i)) d)
    · intro v hv
      obtain ⟨hvS, hvd⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hvS).1).1, hvd⟩
    · intro v hv w hw he
      obtain ⟨hvS, _⟩ := mem_filter.mp hv
      obtain ⟨hwS, _⟩ := mem_filter.mp hw
      have hvp := (mem_filter.mp hvS).2
      have hwp := (mem_filter.mp hwS).2
      apply Prod.ext he
      apply Nat.eq_of_mul_eq_mul_left
        (htuple v.1 (mem_product.mp (mem_filter.mp hvS).1).1)
      calc
        _ = n := hvp
        _ = _ := by rw [he]; exact hwp.symm
  have hcount : (∑ d ∈ D, (S.filter (fun v => (∏ i, v.1 i) = d)).card) = S.card := by
    simpa using (sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ)))
  rw [← hcount]
  calc
    _ ≤ ∑ _d ∈ D, r.factorial := sum_le_sum (fun d _ => hfiber d)
    _ = _ := by simp [D, Nat.mul_comm]
noncomputable def QaC (P M : Finset ℕ)
    (a b : ℕ → ℂ) (r n : ℕ) : ℂ :=
  ∑ v ∈ QaD P M r n, (∏ i, a (v.1 i)) * b v.2
theorem Qep (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (a b : ℕ → ℂ)
    (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (hb : ∀ m ∈ M, ‖b m‖ ≤ 1)
    (r : ℕ) {n U : ℕ} (hn : 0 < n) (hnU : n ≤ U) :
    ‖QaC P M a b r n‖ ≤ (r.factorial : ℝ) *
      (((mrtFactoredUpTo P U).filter (fun d => d ∣ n)).card : ℝ) := by
  have ht (v : (Fin r → ℕ) × ℕ) (hv : v ∈ QaD P M r n) :
      ‖(∏ i, a (v.1 i)) * b v.2‖ ≤ 1 := by
    obtain ⟨hvm, _⟩ := mem_filter.mp hv
    obtain ⟨hvP, hvM⟩ := mem_product.mp hvm
    rw [norm_mul, norm_prod]
    have hp : (∏ i, ‖a (v.1 i)‖) ≤ 1 :=
      prod_le_one (fun _ _ => norm_nonneg _)
        (fun i _ => ha _ (Fintype.mem_piFinset.mp hvP i))
    exact (mul_le_mul hp (hb _ hvM) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  calc
    _ ≤ ∑ _v ∈ QaD P M r n, (1 : ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum ht)
    _ = ((QaD P M r n).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast Qer P M hP r hn hnU
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qe3 (a : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), if i = 0 then 0 else a i) = ∑ i ∈ Icc 1 n, a i := by
  rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp only [ite_true, zero_add]
  have he : Ioc 0 n = Icc 1 n := by ext i; simp only [mem_Ioc, mem_Icc]; omega
  rw [he]
  apply sum_congr rfl
  intro i hi
  rw [if_neg (by have := (mem_Icc.mp hi).1; omega)]
lemma Qfp (a : ℕ → ℝ) {m n : ℕ} (hmn : m < n) :
    (∑ i ∈ Ioc m n, a i / (i : ℝ) ^ 2) =
      (∑ i ∈ Icc 1 n, a i) / (n : ℝ) ^ 2 -
      (∑ i ∈ Icc 1 m, a i) / (m + 1 : ℕ) ^ 2 +
      ∑ i ∈ Ioc m (n - 1), (∑ j ∈ Icc 1 i, a j) *
        (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2) := by
  have he := sum_Ioc_by_parts (fun i : ℕ => (1 : ℝ) / (i : ℝ) ^ 2)
    (fun i : ℕ => if i = 0 then 0 else a i) hmn
  simp only [smul_eq_mul, Qe3] at he
  have hl : (∑ i ∈ Ioc m n, 1 / (i : ℝ) ^ 2 * (if i = 0 then 0 else a i)) =
      ∑ i ∈ Ioc m n, a i / (i : ℝ) ^ 2 := by
    apply sum_congr rfl
    intro i hi
    rw [if_neg (by have := (mem_Ioc.mp hi).1; omega)]
    ring
  rw [hl] at he
  rw [he]
  have hs : (∑ i ∈ Ioc m (n - 1),
      (1 / (i + 1 : ℕ) ^ 2 - 1 / (i : ℝ) ^ 2) * (∑ j ∈ Icc 1 i, a j)) =
      -(∑ i ∈ Ioc m (n - 1), (∑ j ∈ Icc 1 i, a j) *
        (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hs]
  ring
theorem Qfy (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    {L U : ℕ} (hL : 0 < L) (hLU : L ≤ U) {C : ℝ} (hC : 0 ≤ C)
    (hprefix : ∀ n ≤ U, (∑ i ∈ Icc 1 n, a i) ≤ C * n) :
    (∑ i ∈ Ioc L U, a i / (i : ℝ) ^ 2) ≤ 2 * C / L := by
  by_cases heq : L = U
  · subst U
    simp only [Ioc_eq_empty_of_le le_rfl, sum_empty]
    positivity
  have hlt : L < U := lt_of_le_of_ne hLU heq
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hUR : (0 : ℝ) < U := by exact_mod_cast hL.trans_le hLU
  have hgap (i : ℕ) (hi : i ∈ Ioc L (U - 1)) :
      (∑ j ∈ Icc 1 i, a j) * (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2) ≤
        2 * C * (1 / (i : ℝ) - 1 / (i + 1 : ℕ)) := by
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hL.trans (mem_Ioc.mp hi).1
    have hiU : i ≤ U := (mem_Ioc.mp hi).2.trans (Nat.sub_le _ _)
    have hnon : 0 ≤ 1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2 := by
      apply sub_nonneg.mpr
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      nlinarith
    calc
      _ ≤ (C * i) * (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2) :=
        mul_le_mul_of_nonneg_right (hprefix i hiU) hnon
      _ ≤ _ := by
        have hg : (i : ℝ) * (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2) ≤
            2 * (1 / (i : ℝ) - 1 / (i + 1 : ℕ)) := by
          push_cast
          field_simp
          nlinarith
        nlinarith
  have htel : (∑ i ∈ Ioc L (U - 1), (1 / (i : ℝ) - 1 / (i + 1 : ℕ))) =
      1 / (L + 1 : ℕ) - 1 / (U : ℝ) := by
    have hset : Ioc L (U - 1) = Ico (L + 1) U := by
      ext i
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [hset]
    calc
      _ = -(∑ i ∈ Ico (L + 1) U, (1 / (i + 1 : ℕ) - 1 / (i : ℝ))) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [sum_Ico_sub (fun i : ℕ => (1 : ℝ) / i) (show L + 1 ≤ U by omega)]
        ring
  rw [Qfp a hlt]
  have htop : (∑ i ∈ Icc 1 U, a i) / (U : ℝ) ^ 2 ≤ C / U := by
    apply (div_le_div_of_nonneg_right (hprefix U le_rfl) (sq_nonneg _)).trans_eq
    field_simp
  have hbot : 0 ≤ (∑ i ∈ Icc 1 L, a i) / (L + 1 : ℕ) ^ 2 :=
    div_nonneg (sum_nonneg (fun i _ => ha i)) (sq_nonneg _)
  have hsum := sum_le_sum hgap
  rw [← mul_sum, htel] at hsum
  have hn : 0 ≤ C / (U : ℝ) := div_nonneg hC hUR.le
  calc
    _ ≤ C / U + 2 * C * (1 / (L + 1 : ℕ) - 1 / (U : ℝ)) := by linarith
    _ = 2 * C / (L + 1 : ℕ) - C / U := by ring
    _ ≤ 2 * C / (L + 1 : ℕ) := sub_le_self _ hn
    _ ≤ 2 * C / L := div_le_div_of_nonneg_left (by positivity) hLR
      (by exact_mod_cast Nat.le_add_right L 1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
theorem Qde (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {L U : ℕ}
    (hL : 0 < L) (hLU : L ≤ U) {A : ℝ}
    (hb : ∀ n ∈ Ioc L U, ‖b n‖ ≤ A *
      (((mrtFactoredUpTo P U).filter (fun d => d ∣ n)).card : ℝ)) :
    (∑ n ∈ Ioc L U, ‖b n / (n : ℂ)‖ ^ 2) ≤
      (2 / (L : ℝ)) * A ^ 2 * (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3 := by
  let S := mrtFactoredUpTo P U
  let g : ℕ → ℝ := fun n => ((S.filter (fun d => d ∣ n)).card : ℝ) ^ 2
  let E := ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹
  have hE : 0 ≤ E := by
    apply prod_nonneg
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have hi : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    exact inv_nonneg.mpr (by linarith)
  have hpref (n : ℕ) (_hn : n ≤ U) : (∑ i ∈ Icc 1 n, g i) ≤ E ^ 3 * n := by
    have hc := Qc6 S
      (fun _ hd => Qcl P U hd)
      (fun _ hd _ he hed => Qck P U hd he hed) n
    calc
      _ ≤ (n : ℝ) * (∑ d ∈ S, 1 / (d : ℝ)) ^ 3 := hc
      _ ≤ (n : ℝ) * E ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
          (Qdg P hP U) 3
      _ = _ := mul_comm _ _
  have ht := Qfy g (fun _ => sq_nonneg _) hL hLU
    (pow_nonneg hE 3) hpref
  calc
    _ ≤ ∑ n ∈ Ioc L U, A ^ 2 * (g n / (n : ℝ) ^ 2) := by
      apply sum_le_sum
      intro n hn
      rw [norm_div, Complex.norm_natCast, div_pow]
      apply (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hb n hn) 2) (sq_nonneg _)).trans_eq
      dsimp [g]
      ring
    _ = A ^ 2 * ∑ n ∈ Ioc L U, g n / (n : ℝ) ^ 2 := (mul_sum _ _ _).symm
    _ ≤ A ^ 2 * (2 * E ^ 3 / L) :=
      mul_le_mul_of_nonneg_left ht (sq_nonneg A)
    _ = _ := by ring
theorem Qen (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (a b : ℕ → ℂ)
    (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (hb : ∀ m ∈ M, ‖b m‖ ≤ 1)
    (r : ℕ) {L U : ℕ} (hL : 0 < L) (hLU : L ≤ U)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qac (Ioc L U)
      (fun n => QaC P M a b r n / (n : ℂ))
      (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      16 * Real.exp 1 * ((T + U) / (L : ℝ)) * (r.factorial : ℝ) ^ 2 *
        (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3 := by
  have hs : Ioc L U ⊆ Ioc 0 U := by
    intro n hn
    exact mem_Ioc.mpr ⟨lt_of_lt_of_le hL (mem_Ioc.mp hn).1.le, (mem_Ioc.mp hn).2⟩
  apply (QaJ (Ioc L U) (N := U) hs
    (fun n => QaC P M a b r n / (n : ℂ)) hT).trans
  have hmass := Qde P hP
    (QaC P M a b r) hL hLU
    (fun n hn => Qep P M hP a b ha hb r
      (lt_of_lt_of_le hL (mem_Ioc.mp hn).1.le) (mem_Ioc.mp hn).2)
  calc
    _ ≤ (8 * Real.exp 1 * (T + U)) *
        ((2 / (L : ℝ)) * (r.factorial : ℝ) ^ 2 *
          (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qez {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    Complex.exp (((-Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-Real.log ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul
    (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')]
  congr 1
  push_cast
  ring
lemma Qey {r : ℕ} (v : Fin r → ℕ)
    (hv : ∀ i, 0 < v i) {m : ℕ} (hm : 0 < m) (a b : ℕ → ℂ) (t : ℝ) :
    (∏ i, (a (v i) / (v i : ℂ)) *
      Complex.exp (((-Real.log (v i : ℝ) * t : ℝ) : ℂ) * Complex.I)) *
      ((b m / (m : ℂ)) *
        Complex.exp (((-Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
      ((∏ i, a (v i)) * b m) / ((∏ i, v i) * m : ℕ) *
        Complex.exp (((-Real.log (((∏ i, v i) * m : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  rw [prod_mul_distrib, prod_div_distrib, QeS v hv t]
  have hprod : 0 < ∏ i, v i := prod_pos (fun i _ => hv i)
  have he := Qez hprod hm t
  rw [← he]
  push_cast
  ring
theorem Qeo (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hM : ∀ m ∈ M, 0 < m)
    (a b : ℕ → ℂ) (r L U : ℕ)
    (hsupport : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => P), ∀ m ∈ M,
      L < (∏ i, v i) * m ∧ (∏ i, v i) * m ≤ U) (t : ℝ) :
    (Qac P (fun p => a p / (p : ℂ))
      (fun p => -Real.log (p : ℝ)) t) ^ r *
      Qac M (fun m => b m / (m : ℂ))
        (fun m => -Real.log (m : ℝ)) t =
      Qac (Ioc L U)
        (fun n => QaC P M a b r n / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) t := by
  let V := Fintype.piFinset (fun _ : Fin r => P)
  let S := V ×ˢ M
  let mult : ((Fin r → ℕ) × ℕ) → ℕ := fun v => (∏ i, v.1 i) * v.2
  let coeff : ((Fin r → ℕ) × ℕ) → ℂ := fun v => (∏ i, a (v.1 i)) * b v.2
  let term : ℕ → ℂ := fun n => (n : ℂ)⁻¹ *
    Complex.exp (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)
  have hmap : ∀ v ∈ S, mult v ∈ Ioc L U := by
    intro v hv
    exact mem_Ioc.mpr (hsupport v.1 (mem_product.mp hv).1 v.2 (mem_product.mp hv).2)
  have hgroup : (∑ n ∈ Ioc L U, ∑ v ∈ S.filter (fun v => mult v = n),
      coeff v * term (mult v)) = ∑ v ∈ S, coeff v * term (mult v) :=
    sum_fiberwise_of_maps_to hmap _
  have hright : Qac (Ioc L U)
      (fun n => QaC P M a b r n / (n : ℂ))
      (fun n => -Real.log (n : ℝ)) t = ∑ v ∈ S, coeff v * term (mult v) := by
    rw [← hgroup]
    unfold Qac QaC QaD
    apply sum_congr rfl
    intro n _
    simp only [sum_div, sum_mul]
    apply sum_congr rfl
    intro v hv
    have he : mult v = n := (mem_filter.mp hv).2
    change coeff v / (n : ℂ) * _ = coeff v * term (mult v)
    rw [he]
    dsimp [term]
    ring
  rw [hright]
  unfold Qac
  rw [sum_pow', sum_mul]
  simp_rw [mul_sum]
  rw [sum_product]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro m hm
  simpa only [coeff, term, mult, div_eq_mul_inv, mul_assoc] using
    Qey v
      (fun i => (hP _ (Fintype.mem_piFinset.mp hv i)).pos) (hM m hm) a b t
theorem Qeq (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hM : ∀ m ∈ M, 0 < m)
    (a b : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (hb : ∀ m ∈ M, ‖b m‖ ≤ 1)
    (r : ℕ) {L U : ℕ} (hL : 0 < L) (hLU : L ≤ U)
    (hsupport : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => P), ∀ m ∈ M,
      L < (∏ i, v i) * m ∧ (∏ i, v i) * m ≤ U)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖(Qac P (fun p => a p / (p : ℂ))
      (fun p => -Real.log (p : ℝ)) t) ^ r *
        Qac M (fun m => b m / (m : ℂ))
          (fun m => -Real.log (m : ℝ)) t‖ ^ 2) ≤
      16 * Real.exp 1 * ((T + U) / (L : ℝ)) * (r.factorial : ℝ) ^ 2 *
        (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3 := by
  simp_rw [Qeo P M hP hM a b r L U hsupport]
  exact Qen P M hP a b ha hb r hL hLU hT
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qb4 (P : Finset ℕ) {Y : ℕ} (hY : 0 < Y)
    (hP : P ⊆ Icc Y (2 * Y)) :
    (∑ p ∈ P, (1 : ℝ) / p) ≤ 2 := by
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hc : P.card ≤ 2 * Y := by
    have hh := card_le_card hP
    rw [Nat.card_Icc] at hh
    omega
  calc
    _ ≤ ∑ _p ∈ P, (1 : ℝ) / Y := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hYR (by exact_mod_cast (mem_Icc.mp (hP hp)).1)
    _ = (P.card : ℝ) / Y := by simp [div_eq_mul_inv]
    _ ≤ 2 := (div_le_iff₀ hYR).mpr (by exact_mod_cast hc)
lemma Qfj (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) {Y : ℕ} (hY : 0 < Y)
    (hP : P ⊆ Icc Y (2 * Y)) :
    (∑ p ∈ P, ((1 : ℝ) / p) ^ 2) ≤ 1 := by
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hmem
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hmem).two_le
      have hi : (1 : ℝ) / p ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hp2
      nlinarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
    _ ≤ (1 / 2 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (Qb4 P hY hP) (by norm_num)
    _ = 1 := by norm_num
theorem Qfi (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) {Y : ℕ} (hY : 0 < Y)
    (hP : P ⊆ Icc Y (2 * Y)) :
    (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3 ≤ Real.exp 9 := by
  have hprod : (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ≤
      Real.exp (∑ p ∈ P, (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2)) := by
    rw [Real.exp_sum]
    apply prod_le_prod
    · intro p hmem
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hmem).two_le
      have hi : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)
    · exact fun p hmem => QeL (hp p hmem)
  have hn : 0 ≤ ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ := by
    apply prod_nonneg
    intro p hmem
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hmem).two_le
    have hi : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_nonneg.mpr (by linarith)
  calc
    _ ≤ (Real.exp (∑ p ∈ P, (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2))) ^ 3 :=
      pow_le_pow_left₀ hn hprod 3
    _ = Real.exp (3 * ∑ p ∈ P, (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2)) := by
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [sum_add_distrib]
      linarith [Qb4 P hY hP,
        Qfj P hp hY hP]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
theorem Qfn (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {Y N : ℕ} (hY : 0 < Y) (hN : 0 < N)
    (hbin : P ⊆ Icc Y (2 * Y)) (a : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1)
    (F : ℕ → ℂ) (hF : OneBounded F) {u : ℝ} (hu : 1 ≤ u)
    (r : ℕ) (hpowlo : u ≤ (Y : ℝ) ^ r) (hpowhi : (Y : ℝ) ^ r ≤ u * Y)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖(Qac P (fun p => a p / (p : ℂ))
      (fun p => -Real.log (p : ℝ)) t) ^ r *
        Qai Q F N u t‖ ^ 2) ≤
      16 * Real.exp 10 * (T / (N : ℝ) + (2 : ℝ) ^ (r + 1) * Y) *
        (r.factorial : ℝ) ^ 2 := by
  let M := Ioc ⌊(N : ℝ) / u⌋₊ ⌊(2 * N : ℝ) / u⌋₊
  let B : ℕ → ℂ := fun n => F n / ((Qae Q n + 1 : ℕ) : ℂ)
  let U : ℕ := 2 ^ (r + 1) * Y * N
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hM (m : ℕ) (hm : m ∈ M) : 0 < m := by
    have := (mem_Ioc.mp hm).1
    omega
  have hwindow (m : ℕ) (hm : m ∈ M) : (N : ℝ) < u * m ∧ u * m ≤ 2 * N := by
    change m ∈ Ioc ⌊(N : ℝ) / u⌋₊ ⌊(2 * N : ℝ) / u⌋₊ at hm
    rw [← QbF N hu] at hm
    exact (mem_filter.mp hm).2
  have hsupport : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => P), ∀ m ∈ M,
      N < (∏ i, v i) * m ∧ (∏ i, v i) * m ≤ U := by
    intro v hv m hm
    have hlo : Y ^ r ≤ ∏ i, v i := by
      calc
        _ = ∏ _i : Fin r, Y := by simp
        _ ≤ _ := prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ =>
          (mem_Icc.mp (hbin (Fintype.mem_piFinset.mp hv i))).1)
    have hhi : (∏ i, v i) ≤ (2 * Y) ^ r := by
      calc
        _ ≤ ∏ _i : Fin r, 2 * Y := prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ =>
          (mem_Icc.mp (hbin (Fintype.mem_piFinset.mp hv i))).2)
        _ = _ := by simp
    have hloR : u ≤ ((∏ i, v i : ℕ) : ℝ) := hpowlo.trans (by exact_mod_cast hlo)
    have hhiR : ((∏ i, v i : ℕ) : ℝ) ≤ (2 : ℝ) ^ r * u * Y := by
      calc
        _ ≤ ((2 : ℝ) * Y) ^ r := by exact_mod_cast hhi
        _ = (2 : ℝ) ^ r * (Y : ℝ) ^ r := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ r * (u * Y) :=
          mul_le_mul_of_nonneg_left hpowhi (by positivity)
        _ = _ := by ring
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hw := hwindow m hm
    constructor
    · have hh := hw.1.trans_le (mul_le_mul_of_nonneg_right hloR hm0)
      exact_mod_cast hh
    · have hh : ((∏ i, v i : ℕ) : ℝ) * m ≤
          (2 : ℝ) ^ (r + 1) * Y * N := by
        calc
          _ ≤ ((2 : ℝ) ^ r * u * Y) * m := mul_le_mul_of_nonneg_right hhiR hm0
          _ = ((2 : ℝ) ^ r * Y) * (u * m) := by ring
          _ ≤ ((2 : ℝ) ^ r * Y) * (2 * N) :=
            mul_le_mul_of_nonneg_left hw.2 (by positivity)
          _ = _ := by rw [pow_succ]; ring
      exact_mod_cast hh
  have hNU : N ≤ U := by
    have hp : 1 ≤ 2 ^ (r + 1) := one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))
    have hfactor : 1 ≤ 2 ^ (r + 1) * Y := one_le_mul_of_one_le_of_one_le hp hY
    simpa only [U, one_mul] using Nat.mul_le_mul_right N hfactor
  have hbound := Qeq P M hP hM a B ha
    (fun m hm => Qb2 Q F hF m (hM m hm))
    r hN hNU hsupport hT
  have he (t : ℝ) : Qai Q F N u t =
      Qac M (fun m => B m / (m : ℂ))
        (fun m => -Real.log (m : ℝ)) t := QaV Q F N hu t
  simp_rw [he]
  apply hbound.trans
  have hratio : (T + (U : ℝ)) / (N : ℝ) =
      T / (N : ℝ) + (2 : ℝ) ^ (r + 1) * Y := by
    dsimp [U]
    push_cast
    field_simp [hNR.ne']
  rw [hratio]
  calc
    _ ≤ 16 * Real.exp 1 * (T / (N : ℝ) + (2 : ℝ) ^ (r + 1) * Y) *
        (r.factorial : ℝ) ^ 2 * Real.exp 9 :=
      mul_le_mul_of_nonneg_left (Qfi P hP hY hbin) (by positivity)
    _ = _ := by
      rw [show Real.exp 10 = Real.exp 1 * Real.exp 9 by rw [← Real.exp_add]; norm_num]
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
theorem QcE (Q R : ℝ → ℂ) (hQ : Continuous Q) (hR : Continuous R)
    (r : ℕ) {T V : ℝ} (hT : 0 ≤ T) (hV : 0 < V)
    {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤ ‖Q t‖) :
    (∫ t in E, ‖R t‖ ^ 2) ≤
      (∫ t in -T..T, ‖Q t ^ r * R t‖ ^ 2) / V ^ (2 * r) := by
  have hprod : Continuous (fun t => Q t ^ r * R t) := (hQ.pow r).mul hR
  have hi := Qay hprod hT hE
  apply (le_div_iff₀ (pow_pos hV _)).mpr
  calc
    _ = ∫ t in E, V ^ (2 * r) * ‖R t‖ ^ 2 := by
      rw [integral_const_mul]
      ring
    _ ≤ ∫ t in E, ‖Q t ^ r * R t‖ ^ 2 := by
      apply setIntegral_mono_of_nonneg (fun _ _ => by positivity) _ hi
      intro t ht
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm r 2]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hV.le (hlarge t ht) _) (sq_nonneg _)
    _ ≤ _ := Qbo hprod hT hE
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qff {ι : Type*} (J : Finset ι)
    (Q R : ι → ℝ → ℂ) (hR : ∀ j ∈ J, Continuous (R j)) (A : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hQ : ∀ j ∈ J, ∀ t ∈ E, ‖Q j t‖ ≤ A j) :
    (∫ t in E, ‖∑ j ∈ J, Q j t * R j t‖ ^ 2) ≤
      (J.card : ℝ) * ∑ j ∈ J, (A j) ^ 2 * (∫ t in E, ‖R j t‖ ^ 2) := by
  have hi (j : ι) (hj : j ∈ J) := Qay (hR j hj) hT hE
  calc
    _ ≤ ∫ t in E, (J.card : ℝ) * ∑ j ∈ J, (A j) ^ 2 * ‖R j t‖ ^ 2 := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((integrable_finsetSum J (fun j hj => (hi j hj).const_mul ((A j) ^ 2))).const_mul _)
      intro t ht
      apply (QbX J (fun j => Q j t * R j t)).trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro j hj
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hQ j hj t ht) 2) (sq_nonneg _)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum J (fun j hj => (hi j hj).const_mul ((A j) ^ 2))]
      simp only [integral_const_mul]
theorem Qfk (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {Y N : ℕ} (hY : 0 < Y) (hN : 0 < N)
    (hbin : P ⊆ Icc Y (2 * Y)) (a : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1)
    (F : ℕ → ℂ) (hF : OneBounded F) {u : ℝ} (hu : 1 ≤ u)
    (r : ℕ) (hpowlo : u ≤ (Y : ℝ) ^ r) (hpowhi : (Y : ℝ) ^ r ≤ u * Y)
    {T V : ℝ} (hT : 0 < T) (hV : 0 < V)
    {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤ ‖Qac P
      (fun p => a p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in E, ‖Qai Q F N u t‖ ^ 2) ≤
      (16 * Real.exp 10 * (T / (N : ℝ) + (2 : ℝ) ^ (r + 1) * Y) *
        (r.factorial : ℝ) ^ 2) / V ^ (2 * r) := by
  have hR : Continuous (Qai Q F N u) := by
    have he : Qai Q F N u =
        Qac (Ioc ⌊(N : ℝ) / u⌋₊ ⌊(2 * N : ℝ) / u⌋₊)
          (fun n => (F n / ((Qae Q n + 1 : ℕ) : ℂ)) / (n : ℂ))
          (fun n => -Real.log (n : ℝ)) :=
      funext (QaV Q F N hu)
    rw [he]
    exact Qal _ _ _
  apply (QcE _ _ (Qal _ _ _) hR
    r hT.le hV hE hlarge).trans
  exact div_le_div_of_nonneg_right
    (Qfn P Q hP hY hN hbin a ha F hF hu r hpowlo hpowhi hT)
    (pow_nonneg hV.le _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qas {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (j : ℕ) : Set ℝ :=
  {t | ∀ k ∈ K j, ‖Q j k t‖ ≤ A j k}
noncomputable def Qaw {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (j : ℕ) : Set ℝ :=
  Qas K Q A j \ ⋃ i ∈ range j, Qas K Q A i
noncomputable def mrtNoSmallBand {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (J : ℕ) : Set ℝ :=
  (⋃ j ∈ range J, Qas K Q A j)ᶜ
lemma Qb6 {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) (j : ℕ) :
    MeasurableSet (Qas K Q A j) := by
  have he : Qas K Q A j =
      ⋂ k ∈ K j, {t | ‖Q j k t‖ ≤ A j k} := by
    ext t
    simp [Qas]
  rw [he]
  exact (K j).measurableSet_biInter (fun k _ =>
    (isClosed_le (hQ j k).norm continuous_const).measurableSet)
lemma Qdp {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) (j : ℕ) :
    MeasurableSet (Qaw K Q A j) :=
  (Qb6 K Q A hQ j).diff
    ((range j).measurableSet_biUnion (fun i _ =>
      Qb6 K Q A hQ i))
lemma Qdo {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Qaw K Q A i) (Qaw K Q A j) := by
  apply Set.disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨mem_range.mpr hlt, hi.1⟩⟩)
  · exact hi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨mem_range.mpr hgt, hj.1⟩⟩)
theorem Qdu {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (J : ℕ) (S : Set ℝ) :
    S = (S ∩ mrtNoSmallBand K Q A J) ∪
      ⋃ j ∈ range J, S ∩ Qaw K Q A j := by
  ext t
  constructor
  · intro ht
    by_cases he : ∃ j < J, t ∈ Qas K Q A j
    · right
      let j := Nat.find he
      have hj := Nat.find_spec he
      apply Set.mem_iUnion.mpr
      refine ⟨j, Set.mem_iUnion.mpr ⟨mem_range.mpr hj.1, ht, hj.2, ?_⟩⟩
      intro hprev
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hprev
      obtain ⟨hij, hit⟩ := Set.mem_iUnion.mp hi
      have hil : i < j := mem_range.mp hij
      exact Nat.find_min he hil ⟨hil.trans hj.1, hit⟩
    · left
      refine ⟨ht, ?_⟩
      intro hsmall
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hsmall
      obtain ⟨hjJ, hjt⟩ := Set.mem_iUnion.mp hj
      exact he ⟨j, mem_range.mp hjJ, hjt⟩
  · rintro (ht | ht)
    · exact ht.1
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht
      obtain ⟨_, hjt⟩ := Set.mem_iUnion.mp hj
      exact hjt.1
theorem QdM {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) {j : ℕ} (hj : 0 < j)
    {t : ℝ} (ht : t ∈ Qaw K Q A j) :
    ∃ k ∈ K (j - 1), A (j - 1) k < ‖Q (j - 1) k t‖ := by
  have hn : t ∉ Qas K Q A (j - 1) := by
    intro hsmall
    exact ht.2 (Set.mem_iUnion.mpr ⟨j - 1,
      Set.mem_iUnion.mpr ⟨mem_range.mpr (by omega), hsmall⟩⟩)
  simp only [Qas, Set.mem_ofPred_eq, not_forall, not_le, exists_prop] at hn
  exact hn
theorem Qdv {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) (J : ℕ) {S : Set ℝ}
    (hS : MeasurableSet S) (f : ℝ → ℝ) (hf : IntegrableOn f S) :
    (∫ t in S, f t) = (∫ t in S ∩ mrtNoSmallBand K Q A J, f t) +
      ∑ j ∈ range J, ∫ t in S ∩ Qaw K Q A j, f t := by
  let E := S ∩ mrtNoSmallBand K Q A J
  let B := fun j => S ∩ Qaw K Q A j
  have hBsub (j : ℕ) : B j ⊆ S := Set.inter_subset_left
  have hBmeas (j : ℕ) : MeasurableSet (B j) :=
    hS.inter (Qdp K Q A hQ j)
  have hBdis : Set.Pairwise (↑(range J)) (fun i j => Disjoint (B i) (B j)) := by
    intro i _ j _ hij
    exact (Qdo K Q A hij).mono
      Set.inter_subset_right Set.inter_subset_right
  have hsum := integral_biUnion_finset (range J) (fun j _ => hBmeas j) hBdis
    (fun j _ => hf.mono_set (hBsub j))
  have hdis : Disjoint E (⋃ j ∈ range J, B j) := by
    apply Set.disjoint_left.mpr
    intro t ht hU
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hU
    obtain ⟨hjJ, hjt⟩ := Set.mem_iUnion.mp hj
    exact ht.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjJ, hjt.2.1⟩⟩)
  have hUsub : (⋃ j ∈ range J, B j) ⊆ S := by
    intro t ht
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht
    obtain ⟨_, hjt⟩ := Set.mem_iUnion.mp hj
    exact hjt.1
  conv_lhs => rw [Qdu K Q A J S]
  rw [setIntegral_union hdis ((range J).measurableSet_biUnion (fun j _ => hBmeas j))
    (hf.mono_set Set.inter_subset_left) (hf.mono_set hUsub), hsum]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QeB {ι : Type*} (I : Finset ι)
    (E : ι → Set ℝ) (hE : ∀ i ∈ I, MeasurableSet (E i)) {S : Set ℝ}
    (hS : MeasurableSet S) (f : ℝ → ℝ) (hf : IntegrableOn f S)
    (hf0 : ∀ t ∈ S, 0 ≤ f t) (hcover : ∀ t ∈ S, ∃ i ∈ I, t ∈ E i) :
    (∫ t in S, f t) ≤ ∑ i ∈ I, ∫ t in S ∩ E i, f t := by
  have hi (i : ι) (hmem : i ∈ I) : IntegrableOn ((E i).indicator f) S :=
    hf.indicator (hE i hmem)
  calc
    _ ≤ ∫ t in S, ∑ i ∈ I, (E i).indicator f t := by
      apply setIntegral_mono_on hf (integrable_finsetSum I hi) hS
      intro t ht
      obtain ⟨i, hiI, hit⟩ := hcover t ht
      calc
        f t = (E i).indicator f t := (Set.indicator_of_mem hit f).symm
        _ ≤ ∑ i ∈ I, (E i).indicator f t := by
          apply single_le_sum _ hiI
          intro k _
          by_cases hk : t ∈ E k
          · rw [Set.indicator_of_mem hk f]
            exact hf0 t ht
          · rw [Set.indicator_of_notMem hk f]
    _ = ∑ i ∈ I, ∫ t in S, (E i).indicator f t := integral_finsetSum I hi
    _ = _ := by
      apply sum_congr rfl
      intro i hiI
      exact setIntegral_indicator (hE i hiI)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qag (Y u : ℝ) : ℕ :=
  ⌈Real.log u / Real.log Y⌉₊
lemma QaY {Y : ℝ} (hY : 0 < Y) (r : ℕ) :
    Y ^ r = Real.exp ((r : ℝ) * Real.log Y) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hY]
  congr 1
  ring
theorem QaT {Y u : ℝ} (hY : 1 < Y) (hu : 1 ≤ u) :
    u ≤ Y ^ Qag Y u ∧
      Y ^ Qag Y u ≤ u * Y ∧
      (Qag Y u : ℝ) < Real.log u / Real.log Y + 1 := by
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hquot : 0 ≤ Real.log u / Real.log Y :=
    div_nonneg (Real.log_nonneg hu) hlogY.le
  have hlo : Real.log u / Real.log Y ≤ (Qag Y u : ℝ) :=
    Nat.le_ceil _
  have hhi : (Qag Y u : ℝ) < Real.log u / Real.log Y + 1 :=
    Nat.ceil_lt_add_one hquot
  refine ⟨?_, ?_, hhi⟩
  · calc
      u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
      _ ≤ Real.exp ((Qag Y u : ℝ) * Real.log Y) :=
        Real.exp_le_exp.mpr ((div_le_iff₀ hlogY).mp hlo)
      _ = _ := (QaY hY0 _).symm
  · have hh : (Qag Y u : ℝ) * Real.log Y <
        Real.log u + Real.log Y := by
      have hh := (mul_lt_mul_of_pos_right hhi hlogY)
      rw [add_mul, div_mul_cancel₀ _ hlogY.ne', one_mul] at hh
      exact hh
    calc
      _ = Real.exp ((Qag Y u : ℝ) * Real.log Y) :=
        QaY hY0 _
      _ ≤ Real.exp (Real.log u + Real.log Y) := Real.exp_le_exp.mpr hh.le
      _ = u * Y := by rw [Real.exp_add, Real.exp_log hu0, Real.exp_log hY0]
theorem Qfl (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {Y N : ℕ} (hY : 1 < Y) (hN : 0 < N)
    (hbin : P ⊆ Icc Y (2 * Y)) (a : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1)
    (F : ℕ → ℂ) (hF : OneBounded F) {u : ℝ} (hu : 1 ≤ u)
    {T V : ℝ} (hT : 0 < T) (hV : 0 < V)
    {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤ ‖Qac P
      (fun p => a p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in E, ‖Qai Q F N u t‖ ^ 2) ≤
      (16 * Real.exp 10 *
        (T / (N : ℝ) + (2 : ℝ) ^ (Qag Y u + 1) * Y) *
          ((Qag Y u).factorial : ℝ) ^ 2) /
        V ^ (2 * Qag Y u) := by
  obtain ⟨hlo, hhi, _⟩ := QaT
    (show (1 : ℝ) < Y by exact_mod_cast hY) hu
  exact Qfk P Q hP (by omega) hN hbin a ha F hF hu _
    hlo hhi hT hV hE hlarge
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qe4 (P : Finset ℕ) {Y : ℝ}
    (hbin : ∀ p ∈ P, Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y) :
    P ⊆ Icc ⌈Y⌉₊ (2 * ⌈Y⌉₊) := by
  intro p hp
  refine mem_Icc.mpr ⟨Nat.ceil_le.mpr (hbin p hp).1, ?_⟩
  have hh : (p : ℝ) ≤ 2 * (⌈Y⌉₊ : ℝ) :=
    (hbin p hp).2.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil Y) (by norm_num))
  exact_mod_cast hh
lemma QaZ {Y : ℝ} (hY : 1 < Y) :
    1 < ⌈Y⌉₊ ∧ Y ≤ (⌈Y⌉₊ : ℝ) ∧ (⌈Y⌉₊ : ℝ) ≤ 2 * Y ∧
      Real.log (⌈Y⌉₊ : ℝ) ≤ Real.log Y + Real.log 2 := by
  have hY0 : 0 < Y := by linarith
  have hlo : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  have hhi : (⌈Y⌉₊ : ℝ) ≤ 2 * Y := by
    have hh := Nat.ceil_lt_add_one hY0.le
    linarith
  refine ⟨Nat.lt_ceil.mpr (by simpa using hY), hlo, hhi, ?_⟩
  calc
    _ ≤ Real.log (2 * Y) := Real.log_le_log (hY0.trans_le hlo) hhi
    _ = _ := by rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY0.ne']; ring
theorem Qe5 (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {Y : ℝ} (hY : 1 < Y)
    (hbin : ∀ p ∈ P, Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y)
    {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1)
    (F : ℕ → ℂ) (hF : OneBounded F) {u : ℝ} (hu : 1 ≤ u)
    {T V : ℝ} (hT : 0 < T) (hV : 0 < V)
    {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤ ‖Qac P
      (fun p => a p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in E, ‖Qai Q F N u t‖ ^ 2) ≤
      (16 * Real.exp 10 *
        (T / (N : ℝ) + (2 : ℝ) ^ (Qag ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
          ((Qag ⌈Y⌉₊ u).factorial : ℝ) ^ 2) /
        V ^ (2 * Qag ⌈Y⌉₊ u) := by
  exact Qfl P Q hP
    (QaZ hY).1 hN
    (Qe4 P hbin) a ha F hF hu hT hV hE hlarge
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
theorem QfC {κ β : Type*}
    (K : Finset κ) (Q : κ → ℝ → ℂ) (A lower : κ → ℝ)
    (P : Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {N : ℕ} (hN : 0 < N) (hlower : ∀ k ∈ K, 1 ≤ lower k)
    (B : Finset β) (Pprev : β → Finset ℕ) (Y : β → ℝ)
    (hY : ∀ b ∈ B, 1 < Y b)
    (hPprev : ∀ b ∈ B, ∀ p ∈ Pprev b, p.Prime)
    (hprevbin : ∀ b ∈ B, ∀ p ∈ Pprev b, Y b ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y b)
    (a : β → ℕ → ℂ) (ha : ∀ b ∈ B, ∀ p ∈ Pprev b, ‖a b p‖ ≤ 1)
    (V : β → ℝ) (hV : ∀ b ∈ B, 0 < V b)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hS : MeasurableSet S)
    (hST : S ⊆ Set.Ioc (-T) T) (hQ : ∀ k ∈ K, Continuous (Q k))
    (hsmall : ∀ k ∈ K, ∀ t ∈ S, ‖Q k t‖ ≤ A k)
    (hcover : ∀ t ∈ S, ∃ b ∈ B, V b ≤
      ‖Qac (Pprev b) (fun p => a b p / (p : ℂ))
        (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in S, ‖∑ k ∈ K, Q k t * Qai P F N (lower k) t‖ ^ 2) ≤
      ∑ b ∈ B, (K.card : ℝ) * ∑ k ∈ K, (A k) ^ 2 *
        ((16 * Real.exp 10 *
          (T / (N : ℝ) + (2 : ℝ) ^ (Qag ⌈Y b⌉₊ (lower k) + 1) * ⌈Y b⌉₊) *
            ((Qag ⌈Y b⌉₊ (lower k)).factorial : ℝ) ^ 2) /
          (V b) ^ (2 * Qag ⌈Y b⌉₊ (lower k))) := by
  let R : κ → ℝ → ℂ := fun k => Qai P F N (lower k)
  let G : ℝ → ℂ := fun t => ∑ k ∈ K, Q k t * R k t
  let E : β → Set ℝ := fun b => {t | V b ≤
    ‖Qac (Pprev b) (fun p => a b p / (p : ℂ))
      (fun p => -Real.log (p : ℝ)) t‖}
  have hR (k : κ) (hk : k ∈ K) : Continuous (R k) := by
    have he : R k = Qac
        (Ioc ⌊(N : ℝ) / lower k⌋₊ ⌊(2 * N : ℝ) / lower k⌋₊)
        (fun n => (F n / ((Qae P n + 1 : ℕ) : ℂ)) / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) :=
      funext (QaV P F N (hlower k hk))
    rw [he]
    exact Qal _ _ _
  have hG : Continuous G := continuous_finsetSum K (fun k hk => (hQ k hk).mul (hR k hk))
  have hE (b : β) : MeasurableSet (E b) :=
    (isClosed_le continuous_const
      (Qal _ _ _).norm).measurableSet
  have hiG : IntegrableOn (fun t => ‖G t‖ ^ 2) S :=
    Qay hG hT.le hST
  change (∫ t in S, ‖G t‖ ^ 2) ≤ _
  apply (QeB B E (fun b _ => hE b) hS
    (fun t => ‖G t‖ ^ 2) hiG (fun _ _ => sq_nonneg _) hcover).trans
  apply sum_le_sum
  intro b hb
  change (∫ t in S ∩ E b, ‖∑ k ∈ K, Q k t * R k t‖ ^ 2) ≤ _
  have hsub : S ∩ E b ⊆ Set.Ioc (-T) T := Set.inter_subset_left.trans hST
  apply (Qff K Q R hR A hT.le hsub
    (fun k hk t ht => hsmall k hk t ht.1)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Qe5 (Pprev b) P (hPprev b hb) (hY b hb)
    (hprevbin b hb) hN (a b) (ha b hb) F hF (hlower k hk) hT (hV b hb)
    hsub (fun t ht => ht.2)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
theorem QdC {ι κ β : Type*} [DecidableEq κ]
    (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (K : Finset κ) (bin : ℕ → κ) (hbin : ∀ p ∈ P j, bin p ∈ K)
    (lower : κ → ℝ) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P j, lower (bin p) ≤ p ∧ (p : ℝ) ≤ δ * lower (bin p))
    (hlow : ∀ k ∈ K, 1 ≤ lower k)
    (F : ℕ → ℂ)
    (hF : Multiplicative F)
    (hFb : OneBounded F)
    (B : Finset β) (Pprev : β → Finset ℕ) (Y : β → ℝ)
    (hY : ∀ b ∈ B, 1 < Y b)
    (hprev : ∀ b ∈ B, ∀ p ∈ Pprev b, p.Prime)
    (hprevbin : ∀ b ∈ B, ∀ p ∈ Pprev b, Y b ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y b)
    (V : β → ℝ) (hV : ∀ b ∈ B, 0 < V b)
    {T : ℝ} (hT : 0 < T) {E : Set ℝ} (hE : MeasurableSet E)
    (hET : E ⊆ Set.Ioc (-T) T) (A : κ → ℝ)
    (hsmall : ∀ k ∈ K, ∀ t ∈ E,
      ‖Qac ((P j).filter (fun p => bin p = k))
        (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t‖ ≤ A k)
    (hcover : ∀ t ∈ E, ∃ b ∈ B, V b ≤
      ‖Qac (Pprev b) (fun p => F p / (p : ℂ))
        (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in E, ‖Qaa (Qah J P F) N t‖ ^ 2) ≤
      2816 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P j, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P j, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) +
      2 * ∑ b ∈ B, (K.card : ℝ) * ∑ k ∈ K, (A k) ^ 2 *
        ((16 * Real.exp 10 *
          (T / (N : ℝ) + (2 : ℝ) ^ (Qag ⌈Y b⌉₊ (lower k) + 1) * ⌈Y b⌉₊) *
            ((Qag ⌈Y b⌉₊ (lower k)).factorial : ℝ) ^ 2) /
          (V b) ^ (2 * Qag ⌈Y b⌉₊ (lower k))) := by
  let C := Qah (J.erase j) P F
  let Q : κ → ℝ → ℂ := fun k =>
    Qac ((P j).filter (fun p => bin p = k))
      (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ))
  let G : ℝ → ℂ := fun t => ∑ k ∈ K, Q k t * Qai (P j) C N (lower k) t
  let D := Qaa (Qah J P F) N
  have hG : Continuous G := continuous_finsetSum K (fun k _ =>
    (Qal _ _ _).mul
      (Qa5 (P j) C N (lower k)))
  have hc := QfC K Q A lower (P j) C
    (QaH _ _ _ hFb) hN hlow B Pprev Y hY hprev hprevbin
    (fun _ => F) (fun b hb p hp => hFb p (hprev b hb p hp).pos) V hV hT hE hET
    (fun _ _ => Qal _ _ _) hsmall hcover
  change (∫ t in E, ‖G t‖ ^ 2) ≤ _ at hc
  have herr := Qca J P hP hdis hj
    (fun p => lower (bin p)) hN hδ hδ2 hL F hF hFb hT
  simp_rw [QbG K (P j) bin hbin lower N F
    (Qah (J.erase j) P F)] at herr
  change (∫ t in -T..T, ‖D t - G t‖ ^ 2) ≤ _ at herr
  apply (Qbn D G
    (Qal _ _ _) hG hT.le hET).trans
  have hh := add_le_add (mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2))
  convert! hh using 1; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
theorem QdB {ι κ : Type*} [DecidableEq κ]
    (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (K : Finset κ) (bin : ℕ → κ) (hbin : ∀ p ∈ P j, bin p ∈ K)
    (lower : κ → ℝ) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P j, lower (bin p) ≤ p ∧ (p : ℝ) ≤ δ * lower (bin p))
    (hlow : ∀ k ∈ K, 1 ≤ lower k) (hupper : ∀ k ∈ K, 2 ≤ (N : ℝ) / lower k)
    (F : ℕ → ℂ)
    (hF : Multiplicative F)
    (hFb : OneBounded F) {T : ℝ} (hT : 0 < T)
    (E : Set ℝ) (hE : E ⊆ Set.Ioc (-T) T) (A : κ → ℝ)
    (hsmall : ∀ k ∈ K, ∀ t ∈ E,
      ‖Qac ((P j).filter (fun p => bin p = k))
        (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t‖ ≤ A k) :
    (∫ t in E, ‖Qaa (Qah J P F) N t‖ ^ 2) ≤
      2816 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P j, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P j, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) +
      64 * Real.exp 1 * (K.card : ℝ) *
        ∑ k ∈ K, (A k) ^ 2 * (T * lower k / (N : ℝ) + 1) := by
  let B := Qah (J.erase j) P F
  let Q : κ → ℝ → ℂ := fun k =>
    Qac ((P j).filter (fun p => bin p = k))
      (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ))
  let R : κ → ℝ → ℂ := fun k => Qai (P j) B N (lower k)
  let D := Qaa (Qah J P F) N
  let G : ℝ → ℂ := fun t => ∑ k ∈ K, Q k t * R k t
  have hB : OneBounded B := QaH _ _ _ hFb
  have hR (k : κ) (_hk : k ∈ K) : Continuous (R k) :=
    Qa5 (P j) B N (lower k)
  have hD : Continuous D := Qal _ _ _
  have hG : Continuous G := continuous_finsetSum K (fun k hk =>
    (Qal _ _ _).mul (hR k hk))
  have hg := Qfe K Q R hR A hT.le hE hsmall
  have hg' : (∫ t in E, ‖G t‖ ^ 2) ≤
      32 * Real.exp 1 * (K.card : ℝ) *
        ∑ k ∈ K, (A k) ^ 2 * (T * lower k / (N : ℝ) + 1) := by
    change (∫ t in E, ‖∑ k ∈ K, Q k t * R k t‖ ^ 2) ≤ _
    apply hg.trans
    calc
      _ ≤ (K.card : ℝ) * ∑ k ∈ K, (A k) ^ 2 *
          (32 * Real.exp 1 * (T * lower k / (N : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left
          (Qc3 (P j) B hB N (hlow k hk) (hupper k hk) hT)
          (sq_nonneg _)
      _ = _ := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro k _
        ring
  have herr := Qca J P hP hdis hj
    (fun p => lower (bin p)) hN hδ hδ2 hL F hF hFb hT
  simp_rw [QbG K (P j) bin hbin lower N F
    (Qah (J.erase j) P F)] at herr
  change (∫ t in -T..T, ‖D t - G t‖ ^ 2) ≤ _ at herr
  apply (Qbn D G hD hG hT.le hE).trans
  calc
    _ ≤ 2 * (1408 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P j, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P j, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1))) +
        2 * (32 * Real.exp 1 * (K.card : ℝ) *
          ∑ k ∈ K, (A k) ^ 2 * (T * lower k / (N : ℝ) + 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left herr (by norm_num))
        (mul_le_mul_of_nonneg_left hg' (by norm_num))
    _ = _ := by ring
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
lemma Qbt (P Q : ℝ) (hP : 0 < P) : mrtBandLower P Q 1 = P := by
  simp [mrtBandLower, Real.exp_log hP]
lemma Qbu (Q : ℝ) (hQ : 0 < Q) : mrtBandUpper Q 1 = Q := by
  simp [mrtBandUpper, Real.exp_log hQ]
lemma Qbb (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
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
lemma Qbc (Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hlogQ : 1 ≤ Real.log Q) : (j : ℝ) ≤ Real.log (mrtBandUpper Q j) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  simp only [mrtBandUpper, Real.log_exp]
  calc
    (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := by
      simpa using pow_le_pow_right₀ hj1 (show 1 ≤ 4 * j + 2 by omega)
    _ ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j := by
      have hh := one_le_pow₀ (n := j) hlogQ
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ j) (4 * j + 2)]
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def Qab (η : ℝ) (j : ℕ) : ℝ :=
  1 / 4 - η * (1 + 1 / (2 * ((j : ℝ) + 1)))
lemma Qa6 (η : ℝ) :
    Qab η 0 = 1 / 4 - 3 * η / 2 := by
  unfold Qab
  norm_num
  ring
lemma Qbv {η : ℝ} (hη : 0 ≤ η) (j : ℕ) :
    1 / 4 - 3 * η / 2 ≤ Qab η j ∧
      Qab η j ≤ 1 / 4 - η := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hi : (1 : ℝ) / (2 * ((j : ℝ) + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hi0 : (0 : ℝ) ≤ 1 / (2 * ((j : ℝ) + 1)) := by positivity
  unfold Qab
  constructor
  · have hh := mul_le_mul_of_nonneg_left hi hη
    nlinarith
  · have hh := mul_nonneg hη hi0
    nlinarith
lemma Qbw {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 6)
    (j : ℕ) : 0 ≤ Qab η j := by
  have hh := (Qbv hη j).1
  linarith
lemma Qcm (η : ℝ) (j : ℕ) :
    Qab η (j + 1) - Qab η j =
      η / (2 * ((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
  unfold Qab
  push_cast
  field_simp [h1, h2]
  ring
lemma Qcn {η : ℝ} (hη : 0 ≤ η) (j : ℕ) :
    η / (2 * ((j : ℝ) + 2) ^ 2) ≤
      Qab η (j + 1) - Qab η j := by
  rw [Qcm]
  apply div_le_div_of_nonneg_left hη (by positivity)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith
lemma Qdt {η x : ℝ} (hη : 0 ≤ η) (hx : 0 ≤ x) (j : ℕ) :
    2 * x * (Qab η j - Qab η (j + 1) +
      η / (4 * ((j : ℝ) + 2) ^ 2)) ≤ -η * x / (2 * ((j : ℝ) + 2) ^ 2) := by
  have hh := mul_le_mul_of_nonneg_left (Qcn hη j)
    (show 0 ≤ 2 * x by positivity)
  have he : 2 * (η / (4 * ((j : ℝ) + 2) ^ 2)) =
      η / (2 * ((j : ℝ) + 2) ^ 2) := by
    field_simp
    ring
  rw [show -η * x / (2 * ((j : ℝ) + 2) ^ 2) =
      -x * (η / (2 * ((j : ℝ) + 2) ^ 2)) by ring]
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qdh (r : ℕ) :
    (r.factorial : ℝ) ^ 2 ≤
      Real.exp (2 * (r : ℝ) * Real.log (max 1 (r : ℝ))) := by
  by_cases hr : r = 0
  · subst r
    norm_num
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hf : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    calc
      _ ≤ ((r : ℝ) ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) hf 2
      _ = _ := by
        rw [max_eq_right hrR, QaY (by positivity : (0 : ℝ) < r),
          ← Real.exp_nat_mul]
        congr 1
        ring
lemma QcD {Y u : ℝ}
    (hY : 1 ≤ Real.log Y) (hu : 1 ≤ Real.log u) (hY0 : 0 < Y) (hu0 : 0 < u) :
    (Qag Y u : ℝ) *
        Real.log (max 1 (Qag Y u : ℝ)) ≤
      (Real.log u / Real.log Y + 1) * (Real.log (Real.log u) + 1) := by
  have hY1 : 1 < Y := (Real.log_pos_iff hY0.le).mp (by linarith)
  have hu1 : 1 ≤ u := (Real.log_nonneg_iff hu0).mp (by linarith)
  let r : ℕ := Qag Y u
  have hr := (QaT hY1 hu1).2.2.le
  change (r : ℝ) ≤ Real.log u / Real.log Y + 1 at hr
  have hx0 : 0 < Real.log u := by linarith
  have hquot : Real.log u / Real.log Y ≤ Real.log u :=
    div_le_self hx0.le hY
  have hmax : max 1 (r : ℝ) ≤ 2 * Real.log u := by
    apply max_le
    · linarith
    · linarith
  have hlog : Real.log (max 1 (r : ℝ)) ≤ Real.log (Real.log u) + 1 := by
    calc
      _ ≤ Real.log (2 * Real.log u) := Real.log_le_log (by positivity) hmax
      _ = Real.log 2 + Real.log (Real.log u) := Real.log_mul (by norm_num) hx0.ne'
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul hr hlog (Real.log_nonneg (le_max_left _ _))
    (by positivity)
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def Qat (r : ℕ) (y a : ℝ) : ℝ :=
  ((r : ℝ) + 1) * Real.log 2 + y +
    2 * (r : ℝ) * Real.log (max 1 (r : ℝ)) + 2 * a * y
lemma Qex {η x y : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 6) (hx : 0 ≤ x) (j r : ℕ)
    (hr : (r : ℝ) * y ≤ x + y)
    (hcost : Qat r y (Qab η j) ≤
      η * x / (2 * ((j : ℝ) + 2) ^ 2)) :
    -2 * Qab η (j + 1) * x +
      (((r : ℝ) + 1) * Real.log 2 + y) +
      2 * (r : ℝ) * Real.log (max 1 (r : ℝ)) +
      2 * (r : ℝ) * Qab η j * y ≤
      -η * x / (2 * ((j : ℝ) + 2) ^ 2) := by
  have ha := Qbw hη hη' j
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * Qab η j
    by positivity)
  have hg := Qdt hη hx j
  have he : 2 * x * (η / (4 * ((j : ℝ) + 2) ^ 2)) =
      η * x / (2 * ((j : ℝ) + 2) ^ 2) := by field_simp; ring
  unfold Qat at hcost
  nlinarith
theorem Qew {η x y τ : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 6) (hx : 0 ≤ x) (hy : 0 ≤ y) (hτ : 0 ≤ τ)
    (j r : ℕ) (hr : (r : ℝ) * y ≤ x + y)
    (hcost : Qat r y (Qab η j) ≤
      η * x / (2 * ((j : ℝ) + 2) ^ 2)) :
    Real.exp (-2 * Qab η (j + 1) * x) *
        (τ + (2 : ℝ) ^ (r + 1) * Real.exp y) * (r.factorial : ℝ) ^ 2 /
        Real.exp (-Qab η j * y) ^ (2 * r) ≤
      (τ + 1) * Real.exp (-η * x / (2 * ((j : ℝ) + 2) ^ 2)) := by
  let g := ((r : ℝ) + 1) * Real.log 2 + y
  let f := 2 * (r : ℝ) * Real.log (max 1 (r : ℝ))
  let d := -(2 * (r : ℝ) * Qab η j * y)
  have hpow : (2 : ℝ) ^ (r + 1) * Real.exp y = Real.exp g := by
    rw [QaY (by norm_num), ← Real.exp_add]
    congr 1
    simp only [Nat.cast_add, Nat.cast_one]
    rfl
  have hden : Real.exp (-Qab η j * y) ^ (2 * r) =
      Real.exp d := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [d]
    push_cast
    ring
  have hg0 : 0 ≤ g := by
    dsimp [g]
    positivity
  have hg1 : 1 ≤ Real.exp g := Real.one_le_exp_iff.mpr hg0
  have hsum : τ + Real.exp g ≤ (τ + 1) * Real.exp g := by nlinarith
  rw [hpow, hden]
  calc
    _ ≤ Real.exp (-2 * Qab η (j + 1) * x) *
        ((τ + 1) * Real.exp g) * Real.exp f / Real.exp d := by
      apply div_le_div_of_nonneg_right _ (Real.exp_pos d).le
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      · exact Qdh r
      · positivity
      · positivity
    _ = (τ + 1) * Real.exp
        (-2 * Qab η (j + 1) * x + g + f - d) := by
      have he : Real.exp (-2 * Qab η (j + 1) * x + g + f - d) =
          Real.exp (-2 * Qab η (j + 1) * x) *
            Real.exp g * Real.exp f / Real.exp d := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_add]
      rw [he]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ τ + 1)
      apply Real.exp_le_exp.mpr
      dsimp [g, f, d]
      convert! Qex hη hη' hx j r hr hcost using 1
      ring
lemma QcA {Y u a : ℝ}
    (hY : 1 ≤ Real.log Y) (hu : 1 ≤ Real.log u) (hY0 : 0 < Y) (hu0 : 0 < u) :
    Qat (Qag Y u) (Real.log Y) a ≤
      (Real.log u / Real.log Y + 2) * Real.log 2 + Real.log Y +
        2 * (Real.log u / Real.log Y + 1) * (Real.log (Real.log u) + 1) +
        2 * a * Real.log Y := by
  have hY1 : 1 < Y := (Real.log_pos_iff hY0.le).mp (by linarith)
  have hu1 : 1 ≤ u := (Real.log_nonneg_iff hu0).mp (by linarith)
  have hr := (QaT hY1 hu1).2.2.le
  have hc := QcD hY hu hY0 hu0
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hh := mul_le_mul_of_nonneg_right (add_le_add_right hr 1) hlog2
  unfold Qat
  nlinarith
theorem Qev {η Y u τ : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 6) (hY : 1 < Y) (hu : 1 ≤ u) (hτ : 0 ≤ τ) (j : ℕ)
    (hcost : Qat (Qag Y u) (Real.log Y)
        (Qab η j) ≤
      η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) :
    Real.exp (-2 * Qab η (j + 1) * Real.log u) *
        (τ + (2 : ℝ) ^ (Qag Y u + 1) * Y) *
        ((Qag Y u).factorial : ℝ) ^ 2 /
        Real.exp (-Qab η j * Real.log Y) ^
          (2 * Qag Y u) ≤
      (τ + 1) * Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hy := Real.log_pos hY
  have hr := mul_le_mul_of_nonneg_right
    (QaT hY hu).2.2.le hy.le
  rw [add_mul, div_mul_cancel₀ _ hy.ne', one_mul] at hr
  simpa only [Real.exp_log (by linarith : 0 < Y)] using
    Qew hη hη' (Real.log_nonneg hu) hy.le hτ j
      (Qag Y u) hr hcost
end TPC
end OAI
namespace OAI
namespace TPC
lemma QcB {Y u a : ℝ}
    (hY0 : 0 < Y) (hu0 : 0 < u) (hY : 1 ≤ Real.log Y)
    (hYu : Real.log Y ≤ Real.log u) (ha : a ≤ 1 / 4) :
    Qat (Qag Y u) (Real.log Y) a ≤
      8 * (Real.log u / Real.log Y) * (Real.log (Real.log u) + 1) +
        2 * Real.log Y := by
  have hu : 1 ≤ Real.log u := hY.trans hYu
  have hx0 : 0 ≤ Real.log u := by linarith
  have hy0 : 0 < Real.log Y := by linarith
  have hq : 1 ≤ Real.log u / Real.log Y := (le_div_iff₀ hy0).mpr (by simpa using hYu)
  have hl : 1 ≤ Real.log (Real.log u) + 1 := by
    linarith [Real.log_nonneg hu]
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hm := mul_le_mul_of_nonneg_left hlog1
    (show 0 ≤ Real.log u / Real.log Y + 2 by positivity)
  have hql := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ Real.log u / Real.log Y by positivity)
  have hq1 := mul_le_mul_of_nonneg_right hq
    (show 0 ≤ Real.log (Real.log u) + 1 by positivity)
  have hay := mul_le_mul_of_nonneg_right ha hy0.le
  have hc := QcA hY hu hY0 hu0 (a := a)
  nlinarith
lemma Qeu {η x y d : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hd : 0 < d)
    (hsep : 32 * d * (Real.log x + 1) ≤ η * y)
    (hsize : 8 * d * y ≤ η * x) :
    8 * (x / y) * (Real.log x + 1) + 2 * y ≤ η * x / (2 * d) := by
  have hh := mul_le_mul_of_nonneg_left hsep (div_nonneg hx hy.le)
  have he : x / y * (η * y) = η * x := by field_simp
  rw [he] at hh
  apply (le_div_iff₀ (by positivity : 0 < 2 * d)).mpr
  nlinarith
theorem QcC {η Y u : ℝ}
    (hη : 0 ≤ η) (j : ℕ) (hY0 : 0 < Y) (hu0 : 0 < u)
    (hY : 1 ≤ Real.log Y) (hYu : Real.log Y ≤ Real.log u)
    (hsep : 32 * ((j : ℝ) + 2) ^ 2 * (Real.log (Real.log u) + 1) ≤
      η * Real.log Y)
    (hsize : 8 * ((j : ℝ) + 2) ^ 2 * Real.log Y ≤ η * Real.log u) :
    Qat (Qag Y u) (Real.log Y)
        (Qab η j) ≤
      η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2) := by
  apply (QcB hY0 hu0 hY hYu
    (show Qab η j ≤ 1 / 4 by
      have hh := (Qbv hη j).2
      linarith)).trans
  exact Qeu (by linarith : 0 ≤ Real.log u)
    (by linarith : 0 < Real.log Y) (by positivity) hsep hsize
end TPC
end OAI
namespace OAI
namespace TPC
theorem Qet {η Y u τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ) (hY : 1 < Y)
    (hu : 1 ≤ u) (hτ : 0 ≤ τ)
    (hcost : Qat (Qag ⌈Y⌉₊ u)
        (Real.log (⌈Y⌉₊ : ℝ)) (Qab η j) ≤
      η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) :
    Real.exp (-2 * Qab η (j + 1) * Real.log u) *
        (τ + (2 : ℝ) ^ (Qag ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
        ((Qag ⌈Y⌉₊ u).factorial : ℝ) ^ 2 /
        Real.exp (-Qab η j * Real.log Y) ^
          (2 * Qag ⌈Y⌉₊ u) ≤
      (τ + 1) * Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hc := QaZ hY
  have hlog : Real.log Y ≤ Real.log (⌈Y⌉₊ : ℝ) :=
    Real.log_le_log (by linarith) hc.2.1
  have ha := Qbw hη hη' j
  have hden : Real.exp (-Qab η j * Real.log (⌈Y⌉₊ : ℝ)) ≤
      Real.exp (-Qab η j * Real.log Y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlog (by linarith))
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le hden
    (2 * Qag ⌈Y⌉₊ u)
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hp).trans
  exact Qev hη hη'
    (by exact_mod_cast hc.1) hu hτ j hcost
theorem Qes {η Y u τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ) (hY : 1 < Y)
    (hlogY : 1 ≤ Real.log Y)
    (hYu : Real.log (⌈Y⌉₊ : ℝ) ≤ Real.log u) (hu0 : 0 < u) (hτ : 0 ≤ τ)
    (hsep : 32 * ((j : ℝ) + 2) ^ 2 * (Real.log (Real.log u) + 1) ≤
      η * Real.log Y)
    (hsize : 8 * ((j : ℝ) + 2) ^ 2 * (Real.log Y + Real.log 2) ≤
      η * Real.log u) :
    Real.exp (-2 * Qab η (j + 1) * Real.log u) *
        (τ + (2 : ℝ) ^ (Qag ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
        ((Qag ⌈Y⌉₊ u).factorial : ℝ) ^ 2 /
        Real.exp (-Qab η j * Real.log Y) ^
          (2 * Qag ⌈Y⌉₊ u) ≤
      (τ + 1) * Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hc := QaZ hY
  have hlog : Real.log Y ≤ Real.log (⌈Y⌉₊ : ℝ) :=
    Real.log_le_log (by linarith) hc.2.1
  apply Qet hη hη' j hY
    ((Real.log_nonneg_iff hu0).mp (by linarith)) hτ
  apply QcC hη j
    (by exact_mod_cast (show 0 < ⌈Y⌉₊ by omega)) hu0 (hlogY.trans hlog) hYu
  · exact hsep.trans (mul_le_mul_of_nonneg_left hlog hη)
  · exact (mul_le_mul_of_nonneg_left hc.2.2.2 (by positivity)).trans hsize
end TPC
end OAI
namespace OAI
namespace TPC
lemma QbT (Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hQ : 1 ≤ Real.log Q) :
    Real.log (Real.log (mrtBandUpper Q j)) + 1 ≤
      8 * (j : ℝ) ^ 2 * (Real.log (Real.log Q) + 1) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hq0 : 0 < Real.log Q := by linarith
  have hl0 : 0 ≤ Real.log (Real.log Q) := Real.log_nonneg hQ
  have hlj : Real.log (j : ℝ) ≤ j :=
    (Real.log_le_sub_one_of_pos hj0).trans (by linarith)
  have hj2 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_left hlj
    (show 0 ≤ 4 * (j : ℝ) + 2 by positivity)
  have hq := mul_le_mul_of_nonneg_right hj2 hl0
  simp only [mrtBandUpper, Real.log_exp]
  rw [Real.log_mul (pow_ne_zero _ hj0.ne') (pow_ne_zero _ hq0.ne'),
    Real.log_pow, Real.log_pow]
  push_cast
  nlinarith
lemma QaW (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) :
    (j : ℝ) ^ 4 * Real.log P ≤ Real.log (mrtBandLower P Q j) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : (j : ℝ) ^ 4 ≤ (j : ℝ) ^ (4 * j) :=
    pow_le_pow_right₀ hj1 (by omega)
  have hq : 1 ≤ Real.log Q ^ (j - 1) := one_le_pow₀ hQ
  simp only [mrtBandLower, Real.log_exp]
  apply mul_le_mul_of_nonneg_right _ hP
  exact hp.trans (le_mul_of_one_le_right (by positivity) hq)
lemma QcF (P Q : ℝ) (j : ℕ)
    (hP : 0 ≤ Real.log P) (hQ : 0 ≤ Real.log Q) :
    ((j : ℝ) + 1) ^ 2 * Real.log (mrtBandUpper Q j) * Real.log P ≤
      Real.log (mrtBandLower P Q (j + 1)) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hp : (j : ℝ) ^ (4 * j + 2) ≤ ((j : ℝ) + 1) ^ (4 * j + 2) :=
    pow_le_pow_left₀ hj0 (by linarith) _
  have he : ((j : ℝ) + 1) ^ 2 * (j : ℝ) ^ (4 * j + 2) ≤
      ((j : ℝ) + 1) ^ (4 * (j + 1)) := by
    calc
      _ ≤ ((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ (4 * j + 2) :=
        mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (pow_nonneg hQ j)) hP
  simpa only [mrtBandUpper, mrtBandLower, Real.log_exp,
    Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_assoc] using hh
theorem QcG {η P Q : ℝ} (hη : 0 ≤ η)
    (j : ℕ) (hj : 1 ≤ j) (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 4096 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P) :
    32 * ((j : ℝ) + 1) ^ 2 *
        (Real.log (Real.log (mrtBandUpper Q (j + 1))) + 1) ≤
      η * Real.log (mrtBandLower P Q j) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hl : 0 ≤ Real.log (Real.log Q) + 1 := by
    linarith [Real.log_nonneg hQ]
  have hu := QbT Q (j + 1) (by omega) hQ
  simp only [Nat.cast_add, Nat.cast_one] at hu
  have hp : ((j : ℝ) + 1) ^ 4 ≤ 16 * (j : ℝ) ^ 4 := by
    calc
      _ ≤ (2 * (j : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  calc
    _ ≤ 32 * ((j : ℝ) + 1) ^ 2 *
        (8 * ((j : ℝ) + 1) ^ 2 * (Real.log (Real.log Q) + 1)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 256 * ((j : ℝ) + 1) ^ 4 * (Real.log (Real.log Q) + 1) := by ring
    _ ≤ 4096 * (j : ℝ) ^ 4 * (Real.log (Real.log Q) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right hp hl]
    _ = (j : ℝ) ^ 4 * (4096 * (Real.log (Real.log Q) + 1)) := by ring
    _ ≤ (j : ℝ) ^ 4 * (η * Real.log P) :=
      mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = η * ((j : ℝ) ^ 4 * Real.log P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (QaW P Q j hj hP hQ) hη
theorem QcI {η P Q : ℝ} (hη : 0 ≤ η)
    (j : ℕ) (hj : 1 ≤ j) (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 16 ≤ η * Real.log P) :
    8 * ((j : ℝ) + 1) ^ 2 * (Real.log (mrtBandUpper Q j) + Real.log 2) ≤
      η * Real.log (mrtBandLower P Q (j + 1)) := by
  have hy : 1 ≤ Real.log (mrtBandUpper Q j) := by
    have hh := Qbc Q j hj hQ
    exact (show (1 : ℝ) ≤ j by exact_mod_cast hj).trans hh
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp := mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ ((j : ℝ) + 1) ^ 2 * Real.log (mrtBandUpper Q j) by positivity)
  calc
    _ ≤ 16 * ((j : ℝ) + 1) ^ 2 * Real.log (mrtBandUpper Q j) := by
      nlinarith [mul_le_mul_of_nonneg_left (show Real.log 2 ≤
        Real.log (mrtBandUpper Q j) by linarith)
        (show 0 ≤ 8 * ((j : ℝ) + 1) ^ 2 by positivity)]
    _ ≤ η * (((j : ℝ) + 1) ^ 2 * Real.log (mrtBandUpper Q j) * Real.log P) := by
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (QcF P Q j hP (by linarith)) hη
end TPC
end OAI
namespace OAI
namespace TPC
theorem Qcv {η P Q Y u τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hYlo : Real.exp (-1) * mrtBandLower P Q (j + 1) ≤ Y)
    (hYhi : Y ≤ mrtBandUpper Q (j + 1))
    (hulo : Real.exp (-1) * mrtBandLower P Q (j + 2) ≤ u)
    (huhi : u ≤ mrtBandUpper Q (j + 2)) (hτ : 0 ≤ τ) :
    Real.exp (-2 * Qab η (j + 1) * Real.log u) *
        (τ + (2 : ℝ) ^ (Qag ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
        ((Qag ⌈Y⌉₊ u).factorial : ℝ) ^ 2 /
        Real.exp (-Qab η j * Real.log Y) ^
          (2 * Qag ⌈Y⌉₊ u) ≤
      (τ + 1) * Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hP0 : 0 ≤ Real.log P := by linarith
  have hbase (k : ℕ) (hk : 1 ≤ k) :
      2 ≤ Real.log (mrtBandLower P Q k) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hh := QaW P Q k hk hP0 hQ
    have hp : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
    have hp2 : (2 : ℝ) ≤ (k : ℝ) ^ 4 * Real.log P := by
      have hmul := mul_le_mul hp hP (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
      norm_num at hmul
      exact hmul
    exact hp2.trans hh
  have hY0 : 0 < Y := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le hYlo
  have hu0 : 0 < u := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le hulo
  have hlogYlo : Real.log (mrtBandLower P Q (j + 1)) - 1 ≤ Real.log Y := by
    have hh := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hYlo
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp] at hh
    change -1 + Real.log (mrtBandLower P Q (j + 1)) ≤ Real.log Y at hh
    linarith
  have hlogulo : Real.log (mrtBandLower P Q (j + 2)) - 1 ≤ Real.log u := by
    have hh := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hulo
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp] at hh
    change -1 + Real.log (mrtBandLower P Q (j + 2)) ≤ Real.log u at hh
    linarith
  have hybase := hbase (j + 1) (by omega)
  have hubase := hbase (j + 2) (by omega)
  have hlogY : 1 ≤ Real.log Y := by linarith
  have hlogu : 1 ≤ Real.log u := by linarith
  have hYhalf : Real.log (mrtBandLower P Q (j + 1)) / 2 ≤ Real.log Y := by linarith
  have huhalf : Real.log (mrtBandLower P Q (j + 2)) / 2 ≤ Real.log u := by linarith
  have hY1 : 1 < Y := (Real.log_pos_iff hY0.le).mp (by linarith)
  have hlogYhi : Real.log Y ≤ Real.log (mrtBandUpper Q (j + 1)) :=
    Real.log_le_log hY0 hYhi
  have hloguhi : Real.log u ≤ Real.log (mrtBandUpper Q (j + 2)) :=
    Real.log_le_log hu0 huhi
  have hhalfBudget : 4096 * (Real.log (Real.log Q) + 1) ≤ (η / 2) * Real.log P := by
    linarith
  have hsep0 := QcG (show 0 ≤ η / 2 by positivity)
    (j + 1) (by omega) hP0 hQ hhalfBudget
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_assoc, show 1 + 1 = 2 by decide] at hsep0
  have hsep : 32 * ((j : ℝ) + 2) ^ 2 * (Real.log (Real.log u) + 1) ≤
      η * Real.log Y := by
    calc
      _ ≤ 32 * ((j : ℝ) + 2) ^ 2 *
          (Real.log (Real.log (mrtBandUpper Q (j + 2))) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (Real.log_le_log (by linarith) hloguhi) le_rfl
      _ ≤ (η / 2) * Real.log (mrtBandLower P Q (j + 1)) := by
        convert! hsep0 using 1
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hYhalf hη]
  have h16 : 16 ≤ (η / 2) * Real.log P := by
    have hl := Real.log_nonneg hQ
    linarith
  have hsize0 := QcI (show 0 ≤ η / 2 by positivity)
    (j + 1) (by omega) hP0 hQ h16
  simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 by decide,
    Nat.cast_add, Nat.cast_one] at hsize0
  have hsize : 8 * ((j : ℝ) + 2) ^ 2 * (Real.log Y + Real.log 2) ≤
      η * Real.log u := by
    calc
      _ ≤ 8 * ((j : ℝ) + 2) ^ 2 *
          (Real.log (mrtBandUpper Q (j + 1)) + Real.log 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hlogYhi le_rfl) (by positivity)
      _ ≤ (η / 2) * Real.log (mrtBandLower P Q (j + 2)) := by
        convert! hsize0 using 1
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left huhalf hη]
  have hc := QaZ hY1
  have hYu : Real.log (⌈Y⌉₊ : ℝ) ≤ Real.log u := by
    have hmult : 1 ≤ 8 * ((j : ℝ) + 2) ^ 2 := by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith [sq_nonneg (j : ℝ)]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hh := le_mul_of_one_le_left
      (show 0 ≤ Real.log Y + Real.log 2 by linarith) hmult
    have he : η * Real.log u ≤ Real.log u :=
      mul_le_of_le_one_left (by linarith) (by linarith)
    exact hc.2.2.2.trans (hh.trans (hsize.trans he))
  exact Qes hη hη' j hY1 hlogY hYu hu0 hτ hsep hsize
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qdd {β H : ℝ} (hβ : 0 < β) (hH : 0 < H) (m n : ℕ) :
    (∑ k ∈ Icc m n, Real.exp (-β * (k : ℝ) / H)) ≤
      Real.exp (-β * (m : ℝ) / H) / (1 - Real.exp (-β / H)) := by
  let q := Real.exp (-β / H)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (by linarith : -β < 0) hH
  have he (k : ℕ) : Real.exp (-β * (k : ℝ) / H) = q ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hs : Icc m n = Ico m (n + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  simp_rw [he]
  rw [hs]
  exact geom_sum_Ico_le_of_lt_one hq0 hq1
lemma QdD {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    1 / (1 - Real.exp (-x)) ≤ 2 / x := by
  have hex : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hex
  have hgap : x / 2 ≤ 1 - Real.exp (-x) := by
    calc
      _ ≤ x / (1 + x) := div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)
      _ = 1 - 1 / (1 + x) := by
        field_simp [show (1 : ℝ) + x ≠ 0 by positivity]
        ring
      _ ≤ _ := sub_le_sub_left hinv 1
  calc
    _ ≤ 1 / (x / 2) := one_div_le_one_div_of_le (by positivity) hgap
    _ = _ := by ring
theorem QbH {β H P : ℝ}
    (hβ : 0 < β) (hH : 0 < H) (hβH : β ≤ H) (hP : 1 ≤ P) (n : ℕ) :
    (∑ k ∈ Icc ⌊H * Real.log P⌋₊ n, Real.exp (-β * (k : ℝ) / H)) ≤
      (2 * Real.exp 1 * H / β) * P ^ (-β) := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  let m : ℕ := ⌊H * Real.log P⌋₊
  have hfloor : H * Real.log P < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hbase : -β * (m : ℝ) / H ≤ -β * Real.log P + β / H := by
    apply (div_le_iff₀ hH).mpr
    have hh := mul_le_mul_of_nonneg_left hfloor.le hβ.le
    field_simp [hH.ne']
    nlinarith
  have hpower : Real.exp (-β * (m : ℝ) / H) ≤ Real.exp 1 * P ^ (-β) := by
    calc
      _ ≤ Real.exp (-β * Real.log P + β / H) := Real.exp_le_exp.mpr hbase
      _ = Real.exp (β / H) * P ^ (-β) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hP0]
        rw [show -β * Real.log P = Real.log P * (-β) by ring, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((div_le_one hH).mpr hβH)) (Real.rpow_nonneg hP0.le _)
  have hgap : 0 < 1 - Real.exp (-β / H) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith : -β < 0) hH))
  have hden : 1 / (1 - Real.exp (-β / H)) ≤ 2 / (β / H) := by
    simpa only [neg_div] using QdD (div_pos hβ hH)
      ((div_le_one hH).mpr hβH)
  calc
    _ ≤ Real.exp (-β * (m : ℝ) / H) / (1 - Real.exp (-β / H)) :=
      Qdd hβ hH m n
    _ ≤ (Real.exp 1 * P ^ (-β)) * (2 / (β / H)) := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul hpower hden (le_of_lt (one_div_pos.mpr hgap)) (by positivity)
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtPrimeLogBin (H : ℝ) (p : ℕ) : ℕ :=
  ⌊H * Real.log (p : ℝ)⌋₊
noncomputable def Qaf (H : ℝ) (k : ℕ) : ℝ :=
  Real.exp ((k : ℝ) / H)
lemma QbZ {H : ℝ} (hH : 0 < H) (k : ℕ) :
    1 ≤ Qaf H k :=
  Real.one_le_exp (div_nonneg (Nat.cast_nonneg k) hH.le)
lemma QeH {H : ℝ} (hH : 0 < H) {p : ℕ} (hp : 1 ≤ p) :
    Qaf H (mrtPrimeLogBin H p) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (1 / H) * Qaf H (mrtPrimeLogBin H p) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp1
  have hlo : (mrtPrimeLogBin H p : ℝ) ≤ H * Real.log p :=
    Nat.floor_le (mul_nonneg hH.le (Real.log_nonneg hp1))
  have hhi : H * Real.log p < (mrtPrimeLogBin H p : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · calc
      _ ≤ Real.exp (Real.log p) := Real.exp_le_exp.mpr
        ((div_le_iff₀ hH).mpr (by nlinarith))
      _ = _ := Real.exp_log hp0
  · calc
      (p : ℝ) = Real.exp (Real.log p) := (Real.exp_log hp0).symm
      _ ≤ Real.exp (1 / H + (mrtPrimeLogBin H p : ℝ) / H) := by
        apply Real.exp_le_exp.mpr
        rw [← add_div]
        apply (le_div_iff₀ hH).mpr
        nlinarith
      _ = _ := by rw [Real.exp_add]; rfl
lemma QeI {H P Q : ℝ} (hH : 0 ≤ H)
    (hP : 0 < P) {p : ℕ} (hp : P ≤ p) (hq : (p : ℝ) ≤ Q) :
    mrtPrimeLogBin H p ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊ := by
  have hp0 : (0 : ℝ) < p := hP.trans_le hp
  apply mem_Icc.mpr
  constructor
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hP hp) hH)
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hq) hH)
lemma Qbl {H : ℝ} (hH : 2 ≤ H) :
    1 ≤ Real.exp (1 / H) ∧ Real.exp (1 / H) ≤ 2 ∧
      Real.exp (1 / H) - 1 ≤ 2 / H := by
  have hH0 : 0 < H := by linarith
  have hi0 : (0 : ℝ) ≤ 1 / H := by positivity
  have hi : (1 : ℝ) / H ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hH
  have he := Real.exp_bound' hi0 (show (1 : ℝ) / H ≤ 1 by linarith) (n := 1) (by norm_num)
  norm_num at he
  have he' : Real.exp (1 / H) ≤ 1 + (1 / H) * 2 := by simpa only [one_div] using he
  refine ⟨Real.one_le_exp hi0, ?_, ?_⟩
  · nlinarith [he']
  · simpa only [div_eq_mul_inv, one_mul] using
      (show Real.exp (1 / H) - 1 ≤ 2 * (1 / H) by linarith [he'])
lemma Qbk {H Q : ℝ} (hH : 0 < H) (hQ : 1 ≤ Q)
    {k : ℕ} (hk : k ≤ ⌊H * Real.log Q⌋₊) : Qaf H k ≤ Q := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hf : (⌊H * Real.log Q⌋₊ : ℝ) ≤ H * Real.log Q :=
    Nat.floor_le (mul_nonneg hH.le (Real.log_nonneg hQ))
  have hkR : (k : ℝ) ≤ ⌊H * Real.log Q⌋₊ := by exact_mod_cast hk
  calc
    _ ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr
      ((div_le_iff₀ hH).mpr (by nlinarith))
    _ = _ := Real.exp_log hQ0
theorem QdV {β H P Q N T : ℝ}
    (hβ : 0 < β) (hH : 0 < H) (hβH : β ≤ H)
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hN : 0 < N) (hT : 0 ≤ T) :
    (∑ k ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊,
      Real.exp (-β * (k : ℝ) / H) * (T * Qaf H k / N + 1)) ≤
      ((2 * Real.exp 1 * H / β) * P ^ (-β)) * (T * Q / N + 1) := by
  calc
    _ ≤ ∑ k ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊,
        Real.exp (-β * (k : ℝ) / H) * (T * Q / N + 1) := by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply add_le_add _ le_rfl
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Qbk hH hQ (mem_Icc.mp hk).2) hT)
        hN.le
    _ = (∑ k ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊,
        Real.exp (-β * (k : ℝ) / H)) * (T * Q / N + 1) := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (QbH hβ hH hβH hP _) (by positivity)
lemma Qbe {H Q P : ℝ} (hH : 0 ≤ H) (hQ : 1 ≤ Q) :
    ((Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊).card : ℝ) ≤ H * Real.log Q + 1 := by
  have hc : (Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊).card ≤ ⌊H * Real.log Q⌋₊ + 1 := by
    rw [Nat.card_Icc]
    omega
  have hf : (⌊H * Real.log Q⌋₊ : ℝ) ≤ H * Real.log Q :=
    Nat.floor_le (mul_nonneg hH (Real.log_nonneg hQ))
  have hcR : ((Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊).card : ℝ) ≤
      (⌊H * Real.log Q⌋₊ : ℝ) + 1 := by exact_mod_cast hc
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QbS {H P : ℝ} (hH : 1 ≤ H) (hP : 0 < P)
    {k : ℕ} (hk : ⌊H * Real.log P⌋₊ ≤ k) :
    Real.exp (-1) * P ≤ Qaf H k := by
  have hH0 : 0 < H := by linarith
  have hkR : (⌊H * Real.log P⌋₊ : ℝ) ≤ k := by exact_mod_cast hk
  have hf : H * Real.log P < (k : ℝ) + 1 :=
    (Nat.lt_floor_add_one (H * Real.log P)).trans_le (by linarith)
  have hi : (1 : ℝ) / H ≤ 1 := (div_le_one hH0).mpr hH
  have hl : Real.log P - 1 ≤ (k : ℝ) / H := by
    have hh : Real.log P < ((k : ℝ) + 1) / H :=
      (lt_div_iff₀ hH0).mpr (by nlinarith)
    rw [add_div] at hh
    linarith
  calc
    _ = Real.exp (Real.log P - 1) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hP]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hl
lemma QbR {H P Q : ℝ} (hH : 1 ≤ H) (hP : 0 < P) (hQ : 1 ≤ Q)
    {k : ℕ} (hk : k ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊) :
    Real.exp (-1) * P ≤ Qaf H k ∧ Qaf H k ≤ Q :=
  ⟨QbS hH hP (mem_Icc.mp hk).1,
    Qbk (by linarith) hQ (mem_Icc.mp hk).2⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtMixedBinCost (η : ℝ) (j : ℕ) (τ Y u : ℝ) : ℝ :=
  Real.exp (-Qab η (j + 1) * Real.log u) ^ 2 *
    ((16 * Real.exp 10 *
      (τ + (2 : ℝ) ^ (Qag ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
        ((Qag ⌈Y⌉₊ u).factorial : ℝ) ^ 2) /
      Real.exp (-Qab η j * Real.log Y) ^
        (2 * Qag ⌈Y⌉₊ u))
lemma Qel {η P Q Y u τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hYlo : Real.exp (-1) * mrtBandLower P Q (j + 1) ≤ Y)
    (hYhi : Y ≤ mrtBandUpper Q (j + 1))
    (hulo : Real.exp (-1) * mrtBandLower P Q (j + 2) ≤ u)
    (huhi : u ≤ mrtBandUpper Q (j + 2)) (hτ : 0 ≤ τ) :
    mrtMixedBinCost η j τ Y u ≤ 16 * Real.exp 10 * (τ + 1) *
      Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have he : Real.exp (-Qab η (j + 1) * Real.log u) ^ 2 =
      Real.exp (-2 * Qab η (j + 1) * Real.log u) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hb := mul_le_mul_of_nonneg_left
    (Qcv hη hη' j hP hQ hbudget hYlo hYhi hulo huhi hτ)
    (show 0 ≤ 16 * Real.exp 10 by positivity)
  unfold mrtMixedBinCost
  rw [he]
  convert! hb using 1 <;> ring
theorem Qem {β κ : Type*} (B : Finset β) (K : Finset κ)
    (Y : β → ℝ) (u : κ → ℝ) {η P Q τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hY : ∀ b ∈ B, Real.exp (-1) * mrtBandLower P Q (j + 1) ≤ Y b ∧
      Y b ≤ mrtBandUpper Q (j + 1))
    (hu : ∀ k ∈ K, Real.exp (-1) * mrtBandLower P Q (j + 2) ≤ u k ∧
      u k ≤ mrtBandUpper Q (j + 2)) (hτ : 0 ≤ τ) :
    2 * ∑ b ∈ B, (K.card : ℝ) * ∑ k ∈ K, mrtMixedBinCost η j τ (Y b) (u k) ≤
      32 * Real.exp 10 * (τ + 1) * B.card * K.card *
        ∑ k ∈ K, Real.exp (-η * Real.log (u k) / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hb (b : β) (hmem : b ∈ B) :
      (K.card : ℝ) * ∑ k ∈ K, mrtMixedBinCost η j τ (Y b) (u k) ≤
      (K.card : ℝ) * (16 * Real.exp 10 * (τ + 1) *
        ∑ k ∈ K, Real.exp (-η * Real.log (u k) / (2 * ((j : ℝ) + 2) ^ 2))) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    exact Qel hη hη' j hP hQ hbudget
      (hY b hmem).1 (hY b hmem).2 (hu k hk).1 (hu k hk).2 hτ
  calc
    _ ≤ 2 * ∑ b ∈ B, (K.card : ℝ) * (16 * Real.exp 10 * (τ + 1) *
        ∑ k ∈ K, Real.exp (-η * Real.log (u k) / (2 * ((j : ℝ) + 2) ^ 2))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hb) (by norm_num)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtLogBins (H P Q : ℝ) : Finset ℕ :=
  Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊
theorem Qcx {η P Q τ H₀ H₁ : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hH₀ : 2 ≤ H₀) (hH₁ : 2 ≤ H₁) (hτ : 0 ≤ τ) :
    2 * ∑ b ∈ mrtLogBins H₀ (mrtBandLower P Q (j + 1)) (mrtBandUpper Q (j + 1)),
      ((mrtLogBins H₁ (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2))).card : ℝ) *
        ∑ k ∈ mrtLogBins H₁ (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2)),
          mrtMixedBinCost η j τ (Qaf H₀ b) (Qaf H₁ k) ≤
      64 * Real.exp 11 * (τ + 1) *
        (H₀ * Real.log (mrtBandUpper Q (j + 1)) + 1) *
        (H₁ * Real.log (mrtBandUpper Q (j + 2)) + 1) *
        (H₁ / (η / (2 * ((j : ℝ) + 2) ^ 2))) *
        (mrtBandLower P Q (j + 2)) ^ (-(η / (2 * ((j : ℝ) + 2) ^ 2))) := by
  let B := mrtLogBins H₀ (mrtBandLower P Q (j + 1)) (mrtBandUpper Q (j + 1))
  let K := mrtLogBins H₁ (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2))
  let β : ℝ := η / (2 * ((j : ℝ) + 2) ^ 2)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβH : β ≤ H₁ := by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hd : 1 ≤ 2 * ((j : ℝ) + 2) ^ 2 := by nlinarith [sq_nonneg (j : ℝ)]
    have hh := div_le_self hη.le hd
    dsimp [β]
    linarith
  have hUpper (k : ℕ) : 1 ≤ mrtBandUpper Q (k + 1) := by
    apply Real.one_le_exp
    have hk : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
    exact mul_nonneg (pow_nonneg hk _) (pow_nonneg (by linarith : 0 ≤ Real.log Q) _)
  have hLower (k : ℕ) : 1 ≤ mrtBandLower P Q (k + 1) := by
    apply Real.one_le_exp
    positivity
  have hU₂ : 1 ≤ mrtBandUpper Q (j + 2) := by
    simpa only [Nat.add_assoc] using hUpper (j + 1)
  have hL₂ : 1 ≤ mrtBandLower P Q (j + 2) := by
    simpa only [Nat.add_assoc] using hLower (j + 1)
  have hcB := Qbe (P := mrtBandLower P Q (j + 1))
    (by linarith : 0 ≤ H₀) (hUpper j)
  have hcK := Qbe (P := mrtBandLower P Q (j + 2))
    (by linarith : 0 ≤ H₁) hU₂
  have hh := Qem B K (Qaf H₀) (Qaf H₁)
    hη.le hη' j hP hQ hbudget
    (fun b hb => QbR (by linarith) (Real.exp_pos _) (hUpper j) hb)
    (fun k hk => QbR (by linarith) (Real.exp_pos _) hU₂ hk) hτ
  have hs := QbH hβ (by linarith : 0 < H₁)
    hβH hL₂ ⌊H₁ * Real.log (mrtBandUpper Q (j + 2))⌋₊
  have he (k : ℕ) :
      -η * Real.log (Qaf H₁ k) / (2 * ((j : ℝ) + 2) ^ 2) =
        -β * (k : ℝ) / H₁ := by
    simp only [Qaf, Real.log_exp]
    dsimp [β]
    ring
  simp_rw [he] at hh
  apply hh.trans
  have hnB : 0 ≤ H₀ * Real.log (mrtBandUpper Q (j + 1)) + 1 :=
    (Nat.cast_nonneg B.card).trans hcB
  have hnK : 0 ≤ H₁ * Real.log (mrtBandUpper Q (j + 2)) + 1 :=
    (Nat.cast_nonneg K.card).trans hcK
  calc
    _ ≤ 32 * Real.exp 10 * (τ + 1) *
        (H₀ * Real.log (mrtBandUpper Q (j + 1)) + 1) *
        (H₁ * Real.log (mrtBandUpper Q (j + 2)) + 1) *
        ((2 * Real.exp 1 * H₁ / β) * (mrtBandLower P Q (j + 2)) ^ (-β)) := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hcB (by positivity)
        · exact hcK
        · exact Nat.cast_nonneg K.card
        · positivity
      · exact hs
      · exact sum_nonneg (fun _ _ => (Real.exp_pos _).le)
      · positivity
    _ = _ := by
      rw [show Real.exp 11 = Real.exp 10 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      dsimp [β]
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qad (P Q η : ℝ) : ℝ :=
  Real.exp ((1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q))
noncomputable def mrtResolution (P Q η : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) ^ 2 * Qad P Q η
lemma Qaz (P Q η : ℝ) : 0 < Qad P Q η :=
  Real.exp_pos _
lemma QbB (P Q η : ℝ) : mrtResolution P Q η 1 = Qad P Q η := by
  simp [mrtResolution]
lemma QaS (P Q η : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    0 < mrtResolution P Q η j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  exact mul_pos (sq_pos_of_pos hj0) (Qaz P Q η)
lemma QcL {P Q η : ℝ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) : Qad P Q η ≤ P := by
  have hp0 : 0 < P := by linarith
  have hlp := Real.log_nonneg hP
  have hlq := Real.log_nonneg hQ
  have he : (1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q) ≤
      Real.log P := by nlinarith [mul_nonneg hη hlp]
  exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log hp0)
lemma Qbm {P Q η : ℝ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) (j : ℕ) :
    mrtResolution P Q η j ≤ (j : ℝ) ^ 2 * P :=
  mul_le_mul_of_nonneg_left (QcL hP hQ hη) (sq_nonneg _)
lemma Qfd {P Q η : ℝ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) (j : ℕ) (hj : 1 ≤ j) :
    Real.log (mrtResolution P Q η j) ≤ 2 * Real.log (j : ℝ) + Real.log P := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hh := Real.log_le_log (QaS P Q η hj)
    (Qbm hP hQ hη j)
  rwa [Real.log_mul (pow_ne_zero _ hj0.ne') (by linarith : P ≠ 0),
    Real.log_pow, Nat.cast_ofNat] at hh
lemma QcJ (P Q η : ℝ) (hQ : 1 < Q) :
    Qad P Q η ^ 3 * Real.log Q *
        Real.exp (-2 * Qab η 0 * Real.log P) = 1 := by
  have hq : 0 < Real.log Q := Real.log_pos hQ
  unfold Qad
  rw [← Real.exp_nat_mul]
  have he : (3 : ℝ) * ((1 / 6 - η) * Real.log P -
      (1 / 3) * Real.log (Real.log Q)) + Real.log (Real.log Q) +
      (-2 * Qab η 0 * Real.log P) = 0 := by
    rw [Qa6]
    ring
  calc
    _ = Real.exp (3 * ((1 / 6 - η) * Real.log P -
          (1 / 3) * Real.log (Real.log Q))) * Real.exp (Real.log (Real.log Q)) *
        Real.exp (-2 * Qab η 0 * Real.log P) := by
      rw [Real.exp_log hq]
      norm_num
    _ = Real.exp (3 * ((1 / 6 - η) * Real.log P -
          (1 / 3) * Real.log (Real.log Q)) + Real.log (Real.log Q) +
          (-2 * Qab η 0 * Real.log P)) := by
      rw [Real.exp_add, Real.exp_add]
    _ = 1 := by rw [he, Real.exp_zero]
lemma QcK (P Q η : ℝ) (hQ : 1 < Q) :
    Qad P Q η ^ 2 * Real.log Q *
        Real.exp (-2 * Qab η 0 * Real.log P) =
      (Qad P Q η)⁻¹ := by
  have hh := QcJ P Q η hQ
  have hH := Qaz P Q η
  rw [← one_div]
  apply (eq_div_iff hH.ne').mpr
  convert! hh using 1
  ring
lemma Qfb (P Q η : ℝ) (J : ℕ) :
    (∑ j ∈ Icc 1 J, (mrtResolution P Q η j)⁻¹) ≤
      2 * (Qad P Q η)⁻¹ := by
  have hs : (∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹) ≤ 2 := by
    have he : Icc 1 J = Ioo 0 (J + 1) := by ext j; simp; omega
    rw [he]
    simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (J + 1)
  calc
    _ = (∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹) * (Qad P Q η)⁻¹ := by
      simp only [mrtResolution, mul_inv_rev, sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (Qaz P Q η).le)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qdk {η P Q N T : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 12) (hP : 1 ≤ P) (hQ0 : 0 < Q) (hQ : 1 ≤ Real.log Q)
    (hH : 2 ≤ Qad P Q η) (hN : 0 < N) (hT : 0 ≤ T) :
    64 * Real.exp 1 * ((mrtLogBins (Qad P Q η) P Q).card : ℝ) *
        ∑ k ∈ mrtLogBins (Qad P Q η) P Q,
          (Real.exp (-Qab η 0 *
              Real.log (Qaf (Qad P Q η) k))) ^ 2 *
            (T * Qaf (Qad P Q η) k / N + 1) ≤
      1024 * Real.exp 2 * (T * Q / N + 1) * (Qad P Q η)⁻¹ := by
  let H := Qad P Q η
  let β := 2 * Qab η 0
  have hβ : 1 / 4 ≤ β := by
    dsimp [β]
    rw [Qa6]
    linarith
  have hβ' : β ≤ 1 / 2 := by
    dsimp [β]
    rw [Qa6]
    linarith
  have hH0 : 0 < H := Qaz P Q η
  have hQ1 : 1 < Q := by
    have hh : 1 < Real.exp (Real.log Q) := Real.one_lt_exp_iff.mpr (by linarith)
    simpa only [Real.exp_log hQ0] using hh
  have he (k : ℕ) :
      (Real.exp (-Qab η 0 * Real.log (Qaf H k))) ^ 2 =
        Real.exp (-β * (k : ℝ) / H) := by
    rw [← Real.exp_nat_mul]
    simp only [Qaf, Real.log_exp]
    dsimp [β]
    congr 1
    ring
  dsimp only [H] at he
  simp_rw [he]
  have hs := QdV (by linarith : 0 < β) hH0
    (by dsimp [H]; linarith : β ≤ H) hP hQ1.le hN hT
  have hc := Qbe (P := P) hH0.le hQ1.le
  have hc' : ((mrtLogBins H P Q).card : ℝ) ≤ 2 * H * Real.log Q := by
    have hh : 1 ≤ H * Real.log Q := by dsimp [H]; nlinarith
    change ((Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊).card : ℝ) ≤ _
    linarith
  have hi : 1 / β ≤ 4 := (div_le_iff₀ (by linarith : 0 < β)).mpr (by linarith)
  have hbalance : H ^ 2 * Real.log Q * P ^ (-β) = H⁻¹ := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < P)]
    dsimp [β, H]
    rw [show Real.log P * -(2 * Qab η 0) =
      -2 * Qab η 0 * Real.log P by ring]
    exact QcK P Q η hQ1
  calc
    _ ≤ 64 * Real.exp 1 * (2 * H * Real.log Q) *
        (((2 * Real.exp 1 * H / β) * P ^ (-β)) * (T * Q / N + 1)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hc' (by positivity)
      · exact hs
      · exact sum_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le
          (by unfold Qaf; positivity))
      · positivity
    _ = 256 * Real.exp 2 * (T * Q / N + 1) *
        (H ^ 2 * Real.log Q * P ^ (-β)) * (1 / β) := by
      rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      ring
    _ ≤ 256 * Real.exp 2 * (T * Q / N + 1) * H⁻¹ * 4 := by
      rw [hbalance]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by dsimp [H]; ring
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qd1 (P Q : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) :
    (k : ℝ) ^ 8 * Real.log Q * Real.log P ≤
      Real.log (mrtBandLower P Q k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hpow : (k : ℝ) ^ 8 ≤ (k : ℝ) ^ (4 * k) :=
    pow_le_pow_right₀ hk1 (by omega)
  have hq : Real.log Q ≤ Real.log Q ^ (k - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ k - 1 by omega)
  simp only [mrtBandLower, Real.log_exp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hpow hq (by linarith) (by positivity)) hP
theorem QdL {η P Q : ℝ} (hη : 0 ≤ η)
    (k : ℕ) (hk : 2 ≤ k) (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 ≤ η * Real.log Q) :
    2048 * (k : ℝ) ^ 6 * Real.log P ≤
      η * Real.log (mrtBandLower P Q k) / (4 * (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h1 := mul_le_mul_of_nonneg_left (Qd1 P Q k hk hP hQ) hη
  have h2 := mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ (k : ℝ) ^ 8 * Real.log P by positivity)
  apply (le_div_iff₀ (by positivity : 0 < 4 * (k : ℝ) ^ 2)).mpr
  have he : (2048 * (k : ℝ) ^ 6 * Real.log P) * (4 * (k : ℝ) ^ 2) =
      8192 * (k : ℝ) ^ 8 * Real.log P := by ring
  rw [he]
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
lemma QdT {Q : ℝ} (hQ : 1 ≤ Real.log Q)
    {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    Real.log (mrtBandUpper Q i) ≤ Real.log (mrtBandUpper Q k) := by
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (hi.trans hik)
  have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
  simp only [mrtBandUpper, Real.log_exp]
  apply mul_le_mul
  · exact (pow_le_pow_left₀ hi0 hik' _).trans
      (pow_le_pow_right₀ hk1 (by omega))
  · exact pow_le_pow_right₀ hQ hik
  · positivity
  · positivity
lemma QcM {P L η k : ℝ}
    (hk : 2 ≤ k) (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hL : 1 ≤ L) (hη : 0 < η)
    (hlogL : Real.log L ≤ 8 * k ^ 2 * Real.log P)
    (hinv : η⁻¹ ≤ Real.log P) :
    512 * Real.exp 11 * k ^ 8 * P ^ 3 * L ^ 2 / η ≤
      Real.exp (1024 * k ^ 2 * Real.log P) := by
  have hk0 : 0 ≤ k := by linarith
  have hc : (512 : ℝ) ≤ Real.exp 512 := by
    linarith [Real.add_one_le_exp (512 : ℝ)]
  have hkexp : k ^ 8 ≤ Real.exp (8 * k) := by
    have hh : k ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
    exact (pow_le_pow_left₀ hk0 hh 8).trans_eq (Real.exp_nat_mul k 8).symm
  have hpexp : P ^ 3 = Real.exp (3 * Real.log P) := by
    rw [show Real.exp (3 * Real.log P) = (Real.exp (Real.log P)) ^ 3 by
      simpa using Real.exp_nat_mul (Real.log P) 3, Real.exp_log hP0]
  have hLexp : L ^ 2 ≤ Real.exp (16 * k ^ 2 * Real.log P) := by
    calc
      L ^ 2 = Real.exp (2 * Real.log L) := by
        rw [show Real.exp (2 * Real.log L) = (Real.exp (Real.log L)) ^ 2 by
          simpa using Real.exp_nat_mul (Real.log L) 2, Real.exp_log (by linarith : 0 < L)]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hPexp := hpexp.le
  have hηexp : η⁻¹ ≤ Real.exp (Real.log P) :=
    hinv.trans (by linarith [Real.add_one_le_exp (Real.log P)])
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hk2p : k ≤ k ^ 2 * Real.log P := by nlinarith
  have hpp : Real.log P ≤ k ^ 2 * Real.log P := by
    nlinarith [mul_nonneg (show 0 ≤ k ^ 2 - 1 by nlinarith) (by linarith : 0 ≤ Real.log P)]
  have hbase : 8 ≤ k ^ 2 * Real.log P := by
    nlinarith [mul_nonneg (show 0 ≤ k ^ 2 - 4 by nlinarith) (by linarith : 0 ≤ Real.log P - 2)]
  calc
    _ = 512 * Real.exp 11 * k ^ 8 * P ^ 3 * L ^ 2 * η⁻¹ := by ring
    _ ≤ Real.exp 512 * Real.exp 11 * Real.exp (8 * k) *
        Real.exp (3 * Real.log P) * Real.exp (16 * k ^ 2 * Real.log P) *
        Real.exp (Real.log P) := by gcongr
    _ = Real.exp (523 + 8 * k + 4 * Real.log P + 16 * k ^ 2 * Real.log P) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
theorem Qcy {η P Q : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 6)
    (k : ℕ) (hk : 2 ≤ k) (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P) :
    64 * Real.exp 11 *
        (mrtResolution P Q η (k - 1) * Real.log (mrtBandUpper Q (k - 1)) + 1) *
        (mrtResolution P Q η k * Real.log (mrtBandUpper Q k) + 1) *
        (mrtResolution P Q η k / (η / (2 * (k : ℝ) ^ 2))) ≤
      Real.exp (1024 * (k : ℝ) ^ 2 * Real.log P) := by
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hP1 : 1 ≤ P := (Real.one_lt_exp_iff.mpr (by linarith : 0 < Real.log P)).le.trans_eq
    (Real.exp_log hP0)
  have hy : 1 ≤ Real.log (Real.log Q) + 1 := by linarith [Real.log_nonneg hQ]
  have hpη : 1 ≤ η * Real.log P := by nlinarith
  have hinv : η⁻¹ ≤ Real.log P := by
    rw [← one_div, div_le_iff₀ hη]
    nlinarith
  have hyP : Real.log (Real.log Q) + 1 ≤ Real.log P := by
    nlinarith [mul_le_mul_of_nonneg_right hη' (by linarith : 0 ≤ Real.log P)]
  have hL : 1 ≤ Real.log (mrtBandUpper Q k) :=
    (show (1 : ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)).trans
      (Qbc Q k (by omega) hQ)
  have hlogL : Real.log (Real.log (mrtBandUpper Q k)) ≤
      8 * (k : ℝ) ^ 2 * Real.log P := by
    have hh := QbT Q k (by omega) hQ
    have hh' := mul_le_mul_of_nonneg_left hyP (show 0 ≤ 8 * (k : ℝ) ^ 2 by positivity)
    linarith
  have hH₁ := Qbm hP1 hQ hη.le k
  have hH₀ : mrtResolution P Q η (k - 1) ≤ (k : ℝ) ^ 2 * P := by
    apply (Qbm hP1 hQ hη.le (k - 1)).trans
    gcongr
    exact_mod_cast Nat.sub_le k 1
  have hU := QdT hQ (show 1 ≤ k - 1 by omega) (Nat.sub_le k 1)
  have hH₀0 : 0 ≤ mrtResolution P Q η (k - 1) := (QaS P Q η (by omega)).le
  have hH₁0 : 0 ≤ mrtResolution P Q η k := (QaS P Q η (by omega)).le
  have hU₀0 : 0 ≤ Real.log (mrtBandUpper Q (k - 1)) := by
    have hh := Qbc Q (k - 1) (by omega) hQ
    exact (Nat.cast_nonneg _).trans hh
  have hB : 1 ≤ (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by nlinarith) hP1) hL
  have hF₀ : mrtResolution P Q η (k - 1) * Real.log (mrtBandUpper Q (k - 1)) + 1 ≤
      2 * (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k) := by
    have hh := mul_le_mul hH₀ hU hU₀0 (by positivity : 0 ≤ (k : ℝ) ^ 2 * P)
    nlinarith
  have hF₁ : mrtResolution P Q η k * Real.log (mrtBandUpper Q k) + 1 ≤
      2 * (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k) := by
    have hh := mul_le_mul_of_nonneg_right hH₁ (by linarith : 0 ≤ Real.log (mrtBandUpper Q k))
    nlinarith
  calc
    _ ≤ 64 * Real.exp 11 *
        (2 * (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k)) *
        (2 * (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k)) *
        (((k : ℝ) ^ 2 * P) / (η / (2 * (k : ℝ) ^ 2))) := by gcongr
    _ = 512 * Real.exp 11 * (k : ℝ) ^ 8 * P ^ 3 *
        Real.log (mrtBandUpper Q k) ^ 2 / η := by field_simp; ring
    _ ≤ _ := QcM hk1 hP0 hP hL hη hlogL hinv
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QdO {η P Q : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 6)
    (k : ℕ) (hk : 2 ≤ k) (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P) :
    (64 * Real.exp 11 *
        (mrtResolution P Q η (k - 1) * Real.log (mrtBandUpper Q (k - 1)) + 1) *
        (mrtResolution P Q η k * Real.log (mrtBandUpper Q k) + 1) *
        (mrtResolution P Q η k / (η / (2 * (k : ℝ) ^ 2)))) *
        (mrtBandLower P Q k) ^ (-(η / (2 * (k : ℝ) ^ 2))) ≤
      P⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hy : 1 ≤ Real.log (Real.log Q) + 1 := by linarith [Real.log_nonneg hQ]
  have hηQ : 8192 ≤ η * Real.log Q := by
    have hh := mul_le_mul_of_nonneg_left hPQ hη.le
    nlinarith
  have hlarge := QdL (P := P) (Q := Q) hη.le k hk
    (by linarith) hQ hηQ
  have hkpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ hk1 (by norm_num)
  have hkp : (k : ℝ) ≤ (k : ℝ) ^ 2 * Real.log P := by
    have hh : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hpp : Real.log P ≤ (k : ℝ) ^ 2 * Real.log P := by
    have hh : 1 ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    nlinarith
  have hlogk : Real.log (k : ℝ) ≤ k :=
    (Real.log_le_sub_one_of_pos hk0).trans (by linarith)
  have hsave : 1024 * (k : ℝ) ^ 2 * Real.log P + Real.log P + 2 * Real.log (k : ℝ) ≤
      η * Real.log (mrtBandLower P Q k) / (2 * (k : ℝ) ^ 2) := by
    have hh := mul_le_mul_of_nonneg_right hkpow (by linarith : 0 ≤ Real.log P)
    have he : η * Real.log (mrtBandLower P Q k) / (2 * (k : ℝ) ^ 2) =
        2 * (η * Real.log (mrtBandLower P Q k) / (4 * (k : ℝ) ^ 2)) := by ring
    rw [he]
    nlinarith
  have hL0 : 0 < mrtBandLower P Q k := Real.exp_pos _
  calc
    _ ≤ Real.exp (1024 * (k : ℝ) ^ 2 * Real.log P) *
        (mrtBandLower P Q k) ^ (-(η / (2 * (k : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_right (Qcy hη hη' k hk hP0 hP hQ hbudget)
        (Real.rpow_nonneg hL0.le _)
    _ = Real.exp (1024 * (k : ℝ) ^ 2 * Real.log P -
        η * Real.log (mrtBandLower P Q k) / (2 * (k : ℝ) ^ 2)) := by
      rw [Real.rpow_def_of_pos hL0, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-Real.log P - 2 * Real.log (k : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = P⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_log hP0,
        show Real.exp (2 * Real.log (k : ℝ)) = (Real.exp (Real.log (k : ℝ))) ^ 2 by
          simpa using Real.exp_nat_mul (Real.log (k : ℝ)) 2,
        Real.exp_log hk0]
      ring
theorem QdN {η P Q τ : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hH : 2 ≤ Qad P Q η) (hτ : 0 ≤ τ) :
    2 * ∑ b ∈ mrtLogBins (mrtResolution P Q η (j + 1))
        (mrtBandLower P Q (j + 1)) (mrtBandUpper Q (j + 1)),
      ((mrtLogBins (mrtResolution P Q η (j + 2))
        (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2))).card : ℝ) *
      ∑ k ∈ mrtLogBins (mrtResolution P Q η (j + 2))
        (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2)),
        mrtMixedBinCost η j τ
          (Qaf (mrtResolution P Q η (j + 1)) b)
          (Qaf (mrtResolution P Q η (j + 2)) k) ≤
      (τ + 1) * P⁻¹ * (((j : ℝ) + 2) ^ 2)⁻¹ := by
  have hresolution (k : ℕ) (hk : 1 ≤ k) : 2 ≤ mrtResolution P Q η k := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpow : 1 ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    dsimp [mrtResolution]
    nlinarith [Qaz P Q η]
  have hh := Qcx hη hη' j hP hQ hbudget
    (hresolution (j + 1) (by omega)) (hresolution (j + 2) (by omega)) hτ
  apply hh.trans
  have hs := mul_le_mul_of_nonneg_left
    (QdO hη hη' (j + 2) (by omega) hP0 hP hQ hPQ hbudget)
    (show 0 ≤ τ + 1 by linarith)
  have hj : j + 2 - 1 = j + 1 := by omega
  simp only [hj, Nat.cast_add, Nat.cast_ofNat] at hs
  convert! hs using 1 <;> ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory Set
open scoped Classical
noncomputable def QaF (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (k : ℕ) : ℝ → ℂ :=
  Qac (S.filter (fun p => mrtPrimeLogBin H p = k))
    (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ))
noncomputable def mrtLogSmallSet (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (K : Finset ℕ) (a : ℝ) : Set ℝ :=
  {t | ∀ k ∈ K, ‖QaF S F H k t‖ ≤
    Real.exp (-a*Real.log (Qaf H k))}
noncomputable def mrtLogLargeSet (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (K : Finset ℕ) (a : ℝ) : Set ℝ :=
  {t | ∃ k ∈ K, Real.exp (-a*Real.log (Qaf H k)) <
    ‖QaF S F H k t‖}
lemma Qbh (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (k : ℕ) : Continuous (QaF S F H k) :=
  Qal _ _ _
lemma Qd4 (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (K : Finset ℕ) (a : ℝ) :
    MeasurableSet (mrtLogSmallSet S F H K a) := by
  have he : mrtLogSmallSet S F H K a = ⋂ k ∈ K,
      {t | ‖QaF S F H k t‖ ≤
        Real.exp (-a*Real.log (Qaf H k))} := by
    ext t
    simp [mrtLogSmallSet]
  rw [he]
  exact K.measurableSet_biInter (fun k _ =>
    (isClosed_le (Qbh S F H k).norm continuous_const).measurableSet)
lemma Qd0 (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (K : Finset ℕ) (a : ℝ) :
    MeasurableSet (mrtLogLargeSet S F H K a) := by
  have he : mrtLogLargeSet S F H K a = ⋃ k ∈ K,
      {t | Real.exp (-a*Real.log (Qaf H k)) <
        ‖QaF S F H k t‖} := by
    ext t
    simp [mrtLogLargeSet]
  rw [he]
  exact K.measurableSet_biUnion (fun k _ =>
    (isOpen_lt continuous_const (Qbh S F H k).norm).measurableSet)
lemma QdU {H P Q : ℝ} (hH : 2 ≤ H)
    (hP : 0 < P) (hlogP : 2 ≤ Real.log P) {k : ℕ}
    (hk : k ∈ mrtLogBins H P Q) : 1 < Qaf H k := by
  have hl := QbS (by linarith : 1 ≤ H) hP (mem_Icc.mp hk).1
  have he : Real.exp 1 ≤ Real.exp (-1)*P := by
    rw [show Real.exp (-1)*P = Real.exp (Real.log P-1) by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_log hP]; ring]
    exact Real.exp_le_exp.mpr (by linarith)
  exact (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1)).trans_le (he.trans hl)
lemma Qbf (S : Finset ℕ) {H P Q : ℝ} (hH : 2 ≤ H)
    (hP : 0 < P) (hprime : ∀ p ∈ S, p.Prime)
    (hrange : ∀ p ∈ S, P ≤ (p:ℝ) ∧ (p:ℝ) ≤ Q) :
    (∀ p ∈ S, mrtPrimeLogBin H p ∈ mrtLogBins H P Q) ∧
    (∀ p ∈ S, Qaf H (mrtPrimeLogBin H p) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ Real.exp (1/H)*Qaf H (mrtPrimeLogBin H p)) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    exact QeI (by linarith) hP (hrange p hp).1 (hrange p hp).2
  · intro p hp
    exact QeH (by linarith) (hprime p hp).one_le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory Set
open scoped Classical
theorem Qdl {ι : Type*} (J : Finset ι) (V : ι → Finset ℕ)
    (hprime : ∀ j ∈ J, ∀ p ∈ V j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) V) {j : ι} (hj : j ∈ J)
    {P Q η : ℝ} (hP : 1 ≤ P) (hQ0 : 0 < Q) (hQ : 1 ≤ Real.log Q)
    (hη : 0 ≤ η) (hη' : η ≤ 1/12)
    (hH : 2 ≤ Qad P Q η)
    (hrange : ∀ p ∈ V j, P ≤ (p:ℝ) ∧ (p:ℝ) ≤ Q)
    {N : ℕ} (hN : 0 < N) (hsize : 2*Q ≤ (N:ℝ))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in Ioc (-T) T ∩ mrtLogSmallSet (V j) F (Qad P Q η)
        (mrtLogBins (Qad P Q η) P Q) (Qab η 0),
      ‖Qaa (Qah J V F) N t‖^2) ≤
      2816*Real.exp 1*(T/N+1)*
        ((∑ p ∈ V j, 1/(p:ℝ)^2)+(∑ p ∈ V j, 1/(p:ℝ)^2)^2+
          2/Qad P Q η) +
      1024*Real.exp 2*(T*Q/N+1)*(Qad P Q η)⁻¹ := by
  let H := Qad P Q η
  let K := mrtLogBins H P Q
  let E := Ioc (-T) T ∩ mrtLogSmallSet (V j) F H K (Qab η 0)
  have hH0 : 0 < H := Qaz P Q η
  have hQ1 : 1 ≤ Q := by
    have hh := Real.one_le_exp (by linarith : 0 ≤ Real.log Q)
    simpa only [Real.exp_log hQ0] using hh
  have hdata := Qbf (V j) hH (by linarith : 0 < P)
    (hprime j hj) hrange
  have hwidth := Qbl hH
  have hupper (k : ℕ) (hk : k ∈ K) : 2 ≤ (N:ℝ)/Qaf H k := by
    have hkQ : Qaf H k ≤ Q :=
      Qbk hH0 hQ1 (mem_Icc.mp hk).2
    exact (le_div_iff₀ (Real.exp_pos _)).mpr
      ((mul_le_mul_of_nonneg_left hkQ (by norm_num : (0:ℝ) ≤ 2)).trans hsize)
  have hb := QdB J V hprime hdis hj K
    (mrtPrimeLogBin H) hdata.1 (Qaf H) hN hwidth.1 hwidth.2.1 hdata.2
    (fun k _ => QbZ hH0 k) hupper F hF hFb hT E
    inter_subset_left (fun k => Real.exp (-Qab η 0 *
      Real.log (Qaf H k))) (fun k hk t ht => ht.2 k hk)
  have hs := Qdk (N := (N:ℝ)) (T := T) hη hη' hP hQ0 hQ hH
    (by exact_mod_cast hN) hT.le
  change (∫ t in E, ‖Qaa (Qah J V F) N t‖^2) ≤ _
  apply hb.trans
  exact add_le_add
    (mul_le_mul_of_nonneg_left (by linarith [hwidth.2.2]) (by positivity)) hs
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory Set
open scoped Classical
noncomputable def QaQ (S₀ S₁ : Finset ℕ) (F : ℕ → ℂ)
    (P Q η : ℝ) (j : ℕ) (T : ℝ) : Set ℝ :=
  Ioc (-T) T ∩
    (mrtLogSmallSet S₁ F (mrtResolution P Q η (j+2))
      (mrtLogBins (mrtResolution P Q η (j+2))
        (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2)))
      (Qab η (j+1)) ∩
    mrtLogLargeSet S₀ F (mrtResolution P Q η (j+1))
      (mrtLogBins (mrtResolution P Q η (j+1))
        (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1)))
      (Qab η j))
theorem QdP {ι : Type*} (J : Finset ι) (V : ι → Finset ℕ)
    (hprime : ∀ ν ∈ J, ∀ p ∈ V ν, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) V) {ν : ι} (hν : ν ∈ J)
    (S₀ : Finset ℕ) (hprime₀ : ∀ p ∈ S₀, p.Prime)
    {P Q η : ℝ} (hP0 : 0 < P) (hP : 2 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) (hPQ : Real.log P ≤ Real.log Q)
    (hη : 0 < η) (hη' : η ≤ 1/6)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH : 2 ≤ Qad P Q η) (j : ℕ)
    (hrange₀ : ∀ p ∈ S₀, mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1))
    (hrange₁ : ∀ p ∈ V ν, mrtBandLower P Q (j+2) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+2))
    {N : ℕ} (hN : 0 < N) (F : ℕ → ℂ)
    (hF : Multiplicative F) (hFb : OneBounded F) {T : ℝ} (hT : 0 < T) :
    (∫ t in QaQ S₀ (V ν) F P Q η j T,
      ‖Qaa (Qah J V F) N t‖^2) ≤
      2816*Real.exp 1*(T/N+1)*
        ((∑ p ∈ V ν, 1/(p:ℝ)^2)+(∑ p ∈ V ν, 1/(p:ℝ)^2)^2+
          2/mrtResolution P Q η (j+2)) +
      (T/N+1)*P⁻¹*(((j:ℝ)+2)^2)⁻¹ := by
  let H₀ := mrtResolution P Q η (j+1)
  let H₁ := mrtResolution P Q η (j+2)
  let B := mrtLogBins H₀ (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1))
  let K := mrtLogBins H₁ (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2))
  let E := QaQ S₀ (V ν) F P Q η j T
  have hres (k : ℕ) (hk : 1 ≤ k) : 2 ≤ mrtResolution P Q η k := by
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hs : 1 ≤ (k:ℝ)^2 := one_le_pow₀ hk1
    unfold mrtResolution
    nlinarith [Qaz P Q η]
  have hH₀ : 2 ≤ H₀ := hres _ (by omega)
  have hH₁ : 2 ≤ H₁ := hres _ (by omega)
  have hlowlog (k : ℕ) (hk : 1 ≤ k) : 2 ≤ Real.log (mrtBandLower P Q k) := by
    have hh := QaW P Q k hk (by linarith) hQ
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hp : 1 ≤ (k:ℝ)^4 := one_le_pow₀ hk1
    nlinarith
  have hd₁ := Qbf (V ν) hH₁ (Real.exp_pos _)
    (hprime ν hν) hrange₁
  have hd₀ := Qbf S₀ hH₀ (Real.exp_pos _) hprime₀ hrange₀
  have hwidth := Qbl hH₁
  have hY (b : ℕ) (hb : b ∈ B) : 1 < Qaf H₀ b :=
    QdU hH₀ (Real.exp_pos _) (hlowlog _ (by omega)) hb
  have hp₀ (b : ℕ) (_hb : b ∈ B) (p : ℕ)
      (hp : p ∈ S₀.filter (fun p => mrtPrimeLogBin H₀ p = b)) : p.Prime :=
    hprime₀ p (mem_filter.mp hp).1
  have hbin₀ (b : ℕ) (_hb : b ∈ B) (p : ℕ)
      (hp : p ∈ S₀.filter (fun p => mrtPrimeLogBin H₀ p = b)) :
      Qaf H₀ b ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Qaf H₀ b := by
    have hx := hd₀.2 p (mem_filter.mp hp).1
    have hh := And.intro hx.1 (hx.2.trans (mul_le_mul_of_nonneg_right
      (Qbl hH₀).2.1 (Real.exp_pos _).le))
    simpa only [(mem_filter.mp hp).2] using hh
  have hEm : MeasurableSet E := measurableSet_Ioc.inter
    ((Qd4 _ _ _ _ _).inter
      (Qd0 _ _ _ _ _))
  have hb := QdC J V hprime hdis hν K
    (mrtPrimeLogBin H₁) hd₁.1 (Qaf H₁) hN hwidth.1 hwidth.2.1 hd₁.2
    (fun k _ => QbZ (by linarith) k) F hF hFb B
    (fun b => S₀.filter (fun p => mrtPrimeLogBin H₀ p = b))
    (Qaf H₀) hY hp₀ hbin₀
    (fun b => Real.exp (-Qab η j*Real.log (Qaf H₀ b)))
    (fun _ _ => Real.exp_pos _) hT hEm inter_subset_left
    (fun k => Real.exp (-Qab η (j+1)*Real.log (Qaf H₁ k)))
    (fun k hk t ht => ht.2.1 k hk) (fun t ht => by
      obtain ⟨b, hb, hl⟩ := ht.2.2
      exact ⟨b, hb, hl.le⟩)
  have hs := QdN hη hη' j hP0 hP hQ hPQ hbudget hH
    (div_nonneg hT.le (Nat.cast_nonneg N))
  have hcost : (2 * ∑ b ∈ B, (K.card:ℝ) * ∑ k ∈ K,
      (Real.exp (-Qab η (j+1)*Real.log (Qaf H₁ k)))^2 *
        ((16*Real.exp 10*(T/N+(2:ℝ)^(Qag ⌈Qaf H₀ b⌉₊
          (Qaf H₁ k)+1)*⌈Qaf H₀ b⌉₊)*
          ((Qag ⌈Qaf H₀ b⌉₊ (Qaf H₁ k)).factorial:ℝ)^2)/
          (Real.exp (-Qab η j*Real.log (Qaf H₀ b)))^
            (2*Qag ⌈Qaf H₀ b⌉₊ (Qaf H₁ k)))) ≤
      (T/N+1)*P⁻¹*(((j:ℝ)+2)^2)⁻¹ := hs
  change (∫ t in E, ‖Qaa (Qah J V F) N t‖^2) ≤ _
  exact hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left (by linarith [hwidth.2.2]) (by positivity)) hcost)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory Set
open scoped Classical
noncomputable def Qar (P Q η : ℝ) (r : ℕ) : Finset ℕ :=
  mrtLogBins (mrtResolution P Q η (r+1))
    (mrtBandLower P Q (r+1)) (mrtBandUpper Q (r+1))
noncomputable def Qap (V : ℕ → Finset ℕ) (F : ℕ → ℂ)
    (P Q η : ℝ) (r k : ℕ) : ℝ → ℂ :=
  QaF (V (r+1)) F (mrtResolution P Q η (r+1)) k
noncomputable def Qaq (P Q η : ℝ) (r k : ℕ) : ℝ :=
  Real.exp (-Qab η r *
    Real.log (Qaf (mrtResolution P Q η (r+1)) k))
noncomputable def QaB (V : ℕ → Finset ℕ) (F : ℕ → ℂ)
    (P Q η : ℝ) (r : ℕ) (T : ℝ) : Set ℝ :=
  Ioc (-T) T ∩ Qaw (Qar P Q η)
    (Qap V F P Q η) (Qaq P Q η) r
lemma Qdn (V : ℕ → Finset ℕ) (F : ℕ → ℂ)
    {P Q η : ℝ} (hP : 0 < P) (hQ : 0 < Q) (T : ℝ) :
    QaB V F P Q η 0 T =
      Ioc (-T) T ∩ mrtLogSmallSet (V 1) F (Qad P Q η)
        (mrtLogBins (Qad P Q η) P Q) (Qab η 0) := by
  ext t
  simp [QaB, Qaw, Qas, Qar,
    Qap, Qaq, QbB,
    Qbt _ _ hP, Qbu _ hQ, mrtLogSmallSet]
lemma Qdm (V : ℕ → Finset ℕ) (F : ℕ → ℂ)
    (P Q η : ℝ) (j : ℕ) (T : ℝ) :
    QaB V F P Q η (j+1) T ⊆
      QaQ (V (j+1)) (V (j+2)) F P Q η j T := by
  intro t ht
  obtain ⟨b, hb, hlarge⟩ := QdM
    (Qar P Q η) (Qap V F P Q η)
    (Qaq P Q η) (by omega : 0 < j+1) ht.2
  have he : j+1-1 = j := by omega
  rw [he] at hb hlarge
  refine ⟨ht.1, ?_, b, hb, hlarge⟩
  intro k hk
  have hh := ht.2.1 k hk
  simpa only [Qap, Qaq, Nat.add_assoc] using hh
theorem Qd2 (V : ℕ → Finset ℕ) (J : ℕ)
    (F : ℕ → ℂ) (P Q η : ℝ) {N : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in -T..T, ‖Qaa (Qah (Icc 1 J) V F) N t‖^2) =
      (∫ t in Ioc (-T) T ∩ mrtNoSmallBand (Qar P Q η)
        (Qap V F P Q η) (Qaq P Q η) J,
        ‖Qaa (Qah (Icc 1 J) V F) N t‖^2) +
      ∑ r ∈ range J, ∫ t in QaB V F P Q η r T,
        ‖Qaa (Qah (Icc 1 J) V F) N t‖^2 := by
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  exact Qdv (Qar P Q η)
    (Qap V F P Q η) (Qaq P Q η)
    (fun _ _ => Qbh _ _ _ _) J measurableSet_Ioc
    (fun t => ‖Qaa (Qah (Icc 1 J) V F) N t‖^2)
    (Qay (Qal _ _ _) hT
      (Subset.refl _))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qdi (S : Finset ℕ) {y : ℝ} (hy : 1 ≤ y)
    (hS : ∀ n ∈ S, y ≤ (n:ℝ)) : (∑ n ∈ S, 1/(n:ℝ)^2) ≤ 2/y := by
  let k := ⌈y⌉₊-1
  have hc : 1 ≤ ⌈y⌉₊ := by
    exact_mod_cast hy.trans (Nat.le_ceil y)
  have hk : k+1 = ⌈y⌉₊ := by dsimp [k]; omega
  have hsub : S ⊆ Ioo k (S.sup id+1) := by
    intro n hn
    have hcn : ⌈y⌉₊ ≤ n := Nat.ceil_le.mpr (hS n hn)
    exact mem_Ioo.mpr ⟨by dsimp [k]; omega, Nat.lt_succ_of_le (le_sup (f := id) hn)⟩
  calc
    _ ≤ ∑ n ∈ Ioo k (S.sup id+1), ((n:ℝ)^2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2/((k:ℝ)+1) := sum_Ioo_inv_sq_le (α := ℝ) k (S.sup id+1)
    _ = 2/(⌈y⌉₊:ℝ) := by
      have hkr : (k:ℝ)+1 = (⌈y⌉₊:ℝ) := by exact_mod_cast hk
      rw [hkr]
    _ ≤ 2/y := div_le_div_of_nonneg_left (by norm_num) (by linarith) (Nat.le_ceil y)
lemma Qfc {P Q η : ℝ} (hP0 : 0 < P)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η)
    (j : ℕ) (hj : 1 ≤ j) : mrtResolution P Q η j ≤ mrtBandLower P Q j := by
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0:ℝ) < j := by linarith
  have hp1 : 1 ≤ P := by
    rw [← Real.exp_log hP0]
    exact Real.one_le_exp (by linarith)
  have hr := Qfd hp1 hQ hη j hj
  have hl := QaW P Q j hj (by linarith) hQ
  have hlogj := Real.log_le_sub_one_of_pos hj0
  have hj2 : 1 ≤ (j:ℝ)^2 := one_le_pow₀ hj1
  have hp := mul_nonneg (sub_nonneg.mpr hj2) (by linarith : 0 ≤ Real.log P-1)
  have hsq := sq_nonneg ((j:ℝ)-1)
  have hpow : (j:ℝ)^2 ≤ (j:ℝ)^4 := pow_le_pow_right₀ hj1 (by norm_num)
  have hprod := mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ Real.log P)
  have hlogs : Real.log (mrtResolution P Q η j) ≤ Real.log (mrtBandLower P Q j) := by
    nlinarith
  calc
    _ = Real.exp (Real.log (mrtResolution P Q η j)) :=
      (Real.exp_log (QaS P Q η hj)).symm
    _ ≤ Real.exp (Real.log (mrtBandLower P Q j)) := Real.exp_le_exp.mpr hlogs
    _ = _ := Real.exp_log (Real.exp_pos _)
lemma QeE (S : Finset ℕ) {y H : ℝ} (hH : 2 ≤ H)
    (hHy : H ≤ y) (hS : ∀ n ∈ S, y ≤ (n:ℝ)) :
    (∑ n ∈ S, 1/(n:ℝ)^2)+(∑ n ∈ S, 1/(n:ℝ)^2)^2+2/H ≤ 6/H := by
  let A := ∑ n ∈ S, 1/(n:ℝ)^2
  have hA0 : 0 ≤ A := sum_nonneg (fun _ _ => by positivity)
  have hA : A ≤ 2/H := (Qdi S (by linarith) hS).trans
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) hHy)
  have hA1 : A ≤ 1 := hA.trans ((div_le_one (by linarith : 0 < H)).mpr hH)
  have hs : A^2 ≤ A := by nlinarith
  change A+A^2+2/H ≤ 6/H
  have he : 6/H = 3*(2/H) := by ring
  rw [he]
  linarith
theorem QeF (V : ℕ → Finset ℕ) (J : ℕ)
    {P Q η : ℝ} (hP0 : 0 < P) (hP : 2 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) (hH : 2 ≤ Qad P Q η)
    (hrange : ∀ j ∈ Icc 1 J, ∀ p ∈ V j, mrtBandLower P Q j ≤ (p:ℝ)) :
    (∑ j ∈ Icc 1 J,
      ((∑ p ∈ V j, 1/(p:ℝ)^2)+(∑ p ∈ V j, 1/(p:ℝ)^2)^2+
        2/mrtResolution P Q η j)) ≤ 12*(Qad P Q η)⁻¹ := by
  have hres (j : ℕ) (hj : j ∈ Icc 1 J) : 2 ≤ mrtResolution P Q η j := by
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    have hs : 1 ≤ (j:ℝ)^2 := one_le_pow₀ hj1
    unfold mrtResolution
    nlinarith [Qaz P Q η]
  calc
    _ ≤ ∑ j ∈ Icc 1 J, 6/mrtResolution P Q η j := by
      apply sum_le_sum
      intro j hj
      exact QeE (V j) (hres j hj)
        (Qfc hP0 hP hQ hη j (mem_Icc.mp hj).1) (hrange j hj)
    _ = 6*(∑ j ∈ Icc 1 J, (mrtResolution P Q η j)⁻¹) := by
      rw [mul_sum]
      simp only [div_eq_mul_inv]
    _ ≤ 6*(2*(Qad P Q η)⁻¹) :=
      mul_le_mul_of_nonneg_left (Qfb P Q η J) (by norm_num)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qbs (P Q : ℝ) (J N : ℕ) (F : ℕ → ℂ) : Set ℝ :=
  Set.Ioc (-(N:ℝ)) N ∩ mrtNoSmallBand (Qar P Q (1/100))
    (Qap
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F P Q (1/100))
    (Qaq P Q (1/100)) J
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QbC (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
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
lemma QcH (P Q : ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandLower P Q i ≤ mrtBandLower P Q j := by
  have hlogQ : 1 ≤ Real.log Q :=
    hlogP.le.trans (Real.log_le_log (by linarith) hPQ)
  refine Nat.le_induction le_rfl (fun k hk ih => ?_) j hij
  exact ih.trans (((Qbb P Q k (hi.trans hk) hP hPQ hlogQ).2).trans
    (QbC P Q k (hi.trans hk) hP hPQ hlogP).le)
lemma mrt_band_gap (P Q : ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandUpper Q i < mrtBandLower P Q j :=
  (QbC P Q i hi hP hPQ hlogP).trans_le
    (QcH P Q (i + 1) j (by omega) (by omega) hP hPQ hlogP)
theorem Qcw (P Q : ℝ) (J : ℕ)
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
  have hip := Qa8
    ((Qbb P Q i hi.1 hP hPQ hlogQ).1.trans' (by norm_num))
    (Real.exp_pos _).le hpi
  have hjp := Qa8
    ((Qbb P Q j hj.1 hP hPQ hlogQ).1.trans' (by norm_num))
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
lemma Qce (P Q : ℝ) (J : ℕ)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    Set.PairwiseDisjoint (Icc 1 J : Set ℕ)
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) := by
  have hh := Qcw P Q J hP hPQ hlogP
  intro i hi j hj hij
  exact @hh ⟨i, hi⟩ (Set.mem_univ _) ⟨j, hj⟩ (Set.mem_univ _)
    (fun he => hij (congrArg Subtype.val he))
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
lemma Qc9 {N k : ℕ} (hN : 2 ≤ N)
    (hL : 1 ≤ Real.log (N:ℝ)) (hLL : 1 ≤ Real.log (Real.log (N:ℝ)))
    (hNk : N ≤ k) (hk : k ≤ 2*N) :
    Real.log (N:ℝ) ≤ Real.log (k:ℝ) ∧
    Real.log (k:ℝ) ≤ 2*Real.log (N:ℝ) ∧
    Real.log (Real.log (k:ℝ)) ≤ 2*Real.log (Real.log (N:ℝ)) := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0< N by omega)
  have hk0 : 0 < (k:ℝ) := hN0.trans_le (by exact_mod_cast hNk)
  have hLN0 : 0 < Real.log (N:ℝ) := by linarith
  have hlow := Real.log_le_log hN0 (show (N:ℝ) ≤ k by exact_mod_cast hNk)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hu : Real.log (k:ℝ) ≤ 2*Real.log (N:ℝ) := by
    have hh := Real.log_le_log hk0 (show (k:ℝ) ≤ 2*(N:ℝ) by exact_mod_cast hk)
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hN0.ne'] at hh
    linarith
  refine ⟨hlow,hu,?_⟩
  have hh := Real.log_le_log (hLN0.trans_le hlow) hu
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hLN0.ne'] at hh
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter MeasureTheory
open scoped Classical
lemma Qcf {N k : ℕ} (hN : 2 ≤ N)
    (hL : 1 ≤ Real.log (N:ℝ)) (hLL : 1 ≤ Real.log (Real.log (N:ℝ)))
    (hNk : N ≤ k) (hk : k ≤ 2*N) :
    Real.log (Real.log (k:ℝ))/(Real.log k)^(1/80:ℝ) ≤
      2*(Real.log (Real.log (N:ℝ))/(Real.log N)^(1/80:ℝ)) := by
  obtain ⟨hlow,_,hu⟩ := Qc9 hN hL hLL hNk hk
  have hLN0 : 0 < Real.log (N:ℝ) := by linarith
  have hlpow := Real.rpow_le_rpow hLN0.le hlow (show (0:ℝ)≤1/80 by norm_num)
  calc
    _ ≤ (2*Real.log (Real.log (N:ℝ)))/(Real.log k)^(1/80:ℝ) :=
      div_le_div_of_nonneg_right hu (by positivity)
    _ ≤ (2*Real.log (Real.log (N:ℝ)))/(Real.log N)^(1/80:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlpow
    _ = _ := by ring
def NoEstimate : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0< a → 0< b → F (a*b)=F a*F b) → OneBounded F →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 1 < Real.log P → 1 ≤ Real.log Q →
        2 ≤ Qad P Q (1/100) →
      ∀ J : ℕ, 1 ≤ J →
        200*Real.log (Real.log N)+1 ≤ Real.log (mrtBandLower P Q J) →
        mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log N)) →
      ∀ X : ℕ, N ≤ 2*X → X ≤ N^3 →
      ∀ M : ℝ, 0 ≤ M →
        (∀ v : ℝ, |v| ≤ (N:ℝ)/2 → M ≤ squaredDistance F (Qa4 v) X) →
      (∫ t in Qbs P Q J N F ∩ Set.Ioc (-((N:ℝ)/4)) ((N:ℝ)/4),
        ‖Qaa (Qah (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N t‖^2) ≤
        C*(Real.exp (-4*M/5)+
          Real.log (Real.log N)/(Real.log N)^(1/80:ℝ))
theorem Qcg
    (hep : NoEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0< a → 0< b → F (a*b)=F a*F b) → OneBounded F →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 1 < Real.log P → 1 ≤ Real.log Q →
        2 ≤ Qad P Q (1/100) →
      ∀ J : ℕ, 1 ≤ J →
      (∀ k ∈ ({N,2*N}:Finset ℕ),
        200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log k))) →
      ∀ X : ℕ, N ≤ X → X ≤ N^3 →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u:ℝ, |u| ≤ X → M ≤ squaredDistance F (Qa4 u) X) →
      ∀ k ∈ ({N,2*N}:Finset ℕ), ∀ v:ℝ, 0 ≤ v → v ≤ (k:ℝ)/4 →
      (∫ t in Set.Ioc (-v) v ∩ mrtNoSmallBand (Qar P Q (1/100))
          (Qap
            (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F P Q (1/100))
          (Qaq P Q (1/100)) J,
        ‖Qaa (Qah (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) k t‖^2) ≤
        C*(Real.exp (-4*M/5)+
          Real.log (Real.log N)/(Real.log N)^(1/80:ℝ))*(v/k+1) := by
  obtain ⟨C,hC,henergy⟩ := hep
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp henergy
  refine ⟨2*C,by positivity,?_⟩
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop 2,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (1:ℝ))]
    with N hNN hN2 hL hLL
  intro F hF1 hFm hFb P Q hP hPQ hlogP hQ hres J hJ hband X hNX hXN M hM hd k hk v hv hvk
  have hNk : N ≤ k := by simp only [mem_insert,mem_singleton] at hk; omega
  have hkN : k ≤ 2*N := by simp only [mem_insert,mem_singleton] at hk; omega
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0< k by omega)
  obtain ⟨hlo,hu⟩ := hband k hk
  have he := hN₀ k (hNN.trans hNk) F hF1 hFm hFb P Q hP hPQ hlogP hQ hres J hJ hlo hu
    X (by omega) (hXN.trans (by gcongr)) M hM
    (fun u hu => hd u (hu.trans (by
      have hh : (k:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hkN
      have hNXr : (N:ℝ) ≤ X := by exact_mod_cast hNX
      linarith)))
  let B := Qah (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F
  let G := fun t:ℝ => ‖Qaa B k t‖^2
  let E := Set.Ioc (-v) v ∩ mrtNoSmallBand (Qar P Q (1/100))
    (Qap
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F P Q (1/100))
    (Qaq P Q (1/100)) J
  let E₀ := Qbs P Q J k F ∩ Set.Ioc (-((k:ℝ)/4)) ((k:ℝ)/4)
  have hsub : E ⊆ E₀ := by
    intro t ht
    refine ⟨⟨⟨?_,?_⟩,ht.2⟩,⟨?_,?_⟩⟩ <;> linarith [ht.1.1,ht.1.2]
  have hGc : Continuous G := (Qal _ _ _).norm.pow 2
  have hGi : IntegrableOn G E₀ := by
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -(k:ℝ)≤ k)).mp
      (hGc.intervalIntegrable (-(k:ℝ)) k)).mono_set
    exact fun _ ht => ht.1.1
  have htrunc : (∫ t in E,G t) ≤ ∫ t in E₀,G t :=
    setIntegral_mono_set hGi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hsub)
  have hδ := Qcf hN2 hL hLL hNk hkN
  let R := Real.exp (-4*M/5)
  let δ := Real.log (Real.log N)/(Real.log N)^(1/80:ℝ)
  have hR : 0 ≤ R := (Real.exp_pos _).le
  have hδ0 : 0 ≤ δ := div_nonneg (zero_le_one.trans hLL) (by positivity)
  have hb : (∫ t in E,G t) ≤ (2*C)*(R+δ) := by
    apply htrunc.trans (he.trans ?_)
    dsimp only [R,δ] at ⊢
    nlinarith [mul_le_mul_of_nonneg_left hδ hC.le, mul_nonneg hC.le hR]
  change (∫ t in E,G t) ≤ _
  apply hb.trans
  change (2*C)*(R+δ) ≤ (2*C)*(R+δ)*(v/k+1)
  exact le_mul_of_one_le_right (by positivity) (by
    have hh : 0 ≤ v/(k:ℝ) := div_nonneg hv hk0.le
    linarith)
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory FourierTransform
open scoped SchwartzMap
theorem Qds {f : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2) (hF₂ : MemLp (𝓕 f) 2) :
    𝓕 hf₂.toLp = hF₂.toLp := by
  apply (LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (E := ℝ) (μ := volume) (p := 2)))
  change Lp.toTemperedDistribution (𝓕 hf₂.toLp) =
    Lp.toTemperedDistribution hF₂.toLp
  rw [← Lp.fourier_toTemperedDistribution_eq]
  ext g
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ x : ℝ, (𝓕 g) x • f x := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x : ℝ, g x • (𝓕 f) x := by
      simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner g.integrable hf)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hF₂.coeFn_toLp] with x hx
      rw [hx]
lemma Qb9 {f : ℝ → ℂ} (hf₂ : MemLp f 2) :
    ‖hf₂.toLp‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf₂.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]
theorem mrt_plancherel {f : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2) (hF₂ : MemLp (𝓕 f) 2) :
    (∫ x : ℝ, ‖𝓕 f x‖ ^ 2) = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  rw [← Qb9 hF₂, ← Qds hf hf₂ hF₂,
    Lp.norm_fourier_eq, Qb9 hf₂]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def mrtIntervalSum (S : Finset ℕ) (a : ℕ → ℂ) (x h : ℝ) : ℂ :=
  ∑ n ∈ S, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0
lemma QdH (S : Finset ℕ) (a : ℕ → ℂ) {x h w : ℝ}
    (hh : 0 ≤ h) (hw : h ≤ w) :
    mrtIntervalSum S a x w =
      mrtIntervalSum S a x h + mrtIntervalSum S a (x + h) (w - h) := by
  unfold mrtIntervalSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  have he : x + h + (w - h) = x + w := by ring
  rw [he]
  by_cases hx : x < (n : ℝ)
  · by_cases hh' : (n : ℝ) ≤ x + h
    · have hw' : (n : ℝ) ≤ x + w := hh'.trans (by linarith)
      have hn : ¬x + h < (n : ℝ) := not_lt.mpr hh'
      simp [hx, hh', hw', hn]
    · have hn : x + h < (n : ℝ) := lt_of_not_ge hh'
      simp [hx, hh', hn]
  · have hn : ¬x + h < (n : ℝ) := by intro hn; exact hx (by linarith)
    simp [hx, hn]
lemma QdG (S : Finset ℕ) (a : ℕ → ℂ) {x h w : ℝ}
    (hh : 0 ≤ h) (hw : h ≤ w) :
    mrtIntervalSum S a x w - mrtIntervalSum S a (x + h) (w - h) =
      mrtIntervalSum S a x h := by
  rw [QdH S a hh hw]
  abel
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory FourierTransform Set
open scoped ENNReal
noncomputable def Qan (b a y : ℝ) : ℂ :=
  (Ico (b - a) b).indicator (fun y => (Real.exp (-y) : ℂ)) y
noncomputable def Qam (a t : ℝ) : ℂ :=
  (Complex.exp (((1 : ℂ) + (t : ℂ) * I) * a) - 1) / ((1 : ℂ) + (t : ℂ) * I)
lemma Qbx (b a : ℝ) (p : ℝ≥0∞) :
    MemLp (Qan b a) p := by
  have hs : volume (Ico (b - a) b) ≠ ⊤ :=
    ne_of_lt ((measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top)
  have hh := memLp_indicator_const p measurableSet_Ico (Real.exp (a - b)) (Or.inr hs)
  apply hh.mono'
  · exact (Continuous.aestronglyMeasurable (by fun_prop :
      Continuous (fun y : ℝ => (Real.exp (-y) : ℂ)))).indicator measurableSet_Ico
  · filter_upwards with y
    by_cases hy : y ∈ Ico (b - a) b
    · simp only [Qan, indicator_of_mem hy, norm_real, Real.norm_eq_abs,
        Real.abs_exp]
      exact Real.exp_le_exp.mpr (by linarith [hy.1])
    · simp [Qan, hy]
lemma Qa7 (b a : ℝ) : Integrable (Qan b a) :=
  (memLp_one_iff_integrable).mp (Qbx b a 1)
lemma Qbj (t : ℝ) : (1 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh
theorem Qbi (b : ℝ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    𝓕 (Qan b a) t =
      Complex.exp (-((1 : ℂ) + (2 * Real.pi * t : ℝ) * I) * b) *
        Qam a (2 * Real.pi * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let d : ℂ := 1 + (2 * Real.pi * t : ℝ) * I
  have hd : d ≠ 0 := Qbj _
  have he : (fun y : ℝ =>
      Complex.exp ((-2 * Real.pi * y * t : ℝ) * I) • Qan b a y) =
      (Ico (b - a) b).indicator (fun y => Complex.exp (-d * y)) := by
    funext y
    by_cases hy : y ∈ Ico (b - a) b
    · simp only [Qan, indicator_of_mem hy, smul_eq_mul,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp [d]
      push_cast
      ring
    · simp [Qan, hy]
  rw [he, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show b - a ≤ b by linarith),
    integral_exp_mul_complex (neg_ne_zero.mpr hd)]
  have hex : -d * ((b - a : ℝ) : ℂ) = -d * b + d * a := by push_cast; ring
  rw [hex, Complex.exp_add]
  change (Complex.exp (-d * b) - Complex.exp (-d * b) * Complex.exp (d * a)) / -d =
    Complex.exp (-d * b) * ((Complex.exp (d * a) - 1) / d)
  field_simp
  ring
lemma Qeg {n : ℕ} (hn : 0 < n) (a y : ℝ) :
    y ∈ Ico (Real.log (n : ℝ) - a) (Real.log (n : ℝ)) ↔
      Real.exp y < n ∧ (n : ℝ) ≤ Real.exp a * Real.exp y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hhi : Real.exp y < n ↔ y < Real.log (n : ℝ) := by
    nth_rewrite 1 [← Real.exp_log hn0]
    exact Real.exp_lt_exp
  have hlo : (n : ℝ) ≤ Real.exp a * Real.exp y ↔ Real.log (n : ℝ) - a ≤ y := by
    rw [← Real.exp_add]
    nth_rewrite 1 [← Real.exp_log hn0]
    rw [Real.exp_le_exp]
    constructor <;> intro h <;> linarith
  simp only [mem_Ico, hhi, hlo, and_comm]
noncomputable def mrtLogWindow (S : Finset ℕ) (a : ℕ → ℂ) (v y : ℝ) : ℂ :=
  ∑ n ∈ S, a n * Qan (Real.log (n : ℝ)) v y
theorem Qec (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) (v y : ℝ) :
    mrtLogWindow S a v y = (Real.exp (-y) : ℂ) *
      mrtIntervalSum S a (Real.exp y) ((Real.exp v - 1) * Real.exp y) := by
  have he : Real.exp y + (Real.exp v - 1) * Real.exp y = Real.exp v * Real.exp y := by ring
  simp only [mrtLogWindow, mrtIntervalSum, Finset.mul_sum, he]
  apply Finset.sum_congr rfl
  intro n hnS
  have hm := Qeg (hn n hnS) v y
  by_cases hy : y ∈ Ico (Real.log (n : ℝ) - v) (Real.log (n : ℝ))
  · have hi := hm.mp hy
    simp only [Qan, indicator_of_mem hy, if_pos hi]
    ring
  · have hi : ¬(Real.exp y < n ∧ (n : ℝ) ≤ Real.exp v * Real.exp y) :=
      fun h => hy (hm.mpr h)
    simp only [Qan, indicator_of_notMem hy, if_neg hi, mul_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory FourierTransform
lemma Qcu (a : ℝ) : Continuous (Qam a) := by
  unfold Qam
  apply Continuous.div
  · fun_prop
  · fun_prop
  · exact Qbj
lemma Qbq (a t : ℝ) :
    ‖Qam a t‖ ^ 2 ≤ (Real.exp a + 1) ^ 2 / (1 + t ^ 2) := by
  have hn : ‖Complex.exp (((1 : ℂ) + (t : ℂ) * I) * a) - 1‖ ≤ Real.exp a + 1 := by
    apply (norm_sub_le _ _).trans
    simp [Complex.norm_exp, mul_re]
  have hd : ‖(1 : ℂ) + (t : ℂ) * I‖ ^ 2 = 1 + t ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  unfold Qam
  rw [norm_div, div_pow, hd]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by positivity)
lemma Qd7 (b : ℝ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    ‖𝓕 (Qan b a) t‖ ^ 2 =
      Real.exp (-b) ^ 2 * ‖Qam a (2 * Real.pi * t)‖ ^ 2 := by
  rw [Qbi b ha, norm_mul, mul_pow]
  congr 1
  rw [Complex.norm_exp]
  congr 2
  simp
lemma Qd6 (b : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    MemLp (𝓕 (Qan b a)) 2 := by
  have hc : Continuous (𝓕 (Qan b a)) := by
    convert! (Continuous.mul
      (show Continuous (fun t : ℝ =>
        Complex.exp (-((1 : ℂ) + (2 * Real.pi * t : ℝ) * I) * b)) by fun_prop)
      ((Qcu a).comp (by fun_prop :
        Continuous (fun t : ℝ => 2 * Real.pi * t)))) using 1
    ext t
    exact Qbi b ha t
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hm := (integrable_inv_one_add_sq.comp_mul_left'
    (show (2 : ℝ) * Real.pi ≠ 0 by positivity)).const_mul
      (Real.exp (-b) ^ 2 * (Real.exp a + 1) ^ 2)
  apply hm.mono' (hc.norm.pow 2).aestronglyMeasurable
  filter_upwards with t
  simp only [Pi.pow_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Qd7 b ha]
  have hh := mul_le_mul_of_nonneg_left (Qbq a (2 * Real.pi * t))
    (sq_nonneg (Real.exp (-b)))
  convert! hh using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory FourierTransform Finset
lemma QbJ {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ S, Integrable (f i)) (t : ℝ) :
    𝓕 (fun x => ∑ i ∈ S, f i x) t = ∑ i ∈ S, 𝓕 (f i) t := by
  simp only [Real.fourier_eq, smul_sum]
  apply integral_finsetSum
  intro i hi
  exact (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
    (show Continuous (fun p : ℝ × ℝ => (innerₗ ℝ p.1) p.2) from continuous_inner) t).mpr
      (hf i hi)
lemma QbI (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    𝓕 (fun x => c * f x) t = c * 𝓕 f t := by
  simpa only [Pi.smul_apply, smul_eq_mul] using! congrFun
    (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ ℝ) f c) t
noncomputable def mrtLogDirichlet (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, a n * Complex.exp (-((1 : ℂ) + (t : ℂ) * I) * Real.log (n : ℝ))
lemma Qeb (S : Finset ℕ) (a : ℕ → ℂ) (v : ℝ) :
    Integrable (mrtLogWindow S a v) :=
  integrable_finsetSum S (fun n _ =>
    (Qa7 (Real.log (n : ℝ)) v).const_mul (a n))
lemma QbV (S : Finset ℕ) (a : ℕ → ℂ) (v : ℝ) :
    MemLp (mrtLogWindow S a v) 2 :=
  memLp_finsetSum S (fun n _ =>
    (Qbx (Real.log (n : ℝ)) v 2).const_mul (a n))
theorem Qei (S : Finset ℕ) (a : ℕ → ℂ)
    {v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    𝓕 (mrtLogWindow S a v) t =
      Qam v (2 * Real.pi * t) * mrtLogDirichlet S a (2 * Real.pi * t) := by
  change 𝓕 (fun y => ∑ n ∈ S, a n * Qan (Real.log (n : ℝ)) v y) t = _
  rw [QbJ S _ (fun n _ =>
    (Qa7 (Real.log (n : ℝ)) v).const_mul (a n))]
  simp only [QbI, Qbi _ hv,
    mrtLogDirichlet, mul_sum]
  apply sum_congr rfl
  intro n _
  ring
lemma Qea (S : Finset ℕ) (a : ℕ → ℂ)
    {v : ℝ} (hv : 0 ≤ v) : MemLp (𝓕 (mrtLogWindow S a v)) 2 := by
  have hh := memLp_finsetSum S (fun n _ =>
    (Qd6 (Real.log (n : ℝ)) hv).const_mul (a n))
  convert! hh using 1
  ext t
  change 𝓕 (fun y => ∑ n ∈ S, a n * Qan (Real.log (n : ℝ)) v y) t = _
  rw [QbJ S _ (fun n _ =>
    (Qa7 (Real.log (n : ℝ)) v).const_mul (a n))]
  simp only [QbI]
theorem Qeh (S : Finset ℕ) (a : ℕ → ℂ)
    {v : ℝ} (hv : 0 ≤ v) :
    (∫ y : ℝ, ‖mrtLogWindow S a v y‖ ^ 2) =
      ∫ t : ℝ, ‖Qam v (2 * Real.pi * t) *
        mrtLogDirichlet S a (2 * Real.pi * t)‖ ^ 2 := by
  have hh := (mrt_plancherel (Qeb S a v)
    (QbV S a v) (Qea S a hv)).symm
  simpa only [Qei S a hv] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Set
lemma QfA (a t : ℝ) :
    Qam a t =
      ∫ y in (0 : ℝ)..a, Complex.exp (((1 : ℂ) + (t : ℂ) * I) * y) := by
  rw [integral_exp_mul_complex (Qbj t)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Qam]
lemma QfB {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    ‖Qam a t‖ ≤ a * Real.exp a := by
  rw [QfA]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := a) (C := Real.exp a)
    (f := fun y : ℝ => Complex.exp (((1 : ℂ) + (t : ℂ) * I) * y)) (fun y hy => ?_)
  · simpa only [sub_zero, abs_of_nonneg ha, mul_comm] using hh
  · rw [uIoc_of_le ha] at hy
    have he : ‖Complex.exp (((1 : ℂ) + (t : ℂ) * I) * y)‖ = Real.exp y := by
      rw [Complex.norm_exp]
      simp
    rw [he]
    exact Real.exp_le_exp.mpr hy.2
theorem Qfa {u : ℝ} (hu : 0 ≤ u) (hu3 : u ≤ 3) (t : ℝ) :
    ‖Qam (Real.log (1 + u)) t‖ ^ 2 ≤
      min (16 * u ^ 2) (25 / (1 + t ^ 2)) := by
  have hu0 : 0 < 1 + u := by linarith
  have hlog : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have hlogu : Real.log (1 + u) ≤ u := by
    have hh := Real.log_le_sub_one_of_pos hu0
    linarith
  have hsmall : ‖Qam (Real.log (1 + u)) t‖ ≤ 4 * u := by
    apply (QfB hlog t).trans
    rw [Real.exp_log hu0]
    nlinarith [mul_le_mul_of_nonneg_right hlogu hu0.le]
  have hlarge := Qbq (Real.log (1 + u)) t
  rw [Real.exp_log hu0] at hlarge
  apply le_min
  · have hh := pow_le_pow_left₀ (norm_nonneg _) hsmall 2
    nlinarith
  · apply hlarge.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
theorem Qd8 (S : Finset ℕ) (a : ℕ → ℂ)
    {v : ℝ} (hv : 0 ≤ v) :
    (∫ y : ℝ, ‖mrtLogWindow S a v y‖ ^ 2) =
      (2 * Real.pi)⁻¹ *
        ∫ t : ℝ, ‖Qam v t * mrtLogDirichlet S a t‖ ^ 2 := by
  rw [Qeh S a hv]
  simpa only [abs_of_pos (inv_pos.mpr (show (0 : ℝ) < 2 * Real.pi by positivity)),
    smul_eq_mul] using Measure.integral_comp_mul_left
      (fun t : ℝ => ‖Qam v t * mrtLogDirichlet S a t‖ ^ 2)
      (2 * Real.pi)
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Finset Set
open scoped Classical
lemma QbN {α : Type*} [MeasurableSpace α]
    (S : Finset ℕ) (a : ℕ → ℂ) {x h : α → ℝ}
    (hx : Measurable x) (hh : Measurable h) :
    Measurable (fun t => mrtIntervalSum S a (x t) (h t)) := by
  apply Finset.measurable_sum
  intro n _
  exact Measurable.ite
    ((measurableSet_lt hx measurable_const).inter
      (measurableSet_le measurable_const (hx.add hh)))
    measurable_const measurable_const
lemma QbO (S : Finset ℕ) (a : ℕ → ℂ) (x h : ℝ) :
    ‖mrtIntervalSum S a x h‖ ≤ ∑ n ∈ S, ‖a n‖ := by
  unfold mrtIntervalSum
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using (norm_nonneg (a n))
lemma QbQ {α : Type*} [MeasurableSpace α]
    (S : Finset ℕ) (a : ℕ → ℂ) {μ : Measure α} {s : Set α}
    (hs : μ s ≠ ⊤) {x h : α → ℝ} (hx : Measurable x) (hh : Measurable h) :
    IntegrableOn (fun t => ‖mrtIntervalSum S a (x t) (h t)‖ ^ 2) s μ := by
  apply Measure.integrableOn_of_bounded hs
    (((QbN S a hx hh).norm.pow_const 2).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (QbO S a (x t) (h t)) 2
lemma QaK (S : Finset ℕ) (a : ℕ → ℂ)
    {x h : ℝ → ℝ} (hx : Measurable x) (hh : Measurable h) (b c : ℝ) :
    IntervalIntegrable (fun t => ‖mrtIntervalSum S a (x t) (h t)‖ ^ 2)
      volume b c := by
  rw [intervalIntegrable_iff]
  apply QbQ S a _ hx hh
  exact measure_Ioc_lt_top.ne
lemma QdJ (S : Finset ℕ) (a : ℕ → ℂ) {x h w : ℝ}
    (hh : 0 ≤ h) (hw : h ≤ w) :
    ‖mrtIntervalSum S a x h‖ ^ 2 ≤
      2 * ‖mrtIntervalSum S a x w‖ ^ 2 +
        2 * ‖mrtIntervalSum S a (x + h) (w - h)‖ ^ 2 := by
  rw [← QdG S a hh hw]
  have hn := norm_sub_le (mrtIntervalSum S a x w)
    (mrtIntervalSum S a (x + h) (w - h))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (‖mrtIntervalSum S a x w‖ -
    ‖mrtIntervalSum S a (x + h) (w - h)‖)]
theorem QdF (S : Finset ℕ) (a : ℕ → ℂ)
    (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖mrtIntervalSum S a x h‖ ^ 2 ≤ h⁻¹ *
      ((∫ w in h..3 * h, ‖mrtIntervalSum S a x w‖ ^ 2) +
        ∫ w in h..3 * h, ‖mrtIntervalSum S a (x + h) (w - h)‖ ^ 2) := by
  have hi₁ := QaK S a (x := fun _ => x) (h := id)
    measurable_const measurable_id h (3 * h)
  have hi₂ := QaK S a
    (x := fun _ => x+h) (h := fun w => w-h)
    measurable_const (measurable_id.sub measurable_const) h (3 * h)
  have hm := intervalIntegral.integral_mono_on (show h ≤ 3 * h by linarith)
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => ‖mrtIntervalSum S a x h‖ ^ 2) volume h (3 * h))
    ((hi₁.const_mul 2).add (hi₂.const_mul 2))
    (fun w hw => QdJ S a hh.le hw.1)
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hi₁.const_mul 2) (hi₂.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  simp only [smul_eq_mul, id_eq] at hm
  apply (le_inv_mul_iff₀ hh).mpr
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Finset Set
open scoped Classical
lemma QdI (S : Finset ℕ) (a : ℕ → ℂ)
    (b c d e : ℝ) :
    Integrable (fun z : ℝ × ℝ => ‖mrtIntervalSum S a z.1 z.2‖ ^ 2)
      ((volume.restrict (Ioc b c)).prod (volume.restrict (Ioc d e))) := by
  apply integrableOn_univ.mp
  exact QbQ S a (measure_ne_top _ _)
    measurable_fst measurable_snd
lemma QbP (S : Finset ℕ) (a : ℕ → ℂ)
    (b c : ℝ) {d e : ℝ} (hde : d ≤ e) :
    IntervalIntegrable (fun x => ∫ w in d..e, ‖mrtIntervalSum S a x w‖ ^ 2)
      volume b c := by
  rw [intervalIntegrable_iff]
  simp_rw [intervalIntegral.integral_of_le hde]
  exact (QdI S a (min b c) (max b c) d e).integral_prod_left
theorem Qcz (S : Finset ℕ) (a : ℕ → ℂ)
    {N h : ℝ} (hN : 0 < N) (hh : 0 < h) (hhN : h ≤ N) :
    (∫ x in N..2 * N, ‖mrtIntervalSum S a x h‖ ^ 2) ≤
      (2 / h) * ∫ x in N..3 * N, ∫ w in 0..3 * h,
        ‖mrtIntervalSum S a x w‖ ^ 2 := by
  let A : ℝ → ℝ := fun x => ∫ w in 0..3 * h, ‖mrtIntervalSum S a x w‖ ^ 2
  have hAi (b c : ℝ) : IntervalIntegrable A volume b c :=
    QbP S a b c (by positivity)
  have hApos (x : ℝ) : 0 ≤ A x :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
  have hp (x : ℝ) : ‖mrtIntervalSum S a x h‖ ^ 2 ≤ h⁻¹ * (A x + A (x + h)) := by
    apply (QdF S a x hh).trans
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
    apply add_le_add
    · exact intervalIntegral.integral_mono_interval hh.le (by linarith) le_rfl
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (QaK S a measurable_const measurable_id 0 (3*h))
    · rw [show (∫ w in h..3*h, ‖mrtIntervalSum S a (x+h) (w-h)‖ ^ 2) =
          ∫ w in 0..2*h, ‖mrtIntervalSum S a (x+h) w‖ ^ 2 by
          have he : 3*h-h = 2*h := by ring
          simpa only [sub_self, he] using intervalIntegral.integral_comp_sub_right
            (a := h) (b := 3*h)
            (fun w => ‖mrtIntervalSum S a (x+h) w‖ ^ 2) h]
      exact intervalIntegral.integral_mono_interval le_rfl (by positivity) (by linarith)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (QaK S a measurable_const measurable_id 0 (3*h))
  have hshift : (∫ x in N..2*N, A (x+h)) = ∫ x in N+h..2*N+h, A x := by
    exact intervalIntegral.integral_comp_add_right A h
  have hshiftI : IntervalIntegrable (fun x => A (x+h)) volume N (2*N) := by
    simpa only [add_sub_cancel_right] using (hAi (N+h) (2*N+h)).comp_add_right h
  have hi := intervalIntegral.integral_mono_on (by linarith : N ≤ 2*N)
    (QaK S a measurable_id measurable_const N (2*N))
    (((hAi N (2*N)).add hshiftI).const_mul h⁻¹) (fun x _ => hp x)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (hAi N (2*N)) hshiftI, hshift] at hi
  have h₁ : (∫ x in N..2*N, A x) ≤ ∫ x in N..3*N, A x :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall hApos) (hAi N (3*N))
  have h₂ : (∫ x in N+h..2*N+h, A x) ≤ ∫ x in N..3*N, A x :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall hApos) (hAi N (3*N))
  calc
    _ ≤ h⁻¹ * ((∫ x in N..2*N, A x) + ∫ x in N+h..2*N+h, A x) := hi
    _ ≤ h⁻¹ * (2 * ∫ x in N..3*N, A x) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
      linarith
    _ = _ := by dsimp [A]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Finset Set
open scoped Classical
lemma Qef (S : Finset ℕ) (a : ℕ → ℂ) (v : ℝ) :
    Measurable (mrtLogWindow S a v) := by
  apply Finset.measurable_sum
  intro n _
  apply measurable_const.mul
  exact (show Measurable (fun y : ℝ => (Real.exp (-y) : ℂ)) by fun_prop).indicator
    measurableSet_Ico
lemma Qe7 (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    mrtIntervalSum S a x (x * u) =
      (x : ℂ) * mrtLogWindow S a (Real.log (1 + u)) (Real.log x) := by
  rw [Qec S hn a, Real.exp_neg,
    Real.exp_log hx, Real.exp_log (by linarith : 0 < 1 + u)]
  have he : ((1 + u) - 1) * x = x * u := by ring
  rw [he]
  have hc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp
lemma Qe8 (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    ‖mrtIntervalSum S a x (x * u)‖ ^ 2 =
      x ^ 2 * ‖mrtLogWindow S a (Real.log (1 + u)) (Real.log x)‖ ^ 2 := by
  rw [Qe7 S hn a hx hu, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hx, mul_pow]
lemma Qd5 {g : ℝ → ℝ} (hgm : Measurable g)
    (hgi : Integrable g) (hgn : ∀ y, 0 ≤ g y) {N : ℝ} (hN : 0 < N) :
    (∫ x in N..3 * N, x ^ 3 * g (Real.log x)) ≤
      (3 * N) ^ 4 * ∫ y : ℝ, g y := by
  let b : ℝ → ℝ := fun x => x⁻¹ * g (Real.log x)
  have hbi : IntegrableOn b (Ioi N) := by
    exact (integrableOn_comp_log_Ioi g hN).mpr hgi.integrableOn
  have hs : Ioc N (3*N) ⊆ Ioi N := fun x hx => hx.1
  have hbn : ∀ᵐ x ∂volume.restrict (Ioi N), 0 ≤ b x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (inv_nonneg.mpr (lt_trans hN hx).le) (hgn _)
  have hpoly (x : ℝ) (hx : x ∈ Ioc N (3*N)) :
      x ^ 3 * g (Real.log x) ≤ (3*N)^4 * b x := by
    have hx0 : 0 < x := lt_trans hN hx.1
    calc
      x ^ 3 * g (Real.log x) = x ^ 4 * b x := by
        dsimp [b]
        field_simp
      _ ≤ (3*N)^4 * b x := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hx0.le hx.2 4) (mul_nonneg (inv_nonneg.mpr hx0.le) (hgn _))
  have hdom : IntegrableOn (fun x => (3*N)^4 * b x) (Ioc N (3*N)) :=
    (hbi.mono_set hs).const_mul _
  have hleft : IntegrableOn (fun x => x^3 * g (Real.log x)) (Ioc N (3*N)) := by
    apply hdom.mono' (((measurable_id.pow_const 3).mul
      (hgm.comp Real.measurable_log)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change ‖x^3 * g (Real.log x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pow_nonneg (lt_trans hN hx.1).le _) (hgn _))]
    exact hpoly x hx
  rw [intervalIntegral.integral_of_le (by linarith : N ≤ 3*N)]
  calc
    _ ≤ ∫ x in Ioc N (3*N), (3*N)^4 * b x :=
      setIntegral_mono_on hleft hdom measurableSet_Ioc hpoly
    _ = (3*N)^4 * ∫ x in Ioc N (3*N), b x := integral_const_mul _ _
    _ ≤ (3*N)^4 * ∫ x in Ioi N, b x := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hbi hbn (Filter.Eventually.of_forall (fun _ hx => hs hx))) (by positivity)
    _ ≤ _ := by
      rw [show (∫ x in Ioi N, b x) = ∫ y in Ioi (Real.log N), g y by
        exact integral_comp_log_Ioi g hN]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hgi (Filter.Eventually.of_forall hgn)) (by positivity)
theorem Qe9 (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) {N u : ℝ} (hN : 0 < N) (hu : 0 ≤ u) :
    (∫ x in N..3*N, x * ‖mrtIntervalSum S a x (x*u)‖ ^ 2) ≤
      (3*N)^4 * ∫ y : ℝ, ‖mrtLogWindow S a (Real.log (1+u)) y‖ ^ 2 := by
  calc
    _ = ∫ x in N..3*N,
        x^3 * ‖mrtLogWindow S a (Real.log (1+u)) (Real.log x)‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      change x * ‖mrtIntervalSum S a x (x*u)‖ ^ 2 = _
      rw [uIcc_of_le (by linarith : N ≤ 3*N)] at hx
      rw [Qe8 S hn a (lt_of_lt_of_le hN hx.1) hu]
      ring
    _ ≤ _ := Qd5
      ((Qef S a _).norm.pow_const 2)
      ((QbV S a _).integrable_norm_pow (by norm_num))
      (fun _ => sq_nonneg _) hN
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Finset Set
open scoped Classical
noncomputable def mrtWindowKernel (r t : ℝ) : ℝ :=
  min (16 * r^2) (25 / (1+t^2))
lemma QaX (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖mrtLogDirichlet S a t‖ ≤
      ∑ n ∈ S, ‖a n‖ * Real.exp (-Real.log (n:ℝ)) := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  rw [norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.one_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, mul_one, neg_one_mul, le_refl]
lemma Qcc (S : Finset ℕ) (a : ℕ → ℂ) (r : ℝ) :
    Integrable (fun t => mrtWindowKernel r t * ‖mrtLogDirichlet S a t‖^2) := by
  let C := ∑ n ∈ S, ‖a n‖ * Real.exp (-Real.log (n:ℝ))
  have hm : Measurable (fun t => mrtWindowKernel r t * ‖mrtLogDirichlet S a t‖^2) := by
    unfold mrtWindowKernel mrtLogDirichlet
    fun_prop
  apply (integrable_inv_one_add_sq.const_mul (25*C^2)).mono' hm.aestronglyMeasurable
  filter_upwards with t
  have hn : 0 ≤ mrtWindowKernel r t := le_min (by positivity) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (sq_nonneg _))]
  have hC : ‖mrtLogDirichlet S a t‖^2 ≤ C^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (QaX S a t) 2
  calc
    _ ≤ (25/(1+t^2))*C^2 := mul_le_mul (min_le_right _ _) hC (sq_nonneg _)
      (by positivity)
    _ = _ := by ring
lemma Qfz (S : Finset ℕ) (a : ℕ → ℂ) (v : ℝ) :
    Integrable (fun t => ‖Qam v t * mrtLogDirichlet S a t‖^2) := by
  let C := ∑ n ∈ S, ‖a n‖ * Real.exp (-Real.log (n:ℝ))
  have hm : Measurable (fun t => ‖Qam v t * mrtLogDirichlet S a t‖^2) := by
    unfold Qam mrtLogDirichlet
    fun_prop
  apply (integrable_inv_one_add_sq.const_mul ((Real.exp v+1)^2*C^2)).mono'
    hm.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
  have hC : ‖mrtLogDirichlet S a t‖^2 ≤ C^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (QaX S a t) 2
  calc
    _ ≤ ((Real.exp v+1)^2/(1+t^2))*C^2 :=
      mul_le_mul (Qbq v t) hC (sq_nonneg _) (by positivity)
    _ = _ := by ring
theorem QbW (S : Finset ℕ) (a : ℕ → ℂ)
    {u r : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) (hr : r ≤ 3) :
    (∫ y : ℝ, ‖mrtLogWindow S a (Real.log (1+u)) y‖^2) ≤
      (2*Real.pi)⁻¹ *
        ∫ t : ℝ, mrtWindowKernel r t * ‖mrtLogDirichlet S a t‖^2 := by
  rw [Qd8 S a (Real.log_nonneg (by linarith))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono (Qfz S a _)
    (Qcc S a r)
  intro t
  change ‖Qam (Real.log (1+u)) t * mrtLogDirichlet S a t‖^2 ≤ _
  rw [norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (Qfa hu (hur.trans hr) t).trans
  exact min_le_min (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hu hur 2) (by norm_num)) le_rfl
lemma Qed (S : Finset ℕ) (a : ℕ → ℂ) :
    Measurable (fun z : ℝ × ℝ => mrtLogWindow S a (Real.log (1+z.1)) z.2) := by
  apply Finset.measurable_sum
  intro n _
  apply measurable_const.mul
  unfold Qan
  simp only [indicator_apply]
  apply Measurable.ite _ (by fun_prop) measurable_const
  exact (measurableSet_le (by fun_prop) measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_const)
lemma Qd9 (S : Finset ℕ) (a : ℕ → ℂ) :
    Measurable (fun u : ℝ => ∫ y : ℝ, ‖mrtLogWindow S a (Real.log (1+u)) y‖^2) := by
  exact ((Qed S a).norm.pow_const 2).stronglyMeasurable
    |>.integral_prod_right' |>.measurable
lemma QbU (S : Finset ℕ) (a : ℕ → ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 3) :
    IntervalIntegrable
      (fun u => ∫ y : ℝ, ‖mrtLogWindow S a (Real.log (1+u)) y‖^2) volume 0 r := by
  let C := (2*Real.pi)⁻¹ *
    ∫ t : ℝ, mrtWindowKernel r t * ‖mrtLogDirichlet S a t‖^2
  rw [intervalIntegrable_iff, uIoc_of_le hr0]
  apply Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
    (Qd9 S a).aestronglyMeasurable (M := C)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact QbW S a hu.1.le hu.2 hr3
theorem Qee (S : Finset ℕ) (a : ℕ → ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 3) :
    (∫ u in 0..r, ∫ y : ℝ, ‖mrtLogWindow S a (Real.log (1+u)) y‖^2) ≤
      r * (2*Real.pi)⁻¹ *
        ∫ t : ℝ, mrtWindowKernel r t * ‖mrtLogDirichlet S a t‖^2 := by
  have hb := intervalIntegral.integral_mono_on hr0
    (QbU S a hr0 hr3) intervalIntegrable_const
    (fun u hu => QbW S a hu.1 hu.2 hr3)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Finset Set
open scoped Classical
private lemma QfD (S : Finset ℕ) (a : ℕ → ℂ)
    {N : ℝ} (hN : 0 < N) (r : ℝ) :
    Integrable (fun z : ℝ × ℝ => z.1 * ‖mrtIntervalSum S a z.1 (z.1*z.2)‖^2)
      ((volume.restrict (Ioc N (3*N))).prod (volume.restrict (Ioc 0 r))) := by
  rw [Measure.prod_restrict]
  apply Measure.integrableOn_of_bounded
    (by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne)
    (by
      exact (measurable_fst.mul
        ((QbN S a measurable_fst
          (measurable_fst.mul measurable_snd)).norm.pow_const 2)).aestronglyMeasurable)
    (M := 3*N*(∑ n ∈ S, ‖a n‖)^2)
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
  have hx : 0 < z.1 := lt_trans hN hz.1.1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.le (sq_nonneg _))]
  exact mul_le_mul hz.1.2
    (pow_le_pow_left₀ (norm_nonneg _) (QbO S a _ _) 2)
    (sq_nonneg _) (by positivity)
private lemma QfE (S : Finset ℕ) (a : ℕ → ℂ)
    {x H r : ℝ} (hH : 0 ≤ H) (hHr : H ≤ x*r) :
    (∫ w in 0..H, ‖mrtIntervalSum S a x w‖^2) ≤
      ∫ u in 0..r, x * ‖mrtIntervalSum S a x (x*u)‖^2 := by
  calc
    _ ≤ ∫ w in 0..x*r, ‖mrtIntervalSum S a x w‖^2 :=
      intervalIntegral.integral_mono_interval le_rfl hH hHr
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (QaK S a (x := fun _ => x) (h := id)
          measurable_const measurable_id _ _)
    _ = x * ∫ u in 0..r, ‖mrtIntervalSum S a x (x*u)‖^2 := by
      simpa only [mul_zero, smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_mul_left
          (a := 0) (b := r) (fun w => ‖mrtIntervalSum S a x w‖^2) x).symm
    _ = _ := (intervalIntegral.integral_const_mul _ _).symm
theorem Qdr (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) {N h : ℝ} (hN : 0 < N) (hh : 0 < h) (hhN : h ≤ N) :
    (∫ x in N..2*N, ‖mrtIntervalSum S a x h‖^2) ≤
      (162 * N^4 / h) *
        ∫ u in 0..(3*h/N), ∫ y : ℝ,
          ‖mrtLogWindow S a (Real.log (1+u)) y‖^2 := by
  let r : ℝ := 3*h/N
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr3 : r ≤ 3 := by dsimp [r]; apply (div_le_iff₀ hN).mpr; linarith
  have hi := QfD S a hN r
  have hleft : IntervalIntegrable
      (fun x => ∫ w in 0..3*h, ‖mrtIntervalSum S a x w‖^2) volume N (3*N) :=
    QbP S a _ _ (by positivity)
  have hright : IntervalIntegrable
      (fun x => ∫ u in 0..r, x * ‖mrtIntervalSum S a x (x*u)‖^2)
      volume N (3*N) := by
    rw [intervalIntegrable_iff, uIoc_of_le (by linarith : N ≤ 3*N)]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le hr0] using! hi.integral_prod_left
  have hres := intervalIntegral.integral_mono_on (by linarith : N ≤ 3*N)
    hleft hright (fun x hx => QfE S a
      (by positivity) (by
        dsimp [r]
        rw [← mul_div_assoc]
        apply (le_div_iff₀ hN).mpr
        have := mul_le_mul_of_nonneg_right hx.1 (show 0 ≤ 3*h by positivity)
        nlinarith))
  have hswap :
      (∫ x in N..3*N, ∫ u in 0..r, x * ‖mrtIntervalSum S a x (x*u)‖^2) =
      ∫ u in 0..r, ∫ x in N..3*N, x * ‖mrtIntervalSum S a x (x*u)‖^2 := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : N ≤ 3*N),
      intervalIntegral.integral_of_le hr0]
    exact integral_integral_swap hi
  have houter : IntervalIntegrable
      (fun u => ∫ x in N..3*N, x * ‖mrtIntervalSum S a x (x*u)‖^2)
      volume 0 r := by
    rw [intervalIntegrable_iff, uIoc_of_le hr0]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le (by linarith : N ≤ 3*N)] using!
      hi.integral_prod_right
  have hlog := intervalIntegral.integral_mono_on hr0 houter
    ((QbU S a hr0 hr3).const_mul ((3*N)^4))
    (fun u hu => Qe9 S hn a hN hu.1)
  rw [intervalIntegral.integral_const_mul] at hlog
  calc
    _ ≤ (2/h) * ∫ x in N..3*N, ∫ w in 0..3*h,
        ‖mrtIntervalSum S a x w‖^2 := Qcz S a hN hh hhN
    _ ≤ (2/h) * ∫ x in N..3*N, ∫ u in 0..r,
        x * ‖mrtIntervalSum S a x (x*u)‖^2 :=
      mul_le_mul_of_nonneg_left hres (by positivity)
    _ = (2/h) * ∫ u in 0..r, ∫ x in N..3*N,
        x * ‖mrtIntervalSum S a x (x*u)‖^2 := by rw [hswap]
    _ ≤ (2/h) * ((3*N)^4 * ∫ u in 0..r, ∫ y : ℝ,
        ‖mrtLogWindow S a (Real.log (1+u)) y‖^2) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by dsimp [r]; ring
theorem Qdq (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) {N h : ℝ} (hN : 0 < N) (hh : 0 < h) (hhN : h ≤ N) :
    (∫ x in N..2*N, ‖mrtIntervalSum S a x h‖^2) ≤
      (486 * N^3 / (2*Real.pi)) *
        ∫ t : ℝ, mrtWindowKernel (3*h/N) t * ‖mrtLogDirichlet S a t‖^2 := by
  have hr0 : 0 ≤ 3*h/N := by positivity
  have hr3 : 3*h/N ≤ 3 := by apply (div_le_iff₀ hN).mpr; linarith
  calc
    _ ≤ (162*N^4/h) * ∫ u in 0..(3*h/N), ∫ y : ℝ,
        ‖mrtLogWindow S a (Real.log (1+u)) y‖^2 :=
      Qdr S hn a hN hh hhN
    _ ≤ (162*N^4/h) * ((3*h/N)*(2*Real.pi)⁻¹ *
        ∫ t : ℝ, mrtWindowKernel (3*h/N) t * ‖mrtLogDirichlet S a t‖^2) :=
      mul_le_mul_of_nonneg_left (Qee S a hr0 hr3) (by positivity)
    _ = _ := by field_simp; ring
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Finset Set
open scoped Classical
noncomputable def mrtShortKernel (T t : ℝ) : ℝ :=
  min 1 (T^2/(1+t^2))
lemma Qbp (S : Finset ℕ) (a : ℕ → ℂ) (T : ℝ) :
    Integrable (fun t => mrtShortKernel T t * ‖mrtLogDirichlet S a t‖^2) := by
  let C := ∑ n ∈ S, ‖a n‖ * Real.exp (-Real.log (n:ℝ))
  have hm : Measurable (fun t => mrtShortKernel T t * ‖mrtLogDirichlet S a t‖^2) := by
    unfold mrtShortKernel mrtLogDirichlet
    fun_prop
  apply (integrable_inv_one_add_sq.const_mul (T^2*C^2)).mono' hm.aestronglyMeasurable
  filter_upwards with t
  have hn : 0 ≤ mrtShortKernel T t := le_min (by norm_num) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (sq_nonneg _))]
  calc
    _ ≤ (T^2/(1+t^2))*C^2 := mul_le_mul (min_le_right _ _)
      (pow_le_pow_left₀ (norm_nonneg _) (QaX S a t) 2)
      (sq_nonneg _) (by positivity)
    _ = _ := by ring
lemma Qfg {N h : ℝ} (hN : 0 < N) (hh : 0 < h) (t : ℝ) :
    (N/h)^2 * mrtWindowKernel (3*h/N) t ≤ 144 * mrtShortKernel (N/h) t := by
  have he : (N/h)^2 * (16*(3*h/N)^2) = 144 := by field_simp; ring
  have h₁ : (N/h)^2 * mrtWindowKernel (3*h/N) t ≤ 144 := by
    rw [← he]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
  have h₂ : (N/h)^2 * mrtWindowKernel (3*h/N) t ≤
      144 * ((N/h)^2/(1+t^2)) := by
    calc
      _ ≤ (N/h)^2 * (25/(1+t^2)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
      _ ≤ _ := by
        have hp : 0 ≤ (N/h)^2/(1+t^2) := by positivity
        calc
          _ = 25*((N/h)^2/(1+t^2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num : (25:ℝ) ≤ 144) hp
  unfold mrtShortKernel
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 144), mul_one]
  exact le_min h₁ h₂
theorem QeC (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) {N h : ℝ} (hN : 0 < N) (hh : 0 < h) (hhN : h ≤ N) :
    (∫ x in N..2*N, ‖mrtIntervalSum S a x h‖^2) / (N*h^2) ≤
      (69984/(2*Real.pi)) *
        ∫ t : ℝ, mrtShortKernel (N/h) t * ‖mrtLogDirichlet S a t‖^2 := by
  have hbase := Qdq S hn a hN hh hhN
  have hk := integral_mono
    ((Qcc S a (3*h/N)).const_mul ((N/h)^2))
    ((Qbp S a (N/h)).const_mul 144) (fun t => by
      change (N/h)^2 * (mrtWindowKernel (3*h/N) t * ‖mrtLogDirichlet S a t‖^2) ≤
        144 * (mrtShortKernel (N/h) t * ‖mrtLogDirichlet S a t‖^2)
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (Qfg hN hh t) (sq_nonneg _))
  rw [integral_const_mul, integral_const_mul] at hk
  calc
    _ ≤ ((486*N^3/(2*Real.pi)) *
        ∫ t : ℝ, mrtWindowKernel (3*h/N) t * ‖mrtLogDirichlet S a t‖^2) / (N*h^2) :=
      div_le_div_of_nonneg_right hbase (by positivity)
    _ = (486/(2*Real.pi)) * (((N/h)^2) *
        ∫ t : ℝ, mrtWindowKernel (3*h/N) t * ‖mrtLogDirichlet S a t‖^2) := by
      field_simp
    _ ≤ (486/(2*Real.pi)) * (144 *
        ∫ t : ℝ, mrtShortKernel (N/h) t * ‖mrtLogDirichlet S a t‖^2) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by ring
lemma Qbg (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) (t : ℝ) :
    mrtLogDirichlet S a t =
      Qac S (fun n => a n/(n:ℂ))
        (fun n => -Real.log (n:ℝ)) t := by
  unfold mrtLogDirichlet Qac
  apply sum_congr rfl
  intro n hnS
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn n hnS
  have he : -((1:ℂ)+(t:ℂ)*Complex.I)*(Real.log (n:ℝ):ℂ) =
      ((-Real.log (n:ℝ):ℝ):ℂ) + ((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hn0]
  push_cast
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Set Filter
lemma Qb8 (F : ℝ → ℝ) (hF : Continuous F) (x : ℝ) :
    (∫ t in (0:ℝ)..x, F t + F (-t)) = ∫ t in -x..x, F t := by
  rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _)
    (show IntervalIntegrable (fun t => F (-t)) volume 0 x from
      (hF.comp continuous_neg).intervalIntegrable _ _), intervalIntegral.integral_comp_neg]
  simp only [neg_zero]
  rw [add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)
theorem QbK (F : ℝ → ℝ) (hF : Continuous F)
    (hFn : ∀ t, 0 ≤ F t) {N R U A : ℝ} (hN : 0 < N) (hNR : N ≤ R)
    (hRU : R ≤ U) (hA : 0 ≤ A)
    (hmean : ∀ t, N ≤ t → t ≤ U → (∫ v in -t..t, F v) ≤ A * (t/N+1)) :
    (∫ t in R..U, (F t+F (-t))/t^2) ≤ 4*A/(N*R) := by
  let B : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, F t+F (-t)
  have hfc : Continuous (fun t => F t+F (-t)) := hF.add (hF.comp continuous_neg)
  have hB : Continuous B :=
    (intervalIntegral.differentiable_integral_of_continuous hfc).continuous
  have hB' (x : ℝ) : HasDerivAt B (F x+F (-x)) x :=
    intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable _ _)
      hfc.aestronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
  have hR : 0 < R := lt_of_lt_of_le hN hNR
  have hU : 0 < U := lt_of_lt_of_le hR hRU
  have hx0 (x : ℝ) (hx : x ∈ uIcc R U) : 0 < x := by
    rw [uIcc_of_le hRU] at hx
    exact lt_of_lt_of_le hR hx.1
  have hui : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (uIcc R U) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun x hx => pow_ne_zero 2 (hx0 x hx).ne')
  have hu' : ContinuousOn (fun x : ℝ => -2/x^3) (uIcc R U) :=
    continuousOn_const.div (continuous_id.pow 3).continuousOn
      (fun x hx => pow_ne_zero 3 (hx0 x hx).ne')
  have huid (x : ℝ) (hx : x ∈ Ioo (min R U) (max R U)) :
      HasDerivAt (fun x : ℝ => (x^2)⁻¹) (-2/x^3) x := by
    have hxp : 0 < x := lt_of_lt_of_le hR (by
      simpa only [min_eq_left hRU] using hx.1.le)
    have hd := ((hasDerivAt_id x).pow 2).inv (pow_ne_zero 2 hxp.ne')
    change HasDerivAt (fun y : ℝ => (y^2)⁻¹) (-(2*x^(2-1)*1)/(x^2)^2) x at hd
    convert! hd using 1
    field_simp
    ring
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hui hB.continuousOn huid (fun x _ => hB' x)
    hu'.intervalIntegrable (hfc.intervalIntegrable R U)
  have hBp (x : ℝ) (hx : N ≤ x) (hxU : x ≤ U) : B x ≤ 2*A*x/N := by
    have hbound := hmean x hx hxU
    rw [← Qb8 F hF x] at hbound
    change B x ≤ A*(x/N+1) at hbound
    have hn : 1 ≤ x/N := (le_div_iff₀ hN).mpr (by simpa using hx)
    have := mul_nonneg hA (sub_nonneg.mpr hn)
    have he : 2*A*x/N = 2*A*(x/N) := by ring
    rw [he]
    nlinarith
  have hBn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ B x :=
    intervalIntegral.integral_nonneg hx (fun t _ => add_nonneg (hFn t) (hFn (-t)))
  have hratio : (∫ t in R..U, 2*B t/t^3) ≤
      (4*A/N) * (R⁻¹-U⁻¹) := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) hRU
      ((hB.continuousOn.const_mul 2).div (continuous_id.pow 3).continuousOn
        (fun x hx => pow_ne_zero 3 (hx0 x hx).ne')).intervalIntegrable
      ((hui.const_mul (4*A/N)).intervalIntegrable) (fun t ht => by
        have htp : 0 < t := lt_of_lt_of_le hR ht.1
        have hBt := hBp t (hNR.trans ht.1) ht.2
        calc
          _ ≤ 2*(2*A*t/N)/t^3 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBt (by norm_num))
              (pow_nonneg htp.le 3)
          _ = _ := by field_simp; ring)
    rw [intervalIntegral.integral_const_mul] at hle
    have hint : (∫ t in R..U, (t^2)⁻¹) = R⁻¹-U⁻¹ := by
      have hh := integral_zpow (a := R) (b := U) (n := (-2:ℤ))
        (Or.inr ⟨by norm_num, notMem_uIcc_of_lt hR hU⟩)
      norm_num at hh
      simpa only [div_neg, div_one, neg_sub] using hh
    rwa [hint] at hle
  have he : (∫ t in R..U, (F t+F (-t))/t^2) =
      B U/U^2-B R/R^2 + ∫ t in R..U, 2*B t/t^3 := by
    convert! hparts using 1
    · apply intervalIntegral.integral_congr
      intro t _
      simp only [div_eq_mul_inv]
      ring
    · have hi : (∫ t in R..U, -2/t^3*B t) = -(∫ t in R..U, 2*B t/t^3) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro t _
        ring
      rw [hi]
      simp only [div_eq_mul_inv]
      ring
  rw [he]
  have htop : B U/U^2 ≤ 2*A/(N*U) := by
    apply (div_le_div_of_nonneg_right (hBp U (hNR.trans hRU) le_rfl) (sq_nonneg U)).trans_eq
    field_simp
  have hbot : 0 ≤ B R/R^2 := div_nonneg (hBn R hR.le) (sq_nonneg R)
  calc
    _ ≤ 2*A/(N*U) + (4*A/N)*(R⁻¹-U⁻¹) := by linarith
    _ = 4*A/(N*R)-2*A/(N*U) := by ring
    _ ≤ _ := sub_le_self _ (by positivity)
theorem Qdw (F : ℝ → ℝ) (hF : Continuous F)
    (hFn : ∀ t, 0 ≤ F t) {N R A : ℝ} (hN : 0 < N) (hNR : N ≤ R)
    (hA : 0 ≤ A)
    (hmean : ∀ t, N ≤ t → (∫ v in -t..t, F v) ≤ A*(t/N+1))
    (htail : IntegrableOn (fun t => (F t+F (-t))/t^2) (Ioi R)) :
    (∫ t in Ioi R, (F t+F (-t))/t^2) ≤ 4*A/(N*R) := by
  apply le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi R htail (tendsto_id :
      Filter.Tendsto (fun U : ℝ => U) Filter.atTop Filter.atTop))
  filter_upwards [Filter.eventually_ge_atTop R] with U hRU
  exact QbK F hF hFn hN hNR hRU hA
    (fun t ht _ => hmean t ht)
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Set
lemma Qb5 (T : ℝ) : Continuous (mrtShortKernel T) := by
  exact continuous_const.min (continuous_const.div
    (continuous_const.add (continuous_id.pow 2)) (fun t => by positivity))
lemma QcQ (F : ℝ → ℝ) (hF : Continuous F)
    (hFn : ∀ t, 0 ≤ F t) {C R : ℝ} (hC : ∀ t, F t ≤ C) (hR : 0 < R) :
    IntegrableOn (fun t => (F t+F (-t))/t^2) (Ioi R) := by
  have hi : IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Ioi R) := by
    apply (integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) hR).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    rw [Real.rpow_neg (hR.trans ht).le, Real.rpow_two]
  have hm : Measurable (fun t : ℝ => (F t+F (-t))/t^2) := by fun_prop
  apply (hi.const_mul (2*C)).mono' hm.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (add_nonneg (hFn _) (hFn _))
    (sq_nonneg _))]
  calc
    _ ≤ (2*C)/t^2 := div_le_div_of_nonneg_right (by linarith [hC t, hC (-t)])
      (sq_nonneg _)
    _ = _ := by ring
lemma QcP (F : ℝ → ℝ) (hF : Continuous F)
    (hFn : ∀ t, 0 ≤ F t) {C : ℝ} (hC : ∀ t, F t ≤ C) (T : ℝ) :
    Integrable (fun t => mrtShortKernel T t * F t) := by
  apply (integrable_inv_one_add_sq.const_mul (T^2*C)).mono'
    ((Qb5 T).mul hF).aestronglyMeasurable
  filter_upwards with t
  have hk : 0 ≤ mrtShortKernel T t := le_min (by norm_num) (by positivity)
  change ‖mrtShortKernel T t * F t‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (hFn t))]
  calc
    _ ≤ (T^2/(1+t^2))*C := mul_le_mul (min_le_right _ _) (hC t) (hFn t)
      (by positivity)
    _ = _ := by ring
lemma QdE (G : ℝ → ℝ) (hG : Integrable G) :
    (∫ t : ℝ, G t) = ∫ t in Ioi (0:ℝ), G t+G (-t) := by
  have hGn : Integrable (fun t => G (-t)) := hG.comp_neg
  rw [integral_add hG.integrableOn hGn.integrableOn,
    integral_comp_neg_Ioi, neg_zero]
  exact (intervalIntegral.integral_Iic_add_Ioi hG.integrableOn hG.integrableOn).symm.trans
    (add_comm _ _)
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Finset Set
open scoped Classical
lemma Qdj (b : ℕ → ℂ) {N H : ℕ}
    (hHN : H ≤ N) {x : ℝ} (hx : x ∈ Icc (N:ℝ) (2*N)) (α : ℝ) :
    mrtIntervalSum (Finset.Ioc N (4*N)) (fun n => b n * Qa2 α n)
      x H = QaO b H α x := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg N).trans hx.1
  have hxH : 0 ≤ x+(H:ℝ) := add_nonneg hx0 (Nat.cast_nonneg H)
  have hfilter : (Finset.Ioc N (4*N)).filter (fun n : ℕ => x < (n:ℝ) ∧ (n:ℝ) ≤ x+H) =
      Finset.Icc (Nat.floor x+1) (Nat.floor (x+(H:ℝ))) := by
    ext n
    simp only [mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hnlo, hnhi⟩
      exact ⟨Nat.succ_le_iff.mpr ((Nat.floor_lt hx0).mpr hnlo),
        (Nat.le_floor_iff hxH).mpr hnhi⟩
    · rintro ⟨hnlo, hnhi⟩
      have hnrlo : x < (n:ℝ) := (Nat.floor_lt hx0).mp (by omega)
      have hnrhi : (n:ℝ) ≤ x+H := (Nat.le_floor_iff hxH).mp hnhi
      have hNr : (N:ℝ) < n := hx.1.trans_lt hnrlo
      have hHNr : (H:ℝ) ≤ N := by exact_mod_cast hHN
      have hn4 : (n:ℝ) ≤ (4*N:ℕ) := by push_cast; nlinarith [hx.2]
      exact ⟨⟨by exact_mod_cast hNr, by exact_mod_cast hn4⟩, hnrlo, hnrhi⟩
  unfold mrtIntervalSum
  rw [← sum_filter, hfilter]
  rfl
lemma QdX (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    mrtLogDirichlet (Finset.Ioc N (4*N)) b t =
      Qaa b N t + Qaa b (2*N) t := by
  have hn : ∀ n ∈ Finset.Ioc N (4*N), 0 < n :=
    fun n hn => lt_trans hN (Finset.mem_Ioc.mp hn).1
  rw [Qbg _ hn]
  have hs : Finset.Ioc N (4*N) = Finset.Ioc N (2*N) ∪ Finset.Ioc (2*N) (4*N) :=
    (Finset.Ioc_union_Ioc_eq_Ioc (by omega) (by omega)).symm
  have hd : Disjoint (Finset.Ioc N (2*N)) (Finset.Ioc (2*N) (4*N)) := by
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    have := (Finset.mem_Ioc.mp hn).2
    have := (Finset.mem_Ioc.mp hn').1
    omega
  simp only [Qaa, Qac]
  rw [show 2*(2*N) = 4*N by omega, hs, sum_union hd]
theorem QdR (b : ℕ → ℂ) {N H : ℕ}
    (hH : 0 < H) (hHN : H ≤ N) :
    (∫ x in (N:ℝ)..(2*N), ‖QaO b H 0 x‖^2) /
        ((N:ℝ)*(H:ℝ)^2) ≤
      (139968/(2*Real.pi)) *
        ((∫ t : ℝ, mrtShortKernel ((N:ℝ)/H) t * ‖Qaa b N t‖^2) +
          ∫ t : ℝ, mrtShortKernel ((N:ℝ)/H) t * ‖Qaa b (2*N) t‖^2) := by
  have hN : 0 < N := lt_of_lt_of_le hH hHN
  have hn (n k : ℕ) (hk : 0 < k) (hn : n ∈ Finset.Ioc k (2*k)) : 0 < n :=
    lt_trans hk (Finset.mem_Ioc.mp hn).1
  have hid (k : ℕ) (hk : 0 < k) :
      Integrable (fun t => mrtShortKernel ((N:ℝ)/H) t * ‖Qaa b k t‖^2) := by
    have hi := Qbp (Finset.Ioc k (2*k)) b ((N:ℝ)/H)
    simpa only [Qbg _ (fun n hn' => hn n k hk hn'),
      Qaa] using hi
  have hi := integral_mono (Qbp (Finset.Ioc N (4*N)) b ((N:ℝ)/H))
    (((hid N hN).const_mul 2).add ((hid (2*N) (by omega)).const_mul 2)) (fun t => by
      change mrtShortKernel ((N:ℝ)/H) t * ‖mrtLogDirichlet (Finset.Ioc N (4*N)) b t‖^2 ≤
        2*(mrtShortKernel ((N:ℝ)/H) t * ‖Qaa b N t‖^2) +
          2*(mrtShortKernel ((N:ℝ)/H) t * ‖Qaa b (2*N) t‖^2)
      rw [QdX b hN]
      have he := norm_add_le (Qaa b N t) (Qaa b (2*N) t)
      have hp := pow_le_pow_left₀ (norm_nonneg _) he 2
      have hsq : ‖Qaa b N t + Qaa b (2*N) t‖^2 ≤
          2*‖Qaa b N t‖^2 + 2*‖Qaa b (2*N) t‖^2 := by
        nlinarith [sq_nonneg (‖Qaa b N t‖-‖Qaa b (2*N) t‖)]
      have hk0 : 0 ≤ mrtShortKernel ((N:ℝ)/H) t := le_min (by norm_num) (by positivity)
      simpa only [mul_add, mul_left_comm] using mul_le_mul_of_nonneg_left hsq hk0)
  simp only [Pi.add_apply] at hi
  rw [integral_add ((hid N hN).const_mul 2) ((hid (2*N) (by omega)).const_mul 2),
    integral_const_mul, integral_const_mul] at hi
  have hb := QeC (Finset.Ioc N (4*N))
    (fun n hn' => lt_trans hN (Finset.mem_Ioc.mp hn').1) b
    (N := (N:ℝ)) (h := (H:ℝ))
    (by exact_mod_cast hN) (by exact_mod_cast hH) (by exact_mod_cast hHN)
  have hl : (∫ x in (N:ℝ)..(2*N), ‖mrtIntervalSum (Finset.Ioc N (4*N)) b x H‖^2) =
      ∫ x in (N:ℝ)..(2*N), ‖QaO b H 0 x‖^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)] : (N:ℝ) ≤ 2*N)] at hx
    have he := Qdj b hHN hx 0
    simpa only [Qa2, mul_zero, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, mul_one] using congrArg (fun z : ℂ => ‖z‖^2) he
  rw [hl] at hb
  calc
    _ ≤ _ := hb
    _ ≤ _ := (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by ring)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory Set
open scoped Classical
noncomputable def QaE (V : ℕ → Finset ℕ)
    (P Q η : ℝ) (j : ℕ) : ℝ :=
  (∑ p ∈ V j, 1/(p:ℝ)^2) + (∑ p ∈ V j, 1/(p:ℝ)^2)^2 +
    2/mrtResolution P Q η j
theorem QdW (V : ℕ → Finset ℕ) (J : ℕ)
    (hprime : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j, p.Prime)
    (hdis : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) V)
    {P Q η : ℝ} (hP0 : 0 < P) (hQ0 : 0 < Q)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q) (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH : 2 ≤ Qad P Q η)
    (hrange : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q j)
    {N : ℕ} (hN : 0 < N) (hsize : 2*Q ≤ (N:ℝ))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) {r : ℕ} (hr : r ∈ range J) :
    (∫ t in QaB V F P Q η r T,
      ‖Qaa (Qah (Finset.Icc 1 J) V F) N t‖^2) ≤
      2816*Real.exp 1*(T/N+1)*QaE V P Q η (r+1) +
      (if r = 0 then
        1024*Real.exp 2*(T*Q/N+1)*(Qad P Q η)⁻¹ else 0) +
      (T/N+1)*P⁻¹*(((r:ℝ)+1)^2)⁻¹ := by
  have hp1 : 1 ≤ P := by
    rw [← Real.exp_log hP0]
    exact Real.one_le_exp (by linarith)
  have hlast : r+1 ∈ Finset.Icc 1 J := mem_Icc.mpr ⟨by omega, by have := mem_range.mp hr; omega⟩
  have hnon : 0 ≤ (T/N+1)*P⁻¹*(((r:ℝ)+1)^2)⁻¹ := by positivity
  by_cases hzero : r = 0
  · subst r
    have hrange1 : ∀ p ∈ V 1, P ≤ (p:ℝ) ∧ (p:ℝ) ≤ Q := by
      simpa only [Qbt P Q hP0, Qbu Q hQ0] using hrange 1 hlast
    have hb := Qdl (Finset.Icc 1 J) V hprime hdis hlast hp1 hQ0 hQ
      hη.le hη' hH hrange1 hN hsize F hF hFb hT
    rw [Qdn V F hP0 hQ0]
    simp only [Nat.zero_add, ite_true, QaE, QbB]
    exact hb.trans (le_add_of_nonneg_right hnon)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    have hprev : j+1 ∈ Finset.Icc 1 J := mem_Icc.mpr ⟨by omega, by have := mem_range.mp hr; omega⟩
    have hb := QdP (Finset.Icc 1 J) V hprime hdis hlast
      (V (j+1)) (hprime (j+1) hprev) hP0 hP hQ hPQ hη (by linarith) hbudget hH j
      (hrange (j+1) hprev) (hrange (j+2) hlast) hN F hF hFb hT
    have hi : (∫ t in QaB V F P Q η (j+1) T,
        ‖Qaa (Qah (Finset.Icc 1 J) V F) N t‖^2) ≤
        ∫ t in QaQ (V (j+1)) (V (j+2)) F P Q η j T,
        ‖Qaa (Qah (Finset.Icc 1 J) V F) N t‖^2 :=
      setIntegral_mono_set
        (Qay (Qal _ _ _)
          hT.le inter_subset_left)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (Qdm V F P Q η j T))
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_one_ne_zero,
      ite_false, add_zero, QaE, Nat.cast_add, Nat.cast_one,
      add_assoc, show (1:ℕ)+1 = 2 by decide,
      show (1:ℝ)+1 = 2 by norm_num] using hi.trans hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory Set
open scoped Classical
lemma Qb7 (f : ℕ → ℝ) (J : ℕ) :
    (∑ r ∈ range J, f (r+1)) = ∑ j ∈ Finset.Icc 1 J, f j := by
  rw [range_eq_Ico, sum_Ico_add' f 0 J 1]
  simp only [Nat.zero_add, Finset.Ico_add_one_right_eq_Icc]
lemma Qfh (J : ℕ) :
    (∑ r ∈ range J, (((r:ℝ)+1)^2)⁻¹) ≤ 2 := by
  have he : Finset.Icc 1 J = Finset.Ioo 0 (J+1) := by ext j; simp; omega
  have hs := Qb7 (fun j => ((j:ℝ)^2)⁻¹) J
  simp only [Nat.cast_add, Nat.cast_one] at hs
  rw [hs, he]
  simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (J+1)
theorem Qfo (V : ℕ → Finset ℕ) (J : ℕ)
    (hprime : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j, p.Prime)
    (hdis : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) V)
    {P Q η : ℝ} (hP0 : 0 < P) (hQ0 : 0 < Q)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q) (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH : 2 ≤ Qad P Q η)
    (hrange : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q j)
    {N : ℕ} (hN : 0 < N) (hsize : 2*Q ≤ (N:ℝ))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) :
    (∑ r ∈ range J, ∫ t in QaB V F P Q η r T,
      ‖Qaa (Qah (Finset.Icc 1 J) V F) N t‖^2) ≤
      33792*Real.exp 1*(T/N+1)*(Qad P Q η)⁻¹ +
      1024*Real.exp 2*(T*Q/N+1)*(Qad P Q η)⁻¹ +
      2*(T/N+1)*P⁻¹ := by
  let C := 2816*Real.exp 1*(T/N+1)
  let D := (T/N+1)*P⁻¹
  let B := 1024*Real.exp 2*(T*Q/N+1)*(Qad P Q η)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have herr : (∑ r ∈ range J, QaE V P Q η (r+1)) ≤
      12*(Qad P Q η)⁻¹ := by
    rw [Qb7]
    exact QeF V J hP0 hP hQ hη.le hH
      (fun j hj p hp => (hrange j hj p hp).1)
  have hone : (∑ r ∈ range J, if r = 0 then B else 0) ≤ B := by
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact hB
  calc
    _ ≤ ∑ r ∈ range J, (C*QaE V P Q η (r+1) +
        (if r = 0 then B else 0) + D*(((r:ℝ)+1)^2)⁻¹) := by
      apply sum_le_sum
      intro r hr
      exact QdW V J hprime hdis hP0 hQ0 hP hQ hPQ hη hη'
        hbudget hH hrange hN hsize F hF hFb hT hr
    _ = C*(∑ r ∈ range J, QaE V P Q η (r+1)) +
        (∑ r ∈ range J, if r = 0 then B else 0) +
        D*(∑ r ∈ range J, (((r:ℝ)+1)^2)⁻¹) := by
      simp only [sum_add_distrib, mul_sum]
    _ ≤ C*(12*(Qad P Q η)⁻¹) + B + D*2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left herr hC) hone)
        (mul_le_mul_of_nonneg_left (Qfh J) hD)
    _ = _ := by dsimp [C, D, B]; ring
theorem QdY (V : ℕ → Finset ℕ) (J : ℕ)
    (hprime : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j, p.Prime)
    (hdis : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) V)
    {P Q η : ℝ} (hP0 : 0 < P) (hQ0 : 0 < Q)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q) (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH : 2 ≤ Qad P Q η)
    (hrange : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q j)
    {N : ℕ} (hN : 0 < N) (hsize : 2*Q ≤ (N:ℝ))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T,
      ‖Qaa (Qah (Finset.Icc 1 J) V F) N t‖^2) ≤
      (∫ t in Ioc (-T) T ∩ mrtNoSmallBand (Qar P Q η)
        (Qap V F P Q η) (Qaq P Q η) J,
        ‖Qaa (Qah (Finset.Icc 1 J) V F) N t‖^2) +
      (33792*Real.exp 1*(T/N+1)*(Qad P Q η)⁻¹ +
      1024*Real.exp 2*(T*Q/N+1)*(Qad P Q η)⁻¹ +
      2*(T/N+1)*P⁻¹) := by
  rw [Qd2 V J F P Q η hT.le]
  exact add_le_add le_rfl (Qfo V J hprime hdis hP0 hQ0 hP hQ hPQ
    hη hη' hbudget hH hrange hN hsize F hF hFb hT)
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Set
theorem Qfm (F : ℝ → ℝ) (hF : Continuous F)
    (hFn : ∀ t, 0 ≤ F t) {C N T ε A : ℝ} (hC : ∀ t, F t ≤ C)
    (hN : 0 < N) (hT : 0 < T) (hTN : T ≤ N) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hsmall : ∀ v, T ≤ v → v ≤ N →
      (∫ t in -v..v, F t) ≤ ε*(v/T+1))
    (hglobal : ∀ v, N ≤ v → (∫ t in -v..v, F t) ≤ A*(v/N+1)) :
    (∫ t : ℝ, mrtShortKernel T t * F t) ≤ 6*ε+4*A*(T/N)^2 := by
  let G : ℝ → ℝ := fun t => mrtShortKernel T t * (F t+F (-t))
  have hKi := QcP F hF hFn hC T
  have hGi : Integrable G := by
    have he : G = fun t => mrtShortKernel T t*F t +
        (fun t => mrtShortKernel T t*F t) (-t) := by
      funext t
      simp only [G, mrtShortKernel, neg_sq]
      ring
    rw [he]
    exact hKi.add hKi.comp_neg
  have hGe : (∫ t : ℝ, mrtShortKernel T t * F t) = ∫ t in Ioi (0:ℝ), G t := by
    rw [QdE _ hKi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [G, mrtShortKernel, neg_sq]
    ring
  have hGcont : Continuous G := (Qb5 T).mul
    (hF.add (hF.comp continuous_neg))
  have hlow : (∫ t in (0:ℝ)..T, G t) ≤ 2*ε := by
    have hfi : IntervalIntegrable (fun t => F t+F (-t)) volume 0 T :=
      (hF.add (hF.comp continuous_neg)).intervalIntegrable _ _
    have hm := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (hGcont.intervalIntegrable _ _) hfi
      (fun t _ => mul_le_of_le_one_left (add_nonneg (hFn _) (hFn _)) (min_le_left _ _))
    rw [Qb8 F hF T] at hm
    apply hm.trans ((hsmall T le_rfl hTN).trans _)
    rw [div_self hT.ne']
    ring_nf
    exact le_rfl
  have hmid : (∫ t in T..N, G t) ≤ 4*ε := by
    have hratio := QbK F hF hFn hT le_rfl hTN hε hsmall
    have hct : ContinuousOn (fun t => (F t+F (-t))/t^2) (uIcc T N) := by
      apply (hF.add (hF.comp continuous_neg)).continuousOn.div
        (continuous_id.pow 2).continuousOn
      intro t ht
      rw [uIcc_of_le hTN] at ht
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hT ht.1))
    have hwi : IntervalIntegrable (fun t => T^2*((F t+F (-t))/t^2)) volume T N :=
      (hct.const_mul (T^2)).intervalIntegrable
    have hm := intervalIntegral.integral_mono_on (μ := volume) hTN
      (hGcont.intervalIntegrable _ _) hwi (fun t ht => by
          have ht0 := hT.trans_le ht.1
          have hk : mrtShortKernel T t ≤ T^2/t^2 :=
            (min_le_right _ _).trans (div_le_div_of_nonneg_left (sq_nonneg T)
              (sq_pos_of_pos ht0) (by linarith))
          calc
            G t ≤ (T^2/t^2)*(F t+F (-t)) :=
              mul_le_mul_of_nonneg_right hk (add_nonneg (hFn t) (hFn (-t)))
            _ = _ := by ring)
    rw [intervalIntegral.integral_const_mul] at hm
    calc
      _ ≤ T^2*(4*ε/(T*T)) := hm.trans
        (mul_le_mul_of_nonneg_left hratio (sq_nonneg _))
      _ = _ := by field_simp
  have htaili := QcQ F hF hFn hC hN
  have htail := Qdw F hF hFn hN le_rfl hA hglobal htaili
  have hhigh : (∫ t in Ioi N, G t) ≤ 4*A*(T/N)^2 := by
    have hm := setIntegral_mono_on hGi.integrableOn (htaili.const_mul (T^2))
      measurableSet_Ioi (fun t ht => by
        have ht0 := hN.trans ht
        have hk : mrtShortKernel T t ≤ T^2/t^2 :=
          (min_le_right _ _).trans (div_le_div_of_nonneg_left (sq_nonneg T)
            (sq_pos_of_pos ht0) (by linarith))
        calc
          G t ≤ (T^2/t^2)*(F t+F (-t)) :=
            mul_le_mul_of_nonneg_right hk (add_nonneg (hFn t) (hFn (-t)))
          _ = _ := by ring)
    rw [integral_const_mul] at hm
    calc
      _ ≤ T^2*(4*A/(N*N)) := hm.trans (mul_le_mul_of_nonneg_left htail (sq_nonneg _))
      _ = _ := by ring
  rw [hGe, ← intervalIntegral.integral_interval_add_Ioi (a := 0) (b := N)
    hGi.integrableOn hGi.integrableOn,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hGcont.intervalIntegrable 0 T) (hGcont.intervalIntegrable T N)]
  linarith
lemma QdQ {N T Q v A B : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hTN : T ≤ N) (hQ : 0 ≤ Q)
    (hv : 0 ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A*(v/N+1)+B*(v*Q/N+1) ≤
      (A+B*(1+T*Q/N))*(v/T+1) := by
  have hdiv : v/N ≤ v/T := div_le_div_of_nonneg_left hv hT hTN
  have he : (1+T*Q/N)*(v/T+1)-(v*Q/N+1) = v/T+T*Q/N := by
    field_simp
    ring
  have hlin : v*Q/N+1 ≤ (1+T*Q/N)*(v/T+1) := by
    have hn : 0 ≤ v/T+T*Q/N := by positivity
    linarith
  calc
    _ ≤ A*(v/T+1)+B*((1+T*Q/N)*(v/T+1)) :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) hA)
        (mul_le_mul_of_nonneg_left hlin hB)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory Set
open scoped Classical
theorem Qc8 (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Finset.Ioc N (2*N), ‖b n‖ ≤ 1)
    {T ε : ℝ} (hT : 0 < T) (hTN : T ≤ (N:ℝ)/4) (hε : 0 ≤ ε)
    (hsmall : ∀ v, T ≤ v → v ≤ (N:ℝ)/4 →
      (∫ t in -v..v, ‖Qaa b N t‖^2) ≤ ε*(v/T+1)) :
    (∫ t : ℝ, mrtShortKernel T t * ‖Qaa b N t‖^2) ≤
      6*ε+1024*Real.exp 1*(T/N)^2 := by
  let C : ℝ := (∑ n ∈ Finset.Ioc N (2*N), ‖b n‖*Real.exp (-Real.log (n:ℝ)))^2
  have he (t : ℝ) : mrtLogDirichlet (Finset.Ioc N (2*N)) b t =
      Qaa b N t :=
    Qbg _ (fun n hn =>
      lt_trans hN (Finset.mem_Ioc.mp hn).1) b t
  have hFc : Continuous (fun t => ‖Qaa b N t‖^2) :=
    (Qal _ _ _).norm.pow 2
  have hbound (t : ℝ) : ‖Qaa b N t‖^2 ≤ C := by
    rw [← he]
    exact pow_le_pow_left₀ (norm_nonneg _) (QaX _ _ t) 2
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hquarter : 0 < (N:ℝ)/4 := by positivity
  have hglobal (v : ℝ) (hv : (N:ℝ)/4 ≤ v) :
      (∫ t in -v..v, ‖Qaa b N t‖^2) ≤
        (16*Real.exp 1)*(v/((N:ℝ)/4)+1) := by
    have hh := Qda b hN hb (hquarter.trans_le hv)
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (div_le_div_of_nonneg_left (hquarter.trans_le hv).le hquarter
      (by linarith)) le_rfl
  have hm := Qfm _ hFc (fun _ => sq_nonneg _)
    hbound hquarter hT hTN hε (by positivity : 0 ≤ 16*Real.exp 1) hsmall hglobal
  apply hm.trans_eq
  field_simp [hNr.ne']
  ring
theorem QdZ (V : ℕ → Finset ℕ) (J : ℕ)
    (hprime : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j, p.Prime)
    (hdis : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) V)
    {P Q η : ℝ} (hP0 : 0 < P) (hQ0 : 0 < Q)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q) (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH : 2 ≤ Qad P Q η)
    (hrange : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q j)
    {N : ℕ} (hN : 0 < N) (hsize : 2*Q ≤ (N:ℝ))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T δ : ℝ} (hT : 0 < T) (hTN : T ≤ (N:ℝ)/4) (hδ : 0 ≤ δ)
    (hnone : ∀ v : ℝ, T ≤ v → v ≤ (N:ℝ)/4 →
      (∫ t in Ioc (-v) v ∩ mrtNoSmallBand (Qar P Q η)
        (Qap V F P Q η) (Qaq P Q η) J,
        ‖Qaa (Qah (Finset.Icc 1 J) V F) N t‖^2) ≤
          δ*(v/N+1)) :
    (∫ t : ℝ, mrtShortKernel T t *
      ‖Qaa (Qah (Finset.Icc 1 J) V F) N t‖^2) ≤
      6*(δ + 33792*Real.exp 1*(Qad P Q η)⁻¹ + 2*P⁻¹ +
        1024*Real.exp 2*(Qad P Q η)⁻¹*(1+T*Q/N)) +
        1024*Real.exp 1*(T/N)^2 := by
  let A := δ + 33792*Real.exp 1*(Qad P Q η)⁻¹ + 2*P⁻¹
  let B := 1024*Real.exp 2*(Qad P Q η)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hε : 0 ≤ A+B*(1+T*Q/N) := by positivity
  have hs (v : ℝ) (hv : T ≤ v) (hvN : v ≤ (N:ℝ)/4) :
      (∫ t in -v..v,
        ‖Qaa (Qah (Finset.Icc 1 J) V F) N t‖^2) ≤
        (A+B*(1+T*Q/N))*(v/T+1) := by
    have hv0 : 0 < v := hT.trans_le hv
    have he := QdY V J hprime hdis hP0 hQ0 hP hQ hPQ
      hη hη' hbudget hH hrange hN hsize F hF hFb hv0
    calc
      _ ≤ δ*(v/N+1) +
          (33792*Real.exp 1*(v/N+1)*(Qad P Q η)⁻¹ +
          1024*Real.exp 2*(v*Q/N+1)*(Qad P Q η)⁻¹ +
          2*(v/N+1)*P⁻¹) := he.trans (add_le_add (hnone v hv hvN) le_rfl)
      _ = A*(v/N+1)+B*(v*Q/N+1) := by dsimp [A, B]; ring
      _ ≤ _ := QdQ (by exact_mod_cast hN) hT (by linarith : T ≤ (N:ℝ)) hQ0.le
        hv0.le hA hB
  exact Qc8 _ hN
    (fun n hn => QaH _ _ _ hFb n
      (hN.trans (Finset.mem_Ioc.mp hn).1)) hT hTN hε hs
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory Set
open scoped Classical
theorem Qd3 (V : ℕ → Finset ℕ) (J : ℕ)
    (hprime : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j, p.Prime)
    (hdis : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) V)
    {P Q η : ℝ} (hP0 : 0 < P) (hQ0 : 0 < Q)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q) (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hres : 2 ≤ Qad P Q η)
    (hrange : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q j)
    {N H : ℕ} (hH4 : 4 ≤ H) (hHN : H ≤ N) (hsize : 2*Q ≤ (N:ℝ))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hnone : ∀ k ∈ ({N, 2*N} : Finset ℕ), ∀ v : ℝ, (N:ℝ)/H ≤ v → v ≤ (k:ℝ)/4 →
      (∫ t in Ioc (-v) v ∩ mrtNoSmallBand (Qar P Q η)
        (Qap V F P Q η) (Qaq P Q η) J,
        ‖Qaa (Qah (Finset.Icc 1 J) V F) k t‖^2) ≤
          δ*(v/k+1)) :
    (∫ x in (N:ℝ)..(2*N),
      ‖QaO (Qah (Finset.Icc 1 J) V F) H 0 x‖^2) /
        ((N:ℝ)*(H:ℝ)^2) ≤
      (139968/(2*Real.pi)) *
        (12*(δ + 33792*Real.exp 1*(Qad P Q η)⁻¹ + 2*P⁻¹ +
          1024*Real.exp 2*(Qad P Q η)⁻¹*(1+Q/H)) +
          2048*Real.exp 1/(H:ℝ)^2) := by
  have hH : 0 < H := by omega
  have hN : 0 < N := hH.trans_le hHN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hH1 : (4:ℝ) ≤ H := by exact_mod_cast hH4
  have hTN : (N:ℝ)/H ≤ (N:ℝ)/4 := (div_le_iff₀ hHr).mpr (by nlinarith)
  let ε := δ + 33792*Real.exp 1*(Qad P Q η)⁻¹ + 2*P⁻¹ +
    1024*Real.exp 2*(Qad P Q η)⁻¹*(1+Q/H)
  have hk (k : ℕ) (hkm : k ∈ ({N, 2*N} : Finset ℕ)) :
      (∫ t : ℝ, mrtShortKernel ((N:ℝ)/H) t *
        ‖Qaa (Qah (Finset.Icc 1 J) V F) k t‖^2) ≤
        6*ε+1024*Real.exp 1/(H:ℝ)^2 := by
    have hNk : N ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hkm
      omega
    have hNkr : (N:ℝ) ≤ k := by exact_mod_cast hNk
    have hkp : 0 < k := hN.trans_le hNk
    have hb := QdZ V J hprime hdis hP0 hQ0 hP hQ hPQ hη hη'
      hbudget hres hrange hkp (hsize.trans hNkr) F hF hFb (div_pos hNr hHr)
      (hTN.trans (by linarith : (N:ℝ)/4 ≤ (k:ℝ)/4)) hδ (hnone k hkm)
    have hq : ((N:ℝ)/H)*Q/k ≤ Q/H := by
      calc
        _ ≤ ((N:ℝ)/H)*Q/N :=
          div_le_div_of_nonneg_left (by positivity) hNr hNkr
        _ = _ := by field_simp
    have hratio : (((N:ℝ)/H)/k)^2 ≤ 1/(H:ℝ)^2 := by
      have hd : ((N:ℝ)/H)/k ≤ ((N:ℝ)/H)/N :=
        div_le_div_of_nonneg_left (by positivity) hNr hNkr
      have he : (((N:ℝ)/H)/N)^2 = 1/(H:ℝ)^2 := by field_simp
      exact (pow_le_pow_left₀ (by positivity) hd 2).trans_eq he
    have hc : 0 ≤ 1024*Real.exp 2*(Qad P Q η)⁻¹ := by positivity
    have he := mul_le_mul_of_nonneg_left hq hc
    have ht := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 1024*Real.exp 1 by positivity)
    have hterm :
        1024*Real.exp 2*(Qad P Q η)⁻¹*(1+(N:ℝ)/H*Q/k) ≤
        1024*Real.exp 2*(Qad P Q η)⁻¹*(1+Q/H) := by
      nlinarith only [he]
    apply hb.trans
    calc
      _ ≤ 6*(δ + 33792*Real.exp 1*(Qad P Q η)⁻¹ + 2*P⁻¹ +
          1024*Real.exp 2*(Qad P Q η)⁻¹*(1+Q/H)) +
          1024*Real.exp 1*(1/(H:ℝ)^2) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm) (by norm_num)) ht
      _ = _ := by dsimp [ε]; ring
  have hs := add_le_add (hk N (by simp)) (hk (2*N) (by simp))
  have hb := QdR
    (Qah (Finset.Icc 1 J) V F) hH hHN
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ 12*ε+2048*Real.exp 1/(H:ℝ)^2
  calc
    _ ≤ 6*ε+1024*Real.exp 1/(H:ℝ)^2 + (6*ε+1024*Real.exp 1/(H:ℝ)^2) := hs
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter MeasureTheory
open scoped Classical
theorem Qch
    (hep : NoEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ Qad P Q (1/100) →
      ∀ J : ℕ, 1 ≤ J →
      (∀ k ∈ ({N,2*N}:Finset ℕ),
        200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log k))) →
      ∀ X : ℕ, N ≤ X → X ≤ N^3 → ∀ H : ℕ, 4 ≤ H → H ≤ N → 2*Q ≤ (N:ℝ) →
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u : ℝ, |u| ≤ X → M ≤ squaredDistance F (Qa4 u) X) →
      (∫ x in (N:ℝ)..(2*N), ‖QaO (Qah (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) H 0 x‖^2)/
        ((N:ℝ)*(H:ℝ)^2)  ≤
      (139968/(2*Real.pi))*(12*(C*(Real.exp (-4*M/5)+
        Real.log (Real.log N)/(Real.log N)^(1/80:ℝ))+
        33792*Real.exp 1*(Qad P Q (1/100))⁻¹+2*P⁻¹+
        1024*Real.exp 2*(Qad P Q (1/100))⁻¹*(1+Q/H))+
        2048*Real.exp 1/(H:ℝ)^2) := by
  obtain ⟨C,hC,hkernel⟩ := Qcg hep
  refine ⟨C,hC,?_⟩
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hkernel,hl] with N hkernel hL
  intro P Q hP hPQ hlP hlQ hbudget hres J hJ hbands X hNX hXN H hH hHN hsize F hF1 hFc hFb M hM hd
  have hFm : Multiplicative F := fun a b ha hb _ => hFc a b ha hb
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  let δ := C*(Real.exp (-4*M/5)+Real.log (Real.log N)/(Real.log N)^(1/80:ℝ))
  have hδ : 0 ≤ δ := by
    have hLL : 0 ≤ Real.log (Real.log (N:ℝ)) := Real.log_nonneg hL
    dsimp [δ]
    positivity
  have hk := hkernel F hF1 hFc hFb P Q hP hPQ (by linarith) hlQ hres J hJ
    (fun k hk => ⟨(hbands k hk).1,(hbands k hk).2 J (mem_Icc.mpr ⟨hJ,le_rfl⟩)⟩)
    X hNX hXN M hM hd
  have hprimeV : ∀ j ∈ Icc 1 J, ∀ p ∈ V j, p.Prime := fun _ _ _ hp => QbA hp
  have hdis : Set.PairwiseDisjoint (Icc 1 J : Set ℕ) V :=
    Qce P Q J hP hPQ (by linarith)
  have hrange : ∀ j ∈ Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q j := by
    intro j _ p hp
    have hh := Qa8 (Real.exp_pos _).le (Real.exp_pos _).le hp
    exact ⟨hh.1.le,hh.2⟩
  exact Qd3 V J hprimeV hdis (by linarith) (by linarith)
    hlP hlQ (Real.log_le_log (by linarith) hPQ) (by norm_num : (0:ℝ) < 1/100)
    (by norm_num : (1/100:ℝ) ≤ 1/12) hbudget hres hrange hH hHN hsize F hFm hFb hδ
    (fun k hk' v hv hvk => hk k hk' v
      ((div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg H)).trans hv) hvk)
end TPC
end OAI
theorem OMA.solution : OMA.R_oeis_a349229_R1_H2_R1_H1_R1.H2 := OAI.TPC.Qch
