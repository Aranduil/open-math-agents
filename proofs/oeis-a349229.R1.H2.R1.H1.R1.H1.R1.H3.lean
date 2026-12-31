import OMAReductions.R_oeis_a349229_R1_H2_R1_H1_R1_H1_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
section
open Finset Filter
open scoped Classical ComplexConjugate Topology
def QaH : Prop :=
  let L:=Real.log
  let E:=Real.exp
  ∃ C B:ℝ,0< C ∧ 1< B ∧ ∀ (x H:ℝ) (P:Finset ℕ),B≤ H→
  (∀ p∈P,p.Prime ∧ x<(p:ℝ) ∧ (p:ℝ)≤ x+H)→(P.card:ℝ)≤ C*H/L H
end
namespace OAI
namespace TPC
open Complex MeasureTheory Set
noncomputable def Qas (T ω t : ℝ) : ℂ :=
  (Real.exp (-|t| / T) : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I)
lemma Qb9 {T : ℝ} (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Qas T ω t =
      Complex.exp ((((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
  simp only [Qas, abs_of_nonneg ht,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_one]
  congr 1
  ring
lemma Qb8 {T : ℝ} (ω : ℝ) {t : ℝ} (ht : t ≤ 0) :
    Qas T ω t =
      Complex.exp ((((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
  simp only [Qas, abs_of_nonpos ht, neg_neg,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_one]
  congr 1
  ring
lemma Qbn {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    Integrable (Qas T ω) := by
  have hr : IntegrableOn (Qas T ω) (Ioi 0) := by
    apply (integrableOn_exp_mul_complex_Ioi
      (a := ((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
      (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
    simpa using (Qb9 ω ht.le).symm
  have hl : IntegrableOn (Qas T ω) (Iic 0) := by
    apply (integrableOn_exp_mul_complex_Iic
      (a := ((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
      (by simpa using one_div_pos.mpr hT) 0).congr_fun
        (fun t ht => ?_) measurableSet_Iic
    exact (Qb8 ω ht).symm
  simpa only [Iic_union_Ioi, integrableOn_univ] using hl.union hr
theorem QdV {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    (∫ t : ℝ, Qas T ω t) =
      ((2 * T / (1 + T ^ 2 * ω ^ 2) : ℝ) : ℂ) := by
  have hi := Qbn hT ω
  have hr : (∫ t in Ioi (0 : ℝ), Qas T ω t) =
      -1 / (((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), Complex.exp
          ((((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simpa using Qb9 ω ht.le
      _ = _ := by
        simpa using integral_exp_mul_complex_Ioi
          (a := ((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
          (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0
  have hl : (∫ t in Iic (0 : ℝ), Qas T ω t) =
      1 / (((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
    calc
      _ = ∫ t in Iic (0 : ℝ), Complex.exp
          ((((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        exact Qb8 ω ht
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
lemma Qcs {R : ℝ} (hR : 0 < R) (N : ℕ) :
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
lemma Qfb (φ : ℕ → ℝ) (hφ : ∀ k, 0 ≤ φ k)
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
theorem Qcl {T : ℝ} (hT : 0 < T) {N m : ℕ}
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
      have hd := Qfb (fun k => (1 + ((k : ℝ) / R) ^ 2)⁻¹)
        (fun _ => by positivity) hm
      have hd' : (∑ n ∈ Ioc 0 N, (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹) ≤
          1 + 2 * ∑ k ∈ Ioc 0 N, (1 + ((k : ℝ) / R) ^ 2)⁻¹ := by
        simpa only [Nat.cast_zero, zero_div, zero_pow (by decide : 2 ≠ 0), add_zero,
          inv_one] using hd
      exact hd'.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Qcs hR N)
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
noncomputable def Qaa {ι : Type*} (S : Finset ι)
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
    ((Real.exp (-|t| / T) * ‖Qaa S a freq t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S,
        (a i * conj (a j)) * Qas T (freq i - freq j) t := by
  rw [ofReal_mul, ofReal_pow, ← Complex.mul_conj']
  simp only [Qaa, map_sum, sum_mul, mul_sum]
  rw [sum_comm (s := S) (t := S)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [map_mul]
  have hp := mrt_phase_pair (freq i * t) (freq j * t)
  have he : (((freq i - freq j) * t : ℝ) : ℂ) * Complex.I =
      ((freq i * t - freq j * t : ℝ) : ℂ) * Complex.I := by congr 1; push_cast; ring
  dsimp only [Qas]
  rw [he, ← hp]
  ring
lemma Qge {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ => Real.exp (-|t| / T) *
      ‖Qaa S a freq t‖ ^ 2) := by
  have hi : Integrable (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
      (a i * conj (a j)) * Qas T (freq i - freq j) t) := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (Qbn hT (freq i - freq j)).const_mul _
  have he : (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
      (a i * conj (a j)) * Qas T (freq i - freq j) t) =
      fun t => ((Real.exp (-|t| / T) *
        ‖Qaa S a freq t‖ ^ 2 : ℝ) : ℂ) := by
    funext t
    exact (Qcz S a freq T t).symm
  rw [he] at hi
  simpa only [RCLike.re_to_complex, ofReal_re] using hi.re
theorem Qgb {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖Qaa S a freq t‖ ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)).re *
        (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
  have he : (∫ t : ℝ, ((Real.exp (-|t| / T) *
      ‖Qaa S a freq t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)) *
        ((2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2) : ℝ) : ℂ) := by
    simp_rw [Qcz]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro j _
        rw [integral_const_mul, QdV hT]
      · intro j _
        exact (Qbn hT (freq i - freq j)).const_mul _
    · intro i _
      apply integrable_finsetSum
      intro j _
      exact (Qbn hT (freq i - freq j)).const_mul _
  rw [integral_complex_ofReal] at he
  have hr := congrArg Complex.re he
  simpa only [ofReal_re, Complex.re_sum, mul_re, ofReal_im, mul_zero, sub_zero] using hr
lemma Qgc {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖Qaa S a freq t‖ ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖a i‖ * ‖a j‖ *
        (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
  rw [Qgb S a freq hT]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [norm_mul, norm_conj] using Complex.re_le_norm (a i * conj (a j))
lemma Qf7 {ι : Type*} (S : Finset ι) (K : ι → ι → ℝ)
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
theorem Qcy {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T C : ℝ} (hT : 0 < T)
    (hrow : ∀ i ∈ S, (∑ j ∈ S, 2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ C) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖Qaa S a freq t‖ ^ 2) ≤
      C * ∑ i ∈ S, ‖a i‖ ^ 2 := by
  apply (Qgc S a freq hT).trans
  apply Qf7 S _ (fun i => ‖a i‖) C
    (fun _ _ _ _ => by positivity) _ hrow
  intro i _ j _
  rw [show (freq i - freq j) ^ 2 = (freq j - freq i) ^ 2 by ring]
lemma Qax {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) : Continuous (Qaa S a freq) := by
  unfold Qaa
  fun_prop
lemma Qcx {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qaa S a freq t‖ ^ 2) ≤
      Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖Qaa S a freq t‖ ^ 2 := by
  have hf := (Qax S a freq).norm.pow 2
  have hi := Qge S a freq hT
  have hc : Continuous (fun t : ℝ => Real.exp (-|t| / T) *
      ‖Qaa S a freq t‖ ^ 2) := by
    exact (Real.continuous_exp.comp (continuous_abs.neg.div_const T)).mul hf
  have hb : -T ≤ T := by linarith
  calc
    _ ≤ ∫ t in -T..T, Real.exp 1 * (Real.exp (-|t| / T) *
        ‖Qaa S a freq t‖ ^ 2) := by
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
      change ‖Qaa S a freq t‖ ^ 2 ≤
        Real.exp 1 * (Real.exp (-|t| / T) * ‖Qaa S a freq t‖ ^ 2)
      nlinarith [sq_nonneg ‖Qaa S a freq t‖]
    _ = Real.exp 1 * ∫ t in -T..T, Real.exp (-|t| / T) *
        ‖Qaa S a freq t‖ ^ 2 := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [intervalIntegral.integral_of_le hb]
      exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => by positivity)
theorem Qce (N : ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T,
      ‖Qaa (Finset.Ioc 0 N) a (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      8 * Real.exp 1 * (T + (N : ℝ)) * ∑ n ∈ Finset.Ioc 0 N, ‖a n‖ ^ 2 := by
  have hrow : ∀ m ∈ Finset.Ioc 0 N,
      (∑ n ∈ Finset.Ioc 0 N, 2 * T /
        (1 + T ^ 2 * (-Real.log (m : ℝ) - -Real.log (n : ℝ)) ^ 2)) ≤
          8 * (T + (N : ℝ)) := by
    intro m hm
    convert! Qcl hT hm using 1
    apply sum_congr rfl
    intro n _
    congr 2
    ring
  calc
    _ ≤ Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖Qaa (Finset.Ioc 0 N) a (fun n => -Real.log (n : ℝ)) t‖ ^ 2 :=
      Qcx _ _ _ hT
    _ ≤ Real.exp 1 * (8 * (T + (N : ℝ)) * ∑ n ∈ Finset.Ioc 0 N, ‖a n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Qcy _ _ _ hT hrow)
        (Real.exp_pos _).le
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Finset
open scoped BigOperators Classical
lemma QdS {ι : Type*} (S : Finset ι)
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical ComplexConjugate
lemma Qe7 {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (a : ι → ℂ)
    {B : ℝ} (hrow : ∀ i ∈ S, ∑ j ∈ S, ‖inner ℂ (v i) (v j)‖ ≤ B) :
    ‖∑ i ∈ S, a i • v i‖^2 ≤ B * ∑ i ∈ S, ‖a i‖^2 := by
  calc
    _ = (inner ℂ (∑ i ∈ S, a i • v i) (∑ i ∈ S, a i • v i)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ ≤ ‖inner ℂ (∑ i ∈ S, a i • v i) (∑ i ∈ S, a i • v i)‖ := re_le_norm _
    _ = ‖∑ i ∈ S, ∑ j ∈ S, conj (a i) * a j * inner ℂ (v i) (v j)‖ := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, mul_sum]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖conj (a i) * a j * inner ℂ (v i) (v j)‖ := by
      exact (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ = ∑ i ∈ S, ∑ j ∈ S,
        (‖a i‖ * 1) * (‖a j‖ * 1) * ‖inner ℂ (v i) (v j)‖ := by
      simp only [norm_mul, norm_conj, mul_one]
    _ ≤ B * ∑ i ∈ S, ‖a i‖^2 := by
      simpa only [mul_one] using QdS S
        (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ => 1) (fun i => ‖a i‖) B
        (fun _ _ => by norm_num) (fun _ _ _ _ => norm_nonneg _)
        (fun i _ j _ => norm_inner_symm _ _) (by simpa only [one_mul] using hrow)
theorem Qe6 {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (u : E)
    {B : ℝ} (hB : 0 ≤ B) (hrow : ∀ i ∈ S, ∑ j ∈ S, ‖inner ℂ (v i) (v j)‖ ≤ B) :
    (∑ i ∈ S, ‖inner ℂ (v i) u‖^2) ≤ B * ‖u‖^2 := by
  let b := fun i => inner ℂ (v i) u
  let z := ∑ i ∈ S, b i • v i
  let A := ∑ i ∈ S, ‖b i‖^2
  have hA : 0 ≤ A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hz : inner ℂ z u = (A : ℂ) := by
    dsimp only [z, A]
    rw [sum_inner]
    push_cast
    apply sum_congr rfl
    intro i _
    rw [inner_smul_left]
    exact conj_mul' (b i)
  have hc : A ≤ ‖z‖ * ‖u‖ := by
    calc
      A = ‖inner ℂ z u‖ := by rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
      _ ≤ _ := norm_inner_le_norm _ _
  have hz2 : ‖z‖^2 ≤ B*A := Qe7 S v b hrow
  have hc2 : A^2 ≤ ‖z‖^2 * ‖u‖^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hA hc 2
  have hprod := mul_le_mul_of_nonneg_right hz2 (sq_nonneg ‖u‖)
  by_cases hAz : A = 0
  · change A ≤ B * ‖u‖^2
    rw [hAz]
    exact mul_nonneg hB (sq_nonneg _)
  · change A ≤ B * ‖u‖^2
    have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    apply (mul_le_mul_iff_right₀ hApos).mp
    calc
      A * A = A^2 := by ring
      _ ≤ B * A * ‖u‖^2 := hc2.trans hprod
      _ = A * (B * ‖u‖^2) := by ring
theorem Qe3 {ι κ : Type*} (S : Finset ι) (K : Finset κ)
    (A : ι → κ → ℂ) (a : κ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, ‖∑ n ∈ K, A i n * conj (A j n)‖ ≤ B) :
    (∑ i ∈ S, ‖∑ n ∈ K, A i n * a n‖^2) ≤ B * ∑ n ∈ K, ‖a n‖^2 := by
  let v : ι → EuclideanSpace ℂ K := fun i => WithLp.toLp 2 (fun n => conj (A i n))
  let u : EuclideanSpace ℂ K := WithLp.toLp 2 (fun n => a n)
  have hinner (i j : ι) : inner ℂ (v i) (v j) = ∑ n ∈ K, A i n * conj (A j n) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply']
    change (∑ n : K, conj (conj (A i n)) * conj (A j n)) = _
    simp only [conj_conj]
    exact sum_coe_sort K (fun n => A i n * conj (A j n))
  have heval (i : ι) : inner ℂ (v i) u = ∑ n ∈ K, A i n * a n := by
    simp only [PiLp.inner_apply, RCLike.inner_apply']
    change (∑ n : K, conj (conj (A i n)) * a n) = _
    simp only [conj_conj]
    exact sum_coe_sort K (fun n => A i n * a n)
  have hnorm : ‖u‖^2 = ∑ n ∈ K, ‖a n‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ n : K, ‖a n‖^2) = _
    exact sum_coe_sort K (fun n => ‖a n‖^2)
  have hr : ∀ i ∈ S, ∑ j ∈ S, ‖inner ℂ (v i) (v j)‖ ≤ B := by
    simpa only [hinner] using hrow
  simpa only [heval, hnorm] using Qe6 S v u hB hr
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
noncomputable def Qbt (d n : ℕ) : ℂ := if d ∣ n then 1 else 0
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
lemma Qbu (F : ℕ → ℂ) (X : ℕ) :
    positivePrefix F X = ∑ n ∈ Icc 1 X, F n := by
  simpa only [Nat.zero_add, positivePrefix] using (sum_Icc_shift F 0 X).symm
theorem QbP (F : ℕ → ℂ) (u X : ℕ) (hu : 0 < u) :
    positivePrefix (fun n => Qbt u n * F n) X =
      positivePrefix (fun z => F (u * z)) (X / u) := by
  calc
    _ = ∑ n ∈ (Icc 1 X).filter (fun n => u ∣ n), F n := by
      rw [Qbu, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : u ∣ n <;> simp only [Qbt, hn, ite_true, ite_false,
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
    _ = _ := (Qbu (fun z => F (u * z)) (X / u)).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qbg (P : Finset ℕ) (n : ℕ) :
    Qae P n = (P.filter (fun p => p ∣ n)).card := by
  simp [Qae, sum_boole]
lemma QcU {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) (n : ℕ) :
    Qae (insert p P) n =
      (if p ∣ n then 1 else 0) + Qae P n := by
  simp only [Qae, sum_insert hp]
lemma Qbx {P : Finset ℕ} {p n : ℕ}
    (hp : p ∈ P) (hpn : p ∣ n) : 0 < Qae P n := by
  rw [Qbg, card_pos]
  exact ⟨p, mem_filter.mpr ⟨hp, hpn⟩⟩
theorem Qco (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hp : p ∈ P) (m : ℕ) :
    Qae P (p * m) =
      (if p ∣ m then 0 else 1) + Qae P m := by
  have hc (n : ℕ) : Qae P n =
      (if p ∣ n then 1 else 0) + Qae (P.erase p) n := by
    conv_lhs => rw [← insert_erase hp]
    exact QcU (notMem_erase p P) n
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
lemma QfH (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    (∑ p ∈ P, if p ∣ n then F n / (Qae P n : ℂ) else 0) =
      if Qae P n = 0 then 0 else F n := by
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, ← Qbg]
  by_cases hn : Qae P n = 0
  · simp [hn]
  · rw [if_neg hn]
    have hn' : (Qae P n : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
theorem QfM (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (n : ℕ) :
    (if Qae P n = 0 then 0 else F n) =
      ∑ p ∈ P, if p ∣ n then
        F (p * (n / p)) /
          (((if p ∣ n / p then 0 else 1) + Qae P (n / p) : ℕ) : ℂ)
        else 0 := by
  rw [← QfH P F n]
  apply sum_congr rfl
  intro p hp
  by_cases hpn : p ∣ n
  · simp only [hpn, ite_true]
    have he := Nat.mul_div_cancel' hpn
    have hc := Qco P hP hp (n / p)
    rw [he] at hc ⊢
    rw [hc]
  · simp only [hpn, ite_false]
lemma Qe8 {k : ℕ} (hk : 0 < k) :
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
theorem QfL (P : Finset ℕ) {p m : ℕ}
    (hp : p ∈ P) (z : ℂ) :
    ‖z / (((if p ∣ m then 0 else 1) + Qae P m : ℕ) : ℂ) -
      z / ((Qae P m + 1 : ℕ) : ℂ)‖ ≤
        if p ∣ m then ‖z‖ else 0 := by
  by_cases hpm : p ∣ m
  · simp only [hpm, ite_true, zero_add]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, norm_mul]
    have hk := Qbx hp hpm
    exact (mul_le_mul_of_nonneg_left (Qe8 hk)
      (norm_nonneg z)).trans_eq (mul_one _)
  · simp only [hpm, ite_false, Nat.add_comm 1, sub_self, norm_zero, le_refl]
lemma Qcd {p : ℕ} (hp : 0 < p) (N : ℕ) :
    (∑ m ∈ Icc 1 N, if p ∣ m then (1 : ℝ) else 0) = (N / p : ℕ) := by
  have he := QbP (fun _ => (1 : ℂ)) p N hp
  simp only [Qbu, Qbt, mul_one,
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
theorem Qd8 {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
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
open Complex MeasureTheory Finset
open scoped BigOperators
theorem Qbq (S : Finset ℕ) {N : ℕ}
    (hS : S ⊆ Ioc 0 N) (a : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T,
      ‖Qaa S a (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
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
      _ ≤ _ := Qcl hT (hS hm)
  calc
    _ ≤ Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖Qaa S a (fun n => -Real.log (n : ℝ)) t‖ ^ 2 :=
      Qcx _ _ _ hT
    _ ≤ Real.exp 1 * (8 * (T + (N : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Qcy _ _ _ hT hrow)
        (Real.exp_pos _).le
    _ = _ := by ring
noncomputable def Qaf (b : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  Qaa (Ioc N (2 * N))
    (fun n => b n / (n : ℂ)) (fun n => -Real.log (n : ℝ)) t
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def residueCount {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (r : ZMod D) : ℕ :=
  ∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0
lemma QcB {D : ℕ} [NeZero D] (A : ZMod D) (M N : ℕ) (r : ZMod D) :
    residueCount A (M + N) r = residueCount A M r + residueCount (A + (M : ZMod D)) N r := by
  unfold residueCount
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add, add_assoc]
lemma Qgq {D : ℕ} [NeZero D] (A r : ZMod D) :
    residueCount A D r = 1 := by
  unfold residueCount
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin D ≃ ZMod D :=
    { toFun := fun i => (i.val : ZMod D)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  change (∑ i : Fin D, (fun z : ZMod D => if A + z = r then (1 : ℕ) else 0) (e i)) = 1
  rw [e.sum_comp (fun z : ZMod D => if A + z = r then (1 : ℕ) else 0)]
  have htest (j : ZMod D) : A + j = r ↔ j = r - A := by
    constructor
    · intro h
      apply eq_sub_iff_add_eq.mpr
      simpa [add_comm] using h
    · intro h
      rw [h]
      ring
  simp_rw [htest]
  simp
lemma Qgp {D : ℕ} [NeZero D] (A r : ZMod D) (k : ℕ) :
    residueCount A (D * k) r = k := by
  induction k with
  | zero => simp [residueCount]
  | succ k ih =>
      rw [Nat.mul_succ, QcB, ih, Qgq]
lemma Qgr {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ)
    (hN : N ≤ D) : residueCount A N r = if (r - A).val < N then 1 else 0 := by
  unfold residueCount
  have htest (j : ℕ) (hj : j ∈ Finset.range N) :
      A + (j : ZMod D) = r ↔ j = (r - A).val := by
    have hjD : j < D := (Finset.mem_range.mp hj).trans_le hN
    constructor
    · intro h
      have heq : (j : ZMod D) = r - A := by
        apply eq_sub_iff_add_eq.mpr
        simpa [add_comm] using h
      have hv := congrArg ZMod.val heq
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hjD] using hv
    · intro h
      rw [h, ZMod.natCast_zmod_val]
      ring
  calc
    (∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0) =
        ∑ j ∈ Finset.range N, if j = (r - A).val then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [htest j hj]
    _ = if (r - A).val < N then 1 else 0 := by simp
theorem Qgo {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    residueCount A N r = N / D + if (r - A).val < N % D then 1 else 0 := by
  have hsplit := QcB A (D * (N / D)) (N % D) r
  have hN : D * (N / D) + N % D = N := Nat.div_add_mod N D
  rw [hN, Qgp] at hsplit
  simpa only [Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    Qgr A r (N % D) (Nat.le_of_lt (Nat.mod_lt N (NeZero.pos D)))] using hsplit
theorem Qgn {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    |(residueCount A N r : ℝ) - (N : ℝ) / D| ≤ 1 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hrem₀ : (0 : ℝ) ≤ ((N % D : ℕ) : ℝ) := by positivity
  have hrem₁ : ((N % D : ℕ) : ℝ) < D := by exact_mod_cast Nat.mod_lt N (NeZero.pos D)
  have hdiv₀ : (0 : ℝ) ≤ ((N % D : ℕ) : ℝ) / D := div_nonneg hrem₀ hD.le
  have hdiv₁ : ((N % D : ℕ) : ℝ) / D < 1 := (div_lt_one hD).mpr hrem₁
  have hquot : (N : ℝ) / D = (N / D : ℕ) + ((N % D : ℕ) : ℝ) / D := by
    have hN : (N : ℝ) = (D : ℝ) * (N / D : ℕ) + (N % D : ℕ) := by
      exact_mod_cast (Nat.div_add_mod N D).symm
    apply (div_eq_iff hD.ne').mpr
    field_simp
    nlinarith [hN]
  rw [Qgo, Nat.cast_add, hquot]
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero] <;> rw [abs_le] <;>
    constructor <;> linarith
noncomputable def QaC {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (r : ZMod D) : ℝ := (residueCount A N r : ℝ) / N
lemma Qgs {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) :
    ∑ r : ZMod D, residueCount A N r = N := by
  unfold residueCount
  rw [Finset.sum_comm]
  simp
lemma Qgu {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (hN : 0 < N) :
    ∑ r : ZMod D, QaC A N r = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  simp only [QaC, ← Finset.sum_div, ← Nat.cast_sum, Qgs]
  exact div_self hN'
lemma Qgt {D : ℕ} [NeZero D] (A r : ZMod D)
    (N : ℕ) (hN : 0 < N) : |QaC A N r - 1 / (D : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have heq : QaC A N r - 1 / (D : ℝ) =
      ((residueCount A N r : ℝ) - (N : ℝ) / D) / N := by
    unfold QaC
    field_simp
  rw [heq, abs_div, abs_of_pos hN']
  exact div_le_div_of_nonneg_right (Qgn A r N) hN'.le
noncomputable def QcC {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) : ℝ :=
  (∑ r : ZMod D, |QaC A N r - 1 / (D : ℝ)|) / 2
theorem Qgv {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (hN : 0 < N) : QcC A N ≤ (D : ℝ) / (2 * N) := by
  unfold QcC
  have hsum : (∑ r : ZMod D, |QaC A N r - 1 / (D : ℝ)|) ≤
      (D : ℝ) / N := by
    calc
      (∑ r : ZMod D, |QaC A N r - 1 / (D : ℝ)|) ≤
          ∑ _r : ZMod D, 1 / (N : ℝ) :=
        Finset.sum_le_sum (fun r _ => Qgt A r N hN)
      _ = (D : ℝ) / N := by simp [ZMod.card, nsmul_eq_mul, div_eq_mul_inv]
  have := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
  convert! this using 1
  ring
end TPC
end OAI
namespace OAI
open Finset
namespace TPC
noncomputable def Qa3 {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  (∑ x, |f x - g x|) / 2
lemma QcX {α : Type*} [Fintype α]
    (f g u : α → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    |(∑ x, f x * u x) - ∑ x, g x * u x| ≤ 2 * Qa3 f g := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ x, (f x * u x - g x * u x)| = |∑ x, (f x - g x) * u x| := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ x, |(f x - g x) * u x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |f x - g x| := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu x)
    _ = 2 * Qa3 f g := by unfold Qa3; ring
instance QgQ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] : NeZero (∏ i, s i) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (s i))⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
structure FiniteLaw (α : Type*) [Fintype α] where
  weight : α → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1
namespace FiniteLaw
variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
noncomputable def average (μ : FiniteLaw α) (f : α → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x
noncomputable def probability (μ : FiniteLaw α) (E : α → Prop) : ℝ := by
  classical
  exact μ.average (fun x => if E x then 1 else 0)
lemma average_mono (μ : FiniteLaw α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.average f ≤ μ.average g := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))
@[simp] lemma average_const (μ : FiniteLaw α) (c : ℝ) : μ.average (fun _ => c) = c := by
  simp [average, ← sum_mul, μ.total]
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def uniformZModLaw (D : ℕ) [NeZero D] : FiniteLaw (ZMod D) where
  weight _ := 1 / D
  nonneg _ := by positivity
  total := by simp [ZMod.card, nsmul_eq_mul, NeZero.ne D]
noncomputable def QaI {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) : FiniteLaw (ZMod D) where
  weight := QaC A N
  nonneg _ := by unfold QaC; positivity
  total := Qgu A N hN
lemma Qd0 {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) :
    Qa3 (QaI A N hN).weight (uniformZModLaw D).weight ≤
      (D : ℝ) / (2 * N) :=
  Qgv A N hN
lemma QdY {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (f : ZMod D → ℝ) :
    (QaI A N hN).average f =
      (∑ j ∈ range N, f (A + (j : ZMod D))) / N := by
  unfold FiniteLaw.average QaI QaC residueCount
  simp only [div_mul_eq_mul_div, ← sum_div, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul, one_mul, zero_mul]
  simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qgg (D : ℕ) [NeZero D] :
    (uniformZModLaw D).probability (fun x => x = 0) = 1 / (D : ℝ) := by
  simp [FiniteLaw.probability, FiniteLaw.average, uniformZModLaw]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qgi {ι : Type*} [Fintype ι] (ν : ι → ℝ)
    (hν : ∀ i, ν i ≤ 1) :
    (∏ i, (1 - ν i)) ≤ Real.exp (-(∑ i, ν i)) := by
  calc
    _ ≤ ∏ i, Real.exp (-ν i) := by
      apply prod_le_prod
      · intro i _
        exact sub_nonneg.mpr (hν i)
      · intro i _
        have hh := Real.add_one_le_exp (-ν i)
        linarith
    _ = Real.exp (∑ i, -ν i) := (Real.exp_sum univ _).symm
    _ = _ := by rw [sum_neg_distrib]
theorem Qgh (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ Real.exp (-(∑ p ∈ P, 1 / (p : ℝ))) := by
  have hp (p : P) : 1 / (p : ℝ) ≤ 1 := by
    have hpr : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hP p p.property
    exact (div_le_one (by linarith : (0 : ℝ) < (p : ℕ))).mpr (by linarith)
  have hh := Qgi (fun p : P => 1 / (p : ℝ)) hp
  rw [← prod_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 - 1 / (p : ℝ)),
    ← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 / (p : ℝ))] at hh
  exact hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime
def QcI : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    |(∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ)) - Real.log (Real.log y)| ≤ C
lemma QcD (y : ℝ) (p : ℕ) (hp : p ∈ sievePrimesUpTo y) :
    Nat.Prime p := (mem_filter.mp hp).2
lemma QgD (y : ℝ) (hy : 0 ≤ y) (p : ℕ)
    (hp : p ∈ sievePrimesUpTo y) : (p : ℝ) ≤ y := by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)
lemma QgB (y : ℝ) (hy : 0 ≤ y) :
    ((sievePrimesUpTo y).card : ℝ) ≤ y := by
  have hs : sievePrimesUpTo y ⊆ Icc 1 ⌊y⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(QcD y p hp).pos,
      mem_Iic.mp (mem_filter.mp hp).1⟩
  have hc : (sievePrimesUpTo y).card ≤ ⌊y⌋₊ := by
    simpa using card_le_card hs
  exact (show ((sievePrimesUpTo y).card : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast hc).trans
    (Nat.floor_le hy)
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
lemma Qbv {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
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
theorem QcE {x : ℝ} :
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
    QcE ▸ sum_log_ge hx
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
    rw [Finset.sum_add_distrib, QcE]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
theorem QcF (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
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
private lemma QbK :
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
private lemma Qbm :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma Qb4 :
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
private lemma QcG :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma Qb3 :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' Qb4 Qbm QcG
private lemma QdU :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' Qb4 Qbm QcG]
  ring_nf
private lemma QgJ :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact QbK.summable_of_integrableOn_Ioi_zero Qb3 Qbm
private lemma QgF :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact QbK.tsum_add_one_le_integral Qb3 Qbm
  _ = _ := by
    exact QdU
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
    · exact QgJ.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [QgF]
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
theorem QgG {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ QgG  hx⟩
lemma QbI {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [Qbv hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← QbI (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← QbI (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← QbI (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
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
private theorem Qbl {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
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
private theorem Qa7 {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (Qbl c hx)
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
lemma QdW {x : ℝ} (hx : 2 ≤ x) :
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
lemma QdX {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
private theorem Qb2 {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (Qbl c hx) ?_ using 1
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
theorem QgH (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring
theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← Qbv (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, Qbv (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [QcF]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [Qbv (Nat.le_floor (by grind)) (by simp), ← sum_filter, QcF]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [QdW hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (Qa7 (by rfl)) (Qa7 hx)]
      ring
  · exact QdX hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact Qa7 (x := 2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (Qbl (-2 - E₁) hx)
            (Qa7 hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := Qb2 (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (Qa7 hx)
            (Qbl (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := Qb2 (log 4 + 4) hx
    grw [this]
    grind
theorem QgI : ∃ C, ∀ x, 2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)| ≤ C := by
    use |M| + (log 4 + 6 + E₁) / log 2
    intro x hx
    rw [QgH]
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
lemma QgC (x : ℝ) :
    sievePrimesUpTo x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [sievePrimesUpTo, mem_filter, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨⟨hprime.pos, hp⟩, hprime⟩
  · rintro ⟨⟨_, hp⟩, hprime⟩
    exact ⟨hp, hprime⟩
theorem Qgj : QcI := by
  obtain ⟨C, hC⟩ := Erdos970.Mertens.QgI
  refine ⟨C, fun x hx => ?_⟩
  rw [QgC]
  exact hC x hx
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtPrimeBand (P Q : ℝ) : Finset ℕ :=
  sievePrimesUpTo Q \ sievePrimesUpTo P
lemma QfX {P Q : ℝ} (hPQ : P ≤ Q) :
    sievePrimesUpTo P ⊆ sievePrimesUpTo Q := by
  intro p hp
  rcases mem_filter.mp hp with ⟨hp, hprime⟩
  exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hp).trans (Nat.floor_mono hPQ)), hprime⟩
lemma Qba {P Q : ℝ} {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : p.Prime :=
  QcD Q p (mem_sdiff.mp hp).1
lemma Qa9 {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : P < p ∧ (p : ℝ) ≤ Q := by
  have hpQ := (mem_sdiff.mp hp).1
  have hpP := (mem_sdiff.mp hp).2
  refine ⟨?_, QgD Q hQ p hpQ⟩
  by_contra hnot
  have hple : (p : ℝ) ≤ P := le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    Qba hp⟩)
lemma Qd5 {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) =
      (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
        ∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ) := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => (1 : ℝ) / p) (QfX hPQ)
theorem Qcn : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      |(∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) -
        (Real.log (Real.log Q) - Real.log (Real.log P))| ≤ C := by
  obtain ⟨C, hC⟩ := Qgj
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨2 * C, by positivity, ?_⟩
  intro P Q hP hPQ
  rw [Qd5 hPQ]
  have hQ := hP.trans hPQ
  have he : (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
      (∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) -
      (Real.log (Real.log Q) - Real.log (Real.log P)) =
      ((∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) - Real.log (Real.log Q)) -
      ((∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) - Real.log (Real.log P)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [hC Q hQ, hC P hP])
theorem Qfm : ∃ C : ℝ, 0 < C ∧
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      Real.exp (-(∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ))) ≤
        C * Real.log P / Real.log Q := by
  obtain ⟨C, hC0, hC⟩ := Qcn
  refine ⟨Real.exp C, Real.exp_pos C, ?_⟩
  intro P Q hP hPQ
  have hP1 : 1 < P := lt_of_lt_of_le (by norm_num) hP
  have hQ1 : 1 < Q := hP1.trans_le hPQ
  have hm := (abs_le.mp (hC P Q hP hPQ)).1
  calc
    _ ≤ Real.exp (C + Real.log (Real.log P) - Real.log (Real.log Q)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (Real.log_pos hP1),
        Real.exp_log (Real.log_pos hQ1)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QfE {r : ℕ} (v w : Fin r → ℕ)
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
lemma QfF {r : ℕ} (v w : Fin r → ℕ)
    (hv : ∀ i, (v i).Prime) (hw : ∀ i, (w i).Prime)
    (hprod : (∏ i, v i) = ∏ i, w i) :
    v ∘ Tuple.sort v = w ∘ Tuple.sort w := by
  have hp := ((Tuple.sort v).ofFn_comp_perm v).trans
    ((QfE v w hv hw hprod).trans ((Tuple.sort w).ofFn_comp_perm w).symm)
  exact List.ofFn_injective (hp.eq_of_pairwise'
    (Tuple.monotone_sort v).sortedLE_ofFn.pairwise
    (Tuple.monotone_sort w).sortedLE_ofFn.pairwise)
theorem Qfw {r : ℕ} (S : Finset (Fin r → ℕ))
    (hS : ∀ v ∈ S, ∀ i, (v i).Prime) (n : ℕ) :
    (S.filter (fun v => (∏ i, v i) = n)).card ≤ r.factorial := by
  let T := S.filter (fun v => (∏ i, v i) = n)
  have hcard : T.card ≤ (univ : Finset (Equiv.Perm (Fin r))).card := by
    apply card_le_card_of_injOn Tuple.sort (fun _ _ => mem_univ _)
    intro v hv w hw he
    have hv' := mem_filter.mp hv
    have hw' := mem_filter.mp hw
    have hs := QfF v w (hS v hv'.1) (hS w hw'.1)
      (hv'.2.trans hw'.2.symm)
    funext i
    have hi := congrFun hs ((Tuple.sort v).symm i)
    rw [← he] at hi
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
  simpa only [card_univ, Fintype.card_perm, Fintype.card_fin] using hcard
lemma Qcm {α : Type*} (S : Finset α) (a : α → ℂ) :
    ‖∑ i ∈ S, a i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖a i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ S, ‖a i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖a i‖)
theorem Qfu {r : ℕ} (S : Finset (Fin r → ℕ))
    (hS : ∀ v ∈ S, ∀ i, (v i).Prime) (a : (Fin r → ℕ) → ℂ) (n : ℕ) :
    ‖∑ v ∈ S.filter (fun v => (∏ i, v i) = n), a v‖ ^ 2 ≤
      (r.factorial : ℝ) * ∑ v ∈ S.filter (fun v => (∏ i, v i) = n), ‖a v‖ ^ 2 := by
  apply (Qcm _ a).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  exact_mod_cast Qfw S hS n
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped BigOperators Classical
noncomputable def Qbo (P : Finset ℕ) (a : ℕ → ℂ)
    (r n : ℕ) : ℂ :=
  ∑ v ∈ (Fintype.piFinset fun _ : Fin r => P).filter
    (fun v => (∏ i, v i) = n), ∏ i, a (v i)
lemma Qcr (P : Finset ℕ) (N r : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N)
    (v : Fin r → ℕ) (hv : v ∈ Fintype.piFinset fun _ : Fin r => P) :
    (∏ i, v i) ∈ Ioc 0 (N ^ r) := by
  have hm : ∀ i, v i ∈ P := Fintype.mem_piFinset.mp hv
  refine mem_Ioc.mpr ⟨prod_pos fun i _ => (hP _ (hm i)).pos, ?_⟩
  calc
    _ ≤ ∏ _i : Fin r, N := prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => hN _ (hm i)
    _ = _ := by simp
theorem Qft (P : Finset ℕ) (a : ℕ → ℂ)
    (N r : ℕ) (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N) :
    (∑ n ∈ Ioc 0 (N ^ r), ‖Qbo P a r n‖ ^ 2) ≤
      (r.factorial : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ^ r := by
  let S := Fintype.piFinset fun _ : Fin r => P
  have hs : ∀ v ∈ S, ∀ i, (v i).Prime := by
    intro v hv i
    exact hP _ (Fintype.mem_piFinset.mp hv i)
  calc
    _ ≤ ∑ n ∈ Ioc 0 (N ^ r), (r.factorial : ℝ) *
        ∑ v ∈ S.filter (fun v => (∏ i, v i) = n), ‖∏ i, a (v i)‖ ^ 2 := by
      apply sum_le_sum
      intro n _
      exact Qfu S hs (fun v => ∏ i, a (v i)) n
    _ = (r.factorial : ℝ) * ∑ v ∈ S, ‖∏ i, a (v i)‖ ^ 2 := by
      rw [← mul_sum]
      congr 1
      exact sum_fiberwise_of_maps_to (fun v hv => Qcr P N r hP hN v hv) _
    _ = _ := by
      congr 1
      simp only [norm_prod, ← prod_pow]
      exact (sum_pow' P (fun p => ‖a p‖ ^ 2) r).symm
lemma QfD {r : ℕ} (v : Fin r → ℕ)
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
theorem Qfs (P : Finset ℕ) (a : ℕ → ℂ)
    (N r : ℕ) (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N) (t : ℝ) :
    (Qaa P a (fun p => -Real.log (p : ℝ)) t) ^ r =
      Qaa (Ioc 0 (N ^ r)) (Qbo P a r)
        (fun n => -Real.log (n : ℝ)) t := by
  unfold Qaa
  rw [sum_pow']
  symm
  calc
    _ = ∑ n ∈ Ioc 0 (N ^ r), ∑ v ∈ (Fintype.piFinset fun _ : Fin r => P).filter
        (fun v => (∏ i, v i) = n),
          (∏ i, a (v i)) * Complex.exp (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      apply sum_congr rfl
      intro n _
      exact sum_mul _ _ _
    _ = ∑ v ∈ Fintype.piFinset fun _ : Fin r => P,
        (∏ i, a (v i)) *
          Complex.exp (((-Real.log ((∏ i, v i : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      calc
        _ = ∑ n ∈ Ioc 0 (N ^ r), ∑ v ∈ (Fintype.piFinset fun _ : Fin r => P).filter
            (fun v => (∏ i, v i) = n), (∏ i, a (v i)) *
              Complex.exp (((-Real.log ((∏ i, v i : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
          apply sum_congr rfl
          intro n _
          apply sum_congr rfl
          intro v hv
          rw [(mem_filter.mp hv).2]
        _ = _ := sum_fiberwise_of_maps_to
          (fun v hv => Qcr P N r hP hN v hv) _
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      rw [prod_mul_distrib, QfD v
        (fun i => (hP _ (Fintype.mem_piFinset.mp hv i)).pos) t]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory Set
open scoped RealInnerProductSpace
lemma Qga (F F' B : ℝ → ℝ)
    (hF : Continuous F) (hF' : ∀ t, HasDerivAt F (F' t) t)
    (hB : Continuous B) (hB0 : ∀ t, 0 ≤ B t)
    (hd : ∀ t, |F' t| ≤ B t) (a : ℝ) :
    F a ≤ ∫ t in a..(a + 1), F t + B t := by
  have hiB : IntervalIntegrable B volume a (a + 1) := hB.intervalIntegrable a (a + 1)
  have hp (y : ℝ) (hy : y ∈ Icc a (a + 1)) :
      F a ≤ F y + ∫ t in a..(a + 1), B t := by
    have hdiff : ‖F y - F a‖ ≤ ∫ t in a..y, B t := by
      apply norm_sub_le_integral_of_norm_deriv_le_of_le hy.1 hF.continuousOn
        (fun t _ => (hF' t).differentiableAt.differentiableWithinAt)
      · exact Filter.Eventually.of_forall fun t _ => by
          rw [(hF' t).deriv, Real.norm_eq_abs]
          exact hd t
      · exact hB.intervalIntegrable a y
    have hm : (∫ t in a..y, B t) ≤ ∫ t in a..(a + 1), B t :=
      intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
        (Filter.Eventually.of_forall hB0) hiB
    have he : F a - F y ≤ ‖F y - F a‖ := by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact le_abs_self _
    linarith
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + 1)
    (continuous_const.intervalIntegrable a (a + 1))
    ((hF.add continuous_const).intervalIntegrable a (a + 1)) hp
  change (∫ t in a..(a + 1), F a) ≤
    ∫ t in a..(a + 1), F t + (∫ u in a..(a + 1), B u) at hi
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hF.intervalIntegrable a (a + 1))
    (continuous_const.intervalIntegrable a (a + 1)), intervalIntegral.integral_const] at hi
  have hlen : a + 1 - a = 1 := by ring
  simp only [hlen, one_smul] at hi
  rw [intervalIntegral.integral_add (hF.intervalIntegrable a (a + 1)) hiB]
  exact hi
lemma Qf9 (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) :
    Set.Pairwise (S : Set ℝ) (fun x y => Disjoint (Set.Ioc x (x + 1))
      (Set.Ioc y (y + 1))) := by
  intro x hx y hy hne
  have h := hsep x hx y hy hne
  by_cases hxy : x ≤ y
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
    exact Ioc_disjoint_Ioc_of_le (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxy))] at h
    exact (Ioc_disjoint_Ioc_of_le (by linarith : y + 1 ≤ x)).symm
lemma Qf4 (S : Finset ℝ) (G : ℝ → ℝ)
    (hG : Continuous G) (hG0 : ∀ t, 0 ≤ G t)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (a b : ℝ) (hab : a ≤ b)
    (hS : ∀ x ∈ S, a ≤ x ∧ x + 1 ≤ b) :
    (∑ x ∈ S, ∫ t in x..(x + 1), G t) ≤ ∫ t in a..b, G t := by
  have hint (x : ℝ) : (∫ t in x..(x + 1), G t) = ∫ t in Ioc x (x + 1), G t :=
    intervalIntegral.integral_of_le (by linarith)
  simp_rw [hint]
  rw [← integral_biUnion_finset S (fun _ _ => measurableSet_Ioc)
    (Qf9 S hsep)
    (fun x _ => (hG.intervalIntegrable x (x + 1)).1),
    intervalIntegral.integral_of_le hab]
  apply setIntegral_mono_set (hG.intervalIntegrable a b).1
    (Filter.Eventually.of_forall hG0)
  exact Filter.Eventually.of_forall fun t ht => by
    obtain ⟨x, hx, ht⟩ := mem_iUnion₂.mp ht
    exact ⟨lt_of_le_of_lt (hS x hx).1 ht.1, ht.2.trans (hS x hx).2⟩
theorem QfT (S : Finset ℝ) (q q' : ℝ → ℂ)
    (hq : Continuous q) (hq' : Continuous q')
    (hd : ∀ t, HasDerivAt q (q' t) t)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (a b : ℝ) (hab : a ≤ b) (hS : ∀ x ∈ S, a ≤ x ∧ x + 1 ≤ b) :
    (∑ x ∈ S, ‖q x‖ ^ 2) ≤ ∫ t in a..b, 2 * ‖q t‖ ^ 2 + ‖q' t‖ ^ 2 := by
  let F := fun t => ‖q t‖ ^ 2
  let B := fun t => ‖q t‖ ^ 2 + ‖q' t‖ ^ 2
  have hB : Continuous B := (hq.norm.pow 2).add (hq'.norm.pow 2)
  have hder (t : ℝ) : |2 * inner ℝ (q t) (q' t)| ≤ B t := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hi := abs_real_inner_le_norm (q t) (q' t)
    dsimp only [B]
    nlinarith [sq_nonneg (‖q t‖ - ‖q' t‖)]
  calc
    _ ≤ ∑ x ∈ S, ∫ t in x..(x + 1), F t + B t := by
      apply sum_le_sum
      intro x _
      exact Qga F (fun t => 2 * inner ℝ (q t) (q' t)) B
        (hq.norm.pow 2) (fun t => (hd t).norm_sq) hB
        (fun t => by dsimp only [B]; positivity) hder x
    _ ≤ ∫ t in a..b, F t + B t :=
      Qf4 S (fun t => F t + B t) ((hq.norm.pow 2).add hB)
        (fun t => by dsimp only [F, B]; positivity)
        hsep a b hab hS
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [F, B]
      ring
lemma QeF {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) :
    HasDerivAt (Qaa S a freq)
      (Qaa S (fun i => a i * ((freq i : ℂ) * Complex.I)) freq t) t := by
  unfold Qaa
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (freq i : ℂ)).mul_const
    Complex.I).cexp.const_mul (a i)
  convert! h using 1
  · funext y
    simp only [Complex.ofReal_mul, Complex.ofRealCLM_apply]
  · simp only [Complex.ofReal_mul, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
    ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QeA (N : ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ Ioc 0 N, ‖a n * (((-Real.log (n : ℝ)) : ℂ) * Complex.I)‖ ^ 2) ≤
      (Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hn0 : 0 < n := (mem_Ioc.mp hn).1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast (mem_Ioc.mp hn).2
  have hlog0 := Real.log_nonneg hn1
  have hlogN := Real.log_le_log (by positivity : (0 : ℝ) < n) hnN
  simp only [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hlog0, mul_pow]
  calc
    _ ≤ ‖a n‖ ^ 2 * (Real.log (N : ℝ)) ^ 2 := by gcongr
    _ = _ := mul_comm _ _
theorem QeB (N : ℕ) (a : ℕ → ℂ)
    (S : Finset ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) :
    (∑ t ∈ S, ‖Qaa (Ioc 0 N) a
      (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      8 * Real.exp 1 * (T + 1 + N) * (2 + (Real.log (N : ℝ)) ^ 2) *
        ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := by
  let q := Qaa (Ioc 0 N) a (fun n => -Real.log (n : ℝ))
  let q' := Qaa (Ioc 0 N)
    (fun n => a n * (((-Real.log (n : ℝ)) : ℂ) * Complex.I))
    (fun n => -Real.log (n : ℝ))
  have hq := Qax (Ioc 0 N) a
    (fun n => -Real.log (n : ℝ))
  have hq' := Qax (Ioc 0 N)
    (fun n => a n * (((-Real.log (n : ℝ)) : ℂ) * Complex.I))
    (fun n => -Real.log (n : ℝ))
  have hder (t : ℝ) : HasDerivAt q (q' t) t := by
    simpa only [q, q', Complex.ofReal_neg] using
      QeF (Ioc 0 N) a (fun n => -Real.log (n : ℝ)) t
  have hs := QfT S q q' hq hq' hder hsep (-(T + 1)) (T + 1)
    (by linarith) (fun t ht => by
      have hh := abs_le.mp (hS t ht)
      constructor <;> linarith)
  have hm := Qce N a (show 0 < T + 1 by linarith)
  have hm' := Qce N
    (fun n => a n * (((-Real.log (n : ℝ)) : ℂ) * Complex.I))
    (show 0 < T + 1 by linarith)
  have hd := QeA N a
  have hp : 0 ≤ 8 * Real.exp 1 * (T + 1 + N) := by positivity
  calc
    _ ≤ ∫ t in -(T + 1)..(T + 1), 2 * ‖q t‖ ^ 2 + ‖q' t‖ ^ 2 := hs
    _ = 2 * (∫ t in -(T + 1)..(T + 1), ‖q t‖ ^ 2) +
        ∫ t in -(T + 1)..(T + 1), ‖q' t‖ ^ 2 := by
      have hiq : IntervalIntegrable (fun t => 2 * ‖q t‖ ^ 2) volume (-(T + 1)) (T + 1) :=
        (continuous_const.mul (hq.norm.pow 2)).intervalIntegrable _ _
      have hiq' : IntervalIntegrable (fun t => ‖q' t‖ ^ 2) volume (-(T + 1)) (T + 1) :=
        (hq'.norm.pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hiq hiq', intervalIntegral.integral_const_mul]
    _ ≤ 2 * (8 * Real.exp 1 * (T + 1 + N) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2) +
        8 * Real.exp 1 * (T + 1 + N) *
          ((Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
        (hm'.trans (mul_le_mul_of_nonneg_left hd hp))
    _ = _ := by ring
theorem Qfx (P : Finset ℕ) (a : ℕ → ℂ)
    (N r : ℕ) (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N)
    (S : Finset ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) :
    (∑ t ∈ S, ‖Qaa P a (fun p => -Real.log (p : ℝ)) t‖ ^
      (2 * r)) ≤
      8 * Real.exp 1 * (T + 1 + (N ^ r : ℕ)) *
        (2 + (Real.log (N ^ r : ℕ)) ^ 2) *
        (r.factorial : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ^ r := by
  have he (t : ℝ) : ‖Qaa P a
      (fun p => -Real.log (p : ℝ)) t‖ ^ (2 * r) =
      ‖Qaa (Ioc 0 (N ^ r)) (Qbo P a r)
        (fun n => -Real.log (n : ℝ)) t‖ ^ 2 := by
    rw [← Qfs P a N r hP hN t, norm_pow, ← pow_mul]
    rw [Nat.mul_comm]
  simp_rw [he]
  apply (QeB (N ^ r) (Qbo P a r)
    S hT hS hsep).trans
  calc
    _ ≤ (8 * Real.exp 1 * (T + 1 + (N ^ r : ℕ)) *
        (2 + (Real.log (N ^ r : ℕ)) ^ 2)) *
        ((r.factorial : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ^ r) := by
      apply mul_le_mul_of_nonneg_left (Qft P a N r hP hN)
      positivity
    _ = _ := by ring
theorem Qfq (P : Finset ℕ) (a : ℕ → ℂ)
    (N r : ℕ) (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N)
    (S : Finset ℝ) {T V : ℝ} (hT : 0 ≤ T) (hV : 0 < V)
    (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (hlarge : ∀ t ∈ S,
      V ≤ ‖Qaa P a (fun p => -Real.log (p : ℝ)) t‖) :
    (S.card : ℝ) ≤
      (8 * Real.exp 1 * (T + 1 + (N ^ r : ℕ)) *
        (2 + (Real.log (N ^ r : ℕ)) ^ 2) *
        (r.factorial : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ^ r) / V ^ (2 * r) := by
  apply (le_div_iff₀ (pow_pos hV _)).mpr
  calc
    _ = ∑ _t ∈ S, V ^ (2 * r) := by simp
    _ ≤ ∑ t ∈ S, ‖Qaa P a
        (fun p => -Real.log (p : ℝ)) t‖ ^ (2 * r) := by
      apply sum_le_sum
      intro t ht
      exact pow_le_pow_left₀ hV.le (hlarge t ht) _
    _ ≤ _ := Qfx P a N r hP hN S hT hS hsep
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qbd {F : ℝ → ℂ} (hF : Continuous F)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    IntegrableOn (fun t => ‖F t‖ ^ 2) E := by
  have hi : IntegrableOn (fun t => ‖F t‖ ^ 2) (Set.Ioc (-T) T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      ((hF.norm.pow 2).intervalIntegrable _ _)
  exact hi.mono_set hE
lemma QfR {F : ℝ → ℂ} (hF : Continuous F)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖F t‖ ^ 2) ≤ ∫ t in -T..T, ‖F t‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  exact setIntegral_mono_set
    (Qbd hF hT (Set.Subset.refl _))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall hE)
theorem QbH (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖F t‖ ^ 2) ≤
      2 * (∫ t in -T..T, ‖F t - G t‖ ^ 2) + 2 * (∫ t in E, ‖G t‖ ^ 2) := by
  have hiG := Qbd hG hT hE
  have hiD : IntegrableOn (fun t => ‖F t - G t‖ ^ 2) E :=
    Qbd (hF.sub hG) hT hE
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
      (QfR (hF.sub hG) hT hE) (by norm_num)) le_rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtRamareWeight (P : Finset ℕ) (n p : ℕ) : ℝ :=
  if p ∣ n then 1 / ((Qae P (n / p) + 1 : ℕ) : ℝ) else 0
lemma QbC (P : Finset ℕ) (n p : ℕ) :
    0 ≤ mrtRamareWeight P n p := by
  unfold mrtRamareWeight
  split_ifs <;> positivity
lemma QfN (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {p n : ℕ} (hp : p ∈ P) (hpn : p ∣ n) :
    mrtRamareWeight P n p ≤ 1 / (Qae P n : ℝ) := by
  have hcount := Qco P hP hp (n / p)
  rw [Nat.mul_div_cancel' hpn] at hcount
  have hc : Qae P n ≤ Qae P (n / p) + 1 := by
    rw [hcount]
    split_ifs <;> omega
  have hpos : (0 : ℝ) < Qae P n := by
    exact_mod_cast Qbx hp hpn
  rw [mrtRamareWeight, if_pos hpn]
  exact one_div_le_one_div_of_le hpos (by exact_mod_cast hc)
theorem Qct (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    (∑ p ∈ P, mrtRamareWeight P n p) ≤ 1 := by
  by_cases hc : Qae P n = 0
  · have hz : ∀ p ∈ P, ¬p ∣ n := by
      intro p hp hpn
      have := Qbx hp hpn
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
          exact QfN P hP hp hpn
        · simp only [mrtRamareWeight, if_neg hpn, le_refl]
      _ = 1 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, ← Qbg]
        exact mul_one_div_cancel (by exact_mod_cast hc)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
noncomputable def mrtBoundarySet (N : ℕ) (δ : ℝ) : Finset ℕ :=
  Ioc N ⌊δ * (N : ℝ)⌋₊ ∪ Ioc (2 * N) ⌊δ * (2 * N : ℕ)⌋₊
lemma Qe9 (N n : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) :
    n ∈ mrtBoundarySet N δ ↔
      (N < n ∧ (n : ℝ) ≤ δ * N) ∨
        (2 * N < n ∧ (n : ℝ) ≤ δ * (2 * N : ℕ)) := by
  have hδ0 : 0 ≤ δ := by linarith
  simp only [mrtBoundarySet, mem_union, mem_Ioc,
    Nat.le_floor_iff (mul_nonneg hδ0 (Nat.cast_nonneg N)),
    Nat.le_floor_iff (mul_nonneg hδ0 (Nat.cast_nonneg (2 * N)))]
lemma Qcb (N : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) :
    ((Ioc N ⌊δ * (N : ℝ)⌋₊).card : ℝ) ≤ (δ - 1) * N := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hl : (N : ℝ) ≤ δ * N := by nlinarith
  have hf : N ≤ ⌊δ * (N : ℝ)⌋₊ := Nat.le_floor hl
  rw [Nat.card_Ioc, Nat.cast_sub hf]
  have hu := Nat.floor_le (show 0 ≤ δ * (N : ℝ) by positivity)
  nlinarith
theorem Qef (N : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) :
    ((mrtBoundarySet N δ).card : ℝ) ≤ 3 * (δ - 1) * N := by
  have hc := card_union_le (Ioc N ⌊δ * (N : ℝ)⌋₊)
    (Ioc (2 * N) ⌊δ * (2 * N : ℕ)⌋₊)
  have hc' : ((mrtBoundarySet N δ).card : ℝ) ≤
      ((Ioc N ⌊δ * (N : ℝ)⌋₊).card : ℝ) +
        ((Ioc (2 * N) ⌊δ * (2 * N : ℕ)⌋₊).card : ℝ) := by
    exact_mod_cast hc
  have h1 := Qcb N hδ
  have h2 := Qcb (2 * N) hδ
  conv at h2 => rhs; rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith
lemma Qbp {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : δ ≤ 2)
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
theorem Qeg (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hb : ∀ n ∈ mrtBoundarySet N δ, ‖b n‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qaa (mrtBoundarySet N δ)
      (fun n => b n / (n : ℂ)) (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      96 * Real.exp 1 * (T / (N : ℝ) + 1) * (δ - 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hrange : mrtBoundarySet N δ ⊆ Ioc 0 (4 * N) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Qbp hN hδ2 hn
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
          (by exact_mod_cast (Qbp hN hδ2 hn).1.le)
      _ = ((mrtBoundarySet N δ).card : ℝ) * (1 / (N : ℝ)) ^ 2 := by simp
      _ ≤ (3 * (δ - 1) * N) * (1 / (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (Qef N hδ) (by positivity)
      _ = _ := by field_simp
  apply (Qbq (mrtBoundarySet N δ) hrange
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
noncomputable def QaW (P : Finset ℕ) (L : ℕ → ℝ)
    (N n : ℕ) : ℝ :=
  ∑ p ∈ P, mrtRamareWeight P n p *
    if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then 1 else 0
lemma Qd3 (P : Finset ℕ) (L : ℕ → ℝ) (N n : ℕ) :
    0 ≤ QaW P L N n := by
  apply sum_nonneg
  intro p _
  exact mul_nonneg (QbC P n p) (by split_ifs <;> norm_num)
lemma Qes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (L : ℕ → ℝ) (N n : ℕ) : QaW P L N n ≤ 1 := by
  apply le_trans _ (Qct P hP n)
  apply sum_le_sum
  intro p _
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]
    exact QbC P n p
lemma Qcc {X δ a p m n : ℝ} (hδ : 1 ≤ δ)
    (hm : 0 ≤ m) (hl : a ≤ p) (hu : p ≤ δ * a) (hn : p * m = n)
    (hwindow : X < a * m ∧ a * m ≤ 2 * X) :
    X < n ∧ n ≤ 2 * δ * X := by
  have h1 := mul_le_mul_of_nonneg_right hl hm
  have h2 := mul_le_mul_of_nonneg_right hu hm
  have h3 := mul_le_mul_of_nonneg_left hwindow.2 (show 0 ≤ δ by linarith)
  constructor <;> nlinarith
lemma Qeu {X δ a p m n : ℝ} (hδ : 1 ≤ δ)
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
lemma Qet (P : Finset ℕ) (L : ℕ → ℝ) (N n : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (hn : ¬((N : ℝ) < n ∧ (n : ℝ) ≤ 2 * δ * N)) :
    QaW P L N n = 0 := by
  apply sum_eq_zero
  intro p hp
  by_cases hpn : p ∣ n
  · have hmul : (p : ℝ) * (n / p : ℕ) = n := by
      exact_mod_cast Nat.mul_div_cancel' hpn
    have hw : ¬((N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N) := by
      intro h
      exact hn (Qcc hδ (Nat.cast_nonneg _) (hL p hp).1
        (hL p hp).2 hmul h)
    rw [if_neg hw, mul_zero]
  · simp only [mrtRamareWeight, if_neg hpn, zero_mul]
lemma Qer (P : Finset ℕ) (L : ℕ → ℝ) (N n : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (hn : δ * N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) :
    QaW P L N n = ∑ p ∈ P, mrtRamareWeight P n p := by
  apply sum_congr rfl
  intro p hp
  by_cases hpn : p ∣ n
  · have hmul : (p : ℝ) * (n / p : ℕ) = n := by
      exact_mod_cast Nat.mul_div_cancel' hpn
    have hw := Qeu hδ (Nat.cast_nonneg _) (hL p hp).1
      (hL p hp).2 hmul hn
    rw [if_pos hw, mul_one]
  · simp only [mrtRamareWeight, if_neg hpn, zero_mul]
noncomputable def QaK (P : Finset ℕ) (L : ℕ → ℝ)
    (N n : ℕ) : ℝ :=
  (if N < n ∧ n ≤ 2 * N then ∑ p ∈ P, mrtRamareWeight P n p else 0) -
    QaW P L N n
lemma Qej (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (L : ℕ → ℝ) (N n : ℕ) : |QaK P L N n| ≤ 1 := by
  have hc0 := Qd3 P L N n
  have hc1 := Qes P hP L N n
  have hr0 : 0 ≤ ∑ p ∈ P, mrtRamareWeight P n p :=
    sum_nonneg fun p _ => QbC P n p
  have hr1 := Qct P hP n
  unfold QaK
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
theorem Qen (P : Finset ℕ) (L : ℕ → ℝ) (N n : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (hn : n ∉ mrtBoundarySet N δ) : QaK P L N n = 0 := by
  have hnot := mt (Qe9 N n hδ).mpr hn
  unfold QaK
  by_cases hwindow : N < n ∧ n ≤ 2 * N
  · have hi : δ * N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N := by
      constructor
      · by_contra h
        exact hnot (Or.inl ⟨hwindow.1, le_of_not_gt h⟩)
      · exact_mod_cast hwindow.2
    rw [if_pos hwindow, Qer P L N n hδ hL hi, sub_self]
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
    rw [if_neg hwindow, Qet P L N n hδ hL ho, sub_self]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qal (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ^ 2 ∣ n then 1 else 0
lemma QbB (P : Finset ℕ) (n : ℕ) :
    0 ≤ Qal P n := by
  unfold Qal
  exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
lemma QfC (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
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
    rw [Qcd (pow_pos hp.pos 2)]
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
    rw [Qcd (Nat.mul_pos (pow_pos hp.pos 2) (pow_pos hq.pos 2)),
      if_neg hpq, zero_add]
    convert! (Nat.cast_div_le (m := N) (n := p ^ 2 * q ^ 2) :
      ((N / (p ^ 2 * q ^ 2) : ℕ) : ℝ) ≤ (N : ℝ) / (p ^ 2 * q ^ 2 : ℕ)) using 1
    push_cast
    ring
theorem Qcq (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (Qal P n) ^ 2) ≤
      (N : ℝ) * ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
        (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have he (n : ℕ) : (Qal P n) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, (if p ^ 2 ∣ n then (1 : ℝ) else 0) *
        (if q ^ 2 ∣ n then (1 : ℝ) else 0) := by
    unfold Qal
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
      exact QfC N p q (hP p hp) (hP q hq)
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
theorem QfA (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (2 * N), ‖b n‖ ≤ Qal P n) :
    (∑ n ∈ Ioc N (2 * N), ‖b n / (n : ℂ)‖ ^ 2) ≤
      (2 / (N : ℝ)) * ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
        (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ∑ n ∈ Ioc N (2 * N), ((Qal P n) / (N : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro n hn
      rw [norm_div, Complex.norm_natCast]
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div₀ (QbB P n) (hb n hn) hNr
        (by exact_mod_cast (mem_Ioc.mp hn).1.le)
    _ = (N : ℝ)⁻¹ ^ 2 * ∑ n ∈ Ioc N (2 * N), (Qal P n) ^ 2 := by
      simp_rw [div_eq_mul_inv, mul_pow]
      rw [← sum_mul, mul_comm]
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ∑ n ∈ Icc 1 (2 * N), (Qal P n) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩
      · exact fun _ _ _ => sq_nonneg _
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ((2 * N : ℕ) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (Qcq P hP (2 * N))
        (by positivity)
    _ = _ := by
      push_cast
      field_simp
theorem QfB (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (2 * N), ‖b n‖ ≤ Qal P n)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qaf b N t‖ ^ 2) ≤
      32 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hm := Qbq (Ioc N (2 * N)) (N := 2 * N)
    (by intro n hn; exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega,
      (mem_Ioc.mp hn).2⟩) (fun n => b n / (n : ℂ)) hT
  apply hm.trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + (2 * N : ℕ)) * ((2 / (N : ℝ)) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (QfA P hP b hN hb)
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
noncomputable def QaM (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  (if Qae P n = 0 then 0 else F n) -
    ∑ p ∈ P, if p ∣ n then
      F n / ((Qae P (n / p) + 1 : ℕ) : ℂ) else 0
theorem QfI (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (F : ℕ → ℂ) (n : ℕ) :
    ‖QaM P F n‖ ≤ ‖F n‖ * Qal P n := by
  unfold QaM
  rw [QfM P hP F n, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P, if p ^ 2 ∣ n then ‖F n‖ else 0 := by
      apply sum_le_sum
      intro p hp
      by_cases hpn : p ∣ n
      · simp only [hpn, ite_true, Nat.mul_div_cancel' hpn]
        have he : p ∣ n / p ↔ p ^ 2 ∣ n := by
          simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hpn : p ∣ n / p ↔ p * p ∣ n)
        simpa only [he] using QfL P hp (F n) (m := n / p)
      · have hs : ¬p ^ 2 ∣ n := by
          intro hn
          apply hpn
          exact dvd_trans (by simpa only [pow_two] using (dvd_mul_right p p)) hn
        simp only [hpn, hs, ite_false, sub_self, norm_zero, le_refl]
    _ = _ := by
      unfold Qal
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> simp
theorem QfK (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (F : ℕ → ℂ) (hF : OneBounded F)
    {n : ℕ} (hn : 0 < n) :
    ‖QaM P F n‖ ≤ Qal P n := by
  apply (QfI P hP F n).trans
  exact (mul_le_mul_of_nonneg_right (hF n hn) (QbB P n)).trans_eq
    (one_mul _)
theorem QfJ (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (F : ℕ → ℂ) (hF : OneBounded F)
    {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qaf (QaM P F) N t‖ ^ 2) ≤
      32 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  apply QfB P hP _ hN _ hT
  intro n hn
  exact QfK P hP F hF (hN.trans (mem_Ioc.mp hn).1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qa2 (P : Finset ℕ) (F : ℕ → ℂ)
    (n : ℕ) : ℂ := F n * ((∑ p ∈ P, mrtRamareWeight P n p : ℝ) : ℂ)
noncomputable def QaL (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) (F : ℕ → ℂ) (t : ℝ) : ℂ :=
  Qaa (Ioc 0 (4 * N))
    (fun n => F n * (QaW P L N n : ℂ) / (n : ℂ))
    (fun n => -Real.log (n : ℝ)) t
noncomputable def Qa8 (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) (δ : ℝ) (F : ℕ → ℂ) (t : ℝ) : ℂ :=
  Qaa (mrtBoundarySet N δ)
    (fun n => F n * (QaK P L N n : ℂ) / (n : ℂ))
    (fun n => -Real.log (n : ℝ)) t
lemma QeD (b : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    Qaf b N t =
      Qaa (Ioc 0 (4 * N))
        (fun n => (if N < n ∧ n ≤ 2 * N then b n else 0) / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) t := by
  unfold Qaf Qaa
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
theorem Qel (P : Finset ℕ) (L : ℕ → ℝ)
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (F : ℕ → ℂ) (t : ℝ) :
    Qaf (Qa2 P F) N t -
        QaL P L N F t =
      Qa8 P L N δ F t := by
  rw [QeD]
  unfold QaL Qa8 Qaa
  rw [← sum_sub_distrib]
  calc
    _ = ∑ n ∈ Ioc 0 (4 * N),
        (F n * (QaK P L N n : ℂ) / (n : ℂ)) *
          Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
      apply sum_congr rfl
      intro n _
      unfold Qa2 QaK
      by_cases hn : N < n ∧ n ≤ 2 * N
      · simp only [if_pos hn, Complex.ofReal_sub]
        ring
      · simp only [if_neg hn, Complex.ofReal_sub, Complex.ofReal_zero]
        ring
    _ = _ := by
      symm
      apply sum_subset
      · intro n hn
        obtain ⟨hn1, hn2⟩ := Qbp hN hδ2 hn
        exact mem_Ioc.mpr ⟨by omega, hn2⟩
      · intro n _ hn
        dsimp only
        rw [Qen P L N n hδ hL hn,
          Complex.ofReal_zero, mul_zero, zero_div, zero_mul]
lemma Qek (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) (N : ℕ)
    (F : ℕ → ℂ) (hF : OneBounded F) {n : ℕ} (hn : 0 < n) :
    ‖F n * (QaK P L N n : ℂ)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (hF n hn) (Qej P hP L N n)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
theorem Qem (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (F : ℕ → ℂ) (hF : OneBounded F) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qa8 P L N δ F t‖ ^ 2) ≤
      96 * Real.exp 1 * (T / (N : ℝ) + 1) * (δ - 1) := by
  apply Qeg
    (fun n => F n * (QaK P L N n : ℂ)) hN hδ hδ2 _ hT
  intro n hn
  exact Qek P hP L N F hF
    (hN.trans (Qbp hN hδ2 hn).1)
lemma Qgd (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    (∑ p ∈ P, if p ∣ n then
      F n / ((Qae P (n / p) + 1 : ℕ) : ℂ) else 0) =
      Qa2 P F n := by
  unfold Qa2
  rw [Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro p _
  unfold mrtRamareWeight
  by_cases hp : p ∣ n
  · simp only [hp, ite_true, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    ring
  · simp only [hp, ite_false, Complex.ofReal_zero, mul_zero]
noncomputable def Qaq (P : Finset ℕ) (F : ℕ → ℂ)
    (n : ℕ) : ℂ := if Qae P n = 0 then 0 else F n
lemma Qf6 (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    Qaq P F n =
      QaM P F n + Qa2 P F n := by
  unfold Qaq QaM
  rw [Qgd]
  ring
lemma QeC (a b : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    Qaf (fun n => a n + b n) N t =
      Qaf a N t + Qaf b N t := by
  unfold Qaf Qaa
  simp only [add_div, add_mul, sum_add_distrib]
theorem Qeo (P : Finset ℕ) (L : ℕ → ℝ)
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (F : ℕ → ℂ) (t : ℝ) :
    Qaf (Qaq P F) N t -
        QaL P L N F t =
      Qaf (QaM P F) N t +
        Qa8 P L N δ F t := by
  have hs : Qaq P F =
      fun n => QaM P F n + Qa2 P F n :=
    funext (Qf6 P F)
  rw [hs, QeC]
  rw [← Qel P L hN hδ hδ2 hL F t]
  ring
theorem Qep (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (F : ℕ → ℂ) (hF : OneBounded F) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qaf (Qaq P F) N t -
      QaL P L N F t‖ ^ 2) ≤
      192 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) := by
  let A := Qaf (QaM P F) N
  let B := Qa8 P L N δ F
  have hA : Continuous A := Qax _ _ _
  have hB : Continuous B := Qax _ _ _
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
  simp_rw [Qeo P L hN hδ hδ2 hL F]
  change (∫ t in -T..T, ‖A t + B t‖ ^ 2) ≤ _
  apply hmajor.trans
  have hma := QfJ P hP F hF hN hT
  have hmb := Qem P hP L hN hδ hδ2 F hF hT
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
noncomputable def Qap (F : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  F n / (n : ℂ) * Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I)
noncomputable def Qah (P : Finset ℕ) (F : ℕ → ℂ)
    (N : ℕ) (a t : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 (4 * N),
    if (N : ℝ) < a * m ∧ a * m ≤ 2 * N then
      Qap F m t / ((Qae P m + 1 : ℕ) : ℂ)
    else 0
lemma Qez (F A B : ℕ → ℂ)
    {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hF : F (p * m) = A p * B m) (t : ℝ) :
    Qap F (p * m) t =
      Qap A p t * Qap B m t := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have he : Complex.exp (((-Real.log ((p * m : ℕ) : ℝ)) * t : ℝ) * Complex.I) =
      Complex.exp (((-Real.log (p : ℝ)) * t : ℝ) * Complex.I) *
        Complex.exp (((-Real.log (m : ℝ)) * t : ℝ) * Complex.I) := by
    rw [Nat.cast_mul, Real.log_mul hpR.ne' hmR.ne', neg_add, add_mul,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  unfold Qap
  rw [hF, Nat.cast_mul, he]
  ring
lemma Qeq (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) (F : ℕ → ℂ) (t : ℝ) :
    QaL P L N F t =
      ∑ p ∈ P, ∑ n ∈ Icc 1 (4 * N),
        if p ∣ n then
          if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then
            Qap F n t /
              ((Qae P (n / p) + 1 : ℕ) : ℂ)
          else 0
        else 0 := by
  unfold QaL Qaa QaW
  simp only [Complex.ofReal_sum, mul_sum, sum_div, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [show Ioc 0 (4 * N) = Icc 1 (4 * N) by ext n; simp only [mem_Ioc, mem_Icc]; omega]
  apply sum_congr rfl
  intro n _
  unfold mrtRamareWeight Qap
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
noncomputable def Qai {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  if mrtTypical J P n then F n else 0
lemma QbD {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F) :
    OneBounded (Qai J P F) := by
  intro n hn
  unfold Qai
  split_ifs
  · exact hF n hn
  · simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qbc (P : Finset ℕ)
    (active : ℕ → ℕ → Prop) (C A B : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P, if p ∣ n ∧ active p n then
    (C n - A p * B (n / p)) / ((Qae P (n / p) + 1 : ℕ) : ℂ)
  else 0
theorem Qfv (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (active : ℕ → ℕ → Prop) (C A B : ℕ → ℂ)
    (hC : OneBounded C) (hA : OneBounded A) (hB : OneBounded B)
    (hproduct : ∀ p ∈ P, ∀ m, 0 < m → ¬p ∣ m → C (p * m) = A p * B m)
    {n : ℕ} (hn : 0 < n) :
    ‖Qbc P active C A B n‖ ≤ 2 * Qal P n := by
  unfold Qbc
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
      unfold Qal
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
theorem Qfy (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (4 * N), ‖b n‖ ≤ 2 * Qal P n) :
    (∑ n ∈ Ioc N (4 * N), ‖b n / (n : ℂ)‖ ^ 2) ≤
      (16 / (N : ℝ)) * ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
        (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ∑ n ∈ Ioc N (4 * N), ((2 * Qal P n) / (N : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro n hn
      rw [norm_div, Complex.norm_natCast]
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div₀ (mul_nonneg (by norm_num) (QbB P n))
        (hb n hn) hNr
        (by exact_mod_cast (mem_Ioc.mp hn).1.le)
    _ = (4 * (N : ℝ)⁻¹ ^ 2) * ∑ n ∈ Ioc N (4 * N), (Qal P n) ^ 2 := by
      have he (n : ℕ) : ((2 * Qal P n) / (N : ℝ)) ^ 2 =
          (4 * (N : ℝ)⁻¹ ^ 2) * (Qal P n) ^ 2 := by ring
      simp_rw [he]
      rw [← mul_sum]
    _ ≤ (4 * (N : ℝ)⁻¹ ^ 2) * ∑ n ∈ Icc 1 (4 * N), (Qal P n) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩
      · exact fun _ _ _ => sq_nonneg _
    _ ≤ (4 * (N : ℝ)⁻¹ ^ 2) * ((4 * N : ℕ) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (Qcq P hP (4 * N))
        (by positivity)
    _ = _ := by
      push_cast
      field_simp
      ring
theorem Qfz (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (4 * N), ‖b n‖ ≤ 2 * Qal P n)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qaa (Ioc N (4 * N))
      (fun n => b n / (n : ℂ)) (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      512 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hm := Qbq (Ioc N (4 * N)) (N := 4 * N)
    (by intro n hn; exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega,
      (mem_Ioc.mp hn).2⟩) (fun n => b n / (n : ℂ)) hT
  apply hm.trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + (4 * N : ℕ)) * ((16 / (N : ℝ)) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (Qfy P hP b hN hb)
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
lemma Qfn (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) {δ : ℝ} (hδ : 1 ≤ δ)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (hδ2 : δ ≤ 2) {p : ℕ} (hp : p ∈ P) (hp0 : 0 < p)
    (A B : ℕ → ℂ) (t : ℝ) :
    Qap A p t * Qah P B N (L p) t =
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
      Qap F n t / ((Qae P (n / p) + 1 : ℕ) : ℂ)
    else 0
  have he := QbP G p (4 * N) hp0
  simp only [Qbu, Qbt, ite_mul, one_mul, zero_mul] at he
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
    have hpm := (Qcc hδ (show (0 : ℝ) ≤ m by positivity)
      (hL p hp).1 (hL p hp).2 rfl hw).2
    have hmul : (p : ℝ) * m ≤ (4 * N : ℕ) := by
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      push_cast
      nlinarith
    have hnat : p * m ≤ 4 * N := by exact_mod_cast hmul
    exact hout (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (Nat.le_div_iff_mul_le hp0).mpr (by simpa only [Nat.mul_comm] using hnat)⟩)
  rw [hexpand]
  unfold Qah
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  dsimp only [G]
  rw [Nat.mul_div_cancel_left m hp0]
  by_cases hw : (N : ℝ) < L p * m ∧ L p * m ≤ 2 * N
  · rw [if_pos hw, if_pos hw,
      Qez F A B hp0 (mem_Icc.mp hm).1 (hf m)]
    ring
  · simp only [if_neg hw, mul_zero]
noncomputable def Qbb (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) (C A B : ℕ → ℂ) : ℕ → ℂ :=
  Qbc P
    (fun p n => (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N)
    C A B
lemma Qfp (P : Finset ℕ) (L : ℕ → ℝ)
    (hL : ∀ p ∈ P, L p ≤ p) (N : ℕ) (C A B : ℕ → ℂ)
    {n : ℕ} (hn : n ≤ N) : Qbb P L N C A B n = 0 := by
  unfold Qbb Qbc
  apply sum_eq_zero
  intro p hp
  apply if_neg
  rintro ⟨hd, hlo, _⟩
  have hprod : L p * (n / p : ℕ) ≤ (n : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (hL p hp) (show (0 : ℝ) ≤ (n / p : ℕ) by positivity)
    simpa only [← Nat.cast_mul, Nat.mul_div_cancel' hd] using hh
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hn
  linarith
theorem Qe4 (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) (N : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (C A B : ℕ → ℂ) (t : ℝ) :
    QaL P L N C t -
      (∑ p ∈ P, Qap A p t * Qah P B N (L p) t) =
      Qaa (Ioc N (4 * N))
        (fun n => Qbb P L N C A B n / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) t := by
  have hex : (∑ p ∈ P, Qap A p t * Qah P B N (L p) t) =
      ∑ p ∈ P, ∑ n ∈ Icc 1 (4 * N), if p ∣ n then
        if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then
          ((A p * B (n / p)) / (n : ℂ) *
            Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I)) /
              ((Qae P (n / p) + 1 : ℕ) : ℂ)
        else 0
      else 0 := by
    apply sum_congr rfl
    intro p hp
    exact Qfn P L N hδ hL hδ2 hp (hP p hp).pos A B t
  rw [Qeq, hex, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  unfold Qaa
  calc
    _ = ∑ n ∈ Icc 1 (4 * N),
        (Qbb P L N C A B n / (n : ℂ)) *
          Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
      apply sum_congr rfl
      intro n _
      unfold Qbb Qbc
      rw [sum_div, sum_mul]
      apply sum_congr rfl
      intro p _
      by_cases hd : p ∣ n
      · by_cases hw : (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N
        · simp only [hd, hw, ite_true, and_self, Qap]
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
        rw [Qfp P L (fun p hp => (hL p hp).1) N C A B hnN]
        simp
theorem Qe5 (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (C A B : ℕ → ℂ) (hC : OneBounded C) (hA : OneBounded A) (hB : OneBounded B)
    (hproduct : ∀ p ∈ P, ∀ m, 0 < m → ¬p ∣ m → C (p * m) = A p * B m)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖QaL P L N C t -
      (∑ p ∈ P, Qap A p t * Qah P B N (L p) t)‖ ^ 2) ≤
      512 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  simp_rw [Qe4 P hP L N hδ hδ2 hL C A B]
  apply Qfz P hP _ hN _ hT
  intro n hn
  exact Qfv P hP _ C A B hC hA hB hproduct
    (hN.trans (mem_Ioc.mp hn).1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QaZ (P : Finset ℕ) (F : ℕ → ℂ)
    (N : ℕ) (a : ℝ) : Continuous (Qah P F N a) := by
  unfold Qah
  apply continuous_finsetSum
  intro m _
  by_cases hw : (N : ℝ) < a * m ∧ a * m ≤ 2 * N
  · simp only [if_pos hw]
    unfold Qap
    fun_prop
  · simp only [if_neg hw]
    exact continuous_const
lemma QeX {κ : Type*} [DecidableEq κ]
    (K : Finset κ) (P : Finset ℕ) (bin : ℕ → κ)
    (hbin : ∀ p ∈ P, bin p ∈ K) (lower : κ → ℝ) (N : ℕ)
    (A B : ℕ → ℂ) (t : ℝ) :
    (∑ p ∈ P, Qap A p t * Qah P B N (lower (bin p)) t) =
      ∑ k ∈ K,
        Qaa (P.filter (fun p => bin p = k))
          (fun p => A p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t *
        Qah P B N (lower k) t := by
  rw [← sum_fiberwise_of_maps_to hbin]
  apply sum_congr rfl
  intro k _
  unfold Qaa
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  have hbp := (mem_filter.mp hp).2
  simp only [Qap, hbp]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped BigOperators
lemma Qc2 {T : ℝ} (hT : 2 ≤ T) :
    Real.exp (1 / T) ≤ 1 + 2 / T := by
  have hTp : 0 < T := by linarith
  have hinv : 0 ≤ 1 / T := by positivity
  have hi1 : 1 / T ≤ 1 := (div_le_one hTp).mpr (by linarith)
  have he := Real.abs_exp_sub_one_le (x := 1 / T) (by rwa [abs_of_nonneg hinv])
  rw [abs_of_nonneg hinv] at he
  have hh := (le_abs_self (Real.exp (1 / T) - 1)).trans he
  simp only [div_eq_mul_inv, one_mul] at hh ⊢
  linarith
lemma Qdm {T u : ℝ} (hT : 2 ≤ T)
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
theorem Qdl [Fact QaH] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (T u : ℝ) (P : Finset ℕ), B ≤ T → 1 ≤ u → T ^ 2 ≤ Real.exp u →
      (∀ p ∈ P, p.Prime ∧ u ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ u + 1 / T) →
      (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤ C / T := by
  obtain ⟨C, B, hC, hB, hcount⟩ := (Fact.out (p := QaH))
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
  have hlog : u / 2 ≤ Real.log H := Qdm hT hscale
  have hlogp : 0 < Real.log H := lt_of_lt_of_le (by positivity) hlog
  have hupper : Real.exp (u + 1 / T) ≤ Real.exp u + 2 * Real.exp u / T := by
    rw [Real.exp_add]
    have hh := mul_le_mul_of_nonneg_left (Qc2 hT) he.le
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical ComplexConjugate
lemma Qey (N : ℕ) {a : ℝ} (ha : 1 ≤ a) :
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
lemma Qex (N : ℕ) {a : ℝ} (ha : 0 < a)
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
lemma Qew (P : Finset ℕ) (F : ℕ → ℂ)
    (N : ℕ) {a : ℝ} (ha : 1 ≤ a) (t : ℝ) :
    Qah P F N a t =
      Qaa (Ioc ⌊(N : ℝ) / a⌋₊ ⌊(2 * N : ℝ) / a⌋₊)
        (fun n => (F n / ((Qae P n + 1 : ℕ) : ℂ)) / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) t := by
  unfold Qah
  rw [← sum_filter, Qey N ha]
  unfold Qaa
  apply sum_congr rfl
  intro n _
  unfold Qap
  ring
lemma QfO (P : Finset ℕ) (F : ℕ → ℂ)
    (hF : OneBounded F) :
    OneBounded (fun n => F n / ((Qae P n + 1 : ℕ) : ℂ)) := by
  intro n hn
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_one (by positivity : (0 : ℝ) < (Qae P n + 1 : ℕ))).mpr
  exact (hF n hn).trans (by norm_num)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QfQ {ι : Type*} (J : Finset ι)
    (Q R : ι → ℝ → ℂ) (hR : ∀ j ∈ J, Continuous (R j)) (A : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hQ : ∀ j ∈ J, ∀ t ∈ E, ‖Q j t‖ ≤ A j) :
    (∫ t in E, ‖∑ j ∈ J, Q j t * R j t‖ ^ 2) ≤
      (J.card : ℝ) * ∑ j ∈ J, (A j) ^ 2 * (∫ t in E, ‖R j t‖ ^ 2) := by
  have hi (j : ι) (hj : j ∈ J) := Qbd (hR j hj) hT hE
  calc
    _ ≤ ∫ t in E, (J.card : ℝ) * ∑ j ∈ J, (A j) ^ 2 * ‖R j t‖ ^ 2 := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((integrable_finsetSum J (fun j hj => (hi j hj).const_mul ((A j) ^ 2))).const_mul _)
      intro t ht
      apply (Qcm J (fun j => Q j t * R j t)).trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro j hj
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hQ j hj t ht) 2) (sq_nonneg _)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum J (fun j hj => (hi j hj).const_mul ((A j) ^ 2))]
      simp only [integral_const_mul]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qa1 {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (j : ℕ) : Set ℝ :=
  {t | ∀ k ∈ K j, ‖Q j k t‖ ≤ A j k}
noncomputable def mrtNoSmallBand {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (J : ℕ) : Set ℝ :=
  (⋃ j ∈ range J, Qa1 K Q A j)ᶜ
lemma QfZ {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) (j : ℕ) :
    MeasurableSet (Qa1 K Q A j) := by
  have he : Qa1 K Q A j =
      ⋂ k ∈ K j, {t | ‖Q j k t‖ ≤ A j k} := by
    ext t
    simp [Qa1]
  rw [he]
  exact (K j).measurableSet_biInter (fun k _ =>
    (isClosed_le (hQ j k).norm continuous_const).measurableSet)
lemma Qfd {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) (J : ℕ) :
    MeasurableSet (mrtNoSmallBand K Q A J) :=
  ((range J).measurableSet_biUnion (fun j _ =>
    QfZ K Q A hQ j)).compl
theorem Qfc {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) {J j : ℕ} (hj : j < J)
    {t : ℝ} (ht : t ∈ mrtNoSmallBand K Q A J) :
    ∃ k ∈ K j, A j k < ‖Q j k t‖ := by
  have hn : t ∉ Qa1 K Q A j := by
    intro hsmall
    exact ht (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨mem_range.mpr hj, hsmall⟩⟩)
  simp only [Qa1, Set.mem_ofPred_eq, not_forall, not_le, exists_prop] at hn
  exact hn
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qfj {ι : Type*} (I : Finset ι)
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
noncomputable def Qaj (Y u : ℝ) : ℕ :=
  ⌈Real.log u / Real.log Y⌉₊
lemma Qbf {Y : ℝ} (hY : 0 < Y) (r : ℕ) :
    Y ^ r = Real.exp ((r : ℝ) * Real.log Y) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hY]
  congr 1
  ring
theorem QbE {Y u : ℝ} (hY : 1 < Y) (hu : 1 ≤ u) :
    u ≤ Y ^ Qaj Y u ∧
      Y ^ Qaj Y u ≤ u * Y ∧
      (Qaj Y u : ℝ) < Real.log u / Real.log Y + 1 := by
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hquot : 0 ≤ Real.log u / Real.log Y :=
    div_nonneg (Real.log_nonneg hu) hlogY.le
  have hlo : Real.log u / Real.log Y ≤ (Qaj Y u : ℝ) :=
    Nat.le_ceil _
  have hhi : (Qaj Y u : ℝ) < Real.log u / Real.log Y + 1 :=
    Nat.ceil_lt_add_one hquot
  refine ⟨?_, ?_, hhi⟩
  · calc
      u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
      _ ≤ Real.exp ((Qaj Y u : ℝ) * Real.log Y) :=
        Real.exp_le_exp.mpr ((div_le_iff₀ hlogY).mp hlo)
      _ = _ := (Qbf hY0 _).symm
  · have hh : (Qaj Y u : ℝ) * Real.log Y <
        Real.log u + Real.log Y := by
      have hh := (mul_lt_mul_of_pos_right hhi hlogY)
      rw [add_mul, div_mul_cancel₀ _ hlogY.ne', one_mul] at hh
      exact hh
    calc
      _ = Real.exp ((Qaj Y u : ℝ) * Real.log Y) :=
        Qbf hY0 _
      _ ≤ Real.exp (Real.log u + Real.log Y) := Real.exp_le_exp.mpr hh.le
      _ = u * Y := by rw [Real.exp_add, Real.exp_log hu0, Real.exp_log hY0]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def avoidsEvents {ι α : Type*} (P : Finset ι) (E : ι → α → Prop) (x : α) : Prop :=
  ∀ i ∈ P, ¬E i x
def Qam {ι α : Type*} (E : ι → α → Prop) (S : Finset ι) (x : α) : Prop :=
  ∀ i ∈ S, E i x
noncomputable def QaN {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (j : ℕ) (x : α) : ℝ :=
  ∑ S ∈ P.powersetCard j, if Qam E S x then 1 else 0
noncomputable def QaG {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) : ℝ :=
  ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * QaN P E j x
lemma QcT {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (j : ℕ) (x : α) :
    QaN P E j x = ((P.filter (fun i => E i x)).card.choose j : ℝ) := by
  have hfilter : (P.powersetCard j).filter (fun S => Qam E S x) =
      (P.filter (fun i => E i x)).powersetCard j := by
    apply Finset.ext
    intro S
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
    simp only [Qam]
    constructor
    · rintro ⟨⟨hS, hcard⟩, hE⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨hS hi, hE i hi⟩, hcard⟩
    · rintro ⟨hS, hcard⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (hS hi)).1, hcard⟩,
        fun i hi => (mem_filter.mp (hS hi)).2⟩
  unfold QaN
  rw [← sum_filter, hfilter]
  simp
lemma QcH {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    QaG P E r x =
      ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j *
        ((P.filter (fun i => E i x)).card.choose j : ℝ) := by
  simp only [QaG, QcT]
lemma QbN {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (x : α) :
    avoidsEvents P E x ↔ (P.filter (fun i => E i x)).card = 0 := by
  simp only [avoidsEvents, card_eq_zero, filter_eq_empty_iff]
lemma QcA (n r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) =
      (-1 : ℝ) ^ r * (n.choose r : ℝ) := by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := r))
lemma QbJ (r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ)) = 1 := by
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp
  · intro h
    exact False.elim (h (mem_range.mpr (Nat.zero_lt_succ r)))
lemma QcS (k r : ℕ) :
    (if k = 0 then (1 : ℝ) else 0) ≤
      ∑ j ∈ range (2 * r + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) := by
  cases k with
  | zero => simp only [ite_true]; rw [QbJ]
  | succ k =>
      rw [QcA k (2 * r)]
      have he : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
      simp only [Nat.succ_ne_zero, ite_false, he, one_mul]
      positivity
lemma Qgf (k r : ℕ) :
    (∑ j ∈ range ((2 * r + 1) + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ)) ≤
      if k = 0 then (1 : ℝ) else 0 := by
  cases k with
  | zero => simp only [ite_true]; rw [QbJ]
  | succ k =>
      rw [QcA k (2 * r + 1)]
      have he : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      simp only [Nat.succ_ne_zero, ite_false, he, neg_one_mul]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)
theorem QcJ {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    (if avoidsEvents P E x then (1 : ℝ) else 0) ≤ QaG P E (2 * r) x := by
  rw [QcH, QbN]
  simpa using QcS (P.filter (fun i => E i x)).card r
theorem QcK {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    QaG P E (2 * r + 1) x ≤
      if avoidsEvents P E x then (1 : ℝ) else 0 := by
  rw [QcH, QbN]
  simpa using Qgf (P.filter (fun i => E i x)).card r
lemma QgL {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    QaG P E (2 * r + 1) x =
      QaG P E (2 * r) x - QaN P E (2 * r + 1) x := by
  unfold QaG
  rw [sum_range_succ]
  have he : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [he]
  ring
theorem QcM {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    QaG P E (2 * r) x ≤
      (if avoidsEvents P E x then (1 : ℝ) else 0) +
        QaN P E (2 * r + 1) x := by
  have hh := QcK P E r x
  rw [QgL] at hh
  linarith
noncomputable def QaO {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, μ.probability (Qam E S)
noncomputable def QaD {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * QaO μ P E j
lemma QbL {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (j : ℕ) :
    μ.average (QaN P E j) = QaO μ P E j := by
  unfold QaN QaO FiniteLaw.probability FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
lemma QbM {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    μ.average (QaG P E r) = QaD μ P E r := by
  unfold QaG QaD FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (-1 : ℝ) ^ j * μ.average (QaN P E j) := by
      unfold FiniteLaw.average
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [QbL]
theorem bonferroni_even {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    μ.probability (avoidsEvents P E) ≤ QaD μ P E (2 * r) := by
  rw [← QbM]
  exact μ.average_mono (QcJ P E r)
theorem QcL {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    QaD μ P E (2 * r) ≤ μ.probability (avoidsEvents P E) +
      QaO μ P E (2 * r + 1) := by
  rw [← QbM, ← QbL]
  have hh := μ.average_mono (QcM P E r)
  simpa only [FiniteLaw.probability, FiniteLaw.average, mul_add, sum_add_distrib] using hh
noncomputable def QaY {ι : Type*}
    (P : Finset ι) (err : Finset ι → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), ∑ S ∈ P.powersetCard j, err S
lemma QgM {ι α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (P : Finset ι)
    (E : ι → α → Prop) (F : ι → β → Prop) (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset, S.card ≤ r →
      |μ.probability (Qam E S) -
        ν.probability (Qam F S)| ≤ err S) :
    QaD μ P E r ≤ QaD ν P F r +
      QaY P err r := by
  have heq : QaD μ P E r - QaD ν P F r =
      ∑ j ∈ range (r + 1), ∑ S ∈ P.powersetCard j,
        (-1 : ℝ) ^ j * (μ.probability (Qam E S) -
          ν.probability (Qam F S)) := by
    simp only [QaD, QaO, mul_sum,
      mul_sub, sum_sub_distrib]
  have hb : QaD μ P E r - QaD ν P F r ≤
      QaY P err r := by
    rw [heq]
    apply sum_le_sum
    intro j hj
    apply sum_le_sum
    intro S hS
    obtain ⟨hSP, hcard⟩ := mem_powersetCard.mp hS
    calc
      _ ≤ |(-1 : ℝ) ^ j * (μ.probability (Qam E S) -
          ν.probability (Qam F S))| := le_abs_self _
      _ = |μ.probability (Qam E S) -
          ν.probability (Qam F S)| := by
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ err S := herr S (mem_powerset.mpr hSP)
        (by rw [hcard]; exact Nat.le_of_lt_succ (mem_range.mp hj))
  linarith
theorem QcN {ι α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (P : Finset ι)
    (E : ι → α → Prop) (F : ι → β → Prop) (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset, S.card ≤ 2 * r →
      |μ.probability (Qam E S) -
        ν.probability (Qam F S)| ≤ err S) :
    μ.probability (avoidsEvents P E) ≤ ν.probability (avoidsEvents P F) +
      QaO ν P F (2 * r + 1) + QaY P err (2 * r) := by
  have h₁ := bonferroni_even μ P E r
  have h₂ := QgM μ ν P E F (2 * r) err herr
  have h₃ := QcL ν P F r
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
noncomputable def Qaz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i)) :
    FiniteLaw (∀ i, A i) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg (x i))
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]
lemma QcO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (f : ∀ i, A i → ℝ) :
    (Qaz μ).average (fun x => ∏ i, f i (x i)) =
      ∏ i, (μ i).average (f i) := by
  simp only [average, Qaz, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm
lemma Qbw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) :
    (Qaz μ).probability (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).probability (E i) := by
  unfold probability
  calc
    _ = (Qaz μ).average
        (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      congr 1
      funext x
      by_cases hx : ∀ i, E i (x i) <;> simp [Fintype.prod_boole, hx]
    _ = _ := QcO μ
      (fun i x => if E i x then (1 : ℝ) else 0)
lemma Qgl {α : Type*} [Fintype α] (μ : FiniteLaw α) (E : α → Prop) :
    μ.probability (fun x => ¬E x) = 1 - μ.probability E := by
  have hsum : μ.probability E + μ.probability (fun x => ¬E x) = 1 := by
    unfold probability average
    rw [← sum_add_distrib]
    calc
      _ = ∑ x, μ.weight x := by
        apply sum_congr rfl
        intro x _
        by_cases hx : E x <;> simp [hx]
      _ = 1 := μ.total
  linarith
lemma QbO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) (S : Finset ι) :
    (Qaz μ).probability (Qam (fun i x => E i (x i)) S) =
      ∏ i ∈ S, (μ i).probability (E i) := by
  have he : Qam (fun i (x : ∀ i, A i) => E i (x i)) S =
      (fun (x : ∀ i, A i) => ∀ i, i ∈ S → E i (x i)) := rfl
  rw [he, Qbw μ (fun i a => i ∈ S → E i a)]
  have hi (i : ι) : (μ i).probability (fun x => i ∈ S → E i x) =
      if i ∈ S then (μ i).probability (E i) else 1 := by
    by_cases h : i ∈ S
    · simp [h]
    · simp [probability, h]
  simp only [hi]
  simp
lemma QcP {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) :
    (Qaz μ).probability (avoidsEvents univ (fun i x => E i (x i))) =
      ∏ i, (1 - (μ i).probability (E i)) := by
  have he : avoidsEvents univ (fun i (x : ∀ i, A i) => E i (x i)) =
      (fun (x : ∀ i, A i) => ∀ i, ¬E i (x i)) := by funext x; simp [avoidsEvents]
  rw [he, Qbw μ (fun i a => ¬E i a)]
  simp only [Qgl]
end FiniteLaw
noncomputable def Qaw {ι : Type*} (P : Finset ι) (a : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, ∏ i ∈ S, a i
lemma QdT {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) (P : Finset ι) (j : ℕ) :
    QaO (FiniteLaw.Qaz μ) P
      (fun i x => E i (x i)) j = Qaw P
        (fun i => (μ i).probability (E i)) j := by
  simp only [QaO, Qaw,
    FiniteLaw.QbO]
theorem QcR {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ P, 0 ≤ a i) (j : ℕ) (t : ℝ) (ht : 0 < t) :
    Qaw P a j ≤ Real.exp (t * ∑ i ∈ P, a i) / t ^ j := by
  have hm : t ^ j * Qaw P a j =
      ∑ S ∈ P.powersetCard j, ∏ i ∈ S, t * a i := by
    unfold Qaw
    rw [mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hS).2]
  have hsub : P.powersetCard j ⊆ P.powerset := by
    intro S hS
    exact mem_powerset.mpr (mem_powersetCard.mp hS).1
  have hb : t ^ j * Qaw P a j ≤ Real.exp (t * ∑ i ∈ P, a i) := by
    rw [hm]
    calc
      _ ≤ ∑ S ∈ P.powerset, ∏ i ∈ S, t * a i := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro S hS _
        exact prod_nonneg (fun i hi => mul_nonneg ht.le
          (ha i ((mem_powerset.mp hS) hi)))
      _ = ∏ i ∈ P, (1 + t * a i) := (prod_one_add P).symm
      _ ≤ ∏ i ∈ P, Real.exp (t * a i) := by
        apply prod_le_prod
        · intro i hi
          exact add_nonneg zero_le_one (mul_nonneg ht.le (ha i hi))
        · intro i _
          linarith [Real.add_one_le_exp (t * a i)]
      _ = Real.exp (∑ i ∈ P, t * a i) := (Real.exp_sum P _).symm
      _ = _ := by rw [mul_sum]
  exact (le_div_iff₀ (pow_pos ht j)).mpr (by simpa [mul_comm] using hb)
theorem QcV {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (actual : FiniteLaw α) (E : ι → α → Prop)
    (laws : ∀ i, FiniteLaw (A i)) (bad : ∀ i, A i → Prop)
    (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ (univ : Finset ι).powerset, S.card ≤ 2 * r →
      |actual.probability (Qam E S) -
        ∏ i ∈ S, (laws i).probability (bad i)| ≤ err S) :
    actual.probability (avoidsEvents univ E) ≤
      (∏ i, (1 - (laws i).probability (bad i))) +
      Qaw univ (fun i => (laws i).probability (bad i)) (2 * r + 1) +
      QaY univ err (2 * r) := by
  have hh := QcN actual (FiniteLaw.Qaz laws) univ
    E (fun i x => bad i (x i)) r err (fun S hS hcard => by
      rw [FiniteLaw.QbO]
      exact herr S hS hcard)
  simpa only [FiniteLaw.QcP, QdT] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.Qgm {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (e : α ≃ β)
    (hweight : ∀ x, μ.weight x = ν.weight (e x)) (E : β → Prop) :
    μ.probability (fun x => E (e x)) = ν.probability E := by
  unfold FiniteLaw.probability FiniteLaw.average
  simp_rw [hweight]
  exact e.sum_comp (fun y => ν.weight y * if E y then 1 else 0)
lemma QgP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (x : ZMod (∏ i, s i)) :
    (uniformZModLaw (∏ i, s i)).weight x =
      (FiniteLaw.Qaz (fun i => uniformZModLaw (s i))).weight
        (ZMod.prodEquivPi s hcop x) := by
  simp [uniformZModLaw, FiniteLaw.Qaz, one_div,
    prod_inv_distrib, Nat.cast_prod]
theorem Qgx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (E : ∀ i, ZMod (s i) → Prop) :
    (uniformZModLaw (∏ i, s i)).probability
      (fun x => ∀ i, E i (ZMod.prodEquivPi s hcop x i)) =
      ∏ i, (uniformZModLaw (s i)).probability (E i) := by
  calc
    _ = (FiniteLaw.Qaz (fun i => uniformZModLaw (s i))).probability
        (fun x => ∀ i, E i (x i)) :=
      FiniteLaw.Qgm _ _ (ZMod.prodEquivPi s hcop).toEquiv
        (QgP s hcop) (fun x => ∀ i, E i (x i))
    _ = _ := FiniteLaw.Qbw
      (fun i => uniformZModLaw (s i)) E
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def uniformAverage {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qat (α : Type*) [Fintype α] [Nonempty α] : FiniteLaw α where
  weight _ := 1 / Fintype.card α
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]
lemma QgN {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (Qat α).average f = uniformAverage f := by
  simp only [FiniteLaw.average, Qat, ← mul_sum, uniformAverage]
  ring
lemma QdZ {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (f : ZMod D → ℝ) :
    (QaI A N hN).average f =
      uniformAverage (fun j : Fin N => f (A + (j.val : ZMod D))) := by
  rw [QdY]
  unfold uniformAverage
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => f (A + (j : ZMod D))) N).symm
lemma QgO {D N : ℕ} [NeZero D] [NeZero N]
    (A : ZMod D) (E : ZMod D → Prop) :
    (Qat (Fin N)).probability (fun j => E (A + (j.val : ZMod D))) =
      (QaI A N (NeZero.pos N)).probability E := by
  unfold FiniteLaw.probability
  rw [QgN, QdZ]
lemma Qd1 {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (E : ZMod D → Prop) :
    |(QaI A N hN).probability E - (uniformZModLaw D).probability E| ≤
      (D : ℝ) / N := by
  have hd := QcX (QaI A N hN).weight
    (uniformZModLaw D).weight (fun x => if E x then 1 else 0)
    (fun x => by split_ifs <;> norm_num)
  have hv := Qd0 A N hN
  change |(QaI A N hN).probability E -
    (uniformZModLaw D).probability E| ≤ _ at hd
  calc
    _ ≤ 2 * Qa3 (QaI A N hN).weight
        (uniformZModLaw D).weight := hd
    _ ≤ 2 * ((D : ℝ) / (2 * N)) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = _ := by ring
theorem Qgy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) :
    |(Qat (Fin N)).probability
        (fun j => ∀ i, E i (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))) i)) -
      ∏ i, (uniformZModLaw (s i)).probability (E i)| ≤ (∏ i, s i : ℕ) / (N : ℝ) := by
  rw [QgO A
    (fun x => ∀ i, E i (ZMod.prodEquivPi s hcop x i)), ← Qgx s hcop E]
  exact Qd1 A N (NeZero.pos N) _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qgw {ι : Type*} [DecidableEq ι]
    (s : ι → ℕ) (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (S : Finset ι) :
    Pairwise (fun i j : S => (s i).Coprime (s j)) := by
  intro i j hij
  exact hcop (fun h => hij (Subtype.ext h))
theorem QgE {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) (S : Finset ι) :
    |(Qat (Fin N)).probability
        (Qam (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i))) S) -
      ∏ i ∈ S, (uniformZModLaw (s i)).probability (E i)| ≤
        (∏ i ∈ S, (s i : ℝ)) / N := by
  let q : S → ℕ := fun i => s i
  have hc := Qgw s hcop S
  have hmap (j : Fin N) (i : S) :
      ZMod.prodEquivPi q hc ((A : ZMod (∏ i, q i)) + (j.val : ZMod (∏ i, q i))) i =
        ((A + j.val : ℕ) : ZMod (s i)) := by
    rw [← Nat.cast_add]
    simp only [ZMod.prodEquivPi_apply, map_natCast]
  have hh := Qgy q hc (A : ZMod (∏ i, q i)) N
    (fun i => E i)
  simp_rw [hmap] at hh
  have he : (fun j : Fin N => ∀ i : S, E i ((A + j.val : ℕ) : ZMod (s i))) =
      Qam (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i))) S := by
    funext j
    simp only [Qam, Subtype.forall]
  rw [he, Nat.cast_prod] at hh
  rw [← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (uniformZModLaw (s i)).probability (E i)),
    ← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (s i : ℝ))] at hh
  exact hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QcQ {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y : ℝ) (hY : 0 ≤ Y) (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (j : ℕ) :
    Qaw P a j ≤ ((P.card : ℝ) * Y) ^ j := by
  calc
    _ ≤ ∑ _S ∈ P.powersetCard j, Y ^ j := by
      apply sum_le_sum
      intro S hS
      obtain ⟨hSP, hcard⟩ := mem_powersetCard.mp hS
      have hh : (∏ i ∈ S, a i) ≤ ∏ _i ∈ S, Y := by
        exact prod_le_prod (fun i hi => (ha i (hSP hi)).1)
          (fun i hi => (ha i (hSP hi)).2)
      simpa only [prod_const, hcard] using hh
    _ = (P.card.choose j : ℝ) * Y ^ j := by
      simp only [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (P.card : ℝ) ^ j * Y ^ j := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hY j)
      exact_mod_cast Nat.choose_le_pow P.card j
    _ = _ := (mul_pow _ _ _).symm
lemma QgK {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y : ℝ) (hY : 0 ≤ Y) (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (R : ℕ) :
    (∑ j ∈ range (R + 1), Qaw P a j) ≤
      (R + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ R := by
  have hb : 1 ≤ (P.card : ℝ) * Y + 1 := by
    linarith [show 0 ≤ (P.card : ℝ) * Y by positivity]
  calc
    _ ≤ ∑ _j ∈ range (R + 1), ((P.card : ℝ) * Y + 1) ^ R := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ((P.card : ℝ) * Y) ^ j := QcQ P a Y hY ha j
        _ ≤ ((P.card : ℝ) * Y + 1) ^ j := by gcongr; linarith
        _ ≤ ((P.card : ℝ) * Y + 1) ^ R :=
          pow_le_pow_right₀ hb (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
lemma QgA {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (C : ℝ) (N R : ℕ) :
    QaY P (fun S => C / N * ∏ i ∈ S, a i) R =
      C / N * ∑ j ∈ range (R + 1), Qaw P a j := by
  simp only [QaY, Qaw, mul_sum]
theorem Qgz {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y C : ℝ) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (N R : ℕ) :
    QaY P (fun S => C / N * ∏ i ∈ S, a i) R ≤
      C / N * (R + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ R := by
  rw [QgA]
  exact (mul_le_mul_of_nonneg_left (QgK P a Y hY ha R)
    (div_nonneg hC (Nat.cast_nonneg N))).trans_eq (by ring)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QcW {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) (r : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (hs : ∀ i, (s i : ℝ) ≤ Y) :
    (Qat (Fin N)).probability
      (avoidsEvents univ (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i)))) ≤
      (∏ i, (1 - (uniformZModLaw (s i)).probability (E i))) +
        Qaw univ (fun i => (uniformZModLaw (s i)).probability (E i))
          (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((Fintype.card ι : ℝ) * Y + 1) ^ (2 * r) := by
  have hh := QcV (Qat (Fin N))
    (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i)))
    (fun i => uniformZModLaw (s i)) E r
    (fun S => 1 / (N : ℝ) * ∏ i ∈ S, (s i : ℝ)) (fun S _ _ => by
      exact (QgE s hcop A N E S).trans_eq (by ring))
  apply hh.trans
  gcongr
  simpa only [card_univ] using Qgz univ (fun i => (s i : ℝ))
    Y 1 hY zero_le_one (fun i _ => ⟨Nat.cast_nonneg _, hs i⟩) N (2 * r)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qgk (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    Pairwise (fun p q : P => (p : ℕ).Coprime (q : ℕ)) := by
  intro p q hpq
  exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
    (fun h => hpq (Subtype.ext h))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical BigOperators
theorem Qfk (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (A N : ℕ) [NeZero N] (r : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (hmax : ∀ p ∈ P, (p : ℝ) ≤ Y) :
    (Qat (Fin N)).probability (fun j => mrtPrimeAvoids P (A + j.val)) ≤
      Real.exp (-(∑ p ∈ P, 1 / (p : ℝ))) +
        Real.exp (2 * ∑ p ∈ P, 1 / (p : ℝ)) / (2 : ℝ) ^ (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ (2 * r) := by
  let (p : P) : NeZero (p : ℕ) := ⟨(hP p p.property).ne_zero⟩
  have hh := QcW (fun p : P => (p : ℕ)) (Qgk P hP)
    A N (fun _ x => x = 0) r Y hY (fun p => hmax p p.property)
  have he : avoidsEvents univ (fun p : P => fun j : Fin N =>
      ((A + j.val : ℕ) : ZMod (p : ℕ)) = 0) =
      (fun j => mrtPrimeAvoids P (A + j.val)) := by
    funext j
    simp only [avoidsEvents, mem_univ, forall_true_left, mrtPrimeAvoids,
      Subtype.forall, ZMod.natCast_eq_zero_iff]
  simp only [he, Qgg, Fintype.card_coe] at hh
  have ht := QcR (univ : Finset P)
    (fun p => 1 / (p : ℝ)) (fun p _ => by positivity) (2 * r + 1) 2 (by norm_num)
  have hp := Qgh P (fun p hp => (hP p hp).two_le)
  rw [prod_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)] at hp
  have hsum : (∑ p : P, 1 / (p : ℝ)) = ∑ p ∈ P, 1 / (p : ℝ) :=
    (sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => (1 : ℝ) / p)).symm
  rw [hsum] at ht
  exact hh.trans (add_le_add (add_le_add hp ht) le_rfl)
theorem Qfa : ∃ C : ℝ, 0 < C ∧
    ∀ (P Q : ℝ), 2 ≤ P → P ≤ Q → ∀ (A N : ℕ) [NeZero N] (r : ℕ),
    (Qat (Fin N)).probability
      (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A + j.val)) ≤
      C * Real.log P / Real.log Q +
        Real.exp (2 * ∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) / (2 : ℝ) ^ (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) *
          (((mrtPrimeBand P Q).card : ℝ) * Q + 1) ^ (2 * r) := by
  obtain ⟨C, hC, hprod⟩ := Qfm
  refine ⟨C, hC, ?_⟩
  intro P Q hP hPQ A N _ r
  have hQ : 0 ≤ Q := (by linarith : (0 : ℝ) ≤ P).trans hPQ
  have hh := Qfk (mrtPrimeBand P Q)
    (fun _ hp => Qba hp) A N r Q hQ
    (fun _ hp => (Qa9 (by linarith) hQ hp).2)
  exact hh.trans (add_le_add (add_le_add (hprod P Q hP hPQ) le_rfl) le_rfl)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qfl (P Q : ℝ) (hQ : 0 ≤ Q) :
    ((mrtPrimeBand P Q).card : ℝ) ≤ Q := by
  have hc : (mrtPrimeBand P Q).card ≤ (sievePrimesUpTo Q).card :=
    card_le_card sdiff_subset
  exact (show ((mrtPrimeBand P Q).card : ℝ) ≤ (sievePrimesUpTo Q).card by
    exact_mod_cast hc).trans (QgB Q hQ)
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
lemma Qec (Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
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
noncomputable def Qa0 (η : ℝ) (j : ℕ) : ℝ :=
  1 / 4 - η * (1 + 1 / (2 * ((j : ℝ) + 1)))
lemma Qb7 {η : ℝ} (hη : 0 ≤ η) (j : ℕ) :
    1 / 4 - 3 * η / 2 ≤ Qa0 η j ∧
      Qa0 η j ≤ 1 / 4 - η := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hi : (1 : ℝ) / (2 * ((j : ℝ) + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hi0 : (0 : ℝ) ≤ 1 / (2 * ((j : ℝ) + 1)) := by positivity
  unfold Qa0
  constructor
  · have hh := mul_le_mul_of_nonneg_left hi hη
    nlinarith
  · have hh := mul_nonneg hη hi0
    nlinarith
lemma Qd4 {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 6)
    (j : ℕ) : 0 ≤ Qa0 η j := by
  have hh := (Qb7 hη j).1
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtPrimeLogBin (H : ℝ) (p : ℕ) : ℕ :=
  ⌊H * Real.log (p : ℝ)⌋₊
noncomputable def Qak (H : ℝ) (k : ℕ) : ℝ :=
  Real.exp ((k : ℝ) / H)
lemma Qcp {H : ℝ} (hH : 0 < H) (k : ℕ) :
    1 ≤ Qak H k :=
  Real.one_le_exp (div_nonneg (Nat.cast_nonneg k) hH.le)
lemma QbF {H : ℝ} (hH : 0 < H) {p : ℕ} (hp : 1 ≤ p) :
    Qak H (mrtPrimeLogBin H p) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (1 / H) * Qak H (mrtPrimeLogBin H p) := by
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
lemma Qfr {H P Q : ℝ} (hH : 0 ≤ H)
    (hP : 0 < P) {p : ℕ} (hp : P ≤ p) (hq : (p : ℝ) ≤ Q) :
    mrtPrimeLogBin H p ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊ := by
  have hp0 : (0 : ℝ) < p := hP.trans_le hp
  apply mem_Icc.mpr
  constructor
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hP hp) hH)
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hq) hH)
lemma QbG {H : ℝ} (hH : 2 ≤ H) :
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
lemma Qbr {H Q : ℝ} (hH : 0 < H) (hQ : 1 ≤ Q)
    {k : ℕ} (hk : k ≤ ⌊H * Real.log Q⌋₊) : Qak H k ≤ Q := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hf : (⌊H * Real.log Q⌋₊ : ℝ) ≤ H * Real.log Q :=
    Nat.floor_le (mul_nonneg hH.le (Real.log_nonneg hQ))
  have hkR : (k : ℝ) ≤ ⌊H * Real.log Q⌋₊ := by exact_mod_cast hk
  calc
    _ ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr
      ((div_le_iff₀ hH).mpr (by nlinarith))
    _ = _ := Real.exp_log hQ0
lemma Qci {H Q P : ℝ} (hH : 0 ≤ H) (hQ : 1 ≤ Q) :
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
lemma Qcj {H P : ℝ} (hH : 1 ≤ H) (hP : 0 < P)
    {k : ℕ} (hk : ⌊H * Real.log P⌋₊ ≤ k) :
    Real.exp (-1) * P ≤ Qak H k := by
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtLogBins (H P Q : ℝ) : Finset ℕ :=
  Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def QaJ (P Q η : ℝ) : ℝ :=
  Real.exp ((1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q))
noncomputable def mrtResolution (P Q η : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) ^ 2 * QaJ P Q η
lemma Qb6 (P Q η : ℝ) : 0 < QaJ P Q η :=
  Real.exp_pos _
lemma Qd6 (P Q η : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    0 < mrtResolution P Q η j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  exact mul_pos (sq_pos_of_pos hj0) (Qb6 P Q η)
lemma Qed {P Q η : ℝ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) : QaJ P Q η ≤ P := by
  have hp0 : 0 < P := by linarith
  have hlp := Real.log_nonneg hP
  have hlq := Real.log_nonneg hQ
  have he : (1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q) ≤
      Real.log P := by nlinarith [mul_nonneg hη hlp]
  exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log hp0)
lemma QfP {P Q η : ℝ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) (j : ℕ) :
    mrtResolution P Q η j ≤ (j : ℝ) ^ 2 * P :=
  mul_le_mul_of_nonneg_left (Qed hP hQ hη) (sq_nonneg _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory Set
open scoped Classical
noncomputable def QaB (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (k : ℕ) : ℝ → ℂ :=
  Qaa (S.filter (fun p => mrtPrimeLogBin H p = k))
    (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ))
lemma Qbe (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (k : ℕ) : Continuous (QaB S F H k) :=
  Qax _ _ _
lemma Qck (S : Finset ℕ) {H P Q : ℝ} (hH : 2 ≤ H)
    (hP : 0 < P) (hprime : ∀ p ∈ S, p.Prime)
    (hrange : ∀ p ∈ S, P ≤ (p:ℝ) ∧ (p:ℝ) ≤ Q) :
    (∀ p ∈ S, mrtPrimeLogBin H p ∈ mrtLogBins H P Q) ∧
    (∀ p ∈ S, Qak H (mrtPrimeLogBin H p) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ Real.exp (1/H)*Qak H (mrtPrimeLogBin H p)) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    exact Qfr (by linarith) hP (hrange p hp).1 (hrange p hp).2
  · intro p hp
    exact QbF (by linarith) (hprime p hp).one_le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory Set
open scoped Classical
noncomputable def Qay (P Q η : ℝ) (r : ℕ) : Finset ℕ :=
  mrtLogBins (mrtResolution P Q η (r+1))
    (mrtBandLower P Q (r+1)) (mrtBandUpper Q (r+1))
noncomputable def QaS (V : ℕ → Finset ℕ) (F : ℕ → ℂ)
    (P Q η : ℝ) (r k : ℕ) : ℝ → ℂ :=
  QaB (V (r+1)) F (mrtResolution P Q η (r+1)) k
noncomputable def QaT (P Q η : ℝ) (r k : ℕ) : ℝ :=
  Real.exp (-Qa0 η r *
    Real.log (Qak (mrtResolution P Q η (r+1)) k))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qch (S : Finset ℕ) {y : ℝ} (hy : 1 ≤ y)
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
lemma Qfo (S : Finset ℕ) {y H : ℝ} (hH : 2 ≤ H)
    (hHy : H ≤ y) (hS : ∀ n ∈ S, y ≤ (n:ℝ)) :
    (∑ n ∈ S, 1/(n:ℝ)^2)+(∑ n ∈ S, 1/(n:ℝ)^2)^2+2/H ≤ 6/H := by
  let A := ∑ n ∈ S, 1/(n:ℝ)^2
  have hA0 : 0 ≤ A := sum_nonneg (fun _ _ => by positivity)
  have hA : A ≤ 2/H := (Qch S (by linarith) hS).trans
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) hHy)
  have hA1 : A ≤ 1 := hA.trans ((div_le_one (by linarith : 0 < H)).mpr hH)
  have hs : A^2 ≤ A := by nlinarith
  change A+A^2+2/H ≤ 6/H
  have he : 6/H = 3*(2/H) := by ring
  rw [he]
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
noncomputable def Qav (Y V T : ℝ) (r : ℕ) : ℝ :=
  (8*Real.exp 1*(T+1+((2*⌈Y⌉₊)^r:ℕ)) *
    (2+(Real.log ((2*⌈Y⌉₊)^r:ℕ))^2) * (r.factorial:ℝ)*(2/Y)^r)/V^(2*r)
theorem Qcv (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) {Y V T : ℝ} (hY : 1 < Y)
    (hbin : ∀ p ∈ P, Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y)
    (F : ℕ → ℂ) (hF : OneBounded F) (r : ℕ) (hT : 0 ≤ T) (hV : 0 < V)
    (S : Finset ℝ) (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t ≠ s → 1 ≤ |t-s|)
    (hlarge : ∀ t ∈ S, V ≤ ‖Qaa P
      (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖) :
    (S.card:ℝ) ≤ Qav Y V T r := by
  have hcap (p : ℕ) (hp : p ∈ P) : p ≤ 2*⌈Y⌉₊ := by
    have hh := (hbin p hp).2.trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil Y) (by norm_num : (0:ℝ) ≤ 2))
    exact_mod_cast hh
  have hmass : (∑ p ∈ P, ‖F p/(p:ℂ)‖^2) ≤ 2/Y := by
    calc
      _ ≤ ∑ p ∈ P, 1/(p:ℝ)^2 := by
        apply sum_le_sum
        intro p hp
        rw [norm_div, Complex.norm_natCast, div_pow]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact (pow_le_pow_left₀ (norm_nonneg _) (hF p (hprime p hp).pos) 2).trans_eq
          (by norm_num)
      _ ≤ _ := Qch P hY.le (fun p hp => (hbin p hp).1)
  apply (Qfq P (fun p => F p/(p:ℂ)) (2*⌈Y⌉₊) r
    hprime hcap S hT hV hS hsep hlarge).trans
  unfold Qav
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg (fun _ _ => sq_nonneg _)) hmass r) (by positivity)
end TPC
end OAI
namespace OAI
namespace TPC
theorem QfW {Y V T : ℝ} (hY : 1 ≤ Y)
    (hV : 0 < V) {r : ℕ} (hTr : T ≤ Y^r) :
    Qav Y V T r ≤
      24*Real.exp 1*(2+((r:ℝ)*Real.log (4*Y))^2)*(8*(r:ℝ))^r/V^(2*r) := by
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hc : Y ≤ (⌈Y⌉₊:ℝ) := Nat.le_ceil Y
  have hc' := Nat.ceil_lt_add_one hY0.le
  have hn1 : (1:ℝ) ≤ ((2*⌈Y⌉₊:ℕ):ℝ) := by push_cast; linarith
  have hn0 : (0:ℝ) < ((2*⌈Y⌉₊:ℕ):ℝ) := by linarith
  have hnle : ((2*⌈Y⌉₊:ℕ):ℝ) ≤ 4*Y := by push_cast; linarith
  have hnpr : (((2*⌈Y⌉₊)^r:ℕ):ℝ) ≤ (4*Y)^r := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ hn0.le hnle r
  have ht' : T ≤ (4*Y)^r := hTr.trans
    (pow_le_pow_left₀ hY0.le (by linarith) r)
  have hpow1 : (1:ℝ) ≤ (4*Y)^r := one_le_pow₀ (by linarith)
  have htime : T+1+(((2*⌈Y⌉₊)^r:ℕ):ℝ) ≤ 3*(4*Y)^r := by linarith
  have hlog : Real.log (((2*⌈Y⌉₊)^r:ℕ):ℝ) ≤ (r:ℝ)*Real.log (4*Y) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn0 hnle) (Nat.cast_nonneg _)
  have hlog0 : 0 ≤ Real.log (((2*⌈Y⌉₊)^r:ℕ):ℝ) := by
    apply Real.log_nonneg
    simpa only [Nat.cast_pow] using one_le_pow₀ hn1 (n := r)
  have hlog2 : 2+(Real.log (((2*⌈Y⌉₊)^r:ℕ):ℝ))^2 ≤
      2+((r:ℝ)*Real.log (4*Y))^2 := by
    have hh := pow_le_pow_left₀ hlog0 hlog 2
    linarith
  have hfac : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  have hb : (4*Y)^r*(r:ℝ)^r*(2/Y)^r = (8*(r:ℝ))^r := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
    ring
  unfold Qav
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 := mul_le_mul_of_nonneg_left htime (show 0 ≤ 8*Real.exp 1 by positivity)
  have h2 := mul_le_mul h1 hlog2 (by positivity) (by positivity)
  have h3 := mul_le_mul h2 hfac (by positivity) (by positivity)
  calc
    _ ≤ (8*Real.exp 1*(3*(4*Y)^r)*(2+((r:ℝ)*Real.log (4*Y))^2)*
        (r:ℝ)^r)*(2/Y)^r := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 24*Real.exp 1*(2+((r:ℝ)*Real.log (4*Y))^2)*
        ((4*Y)^r*(r:ℝ)^r*(2/Y)^r) := by ring
    _ = _ := by rw [hb]
theorem QfV {Y V T : ℝ} (hY : 1 < Y)
    (hV : 0 < V) (hT : 1 ≤ T) :
    Qav Y V T (Qaj Y T) ≤
      24*Real.exp 1*
        (2+((Qaj Y T:ℝ)*Real.log (4*Y))^2)*
        (8*(Qaj Y T:ℝ))^(Qaj Y T)/
        V^(2*Qaj Y T) :=
  QfW hY.le hV (QbE hY hT).1
theorem Qcw {Y V T : ℝ} (hY : 1 < Y)
    (hV : 0 < V) (hT : 1 < T) :
    Qav Y V T (Qaj Y T) ≤
      24*Real.exp 1*
        (2+((Qaj Y T:ℝ)*Real.log (4*Y))^2)*
        Real.exp ((Qaj Y T:ℝ)*
          (Real.log (8*(Qaj Y T:ℝ))-2*Real.log V)) := by
  let r := Qaj Y T
  have hr : 0 < r := by
    dsimp [r, Qaj]
    exact Nat.ceil_pos.mpr (div_pos (Real.log_pos hT) (Real.log_pos hY))
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have he : (8*(r:ℝ))^r/V^(2*r) =
      Real.exp ((r:ℝ)*(Real.log (8*(r:ℝ))-2*Real.log V)) := by
    rw [Qbf (by positivity), Qbf hV, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  have hh := QfV hY hV hT.le
  change Qav Y V T r ≤ _ at hh ⊢
  calc
    _ ≤ (24*Real.exp 1*(2+((r:ℝ)*Real.log (4*Y))^2))*
        ((8*(r:ℝ))^r/V^(2*r)) := by simpa only [mul_div_assoc] using hh
    _ = _ := by rw [he]
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QeS {L Y T : ℝ}
    (hL : 4 ≤ L) (hLL : 1 ≤ Real.log L)
    (hsmall : (|Real.log (432*Real.exp 1)|+436)*Real.log L ≤ L^(7/(400:ℝ)))
    (hY : 1 < Y) (hYL : L^(79/(80:ℝ)) ≤ Real.log Y)
    (hYU : Real.log Y ≤ L) (hT : 1 < T) (hTU : T ≤ Real.exp L) :
    Qav Y (L^(-100:ℝ)) T (Qaj Y T) ≤
      Real.exp (L^(3/(100:ℝ))) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hV : 0 < L^(-100:ℝ) := Real.rpow_pos_of_pos hL0 _
  let r := Qaj Y T
  have hrpos : 0 < r := by
    dsimp [r,Qaj]
    exact Nat.ceil_pos.mpr (div_pos (Real.log_pos hT) (Real.log_pos hY))
  have hr0 : (0:ℝ) < r := by exact_mod_cast hrpos
  have hlogT : Real.log T ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (by linarith : 0 < T) hTU
  have hpow1 : 1 ≤ L^(1/(80:ℝ)) := Real.one_le_rpow hL1 (by norm_num)
  have hpowL : L^(1/(80:ℝ)) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL1 (show (1/(80:ℝ)) ≤ 1 by norm_num)
  have hratio : L/L^(79/(80:ℝ)) = L^(1/(80:ℝ)) := by
    apply (div_eq_iff (Real.rpow_pos_of_pos hL0 _).ne').mpr
    rw [← Real.rpow_add hL0]
    norm_num
  have hr : (r:ℝ) ≤ 2*L^(1/(80:ℝ)) := by
    have hceil := (QbE hY hT.le).2.2.le
    change (r:ℝ) ≤ _ at hceil
    calc
      _ ≤ Real.log T/Real.log Y+1 := hceil
      _ ≤ L/L^(79/(80:ℝ))+1 := by
        have hd := (div_le_div_of_nonneg_right hlogT (Real.log_pos hY).le).trans
          (div_le_div_of_nonneg_left hL0.le (Real.rpow_pos_of_pos hL0 _) hYL)
        linarith
      _ ≤ _ := by rw [hratio]; linarith
  have hrL : (r:ℝ) ≤ 2*L := hr.trans (mul_le_mul_of_nonneg_left hpowL (by norm_num))
  have hlog4 : Real.log (4*Y) ≤ 2*L := by
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by linarith : Y ≠ 0)]
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have hrl : 0 ≤ (r:ℝ)*Real.log (4*Y) :=
    mul_nonneg hr0.le (Real.log_nonneg (by linarith))
  have hrlb : (r:ℝ)*Real.log (4*Y) ≤ 4*L^2 := by
    calc
      _ ≤ (2*L)*(2*L) := mul_le_mul hrL hlog4 (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by ring
  have hL4 : 1 ≤ L^4 := one_le_pow₀ hL1
  have hpref : 24*Real.exp 1*(2+((r:ℝ)*Real.log (4*Y))^2) ≤
      432*Real.exp 1*L^4 := by
    have hs := pow_le_pow_left₀ hrl hrlb 2
    have he : (4*L^2)^2 = 16*L^4 := by ring
    rw [he] at hs
    have ht : 2+((r:ℝ)*Real.log (4*Y))^2 ≤ 18*L^4 := by nlinarith
    calc
      _ ≤ 24*Real.exp 1*(18*L^4) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  have hlr : Real.log (8*(r:ℝ)) ≤ 16*Real.log L := by
    have hh := Real.log_le_log (by positivity : 0 < 8*(r:ℝ))
      (mul_le_mul_of_nonneg_left hrL (by norm_num : (0:ℝ) ≤ 8))
    have he : (8:ℝ)*(2*L)=16*L := by ring
    rw [he,Real.log_mul (by norm_num : (16:ℝ) ≠ 0) hL0.ne'] at hh
    have h16 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
    linarith
  have hlogV : Real.log (L^(-100:ℝ)) = -100*Real.log L := by
    rw [Real.log_rpow hL0]
  have hexp : (r:ℝ)*(Real.log (8*(r:ℝ))-2*Real.log (L^(-100:ℝ))) ≤
      432*L^(1/(80:ℝ))*Real.log L := by
    rw [hlogV]
    calc
      _ ≤ (r:ℝ)*(216*Real.log L) := mul_le_mul_of_nonneg_left (by linarith) hr0.le
      _ ≤ (2*L^(1/(80:ℝ)))*(216*Real.log L) :=
        mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by ring
  have hscalar : Real.log (432*Real.exp 1)+4*Real.log L+
      432*L^(1/(80:ℝ))*Real.log L ≤ L^(3/(100:ℝ)) := by
    have hbig : 1 ≤ L^(1/(80:ℝ))*Real.log L := one_le_mul_of_one_le_of_one_le hpow1 hLL
    have hc : Real.log (432*Real.exp 1) ≤
        |Real.log (432*Real.exp 1)| * (L^(1/(80:ℝ))*Real.log L) := by
      exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hbig)
    have hlog : Real.log L ≤ L^(1/(80:ℝ))*Real.log L :=
      le_mul_of_one_le_left (by positivity) hpow1
    calc
      _ ≤ L^(1/(80:ℝ))*((|Real.log (432*Real.exp 1)|+436)*Real.log L) := by nlinarith
      _ ≤ L^(1/(80:ℝ))*L^(7/(400:ℝ)) :=
        mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hL0.le _)
      _ = _ := by rw [← Real.rpow_add hL0]; norm_num
  have he := Qcw hY hV hT
  have hfour : Real.exp (4*Real.log L) = L^4 := by
    simpa only [Nat.cast_ofNat,Real.exp_log hL0] using
      Real.exp_nat_mul (Real.log L) 4
  change Qav Y (L^(-100:ℝ)) T r ≤ _ at he ⊢
  calc
    _ ≤ (432*Real.exp 1*L^4)*Real.exp (432*L^(1/(80:ℝ))*Real.log L) :=
      he.trans (mul_le_mul hpref (Real.exp_le_exp.mpr hexp) (by positivity) (by positivity))
    _ = Real.exp (Real.log (432*Real.exp 1)+4*Real.log L+
        432*L^(1/(80:ℝ))*Real.log L) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity : 0 < 432*Real.exp 1),
        hfour]
    _ ≤ _ := Real.exp_le_exp.mpr hscalar
theorem QeR :
    ∀ᶠ L : ℝ in atTop, ∀ Y T : ℝ, 1 < Y →
      L^(79/(80:ℝ)) ≤ Real.log Y → Real.log Y ≤ L →
      1 < T → T ≤ Real.exp L →
      Qav Y (L^(-100:ℝ)) T (Qaj Y T) ≤
        Real.exp (L^(3/(100:ℝ))) := by
  let C := |Real.log (432*Real.exp 1)|+436
  have hC : 0 < C := by dsimp [C]; positivity
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ) < 7/400 by norm_num)).bound
    (show 0 < 1/C by positivity)
  filter_upwards [hb,eventually_ge_atTop (4:ℝ),
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)))] with L hb hL hLL
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 ≤ Real.log L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg hlog0,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hb
  have hs : C*Real.log L ≤ L^(7/(400:ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hb hC.le
    have he : C*((1/C)*L^(7/(400:ℝ)))=L^(7/(400:ℝ)) := by field_simp
    simpa only [he] using hh
  intro Y T hY hYL hYU hT hTU
  exact QeS hL hLL hs hY hYL hYU hT hTU
theorem QeN :
    ∀ᶠ L : ℝ in atTop, ∀ Y T : ℝ, 1 < Y →
      L^(79/(80:ℝ)) ≤ Real.log Y → Real.log Y ≤ L →
      1 < T → T ≤ Real.exp L →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) →
      ∀ F : ℕ → ℂ, OneBounded F → ∀ S : Finset ℝ,
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
      (∀ t ∈ S, L^(-100:ℝ) ≤ ‖Qaa P
        (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖) →
      (S.card:ℝ) ≤ Real.exp (L^(3/(100:ℝ))) := by
  filter_upwards [QeR,eventually_gt_atTop (0:ℝ)] with L hL hL0
  intro Y T hY hYL hYU hT hTU P hP hbin F hF S hS hsep hlarge
  exact (Qcv P hP hY hbin F hF
    (Qaj Y T) (by linarith) (Real.rpow_pos_of_pos hL0 _)
    S hS hsep hlarge).trans (hL Y T hY hYL hYU hT hTU)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qe2 {L Y T α : ℝ}
    (hL : 4 ≤ L) (hLL : 16 ≤ Real.log L)
    (hsmall : |Real.log (432*Real.exp 1)|+6*Real.log L+Real.sqrt L ≤ L/200)
    (hY : 1 < Y) (hYL : 200*Real.log L ≤ Real.log Y)
    (hYU : Real.log Y ≤ Real.sqrt L) (hT : 1 < T) (hTU : T ≤ Real.exp L)
    (hα : 0 ≤ α) (hαu : α ≤ 6/25) :
    Qav Y (Real.exp (-α*Real.log Y)) T
      (Qaj Y T) ≤ Real.exp ((99/200:ℝ)*L) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL0 : 0 ≤ Real.log L := by linarith
  have hlogY : 1 ≤ Real.log Y := by linarith
  have hlogY0 : 0 < Real.log Y := Real.log_pos hY
  have hlogT : Real.log T ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (by linarith : 0 < T) hTU
  have hsqrt : Real.sqrt L ≤ L := Real.sqrt_le_self_iff.mpr (Or.inr hL1)
  have hYU' : Real.log Y ≤ L := hYU.trans hsqrt
  let r := Qaj Y T
  have hrpos : 0 < r := by
    dsimp [r,Qaj]
    exact Nat.ceil_pos.mpr (div_pos (Real.log_pos hT) hlogY0)
  have hr0 : (0:ℝ) < r := by exact_mod_cast hrpos
  have hr : (r:ℝ) ≤ Real.log T/Real.log Y+1 :=
    (QbE hY hT.le).2.2.le
  have hrL : (r:ℝ) ≤ 2*L := by
    have hd : Real.log T/Real.log Y ≤ L :=
      (div_le_div_of_nonneg_right hlogT hlogY0.le).trans
        (div_le_self hL0.le hlogY)
    linarith
  have hlog4 : Real.log (4*Y) ≤ 2*L := by
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by linarith : Y ≠ 0)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hrl : 0 ≤ (r:ℝ)*Real.log (4*Y) :=
    mul_nonneg hr0.le (Real.log_nonneg (by linarith))
  have hrlb : (r:ℝ)*Real.log (4*Y) ≤ 4*L^2 := by
    calc
      _ ≤ (2*L)*(2*L) := mul_le_mul hrL hlog4
        (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by ring
  have hpref : 24*Real.exp 1*(2+((r:ℝ)*Real.log (4*Y))^2) ≤
      432*Real.exp 1*L^4 := by
    have hs := pow_le_pow_left₀ hrl hrlb 2
    have hL4 : 1 ≤ L^4 := one_le_pow₀ hL1
    have he : (4*L^2)^2 = 16*L^4 := by ring
    rw [he] at hs
    have ht : 2+((r:ℝ)*Real.log (4*Y))^2 ≤ 18*L^4 := by nlinarith
    calc
      _ ≤ 24*Real.exp 1*(18*L^4) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  have hlr : Real.log (8*(r:ℝ)) ≤ 2*Real.log L := by
    have hh := Real.log_le_log (by positivity : 0 < 8*(r:ℝ))
      (mul_le_mul_of_nonneg_left hrL (by norm_num : (0:ℝ) ≤ 8))
    rw [show (8:ℝ)*(2*L)=16*L by ring,
      Real.log_mul (by norm_num : (16:ℝ) ≠ 0) hL0.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  have hratio : (L/Real.log Y)*(2*Real.log L) ≤ L/100 := by
    have hh := mul_le_mul_of_nonneg_left hYL (show 0 ≤ L/100 by positivity)
    calc
      _ = (L*(2*Real.log L))/Real.log Y := by ring
      _ ≤ L/100 := (div_le_iff₀ hlogY0).mpr (by nlinarith)
  have hentropy : (r:ℝ)*Real.log (8*(r:ℝ)) ≤ L/100+2*Real.log L := by
    have hrr : (r:ℝ) ≤ L/Real.log Y+1 :=
      hr.trans (add_le_add (div_le_div_of_nonneg_right hlogT hlogY0.le) le_rfl)
    calc
      _ ≤ (L/Real.log Y+1)*(2*Real.log L) :=
        mul_le_mul hrr hlr (Real.log_nonneg (by exact_mod_cast
          (show 1 ≤ 8*r by omega))) (by positivity)
      _ = (L/Real.log Y)*(2*Real.log L)+2*Real.log L := by ring
      _ ≤ _ := by linarith
  have horder : (r:ℝ)*Real.log Y ≤ L+Real.sqrt L := by
    have hh := mul_le_mul_of_nonneg_right hr hlogY0.le
    have he : (Real.log T/Real.log Y+1)*Real.log Y = Real.log T+Real.log Y := by
      rw [add_mul,div_mul_cancel₀ _ hlogY0.ne',one_mul]
    rw [he] at hh
    linarith
  have hthreshold : (r:ℝ)*(2*α*Real.log Y) ≤ (12/25:ℝ)*(L+Real.sqrt L) := by
    calc
      _ = (2*α)*((r:ℝ)*Real.log Y) := by ring
      _ ≤ (2*α)*(L+Real.sqrt L) := mul_le_mul_of_nonneg_left horder (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hexp : (r:ℝ)*(Real.log (8*(r:ℝ))-
      2*Real.log (Real.exp (-α*Real.log Y))) ≤
      L/100+2*Real.log L+(12/25:ℝ)*(L+Real.sqrt L) := by
    rw [Real.log_exp]
    nlinarith
  have hscalar : Real.log (432*Real.exp 1)+4*Real.log L+
      (L/100+2*Real.log L+(12/25:ℝ)*(L+Real.sqrt L)) ≤ (99/200:ℝ)*L := by
    have ha := le_abs_self (Real.log (432*Real.exp 1))
    have hs := Real.sqrt_nonneg L
    linarith
  have hfour : Real.exp (4*Real.log L)=L^4 := by
    simpa only [Nat.cast_ofNat,Real.exp_log hL0] using Real.exp_nat_mul (Real.log L) 4
  have hc := Qcw hY (Real.exp_pos (-α*Real.log Y)) hT
  change Qav Y (Real.exp (-α*Real.log Y)) T r ≤ _ at hc ⊢
  calc
    _ ≤ (432*Real.exp 1*L^4)*Real.exp
        (L/100+2*Real.log L+(12/25:ℝ)*(L+Real.sqrt L)) :=
      hc.trans (mul_le_mul hpref (Real.exp_le_exp.mpr hexp) (by positivity) (by positivity))
    _ = Real.exp (Real.log (432*Real.exp 1)+4*Real.log L+
        (L/100+2*Real.log L+(12/25:ℝ)*(L+Real.sqrt L))) := by
      conv_rhs =>
        rw [Real.exp_add,Real.exp_add,
          Real.exp_log (by positivity : 0 < 432*Real.exp 1),hfour]
    _ ≤ _ := Real.exp_le_exp.mpr hscalar
theorem Qe1 :
    ∀ᶠ L : ℝ in atTop, ∀ Y T α : ℝ, 1 < Y →
      200*Real.log L ≤ Real.log Y → Real.log Y ≤ Real.sqrt L →
      1 < T → T ≤ Real.exp L → 0 ≤ α → α ≤ 6/25 →
      Qav Y (Real.exp (-α*Real.log Y)) T
        (Qaj Y T) ≤ Real.exp ((99/200:ℝ)*L) := by
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<1/3600 by norm_num)
  filter_upwards [hb,eventually_ge_atTop (360000:ℝ),
    eventually_ge_atTop (600*|Real.log (432*Real.exp 1)|),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16:ℝ))]
    with L hb hL hC hLL
  have hL0 : 0 < L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ Real.log L),
    Real.norm_eq_abs,Real.rpow_one,abs_of_pos hL0] at hb
  have hsqrt : Real.sqrt L ≤ L/600 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · have hh := mul_nonneg (show 0 ≤ L-360000 by linarith) hL0.le
      nlinarith
  have hsmall : |Real.log (432*Real.exp 1)|+6*Real.log L+Real.sqrt L ≤ L/200 := by
    linarith
  intro Y T α hY hYL hYU hT hTU hα hαu
  exact Qe2 (by linarith) hLL hsmall hY hYL hYU hT hTU hα hαu
theorem Qe0 :
    ∀ᶠ L : ℝ in atTop, ∀ Y T α : ℝ, 1 < Y →
      200*Real.log L ≤ Real.log Y → Real.log Y ≤ Real.sqrt L →
      1 < T → T ≤ Real.exp L → 0 ≤ α → α ≤ 6/25 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) →
      ∀ F : ℕ → ℂ, OneBounded F → ∀ S : Finset ℝ,
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
      (∀ t ∈ S, Real.exp (-α*Real.log Y) ≤ ‖Qaa P
        (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖) →
      (S.card:ℝ) ≤ Real.exp ((99/200:ℝ)*L) := by
  filter_upwards [Qe1] with L hL
  intro Y T α hY hYL hYU hT hTU hα hαu P hP hbin F hF S hS hsep hlarge
  exact (Qcv P hP hY hbin F hF
    (Qaj Y T) (by linarith) (Real.exp_pos _)
    S hS hsep hlarge).trans (hL Y T α hY hYL hYU hT hTU hα hαu)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qfh :
    ∀ᶠ L : ℝ in Filter.atTop,
    ∀ (V : ℕ → Finset ℕ) (F : ℕ → ℂ), OneBounded F →
    ∀ J j : ℕ, j < J → ∀ P Q : ℝ, 1 ≤ Real.log Q →
    2 ≤ QaJ P Q (1/100) →
    (∀ p ∈ V (j+1), p.Prime) →
    (∀ p ∈ V (j+1), mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1)) →
    200*Real.log L+1 ≤ Real.log (mrtBandLower P Q (j+1)) →
    Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L →
    ∀ T : ℝ, 1 < T → T ≤ Real.exp L → ∀ S : Finset ℝ,
    (∀ t ∈ S, |t| ≤ T) →
    (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
    (∀ t ∈ S, t ∈ mrtNoSmallBand (Qay P Q (1/100))
      (QaS V F P Q (1/100))
      (QaT P Q (1/100)) J) →
    (S.card:ℝ) ≤ (Qay P Q (1/100) j).card *
      Real.exp ((99/200:ℝ)*L) := by
  filter_upwards [Qe0,
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1:ℝ))]
    with L hfinal hLL
  intro V F hF J j hj P Q hQ hres hprime hrange hlo hhi T hT hTU S hS hsep hno
  let H := mrtResolution P Q (1/100) (j+1)
  let K := Qay P Q (1/100) j
  let S' := fun k => S.filter (fun t => QaT P Q (1/100) j k <
    ‖QaS V F P Q (1/100) j k t‖)
  have hH : 2 ≤ H := by
    have hj1 : (1:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
    have hs : 1 ≤ ((j+1:ℕ):ℝ)^2 := one_le_pow₀ hj1
    dsimp [H,mrtResolution]
    nlinarith [Qb6 P Q (1/100)]
  have hH0 : 0 < H := by linarith
  have hBU : 1 ≤ mrtBandUpper Q (j+1) := by
    have hlogQ : 0 ≤ Real.log Q := by linarith
    unfold mrtBandUpper
    exact Real.one_le_exp (by positivity)
  have hd := Qck (V (j+1)) hH (Real.exp_pos _) hprime hrange
  have hcover : S ⊆ K.biUnion S' := by
    intro t ht
    obtain ⟨k,hk,htk⟩ := Qfc
      (Qay P Q (1/100)) (QaS V F P Q (1/100))
      (QaT P Q (1/100)) hj (hno t ht)
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨ht,htk⟩⟩
  have hcard : (S.card:ℝ) ≤ ∑ k ∈ K, ((S' k).card:ℝ) := by
    exact_mod_cast (card_le_card hcover).trans card_biUnion_le
  apply hcard.trans
  calc
    _ ≤ ∑ _k ∈ K, Real.exp ((99/200:ℝ)*L) := by
      apply sum_le_sum
      intro k hk
      let Y := Qak H k
      have hYlow : 200*Real.log L ≤ Real.log Y := by
        have hh := Qcj (by linarith : 1 ≤ H)
          (Real.exp_pos _) (mem_Icc.mp hk).1
        have hh' := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hh
        rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),Real.log_exp] at hh'
        change -1+Real.log (mrtBandLower P Q (j+1)) ≤ Real.log Y at hh'
        linarith
      have hY : 1 < Y := (Real.one_lt_exp_iff.mpr
        (show 0 < (k:ℝ)/H by
          have hh : 0 < Real.log Y := by linarith
          simpa only [Y,Qak,Real.log_exp] using hh))
      have hYhi : Real.log Y ≤ Real.sqrt L :=
        (Real.log_le_log (by linarith : 0 < Y)
          (Qbr hH0 hBU (mem_Icc.mp hk).2)).trans hhi
      let α := Qa0 (1/100) j
      have hα : 0 ≤ α := Qd4 (by norm_num) (by norm_num) j
      have hαu : α ≤ 6/25 := by
        have hh := (Qb7 (show (0:ℝ) ≤ 1/100 by norm_num) j).2
        exact hh.trans_eq (by norm_num)
      apply hfinal Y T α hY hYlow hYhi hT hTU hα hαu
        ((V (j+1)).filter (fun p => mrtPrimeLogBin H p = k))
        (fun p hp => hprime p (mem_filter.mp hp).1)
        (fun p hp => ?_) F hF (S' k)
        (fun t ht => hS t (mem_filter.mp ht).1)
        (fun t ht s hs hts => hsep t (mem_filter.mp ht).1 s (mem_filter.mp hs).1 hts)
        (fun t ht => ?_)
      · have hh := hd.2 p (mem_filter.mp hp).1
        have hu := hh.2.trans (mul_le_mul_of_nonneg_right
          (QbG hH).2.1 (Real.exp_pos _).le)
        simpa only [(mem_filter.mp hp).2] using And.intro hh.1 hu
      · exact (mem_filter.mp ht).2.le
    _ = _ := by simp [K]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qca {Q : ℝ} (hQ : 1 ≤ Real.log Q)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    Real.log (mrtBandUpper Q i) ≤ Real.log (mrtBandUpper Q j) := by
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hi.trans hij
  have hbase : (i:ℝ)^(4*i+2) ≤ (j:ℝ)^(4*j+2) :=
    (pow_le_pow_left₀ hi0 (Nat.cast_le.mpr hij) _).trans
      (pow_le_pow_right₀ hj1 (by omega))
  simp only [mrtBandUpper,Real.log_exp]
  exact mul_le_mul hbase (pow_le_pow_right₀ hQ hij)
    (by positivity) (by positivity)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
lemma QeZ {L P Q η : ℝ} (hL : 1 ≤ L)
    (hP : 1 ≤ P) (hPQ : P ≤ Q) (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η)
    (j : ℕ) (hupper : Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L) :
    ((Qay P Q η j).card:ℝ) ≤ L^2*Real.exp (Real.sqrt L)+1 := by
  have hL0 : 0 < L := by linarith
  have hP0 : 0 < P := by linarith
  have hj : (j+1:ℕ) ≥ 1 := by omega
  have hindex : ((j+1:ℕ):ℝ) ≤ Real.sqrt L :=
    (Qec Q (j+1) hj hQ).trans hupper
  have hj2 : (((j+1:ℕ):ℝ))^2 ≤ L := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (j+1)) hindex 2
    simpa only [Real.sq_sqrt hL0.le] using hh
  have hlogQ : Real.log Q ≤ Real.sqrt L := by
    have hh := (Qca hQ (i := 1) (j := j+1) (by omega) (by omega)).trans hupper
    simpa [mrtBandUpper] using hh
  have hlogP : Real.log P ≤ Real.sqrt L :=
    (Real.log_le_log hP0 hPQ).trans hlogQ
  have hPupper : P ≤ Real.exp (Real.sqrt L) := by
    simpa only [Real.exp_log hP0] using Real.exp_le_exp.mpr hlogP
  have hH : mrtResolution P Q η (j+1) ≤ L*Real.exp (Real.sqrt L) :=
    (QfP hP hQ hη (j+1)).trans
      (mul_le_mul hj2 hPupper (by positivity) hL0.le)
  have hBU : 1 ≤ mrtBandUpper Q (j+1) := by
    have hq0 : 0 ≤ Real.log Q := by linarith
    unfold mrtBandUpper
    exact Real.one_le_exp (by positivity)
  have hH0 : 0 ≤ mrtResolution P Q η (j+1) :=
    (Qd6 P Q η hj).le
  have hcard := Qci (P := mrtBandLower P Q (j+1)) hH0 hBU
  change ((Qay P Q η j).card:ℝ) ≤
    mrtResolution P Q η (j+1)*Real.log (mrtBandUpper Q (j+1))+1 at hcard
  apply hcard.trans
  have hroot := Real.sqrt_le_self_iff.mpr (Or.inr hL)
  have hbound := mul_le_mul hH (hupper.trans hroot)
    (Real.log_nonneg hBU) (by positivity)
  nlinarith
lemma QeE :
    ∀ᶠ L : ℝ in atTop, L^2*Real.exp (Real.sqrt L)+1 ≤
      Real.exp ((3/1000:ℝ)*L) := by
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<1/4000 by norm_num)
  filter_upwards [hb,eventually_ge_atTop (1000000:ℝ)] with L hb hL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL1),Real.norm_eq_abs,
    Real.rpow_one,abs_of_pos hL0] at hb
  have hroot : Real.sqrt L ≤ L/1000 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hh := mul_nonneg (show 0 ≤ L-1000000 by linarith) hL0.le
    nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he1 : 1 ≤ Real.exp (Real.sqrt L) := Real.one_le_exp (Real.sqrt_nonneg L)
  have hL2 : 1 ≤ L^2 := one_le_pow₀ hL1
  have hprod : 1 ≤ L^2*Real.exp (Real.sqrt L) :=
    one_le_mul_of_one_le_of_one_le hL2 he1
  have he : Real.exp (2*Real.log L)=L^2 := by
    simpa only [Nat.cast_ofNat,Real.exp_log hL0] using Real.exp_nat_mul (Real.log L) 2
  calc
    _ ≤ 2*L^2*Real.exp (Real.sqrt L) := by nlinarith
    _ = Real.exp (Real.log 2+2*Real.log L+Real.sqrt L) := by
      conv_rhs => rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),he]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
theorem QeY :
    ∀ᶠ L : ℝ in atTop, ∀ P Q η : ℝ,
      1 ≤ P → P ≤ Q → 1 ≤ Real.log Q → 0 ≤ η → ∀ j : ℕ,
      Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L →
      ((Qay P Q η j).card:ℝ) ≤ Real.exp ((3/1000:ℝ)*L) := by
  filter_upwards [QeE,eventually_ge_atTop (1:ℝ)] with L hb hL
  intro P Q η hP hPQ hQ hη j hupper
  exact (QeZ hL hP hPQ hQ hη j hupper).trans hb
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
noncomputable def halaszLogPhase (u v x : ℝ) : ℂ :=
  Complex.exp (((u*Real.log x-v*x : ℝ):ℂ)*Complex.I)
noncomputable def halaszLogSlope (u v x : ℝ) : ℝ := u/x-v
noncomputable def QaE (u v x : ℝ) : ℝ :=
  u/(x^2*(halaszLogSlope u v x)^2)
lemma QaV (u v x : ℝ) : ‖halaszLogPhase u v x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _
lemma Qa6 (u v x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (halaszLogPhase u v)
      (Complex.I*(halaszLogSlope u v x:ℂ)*halaszLogPhase u v x) x := by
  have hf := ((Real.hasDerivAt_log hx).const_mul u).sub ((hasDerivAt_id x).const_mul v)
  have hh := (hf.ofReal_comp.mul_const Complex.I).cexp
  convert! hh using 1
  · dsimp only [halaszLogPhase, halaszLogSlope, Pi.sub_apply, id_eq]
    simp only [mul_one]
    push_cast
    ring
lemma Qby (u v x : ℝ) (hx : x ≠ 0)
    (hd : halaszLogSlope u v x ≠ 0) :
    HasDerivAt (fun y => (halaszLogSlope u v y)⁻¹)
      (QaE u v x) x := by
  have hh := (((hasDerivAt_const x u).div (hasDerivAt_id x) hx).sub_const v).inv hd
  convert! hh using 1
  · change u / (x^2*(u/x-v)^2) = -((0*x-u*1)/x^2)/(u/x-v)^2
    simp only [halaszLogSlope] at hd
    field_simp [hx, hd]
    ring
lemma Qde (u v x : ℝ) (hx : x ≠ 0)
    (hd : halaszLogSlope u v x ≠ 0) :
    HasDerivAt (fun y => -Complex.I * halaszLogPhase u v y *
      ((halaszLogSlope u v y)⁻¹:ℝ))
      (halaszLogPhase u v x - Complex.I * halaszLogPhase u v x *
        (QaE u v x:ℂ)) x := by
  have hh := ((Qa6 u v x hx).const_mul (-Complex.I)).mul
    (Qby u v x hx hd).ofReal_comp
  convert! hh using 1
  push_cast
  have hd' : (halaszLogSlope u v x:ℂ) ≠ 0 := by exact_mod_cast hd
  field_simp [hd']
  linear_combination (halaszLogPhase u v x) * Complex.I_sq
lemma Qdg (u v a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, halaszLogSlope u v x ≠ 0) :
    (∫ x in a..b, QaE u v x) =
      (halaszLogSlope u v b)⁻¹-(halaszLogSlope u v a)⁻¹ := by
  have hx (x : ℝ) (h : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le h.1).ne'
  have hc : ContinuousOn (QaE u v) (Set.Icc a b) := by
    apply continuousOn_const.div
      ((continuousOn_id.pow 2).mul (((continuousOn_const.div continuousOn_id hx).sub
        continuousOn_const).pow 2))
    intro x h
    exact mul_ne_zero (pow_ne_zero 2 (hx x h)) (pow_ne_zero 2 (hd x h))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x h => Qby u v x
      (hx x (by simpa only [Set.uIcc_of_le hab] using h))
      (hd x (by simpa only [Set.uIcc_of_le hab] using h)))
    (hc.intervalIntegrable_of_Icc hab)
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
lemma Qa5 (u v a b : ℝ) (ha : 0 < a) :
    ContinuousOn (halaszLogPhase u v) (Set.Icc a b) := by
  intro x hx
  exact (Qa6 u v x (ha.trans_le hx.1).ne').continuousAt.continuousWithinAt
lemma Qdf (u v a b : ℝ) (ha : 0 < a)
    (hd : ∀ x ∈ Set.Icc a b, halaszLogSlope u v x ≠ 0) :
    ContinuousOn (QaE u v) (Set.Icc a b) := by
  have hx (x : ℝ) (h : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le h.1).ne'
  apply continuousOn_const.div
    ((continuousOn_id.pow 2).mul (((continuousOn_const.div continuousOn_id hx).sub
      continuousOn_const).pow 2))
  intro x h
  exact mul_ne_zero (pow_ne_zero 2 (hx x h)) (pow_ne_zero 2 (hd x h))
theorem QbS (u v a b lam : ℝ) (hu : 0 ≤ u)
    (ha : 0 < a) (hab : a ≤ b) (hlam : 0 < lam)
    (hslope : ∀ x ∈ Set.Icc a b, lam ≤ |halaszLogSlope u v x|) :
    ‖∫ x in a..b, halaszLogPhase u v x‖ ≤ 4/lam := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : halaszLogSlope u v x ≠ 0 := by
    have hh := hslope x hx
    exact abs_pos.mp (hlam.trans_le hh)
  have hiF : IntervalIntegrable (halaszLogPhase u v) volume a b := (Qa5 u v a b ha).intervalIntegrable_of_Icc hab
  let K : ℝ → ℂ := fun x => Complex.I*halaszLogPhase u v x*
    (QaE u v x:ℂ)
  have hiK : IntervalIntegrable K volume a b :=
    ((continuousOn_const.mul (Qa5 u v a b ha)).mul
      (Complex.continuous_ofReal.comp_continuousOn
        (Qdf u v a b ha hd))).intervalIntegrable_of_Icc hab
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => Qde u v x
      (ha.trans_le (show x ∈ Set.Icc a b from by simpa only [Set.uIcc_of_le hab] using hx).1).ne'
      (hd x (by simpa only [Set.uIcc_of_le hab] using hx))) (hiF.sub hiK)
  have hKn (x : ℝ) : ‖K x‖ = QaE u v x := by
    simp only [K, norm_mul, Complex.norm_I, one_mul, QaV,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by unfold QaE; positivity)
  have hKI : ‖∫ x in a..b, K x‖ ≤
      (halaszLogSlope u v b)⁻¹-(halaszLogSlope u v a)⁻¹ := by
    have hh := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := K) hab
    simp_rw [hKn] at hh
    rwa [Qdg u v a b ha hab hd] at hh
  have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |(halaszLogSlope u v x)⁻¹| ≤ 1/lam := by
    rw [abs_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hlam (hslope x hx)
  have hBa := hbound a ⟨le_rfl, hab⟩
  have hBb := hbound b ⟨hab, le_rfl⟩
  have hR : (halaszLogSlope u v b)⁻¹-(halaszLogSlope u v a)⁻¹ ≤ 2/lam := by
    have haa := le_abs_self (-(halaszLogSlope u v a)⁻¹)
    rw [abs_neg] at haa
    have hbb := le_abs_self ((halaszLogSlope u v b)⁻¹)
    simp only [div_eq_mul_inv] at hBa hBb ⊢
    linarith
  have hHnorm (x : ℝ) :
      ‖-Complex.I*halaszLogPhase u v x*((halaszLogSlope u v x)⁻¹:ℝ)‖ =
        |(halaszLogSlope u v x)⁻¹| := by
    simp only [norm_mul, norm_neg, Complex.norm_I, QaV,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hidentity : (∫ x in a..b, halaszLogPhase u v x) =
      -Complex.I*halaszLogPhase u v b*((halaszLogSlope u v b)⁻¹:ℝ) -
      (-Complex.I*halaszLogPhase u v a*((halaszLogSlope u v a)⁻¹:ℝ)) +
      ∫ x in a..b, K x := by
    rw [intervalIntegral.integral_sub hiF hiK] at hFTC
    exact sub_eq_iff_eq_add.mp hFTC
  rw [hidentity]
  apply (norm_add_le _ _).trans
  have hh := norm_sub_le
    (-Complex.I*halaszLogPhase u v b*((halaszLogSlope u v b)⁻¹:ℝ))
    (-Complex.I*halaszLogPhase u v a*((halaszLogSlope u v a)⁻¹:ℝ))
  simp only [hHnorm] at hh
  simp only [div_eq_mul_inv] at hBa hBb hR ⊢
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
lemma Qbj (u v b x y : ℝ) (hu : 0 ≤ u)
    (hx : 0 < x) (hxy : x ≤ y) (hyb : y ≤ b) :
    u*(y-x)/b^2 ≤ halaszLogSlope u v x-halaszLogSlope u v y := by
  have hy : 0 < y := hx.trans_le hxy
  have hb : 0 < b := hy.trans_le hyb
  have hprod : x*y ≤ b^2 := by nlinarith
  calc
    _ ≤ u*(y-x)/(x*y) := div_le_div_of_nonneg_left
      (mul_nonneg hu (sub_nonneg.mpr hxy)) (mul_pos hx hy) hprod
    _ = _ := by unfold halaszLogSlope; field_simp; ring
lemma Qdh (u v a b : ℝ) (hu : 0 ≤ u)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ c ∈ Set.Icc a b,
      (∀ x ∈ Set.Icc a b, x < c → u*(c-x)/b^2 ≤ halaszLogSlope u v x) ∧
      (∀ x ∈ Set.Icc a b, c < x → u*(x-c)/b^2 ≤ -halaszLogSlope u v x) := by
  by_cases hb : 0 ≤ halaszLogSlope u v b
  · refine ⟨b, ⟨hab, le_rfl⟩, ?_, ?_⟩
    · intro x hx hxb
      have hh := Qbj u v b x b hu (ha.trans_le hx.1) hxb.le le_rfl
      linarith
    · intro x hx hbx
      exact (not_lt_of_ge hx.2 hbx).elim
  by_cases ha' : halaszLogSlope u v a ≤ 0
  · refine ⟨a, ⟨le_rfl, hab⟩, ?_, ?_⟩
    · intro x hx hxa
      exact (not_lt_of_ge hx.1 hxa).elim
    · intro x hx hax
      have hh := Qbj u v b a x hu ha hax.le hx.2
      linarith
  have hc : ContinuousOn (halaszLogSlope u v) (Set.Icc a b) :=
    (continuousOn_const.div continuousOn_id (fun x hx => (ha.trans_le hx.1).ne')).sub
      continuousOn_const
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc' hab hc
    (show (0:ℝ) ∈ Set.Icc (halaszLogSlope u v b) (halaszLogSlope u v a) by
      exact ⟨(lt_of_not_ge hb).le, (lt_of_not_ge ha').le⟩)
  refine ⟨c, hc, ?_, ?_⟩
  · intro x hx hxc
    have hh := Qbj u v b x c hu (ha.trans_le hx.1) hxc.le hc.2
    linarith
  · intro x hx hcx
    have hh := Qbj u v b c x hu (ha.trans_le hc.1) hcx.le hx.2
    linarith
theorem Qdi (u v a b : ℝ) (hu : 0 < u)
    (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ x in a..b, halaszLogPhase u v x‖ ≤ 10*b/Real.sqrt u := by
  have hb : 0 < b := ha.trans_le hab
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  let r := b/Real.sqrt u
  let lam := Real.sqrt u/b
  have hr : 0 < r := div_pos hb hsu
  have hlam : 0 < lam := div_pos hsu hb
  have he : u*r/b^2 = lam := by
    dsimp [r, lam]
    have hs := Real.sq_sqrt hu.le
    field_simp
    nlinarith
  have hrec : 4/lam = 4*r := by dsimp [lam, r]; field_simp
  obtain ⟨c, hc, hleft, hright⟩ := Qdh u v a b hu.le ha hab
  let l := max a (c-r)
  let q := min b (c+r)
  have hal : a ≤ l := le_max_left _ _
  have hlc : l ≤ c := max_le hc.1 (by linarith)
  have hcq : c ≤ q := le_min hc.2 (by linarith)
  have hqb : q ≤ b := min_le_left _ _
  have hlq : l ≤ q := hlc.trans hcq
  have hi (x y : ℝ) (hax : a ≤ x) (hxy : x ≤ y) :
      IntervalIntegrable (halaszLogPhase u v) volume x y :=
    (Qa5 u v x y (ha.trans_le hax)).intervalIntegrable_of_Icc hxy
  have hLI : ‖∫ x in a..l, halaszLogPhase u v x‖ ≤ 4*r := by
    by_cases hla : l = a
    · simp only [hla, intervalIntegral.integral_same, norm_zero]
      positivity
    have hal' : a < l := lt_of_le_of_ne hal (Ne.symm hla)
    have hl : l = c-r := max_eq_right (by
      have hh : a < max a (c-r) := hal'
      exact (lt_max_iff.mp hh).resolve_left (lt_irrefl a) |>.le)
    have hh := QbS u v a l lam hu.le ha hal hlam (by
      intro x hx
      have hxc : x < c := by rw [hl] at hx; linarith [hx.2]
      have hd := hleft x ⟨hx.1, hx.2.trans (hlc.trans hc.2)⟩ hxc
      have hdist : r ≤ c-x := by rw [hl] at hx; linarith [hx.2]
      have hscale := mul_le_mul_of_nonneg_left hdist hu.le
      have hd' : lam ≤ halaszLogSlope u v x := by
        rw [← he]
        exact (div_le_div_of_nonneg_right hscale (sq_nonneg b)).trans hd
      exact hd'.trans (le_abs_self _))
    rwa [hrec] at hh
  have hRI : ‖∫ x in q..b, halaszLogPhase u v x‖ ≤ 4*r := by
    by_cases hqb' : q = b
    · simp only [hqb', intervalIntegral.integral_same, norm_zero]
      positivity
    have hqb'' : q < b := lt_of_le_of_ne hqb hqb'
    have hq : q = c+r := min_eq_right (by
      have hh : min b (c+r) < b := hqb''
      exact (min_lt_iff.mp hh).resolve_left (lt_irrefl b) |>.le)
    have hh := QbS u v q b lam hu.le (ha.trans_le (hc.1.trans hcq)) hqb hlam (by
      intro x hx
      have hcx : c < x := by rw [hq] at hx; linarith [hx.1]
      have hd := hright x ⟨(hc.1.trans hcq).trans hx.1, hx.2⟩ hcx
      have hdist : r ≤ x-c := by rw [hq] at hx; linarith [hx.1]
      have hscale := mul_le_mul_of_nonneg_left hdist hu.le
      have hd' : lam ≤ -halaszLogSlope u v x := by
        rw [← he]
        exact (div_le_div_of_nonneg_right hscale (sq_nonneg b)).trans hd
      exact hd'.trans (neg_le_abs _))
    rwa [hrec] at hh
  have hMI : ‖∫ x in l..q, halaszLogPhase u v x‖ ≤ 2*r := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := l) (b := q) (C := (1:ℝ)) (f := halaszLogPhase u v)
      (fun x _ => (QaV u v x).le)
    rw [abs_of_nonneg (sub_nonneg.mpr hlq), one_mul] at hh
    have hll : c-r ≤ l := le_max_right _ _
    have hqq : q ≤ c+r := min_le_right _ _
    linarith
  have hsplit : (∫ x in a..b, halaszLogPhase u v x) =
      (∫ x in a..l, halaszLogPhase u v x) +
        (∫ x in l..q, halaszLogPhase u v x) +
        ∫ x in q..b, halaszLogPhase u v x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi a l le_rfl hal) (hi l q hal hlq),
      intervalIntegral.integral_add_adjacent_intervals (hi a q le_rfl (hal.trans hlq)) (hi q b (hal.trans hlq) hqb)]
  rw [hsplit]
  have hn := norm_add_le
    ((∫ x in a..l, halaszLogPhase u v x)+(∫ x in l..q, halaszLogPhase u v x))
    (∫ x in q..b, halaszLogPhase u v x)
  have hn' := norm_add_le (∫ x in a..l, halaszLogPhase u v x)
    (∫ x in l..q, halaszLogPhase u v x)
  have he10 : 10*b/Real.sqrt u = 10*r := by dsimp [r]; ring
  rw [he10]
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
lemma QcY (f : ℝ → ℂ) (a b m c B : ℝ)
    (hab : a ≤ b) (hi : IntervalIntegrable f volume a b)
    (hc : ∀ x ∈ Set.Icc a b, ContinuousAt f x) (hm : StronglyMeasurable f)
    (hB : ∀ x ∈ Set.Icc a b, ‖∫ y in a..x, f y‖ ≤ B) :
    ‖∫ x in a..b, (m*x+c : ℝ)*f x‖ ≤ (|m*b+c|+|m| *(b-a))*B := by
  let F : ℝ → ℂ := fun x => ∫ y in a..x, f y
  have hF : ContinuousOn F (Set.uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval' hi (Set.left_mem_uIcc)
  have hdF (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt F (f x) x := by
    apply intervalIntegral.integral_hasDerivAt_right
      (hi.mono_set (by simpa only [Set.uIcc_of_le hab, Set.uIcc_of_le hx.1] using
        Set.Icc_subset_Icc le_rfl hx.2))
      hm.stronglyMeasurableAtFilter (hc x hx)
  have hdm (x : ℝ) : HasDerivAt (fun y : ℝ => (m*y+c : ℂ)) (m:ℂ) x := by
    convert! (((hasDerivAt_id x).const_mul m).add_const c).ofReal_comp using 1 <;> simp
  have hmc : ContinuousOn (fun x : ℝ => (m*x+c : ℂ)) (Set.uIcc a b) :=
    (continuous_const.mul Complex.continuous_ofReal |>.add continuous_const).continuousOn
  have hmi : IntervalIntegrable (fun _ : ℝ => (m:ℂ)) volume a b := intervalIntegrable_const
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hmc hF
    (fun x _ => hdm x)
    (fun x hx => hdF x (by
      rw [min_eq_left hab, max_eq_right hab] at hx
      exact ⟨hx.1.le, hx.2.le⟩)) hmi hi
  change (∫ x in a..b, (m*x+c : ℂ)*f x) = _ at he
  have hzero : F a = 0 := intervalIntegral.integral_same
  rw [hzero, mul_zero, sub_zero] at he
  have hnorm : ‖∫ x in a..b, (m:ℂ)*F x‖ ≤ |m| *B*(b-a) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := |m| *B) (f := fun x => (m:ℂ)*F x) (by
        intro x hx
        have hx' : x ∈ Set.Icc a b := by
          rw [Set.uIoc_of_le hab] at hx
          exact ⟨hx.1.le, hx.2⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB x hx') (abs_nonneg m))
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh
  have hb := hB b ⟨hab, le_rfl⟩
  have hprod : ‖(m*b+c : ℂ)*F b‖ ≤ |m*b+c| *B := by
    rw [norm_mul]
    norm_cast
    simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hb (abs_nonneg (m*b+c))
  push_cast
  rw [he]
  exact (norm_sub_le _ _).trans (by nlinarith)
lemma QbU (u v a b m c : ℝ) (hu : 0 < u)
    (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ x in a..b, (m*x+c : ℝ)*halaszLogPhase u v x‖ ≤
      (|m*b+c|+|m| *(b-a))*(10*b/Real.sqrt u) := by
  apply QcY _ _ _ _ _ _ hab
    ((Qa5 u v a b ha).intervalIntegrable_of_Icc hab)
    (fun x hx => (Qa6 u v x (ha.trans_le hx.1).ne').continuousAt)
    (by
      have hm : Measurable (halaszLogPhase u v) := by unfold halaszLogPhase; fun_prop
      exact hm.stronglyMeasurable)
  intro x hx
  exact (Qdi u v a x hu ha hx.1).trans
    (div_le_div_of_nonneg_right (by linarith [hx.2]) (Real.sqrt_nonneg u))
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
noncomputable def Qbh (u v m c x : ℝ) : ℝ :=
  (m*x+c) / halaszLogSlope u v x
noncomputable def Qbi (u v m c x : ℝ) : ℝ :=
  m/(halaszLogSlope u v x)^2 +
    (m*x+c)*u/(x^2*(halaszLogSlope u v x)^3)
noncomputable def Qar (u v m c x : ℝ) : ℝ :=
  3*m*u/(x^2*(halaszLogSlope u v x)^3) -
    2*(m*x+c)*u/(x^3*(halaszLogSlope u v x)^3) +
    3*(m*x+c)*u^2/(x^4*(halaszLogSlope u v x)^4)
lemma Qc6 (u v m c x : ℝ) (hx : x ≠ 0)
    (hd : halaszLogSlope u v x ≠ 0) :
    HasDerivAt (Qbh u v m c)
      (m/(halaszLogSlope u v x) +
        (m*x+c)*QaE u v x) x := by
  have hh := (((hasDerivAt_id x).const_mul m).add_const c).mul
    (Qby u v x hx hd)
  convert! hh using 1
  · dsimp only [id_eq]
    ring
lemma Qc7 (u v m c x : ℝ) (hx : x ≠ 0)
    (hd : halaszLogSlope u v x ≠ 0) :
    HasDerivAt (Qbi u v m c)
      (Qar u v m c x) x := by
  have hD : HasDerivAt (halaszLogSlope u v) (-u/x^2) x := by
    convert! ((hasDerivAt_const x u).div (hasDerivAt_id x) hx).sub_const v using 1
    · simp only [id_eq, zero_mul, mul_one, zero_sub, neg_div]
  have hw := ((hasDerivAt_id x).const_mul m).add_const c
  have h1 := (hasDerivAt_const x m).div (hD.pow 2) (pow_ne_zero 2 hd)
  have h2 := (hw.mul_const u).div
    (((hasDerivAt_id x).pow 2).mul (hD.pow 3))
    (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 3 hd))
  convert! h1.add h2 using 1
  · dsimp only [Qar, id_eq, Pi.pow_apply, Pi.mul_apply]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub]
    field_simp [hx, hd]
    ring
noncomputable def QaP (u v m c x : ℝ) : ℂ :=
  halaszLogPhase u v x * ((Qbi u v m c x:ℂ) -
    Complex.I*(Qbh u v m c x:ℂ))
lemma Qda (u v m c x : ℝ) (hx : x ≠ 0)
    (hd : halaszLogSlope u v x ≠ 0) :
    HasDerivAt (QaP u v m c)
      (((m*x+c:ℝ):ℂ)*halaszLogPhase u v x +
        (Qar u v m c x:ℂ)*halaszLogPhase u v x) x := by
  have hh := (Qa6 u v x hx).mul
    ((Qc7 u v m c x hx hd).ofReal_comp.sub
      ((Qc6 u v m c x hx hd).ofReal_comp.const_mul Complex.I))
  convert! hh using 1
  · dsimp only [Qbh, Qbi, QaE, Pi.sub_apply]
    push_cast
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx
    have hd' : (halaszLogSlope u v x:ℂ) ≠ 0 := by exact_mod_cast hd
    field_simp [hx', hd']
    ring_nf
    simp only [Complex.I_sq]
    ring
lemma Qc9 (u v m c a b : ℝ) (ha : 0 < a)
    (hd : ∀ x ∈ Set.Icc a b, halaszLogSlope u v x ≠ 0) :
    ContinuousOn (Qar u v m c) (Set.Icc a b) := by
  have hx (x : ℝ) (h : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le h.1).ne'
  have hD : ContinuousOn (halaszLogSlope u v) (Set.Icc a b) :=
    (continuousOn_const.div continuousOn_id hx).sub continuousOn_const
  have hw : ContinuousOn (fun x : ℝ => m*x+c) (Set.Icc a b) :=
    (continuousOn_const.mul continuousOn_id).add continuousOn_const
  apply ContinuousOn.add
  · apply ContinuousOn.sub
    · exact continuousOn_const.div ((continuousOn_id.pow 2).mul (hD.pow 3))
        (fun x h => mul_ne_zero (pow_ne_zero 2 (hx x h)) (pow_ne_zero 3 (hd x h)))
    · exact ((continuousOn_const.mul hw).mul continuousOn_const).div
        ((continuousOn_id.pow 3).mul (hD.pow 3))
        (fun x h => mul_ne_zero (pow_ne_zero 3 (hx x h)) (pow_ne_zero 3 (hd x h)))
  · exact ((continuousOn_const.mul hw).mul continuousOn_const).div
      ((continuousOn_id.pow 4).mul (hD.pow 4))
      (fun x h => mul_ne_zero (pow_ne_zero 4 (hx x h)) (pow_ne_zero 4 (hd x h)))
theorem QbR (u v m c a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, halaszLogSlope u v x ≠ 0) :
    (∫ x in a..b, ((m*x+c:ℝ):ℂ)*halaszLogPhase u v x) =
      QaP u v m c b - QaP u v m c a -
        ∫ x in a..b, (Qar u v m c x:ℂ)*halaszLogPhase u v x := by
  have hphase := Qa5 u v a b ha
  have hwi : IntervalIntegrable (fun x => ((m*x+c:ℝ):ℂ)*halaszLogPhase u v x) volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const)).mul hphase).intervalIntegrable_of_Icc hab
  have hdi : IntervalIntegrable (fun x => (Qar u v m c x:ℂ)*
      halaszLogPhase u v x) volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (Qc9 u v m c a b ha hd)).mul hphase).intervalIntegrable_of_Icc hab
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => Qda u v m c x
      (ha.trans_le (show x ∈ Set.Icc a b from by simpa only [Set.uIcc_of_le hab] using hx).1).ne'
      (hd x (by simpa only [Set.uIcc_of_le hab] using hx))) (hwi.add hdi)
  rw [intervalIntegral.integral_add hwi hdi] at he
  exact eq_sub_of_add_eq he
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qc8 (u v m c x a lam W : ℝ)
    (ha : 0 < a) (hax : a ≤ x) (hlam : 0 < lam)
    (hs : lam ≤ |halaszLogSlope u v x|) (hw : |m*x+c| ≤ W) :
    |Qar u v m c x| ≤
      3*|m| *|u|/(a^2*lam^3) + 2*W*|u|/(a^3*lam^3) +
        3*W*u^2/(a^4*lam^4) := by
  have hx : 0 ≤ x := (ha.trans_le hax).le
  have hW : 0 ≤ W := (abs_nonneg _).trans hw
  unfold Qar
  calc
    _ ≤ |3*m*u/(x^2*(halaszLogSlope u v x)^3)| +
        |2*(m*x+c)*u/(x^3*(halaszLogSlope u v x)^3)| +
        |3*(m*x+c)*u^2/(x^4*(halaszLogSlope u v x)^4)| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ = 3*|m| *|u|/(x^2*|halaszLogSlope u v x|^3) +
        2*|m*x+c| *|u|/(x^3*|halaszLogSlope u v x|^3) +
        3*|m*x+c| *u^2/(x^4*|halaszLogSlope u v x|^4) := by
      simp only [abs_div, abs_mul, abs_pow, abs_of_nonneg hx,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), sq_abs]
    _ ≤ _ := by
      gcongr
open MeasureTheory
lemma QbT (u v m c A a b lam W : ℝ)
    (hA : 0 < A) (hAa : A ≤ a) (hab : a ≤ b) (hlam : 0 < lam)
    (hs : ∀ x ∈ Set.Icc a b, lam ≤ |halaszLogSlope u v x|)
    (hw : ∀ x ∈ Set.Icc a b, |m*x+c| ≤ W) :
    ‖∫ x in a..b, (Qar u v m c x:ℂ)*halaszLogPhase u v x‖ ≤
      (3*|m| *|u|/(A^2*lam^3) + 2*W*|u|/(A^3*lam^3) +
        3*W*u^2/(A^4*lam^4))*(b-a) := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b)
    (C := 3*|m| *|u|/(A^2*lam^3) + 2*W*|u|/(A^3*lam^3) + 3*W*u^2/(A^4*lam^4))
    (f := fun x => (Qar u v m c x:ℂ)*halaszLogPhase u v x) (by
      intro x hx
      have hx' : x ∈ Set.Icc a b := by
        rw [Set.uIoc_of_le hab] at hx
        exact ⟨hx.1.le, hx.2⟩
      rw [norm_mul, QaV, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact Qc8 u v m c x A lam W hA
        (hAa.trans hx'.1) hlam (hs x hx') (hw x hx'))
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
noncomputable def Qao (N u v : ℝ) : ℂ :=
  (∫ x in N/2..3*N/2, ((2/N*x-1:ℝ):ℂ)*halaszLogPhase u v x) +
  (∫ x in 3*N/2..5*N/2, ((-(2/N)*x+5:ℝ):ℂ)*halaszLogPhase u v x)
lemma Qb0 (N u v : ℝ) (hN : 0 < N) (hu : 0 < u) :
    ‖Qao N u v‖ ≤ 110*N/Real.sqrt u := by
  have h1 := QbU u v (N/2) (3*N/2) (2/N) (-1) hu
    (by positivity) (by linarith)
  have h2 := QbU u v (3*N/2) (5*N/2) (-(2/N)) 5 hu
    (by positivity) (by linarith)
  have he1 : 2/N*(3*N/2)+(-1) = 2 := by field_simp [hN.ne']; ring
  have he2 : -(2/N)*(5*N/2)+5 = 0 := by field_simp [hN.ne']; ring
  have he3 : |2/N| = 2/N := abs_of_pos (by positivity)
  have he4 : |-(2/N)| = 2/N := by rw [abs_neg, he3]
  rw [he1, he3, abs_of_pos (by norm_num : (0:ℝ)<2)] at h1
  rw [he2, he4, abs_zero] at h2
  have hr1 : (2+2/N*(3*N/2-N/2))*(10*(3*N/2)/Real.sqrt u) =
      60*N/Real.sqrt u := by field_simp [hN.ne']; ring
  have hr2 : (0+2/N*(5*N/2-3*N/2))*(10*(5*N/2)/Real.sqrt u) =
      50*N/Real.sqrt u := by field_simp [hN.ne']; ring
  rw [hr1] at h1
  rw [hr2] at h2
  exact (norm_add_le _ _).trans (by
    change ‖_‖ + ‖_‖ ≤ _
    simp only [sub_eq_add_neg, div_eq_mul_inv] at h1 h2 ⊢
    linarith)
lemma Qdt (N u v : ℝ) (hN : 0 < N) :
    QaP u v (2/N) (-1) (3*N/2) -
      QaP u v (2/N) (-1) (N/2) +
      QaP u v (-(2/N)) 5 (5*N/2) -
      QaP u v (-(2/N)) 5 (3*N/2) =
    ((2/N:ℝ):ℂ) *
      (2*halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2 -
        halaszLogPhase u v (N/2)/(halaszLogSlope u v (N/2):ℂ)^2 -
        halaszLogPhase u v (5*N/2)/(halaszLogSlope u v (5*N/2):ℂ)^2) := by
  have hLa : 2/N*(N/2)+(-1) = 0 := by field_simp [hN.ne']; ring
  have hLb : 2/N*(3*N/2)+(-1) = 2 := by field_simp [hN.ne']; ring
  have hRb : -(2/N)*(3*N/2)+5 = 2 := by field_simp [hN.ne']; ring
  have hRc : -(2/N)*(5*N/2)+5 = 0 := by field_simp [hN.ne']; ring
  unfold QaP Qbh Qbi
  rw [hLa, hLb, hRb, hRc]
  push_cast
  ring
theorem Qdw (N u v : ℝ) (hN : 0 < N)
    (hd : ∀ x ∈ Set.Icc (N/2) (5*N/2), halaszLogSlope u v x ≠ 0) :
    Qao N u v =
      ((2/N:ℝ):ℂ) *
        (2*halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2 -
          halaszLogPhase u v (N/2)/(halaszLogSlope u v (N/2):ℂ)^2 -
          halaszLogPhase u v (5*N/2)/(halaszLogSlope u v (5*N/2):ℂ)^2) -
      ((∫ x in N/2..3*N/2, (Qar u v (2/N) (-1) x:ℂ)*
        halaszLogPhase u v x) +
       ∫ x in 3*N/2..5*N/2, (Qar u v (-(2/N)) 5 x:ℂ)*
        halaszLogPhase u v x) := by
  have h1 := QbR u v (2/N) (-1) (N/2) (3*N/2)
    (by positivity) (by linarith) (fun x hx => hd x ⟨hx.1, by linarith [hx.2]⟩)
  have h2 := QbR u v (-(2/N)) 5 (3*N/2) (5*N/2)
    (by positivity) (by linarith) (fun x hx => hd x ⟨by linarith [hx.1], hx.2⟩)
  have he := Qdt N u v hN
  dsimp only [Qao]
  simp only [sub_eq_add_neg] at h1 h2 he ⊢
  rw [h1, h2]
  linear_combination he
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Complex
open scoped ComplexConjugate
lemma Qdd (u v x : ℝ) :
    halaszLogPhase (-u) (-v) x = conj (halaszLogPhase u v x) := by
  unfold halaszLogPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_sub, conj_ofReal, conj_I, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_neg]
  ring
lemma QbQ (u v m c a b : ℝ) :
    (∫ x in a..b, ((m*x+c:ℝ):ℂ)*halaszLogPhase (-u) (-v) x) =
      conj (∫ x in a..b, ((m*x+c:ℝ):ℂ)*halaszLogPhase u v x) := by
  simp_rw [Qdd]
  have he (x : ℝ) : ((m*x+c:ℝ):ℂ)*conj (halaszLogPhase u v x) =
      conj (((m*x+c:ℝ):ℂ)*halaszLogPhase u v x) := by simp
  simp_rw [he]
  unfold intervalIntegral
  rw [integral_conj, integral_conj, map_sub]
lemma QdB (N u v : ℝ) :
    Qao N (-u) (-v) = conj (Qao N u v) := by
  unfold Qao
  simp only [sub_eq_add_neg]
  rw [QbQ, QbQ, map_add]
lemma QdI (N u v : ℝ) (hN : 0 < N) (hu : u ≠ 0) :
    ‖Qao N u v‖ ≤ 110*N/Real.sqrt |u| := by
  rcases lt_or_gt_of_ne hu with hn | hp
  · have hh := Qb0 N (-u) (-v) hN (neg_pos.mpr hn)
    rw [QdB, norm_conj, ← abs_of_neg hn] at hh
    exact hh
  · simpa only [abs_of_pos hp] using Qb0 N u v hN hp
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
lemma Qdu (N u v lam : ℝ) (hN : 0 < N) (hlam : 0 < lam)
    (hs : ∀ x ∈ Set.Icc (N/2) (5*N/2), lam ≤ |halaszLogSlope u v x|) :
    ‖((2/N:ℝ):ℂ) *
      (2*halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2 -
        halaszLogPhase u v (N/2)/(halaszLogSlope u v (N/2):ℂ)^2 -
        halaszLogPhase u v (5*N/2)/(halaszLogSlope u v (5*N/2):ℂ)^2)‖ ≤
      8/(N*lam^2) := by
  have hp (x : ℝ) (hx : x ∈ Set.Icc (N/2) (5*N/2)) :
      ‖halaszLogPhase u v x/(halaszLogSlope u v x:ℂ)^2‖ ≤ 1/lam^2 := by
    simp only [norm_div, norm_pow, QaV, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact hs x hx
  have hpa := hp (N/2) ⟨le_rfl, by linarith⟩
  have hpb := hp (3*N/2) ⟨by linarith, by linarith⟩
  have hpc := hp (5*N/2) ⟨by linarith, le_rfl⟩
  have he : 2*halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2 =
      2*(halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2) := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hN), he]
  have hb := norm_sub_le
    (2*(halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2) -
      halaszLogPhase u v (N/2)/(halaszLogSlope u v (N/2):ℂ)^2)
    (halaszLogPhase u v (5*N/2)/(halaszLogSlope u v (5*N/2):ℂ)^2)
  have hb' := norm_sub_le
    (2*(halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2))
    (halaszLogPhase u v (N/2)/(halaszLogSlope u v (N/2):ℂ)^2)
  rw [norm_mul] at hb'
  have htwo : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
  rw [htwo] at hb'
  calc
    _ ≤ (2/N)*(4/lam^2) := by
      gcongr
      simp only [div_eq_mul_inv] at hb hb' hpa hpb hpc ⊢
      linarith
    _ = _ := by ring
lemma QdH (N u v lam : ℝ) (hN : 0 < N) (hlam : 0 < lam)
    (hs : ∀ x ∈ Set.Icc (N/2) (5*N/2), lam ≤ |halaszLogSlope u v x|) :
    ‖(∫ x in N/2..3*N/2, (Qar u v (2/N) (-1) x:ℂ)*
        halaszLogPhase u v x) +
       ∫ x in 3*N/2..5*N/2, (Qar u v (-(2/N)) 5 x:ℂ)*
        halaszLogPhase u v x‖ ≤
      112*|u| /(N^2*lam^3) + 192*u^2/(N^3*lam^4) := by
  have h1 := QbT u v (2/N) (-1) (N/2) (N/2) (3*N/2) lam 2
    (by positivity) le_rfl (by linarith) hlam
    (fun x hx => hs x ⟨hx.1, by linarith [hx.2]⟩) (by
      intro x hx
      apply abs_le.mpr
      have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
      constructor <;> nlinarith [hx.1,hx.2])
  have h2 := QbT u v (-(2/N)) 5 (N/2) (3*N/2) (5*N/2) lam 2
    (by positivity) (by linarith) (by linarith) hlam
    (fun x hx => hs x ⟨by linarith [hx.1], hx.2⟩) (by
      intro x hx
      apply abs_le.mpr
      have he : (-(2/N)*x)*N = -2*x := by field_simp [hN.ne']
      constructor <;> nlinarith [hx.1,hx.2])
  have hpos : 0 < 2/N := by positivity
  rw [abs_of_pos hpos] at h1
  rw [abs_neg, abs_of_pos hpos] at h2
  have he :
      (3*(2/N)*|u| /((N/2)^2*lam^3) + 2*2*|u| /((N/2)^3*lam^3) +
        3*2*u^2/((N/2)^4*lam^4))*(3*N/2-N/2) +
      (3*(2/N)*|u| /((N/2)^2*lam^3) + 2*2*|u| /((N/2)^3*lam^3) +
        3*2*u^2/((N/2)^4*lam^4))*(5*N/2-3*N/2) =
      112*|u| /(N^2*lam^3) + 192*u^2/(N^3*lam^4) := by
    field_simp
    ring
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq he)
theorem QbZ (N u v lam : ℝ) (hN : 0 < N) (hlam : 0 < lam)
    (hs : ∀ x ∈ Set.Icc (N/2) (5*N/2), lam ≤ |halaszLogSlope u v x|) :
    ‖Qao N u v‖ ≤ 8/(N*lam^2) +
      112*|u| /(N^2*lam^3) + 192*u^2/(N^3*lam^4) := by
  rw [Qdw N u v hN (by
    intro x hx
    exact abs_pos.mp (hlam.trans_le (hs x hx)))]
  exact (norm_sub_le _ _).trans (by
    have h1 := Qdu N u v lam hN hlam hs
    have h2 := QdH N u v lam hN hlam hs
    linarith)
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qdb (N u v x : ℝ) (hN : 0 < N) (hx : N/2 ≤ x)
    (hfar : 4*|u| ≤ N*|v|) : |v|/2 ≤ |halaszLogSlope u v x| := by
  have hxp : 0 < x := (half_pos hN).trans_le hx
  have hu : |u/x| ≤ 2*|u|/N := by
    rw [abs_div, abs_of_pos hxp]
    calc
      _ ≤ |u|/(N/2) := div_le_div_of_nonneg_left (abs_nonneg u) (half_pos hN) hx
      _ = _ := by ring
  have hv : 2*|u|/N ≤ |v|/2 := (div_le_iff₀ hN).mpr (by nlinarith)
  have hh := abs_add_le (v-u/x) (u/x)
  rw [sub_add_cancel, abs_sub_comm v (u/x)] at hh
  unfold halaszLogSlope
  linarith
theorem QbV (N u v : ℝ) (hN : 0 < N) (hv : v ≠ 0)
    (hfar : 4*|u| ≤ N*|v|) :
    ‖Qao N u v‖ ≤ 512/(N*v^2) := by
  have hvp : 0 < |v| := abs_pos.mpr hv
  apply (QbZ N u v (|v|/2) hN (half_pos hvp)
    (fun x hx => Qdb N u v x hN hx.1 hfar)).trans
  have hs : (4*|u|)^2 ≤ (N*|v|)^2 :=
    pow_le_pow_left₀ (by positivity) hfar 2
  have hm := mul_le_mul_of_nonneg_right hfar (mul_nonneg hN.le (abs_nonneg v))
  rw [← sq_abs v, ← sq_abs u]
  field_simp
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
lemma QdJ (N u v : ℝ) (hN : 0 < N) :
    ‖Qao N u v‖ ≤ 4*N := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := N/2) (b := 3*N/2) (C := (2:ℝ))
    (f := fun x => ((2/N*x-1:ℝ):ℂ)*halaszLogPhase u v x) (by
      intro x hx
      rw [norm_mul, QaV, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [Set.uIoc_of_le (by linarith : N/2 ≤ 3*N/2)] at hx
      apply abs_le.mpr
      have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
      constructor <;> nlinarith [hx.1,hx.2])
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 3*N/2) (b := 5*N/2) (C := (2:ℝ))
    (f := fun x => ((-(2/N)*x+5:ℝ):ℂ)*halaszLogPhase u v x) (by
      intro x hx
      rw [norm_mul, QaV, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [Set.uIoc_of_le (by linarith : 3*N/2 ≤ 5*N/2)] at hx
      apply abs_le.mpr
      have he : (-(2/N)*x)*N = -2*x := by field_simp [hN.ne']
      constructor <;> nlinarith [hx.1,hx.2])
  rw [abs_of_nonneg (by linarith : 0 ≤ 3*N/2-N/2)] at h1
  rw [abs_of_nonneg (by linarith : 0 ≤ 5*N/2-3*N/2)] at h2
  exact (norm_add_le _ _).trans (by linarith)
lemma QdP (N u : ℝ) (hN : 0 < N) (hu : u ≠ 0) :
    ‖Qao N u 0‖ ≤ 9300*N/u^2 := by
  have hu0 : 0 < |u| := abs_pos.mpr hu
  have hlam : 0 < 2*|u|/(5*N) := by positivity
  apply (QbZ N u 0 (2*|u|/(5*N)) hN hlam (by
    intro x hx
    have hxp : 0 < x := (half_pos hN).trans_le hx.1
    simp only [halaszLogSlope, sub_zero, abs_div, abs_of_pos hxp]
    calc
      _ = |u|/(5*N/2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg u) hxp hx.2)).trans_eq
  rw [← sq_abs u]
  field_simp [hN.ne', hu0.ne']
  ring
theorem QdO (N u : ℝ) (hN : 0 < N) :
    ‖Qao N u 0‖ ≤ 18600*N/(1+u^2) := by
  by_cases hsmall : u^2 ≤ 1
  · apply (QdJ N u 0 hN).trans
    apply (le_div_iff₀ (by positivity : 0 < 1+u^2)).mpr
    nlinarith [sq_nonneg u]
  · have hu : u ≠ 0 := by intro hu; subst u; norm_num at hsmall
    apply (QdP N u hN hu).trans
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero hu) (by positivity : 0 < 1+u^2)).mpr
    nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
noncomputable def Qan (N x : ℝ) : ℝ :=
  max 0 (min (2/N*x-1) (5-2/N*x))
lemma QdM (N x : ℝ) : 0 ≤ Qan N x :=
  le_max_left _ _
lemma Qbk (N x : ℝ) (hN : 0 < N) (hx : x ≤ N/2) :
    Qan N x = 0 := by
  unfold Qan
  apply max_eq_left
  apply (min_le_left _ _).trans
  have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
  nlinarith
lemma Qb1 (N x : ℝ) (hN : 0 < N) (hx : 5*N/2 ≤ x) :
    Qan N x = 0 := by
  unfold Qan
  apply max_eq_left
  apply (min_le_right _ _).trans
  have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
  nlinarith
lemma QdL (N x : ℝ) (hN : 0 < N)
    (hx : x ∈ Set.Icc (N/2) (3*N/2)) : Qan N x = 2/N*x-1 := by
  unfold Qan
  have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
  rw [min_eq_left (by nlinarith [hx.2]), max_eq_right (by nlinarith [hx.1])]
lemma QdN (N x : ℝ) (hN : 0 < N)
    (hx : x ∈ Set.Icc (3*N/2) (5*N/2)) : Qan N x = -(2/N)*x+5 := by
  unfold Qan
  have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
  rw [min_eq_right (by nlinarith [hx.1]), max_eq_right (by nlinarith [hx.2])]
  ring
lemma QdK (N x : ℝ) (hN : 0 < N)
    (hx : x ∈ Set.Icc N (2*N)) : 1 ≤ Qan N x := by
  unfold Qan
  apply le_max_of_le_right
  apply le_min
  · have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
    nlinarith [hx.1]
  · have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
    nlinarith [hx.2]
noncomputable def Qag (N u v x : ℝ) : ℂ :=
  (Qan N x:ℂ)*halaszLogPhase u v x
lemma QbY (N u v x : ℝ) (hN : 0 < N)
    (hx : x ∉ Set.Icc (N/2) (5*N/2)) : Qag N u v x = 0 := by
  rw [Set.mem_Icc, not_and_or] at hx
  rcases hx with hx | hx
  · simp only [not_le] at hx
    simp only [Qag, Qbk N x hN hx.le,
      Complex.ofReal_zero, zero_mul]
  · simp only [not_le] at hx
    simp only [Qag, Qb1 N x hN hx.le,
      Complex.ofReal_zero, zero_mul]
lemma QbX (N u v : ℝ) (hN : 0 < N) :
    Continuous (Qag N u v) := by
  have hw : Continuous (Qan N) := by unfold Qan; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have he : Qag N u v =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds (half_pos hN)] with x hx
      simp only [Qag, Qbk N x hN hx.le,
        Complex.ofReal_zero, zero_mul]
    exact he.continuousAt
  · exact (Complex.continuous_ofReal.comp hw).continuousAt.mul
      (Qa6 u v x hx).continuousAt
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
open scoped FourierTransform
lemma QdA (N u v : ℝ) (hN : 0 < N) :
    (∫ x, Qag N u v x) = Qao N u v := by
  have hz (x : ℝ) (hx : x ∉ Set.Ioc (N/2) (5*N/2)) :
      Qag N u v x = 0 := by
    rw [Set.mem_Ioc, not_and_or] at hx
    rcases hx with hx | hx
    · simp only [not_lt] at hx
      simp only [Qag, Qbk N x hN hx,
        Complex.ofReal_zero, zero_mul]
    · apply QbY N u v x hN
      intro hx'
      exact hx hx'.2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← intervalIntegral.integral_of_le (by linarith : N/2 ≤ 5*N/2)]
  have hc := QbX N u v hN
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (N/2) (3*N/2)) (hc.intervalIntegrable (3*N/2) (5*N/2))]
  unfold Qao
  congr 1
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : N/2 ≤ 3*N/2)] at hx
    unfold Qag
    rw [QdL N x hN hx]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : 3*N/2 ≤ 5*N/2)] at hx
    unfold Qag
    rw [QdN N x hN hx]
lemma Qdc (u ξ x : ℝ) :
    Complex.exp (((-2*Real.pi*x*ξ:ℝ):ℂ)*Complex.I)*halaszLogPhase u 0 x =
      halaszLogPhase u (2*Real.pi*ξ) x := by
  unfold halaszLogPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem QbW (N u ξ : ℝ) (hN : 0 < N) :
    𝓕 (Qag N u 0) ξ =
      Qao N u (2*Real.pi*ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he (x : ℝ) :
      Complex.exp (((-2*Real.pi*x*ξ:ℝ):ℂ)*Complex.I) • Qag N u 0 x =
        Qag N u (2*Real.pi*ξ) x := by
    rw [smul_eq_mul]
    unfold Qag
    rw [← mul_assoc, mul_comm _ (Qan N x:ℂ), mul_assoc,
      Qdc]
  simp_rw [he]
  exact QdA N u (2*Real.pi*ξ) hN
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Filter Asymptotics
open scoped FourierTransform
lemma Qdv (N u : ℝ) (hN : 0 < N) :
    (Qag N u 0) =O[cocompact ℝ] (fun x : ℝ => |x|^(-2:ℝ)) := by
  apply IsBigO.of_bound 1
  filter_upwards [(isCompact_Icc : IsCompact (Set.Icc (N/2) (5*N/2))).compl_mem_cocompact] with x hx
  rw [QbY N u 0 x hN hx, norm_zero]
  positivity
lemma Qdz (N u : ℝ) (hN : 0 < N) :
    (𝓕 (Qag N u 0)) =O[cocompact ℝ] (fun x : ℝ => |x|^(-2:ℝ)) := by
  let R := max 1 (2*|u|/(Real.pi*N))
  apply IsBigO.of_bound (512/(N*(2*Real.pi)^2))
  filter_upwards [(isCompact_Icc : IsCompact (Set.Icc (-R) R)).compl_mem_cocompact] with ξ hx
  have hξ : R < |ξ| := by
    by_contra hn
    apply hx
    exact abs_le.mp (le_of_not_gt hn)
  have hξ0 : ξ ≠ 0 := by
    have h1 : 1 < |ξ| := (le_max_left _ _).trans_lt hξ
    exact abs_pos.mp (lt_trans zero_lt_one h1)
  have hpos : 0 < Real.pi*N := mul_pos Real.pi_pos hN
  have hlow : 2*|u| ≤ |ξ| *(Real.pi*N) :=
    (div_le_iff₀ hpos).mp ((le_max_right _ _).trans hξ.le)
  have hfar : 4*|u| ≤ N*|2*Real.pi*ξ| := by
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    nlinarith
  have hfreq : 2*Real.pi*ξ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ0
  rw [QbW N u ξ hN]
  apply (QbV N u (2*Real.pi*ξ) hN hfreq hfar).trans_eq
  have hg : ‖|ξ|^(-2:ℝ)‖ = 1/ξ^2 := by
    rw [Real.rpow_neg (abs_nonneg ξ) 2, Real.rpow_two, norm_inv, Real.norm_eq_abs,
      abs_pow, abs_abs, sq_abs]
    rw [one_div]
  rw [hg]
  ring
theorem QdE (N u : ℝ) (hN : 0 < N) :
    (∑' n : ℤ, Qag N u 0 n) =
      ∑' k : ℤ, Qao N u (2*Real.pi*k) := by
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay
    (QbX N u 0 hN) (by norm_num : (1:ℝ)<2)
    (Qdv N u hN) (Qdz N u hN) 0
  simpa only [zero_add, fourier_coe_apply, mul_zero, neg_zero, Complex.ofReal_zero,
    zero_mul, zero_div, Complex.exp_zero, mul_one, QbW N u _ hN] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def halaszNearModes (R : ℝ) : Finset ℤ :=
  (Icc (-⌊R⌋) ⌊R⌋).erase 0
lemma Qbz (R : ℝ) (k : ℤ) :
    k ∈ halaszNearModes R ↔ k ≠ 0 ∧ |(k:ℝ)| ≤ R := by
  unfold halaszNearModes
  simp only [mem_erase, mem_Icc]
  constructor
  · rintro ⟨hk,hlo,hhi⟩
    refine ⟨hk,abs_le.mpr ⟨?_,Int.le_floor.mp hhi⟩⟩
    have hh : -k ≤ ⌊R⌋ := by omega
    have hr := Int.le_floor.mp hh
    push_cast at hr
    linarith
  · rintro ⟨hk,hr⟩
    have hh := abs_le.mp hr
    refine ⟨hk,?_,Int.le_floor.mpr hh.2⟩
    have hneg : ((-k:ℤ):ℝ) ≤ R := by push_cast; linarith [hh.1]
    have hi := Int.le_floor.mpr hneg
    omega
lemma Qdj (R : ℝ) (hR : 0 ≤ R) :
    ((halaszNearModes R).card:ℝ) ≤ 2*R := by
  have hm : (0:ℤ) ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
  have hz : (0:ℤ) ∈ Icc (-⌊R⌋) ⌊R⌋ := mem_Icc.mpr ⟨by omega,hm⟩
  have he := card_erase_add_one hz
  have hc := Int.card_Icc_of_le (a := -⌊R⌋) (b := ⌊R⌋) (by omega)
  have heR : ((halaszNearModes R).card:ℝ)+1 = ((Icc (-⌊R⌋) ⌊R⌋).card:ℝ) := by
    exact_mod_cast he
  have hcR : ((Icc (-⌊R⌋) ⌊R⌋).card:ℝ) = 2*(⌊R⌋:ℝ)+1 := by
    have hc' : ((Icc (-⌊R⌋) ⌊R⌋).card:ℤ) = 2*⌊R⌋+1 := by omega
    exact_mod_cast hc'
  have hf := Int.floor_le R
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def QaA : ℝ := ∑' k : ℤ, 1/(k:ℝ)^2
lemma Qa4 : 0 ≤ QaA :=
  tsum_nonneg (fun _ => by positivity)
theorem QdF (N u : ℝ) (hN : 0 < N) :
    ‖∑' n : ℤ, Qag N u 0 n‖ ≤
      18600*N/(1+u^2) + (440/Real.pi)*Real.sqrt |u| +
        (512/(N*(2*Real.pi)^2))*QaA := by
  let R := 2*|u|/(Real.pi*N)
  let S := halaszNearModes R
  let Z := 18600*N/(1+u^2)
  let B := 110*N/Real.sqrt |u|
  let C := 512/(N*(2*Real.pi)^2)
  let a : ℤ → ℝ := fun k => if k=0 then Z else 0
  let b : ℤ → ℝ := fun k => if k ∈ S then B else 0
  let c : ℤ → ℝ := fun k => C*(1/(k:ℝ)^2)
  have ha : Summable a := summable_of_ne_finset_zero (s := {0}) (by
    intro k hk
    dsimp [a]
    simp only [mem_singleton] at hk
    exact if_neg hk)
  have hb : Summable b := summable_of_ne_finset_zero (s := S) (by
    intro k hk
    exact if_neg hk)
  have hc : Summable c :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1<2)).mul_left C
  have hterm (k : ℤ) : ‖Qao N u (2*Real.pi*k)‖ ≤ a k+b k+c k := by
    by_cases hk : k=0
    · subst k
      simpa [a,b,c,Z,S,Qbz] using QdO N u hN
    have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    have hp : 0 < |(k:ℝ)| := abs_pos.mpr hkR
    have hv : 2*Real.pi*(k:ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hkR
    by_cases hs : k ∈ S
    · have hks := (Qbz R k).mp hs
      have hu : u ≠ 0 := by
        intro hu
        subst u
        have hR : R=0 := by simp [R]
        rw [hR] at hks
        linarith [hks.2]
      have h := QdI N u (2*Real.pi*k) hN hu
      have hcn : 0 ≤ c k := by dsimp [c,C]; positivity
      simpa only [a,b,if_neg hk,if_pos hs,zero_add] using h.trans (le_add_of_nonneg_right hcn)
    · have hout : R < |(k:ℝ)| := by
        by_contra hn
        exact hs ((Qbz R k).mpr ⟨hk,le_of_not_gt hn⟩)
      have hfar : 4*|u| ≤ N*|2*Real.pi*(k:ℝ)| := by
        have hpN : 0 < Real.pi*N := mul_pos Real.pi_pos hN
        have hh := (div_lt_iff₀ hpN).mp hout
        rw [abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
        nlinarith
      have h := QbV N u (2*Real.pi*k) hN hv hfar
      have he : 512/(N*(2*Real.pi*(k:ℝ))^2) = c k := by dsimp [c,C]; ring
      simpa only [a,b,if_neg hk,if_neg hs,zero_add] using h.trans_eq he
  have hnorm : Summable (fun k : ℤ => ‖Qao N u (2*Real.pi*k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm ((ha.add hb).add hc)
  have hZA : (∑' k : ℤ, a k) = Z := by
    rw [tsum_eq_sum (s := {0}) (fun k hk => by
      dsimp [a]
      simp only [mem_singleton] at hk
      exact if_neg hk)]
    simp [a]
  have hSB : (∑' k : ℤ, b k) = (S.card:ℝ)*B := by
    rw [tsum_eq_sum (s := S) (fun k hk => if_neg hk)]
    simp
  have hTC : (∑' k : ℤ, c k) = C*QaA := by
    exact tsum_mul_left
  have hcard : (S.card:ℝ) ≤ 2*R :=
    Qdj R (by dsimp [R]; positivity)
  have hmode : (2*R)*B = (440/Real.pi)*Real.sqrt |u| := by
    by_cases hu : u=0
    · subst u
      simp [R,B]
    have hsu : 0 < Real.sqrt |u| := Real.sqrt_pos.mpr (abs_pos.mpr hu)
    have he := Real.sq_sqrt (abs_nonneg u)
    dsimp [R,B]
    field_simp
    nlinarith
  rw [QdE N u hN]
  calc
    _ ≤ ∑' k : ℤ, ‖Qao N u (2*Real.pi*k)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℤ, (a k+b k+c k) := hnorm.tsum_le_tsum hterm ((ha.add hb).add hc)
    _ = Z+(S.card:ℝ)*B+C*QaA := by
      rw [(ha.add hb).tsum_add hc,ha.tsum_add hb,hZA,hSB,hTC]
    _ ≤ Z+(2*R)*B+C*QaA := by gcongr
    _ = _ := by rw [hmode]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical ComplexConjugate
theorem Qf2 {ι : Type*} (K : Finset ι)
    (w freq : ι → ℝ) (a : ι → ℂ) (hw : ∀ n ∈ K, 0 ≤ w n)
    (S : Finset ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ t ∈ S, ∑ s ∈ S,
      ‖Qaa K (fun n => (w n:ℂ)) freq (t-s)‖ ≤ B) :
    (∑ t ∈ S, ‖Qaa K (fun n => (w n:ℂ)*a n) freq t‖^2) ≤
      B * ∑ n ∈ K, w n*‖a n‖^2 := by
  let A := fun t n => (Real.sqrt (w n):ℂ)*Complex.exp (((freq n*t:ℝ):ℂ)*Complex.I)
  let b := fun n => (Real.sqrt (w n):ℂ)*a n
  have hs (n : ι) (hn : n ∈ K) : (Real.sqrt (w n):ℂ)*(Real.sqrt (w n):ℂ) = w n := by
    exact_mod_cast Real.mul_self_sqrt (hw n hn)
  have hp (t s : ℝ) : (∑ n ∈ K, A t n * conj (A s n)) =
      Qaa K (fun n => (w n:ℂ)) freq (t-s) := by
    apply sum_congr rfl
    intro n hn
    dsimp only [A, Qaa]
    rw [map_mul, conj_ofReal]
    calc
      _ = ((Real.sqrt (w n):ℂ)*(Real.sqrt (w n):ℂ)) *
          (Complex.exp (((freq n*t:ℝ):ℂ)*Complex.I) *
            conj (Complex.exp (((freq n*s:ℝ):ℂ)*Complex.I))) := by ring
      _ = _ := by
        rw [hs n hn, mrt_phase_pair]
        rw [show freq n*t-freq n*s = freq n*(t-s) by ring]
  have he (t : ℝ) : (∑ n ∈ K, A t n*b n) =
      Qaa K (fun n => (w n:ℂ)*a n) freq t := by
    apply sum_congr rfl
    intro n hn
    dsimp only [A, b, Qaa]
    calc
      _ = ((Real.sqrt (w n):ℂ)*(Real.sqrt (w n):ℂ))*a n*
          Complex.exp (((freq n*t:ℝ):ℂ)*Complex.I) := by ring
      _ = _ := by rw [hs n hn]
  have hm : (∑ n ∈ K, ‖b n‖^2) = ∑ n ∈ K, w n*‖a n‖^2 := by
    apply sum_congr rfl
    intro n hn
    simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw n hn)]
  have hr : ∀ t ∈ S, ∑ s ∈ S, ‖∑ n ∈ K, A t n*conj (A s n)‖ ≤ B := by
    simpa only [hp] using hrow
  simpa only [he, hm] using Qe3 S K A b hB hr
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaR (N : ℝ) : Finset ℕ :=
  range (⌈5*N/2⌉₊+1)
lemma QdC (N u : ℝ) (hN : 0 < N) (n : ℕ)
    (hn : n ∉ QaR N) :
    Qag N u 0 n = 0 := by
    have hnat : ⌈5*N/2⌉₊ < n := by simpa [QaR] using hn
    have hreal : (⌈5*N/2⌉₊:ℝ) < n := by exact_mod_cast hnat
    unfold Qag
    rw [Qb1 N n hN ((Nat.le_ceil _).trans hreal.le),
      Complex.ofReal_zero,zero_mul]
lemma QdD (N u : ℝ) (hN : 0 < N) (n : ℕ) :
    Qag N u 0 (-(n+1:ℝ)) = 0 := by
    unfold Qag
    rw [Qbk N _ hN (by
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith),Complex.ofReal_zero,zero_mul]
lemma Qdy (N u : ℝ) (hN : 0 < N) :
    (∑' n : ℤ, Qag N u 0 n) =
      ∑ n ∈ QaR N, Qag N u 0 n := by
  have hn := QdC N u hN
  have hs : Summable (fun n : ℕ => Qag N u 0 n) :=
    summable_of_ne_finset_zero hn
  have hneg : (fun n : ℕ => Qag N u 0 (-(n+1:ℝ))) = 0 := by
    funext n
    exact QdD N u hN n
  have hsn : Summable (fun n : ℕ => Qag N u 0 (-(n+1:ℝ))) := by
    rw [hneg]
    exact summable_zero
  have he := tsum_of_nat_of_neg_add_one (f := fun n : ℤ =>
    Qag N u 0 n) (by simpa only [Int.cast_natCast] using hs)
    (by simpa only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one] using hsn)
  simp only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one] at he
  rw [hneg] at he
  simp only [Pi.zero_def,tsum_zero,add_zero] at he
  exact he.trans (tsum_eq_sum hn)
lemma QdG (N t : ℝ) (hN : 0 < N) :
    Qaa (QaR N)
      (fun n => (Qan N n:ℂ)) (fun n => -Real.log n) t =
      ∑' n : ℤ, Qag N (-t) 0 n := by
  rw [Qdy N (-t) hN]
  unfold Qaa
  apply sum_congr rfl
  intro n _
  unfold Qag halaszLogPhase
  congr 2
  push_cast
  ring
theorem Qc4 (N t : ℝ) (hN : 0 < N) :
    ‖Qaa (QaR N)
      (fun n => (Qan N n:ℂ)) (fun n => -Real.log n) t‖ ≤
      18600*N/(1+t^2) + (440/Real.pi)*Real.sqrt |t| +
        (512/(N*(2*Real.pi)^2))*QaA := by
  rw [QdG N t hN]
  simpa only [neg_sq,abs_neg] using QdF N (-t) hN
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qb5 {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (δ b : ℝ) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|) :
    (S.filter (fun i => b ≤ x i ∧ x i < b + δ)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hiS, hix⟩ := mem_filter.mp hi
  obtain ⟨hjS, hjx⟩ := mem_filter.mp hj
  by_contra hij
  have hh := hsep i hiS j hjS hij
  have habs : |x i - x j| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith
lemma Qd2 {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (δ b : ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|) :
    (S.filter (fun i => b ≤ |x i| ∧ |x i| < b + δ)).card ≤ 2 := by
  let P := S.filter (fun i => b ≤ x i ∧ x i < b + δ)
  let Q := S.filter (fun i => b ≤ -x i ∧ -x i < b + δ)
  have hP : P.card ≤ 1 := Qb5 S x δ b hsep
  have hQ : Q.card ≤ 1 := by
    apply Qb5 S (fun i => -x i) δ b
    intro i hi j hj hij
    simpa only [neg_sub_neg, abs_sub_comm] using hsep i hi j hj hij
  have hsub : S.filter (fun i => b ≤ |x i| ∧ |x i| < b + δ) ⊆ P ∪ Q := by
    intro i hi
    obtain ⟨hiS, hix⟩ := mem_filter.mp hi
    by_cases hx : 0 ≤ x i
    · apply mem_union_left
      exact mem_filter.mpr ⟨hiS, by simpa only [abs_of_nonneg hx] using hix⟩
    · apply mem_union_right
      exact mem_filter.mpr ⟨hiS, by simpa only [abs_of_neg (lt_of_not_ge hx)] using hix⟩
  have hu := (card_le_card hsub).trans (card_union_le P Q)
  omega
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QfS {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |x i-x j|) :
    (∑ i ∈ S, 1/(1+(x i)^2)) ≤ 8 := by
  let b := fun i => ⌊|x i|⌋₊
  let L := S.sup b
  let F := fun j => S.filter (fun i => b i = j)
  have hindex (i : ι) (hi : i ∈ S) : b i ≤ L := le_sup hi
  have hband (j : ℕ) (i : ι) (hi : i ∈ F j) :
      (j:ℝ) ≤ |x i| ∧ |x i| < (j:ℝ)+1 := by
    have he := (mem_filter.mp hi).2
    have hl := Nat.floor_le (abs_nonneg (x i))
    have hu := Nat.lt_floor_add_one |x i|
    change (b i:ℝ) ≤ |x i| at hl
    change |x i| < (b i:ℝ)+1 at hu
    rw [he] at hl hu
    exact ⟨hl,hu⟩
  have hcard (j : ℕ) : (F j).card ≤ 2 := by
    apply (card_le_card (s := F j) (t := S.filter
      (fun i => (j:ℝ) ≤ |x i| ∧ |x i| < (j:ℝ)+1)) ?_).trans
      (Qd2 S x 1 j hsep)
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, hband j i hi⟩
  have hpiece (j : ℕ) : (∑ i ∈ F j, 1/(1+(x i)^2)) ≤ 2/(1+(j:ℝ)^2) := by
    calc
      _ ≤ ∑ _i ∈ F j, 1/(1+(j:ℝ)^2) := by
        apply sum_le_sum
        intro i hi
        have hs := pow_le_pow_left₀ (Nat.cast_nonneg j) (hband j i hi).1 2
        rw [sq_abs] at hs
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = ((F j).card:ℝ)/(1+(j:ℝ)^2) := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard j) (by positivity)
  have hpartition : (∑ i ∈ S, 1/(1+(x i)^2)) =
      ∑ j ∈ Icc 0 L, ∑ i ∈ F j, 1/(1+(x i)^2) := by
    symm
    exact sum_fiberwise_of_maps_to
      (fun i hi => mem_Icc.mpr ⟨Nat.zero_le _, hindex i hi⟩) _
  have hI : Icc 0 L = insert 0 (Ioc 0 L) := by
    ext j
    simp only [mem_Icc, mem_insert, mem_Ioc]
    omega
  have htail := Qcs (by norm_num : (0:ℝ)<1) L
  simp only [div_one] at htail
  rw [hpartition]
  apply (sum_le_sum (fun j _ => hpiece j)).trans
  rw [hI, sum_insert (by simp)]
  simp only [Nat.cast_zero, zero_pow (by omega : 2≠0), add_zero, div_one]
  have he : (∑ j ∈ Ioc 0 L, 2/(1+(j:ℝ)^2)) =
      2 * ∑ j ∈ Ioc 0 L, (1+(j:ℝ)^2)⁻¹ := by
    simp only [div_eq_mul_inv, mul_sum]
  rw [he]
  linarith
theorem Qf3 {ι : Type*} (K : Finset ι)
    (w freq : ι → ℝ) (a : ι → ℂ) (hw : ∀ n ∈ K, 0 ≤ w n)
    (S : Finset ℝ) (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hkernel : ∀ t ∈ S, ∀ s ∈ S,
      ‖Qaa K (fun n => (w n:ℂ)) freq (t-s)‖ ≤
        A/(1+(t-s)^2)+D) :
    (∑ t ∈ S, ‖Qaa K (fun n => (w n:ℂ)*a n) freq t‖^2) ≤
      (8*A+(S.card:ℝ)*D) * ∑ n ∈ K, w n*‖a n‖^2 := by
  apply Qf2 K w freq a hw S (by positivity)
  intro t ht
  have hc : (∑ s ∈ S, 1/(1+(t-s)^2)) ≤ 8 := by
    apply QfS S (fun s => t-s)
    intro s hs u hu hsu
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using hsep s hs u hu hsu
  calc
    _ ≤ ∑ s ∈ S, (A/(1+(t-s)^2)+D) := sum_le_sum (fun s hs => hkernel t ht s hs)
    _ = A*(∑ s ∈ S, 1/(1+(t-s)^2))+(S.card:ℝ)*D := by
      simp only [sum_add_distrib, div_eq_mul_inv, mul_sum, sum_const, nsmul_eq_mul,
        one_mul]
    _ ≤ A*8+(S.card:ℝ)*D := add_le_add (mul_le_mul_of_nonneg_left hc hA) le_rfl
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
theorem Qf1 {ι : Type*} (K P : Finset ι) (hPK : P ⊆ K)
    (w freq : ι → ℝ) (a : ι → ℂ) (hw : ∀ n ∈ K, 0 ≤ w n)
    (hwP : ∀ n ∈ P, 1 ≤ w n) (S : Finset ℝ)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hkernel : ∀ t ∈ S, ∀ s ∈ S,
      ‖Qaa K (fun n => (w n:ℂ)) freq (t-s)‖ ≤
        A/(1+(t-s)^2)+D) :
    (∑ t ∈ S, ‖Qaa P a freq t‖^2) ≤
      (8*A+(S.card:ℝ)*D) * ∑ n ∈ P, ‖a n‖^2 := by
  let b := fun n => if n ∈ P then a n/(w n:ℂ) else 0
  have hb (n : ι) (hn : n ∈ P) : (w n:ℂ)*b n = a n := by
    have hpos : 0 < w n := lt_of_lt_of_le zero_lt_one (hwP n hn)
    have hnz : (w n:ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    dsimp only [b]
    rw [if_pos hn]
    field_simp
  have he (t : ℝ) : Qaa K (fun n => (w n:ℂ)*b n) freq t =
      Qaa P a freq t := by
    unfold Qaa
    calc
      _ = ∑ n ∈ P, (w n:ℂ)*b n*Complex.exp (((freq n*t:ℝ):ℂ)*I) := by
        symm
        apply sum_subset hPK
        intro n _ hn
        simp [b,hn]
      _ = _ := sum_congr rfl (fun n hn => by rw [hb n hn])
  have hmass : (∑ n ∈ K, w n*‖b n‖^2) ≤ ∑ n ∈ P, ‖a n‖^2 := by
    calc
      _ = ∑ n ∈ P, w n*‖b n‖^2 := by
        symm
        apply sum_subset hPK
        intro n _ hn
        simp [b,hn]
      _ ≤ _ := by
        apply sum_le_sum
        intro n hn
        have hpos : 0 < w n := lt_of_lt_of_le zero_lt_one (hwP n hn)
        dsimp only [b]
        rw [if_pos hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos]
        calc
          _ = ‖a n‖^2/w n := by field_simp
          _ ≤ _ := div_le_self (sq_nonneg _) (hwP n hn)
  have h := Qf3 K w freq b hw S hsep hA hD hkernel
  simp_rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
lemma Qev (P : Finset ℕ) (F : ℕ → ℂ)
    (hF : OneBounded F) (N : ℕ) {a : ℝ} (ha : 1 ≤ a)
    (hx : 2 ≤ (N:ℝ)/a) :
    (∑ k ∈ Ioc ⌊(N:ℝ)/a⌋₊ ⌊(2*N:ℝ)/a⌋₊,
      ‖(F k/((Qae P k+1:ℕ):ℂ))/(k:ℂ)‖^2) ≤ 2*a/N := by
  let m := ⌊(N:ℝ)/a⌋₊
  let n := ⌊(2*N:ℝ)/a⌋₊
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hN : (0:ℝ) < N := by
    have hh := (le_div_iff₀ ha0).mp hx
    linarith
  obtain ⟨hm,hmn,_⟩ := Qex N ha0 hx
  change 0 < m at hm
  change m ≤ n at hmn
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hlower : (N:ℝ)/a ≤ 2*m := by
    have hfloor := Nat.lt_floor_add_one ((N:ℝ)/a)
    change (N:ℝ)/a < (m:ℝ)+1 at hfloor
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hcoeff := QfO P F hF
  change (∑ k ∈ Ioc m n, _) ≤ _
  calc
    _ ≤ ∑ k ∈ Ioc m n, ((k:ℝ)^2)⁻¹ := by
      apply sum_le_sum
      intro k hk
      have hk0 := hm.trans (mem_Ioc.mp hk).1
      have hkR : (0:ℝ) < k := by exact_mod_cast hk0
      rw [norm_div, Complex.norm_natCast]
      calc
        _ ≤ (1/(k:ℝ))^2 := pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (hcoeff k hk0) hkR.le) 2
        _ = _ := by simp
    _ ≤ (m:ℝ)⁻¹-(n:ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub hm.ne' hmn
    _ ≤ (m:ℝ)⁻¹ := sub_le_self _ (by positivity)
    _ ≤ 2*a/N := by
      rw [inv_eq_one_div, div_le_iff₀ hm0]
      have hh := (div_le_iff₀ ha0).mp hlower
      calc
        (1:ℝ) = (N:ℝ)/N := by field_simp
        _ ≤ (2*a*m)/N := div_le_div_of_nonneg_right (by nlinarith) hN.le
        _ = _ := by ring
theorem Qf0 (P : Finset ℕ) (F : ℕ → ℂ)
    (hF : OneBounded F) (N : ℕ) {a : ℝ} (ha : 1 ≤ a) (hx : 2 ≤ (N:ℝ)/a)
    (K : Finset ℕ) (hK : Ioc ⌊(N:ℝ)/a⌋₊ ⌊(2*N:ℝ)/a⌋₊ ⊆ K)
    (w : ℕ → ℝ) (hw : ∀ n ∈ K, 0 ≤ w n)
    (hw1 : ∀ n ∈ Ioc ⌊(N:ℝ)/a⌋₊ ⌊(2*N:ℝ)/a⌋₊, 1 ≤ w n)
    (S : Finset ℝ) (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hkernel : ∀ t ∈ S, ∀ s ∈ S,
      ‖Qaa K (fun n => (w n:ℂ))
        (fun n => -Real.log (n:ℝ)) (t-s)‖ ≤ A/(1+(t-s)^2)+D) :
    (∑ t ∈ S, ‖Qah P F N a t‖^2) ≤
      (8*A+(S.card:ℝ)*D)*(2*a/N) := by
  simp_rw [Qew P F N ha]
  apply (Qf1 K _ hK w (fun n => -Real.log (n:ℝ))
    (fun n => (F n/((Qae P n+1:ℕ):ℂ))/(n:ℂ))
    hw hw1 S hsep hA hD hkernel).trans
  exact mul_le_mul_of_nonneg_left
    (Qev P F hF N ha hx) (by positivity)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaF (M T : ℝ) : ℝ :=
  (440/Real.pi)*Real.sqrt (2*T) +
    (512/(M*(2*Real.pi)^2))*QaA
lemma Qdx (M : ℝ) (hM : 0 < M) (n : ℕ)
    (hn : n ∈ Ioc ⌊M⌋₊ ⌊2*M⌋₊) :
    n ∈ QaR M ∧ 1 ≤ Qan M n := by
  have hlow : M < n := (Nat.floor_lt hM.le).mp (mem_Ioc.mp hn).1
  have hu : (n:ℝ) ≤ 2*M :=
    (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))
  refine ⟨?_,QdK M n hM ⟨hlow.le,hu⟩⟩
  apply mem_range.mpr
  change n < ⌈5*M/2⌉₊+1
  apply Nat.lt_succ_of_le
  exact_mod_cast (show (n:ℝ) ≤ (⌈5*M/2⌉₊:ℝ) from
    (hu.trans (by linarith)).trans (Nat.le_ceil (5*M/2)))
lemma Qc5 (M T : ℝ) (hM : 0 < M) (_hT : 0 ≤ T)
    (S : Finset ℝ) (hS : ∀ t ∈ S, |t| ≤ T) :
    ∀ t ∈ S, ∀ s ∈ S,
      ‖Qaa (QaR M)
        (fun n => (Qan M n:ℂ)) (fun n => -Real.log n) (t-s)‖ ≤
      (18600*M)/(1+(t-s)^2)+QaF M T := by
  intro t ht s hs
  apply (Qc4 M (t-s) hM).trans
  have hts : |t-s| ≤ 2*T := by
    have hh := abs_sub t s
    linarith [hS t ht,hS s hs]
  have hroot := Real.sqrt_le_sqrt hts
  dsimp [QaF]
  rw [← add_assoc]
  gcongr
theorem Qdo (P : Finset ℕ) (F : ℕ → ℂ)
    (hF : OneBounded F) (N : ℕ) {a : ℝ} (ha : 1 ≤ a)
    (hx : 2 ≤ (N:ℝ)/a) {T : ℝ} (hT : 0 ≤ T)
    (S : Finset ℝ) (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) :
    (∑ t ∈ S, ‖Qah P F N a t‖^2) ≤
      (148800*((N:ℝ)/a)+(S.card:ℝ)*QaF ((N:ℝ)/a) T)*(2*a/N) := by
  have hM : 0 < (N:ℝ)/a := lt_of_lt_of_le (by norm_num) hx
  have he : (2*N:ℝ)/a = 2*((N:ℝ)/a) := by ring
  have hmem (n : ℕ) (hn : n ∈ Ioc ⌊(N:ℝ)/a⌋₊ ⌊(2*N:ℝ)/a⌋₊) :=
    Qdx ((N:ℝ)/a) hM n (by rwa [he] at hn)
  have h := Qf0 P F hF N ha hx
    (QaR ((N:ℝ)/a)) (fun n hn => (hmem n hn).1)
    (fun n => Qan ((N:ℝ)/a) n) (fun n _ => QdM _ n)
    (fun n hn => (hmem n hn).2) S hsep
    (by positivity : 0 ≤ 18600*((N:ℝ)/a))
    (by
      dsimp [QaF]
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) Qa4))
    (Qc5 ((N:ℝ)/a) T hM hT S hS)
  convert! h using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qf8 (G : ℝ → ℝ) (hG : Continuous G)
    (hG0 : ∀ t, 0 ≤ G t) {E : Set ℝ} (hE : MeasurableSet E)
    (a : ℝ) (hsub : E ⊆ Set.Ioc a (a+1)) (hne : E.Nonempty) :
    ∃ t ∈ E, (∫ u in E, G u) ≤ 2*G t := by
  have hab : a ≤ a+1 := by linarith
  have hiI : IntegrableOn G (Set.Ioc a (a+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (hG.intervalIntegrable a (a+1))
  have hi := hiI.mono_set hsub
  by_contra hn
  push Not at hn
  let C := ∫ u in E, G u
  have hC : 0 < C := by
    obtain ⟨t,ht⟩ := hne
    have hh := hn t ht
    dsimp only [C]
    linarith [hG0 t]
  have hiConst : IntegrableOn (fun _ : ℝ => C/2) (Set.Ioc a (a+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    ((continuous_const : Continuous (fun _ : ℝ => C/2)).intervalIntegrable a (a+1))
  have hc : C ≤ C/2 := by
    calc
      _ ≤ ∫ u in E, C/2 := setIntegral_mono_on hi (hiConst.mono_set hsub) hE
        (fun t ht => by have hh := hn t ht; change 2*G t < C at hh; linarith)
      _ ≤ ∫ u in Set.Ioc a (a+1), C/2 := setIntegral_mono_set hiConst
        (Filter.Eventually.of_forall (fun _ => by change 0 ≤ C/2; positivity))
        (Filter.Eventually.of_forall hsub)
      _ = _ := by
        rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const]
        simp
  linarith
lemma Qeh (J : Finset ℕ) (a : ℝ) (x : ℕ → ℝ)
    (hx : ∀ k ∈ J, x k ∈ Set.Ioc (a+k) (a+k+1)) :
    Set.InjOn x J := by
  intro k hk l hl hkl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hn : (k:ℝ)+1 ≤ l := by exact_mod_cast hlt
    have h1 := hx k hk
    have h2 := hx l hl
    rw [hkl] at h1
    linarith [h1.2,h2.1]
  · have hn : (l:ℝ)+1 ≤ k := by exact_mod_cast hlt
    have h1 := hx k hk
    have h2 := hx l hl
    rw [hkl] at h1
    linarith [h1.1,h2.2]
lemma Qei (J : Finset ℕ) (a : ℝ) (x : ℕ → ℝ)
    (hx : ∀ k ∈ J, x k ∈ Set.Ioc (a+k) (a+k+1))
    (hpar : ∀ k ∈ J, ∀ l ∈ J, k%2 = l%2) :
    ∀ t ∈ J.image x, ∀ s ∈ J.image x, t≠s → 1 ≤ |t-s| := by
  intro t ht s hs hts
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hs
  have hne : k≠l := fun h => hts (congrArg x h)
  have hmod := hpar k hk l hl
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hnat : k+2 ≤ l := by omega
    have hcast : (k:ℝ)+2 ≤ l := by exact_mod_cast hnat
    have h1 := hx k hk
    have h2 := hx l hl
    rw [abs_of_nonpos (by linarith [h1.2,h2.1] : x k-x l ≤ 0)]
    linarith [h1.2,h2.1]
  · have hnat : l+2 ≤ k := by omega
    have hcast : (l:ℝ)+2 ≤ k := by exact_mod_cast hnat
    have h1 := hx k hk
    have h2 := hx l hl
    rw [abs_of_nonneg (by linarith [h1.1,h2.2] : 0 ≤ x k-x l)]
    linarith [h1.1,h2.2]
theorem Qcu (G : ℝ → ℝ) (hG : Continuous G)
    (hG0 : ∀ t, 0 ≤ G t) {E : Set ℝ} (hE : MeasurableSet E)
    {T B : ℝ} (hT : 0 ≤ T) (hET : E ⊆ Set.Ioc (-T) T)
    (hsamples : ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ E) →
      (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) → ∑ t ∈ S, G t ≤ B) :
    (∫ t in E, G t) ≤ 4*B := by
  let N := ⌈2*T⌉₊
  let cell := fun k : ℕ => Set.Ioc (-T+k) (-T+k+1)
  let J := (range N).filter (fun k => (E ∩ cell k).Nonempty)
  have hselect (k : ℕ) (hk : k ∈ J) :
      ∃ t ∈ E ∩ cell k, (∫ u in E ∩ cell k, G u) ≤ 2*G t :=
    Qf8 G hG hG0 (hE.inter measurableSet_Ioc) (-T+k)
      Set.inter_subset_right (mem_filter.mp hk).2
  let x := fun k => if hk : k ∈ J then Classical.choose (hselect k hk) else 0
  have hx (k : ℕ) (hk : k ∈ J) : x k ∈ E ∩ cell k ∧
      (∫ u in E ∩ cell k, G u) ≤ 2*G (x k) := by
    simpa only [x, dif_pos hk] using Classical.choose_spec (hselect k hk)
  have hcover (t : ℝ) (ht : t ∈ E) : ∃ k ∈ range N, t ∈ cell k := by
    have ht' := hET ht
    have hpos : 0 < t+T := by linarith [ht'.1]
    have hcpos : 0 < ⌈t+T⌉₊ := Nat.ceil_pos.mpr hpos
    have hcN : ⌈t+T⌉₊ ≤ N := Nat.ceil_mono (by linarith [ht'.2])
    let k := ⌈t+T⌉₊-1
    have hsucc : k+1 = ⌈t+T⌉₊ := by dsimp [k]; omega
    have hcast : (k:ℝ)+1 = (⌈t+T⌉₊:ℝ) := by exact_mod_cast hsucc
    refine ⟨k,mem_range.mpr (by omega),?_⟩
    have hlo := Nat.ceil_lt_add_one hpos.le
    have hhi := Nat.le_ceil (t+T)
    change -T+(k:ℝ) < t ∧ t ≤ -T+(k:ℝ)+1
    constructor <;> linarith
  have hi : IntegrableOn G (Set.Ioc (-T) T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -T ≤ T)).mp
    (hG.intervalIntegrable (-T) T)
  have hc := Qfj (range N) cell
    (fun _ _ => measurableSet_Ioc) hE G (hi.mono_set hET)
    (fun t _ => hG0 t) hcover
  have he : (∑ k ∈ range N, ∫ t in E ∩ cell k, G t) =
      ∑ k ∈ J, ∫ t in E ∩ cell k, G t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro k hk hkJ
    have hn : ¬(E ∩ cell k).Nonempty := fun h => hkJ (mem_filter.mpr ⟨hk,h⟩)
    rw [Set.not_nonempty_iff_eq_empty.mp hn]
    simp
  rw [he] at hc
  have hp (I : Finset ℕ) (hIJ : I ⊆ J)
      (hpar : ∀ k ∈ I, ∀ l ∈ I, k%2=l%2) : (∑ k ∈ I, G (x k)) ≤ B := by
    have hcell (k : ℕ) (hk : k ∈ I) : x k ∈ cell k := (hx k (hIJ hk)).1.2
    have hbound := hsamples (I.image x)
      (fun t ht => by obtain ⟨k,hk,rfl⟩ := mem_image.mp ht; exact (hx k (hIJ hk)).1.1)
      (Qei I (-T) x hcell hpar)
    rw [sum_image (Qeh I (-T) x hcell)] at hbound
    exact hbound
  have h0 := hp (J.filter (fun k => k%2=0)) (filter_subset _ _)
    (fun k hk l hl => (mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm)
  have h1 := hp (J.filter (fun k => ¬k%2=0)) (filter_subset _ _)
    (fun k hk l hl => by have hkm := (mem_filter.mp hk).2; have hlm := (mem_filter.mp hl).2; omega)
  have hs : (∑ k ∈ J, G (x k)) ≤ 2*B := by
    have he := sum_filter_add_sum_filter_not J (fun k => k%2=0) (fun k => G (x k))
    linarith
  calc
    _ ≤ ∑ k ∈ J, ∫ t in E ∩ cell k, G t := hc
    _ ≤ ∑ k ∈ J, 2*G (x k) := sum_le_sum (fun k hk => (hx k hk).2)
    _ = 2*∑ k ∈ J, G (x k) := (mul_sum _ _ _).symm
    _ ≤ 4*B := by linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qdn (P : Finset ℕ) (F : ℕ → ℂ)
    (hF : OneBounded F) (N : ℕ) {a : ℝ} (ha : 1 ≤ a)
    (hx : 2 ≤ (N:ℝ)/a) {T : ℝ} (hT : 0 ≤ T)
    (S : Finset ℝ) (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    (hcost : (S.card:ℝ)*QaF ((N:ℝ)/a) T ≤ (N:ℝ)/a) :
    (∑ t ∈ S, ‖Qah P F N a t‖^2) ≤ 297602 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hN : (0:ℝ) < N := by
    have hh := (le_div_iff₀ ha0).mp hx
    linarith
  apply (Qdo P F hF N ha hx hT S hS hsep).trans
  calc
    _ ≤ (148800*((N:ℝ)/a)+(N:ℝ)/a)*(2*a/N) :=
      mul_le_mul_of_nonneg_right (add_le_add_right hcost _) (by positivity)
    _ = 297602 := by field_simp; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
noncomputable def QaQ : ℝ :=
  (440/Real.pi)*Real.sqrt 2 + (512/(2*Real.pi)^2)*QaA
lemma Qdp : 0 < QaQ := by
  unfold QaQ
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (by positivity) Qa4)
lemma Qc3 {L N a : ℝ} (hL : 0 ≤ L)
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
lemma Qdk {L R K : ℝ}
    (hcard : R ≤ K*Real.exp ((99/200:ℝ)*L))
    (hK : K ≤ Real.exp ((3/1000:ℝ)*L)) :
    R ≤ Real.exp ((249/500:ℝ)*L) := by
  calc
    _ ≤ K*Real.exp ((99/200:ℝ)*L) := hcard
    _ ≤ Real.exp ((3/1000:ℝ)*L)*Real.exp ((99/200:ℝ)*L) :=
      mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
lemma Qdq {L M T : ℝ} (hL : 0 ≤ L)
    (hM : 1 ≤ M) (_hT : 0 ≤ T) (hTU : T ≤ Real.exp L) :
    QaF M T ≤ QaQ * Real.exp (L/2) := by
  have hM0 : 0 < M := by linarith
  have he1 : 1 ≤ Real.exp (L/2) := Real.one_le_exp (by positivity)
  have hroot : Real.sqrt (2*T) ≤ Real.sqrt 2 * Real.exp (L/2) := by
    calc
      _ ≤ Real.sqrt (2*Real.exp L) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num),← Real.exp_half]
  have htail : (512/(M*(2*Real.pi)^2))*QaA ≤
      ((512/(2*Real.pi)^2)*QaA)*Real.exp (L/2) := by
    calc
      _ ≤ (512/(2*Real.pi)^2)*QaA := by
        apply mul_le_mul_of_nonneg_right _ Qa4
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith [sq_nonneg (2*Real.pi)]
      _ ≤ _ := le_mul_of_one_le_right
        (mul_nonneg (by positivity) Qa4) he1
  unfold QaF QaQ
  nlinarith [mul_le_mul_of_nonneg_left hroot (show 0 ≤ 440/Real.pi by positivity)]
theorem Qds :
    ∀ᶠ L : ℝ in atTop, ∀ M T R : ℝ,
      Real.exp ((999/1000:ℝ)*L) ≤ M → 0 ≤ T → T ≤ Real.exp L →
      0 ≤ R → R ≤ Real.exp ((249/500:ℝ)*L) →
      R*QaF M T ≤ M := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (1000*Real.log QaQ)] with L hL hc
  intro M T R hM hT hTU hR hRU
  have hM1 : 1 ≤ M := (Real.one_le_exp (by positivity)).trans hM
  have he := Qdq hL hM1 hT hTU
  have hsmall : Real.log QaQ ≤ L/1000 := by linarith
  calc
    _ ≤ Real.exp ((249/500:ℝ)*L)*
        (QaQ*Real.exp (L/2)) :=
      mul_le_mul hRU he (by
        unfold QaF
        exact add_nonneg (by positivity)
          (mul_nonneg (by positivity) Qa4)) (by positivity)
    _ = Real.exp (Real.log QaQ+(499/500:ℝ)*L) := by
      rw [Real.exp_add,Real.exp_log Qdp]
      rw [show (499/500:ℝ)*L=(249/500:ℝ)*L+L/2 by ring,Real.exp_add]
      ring
    _ ≤ Real.exp ((999/1000:ℝ)*L) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ M := hM
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qfe :
    ∀ᶠ L : ℝ in Filter.atTop,
    ∀ (V : ℕ → Finset ℕ) (F : ℕ → ℂ), OneBounded F →
    ∀ J j : ℕ, j < J → ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
    2 ≤ QaJ P Q (1/100) →
    (∀ p ∈ V (j+1), p.Prime) →
    (∀ p ∈ V (j+1), mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1)) →
    200*Real.log L+1 ≤ Real.log (mrtBandLower P Q (j+1)) →
    Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L →
    ∀ T : ℝ, 1 < T → T ≤ Real.exp L → ∀ S : Finset ℝ,
    (∀ t ∈ S, |t| ≤ T) →
    (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
    (∀ t ∈ S, t ∈ mrtNoSmallBand (Qay P Q (1/100))
      (QaS V F P Q (1/100))
      (QaT P Q (1/100)) J) →
    (S.card:ℝ) ≤ Real.exp ((249/500:ℝ)*L) := by
  filter_upwards [Qfh,QeY] with L hs hk
  intro V F hF J j hj P Q hP hPQ hQ hres hp hrange hlo hhi T hT hTU S hfreq hsep hno
  exact Qdk
    (hs V F hF J j hj P Q hQ hres hp hrange hlo hhi T hT hTU S hfreq hsep hno)
    (hk P Q (1/100) hP hPQ hQ (by norm_num) j hhi)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
open scoped Classical
noncomputable def Qad (L : ℝ) : ℝ :=
  Real.exp (2*L^(79/80:ℝ))
noncomputable def Qac (L : ℝ) : ℝ :=
  Real.exp (L/Real.log L)
noncomputable def Qab (L : ℝ) : ℝ := L^(1/80:ℝ)
theorem QaX :
    ∀ᶠ L : ℝ in atTop,
      2 ≤ Qab L ∧
      Real.exp (Real.sqrt L) < Qad L ∧
      Qad L ≤ Qac L ∧
      Qac L ≤ Real.exp (L/1000) ∧
      ∀ k ∈ mrtLogBins (Qab L)
        (Qad L) (Qac L),
      1 < Qak (Qab L) k ∧
      L^(79/80:ℝ) ≤ Real.log (Qak (Qab L) k) ∧
      Real.log (Qak (Qab L) k) ≤ L := by
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/80 by norm_num)).bound
    (show (0:ℝ)<1/2 by norm_num)
  have hres := (tendsto_rpow_atTop (show (0:ℝ)<1/80 by norm_num)).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [hb,hres,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1000:ℝ))]
    with L hb hres hL hLL
  have hL0 : 0 < L := by linarith
  have hlogL : 0 < Real.log L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg hlogL.le,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hb
  have hsmall : 2*Real.log L ≤ L^(1/80:ℝ) := by linarith
  have hpow : 1 ≤ L^(79/80:ℝ) := Real.one_le_rpow hL (by norm_num)
  have hmul : L^(79/80:ℝ)*L^(1/80:ℝ)=L := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hPQ : Qad L ≤ Qac L := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ hlogL).mpr
    have hh := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hL0.le (79/80))
    rw [hmul] at hh
    nlinarith
  have hsep : Real.exp (Real.sqrt L) < Qad L := by
    apply Real.exp_lt_exp.mpr
    have hh : Real.sqrt L ≤ L^(79/80:ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    linarith
  have hupper : Qac L ≤ Real.exp (L/1000) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hL0.le (by norm_num) hLL
  refine ⟨hres,hsep,hPQ,hupper,?_⟩
  intro k hk
  let Y := Qak (Qab L) k
  have hYlow : L^(79/80:ℝ) ≤ Real.log Y := by
    have hh := Qcj (show 1 ≤ Qab L by
      change 1 ≤ L^(1/80:ℝ)
      linarith)
      (Real.exp_pos _) (mem_Icc.mp hk).1
    have hh' := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hh
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),Real.log_exp] at hh'
    simp only [Real.log_exp] at hh'
    change -1+2*L^(79/80:ℝ) ≤ Real.log Y at hh'
    linarith
  have hY : 1 < Y := by
    change 1 < Real.exp ((k:ℝ)/Qab L)
    apply Real.one_lt_exp_iff.mpr
    have hh : 0 < Real.log Y := by linarith
    simpa only [Y,Qak,Real.log_exp] using hh
  have hQ1 : 1 ≤ Qac L := Real.one_le_exp (by positivity)
  have hYhi := Qbr (show 0 < Qab L by
    change 0 < L^(1/80:ℝ)
    linarith)
    hQ1 (mem_Icc.mp hk).2
  have hl : Real.log Y ≤ L/Real.log L := by
    simpa only [Qac,Real.log_exp] using
      Real.log_le_log (show 0 < Y by linarith) hYhi
  exact ⟨hY,hYlow,hl.trans (div_le_self hL0.le (by linarith))⟩
theorem QeG :
    ∀ᶠ L : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, (p:ℝ) ≤ Real.exp (Real.sqrt L)) →
      Disjoint S (mrtPrimeBand (Qad L) (Qac L)) := by
  filter_upwards [QaX] with L hL
  intro S hS
  apply disjoint_left.mpr
  intro p hp hq
  have hh := (Qa9 (Real.exp_pos _).le (Real.exp_pos _).le hq).1
  have hs := hS p hp
  have hsep : Real.exp (Real.sqrt L) < Real.exp (2*L^(79/80:ℝ)) := hL.2.1
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QfY (A : Finset ℕ) (B : ℕ → ℂ)
    (hB : OneBounded B) (N : ℕ) {a T θ : ℝ} (ha : 1 ≤ a)
    (hx : 2 ≤ (N:ℝ)/a) (hT : 0 ≤ T) (Q : ℝ → ℂ) (hQ : Continuous Q)
    {E : Set ℝ} (hE : MeasurableSet E) (hET : E ⊆ Set.Ioc (-T) T)
    (hcost : ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ E) →
      (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
      (S.card:ℝ)*QaF ((N:ℝ)/a) T ≤ (N:ℝ)/a)
    (hsmall : ∀ t ∈ E, ‖Q t‖ ≤ θ) :
    (∫ t in E, ‖Q t*Qah A B N a t‖^2) ≤ 1190408*θ^2 := by
  have hh := Qcu
    (fun t => ‖Q t*Qah A B N a t‖^2)
    ((hQ.mul (QaZ A B N a)).norm.pow 2)
    (fun _ => sq_nonneg _) hE hT hET (B := 297602*θ^2) (by
      intro S hS hsep
      have hfreq : ∀ t ∈ S, |t| ≤ T := by
        intro t ht
        obtain ⟨hl,hu⟩ := hET (hS t ht)
        exact abs_le.mpr ⟨by linarith,hu⟩
      have he := Qdn A B hB N ha hx hT S hfreq hsep
        (hcost S hS hsep)
      calc
        _ ≤ ∑ t ∈ S, θ^2*‖Qah A B N a t‖^2 := by
          apply sum_le_sum
          intro t ht
          rw [norm_mul,mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hsmall t (hS t ht)) 2) (sq_nonneg _)
        _ = θ^2*∑ t ∈ S, ‖Qah A B N a t‖^2 := (mul_sum _ _ _).symm
        _ ≤ θ^2*297602 := mul_le_mul_of_nonneg_left he (sq_nonneg _)
        _ = _ := by ring)
  linarith
theorem QeW :
    ∀ᶠ L : ℝ in Filter.atTop,
    ∀ (V : ℕ → Finset ℕ) (F : ℕ → ℂ), OneBounded F →
    ∀ J j : ℕ, j < J → ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
    2 ≤ QaJ P Q (1/100) →
    (∀ p ∈ V (j+1), p.Prime) →
    (∀ p ∈ V (j+1), mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1)) →
    200*Real.log L+1 ≤ Real.log (mrtBandLower P Q (j+1)) →
    Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L →
    ∀ T : ℝ, 1 < T → T ≤ Real.exp L → ∀ N : ℕ, Real.exp L ≤ N →
    ∀ B : ℕ → ℂ, OneBounded B → ∀ k ∈
      mrtLogBins (Qab L) (Qad L) (Qac L),
    ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioc (-T) T →
    (∀ t ∈ E, t ∈ mrtNoSmallBand (Qay P Q (1/100))
      (QaS V F P Q (1/100))
      (QaT P Q (1/100)) J) →
    (∀ t ∈ E, ‖QaB
      (mrtPrimeBand (Qad L) (Qac L)) F
        (Qab L) k t‖ ≤ L^(-100:ℝ)) →
    (∫ t in E, ‖QaB
      (mrtPrimeBand (Qad L) (Qac L)) F
        (Qab L) k t *
      Qah (mrtPrimeBand (Qad L) (Qac L))
        B N (Qak (Qab L) k) t‖^2) ≤
      1190408*(L^(-100:ℝ))^2 := by
  filter_upwards [Qfe,Qds,
    QaX,Filter.eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1000:ℝ))]
    with L hcard hcost hg hL hlog
  intro V F hF J j hj P Q hP hPQ hQ hres hp hrange hlo hhi T hT hTU N hN B hB k hk
    E hE hET hno hsmall
  let A := mrtPrimeBand (Qad L) (Qac L)
  let H := Qab L
  let a := Qak H k
  have hL0 : 0 ≤ L := by linarith
  have hH : 0 < H := by change 0 < Qab L; linarith [hg.1]
  have ha : 1 ≤ a := Qcp hH k
  have ha0 : 0 < a := by linarith
  have haU : a ≤ Real.exp (L/Real.log L) := by
    exact Qbr hH (Real.one_le_exp (by positivity)) (mem_Icc.mp hk).2
  have hM := Qc3 hL0 hlog ha0 haU hN
  have hM2 : 2 ≤ (N:ℝ)/a := by
    have hh := Real.add_one_le_exp ((999/1000:ℝ)*L)
    linarith
  apply QfY A B hB N ha hM2 (by linarith : 0 ≤ T)
    (QaB A F H k) (Qbe A F H k) hE hET
  · intro S hS hsep
    have hfreq : ∀ t ∈ S, |t| ≤ T := by
      intro t ht
      obtain ⟨hl,hu⟩ := hET (hS t ht)
      exact abs_le.mpr ⟨by linarith,hu⟩
    have hc := hcard V F hF J j hj P Q hP hPQ hQ hres hp hrange hlo hhi T hT hTU
      S hfreq hsep (fun t ht => hno t (hS t ht))
    exact hcost ((N:ℝ)/a) T S.card hM (by linarith) hTU (Nat.cast_nonneg _) hc
  · exact hsmall
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
lemma QeQ {L : ℝ} (hL : 1 < L) :
    Real.log (Qad L)/Real.log (Qac L) =
      2*Real.log L/L^(1/80:ℝ) := by
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hp := Real.rpow_pos_of_pos hL0 (1/80)
  have he : L^(79/80:ℝ)*L^(1/80:ℝ)=L := by
    rw [← Real.rpow_add hL0]
    norm_num
  simp only [Qad,Qac,Real.log_exp]
  field_simp [hL0.ne',hlog.ne',hp.ne']
  nlinarith [congrArg (fun x : ℝ => 2*Real.log L*x) he]
theorem QeO :
    ∀ᶠ L : ℝ in atTop,
      2 ≤ Qad L ∧
      (∑ p ∈ mrtPrimeBand (Qad L) (Qac L),
        1/(p:ℝ)) ≤ (1/50:ℝ)*Real.log L := by
  obtain ⟨C,hC,hM⟩ := Qcn
  filter_upwards [QaX,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (200*C)))]
    with L hg hL hlog
  have hL0 : 0 < L := by linarith
  have hlog1 : 1 ≤ Real.log L := (le_max_left _ _).trans hlog
  have hlog0 : 0 < Real.log L := by linarith
  have hLC : 200*C ≤ Real.log L := (le_max_right _ _).trans hlog
  have hpow : 1 ≤ L^(79/80:ℝ) := Real.one_le_rpow hL (by norm_num)
  have hP : 2 ≤ Qad L := by
    have hh := Real.add_one_le_exp (2*L^(79/80:ℝ))
    change 2 ≤ Real.exp (2*L^(79/80:ℝ))
    linarith
  refine ⟨hP,?_⟩
  have hm := (abs_le.mp (hM (Qad L) (Qac L)
    hP hg.2.2.1)).2
  have hmain : Real.log (Real.log (Qac L))-
      Real.log (Real.log (Qad L)) ≤ (1/80:ℝ)*Real.log L := by
    simp only [Qac,Qad,Real.log_exp]
    rw [Real.log_div hL0.ne' hlog0.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.rpow_pos_of_pos hL0 _).ne',
      Real.log_rpow hL0]
    have hll := Real.log_nonneg hlog1
    have htwo := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    linarith
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
lemma QeU {M L : ℝ} {j : ℕ} (hL : 1 ≤ L)
    (hM : M ≤ Real.log L/50) (hj : Real.log L/5 ≤ (j:ℝ)) :
    Real.exp (2*M)/(2:ℝ)^j ≤ L^(-3/50:ℝ) := by
  have hL0 : 0 < L := by linarith
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at hh
    linarith
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num),
    ← Real.exp_sub,Real.rpow_def_of_pos hL0]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right hj (show (0:ℝ) ≤ 1/2 by norm_num)
  have hn := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg j)
  nlinarith
lemma QeT {L Q C : ℝ} (N r : ℕ)
    (hL : 1 ≤ L) (hLL : 100 ≤ Real.log L)
    (hsmall : Real.log L/5+3 ≤ L/20)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ Real.exp (L/Real.log L))
    (hC0 : 0 ≤ C) (hC : C ≤ Q) (hN : Real.exp L ≤ N)
    (hr : ((2*r+1:ℕ):ℝ) ≤ Real.log L/5+3) :
    (1/(N:ℝ))*((2*r+1:ℕ):ℝ)*(C*Q+1)^(2*r) ≤ Real.exp (-L/4) := by
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log L := by linarith
  have hN0 : (0:ℝ) < N := (Real.exp_pos L).trans_le hN
  have hbase : 1 ≤ C*Q+1 := by nlinarith [mul_nonneg hC0 hQ0]
  have hbase0 : 0 < C*Q+1 := by linarith
  have hb : C*Q+1 ≤ 2*Real.exp (2*L/Real.log L) := by
    have hcq : C*Q ≤ Q^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hC hQ0]
    have hq2 := pow_le_pow_left₀ hQ0 hQ 2
    have hexp : (Real.exp (L/Real.log L))^2 = Real.exp (2*L/Real.log L) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp] at hq2
    have he1 : 1 ≤ Real.exp (2*L/Real.log L) := Real.one_le_exp (by positivity)
    linarith
  have hlogbase : Real.log (C*Q+1) ≤ Real.log 2+2*L/Real.log L := by
    have hh := Real.log_le_log hbase0 hb
    simpa only [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _),
      Real.log_exp] using hh
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog21 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hr' : ((2*r:ℕ):ℝ) ≤ Real.log L/5+3 := by
    push_cast at hr ⊢
    linarith
  have hfrac : 6*L/Real.log L ≤ (3/50:ℝ)*L := by
    apply (div_le_iff₀ hlog).mpr
    have hh := mul_le_mul_of_nonneg_right hLL
      (show 0 ≤ (3/50:ℝ)*L by positivity)
    nlinarith
  have hprod : (Real.log L/5+3)*(1+2*L/Real.log L) =
      (Real.log L/5+3)+2*L/5+6*L/Real.log L := by
    field_simp
    ring
  have hexponent : ((2*r:ℕ):ℝ)*Real.log (C*Q+1) ≤ (3/5:ℝ)*L := by
    calc
      _ ≤ (Real.log L/5+3)*(Real.log 2+2*L/Real.log L) :=
        mul_le_mul hr' hlogbase (Real.log_nonneg hbase) (by positivity)
      _ ≤ (Real.log L/5+3)*(1+2*L/Real.log L) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by rw [hprod]; linarith
  have hpow : (C*Q+1)^(2*r) ≤ Real.exp ((3/5:ℝ)*L) := by
    rw [Qbf hbase0]
    exact Real.exp_le_exp.mpr hexponent
  have hj : ((2*r+1:ℕ):ℝ) ≤ Real.exp (L/20) :=
    (hr.trans hsmall).trans (by linarith [Real.add_one_le_exp (L/20)])
  have hinv : 1/(N:ℝ) ≤ Real.exp (-L) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hN
  calc
    _ ≤ Real.exp (-L)*Real.exp (L/20)*Real.exp ((3/5:ℝ)*L) :=
      mul_le_mul (mul_le_mul hinv hj (by positivity) (by positivity)) hpow
        (by positivity) (by positivity)
    _ = Real.exp ((-7/20:ℝ)*L) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
theorem QeM : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (A N : ℕ) [NeZero N], Real.exp L ≤ N →
      (Qat (Fin N)).probability
        (fun j => mrtPrimeAvoids
          (mrtPrimeBand (Qad L) (Qac L)) (A+j.val)) ≤
        C*Real.log L/L^(1/80:ℝ) := by
  obtain ⟨C,hC,hband⟩ := Qfa
  refine ⟨2*C+2,by positivity,?_⟩
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<1/8 by norm_num)
  filter_upwards [QaX,QeO,hb,
    eventually_ge_atTop (120:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))]
    with L hg hm hb hL hLL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLgt : 1 < L := by linarith
  have hlog : 0 < Real.log L := by linarith
  rw [Real.norm_eq_abs,abs_of_pos hlog,Real.norm_eq_abs,Real.rpow_one,
    abs_of_pos hL0] at hb
  have hsmall : Real.log L/5+3 ≤ L/20 := by linarith
  intro A N _ hN
  let r := ⌈Real.log L/10⌉₊
  have hrlo : Real.log L/10 ≤ (r:ℝ) := Nat.le_ceil _
  have hrhi : (r:ℝ) < Real.log L/10+1 := Nat.ceil_lt_add_one (by positivity)
  have horder : Real.log L/5 ≤ ((2*r+1:ℕ):ℝ) := by push_cast; linarith
  have horder' : ((2*r+1:ℕ):ℝ) ≤ Real.log L/5+3 := by push_cast; linarith
  have htail := QeU hL1
    (show (∑ p ∈ mrtPrimeBand (Qad L) (Qac L),
      1/(p:ℝ)) ≤ Real.log L/50 by linarith [hm.2]) horder
  have hboundary := QeT N r hL1 hLL hsmall
    (show 0 ≤ Qac L from (Real.exp_pos _).le)
    (show Qac L ≤ Real.exp (L/Real.log L) from le_rfl)
    (Nat.cast_nonneg (mrtPrimeBand (Qad L) (Qac L)).card)
    (Qfl (Qad L) (Qac L)
      (Real.exp_pos _).le) hN horder'
  have hpower : L^(-3/50:ℝ) ≤ Real.log L/L^(1/80:ℝ) := by
    calc
      _ ≤ L^(-1/80:ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = 1/L^(1/80:ℝ) := by
        have he : (-1/80:ℝ) = -(1/80:ℝ) := by ring
        rw [he,Real.rpow_neg hL0.le]
        simp only [one_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hexp : Real.exp (-L/4) ≤ L^(-3/50:ℝ) := by
    rw [Real.rpow_def_of_pos hL0]
    apply Real.exp_le_exp.mpr
    linarith [Real.log_le_sub_one_of_pos hL0]
  have hh := hband (Qad L) (Qac L) hm.1 hg.2.2.1 A N r
  rw [mul_div_assoc,QeQ hLgt] at hh
  calc
    _ ≤ C*(2*Real.log L/L^(1/80:ℝ))+2*(Real.log L/L^(1/80:ℝ)) := by
      linarith [htail.trans hpower,hboundary.trans (hexp.trans hpower)]
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qd7 {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ q ∈ P j, q.Prime)
    (F : ℕ → ℂ) (hF : Multiplicative F) {p m : ℕ} (hp : p.Prime)
    (hpout : p ∉ J.biUnion P) (hm : 0 < m) (hpm : ¬p ∣ m) :
    Qai J P F (p*m) = F p * Qai J P F m := by
  have ha : mrtPrimeAvoids (J.biUnion P) p := by
    intro q hq hqp
    obtain ⟨j,hj,hqj⟩ := mem_biUnion.mp hq
    have he : q=p := (Nat.prime_dvd_prime_iff_eq (hP j hj q hqj) hp).mp hqp
    exact hpout (he ▸ mem_biUnion.mpr ⟨j,hj,hqj⟩)
  unfold Qai
  rw [Qd8 J P hP ha m]
  split_ifs
  · exact hF p m hp.pos hm (hp.coprime_iff_not_dvd.mpr hpm)
  · simp
theorem QeP {ι κ : Type*} [DecidableEq κ]
    (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime)
    (hout : Disjoint A (J.biUnion P))
    (K : Finset κ) (bin : ℕ → κ) (hbin : ∀ p ∈ A, bin p ∈ K)
    (lower : κ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ A, lower (bin p) ≤ p ∧ (p:ℝ) ≤ δ*lower (bin p))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T,
      ‖Qaf (Qaq A (Qai J P F)) N t -
        ∑ k ∈ K, Qaa (A.filter (fun p => bin p=k))
          (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t *
          Qah A (Qai J P F) N (lower k) t‖^2) ≤
      1408*Real.exp 1*(T/(N:ℝ)+1)*
        ((∑ p ∈ A, 1/(p:ℝ)^2)+(∑ p ∈ A, 1/(p:ℝ)^2)^2+(δ-1)) := by
  let C := Qai J P F
  let D := Qaf (Qaq A C) N
  let G := QaL A (fun p => lower (bin p)) N C
  let H := fun t => ∑ p ∈ A, Qap F p t *
    Qah A C N (lower (bin p)) t
  have hC : OneBounded C := QbD J P F hFb
  have hD : Continuous D := Qax _ _ _
  have hG : Continuous G := Qax _ _ _
  have hH : Continuous H := by
    apply continuous_finsetSum
    intro p _
    apply Continuous.mul _ (QaZ A C N (lower (bin p)))
    unfold Qap
    fun_prop
  have hb := Qep A hA (fun p => lower (bin p))
    hN hδ hδ2 hL C hC hT
  have hp := Qe5 A hA (fun p => lower (bin p))
    hN hδ hδ2 hL C F C hC hFb hC
    (fun p hpa m hm hpm => Qd7 J P hP F hF
      (hA p hpa) (fun hi => Finset.disjoint_left.mp hout hpa hi) hm hpm) hT
  have hpp : (∫ t in -T..T, ‖G t-H t‖^2) ≤
      512*Real.exp 1*(T/(N:ℝ)+1)*
        ((∑ p ∈ A, 1/(p:ℝ)^2)+(∑ p ∈ A, 1/(p:ℝ)^2)^2+(δ-1)) := by
    apply hp.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (sub_nonneg.mpr hδ)
  have hs := QbH (fun t => D t-H t) (fun t => G t-H t)
    (hD.sub hH) (hG.sub hH) hT.le (Set.Subset.refl (Set.Ioc (-T) T))
  have he (t : ℝ) : (D t-H t)-(G t-H t)=D t-G t := by ring
  simp only [he, ← intervalIntegral.integral_of_le (show -T ≤ T by linarith)] at hs
  have hbb : (∫ t in -T..T, ‖D t-H t‖^2) ≤
      1408*Real.exp 1*(T/(N:ℝ)+1)*
        ((∑ p ∈ A, 1/(p:ℝ)^2)+(∑ p ∈ A, 1/(p:ℝ)^2)^2+(δ-1)) := by
    apply hs.trans
    have hh := add_le_add
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hpp (by norm_num : (0:ℝ) ≤ 2))
    convert! hh using 1
    ring
  simpa only [D, H, C, QeX K A bin hbin lower N F
    (Qai J P F)] using hbb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QcZ (F G : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    Qaf (fun n => F n - G n) N t =
      Qaf F N t - Qaf G N t := by
  unfold Qaf Qaa
  simp only [sub_div, sub_mul, sum_sub_distrib]
lemma Qc0 {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Ioc N (2 * N),
      ‖(F n - Qai J P F n) / (n : ℂ)‖ ^ 2) ≤
      (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N ^ 2 := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    _ ≤ ∑ n ∈ Ioc N (2 * N), if ¬mrtTypical J P n then (1 / (N : ℝ)) ^ 2 else 0 := by
      apply sum_le_sum
      intro n hn
      have hn0 : 0 < n := hN.trans (mem_Ioc.mp hn).1
      have hnR : (N : ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1.le
      by_cases ht : mrtTypical J P n
      · simp [Qai, ht]
      · simp only [Qai, ht, ite_false, sub_zero, not_false_eq_true, ite_true]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        rw [norm_div, Complex.norm_natCast]
        exact (div_le_div_of_nonneg_right (hF n hn0) (by positivity)).trans
          (one_div_le_one_div_of_le hNr hnR)
    _ = _ := by rw [← sum_filter]; simp [div_eq_mul_inv]
theorem Qc1 {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖Qaf F N t -
        Qaf (Qai J P F) N t‖ ^ 2) ≤
      8 * Real.exp 1 * (T / N + 2) *
        (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm := Qbq (Ioc N (2 * N))
    (N := 2 * N) (by
      intro n hn
      exact mem_Ioc.mpr ⟨lt_trans hN (mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2⟩)
    (fun n => (F n - Qai J P F n) / (n : ℂ)) hT
  change (∫ t in -T..T, ‖Qaf
    (fun n => F n - Qai J P F n) N t‖ ^ 2) ≤ _ at hm
  simp_rw [QcZ] at hm
  apply hm.trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + ((2 * N : ℕ) : ℝ)) *
        ((((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N ^ 2) :=
      mul_le_mul_of_nonneg_left (Qc0 J P F hF hN) (by positivity)
    _ = _ := by push_cast; field_simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QdQ {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (N : ℕ) [NeZero N] :
    (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) =
      (N : ℝ) * (Qat (Fin N)).probability
        (fun n => ¬mrtTypical J P (N + 1 + n.val)) := by
  unfold FiniteLaw.probability FiniteLaw.average Qat
  dsimp only
  rw [← mul_sum, Fintype.card_fin, ← mul_assoc]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [mul_one_div_cancel hN, one_mul]
  calc
    _ = ∑ n ∈ Ioc N (2 * N), if ¬mrtTypical J P n then (1 : ℝ) else 0 := by
      rw [← sum_filter]
      simp
    _ = _ := by
      symm
      apply sum_bij (fun n : Fin N => fun _ => N + 1 + n.val)
      · intro n _
        apply mem_Ioc.mpr
        have hn := n.isLt
        omega
      · intro n _ m _ he
        apply Fin.ext
        omega
      · intro n hn
        refine ⟨⟨n - (N + 1), ?_⟩, mem_univ _, ?_⟩
        · have hn := mem_Ioc.mp hn
          omega
        · have hn := mem_Ioc.mp hn
          change N + 1 + (n - (N + 1)) = n
          omega
      · intro n _
        simp
lemma QdR {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) {N : ℕ} [NeZero N] (δ : ℝ)
    (hδ : (Qat (Fin N)).probability
      (fun n => ¬mrtTypical J P (N + 1 + n.val)) ≤ δ) :
    (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N ≤ δ := by
  rw [QdQ]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simpa [mul_div_cancel_left₀ _ hNr] using hδ
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qbs (P : Finset ℕ) (n : ℕ) :
    ¬mrtTypical ({()} : Finset Unit) (fun _ => P) n ↔ mrtPrimeAvoids P n := by
  simp [mrtTypical, mrtPrimeAvoids]
lemma Qf5 (P : Finset ℕ) (F : ℕ → ℂ) :
    Qaq P F =
      Qai ({()} : Finset Unit) (fun _ => P) F := by
  funext n
  have hz : Qae P n=0 ↔ mrtPrimeAvoids P n := by
    rw [Qbg, card_eq_zero]
    simp only [eq_empty_iff_forall_notMem, mem_filter, not_and, mrtPrimeAvoids]
  have ht := Qbs P n
  by_cases h : mrtTypical ({()} : Finset Unit) (fun _ => P) n
  · have ha : ¬mrtPrimeAvoids P n := fun ha => (ht.mpr ha) h
    simp [Qaq, Qai, hz, ha, h]
  · have ha : mrtPrimeAvoids P n := ht.mp h
    simp [Qaq, Qai, hz, ha, h]
lemma Qeb (P : Finset ℕ) {N : ℕ} [NeZero N]
    (δ : ℝ) (hδ : (Qat (Fin N)).probability
      (fun n => mrtPrimeAvoids P (N+1+n.val)) ≤ δ) :
    (((Ioc N (2*N)).filter (fun n => mrtPrimeAvoids P n)).card:ℝ)/N ≤ δ := by
  have hh := QdR ({()} : Finset Unit)
    (fun _ => P) δ (by simpa only [Qbs] using hδ)
  simpa only [Qbs] using hh
theorem QeL : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in Filter.atTop, ∀ (F : ℕ → ℂ), OneBounded F →
    ∀ (N : ℕ), Real.exp L ≤ N → ∀ T : ℝ, 0 < T →
      (∫ t in -T..T, ‖Qaf F N t -
        Qaf (Qaq
          (mrtPrimeBand (Qad L) (Qac L)) F) N t‖^2) ≤
        C*(T/N+1)*(Real.log L/L^(1/80:ℝ)) := by
  obtain ⟨C,hC,hprob⟩ := QeM
  refine ⟨16*Real.exp 1*C,by positivity,?_⟩
  filter_upwards [hprob,Filter.eventually_ge_atTop (1:ℝ)] with L hprob hL
  intro F hF N hN T hT
  have hN0 : (0:ℝ) < N := (Real.exp_pos L).trans_le hN
  have hNn : 0 < N := by exact_mod_cast hN0
  let : NeZero N := ⟨hNn.ne'⟩
  let P := mrtPrimeBand (Qad L) (Qac L)
  let d : ℝ := (((Ioc N (2*N)).filter (fun n => mrtPrimeAvoids P n)).card:ℝ)/N
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hd : d ≤ C*(Real.log L/L^(1/80:ℝ)) := by
    exact Qeb P _ (by
      simpa only [mul_div_assoc] using hprob (N+1) N hN)
  have hh := Qc1 ({()} : Finset Unit)
    (fun _ => P) F hF hNn hT
  rw [← Qf5] at hh
  simp only [Qbs] at hh
  change (∫ t in -T..T, ‖Qaf F N t -
    Qaf (Qaq P F) N t‖^2) ≤ _
  have hr : 0 ≤ T/(N:ℝ) := div_nonneg hT.le hN0.le
  calc
    _ ≤ 8*Real.exp 1*(T/N+2)*d := by
      simpa only [d,mul_div_assoc] using hh
    _ ≤ 16*Real.exp 1*(T/N+1)*d := by
      nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos 1).le hd0) hr]
    _ ≤ 16*Real.exp 1*(T/N+1)*(C*(Real.log L/L^(1/80:ℝ))) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qau {ι : Type*} (L : ℝ)
    (J : Finset ι) (P : ι → Finset ℕ) (F : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  let A := mrtPrimeBand (Qad L) (Qac L)
  let H := Qab L
  ∑ k ∈ mrtLogBins H (Qad L) (Qac L),
    QaB A F H k t *
      Qah A (Qai J P F) N (Qak H k) t
lemma Qcg {ι : Type*} (L : ℝ) (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (N : ℕ) :
    Continuous (Qau L J P F N) := by
  apply continuous_finsetSum
  intro k _
  exact (Qbe _ _ _ _).mul
    (QaZ _ _ _ _)
theorem QeK : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in Filter.atTop, ∀ {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ),
      (∀ j ∈ J, ∀ p ∈ P j, p.Prime) →
      (∀ j ∈ J, ∀ p ∈ P j, (p:ℝ) ≤ Real.exp (Real.sqrt L)) →
    ∀ F : ℕ → ℂ, Multiplicative F → OneBounded F →
    ∀ N : ℕ, Real.exp L ≤ N → ∀ T : ℝ, 0 < T →
      (∫ t in -T..T, ‖Qaf (Qai J P F) N t -
        Qau L J P F N t‖^2) ≤
        C*(T/N+1)*(Real.log L/L^(1/80:ℝ)) := by
  obtain ⟨C,hC,hmissing⟩ := QeL
  refine ⟨2*C+16896*Real.exp 1,by positivity,?_⟩
  filter_upwards [hmissing,QaX,QeG,
    Filter.eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1:ℝ))]
    with L hmissing hg hdis hL hlog
  intro ι J P hp hmax F hF hFb N hN T hT
  let A := mrtPrimeBand (Qad L) (Qac L)
  let H := Qab L
  let B := Qai J P F
  let K := mrtLogBins H (Qad L) (Qac L)
  have hB : OneBounded B := QbD J P F hFb
  have hN0 : (0:ℝ) < N := (Real.exp_pos L).trans_le hN
  have hNn : 0 < N := by exact_mod_cast hN0
  have hL0 : 0 < L := by linarith
  have hH : 2 ≤ H := hg.1
  have hH0 : 0 < H := by linarith
  have hA : ∀ p ∈ A, p.Prime := fun _ hp => Qba hp
  have hAout : Disjoint A (J.biUnion P) := by
    apply Disjoint.symm
    apply hdis
    intro p hp'
    obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hp'
    exact hmax j hj p hpj
  have hrange : ∀ p ∈ A, Qad L ≤ (p:ℝ) ∧
      (p:ℝ) ≤ Qac L := by
    intro p hp'
    have hh := Qa9 (Real.exp_pos _).le (Real.exp_pos _).le hp'
    exact ⟨hh.1.le,hh.2⟩
  have hd := Qck A hH (Real.exp_pos _) hA hrange
  have hw := QbG hH
  have hm := QeP J P hp A hA hAout K (mrtPrimeLogBin H)
    hd.1 (Qak H) hNn hw.1 hw.2.1 hd.2 F hF hFb hT
  change (∫ t in -T..T, ‖Qaf (Qaq A B) N t -
    Qau L J P F N t‖^2) ≤ _ at hm
  have hHP : H ≤ Qad L := by
    calc
      H ≤ Real.sqrt L := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ ≤ Real.exp (Real.sqrt L) := by linarith [Real.add_one_le_exp (Real.sqrt L)]
      _ ≤ Qad L := hg.2.1.le
  have herr := Qfo A hH hHP (fun p hp' => (hrange p hp').1)
  have hs : (∑ p ∈ A, 1/(p:ℝ)^2)+(∑ p ∈ A, 1/(p:ℝ)^2)^2+
      (Real.exp (1/H)-1) ≤ 6/H := by linarith [hw.2.2]
  have hnorm : 1/H ≤ Real.log L/L^(1/80:ℝ) := by
    change 1/H ≤ Real.log L/H
    exact div_le_div_of_nonneg_right hlog hH0.le
  have hfactor : 0 ≤ 1408*Real.exp 1*(T/(N:ℝ)+1) := by positivity
  have hm' : (∫ t in -T..T, ‖Qaf (Qaq A B) N t -
      Qau L J P F N t‖^2) ≤
        (8448*Real.exp 1)*(T/N+1)*(Real.log L/L^(1/80:ℝ)) := by
    apply hm.trans
    calc
      _ ≤ 1408*Real.exp 1*(T/(N:ℝ)+1)*(6/H) :=
        mul_le_mul_of_nonneg_left hs hfactor
      _ = (8448*Real.exp 1)*(T/N+1)*(1/H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)
  have hm'':= hmissing B hB N hN T hT
  have hD : Continuous (Qaf B N) := Qax _ _ _
  have hS : Continuous (Qaf (Qaq A B) N) :=
    Qax _ _ _
  have hG := Qcg L J P F N
  have hh := QbH
    (fun t => Qaf B N t-Qau L J P F N t)
    (fun t => Qaf (Qaq A B) N t-
      Qau L J P F N t)
    (hD.sub hG) (hS.sub hG) hT.le (Set.Subset.refl (Set.Ioc (-T) T))
  have he (t : ℝ) :
      (Qaf B N t-Qau L J P F N t)-
      (Qaf (Qaq A B) N t-
        Qau L J P F N t) =
      Qaf B N t-Qaf (Qaq A B) N t := by ring
  simp only [he,← intervalIntegral.integral_of_le (show -T ≤ T by linarith)] at hh
  apply hh.trans
  have hsum := add_le_add
    (mul_le_mul_of_nonneg_left hm'' (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hm' (by norm_num : (0:ℝ) ≤ 2))
  convert! hsum using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qcf {L : ℝ} (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) :
    ((mrtLogBins (Qab L) (Qad L)
      (Qac L)).card:ℝ) ≤
      2*Qab L*L/Real.log L := by
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 < Real.log L := by linarith
  have hH : 1 ≤ Qab L := Real.one_le_rpow hL (by norm_num)
  have hq : 1 ≤ L/Real.log L := (le_div_iff₀ hlog0).mpr (by
    linarith [Real.log_le_sub_one_of_pos hL0])
  have hQ : 1 ≤ Qac L := Real.one_le_exp (by positivity)
  have hh := Qci (P := Qad L) (by linarith :
    0 ≤ Qab L) hQ
  have hprod := one_le_mul_of_one_le_of_one_le hH hq
  calc
    _ ≤ Qab L*Real.log (Qac L)+1 := hh
    _ = Qab L*(L/Real.log L)+1 := by
      rw [Qac,Real.log_exp]
    _ ≤ 2*(Qab L*(L/Real.log L)) := by linarith
    _ = _ := by ring
theorem QeH {L : ℝ} (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) :
    (((mrtLogBins (Qab L) (Qad L)
      (Qac L)).card:ℝ)^2) /
      (Qab L*(L^(79/80:ℝ))^2) ≤ 4*L^(3/80:ℝ) := by
  have hL0 : 0 < L := by linarith
  have hH0 : 0 < Qab L := Real.rpow_pos_of_pos hL0 _
  have hcard := Qcf hL hlog
  have hratio : L/Real.log L ≤ L := div_le_self hL0.le hlog
  have hc : ((mrtLogBins (Qab L) (Qad L)
      (Qac L)).card:ℝ) ≤ 2*Qab L*L := by
    have hh := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2*Qab L by positivity)
    exact hcard.trans (by simpa only [mul_div_assoc] using hh)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
  have hp : (L^(79/80:ℝ))^2=L^(79/40:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
    norm_num
  have he : (2*Qab L*L)^2 /
      (Qab L*(L^(79/80:ℝ))^2) = 4*L^(3/80:ℝ) := by
    calc
      _ = 4*(Qab L*L^2)/(L^(79/80:ℝ))^2 := by
        field_simp [hH0.ne']
        ring
      _ = 4*(L^(1/80:ℝ)*L^(2:ℝ))/L^(79/40:ℝ) := by
        rw [hp,Real.rpow_two]
        rfl
      _ = 4*L^(161/80:ℝ)/L^(79/40:ℝ) := by
        rw [← Real.rpow_add hL0]
        norm_num
      _ = _ := by
        rw [mul_div_assoc,← Real.rpow_sub hL0]
        norm_num
  exact (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq he
theorem QeI {L : ℝ} (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) :
    (L^(-1/40:ℝ))^2 *
      ((((mrtLogBins (Qab L) (Qad L)
        (Qac L)).card:ℝ)^2) /
        (Qab L*(L^(79/80:ℝ))^2)) ≤ 4*L^(-1/80:ℝ) := by
  have hL0 : 0 < L := by linarith
  have hh := mul_le_mul_of_nonneg_left (QeH hL hlog)
    (sq_nonneg (L^(-1/40:ℝ)))
  apply hh.trans_eq
  have he : (L^(-1/40:ℝ))^2=L^(-1/20:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
    norm_num
  rw [he]
  calc
    _ = 4*(L^(-1/20:ℝ)*L^(3/80:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hL0]; norm_num
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QfG (Q R : ℝ → ℂ) (hQ : Continuous Q) (hR : Continuous R)
    {T θ A B : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hET : E ⊆ Set.Ioc (-T) T)
    (hsmall : (∫ t in E \ {t | θ ≤ ‖Q t‖}, ‖Q t*R t‖^2) ≤ A)
    (hlarge : (∫ t in E ∩ {t | θ ≤ ‖Q t‖}, ‖Q t*R t‖^2) ≤ B) :
    (∫ t in E, ‖Q t*R t‖^2) ≤ A+B := by
  have hset : MeasurableSet {t | θ ≤ ‖Q t‖} :=
    (isClosed_le continuous_const hQ.norm).measurableSet
  have hi := Qbd (hQ.mul hR) hT hET
  have he := integral_inter_add_sdiff hset hi
  simp only [Pi.mul_apply] at he
  linarith
lemma Qee {ι : Type*} (K : Finset ι) (G : ι → ℝ → ℂ)
    (hG : ∀ k ∈ K, Continuous (G k)) {T : ℝ} (hT : 0 ≤ T)
    {E : Set ℝ} (hET : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖∑ k ∈ K, G k t‖^2) ≤
      (K.card:ℝ)*∑ k ∈ K, (∫ t in E, ‖G k t‖^2) := by
  have hh := QfQ K (fun _ _ => (1:ℂ)) G hG
    (fun _ => (1:ℝ)) hT hET (by intros; simp)
  simpa only [one_mul,one_pow] using hh
lemma QeV {L : ℝ} (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) :
    (((mrtLogBins (Qab L) (Qad L)
      (Qac L)).card:ℝ)^2)*(L^(-100:ℝ))^2 ≤ 4*L^(-1/80:ℝ) := by
  have hL0 : 0 < L := by linarith
  have hH : Qab L ≤ L := by
    exact (Real.rpow_le_rpow_of_exponent_le hL (show (1/80:ℝ) ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one L)
  have hc := Qcf hL hlog
  have hratio : L/Real.log L ≤ L := div_le_self hL0.le hlog
  have hcard : ((mrtLogBins (Qab L) (Qad L)
      (Qac L)).card:ℝ) ≤ 2*L^2 := by
    calc
      _ ≤ 2*Qab L*(L/Real.log L) := by simpa only [mul_div_assoc] using hc
      _ ≤ 2*L*L := mul_le_mul (by linarith) hratio (by positivity) (by positivity)
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (sq_nonneg (L^(-100:ℝ)))
  have he : (2*L^2)^2*(L^(-100:ℝ))^2 = 4*L^(-196:ℝ) := by
    have hpow : (L^(-100:ℝ))^2 = L^(-200:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
      norm_num
    rw [show (2*L^2)^2=4*L^4 by ring]
    rw [hpow]
    rw [show L^(4:ℕ)=L^(4:ℝ) from (Real.rpow_natCast L 4).symm]
    rw [mul_assoc,← Real.rpow_add hL0]
    norm_num
  rw [he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL (show (-196:ℝ) ≤ -1/80 by norm_num))
    (by norm_num))
theorem QeJ {ι : Type*} {L T C₀ C₁ : ℝ}
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hT : 0 ≤ T)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (J : Finset ι) (P : ι → Finset ℕ) (F : ℕ → ℂ) (N : ℕ)
    {E : Set ℝ} (hET : E ⊆ Set.Ioc (-T) T)
    (hlow : ∀ k ∈ mrtLogBins (Qab L) (Qad L)
      (Qac L), L^(79/80:ℝ) ≤ Real.log (Qak (Qab L) k))
    (hbin : ∀ k ∈ mrtLogBins (Qab L) (Qad L)
      (Qac L),
      (∫ t in E, ‖QaB
        (mrtPrimeBand (Qad L) (Qac L)) F
          (Qab L) k t *
        Qah (mrtPrimeBand (Qad L) (Qac L))
          (Qai J P F) N (Qak (Qab L) k) t‖^2) ≤
        C₀*(L^(-100:ℝ))^2 + C₁*(L^(-1/40:ℝ))^2 /
          (Qab L*(Real.log (Qak (Qab L) k))^2)) :
    (∫ t in E, ‖Qau L J P F N t‖^2) ≤
      (4*C₀+4*C₁)*L^(-1/80:ℝ) := by
  let K := mrtLogBins (Qab L) (Qad L) (Qac L)
  let A := mrtPrimeBand (Qad L) (Qac L)
  let H := Qab L
  let G := fun k t => QaB A F H k t *
    Qah A (Qai J P F) N (Qak H k) t
  have hL0 : 0 < L := by linarith
  have hH0 : 0 < H := Real.rpow_pos_of_pos hL0 _
  have hg := Qee K G (fun k _ =>
    (Qbe _ _ _ _).mul
      (QaZ _ _ _ _)) hT hET
  change (∫ t in E, ‖Qau L J P F N t‖^2) ≤ _ at hg
  have hb : ∀ k ∈ K, (∫ t in E, ‖G k t‖^2) ≤
      C₀*(L^(-100:ℝ))^2 + C₁*(L^(-1/40:ℝ))^2/(H*(L^(79/80:ℝ))^2) := by
    intro k hk
    apply (hbin k hk).trans
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_left _ hH0.le
    exact pow_le_pow_left₀ (Real.rpow_nonneg hL0.le _) (hlow k hk) 2
  have hsum := mul_le_mul_of_nonneg_left (sum_le_sum hb) (Nat.cast_nonneg K.card)
  have hs := QeV hL hlog
  have hl := QeI hL hlog
  have hcs := mul_le_mul_of_nonneg_left hs hC₀
  have hcl := mul_le_mul_of_nonneg_left hl hC₁
  calc
    _ ≤ (K.card:ℝ)*∑ k ∈ K, (∫ t in E, ‖G k t‖^2) := hg
    _ ≤ (K.card:ℝ)*∑ _k ∈ K,
        (C₀*(L^(-100:ℝ))^2+C₁*(L^(-1/40:ℝ))^2/(H*(L^(79/80:ℝ))^2)) := hsum
    _ = C₀*((K.card:ℝ)^2*(L^(-100:ℝ))^2)+
        C₁*((L^(-1/40:ℝ))^2*((K.card:ℝ)^2/(H*(L^(79/80:ℝ))^2))) := by
      simp only [sum_const,nsmul_eq_mul]
      ring
    _ ≤ C₀*(4*L^(-1/80:ℝ))+C₁*(4*L^(-1/80:ℝ)) := add_le_add hcs hcl
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
theorem QfU [Fact QaH] : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (H u : ℝ) (P : Finset ℕ) (F : ℕ → ℂ), B ≤ H → 1 ≤ u →
      H^2 ≤ Real.exp u →
      (∀ p ∈ P, p.Prime ∧ u ≤ Real.log (p:ℝ) ∧ Real.log (p:ℝ) ≤ u+1/H) →
      OneBounded F →
      (∑ p ∈ P, ‖F p/(p:ℂ)‖^2/Real.log (p:ℝ)) ≤
        C/(H*Real.exp u*u^2) := by
  obtain ⟨C,B,hC,hB,hwindow⟩ := Qdl
  refine ⟨C,B,hC,hB,?_⟩
  intro H u P F hBH hu hscale hP hF
  have hH : 0 < H := lt_of_lt_of_le (by norm_num) (hB.trans hBH)
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hmass := hwindow H u P hBH hu hscale hP
  calc
    _ ≤ ∑ p ∈ P, (1/(Real.exp u*u^2))*(Real.log (p:ℝ)/(p:ℝ)) := by
      apply sum_le_sum
      intro p hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast (hP p hp).1.pos
      have hl : 0 < Real.log (p:ℝ) := hu0.trans_le (hP p hp).2.1
      have hey : Real.exp u ≤ (p:ℝ) := by
        simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr (hP p hp).2.1
      have hn : ‖F p/(p:ℂ)‖ ≤ 1/(p:ℝ) := by
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (hF p (hP p hp).1.pos) hp0.le
      have hd : Real.exp u*u^2 ≤ (p:ℝ)*(Real.log (p:ℝ))^2 := by
        exact mul_le_mul hey (pow_le_pow_left₀ hu0.le (hP p hp).2.1 2)
          (sq_nonneg _) hp0.le
      calc
        _ ≤ (1/(p:ℝ))^2/Real.log (p:ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) hl.le
        _ = (1/((p:ℝ)*(Real.log (p:ℝ))^2))*(Real.log (p:ℝ)/(p:ℝ)) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (by positivity) hd) (by positivity)
    _ = (1/(Real.exp u*u^2))*∑ p ∈ P, Real.log (p:ℝ)/(p:ℝ) :=
      (mul_sum _ _ _).symm
    _ ≤ (1/(Real.exp u*u^2))*(C/H) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
def QaU : Prop :=
  ∃ C L₀ : ℝ, 0 < C ∧ ∀ L Y : ℝ, L₀ ≤ L → 1 ≤ L → 2 ≤ Y →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) →
    ∀ (a : ℕ → ℂ) (S : Finset ℝ),
    (∀ t ∈ S, |t| ≤ Real.exp L) →
    (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
    (∑ t ∈ S, ‖Qaa P a (fun p => -Real.log (p:ℝ)) t‖^2) ≤
      C*(Y+(S.card:ℝ)*Y*Real.exp (-Real.log Y/L^(3/4:ℝ))*L^2)*
        ∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ)
lemma Qdr :
    ∀ᶠ L : ℝ in atTop, ∀ Y R : ℝ,
      L^(79/80:ℝ) ≤ Real.log Y → 0 ≤ R → R ≤ Real.exp (L^(3/100:ℝ)) →
      R*Real.exp (-Real.log Y/L^(3/4:ℝ))*L^2 ≤ 1 := by
  have hlog := (isLittleO_log_rpow_atTop (show (0:ℝ)<19/80 by norm_num)).bound
    (show (0:ℝ)<1/4 by norm_num)
  have hpow := (tendsto_rpow_atTop (show (0:ℝ)<83/400 by norm_num)).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [hlog,hpow,eventually_ge_atTop (1:ℝ)] with L hlog hpow hL
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.norm_eq_abs,abs_of_nonneg hlog0,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hlog
  have hprod : L^(3/100:ℝ)*L^(83/400:ℝ)=L^(19/80:ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hsmall : 2*L^(3/100:ℝ) ≤ L^(19/80:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hL0.le (3/100))
    rw [hprod] at hh
    linarith
  intro Y R hY _hR hRbound
  have hquot : L^(79/80:ℝ)/L^(3/4:ℝ)=L^(19/80:ℝ) := by
    rw [← Real.rpow_sub hL0]
    norm_num
  have hlarge : L^(19/80:ℝ) ≤ Real.log Y/L^(3/4:ℝ) := by
    rw [← hquot]
    exact div_le_div_of_nonneg_right hY (Real.rpow_nonneg hL0.le _)
  have hsq : L^2=Real.exp (2*Real.log L) := by
    rw [show 2*Real.log L=Real.log L+Real.log L by ring,Real.exp_add,Real.exp_log hL0]
    ring
  calc
    _ ≤ Real.exp (L^(3/100:ℝ))*Real.exp (-Real.log Y/L^(3/4:ℝ))*L^2 := by
      gcongr
    _ = Real.exp (L^(3/100:ℝ)-Real.log Y/L^(3/4:ℝ)+2*Real.log L) := by
      rw [hsq,← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero
theorem QaU.short_prime_energy [Fact QaH] (hprime : QaU) :
    ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧ ∀ᶠ L : ℝ in atTop,
      ∀ H Y : ℝ, B ≤ H → 2 ≤ Y → H^2 ≤ Y →
      L^(79/80:ℝ) ≤ Real.log Y → 1 ≤ Real.log Y →
      ∀ (P : Finset ℕ) (F : ℕ → ℂ),
      (∀ p ∈ P, p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) →
      (∀ p ∈ P, Real.log Y ≤ Real.log (p:ℝ) ∧ Real.log (p:ℝ) ≤ Real.log Y+1/H) →
      OneBounded F → ∀ (S : Finset ℝ),
      (∀ t ∈ S, |t| ≤ Real.exp L) →
      (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
      (S.card:ℝ) ≤ Real.exp (L^(3/100:ℝ)) →
      (∑ t ∈ S, ‖Qaa P (fun p => F p/(p:ℂ))
        (fun p => -Real.log (p:ℝ)) t‖^2) ≤ C/(H*(Real.log Y)^2) := by
  obtain ⟨C₁,L₀,hC₁,hprime⟩ := hprime
  obtain ⟨C₂,B,hC₂,hB,hmass⟩ := QfU
  refine ⟨2*C₁*C₂,B,by positivity,hB,?_⟩
  filter_upwards [Qdr,eventually_ge_atTop L₀,
    eventually_ge_atTop (1:ℝ)] with L herror hL₀ hL
  intro H Y hH hY hHY hYL hlogY P F hP hwindow hF S hheight hsep hcard
  have hY0 : 0 < Y := by linarith
  have hH0 : 0 < H := by linarith
  have hlogY0 : 0 < Real.log Y := by linarith
  have he := herror Y S.card hYL (Nat.cast_nonneg _) hcard
  have hkernel := hprime L Y hL₀ hL hY P hP (fun p => F p/(p:ℂ)) S hheight hsep
  have hpref : Y+(S.card:ℝ)*Y*Real.exp (-Real.log Y/L^(3/4:ℝ))*L^2 ≤ 2*Y := by
    have hh := mul_le_mul_of_nonneg_left he hY0.le
    nlinarith
  have hm := hmass H (Real.log Y) P F hH hlogY
    (by simpa only [Real.exp_log hY0] using hHY)
    (fun p hp => ⟨(hP p hp).1,(hwindow p hp).1,(hwindow p hp).2⟩) hF
  rw [Real.exp_log hY0] at hm
  calc
    _ ≤ C₁*(2*Y)*(∑ p ∈ P, ‖F p/(p:ℂ)‖^2/Real.log (p:ℝ)) :=
      hkernel.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpref hC₁.le)
        (sum_nonneg (fun p hp => div_nonneg (sq_nonneg _)
          (by have hh := (hwindow p hp).1; linarith))))
    _ ≤ C₁*(2*Y)*(C₂/(H*Y*(Real.log Y)^2)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp [hH0.ne',hY0.ne',hlogY0.ne']
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset MeasureTheory
open scoped Classical
theorem QaU.large_prime_product_energy [Fact QaH]
    (hprime : QaU) :
    ∃ C B₀ : ℝ, 0 < C ∧ 2 ≤ B₀ ∧ ∀ᶠ L : ℝ in atTop,
      ∀ H Y : ℝ, B₀ ≤ H → 2 ≤ Y → H^2 ≤ Y →
      L^(79/80:ℝ) ≤ Real.log Y → Real.log Y ≤ L → 1 ≤ Real.log Y →
      ∀ (P : Finset ℕ) (F : ℕ → ℂ),
      (∀ p ∈ P, p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) →
      (∀ p ∈ P, Real.log Y ≤ Real.log (p:ℝ) ∧ Real.log (p:ℝ) ≤ Real.log Y+1/H) →
      OneBounded F →
      ∀ (A : Finset ℕ) (B : ℕ → ℂ) (N : ℕ) (a U : ℝ), 0 ≤ U →
      ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioc (-Real.exp L) (Real.exp L) →
      (∀ t ∈ E, L^(-100:ℝ) ≤ ‖Qaa P
        (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖ →
        ‖Qah A B N a t‖ ≤ U) →
      (∫ t in E ∩ {t | L^(-100:ℝ) ≤ ‖Qaa P
        (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖},
        ‖Qaa P (fun p => F p/(p:ℂ))
          (fun p => -Real.log (p:ℝ)) t * Qah A B N a t‖^2) ≤
        C*U^2/(H*(Real.log Y)^2) := by
  obtain ⟨C,B₀,hC,hB₀,hprime⟩ := hprime.short_prime_energy
  refine ⟨4*C,B₀,by positivity,hB₀,?_⟩
  filter_upwards [hprime,QeN,eventually_ge_atTop (1:ℝ)]
    with L hprime hcount hL
  intro H Y hH hY hHY hYL hYU hlogY P F hP hwindow hF A B N a U _hU E hE hET hpoint
  let Q := Qaa P (fun p => F p/(p:ℂ))
    (fun p => -Real.log (p:ℝ))
  let R := Qah A B N a
  let D := E ∩ {t | L^(-100:ℝ) ≤ ‖Q t‖}
  have hQc : Continuous Q := Qax _ _ _
  have hRc : Continuous R := QaZ _ _ _ _
  have hD : MeasurableSet D := hE.inter (isClosed_le continuous_const hQc.norm).measurableSet
  have hDT : D ⊆ Set.Ioc (-Real.exp L) (Real.exp L) :=
    fun _ ht => hET ht.1
  have hsamples (S : Finset ℝ) (hS : ∀ t ∈ S, t ∈ D)
      (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) :
      (∑ t ∈ S, ‖Q t*R t‖^2) ≤ U^2*(C/(H*(Real.log Y)^2)) := by
    have hheight : ∀ t ∈ S, |t| ≤ Real.exp L := by
      intro t ht
      exact abs_le.mpr ⟨(hDT (hS t ht)).1.le,(hDT (hS t ht)).2⟩
    have hcard := hcount Y (Real.exp L) (by linarith) hYL hYU
      (Real.one_lt_exp_iff.mpr (by linarith)) le_rfl P
      (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2) F hF S hheight hsep
      (fun t ht => (hS t ht).2)
    have hp := hprime H Y hH hY hHY hYL hlogY P F hP hwindow hF S hheight hsep hcard
    calc
      _ = ∑ t ∈ S, ‖Q t‖^2*‖R t‖^2 := by
        apply sum_congr rfl
        intro t _
        rw [norm_mul,mul_pow]
      _ ≤ ∑ t ∈ S, ‖Q t‖^2*U^2 := by
        apply sum_le_sum
        intro t ht
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact pow_le_pow_left₀ (norm_nonneg _) (hpoint t (hS t ht).1 (hS t ht).2) 2
      _ = U^2*∑ t ∈ S, ‖Q t‖^2 := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro t _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (sq_nonneg U)
  have hi := Qcu (fun t => ‖Q t*R t‖^2)
    ((hQc.mul hRc).norm.pow 2) (fun _ => sq_nonneg _) hD
    (Real.exp_pos L).le hDT hsamples
  change (∫ t in D, ‖Q t*R t‖^2) ≤ _
  apply hi.trans_eq
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
theorem Qff [Fact QaH] (hprime : QaU) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in Filter.atTop,
    ∀ (V : ℕ → Finset ℕ) (F : ℕ → ℂ), OneBounded F →
    ∀ J j : ℕ, j < J → ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
    2 ≤ QaJ P Q (1/100) →
    (∀ p ∈ V (j+1), p.Prime) →
    (∀ p ∈ V (j+1), mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1)) →
    200*Real.log L+1 ≤ Real.log (mrtBandLower P Q (j+1)) →
    Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L →
    ∀ N : ℕ, Real.exp L ≤ N → ∀ E : Set ℝ,
    MeasurableSet E → E ⊆ Set.Ioc (-Real.exp L) (Real.exp L) →
    (∀ t ∈ E, t ∈ mrtNoSmallBand (Qay P Q (1/100))
      (QaS V F P Q (1/100))
      (QaT P Q (1/100)) J) →
    (∀ k ∈ mrtLogBins (Qab L) (Qad L)
        (Qac L), ∀ t ∈ E,
      L^(-100:ℝ) ≤ ‖QaB
        (mrtPrimeBand (Qad L) (Qac L)) F
          (Qab L) k t‖ →
      ‖Qah (mrtPrimeBand (Qad L) (Qac L))
        (Qai (Icc 1 J) V F) N
        (Qak (Qab L) k) t‖ ≤ 2*L^(-1/40:ℝ)) →
    (∫ t in E, ‖Qau L (Icc 1 J) V F N t‖^2) ≤ C*L^(-1/80:ℝ) := by
  obtain ⟨C,B₀,hC,hB₀,hlarge⟩ := hprime.large_prime_product_energy
  refine ⟨4*1190408+4*(4*C),by positivity,?_⟩
  filter_upwards [hlarge,QeW,QaX,
    (tendsto_rpow_atTop (show (0:ℝ)<1/80 by norm_num)).eventually
      (Filter.eventually_ge_atTop B₀),
    Filter.eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1:ℝ))]
    with L hlarge hsmall hg hHlarge hL hlog
  intro V F hF J j hj P Q hP hPQ hQ hres hp hrange hlo hhi N hN E hE hET hno hpoint
  let A := mrtPrimeBand (Qad L) (Qac L)
  let H := Qab L
  let B := Qai (Icc 1 J) V F
  let K := mrtLogBins H (Qad L) (Qac L)
  have hL0 : 0 < L := by linarith
  have hH : 2 ≤ H := hg.1
  have hH0 : 0 < H := by linarith
  have hB : OneBounded B := QbD _ _ _ hF
  have hT : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL0
  apply QeJ hL hlog (Real.exp_pos L).le
    (by norm_num : (0:ℝ) ≤ 1190408) (show 0 ≤ 4*C by positivity) (Icc 1 J) V F N hET
    (fun k hk => (hg.2.2.2.2 k hk).2.1)
  intro k hk
  let Y := Qak H k
  let Qk := QaB A F H k
  let Rk := Qah A B N Y
  let D := {t | L^(-100:ℝ) ≤ ‖Qk t‖}
  have hQc : Continuous Qk := Qbe _ _ _ _
  have hRc : Continuous Rk := QaZ _ _ _ _
  have hD : MeasurableSet D := (isClosed_le continuous_const hQc.norm).measurableSet
  have hS : (∫ t in E \ D, ‖Qk t*Rk t‖^2) ≤ 1190408*(L^(-100:ℝ))^2 := by
    apply hsmall V F hF J j hj P Q hP hPQ hQ hres hp hrange hlo hhi
      (Real.exp L) hT le_rfl N hN B hB k hk (E \ D) (hE.diff hD)
      (fun t ht => hET ht.1) (fun t ht => hno t ht.1)
    intro t ht
    exact (lt_of_not_ge ht.2).le
  have hY := hg.2.2.2.2 k hk
  have hY0 : 0 < Y := by change 0 < Qak H k; exact lt_trans zero_lt_one hY.1
  have hlogY : 1 ≤ Real.log Y :=
    (Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 79/80)).trans hY.2.1
  have hY2 : 2 ≤ Y := by linarith [Real.log_le_sub_one_of_pos hY0]
  have hHY : H^2 ≤ Y := by
    have he : H^2=L^(1/40:ℝ) := by
      change (L^(1/80:ℝ))^2=L^(1/40:ℝ)
      rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
      norm_num
    rw [he]
    calc
      _ ≤ L^(79/80:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ ≤ Real.log Y := hY.2.1
      _ ≤ Y := by linarith [Real.log_le_sub_one_of_pos hY0]
  have hdata (p : ℕ) (hp' : p ∈ A.filter (fun p => mrtPrimeLogBin H p=k)) :
      p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y := by
    have hpp := Qba (mem_filter.mp hp').1
    have hh := QbF hH0 hpp.one_lt.le
    rw [(mem_filter.mp hp').2] at hh
    refine ⟨hpp,hh.1,hh.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (QbG hH).2.1 hY0.le
  have hwindow (p : ℕ) (hp' : p ∈ A.filter (fun p => mrtPrimeLogBin H p=k)) :
      Real.log Y ≤ Real.log (p:ℝ) ∧ Real.log (p:ℝ) ≤ Real.log Y+1/H := by
    have hpp := (hdata p hp').1
    have hh := QbF hH0 hpp.one_lt.le
    rw [(mem_filter.mp hp').2] at hh
    refine ⟨Real.log_le_log hY0 hh.1,?_⟩
    have hu := Real.log_le_log (by exact_mod_cast hpp.pos) hh.2
    change Real.log (p:ℝ) ≤ Real.log (Real.exp (1/H)*Y) at hu
    simpa only [Real.log_mul (Real.exp_ne_zero _) hY0.ne',Real.log_exp,add_comm] using hu
  have hG := hlarge H Y hHlarge hY2 hHY hY.2.1 hY.2.2 hlogY
    (A.filter (fun p => mrtPrimeLogBin H p=k)) F hdata hwindow hF
    A B N Y (2*L^(-1/40:ℝ)) (by positivity) E hE hET (hpoint k hk)
  have hh := QfG Qk Rk hQc hRc (Real.exp_pos L).le hET hS hG
  convert! hh using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
theorem Qfg [Fact QaH] (hprime : QaU) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in Filter.atTop,
    ∀ (V : ℕ → Finset ℕ) (F : ℕ → ℂ), Multiplicative F → OneBounded F →
    ∀ J j : ℕ, j < J →
    (∀ i ∈ Icc 1 J, ∀ p ∈ V i, p.Prime) →
    (∀ i ∈ Icc 1 J, ∀ p ∈ V i, (p:ℝ) ≤ Real.exp (Real.sqrt L)) →
    ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
    2 ≤ QaJ P Q (1/100) →
    (∀ p ∈ V (j+1), mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1)) →
    200*Real.log L+1 ≤ Real.log (mrtBandLower P Q (j+1)) →
    Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L →
    ∀ N : ℕ, Real.exp L ≤ N → ∀ E : Set ℝ,
    MeasurableSet E → E ⊆ Set.Ioc (-Real.exp L) (Real.exp L) →
    (∀ t ∈ E, t ∈ mrtNoSmallBand (Qay P Q (1/100))
      (QaS V F P Q (1/100))
      (QaT P Q (1/100)) J) →
    (∀ k ∈ mrtLogBins (Qab L) (Qad L)
        (Qac L), ∀ t ∈ E,
      L^(-100:ℝ) ≤ ‖QaB
        (mrtPrimeBand (Qad L) (Qac L)) F
          (Qab L) k t‖ →
      ‖Qah (mrtPrimeBand (Qad L) (Qac L))
        (Qai (Icc 1 J) V F) N
        (Qak (Qab L) k) t‖ ≤ 2*L^(-1/40:ℝ)) →
    (∫ t in E, ‖Qaf (Qai (Icc 1 J) V F) N t‖^2) ≤
      C*Real.log L/L^(1/80:ℝ) := by
  obtain ⟨C₀,hC₀,hcoarse⟩ := Qff hprime
  obtain ⟨C₁,hC₁,hfactor⟩ := QeK
  refine ⟨2*C₀+4*C₁,by positivity,?_⟩
  filter_upwards [hcoarse,hfactor,Filter.eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1:ℝ))]
    with L hcoarse hfactor hL hlog
  intro V F hF hFb J j hj hp hmax P Q hP hPQ hQ hres hrange hlo hhi N hN E hE hET hno hpoint
  have hmem : j+1 ∈ Icc 1 J := mem_Icc.mpr ⟨by omega,by omega⟩
  have hc := hcoarse V F hFb J j hj P Q hP hPQ hQ hres (hp (j+1) hmem)
    hrange hlo hhi N hN E hE hET hno hpoint
  have hf := hfactor (Icc 1 J) V hp hmax F hF hFb N hN (Real.exp L) (Real.exp_pos L)
  have hN0 : (0:ℝ) < N := (Real.exp_pos L).trans_le hN
  have hratio : Real.exp L/(N:ℝ)+1 ≤ 2 := by
    have hh := (div_le_one hN0).mpr hN
    linarith
  have hL0 : 0 < L := by linarith
  have hd : 0 ≤ Real.log L/L^(1/80:ℝ) := by positivity
  have hf' : (∫ t in -Real.exp L..Real.exp L,
      ‖Qaf (Qai (Icc 1 J) V F) N t-
        Qau L (Icc 1 J) V F N t‖^2) ≤
      2*C₁*(Real.log L/L^(1/80:ℝ)) := by
    apply hf.trans
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hratio hC₁.le) hd
    convert! hh using 1
    ring
  have hpower : L^(-1/80:ℝ) ≤ Real.log L/L^(1/80:ℝ) := by
    calc
      _ ≤ L^(-1/80:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = 1/L^(1/80:ℝ) := by
        rw [show (-1/80:ℝ)=-(1/80:ℝ) by ring,Real.rpow_neg hL0.le]
        simp only [one_div]
      _ ≤ _ := div_le_div_of_nonneg_right hlog (by positivity)
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hpower hC₀.le)
  have hs := QbH
    (Qaf (Qai (Icc 1 J) V F) N)
    (Qau L (Icc 1 J) V F N)
    (Qax _ _ _)
    (Qcg _ _ _ _ _) (Real.exp_pos L).le hET
  apply hs.trans
  have hh := add_le_add (mul_le_mul_of_nonneg_left hf' (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 2))
  convert! hh using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def QbA (P Q : ℝ) (J N : ℕ) (F : ℕ → ℂ) : Set ℝ :=
  Set.Ioc (-(N:ℝ)) N ∩ mrtNoSmallBand (Qay P Q (1/100))
    (QaS
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F P Q (1/100))
    (QaT P Q (1/100)) J
lemma Qea (P Q : ℝ) (J N : ℕ) (F : ℕ → ℂ) :
    MeasurableSet (QbA P Q J N F) :=
  measurableSet_Ioc.inter (Qfd _ _ _
    (fun _ _ => Qbe _ _ _ _) J)
lemma Qd9 {P Q B : ℝ} (hQ : 1 ≤ Real.log Q) (J : ℕ)
    (hupper : mrtBandUpper Q J ≤ B) :
    ∀ i ∈ Icc 1 J, ∀ p ∈ mrtPrimeBand (mrtBandLower P Q i) (mrtBandUpper Q i),
      (p:ℝ) ≤ B := by
  intro i hi p hp
  have hpU := (Qa9 (Real.exp_pos _).le (Real.exp_pos _).le hp).2
  have hu := Qca hQ (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have he := Real.exp_le_exp.mpr hu
  rw [Real.exp_log (show 0 < mrtBandUpper Q i from Real.exp_pos _),
    Real.exp_log (show 0 < mrtBandUpper Q J from Real.exp_pos _)] at he
  exact hpU.trans (he.trans hupper)
theorem Qfi [Fact QaH] (hprime : QaU) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ F : ℕ → ℂ, Multiplicative F → OneBounded F →
    ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      2 ≤ QaJ P Q (1/100) →
    ∀ J : ℕ, 1 ≤ J →
      200*Real.log (Real.log N)+1 ≤ Real.log (mrtBandLower P Q J) →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log N)) →
    ∀ τ r : ℝ, (∀ a : ℝ, 1 ≤ a → a ≤ Real.exp (Real.log N/Real.log (Real.log N)) →
      ∀ t : ℝ, |t| ≤ N → r ≤ |t-τ| →
      ‖Qah
        (mrtPrimeBand (Qad (Real.log N)) (Qac (Real.log N)))
        (Qai (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N a t‖ ≤
        2*(Real.log N)^(-1/40:ℝ)) →
    (∫ t in QbA P Q J N F ∩ {t | r ≤ |t-τ|},
      ‖Qaf (Qai (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N t‖^2) ≤
      C*Real.log (Real.log N)/(Real.log N)^(1/80:ℝ) := by
  obtain ⟨C,hC,henergy⟩ := Qfg hprime
  refine ⟨C,hC,?_⟩
  have hlog : Filter.Tendsto (fun N:ℕ => Real.log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually henergy,hlog.eventually QaX,
    Filter.eventually_ge_atTop 2,hlog.eventually (Filter.eventually_ge_atTop (1:ℝ))]
    with N henergy hg hN hL1
  intro F hFm hFb P Q hP hPQ hQ hres J hJ hlo hupper τ r hcap
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  let L := Real.log (N:ℝ)
  let E := QbA P Q J N F ∩ {t | r ≤ |t-τ|}
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0< N by omega)
  have hLL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hp : ∀ i ∈ Icc 1 J, ∀ p ∈ V i, p.Prime := fun _ _ _ hp => Qba hp
  have hmax : ∀ i ∈ Icc 1 J, ∀ p ∈ V i, (p:ℝ) ≤ Real.exp (Real.sqrt L) :=
    Qd9 hQ J hupper
  have hupperlog : Real.log (mrtBandUpper Q J) ≤ Real.sqrt L := by
    calc
      _ ≤ Real.log (Real.exp (Real.sqrt L)) :=
        Real.log_le_log (show 0 < mrtBandUpper Q J from Real.exp_pos _) hupper
      _ = _ := Real.log_exp _
  have hj : J-1 < J := by omega
  have hji : J-1+1=J := by omega
  have hET : E ⊆ Set.Ioc (-Real.exp L) (Real.exp L) := by
    rw [Real.exp_log hN0]
    exact fun _ ht => ht.1.1
  apply henergy V F hFm hFb J (J-1) hj hp hmax P Q hP hPQ hQ hres
  · intro p hp'
    rw [hji] at hp' ⊢
    have hh := Qa9 (Real.exp_pos _).le (Real.exp_pos _).le hp'
    exact ⟨hh.1.le,hh.2⟩
  · simpa only [hji] using hlo
  · simpa only [hji] using hupperlog
  · exact (Real.exp_log hN0).le
  · exact (Qea P Q J N F).inter (measurableSet_le measurable_const (by fun_prop))
  · exact hET
  · exact fun _ ht => ht.1.2
  · intro k hk t ht _hlarge
    let H := Qab L
    let a := Qak H k
    have hH : 0 < H := by change 0 < Qab L; linarith [hg.1]
    exact hcap a (Qcp hH k)
      (Qbr hH (Real.one_le_exp (by positivity)) (mem_Icc.mp hk).2)
      t (abs_le.mpr ⟨ht.1.1.1.le,ht.1.1.2⟩) ht.2
end TPC
end OAI
open OAI.TPC
theorem OMA.solution : OMA.R_oeis_a349229_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h
  letI : Fact QaH := ⟨h⟩
  exact Qfi
