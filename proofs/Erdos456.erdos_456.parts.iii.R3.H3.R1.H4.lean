import OMAReductions.R_Erdos456_erdos_456_parts_iii_R3_H3_R1
import Mathlib

/-!
Step Erdos456.erdos_456.parts.iii.R3.H3.R1.H4:
Combines discrete discretization of the 105-dimensional certificate (`CertDiscrete`),
generalized log-box Maynard-Tao sieve core (`MaynardCore`, adapted from
lefttosolve2/open-math-agents `proofs/Erdos6.erdos_6.variants.decreasing.R1.H2.lean`,
Apache-2.0), and Brun pure sieve / CRT weighting (`MaynardBrun`) to prove `H4`.
-/


/-
Section 1: Converting the H3 105-dimensional certificate to discrete box weights.
-/

namespace CertDiscrete

open Finset Filter Topology

lemma list_sum_range (n : ℕ) (u : ℕ → ℕ) :
    ((List.range n).map u).sum = ∑ i ∈ range n, u i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, sum_range_succ]

def pTerm (i : ℕ) : ℚ := ((2 * i).factorial : ℚ) / (i.factorial : ℚ)

def coeffP : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ x ∈ antidiagonal n, coeffP k x.1 * pTerm x.2

def HVal (k n : ℕ) : ℚ := (n.factorial : ℚ) * coeffP k n

lemma coeffP_zero_right (k : ℕ) : coeffP k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [coeffP, pTerm, ih]

lemma HVal_zero (k : ℕ) : HVal k 0 = 1 := by
  simp [HVal, coeffP_zero_right]

lemma coeffP_eq_multinomial (k n : ℕ) :
    coeffP k n =
      ∑ α ∈ (Fintype.piFinset (fun _ : Fin k => range (n + 1))).filter
        (fun α => ∑ i : Fin k, α i = n),
        ∏ i : Fin k, pTerm (α i) := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn; simp [coeffP]
    · simp only [coeffP, if_neg hn]
      symm
      apply Finset.sum_eq_zero
      intro α hα
      have := (mem_filter.mp hα).2
      simp at this
      exact (hn this.symm).elim
  | succ k ih =>
    rw [coeffP]
    let S (m : ℕ) := (Fintype.piFinset (fun _ : Fin k => range (m + 1))).filter
      (fun α => ∑ i : Fin k, α i = m)
    have hsplit : (∑ x ∈ antidiagonal n, coeffP k x.1 * pTerm x.2) =
        ∑ x ∈ antidiagonal n, ∑ α ∈ S x.1,
          (∏ i : Fin k, pTerm (α i)) * pTerm x.2 := by
      refine sum_congr rfl fun x _ => ?_
      rw [ih x.1, sum_mul]
    rw [hsplit, ← sum_sigma (antidiagonal n) (fun x => S x.1)
      (fun p => (∏ i : Fin k, pTerm (p.2 i)) * pTerm p.1.2)]
    refine sum_nbij'
      (fun p => Fin.snoc p.2 p.1.2)
      (fun β => ⟨(∑ i : Fin k, β i.castSucc, β (Fin.last k)), fun i => β i.castSucc⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hx, hα⟩ := mem_sigma.mp hp
      have hadd : p.1.1 + p.1.2 = n := mem_antidiagonal.mp hx
      obtain ⟨hαr, hαs⟩ := mem_filter.mp hα
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]; omega
        · simp only [Fin.snoc_castSucc, mem_range]
          have := mem_range.mp (Fintype.mem_piFinset.mp hαr j)
          omega
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hαs, hadd]
    · intro β hβ
      obtain ⟨hβr, hβs⟩ := mem_filter.mp hβ
      rw [Fin.sum_univ_castSucc] at hβs
      refine mem_sigma.mpr ⟨mem_antidiagonal.mpr hβs, mem_filter.mpr ⟨?_, rfl⟩⟩
      refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_
      have hle : β i.castSucc ≤ ∑ j : Fin k, β j.castSucc :=
        Finset.single_le_sum (f := fun j : Fin k => β j.castSucc) (fun _ _ => Nat.zero_le _) (mem_univ i)
      dsimp only; omega
    · intro p hp
      obtain ⟨hx, hα⟩ := mem_sigma.mp hp
      have hαs := (mem_filter.mp hα).2
      apply Sigma.ext
      · ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last, hαs]
      · refine heq_of_eq (funext fun i => ?_)
        simp [Fin.snoc_castSucc]
    · intro β _
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]
    · intro p _
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]

noncomputable def QPoly : Polynomial ℚ :=
  ∑ i ∈ range 13, Polynomial.C (pTerm i) * Polynomial.X ^ i

lemma QPoly_coeff (i : ℕ) (hi : i ≤ 12) : QPoly.coeff i = pTerm i := by
  unfold QPoly
  rw [Polynomial.finsetSum_coeff, sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hji]
  · intro h; exact (h (mem_range.mpr (by omega))).elim

lemma QPoly_pow_coeff (k n : ℕ) (hn : n ≤ 12) : (QPoly ^ k).coeff n = coeffP k n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one, coeffP]
  | succ k ih =>
    rw [pow_succ, Polynomial.coeff_mul, coeffP]
    refine sum_congr rfl fun x hx => ?_
    have hadd := mem_antidiagonal.mp hx
    rw [ih x.1 (by omega), QPoly_coeff x.2 (by omega)]

lemma HVal_recurrence {k n : ℕ} (hk : 12 ≤ k) (hn1 : 1 ≤ n) (hn2 : n ≤ 12) :
    (n : ℚ) * HVal k n =
      ∑ i ∈ range (n + 1),
        ((((k + 1) * i - n : ℕ) * (n.factorial / (i.factorial * (n - i).factorial)) *
          (2 * i).factorial : ℕ) : ℚ) * HVal k (n - i) := by
  have hderiv : QPoly * Polynomial.derivative (QPoly ^ k) =
      (k : Polynomial ℚ) * Polynomial.derivative QPoly * QPoly ^ k := by
    rw [Polynomial.derivative_pow]
    have hpow : QPoly * (QPoly ^ (k - 1)) = QPoly ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    calc
      QPoly * ((k : Polynomial ℚ) * QPoly ^ (k - 1) * Polynomial.derivative QPoly)
          = (k : Polynomial ℚ) * Polynomial.derivative QPoly * (QPoly * QPoly ^ (k - 1)) := by ring
      _ = _ := by rw [hpow]
  have hcoeff := congrArg (fun P : Polynomial ℚ => P.coeff (n - 1)) hderiv
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul] at hcoeff
  have hL : (∑ x ∈ antidiagonal (n - 1),
      QPoly.coeff x.1 * (Polynomial.derivative (QPoly ^ k)).coeff x.2) =
      (n : ℚ) * coeffP k n +
        ∑ i ∈ Icc 1 n, pTerm i * ((n - i : ℕ) : ℚ) * coeffP k (n - i) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => QPoly.coeff a * (Polynomial.derivative (QPoly ^ k)).coeff b)]
    rw [Nat.succ_eq_add_one, show n - 1 + 1 = n by omega]
    have hpt : ∀ i ∈ range n,
        QPoly.coeff i * (Polynomial.derivative (QPoly ^ k)).coeff (n - 1 - i) =
          pTerm i * ((n - i : ℕ) : ℚ) * coeffP k (n - i) := by
      intro i hi
      have hil : i < n := mem_range.mp hi
      rw [QPoly_coeff i (by omega), Polynomial.coeff_derivative]
      have heq : n - 1 - i + 1 = n - i := by omega
      rw [heq, QPoly_pow_coeff k (n - i) (by omega)]
      have hsub : ((n - 1 - i : ℕ) : ℚ) + 1 = ((n - i : ℕ) : ℚ) := by exact_mod_cast heq
      linear_combination pTerm i * coeffP k (n - i) * hsub
    rw [sum_congr rfl hpt]
    have hsplit : range n = insert 0 (Icc 1 (n - 1)) := by
      ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, sum_insert (by simp)]
    have h0 : pTerm 0 * ((n - 0 : ℕ) : ℚ) * coeffP k (n - 0) = (n : ℚ) * coeffP k n := by
      simp [pTerm]
    rw [h0]
    congr 1
    have hsub : Icc 1 (n - 1) ⊆ Icc 1 n := Icc_subset_Icc le_rfl (by omega)
    rw [← sum_subset hsub]
    intro i hi hni
    have hin : i = n := by simp only [mem_Icc] at hi hni; omega
    subst hin; simp
  have hR : (∑ x ∈ antidiagonal (n - 1),
      ((k : Polynomial ℚ) * Polynomial.derivative QPoly).coeff x.1 * (QPoly ^ k).coeff x.2) =
      ∑ i ∈ Icc 1 n, (k : ℚ) * (i : ℚ) * pTerm i * coeffP k (n - i) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((k : Polynomial ℚ) * Polynomial.derivative QPoly).coeff a * (QPoly ^ k).coeff b)]
    rw [Nat.succ_eq_add_one, show n - 1 + 1 = n by omega]
    refine sum_nbij' (fun a => a + 1) (fun i => i - 1) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [mem_range] at ha; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi; simp only [mem_Icc] at hi; exact mem_range.mpr (by omega)
    · intro a _; omega
    · intro i hi; simp only [mem_Icc] at hi; omega
    · intro a ha
      have hal : a < n := mem_range.mp ha
      rw [show (k : Polynomial ℚ) = Polynomial.C (k : ℚ) by simp,
        Polynomial.coeff_C_mul, Polynomial.coeff_derivative, QPoly_coeff (a + 1) (by omega),
        QPoly_pow_coeff k (n - 1 - a) (by omega), show n - 1 - a = n - (a + 1) by omega]
      push_cast; ring
  rw [hL, hR] at hcoeff
  have hdiff : (n : ℚ) * coeffP k n =
      ∑ i ∈ Icc 1 n, (((k + 1) * i - n : ℕ) : ℚ) * pTerm i * coeffP k (n - i) := by
    have hsub : (n : ℚ) * coeffP k n =
        (∑ i ∈ Icc 1 n, (k : ℚ) * (i : ℚ) * pTerm i * coeffP k (n - i)) -
        (∑ i ∈ Icc 1 n, pTerm i * ((n - i : ℕ) : ℚ) * coeffP k (n - i)) := by linarith
    rw [hsub, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi1 := (mem_Icc.mp hi).1
    have hi2 := (mem_Icc.mp hi).2
    have hge : n ≤ (k + 1) * i := by nlinarith
    rw [Nat.cast_sub hge, Nat.cast_sub hi2]
    push_cast; ring
  have hmul := congrArg (fun x : ℚ => (n.factorial : ℚ) * x) hdiff
  rw [mul_left_comm, ← HVal, mul_sum] at hmul
  rw [hmul]
  have hsplit : range (n + 1) = insert 0 (Icc 1 n) := by
    ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, sum_insert (by simp)]
  have hzero : ((((k + 1) * 0 - n : ℕ) * (n.factorial / ((0 : ℕ).factorial * (n - 0).factorial)) *
      (2 * 0).factorial : ℕ) : ℚ) * HVal k (n - 0) = 0 := by simp
  rw [hzero, zero_add]
  refine sum_congr rfl fun i hi => ?_
  have hi2 := (mem_Icc.mp hi).2
  rw [← Nat.choose_eq_factorial_div_factorial hi2]
  have hchoose : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi2
  have hfi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hfni : ((n - i).factorial : ℚ) ≠ 0 := by positivity
  unfold pTerm HVal
  push_cast
  rw [← hchoose]
  field_simp

lemma eq_HVal_of_ok {k : ℕ} (hk : 12 ≤ k) {g : ℕ → ℕ}
    (hok : g 0 = 1 ∧ ∀ j ∈ List.range 12,
      let n := j + 1
      n * g n = ((List.range (n + 1)).map fun i =>
        ((k + 1) * i - n) * (n.factorial / (i.factorial * (n - i).factorial)) *
          (2 * i).factorial * g (n - i)).sum) :
    ∀ n ≤ 12, (g n : ℚ) = HVal k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => rw [hok.1, HVal_zero]; norm_num
    | succ m =>
      have hm12 : m < 12 := by omega
      have hrec := hok.2 m (List.mem_range.mpr hm12)
      dsimp only at hrec
      have hrecQ : ((m + 1 : ℕ) : ℚ) * (g (m + 1) : ℚ) =
          ∑ i ∈ range (m + 1 + 1),
            ((((k + 1) * i - (m + 1) : ℕ) *
              ((m + 1).factorial / (i.factorial * (m + 1 - i).factorial)) *
              (2 * i).factorial : ℕ) : ℚ) * (g (m + 1 - i) : ℚ) := by
        have hcast := congrArg (fun x : ℕ => (x : ℚ)) hrec
        rw [Nat.cast_mul] at hcast
        rw [hcast, list_sum_range, Nat.cast_sum]
        refine sum_congr rfl fun i _ => by push_cast; rfl
      have hH := HVal_recurrence hk (by omega : 1 ≤ m + 1) hn
      have hsum : (∑ i ∈ range (m + 1 + 1),
          ((((k + 1) * i - (m + 1) : ℕ) *
            ((m + 1).factorial / (i.factorial * (m + 1 - i).factorial)) *
            (2 * i).factorial : ℕ) : ℚ) * (g (m + 1 - i) : ℚ)) =
          (∑ i ∈ range (m + 1 + 1),
          ((((k + 1) * i - (m + 1) : ℕ) *
            ((m + 1).factorial / (i.factorial * (m + 1 - i).factorial)) *
            (2 * i).factorial : ℕ) : ℚ) * HVal k (m + 1 - i)) := by
        refine sum_congr rfl fun i _ => ?_
        cases i with
        | zero => simp
        | succ j => rw [ih (m + 1 - (j + 1)) (by omega) (by omega)]
      have hmul_eq : ((m + 1 : ℕ) : ℚ) * (g (m + 1) : ℚ) = ((m + 1 : ℕ) : ℚ) * HVal k (m + 1) := by
        rw [hrecQ, hsum, ← hH]
      exact mul_left_cancel₀ (by positivity : ((m + 1 : ℕ) : ℚ) ≠ 0) hmul_eq

/- Part 2: Elementary discrete simplex monomial limits -/

lemma sum_range_choose_eq (b N : ℕ) :
    ∑ j ∈ range (N + 1), j.choose b = (N + 1).choose (b + 1) := by
  induction N with
  | zero =>
    cases b with
    | zero => simp
    | succ b => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b + 2)]
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ (N + 1), add_comm]

lemma sum_choose_conv (a b N : ℕ) :
    ∑ j ∈ range (N + 1), (N - j).choose a * j.choose b = (N + 1).choose (a + b + 1) := by
  induction N generalizing a b with
  | zero =>
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b + 2)]
    | succ a =>
      simp [Nat.choose_eq_zero_of_lt (by omega : 1 < a + 1 + b + 1)]
  | succ N ih =>
    cases a with
    | zero =>
      simp only [Nat.choose_zero_right, one_mul, zero_add]
      exact sum_range_choose_eq b (N + 1)
    | succ a =>
      rw [sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, zero_mul, add_zero]
      have hstep : ∀ j ∈ range (N + 1),
          (N + 1 - j).choose (a + 1) * j.choose b =
            (N - j).choose (a + 1) * j.choose b + (N - j).choose a * j.choose b := by
        intro j hj
        have hjl : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [show N + 1 - j = (N - j) + 1 by omega, Nat.choose_succ_succ, add_mul, add_comm]
      rw [sum_congr rfl hstep, sum_add_distrib, ih (a + 1) b, ih a b]
      rw [show a + 1 + b + 1 = (a + b + 1) + 1 by omega]
      rw [Nat.choose_succ_succ (N + 1), add_comm]

lemma abs_pow_sub_descFactorial_le (a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M m : ℕ}, 1 ≤ M → m ≤ M →
      |(m : ℝ) ^ a - (m.descFactorial a : ℝ)| ≤ C * (M : ℝ) ^ a / (M : ℝ) := by
  induction a with
  | zero =>
    exact ⟨0, le_rfl, fun _ _ => by simp⟩
  | succ a ih =>
    obtain ⟨C, hC, hbound⟩ := ih
    refine ⟨C + (a : ℝ), by positivity, fun {M m} hM hmM => ?_⟩
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hmle : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
    by_cases hma : a ≤ m
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hma, pow_succ]
      have heq : (m : ℝ) ^ a * (m : ℝ) - ((m : ℝ) - (a : ℝ)) * (m.descFactorial a : ℝ) =
          (m : ℝ) * ((m : ℝ) ^ a - (m.descFactorial a : ℝ)) + (a : ℝ) * (m.descFactorial a : ℝ) := by
        ring
      rw [heq]
      have h1 : |(m : ℝ) * ((m : ℝ) ^ a - (m.descFactorial a : ℝ))| ≤ C * (M : ℝ) ^ (a + 1) / (M : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        calc
          (m : ℝ) * |(m : ℝ) ^ a - (m.descFactorial a : ℝ)|
              ≤ (M : ℝ) * (C * (M : ℝ) ^ a / (M : ℝ)) :=
                mul_le_mul hmle (hbound hM hmM) (abs_nonneg _) hMpos.le
          _ = C * (M : ℝ) ^ (a + 1) / (M : ℝ) := by
                rw [pow_succ]; field_simp
      have h2 : |(a : ℝ) * (m.descFactorial a : ℝ)| ≤ (a : ℝ) * (M : ℝ) ^ (a + 1) / (M : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        have hdf : (m.descFactorial a : ℝ) ≤ (m : ℝ) ^ a := by exact_mod_cast Nat.descFactorial_le_pow m a
        calc
          (a : ℝ) * (m.descFactorial a : ℝ) ≤ (a : ℝ) * (M : ℝ) ^ a :=
            mul_le_mul_of_nonneg_left (hdf.trans (pow_le_pow_left₀ (Nat.cast_nonneg m) hmle a)) (by positivity)
          _ = (a : ℝ) * (M : ℝ) ^ (a + 1) / (M : ℝ) := by rw [pow_succ]; field_simp
      calc
        _ ≤ |(m : ℝ) * ((m : ℝ) ^ a - (m.descFactorial a : ℝ))| +
              |(a : ℝ) * (m.descFactorial a : ℝ)| := abs_add_le _ _
        _ ≤ C * (M : ℝ) ^ (a + 1) / (M : ℝ) + (a : ℝ) * (M : ℝ) ^ (a + 1) / (M : ℝ) := add_le_add h1 h2
        _ = (C + (a : ℝ)) * (M : ℝ) ^ (a + 1) / (M : ℝ) := by ring
    · have hmlt : m < a := lt_of_not_ge hma
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m < a + 1), Nat.cast_zero, sub_zero,
        abs_of_nonneg (by positivity)]
      have hma' : (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmlt.le
      calc
        (m : ℝ) ^ (a + 1) = (m : ℝ) * (m : ℝ) ^ a := by rw [pow_succ']
        _ ≤ (a : ℝ) * (M : ℝ) ^ a :=
            mul_le_mul hma' (pow_le_pow_left₀ (Nat.cast_nonneg m) hmle a) (by positivity) (by positivity)
        _ ≤ (C + (a : ℝ)) * (M : ℝ) ^ a := by gcongr; linarith
        _ = (C + (a : ℝ)) * (M : ℝ) ^ (a + 1) / (M : ℝ) := by rw [pow_succ]; field_simp

lemma tendsto_choose_div_pow (d : ℕ) :
    Tendsto (fun N : ℕ => (((N + 1).choose d : ℕ) : ℝ) / (N : ℝ) ^ d)
      atTop (𝓝 (1 / (d.factorial : ℝ))) := by
  have hprod : Tendsto (fun N : ℕ => ∏ i ∈ range d, (((N + 1 - i : ℕ) : ℝ) / (N : ℝ)))
      atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∏ _i ∈ range d, (1 : ℝ) := by simp
    rw [h1]
    refine tendsto_finsetProd _ fun i _ => ?_
    have hi : Tendsto (fun N : ℕ => ((1 : ℝ) - (i : ℝ)) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ha := (tendsto_const_nhds (x := (1 : ℝ))).add hi
    rw [add_zero] at ha
    refine ha.congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega : i ≤ N + 1)]
    push_cast; field_simp; ring
  have hdesc : Tendsto (fun N : ℕ => (((N + 1).descFactorial d : ℕ) : ℝ) / (N : ℝ) ^ d)
      atTop (𝓝 1) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop d] with N _
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, prod_div_distrib, prod_const, card_range]
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  refine (hdesc.div_const (d.factorial : ℝ)).congr' ?_
  filter_upwards with N
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

lemma tendsto_beta_sum_1d (a b : ℕ) :
    Tendsto (fun N : ℕ =>
        (∑ j ∈ range (N + 1), ((N - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ b) / (N : ℝ) ^ (a + b + 1))
      atTop (𝓝 ((a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ))) := by
  obtain ⟨Ca, hCa, hba⟩ := abs_pow_sub_descFactorial_le a
  obtain ⟨Cb, hCb, hbb⟩ := abs_pow_sub_descFactorial_le b
  have hmain : Tendsto (fun N : ℕ =>
      (a.factorial : ℝ) * (b.factorial : ℝ) *
        ((((N + 1).choose (a + b + 1) : ℕ) : ℝ) / (N : ℝ) ^ (a + b + 1)))
      atTop (𝓝 ((a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ))) := by
    have h := (tendsto_choose_div_pow (a + b + 1)).const_mul ((a.factorial : ℝ) * (b.factorial : ℝ))
    simpa [div_eq_mul_inv] using h
  have herr : Tendsto (fun N : ℕ =>
      (∑ j ∈ range (N + 1), ((N - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ b) / (N : ℝ) ^ (a + b + 1) -
      (a.factorial : ℝ) * (b.factorial : ℝ) *
        ((((N + 1).choose (a + b + 1) : ℕ) : ℝ) / (N : ℝ) ^ (a + b + 1)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun N : ℕ => (Ca + Cb) * ((N + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2)
        atTop (𝓝 0) by
      have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
        have hi : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have ha := (tendsto_const_nhds (x := (1 : ℝ))).add hi
        rw [add_zero] at ha
        refine ha.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with N hN
        have hN0 : (N : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      have h2 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h3 := (h1.mul h2).const_mul (Ca + Cb)
      rw [mul_zero, mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      field_simp)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hconv : (a.factorial : ℝ) * (b.factorial : ℝ) * (((N + 1).choose (a + b + 1) : ℕ) : ℝ) =
        ∑ j ∈ range (N + 1), (((N - j).descFactorial a : ℕ) : ℝ) * ((j.descFactorial b : ℕ) : ℝ) := by
      rw [← sum_choose_conv a b N, Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; ring
    rw [Real.norm_eq_abs, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (pow_pos hNpos _),
      hconv, ← sum_sub_distrib]
    have hsum_le : |∑ j ∈ range (N + 1),
        (((N - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ b -
          (((N - j).descFactorial a : ℕ) : ℝ) * ((j.descFactorial b : ℕ) : ℝ))| ≤
        ((N + 1 : ℕ) : ℝ) * ((Ca + Cb) * (N : ℝ) ^ (a + b) / (N : ℝ)) := by
      calc
        _ ≤ ∑ j ∈ range (N + 1),
            |((N - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ b -
              (((N - j).descFactorial a : ℕ) : ℝ) * ((j.descFactorial b : ℕ) : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ range (N + 1), ((Ca + Cb) * (N : ℝ) ^ (a + b) / (N : ℝ)) := by
            refine sum_le_sum fun j hj => ?_
            have hjl : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
            have heq : ((N - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ b -
                (((N - j).descFactorial a : ℕ) : ℝ) * ((j.descFactorial b : ℕ) : ℝ) =
                (((N - j : ℕ) : ℝ) ^ a - (((N - j).descFactorial a : ℕ) : ℝ)) * (j : ℝ) ^ b +
                (((N - j).descFactorial a : ℕ) : ℝ) * ((j : ℝ) ^ b - ((j.descFactorial b : ℕ) : ℝ)) := by
              ring
            rw [heq]
            have h1 : |(((N - j : ℕ) : ℝ) ^ a - (((N - j).descFactorial a : ℕ) : ℝ)) * (j : ℝ) ^ b| ≤
                Ca * (N : ℝ) ^ (a + b) / (N : ℝ) := by
              rw [abs_mul]
              rw [abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) ^ b by positivity)]
              calc
                _ ≤ (Ca * (N : ℝ) ^ a / (N : ℝ)) * (N : ℝ) ^ b :=
                  mul_le_mul (hba hN (Nat.sub_le N j))
                    (pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast hjl) b) (by positivity) (by positivity)
                _ = Ca * (N : ℝ) ^ (a + b) / (N : ℝ) := by rw [pow_add]; ring
            have h2 : |(((N - j).descFactorial a : ℕ) : ℝ) * ((j : ℝ) ^ b - ((j.descFactorial b : ℕ) : ℝ))| ≤
                Cb * (N : ℝ) ^ (a + b) / (N : ℝ) := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have hdf : (((N - j).descFactorial a : ℕ) : ℝ) ≤ (N : ℝ) ^ a := by
                exact_mod_cast (Nat.descFactorial_le_pow (N - j) a).trans
                  (Nat.pow_le_pow_left (Nat.sub_le N j) a)
              calc
                _ ≤ (N : ℝ) ^ a * (Cb * (N : ℝ) ^ b / (N : ℝ)) :=
                  mul_le_mul hdf (hbb hN hjl) (abs_nonneg _) (by positivity)
                _ = Cb * (N : ℝ) ^ (a + b) / (N : ℝ) := by rw [pow_add]; ring
            calc
              _ ≤ |(((N - j : ℕ) : ℝ) ^ a - (((N - j).descFactorial a : ℕ) : ℝ)) * (j : ℝ) ^ b| +
                    |(((N - j).descFactorial a : ℕ) : ℝ) * ((j : ℝ) ^ b - ((j.descFactorial b : ℕ) : ℝ))| :=
                  abs_add_le _ _
              _ ≤ Ca * (N : ℝ) ^ (a + b) / (N : ℝ) + Cb * (N : ℝ) ^ (a + b) / (N : ℝ) := add_le_add h1 h2
              _ = _ := by ring
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    calc
      _ ≤ (((N + 1 : ℕ) : ℝ) * ((Ca + Cb) * (N : ℝ) ^ (a + b) / (N : ℝ))) / (N : ℝ) ^ (a + b + 1) :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (Ca + Cb) * ((N + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2 := by
        rw [pow_succ]; field_simp
  have hsum := herr.add hmain
  simpa only [zero_add, sub_add_cancel] using hsum

lemma tendsto_beta_weighted_1d {f : ℕ → ℝ} {c : ℝ} {d b : ℕ}
    (hf : Tendsto (fun M : ℕ => f M / (M : ℝ) ^ d) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ =>
        (∑ j ∈ range (N + 1), f (N - j) * (j : ℝ) ^ b) / (N : ℝ) ^ (d + b + 1))
      atTop (𝓝 (c * ((d.factorial : ℝ) * (b.factorial : ℝ) / ((d + b + 1).factorial : ℝ)))) := by
  have hmain := (tendsto_beta_sum_1d d b).const_mul c
  have hzero : Tendsto (fun N : ℕ =>
      (∑ j ∈ range (N + 1), (f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d) * (j : ℝ) ^ b) /
        (N : ℝ) ^ (d + b + 1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hf (ε / 4) (by linarith)
    let B : ℝ := ∑ m ∈ range (M₀ + 1), |f m - c * (m : ℝ) ^ d|
    have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
    have htail : Tendsto (fun N : ℕ => B * (N : ℝ) ^ b / (N : ℝ) ^ (d + b + 1)) atTop (𝓝 0) := by
      have hi : Tendsto (fun N : ℕ => B / (N : ℝ) ^ (d + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by omega : d + 1 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      refine hi.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      rw [show d + b + 1 = (d + 1) + b by omega, pow_add]
      field_simp
      ring
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (by linarith)
    refine ⟨max (max M₀ N₁) 1, fun N hN => ?_⟩
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hNpos _)]
    have hsum_le : |∑ j ∈ range (N + 1), (f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d) * (j : ℝ) ^ b| ≤
        B * (N : ℝ) ^ b + (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b) := by
      calc
        _ ≤ ∑ j ∈ range (N + 1), |(f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d) * (j : ℝ) ^ b| :=
            abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ range (N + 1), |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d| * (j : ℝ) ^ b := by
            refine sum_congr rfl fun j _ => ?_
            rw [abs_mul]
            rw [abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) ^ b by positivity)]
        _ = (∑ j ∈ (range (N + 1)).filter (fun j => N - j ≤ M₀),
              |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d| * (j : ℝ) ^ b) +
            (∑ j ∈ (range (N + 1)).filter (fun j => ¬ N - j ≤ M₀),
              |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d| * (j : ℝ) ^ b) :=
            (sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ B * (N : ℝ) ^ b + (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b) := by
            apply add_le_add
            · calc
                _ ≤ ∑ j ∈ (range (N + 1)).filter (fun j => N - j ≤ M₀),
                      |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d| * (N : ℝ) ^ b := by
                    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                    have hjl : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1)
                    exact pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast hjl) b
                _ = (∑ j ∈ (range (N + 1)).filter (fun j => N - j ≤ M₀),
                      |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d|) * (N : ℝ) ^ b := (sum_mul ..).symm
                _ ≤ B * (N : ℝ) ^ b := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    have hinj : Set.InjOn (fun j => N - j)
                        (((range (N + 1)).filter (fun j => N - j ≤ M₀)) : Set ℕ) := by
                      intro j₁ hj₁ j₂ hj₂ he
                      dsimp only at he
                      have h1 : j₁ ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj₁).1)
                      have h2 : j₂ ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj₂).1)
                      omega
                    rw [← sum_image hinj (f := fun m => |f m - c * (m : ℝ) ^ d|)]
                    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
                    intro m hm
                    obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
                    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
            · calc
                _ ≤ ∑ _j ∈ (range (N + 1)).filter (fun j => ¬ N - j ≤ M₀),
                      (ε / 4) * (N : ℝ) ^ (d + b) := by
                    refine sum_le_sum fun j hj => ?_
                    have hjl : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1)
                    have hmgt : M₀ < N - j := lt_of_not_ge (mem_filter.mp hj).2
                    have hmpos : (0 : ℝ) < ((N - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - j)
                    have hdist : |f (N - j) / ((N - j : ℕ) : ℝ) ^ d - c| < ε / 4 := by
                      simpa [Real.dist_eq] using hM₀ (N - j) hmgt.le
                    have hdiff : |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d| ≤
                        (ε / 4) * ((N - j : ℕ) : ℝ) ^ d := by
                      have heq := (abs_div (f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d)
                        (((N - j : ℕ) : ℝ) ^ d)).symm
                      rw [abs_of_pos (pow_pos hmpos d), sub_div,
                        mul_div_cancel_right₀ _ (pow_pos hmpos d).ne'] at heq
                      rw [← div_le_iff₀ (pow_pos hmpos d), heq]
                      exact hdist.le
                    calc
                      |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d| * (j : ℝ) ^ b
                          ≤ ((ε / 4) * ((N - j : ℕ) : ℝ) ^ d) * (j : ℝ) ^ b :=
                            mul_le_mul_of_nonneg_right hdiff (by positivity)
                      _ ≤ ((ε / 4) * (N : ℝ) ^ d) * (N : ℝ) ^ b := by
                            gcongr
                            exact_mod_cast Nat.sub_le N j
                      _ = (ε / 4) * (N : ℝ) ^ (d + b) := by rw [pow_add]; ring
                _ ≤ ∑ _j ∈ range (N + 1), (ε / 4) * (N : ℝ) ^ (d + b) :=
                    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
                _ = (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b) := by
                    rw [sum_const, card_range, nsmul_eq_mul]; ring
    have hpart1 : B * (N : ℝ) ^ b / (N : ℝ) ^ (d + b + 1) < ε / 2 := by
      have h := hN₁ N hN1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have hpart2 : (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b) / (N : ℝ) ^ (d + b + 1) ≤ ε / 2 := by
      have hN1le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have h1 : 1 ≤ N := le_trans (le_max_right _ _) hN
        exact_mod_cast (by omega : N + 1 ≤ 2 * N)
      have heq : (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b) / (N : ℝ) ^ (d + b + 1) =
          (ε / 4) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        rw [pow_succ]; field_simp
      rw [heq]
      have : ((N + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 2 := (div_le_iff₀ hNpos).mpr hN1le
      nlinarith
    calc
      _ ≤ (B * (N : ℝ) ^ b + (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b)) / (N : ℝ) ^ (d + b + 1) :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = B * (N : ℝ) ^ b / (N : ℝ) ^ (d + b + 1) +
          (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b) / (N : ℝ) ^ (d + b + 1) := add_div _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hpart1 hpart2
      _ = ε := by ring
  have hcomb := hzero.add hmain
  rw [zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N _
  rw [← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => by ring

def simplex (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => range (N + 1))).filter (fun x => ∑ i : Fin k, x i ≤ N)

lemma tendsto_simplex_monomial (k a : ℕ) (e : Fin k → ℕ) :
    Tendsto (fun N : ℕ =>
      (∑ x ∈ simplex k N, ((N - ∑ i, x i : ℕ) : ℝ) ^ a * ∏ i : Fin k, (x i : ℝ) ^ (e i)) /
        (N : ℝ) ^ (k + a + ∑ i, e i))
      atTop (𝓝 ((a.factorial : ℝ) * (∏ i : Fin k, ((e i).factorial : ℝ)) /
        (((k + a + ∑ i, e i).factorial : ℕ) : ℝ))) := by
  induction k generalizing a with
  | zero =>
    simp only [simplex, Finset.univ_eq_empty, sum_empty, prod_empty, Nat.sub_zero,
      mul_one, zero_add, add_zero]
    have hcard : ∀ N, (Fintype.piFinset (fun _ : Fin 0 => range (N + 1))).filter
        (fun _ => 0 ≤ N) = {Fin.elim0} := by
      intro N; ext x
      simp only [mem_filter, Fintype.mem_piFinset, mem_singleton, Nat.zero_le, and_true]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => Fin.elim0 i⟩
    simp_rw [hcard, sum_singleton]
    have hfac : (a.factorial : ℝ) / (a.factorial : ℝ) = 1 :=
      div_self (by positivity)
    rw [hfac]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (div_self (pow_pos (by exact_mod_cast hN : (0 : ℝ) < N) a).ne').symm
  | succ k ih =>
    let e' : Fin k → ℕ := fun i => e i.castSucc
    let b : ℕ := e (Fin.last k)
    let d : ℕ := k + a + ∑ i : Fin k, e' i
    let f : ℕ → ℝ := fun M =>
      ∑ x ∈ simplex k M, ((M - ∑ i, x i : ℕ) : ℝ) ^ a * ∏ i : Fin k, (x i : ℝ) ^ (e' i)
    have hih := ih a e'
    have hstep := tendsto_beta_weighted_1d (b := b) hih
    have hsum_eq : ∀ N : ℕ,
        (∑ x ∈ simplex (k + 1) N, ((N - ∑ i, x i : ℕ) : ℝ) ^ a * ∏ i : Fin (k + 1), (x i : ℝ) ^ (e i)) =
          ∑ j ∈ range (N + 1), f (N - j) * (j : ℝ) ^ b := by
      intro N
      dsimp only [f]
      simp_rw [sum_mul]
      rw [← sum_sigma (range (N + 1)) (fun j => simplex k (N - j))
        (fun p => (((N - p.1 - ∑ i, p.2 i : ℕ) : ℝ) ^ a * ∏ i : Fin k, (p.2 i : ℝ) ^ (e' i)) * (p.1 : ℝ) ^ b)]
      symm
      refine sum_nbij'
        (fun p => Fin.snoc p.2 p.1)
        (fun x => ⟨x (Fin.last k), fun i => x i.castSucc⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hj, hx⟩ := mem_sigma.mp hp
        have hjl : p.1 ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
        obtain ⟨hxr, hxs⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun r => ?_) i
          · simp [Fin.snoc_last]; omega
          · simp only [Fin.snoc_castSucc, mem_range]
            have := mem_range.mp (Fintype.mem_piFinset.mp hxr r)
            omega
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          omega
      · intro x hx
        obtain ⟨hxr, hxs⟩ := mem_filter.mp hx
        rw [Fin.sum_univ_castSucc] at hxs
        refine mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), mem_filter.mpr ⟨?_, by dsimp only; omega⟩⟩
        refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_
        have hle : x i.castSucc ≤ ∑ r : Fin k, x r.castSucc :=
          Finset.single_le_sum (f := fun r : Fin k => x r.castSucc) (fun _ _ => Nat.zero_le _) (mem_univ i)
        dsimp only; omega
      · intro p _
        apply Sigma.ext
        · simp [Fin.snoc_last]
        · refine heq_of_eq (funext fun i => ?_)
          simp [Fin.snoc_castSucc]
      · intro x _
        funext i
        refine Fin.lastCases ?_ (fun r => ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      · intro p _
        rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.sub_add_eq, e', b]
        rw [Nat.sub_right_comm]
        ring
    have hdeg : d + b + 1 = k + 1 + a + ∑ i : Fin (k + 1), e i := by
      rw [Fin.sum_univ_castSucc]
      dsimp only [d, e', b]; omega
    have hlim : ((a.factorial : ℝ) * (∏ i : Fin k, ((e' i).factorial : ℝ)) / (d.factorial : ℝ)) *
        ((d.factorial : ℝ) * (b.factorial : ℝ) / ((d + b + 1).factorial : ℝ)) =
        (a.factorial : ℝ) * (∏ i : Fin (k + 1), ((e i).factorial : ℝ)) /
          (((k + 1 + a + ∑ i : Fin (k + 1), e i).factorial : ℕ) : ℝ) := by
      rw [Fin.prod_univ_castSucc, ← hdeg]
      have hdpos : (d.factorial : ℝ) ≠ 0 := by positivity
      dsimp only [e', b]
      field_simp
    rw [← hlim]
    refine hstep.congr' ?_
    filter_upwards with N
    rw [hsum_eq N, hdeg]

lemma sum_pow_eq_multinomial (k c : ℕ) (x : Fin k → ℝ) :
    (∑ i : Fin k, x i) ^ c =
      ∑ α ∈ (Fintype.piFinset (fun _ : Fin k => range (c + 1))).filter
        (fun α => ∑ i : Fin k, α i = c),
        ((c.factorial : ℝ) / ∏ i : Fin k, ((α i).factorial : ℝ)) * ∏ i : Fin k, (x i) ^ (α i) := by
  induction k generalizing c with
  | zero =>
    cases c with
    | zero => simp
    | succ c =>
      rw [Finset.univ_eq_empty, sum_empty, zero_pow (Nat.succ_ne_zero c)]
      symm
      apply Finset.sum_eq_zero
      intro α hα
      have := (mem_filter.mp hα).2
      simp at this
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, add_pow]
    have hsplit : (∑ m ∈ range (c + 1),
        (∑ i : Fin k, x i.castSucc) ^ m * (x (Fin.last k)) ^ (c - m) * (c.choose m : ℝ)) =
        ∑ m ∈ range (c + 1),
          ∑ α ∈ (Fintype.piFinset (fun _ : Fin k => range (m + 1))).filter
            (fun α => ∑ i : Fin k, α i = m),
            ((c.factorial : ℝ) / ((∏ i : Fin k, ((α i).factorial : ℝ)) * ((c - m).factorial : ℝ))) *
              ((∏ i : Fin k, (x i.castSucc) ^ (α i)) * (x (Fin.last k)) ^ (c - m)) := by
      refine sum_congr rfl fun m hm => ?_
      have hmc : m ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hm)
      rw [ih m (fun i => x i.castSucc), sum_mul, sum_mul]
      refine sum_congr rfl fun α _ => ?_
      have hch : (c.choose m : ℝ) * (m.factorial : ℝ) * ((c - m).factorial : ℝ) = (c.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmc
      have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
      have hfcm : ((c - m).factorial : ℝ) ≠ 0 := by positivity
      have hfp : (∏ i : Fin k, ((α i).factorial : ℝ)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun i _ => by positivity
      rw [← hch]
      field_simp
    rw [hsplit, ← sum_sigma (range (c + 1)) (fun m =>
      (Fintype.piFinset (fun _ : Fin k => range (m + 1))).filter (fun α => ∑ i : Fin k, α i = m))
      (fun p => ((c.factorial : ℝ) / ((∏ i : Fin k, ((p.2 i).factorial : ℝ)) * ((c - p.1).factorial : ℝ))) *
        ((∏ i : Fin k, (x i.castSucc) ^ (p.2 i)) * (x (Fin.last k)) ^ (c - p.1)))]
    refine sum_nbij'
      (fun p => Fin.snoc p.2 (c - p.1))
      (fun β => ⟨∑ i : Fin k, β i.castSucc, fun i => β i.castSucc⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hm, hα⟩ := mem_sigma.mp hp
      have hmc : p.1 ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hm)
      obtain ⟨hαr, hαs⟩ := mem_filter.mp hα
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, mem_range]
          have := mem_range.mp (Fintype.mem_piFinset.mp hαr j)
          omega
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        omega
    · intro β hβ
      obtain ⟨hβr, hβs⟩ := mem_filter.mp hβ
      rw [Fin.sum_univ_castSucc] at hβs
      refine mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), mem_filter.mpr ⟨?_, rfl⟩⟩
      refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_
      have hle : β i.castSucc ≤ ∑ j : Fin k, β j.castSucc :=
        Finset.single_le_sum (f := fun j : Fin k => β j.castSucc) (fun _ _ => Nat.zero_le _) (mem_univ i)
      dsimp only; omega
    · intro p hp
      obtain ⟨hm, hα⟩ := mem_sigma.mp hp
      have hαs := (mem_filter.mp hα).2
      apply Sigma.ext
      · simp [Fin.snoc_castSucc, hαs]
      · refine heq_of_eq (funext fun i => ?_)
        simp [Fin.snoc_castSucc]
    · intro β hβ
      have hβs := (mem_filter.mp hβ).2
      rw [Fin.sum_univ_castSucc] at hβs
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; omega
      · simp [Fin.snoc_castSucc]
    · intro p _
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma tendsto_simplex_P1_P2 (k a c : ℕ) :
    Tendsto (fun N : ℕ =>
      (∑ x ∈ simplex k N,
        ((N - ∑ i, x i : ℕ) : ℝ) ^ a * (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c) /
        (N : ℝ) ^ (k + a + 2 * c))
      atTop (𝓝 ((a.factorial : ℝ) * (HVal k c : ℝ) / (((k + a + 2 * c).factorial : ℕ) : ℝ))) := by
  let A := (Fintype.piFinset (fun _ : Fin k => range (c + 1))).filter
    (fun α => ∑ i : Fin k, α i = c)
  have hexp : ∀ N : ℕ,
      (∑ x ∈ simplex k N, ((N - ∑ i, x i : ℕ) : ℝ) ^ a * (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c) /
        (N : ℝ) ^ (k + a + 2 * c) =
      ∑ α ∈ A, ((c.factorial : ℝ) / ∏ i : Fin k, ((α i).factorial : ℝ)) *
        ((∑ x ∈ simplex k N, ((N - ∑ i, x i : ℕ) : ℝ) ^ a *
          ∏ i : Fin k, (x i : ℝ) ^ (2 * α i)) / (N : ℝ) ^ (k + a + 2 * c)) := by
    intro N
    have h1 : (∑ x ∈ simplex k N, ((N - ∑ i, x i : ℕ) : ℝ) ^ a * (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c) =
        ∑ α ∈ A, ((c.factorial : ℝ) / ∏ i : Fin k, ((α i).factorial : ℝ)) *
          ∑ x ∈ simplex k N, ((N - ∑ i, x i : ℕ) : ℝ) ^ a *
            ∏ i : Fin k, (x i : ℝ) ^ (2 * α i) := by
      calc
        _ = ∑ x ∈ simplex k N, ∑ α ∈ A,
            ((c.factorial : ℝ) / ∏ i : Fin k, ((α i).factorial : ℝ)) *
              (((N - ∑ i, x i : ℕ) : ℝ) ^ a * ∏ i : Fin k, (x i : ℝ) ^ (2 * α i)) := by
            refine sum_congr rfl fun x _ => ?_
            rw [sum_pow_eq_multinomial k c (fun i => (x i : ℝ) ^ 2), mul_sum]
            refine sum_congr rfl fun α _ => ?_
            simp_rw [← pow_mul]
            ring
        _ = _ := by
            rw [sum_comm]
            exact sum_congr rfl fun α _ => (mul_sum ..).symm
    rw [h1, sum_div]
    refine sum_congr rfl fun α _ => by rw [mul_div_assoc]
  have hlim_eq : (a.factorial : ℝ) * (HVal k c : ℝ) / (((k + a + 2 * c).factorial : ℕ) : ℝ) =
      ∑ α ∈ A, ((c.factorial : ℝ) / ∏ i : Fin k, ((α i).factorial : ℝ)) *
        ((a.factorial : ℝ) * (∏ i : Fin k, (((2 * α i).factorial : ℕ) : ℝ)) /
          (((k + a + 2 * c).factorial : ℕ) : ℝ)) := by
    rw [HVal, coeffP_eq_multinomial, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum]
    rw [mul_sum, mul_sum, sum_div]
    refine sum_congr rfl fun α _ => ?_
    rw [Rat.cast_prod]
    simp only [pTerm, Rat.cast_div, Rat.cast_natCast, prod_div_distrib]
    ring
  rw [hlim_eq]
  simp_rw [hexp]
  refine tendsto_finsetSum A fun α hα => ?_
  have hsumα : ∑ i : Fin k, 2 * α i = 2 * c := by
    rw [← mul_sum, (mem_filter.mp hα).2]
  have hmon := tendsto_simplex_monomial k a (fun i => 2 * α i)
  rw [hsumα] at hmon
  exact hmon.const_mul _

lemma tendsto_simplex_P1_P2_weighted {f : ℕ → ℝ} {C : ℝ} {k d c : ℕ} (hd : 1 ≤ d)
    (hf : Tendsto (fun M : ℕ => f M / (M : ℝ) ^ d) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ =>
      (∑ x ∈ simplex k N, f (N - ∑ i, x i) * (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c) /
        (N : ℝ) ^ (k + d + 2 * c))
      atTop (𝓝 (C * ((d.factorial : ℝ) * (HVal k c : ℝ) / (((k + d + 2 * c).factorial : ℕ) : ℝ)))) := by
  have hmain := (tendsto_simplex_P1_P2 k d c).const_mul C
  have hzero : Tendsto (fun N : ℕ =>
      (∑ x ∈ simplex k N,
        (f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d) *
          (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c) / (N : ℝ) ^ (k + d + 2 * c)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ := ((k : ℝ) ^ c + 1) * (2 : ℝ) ^ k
    have hKpos : 0 < K := by dsimp [K]; positivity
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hf (ε / (2 * K)) (by positivity)
    let B : ℝ := ∑ m ∈ range (M₀ + 1), |f m - C * (m : ℝ) ^ d|
    have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
    have htail : Tendsto (fun N : ℕ =>
        B * K * (1 / (N : ℝ) ^ d)) atTop (𝓝 0) := by
      have hi : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ d) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by omega : d ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa using hi.const_mul (B * K)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (by linarith)
    refine ⟨max (max M₀ N₁) 1, fun N hN => ?_⟩
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hNge1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hNge1
    have hcard_le : ((simplex k N).card : ℝ) ≤ (2 : ℝ) ^ k * (N : ℝ) ^ k := by
      have h1 : (simplex k N).card ≤ (Fintype.piFinset (fun _ : Fin k => range (N + 1))).card :=
        card_le_card (filter_subset _ _)
      rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin] at h1
      have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * N)
      calc
        ((simplex k N).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast h1
        _ ≤ (2 * (N : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hN2 k
        _ = (2 : ℝ) ^ k * (N : ℝ) ^ k := mul_pow _ _ _
    have hP2_le : ∀ x ∈ simplex k N,
        (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c ≤ ((k : ℝ) ^ c + 1) * (N : ℝ) ^ (2 * c) := by
      intro x hx
      have hxi : ∀ i : Fin k, (x i : ℝ) ≤ (N : ℝ) := by
        intro i
        have := mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)
        exact_mod_cast Nat.lt_succ_iff.mp this
      have hsum : ∑ i : Fin k, (x i : ℝ) ^ 2 ≤ (k : ℝ) * (N : ℝ) ^ 2 := by
        calc
          _ ≤ ∑ _i : Fin k, (N : ℝ) ^ 2 := sum_le_sum fun i _ =>
                pow_le_pow_left₀ (Nat.cast_nonneg _) (hxi i) 2
          _ = (k : ℝ) * (N : ℝ) ^ 2 := by simp
      calc
        (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c ≤ ((k : ℝ) * (N : ℝ) ^ 2) ^ c :=
          pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hsum c
        _ = (k : ℝ) ^ c * (N : ℝ) ^ (2 * c) := by rw [mul_pow, ← pow_mul]
        _ ≤ ((k : ℝ) ^ c + 1) * (N : ℝ) ^ (2 * c) := by gcongr; linarith
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hNpos _)]
    have hsum_le : |∑ x ∈ simplex k N,
        (f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d) *
          (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c| ≤
        B * K * (N : ℝ) ^ (k + 2 * c) + (ε / 2) * (N : ℝ) ^ (k + d + 2 * c) := by
      calc
        _ ≤ ∑ x ∈ simplex k N,
            |f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d| *
              (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
            rw [abs_mul]
            rw [abs_of_nonneg (show 0 ≤ (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c by
              exact pow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) c)]
        _ ≤ ∑ _x ∈ simplex k N,
            ((B + (ε / (2 * K)) * (N : ℝ) ^ d) * (((k : ℝ) ^ c + 1) * (N : ℝ) ^ (2 * c))) := by
            refine sum_le_sum fun x hx => ?_
            have hcoeff : |f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d| ≤
                B + (ε / (2 * K)) * (N : ℝ) ^ d := by
              by_cases hm : N - ∑ i, x i ≤ M₀
              · have hleB : |f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d| ≤ B :=
                  Finset.single_le_sum (f := fun m => |f m - C * (m : ℝ) ^ d|)
                    (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hm))
                linarith [show (0 : ℝ) ≤ (ε / (2 * K)) * (N : ℝ) ^ d by positivity]
              · have hmgt : M₀ < N - ∑ i, x i := lt_of_not_ge hm
                have hmpos : (0 : ℝ) < ((N - ∑ i, x i : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : 0 < N - ∑ i, x i)
                have hdist : |f (N - ∑ i, x i) / ((N - ∑ i, x i : ℕ) : ℝ) ^ d - C| < ε / (2 * K) := by
                  simpa [Real.dist_eq] using hM₀ (N - ∑ i, x i) hmgt.le
                have hdiff : |f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d| ≤
                    (ε / (2 * K)) * ((N - ∑ i, x i : ℕ) : ℝ) ^ d := by
                  have heq := (abs_div (f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d)
                    (((N - ∑ i, x i : ℕ) : ℝ) ^ d)).symm
                  rw [abs_of_pos (pow_pos hmpos d), sub_div,
                    mul_div_cancel_right₀ _ (pow_pos hmpos d).ne'] at heq
                  rw [← div_le_iff₀ (pow_pos hmpos d), heq]
                  exact hdist.le
                have hleN : ((N - ∑ i, x i : ℕ) : ℝ) ^ d ≤ (N : ℝ) ^ d :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N _) d
                calc
                  _ ≤ (ε / (2 * K)) * ((N - ∑ i, x i : ℕ) : ℝ) ^ d := hdiff
                  _ ≤ (ε / (2 * K)) * (N : ℝ) ^ d := mul_le_mul_of_nonneg_left hleN (by positivity)
                  _ ≤ B + (ε / (2 * K)) * (N : ℝ) ^ d := le_add_of_nonneg_left hB
            exact mul_le_mul hcoeff (hP2_le x hx)
              (pow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) c) (by positivity)
        _ = ((simplex k N).card : ℝ) *
            ((B + (ε / (2 * K)) * (N : ℝ) ^ d) * (((k : ℝ) ^ c + 1) * (N : ℝ) ^ (2 * c))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ k * (N : ℝ) ^ k) *
            ((B + (ε / (2 * K)) * (N : ℝ) ^ d) * (((k : ℝ) ^ c + 1) * (N : ℝ) ^ (2 * c))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = B * K * (N : ℝ) ^ (k + 2 * c) + (ε / 2) * (N : ℝ) ^ (k + d + 2 * c) := by
            dsimp only [K]
            have hK0 : ((k : ℝ) ^ c + 1) * (2 : ℝ) ^ k ≠ 0 := by positivity
            rw [pow_add, pow_add, pow_add]
            field_simp
    have hpart1 : B * K * (N : ℝ) ^ (k + 2 * c) / (N : ℝ) ^ (k + d + 2 * c) < ε / 2 := by
      have h := hN₁ N hN1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      have heq : B * K * (N : ℝ) ^ (k + 2 * c) / (N : ℝ) ^ (k + d + 2 * c) =
          B * K * (1 / (N : ℝ) ^ d) := by
        rw [show k + d + 2 * c = (k + 2 * c) + d by omega, pow_add]
        field_simp
        ring
      rw [heq]; exact h
    have hpart2 : (ε / 2) * (N : ℝ) ^ (k + d + 2 * c) / (N : ℝ) ^ (k + d + 2 * c) = ε / 2 := by
      rw [mul_div_cancel_right₀ _ (pow_pos hNpos _).ne']
    calc
      _ ≤ (B * K * (N : ℝ) ^ (k + 2 * c) + (ε / 2) * (N : ℝ) ^ (k + d + 2 * c)) /
            (N : ℝ) ^ (k + d + 2 * c) := div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = B * K * (N : ℝ) ^ (k + 2 * c) / (N : ℝ) ^ (k + d + 2 * c) +
          (ε / 2) * (N : ℝ) ^ (k + d + 2 * c) / (N : ℝ) ^ (k + d + 2 * c) := add_div _ _ _
      _ < ε / 2 + ε / 2 := by linarith only [hpart1, hpart2]
      _ = ε := by ring
  have hcomb := hzero.add hmain
  rw [zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N _
  rw [← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => by ring

/- Part 3: Linking H3 certificate to discrete box moments of boxPoly -/

noncomputable def evalF (p : List (ℕ × ℕ × ℤ)) (N : ℕ) (x : Fin 105 → ℕ) : ℝ :=
  let s1 : ℕ := ∑ i : Fin 105, x i
  let s2 : ℕ := ∑ i : Fin 105, x i ^ 2
  (p.map fun ⟨a, c, coeff⟩ =>
    (coeff : ℝ) * (((N - s1 : ℕ) : ℝ) / (N : ℝ)) ^ a * ((s2 : ℝ) / ((N : ℝ) ^ 2)) ^ c).sum

noncomputable def boxPoly (p : List (ℕ × ℕ × ℤ)) (L : ℕ) (a : Fin 105 → Fin L) : ℝ :=
  if ∑ i : Fin 105, ((a i).val + 1) ≤ L then
    evalF p (L - 105) (fun i => (a i).val)
  else 0

lemma boxPoly_perm (p : List (ℕ × ℕ × ℤ)) (L : ℕ) (σ : Equiv.Perm (Fin 105))
    (a : Fin 105 → Fin L) : boxPoly p L (a ∘ σ) = boxPoly p L a := by
  unfold boxPoly evalF
  have hs0 : ∑ i : Fin 105, ((a (σ i)).val + 1) = ∑ i : Fin 105, ((a i).val + 1) :=
    Equiv.sum_comp σ (fun i => (a i).val + 1)
  have hs1 : ∑ i : Fin 105, (a (σ i)).val = ∑ i : Fin 105, (a i).val :=
    Equiv.sum_comp σ (fun i => (a i).val)
  have hs2 : ∑ i : Fin 105, (a (σ i)).val ^ 2 = ∑ i : Fin 105, (a i).val ^ 2 :=
    Equiv.sum_comp σ (fun i => (a i).val ^ 2)
  simp only [Function.comp_apply, hs0, hs1, hs2]

lemma sum_boxPoly_sq_eq_simplex (p : List (ℕ × ℕ × ℤ)) (N : ℕ) :
    (∑ a : Fin 105 → Fin (N + 105), (boxPoly p (N + 105) a) ^ 2) =
      ∑ x ∈ simplex 105 N, (evalF p N x) ^ 2 := by
  let L := N + 105
  have hL : 0 < L := by dsimp only [L]; omega
  let S : Finset (Fin 105 → Fin L) :=
    (univ : Finset (Fin 105 → Fin L)).filter (fun a => ∑ i : Fin 105, ((a i).val + 1) ≤ L)
  have hfilter : (∑ a : Fin 105 → Fin L, (boxPoly p L a) ^ 2) =
      ∑ a ∈ S, (evalF p N (fun i => (a i).val)) ^ 2 := by
    rw [← sum_subset (s₁ := S) (s₂ := univ) (filter_subset _ _)]
    · refine sum_congr rfl fun a ha => ?_
      simp only [boxPoly, if_pos (mem_filter.mp ha).2, L, Nat.add_sub_cancel]
    · intro a _ ha
      have hgt : ¬ ∑ i : Fin 105, ((a i).val + 1) ≤ L := fun h => ha (mem_filter.mpr ⟨mem_univ _, h⟩)
      simp only [boxPoly, if_neg hgt, zero_pow (by decide : 2 ≠ 0)]
  rw [hfilter]
  refine sum_nbij'
    (fun a i => (a i).val)
    (fun x i => ⟨x i % L, Nat.mod_lt _ hL⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have hsum := (mem_filter.mp ha).2
    have hsum' : ∑ i : Fin 105, (a i).val ≤ N := by
      have : ∑ i : Fin 105, ((a i).val + 1) = (∑ i : Fin 105, (a i).val) + 105 := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin]; rfl
      dsimp only [L] at hsum; omega
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_, hsum'⟩
    have hle : (a i).val ≤ ∑ j : Fin 105, (a j).val :=
      single_le_sum (f := fun j : Fin 105 => (a j).val) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  · intro x hx
    obtain ⟨_, hxs⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hxi : ∀ i : Fin 105, x i < L := fun i => by
      have hle : x i ≤ ∑ j : Fin 105, x j :=
        single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
      dsimp only [L]; omega
    have heq : (∑ i : Fin 105, (x i % L + 1)) = (∑ i : Fin 105, x i) + 105 := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      exact congrArg (· + 105) (sum_congr rfl fun i _ => Nat.mod_eq_of_lt (hxi i))
    change ∑ i : Fin 105, (x i % L + 1) ≤ L
    rw [heq]; dsimp only [L]; omega
  · intro a _
    funext i
    apply Fin.ext
    exact Nat.mod_eq_of_lt (a i).isLt
  · intro x hx
    have hxs := (mem_filter.mp hx).2
    funext i
    have hxi : x i < L := by
      have hle : x i ≤ ∑ j : Fin 105, x j :=
        single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
      dsimp only [L]; omega
    exact Nat.mod_eq_of_lt hxi
  · intro _ _; rfl

lemma sum_boxPoly_J0_eq_simplex (p : List (ℕ × ℕ × ℤ)) (N : ℕ) :
    let L := N + 105
    have hL : 0 < L := by omega
    (∑ a ∈ (univ : Finset (Fin 105 → Fin L)).filter (fun a => a ⟨0, by decide⟩ = ⟨0, hL⟩),
      (∑ j : Fin L, boxPoly p L (Function.update a ⟨0, by decide⟩ j)) ^ 2) =
      ∑ y ∈ simplex 104 N,
        (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1),
          evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2 := by
  intro L hL
  rw [show (⟨0, by decide⟩ : Fin 105) = 0 from rfl]
  let A : Finset (Fin 105 → Fin L) :=
    (univ : Finset (Fin 105 → Fin L)).filter (fun a => a 0 = ⟨0, hL⟩)
  let A_good : Finset (Fin 105 → Fin L) :=
    A.filter (fun a => ∑ i : Fin 104, (a i.succ).val ≤ N)
  have hdrop : (∑ a ∈ A, (∑ j : Fin L, boxPoly p L (Function.update a 0 j)) ^ 2) =
      ∑ a ∈ A_good, (∑ j : Fin L, boxPoly p L (Function.update a 0 j)) ^ 2 := by
    rw [← sum_subset (s₁ := A_good) (s₂ := A) (filter_subset _ _)]
    intro a ha hna
    have hgt : N < ∑ i : Fin 104, (a i.succ).val := by
      by_contra hle; exact hna (mem_filter.mpr ⟨ha, not_lt.mp hle⟩)
    have hzero : ∀ j : Fin L, boxPoly p L (Function.update a 0 j) = 0 := by
      intro j
      unfold boxPoly
      rw [if_neg]
      rw [Fin.sum_univ_succ]
      have hsucc : ∑ i : Fin 104, ((Function.update a 0 j i.succ).val + 1) =
          (∑ i : Fin 104, (a i.succ).val) + 104 := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        exact congrArg (· + 104) (sum_congr rfl fun i _ => by rw [Function.update_of_ne (Fin.succ_ne_zero i)])
      rw [hsucc]
      dsimp only [L]; omega
    simp only [hzero, sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [hdrop]
  refine sum_nbij'
    (fun a i => (a i.succ).val)
    (fun y => Fin.cons (α := fun _ => Fin L) ⟨0, hL⟩ (fun i => ⟨y i % L, Nat.mod_lt _ hL⟩))
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have hsum := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_, hsum⟩
    have hle : (a i.succ).val ≤ ∑ r : Fin 104, (a r.succ).val :=
      single_le_sum (f := fun r : Fin 104 => (a r.succ).val) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  · intro y hy
    have hys := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Fin.cons_zero _ _⟩, ?_⟩
    have heq : ∑ i : Fin 104, (y i % L) = ∑ i : Fin 104, y i := by
      refine sum_congr rfl fun i _ => Nat.mod_eq_of_lt ?_
      have hle : y i ≤ ∑ r : Fin 104, y r :=
        single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (mem_univ i)
      dsimp only [L]; omega
    simpa only [Fin.cons_succ, heq] using hys
  · intro a ha
    have ha0 := (mem_filter.mp (mem_filter.mp ha).1).2
    funext i
    refine Fin.cases ?_ (fun r => ?_) i
    · rw [Fin.cons_zero]; exact ha0.symm
    · apply Fin.ext
      rw [Fin.cons_succ]
      exact Nat.mod_eq_of_lt (a r.succ).isLt
  · intro y hy
    have hys := (mem_filter.mp hy).2
    funext i
    have hle : y i ≤ ∑ r : Fin 104, y r :=
      single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [Fin.cons_succ]
    exact Nat.mod_eq_of_lt (by dsimp only [L]; omega : y i < L)
  · intro a ha
    have hys := (mem_filter.mp ha).2
    refine congrArg (· ^ 2) ?_
    let y : Fin 104 → ℕ := fun i => (a i.succ).val
    let U := N - ∑ i : Fin 104, y i
    let J_good : Finset (Fin L) := (univ : Finset (Fin L)).filter (fun j => j.val ≤ U)
    have hsum_inner : (∑ j : Fin L, boxPoly p L (Function.update a 0 j)) =
        ∑ j ∈ J_good, evalF p N (Fin.cons (α := fun _ => ℕ) j.val y) := by
      rw [← sum_subset (s₁ := J_good) (s₂ := univ) (filter_subset _ _)]
      · refine sum_congr rfl fun j hj => ?_
        have hjU : j.val ≤ U := (mem_filter.mp hj).2
        have hcond : ∑ i : Fin 105, ((Function.update a 0 j i).val + 1) ≤ L := by
          rw [Fin.sum_univ_succ]
          simp only [Function.update_self]
          have htail : ∑ i : Fin 104, ((Function.update a 0 j i.succ).val + 1) =
              (∑ i : Fin 104, y i) + 104 := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            exact congrArg (· + 104) (sum_congr rfl fun i _ => by rw [Function.update_of_ne (Fin.succ_ne_zero i)])
          rw [htail]; dsimp only [L, U, y] at *; omega
        unfold boxPoly
        rw [if_pos hcond, show L - 105 = N by dsimp only [L]; omega]
        congr 1
        funext i
        refine Fin.cases ?_ (fun r => ?_) i
        · rw [Fin.cons_zero, Function.update_self]
        · rw [Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero r)]
      · intro j _ hnj
        have hjgt : U < j.val := by by_contra hle; exact hnj (mem_filter.mpr ⟨mem_univ _, not_lt.mp hle⟩)
        unfold boxPoly
        rw [if_neg]
        rw [Fin.sum_univ_succ]
        simp only [Function.update_self]
        have htail : ∑ i : Fin 104, ((Function.update a 0 j i.succ).val + 1) =
            (∑ i : Fin 104, y i) + 104 := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          exact congrArg (· + 104) (sum_congr rfl fun i _ => by rw [Function.update_of_ne (Fin.succ_ne_zero i)])
        rw [htail]; dsimp only [L, U, y] at *; omega
    rw [hsum_inner]
    refine sum_nbij'
      (fun j => j.val)
      (fun m => ⟨m % L, Nat.mod_lt _ hL⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro j hj; exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
    · intro m hm
      have hmU : m ≤ U := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have hmL : m < L := by dsimp only [L, U] at *; omega
      exact mem_filter.mpr ⟨mem_univ _, by simpa only [Nat.mod_eq_of_lt hmL] using hmU⟩
    · intro j _; apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt
    · intro m hm
      have hmU : m ≤ U := Nat.lt_succ_iff.mp (mem_range.mp hm)
      exact Nat.mod_eq_of_lt (by dsimp only [L, U] at *; omega)
    · intro _ _; rfl

lemma list_sum_mul_list_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum ^ 2 = (l.map fun x => (l.map fun y => f x * f y).sum).sum := by
  rw [pow_two]
  induction l with
  | nil => simp
  | cons a t ih =>
    have hmul : ∀ (s : List α) (c : ℝ), c * (s.map f).sum = (s.map fun y => c * f y).sum := by
      intro s c; induction s with
      | nil => simp
      | cons b s' ihs => simp [mul_add, ihs]
    have hmulr : ∀ (s : List α) (c : ℝ), (s.map f).sum * c = (s.map fun y => f y * c).sum := by
      intro s c; induction s with
      | nil => simp
      | cons b s' ihs => simp [add_mul, ihs]
    simp only [List.map_cons, List.sum_cons, add_mul, mul_add]
    rw [ih, hmul, hmulr]
    have hadd : ∀ (s : List α),
        (s.map fun x => f x * f a + (t.map fun y => f x * f y).sum).sum =
        (s.map fun x => f x * f a).sum + (s.map fun x => (t.map fun y => f x * f y).sum).sum := by
      intro s; induction s with
      | nil => simp
      | cons b s' ihs => simp only [List.map_cons, List.sum_cons, ihs]; ring
    rw [hadd]
    ring

lemma list_sum_finset_sum {α β : Type*} (s : Finset β) (l : List α) (f : β → α → ℝ) :
    (∑ x ∈ s, (l.map (f x)).sum) = (l.map fun a => ∑ x ∈ s, f x a).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

lemma list_sum_div {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum / c = (l.map fun a => f a / c).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, add_div, ih]

lemma tendsto_list_sum {α : Type*} (l : List α) (f : α → ℕ → ℝ) (L : α → ℝ)
    (h : ∀ a ∈ l, Tendsto (f a) atTop (𝓝 (L a))) :
    Tendsto (fun N => (l.map fun a => f a N).sum) atTop (𝓝 (l.map L).sum) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (List.mem_cons_self ..)).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma tendsto_I_box (p : List (ℕ × ℕ × ℤ))
    (hp : ∀ z ∈ p, z.1 + 2 * z.2.1 ≤ 28 ∧ z.2.1 ≤ 6)
    {h : ℕ → ℕ} (hh : ∀ n ≤ 12, (h n : ℚ) = HVal 105 n) :
    let t0 : ℤ := (p.map fun ⟨a, c, x⟩ => (p.map fun ⟨u, d, y⟩ =>
      let n := 105 + a + u + 2 * c + 2 * d
      let z := (a + u).factorial * h (c + d)
      x * y * (↑(z * ((162 : ℕ).factorial / n.factorial)) : ℤ)).sum).sum
    Tendsto (fun N : ℕ =>
      (∑ x ∈ simplex 105 N, (evalF p N x) ^ 2) / (N : ℝ) ^ 105)
      atTop (𝓝 ((t0 : ℝ) / ((162 : ℕ).factorial : ℝ))) := by
  intro t0
  have hcast : (t0 : ℝ) / ((162 : ℕ).factorial : ℝ) =
      (p.map fun (z1 : ℕ × ℕ × ℤ) => (p.map fun (z2 : ℕ × ℕ × ℤ) =>
        (z1.2.2 : ℝ) * (z2.2.2 : ℝ) * (((z1.1 + z2.1).factorial : ℝ) * (HVal 105 (z1.2.1 + z2.2.1) : ℝ) /
          (((105 + z1.1 + z2.1 + 2 * z1.2.1 + 2 * z2.2.1).factorial : ℕ) : ℝ))).sum).sum := by
    have hmap : ∀ (l : List (ℕ × ℕ × ℤ)) (g : ℕ × ℕ × ℤ → ℤ),
        (((l.map g).sum : ℤ) : ℝ) = (l.map fun z => (g z : ℝ)).sum := by
      intro l g; induction l with
      | nil => simp
      | cons hd tl ih => simp [ih]
    dsimp only [t0]
    rw [hmap, list_sum_div]
    refine congrArg List.sum (List.map_congr_left fun ⟨a, c, x⟩ hx => ?_)
    rw [hmap, list_sum_div]
    refine congrArg List.sum (List.map_congr_left fun ⟨u, d, y⟩ hy => ?_)
    have hxa := hp _ hx
    have hyb := hp _ hy
    dsimp only at hxa hyb
    have hle162 : 105 + a + u + 2 * c + 2 * d ≤ 162 := by omega
    have hcd12 : c + d ≤ 12 := by omega
    have hdvd := Nat.factorial_dvd_factorial hle162
    have hdiv : (((162 : ℕ).factorial / (105 + a + u + 2 * c + 2 * d).factorial : ℕ) : ℝ) =
        ((162 : ℕ).factorial : ℝ) / (((105 + a + u + 2 * c + 2 * d).factorial : ℕ) : ℝ) := by
      rw [Nat.cast_div hdvd (by positivity)]
    have hh' : ((h (c + d) : ℕ) : ℝ) = (HVal 105 (c + d) : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (hh (c + d) hcd12)
      simpa using this
    dsimp only
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, hdiv, hh']
    have hf162 : ((162 : ℕ).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hcast]
  have hterm : Tendsto (fun N : ℕ =>
      (p.map fun (z1 : ℕ × ℕ × ℤ) => (p.map fun (z2 : ℕ × ℕ × ℤ) =>
        (z1.2.2 : ℝ) * (z2.2.2 : ℝ) *
          ((∑ z ∈ simplex 105 N,
            ((N - ∑ i, z i : ℕ) : ℝ) ^ (z1.1 + z2.1) * (∑ i : Fin 105, (z i : ℝ) ^ 2) ^ (z1.2.1 + z2.2.1)) /
            (N : ℝ) ^ (105 + (z1.1 + z2.1) + 2 * (z1.2.1 + z2.2.1)))).sum).sum)
      atTop (𝓝 (p.map fun (z1 : ℕ × ℕ × ℤ) => (p.map fun (z2 : ℕ × ℕ × ℤ) =>
        (z1.2.2 : ℝ) * (z2.2.2 : ℝ) * (((z1.1 + z2.1).factorial : ℝ) * (HVal 105 (z1.2.1 + z2.2.1) : ℝ) /
          (((105 + z1.1 + z2.1 + 2 * z1.2.1 + 2 * z2.2.1).factorial : ℕ) : ℝ))).sum).sum) := by
    refine tendsto_list_sum p _ _ fun ⟨a, c, x⟩ _ => ?_
    refine tendsto_list_sum p _ _ fun ⟨u, d, y⟩ _ => ?_
    have hlim := (tendsto_simplex_P1_P2 105 (a + u) (c + d)).const_mul ((x : ℝ) * (y : ℝ))
    have hdeg : 105 + (a + u) + 2 * (c + d) = 105 + a + u + 2 * c + 2 * d := by omega
    simpa only [hdeg] using hlim
  refine hterm.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  simp_rw [evalF, list_sum_mul_list_sum, list_sum_finset_sum, list_sum_div]
  refine congrArg List.sum (List.map_congr_left fun ⟨a, c, x⟩ _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun ⟨u, d, y⟩ _ => ?_)
  dsimp only
  have hpt : ∀ z ∈ simplex 105 N,
      (x : ℝ) * (((N - ∑ i, z i : ℕ) : ℝ) / (N : ℝ)) ^ a * ((((∑ i : Fin 105, z i ^ 2 : ℕ) : ℝ)) / (N : ℝ) ^ 2) ^ c *
        ((y : ℝ) * (((N - ∑ i, z i : ℕ) : ℝ) / (N : ℝ)) ^ u * ((((∑ i : Fin 105, z i ^ 2 : ℕ) : ℝ)) / (N : ℝ) ^ 2) ^ d) =
      ((x : ℝ) * (y : ℝ) / (N : ℝ) ^ (a + u + 2 * (c + d))) *
        (((N - ∑ i, z i : ℕ) : ℝ) ^ (a + u) * (∑ i : Fin 105, (z i : ℝ) ^ 2) ^ (c + d)) := by
    intro z _
    have hsq : ((∑ i : Fin 105, z i ^ 2 : ℕ) : ℝ) = ∑ i : Fin 105, (z i : ℝ) ^ 2 := by
      rw [Nat.cast_sum]; exact sum_congr rfl fun i _ => Nat.cast_pow (z i) 2
    rw [hsq]
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    rw [div_pow, div_pow, div_pow, div_pow, ← pow_mul (N : ℝ) 2 c, ← pow_mul (N : ℝ) 2 d,
      show a + u + 2 * (c + d) = a + u + (2 * c + 2 * d) by omega,
      pow_add (N : ℝ), pow_add (N : ℝ), pow_add (N : ℝ),
      pow_add (((N - ∑ i, z i : ℕ) : ℝ)), pow_add (∑ i : Fin 105, (z i : ℝ) ^ 2)]
    generalize ((N - ∑ i, z i : ℕ) : ℝ) ^ a = A1
    generalize ((N - ∑ i, z i : ℕ) : ℝ) ^ u = A2
    generalize (∑ i : Fin 105, (z i : ℝ) ^ 2) ^ c = B1
    generalize (∑ i : Fin 105, (z i : ℝ) ^ 2) ^ d = B2
    have hNa : (N : ℝ) ^ a ≠ 0 := pow_ne_zero a hN0
    have hNu : (N : ℝ) ^ u ≠ 0 := pow_ne_zero u hN0
    have hNc : (N : ℝ) ^ (2 * c) ≠ 0 := pow_ne_zero (2 * c) hN0
    have hNd : (N : ℝ) ^ (2 * d) ≠ 0 := pow_ne_zero (2 * d) hN0
    field_simp [hNa, hNu, hNc, hNd]
  rw [sum_congr rfl hpt, ← mul_sum]
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [show 105 + (a + u) + 2 * (c + d) = 105 + (a + u + 2 * (c + d)) by omega, pow_add (N : ℝ)]
  generalize ∑ z ∈ simplex 105 N, ((N - ∑ i, z i : ℕ) : ℝ) ^ (a + u) * (∑ i : Fin 105, (z i : ℝ) ^ 2) ^ (c + d) = Sval
  have hN105 : (N : ℝ) ^ 105 ≠ 0 := pow_ne_zero 105 hN0
  have hNdeg : (N : ℝ) ^ (a + u + 2 * (c + d)) ≠ 0 := pow_ne_zero _ hN0
  field_simp [hN105, hNdeg]

lemma tendsto_J0_box (p : List (ℕ × ℕ × ℤ))
    (hp : ∀ z ∈ p, z.1 + 2 * z.2.1 ≤ 28 ∧ z.2.1 ≤ 6)
    {g : ℕ → ℕ} (hg : ∀ n ≤ 12, (g n : ℚ) = HVal 104 n) :
    let f := Nat.factorial
    let s := fun n (u : ℕ → ℕ) => ((List.range (n + 1)).map u).sum
    let b := fun n r => f n / (f r * f (n - r))
    let t1 : ℤ := (p.map fun ⟨a, c, x⟩ => (p.map fun ⟨u, d, y⟩ =>
      let n := 105 + a + u + 2 * c + 2 * d
      let z := f a * f u * (s c fun r => s d fun l =>
        let A := 2 * (c - r)
        let B := 2 * (d - l)
        b c r * b d l * f A * f B * b (a + u + A + B + 2) (a + A + 1) * g (r + l))
      x * y * (↑(z * (f 162 / f (n + 1))) : ℤ)).sum).sum
    Tendsto (fun N : ℕ =>
      (∑ y ∈ simplex 104 N,
        (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2) /
        (N : ℝ) ^ 106)
      atTop (𝓝 ((t1 : ℝ) / ((162 : ℕ).factorial : ℝ))) := by
  intro f s b t1
  let betaSum : ℕ → ℕ → ℕ → ℝ := fun a A U =>
    ∑ j ∈ range (U + 1), ((U - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ A
  let prodBeta : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a A u B U =>
    betaSum a A U * betaSum u B U
  have hprodBeta_lim : ∀ a A u B : ℕ,
      Tendsto (fun U : ℕ => prodBeta a A u B U / (U : ℝ) ^ (a + u + A + B + 2))
        atTop (𝓝 (((a.factorial : ℝ) * (A.factorial : ℝ) / ((a + A + 1).factorial : ℝ)) *
          ((u.factorial : ℝ) * (B.factorial : ℝ) / ((u + B + 1).factorial : ℝ)))) := by
    intro a A u B
    have h1 := tendsto_beta_sum_1d a A
    have h2 := tendsto_beta_sum_1d u B
    refine (h1.mul h2).congr' ?_
    filter_upwards with U
    dsimp only [prodBeta]
    rw [div_mul_div_comm, ← pow_add, show (a + A + 1) + (u + B + 1) = a + u + A + B + 2 by omega]
  have hcast : (t1 : ℝ) / ((162 : ℕ).factorial : ℝ) =
      (p.map fun (z1 : ℕ × ℕ × ℤ) => (p.map fun (z2 : ℕ × ℕ × ℤ) =>
        (z1.2.2 : ℝ) * (z2.2.2 : ℝ) *
          ∑ r ∈ range (z1.2.1 + 1), ∑ l ∈ range (z2.2.1 + 1),
            (z1.2.1.choose r : ℝ) * (z2.2.1.choose l : ℝ) *
            ((((z1.1.factorial : ℝ) * ((2 * (z1.2.1 - r)).factorial : ℝ) /
                ((z1.1 + 2 * (z1.2.1 - r) + 1).factorial : ℝ)) *
              ((z2.1.factorial : ℝ) * ((2 * (z2.2.1 - l)).factorial : ℝ) /
                ((z2.1 + 2 * (z2.2.1 - l) + 1).factorial : ℝ))) *
              (((z1.1 + z2.1 + 2 * (z1.2.1 - r) + 2 * (z2.2.1 - l) + 2).factorial : ℝ) *
                (HVal 104 (r + l) : ℝ) /
                (((104 + (z1.1 + z2.1 + 2 * (z1.2.1 - r) + 2 * (z2.2.1 - l) + 2) + 2 * (r + l)).factorial : ℕ) : ℝ)))).sum).sum := by
    have hmap : ∀ (l : List (ℕ × ℕ × ℤ)) (fn : ℕ × ℕ × ℤ → ℤ),
        (((l.map fn).sum : ℤ) : ℝ) = (l.map fun z => (fn z : ℝ)).sum := by
      intro l fn; induction l with
      | nil => simp
      | cons hd tl ih => simp [ih]
    dsimp only [t1]
    rw [hmap, list_sum_div]
    refine congrArg List.sum (List.map_congr_left fun ⟨a, c, x⟩ hx => ?_)
    rw [hmap, list_sum_div]
    refine congrArg List.sum (List.map_congr_left fun ⟨u, d, y⟩ hy => ?_)
    have hxa := hp _ hx
    have hyb := hp _ hy
    dsimp only at hxa hyb ⊢
    have hle162 : 105 + a + u + 2 * c + 2 * d + 1 ≤ 162 := by omega
    have hdvd := Nat.factorial_dvd_factorial hle162
    have hdiv : (((162 : ℕ).factorial / (105 + a + u + 2 * c + 2 * d + 1).factorial : ℕ) : ℝ) =
        ((162 : ℕ).factorial : ℝ) / (((105 + a + u + 2 * c + 2 * d + 1).factorial : ℕ) : ℝ) := by
      rw [Nat.cast_div hdvd (by positivity)]
    have hs_eq : ∀ n (fn : ℕ → ℕ), (s n fn : ℝ) = ∑ i ∈ range (n + 1), (fn i : ℝ) := by
      intro n fn; dsimp only [s]; rw [list_sum_range, Nat.cast_sum]
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    change (x : ℝ) * (y : ℝ) *
        ((f a : ℝ) * (f u : ℝ) * (s c _ : ℝ) *
          (((162 : ℕ).factorial / (105 + a + u + 2 * c + 2 * d + 1).factorial : ℕ) : ℝ)) /
        ((162 : ℕ).factorial : ℝ) = _
    rw [hdiv, hs_eq]
    simp_rw [hs_eq]
    rw [mul_div_assoc ((x : ℝ) * (y : ℝ))]
    refine congrArg (((x : ℝ) * (y : ℝ)) * ·) ?_
    rw [mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun r hr => ?_
    have hrc : r ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun l hl => ?_
    have hld : l ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have hrl12 : r + l ≤ 12 := by omega
    have hg' : ((g (r + l) : ℕ) : ℝ) = (HVal 104 (r + l) : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (hg (r + l) hrl12)
      simpa using this
    let A := 2 * (c - r)
    let B := 2 * (d - l)
    have hb_c : b c r = c.choose r := (Nat.choose_eq_factorial_div_factorial hrc).symm
    have hb_d : b d l = d.choose l := (Nat.choose_eq_factorial_div_factorial hld).symm
    have hle_ab : a + A + 1 ≤ a + u + A + B + 2 := by omega
    have hb_ab : b (a + u + A + B + 2) (a + A + 1) = (a + u + A + B + 2).choose (a + A + 1) :=
      (Nat.choose_eq_factorial_div_factorial hle_ab).symm
    have hch_ab : ((a + u + A + B + 2).choose (a + A + 1) : ℝ) *
        ((a + A + 1).factorial : ℝ) * ((u + B + 1).factorial : ℝ) =
        ((a + u + A + B + 2).factorial : ℝ) := by
      have hsub : a + u + A + B + 2 - (a + A + 1) = u + B + 1 := by omega
      rw [← hsub]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle_ab
    have hdeg_eq : 104 + (a + u + A + B + 2) + 2 * (r + l) = 105 + a + u + 2 * c + 2 * d + 1 := by
      dsimp only [A, B]; omega
    push_cast
    rw [hb_c, hb_d, hb_ab, hg', hdeg_eq]
    have hf162 : ((162 : ℕ).factorial : ℝ) ≠ 0 := by positivity
    have hf1 : ((a + A + 1).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((u + B + 1).factorial : ℝ) ≠ 0 := by positivity
    have hfn : (((105 + a + u + 2 * c + 2 * d + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [f]
    rw [← hch_ab]
    field_simp
    rfl
  rw [hcast]
  have hterm : Tendsto (fun N : ℕ =>
      (p.map fun (z1 : ℕ × ℕ × ℤ) => (p.map fun (z2 : ℕ × ℕ × ℤ) =>
        (z1.2.2 : ℝ) * (z2.2.2 : ℝ) *
          ∑ r ∈ range (z1.2.1 + 1), ∑ l ∈ range (z2.2.1 + 1),
            (z1.2.1.choose r : ℝ) * (z2.2.1.choose l : ℝ) *
            ((∑ z ∈ simplex 104 N,
              prodBeta z1.1 (2 * (z1.2.1 - r)) z2.1 (2 * (z2.2.1 - l)) (N - ∑ i, z i) *
                (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ (r + l)) /
              (N : ℝ) ^ (104 + (z1.1 + z2.1 + 2 * (z1.2.1 - r) + 2 * (z2.2.1 - l) + 2) + 2 * (r + l)))).sum).sum)
      atTop (𝓝 (p.map fun (z1 : ℕ × ℕ × ℤ) => (p.map fun (z2 : ℕ × ℕ × ℤ) =>
        (z1.2.2 : ℝ) * (z2.2.2 : ℝ) *
          ∑ r ∈ range (z1.2.1 + 1), ∑ l ∈ range (z2.2.1 + 1),
            (z1.2.1.choose r : ℝ) * (z2.2.1.choose l : ℝ) *
            ((((z1.1.factorial : ℝ) * ((2 * (z1.2.1 - r)).factorial : ℝ) /
                ((z1.1 + 2 * (z1.2.1 - r) + 1).factorial : ℝ)) *
              ((z2.1.factorial : ℝ) * ((2 * (z2.2.1 - l)).factorial : ℝ) /
                ((z2.1 + 2 * (z2.2.1 - l) + 1).factorial : ℝ))) *
              (((z1.1 + z2.1 + 2 * (z1.2.1 - r) + 2 * (z2.2.1 - l) + 2).factorial : ℝ) *
                (HVal 104 (r + l) : ℝ) /
                (((104 + (z1.1 + z2.1 + 2 * (z1.2.1 - r) + 2 * (z2.2.1 - l) + 2) + 2 * (r + l)).factorial : ℕ) : ℝ)))).sum).sum) := by
    refine tendsto_list_sum p _ _ fun ⟨a, c, x⟩ _ => ?_
    refine tendsto_list_sum p _ _ fun ⟨u, d, y⟩ _ => ?_
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun l _ => ?_)
    refine Tendsto.const_mul _ ?_
    exact tendsto_simplex_P1_P2_weighted (by omega : 1 ≤ a + u + 2 * (c - r) + 2 * (d - l) + 2)
      (hprodBeta_lim a (2 * (c - r)) u (2 * (d - l)))
  refine hterm.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hinner : ∀ z ∈ simplex 104 N,
      (∑ j ∈ range (N - (∑ i : Fin 104, z i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j z)) =
        (p.map fun ⟨a, c, x⟩ =>
          ((x : ℝ) / (N : ℝ) ^ (a + 2 * c)) *
            ∑ r ∈ range (c + 1), (c.choose r : ℝ) *
              (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ r *
              betaSum a (2 * (c - r)) (N - ∑ i : Fin 104, z i)).sum := by
    intro z hz
    have hzs := (mem_filter.mp hz).2
    let U := N - ∑ i : Fin 104, z i
    let S2 : ℝ := ∑ i : Fin 104, (z i : ℝ) ^ 2
    simp_rw [evalF]
    rw [list_sum_finset_sum]
    refine congrArg List.sum (List.map_congr_left fun ⟨a, c, x⟩ _ => ?_)
    have hpt : ∀ j ∈ range (U + 1),
        (x : ℝ) * (((N - ∑ i : Fin 105, Fin.cons (α := fun _ => ℕ) j z i : ℕ) : ℝ) / (N : ℝ)) ^ a *
          ((((∑ i : Fin 105, (Fin.cons (α := fun _ => ℕ) j z i) ^ 2 : ℕ) : ℝ)) / (N : ℝ) ^ 2) ^ c =
        ((x : ℝ) / (N : ℝ) ^ (a + 2 * c)) *
          ∑ r ∈ range (c + 1), (c.choose r : ℝ) * S2 ^ r * (((U - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ (2 * (c - r))) := by
      intro j hj
      have hjU : j ≤ U := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hsub : N - ∑ i : Fin 105, Fin.cons (α := fun _ => ℕ) j z i = U - j := by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; dsimp only [U]; omega
      have hsq : ((∑ i : Fin 105, (Fin.cons (α := fun _ => ℕ) j z i) ^ 2 : ℕ) : ℝ) = S2 + (j : ℝ) ^ 2 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_add, Nat.cast_sum, Nat.cast_pow]
        dsimp only [S2]; ring
      rw [hsub, hsq, div_pow, div_pow, add_pow, ← pow_mul (N : ℝ) 2 c, pow_add (N : ℝ) a (2 * c)]
      have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
      have hmul : (x : ℝ) * (((U - j : ℕ) : ℝ) ^ a / (N : ℝ) ^ a) *
          ((∑ r ∈ range (c + 1), S2 ^ r * ((j : ℝ) ^ 2) ^ (c - r) * (c.choose r : ℝ)) / (N : ℝ) ^ (2 * c)) =
          ((x : ℝ) / ((N : ℝ) ^ a * (N : ℝ) ^ (2 * c))) *
            ∑ r ∈ range (c + 1), (c.choose r : ℝ) * S2 ^ r * (((U - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ (2 * (c - r))) := by
        rw [sum_div, mul_sum, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [← pow_mul (j : ℝ) 2 (c - r)]
        field_simp [hN0]
      exact hmul
    rw [sum_congr rfl hpt, ← mul_sum, sum_comm]
    refine congrArg (((x : ℝ) / (N : ℝ) ^ (a + 2 * c)) * ·) ?_
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_sum]
  rw [sum_congr rfl (fun z hz => by rw [hinner z hz])]
  simp_rw [list_sum_mul_list_sum, list_sum_finset_sum, list_sum_div]
  refine congrArg List.sum (List.map_congr_left fun ⟨a, c, x⟩ _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun ⟨u, d, y⟩ _ => ?_)
  dsimp only
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have h1 : ∀ z : Fin 104 → ℕ,
      (((x : ℝ) / (N : ℝ) ^ (a + 2 * c)) *
        ∑ r ∈ range (c + 1), (c.choose r : ℝ) * (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ r *
          betaSum a (2 * (c - r)) (N - ∑ i, z i)) *
      (((y : ℝ) / (N : ℝ) ^ (u + 2 * d)) *
        ∑ l ∈ range (d + 1), (d.choose l : ℝ) * (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ l *
          betaSum u (2 * (d - l)) (N - ∑ i, z i)) =
      ∑ r ∈ range (c + 1), ∑ l ∈ range (d + 1),
        ((x : ℝ) * (y : ℝ) * ((c.choose r : ℝ) * (d.choose l : ℝ)) /
          (N : ℝ) ^ (a + u + 2 * c + 2 * d)) *
          (prodBeta a (2 * (c - r)) u (2 * (d - l)) (N - ∑ i, z i) *
            (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ (r + l)) := by
    intro z
    rw [mul_mul_mul_comm, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    dsimp only [prodBeta]
    rw [pow_add (∑ i : Fin 104, (z i : ℝ) ^ 2) r l,
      show a + u + 2 * c + 2 * d = (a + 2 * c) + (u + 2 * d) by omega,
      pow_add (N : ℝ) (a + 2 * c) (u + 2 * d)]
    generalize (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ r = Sr
    generalize (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ l = Sl
    generalize betaSum a (2 * (c - r)) (N - ∑ i, z i) = Ba
    generalize betaSum u (2 * (d - l)) (N - ∑ i, z i) = Bu
    have hNa : (N : ℝ) ^ (a + 2 * c) ≠ 0 := pow_ne_zero _ hN0
    have hNu : (N : ℝ) ^ (u + 2 * d) ≠ 0 := pow_ne_zero _ hN0
    field_simp [hNa, hNu]
  have hsum_h1 : (∑ z ∈ simplex 104 N,
      (((x : ℝ) / (N : ℝ) ^ (a + 2 * c)) *
        ∑ r ∈ range (c + 1), (c.choose r : ℝ) * (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ r *
          betaSum a (2 * (c - r)) (N - ∑ i, z i)) *
      (((y : ℝ) / (N : ℝ) ^ (u + 2 * d)) *
        ∑ l ∈ range (d + 1), (d.choose l : ℝ) * (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ l *
          betaSum u (2 * (d - l)) (N - ∑ i, z i))) / (N : ℝ) ^ 106 =
      (∑ z ∈ simplex 104 N, ∑ r ∈ range (c + 1), ∑ l ∈ range (d + 1),
        ((x : ℝ) * (y : ℝ) * ((c.choose r : ℝ) * (d.choose l : ℝ)) /
          (N : ℝ) ^ (a + u + 2 * c + 2 * d)) *
          (prodBeta a (2 * (c - r)) u (2 * (d - l)) (N - ∑ i, z i) *
            (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ (r + l))) / (N : ℝ) ^ 106 := by
    congr 1; exact sum_congr rfl fun z _ => h1 z
  rw [hsum_h1]
  symm
  rw [sum_comm, sum_div, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hrc : r ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [sum_comm, sum_div, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hld : l ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hl)
  rw [← mul_sum]
  have hdeg : 104 + (a + u + 2 * (c - r) + 2 * (d - l) + 2) + 2 * (r + l) =
      106 + (a + u + 2 * c + 2 * d) := by omega
  rw [hdeg, pow_add (N : ℝ) 106]
  generalize ∑ z ∈ simplex 104 N, prodBeta a (2 * (c - r)) u (2 * (d - l)) (N - ∑ i, z i) *
      (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ (r + l) = Sval
  have hN106 : (N : ℝ) ^ 106 ≠ 0 := pow_ne_zero 106 hN0
  have hNdeg : (N : ℝ) ^ (a + u + 2 * c + 2 * d) ≠ 0 := pow_ne_zero _ hN0
  field_simp [hN106, hNdeg]

theorem exists_boxPoly_of_H3 (h3 : OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.H3) :
    ∃ (L : ℕ) (hL : 0 < L) (c : (Fin 105 → Fin L) → ℝ),
      (∀ a, L < ∑ i : Fin 105, ((a i).val + 1) → c a = 0) ∧
      (∀ (σ : Equiv.Perm (Fin 105)) (a : Fin 105 → Fin L), c (a ∘ σ) = c a) ∧
      0 < (∑ a : Fin 105 → Fin L, (c a) ^ 2) ∧
      0 < (∑ a ∈ (univ : Finset (Fin 105 → Fin L)).filter (fun a => a ⟨0, by decide⟩ = ⟨0, hL⟩),
            (∑ j : Fin L, c (Function.update a ⟨0, by decide⟩ j)) ^ 2) ∧
      (40018 : ℝ) / 10000 * (∑ a : Fin 105 → Fin L, (c a) ^ 2) <
        ((105 : ℝ) / (L : ℝ)) *
          (∑ a ∈ (univ : Finset (Fin 105 → Fin L)).filter (fun a => a ⟨0, by decide⟩ = ⟨0, hL⟩),
            (∑ j : Fin L, c (Function.update a ⟨0, by decide⟩ j)) ^ 2) := by
  rcases h3 with ⟨v, w, hok_g, hok_h, p, hp_deg, ht0, ht1⟩
  let g := fun i : ℕ => v[i]?.getD 0
  let h := fun i : ℕ => w[i]?.getD 0
  have hg : ∀ n ≤ 12, (g n : ℚ) = HVal 104 n := eq_HVal_of_ok (by decide) hok_g
  have hh : ∀ n ≤ 12, (h n : ℚ) = HVal 105 n := eq_HVal_of_ok (by decide) hok_h
  let f := Nat.factorial
  let s := fun n (u : ℕ → ℕ) => ((List.range (n + 1)).map u).sum
  let b := fun n r => f n / (f r * f (n - r))
  let t0 : ℤ := (p.map fun ⟨a, c, x⟩ => (p.map fun ⟨u, d, y⟩ =>
    let n := 105 + a + u + 2 * c + 2 * d
    let z := f (a + u) * h (c + d)
    x * y * (↑(z * (f 162 / f n)) : ℤ)).sum).sum
  let t1 : ℤ := (p.map fun ⟨a, c, x⟩ => (p.map fun ⟨u, d, y⟩ =>
    let n := 105 + a + u + 2 * c + 2 * d
    let z := f a * f u * (s c fun r => s d fun l =>
      let A := 2 * (c - r)
      let B := 2 * (d - l)
      b c r * b d l * f A * f B * b (a + u + A + B + 2) (a + A + 1) * g (r + l))
    x * y * (↑(z * (f 162 / f (n + 1))) : ℤ)).sum).sum
  have ht0_pos : (0 : ℝ) < (t0 : ℝ) := by exact_mod_cast ht0
  have ht1_ineq : (4002 : ℝ) * (t0 : ℝ) < (105000 : ℝ) * (t1 : ℝ) := by exact_mod_cast ht1
  have ht1_pos : (0 : ℝ) < (t1 : ℝ) := by linarith
  have hf162 : (0 : ℝ) < ((162 : ℕ).factorial : ℝ) := by positivity
  let I_lim : ℝ := (t0 : ℝ) / ((162 : ℕ).factorial : ℝ)
  let J_lim : ℝ := (t1 : ℝ) / ((162 : ℕ).factorial : ℝ)
  have hI_lim_pos : 0 < I_lim := div_pos ht0_pos hf162
  have hJ_lim_pos : 0 < J_lim := div_pos ht1_pos hf162
  have hgap : (40018 : ℝ) / 10000 * I_lim < 105 * J_lim := by
    dsimp only [I_lim, J_lim]
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hf162]
    linarith
  have hlimI := tendsto_I_box p hp_deg hh
  have hlimJ := tendsto_J0_box p hp_deg hg
  have hratio : Tendsto (fun N : ℕ => (N : ℝ) / ((N + 105 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hi : Tendsto (fun N : ℕ => (105 : ℝ) / ((N + 105 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 105))
    have hs := (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    rw [sub_zero] at hs
    refine hs.congr' ?_
    filter_upwards with N
    have hpos : (0 : ℝ) < ((N + 105 : ℕ) : ℝ) := by positivity
    push_cast; field_simp; ring
  have hlim_diff : Tendsto (fun N : ℕ =>
      105 * ((N : ℝ) / ((N + 105 : ℕ) : ℝ)) *
        ((∑ y ∈ simplex 104 N,
          (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2) /
          (N : ℝ) ^ 106) -
      (40018 : ℝ) / 10000 *
        ((∑ x ∈ simplex 105 N, (evalF p N x) ^ 2) / (N : ℝ) ^ 105))
      atTop (𝓝 (105 * J_lim - (40018 : ℝ) / 10000 * I_lim)) := by
    have h1 := ((hratio.const_mul (105 : ℝ)).mul hlimJ).sub (hlimI.const_mul ((40018 : ℝ) / 10000))
    simpa only [mul_one] using h1
  have hev : ∀ᶠ N : ℕ in atTop,
      0 < N ∧
      0 < (∑ x ∈ simplex 105 N, (evalF p N x) ^ 2) / (N : ℝ) ^ 105 ∧
      0 < (∑ y ∈ simplex 104 N,
            (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2) /
            (N : ℝ) ^ 106 ∧
      0 < 105 * ((N : ℝ) / ((N + 105 : ℕ) : ℝ)) *
            ((∑ y ∈ simplex 104 N,
              (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2) /
              (N : ℝ) ^ 106) -
          (40018 : ℝ) / 10000 *
            ((∑ x ∈ simplex 105 N, (evalF p N x) ^ 2) / (N : ℝ) ^ 105) := by
    filter_upwards [eventually_gt_atTop 0,
      hlimI.eventually (eventually_gt_nhds hI_lim_pos),
      hlimJ.eventually (eventually_gt_nhds hJ_lim_pos),
      hlim_diff.eventually (eventually_gt_nhds (sub_pos.mpr hgap))] with N hN hI hJ hD
    exact ⟨hN, hI, hJ, hD⟩
  obtain ⟨N, hN, hIpos, hJpos, hDpos⟩ := hev.exists
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine ⟨N + 105, by omega, boxPoly p (N + 105), ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp [boxPoly, not_le.mpr ha]
  · exact boxPoly_perm p (N + 105)
  · rw [sum_boxPoly_sq_eq_simplex p N]
    exact (div_pos_iff_of_pos_right (pow_pos hNpos 105)).mp hIpos
  · rw [sum_boxPoly_J0_eq_simplex p N]
    exact (div_pos_iff_of_pos_right (pow_pos hNpos 106)).mp hJpos
  · rw [sum_boxPoly_sq_eq_simplex p N, sum_boxPoly_J0_eq_simplex p N]
    have hmul := mul_lt_mul_of_pos_right (sub_pos.mp hDpos) (pow_pos hNpos 105)
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    have hL0 : ((N + 105 : ℕ) : ℝ) ≠ 0 := by positivity
    have hlhs : (40018 : ℝ) / 10000 * (∑ x ∈ simplex 105 N, (evalF p N x) ^ 2) =
        (40018 : ℝ) / 10000 * ((∑ x ∈ simplex 105 N, (evalF p N x) ^ 2) / (N : ℝ) ^ 105) * (N : ℝ) ^ 105 := by
      rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 105 hN0)]
    have hrhs : (105 : ℝ) / ((N + 105 : ℕ) : ℝ) *
        (∑ y ∈ simplex 104 N, (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2) =
        105 * ((N : ℝ) / ((N + 105 : ℕ) : ℝ)) *
          ((∑ y ∈ simplex 104 N, (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2) /
            (N : ℝ) ^ 106) * (N : ℝ) ^ 105 := by
      generalize ∑ y ∈ simplex 104 N,
        (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2 = Jval
      rw [show (106 : ℕ) = 105 + 1 by rfl, pow_succ]
      have hN105 : (N : ℝ) ^ 105 ≠ 0 := pow_ne_zero 105 hN0
      field_simp [hN0, hN105, hL0]
    rw [hlhs, hrhs]
    exact hmul

end CertDiscrete


/-
Section 2: Generalized log-box Maynard-Tao discrete sieve core.
Adapted from lefttosolve2/open-math-agents,
proofs/Erdos6.erdos_6.variants.decreasing.R1.H2.lean (Apache-2.0).
-/

namespace MaynardCore
open Finset renaming mem_filter → 𝒜,univ → 𝒞,sum_congr → 𝒠,sum_le_sum_of_subset_of_nonneg → 𝒢,range → 𝒣,mem_univ → 𝒤,sum_le_sum → 𝒥,mem_Ioc → 𝒦,Ioc → 𝒧,mul_sum → 𝒩,mem_range → 𝒭,prod_congr → 𝒯,sum_const → 𝒳,mul_prod_erase → 𝒴,sum_nonneg → 𝒵,mem_map → 𝒶,prod_nonneg → 𝒷,mem_erase → 𝒸,prod_filter → 𝒹,prod_mul_distrib → 𝒺,sum_mul → 𝒻,sum_filter → 𝒼,sum_sub_distrib → 𝒽,prod_eq_zero → 𝒾,card_le_card → 𝒿,prod_insert → 𝓂,nonempty_iff_ne_empty → 𝓅,Icc → 𝓉,prod_pos → 𝓋,prod_const → 𝓌,prod_le_prod → 𝓍,mem_powerset → 𝓎,sum_comm → 𝓐,sum_eq_single → 𝓔,filter_subset → 𝓖,erase_eq_of_notMem → 𝓚,abs_sum_le_sum_abs → 𝓛,mem_of_mem_filter → 𝓠,prod_pow → 𝓡,prod_map → 𝓢,sum_eq_zero → 𝓣,prod_inv_distrib → 𝓦,mem_Icc → 𝓩,mem_insert → 𝓪,sum_add_distrib → 𝓫,mem_insert_self → 𝓬,mem_image → 𝓰,card_univ → 𝓱,eq_of_subset_of_card_le → 𝓲,mem_singleton → 𝓳,disjoint_left → 𝓴,prod_one_add → 𝓷,subset_univ → 𝓸,card_le_one → 𝓹,sum_subset → 𝓼,sum_insert → 𝓽,mem_insert_of_mem → 𝓿,sum_nbij' → 𝔁,sum_sq_le_sum_mul_sum_of_sq_le_mul → 𝔆,sum_range_succ → 𝔉,sum_filter_add_sum_filter_not → 𝔋,sum_mul_sum → 𝔌,card_range → 𝔎,sum_image → 𝔒,mem_union → 𝔓,Ioc_disjoint_Ioc_of_le → 𝔛,card_pos → 𝔜,card_le_card_of_injOn → 𝔝,card_insert_of_notMem → 𝔞,singleton_subset_iff → 𝔟,filter_mem_eq_inter → 𝔣,inter_subset_right → 𝔦,inter_subset_left → 𝔧,sum_range_succ' → 𝔫,mem_union_right → 𝔬,mem_union_left → 𝔱,sum_singleton → 𝔴,single_le_sum → 𝔵,powerset_univ → 𝔶,map_injective → 𝔷,subset_empty → 𝔺,prod_subtype → 𝔾,notMem_erase → 𝔿,erase_insert → 𝕀,card_eq_zero → 𝕁,union_empty → 𝕄,sum_subtype → 𝕅,prod_eq_one → 𝕆,one_le_prod → 𝕇,mem_product → 𝕈,univ_inter → 𝕔,sum_union → 𝕖,prod_comm → 𝕗,induction → 𝕘,abs_prod → 𝕚,ext_iff → 𝕜,union_eq_empty → 𝕶,union_comm → 𝕷,sum_range_add → 𝕸,sum_powerset_insert → 𝕹,sum_map → 𝕺,sum_ite_eq' → 𝕻,sum_fiberwise_of_maps_to' → 𝕼,sum_erase_add → 𝕽,sum_div → 𝕾,sum_const_zero → 𝕿,sum_attach → 𝖀,subset_insert → 𝖁,singleton_union → 𝖂,prod_union_inter → 𝖃,prod_sum → 𝖄,prod_subset → 𝖅,prod_le_prod_of_subset_of_one_le' → 𝖆,prod_le_prod' → 𝖇,prod_eq_single → 𝖈,prod_div_distrib → 𝖉,prod_attach → 𝖊,mem_pi → 𝖋,mem_of_mem_erase → 𝖌,mem_map_of_mem → 𝖍,mem_image_of_mem → 𝖎,mem_attach → 𝖏,max'_mem → 𝖐,le_sup → 𝖑,le_max' → 𝖒,inter_singleton → 𝖓,inter_self → 𝖔,insert_erase → 𝖕,induction_on → 𝖖,exists_subset_card_eq → 𝖗,erase_subset → 𝖘,erase_idem → 𝖙,eq_empty_iff_forall_notMem → 𝖚,dvd_prod_of_mem → 𝖛,coe_subset → 𝖜,card_union_of_disjoint → 𝖝,card_singleton → 𝖞,card_product → 𝖟,card_map → Ā,card_filter_add_card_filter_not → ā,card_erase_of_mem → Ă,card_empty → ă,add_sum_erase → Ą,Ioc_union_Ioc_eq_Ioc → ą
open Finset.Subset renaming antisymm → 𝔚,rfl → 𝔨
open Fintype renaming card → 𝒬,sum_prod_type → 𝓒,prod_sum → 𝓗,sum_equiv → 𝓺,sum_prod_type' → 𝔂,card_pos_iff → 𝔰,card_fin → 𝕒,card_coe → 𝕓,card_le_of_injective → 𝕲,card_fun → 𝕳
open Function renaming update → 𝒡,Injective → 𝒰,update_of_ne → 𝓀,update_self → 𝔈,update_idem → 𝕯,comp_def → 𝕰,comp_apply → 𝕱
open Nat renaming cast_nonneg → 𝒨,cast_pos → 𝒪,modEq_zero_iff_dvd → 𝒲,cast_le → 𝓁,prime_of_mem_primeFactors → 𝓄,cast_mul → 𝓈,primeFactors_prod → 𝓊,cast_ne_zero → 𝓏,pos_of_ne_zero → 𝓑,cast_prod → 𝓓,mem_primeFactors → 𝓙,cast_one → 𝓜,totient_pos → 𝓧,floor_le → 𝓯,ceil → 𝓶,floor_mono → 𝓻,Prime → 𝔄,div_add_mod → 𝔊,modEq_iff_dvd' → 𝔐,le_floor → 𝔕,cast_sub → 𝔖,zero_lt_of_lt → 𝔗,floor_eq_zero → 𝔘,mul_pos → 𝔡,modEq_modulus_mul_add_iff → 𝔢,prime_of_mem_primesBelow → 𝔤,chineseRemainderOfFinset → 𝔥,mod_lt → 𝔩,eq_of_mul_eq_mul_left → 𝔪,mod_modEq → 𝔭,le_of_dvd → 𝔮,cast_zero → 𝔯,floor_lt → 𝔹,floor_div_natCast → 𝕂,floor_add_natCast → 𝕃,le_succ → 𝕉,le_ceil → 𝕊,pow_le_pow_right → 𝕏,mul_le_mul_right → 𝕐,mul_le_mul_left → 𝕕,coprime_primes → 𝕙,succ_le_of_lt → 𝕛,totient_mul → 𝕠,dist → 𝕡,totient_le → 𝕤,sub_zero → 𝕦,mul_comm → 𝕧,cast_sum → 𝕨,cast_pow → 𝕩,cast_add → 𝕪,zero_le → 𝕫,one_pos → 𝕬,sub_le → 𝕭
open Nat.Coprime renaming prod_right → 𝓾
open Nat.ModEq renaming add_right_cancel' → 𝔔,add_left_cancel' → 𝔙,refl → 𝕑
open Nat.Prime renaming not_coprime_iff_dvd → 𝔏
open Option renaming elim_none → 𝓘,elim_some → 𝔑,some_ne_none → 𝕴
open Real renaming log → 𝒝,rpow_le_rpow_of_exponent_le → 𝒱,rpow_nonneg → 𝓃,log_natCast_nonneg → 𝓆,log_le_log → 𝓇,log_nonneg → 𝓥,sqrt → 𝓨,exp → 𝓭,rpow_natCast → 𝓮,rpow_add → 𝓵,rpow_one → 𝔀,norm_eq_abs → 𝔃,log_pos → 𝔇,log_rpow → 𝔍,log_pow → 𝔲,tendsto_log_atTop → 𝔳,norm_of_nonneg → 𝕍,add_one_le_exp → 𝕎,exp_le_exp → 𝕟,rpow_mul → 𝕢,mul_rpow → 𝕣,exp_sum → 𝕥,tendsto_exp_nhds_zero_nhds_one → Ć,summable_nat_rpow → ć,sqrt_eq_rpow → Ĉ,sq_sqrt → ĉ,rpow_zero → Ċ,rpow_sum_of_pos → ċ,rpow_pos_of_pos → Č,rpow_neg_one → č,rpow_neg → Ď,rpow_le_rpow → ď,rpow_add_of_nonneg → Đ,one_le_rpow → đ,one_le_exp_iff → Ē,log_prod → ē,log_natCast_le_rpow_div → Ĕ,log_div → ĕ,dist_eq → Ė
open Set renaming Pairwise → 𝔸,InjOn → 𝕞


open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta


open ArithmeticFunction

noncomputable def reciprocal : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ)⁻¹, by simp⟩

lemma reciprocal_mul (a b : ℕ) :
    reciprocal (a * b) = reciprocal a * reciprocal b := by
  change ((↑(a * b) : ℝ))⁻¹ = (a : ℝ)⁻¹ * (b : ℝ)⁻¹
  rw [𝓈, mul_inv]

lemma reciprocal_mult : reciprocal.IsMultiplicative :=
  ⟨by simp [reciprocal], fun {_ _} _ => reciprocal_mul _ _⟩

lemma reciprocal_pmul_convolution (f g : ArithmeticFunction ℝ) :
    (f * g).pmul reciprocal = f.pmul reciprocal * g.pmul reciprocal := by
  ext n
  simp only [pmul_apply, mul_apply, 𝒻]
  refine 𝒠 rfl (fun x hx => ?_)
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, reciprocal_mul]
  ring

noncomputable def sqfreeTotient (W : ℕ) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n => if Squarefree n ∧ n.Coprime W then ((n.totient : ℝ))⁻¹ else 0, by simp⟩

lemma sqfreeTotient_mult (W : ℕ) : (sqfreeTotient W).IsMultiplicative := by
  classical
  refine ⟨by simp [sqfreeTotient], ?_⟩
  intro a b hab
  change (if Squarefree (a * b) ∧ (a * b).Coprime W
      then (↑(a * b).totient : ℝ)⁻¹ else 0) =
    (if Squarefree a ∧ a.Coprime W then (↑a.totient : ℝ)⁻¹ else 0) *
    (if Squarefree b ∧ b.Coprime W then (↑b.totient : ℝ)⁻¹ else 0)
  have hc : (Squarefree (a * b) ∧ (a * b).Coprime W) ↔
      (Squarefree a ∧ a.Coprime W) ∧ (Squarefree b ∧ b.Coprime W) := by
    rw [Nat.squarefree_mul hab, Nat.coprime_mul_iff_left]
    tauto
  rw [𝕠 hab, 𝓈, mul_inv]
  by_cases ha : Squarefree a ∧ a.Coprime W
  · by_cases hb : Squarefree b ∧ b.Coprime W
    · rw [if_pos (hc.mpr ⟨ha, hb⟩), if_pos ha, if_pos hb]
    · rw [if_neg (fun h => hb (hc.mp h).2), if_pos ha, if_neg hb, mul_zero]
  · rw [if_neg (fun h => ha (hc.mp h).1), if_neg ha, zero_mul]

noncomputable def totientCorrection (W : ℕ) : ArithmeticFunction ℝ :=
  ((μ : ArithmeticFunction ℝ).pmul reciprocal) * sqfreeTotient W

lemma totientCorrection_mult (W : ℕ) : (totientCorrection W).IsMultiplicative :=
  (isMultiplicative_moebius.intCast.pmul reciprocal_mult).mul (sqfreeTotient_mult W)

lemma totientCorrection_convolution (W : ℕ) :
    totientCorrection W * reciprocal = sqfreeTotient W := by
  have hzeta : (ζ : ArithmeticFunction ℝ).pmul reciprocal = reciprocal := zeta_pmul _
  have hone : (1 : ArithmeticFunction ℝ).pmul reciprocal = 1 := by
    ext n
    rw [pmul_apply]
    by_cases hn : n = 1 <;> simp [hn, one_apply, reciprocal]
  have hinv : (μ : ArithmeticFunction ℝ).pmul reciprocal * reciprocal = 1 := by
    calc
      _ = (μ : ArithmeticFunction ℝ).pmul reciprocal * (ζ : ArithmeticFunction ℝ).pmul reciprocal := by
        rw [hzeta]
      _ = 1 := by rw [← reciprocal_pmul_convolution, coe_moebius_mul_coe_zeta, hone]
  rw [totientCorrection, mul_right_comm, hinv, one_mul]

lemma convolution_prime_pow_succ (f g : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ)
    (hf₁ : f 1 = 1) (hf : ∀ j : ℕ, 2 ≤ j → f (p ^ j) = 0) :
    (f * g) (p ^ (k + 1)) = g (p ^ (k + 1)) + f p * g (p ^ k) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b), Nat.sum_divisors_prime_pow hp, 𝔫, 𝔫]
  simp only [pow_zero, hf₁, one_mul, Nat.div_one, zero_add]
  have hzero : ∑ j ∈ 𝒣 k, f (p ^ (j + 1 + 1)) * g (p ^ (k + 1) / p ^ (j + 1 + 1)) = 0 := by
    exact 𝓣 (fun j _ => by rw [hf _ (by omega), zero_mul])
  rw [hzero, zero_add, pow_one, pow_succ, Nat.mul_div_cancel _ hp.pos]
  ac_rfl

lemma totientCorrection_prime_pow_succ (W : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    totientCorrection W (p ^ (k + 1)) =
      sqfreeTotient W (p ^ (k + 1)) - reciprocal p * sqfreeTotient W (p ^ k) := by
  unfold totientCorrection
  rw [convolution_prime_pow_succ _ _ hp k]
  · rw [pmul_apply, intCoe_apply, moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
    ring
  · rw [pmul_apply]
    simp [reciprocal]
  · intro j hj
    rw [pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega), if_neg (by omega),
      Int.cast_zero, zero_mul]

lemma sqfreeTotient_one (W : ℕ) : sqfreeTotient W 1 = 1 :=
  (sqfreeTotient_mult W).1

lemma sqfreeTotient_prime (W : ℕ) {p : ℕ} (hp : p.Prime) :
    sqfreeTotient W p = if p ∣ W then 0 else ((p : ℝ) - 1)⁻¹ := by
  classical
  unfold sqfreeTotient
  change (if Squarefree p ∧ p.Coprime W then (↑p.totient : ℝ)⁻¹ else 0) = _
  rw [Nat.totient_prime hp, 𝔖 hp.one_le, 𝓜]
  by_cases h : p ∣ W
  · simp only [if_pos h, if_neg (fun hc : Squarefree p ∧ p.Coprime W =>
      (hp.coprime_iff_not_dvd.mp hc.2) h)]
  · rw [if_neg h, if_pos ⟨hp.squarefree, hp.coprime_iff_not_dvd.mpr h⟩]

lemma sqfreeTotient_prime_pow (W : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    sqfreeTotient W (p ^ k) = 0 := by
  have hsf : ¬ Squarefree (p ^ k) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
    exact fun h => by omega
  simp [sqfreeTotient, hsf]

lemma totientCorrection_prime (W : ℕ) {p : ℕ} (hp : p.Prime) :
    totientCorrection W p =
      if p ∣ W then - (p : ℝ)⁻¹ else ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
  have h := totientCorrection_prime_pow_succ W hp 0
  simp only [pow_zero, zero_add, pow_one] at h
  rw [h, sqfreeTotient_one, mul_one, sqfreeTotient_prime W hp]
  change (if p ∣ W then 0 else ((p : ℝ) - 1)⁻¹) - (p : ℝ)⁻¹ = _
  by_cases hd : p ∣ W
  · simp [hd]
  · rw [if_neg hd, if_neg hd]
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have ha : (p : ℝ) ≠ 0 := by linarith
    have hb : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring

lemma totientCorrection_prime_sq (W : ℕ) {p : ℕ} (hp : p.Prime) :
    totientCorrection W (p ^ 2) =
      if p ∣ W then 0 else - ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, totientCorrection_prime_pow_succ W hp,
    sqfreeTotient_prime_pow W hp (by decide), pow_one, sqfreeTotient_prime W hp]
  change 0 - (p : ℝ)⁻¹ * (if p ∣ W then 0 else ((p : ℝ) - 1)⁻¹) = _
  by_cases hd : p ∣ W <;> simp [hd, mul_comm]

lemma totientCorrection_prime_pow_ge_three (W : ℕ) {p k : ℕ}
    (hp : p.Prime) (hk : 3 ≤ k) : totientCorrection W (p ^ k) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [totientCorrection_prime_pow_succ W hp, sqfreeTotient_prime_pow W hp (by omega),
    sqfreeTotient_prime_pow W hp (by omega), mul_zero, sub_zero]

lemma tsum_prime_pow_of_vanish {f : ℕ → ℝ} {p : ℕ}
    (hf : ∀ k, 3 ≤ k → f (p ^ k) = 0) :
    Summable (fun k : ℕ => f (p ^ k)) ∧
    (∑' k : ℕ, f (p ^ k)) = f 1 + f p + f (p ^ 2) := by
  have hzero : ∀ k ∉ 𝒣 3, f (p ^ k) = 0 :=
    fun k hk => hf k (by simpa using hk)
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  simp [𝔉]

lemma totientCorrection_local_mass (W : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, totientCorrection W (p ^ k)) =
      if p ∣ W then 1 - (p : ℝ)⁻¹ else 1 := by
  rw [(tsum_prime_pow_of_vanish (fun _ hk => totientCorrection_prime_pow_ge_three W hp hk)).2,
    (totientCorrection_mult W).1, totientCorrection_prime W hp, totientCorrection_prime_sq W hp]
  by_cases hd : p ∣ W <;> simp [hd, sub_eq_add_neg]

lemma summable_of_local_mass_bound {f : ℕ → ℝ} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (hf : ∀ n, 0 ≤ f n) (hmul : ∀ {m n}, m.Coprime n → f (m * n) = f m * f n)
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hbs : Summable b)
    (hs : ∀ p : ℕ, p.Prime → Summable (fun k : ℕ => f (p ^ k)))
    (hle : ∀ p : ℕ, p.Prime → (∑' k : ℕ, f (p ^ k)) ≤ 1 + b p) :
    Summable f := by
  classical
  refine summable_of_sum_range_le hf (c := 𝓭 (∑' p, b p)) fun N => ?_
  obtain ⟨hsm, hsum⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf₁ (fun {m n} h => hmul h) (fun {p} hp => by
      simpa only [𝔃, abs_of_nonneg (hf _)] using hs p hp) N
  have hsub : Summable (fun n : N.smoothNumbers => f n) := hsm.of_norm
  let S := (𝒣 N).erase 0
  let e : {n // n ∈ S} ↪ N.smoothNumbers :=
    ⟨fun n => ⟨n, Nat.mem_smoothNumbers_of_lt
      (𝓑 (𝒸.mp n.2).1)
      (𝒭.mp (𝖌 n.2))⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : N.smoothNumbers => (z : ℕ)) h)⟩
  have hS : ∑ n ∈ S, f n = ∑ n ∈ S.attach.map e, f n := by
    rw [𝕺]
    exact (𝖀 S f).symm
  have he : ∑ n ∈ 𝒣 N, f n = ∑ n ∈ S, f n := by
    change _ = ∑ n ∈ (𝒣 N).erase 0, f n
    by_cases hN : 0 ∈ 𝒣 N
    · rw [← 𝕽 _ f hN, hf₀, add_zero]
    · rw [𝓚 hN]
  rw [he, hS]
  calc
    ∑ n ∈ S.attach.map e, f n ≤ ∑' n : N.smoothNumbers, f n :=
      hsub.sum_le_tsum _ (fun n _ => hf n)
    _ = ∏ p ∈ N.primesBelow, ∑' k : ℕ, f (p ^ k) := hsum.tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, 𝓭 (b p) := by
      refine 𝓍 (fun p _ => tsum_nonneg (fun _ => hf _)) (fun p hp => ?_)
      exact (hle p (𝔤 hp)).trans (by simpa [add_comm] using 𝕎 (b p))
    _ = 𝓭 (∑ p ∈ N.primesBelow, b p) := by rw [𝕥]
    _ ≤ 𝓭 (∑' p, b p) := 𝕟.mpr (hbs.sum_le_tsum _ fun p _ => hb p)

noncomputable def weightedCorrection (W n : ℕ) : ℝ :=
  |totientCorrection W n| * (n : ℝ) ^ (1 / 4 : ℝ)

lemma weightedCorrection_nonneg (W n : ℕ) : 0 ≤ weightedCorrection W n :=
  mul_nonneg (abs_nonneg _) (𝓃 (𝒨 n) _)

lemma weightedCorrection_one (W : ℕ) : weightedCorrection W 1 = 1 := by
  simp [weightedCorrection, (totientCorrection_mult W).1]

lemma weightedCorrection_mul (W : ℕ) {a b : ℕ} (h : a.Coprime b) :
    weightedCorrection W (a * b) = weightedCorrection W a * weightedCorrection W b := by
  rw [weightedCorrection, weightedCorrection, weightedCorrection,
    (totientCorrection_mult W).2 h, abs_mul, 𝓈, 𝕣 (𝒨 a) (𝒨 b)]
  ring

lemma weightedCorrection_pow_ge_three (W : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    weightedCorrection W (p ^ k) = 0 := by
  simp [weightedCorrection, totientCorrection_prime_pow_ge_three W hp hk]

lemma weightedCorrection_local_mass_le {W : ℕ} (hW : 0 < W) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, weightedCorrection W (p ^ k)) ≤
      1 + max 4 (W : ℝ) * (p : ℝ) ^ (-3 / 2 : ℝ) := by
  rw [(tsum_prime_pow_of_vanish (fun _ hk => weightedCorrection_pow_ge_three W hp hk)).2,
    weightedCorrection_one]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have ha : (0 : ℝ) < p - 1 := by linarith
  have hpow : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := 𝒱 hp1 (by norm_num)
  have hsq : (((p ^ 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [𝕩, ← 𝓮, ← 𝕢 hp0.le]
    norm_num
  have hnn : 0 ≤ (p : ℝ) ^ (-3 / 2 : ℝ) := 𝓃 hp0.le _
  by_cases hd : p ∣ W
  · simp only [weightedCorrection, totientCorrection_prime W hp, totientCorrection_prime_sq W hp,
      if_pos hd, abs_neg, abs_of_pos (inv_pos.mpr hp0), abs_zero, zero_mul, add_zero]
    have hpW : (p : ℝ) ≤ W := by exact_mod_cast 𝔮 hW hd
    have he : (p : ℝ)⁻¹ * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) * (p : ℝ) ^ (-3 / 2 : ℝ) := by
      conv_lhs => rw [← č, ← 𝓵 hp0]
      rw [show (-1 : ℝ) + 1 / 2 = 1 + -3 / 2 by norm_num, 𝓵 hp0, 𝔀]
    have h := (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hp0.le)).trans
      (he.trans_le (mul_le_mul_of_nonneg_right (hpW.trans (le_max_right (4 : ℝ) _)) hnn))
    linarith
  · rw [show weightedCorrection W p =
        ((p : ℝ) * ((p : ℝ) - 1))⁻¹ * (p : ℝ) ^ (1 / 4 : ℝ) by
      rw [weightedCorrection, totientCorrection_prime W hp, if_neg hd,
        abs_of_pos (inv_pos.mpr (mul_pos hp0 ha))]]
    rw [show weightedCorrection W (p ^ 2) =
        ((p : ℝ) * ((p : ℝ) - 1))⁻¹ * (p : ℝ) ^ (1 / 2 : ℝ) by
      rw [weightedCorrection, totientCorrection_prime_sq W hp, if_neg hd, abs_neg,
        abs_of_pos (inv_pos.mpr (mul_pos hp0 ha)), hsq]]
    have hden : ((p : ℝ) * ((p : ℝ) - 1))⁻¹ ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (mul_pos hp0 ha) (sq_pos_of_pos hp0)]
      nlinarith [mul_nonneg hp0.le (show 0 ≤ (p : ℝ) - 2 by linarith)]
    have he : ((p : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [← 𝓮, ← Ď hp0.le, ← 𝓵 hp0]
      norm_num
    have key := mul_le_mul_of_nonneg_right hden (𝓃 hp0.le (1 / 2 : ℝ))
    rw [mul_assoc, he] at key
    have hsmall := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (mul_nonneg hp0.le ha.le))
    have hmax := mul_le_mul_of_nonneg_right (le_max_left (4 : ℝ) (W : ℝ)) hnn
    linarith

lemma weightedCorrection_summable {W : ℕ} (hW : 0 < W) :
    Summable (weightedCorrection W) := by
  apply summable_of_local_mass_bound (by simp [weightedCorrection]) (weightedCorrection_one W)
    (weightedCorrection_nonneg W) (fun h => weightedCorrection_mul W h)
    (b := fun p : ℕ => max 4 (W : ℝ) * (p : ℝ) ^ (-3 / 2 : ℝ))
  · exact fun n => mul_nonneg (le_trans (by norm_num) (le_max_left _ _))
      (𝓃 (𝒨 n) _)
  · exact (ć.mpr (by norm_num)).mul_left _
  · exact fun _ hp => (tsum_prime_pow_of_vanish
      (fun _ hk => weightedCorrection_pow_ge_three W hp hk)).1
  · exact fun _ hp => weightedCorrection_local_mass_le hW hp

lemma totientCorrection_norm_moment {W : ℕ} (hW : 0 < W) :
    Summable (fun n : ℕ => |totientCorrection W n| * (1 + 𝒝 n)) := by
  refine ((weightedCorrection_summable hW).mul_left 5).of_nonneg_of_le
    (fun n => mul_nonneg (abs_nonneg _) (by linarith [𝓆 n])) ?_
  intro n
  by_cases hn : n = 0
  · subst n
    simp [weightedCorrection]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hr := 𝒱 hn1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  rw [Ċ] at hr
  have hl := Ĕ n (show (0 : ℝ) < 1 / 4 by norm_num)
  unfold weightedCorrection
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

lemma totientCorrection_norm_summable {W : ℕ} (hW : 0 < W) :
    Summable (fun n : ℕ => ‖totientCorrection W n‖) := by
  refine (totientCorrection_norm_moment hW).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
  rw [𝔃]
  conv_lhs => rw [← mul_one |totientCorrection W n|]
  exact mul_le_mul_of_nonneg_left (by linarith [𝓆 n]) (abs_nonneg _)

lemma totient_prime_factor_product {W : ℕ} (hW : 0 < W) :
    ∏ p ∈ W.primeFactors, (1 - (p : ℝ)⁻¹) = (W.totient : ℝ) / W := by
  have hprod : (0 : ℝ) < ∏ p ∈ W.primeFactors, (p : ℝ) := 𝓋 (fun p hp => 𝒪.mpr (Nat.pos_of_mem_primeFactors hp))
  have hcast : (W.totient : ℝ) * (∏ p ∈ W.primeFactors, (p : ℝ)) =
      W * ∏ p ∈ W.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    rw [← 𝓓, ← 𝓓, ← 𝓈, ← 𝓈,
      Nat.totient_mul_prod_primeFactors]
  calc
    ∏ p ∈ W.primeFactors, (1 - (p : ℝ)⁻¹) =
        ∏ p ∈ W.primeFactors, ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
      refine 𝒯 rfl (fun p hp => ?_)
      rw [𝔖 (𝓄 hp).one_le, 𝓜]
      have hp0 : (p : ℝ) ≠ 0 := 𝓏.mpr (𝓄 hp).ne_zero
      field_simp
    _ = (W.totient : ℝ) / W := by
      rw [𝖉]
      exact (div_eq_div_iff hprod.ne' (𝓏.mpr hW.ne')).mpr (by linarith only [hcast])

open Filter
open scoped Topology

lemma totientCorrection_mass {W : ℕ} (hW : 0 < W) :
    (∑' n : ℕ, totientCorrection W n) = (W.totient : ℝ) / W := by
  have ht := (totientCorrection_mult W).eulerProduct (totientCorrection_norm_summable hW)
  have he : (fun N : ℕ => ∏ p ∈ N.primesBelow, ∑' k : ℕ, totientCorrection W (p ^ k))
      =ᶠ[atTop] (fun _ => (W.totient : ℝ) / W) := by
    filter_upwards [eventually_gt_atTop W] with N hN
    rw [← totient_prime_factor_product hW]
    have hsub : W.primeFactors ⊆ N.primesBelow := by
      intro p hp
      obtain ⟨hpp, hd, _⟩ := 𝓙.mp hp
      exact Nat.mem_primesBelow.mpr ⟨(𝔮 hW hd).trans_lt hN, hpp⟩
    calc
      ∏ p ∈ N.primesBelow, ∑' k : ℕ, totientCorrection W (p ^ k) =
          ∏ p ∈ W.primeFactors, ∑' k : ℕ, totientCorrection W (p ^ k) := by
        symm
        refine 𝖅 hsub (fun p hp hpW => ?_)
        have hpp := 𝔤 hp
        rw [totientCorrection_local_mass W hpp,
          if_neg (fun hd => hpW (𝓙.mpr ⟨hpp, hd, hW.ne'⟩))]
      _ = _ := 𝒯 rfl (fun p hp => by
        obtain ⟨hpp, hd, _⟩ := 𝓙.mp hp
        rw [totientCorrection_local_mass W hpp, if_pos hd])
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)

lemma harmonic_reciprocal (N : ℕ) :
    ∑ n ∈ 𝒧 0 N, reciprocal n = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rfl

lemma harmonic_div_log_error {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 0 < n) :
    |(harmonic ⌊x / (n : ℝ)⌋₊ : ℝ) - 𝒝 x| ≤ 1 + 𝒝 n := by
  have hn' : (0 : ℝ) < n := 𝒪.mpr hn
  by_cases h : 1 ≤ x / (n : ℝ)
  · have hlo := log_le_harmonic_floor (x / (n : ℝ)) (by positivity)
    have hhi := harmonic_floor_le_one_add_log (x / (n : ℝ)) h
    rw [ĕ (show x ≠ 0 by positivity) hn'.ne'] at hlo hhi
    rw [abs_le]
    constructor <;> linarith [𝓆 n]
  · have hdiv : x / (n : ℝ) < 1 := lt_of_not_ge h
    have hfloor : ⌊x / (n : ℝ)⌋₊ = 0 := 𝔘.mpr hdiv
    have hle : x ≤ (n : ℝ) := by
      have := (div_lt_iff₀ hn').mp hdiv
      linarith
    simp only [hfloor, harmonic_zero, Rat.cast_zero, zero_sub, abs_neg]
    rw [abs_of_nonneg (𝓥 hx)]
    linarith [𝓇 (by positivity : 0 < x) hle]

lemma sum_inv_totient_asymp {W : ℕ} (hW : 0 < W) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(∑ d ∈ 𝒧 0 ⌊x⌋₊, sqfreeTotient W d) -
        (W.totient : ℝ) / W * 𝒝 x| ≤ C := by
  let g := totientCorrection W
  have hg := totientCorrection_norm_moment hW
  refine ⟨∑' n : ℕ, |g n| * (1 + 𝒝 n), fun x hx => ?_⟩
  let F : ℕ → ℝ := fun n => g n * (harmonic ⌊x / (n : ℝ)⌋₊ : ℝ)
  have hz : ∀ n ∉ 𝒧 0 ⌊x⌋₊, F n = 0 := by
    intro n hn
    by_cases hn₀ : n = 0
    · simp [F, g, hn₀]
    · have hgt : ⌊x⌋₊ < n := by
        have := 𝓑 hn₀
        simp only [𝒦] at hn
        omega
      have hlt := (𝔹 (by positivity : 0 ≤ x)).mp hgt
      have hdiv : x / (n : ℝ) < 1 := by
        rw [div_lt_iff₀ (𝒪.mpr (𝓑 hn₀)), one_mul]
        exact hlt
      simp [F, 𝔘.mpr hdiv]
  have he : (∑ d ∈ 𝒧 0 ⌊x⌋₊, sqfreeTotient W d) = ∑' n, F n := by
    rw [tsum_eq_sum hz, ← totientCorrection_convolution W, sum_Ioc_mul_eq_sum_sum]
    refine 𝒠 rfl (fun n _ => ?_)
    change _ = g n * (harmonic ⌊x / (n : ℝ)⌋₊ : ℝ)
    rw [harmonic_reciprocal, 𝕂]
  have hsum := (totientCorrection_norm_summable hW).of_norm.mul_right (𝒝 x)
  rw [he, ← totientCorrection_mass hW, ← tsum_mul_right]
  rw [← (summable_of_ne_finset_zero hz).tsum_sub hsum]
  have hpoint : ∀ n : ℕ,
      ‖F n - g n * 𝒝 x‖ ≤ |g n| * (1 + 𝒝 n) := by
    intro n
    rw [𝔃]
    change |g n * (harmonic ⌊x / (n : ℝ)⌋₊ : ℝ) - g n * 𝒝 x| ≤ _
    rw [← mul_sub, abs_mul]
    by_cases hn : n = 0
    · simp [g, hn]
    exact mul_le_mul_of_nonneg_left (harmonic_div_log_error hx (𝓑 hn)) (abs_nonneg _)
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hpoint
  rw [← 𝔃]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hpoint hg)

/- ### Module 3: Uniform bounds for the local sieve factors -/

lemma cast_div_lower_bound {N d : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    (N : ℝ) / (d : ℝ) ≤ 2 * ((N / d : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := 𝒪.mpr hd
  rw [div_le_iff₀ hd']
  have hq : 1 ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdN)
  have hdq : d ≤ N / d * d := by simpa using 𝕐 d hq
  have hmod := 𝔩 N hd
  have hdecomp := 𝔊 N d
  have hle : N ≤ 2 * (N / d * d) := by
    rw [mul_comm d (N / d)] at hdecomp
    omega
  exact_mod_cast (show N ≤ 2 * (N / d) * d by rwa [mul_assoc])

lemma sum_prime_log_over_prime_le (N : ℕ) (hN : 0 < N) :
    ∑ p ∈ (𝒧 0 N).filter 𝔄, 𝒝 p / (p : ℝ) ≤ 2 * 𝒝 N := by
  classical
  have he : ∑ d ∈ 𝒧 0 N, vonMangoldt d * ((N / d : ℕ) : ℝ) =
      ∑ n ∈ 𝒧 0 N, 𝒝 n := by
    rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
    rfl
  have hN' : (0 : ℝ) < N := 𝒪.mpr hN
  apply le_of_mul_le_mul_left (a := (N : ℝ)) _ hN'
  rw [𝒩]
  calc
    ∑ p ∈ (𝒧 0 N).filter 𝔄, (N : ℝ) * (𝒝 p / (p : ℝ)) ≤
        ∑ d ∈ 𝒧 0 N, 2 * (vonMangoldt d * ((N / d : ℕ) : ℝ)) := by
      refine (𝒥 (fun p hp => ?_)).trans
        (𝒢 (𝓖 _ _) (fun d _ _ =>
          mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg (𝒨 _))))
      obtain ⟨hpd, hprime⟩ := 𝒜.mp hp
      rw [← mul_div_assoc, mul_comm (N : ℝ), mul_div_assoc, ← vonMangoldt_apply_prime hprime]
      have h := mul_le_mul_of_nonneg_left
        (cast_div_lower_bound hprime.pos (𝒦.mp hpd).2) (vonMangoldt_nonneg (n := p))
      simpa only [mul_left_comm (vonMangoldt p) 2] using h
    _ = 2 * ∑ n ∈ 𝒧 0 N, 𝒝 n := by rw [← 𝒩, he]
    _ ≤ (N : ℝ) * (2 * 𝒝 N) := by
      have h := 𝒥 (s := 𝒧 0 N) (g := fun _ => 𝒝 N)
        (fun n hn => 𝓇 (𝒪.mpr (𝒦.mp hn).1)
          (𝓁.mpr (𝒦.mp hn).2))
      simp only [𝒳, Nat.card_Ioc, 𝕦, nsmul_eq_mul] at h
      linarith

lemma powerset_weighted_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w L : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∑ t ∈ S.powerset, (∏ i ∈ t, w i) * (∑ i ∈ t, L i) =
      (∏ i ∈ S, (1 + w i)) * ∑ i ∈ S, w i * L i / (1 + w i) := by
  induction S using 𝖖 with
  | empty => simp
  | insert a S ha ih =>
    rw [𝕹 ha, 𝓂 ha, 𝓽 ha]
    have hins : ∀ t ∈ S.powerset,
        (∏ i ∈ insert a t, w i) * (∑ i ∈ insert a t, L i) =
          w a * ((∏ i ∈ t, w i) * (∑ i ∈ t, L i)) + w a * L a * (∏ i ∈ t, w i) := by
      intro t ht
      have hat : a ∉ t := fun h => ha (𝓎.mp ht h)
      rw [𝓂 hat, 𝓽 hat]
      ring
    rw [𝒠 rfl hins, 𝓫, ← 𝒩, ← 𝒩,
      ih (fun i hi => hw i (𝓿 hi)), ← 𝓷]
    have hn : 1 + w a ≠ 0 := by linarith [hw a (𝓬 a S)]
    have hcancel : (1 + w a) * (w a * L a / (1 + w a)) = w a * L a := by
      field_simp
    conv_rhs =>
      rw [mul_comm (1 + w a) (∏ i ∈ S, (1 + w i)), mul_assoc, mul_add, hcancel]
    ring

lemma sqfreeTotient_prod_primes {W : ℕ} {s : Finset ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hW : ∀ p ∈ s, ¬ p ∣ W) :
    sqfreeTotient W (∏ p ∈ s, p) = ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := by
  rw [(sqfreeTotient_mult W).map_prod_of_prime s hprime]
  exact 𝒯 rfl (fun p hp => by
    rw [sqfreeTotient_prime W (hprime p hp), if_neg (hW p hp)])

lemma sum_small_products_le {W : ℕ} {T : Finset ℕ}
    (hp : ∀ p ∈ T, p.Prime) (hc : ∀ p ∈ T, ¬ p ∣ W) {x : ℝ} :
    ∑ s ∈ T.powerset.filter (fun s : Finset ℕ => (∏ p ∈ s, (p : ℝ)) ≤ x),
        ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ ≤
      ∑ d ∈ 𝒧 0 ⌊x⌋₊, sqfreeTotient W d := by
  classical
  let S := T.powerset.filter (fun s : Finset ℕ => (∏ p ∈ s, (p : ℝ)) ≤ x)
  let g : Finset ℕ → ℕ := fun s => ∏ p ∈ s, p
  have hprime : ∀ s ∈ S, ∀ p ∈ s, p.Prime :=
    fun s hs p hps => hp p (𝓎.mp (𝒜.mp hs).1 hps)
  have hg : 𝕞 g S := by
    intro s hs t ht he
    simpa only [g, 𝓊 (hprime s hs), 𝓊 (hprime t ht)]
      using congrArg Nat.primeFactors he
  have hsub : S.image g ⊆ 𝒧 0 ⌊x⌋₊ := by
    intro a ha
    rcases 𝓰.mp ha with ⟨s, hs, rfl⟩
    refine 𝒦.mpr ⟨𝓋 (fun p hp => (hprime s hs p hp).pos), 𝔕 ?_⟩
    rw [show g s = ∏ p ∈ s, p from rfl, 𝓓]
    exact (𝒜.mp hs).2
  calc
    _ = ∑ s ∈ S, sqfreeTotient W (g s) := by
      refine 𝒠 rfl (fun s hs => ?_)
      exact (sqfreeTotient_prod_primes (hprime s hs) (fun p hp =>
        hc p (𝓎.mp (𝒜.mp hs).1 hp))).symm
    _ = ∑ a ∈ S.image g, sqfreeTotient W a := (𝔒 hg).symm
    _ ≤ _ := 𝒢 hsub (fun n _ _ => by
      change 0 ≤ if Squarefree n ∧ n.Coprime W then (n.totient : ℝ)⁻¹ else 0
      split <;> positivity)

lemma sifted_euler_product_le {W : ℕ} (hW : 0 < W) :
    ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R →
      ∏ p ∈ ((𝒧 0 ⌊R⌋₊).filter fun p => p.Prime ∧ ¬ p ∣ W),
          (1 + ((p : ℝ) - 1)⁻¹) ≤
        8 * ((W.totient : ℝ) / W) * 𝒝 R + C := by
  classical
  obtain ⟨C, hC⟩ := sum_inv_totient_asymp hW
  refine ⟨2 * C, fun R hR => ?_⟩
  let T := (𝒧 0 ⌊R⌋₊).filter fun p => p.Prime ∧ ¬ p ∣ W
  let w : ℕ → ℝ := fun p => ((p : ℝ) - 1)⁻¹
  let A := ∏ p ∈ T, (1 + w p)
  let weight : Finset ℕ → ℝ := fun s => ∏ p ∈ s, w p
  let value : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (p : ℝ)
  have hp : ∀ p ∈ T, p.Prime := fun p hp => (𝒜.mp hp).2.1
  have hc : ∀ p ∈ T, ¬ p ∣ W := fun p hp => (𝒜.mp hp).2.2
  have hw : ∀ p ∈ T, 0 ≤ w p := by
    intro p h
    have h' : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    exact inv_nonneg.mpr (by linarith)
  have hA : 0 ≤ A := 𝒷 (fun p h => by linarith [hw p h])
  have hAeq : ∑ s ∈ T.powerset, weight s = A := (𝓷 T).symm
  have hm : ∑ s ∈ T.powerset, weight s * 𝒝 (value s) =
      A * ∑ p ∈ T, 𝒝 p / (p : ℝ) := by
    calc
      _ = ∑ s ∈ T.powerset, weight s * (∑ p ∈ s, 𝒝 p) := by
        refine 𝒠 rfl (fun s hs => ?_)
        rw [ē (fun p h => 𝓏.mpr
          (hp p (𝓎.mp hs h)).ne_zero)]
      _ = A * ∑ p ∈ T, w p * 𝒝 p / (1 + w p) :=
        powerset_weighted_sum T w (fun p => 𝒝 p) hw
      _ = _ := by
        congr 1
        refine 𝒠 rfl (fun p h => ?_)
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
        change ((p : ℝ) - 1)⁻¹ * 𝒝 p / (1 + ((p : ℝ) - 1)⁻¹) = _
        have he : 1 + ((p : ℝ) - 1)⁻¹ = p / ((p : ℝ) - 1) := by
          field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
          ring
        rw [he]
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  have hlog : 0 < 𝒝 R := 𝔇 (by linarith)
  have hprimeSum : ∑ p ∈ T, 𝒝 p / (p : ℝ) ≤ 2 * 𝒝 R := by
    have hN1 : 1 ≤ ⌊R⌋₊ := 𝔕 (by norm_num; linarith)
    have hs : T ⊆ (𝒧 0 ⌊R⌋₊).filter 𝔄 :=
      fun p h => 𝒜.mpr ⟨𝓠 p h, hp p h⟩
    exact (𝒢 hs (fun p _ _ =>
      div_nonneg (𝓆 p) (𝒨 _))).trans
      ((sum_prime_log_over_prime_le ⌊R⌋₊ hN1).trans (mul_le_mul_of_nonneg_left
        (𝓇 (𝒪.mpr hN1) (𝓯 (by linarith))) (by norm_num)))
  let bad := T.powerset.filter (fun s => ¬ value s ≤ R ^ 4)
  have hbad : ∑ s ∈ bad, weight s ≤ A / 2 := by
    have hh : (4 * 𝒝 R) * ∑ s ∈ bad, weight s ≤ A * (2 * 𝒝 R) := by
      rw [𝒩]
      calc
        _ ≤ ∑ s ∈ bad, weight s * 𝒝 (value s) := by
          refine 𝒥 (fun s hs => ?_)
          obtain ⟨hS, hlt⟩ := 𝒜.mp hs
          have hlt' := lt_of_not_ge hlt
          have hpow : 0 < R ^ (4 : ℕ) := by positivity
          have hle := 𝓇 hpow hlt'.le
          rw [𝔲] at hle
          rw [mul_comm (4 * 𝒝 R)]
          exact mul_le_mul_of_nonneg_left hle
            (𝒷 (fun p hp => hw p (𝓎.mp hS hp)))
        _ ≤ ∑ s ∈ T.powerset, weight s * 𝒝 (value s) := by
          refine 𝒢 (𝓖 _ _) (fun s hs _ => ?_)
          have hsT := 𝓎.mp hs
          refine mul_nonneg (𝒷 (fun p hp => hw p (hsT hp))) (𝓥 ?_)
          exact 𝕇 (fun p h => by exact_mod_cast (hp p (hsT h)).one_le)
        _ ≤ _ := hm.trans_le (mul_le_mul_of_nonneg_left hprimeSum hA)
    apply le_of_mul_le_mul_left (a := 4 * 𝒝 R) _ (by positivity)
    calc _ ≤ _ := hh
         _ = _ := by ring
  have hsplit : (∑ s ∈ T.powerset.filter (fun s => value s ≤ R ^ 4), weight s) +
      (∑ s ∈ bad, weight s) = A := by
    rw [show bad = T.powerset.filter (fun s => ¬ value s ≤ R ^ 4) from rfl, 𝔋, hAeq]
  have hpow : (1 : ℝ) ≤ R ^ (4 : ℕ) := one_le_pow₀ (by linarith)
  have hsmall := sum_small_products_le (W := W) (x := R ^ 4) hp hc
  change (∑ s ∈ T.powerset.filter (fun s => value s ≤ R ^ 4), weight s) ≤ _ at hsmall
  have hmain := (abs_le.mp (hC (R ^ (4 : ℕ)) hpow)).2
  rw [𝔲] at hmain
  change A ≤ _
  linarith only [hbad, hsplit, hsmall, hmain]

/- ### Module 4: Comparing local sieve kernels -/

lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤
      (∏ i ∈ s, (|g i| + |f i - g i|)) - ∏ i ∈ s, |g i| := by
  classical
  induction s using 𝕘 with
  | empty => simp
  | insert a s ha ih =>
    rw [𝓂 ha, 𝓂 ha, 𝓂 ha, 𝓂 ha]
    let D := (∏ i ∈ s, (|g i| + |f i - g i|)) - ∏ i ∈ s, |g i|
    have hD : 0 ≤ D := (abs_nonneg _).trans ih
    have ha' : |f a| ≤ |g a| + |f a - g a| := by
      have h := abs_add_le (g a) (f a - g a)
      rwa [show g a + (f a - g a) = f a by ring] at h
    have hcalc : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) + (f a - g a) * (∏ i ∈ s, g i) := by ring
    rw [hcalc]
    calc
      _ ≤ |f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)| +
          |(f a - g a) * (∏ i ∈ s, g i)| := abs_add_le _ _
      _ ≤ (|g a| + |f a - g a|) * D + |f a - g a| * (∏ i ∈ s, |g i|) := by
        rw [abs_mul, abs_mul, 𝕚]
        exact add_le_add (mul_le_mul ha' ih (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))) le_rfl
      _ = _ := by unfold D; ring

lemma prod_add_sub_prod_le {ι : Type*} (s : Finset ι) (b δ : ι → ℝ)
    (hb : ∀ i ∈ s, 1 ≤ b i) (hδ : ∀ i ∈ s, 0 ≤ δ i) :
    (∏ i ∈ s, (b i + δ i)) - ∏ i ∈ s, b i ≤
      (∏ i ∈ s, b i) * (𝓭 (∑ i ∈ s, δ i) - 1) := by
  apply sub_le_iff_le_add.mpr
  rw [mul_sub, mul_one, sub_add_cancel, 𝕥, ← 𝒺]
  refine 𝓍 (fun i hi => by linarith [hb i hi, hδ i hi]) (fun i hi => ?_)
  calc
    b i + δ i ≤ b i * (1 + δ i) := by nlinarith [mul_nonneg (sub_nonneg.mpr (hb i hi)) (hδ i hi)]
    _ ≤ b i * 𝓭 (δ i) := mul_le_mul_of_nonneg_left
      (by simpa [add_comm] using 𝕎 (δ i)) (by linarith [hb i hi])

lemma abs_sum_kernel_difference_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (f g : ∀ i, α i → ℝ)
    (w : (∀ i, α i) → ℝ) (C : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ a, |w a| ≤ C)
    (b δ : ι → ℝ) (hb : ∀ i, b i = ∑ a : α i, |g i a|)
    (hδ : ∀ i, δ i = ∑ a : α i, |f i a - g i a|) (hb₁ : ∀ i, 1 ≤ b i) :
    |(∑ a : ∀ i, α i, w a * ∏ i, f i (a i)) -
      ∑ a : ∀ i, α i, w a * ∏ i, g i (a i)| ≤
      C * (∏ i, b i) * (𝓭 (∑ i, δ i) - 1) := by
  classical
  let u : (∀ i, α i) → ℝ := fun a =>
    (∏ i, (|g i (a i)| + |f i (a i) - g i (a i)|)) - ∏ i, |g i (a i)|
  have hu : ∀ a, |(∏ i, f i (a i)) - ∏ i, g i (a i)| ≤ u a :=
    fun a => abs_prod_sub_prod_le 𝒞 (fun i => f i (a i)) (fun i => g i (a i))
  have htail : ∑ a : ∀ i, α i, u a ≤ (∏ i, b i) * (𝓭 (∑ i, δ i) - 1) := by
    simp only [u, 𝒽]
    rw [← 𝓗 (fun i (a : α i) => |g i a| + |f i a - g i a|),
      ← 𝓗 (fun i (a : α i) => |g i a|)]
    simp only [𝓫, ← hb, ← hδ]
    exact prod_add_sub_prod_le _ _ _ (fun i _ => hb₁ i)
      (fun i _ => hδ i ▸ 𝒵 (fun _ _ => abs_nonneg _))
  rw [← 𝒽]
  calc
    _ ≤ ∑ a : ∀ i, α i, |w a * (∏ i, f i (a i)) - w a * (∏ i, g i (a i))| := 𝓛 _ _
    _ ≤ ∑ a : ∀ i, α i, C * u a := by
      refine 𝒥 (fun a _ => ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hC a) (hu a) (abs_nonneg _) hC₀
    _ ≤ _ := by rw [← 𝒩, mul_assoc]; exact mul_le_mul_of_nonneg_left htail hC₀

lemma inv_square_tail_le (D n : ℕ) (hD : 0 < D) :
    ∑ j ∈ 𝒣 n, ((D + j + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ (D : ℝ)⁻¹ := by
  have hstrong : ∑ j ∈ 𝒣 n, ((D + j + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤
      (D : ℝ)⁻¹ - ((D + n : ℕ) : ℝ)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [𝔉]
      have ha : (0 : ℝ) < ((D + n : ℕ) : ℝ) := by positivity
      have hb : (0 : ℝ) < ((D + n + 1 : ℕ) : ℝ) := by positivity
      have he : ((D + n : ℕ) : ℝ)⁻¹ - ((D + n + 1 : ℕ) : ℝ)⁻¹ =
          ((D + n : ℕ) : ℝ)⁻¹ * ((D + n + 1 : ℕ) : ℝ)⁻¹ := by
        field_simp
        push_cast
        ring
      have hmono : ((D + n + 1 : ℕ) : ℝ)⁻¹ ≤ ((D + n : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ ha (𝓁.mpr (𝕉 _))
      have hstep := mul_le_mul_of_nonneg_right hmono (inv_nonneg.mpr hb.le)
      rw [← he, ← sq] at hstep
      rw [show D + (n + 1) = D + n + 1 by omega]
      exact (add_le_add ih hstep).trans_eq (by ring)
  exact hstrong.trans (sub_le_self _ (inv_nonneg.mpr (𝒨 _)))

def sieveMask {ι : Type*} [DecidableEq ι] (m : Option ι) (a : Finset ι) : Finset ι :=
  m.elim a (fun i => a.erase i)

lemma sieveMask_subset {ι : Type*} [DecidableEq ι] (m : Option ι) (a : Finset ι) :
    sieveMask m a ⊆ a := by
  cases m with
  | none => exact 𝔨
  | some i => exact 𝖘 _ _


noncomputable def sieveDiagonal {ι : Type*} [DecidableEq ι]
    (w : ℝ) (m : Option ι) (ab : Finset ι × Finset ι) : ℝ :=
  if sieveMask m ab.1 = sieveMask m ab.2 then
    w ^ (ab.1.card + ab.2.card - (sieveMask m ab.1).card)
  else 0


lemma sieveDiagonal_nonneg {ι : Type*} [DecidableEq ι] {w : ℝ} (hw : 0 ≤ w)
    (m : Option ι) (ab : Finset ι × Finset ι) : 0 ≤ sieveDiagonal w m ab := by
  unfold sieveDiagonal
  split
  · exact pow_nonneg hw _
  · exact le_rfl

lemma sum_pow_card_finset {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℝ) :
    (∑ a : Finset ι, w ^ a.card) = (1 + w) ^ 𝒬 ι := by
  calc
    _ = ∑ a ∈ (𝒞 : Finset ι).powerset, ∏ _i ∈ a, w := by
      simp only [𝔶, 𝓌]
    _ = ∏ _i : ι, (1 + w) := (𝓷 _).symm
    _ = _ := by rw [𝓌, 𝓱]

lemma erased_eq_iff {ι : Type*} [DecidableEq ι] (i : ι) (a b : Finset ι) :
    b.erase i = a.erase i ↔ b = a.erase i ∨ b = insert i (a.erase i) := by
  constructor
  · intro h
    by_cases hi : i ∈ b
    · right
      rw [← h, 𝖕 hi]
    · left
      simpa only [𝓚 hi] using h
  · rintro (h | h)
    · rw [h, 𝖙]
    · rw [h, 𝕀 (𝔿 _ _)]

lemma sieveDiagonal_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (m : Option ι) (a : Finset ι) :
    (∑ b : Finset ι, sieveDiagonal w m (a, b)) =
      w ^ a.card * m.elim 1 (fun _ => 1 + w) := by
  classical
  cases m with
  | none =>
    simp only [𝓘, mul_one]
    rw [𝓔 a]
    · simp [sieveDiagonal, sieveMask]
    · intro b _ hb
      exact if_neg (Ne.symm hb)
    · simp
  | some i =>
    let a₀ := a.erase i
    let a₁ := insert i a₀
    have h₀ : i ∉ a₀ := 𝔿 _ _
    have h₁ : i ∈ a₁ := 𝓬 _ _
    have hne : a₀ ≠ a₁ := fun he => h₀ (he.symm ▸ h₁)
    have he₀ : a₀.erase i = a₀ := 𝓚 h₀
    have he₁ : a₁.erase i = a₀ := 𝕀 h₀
    have hcard : a₁.card = a₀.card + 1 := 𝔞 h₀
    rw [← 𝓼 (s₁ := {a₀, a₁}) (s₂ := 𝒞) (𝓸 _)]
    · rw [𝓽 (by simpa using hne), 𝔴]
      change (if a₀ = a₀.erase i then w ^ (a.card + a₀.card - a₀.card) else 0) +
        (if a₀ = a₁.erase i then w ^ (a.card + a₁.card - a₀.card) else 0) =
        w ^ a.card * (1 + w)
      rw [if_pos he₀.symm, if_pos he₁.symm, hcard,
        show a.card + (a₀.card + 1) - a₀.card = a.card + 1 by omega,
        Nat.add_sub_cancel, pow_succ, mul_add, mul_one]
    · intro b _ hb
      apply if_neg
      intro h
      have he : b.erase i = a.erase i := h.symm
      exact hb (by simpa [a₀, a₁] using (erased_eq_iff i a b).mp he)

lemma sieveDiagonal_mass {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℝ} (hw : 0 ≤ w)
    (m : Option ι) :
    (∑ ab : Finset ι × Finset ι, |sieveDiagonal w m ab|) =
      (1 + w) ^ (𝒬 ι + m.elim 0 (fun _ => 1)) := by
  simp only [abs_of_nonneg (sieveDiagonal_nonneg hw _ _), 𝓒,
    sieveDiagonal_inner, ← 𝒻, sum_pow_card_finset]
  cases m <;> simp [pow_succ]


lemma sum_inv_square_Ioc_le (D N : ℕ) (hD : 0 < D) :
    (∑ j ∈ 𝒧 D N, ((j : ℝ)⁻¹) ^ 2) ≤ (D : ℝ)⁻¹ := by
  have he : (∑ j ∈ 𝒧 D N, ((j : ℝ)⁻¹) ^ 2) =
      ∑ j ∈ 𝒣 (N - D), (((D + j + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
    symm
    refine 𝔁 (fun j => D + j + 1) (fun j => j - (D + 1)) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := 𝒭.mp hj
      exact 𝒦.mpr ⟨by omega, by omega⟩
    · intro j hj
      obtain ⟨hl, hu⟩ := 𝒦.mp hj
      exact 𝒭.mpr (by omega)
    · intro j _
      omega
    · intro j hj
      obtain ⟨hl, _⟩ := 𝒦.mp hj
      omega
    · intro _ _
      rfl
  rw [he]
  exact inv_square_tail_le D (N - D) hD

noncomputable def siftedPrimes (W : ℕ) (R : ℝ) : Finset ℕ :=
  (𝒧 0 ⌊R⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ W)

lemma siftedPrimes_prime {W : ℕ} {R : ℝ} {p : ℕ} (hp : p ∈ siftedPrimes W R) :
    p.Prime := (𝒜.mp hp).2.1

lemma siftedPrimes_not_dvd {W : ℕ} {R : ℝ} {p : ℕ} (hp : p ∈ siftedPrimes W R) :
    ¬ p ∣ W := (𝒜.mp hp).2.2

noncomputable def localPrimeWeight (p : ℕ) : ℝ := ((p : ℝ) - 1)⁻¹

lemma localPrimeWeight_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ localPrimeWeight p := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact inv_nonneg.mpr (by linarith)

lemma siftedPrime_square_tail {D W : ℕ} (hD : 0 < D)
    (hW : ∀ p ≤ D, p.Prime → p ∣ W) (R : ℝ) :
    ∑ p ∈ siftedPrimes W R, (localPrimeWeight p) ^ 2 ≤ 4 / (D : ℝ) := by
  have hsub : siftedPrimes W R ⊆ 𝒧 D ⌊R⌋₊ := by
    intro p hp
    have hbound : D < p := lt_of_not_ge (fun h => siftedPrimes_not_dvd hp (hW p h (siftedPrimes_prime hp)))
    exact 𝒦.mpr ⟨hbound, (𝒦.mp (𝓠 p hp)).2⟩
  have hpoint : ∀ p ∈ siftedPrimes W R, (localPrimeWeight p) ^ 2 ≤ 4 * ((p : ℝ)⁻¹) ^ 2 := by
    intro p hp
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (siftedPrimes_prime hp).two_le
    have hp₀ : (0 : ℝ) < p := by linarith
    have hle : localPrimeWeight p ≤ 2 * (p : ℝ)⁻¹ := by
      unfold localPrimeWeight
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) hp₀, one_mul]
      linarith
    have hs := pow_le_pow_left₀ (localPrimeWeight_nonneg (siftedPrimes_prime hp)) hle 2
    exact hs.trans_eq (by ring)
  calc
    _ ≤ ∑ p ∈ siftedPrimes W R, 4 * ((p : ℝ)⁻¹) ^ 2 := 𝒥 hpoint
    _ ≤ ∑ p ∈ 𝒧 D ⌊R⌋₊, 4 * ((p : ℝ)⁻¹) ^ 2 := 𝒢 hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← 𝒩, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sum_inv_square_Ioc_le D ⌊R⌋₊ hD) (by norm_num)



noncomputable def sieveKernelGen {ι : Type*} [DecidableEq ι]
    (p q : ℝ) (m : Option ι) (ab : Finset ι × Finset ι) : ℝ :=
  if ab.1.card ≤ 1 ∧ ab.2.card ≤ 1 then
    let a := sieveMask m ab.1
    let b := sieveMask m ab.2
    ((p - 1)⁻¹) ^ (ab.1.card + ab.2.card) *
      (1 + (p ^ 2 * (a ∩ b).card - p * (a.card + b.card : ℕ)) / q)
  else 0

lemma sieveKernelGen_sub_diagonal_le {ι : Type*} [DecidableEq ι]
    {p q : ℝ} (hp : 5 ≤ p) (hqlo : p - 2 ≤ q) (hqhi : q ≤ p)
    (m : Option ι) (ab : Finset ι × Finset ι) :
    |sieveKernelGen p q m ab - sieveDiagonal ((p - 1)⁻¹) m ab| ≤
      3 * (((p - 1)⁻¹) ^ (2 : ℕ)) := by
  obtain ⟨a, b⟩ := ab
  let w := (p - 1)⁻¹
  let a' := sieveMask m a
  let b' := sieveMask m b
  have hq : 0 < q := by linarith
  have hw₀ : 0 < w := inv_pos.mpr (by linarith)
  have hw₁ : w ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have ha : a'.card ≤ a.card := 𝒿 (sieveMask_subset _ _)
  have hb : b'.card ≤ b.card := 𝒿 (sieveMask_subset _ _)
  have hia : (a' ∩ b').card ≤ a'.card := 𝒿 𝔧
  have hib : (a' ∩ b').card ≤ b'.card := 𝒿 𝔦
  have hsquare : 0 ≤ w ^ 2 := sq_nonneg w
  change |(if a.card ≤ 1 ∧ b.card ≤ 1 then
      w ^ (a.card + b.card) *
        (1 + (p ^ 2 * (a' ∩ b').card - p * (a'.card + b'.card : ℕ)) / q)
      else 0) -
    (if a' = b' then w ^ (a.card + b.card - a'.card) else 0)| ≤ 3 * w ^ 2
  by_cases hvalid : a.card ≤ 1 ∧ b.card ≤ 1
  · rw [if_pos hvalid]
    obtain hzero | hone | htwo : a'.card + b'.card = 0 ∨ a'.card + b'.card = 1 ∨
        a'.card + b'.card = 2 := by omega
    · have ha₀ : a'.card = 0 := by omega
      have hb₀ : b'.card = 0 := by omega
      have he : a' = b' := (𝕁.mp ha₀).trans (𝕁.mp hb₀).symm
      have hi : (a' ∩ b').card = 0 := by omega
      rw [hzero, hi, if_pos he, ha₀]
      simp only [𝔯, mul_zero, sub_self, zero_div, add_zero, mul_one, 𝕦, abs_zero]
      linarith only [hsquare]
    · have hi : (a' ∩ b').card = 0 := by omega
      have he : a' ≠ b' := by intro he; rw [he] at hone; omega
      simp only [hone, hi, 𝓜, 𝔯, mul_zero, mul_one, zero_sub,
        if_neg he, sub_zero, abs_mul, abs_of_pos (pow_pos hw₀ _)]
      have hcoef : |1 + -p / q| ≤ 3 * w := by
        have heq : 1 + -p / q = -((p - q) / q) := by field_simp [hq.ne']; ring
        rw [heq, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hq.le)]
        unfold w
        rw [div_le_iff₀ hq]
        have h1 : 3 * (p - 1)⁻¹ * q = 3 * q / (p - 1) := by ring
        rw [h1, le_div_iff₀ (show 0 < p - 1 by linarith)]
        nlinarith [hqlo, hqhi, hp]
      have hexp : 2 ≤ a.card + b.card + 1 := by omega
      calc
        _ ≤ w ^ (a.card + b.card) * (3 * w) := mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = 3 * w ^ (a.card + b.card + 1) := by rw [pow_succ]; ring
        _ ≤ 3 * w ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw₀.le hw₁ hexp) (by norm_num)
    · have ha₁ : a'.card = 1 := by omega
      have hb₁ : b'.card = 1 := by omega
      have hab : a.card + b.card = 2 := by omega
      rw [htwo, hab, ha₁]
      norm_num only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat]
      by_cases he : a' = b'
      · have hi : (a' ∩ b').card = 1 := by rw [he, 𝖔, hb₁]
        rw [if_pos he, hi, 𝓜, mul_one]
        have hwi : w ^ 2 * (p - 1) = w := by
          unfold w
          field_simp [show p - 1 ≠ 0 by linarith]
        have heq : w ^ 2 * (1 + (p ^ 2 - p * 2) / q) - w =
            w ^ 2 * ((p - 2) * (p - q) / q) := by
          unfold w
          field_simp [show p - 1 ≠ 0 by linarith, hq.ne']
          ring
        rw [heq, abs_mul, abs_of_nonneg hsquare]
        have hcoef : |(p - 2) * (p - q) / q| ≤ 3 := by
          rw [abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) hq.le),
            div_le_iff₀ hq]
          nlinarith [hqlo, hqhi, hp]
        exact (mul_le_mul_of_nonneg_left hcoef hsquare).trans_eq (mul_comm _ _)
      · have hi : (a' ∩ b').card = 0 := by
          by_contra h
          have hi₁ : (a' ∩ b').card = 1 := by omega
          exact he ((𝓲 𝔧 (by omega :
            a'.card ≤ (a' ∩ b').card)).symm.trans
            (𝓲 𝔦 (by omega :
              b'.card ≤ (a' ∩ b').card)))
        rw [if_neg he, hi, 𝔯, mul_zero, zero_sub, sub_zero, abs_mul, abs_of_nonneg hsquare]
        have hcoef : |1 + -(p * 2) / q| ≤ 3 := by
          rw [abs_le]
          constructor
          · have h1 : p * 2 / q ≤ 4 := (div_le_iff₀ hq).mpr (by nlinarith [hqlo, hp])
            rw [neg_div]; linarith
          · have h2 : 0 ≤ p * 2 / q := by positivity
            rw [neg_div]; linarith
        exact (mul_le_mul_of_nonneg_left hcoef hsquare).trans_eq (mul_comm _ _)
  · rw [if_neg hvalid]
    by_cases he : a' = b'
    · have hexp : 2 ≤ a.card + b.card - a'.card := by
        rw [← he] at hb
        omega
      rw [if_pos he, zero_sub, abs_neg, abs_of_pos (pow_pos hw₀ _)]
      exact (pow_le_pow_of_le_one hw₀.le hw₁ hexp).trans (by linarith)
    · rw [if_neg he, sub_zero, abs_zero]
      positivity

lemma sieveKernelGen_local_mass_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ℝ} (hp : 5 ≤ p) (hqlo : p - 2 ≤ q) (hqhi : q ≤ p) (m : Option ι) :
    (∑ ab : Finset ι × Finset ι, |sieveKernelGen p q m ab - sieveDiagonal ((p - 1)⁻¹) m ab|) ≤
      3 * ((𝒬 (Finset ι × Finset ι) : ℕ) : ℝ) * ((p - 1)⁻¹) ^ (2 : ℕ) := by
  calc
    _ ≤ ∑ _ab : Finset ι × Finset ι, 3 * ((p - 1)⁻¹) ^ (2 : ℕ) :=
      𝒥 (fun ab _ => sieveKernelGen_sub_diagonal_le hp hqlo hqhi m ab)
    _ = _ := by rw [𝒳, 𝓱, nsmul_eq_mul]; ring

lemma global_sieve_kernel_difference_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D W : ℕ} (hD : 5 ≤ D) (hW : ∀ p ≤ D, p.Prime → p ∣ W) (R : ℝ) (m : Option ι)
    (q : ℕ → ℝ) (hq : ∀ p ∈ siftedPrimes W R, (p : ℝ) - 2 ≤ q p ∧ q p ≤ (p : ℝ))
    (v : (siftedPrimes W R → Finset ι × Finset ι) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ a, |v a| ≤ C) :
    |(∑ a : siftedPrimes W R → Finset ι × Finset ι,
        v a * ∏ p : siftedPrimes W R, sieveKernelGen (p : ℕ) (q p) m (a p)) -
      ∑ a : siftedPrimes W R → Finset ι × Finset ι,
        v a * ∏ p : siftedPrimes W R, sieveDiagonal (localPrimeWeight p) m (a p)| ≤
    C * (∏ p ∈ siftedPrimes W R, (1 + localPrimeWeight p)) ^ (𝒬 ι + m.elim 0 (fun _ => 1)) *
      (𝓭 (12 * (𝒬 (Finset ι × Finset ι) : ℝ) / D) - 1) := by
  classical
  let T := siftedPrimes W R
  let K : ℝ := 𝒬 (Finset ι × Finset ι)
  let n := 𝒬 ι + m.elim 0 (fun _ => 1)
  let b : T → ℝ := fun p => (1 + localPrimeWeight p) ^ n
  let δ : T → ℝ := fun p => ∑ ab : Finset ι × Finset ι,
    |sieveKernelGen (p : ℕ) (q p) m ab - sieveDiagonal (localPrimeWeight p) m ab|
  have hb : ∀ p : T, 1 ≤ b p := fun p => one_le_pow₀
    (by linarith [localPrimeWeight_nonneg (siftedPrimes_prime p.2)])
  have h := abs_sum_kernel_difference_le (ι := T) (α := fun _ => Finset ι × Finset ι)
    (fun p => sieveKernelGen (p : ℕ) (q p) m) (fun p => sieveDiagonal (localPrimeWeight p) m)
    v C hC hv b δ (fun p => (sieveDiagonal_mass
      (localPrimeWeight_nonneg (siftedPrimes_prime p.2)) m).symm) (fun _ => rfl) hb
  have hδ : ∑ p : T, δ p ≤ 12 * K / (D : ℝ) := by
    calc
      _ ≤ ∑ p : T, (3 * K) * (localPrimeWeight p) ^ 2 := by
        refine 𝒥 (fun p _ => ?_)
        have hprime := siftedPrimes_prime p.2
        have hdvd := siftedPrimes_not_dvd p.2
        have hgt : D < (p : ℕ) := lt_of_not_ge (fun he => hdvd (hW p he hprime))
        have hp5 : 5 ≤ (p : ℕ) := by omega
        exact sieveKernelGen_local_mass_bound (by exact_mod_cast hp5) (hq p p.2).1 (hq p p.2).2 m
      _ = 3 * K * ∑ p ∈ T, (localPrimeWeight p) ^ 2 := by
        rw [← 𝒩]
        exact congrArg (fun x : ℝ => 3 * K * x)
          (𝕅 T (fun _ => Iff.rfl) (fun p => (localPrimeWeight p) ^ 2)).symm
      _ ≤ 3 * K * (4 / (D : ℝ)) := mul_le_mul_of_nonneg_left
        (siftedPrime_square_tail (by omega) hW R) (mul_nonneg (by norm_num) (𝒨 _))
      _ = _ := by ring
  have he : (∏ p : T, b p) = (∏ p ∈ T, (1 + localPrimeWeight p)) ^ n := by
    rw [← 𝓡]
    exact (𝔾 T (fun _ => Iff.rfl) (fun p => (1 + localPrimeWeight p) ^ n)).symm
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (𝕟.mpr hδ) 1)
    (mul_nonneg hC (pow_nonneg (𝒷 (fun p hp =>
      by linarith [localPrimeWeight_nonneg (siftedPrimes_prime hp)])) _)))


noncomputable def boxUpper {L : ℕ} (R : ℝ) (j : Fin L) : ℝ :=
  R ^ (((j.val + 1 : ℕ) : ℝ) / L)

noncomputable def boxLower {L : ℕ} (R : ℝ) (j : Fin L) : ℝ :=
  R ^ ((j.val : ℝ) / L)

noncomputable def logBox {L : ℕ} (R : ℝ) (j : Fin L) : Finset ℕ := 𝒧 (if j.val = 0 then 0 else ⌊boxLower R j⌋₊) ⌊boxUpper R j⌋₊

lemma boxLower_le_upper {L : ℕ} {R : ℝ} (hR : 1 ≤ R) (j : Fin L) :
    boxLower R j ≤ boxUpper R j := by
  unfold boxLower boxUpper
  exact 𝒱 hR (div_le_div_of_nonneg_right
    (by exact_mod_cast 𝕉 j.val) (𝒨 L))

lemma boxUpper_le_R {L : ℕ} {R : ℝ} (hR : 1 ≤ R) (j : Fin L) :
    boxUpper R j ≤ R := by
  unfold boxUpper
  conv_rhs => rw [← 𝔀 R]
  exact 𝒱 hR ((div_le_one₀ (𝒪.mpr
    (𝔗 j.isLt))).mpr (by exact_mod_cast 𝕛 j.isLt))

lemma logBox_subset {L : ℕ} {R : ℝ} (hR : 1 ≤ R) (j : Fin L) :
    logBox R j ⊆ 𝒧 0 ⌊R⌋₊ := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := 𝒦.mp hn
  exact 𝒦.mpr ⟨(𝕫 _).trans_lt hlo,
    hhi.trans (𝓻 (boxUpper_le_R hR j))⟩

lemma logBox_disjoint {L : ℕ} {R : ℝ} (hR : 1 ≤ R) {i j : Fin L} (hij : i ≠ j) :
    Disjoint (logBox R i) (logBox R j) := by
  suffices H : ∀ a b : Fin L, a < b → Disjoint (logBox R a) (logBox R b) by
    obtain h | h := lt_or_gt_of_ne hij
    · exact H _ _ h
    · exact (H _ _ h).symm
  intro a b h
  have hab : a.val < b.val := h
  have hb : b.val ≠ 0 := by omega
  unfold logBox
  rw [if_neg hb]
  apply 𝔛
  apply 𝓻
  exact 𝒱 hR (div_le_div_of_nonneg_right
    (by exact_mod_cast 𝕛 hab) (𝒨 L))

lemma logBox_product_le {ι : Type*} [Fintype ι] {L : ℕ} (hL : 0 < L)
    {R : ℝ} (hR : 1 ≤ R) {a : ι → Fin L} {n : ι → ℕ}
    (ha : ∑ i, ((a i).val + 1) ≤ L) (hn : ∀ i, n i ∈ logBox R (a i)) :
    (∏ i, (n i : ℝ)) ≤ R := by
  have hR₀ : 0 < R := by linarith
  have hexp : (∑ i, (((a i).val + 1 : ℕ) : ℝ) / (L : ℝ)) ≤ 1 := by
    rw [← 𝕾, div_le_one₀ (𝒪.mpr hL), ← 𝕨]
    exact_mod_cast ha
  calc
    _ ≤ ∏ i, boxUpper R (a i) := by
      refine 𝓍 (fun i _ => 𝒨 _) (fun i _ => ?_)
      exact (𝓁.mpr (𝒦.mp (hn i)).2).trans
        (𝓯 (𝓃 hR₀.le _))
    _ = R ^ (∑ i, (((a i).val + 1 : ℕ) : ℝ) / (L : ℝ)) := (ċ hR₀ _ _).symm
    _ ≤ R := (𝒱 hR hexp).trans_eq (𝔀 _)

lemma logBox_mass_asymp {W : ℕ} (hW : 0 < W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} (R : ℝ), 1 ≤ R → ∀ j : Fin L,
      |(∑ d ∈ logBox R j, sqfreeTotient W d) -
        (W.totient : ℝ) / (W : ℝ) * 𝒝 R / (L : ℝ)| ≤ C := by
  obtain ⟨C, hC⟩ := sum_inv_totient_asymp hW
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 1 le_rfl)
  refine ⟨2 * C, by linarith, fun {L} R hR j => ?_⟩
  have hR₀ : 0 < R := by linarith
  have hL : (0 : ℝ) < L := 𝒪.mpr (𝔗 j.isLt)
  have hlo : 1 ≤ boxLower R j := đ hR (div_nonneg (𝒨 _) hL.le)
  have hhi : 1 ≤ boxUpper R j := hlo.trans (boxLower_le_upper hR j)
  let f : ℝ → ℝ := fun x => ∑ d ∈ 𝒧 0 ⌊x⌋₊, sqfreeTotient W d
  let ρ : ℝ := (W.totient : ℝ) / W
  have hh : |f (boxUpper R j) - ρ * 𝒝 (boxUpper R j)| ≤ C := hC _ hhi
  have hl : |f (boxLower R j) - ρ * 𝒝 (boxLower R j)| ≤ C := hC _ hlo
  have hlog : 𝒝 (boxUpper R j) - 𝒝 (boxLower R j) = 𝒝 R / (L : ℝ) := by
    unfold boxUpper boxLower
    rw [𝔍 hR₀, 𝔍 hR₀, 𝕪, 𝓜]
    field_simp
    ring
  by_cases hj : j.val = 0
  · have he : 𝒝 (boxUpper R j) = 𝒝 R / (L : ℝ) := by
      unfold boxUpper
      rw [𝔍 hR₀, hj]
      push_cast
      ring
    rw [logBox, if_pos hj]
    change |f (boxUpper R j) - ρ * 𝒝 R / (L : ℝ)| ≤ _
    rw [mul_div_assoc, ← he]
    exact hh.trans (by linarith)
  · rw [logBox, if_neg hj]
    have he : ∑ d ∈ 𝒧 ⌊boxLower R j⌋₊ ⌊boxUpper R j⌋₊, sqfreeTotient W d =
        f (boxUpper R j) - f (boxLower R j) := by
      unfold f
      rw [← ą (𝕫 _)
        (𝓻 (boxLower_le_upper hR j)), 𝕖
          (𝔛 le_rfl), add_sub_cancel_left]
    rw [he]
    change |f (boxUpper R j) - f (boxLower R j) - ρ * 𝒝 R / (L : ℝ)| ≤ _
    rw [mul_div_assoc, ← hlog, mul_sub]
    have he' : f (boxUpper R j) - f (boxLower R j) -
        (ρ * 𝒝 (boxUpper R j) - ρ * 𝒝 (boxLower R j)) =
        (f (boxUpper R j) - ρ * 𝒝 (boxUpper R j)) -
        (f (boxLower R j) - ρ * 𝒝 (boxLower R j)) := by ring
    rw [he']
    have htri := abs_sub_le (f (boxUpper R j) - ρ * 𝒝 (boxUpper R j)) 0
      (f (boxLower R j) - ρ * 𝒝 (boxLower R j))
    simp only [sub_zero, zero_sub, abs_neg] at htri
    exact htri.trans (by linarith only [hh, hl])

def primeSubsetValue {T : Finset ℕ} (s : Finset T) : ℕ :=
  ∏ p ∈ s, (p : ℕ)

noncomputable def primeSubsetWeight {T : Finset ℕ} (s : Finset T) : ℝ :=
  ∏ p ∈ s, localPrimeWeight p

lemma sum_sifted_subsets_eq (W : ℕ) (R : ℝ) (A : Finset ℕ)
    (hA : A ⊆ 𝒧 0 ⌊R⌋₊) :
    (∑ s ∈ (𝒞 : Finset (Finset (siftedPrimes W R))).filter
      (fun s => primeSubsetValue s ∈ A), primeSubsetWeight s) =
        ∑ n ∈ A, sqfreeTotient W n := by
  classical
  let T := siftedPrimes W R
  let e : T ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let S := (𝒞 : Finset (Finset T)).filter (fun s => primeSubsetValue s ∈ A)
  have hprime : ∀ s : Finset T, ∀ p ∈ s.map e, p.Prime := by
    intro s p hp
    obtain ⟨p, _, rfl⟩ := 𝒶.mp hp
    exact siftedPrimes_prime p.2
  have hndvd : ∀ s : Finset T, ∀ p ∈ s.map e, ¬ p ∣ W := by
    intro s p hp
    obtain ⟨p, _, rfl⟩ := 𝒶.mp hp
    exact siftedPrimes_not_dvd p.2
  have hval (s : Finset T) : (∏ p ∈ s.map e, p) = primeSubsetValue s := by
    rw [𝓢]; rfl
  have hinj : 𝒰 (primeSubsetValue (T := T)) := by
    intro s t hst
    apply 𝔷 e
    rw [← 𝓊 (hprime s), ← 𝓊 (hprime t), hval, hval, hst]
  have hweight (s : Finset T) : sqfreeTotient W (primeSubsetValue s) = primeSubsetWeight s := by
    rw [← hval s, sqfreeTotient_prod_primes (hprime s) (hndvd s), 𝓢]
    rfl
  change (∑ s ∈ S, primeSubsetWeight s) = _
  calc
    _ = ∑ s ∈ S, sqfreeTotient W (primeSubsetValue s) := 𝒠 rfl (fun s _ => (hweight s).symm)
    _ = ∑ n ∈ S.image primeSubsetValue, sqfreeTotient W n := (𝔒 hinj.injOn).symm
    _ = _ := by
      refine 𝓼 (fun n hn => ?_) (fun n hn hnS => ?_)
      · obtain ⟨s, hs, rfl⟩ := 𝓰.mp hn
        exact (𝒜.mp hs).2
      · by_contra hne
        have hgood : Squarefree n ∧ n.Coprime W := by
          by_contra h
          exact hne (by simp [sqfreeTotient, h])
        have hsub : n.primeFactors ⊆ T := by
          intro p hp
          obtain ⟨hp', hpd, hn₀⟩ := 𝓙.mp hp
          exact 𝒜.mpr ⟨𝒦.mpr ⟨hp'.pos,
            (𝔮 (𝓑 hn₀) hpd).trans (𝒦.mp (hA hn)).2⟩,
            hp', hp'.coprime_iff_not_dvd.mp (hgood.2.coprime_dvd_left hpd)⟩
        let s : Finset T := T.attach.filter (fun p => (p : ℕ) ∈ n.primeFactors)
        have hs : s.map e = n.primeFactors := by
          ext p
          constructor
          · intro hx
            obtain ⟨p, hp, rfl⟩ := 𝒶.mp hx
            exact (𝒜.mp hp).2
          · intro hp
            exact 𝒶.mpr ⟨⟨p, hsub hp⟩, 𝒜.mpr
              ⟨𝖏 _ _, hp⟩, rfl⟩
        have hsn : primeSubsetValue s = n := by
          rw [← hval s, hs, Nat.prod_primeFactors_of_squarefree hgood.1]
        exact hnS (𝓰.mpr ⟨s, 𝒜.mpr
          ⟨𝒤 _, hsn.symm ▸ hn⟩, hsn⟩)

/- ### Reindexing the diagonal by coordinates -/

def transposeSievePair {β ι : Type*} [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ι] :
    (β → Finset ι × Finset ι) ≃ (ι → Finset β × Finset β) where
  toFun a i := (𝒞.filter (fun p => i ∈ (a p).1),
    𝒞.filter (fun p => i ∈ (a p).2))
  invFun b p := (𝒞.filter (fun i => p ∈ (b i).1),
    𝒞.filter (fun i => p ∈ (b i).2))
  left_inv a := by
    funext p
    apply Prod.ext <;> ext i <;> simp
  right_inv a := by
    funext i
    apply Prod.ext <;> ext p <;> simp

noncomputable def sieveDiagonalCell {ι : Type*} [DecidableEq ι]
    (w : ℝ) (m : Option ι) (i : ι) (a b : Finset ι) : ℝ :=
  if some i = m then
    (if i ∈ a then w else 1) * (if i ∈ b then w else 1)
  else if (i ∈ a ↔ i ∈ b) then (if i ∈ a then w else 1) else 0

lemma sieveMask_mem {ι : Type*} [DecidableEq ι]
    (m : Option ι) (a : Finset ι) (i : ι) :
    i ∈ sieveMask m a ↔ some i ≠ m ∧ i ∈ a := by
  cases m <;> simp [sieveMask]

lemma sieveDiagonal_eq_cells {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (m : Option ι) (a b : Finset ι) :
    sieveDiagonal w m (a, b) = ∏ i : ι, sieveDiagonalCell w m i a b := by
  classical
  have he : sieveMask m a = sieveMask m b ↔
      ∀ i, some i ≠ m → (i ∈ a ↔ i ∈ b) := by
    rw [𝕜]
    simp only [sieveMask_mem]
    constructor
    · intro h i hi
      simpa [hi] using h i
    · intro h i
      by_cases hi : some i = m
      · simp [hi]
      · simp [hi, h i hi]
  by_cases h : sieveMask m a = sieveMask m b
  · unfold sieveDiagonal
    rw [if_pos h]
    have hpoint : ∀ i : ι, sieveDiagonalCell w m i a b =
        (if i ∈ a then w else 1) * (if some i = m ∧ i ∈ b then w else 1) := by
      intro i
      by_cases hi : some i = m
      · simp [sieveDiagonalCell, hi]
      · simp [sieveDiagonalCell, hi, (he.mp h) i hi]
    simp only [hpoint, 𝒺]
    rw [← 𝒹, ← 𝒹]
    simp only [𝔣, 𝕔, 𝓌]
    have hcard : (𝒞.filter (fun i : ι => some i = m ∧ i ∈ b)).card =
        b.card - (sieveMask m b).card := by
      have heq : 𝒞.filter (fun i : ι => some i = m ∧ i ∈ b) =
          b.filter (fun i => some i = m) := by ext i; simp [and_comm]
      rw [heq]
      have herase : b.filter (fun i => some i ≠ m) = sieveMask m b := by
        ext i
        simp [sieveMask_mem, and_comm]
      have hsplit := ā
        (s := b) (p := fun i => some i = m)
      rw [herase] at hsplit
      omega
    rw [hcard, ← pow_add, ← h]
    have hle : (sieveMask m a).card ≤ b.card := h ▸ 𝒿 (sieveMask_subset m b)
    congr 1
    omega
  · unfold sieveDiagonal
    rw [if_neg h]
    obtain ⟨i, hn⟩ := not_forall.mp (he.not.mp h)
    have hi : some i ≠ m := fun hi => hn (fun hh => (hh hi).elim)
    have hab : ¬ (i ∈ a ↔ i ∈ b) := fun hh => hn (fun _ => hh)
    symm
    exact 𝒾 (𝒤 i) (by simp [sieveDiagonalCell, hi, hab])

noncomputable def coordinateDiagonal {β ι : Type*} [DecidableEq β] [DecidableEq ι]
    (w : β → ℝ) (m : Option ι) (i : ι) (st : Finset β × Finset β) : ℝ :=
  if some i = m then (∏ p ∈ st.1, w p) * (∏ p ∈ st.2, w p)
  else if st.1 = st.2 then ∏ p ∈ st.1, w p else 0

lemma prod_sieveDiagonal_transpose {β ι : Type*} [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ι] (w : β → ℝ) (m : Option ι)
    (a : β → Finset ι × Finset ι) :
    (∏ p : β, sieveDiagonal (w p) m (a p)) =
      ∏ i : ι, coordinateDiagonal w m i (transposeSievePair a i) := by
  classical
  have hc : (∏ p : β, sieveDiagonal (w p) m (a p)) =
      ∏ p : β, ∏ i : ι, sieveDiagonalCell (w p) m i (a p).1 (a p).2 := by
    exact 𝒯 rfl (fun p _ => sieveDiagonal_eq_cells _ _ _ _)
  rw [hc, 𝕗]
  refine 𝒯 rfl (fun i _ => ?_)
  let s : Finset β := 𝒞.filter (fun p => i ∈ (a p).1)
  let t : Finset β := 𝒞.filter (fun p => i ∈ (a p).2)
  change (∏ p : β, sieveDiagonalCell (w p) m i (a p).1 (a p).2) =
    coordinateDiagonal w m i (s, t)
  by_cases hi : some i = m
  · simp only [sieveDiagonalCell, coordinateDiagonal, if_pos hi, 𝒺]
    rw [← 𝒹, ← 𝒹]
  · simp only [sieveDiagonalCell, coordinateDiagonal, if_neg hi]
    have he : s = t ↔ ∀ p : β, i ∈ (a p).1 ↔ i ∈ (a p).2 := by
      rw [𝕜]
      simp [s, t]
    by_cases h : s = t
    · rw [if_pos h]
      simp only [if_pos (he.mp h _)]
      rw [← 𝒹]
    · rw [if_neg h]
      obtain ⟨p, hp⟩ := not_forall.mp (he.not.mp h)
      exact 𝒾 (𝒤 p) (if_neg hp)

lemma sum_sieveDiagonal_transpose {β ι : Type*} [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ι] (w : β → ℝ) (m : Option ι)
    (v : (ι → Finset β × Finset β) → ℝ) :
    (∑ a : β → Finset ι × Finset ι, v (transposeSievePair a) * ∏ p : β, sieveDiagonal (w p) m (a p)) =
      ∑ b : ι → Finset β × Finset β, v b * ∏ i : ι, coordinateDiagonal w m i (b i) := by
  apply 𝓺 transposeSievePair
  intro a
  rw [prod_sieveDiagonal_transpose]

/- ### Prime progression errors -/


noncomputable def tupleBoxWeight {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (R : ℝ) (c : (ι → Fin L) → ℝ) (n : ι → ℕ) : ℝ :=
  ∑ a : ι → Fin L, c a * ∏ i : ι, (if n i ∈ logBox R (a i) then 1 else 0)

lemma tupleBoxWeight_eq_sum_filter {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (R : ℝ) (c : (ι → Fin L) → ℝ) (n : ι → ℕ) :
    tupleBoxWeight R c n = ∑ a ∈ 𝒞.filter (fun a => ∀ i, n i ∈ logBox R (a i)), c a := by
  classical
  unfold tupleBoxWeight
  rw [𝒼]
  refine 𝒠 rfl (fun a _ => ?_)
  by_cases ha : ∀ i, n i ∈ logBox R (a i)
  · simp [ha]
  · obtain ⟨i, hi⟩ := not_forall.mp ha
    have he : (∏ j : ι, (if n j ∈ logBox R (a j) then (1 : ℝ) else 0)) = 0 := 𝒾 (𝒤 i) (if_neg hi)
    rw [he, mul_zero]
    exact (if_neg ha).symm

lemma abs_tupleBoxWeight_le {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    {R : ℝ} (hR : 1 ≤ R) (c : (ι → Fin L) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ a, |c a| ≤ C) (n : ι → ℕ) :
    |tupleBoxWeight R c n| ≤ C := by
  classical
  rw [tupleBoxWeight_eq_sum_filter]
  let S : Finset (ι → Fin L) := 𝒞.filter (fun a => ∀ i, n i ∈ logBox R (a i))
  have hsub : S.card ≤ 1 := by
    apply 𝓹.mpr
    intro a ha b hb
    funext i
    by_contra hn
    exact 𝓴.mp (logBox_disjoint hR hn) ((𝒜.mp ha).2 i)
      ((𝒜.mp hb).2 i)
  change |∑ a ∈ S, c a| ≤ C
  calc
    _ ≤ ∑ a ∈ S, |c a| := 𝓛 _ _
    _ ≤ ∑ _a ∈ S, C := 𝒥 (fun a _ => hc a)
    _ ≤ C := by
      rw [𝒳, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) hC).trans_eq (one_mul _)

lemma tupleBoxWeight_support {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) (c : (ι → Fin L) → ℝ)
    (hc : ∀ a, L < ∑ i, ((a i).val + 1) → c a = 0) (n : ι → ℕ)
    (hn : R < ∏ i, (n i : ℝ)) : tupleBoxWeight R c n = 0 := by
  classical
  rw [tupleBoxWeight_eq_sum_filter]
  refine 𝓣 (fun a ha => ?_)
  apply hc
  by_contra! h
  exact (not_le_of_gt hn) (logBox_product_le hL hR h (𝒜.mp ha).2)

lemma integrate_two_product_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ δ : Type*} [Fintype σ] [Fintype δ]
    (a b : (ι → σ) → ℝ) (f g : ι → σ → δ → ℝ) (K : ι → δ → ℝ) :
    ∑ z : ι → δ,
      (∑ x : ι → σ, a x * ∏ i, f i (x i) (z i)) *
        (∑ y : ι → σ, b y * ∏ i, g i (y i) (z i)) * ∏ i, K i (z i) =
      ∑ x : ι → σ, ∑ y : ι → σ, a x * b y *
        ∏ i, ∑ t : δ, f i (x i) t * g i (y i) t * K i t := by
  calc
    _ = ∑ z : ι → δ, ∑ x : ι → σ, ∑ y : ι → σ,
        a x * b y * ∏ i, (f i (x i) (z i) * g i (y i) (z i) * K i (z i)) := by
      refine 𝒠 rfl (fun z _ => ?_)
      rw [𝒻, 𝒻]
      simp only [𝒩, 𝒻]
      refine 𝒠 rfl (fun x _ => 𝒠 rfl (fun y _ => ?_))
      simp only [𝒺]
      ring
    _ = _ := by
      rw [𝓐]
      refine 𝒠 rfl (fun x _ => ?_)
      rw [𝓐]
      refine 𝒠 rfl (fun y _ => ?_)
      rw [← 𝒩, ← 𝓗 (fun i t => f i (x i) t * g i (y i) t * K i t)]

noncomputable def boxMass {L : ℕ} (W : ℕ) (R : ℝ) (j : Fin L) : ℝ :=
  ∑ n ∈ logBox R j, sqfreeTotient W n

lemma sifted_box_mass {L W : ℕ} {R : ℝ} (hR : 1 ≤ R) (j : Fin L) :
    (∑ s : Finset (siftedPrimes W R),
      (if primeSubsetValue s ∈ logBox R j then 1 else 0) * primeSubsetWeight s) =
      boxMass W R j := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [← 𝒼]
  exact sum_sifted_subsets_eq W R (logBox R j) (logBox_subset hR j)

lemma coordinateDiagonal_box_integral {ι : Type*} [DecidableEq ι]
    {W L : ℕ} {R : ℝ} (hR : 1 ≤ R) (m : Option ι) (i : ι) (a b : Fin L) :
    (∑ s : Finset (siftedPrimes W R) × Finset (siftedPrimes W R),
      (if primeSubsetValue s.1 ∈ logBox R a then 1 else 0) *
        (if primeSubsetValue s.2 ∈ logBox R b then 1 else 0) *
        coordinateDiagonal (fun p : siftedPrimes W R => localPrimeWeight p) m i s) =
      if some i = m then boxMass W R a * boxMass W R b
      else if a = b then boxMass W R a else 0 := by
  classical
  let T := siftedPrimes W R
  let f : Finset T → ℝ := fun s => if primeSubsetValue s ∈ logBox R a then 1 else 0
  let g : Finset T → ℝ := fun s => if primeSubsetValue s ∈ logBox R b then 1 else 0
  change (∑ s : Finset T × Finset T, f s.1 * g s.2 *
    coordinateDiagonal (fun p : T => localPrimeWeight p) m i s) = _
  rw [𝓒]
  by_cases hi : some i = m
  · simp only [coordinateDiagonal, if_pos hi]
    have hp : ∀ s t : Finset T,
        f s * g t * (primeSubsetWeight s * primeSubsetWeight t) =
        (f s * primeSubsetWeight s) * (g t * primeSubsetWeight t) := fun _ _ => by ring
    change (∑ s : Finset T, ∑ t : Finset T,
      f s * g t * (primeSubsetWeight s * primeSubsetWeight t)) = _
    simp_rw [hp]
    rw [← 𝔌, sifted_box_mass hR a, sifted_box_mass hR b]
  · simp only [coordinateDiagonal, if_neg hi]
    have hs : ∀ s : Finset T,
         (∑ t : Finset T, f s * g t * (if s = t then primeSubsetWeight s else 0)) =
           f s * g s * primeSubsetWeight s := by
      intro s
      rw [𝓔 s]
      · rw [if_pos rfl]
      · intro t _ ht
        rw [if_neg ht.symm, mul_zero]
      · simp
    change (∑ s : Finset T, ∑ t : Finset T,
      f s * g t * (if s = t then primeSubsetWeight s else 0)) = _
    simp_rw [hs]
    by_cases hab : a = b
    · subst b
      rw [if_pos rfl, ← sifted_box_mass hR a]
      refine 𝒠 rfl (fun s _ => ?_)
      change (if primeSubsetValue s ∈ logBox R a then (1 : ℝ) else 0) *
          (if primeSubsetValue s ∈ logBox R a then (1 : ℝ) else 0) * primeSubsetWeight s =
        (if primeSubsetValue s ∈ logBox R a then (1 : ℝ) else 0) * primeSubsetWeight s
      split <;> simp
    · rw [if_neg hab]
      refine 𝓣 (fun s _ => ?_)
      by_cases ha : primeSubsetValue s ∈ logBox R a
      · have hb : primeSubsetValue s ∉ logBox R b := fun hb =>
          𝓴.mp (logBox_disjoint hR hab) ha hb
        simp [f, g, ha, hb]
      · simp [f, g, ha]

noncomputable def boxMomentPolynomial {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (c : (ι → Fin L) → ℝ) (m : Option ι) (x : Fin L → ℝ) : ℝ :=
  ∑ a : ι → Fin L, ∑ b : ι → Fin L, c a * c b *
    ∏ i : ι, (if some i = m then x (a i) * x (b i) else if a i = b i then x (a i) else 0)

lemma diagonal_eq_boxMomentPolynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W L : ℕ} {R : ℝ} (hR : 1 ≤ R) (c : (ι → Fin L) → ℝ) (m : Option ι) :
    (∑ z : siftedPrimes W R → Finset ι × Finset ι,
      (let z' := transposeSievePair z
       tupleBoxWeight R c (fun i => primeSubsetValue (z' i).1) *
       tupleBoxWeight R c (fun i => primeSubsetValue (z' i).2)) *
         ∏ p : siftedPrimes W R, sieveDiagonal (localPrimeWeight p) m (z p)) =
      boxMomentPolynomial c m (boxMass W R) := by
  rw [sum_sieveDiagonal_transpose (v := fun z =>
    tupleBoxWeight R c (fun i => primeSubsetValue (z i).1) *
    tupleBoxWeight R c (fun i => primeSubsetValue (z i).2))]
  unfold tupleBoxWeight boxMomentPolynomial
  let T := siftedPrimes W R
  rw [integrate_two_product_weights c c
    (fun _ j (s : Finset T × Finset T) => if primeSubsetValue s.1 ∈ logBox R j then 1 else 0)
    (fun _ j (s : Finset T × Finset T) => if primeSubsetValue s.2 ∈ logBox R j then 1 else 0)
    (fun i => coordinateDiagonal (fun p : T => localPrimeWeight p) m i)]
  refine 𝒠 rfl (fun a _ => 𝒠 rfl (fun b _ => ?_))
  congr 1
  exact 𝒯 rfl (fun i _ => coordinateDiagonal_box_integral hR m i (a i) (b i))


lemma card_le_one_cases {ι : Type*} [DecidableEq ι] {s : Finset ι} (h : s.card ≤ 1) :
    s = ∅ ∨ ∃ i, s = {i} := by
  rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
  · exact Or.inl he
  · exact Or.inr ⟨i, 𝔚 (fun j hj => 𝓳.mpr
      (𝓹.mp h j hj i hi)) (𝔟.mpr hi)⟩

noncomputable def localSieveCoeff {ι : Type*} [DecidableEq ι]
    (p : ℝ) (r d : Finset ι) : ℝ :=
  if r.card ≤ 1 ∧ d ⊆ r then ((p - 1)⁻¹) ^ r.card * (-p) ^ d.card else 0


lemma localSieveCoeff_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : Finset ι → ℝ) :
    (∑ d : Finset ι, localSieveCoeff p ∅ d * f d) = f ∅ := by
  rw [𝓔 ∅]
  · simp [localSieveCoeff]
  · intro d _ hd
    have hn : ¬d ⊆ ∅ := fun h => hd (𝔺.mp h)
    simp [localSieveCoeff, hn]
  · simp

lemma localSieveCoeff_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (i : ι) (f : Finset ι → ℝ) :
    (∑ d : Finset ι, localSieveCoeff p {i} d * f d) = (p - 1)⁻¹ * (f ∅ - p * f {i}) := by
  classical
  rw [← 𝓼 (s₁ := (𝒞.filter (fun d : Finset ι => d ⊆ {i})))
    (𝓖 _ _)]
  · have he : (𝒞.filter (fun d : Finset ι => d ⊆ {i})) = {∅, {i}} := by
      ext d
      simp only [𝒜, 𝒤, true_and, 𝓪, 𝓳]
      constructor
      · intro hd
        by_cases hi : i ∈ d
        · exact Or.inr (𝔚 hd (𝔟.mpr hi))
        · exact Or.inl (𝖚.mpr
            (fun j hj => hi ((𝓳.mp (hd hj)) ▸ hj)))
      · rintro (rfl | rfl) <;> simp
    rw [he, 𝓽 (by simp), 𝔴]
    simp [localSieveCoeff]
    ring
  · intro d _ hd
    have hn : ¬ d ⊆ {i} := fun h => hd (𝒜.mpr ⟨𝒤 _, h⟩)
    simp [localSieveCoeff, hn]

lemma sieveMask_singleton {ι : Type*} [DecidableEq ι] (m : Option ι) (i : ι) :
    sieveMask m {i} = if some i = m then ∅ else {i} := by
  by_cases h : some i = m
  · subst m
    simp [sieveMask]
  · cases m with
    | none => simp [sieveMask]
    | some j =>
      rw [if_neg h]
      ext a
      have hij : i ≠ j := fun he => h (congrArg some he)
      simp [sieveMask, 𝒸, 𝓳, and_iff_right_of_imp
        (fun ha : a = i => ha ▸ hij)]



noncomputable def localPairMeanGen {ι : Type*} [DecidableEq ι]
    (q : ℝ) (m : Option ι) (d e : Finset ι) : ℝ :=
  if d ∪ e = ∅ then 1
  else if (d ∪ e).card = 1 ∧ sieveMask m (d ∪ e) = d ∪ e then q⁻¹ else 0

lemma localPairMeanGen_empty {ι : Type*} [DecidableEq ι] (q : ℝ) (m : Option ι) :
    localPairMeanGen q m (∅ : Finset ι) ∅ = 1 := by simp [localPairMeanGen]

lemma localPairMeanGen_union_singleton {ι : Type*} [DecidableEq ι] (q : ℝ) (m : Option ι)
    {d e : Finset ι} {i : ι} (h : d ∪ e = {i}) :
    localPairMeanGen q m d e = if some i = m then 0 else q⁻¹ := by
  unfold localPairMeanGen
  rw [h, sieveMask_singleton]
  by_cases hi : some i = m <;> simp [hi]

lemma localPairMeanGen_two {ι : Type*} [DecidableEq ι] (q : ℝ) (m : Option ι)
    {i j : ι} (hij : i ≠ j) :
    localPairMeanGen q m {i} {j} = 0 := by
  have htwo : ({i} ∪ {j} : Finset ι).card = 2 := by
    rw [𝖂, 𝔞 (by simpa using hij)]
    simp
  have he : ({i} ∪ {j} : Finset ι) ≠ ∅ := fun h => by simp [h] at htwo
  unfold localPairMeanGen
  rw [if_neg he, if_neg (fun h => by have := h.1; omega)]

lemma local_kernel_gen_as_coefficient_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ℝ) (m : Option ι) (a b : Finset ι) :
    (∑ d : Finset ι, ∑ e : Finset ι, localSieveCoeff p a d * localSieveCoeff p b e *
      localPairMeanGen q m d e) = sieveKernelGen p q m (a, b) := by
  classical
  by_cases ha : a.card ≤ 1
  · by_cases hb : b.card ≤ 1
    · let M := localPairMeanGen (ι := ι) q m
      let C := localSieveCoeff (ι := ι) p
      have hsum : (∑ d : Finset ι, ∑ e : Finset ι, C a d * C b e * M d e) =
          ∑ d : Finset ι, C a d * (∑ e : Finset ι, C b e * M d e) := by
        refine 𝒠 rfl (fun d _ => ?_)
        simp only [𝒩, mul_assoc]
      change (∑ d : Finset ι, ∑ e : Finset ι, C a d * C b e * M d e) = _
      rw [hsum]
      rcases card_le_one_cases ha with (rfl | ⟨i, rfl⟩) <;>
        rcases card_le_one_cases hb with (rfl | ⟨j, rfl⟩)
      · cases m <;> simp [C, M, localSieveCoeff_empty, localPairMeanGen_empty, sieveKernelGen, sieveMask]
      · dsimp only [C, M]
        rw [localSieveCoeff_empty, localSieveCoeff_singleton, localPairMeanGen_empty,
          localPairMeanGen_union_singleton q m (by simp : (∅ : Finset ι) ∪ {j} = {j})]
        by_cases h : some j = m <;>
          simp [sieveKernelGen, sieveMask_singleton, h,
            show sieveMask m (∅ : Finset ι) = ∅ by cases m <;> simp [sieveMask],
            div_eq_mul_inv] <;> ring_nf <;> simp
      · dsimp only [C, M]
        rw [localSieveCoeff_singleton]
        simp_rw [localSieveCoeff_empty]
        rw [localPairMeanGen_empty,
          localPairMeanGen_union_singleton q m (by simp : ({i} : Finset ι) ∪ ∅ = {i})]
        by_cases h : some i = m <;>
          simp [sieveKernelGen, sieveMask_singleton, h,
            show sieveMask m (∅ : Finset ι) = ∅ by cases m <;> simp [sieveMask],
            div_eq_mul_inv] <;> ring_nf <;> simp
      · dsimp only [C, M]
        rw [localSieveCoeff_singleton]
        simp_rw [localSieveCoeff_singleton]
        rw [localPairMeanGen_empty,
          localPairMeanGen_union_singleton q m (by simp : (∅ : Finset ι) ∪ {j} = {j}),
          localPairMeanGen_union_singleton q m (by simp : ({i} : Finset ι) ∪ ∅ = {i})]
        by_cases hij : i = j
        · subst j
          rw [localPairMeanGen_union_singleton q m (by simp : ({i} : Finset ι) ∪ {i} = {i})]
          by_cases hi : some i = m <;>
            simp [sieveKernelGen, sieveMask_singleton, hi, div_eq_mul_inv, pow_succ] <;> ring
        · rw [localPairMeanGen_two q m hij]
          by_cases hi : some i = m <;> by_cases hj : some j = m
          · exact (hij (Option.some.inj (hi.trans hj.symm))).elim
          all_goals simp [sieveKernelGen, sieveMask_singleton, hi, hj, Ne.symm hij, 𝖓,
            div_eq_mul_inv, pow_succ] <;> ring
    · simp [localSieveCoeff, sieveKernelGen, hb]
  · simp [localSieveCoeff, sieveKernelGen, ha]


noncomputable def expandedSieveWeight {β ι : Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (p : β → ℝ) (y : (β → Finset ι) → ℝ)
    (d : β → Finset ι) : ℝ :=
  ∑ r : β → Finset ι, y r * ∏ j : β, localSieveCoeff (p j) (r j) (d j)

def sievePairEquiv (β ι : Type*) :
    ((β → Finset ι) × (β → Finset ι)) ≃ (β → Finset ι × Finset ι) where
  toFun d j := (d.1 j, d.2 j)
  invFun z := (fun j => (z j).1, fun j => (z j).2)
  left_inv d := Prod.ext rfl rfl
  right_inv z := funext (fun _ => Prod.eta _)



lemma expanded_modelMoment_gen_eq_kernel {β ι : Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (p q : β → ℝ) (y : (β → Finset ι) → ℝ) (m : Option ι) :
    (∑ d : β → Finset ι, ∑ e : β → Finset ι,
      expandedSieveWeight p y d * expandedSieveWeight p y e *
        ∏ j : β, localPairMeanGen (q j) m (d j) (e j)) =
      ∑ a : β → Finset ι × Finset ι, y (fun j => (a j).1) * y (fun j => (a j).2) *
        ∏ j : β, sieveKernelGen (p j) (q j) m (a j) := by
  classical
  rw [← 𝔂 (fun (d e : β → Finset ι) =>
    expandedSieveWeight p y d * expandedSieveWeight p y e *
      ∏ j : β, localPairMeanGen (q j) m (d j) (e j))]
  calc
    (∑ d : (β → Finset ι) × (β → Finset ι), expandedSieveWeight p y d.1 *
      expandedSieveWeight p y d.2 * ∏ j : β, localPairMeanGen (q j) m (d.1 j) (d.2 j)) =
        ∑ z : β → Finset ι × Finset ι,
          expandedSieveWeight p y (fun j => (z j).1) * expandedSieveWeight p y (fun j => (z j).2) *
            ∏ j : β, localPairMeanGen (q j) m (z j).1 (z j).2 := by
      exact 𝓺 (sievePairEquiv β ι) _ _ (fun _ => rfl)
    _ = ∑ r : β → Finset ι, ∑ s : β → Finset ι, y r * y s *
        ∏ j : β, sieveKernelGen (p j) (q j) m (r j, s j) := by
      unfold expandedSieveWeight
      rw [integrate_two_product_weights y y
        (fun j r (z : Finset ι × Finset ι) => localSieveCoeff (p j) r z.1)
        (fun j s (z : Finset ι × Finset ι) => localSieveCoeff (p j) s z.2)
        (fun j z => localPairMeanGen (q j) m z.1 z.2)]
      refine 𝒠 rfl (fun r _ => 𝒠 rfl (fun s _ => ?_))
      congr 1
      refine 𝒯 rfl (fun j _ => ?_)
      rw [𝓒]
      exact local_kernel_gen_as_coefficient_sum (p j) (q j) m (r j) (s j)
    _ = _ := by
      rw [← 𝔂 (fun (r s : β → Finset ι) =>
        y r * y s * ∏ j : β, sieveKernelGen (p j) (q j) m (r j, s j))]
      exact 𝓺 (sievePairEquiv β ι) _ _ (fun _ => rfl)


def transposeSieveSets {β ι : Type*} [Fintype β] [DecidableEq ι]
    (a : β → Finset ι) (i : ι) : Finset β :=
  𝒞.filter (fun p => i ∈ a p)

def selectorPrimes {T : Finset ℕ} {ι : Type*} [DecidableEq ι]
    (a : T → Finset ι) : Finset T :=
  𝒞.filter (fun p => a p ≠ ∅)

lemma primeSubsetValue_mono {T : Finset ℕ}
    (hT : ∀ p ∈ T, 0 < p) {s t : Finset T} (hst : s ⊆ t) :
    primeSubsetValue s ≤ primeSubsetValue t := 𝖆 hst (fun p _ _ => hT p p.2)

lemma selectorPrimes_le_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Finset ℕ} (hT : ∀ p ∈ T, 0 < p) (a : T → Finset ι) :
    primeSubsetValue (selectorPrimes a) ≤
      ∏ i : ι, primeSubsetValue (transposeSieveSets a i) := by
  classical
  unfold primeSubsetValue selectorPrimes transposeSieveSets
  simp only [𝒹]
  rw [𝕗]
  refine 𝖇 (fun p _ => ?_)
  rw [← 𝒹, 𝔣, 𝕔, 𝓌]
  by_cases h : a p = ∅
  · simp [h]
  · rw [if_pos h]
    have hc : 1 ≤ (a p).card := 𝔜.mpr (𝓅.mpr h)
    exact (pow_one (p : ℕ)).symm.trans_le
      (𝕏 (hT p p.2) hc)

noncomputable def boxArrayWeight {T : Finset ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℕ} (R : ℝ) (c : (ι → Fin L) → ℝ) (a : T → Finset ι) : ℝ :=
  tupleBoxWeight R c (fun i => primeSubsetValue (transposeSieveSets a i))

lemma boxArrayWeight_support {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ℕ}
    (hT : ∀ p ∈ T, 0 < p) {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R)
    (c : (ι → Fin L) → ℝ) (hc : ∀ a, L < ∑ i, ((a i).val + 1) → c a = 0)
    {r : T → Finset ι} (hr : boxArrayWeight R c r ≠ 0) :
    (primeSubsetValue (selectorPrimes r) : ℝ) ≤ R := by
  by_contra! h
  apply hr
  unfold boxArrayWeight
  apply tupleBoxWeight_support hL hR c hc
  apply h.trans_le
  rw [← 𝓓]
  exact_mod_cast selectorPrimes_le_product hT r

lemma expandedSieveWeight_support {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ℕ}
    (hT : ∀ p ∈ T, 0 < p) (y : (T → Finset ι) → ℝ) (R : ℝ)
    (hy : ∀ r, y r ≠ 0 → (primeSubsetValue (selectorPrimes r) : ℝ) ≤ R)
    {d : T → Finset ι} (hd : expandedSieveWeight (fun p : T => (p : ℕ)) y d ≠ 0) :
    (∀ p, (d p).card ≤ 1) ∧ (primeSubsetValue (selectorPrimes d) : ℝ) ≤ R := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : T → Finset ι, y r * ∏ p : T,
      localSieveCoeff (p : ℕ) (r p) (d p) ≠ 0 := by
    by_contra! hh
    exact hd (𝓣 (fun r _ => hh r))
  have hr₁ : ∀ p : T, (r p).card ≤ 1 ∧ d p ⊆ r p := by
    intro p
    by_contra h
    have hzero : localSieveCoeff (p : ℕ) (r p) (d p) = 0 := if_neg h
    exact hr (by rw [𝒾 (𝒤 p) hzero, mul_zero])
  have hr₂ : y r ≠ 0 := fun h => hr (by rw [h, zero_mul])
  have hsub : selectorPrimes d ⊆ selectorPrimes r := by
    intro p hp
    have hd' := (𝒜.mp hp).2
    apply 𝒜.mpr
    refine ⟨𝒤 _, fun he => ?_⟩
    exact hd' (𝔺.mp (he ▸ (hr₁ p).2))
  exact ⟨fun p => (𝒿 (hr₁ p).2).trans (hr₁ p).1,
    (𝓁.mpr (primeSubsetValue_mono hT hsub)).trans (hy r hr₂)⟩

noncomputable def boxScale (W L : ℕ) (R : ℝ) : ℝ :=
  ((W.totient : ℝ) / (W : ℝ)) * 𝒝 R / (L : ℝ)

lemma boxScale_pos {W L : ℕ} (hW : 0 < W) (hL : 0 < L) {R : ℝ} (hR : 1 < R) :
    0 < boxScale W L R :=
  div_pos (mul_pos (div_pos (𝒪.mpr (𝓧.mpr hW)) (𝒪.mpr hW))
    (𝔇 hR)) (𝒪.mpr hL)

lemma tendsto_boxScale_atTop {W L : ℕ} (hW : 0 < W) (hL : 0 < L) :
    Tendsto (boxScale W L) atTop atTop := by
  have hρ : (0 : ℝ) < W.totient / (W : ℝ) :=
    div_pos (𝒪.mpr (𝓧.mpr hW)) (𝒪.mpr hW)
  have ht := 𝔳.const_mul_atTop hρ
  exact ht.atTop_div_const (𝒪.mpr hL)

lemma tendsto_boxMass_div_scale {W L : ℕ} (hW : 0 < W) (j : Fin L) :
    Tendsto (fun R : ℝ => boxMass W R j / boxScale W L R) atTop (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := logBox_mass_asymp hW
  have hL : 0 < L := 𝔗 j.isLt
  have habs : ∀ᶠ R : ℝ in atTop, |boxMass W R j - boxScale W L R| ≤ C := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact hC R hR j
  have ht : Tendsto (fun R : ℝ =>
      (boxMass W R j - boxScale W L R) / boxScale W L R) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (habs.mono (fun t h => (abs_le.mp h).1))
      (habs.mono (fun t h => (abs_le.mp h).2))
      (tendsto_boxScale_atTop hW hL)
  have ht' := ht.add (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℝ)))
  have he : (fun R : ℝ => (boxMass W R j - boxScale W L R) / boxScale W L R + 1)
      =ᶠ[atTop] (fun R : ℝ => boxMass W R j / boxScale W L R) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    rw [sub_div, div_self (boxScale_pos hW hL hR).ne', sub_add_cancel]
  simpa only [zero_add] using ht'.congr' he

def sieveDegree {ι : Type*} [Fintype ι] (m : Option ι) : ℕ := 𝒬 ι + m.elim 0 (fun _ => 1)

lemma boxMomentPolynomial_scale {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (c : (ι → Fin L) → ℝ) (m : Option ι) (u : ℝ) (x : Fin L → ℝ) :
    boxMomentPolynomial c m (fun j => u * x j) =
      u ^ sieveDegree m * boxMomentPolynomial c m x := by
  classical
  have hprod : (∏ i : ι, u * (if some i = m then u else 1)) = u ^ sieveDegree m := by
    rw [𝒺, 𝓌, 𝓱]
    cases m with
    | none => simp [sieveDegree]
    | some j =>
      rw [show (∏ i : ι, if some i = some j then u else 1) = u by
        rw [𝖈 j]
        · simp
        · intro i _ h
          simp [h]
        · simp]
      simp [sieveDegree, pow_succ]
  unfold boxMomentPolynomial
  simp only [𝒩]
  refine 𝒠 rfl (fun a _ => 𝒠 rfl (fun b _ => ?_))
  have hpoint : ∀ i : ι,
      (if some i = m then (u * x (a i)) * (u * x (b i))
        else if a i = b i then u * x (a i) else 0) =
      (u * (if some i = m then u else 1)) *
        (if some i = m then x (a i) * x (b i) else if a i = b i then x (a i) else 0) := by
    intro i
    by_cases hi : some i = m
    · simp only [hi, if_true]
      ring
    · by_cases hab : a i = b i <;> simp [hi, hab]
  simp only [hpoint, 𝒺, hprod]
  ring

lemma tendsto_normalized_boxMoment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W L : ℕ} (hW : 0 < W) (c : (ι → Fin L) → ℝ) (m : Option ι) :
    Tendsto (fun R : ℝ => boxMomentPolynomial c m (fun j => boxMass W R j / boxScale W L R))
      atTop (𝓝 (boxMomentPolynomial c m (fun _ => 1))) := by
  unfold boxMomentPolynomial
  apply tendsto_finsetSum _ (fun a _ => ?_)
  apply tendsto_finsetSum _ (fun b _ => ?_)
  apply Tendsto.const_mul
  apply tendsto_finsetProd _ (fun i _ => ?_)
  have h₁ := tendsto_boxMass_div_scale hW (a i)
  have h₂ := tendsto_boxMass_div_scale hW (b i)
  by_cases hi : some i = m
  · simpa only [hi, if_true] using h₁.mul h₂
  · by_cases hab : a i = b i
    · simpa only [hi, if_false, hab, if_true] using h₁
    · simpa only [hi, if_false, hab] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℝ)))

lemma boxMomentPolynomial_one_none {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (c : (ι → Fin L) → ℝ) :
    boxMomentPolynomial c (none : Option ι) (fun _ => 1) = ∑ a : ι → Fin L, (c a) ^ 2 := by
  classical
  unfold boxMomentPolynomial
  simp only [𝕴, if_false]
  refine 𝒠 rfl (fun a _ => ?_)
  rw [𝓔 a]
  · simp [pow_two]
  · intro b _ hb
    have hne : ¬ ∀ i, a i = b i := fun h => hb (funext h).symm
    obtain ⟨i, hi⟩ := not_forall.mp hne
    rw [𝒾 (𝒤 i) (if_neg hi), mul_zero]
  · simp

lemma sum_agree_off_coordinate {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (a : ι → σ) (m : ι) (c : (ι → σ) → ℝ) :
    (∑ b ∈ (𝒞 : Finset (ι → σ)).filter (fun b => ∀ i, i ≠ m → a i = b i), c b) =
      ∑ j : σ, c (𝒡 a m j) := by
  classical
  refine 𝔁 (fun b : ι → σ => b m) (𝒡 a m) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro j _
    exact 𝒜.mpr ⟨𝒤 _, fun i hi => (𝓀 hi j a).symm⟩
  · intro b hb
    funext i
    by_cases hi : i = m
    · subst i
      simp
    · rw [𝓀 hi]
      exact (𝒜.mp hb).2 i hi
  · simp
  · intro b hb
    congr
    funext i
    by_cases hi : i = m
    · subst i
      simp
    · rw [𝓀 hi]
      exact ((𝒜.mp hb).2 i hi).symm

lemma boxMomentPolynomial_one_some {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (c : (ι → Fin L) → ℝ) (m : ι) (j₀ : Fin L) :
    boxMomentPolynomial c (some m) (fun _ => 1) =
      ∑ a ∈ (𝒞 : Finset (ι → Fin L)).filter (fun a => a m = j₀),
        (∑ j : Fin L, c (𝒡 a m j)) ^ 2 := by
  classical
  unfold boxMomentPolynomial
  have hprod (a b : ι → Fin L) :
      (∏ i : ι, (if some i = some m then (1 : ℝ) * 1 else if a i = b i then 1 else 0)) =
        if ∀ i, i ≠ m → a i = b i then 1 else 0 := by
    by_cases h : ∀ i, i ≠ m → a i = b i
    · rw [if_pos h]
      apply 𝕆
      intro i _
      by_cases hi : i = m
      · simp [hi]
      · simp [hi, h i hi]
    · rw [if_neg h]
      obtain ⟨i, hh⟩ := not_forall.mp h
      have hi : i ≠ m := fun he => hh (fun hn => (hn he).elim)
      have hab : a i ≠ b i := fun he => hh (fun _ => he)
      exact 𝒾 (𝒤 i) (by simp [hi, hab])
  change (∑ a : ι → Fin L, ∑ b : ι → Fin L, c a * c b *
    ∏ i : ι, (if some i = some m then (1 : ℝ) * 1 else if a i = b i then 1 else 0)) = _
  simp_rw [hprod, mul_assoc, ← 𝒩]
  have hinner (a : ι → Fin L) :
      (∑ b : ι → Fin L, c b * (if ∀ i, i ≠ m → a i = b i then 1 else 0)) =
        ∑ j : Fin L, c (𝒡 a m j) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← 𝒼]
    exact sum_agree_off_coordinate a m c
  simp_rw [hinner]
  let U := (𝒞 : Finset (ι → Fin L)).filter (fun a => a m = j₀)
  let e : (ι → Fin L) ≃ U × Fin L :=
    { toFun := fun a => (⟨𝒡 a m j₀, by simp [U]⟩, a m)
      invFun := fun af => 𝒡 af.1 m af.2
      left_inv := fun a => by
        funext i
        by_cases hi : i = m <;> simp [hi, 𝓀]
      right_inv := fun af => by
        apply Prod.ext
        · apply Subtype.ext
          funext i
          have ha : (af.1 : ι → Fin L) m = j₀ := (𝒜.mp af.1.2).2
          by_cases hi : i = m <;> simp [hi, ha, 𝓀]
        · simp }
  have heq : (∑ a : ι → Fin L, c a * ∑ j : Fin L, c (𝒡 a m j)) =
      ∑ af : U × Fin L, c (𝒡 af.1 m af.2) *
        ∑ j : Fin L, c (𝒡 af.1 m j) := by
    apply 𝓺 e
    intro a
    change c a * (∑ j : Fin L, c (𝒡 a m j)) =
      c (𝒡 (𝒡 a m j₀) m (a m)) *
        ∑ j : Fin L, c (𝒡 (𝒡 a m j₀) m j)
    simp [𝕯]
  rw [heq, 𝓒]
  change _ = ∑ a ∈ U, _
  rw [𝕅 U (fun _ => Iff.rfl)]
  refine 𝒠 rfl (fun a _ => ?_)
  change (∑ y : Fin L, c (𝒡 (a : ι → Fin L) m y) *
    ∑ j : Fin L, c (𝒡 (a : ι → Fin L) m j)) = _
  rw [← 𝒻, pow_two]

lemma localSieveCoeff_sum_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 2 ≤ p) (d : Finset ι) :
    (∑ r : Finset ι, |localSieveCoeff p r d|) ≤ (1 + (p - 1)⁻¹) ^ 𝒬 ι := by
  classical
  let w := (p - 1)⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (by linarith)
  by_cases hd : d.card ≤ 1
  · rcases card_le_one_cases hd with (rfl | ⟨i, rfl⟩)
    · rw [← sum_pow_card_finset w]
      refine 𝒥 (fun r _ => ?_)
      unfold localSieveCoeff
      split
      · rw [ă, pow_zero, mul_one, abs_of_nonneg (pow_nonneg hw _)]
      · rw [abs_zero]
        exact pow_nonneg hw _
    · rw [𝓔 ({i} : Finset ι)]
      · have he : w * p = 1 + w := by
          unfold w
          field_simp [show p - 1 ≠ 0 by linarith]
          ring
        simp only [localSieveCoeff, 𝖞, le_refl, 𝔨, and_self,
          if_true, pow_one, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ (p - 1)⁻¹ from hw), abs_of_nonneg (show 0 ≤ p by linarith)]
        change w * p ≤ (1 + w) ^ 𝒬 ι
        rw [he]
        apply le_self_pow₀ (by linarith)
        exact Nat.ne_of_gt (𝔰.mpr ⟨i⟩)
      · intro r _ hr
        have h : ¬ (r.card ≤ 1 ∧ ({i} : Finset ι) ⊆ r) := by
          rintro ⟨hc, hsub⟩
          exact hr (𝓲 hsub (by simpa using hc)).symm
        rw [localSieveCoeff, if_neg h, abs_zero]
      · simp
  · have hz : ∀ r : Finset ι, localSieveCoeff p r d = 0 := by
      intro r
      unfold localSieveCoeff
      rw [if_neg (fun h => hd ((𝒿 h.2).trans h.1))]
    simp only [hz, abs_zero, 𝕿]
    exact pow_nonneg (by linarith) _

lemma expandedSieveWeight_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ℕ}
    (hT : ∀ p ∈ T, 2 ≤ p) (y : (T → Finset ι) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hy : ∀ r, |y r| ≤ C) (d : T → Finset ι) :
    |expandedSieveWeight (fun p : T => (p : ℕ)) y d| ≤
      C * (∏ p : T, (1 + localPrimeWeight p)) ^ 𝒬 ι := by
  classical
  unfold expandedSieveWeight
  calc
      _ ≤ ∑ r : T → Finset ι, |y r * ∏ p : T, localSieveCoeff (p : ℕ) (r p) (d p)| := 𝓛 _ _
      _ ≤ ∑ r : T → Finset ι, C * ∏ p : T, |localSieveCoeff (p : ℕ) (r p) (d p)| := by
        refine 𝒥 (fun r _ => ?_)
        rw [abs_mul, 𝕚]
        exact mul_le_mul_of_nonneg_right (hy r) (𝒷 (fun _ _ => abs_nonneg _))
      _ = C * ∏ p : T, (∑ a : Finset ι, |localSieveCoeff (p : ℕ) a (d p)|) := by
        rw [← 𝒩, ← 𝓗 (fun (p : T) (r : Finset ι) =>
          |localSieveCoeff (p : ℕ) r (d p)|)]
      _ ≤ _ := by
        rw [← 𝓡]
        apply mul_le_mul_of_nonneg_left _ hC
        refine 𝓍 (fun p _ => 𝒵 (fun _ _ => abs_nonneg _)) (fun p _ => ?_)
        exact localSieveCoeff_sum_abs_le (by exact_mod_cast hT p p.2) (d p)

lemma selectorPrimes_union_value_le {T : Finset ℕ} (hT : ∀ p ∈ T, 0 < p)
    (s t : Finset T) :
    primeSubsetValue (s ∪ t) ≤ primeSubsetValue s * primeSubsetValue t := by
  classical
  have he := 𝖃 (s₁ := s) (s₂ := t) (f := fun p : T => (p : ℕ))
  change primeSubsetValue (s ∪ t) * primeSubsetValue (s ∩ t) =
    primeSubsetValue s * primeSubsetValue t at he
  rw [← he]
  exact Nat.le_mul_of_pos_right _ (𝓋 (fun p _ => hT p p.2))

noncomputable def coefficientBound {α : Type*} [Fintype α] (c : α → ℝ) : ℝ :=
  1 + ∑ a : α, |c a|

lemma coefficientBound_pos {α : Type*} [Fintype α] (c : α → ℝ) :
    0 < coefficientBound c := by
  unfold coefficientBound
  linarith [𝒵 (s := (𝒞 : Finset α)) (fun a _ => abs_nonneg (c a))]

lemma abs_coeff_le_bound {α : Type*} [Fintype α] (c : α → ℝ) (a : α) :
    |c a| ≤ coefficientBound c :=
  (𝔵 (fun a _ => abs_nonneg (c a)) (𝒤 a)).trans
    (by unfold coefficientBound; linarith)

noncomputable def sieveEulerProduct (W : ℕ) (R : ℝ) : ℝ :=
  ∏ p ∈ siftedPrimes W R, (1 + localPrimeWeight p)

lemma sieveEulerProduct_ge_one (W : ℕ) (R : ℝ) : 1 ≤ sieveEulerProduct W R := 𝕇 (fun p hp => by linarith [localPrimeWeight_nonneg (siftedPrimes_prime hp)])

lemma sieveEulerProduct_subtype (W : ℕ) (R : ℝ) :
    (∏ p : siftedPrimes W R, (1 + localPrimeWeight p)) = sieveEulerProduct W R :=
  (𝔾 (siftedPrimes W R) (fun _ => Iff.rfl) (fun p => 1 + localPrimeWeight p)).symm

lemma exists_sieveEulerProduct_log_bound {W : ℕ} (hW : 0 < W) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℝ, 2 ≤ R → sieveEulerProduct W R ≤ A * 𝒝 R := by
  obtain ⟨C, hC⟩ := sifted_euler_product_le hW
  let ρ := (W.totient : ℝ) / W
  have hρ : 0 ≤ ρ := by positivity
  let A := 8 * ρ + max C 0 / 𝒝 2 + 1
  have hl₂ : 0 < 𝒝 2 := 𝔇 (by norm_num)
  refine ⟨A, by dsimp [A]; positivity, fun R hR => ?_⟩
  have hl : 0 ≤ 𝒝 R := 𝓥 (by linarith)
  have hc : max C 0 ≤ max C 0 / 𝒝 2 * 𝒝 R := by
    calc
      _ = max C 0 / 𝒝 2 * 𝒝 2 := (div_mul_cancel₀ _ hl₂.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (𝓇 (by norm_num) hR)
        (div_nonneg (le_max_right _ _) hl₂.le)
  have hh : sieveEulerProduct W R ≤ 8 * ρ * 𝒝 R + C := hC R hR
  dsimp [A]
  linarith [le_max_left C 0]

lemma eventual_sieveEulerProduct_le_scale {W L : ℕ} (hW : 0 < W) (hL : 0 < L) :
    ∀ᶠ R : ℝ in atTop, sieveEulerProduct W R ≤ (9 * (L : ℝ)) * boxScale W L R := by
  obtain ⟨C, hC⟩ := sifted_euler_product_le hW
  have hg := (tendsto_boxScale_atTop (L := 1) hW 𝕬).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (2 : ℝ), hg] with R hR hc
  have hmain : sieveEulerProduct W R ≤ 8 * ((W.totient : ℝ) / W) * 𝒝 R + C := hC R hR
  simp only [boxScale, 𝓜, div_one] at hc
  have hl : (L : ℝ) ≠ 0 := 𝓏.mpr hL.ne'
  have he : 9 * (L : ℝ) * boxScale W L R = 9 * ((W.totient : ℝ) / W) * 𝒝 R := by
    unfold boxScale
    calc
      _ = 9 * ((((W.totient : ℝ) / W) * 𝒝 R / L) * L) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hl]; ring
  rw [he]
  linarith only [hc, hmain]

lemma normalized_error_bound {a b A U K C ε : ℝ} {n : ℕ}
    (hU : 0 < U) (hA : 0 ≤ A) (hK : 0 ≤ K) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (h : |a - b| ≤ C * A ^ n * ε) (hAK : A ≤ K * U) :
    |a / U ^ n - b / U ^ n| ≤ C * K ^ n * ε := by
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hU _), div_le_iff₀ (pow_pos hU _)]
  calc
    _ ≤ C * A ^ n * ε := h
    _ ≤ C * (K * U) ^ n * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hAK _) hC) hε
    _ = _ := by rw [mul_pow]; ring



noncomputable def sieveModelMomentGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℕ) (R : ℝ) (q : ℕ → ℝ) (y : (siftedPrimes W R → Finset ι) → ℝ) (m : Option ι) : ℝ :=
  ∑ a : siftedPrimes W R → Finset ι × Finset ι, y (fun p => (a p).1) * y (fun p => (a p).2) *
    ∏ p : siftedPrimes W R, sieveKernelGen (p : ℕ) (q p) m (a p)

lemma exists_sieve_model_approximation_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℕ} (hL : 0 < L) (c : (ι → Fin L) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 5 ≤ D ∧ ∀ W : ℕ, 0 < W → (∀ p ≤ D, p.Prime → p ∣ W) →
      ∀ᶠ R : ℝ in atTop, ∀ m : Option ι, ∀ q : ℕ → ℝ,
        (∀ p ∈ siftedPrimes W R, (p : ℝ) - 2 ≤ q p ∧ q p ≤ (p : ℝ)) →
        |sieveModelMomentGen W R q (boxArrayWeight R c) m / boxScale W L R ^ sieveDegree m -
          boxMomentPolynomial c m (fun _ => 1)| ≤ ε := by
  classical
  let C := coefficientBound c
  let K : ℝ := 12 * 𝒬 (Finset ι × Finset ι)
  let B : ℝ := C ^ 2 * (9 * (L : ℝ)) ^ (𝒬 ι + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht : Tendsto (fun D : ℕ => K / (D : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop K
  have ht' : Tendsto (fun D : ℕ => B * (𝓭 (K / (D : ℝ)) - 1)) atTop (𝓝 0) := by
    have he := Ć.comp ht
    simpa only [𝕰, sub_self, mul_zero] using (he.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul B
  obtain ⟨D, hD, hsmall⟩ := ((eventually_ge_atTop (5 : ℕ)).and
    (ht'.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 2 by linarith)))).exists
  refine ⟨D, hD, fun W hW hWD => ?_⟩
  apply eventually_all.mpr
  intro m
  let n := sieveDegree m
  let U := boxScale W L
  let Tail := 𝓭 (K / (D : ℝ)) - 1
  have hTail : 0 ≤ Tail := sub_nonneg.mpr (Ē.mpr (by dsimp [K]; positivity))
  have hK : (1 : ℝ) ≤ 9 * (L : ℝ) := by
    have hh : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hn : n ≤ 𝒬 ι + 1 := by cases m <;> simp [n, sieveDegree]
  have hlim := tendsto_normalized_boxMoment hW c m
  have herr : ∀ᶠ R : ℝ in atTop,
      |boxMomentPolynomial c m (fun j => boxMass W R j / U R) -
        boxMomentPolynomial c m (fun _ => 1)| < ε / 2 := by
    simpa only [Ė] using Metric.tendsto_nhds.mp hlim _ (show (0 : ℝ) < ε / 2 by linarith)
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventual_sieveEulerProduct_le_scale hW hL, herr]
    with R hR hA hlimR
  intro q hq
  have hU : 0 < U R := boxScale_pos hW hL hR
  have hUn : 0 < U R ^ n := pow_pos hU _
  have hC : 0 ≤ C := (coefficientBound_pos c).le
  let T := siftedPrimes W R
  let v : (T → Finset ι × Finset ι) → ℝ := fun z =>
    boxArrayWeight R c (fun p => (z p).1) * boxArrayWeight R c (fun p => (z p).2)
  have hv : ∀ z, |v z| ≤ C ^ 2 := by
    intro z
    dsimp only [v]
    rw [abs_mul, pow_two]
    exact mul_le_mul
      (abs_tupleBoxWeight_le hR.le c hC (abs_coeff_le_bound c) _)
      (abs_tupleBoxWeight_le hR.le c hC (abs_coeff_le_bound c) _) (abs_nonneg _) hC
  have h := global_sieve_kernel_difference_gen hD hWD R m q hq v (sq_nonneg C) hv
  have hd : (∑ z : T → Finset ι × Finset ι, v z *
      ∏ p : T, sieveDiagonal (localPrimeWeight p) m (z p)) = boxMomentPolynomial c m (boxMass W R) :=
    diagonal_eq_boxMomentPolynomial hR.le c m
  rw [hd] at h
  have hlhs : |sieveModelMomentGen W R q (boxArrayWeight R c) m -
      boxMomentPolynomial c m (boxMass W R)| ≤ C ^ 2 * sieveEulerProduct W R ^ n * Tail := h
  have hpoly : boxMomentPolynomial c m (fun j => boxMass W R j / U R) =
      boxMomentPolynomial c m (boxMass W R) / U R ^ n := by
    have he : boxMass W R = fun j : Fin L => U R * (boxMass W R j / U R) := by
      funext j
      rw [mul_div_left_comm, div_self hU.ne', mul_one]
    have hm := boxMomentPolynomial_scale c m (U R) (fun j => boxMass W R j / U R)
    rw [← he] at hm
    exact (eq_div_iff hUn.ne').mpr (by rw [mul_comm]; exact hm.symm)
  have hnorm := normalized_error_bound hU (le_trans zero_le_one (sieveEulerProduct_ge_one W R))
    (zero_le_one.trans hK) (sq_nonneg C) hTail hlhs hA
  rw [← hpoly] at hnorm
  have hnorm' : _ ≤ B * Tail := hnorm.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hn) (sq_nonneg C)) hTail)
  have htri := abs_sub_le
    (sieveModelMomentGen W R q (boxArrayWeight R c) m / U R ^ n)
    (boxMomentPolynomial c m (fun j => boxMass W R j / U R))
    (boxMomentPolynomial c m (fun _ => 1))
  exact htri.trans (by linarith only [hnorm', hlimR, hsmall])

end MaynardCore


/-
Section 3 (Part 1): Primorial, admissibility of {n} ∪ {36^i n + 1 : 1 ≤ i ≤ 105},
Brun's pure sieve identities and Chernoff tail bound, Weierstrass inequality,
totient multiplication, CRT product characterization, and elementary helpers.
-/

namespace MaynardBrun

open Finset Filter

/- ### 3A. Fixed Primorial, Admissibility, and Linear Form Roots -/

def primorialUpTo (D : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 D).filter Nat.Prime, p

lemma primorialUpTo_pos (D : ℕ) : 0 < primorialUpTo D :=
  Finset.prod_pos fun _ hp => (mem_filter.mp hp).2.pos

lemma dvd_primorialUpTo {D p : ℕ} (hp : p.Prime) (hD : p ≤ D) : p ∣ primorialUpTo D :=
  Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hD⟩, hp⟩)

lemma prime_dvd_primorialUpTo_iff {D p : ℕ} (hp : p.Prime) :
    p ∣ primorialUpTo D ↔ p ≤ D := by
  constructor
  · intro hd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    have hq_p : q.Prime := (mem_filter.mp hq).2
    have hq_le : q ≤ D := (mem_Icc.mp (mem_filter.mp hq).1).2
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_p).mp hpq
    omega
  · exact dvd_primorialUpTo hp

lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [prod_insert hps]
    have hp : p.Prime := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs' q hq)).mpr (fun h => hps (h ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs'⟩

lemma primorialUpTo_squarefree (D : ℕ) : Squarefree (primorialUpTo D) :=
  squarefree_prod_primes _ (fun _ hp => (mem_filter.mp hp).2)

lemma exists_admissible_residue_prime {p : ℕ} (hp : p.Prime) :
    ∃ r : ℕ, ¬ p ∣ r ∧ ∀ i ∈ Icc 1 105, ¬ p ∣ (36 ^ i * r + 1) := by
  by_cases h2 : p = 2
  · subst h2
    refine ⟨1, by decide, fun i hi => ?_⟩
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hd : 2 ∣ 36 ^ i := dvd_pow (by decide : 2 ∣ 36) (by omega)
    intro h
    have : 2 ∣ 1 := (Nat.dvd_add_right (by simpa using hd)).mp h
    omega
  · by_cases h3 : p = 3
    · subst h3
      refine ⟨1, by decide, fun i hi => ?_⟩
      have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
      have hd : 3 ∣ 36 ^ i := dvd_pow (by decide : 3 ∣ 36) (by omega)
      intro h
      have : 3 ∣ 1 := (Nat.dvd_add_right (by simpa using hd)).mp h
      omega
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        omega
      haveI : Fact p.Prime := ⟨hp⟩
      let U : Finset (ZMod p) := (univ : Finset (ZMod p)).filter (· ≠ 0)
      let negSq : ZMod p → ZMod p := fun x => -(x ^ 2)
      let Q : Finset (ZMod p) := U.image negSq
      let Bad : Finset (ZMod p) := insert 0 Q
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
        have := Nat.le_of_dvd (by decide) hd
        omega
      have h6ne : (6 : ZMod p) ≠ 0 := by
        intro h
        have hd : p ∣ 2 * 3 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using h)
        rcases hp.dvd_mul.mp hd with h2' | h3'
        · have := Nat.le_of_dvd (by decide) h2'; omega
        · have := Nat.le_of_dvd (by decide) h3'; omega
      have hfib : ∀ y ∈ Q, 2 ≤ (U.filter (fun u => negSq u = y)).card := by
        intro y hy
        obtain ⟨x, hxU, hxy⟩ := mem_image.mp hy
        have hx0 : x ≠ 0 := (mem_filter.mp hxU).2
        have hnegx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
        have hne : x ≠ -x := by
          intro h
          have : (2 : ZMod p) * x = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).elim h2ne hx0
        have hsub : ({x, -x} : Finset (ZMod p)) ⊆ U.filter (fun u => negSq u = y) := by
          intro u hu
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact mem_filter.mpr ⟨hxU, hxy⟩
          · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hnegx0⟩, ?_⟩
            dsimp only [negSq] at hxy ⊢
            rw [neg_sq, hxy]
        have hpair : ({x, -x} : Finset (ZMod p)).card = 2 := card_pair hne
        exact hpair ▸ card_le_card hsub
      have h2Q : 2 * Q.card ≤ U.card := by
        have hsum : ∑ y ∈ Q, (U.filter (fun u => negSq u = y)).card = U.card := by
          simpa only [Q] using (Finset.card_eq_sum_card_image negSq U).symm
        calc
          2 * Q.card = ∑ _y ∈ Q, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ y ∈ Q, (U.filter (fun u => negSq u = y)).card := sum_le_sum hfib
          _ = U.card := hsum
      have hUcard : U.card = p - 1 := by
        have hcompl : U = (univ : Finset (ZMod p)).erase 0 := by
          ext z; simp [U, and_comm]
        rw [hcompl, card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
      have hBad_lt : Bad.card < p := by
        have h1 : Bad.card ≤ Q.card + 1 := card_insert_le 0 Q
        omega
      have hne_univ : Bad ≠ univ := by
        intro h
        have := congrArg Finset.card h
        rw [card_univ, ZMod.card] at this
        omega
      obtain ⟨z, hz⟩ : ∃ z : ZMod p, z ∉ Bad := by
        by_contra hall
        push_neg at hall
        exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
      refine ⟨z.val, ?_, ?_⟩
      · intro hd
        have hz0 : (z.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff z.val p).mpr hd
        rw [ZMod.natCast_zmod_val] at hz0
        exact hz (hz0 ▸ mem_insert_self 0 Q)
      · intro i _ hd
        have heq : ((36 ^ i * z.val + 1 : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr hd
        push_cast at heq
        rw [ZMod.natCast_zmod_val] at heq
        have h36 : (36 : ZMod p) = (6 : ZMod p) ^ 2 := by norm_num
        rw [h36, ← pow_mul, mul_comm 2 i, pow_mul] at heq
        let a : ZMod p := (6 : ZMod p) ^ i
        have ha : a ≠ 0 := pow_ne_zero i h6ne
        have hu0 : a⁻¹ ≠ 0 := inv_ne_zero ha
        have hza : z = -(a⁻¹ ^ 2) := by
          have h1 : a ^ 2 * z = -1 := eq_neg_of_add_eq_zero_left heq
          have h2 : a⁻¹ ^ 2 * (a ^ 2 * z) = a⁻¹ ^ 2 * (-1) := congrArg (a⁻¹ ^ 2 * ·) h1
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul, mul_neg, mul_one] at h2
          exact h2
        have hzQ : z ∈ Q := mem_image.mpr ⟨a⁻¹, mem_filter.mpr ⟨mem_univ _, hu0⟩, hza.symm⟩
        exact hz (mem_insert_of_mem hzQ)

lemma exists_admissible_residue (D : ℕ) :
    ∃ ν : ℕ, ν.Coprime (primorialUpTo D) ∧
      ∀ i ∈ Icc 1 105, (36 ^ i * ν + 1).Coprime (primorialUpTo D) := by
  classical
  let S : Finset ℕ := (Icc 1 D).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hex : ∀ p : ℕ, ∃ r : ℕ, p.Prime → ¬ p ∣ r ∧ ∀ i ∈ Icc 1 105, ¬ p ∣ (36 ^ i * r + 1) := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨r, hr1, hr2⟩ := exists_admissible_residue_prime hp
      exact ⟨r, fun _ => ⟨hr1, hr2⟩⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose r hr using hex
  have hpair : (S : Set ℕ).Pairwise (fun p q => p.Coprime q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq
  have hne0 : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).ne_zero
  let cr := Nat.chineseRemainderOfFinset r id S hne0 hpair
  refine ⟨cr.val, ?_, ?_⟩
  · refine Nat.Coprime.prod_right fun p hp => ?_
    have hmod : cr.val ≡ r p [MOD p] := cr.property p hp
    refine ((hS p hp).coprime_iff_not_dvd.mpr ?_).symm
    rw [Nat.dvd_iff_mod_eq_zero, hmod, ← Nat.dvd_iff_mod_eq_zero]
    exact (hr p (hS p hp)).1
  · intro i hi
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hmod : 36 ^ i * cr.val + 1 ≡ 36 ^ i * r p + 1 [MOD p] :=
      ((cr.property p hp).mul_left (36 ^ i)).add_right 1
    refine ((hS p hp).coprime_iff_not_dvd.mpr ?_).symm
    rw [Nat.dvd_iff_mod_eq_zero, hmod, ← Nat.dvd_iff_mod_eq_zero]
    exact (hr p (hS p hp)).2 i hi

lemma not_dvd_self_and_form {p i n : ℕ} (hp : p.Prime)
    (h1 : p ∣ n) (h2 : p ∣ 36 ^ i * n + 1) : False := by
  have hd : p ∣ 36 ^ i * n := dvd_mul_of_dvd_right h1 (36 ^ i)
  exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp h2)

lemma not_dvd_both_forms {p i j n : ℕ} (hp : p.Prime) (hpbig : 36 ^ 105 < p)
    (hi : i ∈ Icc 1 105) (hj : j ∈ Icc 1 105) (hij : i ≠ j)
    (h1 : p ∣ 36 ^ i * n + 1) (h2 : p ∣ 36 ^ j * n + 1) : False := by
  have haux : ∀ a b : ℕ, a ∈ Icc 1 105 → b ∈ Icc 1 105 → a < b →
      p ∣ 36 ^ a * n + 1 → p ∣ 36 ^ b * n + 1 → False := by
    intro a b ha hb hab hpa hpb
    have ha1 := (mem_Icc.mp ha).1
    have hb2 := (mem_Icc.mp hb).2
    let d := b - a
    have hd1 : 1 ≤ d := by omega
    have hd104 : d ≤ 104 := by omega
    have hpow : 1 ≤ 36 ^ d := Nat.one_le_pow d 36 (by decide)
    have heq : 36 ^ d * (36 ^ a * n + 1) = (36 ^ b * n + 1) + (36 ^ d - 1) := by
      have hmul : 36 ^ d * 36 ^ a = 36 ^ b := by
        rw [← pow_add, show d + a = b by omega]
      calc
        36 ^ d * (36 ^ a * n + 1) = (36 ^ d * 36 ^ a) * n + 36 ^ d := by ring
        _ = 36 ^ b * n + (1 + (36 ^ d - 1)) := by rw [hmul]; omega
        _ = (36 ^ b * n + 1) + (36 ^ d - 1) := by omega
    have hmul_dvd : p ∣ 36 ^ d * (36 ^ a * n + 1) := dvd_mul_of_dvd_right hpa _
    rw [heq] at hmul_dvd
    have hsub_dvd : p ∣ 36 ^ d - 1 := (Nat.dvd_add_right hpb).mp hmul_dvd
    have hsub_pos : 0 < 36 ^ d - 1 := by
      have : 36 ≤ 36 ^ d := by
        calc 36 = 36 ^ 1 := (pow_one 36).symm
          _ ≤ 36 ^ d := Nat.pow_le_pow_right (by decide) hd1
      omega
    have hle : p ≤ 36 ^ d - 1 := Nat.le_of_dvd hsub_pos hsub_dvd
    have hlt : 36 ^ d ≤ 36 ^ 105 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact haux i j hi hj hlt h1 h2
  · exact haux j i hj hi hgt h2 h1

noncomputable def formRoot (p i : ℕ) : ℕ :=
  (-(((36 : ZMod p) ^ i)⁻¹)).val

lemma dvd_form_iff_modEq_formRoot {p i n : ℕ} (hp : p.Prime) (hpbig : 36 ^ 105 < p) :
    p ∣ 36 ^ i * n + 1 ↔ n ≡ formRoot p i [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h36ne : (36 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 36 := (ZMod.natCast_eq_zero_iff 36 p).mp (by simpa using h)
    have hle : p ≤ 36 := Nat.le_of_dvd (by decide) hd
    have : 36 ≤ 36 ^ 105 := by
      calc 36 = 36 ^ 1 := (pow_one 36).symm
        _ ≤ 36 ^ 105 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have hpowne : (36 : ZMod p) ^ i ≠ 0 := pow_ne_zero i h36ne
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff]
  unfold formRoot
  rw [ZMod.natCast_zmod_val]
  push_cast
  constructor
  · intro h
    have h1 : (36 : ZMod p) ^ i * (n : ZMod p) = -1 := eq_neg_of_add_eq_zero_left h
    have h2 : ((36 : ZMod p) ^ i)⁻¹ * ((36 : ZMod p) ^ i * (n : ZMod p)) =
        ((36 : ZMod p) ^ i)⁻¹ * (-1) := congrArg (((36 : ZMod p) ^ i)⁻¹ * ·) h1
    rw [← mul_assoc, inv_mul_cancel₀ hpowne, one_mul, mul_neg, mul_one] at h2
    exact h2
  · intro h
    rw [h, mul_neg, mul_inv_cancel₀ hpowne, neg_add_cancel]

/- ### 3B. Brun's Pure Sieve, Chernoff Tail, and Weierstrass Inequality -/

lemma brun_alternating_binom (t M : ℕ) :
    ∑ j ∈ range (M + 1), (-1 : ℝ) ^ j * ((t + 1).choose j : ℝ) =
      (-1 : ℝ) ^ M * (t.choose M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    rw [pow_succ]
    ring

lemma brun_sum_eq_alternating {α : Type*} [DecidableEq α] (S : Finset α) (M : ℕ) :
    (∑ e ∈ S.powerset.filter (fun e => e.card ≤ M), (-1 : ℝ) ^ e.card) =
      ∑ j ∈ range (M + 1), (-1 : ℝ) ^ j * (S.card.choose j : ℝ) := by
  have hunion : S.powerset.filter (fun e => e.card ≤ M) =
      (range (M + 1)).biUnion (fun j => S.powersetCard j) := by
    ext e
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · intro ⟨hes, hcard⟩
      exact ⟨e.card, Nat.lt_succ_of_le hcard, hes, rfl⟩
    · rintro ⟨j, hj, hes, rfl⟩
      exact ⟨hes, Nat.lt_succ_iff.mp hj⟩
  have hdisj : Set.PairwiseDisjoint (range (M + 1) : Set ℕ) (fun j => S.powersetCard j) := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    exact hij ((mem_powersetCard.mp hei).2.symm.trans (mem_powersetCard.mp hej).2)
  rw [hunion, sum_biUnion hdisj]
  refine sum_congr rfl fun j _ => ?_
  have hconst : ∑ e ∈ S.powersetCard j, (-1 : ℝ) ^ e.card =
      ∑ _e ∈ S.powersetCard j, (-1 : ℝ) ^ j :=
    sum_congr rfl fun e he => by rw [(mem_powersetCard.mp he).2]
  rw [hconst, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

lemma brun_sum_empty {α : Type*} [DecidableEq α] (M : ℕ) :
    (∑ e ∈ (∅ : Finset α).powerset.filter (fun e => e.card ≤ M), (-1 : ℝ) ^ e.card) = 1 := by
  rw [brun_sum_eq_alternating, card_empty]
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj0
    cases j with
    | zero => exact (hj0 rfl).elim
    | succ k => simp
  · intro h; exact (h (mem_range.mpr (Nat.zero_lt_succ M))).elim

lemma brun_sum_nonneg_of_even {α : Type*} [DecidableEq α] (S : Finset α) (r : ℕ) :
    0 ≤ ∑ e ∈ S.powerset.filter (fun e => e.card ≤ 2 * r), (-1 : ℝ) ^ e.card := by
  by_cases hS : S = ∅
  · subst hS; rw [brun_sum_empty]; norm_num
  · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hS))
    rw [brun_sum_eq_alternating, ht, brun_alternating_binom]
    rw [pow_mul, neg_one_sq, one_pow, one_mul]
    positivity

lemma brun_sum_nonpos_of_odd_of_nonempty {α : Type*} [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) (r : ℕ) :
    ∑ e ∈ S.powerset.filter (fun e => e.card ≤ 2 * r + 1), (-1 : ℝ) ^ e.card ≤ 0 := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hS).ne'
  rw [brun_sum_eq_alternating, ht, brun_alternating_binom]
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hnn : (0 : ℝ) ≤ (t.choose (2 * r + 1) : ℝ) := by positivity
  linarith

lemma prod_one_sub_eq_sum_powerset {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℝ) :
    ∏ a ∈ S, (1 - w a) = ∑ e ∈ S.powerset, (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a := by
  have h1 : (∏ a ∈ S, (1 - w a)) = ∏ a ∈ S, (1 + (-w a)) :=
    prod_congr rfl fun a _ => sub_eq_add_neg 1 (w a)
  rw [h1, Finset.prod_one_add]
  refine sum_congr rfl fun e _ => ?_
  rw [prod_neg]

lemma brun_chernoff_tail {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℝ)
    (hw : ∀ a ∈ S, 0 ≤ w a) (M : ℕ) :
    |(∑ e ∈ S.powerset.filter (fun e => e.card ≤ M), (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a) -
      ∏ a ∈ S, (1 - w a)| ≤
      (3 : ℝ)⁻¹ ^ (M + 1) * (∏ a ∈ S, (1 + w a)) ^ 3 := by
  rw [prod_one_sub_eq_sum_powerset]
  have hsplit := sum_filter_add_sum_filter_not S.powerset (fun e => e.card ≤ M)
    (fun e => (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a)
  have hdiff : (∑ e ∈ S.powerset.filter (fun e => e.card ≤ M), (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a) -
      (∑ e ∈ S.powerset, (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a) =
      -(∑ e ∈ S.powerset.filter (fun e => ¬ e.card ≤ M), (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a) := by
    linarith
  rw [hdiff, abs_neg]
  calc
    |∑ e ∈ S.powerset.filter (fun e => ¬ e.card ≤ M), (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a|
        ≤ ∑ e ∈ S.powerset.filter (fun e => ¬ e.card ≤ M), |(-1 : ℝ) ^ e.card * ∏ a ∈ e, w a| :=
          abs_sum_le_sum_abs _ _
    _ = ∑ e ∈ S.powerset.filter (fun e => ¬ e.card ≤ M), ∏ a ∈ e, w a := by
          refine sum_congr rfl fun e he => ?_
          have hes : e ⊆ S := mem_powerset.mp (mem_filter.mp he).1
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (prod_nonneg fun a ha => hw a (hes ha))]
    _ ≤ ∑ e ∈ S.powerset.filter (fun e => ¬ e.card ≤ M),
          (3 : ℝ)⁻¹ ^ (M + 1) * ∏ a ∈ e, (3 * w a) := by
          refine sum_le_sum fun e he => ?_
          have hes : e ⊆ S := mem_powerset.mp (mem_filter.mp he).1
          have hgt : M + 1 ≤ e.card := Nat.succ_le_of_lt (not_le.mp (mem_filter.mp he).2)
          rw [prod_mul_distrib, prod_const, ← mul_assoc]
          have h1 : (1 : ℝ) ≤ (3 : ℝ)⁻¹ ^ (M + 1) * (3 : ℝ) ^ e.card := by
            calc
              (1 : ℝ) = (3 : ℝ)⁻¹ ^ (M + 1) * (3 : ℝ) ^ (M + 1) := by
                rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
              _ ≤ (3 : ℝ)⁻¹ ^ (M + 1) * (3 : ℝ) ^ e.card := by
                gcongr; norm_num
          calc
            ∏ a ∈ e, w a = 1 * ∏ a ∈ e, w a := (one_mul _).symm
            _ ≤ ((3 : ℝ)⁻¹ ^ (M + 1) * (3 : ℝ) ^ e.card) * ∏ a ∈ e, w a :=
              mul_le_mul_of_nonneg_right h1 (prod_nonneg fun a ha => hw a (hes ha))
    _ ≤ ∑ e ∈ S.powerset, (3 : ℝ)⁻¹ ^ (M + 1) * ∏ a ∈ e, (3 * w a) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e he _ =>
            mul_nonneg (by positivity) (prod_nonneg fun a ha =>
              mul_nonneg (by norm_num) (hw a (mem_powerset.mp he ha))))
    _ = (3 : ℝ)⁻¹ ^ (M + 1) * ∏ a ∈ S, (1 + 3 * w a) := by
          rw [← mul_sum, ← Finset.prod_one_add]
    _ ≤ (3 : ℝ)⁻¹ ^ (M + 1) * (∏ a ∈ S, (1 + w a)) ^ 3 := by
          rw [← Finset.prod_pow]
          refine mul_le_mul_of_nonneg_left (prod_le_prod (fun a ha => ?_) (fun a ha => ?_)) (by positivity)
          · linarith [hw a ha]
          · have hwa := hw a ha
            nlinarith [sq_nonneg (w a)]

lemma one_sub_sum_le_prod_one_sub {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (hf0 : ∀ a ∈ S, 0 ≤ f a) (hf1 : ∀ a ∈ S, f a ≤ 1) :
    1 - ∑ a ∈ S, f a ≤ ∏ a ∈ S, (1 - f a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [sum_insert has, prod_insert has]
    have ha0 := hf0 a (mem_insert_self a s)
    have ha1 := hf1 a (mem_insert_self a s)
    have hs0 : ∀ b ∈ s, 0 ≤ f b := fun b hb => hf0 b (mem_insert_of_mem hb)
    have hs1 : ∀ b ∈ s, f b ≤ 1 := fun b hb => hf1 b (mem_insert_of_mem hb)
    have hsum_nn : 0 ≤ ∑ b ∈ s, f b := sum_nonneg hs0
    have hih := ih hs0 hs1
    calc
      1 - (f a + ∑ b ∈ s, f b)
          ≤ (1 - f a) * (1 - ∑ b ∈ s, f b) := by nlinarith [mul_nonneg ha0 hsum_nn]
      _ ≤ (1 - f a) * ∏ b ∈ s, (1 - f b) := mul_le_mul_of_nonneg_left hih (by linarith)

/- ### 3C. Totient, CRT Product, and Elementary Inequality Helpers -/

lemma totient_mul_36_pow {d : ℕ} (h2 : 2 ∣ d) (h3 : 3 ∣ d) (i : ℕ) :
    (36 ^ i * d).totient = 36 ^ i * d.totient := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h2' : 2 ∣ 36 ^ i * d := dvd_mul_of_dvd_right h2 _
    have h3' : 3 ∣ 36 ^ i * d := dvd_mul_of_dvd_right h3 _
    have hstep : ∀ n : ℕ, 2 ∣ n → 3 ∣ n → (36 * n).totient = 36 * n.totient := by
      intro n hn2 hn3
      have h1 : (2 * n).totient = 2 * n.totient := Nat.totient_mul_of_prime_of_dvd Nat.prime_two hn2
      have h2' : (2 * (2 * n)).totient = 2 * (2 * n).totient :=
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_of_dvd_right hn2 2)
      have h3' : (3 * (2 * (2 * n))).totient = 3 * (2 * (2 * n)).totient :=
        Nat.totient_mul_of_prime_of_dvd Nat.prime_three (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hn3 2) 2)
      have h4' : (3 * (3 * (2 * (2 * n)))).totient = 3 * (3 * (2 * (2 * n))).totient :=
        Nat.totient_mul_of_prime_of_dvd Nat.prime_three (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hn3 2) 2) 3)
      have heq : 36 * n = 3 * (3 * (2 * (2 * n))) := by ring
      rw [heq, h4', h3', h2', h1]; ring
    rw [pow_succ', mul_assoc, hstep _ h2' h3', ih]
    ring

lemma nat_div_totient_le_two_pow {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) ≤ (2 : ℝ) ^ n.primeFactors.card := by
  have hprod : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) = (n.totient : ℝ) / (n : ℝ) := by
    have hq := Nat.totient_eq_mul_prod_factors n
    have hcast := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at hcast
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hcast, mul_div_cancel_left₀ _ hn0]
  have hge : (2 : ℝ)⁻¹ ^ n.primeFactors.card ≤ (n.totient : ℝ) / (n : ℝ) := by
    rw [← hprod, ← prod_const]
    refine prod_le_prod (fun _ _ => by positivity) (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n.primeFactors.card) hge
  rw [inv_div, inv_pow, inv_inv] at hinv
  exact hinv

lemma prod_le_sum_pow_card {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    ∏ i : ι, f i ≤ ∑ i : ι, (f i) ^ Fintype.card ι := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image univ f univ_nonempty
  calc
    ∏ i : ι, f i ≤ ∏ _i : ι, f i₀ :=
      prod_le_prod (fun i _ => hf i) (fun i _ => hi₀ i (mem_univ i))
    _ = (f i₀) ^ Fintype.card ι := by rw [prod_const, card_univ]
    _ ≤ ∑ i : ι, (f i) ^ Fintype.card ι :=
      single_le_sum (f := fun i => (f i) ^ Fintype.card ι) (fun i _ => pow_nonneg (hf i) _) (mem_univ i₀)

lemma modEq_finset_prod_iff {s : Finset ℕ} (hpair : (s : Set ℕ).Pairwise Nat.Coprime)
    {a b : ℕ} :
    a ≡ b [MOD ∏ m ∈ s, m] ↔ ∀ m ∈ s, a ≡ b [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert x s hxs ih =>
    rw [prod_insert hxs]
    have hcop : x.Coprime (∏ m ∈ s, m) :=
      Nat.Coprime.prod_right fun m hm =>
        hpair (mem_insert_self x s) (mem_insert_of_mem hm) (fun h => hxs (h ▸ hm))
    have hpair' : (s : Set ℕ).Pairwise Nat.Coprime :=
      hpair.mono (by intro m hm; exact mem_insert_of_mem hm)
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop, ih hpair']
    simp only [mem_insert, forall_eq_or_imp]

end MaynardBrun

/-
Section 3 (Part 2): CRT sieve table construction (`mkTable`), exact evaluation,
Brun-Maynard factorization, Conditions (1)-(7), and `OMA.solution`.
-/

namespace MaynardBrun

open Finset Filter
open MaynardCore (siftedPrimes siftedPrimes_prime siftedPrimes_not_dvd
  localPrimeWeight localPrimeWeight_nonneg primeSubsetValue transposeSieveSets
  selectorPrimes boxArrayWeight boxArrayWeight_support expandedSieveWeight
  expandedSieveWeight_support expandedSieveWeight_abs_le selectorPrimes_union_value_le
  coefficientBound coefficientBound_pos abs_coeff_le_bound abs_tupleBoxWeight_le
  sieveEulerProduct sieveEulerProduct_ge_one sieveEulerProduct_subtype
  exists_sieveEulerProduct_log_bound boxScale boxScale_pos boxMomentPolynomial
  boxMomentPolynomial_one_none boxMomentPolynomial_one_some sieveDegree
  localPairMeanGen localPairMeanGen_empty localPairMeanGen_union_singleton
  localPairMeanGen_two expanded_modelMoment_gen_eq_kernel sieveModelMomentGen
  exists_sieve_model_approximation_gen siftedPrime_square_tail)

/- ### 3D. Auxiliary Helpers for `Fin 105`, Euler Products, and Totients -/

lemma one_add_nat_mul_le_pow {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    1 + (n : ℝ) * w ≤ (1 + w) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ (n : ℝ) * w := by positivity
    nlinarith

lemma real_prod_le_prod_of_subset_of_one_le {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) {f : α → ℝ} (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← prod_sdiff hst]
  exact le_mul_of_one_le_left
    (prod_nonneg fun x hx => le_trans zero_le_one (hf x (hst hx)))
    (one_le_prod fun x hx => hf x (sdiff_subset hx))

lemma modEq_coprime_iff {a b m : ℕ} (h : a ≡ b [MOD m]) : a.Coprime m ↔ b.Coprime m := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm a m, Nat.gcd_comm b m, Nat.gcd_rec m a, Nat.gcd_rec m b, h]

lemma totient_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [prod_insert hps, prod_insert hps]
    have hp : p.Prime := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs' q hq)).mpr (fun h => hps (h ▸ hq))
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, ih hs']

lemma boxMomentPolynomial_some_eq_of_perm {L : ℕ} (hL : 0 < L)
    (c : (Fin 105 → Fin L) → ℝ)
    (hperm : ∀ (σ : Equiv.Perm (Fin 105)) (a : Fin 105 → Fin L), c (a ∘ σ) = c a)
    (m : Fin 105) :
    boxMomentPolynomial c (some m) (fun _ => 1) =
      ∑ a ∈ (univ : Finset (Fin 105 → Fin L)).filter (fun a => a ⟨0, by decide⟩ = ⟨0, hL⟩),
        (∑ j : Fin L, c (Function.update a ⟨0, by decide⟩ j)) ^ 2 := by
  rw [boxMomentPolynomial_one_some c m ⟨0, hL⟩]
  rw [show (⟨0, by decide⟩ : Fin 105) = 0 from rfl]
  let σ : Equiv.Perm (Fin 105) := Equiv.swap (0 : Fin 105) m
  refine sum_nbij' (fun a => a ∘ σ) (fun a => a ∘ σ) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [σ, Function.comp_apply] using (mem_filter.mp ha).2
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [σ, Function.comp_apply] using (mem_filter.mp ha).2
  · intro a _; funext i; simp [σ]
  · intro a _; funext i; simp [σ]
  · intro a _
    refine congrArg (· ^ 2) (sum_congr rfl fun j _ => ?_)
    have hupd : Function.update (a ∘ σ) (0 : Fin 105) j = (Function.update a m j) ∘ σ := by
      funext i
      by_cases hi : i = (0 : Fin 105)
      · subst hi; simp [σ]
      · have hsi : σ i ≠ m := by
          intro h
          apply hi
          have := congrArg σ h
          simpa [σ] using this
        simp [Function.update_of_ne hi, Function.update_of_ne hsi]
    rw [hupd, hperm σ (Function.update a m j)]

noncomputable def singletonToOption {n : ℕ} (s : Finset (Fin n)) : Option (Fin n) :=
  if h : s.Nonempty then some (Classical.choose h) else none

lemma singletonToOption_eq_of_card_le_one {n : ℕ} {s₁ s₂ : Finset (Fin n)}
    (h₁ : s₁.card ≤ 1) (h₂ : s₂.card ≤ 1)
    (heq : singletonToOption s₁ = singletonToOption s₂) :
    s₁ = s₂ := by
  unfold singletonToOption at heq
  by_cases hne1 : s₁.Nonempty
  · by_cases hne2 : s₂.Nonempty
    · rw [dif_pos hne1, dif_pos hne2] at heq
      have hm : Classical.choose hne1 = Classical.choose hne2 := Option.some.inj heq
      have he1 : s₁ = {Classical.choose hne1} :=
        (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (Classical.choose_spec hne1)) (by simpa using h₁)).symm
      have he2 : s₂ = {Classical.choose hne2} :=
        (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (Classical.choose_spec hne2)) (by simpa using h₂)).symm
      rw [he1, he2, hm]
    · rw [dif_pos hne1, dif_neg hne2] at heq
      exact absurd heq (Option.some_ne_none _)
  · by_cases hne2 : s₂.Nonempty
    · rw [dif_neg hne1, dif_pos hne2] at heq
      exact absurd heq.symm (Option.some_ne_none _)
    · rw [not_nonempty_iff_eq_empty.mp hne1, not_nonempty_iff_eq_empty.mp hne2]

lemma local_pair_sum_le_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℝ} (hw : 0 ≤ w) :
    (∑ ab : Finset ι × Finset ι,
      if (ab.1 ∪ ab.2).card ≤ 1 then (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else w) else 0) ≤
      (1 + w) ^ (3 * Fintype.card ι) := by
  let S₀ : Finset (Finset ι × Finset ι) := {(∅, ∅)}
  let S₁ : Finset (Finset ι × Finset ι) :=
    univ.filter (fun ab => (ab.1 ∪ ab.2).card = 1)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro ab hab0 hab1
    rw [mem_singleton.mp hab0] at hab1
    simp [S₁] at hab1
  have hsum : (∑ ab : Finset ι × Finset ι,
      if (ab.1 ∪ ab.2).card ≤ 1 then (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else w) else 0) =
      1 + (S₁.card : ℝ) * w := by
    rw [← sum_subset (s₁ := S₀ ∪ S₁) (s₂ := univ) (subset_univ _)]
    · rw [sum_union hdisj]
      have h0 : ∑ ab ∈ S₀, (if (ab.1 ∪ ab.2).card ≤ 1 then (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else w) else 0) = 1 := by
        simp [S₀]
      have h1 : ∑ ab ∈ S₁, (if (ab.1 ∪ ab.2).card ≤ 1 then (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else w) else 0) =
          (S₁.card : ℝ) * w := by
        have hpt : ∀ ab ∈ S₁, (if (ab.1 ∪ ab.2).card ≤ 1 then (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else w) else 0) = w := by
          intro ab hab
          have hc : (ab.1 ∪ ab.2).card = 1 := (mem_filter.mp hab).2
          have hne : ab.1 ∪ ab.2 ≠ ∅ := by intro h; rw [h, card_empty] at hc; omega
          rw [if_pos (by omega), if_neg hne]
        rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul]
      rw [h0, h1]
    · intro ab _ hnab
      by_cases hle : (ab.1 ∪ ab.2).card ≤ 1
      · exfalso
        by_cases hem : ab.1 ∪ ab.2 = ∅
        · have hpair : ab = (∅, ∅) := by
            rcases ab with ⟨a, b⟩
            simp only [union_eq_empty] at hem
            rw [hem.1, hem.2]
          exact hnab (mem_union_left _ (mem_singleton.mpr hpair))
        · have hc : (ab.1 ∪ ab.2).card = 1 := by
            have hpos : 0 < (ab.1 ∪ ab.2).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hem)
            omega
          exact hnab (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hc⟩))
      · rw [if_neg hle]
  let trip : ι → Finset (Finset ι × Finset ι) := fun i => {({i}, ∅), (∅, {i}), ({i}, {i})}
  let T₁ : Finset (Finset ι × Finset ι) := (univ : Finset ι).biUnion trip
  have hsub : S₁ ⊆ T₁ := by
    intro ⟨a, b⟩ hab
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (mem_filter.mp hab).2
    refine mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
    have ha : a ⊆ {i} := hi ▸ subset_union_left
    have hb : b ⊆ {i} := hi ▸ subset_union_right
    rcases Finset.subset_singleton_iff.mp ha with rfl | rfl <;>
    rcases Finset.subset_singleton_iff.mp hb with rfl | rfl
    · simp at hi
    · simp [trip]
    · simp [trip]
    · simp [trip]
  have hcard : S₁.card ≤ 3 * Fintype.card ι := by
    have h1 : S₁.card ≤ T₁.card := card_le_card hsub
    have h2 : T₁.card ≤ ∑ i : ι, (trip i).card := card_biUnion_le
    have h3 : ∑ i : ι, (trip i).card ≤ ∑ _i : ι, 3 := by
      refine sum_le_sum fun i _ => ?_
      dsimp only [trip]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
    have h4 : ∑ _i : ι, 3 = 3 * Fintype.card ι := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    omega
  rw [hsum]
  calc
    1 + (S₁.card : ℝ) * w ≤ 1 + ((3 * Fintype.card ι : ℕ) : ℝ) * w := by
      have hc : (S₁.card : ℝ) ≤ ((3 * Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hcard
      nlinarith
    _ ≤ (1 + w) ^ (3 * Fintype.card ι) := one_add_nat_mul_le_pow hw (3 * Fintype.card ι)

/- ### 3E. CRT Table Construction and Properties -/

section SieveTable

variable {W : ℕ} {R_s : ℝ}

noncomputable def pairPrimes (d₁ d₂ : siftedPrimes W R_s → Finset (Fin 105)) : Finset (siftedPrimes W R_s) :=
  selectorPrimes d₁ ∪ selectorPrimes d₂

lemma mem_pairPrimes_iff (d₁ d₂ : siftedPrimes W R_s → Finset (Fin 105)) (p : siftedPrimes W R_s) :
    p ∈ pairPrimes d₁ d₂ ↔ d₁ p ∪ d₂ p ≠ ∅ := by
  simp only [pairPrimes, selectorPrimes, mem_union, mem_filter, mem_univ, true_and,
    ne_eq, union_eq_empty, not_and_or]

noncomputable def triplePrimes
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) : Finset (siftedPrimes W R_s) :=
  x.1 ∪ pairPrimes x.2.1 x.2.2

noncomputable def modOf (W : ℕ) {R_s : ℝ}
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) : ℕ :=
  W * primeSubsetValue (triplePrimes x)

lemma modOf_pos (hW : 0 < W)
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) :
    0 < modOf W x :=
  Nat.mul_pos hW (Finset.prod_pos fun p _ => (siftedPrimes_prime p.2).pos)

lemma W_not_mem_image_val (s : Finset (siftedPrimes W R_s)) :
    W ∉ s.image Subtype.val := by
  intro h
  obtain ⟨p, _, hpW⟩ := mem_image.mp h
  exact siftedPrimes_not_dvd p.2 (by rw [hpW])

lemma prod_insert_image_val (s : Finset (siftedPrimes W R_s)) :
    ∏ m ∈ insert W (s.image Subtype.val), m = W * primeSubsetValue s := by
  rw [prod_insert (W_not_mem_image_val s), prod_image (fun _ _ _ _ h => Subtype.ext h)]
  rfl

lemma moduli_ne_zero (hW : 0 < W) (s : Finset (siftedPrimes W R_s)) :
    ∀ m ∈ insert W (s.image Subtype.val), m ≠ 0 := by
  intro m hm
  rcases mem_insert.mp hm with rfl | hm'
  · exact hW.ne'
  · obtain ⟨p, _, rfl⟩ := mem_image.mp hm'
    exact (siftedPrimes_prime p.2).ne_zero

lemma moduli_pairwise_coprime (s : Finset (siftedPrimes W R_s)) :
    ((insert W (s.image Subtype.val) : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · exact (hab rfl).elim
  · obtain ⟨q, _, rfl⟩ := mem_image.mp hb'
    exact ((siftedPrimes_prime q.2).coprime_iff_not_dvd.mpr (siftedPrimes_not_dvd q.2)).symm
  · obtain ⟨p, _, rfl⟩ := mem_image.mp ha'
    exact (siftedPrimes_prime p.2).coprime_iff_not_dvd.mpr (siftedPrimes_not_dvd p.2)
  · obtain ⟨p, _, rfl⟩ := mem_image.mp ha'
    obtain ⟨q, _, rfl⟩ := mem_image.mp hb'
    exact (Nat.coprime_primes (siftedPrimes_prime p.2) (siftedPrimes_prime q.2)).mpr hab

noncomputable def targetRes (W ν : ℕ) {R_s : ℝ}
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) (m : ℕ) : ℕ :=
  if m = W then ν
  else if h : m ∈ siftedPrimes W R_s then
    if ⟨m, h⟩ ∈ x.1 then 0
    else if hne : (x.2.1 ⟨m, h⟩ ∪ x.2.2 ⟨m, h⟩).Nonempty then
      formRoot m ((Classical.choose hne).val + 1)
    else 0
  else 0

noncomputable def resOf (W ν : ℕ) (hW : 0 < W) {R_s : ℝ}
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) : ℕ :=
  (Nat.chineseRemainderOfFinset (targetRes W ν x) id
    (insert W ((triplePrimes x).image Subtype.val))
    (moduli_ne_zero hW _) (moduli_pairwise_coprime _)).val % modOf W x

lemma resOf_lt (hW : 0 < W) (ν : ℕ)
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) :
    resOf W ν hW x < modOf W x :=
  Nat.mod_lt _ (modOf_pos hW x)

lemma modEq_resOf_iff (hW : 0 < W) (ν : ℕ)
    (hbig : ∀ p ∈ siftedPrimes W R_s, 36 ^ 105 < p)
    {x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))}
    (hcard : ∀ p : siftedPrimes W R_s, (x.2.1 p ∪ x.2.2 p).card ≤ 1)
    (hdisj : ∀ p ∈ x.1, x.2.1 p ∪ x.2.2 p = ∅) (n : ℕ) :
    n ≡ resOf W ν hW x [MOD modOf W x] ↔
      n ≡ ν [MOD W] ∧
      (∀ p ∈ x.1, (p : ℕ) ∣ n) ∧
      (∀ p : siftedPrimes W R_s, ∀ i ∈ x.2.1 p ∪ x.2.2 p, (p : ℕ) ∣ 36 ^ (i.val + 1) * n + 1) := by
  let S := insert W ((triplePrimes x).image Subtype.val)
  let cr := Nat.chineseRemainderOfFinset (targetRes W ν x) id S
    (moduli_ne_zero hW _) (moduli_pairwise_coprime _)
  have hprod : ∏ m ∈ S, m = modOf W x := prod_insert_image_val (triplePrimes x)
  have hcr_mod : resOf W ν hW x ≡ cr.val [MOD modOf W x] := Nat.mod_modEq cr.val (modOf W x)
  have hiff1 : n ≡ resOf W ν hW x [MOD modOf W x] ↔ ∀ m ∈ S, n ≡ targetRes W ν x m [MOD m] := by
    calc
      n ≡ resOf W ν hW x [MOD modOf W x]
          ↔ n ≡ cr.val [MOD modOf W x] := ⟨fun h => h.trans hcr_mod, fun h => h.trans hcr_mod.symm⟩
      _ ↔ n ≡ cr.val [MOD ∏ m ∈ S, m] := by rw [hprod]
      _ ↔ ∀ m ∈ S, n ≡ cr.val [MOD m] := modEq_finset_prod_iff (moduli_pairwise_coprime _)
      _ ↔ ∀ m ∈ S, n ≡ targetRes W ν x m [MOD m] := by
        refine forall₂_congr fun m hm => ?_
        have hcm : cr.val ≡ targetRes W ν x m [MOD m] := cr.property m hm
        exact ⟨fun h => h.trans hcm, fun h => h.trans hcm.symm⟩
  rw [hiff1]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · have := hall W (mem_insert_self W _)
      simpa [targetRes] using this
    · intro p hp
      have hm : (p : ℕ) ∈ S := mem_insert_of_mem (mem_image.mpr ⟨p, mem_union_left _ hp, rfl⟩)
      have hpW : (p : ℕ) ≠ W := fun h => siftedPrimes_not_dvd p.2 (by rw [h])
      have hmod := hall (p : ℕ) hm
      simp only [targetRes, if_neg hpW, dif_pos p.2, if_pos hp] at hmod
      exact Nat.modEq_zero_iff_dvd.mp hmod
    · intro p i hi
      have hne : (x.2.1 p ∪ x.2.2 p).Nonempty := ⟨i, hi⟩
      have hpU : p ∈ pairPrimes x.2.1 x.2.2 := (mem_pairPrimes_iff _ _ p).mpr hne.ne_empty
      have hp_not_e : p ∉ x.1 := fun hpe => hne.ne_empty (hdisj p hpe)
      have hm : (p : ℕ) ∈ S := mem_insert_of_mem (mem_image.mpr ⟨p, mem_union_right _ hpU, rfl⟩)
      have hpW : (p : ℕ) ≠ W := fun h => siftedPrimes_not_dvd p.2 (by rw [h])
      have hmod := hall (p : ℕ) hm
      simp only [targetRes, if_neg hpW, dif_pos p.2, if_neg hp_not_e, dif_pos hne] at hmod
      have heq_i : Classical.choose hne = i :=
        Finset.card_le_one.mp (hcard p) _ (Classical.choose_spec hne) _ hi
      rw [heq_i] at hmod
      exact (dvd_form_iff_modEq_formRoot (siftedPrimes_prime p.2) (hbig p p.2)).mpr hmod
  · rintro ⟨hWmod, he_dvd, hd_dvd⟩ m hm
    rcases mem_insert.mp hm with rfl | hm'
    · simpa [targetRes] using hWmod
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hm'
      have hpW : (p : ℕ) ≠ W := fun h => siftedPrimes_not_dvd p.2 (by rw [h])
      rcases mem_union.mp hp with hpe | hpU
      · simp only [targetRes, if_neg hpW, dif_pos p.2, if_pos hpe]
        exact Nat.modEq_zero_iff_dvd.mpr (he_dvd p hpe)
      · have hne : (x.2.1 p ∪ x.2.2 p).Nonempty :=
          nonempty_iff_ne_empty.mpr ((mem_pairPrimes_iff _ _ p).mp hpU)
        have hp_not_e : p ∉ x.1 := fun hpe => hne.ne_empty (hdisj p hpe)
        simp only [targetRes, if_neg hpW, dif_pos p.2, if_neg hp_not_e, dif_pos hne]
        exact (dvd_form_iff_modEq_formRoot (siftedPrimes_prime p.2) (hbig p p.2)).mp
          (hd_dvd p (Classical.choose hne) (Classical.choose_spec hne))

lemma coprime_form_resOf_iff (hW : 0 < W) {ν : ℕ}
    (hν : ∀ i ∈ Icc 1 105, (36 ^ i * ν + 1).Coprime W)
    (hbig : ∀ p ∈ siftedPrimes W R_s, 36 ^ 105 < p)
    {x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))}
    (hcard : ∀ p : siftedPrimes W R_s, (x.2.1 p ∪ x.2.2 p).card ≤ 1)
    (hdisj : ∀ p ∈ x.1, x.2.1 p ∪ x.2.2 p = ∅)
    (m : Fin 105) :
    (36 ^ (m.val + 1) * resOf W ν hW x + 1).Coprime (36 ^ (m.val + 1) * modOf W x) ↔
      ∀ p : siftedPrimes W R_s, m ∉ x.2.1 p ∪ x.2.2 p := by
  have hself := (modEq_resOf_iff hW ν hbig hcard hdisj (resOf W ν hW x)).mp rfl
  rcases hself with ⟨hWmod, he_dvd, hd_dvd⟩
  have hcop36 : (36 ^ (m.val + 1) * resOf W ν hW x + 1).Coprime (36 ^ (m.val + 1)) := by
    rw [Nat.coprime_comm]
    simpa [mul_comm] using (Nat.coprime_mul_left_add_right (36 ^ (m.val + 1)) (resOf W ν hW x) 1).mpr
      (Nat.coprime_one_right _)
  have hcopW : (36 ^ (m.val + 1) * resOf W ν hW x + 1).Coprime W := by
    have hm1 : m.val + 1 ∈ Icc 1 105 := mem_Icc.mpr ⟨by omega, by omega⟩
    have hmod : 36 ^ (m.val + 1) * resOf W ν hW x + 1 ≡ 36 ^ (m.val + 1) * ν + 1 [MOD W] :=
      (hWmod.mul_left _).add_right 1
    exact (modEq_coprime_iff hmod).mpr (hν (m.val + 1) hm1)
  rw [Nat.coprime_mul_iff_right, and_iff_right hcop36]
  unfold modOf
  rw [Nat.coprime_mul_iff_right, and_iff_right hcopW]
  unfold primeSubsetValue
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro hall p hm_in
    have hpU : p ∈ pairPrimes x.2.1 x.2.2 :=
      (mem_pairPrimes_iff _ _ p).mpr (Finset.nonempty_iff_ne_empty.mp ⟨m, hm_in⟩)
    have hcop_p := hall p (mem_union_right _ hpU)
    have hdvd_p := hd_dvd p m hm_in
    exact (siftedPrimes_prime p.2).coprime_iff_not_dvd.mp hcop_p.symm hdvd_p
  · intro hnot p hp
    refine ((siftedPrimes_prime p.2).coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd_m
    rcases mem_union.mp hp with hpe | hpU
    · exact not_dvd_self_and_form (siftedPrimes_prime p.2) (he_dvd p hpe) hdvd_m
    · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr ((mem_pairPrimes_iff _ _ p).mp hpU)
      have hjm : j ≠ m := fun h => hnot p (h ▸ hj)
      have hne_val : j.val + 1 ≠ m.val + 1 := fun h => hjm (Fin.ext (by omega))
      exact not_dvd_both_forms (siftedPrimes_prime p.2) (hbig p p.2)
        (mem_Icc.mpr ⟨by omega, by omega⟩) (mem_Icc.mpr ⟨by omega, by omega⟩) hne_val
        (hd_dvd p j hj) hdvd_m

lemma totient_modOf_eq
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) :
    (modOf W x).totient = W.totient * ∏ p ∈ triplePrimes x, ((p : ℕ) - 1) := by
  have hcop : W.Coprime (primeSubsetValue (triplePrimes x)) :=
    Nat.Coprime.prod_right fun p _ =>
      ((siftedPrimes_prime p.2).coprime_iff_not_dvd.mpr (siftedPrimes_not_dvd p.2)).symm
  unfold modOf
  rw [Nat.totient_mul hcop]
  congr 1
  have himg : primeSubsetValue (triplePrimes x) = ∏ q ∈ (triplePrimes x).image Subtype.val, q := by
    unfold primeSubsetValue
    exact (prod_image (f := fun q : ℕ => q) (g := Subtype.val) (fun _ _ _ _ h => Subtype.ext h)).symm
  rw [himg, totient_prod_primes _ (fun q hq => by
    obtain ⟨p, _, rfl⟩ := mem_image.mp hq; exact siftedPrimes_prime p.2)]
  rw [prod_image (fun _ _ _ _ h => Subtype.ext h)]

end SieveTable

/- ### 3F. Final Proof of `OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.H4` -/

lemma real_log_log_sq_le_small_mul_log (C₁ C₂ : ℝ) :
    ∀ᶠ X : ℕ in atTop, C₁ + C₂ * (Real.log (Real.log X)) ^ 2 ≤ ((1 : ℝ) / 100000) * Real.log X := by
  have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < (1 : ℝ) / (200000 * (max C₂ 0 + 1)) by positivity)
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually ho,
    hlog.eventually (eventually_ge_atTop (max 2 (200000 * max C₁ 0)))] with X hX hbig
  have hl2 : 2 ≤ Real.log X := le_trans (le_max_left _ _) hbig
  have hlC : 200000 * max C₁ 0 ≤ Real.log X := le_trans (le_max_right _ _) hbig
  have hlpos : 0 < Real.log X := by linarith
  have hllpos : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
  simp only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (Real.log (Real.log X))), abs_of_pos hlpos] at hX
  have h1 : C₁ ≤ (1 : ℝ) / 200000 * Real.log X := by
    have := le_max_left C₁ 0; linarith
  have h2 : C₂ * (Real.log (Real.log X)) ^ 2 ≤ (1 : ℝ) / 200000 * Real.log X := by
    have hC2 : C₂ ≤ max C₂ 0 + 1 := by linarith [le_max_left C₂ 0]
    have hMpos : 0 < max C₂ 0 + 1 := by positivity
    calc
      C₂ * (Real.log (Real.log X)) ^ 2
          ≤ (max C₂ 0 + 1) * (Real.log (Real.log X)) ^ 2 :=
            mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)
      _ ≤ (max C₂ 0 + 1) * ((1 : ℝ) / (200000 * (max C₂ 0 + 1)) * Real.log X) :=
            mul_le_mul_of_nonneg_left hX hMpos.le
      _ = (1 : ℝ) / 200000 * Real.log X := by field_simp [hMpos.ne']
  linarith

set_option maxHeartbeats 2400000 in
theorem main_H4 : OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.H4 := by
  classical
  intro h3
  obtain ⟨L, hL, c_box, hc_supp, hc_perm, hI_pos, hJ0_pos, hgap_box⟩ :=
    CertDiscrete.exists_boxPoly_of_H3 h3
  let I_box : ℝ := ∑ a : Fin 105 → Fin L, (c_box a) ^ 2
  let J₀_box : ℝ :=
    ∑ a ∈ (univ : Finset (Fin 105 → Fin L)).filter (fun a => a ⟨0, by decide⟩ = ⟨0, hL⟩),
      (∑ j : Fin L, c_box (Function.update a ⟨0, by decide⟩ j)) ^ 2
  have hI_pos' : 0 < I_box := hI_pos
  have hJ0_pos' : 0 < J₀_box := hJ0_pos
  have hgap_box' : (40018 : ℝ) / 10000 * I_box < ((105 : ℝ) / (L : ℝ)) * J₀_box := hgap_box
  let ε : ℝ := min (I_box / 1000000) (J₀_box / 1000000)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεI : ε ≤ I_box / 1000000 := min_le_left _ _
  have hεJ : ε ≤ J₀_box / 1000000 := min_le_right _ _
  obtain ⟨D_sieve, hDs5, happrox_raw⟩ :=
    exists_sieve_model_approximation_gen hL c_box hε
  let D₁ : ℕ := max D_sieve (max 1000000 (36 ^ 105))
  have hD₁_ge_sieve : D_sieve ≤ D₁ := le_max_left _ _
  have hD₁_ge_1e6 : 1000000 ≤ D₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hD₁_ge_36 : 36 ^ 105 ≤ D₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hD₁_pos : 0 < D₁ := by omega
  let W : ℕ := primorialUpTo D₁
  have hW_pos : 0 < W := primorialUpTo_pos D₁
  have hW_dvd : ∀ p ≤ D₁, p.Prime → p ∣ W := fun p hp hpr => dvd_primorialUpTo hpr hp
  have hW_dvd_sieve : ∀ p ≤ D_sieve, p.Prime → p ∣ W := fun p hp hpr =>
    hW_dvd p (le_trans hp hD₁_ge_sieve) hpr
  have h2W : 2 ∣ W := hW_dvd 2 (by omega) Nat.prime_two
  have h3W : 3 ∣ W := hW_dvd 3 (by omega) Nat.prime_three
  obtain ⟨ν, hν_cop, hν_forms⟩ := exists_admissible_residue D₁
  obtain ⟨A₀, hA₀_pos, hEP_bound⟩ := exists_sieveEulerProduct_log_bound hW_pos
  have happrox := happrox_raw W hW_pos hW_dvd_sieve
  let C_box : ℝ := coefficientBound c_box
  have hC_box_pos : 0 < C_box := coefficientBound_pos c_box
  -- Return k = 16^105 and K = 425 (completely independent of B!)
  refine ⟨16 ^ 105, 425, fun B => ?_⟩
  apply Filter.Eventually.frequently
  let R_s_fn : ℕ → ℝ := fun X => (X : ℝ) ^ ((249945 : ℝ) / 1000000)
  have hRs_tendsto : Tendsto R_s_fn atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (249945 : ℝ) / 1000000)).comp
      tendsto_natCast_atTop_atTop
  have hlog_tendsto : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_tendsto : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tendsto
  have hB_o : ∀ᶠ X : ℕ in atTop, Real.log X ^ B + (W : ℝ) + 2 ≤ R_s_fn X := by
    have ho := (isLittleO_log_rpow_rpow_atTop (B : ℝ)
      (show (0 : ℝ) < (249945 : ℝ) / 1000000 by norm_num)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually ho,
      eventually_gt_atTop (1 : ℕ),
      hRs_tendsto.eventually (eventually_ge_atTop (2 * ((W : ℝ) + 2)))] with X hX hX1 hRsbig
    have hX1' : (1 : ℝ) < X := by exact_mod_cast hX1
    have hlpos : 0 < Real.log X := Real.log_pos hX1'
    simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (pow_pos hlpos B),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] at hX
    dsimp only [R_s_fn] at hRsbig ⊢
    linarith
  have hlog_mod : ∀ᶠ X : ℕ in atTop,
      Real.log (W : ℝ) + (1206 * ((B : ℝ) + 1)) * (Real.log (Real.log X)) ^ 2 ≤
        ((1 : ℝ) / 100000) * Real.log X :=
    real_log_log_sq_le_small_mul_log (Real.log (W : ℝ)) (1206 * ((B : ℝ) + 1))
  -- Constants for large-log threshold
  let M_c4 : ℝ := 7 * (C_box * A₀ ^ 105) ^ 4 + 7
  let M_brun : ℝ := C_box ^ 2 * A₀ ^ 528
  let c_U : ℝ := ((W.totient : ℝ) / (W : ℝ)) * ((249945 : ℝ) / 1000000) / (L : ℝ)
  have hc_U_pos : 0 < c_U := by
    have hWt : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW_pos
    have hW' : (0 : ℝ) < W := by exact_mod_cast hW_pos
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    dsimp only [c_U]; positivity
  let c_scale : ℝ := c_U ^ 105 / ((W : ℝ) * A₀)
  have hc_scale_pos : 0 < c_scale := by
    have hW' : (0 : ℝ) < W := by exact_mod_cast hW_pos
    dsimp only [c_scale]; positivity
  let c_Lmain : ℝ := ((999996 : ℝ) / 1000000) * (c_U ^ 106 / ((W.totient : ℝ) * A₀)) * (J₀_box - ε)
  have hc_Lmain_pos : 0 < c_Lmain := by
    have hWt : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW_pos
    have hJ : 0 < J₀_box - ε := by linarith
    dsimp only [c_Lmain]; positivity
  let M_thr : ℝ := max (max ((W : ℝ) + 3) (max M_c4 (1000 * M_brun + 2)))
    (max (100000 / (I_box * c_scale)) (2 / c_Lmain))
  filter_upwards [
    eventually_ge_atTop (3 : ℕ),
    hRs_tendsto.eventually (eventually_gt_atTop (2 : ℝ)),
    hRs_tendsto.eventually happrox,
    hB_o,
    hlog_mod,
    hlog_tendsto.eventually (eventually_ge_atTop M_thr),
    hloglog_tendsto.eventually (eventually_ge_atTop (1 : ℝ))
  ] with X hX3 hRs2 happroxX hBoX hlogmodX hlogbig hll1
  -- Unpack thresholds on X
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  have hlog_ge_W3 : (W : ℝ) + 3 ≤ Real.log X :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogbig)
  have hlog_ge_Mc4 : M_c4 ≤ Real.log X :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogbig))
  have hlog_ge_Mbrun : 1000 * M_brun + 2 ≤ Real.log X :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogbig))
  have hlog_ge_scale : 100000 / (I_box * c_scale) ≤ Real.log X :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlogbig)
  have hlog_ge_Lmain : 2 / c_Lmain ≤ Real.log X :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogbig)
  have hlog_ge_2 : (2 : ℝ) ≤ Real.log X := by
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    linarith
  -- Parameters for this X
  let R : ℕ := ⌈Real.log X ^ B⌉₊ + W + 1
  let R_s : ℝ := R_s_fn X
  let r : ℕ := ⌈600 * Real.log (Real.log X)⌉₊ + 1
  let M_neg : ℕ := 2 * r + 1
  let M_pos : ℕ := 2 * r + 2
  have hR_ge_logB : Real.log X ^ B ≤ (R : ℝ) := by
    have hc := Nat.le_ceil (Real.log X ^ B)
    dsimp only [R]; push_cast; linarith
  have hR_ge_2 : (2 : ℝ) ≤ (R : ℝ) := by
    dsimp only [R]; push_cast
    have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW_pos
    have : (0 : ℝ) ≤ (⌈Real.log X ^ B⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hR_le_Rs : (R : ℝ) ≤ R_s := by
    have hceil : (⌈Real.log X ^ B⌉₊ : ℝ) < Real.log X ^ B + 1 :=
      Nat.ceil_lt_add_one (pow_nonneg hlogX_pos.le B)
    dsimp only [R, R_s]; push_cast; linarith
  have hR_le_floor_Rs : R ≤ ⌊R_s⌋₊ := Nat.le_floor hR_le_Rs
  have hRs_le_X : R_s ≤ (X : ℝ) := by
    dsimp only [R_s, R_s_fn]
    exact Real.rpow_le_self_of_one_le hX1.le (by norm_num)
  have hR_le_X : (R : ℝ) ≤ (X : ℝ) := hR_le_Rs.trans hRs_le_X
  have hlogR_le_logX : Real.log (R : ℝ) ≤ Real.log X :=
    Real.log_le_log (by linarith) hR_le_X
  have hlogRs_eq : Real.log R_s = ((249945 : ℝ) / 1000000) * Real.log X := by
    dsimp only [R_s, R_s_fn]
    rw [Real.log_rpow hXpos]
  have hlogRs_le_logX : Real.log R_s ≤ Real.log X := by rw [hlogRs_eq]; nlinarith
  -- Modulus upper bound: W * R ^ M_pos * R_s ^ 2 ≤ X ^ (4999 / 10000)
  have hR_le_logB1 : (R : ℝ) ≤ Real.log X ^ (B + 1) := by
    have hceil : (⌈Real.log X ^ B⌉₊ : ℝ) < Real.log X ^ B + 1 :=
      Nat.ceil_lt_add_one (pow_nonneg hlogX_pos.le B)
    have h1 : (1 : ℝ) ≤ Real.log X ^ B := one_le_pow₀ (by linarith)
    dsimp only [R]; push_cast
    rw [pow_succ]
    nlinarith
  have hMpos_le : (M_pos : ℝ) ≤ 1206 * Real.log (Real.log X) := by
    have hc : (⌈600 * Real.log (Real.log X)⌉₊ : ℝ) < 600 * Real.log (Real.log X) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    dsimp only [M_pos, r]; push_cast; linarith
  have hmod_cap : (W : ℝ) * (R : ℝ) ^ M_pos * R_s ^ 2 ≤ (X : ℝ) ^ ((4999 : ℝ) / 10000) := by
    have hWR_le : (W : ℝ) * (R : ℝ) ^ M_pos ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) := by
      have hposL : 0 < (W : ℝ) * (R : ℝ) ^ M_pos := by positivity
      rw [← Real.exp_log hposL, Real.rpow_def_of_pos hXpos, mul_comm (Real.log X)]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hlogR_le : Real.log (R : ℝ) ≤ ((B : ℝ) + 1) * Real.log (Real.log X) := by
        calc
          Real.log (R : ℝ) ≤ Real.log (Real.log X ^ (B + 1)) :=
            Real.log_le_log (by linarith) hR_le_logB1
          _ = ((B + 1 : ℕ) : ℝ) * Real.log (Real.log X) := Real.log_pow _ _
          _ = ((B : ℝ) + 1) * Real.log (Real.log X) := by push_cast; rfl
      have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by linarith)
      have hprod_le : (M_pos : ℝ) * Real.log (R : ℝ) ≤
          (1206 * ((B : ℝ) + 1)) * (Real.log (Real.log X)) ^ 2 := by
        calc
          (M_pos : ℝ) * Real.log (R : ℝ)
              ≤ (1206 * Real.log (Real.log X)) * (((B : ℝ) + 1) * Real.log (Real.log X)) :=
                mul_le_mul hMpos_le hlogR_le hlogR_nn (by linarith)
          _ = (1206 * ((B : ℝ) + 1)) * (Real.log (Real.log X)) ^ 2 := by ring
      linarith
    have hRs_sq : R_s ^ 2 = (X : ℝ) ^ ((499890 : ℝ) / 1000000) := by
      dsimp only [R_s, R_s_fn]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      norm_num
    calc
      (W : ℝ) * (R : ℝ) ^ M_pos * R_s ^ 2
          ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) * (X : ℝ) ^ ((499890 : ℝ) / 1000000) := by
            rw [hRs_sq]; exact mul_le_mul_of_nonneg_right hWR_le (by positivity)
      _ = (X : ℝ) ^ ((4999 : ℝ) / 10000) := by
            rw [← Real.rpow_add hXpos]; norm_num
  -- Setup T, T_R, y, coeff, Supp, PairCompat, Compat, mkTable
  let T : Finset ℕ := siftedPrimes W R_s
  have hT_prime : ∀ p ∈ T, p.Prime := fun _ hp => siftedPrimes_prime hp
  have hT_pos : ∀ p ∈ T, 0 < p := fun p hp => (hT_prime p hp).pos
  have hT_ge2 : ∀ p ∈ T, 2 ≤ p := fun p hp => (hT_prime p hp).two_le
  have hT_big : ∀ p ∈ T, D₁ < p := fun p hp =>
    lt_of_not_ge fun hle => siftedPrimes_not_dvd hp (hW_dvd p hle (hT_prime p hp))
  have hT_gt36 : ∀ p ∈ T, 36 ^ 105 < p := fun p hp => lt_of_le_of_lt hD₁_ge_36 (hT_big p hp)
  have hT_ge5 : ∀ p ∈ T, 5 ≤ p := fun p hp => by have := hT_big p hp; omega
  let T_R : Finset T := univ.filter (fun p : T => (p : ℕ) < R)
  let y : (T → Finset (Fin 105)) → ℝ := boxArrayWeight R_s c_box
  let coeff : (T → Finset (Fin 105)) → ℝ := expandedSieveWeight (fun p : T => (p : ℕ)) y
  let Supp : Finset (T → Finset (Fin 105)) := univ.filter (fun d => coeff d ≠ 0)
  have hSupp_prop : ∀ d ∈ Supp, (∀ p : T, (d p).card ≤ 1) ∧
      (primeSubsetValue (selectorPrimes d) : ℝ) ≤ R_s := by
    intro d hd
    refine expandedSieveWeight_support hT_pos y R_s ?_ (mem_filter.mp hd).2
    intro r hr
    exact boxArrayWeight_support hT_pos hL (by linarith) c_box hc_supp hr
  let PairCompat : Finset ((T → Finset (Fin 105)) × (T → Finset (Fin 105))) :=
    (Supp ×ˢ Supp).filter (fun d => ∀ p : T, (d.1 p ∪ d.2 p).card ≤ 1)
  let Compat : ℕ → Finset (Finset T × (T → Finset (Fin 105)) × (T → Finset (Fin 105))) :=
    fun M => ((T_R.powerset.filter (fun e => e.card ≤ M)) ×ˢ PairCompat).filter
      (fun x => ∀ p ∈ x.1, x.2.1 p ∪ x.2.2 p = ∅)
  let D_set : Finset ℕ := Icc 1 ⌊(X : ℝ) ^ ((4999 : ℝ) / 10000)⌋₊
  have hCompat_mod : ∀ M ≤ M_pos, ∀ x ∈ Compat M, modOf W x ∈ D_set := by
    intro M hM x hx
    obtain ⟨hmem, hdisj⟩ := mem_filter.mp hx
    obtain ⟨he, hd⟩ := mem_product.mp hmem
    obtain ⟨hesub, hecard⟩ := mem_filter.mp he
    obtain ⟨hdsupp, _⟩ := mem_filter.mp hd
    obtain ⟨hd1, hd2⟩ := mem_product.mp hdsupp
    refine mem_Icc.mpr ⟨modOf_pos hW_pos x, Nat.le_floor ?_⟩
    have hdisj_U : Disjoint x.1 (pairPrimes x.2.1 x.2.2) := by
      rw [Finset.disjoint_left]
      intro p hpe hpU
      exact ((mem_pairPrimes_iff _ _ p).mp hpU) (hdisj p hpe)
    have hval_split : primeSubsetValue (triplePrimes x) =
        primeSubsetValue x.1 * primeSubsetValue (pairPrimes x.2.1 x.2.2) := by
      unfold triplePrimes primeSubsetValue
      exact prod_union hdisj_U
    have he_le : (primeSubsetValue x.1 : ℝ) ≤ (R : ℝ) ^ M_pos := by
      have he_nat : primeSubsetValue x.1 ≤ R ^ x.1.card := by
        unfold primeSubsetValue
        calc
          ∏ p ∈ x.1, (p : ℕ) ≤ ∏ _p ∈ x.1, R :=
            prod_le_prod' fun p hp => Nat.le_of_lt (mem_filter.mp (mem_powerset.mp hesub hp)).2
          _ = R ^ x.1.card := prod_const R
      have hcast : (primeSubsetValue x.1 : ℝ) ≤ (R : ℝ) ^ x.1.card := by exact_mod_cast he_nat
      exact hcast.trans (pow_le_pow_right₀ (by linarith) (hecard.trans hM))
    have hU_le : (primeSubsetValue (pairPrimes x.2.1 x.2.2) : ℝ) ≤ R_s ^ 2 := by
      have hnat := selectorPrimes_union_value_le hT_pos (selectorPrimes x.2.1) (selectorPrimes x.2.2)
      have hcast : (primeSubsetValue (pairPrimes x.2.1 x.2.2) : ℝ) ≤
          (primeSubsetValue (selectorPrimes x.2.1) : ℝ) * (primeSubsetValue (selectorPrimes x.2.2) : ℝ) := by
        exact_mod_cast hnat
      calc
        (primeSubsetValue (pairPrimes x.2.1 x.2.2) : ℝ)
            ≤ (primeSubsetValue (selectorPrimes x.2.1) : ℝ) * (primeSubsetValue (selectorPrimes x.2.2) : ℝ) := hcast
        _ ≤ R_s * R_s := mul_le_mul (hSupp_prop _ hd1).2 (hSupp_prop _ hd2).2 (by positivity) (by linarith)
        _ = R_s ^ 2 := (pow_two R_s).symm
    unfold modOf
    rw [hval_split, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    calc
      (W : ℝ) * (primeSubsetValue x.1 : ℝ) * (primeSubsetValue (pairPrimes x.2.1 x.2.2) : ℝ)
          ≤ (W : ℝ) * (R : ℝ) ^ M_pos * R_s ^ 2 := by
            have h1 : (W : ℝ) * (primeSubsetValue x.1 : ℝ) ≤ (W : ℝ) * (R : ℝ) ^ M_pos :=
              mul_le_mul_of_nonneg_left he_le (by positivity)
            exact mul_le_mul h1 hU_le (by positivity) (by positivity)
      _ ≤ (X : ℝ) ^ ((4999 : ℝ) / 10000) := hmod_cap
  let wtOf : Finset T × (T → Finset (Fin 105)) × (T → Finset (Fin 105)) → ℝ :=
    fun x => (-1 : ℝ) ^ x.1.card * coeff x.2.1 * coeff x.2.2
  let mkTable : ℕ → ℕ → ℕ → ℝ := fun M q b =>
    ∑ x ∈ (Compat M).filter (fun x => modOf W x = q ∧ resOf W ν hW_pos x = b), wtOf x
  let c : ℕ → ℕ → ℝ := mkTable M_neg
  let v : ℕ → ℕ → ℝ := mkTable M_pos
  -- Pointwise bound on |coeff d|
  let M_coeff : ℝ := C_box * (sieveEulerProduct W R_s) ^ 105
  have hM_coeff_pos : 0 < M_coeff := mul_pos hC_box_pos (pow_pos (by linarith [sieveEulerProduct_ge_one W R_s]) 105)
  have hcoeff_le : ∀ d : T → Finset (Fin 105), |coeff d| ≤ M_coeff := by
    intro d
    have hy : ∀ r, |y r| ≤ C_box := fun r =>
      abs_tupleBoxWeight_le (by linarith) c_box hC_box_pos.le (abs_coeff_le_bound c_box) _
    have h1 := expandedSieveWeight_abs_le hT_ge2 y hC_box_pos.le hy d
    rw [sieveEulerProduct_subtype, Fintype.card_fin] at h1
    exact h1
  have hEP_Rs_le : sieveEulerProduct W R_s ≤ A₀ * Real.log X :=
    (hEP_bound R_s hRs2.le).trans (mul_le_mul_of_nonneg_left hlogRs_le_logX hA₀_pos.le)
  have hEP_R_le : sieveEulerProduct W (R : ℝ) ≤ A₀ * Real.log X :=
    (hEP_bound (R : ℝ) hR_ge_2).trans (mul_le_mul_of_nonneg_left hlogR_le_logX hA₀_pos.le)
  have hM_coeff_le_log : M_coeff ≤ (C_box * A₀ ^ 105) * Real.log X ^ 105 := by
    calc
      M_coeff = C_box * (sieveEulerProduct W R_s) ^ 105 := rfl
      _ ≤ C_box * (A₀ * Real.log X) ^ 105 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [sieveEulerProduct_ge_one W R_s]) hEP_Rs_le 105) hC_box_pos.le
      _ = (C_box * A₀ ^ 105) * Real.log X ^ 105 := by rw [mul_pow]; ring
  have hM_coeff4_le : 7 * M_coeff ^ 4 + M_coeff ^ 2 ≤ Real.log X ^ 425 := by
    have hMc4 : M_coeff ^ 4 ≤ (C_box * A₀ ^ 105) ^ 4 * Real.log X ^ 420 := by
      calc
        M_coeff ^ 4 ≤ ((C_box * A₀ ^ 105) * Real.log X ^ 105) ^ 4 :=
          pow_le_pow_left₀ hM_coeff_pos.le hM_coeff_le_log 4
        _ = (C_box * A₀ ^ 105) ^ 4 * Real.log X ^ 420 := by rw [mul_pow, ← pow_mul]
    have hMc2 : M_coeff ^ 2 ≤ M_coeff ^ 4 + 1 := by nlinarith [sq_nonneg (M_coeff ^ 2 - 1)]
    have hl1 : (1 : ℝ) ≤ Real.log X ^ 420 := one_le_pow₀ (by linarith)
    have hl4 : Real.log X ≤ Real.log X ^ 5 := by
      calc Real.log X = Real.log X ^ 1 := (pow_one _).symm
        _ ≤ Real.log X ^ 5 := pow_le_pow_right₀ (by linarith) (by decide)
    calc
      7 * M_coeff ^ 4 + M_coeff ^ 2
          ≤ 7 * M_coeff ^ 4 + (M_coeff ^ 4 + 1) := by linarith
      _ ≤ 7 * ((C_box * A₀ ^ 105) ^ 4 * Real.log X ^ 420) +
          ((C_box * A₀ ^ 105) ^ 4 * Real.log X ^ 420 + Real.log X ^ 420) := by linarith
      _ = (8 * (C_box * A₀ ^ 105) ^ 4 + 1) * Real.log X ^ 420 := by ring
      _ ≤ (M_c4 * Real.log X) * Real.log X ^ 420 := by
          -- 8*a + 1 ≤ (7*a + 7) * 2 ≤ M_c4 * log X
          have h8 : 8 * (C_box * A₀ ^ 105) ^ 4 + 1 ≤ M_c4 * Real.log X := by
            dsimp only [M_c4]
            nlinarith [pow_nonneg (mul_nonneg hC_box_pos.le (pow_nonneg hA₀_pos.le 105)) 4]
          exact mul_le_mul_of_nonneg_right h8 (by positivity)
      _ ≤ Real.log X ^ 2 * Real.log X ^ 420 := by
          have : M_c4 * Real.log X ≤ Real.log X * Real.log X :=
            mul_le_mul_of_nonneg_right hlog_ge_Mc4 hlogX_pos.le
          rw [pow_two]; exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = Real.log X ^ 422 := by rw [← pow_add]
      _ ≤ Real.log X ^ 425 := pow_le_pow_right₀ (by linarith) (by decide)
  -- Fiberwise collapse helper: summing any function g (q, b) * mkTable M q b over D_set × range q
  have hcollapse : ∀ M ≤ M_pos, ∀ g : ℕ → ℕ → ℝ,
      (∑ q ∈ D_set, ∑ b ∈ range q, mkTable M q b * g q b) =
        ∑ x ∈ Compat M, wtOf x * g (modOf W x) (resOf W ν hW_pos x) := by
    intro M hM g
    have hstep1 : ∀ q ∈ D_set,
        (∑ b ∈ range q, mkTable M q b * g q b) =
          ∑ x ∈ (Compat M).filter (fun x => modOf W x = q),
            wtOf x * g (modOf W x) (resOf W ν hW_pos x) := by
      intro q _
      simp_rw [mkTable, sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Compat M).filter (fun x => modOf W x = q))
        (t := range q) (g := fun x => resOf W ν hW_pos x)
        (fun x hx => mem_range.mpr ((mem_filter.mp hx).2 ▸ resOf_lt hW_pos ν x))]
      refine sum_congr rfl fun b _ => ?_
      have hfil : ((Compat M).filter (fun x => modOf W x = q)).filter (fun x => resOf W ν hW_pos x = b) =
          (Compat M).filter (fun x => modOf W x = q ∧ resOf W ν hW_pos x = b) := by
        ext x; simp [and_assoc]
      rw [hfil]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hqx, hbx⟩ := (mem_filter.mp hx).2
      rw [hqx, hbx]
    rw [sum_congr rfl hstep1]
    exact Finset.sum_fiberwise_of_maps_to (g := fun x => modOf W x)
      (fun x hx => hCompat_mod M hM x hx) _
  -- Exact evaluation of w (mkTable M) n
  let divPred : (T → Finset (Fin 105)) → ℕ → Prop :=
    fun d n => ∀ p : T, ∀ i ∈ d p, (p : ℕ) ∣ 36 ^ (i.val + 1) * n + 1
  have heval : ∀ M ≤ M_pos, ∀ n : ℕ,
      (∑ q ∈ D_set, ∑ b ∈ range q, if n ≡ b [MOD q] then mkTable M q b else 0) =
        if n ≡ ν [MOD W] then
          (∑ e ∈ (T_R.filter (fun p : T => (p : ℕ) ∣ n)).powerset.filter (fun e => e.card ≤ M),
            (-1 : ℝ) ^ e.card) *
          (∑ d ∈ Supp.filter (fun d => divPred d n), coeff d) ^ 2
        else 0 := by
    intro M hM n
    have hrw : (∑ q ∈ D_set, ∑ b ∈ range q, if n ≡ b [MOD q] then mkTable M q b else 0) =
        ∑ q ∈ D_set, ∑ b ∈ range q, mkTable M q b * (if n ≡ b [MOD q] then (1 : ℝ) else 0) :=
      sum_congr rfl fun q _ => sum_congr rfl fun b _ => by split_ifs <;> simp
    rw [hrw, hcollapse M hM (fun q b => if n ≡ b [MOD q] then (1 : ℝ) else 0)]
    have hpt : ∀ x ∈ Compat M,
        wtOf x * (if n ≡ resOf W ν hW_pos x [MOD modOf W x] then (1 : ℝ) else 0) =
          if n ≡ resOf W ν hW_pos x [MOD modOf W x] then wtOf x else 0 := by
      intro x _; split_ifs <;> simp
    rw [sum_congr rfl hpt, ← sum_filter]
    by_cases hWmod : n ≡ ν [MOD W]
    · rw [if_pos hWmod]
      let E_n : Finset T := T_R.filter (fun p : T => (p : ℕ) ∣ n)
      let S_n : Finset (T → Finset (Fin 105)) := Supp.filter (fun d => divPred d n)
      have hset : (Compat M).filter (fun x => n ≡ resOf W ν hW_pos x [MOD modOf W x]) =
          (E_n.powerset.filter (fun e => e.card ≤ M)) ×ˢ (S_n ×ˢ S_n) := by
        ext ⟨e, d₁, d₂⟩
        simp only [Compat, PairCompat, E_n, S_n, mem_filter, mem_product, mem_powerset]
        constructor
        · rintro ⟨⟨⟨⟨he_sub, he_card⟩, ⟨⟨hd1, hd2⟩, hcard⟩⟩, hdisj⟩, hmod⟩
          have hiff := (modEq_resOf_iff hW_pos ν hT_gt36 hcard hdisj n).mp hmod
          refine ⟨⟨fun p hp => mem_filter.mpr ⟨he_sub hp, hiff.2.1 p hp⟩, he_card⟩,
            ⟨hd1, fun p i hi => hiff.2.2 p i (mem_union_left _ hi)⟩,
            ⟨hd2, fun p i hi => hiff.2.2 p i (mem_union_right _ hi)⟩⟩
        · rintro ⟨⟨he_sub, he_card⟩, ⟨hd1, hdiv1⟩, ⟨hd2, hdiv2⟩⟩
          have hcard : ∀ p : T, (d₁ p ∪ d₂ p).card ≤ 1 := by
            intro p
            refine Finset.card_le_one.mpr fun i hi j hj => ?_
            by_contra hij
            have hdi : (p : ℕ) ∣ 36 ^ (i.val + 1) * n + 1 :=
              (mem_union.mp hi).elim (hdiv1 p i) (hdiv2 p i)
            have hdj : (p : ℕ) ∣ 36 ^ (j.val + 1) * n + 1 :=
              (mem_union.mp hj).elim (hdiv1 p j) (hdiv2 p j)
            exact not_dvd_both_forms (siftedPrimes_prime p.2) (hT_gt36 p p.2)
              (mem_Icc.mpr ⟨by omega, by omega⟩) (mem_Icc.mpr ⟨by omega, by omega⟩)
              (fun h => hij (Fin.ext (by omega))) hdi hdj
          have hdisj : ∀ p ∈ e, d₁ p ∪ d₂ p = ∅ := by
            intro p hpe
            refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
            have hpn : (p : ℕ) ∣ n := (mem_filter.mp (he_sub hpe)).2
            have hdi : (p : ℕ) ∣ 36 ^ (i.val + 1) * n + 1 :=
              (mem_union.mp hi).elim (hdiv1 p i) (hdiv2 p i)
            exact not_dvd_self_and_form (siftedPrimes_prime p.2) hpn hdi
          have hmod : n ≡ resOf W ν hW_pos (e, d₁, d₂) [MOD modOf W (e, d₁, d₂)] := by
            refine (modEq_resOf_iff hW_pos ν hT_gt36 hcard hdisj n).mpr ⟨hWmod, ?_, ?_⟩
            · intro p hpe; exact (mem_filter.mp (he_sub hpe)).2
            · intro p i hi; exact (mem_union.mp hi).elim (hdiv1 p i) (hdiv2 p i)
          refine ⟨⟨⟨⟨fun p hp => (mem_filter.mp (he_sub hp)).1, he_card⟩,
            ⟨⟨hd1, hd2⟩, hcard⟩⟩, hdisj⟩, hmod⟩
      rw [hset, sum_product, pow_two]
      simp_rw [sum_product, wtOf, mul_assoc, ← mul_sum]
      rw [← sum_mul]
      refine congrArg _ ?_
      rw [← sum_mul]
    · rw [if_neg hWmod]
      refine sum_eq_zero fun x hx => ?_
      exfalso
      obtain ⟨hxC, hmod⟩ := mem_filter.mp hx
      obtain ⟨hmem, hdisj⟩ := mem_filter.mp hxC
      obtain ⟨_, hd⟩ := mem_product.mp hmem
      have hcard := (mem_filter.mp hd).2
      exact hWmod ((modEq_resOf_iff hW_pos ν hT_gt36 hcard hdisj n).mp hmod).1
  -- Provide R, c, v and verify Conditions (1)-(7)!
  refine ⟨R, c, v, hR_ge_logB, ?_, ?_, ?_, ?_, ?_⟩
  -- Condition (2): Roughness
  · intro n _ hwpos p hp hpn
    dsimp only at hwpos
    change 0 < ∑ q ∈ D_set, ∑ b ∈ range q, if n ≡ b [MOD q] then mkTable M_neg q b else 0 at hwpos
    rw [heval M_neg (by omega) n] at hwpos
    by_cases hWmod : n ≡ ν [MOD W]
    · rw [if_pos hWmod] at hwpos
      let E_n : Finset T := T_R.filter (fun q : T => (q : ℕ) ∣ n)
      have hE_empty : E_n = ∅ := by
        by_contra hne
        have hbrun := brun_sum_nonpos_of_odd_of_nonempty (nonempty_iff_ne_empty.mpr hne) r
        have hsq : 0 ≤ (∑ d ∈ Supp.filter (fun d => divPred d n), coeff d) ^ 2 := sq_nonneg _
        have hle : (∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_neg), (-1 : ℝ) ^ e.card) *
            (∑ d ∈ Supp.filter (fun d => divPred d n), coeff d) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hbrun hsq
        linarith
      by_contra hlt
      have hpR : p < R := not_le.mp hlt
      have hnotW : ¬ p ∣ W := by
        intro hpW
        have hcop_n : n.Coprime W := (modEq_coprime_iff hWmod).mpr hν_cop
        exact hp.not_dvd_one (Nat.dvd_gcd hpn hpW |>.trans (by rw [hcop_n.gcd_eq_one]))
      have hpT : p ∈ T := by
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, le_trans hpR.le hR_le_floor_Rs⟩, hp, hnotW⟩
      have hpE : (⟨p, hpT⟩ : T) ∈ E_n :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpR⟩, hpn⟩
      rw [hE_empty] at hpE
      exact notMem_empty _ hpE
    · rw [if_neg hWmod] at hwpos; linarith
  -- Condition (3): Majorization max (w c n) 0 ≤ w v n
  · intro n _
    dsimp only
    change max (∑ q ∈ D_set, ∑ b ∈ range q, if n ≡ b [MOD q] then mkTable M_neg q b else 0) 0 ≤
      ∑ q ∈ D_set, ∑ b ∈ range q, if n ≡ b [MOD q] then mkTable M_pos q b else 0
    rw [heval M_neg (by omega) n, heval M_pos le_rfl n]
    by_cases hWmod : n ≡ ν [MOD W]
    · rw [if_pos hWmod, if_pos hWmod]
      let E_n : Finset T := T_R.filter (fun q : T => (q : ℕ) ∣ n)
      by_cases hE : E_n = ∅
      · have h1 : (∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_neg), (-1 : ℝ) ^ e.card) = 1 := by
          rw [hE]; exact brun_sum_empty M_neg
        have h2 : (∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_pos), (-1 : ℝ) ^ e.card) = 1 := by
          rw [hE]; exact brun_sum_empty M_pos
        rw [h1, h2, one_mul, max_eq_left (sq_nonneg _)]
      · have hneg := brun_sum_nonpos_of_odd_of_nonempty (nonempty_iff_ne_empty.mpr hE) r
        have hpos : 0 ≤ ∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_pos), (-1 : ℝ) ^ e.card := by
          have : M_pos = 2 * (r + 1) := by dsimp only [M_pos]; omega
          rw [this]; exact brun_sum_nonneg_of_even E_n (r + 1)
        have hsq : 0 ≤ (∑ d ∈ Supp.filter (fun d => divPred d n), coeff d) ^ 2 := sq_nonneg _
        have hwc : (∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_neg), (-1 : ℝ) ^ e.card) *
            (∑ d ∈ Supp.filter (fun d => divPred d n), coeff d) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg hsq
        rw [max_eq_right hwc]
        exact mul_nonneg hpos hsq
    · rw [if_neg hWmod, if_neg hWmod, max_self]
  -- Condition (4): Pointwise L² bound
  · intro n _
    dsimp only
    change max (∑ q ∈ D_set, ∑ b ∈ range q, if n ≡ b [MOD q] then mkTable M_neg q b else 0) 0 ^ 2 ≤ _
    rw [heval M_neg (by omega) n]
    have hrhs_nn : 0 ≤ Real.log X ^ 425 *
        ∑ i ∈ range 106, ((16 ^ 105 : ℕ) : ℝ) ^ (if i = 0 then n else 36 ^ i * n + 1).primeFactors.card :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    by_cases hWmod : n ≡ ν [MOD W]
    · rw [if_pos hWmod]
      let E_n : Finset T := T_R.filter (fun q : T => (q : ℕ) ∣ n)
      let S_n : Finset (T → Finset (Fin 105)) := Supp.filter (fun d => divPred d n)
      by_cases hE : E_n = ∅
      · have h1 : (∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_neg), (-1 : ℝ) ^ e.card) = 1 := by
          rw [hE]; exact brun_sum_empty M_neg
        rw [h1, one_mul, max_eq_left (sq_nonneg _)]
        -- Bound S_n.card ≤ ∏ i : Fin 105, 2 ^ ω(36^(i+1)*n + 1)
        let target (i : Fin 105) : Finset (Finset ℕ) := (36 ^ (i.val + 1) * n + 1).primeFactors.powerset
        let enc : (T → Finset (Fin 105)) → (Fin 105 → Finset ℕ) :=
          fun d i => (transposeSieveSets d i).image Subtype.val
        have henc_maps : Set.MapsTo enc (S_n : Set (T → Finset (Fin 105)))
            (Fintype.piFinset target : Set (Fin 105 → Finset ℕ)) := by
          intro d hd
          have hdiv := (mem_filter.mp hd).2
          refine Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr fun p hp => ?_
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
          have hiq : i ∈ d q := (mem_filter.mp hq).2
          exact Nat.mem_primeFactors.mpr ⟨siftedPrimes_prime q.2, hdiv q i hiq, Nat.succ_ne_zero _⟩
        have henc_inj : Set.InjOn enc (S_n : Set (T → Finset (Fin 105))) := by
          intro d₁ _ d₂ _ heq
          funext p
          ext i
          have hi := congrFun heq i
          have hiff : ∀ d : T → Finset (Fin 105),
              i ∈ d p ↔ (p : ℕ) ∈ enc d i := fun d => by
            constructor
            · intro h; exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
            · intro h
              obtain ⟨q, hq, hqp⟩ := mem_image.mp h
              have : q = p := Subtype.ext hqp
              rw [← this]; exact (mem_filter.mp hq).2
          rw [hiff d₁, hiff d₂, hi]
        have hSn_card : S_n.card ≤ ∏ i : Fin 105, 2 ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card := by
          calc
            S_n.card ≤ (Fintype.piFinset target).card := Finset.card_le_card_of_injOn enc henc_maps henc_inj
            _ = ∏ i : Fin 105, (target i).card := Fintype.card_piFinset target
            _ = ∏ i : Fin 105, 2 ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card :=
              prod_congr rfl fun i _ => card_powerset _
        have hsum_abs : |∑ d ∈ S_n, coeff d| ≤ (S_n.card : ℝ) * M_coeff := by
          calc
            |∑ d ∈ S_n, coeff d| ≤ ∑ d ∈ S_n, |coeff d| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ _d ∈ S_n, M_coeff := sum_le_sum fun d _ => hcoeff_le d
            _ = (S_n.card : ℝ) * M_coeff := by rw [sum_const, nsmul_eq_mul]
        have hpow4 : ((∑ d ∈ S_n, coeff d) ^ 2) ^ 2 ≤ M_coeff ^ 4 * (S_n.card : ℝ) ^ 4 := by
          have hsq : (∑ d ∈ S_n, coeff d) ^ 2 ≤ ((S_n.card : ℝ) * M_coeff) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
          calc
            ((∑ d ∈ S_n, coeff d) ^ 2) ^ 2 ≤ (((S_n.card : ℝ) * M_coeff) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hsq 2
            _ = M_coeff ^ 4 * (S_n.card : ℝ) ^ 4 := by ring
        have hSn4 : (S_n.card : ℝ) ^ 4 ≤
            ∑ i ∈ range 106, ((16 ^ 105 : ℕ) : ℝ) ^ (if i = 0 then n else 36 ^ i * n + 1).primeFactors.card := by
          have h1 : (S_n.card : ℝ) ^ 4 ≤
              ∏ i : Fin 105, (16 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card := by
            have hcast : (S_n.card : ℝ) ≤
                ∏ i : Fin 105, (2 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card := by
              exact_mod_cast hSn_card
            calc
              (S_n.card : ℝ) ^ 4 ≤ (∏ i : Fin 105, (2 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card) ^ 4 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 4
              _ = ∏ i : Fin 105, ((2 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card) ^ 4 :=
                (Finset.prod_pow _ _ _).symm
              _ = ∏ i : Fin 105, (16 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card := by
                refine prod_congr rfl fun i _ => ?_
                rw [← pow_mul, mul_comm _ 4, pow_mul]; norm_num
          have h2 := prod_le_sum_pow_card
            (fun i : Fin 105 => (16 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card)
            (fun _ => by positivity)
          have h3 : (∑ i : Fin 105, ((16 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card) ^ Fintype.card (Fin 105)) =
              ∑ i ∈ Icc 1 105, ((16 ^ 105 : ℕ) : ℝ) ^ (if i = 0 then n else 36 ^ i * n + 1).primeFactors.card := by
            refine sum_nbij' (fun i => i.val + 1) (fun j => ⟨(j - 1) % 105, Nat.mod_lt _ (by decide)⟩)
              ?_ ?_ ?_ ?_ ?_
            · intro i _; exact mem_Icc.mpr ⟨by omega, by omega⟩
            · intro _ _; exact mem_univ _
            · intro i _; apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
            · intro j hj
              have h1 := (mem_Icc.mp hj).1; have h2 := (mem_Icc.mp hj).2
              change (j - 1) % 105 + 1 = j
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            · intro i _
              have hne : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
              rw [if_neg hne, Fintype.card_fin, ← pow_mul, mul_comm _ 105, pow_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hsub : Icc 1 105 ⊆ range 106 := fun j hj =>
            mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)
          exact h1.trans (h2.trans (h3 ▸ sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)))
        have hM4_le : M_coeff ^ 4 ≤ Real.log X ^ 425 := by
          have : 0 ≤ 6 * M_coeff ^ 4 + M_coeff ^ 2 :=
            add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hM_coeff_pos.le 4)) (sq_nonneg M_coeff)
          linarith
        exact hpow4.trans (mul_le_mul hM4_le hSn4 (pow_nonneg (Nat.cast_nonneg _) 4) (pow_nonneg hlogX_pos.le 425))
      · have hneg := brun_sum_nonpos_of_odd_of_nonempty (nonempty_iff_ne_empty.mpr hE) r
        have hwc : (∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_neg), (-1 : ℝ) ^ e.card) *
            (∑ d ∈ S_n, coeff d) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)
        rw [max_eq_right hwc, zero_pow (by decide : 2 ≠ 0)]
        exact hrhs_nn
    · rw [if_neg hWmod, max_self, zero_pow (by decide : 2 ≠ 0)]
      exact hrhs_nn
  -- Condition (5): Row L¹/L² bound
  · intro i hi q hq
    have hq_pos : 0 < q := (mem_Icc.mp hq).1
    have hrow_sum : ∀ M : ℕ, (∑ b ∈ range q, |mkTable M q b|) ≤
        M_coeff ^ 2 * (22472 : ℝ) ^ q.primeFactors.card := by
      intro M
      let Fib := (Compat M).filter (fun x => modOf W x = q)
      have h1 : (∑ b ∈ range q, |mkTable M q b|) ≤ ∑ x ∈ Fib, |wtOf x| := by
        calc
          ∑ b ∈ range q, |mkTable M q b|
              ≤ ∑ b ∈ range q, ∑ x ∈ (Compat M).filter (fun x => modOf W x = q ∧ resOf W ν hW_pos x = b), |wtOf x| :=
                sum_le_sum fun b _ => abs_sum_le_sum_abs _ _
          _ = ∑ b ∈ range q, ∑ x ∈ Fib.filter (fun x => resOf W ν hW_pos x = b), |wtOf x| := by
                refine sum_congr rfl fun b _ => sum_congr (by ext x; simp [Fib, and_assoc]) (fun _ _ => rfl)
          _ = ∑ x ∈ Fib, |wtOf x| :=
                Finset.sum_fiberwise_of_maps_to (fun x hx => mem_range.mpr ((mem_filter.mp hx).2 ▸ resOf_lt hW_pos ν x)) _
      have h2 : ∑ x ∈ Fib, |wtOf x| ≤ (Fib.card : ℝ) * M_coeff ^ 2 := by
        calc
          ∑ x ∈ Fib, |wtOf x| ≤ ∑ _x ∈ Fib, M_coeff ^ 2 := by
            refine sum_le_sum fun x _ => ?_
            dsimp only [wtOf]
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, pow_two]
            exact mul_le_mul (hcoeff_le _) (hcoeff_le _) (abs_nonneg _) hM_coeff_pos.le
          _ = (Fib.card : ℝ) * M_coeff ^ 2 := by rw [sum_const, nsmul_eq_mul]
      -- Injective encoding of Fib into (q.primeFactors → Bool × Option (Fin 105) × Option (Fin 105))
      let enc : (Finset T × (T → Finset (Fin 105)) × (T → Finset (Fin 105))) →
          (q.primeFactors → Bool × Option (Fin 105) × Option (Fin 105)) :=
        fun x p =>
          (decide (∃ h : (p : ℕ) ∈ T, ⟨p, h⟩ ∈ x.1),
           if h : (p : ℕ) ∈ T then singletonToOption (x.2.1 ⟨p, h⟩) else none,
           if h : (p : ℕ) ∈ T then singletonToOption (x.2.2 ⟨p, h⟩) else none)
      have hinj : Set.InjOn enc (Fib : Set _) := by
        intro x hx y hy heq
        have hxmod : modOf W x = q := (mem_filter.mp hx).2
        have hymod : modOf W y = q := (mem_filter.mp hy).2
        have hxC : x ∈ Compat M := (mem_filter.mp hx).1
        have hyC : y ∈ Compat M := (mem_filter.mp hy).1
        have hx_supp1 : x.2.1 ∈ Supp := (mem_product.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hxC).1).2).1).1
        have hx_supp2 : x.2.2 ∈ Supp := (mem_product.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hxC).1).2).1).2
        have hy_supp1 : y.2.1 ∈ Supp := (mem_product.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hyC).1).2).1).1
        have hy_supp2 : y.2.2 ∈ Supp := (mem_product.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hyC).1).2).1).2
        have hmem_pf : ∀ (z : Finset T × (T → Finset (Fin 105)) × (T → Finset (Fin 105))),
            modOf W z = q → ∀ p ∈ triplePrimes z, (p : ℕ) ∈ q.primeFactors := by
          intro z hz p hp
          refine Nat.mem_primeFactors.mpr ⟨siftedPrimes_prime p.2, ?_, hq_pos.ne'⟩
          rw [← hz]
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) W
        have he_eq : x.1 = y.1 := by
          ext p
          constructor
          · intro hp
            have hpq : (p : ℕ) ∈ q.primeFactors := hmem_pf x hxmod p (mem_union_left _ hp)
            have h1 := congrArg Prod.fst (congrFun heq ⟨p, hpq⟩)
            simp only [enc, decide_eq_decide] at h1
            obtain ⟨hT', hpy⟩ := h1.mp ⟨p.2, hp⟩
            exact hpy
          · intro hp
            have hpq : (p : ℕ) ∈ q.primeFactors := hmem_pf y hymod p (mem_union_left _ hp)
            have h1 := congrArg Prod.fst (congrFun heq ⟨p, hpq⟩)
            simp only [enc, decide_eq_decide] at h1
            obtain ⟨hT', hpx⟩ := h1.mpr ⟨p.2, hp⟩
            exact hpx
        have hd1_eq : x.2.1 = y.2.1 := by
          funext p
          by_cases hne : x.2.1 p ≠ ∅ ∨ y.2.1 p ≠ ∅
          · have hpq : (p : ℕ) ∈ q.primeFactors := by
              rcases hne with hxne | hyne
              · exact hmem_pf x hxmod p (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hxne⟩)))
              · exact hmem_pf y hymod p (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hyne⟩)))
            have h2 := congrArg (fun t => t.2.1) (congrFun heq ⟨p, hpq⟩)
            simp only [enc, dif_pos p.2] at h2
            exact singletonToOption_eq_of_card_le_one ((hSupp_prop _ hx_supp1).1 p) ((hSupp_prop _ hy_supp1).1 p) h2
          · push_neg at hne
            rw [hne.1, hne.2]
        have hd2_eq : x.2.2 = y.2.2 := by
          funext p
          by_cases hne : x.2.2 p ≠ ∅ ∨ y.2.2 p ≠ ∅
          · have hpq : (p : ℕ) ∈ q.primeFactors := by
              rcases hne with hxne | hyne
              · exact hmem_pf x hxmod p (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hxne⟩)))
              · exact hmem_pf y hymod p (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hyne⟩)))
            have h3 := congrArg (fun t => t.2.2) (congrFun heq ⟨p, hpq⟩)
            simp only [enc, dif_pos p.2] at h3
            exact singletonToOption_eq_of_card_le_one ((hSupp_prop _ hx_supp2).1 p) ((hSupp_prop _ hy_supp2).1 p) h3
          · push_neg at hne
            rw [hne.1, hne.2]
        rcases x with ⟨xe, xd1, xd2⟩; rcases y with ⟨ye, yd1, yd2⟩
        dsimp only at he_eq hd1_eq hd2_eq
        rw [he_eq, hd1_eq, hd2_eq]
      have hcard_le : Fib.card ≤ 22472 ^ q.primeFactors.card := by
        calc
          Fib.card ≤ (univ : Finset (q.primeFactors → Bool × Option (Fin 105) × Option (Fin 105))).card :=
            Finset.card_le_card_of_injOn enc (fun _ _ => mem_univ _) hinj
          _ = Fintype.card (q.primeFactors → Bool × Option (Fin 105) × Option (Fin 105)) := card_univ
          _ = (2 * ((105 + 1) * (105 + 1))) ^ q.primeFactors.card := by
            simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_option,
              Fintype.card_fin, Fintype.card_coe]
          _ = 22472 ^ q.primeFactors.card := by norm_num
      have hcard_cast : (Fib.card : ℝ) ≤ (22472 : ℝ) ^ q.primeFactors.card := by exact_mod_cast hcard_le
      exact h1.trans (h2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcard_cast (sq_nonneg M_coeff)))
    have htot_bound : 2 + ((36 ^ i : ℕ) : ℝ) * (q : ℝ) / ((36 ^ i * q).totient : ℝ) ≤
        6 * (2 : ℝ) ^ q.primeFactors.card := by
      have hpos36q : 0 < 36 ^ i * q := Nat.mul_pos (pow_pos (by decide) i) hq_pos
      have h1 := nat_div_totient_le_two_pow hpos36q
      have hpf_sub : (36 ^ i * q).primeFactors ⊆ {2, 3} ∪ q.primeFactors := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp hdvd with h36 | hq'
        · have h36' : p ∣ 36 := hpr.dvd_of_dvd_pow h36
          have h36eq : 36 = 2 * 2 * 3 * 3 := by decide
          rw [h36eq] at h36'
          rcases hpr.dvd_mul.mp h36' with h12 | h3'
          · rcases hpr.dvd_mul.mp h12 with h4 | h3'
            · rcases hpr.dvd_mul.mp h4 with h2' | h2'
              · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h2'
                subst this; simp
              · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h2'
                subst this; simp
            · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp h3'
              subst this; simp
          · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp h3'
            subst this; simp
        · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hq', hq_pos.ne'⟩)
      have hpf_card : (36 ^ i * q).primeFactors.card ≤ q.primeFactors.card + 2 := by
        calc
          (36 ^ i * q).primeFactors.card ≤ ({2, 3} ∪ q.primeFactors).card := card_le_card hpf_sub
          _ ≤ ({2, 3} : Finset ℕ).card + q.primeFactors.card := card_union_le _ _
          _ = q.primeFactors.card + 2 := by norm_num; ring
      have h2pow : (2 : ℝ) ^ (36 ^ i * q).primeFactors.card ≤ 4 * (2 : ℝ) ^ q.primeFactors.card := by
        calc
          (2 : ℝ) ^ (36 ^ i * q).primeFactors.card
              ≤ (2 : ℝ) ^ (q.primeFactors.card + 2) := pow_le_pow_right₀ (by norm_num) hpf_card
          _ = 4 * (2 : ℝ) ^ q.primeFactors.card := by rw [pow_add]; ring
      rw [Nat.cast_mul] at h1
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card := one_le_pow₀ (by norm_num)
      linarith
    have hc_sum := hrow_sum M_neg
    have hv_sum := hrow_sum M_pos
    have hbase : (22472 : ℝ) ^ 2 * 2 ≤ ((16 ^ 105 : ℕ) : ℝ) := by
      have h1 : (22472 : ℝ) ^ 2 * 2 ≤ (16 : ℝ) ^ 8 := by norm_num
      have h2 : (16 : ℝ) ^ 8 ≤ (16 : ℝ) ^ 105 := pow_le_pow_right₀ (by norm_num) (by decide)
      push_cast; linarith
    have hbase1 : (22472 : ℝ) ≤ ((16 ^ 105 : ℕ) : ℝ) := by nlinarith
    have hterm1 : (∑ b ∈ range q, |c q b|) ^ 2 *
        (2 + ((36 ^ i : ℕ) : ℝ) * (q : ℝ) / ((36 ^ i * q).totient : ℝ)) ≤
        6 * M_coeff ^ 4 * (((16 ^ 105 : ℕ) : ℝ) ^ q.primeFactors.card) := by
      have hsq : (∑ b ∈ range q, |c q b|) ^ 2 ≤ (M_coeff ^ 2 * (22472 : ℝ) ^ q.primeFactors.card) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hc_sum 2
      have hmul := mul_le_mul hsq htot_bound
        (add_nonneg (by norm_num) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
        (sq_nonneg _)
      calc
        _ ≤ (M_coeff ^ 2 * (22472 : ℝ) ^ q.primeFactors.card) ^ 2 * (6 * (2 : ℝ) ^ q.primeFactors.card) := hmul
        _ = 6 * M_coeff ^ 4 * ((22472 : ℝ) ^ 2 * 2) ^ q.primeFactors.card := by
            rw [mul_pow (M_coeff ^ 2), ← pow_mul M_coeff 2 2, ← pow_mul (22472 : ℝ) _ 2,
              mul_comm q.primeFactors.card 2, pow_mul (22472 : ℝ) 2, mul_pow ((22472 : ℝ) ^ 2) (2 : ℝ)]
            ring
        _ ≤ 6 * M_coeff ^ 4 * (((16 ^ 105 : ℕ) : ℝ) ^ q.primeFactors.card) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbase _)
              (mul_nonneg (by norm_num) (pow_nonneg hM_coeff_pos.le 4))
    have hterm2 : (∑ b ∈ range q, |v q b|) ≤ M_coeff ^ 2 * (((16 ^ 105 : ℕ) : ℝ) ^ q.primeFactors.card) :=
      hv_sum.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbase1 _) (sq_nonneg M_coeff))
    calc
      (∑ b ∈ range q, |c q b|) ^ 2 * (2 + ((36 ^ i : ℕ) : ℝ) * (q : ℝ) / ((36 ^ i * q).totient : ℝ)) +
          ∑ b ∈ range q, |v q b|
          ≤ (6 * M_coeff ^ 4 + M_coeff ^ 2) * (((16 ^ 105 : ℕ) : ℝ) ^ q.primeFactors.card) := by
            rw [add_mul]; exact add_le_add hterm1 hterm2
      _ ≤ (7 * M_coeff ^ 4 + M_coeff ^ 2) * (((16 ^ 105 : ℕ) : ℝ) ^ q.primeFactors.card) := by
          nlinarith [pow_nonneg hM_coeff_pos.le 4, pow_nonneg (Nat.cast_nonneg (16 ^ 105 : ℕ) : (0 : ℝ) ≤ _) q.primeFactors.card]
      _ ≤ Real.log X ^ 425 * (((16 ^ 105 : ℕ) : ℝ) ^ q.primeFactors.card) :=
          mul_le_mul_of_nonneg_right hM_coeff4_le (by positivity)
  -- Shared Brun-Maynard factorization for Conditions (6) and (7)
  · let E₀ : ℝ := ∏ p ∈ T_R, (1 - ((p : ℕ) : ℝ)⁻¹)
    let E₁ : ℝ := ∏ p ∈ T_R, (1 - (((p : ℕ) : ℝ) - 1)⁻¹)
    have hE₀_pos : 0 < E₀ := Finset.prod_pos fun p _ => by
      have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
      have : ((p : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hE₁_pos : 0 < E₁ := Finset.prod_pos fun p _ => by
      have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
      have : (((p : ℕ) : ℝ) - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hTR_sub : T_R.image Subtype.val ⊆ siftedPrimes W (R : ℝ) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      have hqR : (q : ℕ) < R := (mem_filter.mp hq).2
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(siftedPrimes_prime q.2).pos, ?_⟩,
        siftedPrimes_prime q.2, siftedPrimes_not_dvd q.2⟩
      rw [Nat.floor_natCast]
      exact hqR.le
    have hTR_EP_le : (∏ p ∈ T_R, (1 + localPrimeWeight (p : ℕ))) ≤ sieveEulerProduct W (R : ℝ) := by
      have himg : (∏ p ∈ T_R, (1 + localPrimeWeight (p : ℕ))) =
          ∏ q ∈ T_R.image Subtype.val, (1 + localPrimeWeight q) :=
        (prod_image (f := fun q : ℕ => 1 + localPrimeWeight q) (g := Subtype.val)
          (fun _ _ _ _ h => Subtype.ext h)).symm
      rw [himg]
      exact real_prod_le_prod_of_subset_of_one_le hTR_sub fun q hq =>
        by linarith [localPrimeWeight_nonneg (siftedPrimes_prime hq)]
    have hE₀_ge : (sieveEulerProduct W (R : ℝ))⁻¹ ≤ E₀ := by
      have hmul1 : E₀ * ∏ p ∈ T_R, (1 + localPrimeWeight (p : ℕ)) = 1 := by
        dsimp only [E₀]
        rw [← prod_mul_distrib]
        refine prod_eq_one fun p _ => ?_
        have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
        have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by linarith
        have hp1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
        unfold localPrimeWeight
        field_simp [hp0, hp1]
        ring
      have hPpos : 0 < ∏ p ∈ T_R, (1 + localPrimeWeight (p : ℕ)) :=
        Finset.prod_pos fun p _ => by linarith [localPrimeWeight_nonneg (siftedPrimes_prime p.2)]
      have hE₀_eq : E₀ = (∏ p ∈ T_R, (1 + localPrimeWeight (p : ℕ)))⁻¹ :=
        eq_inv_of_mul_eq_one_left hmul1
      rw [hE₀_eq]
      exact inv_anti₀ hPpos hTR_EP_le
    have hE₁_ge : ((999996 : ℝ) / 1000000) * E₀ ≤ E₁ := by
      have hfac : E₁ = E₀ * ∏ p ∈ T_R, (1 - (localPrimeWeight (p : ℕ)) ^ 2) := by
        dsimp only [E₀, E₁]
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun p _ => ?_
        have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
        have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by linarith
        have hp1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
        unfold localPrimeWeight
        field_simp [hp0, hp1]
        ring
      have hbern : 1 - ∑ p ∈ T_R, (localPrimeWeight (p : ℕ)) ^ 2 ≤
          ∏ p ∈ T_R, (1 - (localPrimeWeight (p : ℕ)) ^ 2) := by
        refine one_sub_sum_le_prod_one_sub T_R _ (fun _ _ => sq_nonneg _) (fun p _ => ?_)
        have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
        have hw1 : localPrimeWeight (p : ℕ) ≤ 1 := by
          unfold localPrimeWeight
          exact inv_le_one_of_one_le₀ (by linarith)
        have hw0 : 0 ≤ localPrimeWeight (p : ℕ) := localPrimeWeight_nonneg (siftedPrimes_prime p.2)
        nlinarith
      have htail : ∑ p ∈ T_R, (localPrimeWeight (p : ℕ)) ^ 2 ≤ (4 : ℝ) / 1000000 := by
        have himg : ∑ p ∈ T_R, (localPrimeWeight (p : ℕ)) ^ 2 =
            ∑ q ∈ T_R.image Subtype.val, (localPrimeWeight q) ^ 2 :=
          (sum_image (f := fun q : ℕ => (localPrimeWeight q) ^ 2) (g := Subtype.val)
            (fun _ _ _ _ h => Subtype.ext h)).symm
        have hsubT : T_R.image Subtype.val ⊆ T := fun q hq => by
          obtain ⟨p, _, rfl⟩ := mem_image.mp hq; exact p.2
        have hD1_le : (4 : ℝ) / (D₁ : ℝ) ≤ (4 : ℝ) / 1000000 := by
          have h1 : (1000000 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁_ge_1e6
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
        rw [himg]
        exact (sum_le_sum_of_subset_of_nonneg hsubT (fun _ _ _ => sq_nonneg _)).trans
          ((siftedPrime_square_tail hD₁_pos hW_dvd R_s).trans hD1_le)
      rw [hfac, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) hE₀_pos.le
    -- Total Maynard pair weight S_tot and Brun truncation error
    let S_tot : ℝ := ∑ d ∈ PairCompat, |coeff d.1| * |coeff d.2| *
      ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)
    have hS_tot_nn : 0 ≤ S_tot := sum_nonneg fun d _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (prod_nonneg fun p _ => localPrimeWeight_nonneg (siftedPrimes_prime p.2))
    have hS_tot_le : S_tot ≤ M_coeff ^ 2 * (sieveEulerProduct W R_s) ^ 315 := by
      have h1 : S_tot ≤ M_coeff ^ 2 * ∑ d ∈ PairCompat,
          ∏ p : T, if (d.1 p ∪ d.2 p).card ≤ 1 then
            (if d.1 p ∪ d.2 p = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0 := by
        rw [mul_sum]
        refine sum_le_sum fun d hd => ?_
        have hcard := (mem_filter.mp hd).2
        have hprod_eq : (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) =
            ∏ p : T, if (d.1 p ∪ d.2 p).card ≤ 1 then
              (if d.1 p ∪ d.2 p = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0 := by
          rw [← prod_subset (s₁ := pairPrimes d.1 d.2) (s₂ := univ) (subset_univ _)]
          · refine prod_congr rfl fun p hp => ?_
            rw [if_pos (hcard p), if_neg ((mem_pairPrimes_iff _ _ p).mp hp)]
          · intro p _ hnp
            have hem : d.1 p ∪ d.2 p = ∅ := by
              by_contra hne; exact hnp ((mem_pairPrimes_iff _ _ p).mpr hne)
            rw [if_pos (hcard p), if_pos hem]
        rw [← hprod_eq]
        have hprod_nn : 0 ≤ ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ) :=
          prod_nonneg fun p _ => localPrimeWeight_nonneg (siftedPrimes_prime p.2)
        have hc2 : |coeff d.1| * |coeff d.2| ≤ M_coeff ^ 2 := by
          rw [pow_two]; exact mul_le_mul (hcoeff_le _) (hcoeff_le _) (abs_nonneg _) hM_coeff_pos.le
        exact mul_le_mul_of_nonneg_right hc2 hprod_nn
      have h2 : (∑ d ∈ PairCompat,
          ∏ p : T, if (d.1 p ∪ d.2 p).card ≤ 1 then
            (if d.1 p ∪ d.2 p = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0) ≤
          ∑ d : (T → Finset (Fin 105)) × (T → Finset (Fin 105)),
          ∏ p : T, if (d.1 p ∪ d.2 p).card ≤ 1 then
            (if d.1 p ∪ d.2 p = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0 := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun d _ _ =>
          prod_nonneg fun p _ => by
            split_ifs
            · exact zero_le_one
            · exact localPrimeWeight_nonneg (siftedPrimes_prime p.2)
            · exact le_rfl
      have h3 : (∑ d : (T → Finset (Fin 105)) × (T → Finset (Fin 105)),
          ∏ p : T, if (d.1 p ∪ d.2 p).card ≤ 1 then
            (if d.1 p ∪ d.2 p = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0) =
          ∏ p : T, ∑ ab : Finset (Fin 105) × Finset (Fin 105),
            if (ab.1 ∪ ab.2).card ≤ 1 then
              (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0 := by
        let f_loc : T → Finset (Fin 105) × Finset (Fin 105) → ℝ := fun p ab =>
          if (ab.1 ∪ ab.2).card ≤ 1 then
            (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0
        exact (Fintype.sum_equiv (MaynardCore.sievePairEquiv T (Fin 105))
          (fun d => ∏ p : T, f_loc p (d.1 p, d.2 p))
          (fun a => ∏ p : T, f_loc p (a p)) (fun _ => rfl)).trans (Fintype.prod_sum f_loc).symm
      have h4 : (∏ p : T, ∑ ab : Finset (Fin 105) × Finset (Fin 105),
          if (ab.1 ∪ ab.2).card ≤ 1 then
            (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0) ≤
          (sieveEulerProduct W R_s) ^ 315 := by
        rw [← sieveEulerProduct_subtype, ← Finset.prod_pow]
        refine prod_le_prod (fun p _ => sum_nonneg fun ab _ => by
          split_ifs
          · exact zero_le_one
          · exact localPrimeWeight_nonneg (siftedPrimes_prime p.2)
          · exact le_rfl) (fun p _ => by
            have hle := local_pair_sum_le_pow (ι := Fin 105) (localPrimeWeight_nonneg (siftedPrimes_prime p.2))
            rw [Fintype.card_fin] at hle
            exact hle)
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (h3 ▸ h4)) (sq_nonneg _))
    have hinv3_bound : (3 : ℝ)⁻¹ ^ (M_neg + 1) ≤ ((Real.log X) ^ 1200)⁻¹ := by
      have hge1200 : (1200 : ℝ) * Real.log (Real.log X) ≤ ((M_neg + 1 : ℕ) : ℝ) := by
        have hc := Nat.le_ceil (600 * Real.log (Real.log X))
        dsimp only [M_neg, r]; push_cast; linarith
      have he_le_3 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hpow_le : (Real.log X) ^ 1200 ≤ (3 : ℝ) ^ (M_neg + 1) := by
        calc
          (Real.log X) ^ 1200 = (Real.exp (Real.log (Real.log X))) ^ 1200 := by
            rw [Real.exp_log hlogX_pos]
          _ = Real.exp ((1200 : ℕ) * Real.log (Real.log X)) := (Real.exp_nat_mul _ 1200).symm
          _ ≤ Real.exp ((M_neg + 1 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by simpa using hge1200)
          _ = (Real.exp 1) ^ (M_neg + 1) := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ (3 : ℝ) ^ (M_neg + 1) := pow_le_pow_left₀ (Real.exp_pos 1).le he_le_3 _
      rw [inv_pow]
      exact inv_anti₀ (pow_pos hlogX_pos 1200) hpow_le
    have hBrun_err : S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3 ≤ (1 : ℝ) / 1000 := by
      have hStot_log : S_tot * (sieveEulerProduct W (R : ℝ)) ^ 3 ≤ M_brun * (Real.log X) ^ 528 := by
        have hEP_nn : 0 ≤ sieveEulerProduct W R_s := by linarith [sieveEulerProduct_ge_one W R_s]
        have hEPR_nn : 0 ≤ sieveEulerProduct W (R : ℝ) := by linarith [sieveEulerProduct_ge_one W (R : ℝ)]
        have h1 : S_tot ≤ C_box ^ 2 * (A₀ * Real.log X) ^ 525 := by
          calc
            S_tot ≤ M_coeff ^ 2 * (sieveEulerProduct W R_s) ^ 315 := hS_tot_le
            _ = C_box ^ 2 * (sieveEulerProduct W R_s) ^ 525 := by
              dsimp only [M_coeff]; rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
            _ ≤ C_box ^ 2 * (A₀ * Real.log X) ^ 525 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hEP_nn hEP_Rs_le 525) (sq_nonneg _)
        have h2 : (sieveEulerProduct W (R : ℝ)) ^ 3 ≤ (A₀ * Real.log X) ^ 3 :=
          pow_le_pow_left₀ hEPR_nn hEP_R_le 3
        calc
          S_tot * (sieveEulerProduct W (R : ℝ)) ^ 3
              ≤ (C_box ^ 2 * (A₀ * Real.log X) ^ 525) * (A₀ * Real.log X) ^ 3 :=
                mul_le_mul h1 h2 (pow_nonneg hEPR_nn 3) (by positivity)
          _ = M_brun * (Real.log X) ^ 528 := by
                dsimp only [M_brun]
                rw [mul_assoc, ← pow_add, mul_pow]; ring
      have hl_ge : Real.log X ≤ (Real.log X) ^ 672 := by
        calc Real.log X = Real.log X ^ 1 := (pow_one _).symm
          _ ≤ Real.log X ^ 672 := pow_le_pow_right₀ (by linarith) (by decide)
      calc
        S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3
            = (S_tot * (sieveEulerProduct W (R : ℝ)) ^ 3) * (3 : ℝ)⁻¹ ^ (M_neg + 1) := by ring
        _ ≤ (M_brun * (Real.log X) ^ 528) * ((Real.log X) ^ 1200)⁻¹ :=
            mul_le_mul hStot_log hinv3_bound (by positivity) (by positivity)
        _ = M_brun / (Real.log X) ^ 672 := by
            have hl528 : (Real.log X) ^ 528 ≠ 0 := pow_ne_zero 528 hlogX_pos.ne'
            have hl672 : (Real.log X) ^ 672 ≠ 0 := pow_ne_zero 672 hlogX_pos.ne'
            rw [show (1200 : ℕ) = 528 + 672 by rfl, pow_add, mul_inv]
            field_simp [hl528, hl672]
        _ ≤ M_brun / Real.log X :=
            div_le_div_of_nonneg_left (by dsimp only [M_brun]; positivity) hlogX_pos hl_ge
        _ ≤ (1 : ℝ) / 1000 := by
            rw [div_le_iff₀ hlogX_pos]
            linarith
    -- Reindexing Compat M over PairCompat × (T_R \ pairPrimes)
    have hCompat_reindex : ∀ (M : ℕ)
        (F : Finset T → (T → Finset (Fin 105)) × (T → Finset (Fin 105)) → ℝ),
        (∑ x ∈ Compat M, F x.1 x.2) =
          ∑ d ∈ PairCompat, ∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M), F e d := by
      intro M F
      rw [← sum_sigma PairCompat
        (fun d => (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M))
        (fun p => F p.2 p.1)]
      refine sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hmem, hdisj⟩ := mem_filter.mp hx
        obtain ⟨he, hd⟩ := mem_product.mp hmem
        obtain ⟨hesub, hecard⟩ := mem_filter.mp he
        refine mem_sigma.mpr ⟨hd, mem_filter.mpr ⟨mem_powerset.mpr fun p hp => ?_, hecard⟩⟩
        exact mem_sdiff.mpr ⟨mem_powerset.mp hesub hp, fun hpU => ((mem_pairPrimes_iff _ _ p).mp hpU) (hdisj p hp)⟩
      · intro p hp
        obtain ⟨hd, he⟩ := mem_sigma.mp hp
        obtain ⟨hesub, hecard⟩ := mem_filter.mp he
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun q hq =>
          (mem_sdiff.mp (mem_powerset.mp hesub hq)).1, hecard⟩, hd⟩, fun q hq => ?_⟩
        by_contra hne
        exact (mem_sdiff.mp (mem_powerset.mp hesub hq)).2 ((mem_pairPrimes_iff _ _ q).mpr hne)
      · intro ⟨_, _⟩ _; rfl
      · intro ⟨_, _⟩ _; rfl
      · intro _ _; rfl
    -- Shifted local prime parameters q₀, q₁
    let q₀ : ℕ → ℝ := fun p => if p < R then (p : ℝ) - 1 else (p : ℝ)
    let q₁ : ℕ → ℝ := fun p => if p < R then (p : ℝ) - 2 else (p : ℝ) - 1
    have hq₀ : ∀ p ∈ T, (p : ℝ) - 2 ≤ q₀ p ∧ q₀ p ≤ (p : ℝ) := fun p _ => by
      dsimp only [q₀]; split_ifs <;> constructor <;> linarith
    have hq₁ : ∀ p ∈ T, (p : ℝ) - 2 ≤ q₁ p ∧ q₁ p ≤ (p : ℝ) := fun p _ => by
      dsimp only [q₁]; split_ifs <;> constructor <;> linarith
    -- Factor-by-factor identities for V_main and L_main
    let V_actual : ℝ := ∑ q ∈ D_set, ∑ b ∈ range q, v q b / (q : ℝ)
    let V_main : ℝ := (E₀ / (W : ℝ)) * sieveModelMomentGen W R_s q₀ y (none : Option (Fin 105))
    have hV_main_eq : V_main = (W : ℝ)⁻¹ * ∑ d ∈ PairCompat,
        (coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹) *
        (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)) := by
      dsimp only [V_main, sieveModelMomentGen]
      rw [← expanded_modelMoment_gen_eq_kernel (fun p : T => (p : ℕ)) (fun p : T => q₀ (p : ℕ)) y none]
      have hrestrict : (∑ d₁ : T → Finset (Fin 105), ∑ d₂ : T → Finset (Fin 105),
          coeff d₁ * coeff d₂ * ∏ p : T, localPairMeanGen (q₀ (p : ℕ)) none (d₁ p) (d₂ p)) =
          ∑ d ∈ PairCompat, coeff d.1 * coeff d.2 * ∏ p : T, localPairMeanGen (q₀ (p : ℕ)) none (d.1 p) (d.2 p) := by
        rw [← Fintype.sum_prod_type']
        symm
        refine sum_subset (subset_univ _) fun d _ hnd => ?_
        by_cases h1 : coeff d.1 = 0
        · rw [h1, zero_mul, zero_mul]
        · by_cases h2 : coeff d.2 = 0
          · rw [h2, mul_zero, zero_mul]
          · have hd1 : d.1 ∈ Supp := mem_filter.mpr ⟨mem_univ _, h1⟩
            have hd2 : d.2 ∈ Supp := mem_filter.mpr ⟨mem_univ _, h2⟩
            have hnotcard : ¬ ∀ p : T, (d.1 p ∪ d.2 p).card ≤ 1 := fun hc =>
              hnd (mem_filter.mpr ⟨mem_product.mpr ⟨hd1, hd2⟩, hc⟩)
            push Not at hnotcard
            obtain ⟨p, hp⟩ := hnotcard
            have h1c := (hSupp_prop _ hd1).1 p
            have h2c := (hSupp_prop _ hd2).1 p
            have h1ne : d.1 p ≠ ∅ := by intro h; rw [h, empty_union] at hp; omega
            have h2ne : d.2 p ≠ ∅ := by intro h; rw [h, union_empty] at hp; omega
            have h1eq : (d.1 p).card = 1 := by
              have := card_pos.mpr (nonempty_iff_ne_empty.mpr h1ne); omega
            have h2eq : (d.2 p).card = 1 := by
              have := card_pos.mpr (nonempty_iff_ne_empty.mpr h2ne); omega
            obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1eq
            obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h2eq
            have hij : i ≠ j := by intro h; subst h; rw [hi, hj, union_idempotent, card_singleton] at hp; omega
            have hzero : localPairMeanGen (q₀ (p : ℕ)) none (d.1 p) (d.2 p) = 0 := by
              rw [hi, hj]; exact localPairMeanGen_two _ none hij
            rw [prod_eq_zero (mem_univ p) hzero, mul_zero]
      rw [hrestrict, div_eq_mul_inv, mul_comm E₀, mul_assoc, mul_sum]
      refine congrArg ((W : ℝ)⁻¹ * ·) (sum_congr rfl fun d hd => ?_)
      have hcard := (mem_filter.mp hd).2
      have hprod_id : E₀ * (∏ p : T, localPairMeanGen (q₀ (p : ℕ)) none (d.1 p) (d.2 p)) =
          (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹ *
          (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)) := by
        have hE₀_univ : E₀ = ∏ p : T, if p ∈ T_R then 1 - ((p : ℕ) : ℝ)⁻¹ else 1 := by
          dsimp only [E₀]; rw [prod_ite, prod_const_one, mul_one]; exact prod_congr (by ext p; simp) (fun _ _ => rfl)
        have hU_univ : (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹ =
            ∏ p : T, if p ∈ pairPrimes d.1 d.2 then ((p : ℕ) : ℝ)⁻¹ else 1 := by
          unfold primeSubsetValue
          rw [Nat.cast_prod, ← prod_inv_distrib, prod_ite, prod_const_one, mul_one]
          exact prod_congr (by ext p; simp) (fun _ _ => rfl)
        have hS_univ : (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)) =
            ∏ p : T, if p ∈ T_R ∧ p ∉ pairPrimes d.1 d.2 then 1 - ((p : ℕ) : ℝ)⁻¹ else 1 := by
          rw [prod_ite, prod_const_one, mul_one]
          exact prod_congr (by ext p; simp [Finset.mem_sdiff]) (fun _ _ => rfl)
        rw [hE₀_univ, hU_univ, hS_univ, ← prod_mul_distrib, ← prod_mul_distrib]
        refine prod_congr rfl fun p _ => ?_
        by_cases hpU : p ∈ pairPrimes d.1 d.2
        · have hne : d.1 p ∪ d.2 p ≠ ∅ := (mem_pairPrimes_iff _ _ p).mp hpU
          have hu_eq : (d.1 p ∪ d.2 p).card = 1 := by
            have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne); have := hcard p; omega
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hu_eq
          have hloc : localPairMeanGen (q₀ (p : ℕ)) none (d.1 p) (d.2 p) = (q₀ (p : ℕ))⁻¹ := by
            rw [localPairMeanGen_union_singleton _ none hj, if_neg (Option.some_ne_none j)]
          rw [hloc, if_pos hpU, if_neg (show ¬ (p ∈ T_R ∧ p ∉ pairPrimes d.1 d.2) from fun h => h.2 hpU), mul_one]
          have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
          by_cases hpR : p ∈ T_R
          · have hlt : (p : ℕ) < R := (mem_filter.mp hpR).2
            rw [if_pos hpR]; dsimp only [q₀]; rw [if_pos hlt]
            have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by linarith
            have hp1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hp0, hp1]
          · have hnlt : ¬ (p : ℕ) < R := fun h => hpR (mem_filter.mpr ⟨mem_univ _, h⟩)
            rw [if_neg hpR, one_mul]; dsimp only [q₀]; rw [if_neg hnlt]
        · have hem : d.1 p ∪ d.2 p = ∅ := by by_contra h; exact hpU ((mem_pairPrimes_iff _ _ p).mpr h)
          have hd1e : d.1 p = ∅ := (union_eq_empty.mp hem).1
          have hd2e : d.2 p = ∅ := (union_eq_empty.mp hem).2
          rw [hd1e, hd2e, localPairMeanGen_empty, mul_one, if_neg hpU, one_mul]
          by_cases hpR : p ∈ T_R
          · rw [if_pos hpR, if_pos ⟨hpR, hpU⟩]
          · rw [if_neg hpR, if_neg (fun h => hpR h.1)]
      calc
        E₀ * (coeff d.1 * coeff d.2 * ∏ p : T, localPairMeanGen (q₀ (p : ℕ)) none (d.1 p) (d.2 p))
            = coeff d.1 * coeff d.2 * (E₀ * ∏ p : T, localPairMeanGen (q₀ (p : ℕ)) none (d.1 p) (d.2 p)) := by ring
        _ = coeff d.1 * coeff d.2 * ((primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹ *
            ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)) := by rw [hprod_id]
        _ = _ := by ring
    have hV_err : |V_actual - V_main| ≤ (1 : ℝ) / 1000 := by
      have hV_act : V_actual = (W : ℝ)⁻¹ * ∑ d ∈ PairCompat,
          (coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹) *
          (∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_pos),
            (-1 : ℝ) ^ e.card * ∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) := by
        dsimp only [V_actual]
        have hrw : (∑ q ∈ D_set, ∑ b ∈ range q, v q b / (q : ℝ)) =
            ∑ q ∈ D_set, ∑ b ∈ range q, mkTable M_pos q b * ((q : ℝ)⁻¹) :=
          sum_congr rfl fun q _ => sum_congr rfl fun b _ => div_eq_mul_inv _ _
        rw [hrw, hcollapse M_pos le_rfl (fun q _ => (q : ℝ)⁻¹)]
        rw [hCompat_reindex M_pos (fun e d => wtOf (e, d) * (modOf W (e, d) : ℝ)⁻¹), mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun e he => ?_
        have hdisj : Disjoint e (pairPrimes d.1 d.2) := by
          rw [Finset.disjoint_left]
          intro p hpe
          exact (mem_sdiff.mp (mem_powerset.mp (mem_filter.mp he).1 hpe)).2
        have hmod : (modOf W (e, d) : ℝ)⁻¹ = (W : ℝ)⁻¹ *
            (∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹ := by
          unfold modOf triplePrimes
          dsimp only
          have hpu : primeSubsetValue (e ∪ pairPrimes d.1 d.2) =
              primeSubsetValue e * primeSubsetValue (pairPrimes d.1 d.2) := by
            unfold primeSubsetValue; exact prod_union hdisj
          rw [hpu, Nat.cast_mul, Nat.cast_mul, mul_inv, mul_inv]
          unfold primeSubsetValue
          rw [Nat.cast_prod, prod_inv_distrib]
          ring
        dsimp only [wtOf]
        rw [hmod]; ring
      rw [hV_act, hV_main_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by exact_mod_cast hW_pos : (0 : ℝ) < W))]
      have hWinv : (W : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hW_pos)
      have hdiff_le : |∑ d ∈ PairCompat,
            (coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹) *
            ((∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_pos),
              (-1 : ℝ) ^ e.card * ∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) -
             ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹))| ≤
          S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3 := by
        calc
          _ ≤ ∑ d ∈ PairCompat, |coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹| *
              |(∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_pos),
                (-1 : ℝ) ^ e.card * ∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) -
               ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)| := by
                refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
                rw [abs_mul]
          _ ≤ ∑ d ∈ PairCompat, (|coeff d.1| * |coeff d.2| * ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) *
              ((3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3) := by
                refine sum_le_sum fun d _ => ?_
                have hc_le : |coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹| ≤
                    |coeff d.1| * |coeff d.2| * ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ) := by
                  have hinv_nn : 0 ≤ (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹ :=
                    inv_nonneg.mpr (Nat.cast_nonneg _)
                  rw [abs_mul, abs_mul, abs_of_nonneg hinv_nn]
                  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  unfold primeSubsetValue
                  rw [Nat.cast_prod, ← prod_inv_distrib]
                  refine prod_le_prod (fun _ _ => by positivity) (fun p _ => ?_)
                  have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
                  unfold localPrimeWeight
                  exact inv_anti₀ (by linarith) (by linarith)
                have htail_d := brun_chernoff_tail (T_R \ pairPrimes d.1 d.2)
                  (fun p : T => ((p : ℕ) : ℝ)⁻¹) (fun _ _ => by positivity) M_pos
                have h3pow : (3 : ℝ)⁻¹ ^ (M_pos + 1) ≤ (3 : ℝ)⁻¹ ^ (M_neg + 1) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp only [M_pos, M_neg]; omega)
                have hEP_d : (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 + ((p : ℕ) : ℝ)⁻¹)) ≤ sieveEulerProduct W (R : ℝ) := by
                  calc
                    ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 + ((p : ℕ) : ℝ)⁻¹)
                        ≤ ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 + localPrimeWeight (p : ℕ)) := by
                          refine prod_le_prod (fun _ _ => by positivity) (fun p _ => ?_)
                          have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
                          unfold localPrimeWeight
                          have : ((p : ℕ) : ℝ)⁻¹ ≤ (((p : ℕ) : ℝ) - 1)⁻¹ := inv_anti₀ (by linarith) (by linarith)
                          linarith
                    _ ≤ ∏ p ∈ T_R, (1 + localPrimeWeight (p : ℕ)) :=
                          real_prod_le_prod_of_subset_of_one_le sdiff_subset fun p _ =>
                            by linarith [localPrimeWeight_nonneg (siftedPrimes_prime p.2)]
                    _ ≤ sieveEulerProduct W (R : ℝ) := hTR_EP_le
                have htail_d' : |(∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_pos),
                    (-1 : ℝ) ^ e.card * ∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) -
                    ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)| ≤
                    (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3 :=
                  htail_d.trans (mul_le_mul h3pow (pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity) hEP_d 3)
                    (by positivity) (by positivity))
                exact mul_le_mul hc_le htail_d' (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (prod_nonneg fun p _ => localPrimeWeight_nonneg (siftedPrimes_prime p.2)))
          _ = S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3 := by
                rw [← sum_mul]; dsimp only [S_tot]; ring
      rw [← sum_sub_distrib]
      have hfactor : ∀ d : (T → Finset (Fin 105)) × (T → Finset (Fin 105)),
          (coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹) *
            (∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_pos),
              (-1 : ℝ) ^ e.card * ∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) -
          (coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹) *
            (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)) =
          (coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹) *
            ((∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_pos),
              (-1 : ℝ) ^ e.card * ∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) -
             ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)) := fun _ => by ring
      simp_rw [hfactor]
      calc
        (W : ℝ)⁻¹ * |_| ≤ 1 * (S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3) :=
          mul_le_mul hWinv hdiff_le (abs_nonneg _) zero_le_one
        _ ≤ (1 : ℝ) / 1000 := by rw [one_mul]; exact hBrun_err
    -- Same for L_actual m and L_main m
    let L_actual : Fin 105 → ℝ := fun m =>
      ∑ q ∈ D_set, ∑ b ∈ range q, c q b *
        (if (36 ^ (m.val + 1) * b + 1).Coprime (36 ^ (m.val + 1) * q)
         then ((36 ^ (m.val + 1) : ℕ) : ℝ) / ((36 ^ (m.val + 1) * q).totient : ℝ) else 0)
    let L_main : Fin 105 → ℝ := fun m =>
      (E₁ / (W.totient : ℝ)) * sieveModelMomentGen W R_s q₁ y (some m)
    have hL_err : ∀ m : Fin 105, |L_actual m - L_main m| ≤ (1 : ℝ) / 1000 := by
      intro m
      have hL_main_eq : L_main m = (W.totient : ℝ)⁻¹ * ∑ d ∈ PairCompat,
          (if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
            coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0) *
          (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))) := by
        dsimp only [L_main, sieveModelMomentGen]
        rw [← expanded_modelMoment_gen_eq_kernel (fun p : T => (p : ℕ)) (fun p : T => q₁ (p : ℕ)) y (some m)]
        have hrestrict : (∑ d₁ : T → Finset (Fin 105), ∑ d₂ : T → Finset (Fin 105),
            coeff d₁ * coeff d₂ * ∏ p : T, localPairMeanGen (q₁ (p : ℕ)) (some m) (d₁ p) (d₂ p)) =
            ∑ d ∈ PairCompat, coeff d.1 * coeff d.2 *
              ∏ p : T, localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p) := by
          rw [← Fintype.sum_prod_type']
          symm
          refine sum_subset (subset_univ _) fun d _ hnd => ?_
          by_cases h1 : coeff d.1 = 0
          · rw [h1, zero_mul, zero_mul]
          · by_cases h2 : coeff d.2 = 0
            · rw [h2, mul_zero, zero_mul]
            · have hd1 : d.1 ∈ Supp := mem_filter.mpr ⟨mem_univ _, h1⟩
              have hd2 : d.2 ∈ Supp := mem_filter.mpr ⟨mem_univ _, h2⟩
              have hnotcard : ¬ ∀ p : T, (d.1 p ∪ d.2 p).card ≤ 1 := fun hc =>
                hnd (mem_filter.mpr ⟨mem_product.mpr ⟨hd1, hd2⟩, hc⟩)
              push Not at hnotcard
              obtain ⟨p, hp⟩ := hnotcard
              have h1c := (hSupp_prop _ hd1).1 p
              have h2c := (hSupp_prop _ hd2).1 p
              have h1ne : d.1 p ≠ ∅ := by intro h; rw [h, empty_union] at hp; omega
              have h2ne : d.2 p ≠ ∅ := by intro h; rw [h, union_empty] at hp; omega
              have h1eq : (d.1 p).card = 1 := by
                have := card_pos.mpr (nonempty_iff_ne_empty.mpr h1ne); omega
              have h2eq : (d.2 p).card = 1 := by
                have := card_pos.mpr (nonempty_iff_ne_empty.mpr h2ne); omega
              obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1eq
              obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h2eq
              have hij : i ≠ j := by intro h; subst h; rw [hi, hj, union_idempotent, card_singleton] at hp; omega
              have hzero : localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p) = 0 := by
                rw [hi, hj]; exact localPairMeanGen_two _ (some m) hij
              rw [prod_eq_zero (mem_univ p) hzero, mul_zero]
        rw [hrestrict, div_eq_mul_inv, mul_comm E₁, mul_assoc, mul_sum]
        refine congrArg ((W.totient : ℝ)⁻¹ * ·) (sum_congr rfl fun d hd => ?_)
        have hcard := (mem_filter.mp hd).2
        by_cases hnotm : ∀ p : T, m ∉ d.1 p ∪ d.2 p
        · rw [if_pos hnotm]
          have hprod_id : E₁ * (∏ p : T, localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p)) =
              (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) *
              (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))) := by
            have hE₁_univ : E₁ = ∏ p : T, if p ∈ T_R then 1 - localPrimeWeight (p : ℕ) else 1 := by
              dsimp only [E₁, localPrimeWeight]
              rw [prod_ite, prod_const_one, mul_one]
              exact prod_congr (by ext p; simp) (fun _ _ => rfl)
            have hU_univ : (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) =
                ∏ p : T, if p ∈ pairPrimes d.1 d.2 then localPrimeWeight (p : ℕ) else 1 := by
              rw [prod_ite, prod_const_one, mul_one]
              exact prod_congr (by ext p; simp) (fun _ _ => rfl)
            have hS_univ : (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))) =
                ∏ p : T, if p ∈ T_R ∧ p ∉ pairPrimes d.1 d.2 then 1 - localPrimeWeight (p : ℕ) else 1 := by
              rw [prod_ite, prod_const_one, mul_one]
              exact prod_congr (by ext p; simp [Finset.mem_sdiff]) (fun _ _ => rfl)
            rw [hE₁_univ, hU_univ, hS_univ, ← prod_mul_distrib, ← prod_mul_distrib]
            refine prod_congr rfl fun p _ => ?_
            by_cases hpU : p ∈ pairPrimes d.1 d.2
            · have hne : d.1 p ∪ d.2 p ≠ ∅ := (mem_pairPrimes_iff _ _ p).mp hpU
              have hu_eq : (d.1 p ∪ d.2 p).card = 1 := by
                have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne); have := hcard p; omega
              obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hu_eq
              have hjm : j ≠ m := fun h => hnotm p (hj ▸ h ▸ mem_singleton_self j)
              have hloc : localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p) = (q₁ (p : ℕ))⁻¹ := by
                rw [localPairMeanGen_union_singleton _ (some m) hj, if_neg (fun h => hjm (Option.some.inj h))]
              rw [hloc, if_pos hpU, if_neg (show ¬ (p ∈ T_R ∧ p ∉ pairPrimes d.1 d.2) from fun h => h.2 hpU), mul_one]
              have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
              by_cases hpR : p ∈ T_R
              · have hlt : (p : ℕ) < R := (mem_filter.mp hpR).2
                rw [if_pos hpR]; dsimp only [q₁, localPrimeWeight]; rw [if_pos hlt]
                have hp1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
                have hp2 : ((p : ℕ) : ℝ) - 2 ≠ 0 := by linarith
                field_simp [hp1, hp2]
                ring
              · have hnlt : ¬ (p : ℕ) < R := fun h => hpR (mem_filter.mpr ⟨mem_univ _, h⟩)
                rw [if_neg hpR, one_mul]; dsimp only [q₁, localPrimeWeight]; rw [if_neg hnlt]
            · have hem : d.1 p ∪ d.2 p = ∅ := by by_contra h; exact hpU ((mem_pairPrimes_iff _ _ p).mpr h)
              have hd1e : d.1 p = ∅ := (union_eq_empty.mp hem).1
              have hd2e : d.2 p = ∅ := (union_eq_empty.mp hem).2
              rw [hd1e, hd2e, localPairMeanGen_empty, mul_one, if_neg hpU, one_mul]
              by_cases hpR : p ∈ T_R
              · rw [if_pos hpR, if_pos ⟨hpR, hpU⟩]
              · rw [if_neg hpR, if_neg (fun h => hpR h.1)]
          calc
            E₁ * (coeff d.1 * coeff d.2 * ∏ p : T, localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p))
                = coeff d.1 * coeff d.2 * (E₁ * ∏ p : T, localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p)) := by ring
            _ = coeff d.1 * coeff d.2 * ((∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) *
                ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))) := by rw [hprod_id]
            _ = _ := by ring
        · rw [if_neg hnotm, zero_mul]
          push Not at hnotm
          obtain ⟨p, hpm⟩ := hnotm
          have hsing : d.1 p ∪ d.2 p = {m} :=
            (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hpm) (by simpa using hcard p)).symm
          have hzero : localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p) = 0 := by
            rw [localPairMeanGen_union_singleton _ (some m) hsing, if_pos rfl]
          rw [prod_eq_zero (mem_univ p) hzero, mul_zero, mul_zero]
      have hL_act : L_actual m = (W.totient : ℝ)⁻¹ * ∑ d ∈ PairCompat,
          (if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
            coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0) *
          (∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_neg),
            (-1 : ℝ) ^ e.card * ∏ p ∈ e, localPrimeWeight (p : ℕ)) := by
        dsimp only [L_actual, c]
        rw [hcollapse M_neg (by dsimp only [M_neg, M_pos]; omega)]
        rw [hCompat_reindex M_neg (fun e d => wtOf (e, d) *
          (if (36 ^ (m.val + 1) * resOf W ν hW_pos (e, d) + 1).Coprime (36 ^ (m.val + 1) * modOf W (e, d))
           then ((36 ^ (m.val + 1) : ℕ) : ℝ) / ((36 ^ (m.val + 1) * modOf W (e, d)).totient : ℝ) else 0)),
          mul_sum]
        refine sum_congr rfl fun d hd => ?_
        have hcard := (mem_filter.mp hd).2
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun e he => ?_
        have hdisj_p : ∀ p ∈ e, d.1 p ∪ d.2 p = ∅ := fun p hpe => by
          by_contra hne
          exact (mem_sdiff.mp (mem_powerset.mp (mem_filter.mp he).1 hpe)).2 ((mem_pairPrimes_iff _ _ p).mpr hne)
        have hdisj : Disjoint e (pairPrimes d.1 d.2) := by
          rw [Finset.disjoint_left]; intro p hpe
          exact (mem_sdiff.mp (mem_powerset.mp (mem_filter.mp he).1 hpe)).2
        have hcop_iff := coprime_form_resOf_iff hW_pos hν_forms hT_gt36 (x := (e, d)) hcard hdisj_p m
        have h2d : 2 ∣ modOf W (e, d) := dvd_mul_of_dvd_left h2W _
        have h3d : 3 ∣ modOf W (e, d) := dvd_mul_of_dvd_left h3W _
        have htot_cancel : ((36 ^ (m.val + 1) : ℕ) : ℝ) / ((36 ^ (m.val + 1) * modOf W (e, d)).totient : ℝ) =
            ((modOf W (e, d)).totient : ℝ)⁻¹ := by
          rw [totient_mul_36_pow h2d h3d (m.val + 1), Nat.cast_mul,
            div_mul_eq_div_div, div_self (by positivity), one_div]
        have htot_split : ((modOf W (e, d)).totient : ℝ)⁻¹ =
            (W.totient : ℝ)⁻¹ * (∏ p ∈ e, localPrimeWeight (p : ℕ)) *
            (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) := by
          rw [totient_modOf_eq (e, d)]
          unfold triplePrimes
          dsimp only
          rw [prod_union hdisj, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod,
            mul_inv, mul_inv, ← prod_inv_distrib, ← prod_inv_distrib]
          have hcast_sub : ∀ s : Finset T, (∏ p ∈ s, (((p : ℕ) - 1 : ℕ) : ℝ)⁻¹) =
              ∏ p ∈ s, localPrimeWeight (p : ℕ) := fun s =>
            prod_congr rfl fun p _ => by
              unfold localPrimeWeight
              rw [Nat.cast_sub (siftedPrimes_prime p.2).one_le, Nat.cast_one]
          rw [hcast_sub e, hcast_sub (pairPrimes d.1 d.2)]
          ring
        by_cases hnotm : ∀ p : T, m ∉ d.1 p ∪ d.2 p
        · rw [if_pos (hcop_iff.mpr hnotm), if_pos hnotm, htot_cancel, htot_split]
          dsimp only [wtOf]; ring
        · rw [if_neg (fun h => hnotm (hcop_iff.mp h)), if_neg hnotm, mul_zero, zero_mul, mul_zero]
      rw [hL_act, hL_main_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hW_pos : (0 : ℝ) < W.totient))]
      have hWtinv : (W.totient : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hW_pos)
      rw [← sum_sub_distrib]
      have hfactor : ∀ d : (T → Finset (Fin 105)) × (T → Finset (Fin 105)),
          (if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
            coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0) *
            (∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_neg),
              (-1 : ℝ) ^ e.card * ∏ p ∈ e, localPrimeWeight (p : ℕ)) -
          (if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
            coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0) *
            (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))) =
          (if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
            coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0) *
            ((∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_neg),
              (-1 : ℝ) ^ e.card * ∏ p ∈ e, localPrimeWeight (p : ℕ)) -
             ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))) := fun _ => by ring
      simp_rw [hfactor]
      have hdiff_le : |∑ d ∈ PairCompat,
            (if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
              coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0) *
            ((∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_neg),
              (-1 : ℝ) ^ e.card * ∏ p ∈ e, localPrimeWeight (p : ℕ)) -
             ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ)))| ≤
          S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3 := by
        calc
          _ ≤ ∑ d ∈ PairCompat,
              |(if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
                coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0)| *
              |(∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_neg),
                (-1 : ℝ) ^ e.card * ∏ p ∈ e, localPrimeWeight (p : ℕ)) -
               ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))| := by
                refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
                rw [abs_mul]
          _ ≤ ∑ d ∈ PairCompat, (|coeff d.1| * |coeff d.2| * ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) *
              ((3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3) := by
                refine sum_le_sum fun d _ => ?_
                have hprod_nn : 0 ≤ ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ) :=
                  prod_nonneg fun p _ => localPrimeWeight_nonneg (siftedPrimes_prime p.2)
                have hcoef : |(if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
                    coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0)| ≤
                    |coeff d.1| * |coeff d.2| * ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ) := by
                  split_ifs
                  · rw [abs_mul, abs_mul, abs_of_nonneg hprod_nn]
                  · rw [abs_zero]; exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hprod_nn
                have htail_d := brun_chernoff_tail (T_R \ pairPrimes d.1 d.2)
                  (fun p : T => localPrimeWeight (p : ℕ))
                  (fun p _ => localPrimeWeight_nonneg (siftedPrimes_prime p.2)) M_neg
                have hEP_d : (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 + localPrimeWeight (p : ℕ))) ≤
                    sieveEulerProduct W (R : ℝ) :=
                  (real_prod_le_prod_of_subset_of_one_le sdiff_subset fun p _ =>
                    by linarith [localPrimeWeight_nonneg (siftedPrimes_prime p.2)]).trans hTR_EP_le
                have htail_d' := htail_d.trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (prod_nonneg fun p _ => by linarith [localPrimeWeight_nonneg (siftedPrimes_prime p.2)]) hEP_d 3)
                  (by positivity))
                exact mul_le_mul hcoef htail_d' (abs_nonneg _)
                  (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hprod_nn)
          _ = S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3 := by
                rw [← sum_mul]; dsimp only [S_tot]; ring
      calc
        (W.totient : ℝ)⁻¹ * |_| ≤ 1 * (S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3) :=
          mul_le_mul hWtinv hdiff_le (abs_nonneg _) zero_le_one
        _ ≤ (1 : ℝ) / 1000 := by rw [one_mul]; exact hBrun_err
    -- Apply MaynardCore model approximation to q₀ and q₁
    let U_sc : ℝ := boxScale W L R_s
    have hU_eq : U_sc = c_U * Real.log X := by
      dsimp only [U_sc, boxScale, c_U]
      rw [hlogRs_eq]; ring
    have hU_pos : 0 < U_sc := boxScale_pos hW_pos hL (by linarith)
    have hdeg_none : sieveDegree (none : Option (Fin 105)) = 105 := by
      simp [sieveDegree, Fintype.card_fin]
    have hdeg_some : ∀ m : Fin 105, sieveDegree (some m) = 106 := fun _ => by
      simp [sieveDegree, Fintype.card_fin]
    have hV_main_le : V_main ≤ (E₀ / (W : ℝ)) * ((I_box + ε) * U_sc ^ 105) := by
      have ha := happroxX none q₀ hq₀
      rw [hdeg_none, boxMomentPolynomial_one_none] at ha
      have hle : sieveModelMomentGen W R_s q₀ y none / U_sc ^ 105 ≤ I_box + ε := by
        linarith [(abs_le.mp ha).2]
      have hmul := (div_le_iff₀ (pow_pos hU_pos 105)).mp hle
      exact mul_le_mul_of_nonneg_left hmul (div_nonneg hE₀_pos.le (Nat.cast_nonneg W))
    have hL_main_ge : ∀ m : Fin 105, (E₁ / (W.totient : ℝ)) * ((J₀_box - ε) * U_sc ^ 106) ≤ L_main m := by
      intro m
      have ha := happroxX (some m) q₁ hq₁
      rw [hdeg_some m, boxMomentPolynomial_some_eq_of_perm hL c_box hc_perm m] at ha
      have hge : J₀_box - ε ≤ sieveModelMomentGen W R_s q₁ y (some m) / U_sc ^ 106 := by
        linarith [(abs_le.mp ha).1]
      have hmul := (le_div_iff₀ (pow_pos hU_pos 106)).mp hge
      exact mul_le_mul_of_nonneg_left hmul (div_nonneg hE₁_pos.le (Nat.cast_nonneg W.totient))
    have hE₀_lb : (A₀ * Real.log X)⁻¹ ≤ E₀ :=
      (inv_anti₀ (by linarith [sieveEulerProduct_ge_one W (R : ℝ)]) hEP_R_le).trans hE₀_ge
    have hscale_lb : c_scale * Real.log X ≤ (E₀ / (W : ℝ)) * U_sc ^ 105 := by
      have hlog104 : Real.log X ≤ Real.log X ^ 104 := by
        calc Real.log X = Real.log X ^ 1 := (pow_one _).symm
          _ ≤ Real.log X ^ 104 := pow_le_pow_right₀ (by linarith) (by decide)
      have h1 : c_scale * Real.log X ^ 104 ≤ (E₀ / (W : ℝ)) * U_sc ^ 105 := by
        rw [hU_eq, mul_pow]
        have hW' : (0 : ℝ) < W := by exact_mod_cast hW_pos
        have heq : c_scale * Real.log X ^ 104 = ((A₀ * Real.log X)⁻¹ / (W : ℝ)) * (c_U ^ 105 * Real.log X ^ 105) := by
          dsimp only [c_scale]
          rw [show (105 : ℕ) = 104 + 1 by rfl, pow_succ]
          field_simp [hW'.ne', hA₀_pos.ne', hlogX_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hE₀_lb hW'.le)
          (mul_nonneg (pow_nonneg hc_U_pos.le 105) (pow_nonneg hlogX_pos.le 105))
      exact (mul_le_mul_of_nonneg_left hlog104 hc_scale_pos.le).trans h1
    constructor
    -- Condition (6): ∀ i ∈ Icc 1 105, 0 ≤ L i
    · intro i hi
      dsimp only
      have hi1 := (mem_Icc.mp hi).1
      have hi2 := (mem_Icc.mp hi).2
      let m : Fin 105 := ⟨i - 1, by omega⟩
      have hm_eq : m.val + 1 = i := by dsimp only [m]; omega
      have hLm_ge : (2 : ℝ) ≤ L_main m := by
        have hlog105 : Real.log X ≤ Real.log X ^ 105 := by
          calc Real.log X = Real.log X ^ 1 := (pow_one _).symm
            _ ≤ Real.log X ^ 105 := pow_le_pow_right₀ (by linarith) (by decide)
        have hWt' : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW_pos
        have h1 : c_Lmain * Real.log X ^ 105 ≤ (E₁ / (W.totient : ℝ)) * ((J₀_box - ε) * U_sc ^ 106) := by
          rw [hU_eq, mul_pow]
          have hE1_lb : ((999996 : ℝ) / 1000000) * (A₀ * Real.log X)⁻¹ ≤ E₁ :=
            (mul_le_mul_of_nonneg_left hE₀_lb (by norm_num)).trans hE₁_ge
          have heq : c_Lmain * Real.log X ^ 105 =
              (((999996 : ℝ) / 1000000) * (A₀ * Real.log X)⁻¹ / (W.totient : ℝ)) *
                ((J₀_box - ε) * (c_U ^ 106 * Real.log X ^ 106)) := by
            dsimp only [c_Lmain]
            rw [show (106 : ℕ) = 105 + 1 by rfl, pow_succ]
            field_simp [hWt'.ne', hA₀_pos.ne', hlogX_pos.ne']
          rw [heq]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hE1_lb hWt'.le)
            (mul_nonneg (by linarith) (mul_nonneg (pow_nonneg hc_U_pos.le 106) (pow_nonneg hlogX_pos.le 106)))
        have h2 : (2 : ℝ) ≤ c_Lmain * Real.log X := by
          have := (div_le_iff₀ hc_Lmain_pos).mp hlog_ge_Lmain
          linarith
        exact h2.trans ((mul_le_mul_of_nonneg_left hlog105 hc_Lmain_pos.le).trans (h1.trans (hL_main_ge m)))
      have hact_eq : (∑ d ∈ D_set, ∑ b ∈ range d, c d b *
          (if (36 ^ i * b + 1).Coprime (36 ^ i * d) then ((36 ^ i : ℕ) : ℝ) / ((36 ^ i * d).totient : ℝ) else 0)) =
          L_actual m := by
        dsimp only [L_actual]; rw [hm_eq]
      rw [hact_eq]
      have herr_m := (abs_le.mp (hL_err m)).1
      linarith
    -- Condition (7): (∑ v d b / d) + 3 ≤ (99999/100000 / log X) * ∑ i ∈ Icc 1 105, L i
    · dsimp only
      have hsum_L_eq : (∑ i ∈ Icc 1 105, ∑ d ∈ D_set, ∑ b ∈ range d, c d b *
          (if (36 ^ i * b + 1).Coprime (36 ^ i * d) then ((36 ^ i : ℕ) : ℝ) / ((36 ^ i * d).totient : ℝ) else 0)) =
          ∑ m : Fin 105, L_actual m := by
        refine sum_nbij' (fun i => ⟨(i - 1) % 105, Nat.mod_lt _ (by decide)⟩) (fun m => m.val + 1)
          ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro m _; exact mem_Icc.mpr ⟨by omega, by omega⟩
        · intro i hi
          have h1 := (mem_Icc.mp hi).1; have h2 := (mem_Icc.mp hi).2
          change (i - 1) % 105 + 1 = i
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · intro m _; apply Fin.ext; exact Nat.mod_eq_of_lt m.isLt
        · intro i hi
          have h1 := (mem_Icc.mp hi).1; have h2 := (mem_Icc.mp hi).2
          have hm_eq : (i - 1) % 105 + 1 = i := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          dsimp only [L_actual]; rw [hm_eq]
      change V_actual + 3 ≤ ((99999 : ℝ) / 100000 / Real.log X) * _
      rw [hsum_L_eq]
      have hsum_L_ge : (∑ m : Fin 105, L_main m) - 105 / 1000 ≤ ∑ m : Fin 105, L_actual m := by
        have hpt : ∀ m : Fin 105, L_main m - 1 / 1000 ≤ L_actual m := fun m => by
          linarith [(abs_le.mp (hL_err m)).1]
        calc
          (∑ m : Fin 105, L_main m) - 105 / 1000
              = ∑ m : Fin 105, (L_main m - 1 / 1000) := by
                rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ ∑ m : Fin 105, L_actual m := sum_le_sum fun m _ => hpt m
      have hfactor_pos : 0 < ((99999 : ℝ) / 100000 / Real.log X) := by positivity
      have hsmall_err : ((99999 : ℝ) / 100000 / Real.log X) * (105 / 1000) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hlogX_pos]
        linarith
      have hRHS_ge : ((99999 : ℝ) / 100000 / Real.log X) * (∑ m : Fin 105, L_main m) - 1 ≤
          ((99999 : ℝ) / 100000 / Real.log X) * (∑ m : Fin 105, L_actual m) := by
        have h1 := mul_le_mul_of_nonneg_left hsum_L_ge hfactor_pos.le
        rw [mul_sub] at h1
        linarith
      have hsum_main_ge : (105 : ℝ) * ((E₁ / (W.totient : ℝ)) * ((J₀_box - ε) * U_sc ^ 106)) ≤
          ∑ m : Fin 105, L_main m := by
        calc
          (105 : ℝ) * ((E₁ / (W.totient : ℝ)) * ((J₀_box - ε) * U_sc ^ 106))
              = ∑ _m : Fin 105, ((E₁ / (W.totient : ℝ)) * ((J₀_box - ε) * U_sc ^ 106)) := by
                rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
          _ ≤ ∑ m : Fin 105, L_main m := sum_le_sum fun m _ => hL_main_ge m
      have hmain_cancel : ((99999 : ℝ) / 100000 / Real.log X) *
          ((105 : ℝ) * ((E₁ / (W.totient : ℝ)) * ((J₀_box - ε) * U_sc ^ 106))) =
          (E₁ / (W : ℝ)) * U_sc ^ 105 *
            (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) := by
        have hWt0 : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hW_pos).ne'
        have hW0 : (W : ℝ) ≠ 0 := by exact_mod_cast hW_pos.ne'
        have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
        rw [show (106 : ℕ) = 105 + 1 by rfl, pow_succ U_sc 105]
        generalize U_sc ^ 105 = U105
        rw [hU_eq]
        dsimp only [c_U]
        field_simp [hWt0, hW0, hL0, hlogX_pos.ne']
      have hcoeff_gap : (I_box + ε) + ((1 : ℝ) / 10000) * I_box ≤
          ((999996 : ℝ) / 1000000) *
            (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) := by
        have hJ_lb : ((999999 : ℝ) / 1000000) * ((40018 : ℝ) / 10000 * I_box) ≤
            ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε) := by
          have h1 : ((999999 : ℝ) / 1000000) * J₀_box ≤ J₀_box - ε := by linarith
          calc
            ((999999 : ℝ) / 1000000) * ((40018 : ℝ) / 10000 * I_box)
                ≤ ((999999 : ℝ) / 1000000) * (((105 : ℝ) / (L : ℝ)) * J₀_box) :=
                  mul_le_mul_of_nonneg_left hgap_box'.le (by norm_num)
            _ = ((105 : ℝ) / (L : ℝ)) * (((999999 : ℝ) / 1000000) * J₀_box) := by ring
            _ ≤ ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
        have hnum : (1000001 : ℝ) / 1000000 + (1 : ℝ) / 10000 ≤
            ((999996 : ℝ) / 1000000) * ((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) *
              ((999999 : ℝ) / 1000000) * ((40018 : ℝ) / 10000) := by norm_num
        have hI_ub : I_box + ε + (1 : ℝ) / 10000 * I_box ≤
            ((1000001 : ℝ) / 1000000 + (1 : ℝ) / 10000) * I_box := by linarith
        calc
          I_box + ε + (1 : ℝ) / 10000 * I_box
              ≤ ((1000001 : ℝ) / 1000000 + (1 : ℝ) / 10000) * I_box := hI_ub
          _ ≤ (((999996 : ℝ) / 1000000) * ((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) *
                ((999999 : ℝ) / 1000000) * ((40018 : ℝ) / 10000)) * I_box :=
                mul_le_mul_of_nonneg_right hnum hI_pos'.le
          _ = ((999996 : ℝ) / 1000000) * ((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) *
                (((999999 : ℝ) / 1000000) * ((40018 : ℝ) / 10000 * I_box)) := by ring
          _ ≤ ((999996 : ℝ) / 1000000) * ((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) *
                (((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) :=
                mul_le_mul_of_nonneg_left hJ_lb (by norm_num)
          _ = ((999996 : ℝ) / 1000000) *
                (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) := by ring
      have hsurplus : (10 : ℝ) ≤ (E₀ / (W : ℝ)) * U_sc ^ 105 * (((1 : ℝ) / 10000) * I_box) := by
        have h1 : (10 : ℝ) ≤ c_scale * Real.log X * (((1 : ℝ) / 10000) * I_box) := by
          have hmul := (div_le_iff₀ (mul_pos hI_pos' hc_scale_pos)).mp hlog_ge_scale
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right hscale_lb (by positivity))
      have hmain_diff : V_main + 10 ≤
          ((99999 : ℝ) / 100000 / Real.log X) * (∑ m : Fin 105, L_main m) := by
        have hstep1 : V_main + 10 ≤ (E₀ / (W : ℝ)) * U_sc ^ 105 * (I_box + ε + (1 : ℝ) / 10000 * I_box) := by
          have : (E₀ / (W : ℝ)) * ((I_box + ε) * U_sc ^ 105) +
              (E₀ / (W : ℝ)) * U_sc ^ 105 * (((1 : ℝ) / 10000) * I_box) =
              (E₀ / (W : ℝ)) * U_sc ^ 105 * (I_box + ε + (1 : ℝ) / 10000 * I_box) := by ring
          linarith
        have hstep2 : (E₀ / (W : ℝ)) * U_sc ^ 105 * (I_box + ε + (1 : ℝ) / 10000 * I_box) ≤
            (E₁ / (W : ℝ)) * U_sc ^ 105 *
              (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) := by
          calc
            (E₀ / (W : ℝ)) * U_sc ^ 105 * (I_box + ε + (1 : ℝ) / 10000 * I_box)
                ≤ (E₀ / (W : ℝ)) * U_sc ^ 105 * (((999996 : ℝ) / 1000000) *
                    (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε))) :=
                  mul_le_mul_of_nonneg_left hcoeff_gap
                    (mul_nonneg (div_nonneg hE₀_pos.le (Nat.cast_nonneg W)) (pow_nonneg hU_pos.le 105))
            _ = (((999996 : ℝ) / 1000000) * E₀ / (W : ℝ)) * U_sc ^ 105 *
                  (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) := by ring
            _ ≤ (E₁ / (W : ℝ)) * U_sc ^ 105 *
                  (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hE₁_ge (Nat.cast_nonneg W))
                      (pow_nonneg hU_pos.le 105))
                    (by
                      have hJpos : 0 < J₀_box - ε := by linarith
                      have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
                      positivity)
        have hstep3 := mul_le_mul_of_nonneg_left hsum_main_ge hfactor_pos.le
        rw [hmain_cancel] at hstep3
        exact hstep1.trans (hstep2.trans hstep3)
      have hV_ub : V_actual ≤ V_main + 1 / 1000 := by linarith [(abs_le.mp hV_err).2]
      linarith

end MaynardBrun

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.H4 :=
  MaynardBrun.main_H4

