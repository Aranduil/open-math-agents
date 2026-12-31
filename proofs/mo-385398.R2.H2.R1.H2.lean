import OMAReductions.R_mo_385398_R2_H2_R1

-- Credit: @ordinarybob
/-!
# Proof of `mo-385398.R2.H2.R1.H2`

Evaluates the dyadic (`W = 1` or even prime-power `W`) contribution in the alternating-path
expansion of MO 385398 via block decomposition, odd-block cancellation, placement/orientation
polynomial functionals, and generating-function identities.
-/

namespace MO385398H2

open Finset Equiv Polynomial
open scoped Classical BigOperators

/- Section 1: Polynomial integral functional int01 on Polynomial ℚ -/

noncomputable def int01 (P : Polynomial ℚ) : ℚ :=
  ∑ k ∈ P.support, P.coeff k / ((k : ℚ) + 1)

lemma int01_eq_sum {P : Polynomial ℚ} {s : Finset ℕ} (hs : P.support ⊆ s) :
    int01 P = ∑ k ∈ s, P.coeff k / ((k : ℚ) + 1) := by
  unfold int01
  refine Finset.sum_subset hs ?_
  intro k _ hk
  rw [Polynomial.notMem_support_iff.mp hk, zero_div]

lemma int01_zero : int01 0 = 0 := by
  simp [int01]

lemma int01_add (P Q : Polynomial ℚ) : int01 (P + Q) = int01 P + int01 Q := by
  have hs : (P + Q).support ⊆ P.support ∪ Q.support := Polynomial.support_add
  rw [int01_eq_sum hs, int01_eq_sum subset_union_left, int01_eq_sum subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_add, add_div]

lemma int01_C_mul (c : ℚ) (P : Polynomial ℚ) : int01 (C c * P) = c * int01 P := by
  have hs : (C c * P).support ⊆ P.support := by
    intro k hk
    rw [Polynomial.mem_support_iff] at hk ⊢
    rw [Polynomial.coeff_C_mul] at hk
    exact right_ne_zero_of_mul hk
  rw [int01_eq_sum hs, int01, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_C_mul, mul_div_assoc]

lemma int01_sub (P Q : Polynomial ℚ) : int01 (P - Q) = int01 P - int01 Q := by
  have h1 : P - Q = P + C (-1 : ℚ) * Q := by simp [sub_eq_add_neg]
  rw [h1, int01_add, int01_C_mul]
  ring

lemma int01_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    int01 (∑ i ∈ s, f i) = ∑ i ∈ s, int01 (f i) := by
  induction s using Finset.induction with
  | empty => simp [int01_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, int01_add, ih]

lemma int01_monomial (k : ℕ) (c : ℚ) : int01 (monomial k c) = c / ((k : ℚ) + 1) := by
  by_cases hc : c = 0
  · subst hc; simp [int01_zero]
  · simp [int01, Polynomial.support_monomial k hc]

lemma int01_derivative (P : Polynomial ℚ) : int01 P.derivative = P.eval 1 - P.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.derivative_add, int01_add, hp, hq, Polynomial.eval_add, Polynomial.eval_add]
    ring
  | monomial k c =>
    cases k with
    | zero =>
      simp [Polynomial.derivative_C, int01_zero]
    | succ k =>
      rw [Polynomial.derivative_monomial, int01_monomial, Polynomial.eval_monomial,
        Polynomial.eval_monomial]
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      simp only [one_pow, mul_one, zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero]
      push_cast
      field_simp [hne]

lemma int01_one_sub_pow (b : ℕ) : int01 ((1 - X : Polynomial ℚ) ^ b) = 1 / ((b : ℚ) + 1) := by
  have hd : ((1 - X : Polynomial ℚ) ^ (b + 1)).derivative =
      C (-((b : ℚ) + 1)) * (1 - X : Polynomial ℚ) ^ b := by
    rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X]
    simp [Polynomial.C_neg, Polynomial.C_add]
    ring
  have h := int01_derivative ((1 - X : Polynomial ℚ) ^ (b + 1))
  rw [hd, int01_C_mul] at h
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    sub_self, zero_pow (Nat.succ_ne_zero b), sub_zero, one_pow] at h
  have hne : ((b : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hne] at h ⊢
  linarith

lemma int01_beta (a b : ℕ) :
    int01 (X ^ a * (1 - X : Polynomial ℚ) ^ b) =
      ((a.factorial * b.factorial : ℕ) : ℚ) / ((a + b + 1).factorial : ℚ) := by
  induction a generalizing b with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, one_mul, zero_add]
    rw [int01_one_sub_pow]
    have hfac : ((b + 1).factorial : ℚ) = ((b : ℚ) + 1) * (b.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hb0 : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hb1 : ((b : ℚ) + 1) ≠ 0 := by positivity
    rw [hfac]
    field_simp [hb0, hb1]
  | succ a ih =>
    have hd : (X ^ (a + 1) * (1 - X : Polynomial ℚ) ^ (b + 1)).derivative =
        C ((a : ℚ) + 1) * (X ^ a * (1 - X : Polynomial ℚ) ^ (b + 1)) -
        C ((b : ℚ) + 1) * (X ^ (a + 1) * (1 - X : Polynomial ℚ) ^ b) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X]
      simp [Polynomial.C_add]
      ring
    have h := int01_derivative (X ^ (a + 1) * (1 - X : Polynomial ℚ) ^ (b + 1))
    rw [hd, int01_sub, int01_C_mul, int01_C_mul] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, sub_zero] at h
    have hih := ih (b + 1)
    have hb1 : ((b : ℚ) + 1) ≠ 0 := by positivity
    have h1 : int01 (X ^ (a + 1) * (1 - X : Polynomial ℚ) ^ b) =
        ((a : ℚ) + 1) / ((b : ℚ) + 1) * int01 (X ^ a * (1 - X : Polynomial ℚ) ^ (b + 1)) := by
      field_simp [hb1]
      linarith
    rw [h1, hih]
    have hsum : a + (b + 1) + 1 = a + 1 + b + 1 := by omega
    rw [hsum]
    push_cast
    rw [Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have hden : ((a + 1 + b + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hb1, hden]

lemma int01_one_sub_two_X_pow (r : ℕ) :
    int01 ((1 - 2 * X : Polynomial ℚ) ^ r) =
      if Even r then 1 / ((r : ℚ) + 1) else 0 := by
  have hd : ((1 - 2 * X : Polynomial ℚ) ^ (r + 1)).derivative =
      C (-2 * ((r : ℚ) + 1)) * (1 - 2 * X : Polynomial ℚ) ^ r := by
    have h2x : (1 - 2 * X : Polynomial ℚ) = 1 - C 2 * X := by
      ext k; rcases k with _ | _ | k <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
    rw [h2x, Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_C_mul_X]
    simp only [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_neg, map_ofNat, map_one,
      Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  have h := int01_derivative ((1 - 2 * X : Polynomial ℚ) ^ (r + 1))
  rw [hd, int01_C_mul] at h
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, mul_one, mul_zero, sub_zero, one_pow] at h
  have hne : ((r : ℚ) + 1) ≠ 0 := by positivity
  by_cases he : Even r
  · rw [if_pos he]
    obtain ⟨k, rfl⟩ := he
    have hp : (1 - 2 : ℚ) ^ (k + k + 1) = -1 := by
      rw [show (1 - 2 : ℚ) = -1 by ring, show k + k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [hp] at h
    push_cast at h ⊢
    field_simp [hne]
    linarith
  · rw [if_neg he]
    have ho : Odd r := Nat.not_even_iff_odd.mp he
    obtain ⟨k, rfl⟩ := ho
    have hp : (1 - 2 : ℚ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show (1 - 2 : ℚ) = -1 by ring, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
      norm_num
    rw [hp] at h
    push_cast at h
    have h2 : (-2 * ((2 * (k : ℚ) + 1) + 1)) ≠ 0 := by linarith
    have hzero : (-2 * ((2 * (k : ℚ) + 1) + 1)) * int01 ((1 - 2 * X : Polynomial ℚ) ^ (2 * k + 1)) = 0 := by
      linarith
    exact (mul_eq_zero.mp hzero).resolve_left h2

lemma int01_orientation_denom (j : ℕ) :
    (2 * ((j : ℚ) + 1 + ((j % 2 : ℕ) : ℚ))) *
      int01 ((1 - X : Polynomial ℚ) * (1 - 2 * X : Polynomial ℚ) ^ j) = 1 := by
  have hdecomp : (1 - X : Polynomial ℚ) * (1 - 2 * X : Polynomial ℚ) ^ j =
      C (1 / 2 : ℚ) * (1 - 2 * X : Polynomial ℚ) ^ j +
      C (1 / 2 : ℚ) * (1 - 2 * X : Polynomial ℚ) ^ (j + 1) := by
    rw [pow_succ]
    have h1 : (1 - X : Polynomial ℚ) = C (1 / 2 : ℚ) + C (1 / 2 : ℚ) * (1 - 2 * X) := by
      ext k
      rcases k with _ | _ | k
      · simp [Polynomial.coeff_one, Polynomial.coeff_X]; ring
      · simp [Polynomial.coeff_one, Polynomial.coeff_X]
      · simp [Polynomial.coeff_one, Polynomial.coeff_X]
    rw [h1]
    ring
  rw [hdecomp, int01_add, int01_C_mul, int01_C_mul, int01_one_sub_two_X_pow,
    int01_one_sub_two_X_pow]
  by_cases hj : Even j
  · have hodd : ¬ Even (j + 1) := by
      obtain ⟨k, rfl⟩ := hj
      rw [Nat.even_iff]; omega
    have hmod : j % 2 = 0 := Nat.even_iff.mp hj
    rw [if_pos hj, if_neg hodd, hmod]
    push_cast
    have hne : ((j : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hne]
    ring
  · have heven : Even (j + 1) := by
      have ho := Nat.not_even_iff_odd.mp hj
      obtain ⟨k, rfl⟩ := ho
      exact ⟨k + 1, by omega⟩
    have hmod : j % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hj)
    rw [if_neg hj, if_pos heven, hmod]
    push_cast
    have hne : ((j : ℚ) + 2) ≠ 0 := by positivity
    field_simp [hne]
    ring

/- Section 2: 2-power binomial characterization & split-set equality -/

lemma pow2_iff_eq_one_or_even_isPrimePow (w : ℕ) :
    (w = 1 ∨ (Even w ∧ IsPrimePow w)) ↔ ∃ e : ℕ, w = 2 ^ e := by
  constructor
  · rintro (rfl | ⟨he, hp⟩)
    · exact ⟨0, by norm_num⟩
    · rw [isPrimePow_nat_iff] at hp
      obtain ⟨p, k, hpp, hk, rfl⟩ := hp
      have h2dvd : 2 ∣ p ^ k := even_iff_two_dvd.mp he
      have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2dvd
      have hp2 : p = 2 := ((Nat.dvd_prime hpp).mp h2p).resolve_left (by decide) |>.symm
      exact ⟨k, by rw [hp2]⟩
  · rintro ⟨e, rfl⟩
    cases e with
    | zero => exact Or.inl rfl
    | succ e =>
      right
      refine ⟨?_, ?_⟩
      · rw [even_iff_two_dvd, pow_succ']; exact dvd_mul_right 2 _
      · rw [isPrimePow_nat_iff]
        exact ⟨2, e + 1, Nat.prime_two, Nat.succ_pos e, rfl⟩

lemma lt_choose_of_two_le {m k : ℕ} (h1 : 2 ≤ k) (h2 : k + 2 ≤ m) : m < m.choose k := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases hk2 : k = 2
    · subst hk2
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have hm : 3 ≤ m := by omega
      have hprod : (m + 1) * m ≥ 2 * (m + 1) + 2 := by nlinarith
      omega
    · by_cases hkm : k = m - 1
      · have hsym : (m + 1).choose k = (m + 1).choose 2 := by
          rw [← Nat.choose_symm (by omega : k ≤ m + 1)]
          congr 1; omega
        rw [hsym, Nat.choose_two_right, Nat.add_sub_cancel]
        have hm : 3 ≤ m := by omega
        have hprod : (m + 1) * m ≥ 2 * (m + 1) + 2 := by nlinarith
        omega
      · have hstep1 : m < m.choose (k - 1) := ih (by omega) (by omega)
        have hstep2 : m < m.choose k := ih h1 (by omega)
        have hpas : (m + 1).choose k = m.choose (k - 1) + m.choose k := by
          cases k with
          | zero => omega
          | succ k' => exact Nat.choose_succ_succ m k'
        omega

lemma padicValNat_two_choose_le (m k : ℕ) (hk : k ≤ m) (hm : 0 < m) :
    2 ^ padicValNat 2 (m.choose k) ≤ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcho_pos : 0 < m.choose k := Nat.choose_pos hk
  have hfac_eq : m.choose k * k.factorial * (m - k).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk
  have hv_eq : padicValNat 2 (m.choose k) + padicValNat 2 k.factorial +
      padicValNat 2 (m - k).factorial = padicValNat 2 m.factorial := by
    have h1 := padicValNat.mul (a := m.choose k * k.factorial) (b := (m - k).factorial)
      (p := 2) (mul_ne_zero hcho_pos.ne' (Nat.factorial_ne_zero k)) (Nat.factorial_ne_zero _)
    have h2 := padicValNat.mul (a := m.choose k) (b := k.factorial)
      (p := 2) hcho_pos.ne' (Nat.factorial_ne_zero k)
    rw [← hfac_eq, h1, h2]
  let b := Nat.log 2 m + 1
  have hlt_m : Nat.log 2 m < b := Nat.lt_succ_self _
  have hlt_k : Nat.log 2 k < b := lt_of_le_of_lt (Nat.log_mono_right hk) hlt_m
  have hlt_mk : Nat.log 2 (m - k) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.sub_le m k)) hlt_m
  have hfm := padicValNat_factorial (p := 2) (n := m) (b := b) hlt_m
  have hfk := padicValNat_factorial (p := 2) (n := k) (b := b) hlt_k
  have hfmk := padicValNat_factorial (p := 2) (n := m - k) (b := b) hlt_mk
  have hv_le : padicValNat 2 (m.choose k) ≤ Nat.log 2 m := by
    have hsum_le : ∑ i ∈ Ico 1 b, (m / 2 ^ i) ≤
        Nat.log 2 m + ∑ i ∈ Ico 1 b, (k / 2 ^ i) + ∑ i ∈ Ico 1 b, ((m - k) / 2 ^ i) := by
      have hterm : ∀ i ∈ Ico 1 b, m / 2 ^ i ≤ 1 + k / 2 ^ i + (m - k) / 2 ^ i := by
        intro i _
        have hd : 0 < 2 ^ i := by positivity
        have hadd : k + (m - k) = m := Nat.add_sub_of_le hk
        have hdm := Nat.div_add_mod m (2 ^ i)
        have hdk := Nat.div_add_mod k (2 ^ i)
        have hdmk := Nat.div_add_mod (m - k) (2 ^ i)
        have hrm := Nat.mod_lt m hd
        have hrk := Nat.mod_lt k hd
        have hrmk := Nat.mod_lt (m - k) hd
        have hlt : 2 ^ i * (m / 2 ^ i) < 2 ^ i * (1 + k / 2 ^ i + (m - k) / 2 ^ i + 1) := by
          have hexp : 2 ^ i * (1 + k / 2 ^ i + (m - k) / 2 ^ i + 1) =
              2 ^ i + 2 ^ i * (k / 2 ^ i) + 2 ^ i * ((m - k) / 2 ^ i) + 2 ^ i := by ring
          rw [hexp]
          omega
        have hlt2 := Nat.lt_of_mul_lt_mul_left hlt
        omega
      calc ∑ i ∈ Ico 1 b, (m / 2 ^ i)
          ≤ ∑ i ∈ Ico 1 b, (1 + k / 2 ^ i + (m - k) / 2 ^ i) := Finset.sum_le_sum hterm
        _ = (∑ _i ∈ Ico 1 b, 1) + (∑ i ∈ Ico 1 b, k / 2 ^ i) +
              (∑ i ∈ Ico 1 b, (m - k) / 2 ^ i) := by
            simp [Finset.sum_add_distrib]
        _ = Nat.log 2 m + ∑ i ∈ Ico 1 b, k / 2 ^ i + ∑ i ∈ Ico 1 b, (m - k) / 2 ^ i := by
            simp [b]
    omega
  exact (Nat.pow_le_pow_right (by decide) hv_le).trans (Nat.pow_log_le_self 2 hm.ne')

lemma choose_eq_pow_two_iff {m k : ℕ} (hk : k ≤ m) :
    (∃ e : ℕ, m.choose k = 2 ^ e) ↔
      k = 0 ∨ k = m ∨ ((k = 1 ∨ k + 1 = m) ∧ 2 ≤ m ∧ ∃ e : ℕ, m = 2 ^ e) := by
  constructor
  · rintro ⟨e, he⟩
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    by_cases hkm : k = m
    · exact Or.inr (Or.inl hkm)
    by_cases hk1 : k = 1
    · right; right
      refine ⟨Or.inl hk1, by omega, e, ?_⟩
      simpa [hk1] using he
    by_cases hkm1 : k + 1 = m
    · right; right
      refine ⟨Or.inr hkm1, by omega, e, ?_⟩
      have hsym : m.choose k = m := by
        rw [← Nat.choose_symm hk, show m - k = 1 by omega, Nat.choose_one_right]
      exact hsym ▸ he
    · exfalso
      have hlt : m < m.choose k := lt_choose_of_two_le (by omega) (by omega)
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hle : 2 ^ padicValNat 2 (m.choose k) ≤ m :=
        padicValNat_two_choose_le m k hk (by omega)
      rw [he, padicValNat.prime_pow] at hle
      omega
  · rintro (rfl | rfl | ⟨hk1 | hkm1, hm2, e, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨e, by simp [hk1]⟩
    · exact ⟨e, by rw [← Nat.choose_symm hk, show 2 ^ e - k = 1 by omega, Nat.choose_one_right]⟩

/- Section 2b: Path heights, split sets, and PowerSeries generating identities -/

def pathH {n : ℕ} (a b : Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℕ :=
  (∑ j ∈ Ici i, (a j).val) - ∑ j ∈ Ici i, (b j).val

def pathOk {n : ℕ} (a b : Perm (Fin (n + 1))) : Prop :=
  ∀ i, (∑ j ∈ Ici i, (b j).val) ≤ (∑ j ∈ Ici i, (a j).val) ∧
    pathH a b i ≤ (a i).val ∧ (a i).val ≤ (b i).val + pathH a b i

def pathT {n : ℕ} (a b : Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℕ :=
  (b i).val + pathH a b i - (a i).val

def pathW {n : ℕ} (a b : Perm (Fin (n + 1))) : ℕ :=
  ∏ i, (a i).val.choose (pathH a b i)

def pathS {n : ℕ} (a b : Perm (Fin (n + 1))) : ℤ :=
  (a.sign : ℤ) * (b.sign : ℤ) * (-1 : ℤ) ^ (∑ i, pathH a b i)

noncomputable def dyadicL (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun t => 2 ≤ t ∧ ∃ e : ℕ, t = 2 ^ e

lemma pathH_zero {n : ℕ} (a b : Perm (Fin (n + 1))) : pathH a b 0 = 0 := by
  have hi : Ici (0 : Fin (n + 1)) = univ := by ext j; simp
  unfold pathH
  rw [hi, Equiv.sum_comp a Fin.val, Equiv.sum_comp b Fin.val, Nat.sub_self]

lemma pathT_last {n : ℕ} (a b : Perm (Fin (n + 1))) (hok : pathOk a b) :
    pathT a b (Fin.last n) = 0 := by
  have hi : Ici (Fin.last n) = {Fin.last n} := by
    ext j; rw [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]; omega
  have hc := (hok (Fin.last n)).1
  simp only [pathT, pathH, hi, sum_singleton] at hc ⊢
  omega

lemma pathT_castSucc {n : ℕ} (a b : Perm (Fin (n + 1))) (hok : pathOk a b) (i : Fin n) :
    pathT a b i.castSucc = pathH a b i.succ := by
  have hi : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
    ext j
    rw [mem_Ici, mem_insert, mem_Ici, Fin.le_def, Fin.ext_iff, Fin.le_def,
      Fin.val_castSucc, Fin.val_succ]
    omega
  have hm : i.castSucc ∉ Ici i.succ := by simp
  have hc := (hok i.castSucc).1
  have hc' := (hok i.succ).1
  simp only [pathT, pathH, hi, sum_insert hm] at hc hc' ⊢
  omega

lemma pathW_eq_prod_b {n : ℕ} (a b : Perm (Fin (n + 1))) (hok : pathOk a b) :
    pathW a b = ∏ i, (b i).val.choose (pathT a b i) := by
  have ha (i) : pathH a b i ≤ (a i).val := (hok i).2.1
  have hb (i) : pathT a b i ≤ (b i).val := by have := hok i; unfold pathT; omega
  have he (i) : (a i).val - pathH a b i = (b i).val - pathT a b i := by
    have := hok i; unfold pathT; omega
  have shift : (∏ i, (pathT a b i).factorial) = ∏ i, (pathH a b i).factorial := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ (fun i => (pathH a b i).factorial),
      pathH_zero, pathT_last a b hok, mul_comm]
    simp_rw [pathT_castSucc a b hok]
  have e (i : Fin (n + 1)) :
      (a i).val.choose (pathH a b i) * (pathH a b i).factorial *
        ((a i).val - pathH a b i).factorial = (a i).val.factorial :=
    Nat.choose_mul_factorial_mul_factorial (ha i)
  have f (i : Fin (n + 1)) :
      (b i).val.choose (pathT a b i) * (pathT a b i).factorial *
        ((a i).val - pathH a b i).factorial = (b i).val.factorial := by
    rw [he]
    exact Nat.choose_mul_factorial_mul_factorial (hb i)
  have x := prod_congr (s₁ := univ) rfl fun i _ => e i
  have y := prod_congr (s₁ := univ) rfl fun i _ => f i
  simp only [prod_mul_distrib, shift, Equiv.prod_comp a (fun i => i.val.factorial),
    Equiv.prod_comp b (fun i => i.val.factorial)] at x y
  have nz (g : Fin (n + 1) → ℕ) : (∏ i, (g i).factorial) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
  exact mul_right_cancel₀ (nz (pathH a b))
    (mul_right_cancel₀ (nz (fun i => (a i).val - pathH a b i)) (x.trans y.symm))

def splitSetU {n : ℕ} (a b : Perm (Fin (n + 1))) : Finset ℕ :=
  (univ.filter fun i => 0 < pathH a b i ∧ pathH a b i < (a i).val).image (fun i => (a i).val)

def splitSetV {n : ℕ} (a b : Perm (Fin (n + 1))) : Finset ℕ :=
  (univ.filter fun i => 0 < pathT a b i ∧ pathT a b i < (b i).val).image (fun i => (b i).val)

lemma dvd_pow_two_iff {x e : ℕ} (hd : x ∣ 2 ^ e) : ∃ k : ℕ, x = 2 ^ k := by
  rw [Nat.dvd_prime_pow Nat.prime_two] at hd
  obtain ⟨k, _, hk⟩ := hd
  exact ⟨k, hk⟩

lemma splitSet_eq_and_W {n : ℕ} (a b : Perm (Fin (n + 1))) (hok : pathOk a b)
    (hw : ∃ e : ℕ, pathW a b = 2 ^ e) :
    splitSetU a b ⊆ dyadicL n ∧
    splitSetU a b = splitSetV a b ∧
    pathW a b = ∏ x ∈ splitSetU a b, x ∧
    (∀ i, (0 < pathH a b i ∧ pathH a b i < (a i).val) →
      (pathH a b i = 1 ∨ pathH a b i + 1 = (a i).val) ∧ (a i).val ∈ dyadicL n) ∧
    (∀ i, (0 < pathT a b i ∧ pathT a b i < (b i).val) →
      (pathT a b i = 1 ∨ pathT a b i + 1 = (b i).val) ∧ (b i).val ∈ dyadicL n) := by
  obtain ⟨e, he⟩ := hw
  have hUfac : ∀ i : Fin (n + 1), ∃ k : ℕ, (a i).val.choose (pathH a b i) = 2 ^ k := by
    intro i
    have hd := Finset.dvd_prod_of_mem (fun j => (a j).val.choose (pathH a b j)) (mem_univ i)
    have hpe : (∏ j : Fin (n + 1), (a j).val.choose (pathH a b j)) = 2 ^ e := he
    rw [hpe] at hd
    exact dvd_pow_two_iff hd
  have hVprod : (∏ i, (b i).val.choose (pathT a b i)) = 2 ^ e :=
    (pathW_eq_prod_b a b hok).symm.trans he
  have hVfac : ∀ i : Fin (n + 1), ∃ k : ℕ, (b i).val.choose (pathT a b i) = 2 ^ k := by
    intro i
    have hd := Finset.dvd_prod_of_mem (fun j => (b j).val.choose (pathT a b j)) (mem_univ i)
    rw [hVprod] at hd
    exact dvd_pow_two_iff hd
  have hUsplit : ∀ i, (0 < pathH a b i ∧ pathH a b i < (a i).val) →
      (pathH a b i = 1 ∨ pathH a b i + 1 = (a i).val) ∧ (a i).val ∈ dyadicL n := by
    intro i ⟨hpos, hlt⟩
    have hc := (choose_eq_pow_two_iff (hok i).2.1).mp (hUfac i)
    rcases hc with h0 | hm | ⟨h1, hm2, hp2⟩
    · omega
    · omega
    · exact ⟨h1, mem_filter.mpr ⟨mem_range.mpr (a i).isLt, hm2, hp2⟩⟩
  have hVsplit : ∀ i, (0 < pathT a b i ∧ pathT a b i < (b i).val) →
      (pathT a b i = 1 ∨ pathT a b i + 1 = (b i).val) ∧ (b i).val ∈ dyadicL n := by
    intro i ⟨hpos, hlt⟩
    have hb : pathT a b i ≤ (b i).val := by have := hok i; unfold pathT; omega
    have hc := (choose_eq_pow_two_iff hb).mp (hVfac i)
    rcases hc with h0 | hm | ⟨h1, hm2, hp2⟩
    · omega
    · omega
    · exact ⟨h1, mem_filter.mpr ⟨mem_range.mpr (b i).isLt, hm2, hp2⟩⟩
  have hUsub : splitSetU a b ⊆ dyadicL n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (hUsplit i (mem_filter.mp hi).2).2
  have hVsub : splitSetV a b ⊆ dyadicL n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (hVsplit i (mem_filter.mp hi).2).2
  have hWU : pathW a b = ∏ x ∈ splitSetU a b, x := by
    unfold pathW splitSetU
    rw [Finset.prod_image (fun i _ j _ hij => a.injective (Fin.ext hij))]
    rw [← Finset.prod_filter_mul_prod_filter_not univ
      (fun i => 0 < pathH a b i ∧ pathH a b i < (a i).val)]
    have hrest : (∏ i ∈ univ.filter (fun i => ¬ (0 < pathH a b i ∧ pathH a b i < (a i).val)),
        (a i).val.choose (pathH a b i)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hnot := (mem_filter.mp hi).2
      have hle := (hok i).2.1
      have hcases : pathH a b i = 0 ∨ pathH a b i = (a i).val := by omega
      rcases hcases with h0 | hm
      · simp [h0]
      · simp [hm]
    rw [hrest, mul_one]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hsp := (hUsplit i (mem_filter.mp hi).2).1
    rcases hsp with h1 | hm1
    · simp [h1]
    · rw [← Nat.choose_symm (hok i).2.1, show (a i).val - pathH a b i = 1 by omega,
        Nat.choose_one_right]
  have hWV : pathW a b = ∏ x ∈ splitSetV a b, x := by
    rw [pathW_eq_prod_b a b hok]
    unfold splitSetV
    rw [Finset.prod_image (fun i _ j _ hij => b.injective (Fin.ext hij))]
    rw [← Finset.prod_filter_mul_prod_filter_not univ
      (fun i => 0 < pathT a b i ∧ pathT a b i < (b i).val)]
    have hrest : (∏ i ∈ univ.filter (fun i => ¬ (0 < pathT a b i ∧ pathT a b i < (b i).val)),
        (b i).val.choose (pathT a b i)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hnot := (mem_filter.mp hi).2
      have hle : pathT a b i ≤ (b i).val := by have := hok i; unfold pathT; omega
      have hcases : pathT a b i = 0 ∨ pathT a b i = (b i).val := by omega
      rcases hcases with h0 | hm
      · simp [h0]
      · simp [hm]
    rw [hrest, mul_one]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hsp := (hVsplit i (mem_filter.mp hi).2).1
    have hle : pathT a b i ≤ (b i).val := by have := hok i; unfold pathT; omega
    rcases hsp with h1 | hm1
    · simp [h1]
    · rw [← Nat.choose_symm hle, show (b i).val - pathT a b i = 1 by omega,
        Nat.choose_one_right]
  have hpow2_not_succ : ∀ x y : ℕ, 4 ≤ x → (∃ e1, x = 2 ^ e1) → (∃ e2, y = 2 ^ e2) → y ≠ x + 1 := by
    rintro x y hx ⟨e1, rfl⟩ ⟨e2, rfl⟩ heq
    have he1 : 2 ≤ e1 := by
      by_contra hlt; interval_cases e1 <;> omega
    have he2 : 2 ≤ e2 := by
      by_contra hlt; interval_cases e2 <;> omega
    have h1 : 2 ∣ 2 ^ e1 := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ e2 := dvd_pow_self 2 (by omega)
    omega
  have hge4 : ∀ x : ℕ, 4 ≤ x → (x ∈ splitSetU a b ↔ x ∈ splitSetV a b) := by
    intro x hx
    constructor
    · intro hxU
      have hxL := hUsub hxU
      have hxp2 : ∃ e1, x = 2 ^ e1 := (mem_filter.mp hxL).2.2
      by_contra hxV
      have hxlt : x < n + 1 := mem_range.mp (mem_filter.mp hxL).1
      let j : Fin (n + 1) := b.symm ⟨x, hxlt⟩
      have hbj : (b j).val = x := by simp [j]
      have hnotV : ¬ (0 < pathT a b j ∧ pathT a b j < (b j).val) := fun hs =>
        hxV (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hs⟩, hbj⟩)
      have htb_le : pathT a b j ≤ (b j).val := by have := hok j; unfold pathT; omega
      have htj_cases : pathT a b j = 0 ∨ pathT a b j = x := by omega
      rcases htj_cases with htj0 | htjx
      · -- e_j = b_j - t_j = x = a_j - h_j
        have hej : (a j).val - pathH a b j = x := by
          have := hok j; unfold pathT at htj0; omega
        by_cases hjU : 0 < pathH a b j ∧ pathH a b j < (a j).val
        · have ⟨h1, hL⟩ := hUsplit j hjU
          have ha_p2 := (mem_filter.mp hL).2.2
          rcases h1 with h1 | hm1
          · exact hpow2_not_succ x (a j).val hx hxp2 ha_p2 (by omega)
          · omega
        · have hle := (hok j).2.1
          have haj : (a j).val = x ∧ pathH a b j = 0 := by omega
          obtain ⟨i, hi, hai⟩ := mem_image.mp hxU
          have hij : i = j := a.injective (Fin.ext (hai.trans haj.1.symm))
          subst hij
          have := (mem_filter.mp hi).2.1
          omega
      · -- t_j = x > 0 so j < Fin.last n, and h_{j+1} = x
        have hj_ne : j ≠ Fin.last n := by
          intro heq; rw [heq, pathT_last a b hok] at htjx; omega
        have hjlt : j.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt)
          (fun h => hj_ne (Fin.ext (by simpa using h)))
        let j' : Fin n := ⟨j.val, hjlt⟩
        have hcast : j'.castSucc = j := Fin.ext rfl
        have hsucc_h : pathH a b j'.succ = x := by
          rw [← pathT_castSucc a b hok j', hcast, htjx]
        by_cases hj'U : 0 < pathH a b j'.succ ∧ pathH a b j'.succ < (a j'.succ).val
        · have ⟨h1, hL⟩ := hUsplit j'.succ hj'U
          have ha_p2 := (mem_filter.mp hL).2.2
          rcases h1 with h1 | hm1
          · omega
          · exact hpow2_not_succ x (a j'.succ).val hx hxp2 ha_p2 (by omega)
        · have hle := (hok j'.succ).2.1
          have haj' : (a j'.succ).val = x := by omega
          obtain ⟨i, hi, hai⟩ := mem_image.mp hxU
          have hij : i = j'.succ := a.injective (Fin.ext (hai.trans haj'.symm))
          subst hij
          have := (mem_filter.mp hi).2.2
          omega
    · intro hxV
      have hxL := hVsub hxV
      have hxp2 : ∃ e1, x = 2 ^ e1 := (mem_filter.mp hxL).2.2
      by_contra hxU
      have hxlt : x < n + 1 := mem_range.mp (mem_filter.mp hxL).1
      let i : Fin (n + 1) := a.symm ⟨x, hxlt⟩
      have hai : (a i).val = x := by simp [i]
      have hnotU : ¬ (0 < pathH a b i ∧ pathH a b i < (a i).val) := fun hs =>
        hxU (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hs⟩, hai⟩)
      have hle := (hok i).2.1
      have hi_cases : pathH a b i = 0 ∨ pathH a b i = x := by omega
      rcases hi_cases with hi0 | hix
      · -- e_i = a_i - h_i = x = b_i - t_i
        have hei : (b i).val - pathT a b i = x := by
          have := hok i; unfold pathT; omega
        by_cases hiV : 0 < pathT a b i ∧ pathT a b i < (b i).val
        · have ⟨h1, hL⟩ := hVsplit i hiV
          have hb_p2 := (mem_filter.mp hL).2.2
          rcases h1 with h1 | hm1
          · exact hpow2_not_succ x (b i).val hx hxp2 hb_p2 (by omega)
          · omega
        · have htle : pathT a b i ≤ (b i).val := by have := hok i; unfold pathT; omega
          have hbi : (b i).val = x ∧ pathT a b i = 0 := by omega
          obtain ⟨j, hj, hbj⟩ := mem_image.mp hxV
          have hij : j = i := b.injective (Fin.ext (hbj.trans hbi.1.symm))
          subst hij
          have := (mem_filter.mp hj).2.1
          omega
      · -- h_i = x > 0 so i ≠ 0, and t_{i-1} = x
        have hi_ne : i ≠ 0 := by
          intro heq; rw [heq, pathH_zero] at hix; omega
        have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi_ne (Fin.ext h))
        let i' : Fin n := ⟨i.val - 1, by omega⟩
        have hsucc : i'.succ = i := Fin.ext (by simp [i']; omega)
        have hcast_t : pathT a b i'.castSucc = x := by
          rw [pathT_castSucc a b hok i', hsucc, hix]
        by_cases hi'V : 0 < pathT a b i'.castSucc ∧ pathT a b i'.castSucc < (b i'.castSucc).val
        · have ⟨h1, hL⟩ := hVsplit i'.castSucc hi'V
          have hb_p2 := (mem_filter.mp hL).2.2
          rcases h1 with h1 | hm1
          · omega
          · exact hpow2_not_succ x (b i'.castSucc).val hx hxp2 hb_p2 (by omega)
        · have htle : pathT a b i'.castSucc ≤ (b i'.castSucc).val := by
            have := hok i'.castSucc; unfold pathT; omega
          have hbi' : (b i'.castSucc).val = x := by omega
          obtain ⟨j, hj, hbj⟩ := mem_image.mp hxV
          have hij : j = i'.castSucc := b.injective (Fin.ext (hbj.trans hbi'.symm))
          subst hij
          have := (mem_filter.mp hj).2.2
          omega
  have hUV : splitSetU a b = splitSetV a b := by
    have hgt2 : splitSetU a b \ {2} = splitSetV a b \ {2} := by
      ext x
      simp only [mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨hxU, hx2⟩
        have hxL := hUsub hxU
        have ⟨hm2, e1, he1⟩ := (mem_filter.mp hxL).2
        have hx4 : 4 ≤ x := by
          have : 2 ≤ e1 := by by_contra hlt; interval_cases e1 <;> omega
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ e1 := Nat.pow_le_pow_right (by decide) this
            _ = x := he1.symm
        exact ⟨(hge4 x hx4).mp hxU, hx2⟩
      · rintro ⟨hxV, hx2⟩
        have hxL := hVsub hxV
        have ⟨hm2, e1, he1⟩ := (mem_filter.mp hxL).2
        have hx4 : 4 ≤ x := by
          have : 2 ≤ e1 := by by_contra hlt; interval_cases e1 <;> omega
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ e1 := Nat.pow_le_pow_right (by decide) this
            _ = x := he1.symm
        exact ⟨(hge4 x hx4).mpr hxV, hx2⟩
    have hprod_eq : ∏ x ∈ splitSetU a b, x = ∏ x ∈ splitSetV a b, x := hWU.symm.trans hWV
    have hprod_pos : 0 < ∏ x ∈ splitSetU a b \ {2}, x := by
      apply Finset.prod_pos
      intro x hx
      have := (mem_filter.mp (hUsub (mem_sdiff.mp hx).1)).2.1
      omega
    have h2iff : 2 ∈ splitSetU a b ↔ 2 ∈ splitSetV a b := by
      by_cases h1 : 2 ∈ splitSetU a b <;> by_cases h2 : 2 ∈ splitSetV a b
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · exfalso
        have hU' : ∏ x ∈ splitSetU a b, x = 2 * ∏ x ∈ splitSetU a b \ {2}, x := by
          rw [← Finset.mul_prod_erase _ _ h1, sdiff_singleton_eq_erase]
        have hV' : ∏ x ∈ splitSetV a b, x = ∏ x ∈ splitSetV a b \ {2}, x := by
          rw [sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h2]
        rw [hU', hV', ← hgt2] at hprod_eq
        omega
      · exfalso
        have hU' : ∏ x ∈ splitSetU a b, x = ∏ x ∈ splitSetU a b \ {2}, x := by
          rw [sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h1]
        have hV' : ∏ x ∈ splitSetV a b, x = 2 * ∏ x ∈ splitSetV a b \ {2}, x := by
          rw [← Finset.mul_prod_erase _ _ h2, sdiff_singleton_eq_erase]
        rw [hU', hV', ← hgt2] at hprod_eq
        omega
      · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
    ext x
    by_cases hx2 : x = 2
    · subst hx2; exact h2iff
    · have := Finset.ext_iff.mp hgt2 x
      simpa [hx2] using this
  exact ⟨hUsub, hUV, hWU, hUsplit, hVsplit⟩

/- Section 3: Generating-function identities in PowerSeries (Polynomial ℤ) -/

section GenFun

abbrev PY := Polynomial ℤ
abbrev PS := PowerSeries PY

noncomputable def Y : PS := PowerSeries.C (Polynomial.X : PY)
noncomputable def Z : PS := PowerSeries.X

noncomputable def wf (r : ℕ) : PY := if Even r then 1 else Polynomial.X
noncomputable def wg (s : ℕ) : PY := if s = 0 then 0 else if Odd s then Polynomial.X else -1

noncomputable def fPS : PS := PowerSeries.mk wf
noncomputable def gPS : PS := PowerSeries.mk wg

lemma mul_one_sub_Z_sq_coeff (A : PS) (k : ℕ) :
    PowerSeries.coeff k (A * (1 - Z ^ 2)) =
      if k < 2 then PowerSeries.coeff k A
      else PowerSeries.coeff k A - PowerSeries.coeff (k - 2) A := by
  rw [mul_sub, mul_one, map_sub]
  have h2 : PowerSeries.coeff k (A * Z ^ 2) = if k < 2 then 0 else PowerSeries.coeff (k - 2) A := by
    rw [show Z ^ 2 = PowerSeries.X ^ 2 from rfl, PowerSeries.coeff_mul_X_pow']
    by_cases hk : 2 ≤ k
    · rw [if_pos hk, if_neg (by omega)]
    · rw [if_neg hk, if_pos (by omega)]
  rw [h2]
  split_ifs <;> simp

lemma mul_one_sub_YZ_coeff (A : PS) (k : ℕ) :
    PowerSeries.coeff k (A * (1 - Y * Z)) =
      if k = 0 then PowerSeries.coeff 0 A
      else PowerSeries.coeff k A - Polynomial.X * PowerSeries.coeff (k - 1) A := by
  rw [mul_sub, mul_one, map_sub]
  have h1 : PowerSeries.coeff k (A * (Y * Z)) =
      if k = 0 then 0 else Polynomial.X * PowerSeries.coeff (k - 1) A := by
    rw [show A * (Y * Z) = (Y * A) * PowerSeries.X ^ 1 by unfold Z; ring,
      PowerSeries.coeff_mul_X_pow']
    cases k with
    | zero => simp
    | succ k =>
      simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel,
        Y, PowerSeries.coeff_C_mul]
  rw [h1]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

lemma fPS_mul : fPS * (1 - Z ^ 2) = 1 + Y * Z := by
  ext k
  rw [mul_one_sub_Z_sq_coeff]
  rcases k with _ | _ | k
  · simp [fPS, wf, Y, Z]
  · simp [fPS, wf, Y, Z]
  · have hsub : k + 2 - 2 = k := by omega
    have hev : Even (k + 2) ↔ Even k := by
      constructor
      · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hne0 : k + 2 ≠ 0 := by omega
    have hne1 : k + 2 ≠ 1 := by omega
    simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte, hsub, fPS, PowerSeries.coeff_mk, wf, hev,
      sub_self, map_add, PowerSeries.coeff_one, hne0, Y, Z, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, hne1, mul_zero, add_zero]

lemma gPS_mul : gPS * (1 - Z ^ 2) = Y * Z - Z ^ 2 := by
  ext k
  rw [mul_one_sub_Z_sq_coeff]
  rcases k with _ | _ | _ | k
  · simp [gPS, wg, Y, Z]
  · simp [gPS, wg, Y, Z, PowerSeries.coeff_X_pow]
  · simp [gPS, wg, Y, Z, PowerSeries.coeff_X_pow, show ¬ Odd 2 by decide]
  · have hsub : k + 3 - 2 = k + 1 := by omega
    have hodd : Odd (k + 3) ↔ Odd (k + 1) := by
      constructor
      · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hne1 : k + 3 ≠ 1 := by omega
    have hne2 : k + 3 ≠ 2 := by omega
    simp only [show ¬ (k + 3 < 2) by omega, ↓reduceIte, hsub, gPS, PowerSeries.coeff_mk, wg,
      Nat.succ_ne_zero, ↓reduceIte, hodd, sub_self, map_sub, Y, Z, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow, hne1, hne2, mul_zero]

noncomputable def hPS : PS := PowerSeries.mk fun k =>
  if k = 0 then 1 else if k = 1 then Polynomial.X else Polynomial.X ^ k - Polynomial.X ^ (k - 2)

lemma hPS_mul_one_sub_YZ : hPS * (1 - Y * Z) = 1 - Z ^ 2 := by
  ext k
  rw [mul_one_sub_YZ_coeff]
  rcases k with _ | _ | _ | k
  · simp [hPS, Z]
  · simp [hPS, Z, PowerSeries.coeff_X_pow]
  · simp [hPS, Z, sq]
  · have hne0 : k + 3 ≠ 0 := by omega
    have hne2 : k + 3 ≠ 2 := by omega
    simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, hPS, PowerSeries.coeff_mk,
      show k + 3 ≠ 1 by omega, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega,
      show k + 3 - 2 = k + 1 by omega, show k + 2 - 2 = k by omega,
      map_sub, PowerSeries.coeff_one, Z, PowerSeries.coeff_X_pow, hne2, sub_zero]
    ring

lemma hPS_mul_one_sub_g : hPS * (1 - gPS) = 1 := by
  have h1 : (1 - gPS) * (1 - Z ^ 2) = 1 - Y * Z := by
    rw [sub_mul, one_mul, gPS_mul]; ring
  have h2 : (hPS * (1 - gPS)) * (1 - Z ^ 2) = 1 * (1 - Z ^ 2) := by
    rw [mul_assoc, h1, hPS_mul_one_sub_YZ, one_mul]
  have hu : IsUnit (1 - Z ^ 2 : PS) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [Z]
  exact hu.mul_right_cancel h2

lemma hPS_eq_geom_sum (n : ℕ) :
    PowerSeries.coeff n hPS = ∑ b ∈ range (n + 1), PowerSeries.coeff n (gPS ^ b) := by
  have h0 : PowerSeries.coeff 0 gPS = 0 := by simp [gPS, wg]
  have hgen : ∀ m b : ℕ, m < b → PowerSeries.coeff m (gPS ^ b) = 0 := by
    intro m b hmb
    induction b generalizing m with
    | zero => omega
    | succ b ihb =>
      rw [pow_succ, PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = 0
      · rw [hx2, h0, mul_zero]
      · rw [ihb _ (by omega), zero_mul]
  have hsum_eq : ∀ k ≤ n, PowerSeries.coeff k hPS =
      PowerSeries.coeff k (∑ b ∈ range (n + 1), gPS ^ b) := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hA : PowerSeries.coeff k (hPS * (1 - gPS)) = PowerSeries.coeff k (1 : PS) := by
        rw [hPS_mul_one_sub_g]
      have hB : PowerSeries.coeff k ((∑ b ∈ range (n + 1), gPS ^ b) * (1 - gPS)) =
          PowerSeries.coeff k (1 : PS) := by
        have ht : (∑ b ∈ range (n + 1), gPS ^ b) * (1 - gPS) = 1 - gPS ^ (n + 1) := by
          linear_combination -(geom_sum_mul gPS (n + 1))
        rw [ht, map_sub, hgen k (n + 1) (by omega), sub_zero]
      have hdiff : PowerSeries.coeff k ((hPS - ∑ b ∈ range (n + 1), gPS ^ b) * (1 - gPS)) = 0 := by
        rw [sub_mul, map_sub, hA, hB, sub_self]
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul] at hdiff
      have hzero : ∑ x ∈ HasAntidiagonal.antidiagonal k,
          PowerSeries.coeff x.1 (hPS - ∑ b ∈ range (n + 1), gPS ^ b) *
            PowerSeries.coeff x.2 gPS = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        by_cases hx2 : x.2 = 0
        · rw [hx2, h0, mul_zero]
        · rw [map_sub, ih x.1 (by omega) (by omega), sub_self, zero_mul]
      rw [hzero, sub_zero, map_sub] at hdiff
      exact sub_eq_zero.mp hdiff
  rw [hsum_eq n le_rfl, map_sum]

lemma caseB_genfun (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff m (fPS * hPS) = 2 * Polynomial.X ^ m := by
  have hmul : (fPS * hPS) * (1 - Y * Z) = 1 + Y * Z := by
    calc (fPS * hPS) * (1 - Y * Z) = fPS * (hPS * (1 - Y * Z)) := by ring
      _ = fPS * (1 - Z ^ 2) := by rw [hPS_mul_one_sub_YZ]
      _ = 1 + Y * Z := fPS_mul
  have hrec : ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff k (fPS * hPS) = 2 * Polynomial.X ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have hck := congrArg (PowerSeries.coeff (k + 1)) hmul
      rw [mul_one_sub_YZ_coeff] at hck
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hck
      cases k with
      | zero =>
        have hc0 := congrArg (PowerSeries.coeff 0) hmul
        rw [mul_one_sub_YZ_coeff] at hc0
        simp [Y, Z] at hc0 hck
        rw [hc0] at hck
        have : PowerSeries.coeff 1 (fPS * hPS) = 2 * Polynomial.X := by
          linear_combination hck
        simpa using this
      | succ k =>
        have hne0 : k + 2 ≠ 0 := by omega
        have hne1 : k + 2 ≠ 1 := by omega
        simp only [map_add, PowerSeries.coeff_one, hne0, ↓reduceIte, Y, Z,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, hne1, mul_zero, add_zero] at hck
        rw [ih (by omega)] at hck
        have : PowerSeries.coeff (k + 2) (fPS * hPS) = 2 * Polynomial.X ^ (k + 2) := by
          rw [pow_succ']
          linear_combination hck
        exact this
  exact hrec m hm

noncomputable def a1PS : PS := PowerSeries.mk fun k =>
  (((k / 2 + 1 : ℕ) : ℤ) : PY) * (if Even k then Polynomial.X else 1)

noncomputable def a2PS : PS := PowerSeries.mk fun k =>
  (((k / 2 + 1 : ℕ) : ℤ) : PY) * (if Even k then 1 else -Polynomial.X)

noncomputable def a3PS : PS := PowerSeries.mk fun k =>
  if Even k then (((k / 2 + 1 : ℕ) : ℤ) : PY) * Polynomial.X ^ 2 else 0

lemma a1PS_mul : a1PS * (1 - Z ^ 2) ^ 2 = Y + Z := by
  have h1 : a1PS * (1 - Z ^ 2) = PowerSeries.mk fun k => if Even k then Polynomial.X else 1 := by
    ext k
    rw [mul_one_sub_Z_sq_coeff]
    rcases k with _ | _ | k
    · simp [a1PS]
    · simp [a1PS]
    · have hsub : k + 2 - 2 = k := by omega
      have hev : Even (k + 2) ↔ Even k := ⟨fun ⟨m, hm⟩ => ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ => ⟨m + 1, by omega⟩⟩
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte, hsub, a1PS, PowerSeries.coeff_mk, hev, hdiv]
      push_cast; ring
  rw [sq, ← mul_assoc, h1]
  ext k
  rw [mul_one_sub_Z_sq_coeff]
  rcases k with _ | _ | k
  · simp [Y, Z]
  · simp [Y, Z]
  · have hsub : k + 2 - 2 = k := by omega
    have hev : Even (k + 2) ↔ Even k := ⟨fun ⟨m, hm⟩ => ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ => ⟨m + 1, by omega⟩⟩
    have hne0 : k + 2 ≠ 0 := by omega
    have hne1 : k + 2 ≠ 1 := by omega
    simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte, hsub, PowerSeries.coeff_mk, hev, sub_self,
      map_add, Y, Z, PowerSeries.coeff_C, hne0, PowerSeries.coeff_X, hne1, add_zero]

lemma a2PS_mul : a2PS * (1 - Z ^ 2) ^ 2 = 1 - Y * Z := by
  have h1 : a2PS * (1 - Z ^ 2) = PowerSeries.mk fun k => if Even k then 1 else -Polynomial.X := by
    ext k
    rw [mul_one_sub_Z_sq_coeff]
    rcases k with _ | _ | k
    · simp [a2PS]
    · simp [a2PS]
    · have hsub : k + 2 - 2 = k := by omega
      have hev : Even (k + 2) ↔ Even k := ⟨fun ⟨m, hm⟩ => ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ => ⟨m + 1, by omega⟩⟩
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte, hsub, a2PS, PowerSeries.coeff_mk, hev, hdiv]
      push_cast; ring
  rw [sq, ← mul_assoc, h1]
  ext k
  rw [mul_one_sub_Z_sq_coeff]
  rcases k with _ | _ | k
  · simp [Y, Z]
  · simp [Y, Z]
  · have hsub : k + 2 - 2 = k := by omega
    have hev : Even (k + 2) ↔ Even k := ⟨fun ⟨m, hm⟩ => ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ => ⟨m + 1, by omega⟩⟩
    have hne0 : k + 2 ≠ 0 := by omega
    have hne1 : k + 2 ≠ 1 := by omega
    simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte, hsub, PowerSeries.coeff_mk, hev, sub_self,
      map_sub, PowerSeries.coeff_one, hne0, Y, Z, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      hne1, mul_zero]

lemma a3PS_mul : a3PS * (1 - Z ^ 2) ^ 2 = Y ^ 2 := by
  have h1 : a3PS * (1 - Z ^ 2) = PowerSeries.mk fun k => if Even k then Polynomial.X ^ 2 else 0 := by
    ext k
    rw [mul_one_sub_Z_sq_coeff]
    rcases k with _ | _ | k
    · simp [a3PS]
    · simp [a3PS]
    · have hsub : k + 2 - 2 = k := by omega
      have hev : Even (k + 2) ↔ Even k := ⟨fun ⟨m, hm⟩ => ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ => ⟨m + 1, by omega⟩⟩
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte, hsub, a3PS, PowerSeries.coeff_mk, hev, hdiv]
      split_ifs <;> push_cast <;> ring
  rw [sq, ← mul_assoc, h1]
  ext k
  rw [mul_one_sub_Z_sq_coeff]
  rcases k with _ | _ | k
  · simp [Y, ← map_pow]
  · simp [Y, ← map_pow]
  · have hsub : k + 2 - 2 = k := by omega
    have hev : Even (k + 2) ↔ Even k := ⟨fun ⟨m, hm⟩ => ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ => ⟨m + 1, by omega⟩⟩
    have hne0 : k + 2 ≠ 0 := by omega
    simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte, hsub, PowerSeries.coeff_mk, hev, sub_self,
      Y, ← map_pow, PowerSeries.coeff_C, hne0]

lemma caseC_genfun (k : ℕ) :
    PowerSeries.coeff k (hPS * a1PS - Z * hPS ^ 2 * fPS * a2PS + Z * hPS ^ 2 * a3PS) =
      (((k + 1 : ℕ) : ℤ) : PY) * Polynomial.X ^ (k + 1) := by
  let S : PS := hPS * a1PS - Z * hPS ^ 2 * fPS * a2PS + Z * hPS ^ 2 * a3PS
  have hS : S * (1 - Y * Z) ^ 2 * (1 - Z ^ 2) ^ 2 = Y * (1 - Z ^ 2) ^ 2 := by
    have h1 : (hPS * a1PS) * (1 - Y * Z) ^ 2 * (1 - Z ^ 2) ^ 2 =
        (1 - Z ^ 2) * (1 - Y * Z) * (Y + Z) := by
      calc (hPS * a1PS) * (1 - Y * Z) ^ 2 * (1 - Z ^ 2) ^ 2
          = (hPS * (1 - Y * Z)) * (1 - Y * Z) * (a1PS * (1 - Z ^ 2) ^ 2) := by ring
        _ = (1 - Z ^ 2) * (1 - Y * Z) * (Y + Z) := by rw [hPS_mul_one_sub_YZ, a1PS_mul]
    have h2 : (Z * hPS ^ 2 * fPS * a2PS) * (1 - Y * Z) ^ 2 * (1 - Z ^ 2) ^ 2 =
        Z * (1 - Z ^ 2) * (1 + Y * Z) * (1 - Y * Z) := by
      calc (Z * hPS ^ 2 * fPS * a2PS) * (1 - Y * Z) ^ 2 * (1 - Z ^ 2) ^ 2
          = Z * (hPS * (1 - Y * Z)) ^ 2 * fPS * (a2PS * (1 - Z ^ 2) ^ 2) := by ring
        _ = Z * (1 - Z ^ 2) ^ 2 * fPS * (1 - Y * Z) := by rw [hPS_mul_one_sub_YZ, a2PS_mul]
        _ = Z * (1 - Z ^ 2) * (fPS * (1 - Z ^ 2)) * (1 - Y * Z) := by ring
        _ = Z * (1 - Z ^ 2) * (1 + Y * Z) * (1 - Y * Z) := by rw [fPS_mul]
    have h3 : (Z * hPS ^ 2 * a3PS) * (1 - Y * Z) ^ 2 * (1 - Z ^ 2) ^ 2 =
        Z * (1 - Z ^ 2) ^ 2 * Y ^ 2 := by
      calc (Z * hPS ^ 2 * a3PS) * (1 - Y * Z) ^ 2 * (1 - Z ^ 2) ^ 2
          = Z * (hPS * (1 - Y * Z)) ^ 2 * (a3PS * (1 - Z ^ 2) ^ 2) := by ring
        _ = Z * (1 - Z ^ 2) ^ 2 * Y ^ 2 := by rw [hPS_mul_one_sub_YZ, a3PS_mul]
    change (hPS * a1PS - Z * hPS ^ 2 * fPS * a2PS + Z * hPS ^ 2 * a3PS) *
      (1 - Y * Z) ^ 2 * (1 - Z ^ 2) ^ 2 = Y * (1 - Z ^ 2) ^ 2
    rw [add_mul, sub_mul, add_mul, sub_mul, h1, h2, h3]
    ring
  have hu : IsUnit ((1 - Z ^ 2 : PS) ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [Z]
  have hS' : S * (1 - Y * Z) ^ 2 = Y := hu.mul_right_cancel hS
  have hT : S * (1 - Y * Z) = PowerSeries.mk fun j => Polynomial.X ^ (j + 1) := by
    have hU : (PowerSeries.mk fun j => (Polynomial.X : PY) ^ (j + 1)) * (1 - Y * Z) = Y := by
      ext j
      rw [mul_one_sub_YZ_coeff]
      cases j with
      | zero => simp [Y]
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_mk, Y,
          PowerSeries.coeff_C]
        rw [pow_succ']
        ring
    have hu2 : IsUnit (1 - Y * Z : PS) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [Z]
    apply hu2.mul_right_cancel
    rw [mul_assoc, ← sq, hS', hU]
  induction k with
  | zero =>
    have hc0 := congrArg (PowerSeries.coeff 0) hT
    rw [mul_one_sub_YZ_coeff] at hc0
    simpa [S] using hc0
  | succ k ih =>
    have hck := congrArg (PowerSeries.coeff (k + 1)) hT
    rw [mul_one_sub_YZ_coeff] at hck
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_mk] at hck
    change PowerSeries.coeff (k + 1) S - Polynomial.X * PowerSeries.coeff k S =
      Polynomial.X ^ (k + 2) at hck
    change PowerSeries.coeff (k + 1) S = (((k + 2 : ℕ) : ℤ) : PY) * Polynomial.X ^ (k + 2)
    rw [ih] at hck
    push_cast at hck ⊢
    rw [show Polynomial.X ^ (k + 2) = Polynomial.X * Polynomial.X ^ (k + 1) by rw [pow_succ']] at hck ⊢
    linear_combination hck

end GenFun

/- Section 4: List-inversion signs, Block structure, and path-to-blocks bijection -/

section ListSign

def listInv : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.filter fun y => decide (y < x)).length + listInv xs

def crossInv (L1 L2 : List ℕ) : ℕ :=
  (L1.map fun x => (L2.filter fun y => decide (y < x)).length).sum

def listSign (L : List ℕ) : ℤ := (-1 : ℤ) ^ listInv L

lemma listInv_append (L1 L2 : List ℕ) :
    listInv (L1 ++ L2) = listInv L1 + listInv L2 + crossInv L1 L2 := by
  induction L1 with
  | nil => simp [listInv, crossInv]
  | cons x xs ih =>
    simp only [List.cons_append, listInv, crossInv, List.map_cons, List.sum_cons,
      List.filter_append, List.length_append, ih]
    omega

lemma crossInv_nil_right (L : List ℕ) : crossInv L [] = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [crossInv]

lemma crossInv_append_right (L1 L2 L3 : List ℕ) :
    crossInv L1 (L2 ++ L3) = crossInv L1 L2 + crossInv L1 L3 := by
  induction L1 with
  | nil => simp [crossInv]
  | cons x xs ih =>
    simp only [crossInv, List.map_cons, List.sum_cons, List.filter_append, List.length_append] at ih ⊢
    omega

lemma crossInv_append_left (L1 L2 L3 : List ℕ) :
    crossInv (L1 ++ L2) L3 = crossInv L1 L3 + crossInv L2 L3 := by
  simp [crossInv, List.map_append, List.sum_append]

lemma filter_lt_add_gt {x : ℕ} {L : List ℕ} (hx : x ∉ L) :
    (L.filter fun y => decide (y < x)).length + (L.filter fun y => decide (x < y)).length =
      L.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have hne : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
    have hnot : x ∉ as := fun h => hx (List.mem_cons_of_mem a h)
    have ih' := ih hnot
    simp only [List.filter_cons, List.length_cons]
    by_cases hlt : a < x
    · have hgt : ¬ (x < a) := by omega
      simp [hlt, hgt]; omega
    · have hgt : x < a := by omega
      simp [hlt, hgt]; omega

lemma crossInv_singleton_right (L : List ℕ) (x : ℕ) :
    crossInv L [x] = (L.filter fun y => decide (x < y)).length := by
  induction L with
  | nil => simp [crossInv]
  | cons a as ih =>
    simp only [crossInv, List.map_cons, List.sum_cons, List.filter_cons, List.filter_nil] at ih ⊢
    by_cases h : x < a
    · simp only [h, decide_true, ↓reduceIte, List.length_cons, List.length_nil]
      rw [ih]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_add]
      exact ih

lemma crossInv_add_swap {L1 L2 : List ℕ} (hdisj : List.Disjoint L1 L2) :
    crossInv L1 L2 + crossInv L2 L1 = L1.length * L2.length := by
  induction L1 with
  | nil => simp [crossInv]
  | cons x xs ih =>
    have hx : x ∉ L2 := fun h => hdisj List.mem_cons_self h
    have hdisj' : List.Disjoint xs L2 := fun a ha => hdisj (List.mem_cons_of_mem x ha)
    have hsplit : crossInv L2 (x :: xs) = crossInv L2 [x] + crossInv L2 xs := by
      simpa using crossInv_append_right L2 [x] xs
    have hih := ih hdisj'
    rw [hsplit, crossInv_singleton_right]
    simp only [crossInv, List.map_cons, List.sum_cons, List.length_cons] at hih ⊢
    have hf := filter_lt_add_gt hx
    have hmul : (xs.length + 1) * L2.length = xs.length * L2.length + L2.length := by ring
    omega

lemma neg_one_pow_eq_iff (a b : ℕ) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b ↔ a % 2 = b % 2 := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2]
  simp only [pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb]

lemma neg_one_pow_add_mod (a b : ℕ) (h : a % 2 = b % 2) : (-1 : ℤ) ^ a = (-1 : ℤ) ^ b :=
  (neg_one_pow_eq_iff a b).mpr h

lemma listSign_append_comm {L1 L2 : List ℕ} (hdisj : List.Disjoint L1 L2) :
    listSign (L1 ++ L2) = (-1 : ℤ) ^ (L1.length * L2.length) * listSign (L2 ++ L1) := by
  unfold listSign
  rw [← pow_add, listInv_append, listInv_append]
  have hsw := crossInv_add_swap hdisj
  apply neg_one_pow_add_mod
  omega

lemma listSign_swap_blocks {A B C D E : List ℕ} (hnodup : (A ++ B ++ C ++ D ++ E).Nodup) :
    listSign (A ++ B ++ C ++ D ++ E) =
      (-1 : ℤ) ^ (B.length * D.length + (B.length + D.length) * C.length) *
        listSign (A ++ D ++ C ++ B ++ E) := by
  have hnd : (B ++ C ++ D).Nodup := by
    have h1 := hnodup.sublist (List.sublist_append_left (A ++ B ++ C ++ D) E)
    have h2 : A ++ B ++ C ++ D = A ++ (B ++ C ++ D) := by simp [List.append_assoc]
    rw [h2] at h1
    exact h1.sublist (List.sublist_append_right A (B ++ C ++ D))
  have hBC : List.Disjoint B C := by
    have := (List.nodup_append.mp (hnd.sublist (List.sublist_append_left (B ++ C) D))).2.2
    exact fun x hx hy => this x hx x hy rfl
  have hBD : List.Disjoint B D := by
    have h1 : B ++ C ++ D = B ++ (C ++ D) := by simp [List.append_assoc]
    rw [h1] at hnd
    have := (List.nodup_append.mp hnd).2.2
    exact fun x hx hy => this x hx x (List.mem_append_right C hy) rfl
  have hCD : List.Disjoint C D := by
    have h1 : B ++ C ++ D = B ++ (C ++ D) := by simp [List.append_assoc]
    rw [h1] at hnd
    have := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2
    exact fun x hx hy => this x hx x hy rfl
  have hcross : ∀ X Y Z : List ℕ, List.Perm Y Z → crossInv X Y = crossInv X Z := by
    intro X Y Z hp
    unfold crossInv
    congr 1
    exact List.map_congr_left fun x _ => (hp.filter _).length_eq
  have hcrossL : ∀ X Y Z : List ℕ, List.Perm X Y → crossInv X Z = crossInv Y Z := by
    intro X Y Z hp
    unfold crossInv
    exact (hp.map _).sum_eq
  have hperm : List.Perm (B ++ C ++ D) (D ++ C ++ B) := by
    have p1 : List.Perm (B ++ C ++ D) ((C ++ D) ++ B) := by
      rw [List.append_assoc]; exact List.perm_append_comm
    exact p1.trans (List.Perm.append_right B List.perm_append_comm)
  have h1 : A ++ B ++ C ++ D ++ E = A ++ ((B ++ C ++ D) ++ E) := by simp [List.append_assoc]
  have h2 : A ++ D ++ C ++ B ++ E = A ++ ((D ++ C ++ B) ++ E) := by simp [List.append_assoc]
  unfold listSign
  rw [h1, h2, listInv_append, listInv_append, listInv_append, listInv_append,
    hcross A _ _ (hperm.append_right E), hcrossL _ _ E hperm]
  rw [listInv_append, listInv_append, listInv_append, listInv_append,
    crossInv_append_left, crossInv_append_left, crossInv_append_left, crossInv_append_left]
  have hswBC := crossInv_add_swap hBC
  have hswBD := crossInv_add_swap hBD
  have hswCD := crossInv_add_swap hCD
  rw [← pow_add]
  apply neg_one_pow_add_mod
  have hexp : (B.length + D.length) * C.length = B.length * C.length + C.length * D.length := by ring
  have h1' : D.length * B.length = B.length * D.length := mul_comm _ _
  have h2' : C.length * B.length = B.length * C.length := mul_comm _ _
  have h3' : D.length * C.length = C.length * D.length := mul_comm _ _
  omega

lemma listInv_reverse {L : List ℕ} (hnodup : L.Nodup) :
    listInv L.reverse + listInv L = L.length.choose 2 := by
  induction L with
  | nil => simp [listInv]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hx, hxs⟩ := hnodup
    have hih := ih hxs
    rw [List.reverse_cons, listInv_append]
    simp only [listInv, List.filter_nil, List.length_nil, Nat.add_zero]
    have hcr : crossInv xs.reverse [x] = (xs.filter fun y => decide (x < y)).length := by
      have hp : List.Perm xs.reverse xs := List.reverse_perm xs
      have h1 : crossInv xs.reverse [x] = crossInv xs [x] := (hp.map _).sum_eq
      rw [h1, crossInv_singleton_right]
    rw [hcr]
    have hf := filter_lt_add_gt hx
    rw [Nat.choose_two_right] at hih
    rw [List.length_cons, Nat.choose_two_right]
    have hchoose : (xs.length + 1) * (xs.length + 1 - 1) / 2 =
        xs.length * (xs.length - 1) / 2 + xs.length := by
      cases xs with
      | nil => simp
      | cons a as =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        have heven : Even ((as.length + 1) * as.length) := by
          rcases Nat.even_or_odd as.length with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨(as.length + 1) * k, by rw [hk]; ring⟩
          · exact ⟨(k + 1) * (2 * k + 1), by rw [hk]; ring⟩
        obtain ⟨t, ht⟩ := heven
        have h1 : (as.length + 1 + 1) * (as.length + 1) = 2 * (t + (as.length + 1)) := by
          have : (as.length + 1) * as.length = 2 * t := by omega
          nlinarith
        omega
    omega

lemma listSign_reverse {L : List ℕ} (hnodup : L.Nodup) :
    listSign L.reverse = (-1 : ℤ) ^ (L.length.choose 2) * listSign L := by
  unfold listSign
  rw [← pow_add]
  apply neg_one_pow_add_mod
  have := listInv_reverse hnodup
  omega

lemma listInv_range (N : ℕ) : listInv (List.range N) = 0 := by
  induction N with
  | zero => simp [listInv]
  | succ N ih =>
    rw [List.range_succ, listInv_append, ih]
    simp only [listInv, List.filter_nil, List.length_nil, Nat.add_zero]
    have hcr : crossInv (List.range N) [N] = 0 := by
      unfold crossInv
      apply List.sum_eq_zero
      intro z hz
      rw [List.mem_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hlt : x < N := List.mem_range.mp hx
      simp [show ¬ (N < x) by omega]
    omega

lemma listSign_ofFn_swap {N : ℕ} (f : Perm (Fin N)) (i j : Fin N) (hij : i ≠ j) :
    listSign (List.ofFn fun k : Fin N => ((f * Equiv.swap i j) k).val) =
      -listSign (List.ofFn fun k : Fin N => (f k).val) := by
  wlog hlt : i < j generalizing i j
  · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hij.symm
    rw [Equiv.swap_comm]
    exact this j i hij.symm hgt
  let L := List.ofFn fun k : Fin N => (f k).val
  let L' := List.ofFn fun k : Fin N => ((f * Equiv.swap i j) k).val
  have hlen : L.length = N := List.length_ofFn
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [L, List.getElem_ofFn] at hab
    have : f ⟨a, by omega⟩ = f ⟨b, by omega⟩ := Fin.ext hab
    have hfeq := f.injective this
    exact Fin.ext (by simpa using congrArg Fin.val hfeq)
  let A := L.take i.val
  let C := (L.drop (i.val + 1)).take (j.val - i.val - 1)
  let E := L.drop (j.val + 1)
  have hi : i.val < N := i.isLt
  have hj : j.val < N := j.isLt
  have hij' : i.val < j.val := hlt
  have hA : A.length = i.val := by simp [A, hlen]
  have hC : C.length = j.val - i.val - 1 := by simp [C, hlen]; omega
  have hL : L = A ++ [(f i).val] ++ C ++ [(f j).val] ++ E := by
    apply List.ext_getElem?
    intro k
    simp only [List.append_assoc, List.getElem?_append, List.length_singleton, hA, hC]
    by_cases h1 : k < i.val
    · rw [if_pos h1]; simp [A, h1]
    by_cases h2 : k = i.val
    · subst h2
      rw [if_neg (by omega), Nat.sub_self, if_pos (by omega)]
      simp [L, hi]
    by_cases h3 : k < j.val
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [C, List.getElem?_take, if_pos (by omega : k - i.val - 1 < j.val - i.val - 1),
        List.getElem?_drop]
      congr 1; omega
    by_cases h4 : k = j.val
    · subst h4
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show j.val - i.val - 1 - (j.val - i.val - 1) = 0 by omega]
      simp [L, hj]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp only [E, List.getElem?_drop]
      congr 1; omega
  have hL' : L' = A ++ [(f j).val] ++ C ++ [(f i).val] ++ E := by
    apply List.ext_getElem?
    intro k
    simp only [List.append_assoc, List.getElem?_append, List.length_singleton, hA, hC]
    by_cases h1 : k < i.val
    · rw [if_pos h1]
      have hkN : k < N := by omega
      simp only [L', A, L, List.getElem?_take, if_pos h1, List.getElem?_ofFn, hkN, ↓reduceDIte,
        Perm.mul_apply]
      have hne1 : (⟨k, hkN⟩ : Fin N) ≠ i := fun h => by
        have hv : k = i.val := congrArg Fin.val h; omega
      have hne2 : (⟨k, hkN⟩ : Fin N) ≠ j := fun h => by
        have hv : k = j.val := congrArg Fin.val h; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    by_cases h2 : k = i.val
    · subst h2
      rw [if_neg (by omega), Nat.sub_self, if_pos (by omega)]
      simp only [L', List.getElem?_ofFn, hi, ↓reduceDIte, Perm.mul_apply, List.getElem?_cons_zero,
        show (⟨i.val, hi⟩ : Fin N) = i from Fin.ext rfl, Equiv.swap_apply_left]
    by_cases h3 : k < j.val
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hkN : k < N := by omega
      simp only [L', C, L, List.getElem?_take, if_pos (by omega : k - i.val - 1 < j.val - i.val - 1),
        List.getElem?_drop, List.getElem?_ofFn, hkN,
        show i.val + 1 + (k - i.val - 1) < N by omega, ↓reduceDIte, Perm.mul_apply]
      have hne1 : (⟨k, hkN⟩ : Fin N) ≠ i := fun h => by
        have hv : k = i.val := congrArg Fin.val h; omega
      have hne2 : (⟨k, hkN⟩ : Fin N) ≠ j := fun h => by
        have hv : k = j.val := congrArg Fin.val h; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      congr 3; ext; simp; omega
    by_cases h4 : k = j.val
    · subst h4
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show j.val - i.val - 1 - (j.val - i.val - 1) = 0 by omega]
      simp only [L', List.getElem?_ofFn, hj, ↓reduceDIte, Perm.mul_apply, List.getElem?_cons_zero,
        show (⟨j.val, hj⟩ : Fin N) = j from Fin.ext rfl, Equiv.swap_apply_right]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      by_cases hkN : k < N
      · simp only [L', E, L, List.getElem?_drop, List.getElem?_ofFn, hkN,
          show j.val + 1 + (k - i.val - 1 - (j.val - i.val - 1) - 1) < N by omega, ↓reduceDIte,
          Perm.mul_apply]
        have hne1 : (⟨k, hkN⟩ : Fin N) ≠ i := fun h => by
          have hv : k = i.val := congrArg Fin.val h; omega
        have hne2 : (⟨k, hkN⟩ : Fin N) ≠ j := fun h => by
          have hv : k = j.val := congrArg Fin.val h; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        congr 3; ext; simp; omega
      · simp only [L', E, L, List.getElem?_drop, List.getElem?_ofFn, hkN,
          show ¬ (j.val + 1 + (k - i.val - 1 - (j.val - i.val - 1) - 1) < N) by omega,
          ↓reduceDIte]
  have hsw := listSign_swap_blocks (hL ▸ hnodup)
  rw [← hL, ← hL'] at hsw
  have hpow : (-1 : ℤ) ^ ([(f i).val].length * [(f j).val].length +
      ([(f i).val].length + [(f j).val].length) * C.length) = -1 := by
    simp only [List.length_singleton]
    rw [show 1 * 1 + (1 + 1) * C.length = 1 + 2 * C.length by ring, pow_add, pow_mul]
    norm_num
  rw [hpow] at hsw
  linarith

lemma perm_sign_eq_listSign {N : ℕ} (a : Perm (Fin N)) :
    (a.sign : ℤ) = listSign (List.ofFn fun i : Fin N => (a i).val) := by
  induction a using Equiv.Perm.swap_induction_on' with
  | one =>
    have hof : (List.ofFn fun i : Fin N => ((1 : Perm (Fin N)) i).val) = List.range N := by
      apply List.ext_getElem <;> simp
    rw [hof, map_one, Units.val_one, listSign, listInv_range, pow_zero]
  | mul_swap f x y hxy ih =>
    rw [map_mul, Equiv.Perm.sign_swap hxy, Units.val_mul, Units.val_neg, Units.val_one,
      mul_neg_one, listSign_ofFn_swap f x y hxy, ih]

end ListSign

/- Section 4b: Block structure, ChainRel, and path-to-blocks bijection -/

section Blocks

def evenPos : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evenPos xs

def oddPos : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | _ :: y :: xs => y :: oddPos xs

def interleave : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => x :: y :: interleave xs ys
  | _, _ => []

lemma evenPos_interleave {xs ys : List ℕ} (h : xs.length = ys.length) :
    evenPos (interleave xs ys) = xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [interleave, evenPos] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [interleave, evenPos]
      exact congrArg (x :: ·) (ih (by simpa using h))

lemma oddPos_interleave {xs ys : List ℕ} (h : xs.length = ys.length) :
    oddPos (interleave xs ys) = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [interleave, oddPos] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [interleave, oddPos]
      exact congrArg (y :: ·) (ih (by simpa using h))

lemma interleave_evenPos_oddPos (L : List ℕ) (he : L.length % 2 = 0) :
    interleave (evenPos L) (oddPos L) = L := by
  match L with
  | [] => rfl
  | [_] => simp at he
  | x :: y :: xs =>
    simp only [evenPos, oddPos, interleave]
    have hxs : xs.length % 2 = 0 := by simp at he; omega
    exact congrArg (fun t => x :: y :: t) (interleave_evenPos_oddPos xs hxs)

lemma evenPos_oddPos_cons (x : ℕ) (xs : List ℕ) :
    evenPos (x :: xs) = x :: oddPos xs ∧ oddPos (x :: xs) = evenPos xs := by
  induction xs generalizing x with
  | nil => simp [evenPos, oddPos]
  | cons y ys ih =>
    obtain ⟨h1, h2⟩ := ih y
    exact ⟨by simp [evenPos, h2], by simp [oddPos, h1]⟩

lemma evenPos_cons (x : ℕ) (xs : List ℕ) : evenPos (x :: xs) = x :: oddPos xs :=
  (evenPos_oddPos_cons x xs).1

lemma oddPos_cons (x : ℕ) (xs : List ℕ) : oddPos (x :: xs) = evenPos xs :=
  (evenPos_oddPos_cons x xs).2

lemma evenPos_append (L1 L2 : List ℕ) :
    evenPos (L1 ++ L2) = evenPos L1 ++ (if L1.length % 2 = 0 then evenPos L2 else oddPos L2) := by
  match L1 with
  | [] => simp [evenPos]
  | [x] => simp [evenPos, evenPos_cons]
  | x :: y :: xs =>
    have ih := evenPos_append xs L2
    have hmod : (x :: y :: xs).length % 2 = xs.length % 2 := by simp; omega
    simp only [List.cons_append, evenPos, hmod]
    exact congrArg (x :: ·) ih

lemma oddPos_append (L1 L2 : List ℕ) :
    oddPos (L1 ++ L2) = oddPos L1 ++ (if L1.length % 2 = 0 then oddPos L2 else evenPos L2) := by
  match L1 with
  | [] => simp [oddPos]
  | [x] => simp [oddPos, oddPos_cons]
  | x :: y :: xs =>
    have ih := oddPos_append xs L2
    have hmod : (x :: y :: xs).length % 2 = xs.length % 2 := by simp; omega
    simp only [List.cons_append, oddPos, hmod]
    exact congrArg (y :: ·) ih

lemma evenPos_length (L : List ℕ) : (evenPos L).length = (L.length + 1) / 2 := by
  match L with
  | [] => simp [evenPos]
  | [x] => simp [evenPos]
  | x :: y :: xs =>
    have ih := evenPos_length xs
    simp only [evenPos, List.length_cons, ih]; omega

lemma oddPos_length (L : List ℕ) : (oddPos L).length = L.length / 2 := by
  match L with
  | [] => simp [oddPos]
  | [x] => simp [oddPos]
  | x :: y :: xs =>
    have ih := oddPos_length xs
    simp only [oddPos, List.length_cons, ih]; omega

lemma evenPos_sum_add_oddPos_sum (L : List ℕ) : (evenPos L).sum + (oddPos L).sum = L.sum := by
  match L with
  | [] => simp [evenPos, oddPos]
  | [x] => simp [evenPos, oddPos]
  | x :: y :: xs =>
    have ih := evenPos_sum_add_oddPos_sum xs
    simp only [evenPos, oddPos, List.sum_cons]; omega

lemma evenPos_reverse_even {L : List ℕ} (h : L.length % 2 = 0) :
    evenPos L.reverse = (oddPos L).reverse := by
  match L with
  | [] => simp [evenPos, oddPos]
  | [_] => simp at h
  | x :: y :: xs =>
    have hxs : xs.length % 2 = 0 := by simp at h; omega
    have ih := evenPos_reverse_even hxs
    have hrev : (x :: y :: xs).reverse = xs.reverse ++ [y, x] := by simp [List.append_assoc]
    rw [hrev, evenPos_append]
    simp only [List.length_reverse, hxs, ↓reduceIte, ih, evenPos, oddPos, List.reverse_cons]

lemma oddPos_reverse_even {L : List ℕ} (h : L.length % 2 = 0) :
    oddPos L.reverse = (evenPos L).reverse := by
  match L with
  | [] => simp [evenPos, oddPos]
  | [_] => simp at h
  | x :: y :: xs =>
    have hxs : xs.length % 2 = 0 := by simp at h; omega
    have ih := oddPos_reverse_even hxs
    have hrev : (x :: y :: xs).reverse = xs.reverse ++ [y, x] := by simp [List.append_assoc]
    rw [hrev, oddPos_append]
    simp only [List.length_reverse, hxs, ↓reduceIte, ih, oddPos, evenPos, List.reverse_cons]

lemma evenPos_reverse_odd {L : List ℕ} (h : L.length % 2 = 1) :
    evenPos L.reverse = (evenPos L).reverse := by
  match L with
  | [] => simp at h
  | [x] => simp [evenPos]
  | x :: y :: xs =>
    have hxs : xs.length % 2 = 1 := by simp at h; omega
    have ih := evenPos_reverse_odd hxs
    have hrev : (x :: y :: xs).reverse = xs.reverse ++ [y, x] := by simp [List.append_assoc]
    rw [hrev, evenPos_append]
    have hne : xs.reverse.length % 2 ≠ 0 := by simp; omega
    simp only [hne, ↓reduceIte, ih, oddPos, evenPos, List.reverse_cons]

lemma oddPos_reverse_odd {L : List ℕ} (h : L.length % 2 = 1) :
    oddPos L.reverse = (oddPos L).reverse := by
  match L with
  | [] => simp at h
  | [x] => simp [oddPos]
  | x :: y :: xs =>
    have hxs : xs.length % 2 = 1 := by simp at h; omega
    have ih := oddPos_reverse_odd hxs
    have hrev : (x :: y :: xs).reverse = xs.reverse ++ [y, x] := by simp [List.append_assoc]
    rw [hrev, oddPos_append]
    have hne : xs.reverse.length % 2 ≠ 0 := by simp; omega
    simp only [hne, ↓reduceIte, ih, evenPos, oddPos, List.reverse_cons]

structure Block where
  startU : Bool
  vs : List ℕ
deriving DecidableEq

def Block.endU (b : Block) : Bool :=
  if b.vs.length % 2 = 1 then b.startU else !b.startU

def Block.uLabels (b : Block) : List ℕ :=
  if b.startU then evenPos b.vs else oddPos b.vs

def Block.vLabels (b : Block) : List ℕ :=
  if b.startU then oddPos b.vs else evenPos b.vs

def Block.edgesAux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | _, [_] => []
  | prev, v :: rest => (v - prev) :: Block.edgesAux (v - prev) rest

def Block.edges (b : Block) : List ℕ :=
  Block.edgesAux 0 b.vs

def Block.hSum (b : Block) : ℕ :=
  if b.startU then (oddPos b.edges).sum else (evenPos b.edges).sum

def Block.rev (b : Block) : Block :=
  ⟨b.endU, b.vs.reverse⟩

def WeakChainRel : ℕ → List ℕ → List ℕ → ℕ → Prop
  | prev, [v], [], next => prev + next = v
  | prev, v :: v2 :: vs, e :: es, next => prev + e = v ∧ WeakChainRel e (v2 :: vs) es next
  | _, _, _, _ => False

def ChainRel : ℕ → List ℕ → List ℕ → ℕ → Prop
  | prev, [v], [], next => prev + next = v
  | prev, v :: v2 :: vs, e :: es, next => 0 < e ∧ prev + e = v ∧ ChainRel e (v2 :: vs) es next
  | _, _, _, _ => False

def Block.valid (b : Block) : Prop :=
  ChainRel 0 b.vs b.edges 0

lemma ChainRel_edges_eq {prev next : ℕ} {vs es : List ℕ} (h : ChainRel prev vs es next) :
    es = Block.edgesAux prev vs := by
  induction vs generalizing prev es with
  | nil => simp [ChainRel] at h
  | cons v rest ih =>
    cases rest with
    | nil =>
      cases es with
      | nil => rfl
      | cons _ _ => simp [ChainRel] at h
    | cons v2 rest2 =>
      cases es with
      | nil => simp [ChainRel] at h
      | cons e es =>
        obtain ⟨_, hpe, hrest⟩ := h
        have he : e = v - prev := by omega
        subst he
        simp only [Block.edgesAux]
        exact congrArg ((v - prev) :: ·) (ih hrest)

lemma WeakChainRel_edges_eq {prev next : ℕ} {vs es : List ℕ} (h : WeakChainRel prev vs es next) :
    es = Block.edgesAux prev vs := by
  induction vs generalizing prev es with
  | nil => simp [WeakChainRel] at h
  | cons v rest ih =>
    cases rest with
    | nil =>
      cases es with
      | nil => rfl
      | cons _ _ => simp [WeakChainRel] at h
    | cons v2 rest2 =>
      cases es with
      | nil => simp [WeakChainRel] at h
      | cons e es =>
        obtain ⟨hpe, hrest⟩ := h
        have he : e = v - prev := by omega
        subst he
        simp only [Block.edgesAux]
        exact congrArg ((v - prev) :: ·) (ih hrest)

lemma ChainRel_to_Weak {prev next : ℕ} {vs es : List ℕ} (h : ChainRel prev vs es next) :
    WeakChainRel prev vs es next := by
  induction vs generalizing prev es with
  | nil => simp [ChainRel] at h
  | cons v rest ih =>
    cases rest with
    | nil =>
      cases es with
      | nil => exact h
      | cons _ _ => simp [ChainRel] at h
    | cons v2 rest2 =>
      cases es with
      | nil => simp [ChainRel] at h
      | cons e es => exact ⟨h.2.1, ih h.2.2⟩

lemma ChainRel_length {prev next : ℕ} {vs es : List ℕ} (h : ChainRel prev vs es next) :
    vs.length = es.length + 1 := by
  induction vs generalizing prev es with
  | nil => simp [ChainRel] at h
  | cons v rest ih =>
    cases rest with
    | nil =>
      cases es with
      | nil => simp
      | cons _ _ => simp [ChainRel] at h
    | cons v2 rest2 =>
      cases es with
      | nil => simp [ChainRel] at h
      | cons e es =>
        have := ih h.2.2
        simp [this]

lemma ChainRel_append_singleton {prev e v next : ℕ} {vs es : List ℕ}
    (h1 : ChainRel prev vs es e) (he : 0 < e) (hv : e + next = v) :
    ChainRel prev (vs ++ [v]) (es ++ [e]) next := by
  induction vs generalizing prev es with
  | nil => simp [ChainRel] at h1
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases es with
      | nil =>
        simp only [List.singleton_append, List.nil_append, ChainRel] at h1 ⊢
        exact ⟨he, h1, hv⟩
      | cons _ _ => simp [ChainRel] at h1
    | cons a2 rest2 =>
      cases es with
      | nil => simp [ChainRel] at h1
      | cons e1 es1 =>
        simp only [List.cons_append, ChainRel] at h1 ⊢
        exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

lemma ChainRel_reverse {prev next : ℕ} {vs es : List ℕ} (h : ChainRel prev vs es next) :
    ChainRel next vs.reverse es.reverse prev := by
  induction vs generalizing prev es with
  | nil => simp [ChainRel] at h
  | cons v rest ih =>
    cases rest with
    | nil =>
      cases es with
      | nil =>
        simp only [List.reverse_singleton, List.reverse_nil, ChainRel] at h ⊢
        omega
      | cons _ _ => simp [ChainRel] at h
    | cons v2 rest2 =>
      cases es with
      | nil => simp [ChainRel] at h
      | cons e es =>
        obtain ⟨he, hpe, hrest⟩ := h
        rw [List.reverse_cons (a := v), List.reverse_cons (a := e)]
        exact ChainRel_append_singleton (ih hrest) he ((Nat.add_comm e prev).trans hpe)

lemma Block.rev_valid {b : Block} (hv : b.valid) : b.rev.valid := by
  unfold Block.valid Block.rev at *
  have hrev := ChainRel_reverse hv
  have hed : b.edges.reverse = Block.edgesAux 0 b.vs.reverse := ChainRel_edges_eq hrev
  unfold Block.edges
  rw [← hed]
  exact hrev

lemma Block.rev_edges {b : Block} (hv : b.valid) : b.rev.edges = b.edges.reverse :=
  (ChainRel_edges_eq (ChainRel_reverse hv)).symm

lemma Block.rev_rev (b : Block) : b.rev.rev = b := by
  cases b with
  | mk s vs =>
    simp only [Block.rev, Block.endU, List.length_reverse, List.reverse_reverse]
    by_cases h : vs.length % 2 = 1 <;> simp [h]

lemma ChainRel_even_edges_sum_aux : ∀ (vs : List ℕ) (prev : ℕ) (es : List ℕ),
    ChainRel prev vs es 0 → vs.length % 2 = 0 →
    prev + es.sum = (evenPos vs).sum
  | [], _, _, h, _ => by simp [ChainRel] at h
  | [_], _, _, _, hlen => by simp at hlen
  | [v1, v2], prev, es, h, _ => by
    cases es with
    | nil => simp [ChainRel] at h
    | cons e es =>
      cases es with
      | nil =>
        simp only [ChainRel, evenPos, List.sum_cons, List.sum_nil, add_zero] at h ⊢
        omega
      | cons _ _ => simp [ChainRel] at h
  | v1 :: v2 :: v3 :: rest, prev, es, h, hlen => by
    cases es with
    | nil => simp [ChainRel] at h
    | cons e1 es1 =>
      cases es1 with
      | nil => simp [ChainRel] at h
      | cons e2 es2 =>
        obtain ⟨_, h1, _, h2, hrest⟩ := h
        have hlen' : (v3 :: rest).length % 2 = 0 := by simp at hlen ⊢; omega
        have ih := ChainRel_even_edges_sum_aux (v3 :: rest) e2 es2 hrest hlen'
        simp only [evenPos, List.sum_cons] at ih ⊢
        omega

lemma ChainRel_even_edges_sum {vs es : List ℕ} (h : ChainRel 0 vs es 0)
    (heven : vs.length % 2 = 0) :
    es.sum = (evenPos vs).sum := by
  simpa using ChainRel_even_edges_sum_aux vs 0 es h heven

lemma Block.hSum_add_rev {b : Block} (hv : b.valid) (heven : b.vs.length % 2 = 0) :
    b.hSum + b.rev.hSum = b.uLabels.sum := by
  have helen : b.edges.length % 2 = 1 := by
    have := ChainRel_length hv
    omega
  have hesum : b.edges.sum = (evenPos b.vs).sum := ChainRel_even_edges_sum hv heven
  have hrev_es : b.rev.edges = b.edges.reverse := Block.rev_edges hv
  have hrev_end : b.rev.startU = !b.startU := by
    simp [Block.rev, Block.endU, show b.vs.length % 2 ≠ 1 by omega]
  have hev_rev : (evenPos b.edges.reverse).sum = (evenPos b.edges).sum := by
    rw [evenPos_reverse_odd helen, List.sum_reverse]
  have hodd_rev : (oddPos b.edges.reverse).sum = (oddPos b.edges).sum := by
    rw [oddPos_reverse_odd helen, List.sum_reverse]
  have hsum_split := evenPos_sum_add_oddPos_sum b.edges
  have hsum_odd : (oddPos b.vs).sum = b.edges.sum := by
    have hrev_v := Block.rev_valid hv
    have hrev_len : b.rev.vs.length % 2 = 0 := by simpa [Block.rev] using heven
    have h1 := ChainRel_even_edges_sum hrev_v hrev_len
    rw [hrev_es, List.sum_reverse] at h1
    simp only [Block.rev, evenPos_reverse_even heven, List.sum_reverse] at h1
    exact h1.symm
  have hrev_hsum : b.rev.hSum =
      if !b.startU then (oddPos b.edges.reverse).sum else (evenPos b.edges.reverse).sum := by
    unfold Block.hSum
    rw [hrev_end, hrev_es]
  rw [hrev_hsum]
  unfold Block.hSum Block.uLabels
  cases hs : b.startU <;> simp [hev_rev, hodd_rev] <;> omega

lemma bool_parity_step (u : Bool) (n : ℕ) :
    (if (n + 1) % 2 = 1 then u else !u) = (if n % 2 = 1 then !u else u) := by
  cases u <;> rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

def cutAtZeros : Bool → List ℕ → List ℕ → List Block
  | u, [v], [] => [⟨u, [v]⟩]
  | u, v :: v2 :: vs, e :: es =>
    if e = 0 then ⟨u, [v]⟩ :: cutAtZeros (!u) (v2 :: vs) es
    else match cutAtZeros (!u) (v2 :: vs) es with
      | [] => [⟨u, [v]⟩]
      | b :: bs => ⟨u, v :: b.vs⟩ :: bs
  | _, _, _ => []

def joinVerts (bs : List Block) : List ℕ :=
  bs.flatMap Block.vs

def joinEdges : List Block → List ℕ
  | [] => []
  | [b] => b.edges
  | b :: b2 :: bs => b.edges ++ [0] ++ joinEdges (b2 :: bs)

def Alternating : List Block → Prop
  | [] => True
  | [_] => True
  | b1 :: b2 :: bs => b1.endU = !b2.startU ∧ Alternating (b2 :: bs)

lemma cutAtZeros_nonempty {prev next : ℕ} {vs es : List ℕ} (u : Bool)
    (h : WeakChainRel prev vs es next) : cutAtZeros u vs es ≠ [] := by
  induction vs generalizing prev u es with
  | nil => simp [WeakChainRel] at h
  | cons v rest ih =>
    cases rest with
    | nil =>
      cases es with
      | nil => simp [cutAtZeros]
      | cons _ _ => simp [WeakChainRel] at h
    | cons v2 rest2 =>
      cases es with
      | nil => simp [WeakChainRel] at h
      | cons e es =>
        simp only [cutAtZeros]
        split_ifs
        · simp
        · cases hrec : cutAtZeros (!u) (v2 :: rest2) es <;> simp

lemma cutAtZeros_props {prev next : ℕ} {vs es : List ℕ} (u : Bool)
    (h : WeakChainRel prev vs es next) :
    let bs := cutAtZeros u vs es
    bs ≠ [] ∧
    (∀ hne : bs ≠ [], (bs.head hne).startU = u) ∧
    (∀ hne : bs ≠ [], (bs.getLast hne).endU =
      if vs.length % 2 = 1 then u else !u) ∧
    Alternating bs ∧
    joinVerts bs = vs ∧
    (prev = 0 → next = 0 →
      (∀ b ∈ bs, b.valid) ∧ joinEdges bs = es) := by
  induction vs generalizing prev u es with
  | nil => simp [WeakChainRel] at h
  | cons v rest ih =>
    cases rest with
    | nil =>
      cases es with
      | nil =>
        refine ⟨by simp [cutAtZeros], fun _ => by simp [cutAtZeros],
          fun _ => by simp [cutAtZeros, Block.endU],
          by simp [cutAtZeros, Alternating], by simp [cutAtZeros, joinVerts], ?_⟩
        intro hp hn
        simp only [WeakChainRel] at h
        refine ⟨?_, by simp [cutAtZeros, joinEdges, Block.edges, Block.edgesAux]⟩
        intro b hb
        simp only [cutAtZeros, List.mem_singleton] at hb
        subst hb
        simpa [Block.valid, Block.edges, Block.edgesAux, ChainRel, hp, hn] using h
      | cons _ _ => simp [WeakChainRel] at h
    | cons v2 rest2 =>
      cases es with
      | nil => simp [WeakChainRel] at h
      | cons e es =>
        obtain ⟨hpe, hrest⟩ := h
        obtain ⟨hne', hhd', hlast', halt', hjv', hval'⟩ := ih (!u) hrest
        by_cases he0 : e = 0
        · subst he0
          have hcut : cutAtZeros u (v :: v2 :: rest2) (0 :: es) =
              ⟨u, [v]⟩ :: cutAtZeros (!u) (v2 :: rest2) es := by
            simp [cutAtZeros]
          refine ⟨by rw [hcut]; simp, ?_, ?_, ?_, ?_, ?_⟩
          · intro hne
            simp only [hcut, List.head_cons]
          · intro hne
            simp only [hcut, List.getLast_cons hne', hlast' hne', List.length_cons]
            rw [bool_parity_step, Bool.not_not]
            have hmod : (rest2.length + 1 + 1) % 2 = rest2.length % 2 := by omega
            simp only [hmod]
          · rw [hcut]
            cases hrec : cutAtZeros (!u) (v2 :: rest2) es with
            | nil => exact (hne' hrec).elim
            | cons b bs =>
              have hhd_b : b.startU = !u := by
                have := hhd' hne'; simp [hrec] at this; exact this
              rw [hrec] at halt'
              exact ⟨by simp [Block.endU, hhd_b], halt'⟩
          · rw [hcut]
            simpa [joinVerts] using congrArg (v :: ·) hjv'
          · intro hp hn
            obtain ⟨hv_rest, hje_rest⟩ := hval' rfl hn
            rw [hcut]
            refine ⟨?_, ?_⟩
            · intro b hb
              rw [List.mem_cons] at hb
              rcases hb with rfl | hb
              · simpa [Block.valid, Block.edges, Block.edgesAux, ChainRel, hp] using hpe
              · exact hv_rest b hb
            · cases hrec : cutAtZeros (!u) (v2 :: rest2) es with
              | nil => exact (hne' hrec).elim
              | cons b bs =>
                rw [hrec] at hje_rest
                simp [joinEdges, Block.edges, Block.edgesAux, hje_rest]
        · have hepos : 0 < e := Nat.pos_of_ne_zero he0
          cases hrec : cutAtZeros (!u) (v2 :: rest2) es with
          | nil => exact (hne' hrec).elim
          | cons b bs =>
            have hhd_b : b.startU = !u := by
              have := hhd' hne'; simp [hrec] at this; exact this
            have hlast_b : ((b :: bs).getLast (List.cons_ne_nil b bs)).endU =
                if (v2 :: rest2).length % 2 = 1 then !u else u := by
              have := hlast' hne'; simpa [hrec] using this
            rw [hrec] at halt' hjv' hval'
            have hcut : cutAtZeros u (v :: v2 :: rest2) (e :: es) = ⟨u, v :: b.vs⟩ :: bs := by
              simp [cutAtZeros, he0, hrec]
            refine ⟨by rw [hcut]; simp, fun _ => by simp [hcut], ?_, ?_, ?_, ?_⟩
            · intro hne
              simp only [hcut]
              cases bs with
              | nil =>
                have hblen : b.vs.length = (v2 :: rest2).length := by
                  simpa [joinVerts] using congrArg List.length hjv'
                simp [Block.endU, hblen]
              | cons b2 bs2 =>
                simp only [List.getLast_cons (List.cons_ne_nil b2 bs2)] at hlast_b ⊢
                rw [hlast_b, List.length_cons (a := v), bool_parity_step]
            · rw [hcut]
              cases bs with
              | nil => simp [Alternating]
              | cons b2 bs2 =>
                obtain ⟨h1, h2⟩ := halt'
                refine ⟨?_, h2⟩
                simp only [Block.endU, List.length_cons] at h1 ⊢
                rw [hhd_b] at h1
                rw [bool_parity_step]
                simpa [Bool.not_not] using h1
            · rw [hcut]
              simpa [joinVerts] using hjv'
            · intro hp hn
              -- Show b is valid from prev = e > 0, so prepending v makes ⟨u, v :: b.vs⟩ valid!
              have hch : ∀ prev' (vs' es' : List ℕ) (u' : Bool) (h' : WeakChainRel prev' vs' es' 0),
                  match cutAtZeros u' vs' es' with
                  | [] => True
                  | b0 :: bs0 =>
                    (∃ es0, ChainRel prev' b0.vs es0 0 ∧
                      (∀ b1 ∈ bs0, b1.valid) ∧
                      (if bs0 = [] then es0 else es0 ++ [0] ++ joinEdges bs0) = es') := by
                intro prev' vs'
                induction vs' generalizing prev' with
                | nil => intro _ _ h'; simp [WeakChainRel] at h'
                | cons w restw ihw =>
                  cases restw with
                  | nil =>
                    intro es' u' h'
                    cases es' with
                    | nil =>
                      simp only [cutAtZeros, ↓reduceIte]
                      exact ⟨[], h', by simp, rfl⟩
                    | cons _ _ => simp [WeakChainRel] at h'
                  | cons w2 restw2 =>
                    intro es' u' h'
                    cases es' with
                    | nil => simp [WeakChainRel] at h'
                    | cons ew esw =>
                      obtain ⟨hw1, hw2⟩ := h'
                      by_cases hew0 : ew = 0
                      · subst hew0
                        have hsub := ihw 0 esw (!u') hw2
                        have hne_sub := cutAtZeros_nonempty (!u') hw2
                        cases hrec_sub : cutAtZeros (!u') (w2 :: restw2) esw with
                        | nil => exact (hne_sub hrec_sub).elim
                        | cons c cs =>
                          rw [hrec_sub] at hsub
                          obtain ⟨ec, hchc, hvcs, hje_sub⟩ := hsub
                          have hc_val : c.valid := by
                            have heq := ChainRel_edges_eq hchc
                            simpa [Block.valid, Block.edges, heq] using hchc
                          have hje_c : joinEdges (c :: cs) = esw := by
                            have heq := ChainRel_edges_eq hchc
                            cases cs with
                            | nil => simpa [joinEdges, Block.edges, heq] using hje_sub
                            | cons c2 cs2 => simpa [joinEdges, Block.edges, heq] using hje_sub
                          simp only [cutAtZeros, ↓reduceIte, hrec_sub]
                          refine ⟨[], by simpa [ChainRel] using hw1, ?_, ?_⟩
                          · intro b1 hb1
                            rw [List.mem_cons] at hb1
                            rcases hb1 with rfl | hb1
                            · exact hc_val
                            · exact hvcs b1 hb1
                          · simp [hje_c]
                      · have hsub := ihw ew esw (!u') hw2
                        have hne_sub := cutAtZeros_nonempty (!u') hw2
                        cases hrec_sub : cutAtZeros (!u') (w2 :: restw2) esw with
                        | nil => exact (hne_sub hrec_sub).elim
                        | cons c cs =>
                          rw [hrec_sub] at hsub
                          obtain ⟨ec, hchc, hvcs, hje_sub⟩ := hsub
                          simp only [cutAtZeros, hew0, ↓reduceIte, hrec_sub]
                          have hch_new : ChainRel prev' (w :: c.vs) (ew :: ec) 0 := by
                            cases hcvs : c.vs with
                            | nil => rw [hcvs] at hchc; simp [ChainRel] at hchc
                            | cons cv cvs =>
                              rw [hcvs] at hchc
                              exact ⟨Nat.pos_of_ne_zero hew0, hw1, hchc⟩
                          refine ⟨ew :: ec, hch_new, hvcs, ?_⟩
                          cases cs with
                          | nil => simpa using hje_sub
                          | cons c2 cs2 => simpa using hje_sub
              have hres := hch e (v2 :: rest2) es (!u) (hn ▸ hrest)
              rw [hrec] at hres
              obtain ⟨es0, hch0, hvbs, hje0⟩ := hres
              have hch_full : ChainRel 0 (v :: b.vs) (e :: es0) 0 := by
                cases hbvs : b.vs with
                | nil => rw [hbvs] at hch0; simp [ChainRel] at hch0
                | cons bv bvs =>
                  rw [hbvs] at hch0
                  exact ⟨hepos, hp ▸ hpe, hch0⟩
              have hed_full : e :: es0 = Block.edgesAux 0 (v :: b.vs) := ChainRel_edges_eq hch_full
              rw [hcut]
              refine ⟨?_, ?_⟩
              · intro b1 hb1
                rw [List.mem_cons] at hb1
                rcases hb1 with rfl | hb1
                · simpa [Block.valid, Block.edges, hed_full] using hch_full
                · exact hvbs b1 hb1
              · cases bs with
                | nil =>
                  simp only [joinEdges, Block.edges, ← hed_full]
                  simpa using hje0
                | cons b2 bs2 =>
                  simp only [joinEdges, Block.edges, ← hed_full]
                  simpa using hje0

lemma join_valid_WeakChainRel {bs : List Block} (hne : bs ≠ []) (hv : ∀ b ∈ bs, b.valid) :
    WeakChainRel 0 (joinVerts bs) (joinEdges bs) 0 := by
  have happend : ∀ prev (vs1 es1 vs2 es2 : List ℕ) next,
      WeakChainRel prev vs1 es1 0 → WeakChainRel 0 vs2 es2 next →
      WeakChainRel prev (vs1 ++ vs2) (es1 ++ [0] ++ es2) next := by
    intro prev vs1
    induction vs1 generalizing prev with
    | nil => intro es1 vs2 es2 next h1 _; simp [WeakChainRel] at h1
    | cons a rest ih =>
      cases rest with
      | nil =>
        intro es1 vs2 es2 next h1 h2
        cases es1 with
        | nil =>
          cases vs2 with
          | nil => simp [WeakChainRel] at h2
          | cons b rest2 =>
            simp only [List.singleton_append, List.nil_append, WeakChainRel] at h1 ⊢
            exact ⟨h1, h2⟩
        | cons _ _ => simp [WeakChainRel] at h1
      | cons a2 rest2 =>
        intro es1 vs2 es2 next h1 h2
        cases es1 with
        | nil => simp [WeakChainRel] at h1
        | cons e1 es1' =>
          simp only [List.cons_append, WeakChainRel] at h1 ⊢
          exact ⟨h1.1, ih e1 es1' vs2 es2 next h1.2 h2⟩
  induction bs with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
    cases bs with
    | nil =>
      simpa [joinVerts, joinEdges] using ChainRel_to_Weak (hv b List.mem_cons_self)
    | cons b2 bs2 =>
      have h1 := ChainRel_to_Weak (hv b List.mem_cons_self)
      have h2 := ih (List.cons_ne_nil b2 bs2) (fun x hx => hv x (List.mem_cons_of_mem b hx))
      simpa [joinVerts, joinEdges] using happend 0 b.vs b.edges _ _ 0 h1 h2

lemma cutAtZeros_join {bs : List Block} (hne : bs ≠ []) (halt : Alternating bs)
    (hv : ∀ b ∈ bs, b.valid) :
    cutAtZeros (bs.head hne).startU (joinVerts bs) (joinEdges bs) = bs := by
  have hstep : ∀ (u : Bool) (b : Block) (bs' : List Block),
      b.startU = u → b.valid →
      (∀ hne' : bs' ≠ [], b.endU = !(bs'.head hne').startU) →
      ∀ (vs' es' : List ℕ),
      (bs' = [] → vs' = [] ∧ es' = []) →
      (bs' ≠ [] → cutAtZeros (!b.endU) vs' es' = bs' ∧ vs' ≠ []) →
      cutAtZeros u (b.vs ++ vs') (if bs' = [] then b.edges else b.edges ++ [0] ++ es') =
        b :: bs' := by
    intro u b bs' hu hbv hlink vs' es' hnil hcons
    cases b with
    | mk su bvs =>
      subst hu
      change ChainRel 0 bvs (Block.edgesAux 0 bvs) 0 at hbv
      have hgen : ∀ prev (l el : List ℕ) (su0 : Bool),
          ChainRel prev l el 0 →
          (∀ hne' : bs' ≠ [], (if l.length % 2 = 1 then su0 else !su0) = !(bs'.head hne').startU) →
          (bs' ≠ [] → cutAtZeros (!(if l.length % 2 = 1 then su0 else !su0)) vs' es' = bs' ∧ vs' ≠ []) →
          cutAtZeros su0 (l ++ vs') (if bs' = [] then el else el ++ [0] ++ es') =
            ⟨su0, l⟩ :: bs' := by
        intro prev l
        induction l generalizing prev with
        | nil => intro _ _ hch; simp [ChainRel] at hch
        | cons v rest ihl =>
          cases rest with
          | nil =>
            intro el su0 hch hlnk hcs
            cases el with
            | nil =>
              by_cases hbs : bs' = []
              · subst hbs
                obtain ⟨hvs, hes⟩ := hnil rfl
                subst hvs; subst hes
                simp [cutAtZeros]
              · obtain ⟨hcut_s, hvs_ne⟩ := hcs hbs
                cases vs' with
                | nil => exact (hvs_ne rfl).elim
                | cons v2 rest2 =>
                  simp only [hbs, ↓reduceIte, List.singleton_append, List.nil_append, cutAtZeros]
                  have hpar : [v].length % 2 = 1 := rfl
                  simp only [hpar, ↓reduceIte] at hcut_s
                  rw [hcut_s]
            | cons _ _ => simp [ChainRel] at hch
          | cons v2 rest2 =>
            intro el su0 hch hlnk hcs
            cases el with
            | nil => simp [ChainRel] at hch
            | cons e1 el1 =>
              obtain ⟨he1, _, hch1⟩ := hch
              have he1_ne : e1 ≠ 0 := he1.ne'
              have hpar_eq : (if (v :: v2 :: rest2).length % 2 = 1 then su0 else !su0) =
                  (if (v2 :: rest2).length % 2 = 1 then !su0 else !(!su0)) := by
                rw [List.length_cons, bool_parity_step, Bool.not_not]
              have hsub := ihl e1 el1 (!su0) hch1 (fun hne' => hpar_eq ▸ hlnk hne')
                (fun hne' => hpar_eq ▸ hcs hne')
              by_cases hbs : bs' = []
              · subst hbs
                simp only [↓reduceIte, List.cons_append] at hsub ⊢
                simp only [cutAtZeros, he1_ne, ↓reduceIte]
                rw [hsub]
              · simp only [hbs, ↓reduceIte, List.cons_append] at hsub ⊢
                simp only [cutAtZeros, he1_ne, ↓reduceIte]
                rw [hsub]
      exact hgen 0 bvs (Block.edgesAux 0 bvs) su hbv hlink hcons
  induction bs with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
    cases bs with
    | nil =>
      simpa [joinVerts, joinEdges] using
        hstep b.startU b [] rfl (hv b List.mem_cons_self) (by simp) [] [] (fun _ => ⟨rfl, rfl⟩) (by simp)
    | cons b2 bs2 =>
      obtain ⟨hlink, halt2⟩ := halt
      have ih' := ih (List.cons_ne_nil b2 bs2) halt2 (fun x hx => hv x (List.mem_cons_of_mem b hx))
      have hne2 : joinVerts (b2 :: bs2) ≠ [] := by
        have hch := hv b2 (List.mem_cons_of_mem b List.mem_cons_self)
        cases hvs : b2.vs with
        | nil => simp [Block.valid, hvs, ChainRel] at hch
        | cons _ _ => simp [joinVerts, hvs]
      have hhd_eq : (!b.endU) = b2.startU := by rw [hlink, Bool.not_not]
      have hres := hstep b.startU b (b2 :: bs2) rfl (hv b List.mem_cons_self)
        (fun _ => hlink) (joinVerts (b2 :: bs2)) (joinEdges (b2 :: bs2))
        (by simp) (fun _ => ⟨by simpa [hhd_eq] using ih', hne2⟩)
      simpa [joinVerts, joinEdges] using hres

end Blocks

/- Section 5A: Path-to-block bijection and dyadic block characterization -/

section PathBlocks

def splitVertsU : Bool → ℕ → List ℕ → List ℕ → ℕ → List ℕ
  | _, _, [], _, _ => []
  | u, prev, [v], [], next => if u = true ∧ 0 < prev ∧ 0 < next then [v] else []
  | u, prev, v :: v2 :: vs, e :: es, next =>
    (if u = true ∧ 0 < prev ∧ 0 < e then [v] else []) ++
      splitVertsU (!u) e (v2 :: vs) es next
  | _, _, _, _, _ => []

def WeakSplitOk (T : Finset ℕ) : ℕ → List ℕ → List ℕ → ℕ → Prop
  | prev, [v], [], next => (0 < prev ∧ 0 < next) → v ∈ T ∧ (prev = 1 ∨ next = 1)
  | prev, v :: v2 :: vs, e :: es, next =>
    ((0 < prev ∧ 0 < e) → v ∈ T ∧ (prev = 1 ∨ e = 1)) ∧ WeakSplitOk T e (v2 :: vs) es next
  | _, _, _, _ => False

def Block.intU (b : Block) : List ℕ :=
  splitVertsU b.startU 0 b.vs b.edges 0

def Block.intV (b : Block) : List ℕ :=
  splitVertsU (!b.startU) 0 b.vs b.edges 0

def Block.splitOk (T : Finset ℕ) (b : Block) : Prop :=
  WeakSplitOk T 0 b.vs b.edges 0

lemma WeakSplitOk_append_singleton {T : Finset ℕ} {prev e v next : ℕ} {vs es : List ℕ}
    (h1 : WeakSplitOk T prev vs es e)
    (h2 : (0 < e ∧ 0 < next) → v ∈ T ∧ (e = 1 ∨ next = 1)) :
    WeakSplitOk T prev (vs ++ [v]) (es ++ [e]) next := by
  induction vs generalizing prev es with
  | nil => simp [WeakSplitOk] at h1
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases es with
      | nil =>
        simp only [List.singleton_append, List.nil_append, WeakSplitOk] at h1 ⊢
        exact ⟨h1, h2⟩
      | cons _ _ => simp [WeakSplitOk] at h1
    | cons a2 rest2 =>
      cases es with
      | nil => simp [WeakSplitOk] at h1
      | cons e1 es1 =>
        simp only [List.cons_append, WeakSplitOk] at h1 ⊢
        exact ⟨h1.1, ih h1.2⟩

lemma WeakSplitOk_reverse {T : Finset ℕ} {prev next : ℕ} {vs es : List ℕ}
    (h : WeakSplitOk T prev vs es next) :
    WeakSplitOk T next vs.reverse es.reverse prev := by
  induction vs generalizing prev es with
  | nil => simp [WeakSplitOk] at h
  | cons v rest ih =>
    cases rest with
    | nil =>
      cases es with
      | nil =>
        simp only [List.reverse_singleton, List.reverse_nil, WeakSplitOk] at h ⊢
        intro ⟨hn, hp⟩
        obtain ⟨hv, h1⟩ := h ⟨hp, hn⟩
        exact ⟨hv, h1.symm⟩
      | cons _ _ => simp [WeakSplitOk] at h
    | cons v2 rest2 =>
      cases es with
      | nil => simp [WeakSplitOk] at h
      | cons e es =>
        obtain ⟨hv, hrest⟩ := h
        rw [List.reverse_cons (a := v), List.reverse_cons (a := e)]
        apply WeakSplitOk_append_singleton (ih hrest)
        intro ⟨he, hp⟩
        obtain ⟨hvt, h1⟩ := hv ⟨hp, he⟩
        exact ⟨hvt, h1.symm⟩

lemma Block.rev_splitOk {T : Finset ℕ} {b : Block} (hv : b.valid) (hs : b.splitOk T) :
    b.rev.splitOk T := by
  unfold Block.splitOk at hs ⊢
  rw [Block.rev_edges hv]
  exact WeakSplitOk_reverse hs

lemma splitVertsU_append_singleton (u : Bool) (prev e v next : ℕ) (vs es : List ℕ)
    (hlen : vs.length = es.length + 1) :
    splitVertsU u prev (vs ++ [v]) (es ++ [e]) next =
      splitVertsU u prev vs es e ++
        (if (if vs.length % 2 = 1 then !u else u) = true ∧ 0 < e ∧ 0 < next then [v] else []) := by
  induction vs generalizing u prev es with
  | nil => simp at hlen
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases es with
      | nil =>
        simp [splitVertsU]
      | cons _ _ => simp at hlen
    | cons a2 rest2 =>
      cases es with
      | nil => simp at hlen
      | cons e1 es1 =>
        have hlen' : (a2 :: rest2).length = es1.length + 1 := by simp at hlen ⊢; omega
        change splitVertsU u prev (a :: a2 :: (rest2 ++ [v])) (e1 :: (es1 ++ [e])) next = _
        simp only [splitVertsU]
        rw [show a2 :: (rest2 ++ [v]) = (a2 :: rest2) ++ [v] from rfl,
          ih (!u) e1 es1 hlen', List.append_assoc]
        congr 2
        have hpar : (if (a2 :: rest2).length % 2 = 1 then !!u else !u) =
            (if (a :: a2 :: rest2).length % 2 = 1 then !u else u) := by
          cases u <;> rcases Nat.mod_two_eq_zero_or_one rest2.length with hp | hp <;>
            simp [List.length_cons, Nat.add_mod, hp]
        rw [hpar]

lemma splitVertsU_reverse (u : Bool) (prev next : ℕ) (vs es : List ℕ)
    (hlen : vs.length = es.length + 1) :
    splitVertsU (if vs.length % 2 = 1 then u else !u) next vs.reverse es.reverse prev =
      (splitVertsU u prev vs es next).reverse := by
  induction vs generalizing u prev es with
  | nil => simp at hlen
  | cons v rest ih =>
    cases rest with
    | nil =>
      cases es with
      | nil =>
        simp only [List.length_singleton, Nat.one_mod, ↓reduceIte, List.reverse_singleton,
          List.reverse_nil, splitVertsU]
        by_cases h1 : u = true ∧ 0 < next ∧ 0 < prev
        · simp [h1]
        · have h2 : ¬(u = true ∧ 0 < prev ∧ 0 < next) := fun ⟨a, b, c⟩ => h1 ⟨a, c, b⟩
          simp [h1, h2]
      | cons _ _ => simp at hlen
    | cons v2 rest2 =>
      cases es with
      | nil => simp at hlen
      | cons e es =>
        have hlen' : (v2 :: rest2).length = es.length + 1 := by simp at hlen ⊢; omega
        have hlen_rev : (v2 :: rest2).reverse.length = es.reverse.length + 1 := by
          simpa using hlen'
        rw [List.reverse_cons (a := v), List.reverse_cons (a := e)]
        have hu_eq : (if (v :: v2 :: rest2).length % 2 = 1 then u else !u) =
            (if (v2 :: rest2).length % 2 = 1 then !u else u) := by
          rw [List.length_cons (a := v), bool_parity_step]
        rw [hu_eq, splitVertsU_append_singleton _ _ _ _ _ _ _ hlen_rev]
        have hih := ih (!u) e es hlen'
        simp only [Bool.not_not] at hih
        rw [hih]
        simp only [splitVertsU, List.reverse_append]
        congr 1
        have hpar : (if (v2 :: rest2).reverse.length % 2 = 1 then
            !(if (v2 :: rest2).length % 2 = 1 then !u else u)
            else (if (v2 :: rest2).length % 2 = 1 then !u else u)) = u := by
          rw [List.length_reverse]
          rcases Nat.mod_two_eq_zero_or_one (v2 :: rest2).length with hp | hp <;>
            simp only [hp, Nat.zero_ne_one, ↓reduceIte, Bool.not_not]
        rw [hpar]
        by_cases hc : u = true ∧ 0 < prev ∧ 0 < e
        · simp [hc]
        · have hc' : ¬(u = true ∧ 0 < e ∧ 0 < prev) := fun ⟨a, b, c⟩ => hc ⟨a, c, b⟩
          simp [hc, hc']

lemma Block.rev_intU {b : Block} (hv : b.valid) : b.rev.intU = b.intU.reverse := by
  unfold Block.intU
  rw [Block.rev_edges hv]
  exact splitVertsU_reverse b.startU 0 0 b.vs b.edges (ChainRel_length hv)

lemma Block.rev_intV {b : Block} (hv : b.valid) : b.rev.intV = b.intV.reverse := by
  have h1 := splitVertsU_reverse (!b.startU) 0 0 b.vs b.edges (ChainRel_length hv)
  unfold Block.intV
  rw [Block.rev_edges hv, ← h1]
  simp only [Block.rev, Block.endU]
  congr 1
  split_ifs <;> simp

lemma splitVertsU_append_zero (u : Bool) (prev next : ℕ) (vs1 es1 vs2 es2 : List ℕ)
    (h1 : vs1.length = es1.length + 1) (hne2 : vs2 ≠ []) :
    splitVertsU u prev (vs1 ++ vs2) (es1 ++ [0] ++ es2) next =
      splitVertsU u prev vs1 es1 0 ++
        splitVertsU (if vs1.length % 2 = 1 then !u else u) 0 vs2 es2 next := by
  induction vs1 generalizing u prev es1 with
  | nil => simp at h1
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases es1 with
      | nil =>
        cases vs2 with
        | nil => exact (hne2 rfl).elim
        | cons b rest2 =>
          simp [splitVertsU]
      | cons _ _ => simp at h1
    | cons a2 rest2 =>
      cases es1 with
      | nil => simp at h1
      | cons e1 es1' =>
        have h1' : (a2 :: rest2).length = es1'.length + 1 := by simp at h1 ⊢; omega
        change splitVertsU u prev (a :: a2 :: (rest2 ++ vs2)) (e1 :: (es1' ++ [0] ++ es2)) next = _
        simp only [splitVertsU]
        rw [show a2 :: (rest2 ++ vs2) = (a2 :: rest2) ++ vs2 from rfl,
          ih (!u) e1 es1' h1', List.append_assoc]
        congr 2
        have hpar : (if (a2 :: rest2).length % 2 = 1 then !!u else !u) =
            (if (a :: a2 :: rest2).length % 2 = 1 then !u else u) := by
          cases u <;> rcases Nat.mod_two_eq_zero_or_one rest2.length with hp | hp <;>
            simp [List.length_cons, Nat.add_mod, hp]
        rw [hpar]

lemma WeakSplitOk_append_zero {T : Finset ℕ} (prev next : ℕ) (vs1 es1 vs2 es2 : List ℕ)
    (h1 : vs1.length = es1.length + 1) (hne2 : vs2 ≠ []) :
    WeakSplitOk T prev (vs1 ++ vs2) (es1 ++ [0] ++ es2) next ↔
      WeakSplitOk T prev vs1 es1 0 ∧ WeakSplitOk T 0 vs2 es2 next := by
  induction vs1 generalizing prev es1 with
  | nil => simp at h1
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases es1 with
      | nil =>
        cases vs2 with
        | nil => exact (hne2 rfl).elim
        | cons b rest2 =>
          simp [WeakSplitOk]
      | cons _ _ => simp at h1
    | cons a2 rest2 =>
      cases es1 with
      | nil => simp at h1
      | cons e1 es1' =>
        have h1' : (a2 :: rest2).length = es1'.length + 1 := by simp at h1 ⊢; omega
        change WeakSplitOk T prev (a :: a2 :: (rest2 ++ vs2)) (e1 :: (es1' ++ [0] ++ es2)) next ↔ _
        simp only [WeakSplitOk]
        rw [show a2 :: (rest2 ++ vs2) = (a2 :: rest2) ++ vs2 from rfl, ih e1 es1' h1', and_assoc]

lemma Block.vs_ne_nil {b : Block} (hv : b.valid) : b.vs ≠ [] := by
  have := ChainRel_length hv
  intro h; rw [h] at this; simp at this

lemma joinVerts_cons (b : Block) (bs : List Block) :
    joinVerts (b :: bs) = b.vs ++ joinVerts bs := rfl

lemma joinEdges_cons_cons (b b2 : Block) (bs : List Block) :
    joinEdges (b :: b2 :: bs) = b.edges ++ [0] ++ joinEdges (b2 :: bs) := rfl

lemma joinVerts_ne_nil {bs : List Block} (hne : bs ≠ []) (hv : ∀ b ∈ bs, b.valid) :
    joinVerts bs ≠ [] := by
  cases bs with
  | nil => exact (hne rfl).elim
  | cons b bs' =>
    have hbv := Block.vs_ne_nil (hv b List.mem_cons_self)
    rw [joinVerts_cons]
    intro h
    exact hbv (List.append_eq_nil_iff.mp h).1

lemma splitVertsU_join_blocks {bs : List Block} (hne : bs ≠ []) (halt : Alternating bs)
    (hv : ∀ b ∈ bs, b.valid) (flip : Bool) :
    splitVertsU (if flip then !(bs.head hne).startU else (bs.head hne).startU)
        0 (joinVerts bs) (joinEdges bs) 0 =
      bs.flatMap (if flip then Block.intV else Block.intU) := by
  induction bs with
  | nil => exact (hne rfl).elim
  | cons b bs' ih =>
    cases bs' with
    | nil =>
      cases flip <;> simp [joinVerts, joinEdges, Block.intU, Block.intV]
    | cons b2 bs2 =>
      obtain ⟨hlink, halt2⟩ := halt
      have hbv := hv b List.mem_cons_self
      have hv2 : ∀ x ∈ b2 :: bs2, x.valid := fun x hx => hv x (List.mem_cons_of_mem b hx)
      have hne2 := joinVerts_ne_nil (List.cons_ne_nil b2 bs2) hv2
      rw [joinVerts_cons, joinEdges_cons_cons, List.head_cons, List.flatMap_cons]
      rw [splitVertsU_append_zero _ 0 0 b.vs b.edges _ _ (ChainRel_length hbv) hne2]
      have hnext : (if b.vs.length % 2 = 1 then
          !(if flip then !b.startU else b.startU)
          else (if flip then !b.startU else b.startU)) =
          (if flip then !b2.startU else b2.startU) := by
        have hb2 : b2.startU = !b.endU := by rw [hlink, Bool.not_not]
        rw [hb2]
        unfold Block.endU
        cases flip <;> by_cases hp : b.vs.length % 2 = 1 <;> simp [hp]
      rw [hnext]
      have hih := ih (List.cons_ne_nil b2 bs2) halt2 hv2
      simp only [List.head_cons] at hih
      rw [hih]
      cases flip <;> simp [Block.intU, Block.intV]

lemma WeakSplitOk_join_blocks {T : Finset ℕ} {bs : List Block} (hne : bs ≠ [])
    (hv : ∀ b ∈ bs, b.valid) :
    WeakSplitOk T 0 (joinVerts bs) (joinEdges bs) 0 ↔ ∀ b ∈ bs, b.splitOk T := by
  induction bs with
  | nil => exact (hne rfl).elim
  | cons b bs' ih =>
    cases bs' with
    | nil => simp [joinVerts, joinEdges, Block.splitOk]
    | cons b2 bs2 =>
      have hbv := hv b List.mem_cons_self
      have hv2 : ∀ x ∈ b2 :: bs2, x.valid := fun x hx => hv x (List.mem_cons_of_mem b hx)
      have hne2 := joinVerts_ne_nil (List.cons_ne_nil b2 bs2) hv2
      rw [joinVerts_cons, joinEdges_cons_cons]
      rw [WeakSplitOk_append_zero 0 0 b.vs b.edges _ _ (ChainRel_length hbv) hne2]
      rw [ih (List.cons_ne_nil b2 bs2) hv2]
      simp [Block.splitOk]

lemma evenPos_oddPos_joinVerts {bs : List Block} (hne : bs ≠ []) (halt : Alternating bs) :
    evenPos (joinVerts bs) =
      (if (bs.head hne).startU then bs.flatMap Block.uLabels else bs.flatMap Block.vLabels) ∧
    oddPos (joinVerts bs) =
      (if (bs.head hne).startU then bs.flatMap Block.vLabels else bs.flatMap Block.uLabels) := by
  induction bs with
  | nil => exact (hne rfl).elim
  | cons b bs' ih =>
    cases bs' with
    | nil =>
      simp only [joinVerts, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.head_cons,
        Block.uLabels, Block.vLabels]
      cases b.startU <;> simp
    | cons b2 bs2 =>
      obtain ⟨hlink, halt2⟩ := halt
      obtain ⟨hev2, hodd2⟩ := ih (List.cons_ne_nil b2 bs2) halt2
      simp only [List.head_cons] at hev2 hodd2
      rw [joinVerts_cons, List.head_cons, evenPos_append, oddPos_append, hev2, hodd2,
        List.flatMap_cons, List.flatMap_cons]
      have hb2 : b2.startU = !b.endU := by rw [hlink, Bool.not_not]
      simp only [hb2]
      unfold Block.endU Block.uLabels Block.vLabels
      cases hs : b.startU <;> rcases Nat.mod_two_eq_zero_or_one b.vs.length with hp | hp <;>
        simp [hs, hp]

lemma hSum_joinEdges {bs : List Block} (hne : bs ≠ []) (halt : Alternating bs)
    (hv : ∀ b ∈ bs, b.valid) :
    (if (bs.head hne).startU then (oddPos (joinEdges bs)).sum else (evenPos (joinEdges bs)).sum) =
      (bs.map Block.hSum).sum := by
  induction bs with
  | nil => exact (hne rfl).elim
  | cons b bs' ih =>
    cases bs' with
    | nil =>
      cases hs : b.startU <;> simp [hs, joinEdges, Block.hSum]
    | cons b2 bs2 =>
      obtain ⟨hlink, halt2⟩ := halt
      have hbv := hv b List.mem_cons_self
      have hv2 : ∀ x ∈ b2 :: bs2, x.valid := fun x hx => hv x (List.mem_cons_of_mem b hx)
      have hih := ih (List.cons_ne_nil b2 bs2) halt2 hv2
      simp only [List.head_cons] at hih
      have hlen : (b.edges ++ [0]).length = b.vs.length := by
        have := ChainRel_length hbv
        simp [this]
      have hev0 : (evenPos (b.edges ++ [0])).sum = (evenPos b.edges).sum := by
        rw [evenPos_append]; split_ifs <;> simp [evenPos, oddPos]
      have hodd0 : (oddPos (b.edges ++ [0])).sum = (oddPos b.edges).sum := by
        rw [oddPos_append]; split_ifs <;> simp [evenPos, oddPos]
      have hb2 : b2.startU = !b.endU := by rw [hlink, Bool.not_not]
      rw [joinEdges_cons_cons, List.head_cons, List.map_cons, List.sum_cons]
      rw [oddPos_append (b.edges ++ [0]), evenPos_append (b.edges ++ [0])]
      simp only [hlen, List.sum_append, hev0, hodd0]
      simp only [hb2] at hih
      unfold Block.endU at hih
      rw [show b.hSum = if b.startU then (oddPos b.edges).sum else (evenPos b.edges).sum from rfl]
      cases hs : b.startU <;> rcases Nat.mod_two_eq_zero_or_one b.vs.length with hp | hp <;>
        simp only [hs, hp, Nat.zero_ne_one, Nat.one_ne_zero, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte] at hih ⊢ <;> omega

def interleaveVerts : ∀ {k : ℕ}, (Fin (k + 1) → ℕ) → (Fin (k + 1) → ℕ) → List ℕ
  | 0, va, vb => [va 0, vb 0]
  | _ + 1, va, vb => va 0 :: vb 0 :: interleaveVerts (va ∘ Fin.succ) (vb ∘ Fin.succ)

def interleaveEdges : ∀ {k : ℕ}, (Fin (k + 1) → ℕ) → (Fin k → ℕ) → List ℕ
  | 0, ve, _ => [ve 0]
  | _ + 1, ve, vt => ve 0 :: vt 0 :: interleaveEdges (ve ∘ Fin.succ) (vt ∘ Fin.succ)

lemma interleaveVerts_cons_head {k : ℕ} (va vb : Fin (k + 1) → ℕ) :
    ∃ rest, interleaveVerts va vb = va 0 :: vb 0 :: rest := by
  cases k <;> exact ⟨_, rfl⟩

lemma interleaveVerts_length {k : ℕ} (va vb : Fin (k + 1) → ℕ) :
    (interleaveVerts va vb).length = 2 * (k + 1) := by
  induction k with
  | zero => simp [interleaveVerts]
  | succ k ih =>
    simp only [interleaveVerts, List.length_cons, ih]
    omega

lemma evenPos_interleaveVerts {k : ℕ} (va vb : Fin (k + 1) → ℕ) :
    evenPos (interleaveVerts va vb) = List.ofFn va := by
  induction k with
  | zero => simp [interleaveVerts, evenPos, List.ofFn_succ]
  | succ k ih =>
    simp only [interleaveVerts, evenPos, ih, List.ofFn_succ]
    rfl

lemma oddPos_interleaveVerts {k : ℕ} (va vb : Fin (k + 1) → ℕ) :
    oddPos (interleaveVerts va vb) = List.ofFn vb := by
  induction k with
  | zero => simp [interleaveVerts, oddPos, List.ofFn_succ]
  | succ k ih =>
    simp only [interleaveVerts, oddPos, ih, List.ofFn_succ]
    rfl

lemma oddPos_interleaveEdges {k : ℕ} (ve : Fin (k + 1) → ℕ) (vt : Fin k → ℕ) :
    oddPos (interleaveEdges ve vt) = List.ofFn vt := by
  induction k with
  | zero => simp [interleaveEdges, oddPos]
  | succ k ih =>
    simp only [interleaveEdges, oddPos, ih, List.ofFn_succ]
    rfl

lemma WeakChainRel_interleave_iff {k : ℕ} (prev next : ℕ)
    (va vb ve : Fin (k + 1) → ℕ) (vt : Fin k → ℕ) :
    WeakChainRel prev (interleaveVerts va vb) (interleaveEdges ve vt) next ↔
      prev + ve 0 = va 0 ∧
      (∀ j : Fin k, vt j + ve j.succ = va j.succ) ∧
      (∀ j : Fin k, ve j.castSucc + vt j = vb j.castSucc) ∧
      ve (Fin.last k) + next = vb (Fin.last k) := by
  induction k generalizing prev with
  | zero =>
    simp only [interleaveVerts, interleaveEdges, WeakChainRel, Fin.last_zero]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j => Fin.elim0 j, fun j => Fin.elim0 j, h2⟩
    · rintro ⟨h1, _, _, h2⟩
      exact ⟨h1, h2⟩
  | succ k ih =>
    obtain ⟨restV, hrestV⟩ := interleaveVerts_cons_head (va ∘ Fin.succ) (vb ∘ Fin.succ)
    simp only [interleaveVerts, interleaveEdges]
    rw [hrestV]
    simp only [WeakChainRel]
    rw [← hrestV, ih (vt 0) (va ∘ Fin.succ) (vb ∘ Fin.succ) (ve ∘ Fin.succ) (vt ∘ Fin.succ)]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ ?_ j
        · exact h3
        · intro j'; exact h4 j'
      · intro j
        refine Fin.cases ?_ ?_ j
        · exact h2
        · intro j'; exact h5 j'
      · simpa [Fin.succ_last] using h6
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h3 0, h2 0, fun j => h2 j.succ, fun j => h3 j.succ, ?_⟩
      simpa [Fin.succ_last] using h4

lemma mem_splitVertsU_interleave_true {k : ℕ} (prev next : ℕ)
    (va vb ve : Fin (k + 1) → ℕ) (vt : Fin k → ℕ) (x : ℕ) :
    x ∈ splitVertsU true prev (interleaveVerts va vb) (interleaveEdges ve vt) next ↔
      (va 0 = x ∧ 0 < prev ∧ 0 < ve 0) ∨
      ∃ j : Fin k, va j.succ = x ∧ 0 < vt j ∧ 0 < ve j.succ := by
  induction k generalizing prev with
  | zero =>
    simp only [interleaveVerts, interleaveEdges, splitVertsU, Bool.not_true, Bool.false_eq_true,
      false_and, ↓reduceIte, List.append_nil]
    by_cases hc : 0 < prev ∧ 0 < ve 0
    · simp [hc, eq_comm]
    · simp [hc]
  | succ k ih =>
    obtain ⟨restV, hrestV⟩ := interleaveVerts_cons_head (va ∘ Fin.succ) (vb ∘ Fin.succ)
    simp only [interleaveVerts, interleaveEdges]
    rw [hrestV]
    simp only [splitVertsU, Bool.not_true, Bool.false_eq_true,
      false_and, ↓reduceIte, List.nil_append, Bool.not_false, List.mem_append]
    rw [← hrestV, ih (vt 0) (va ∘ Fin.succ) (vb ∘ Fin.succ) (ve ∘ Fin.succ) (vt ∘ Fin.succ)]
    constructor
    · rintro (h0 | h1 | ⟨j, hj⟩)
      · left
        split_ifs at h0 with hc
        · simp only [List.mem_singleton] at h0
          exact ⟨h0.symm, hc.2.1, hc.2.2⟩
        · simp at h0
      · right; exact ⟨0, h1⟩
      · right; exact ⟨j.succ, hj⟩
    · rintro (⟨h0, hp, he⟩ | ⟨j, hj⟩)
      · left; simp [h0, hp, he]
      · right
        revert hj
        refine Fin.cases ?_ ?_ j
        · intro hj; left; exact hj
        · intro j' hj; right; exact ⟨j', hj⟩

lemma mem_splitVertsU_interleave_false {k : ℕ} (prev next : ℕ)
    (va vb ve : Fin (k + 1) → ℕ) (vt : Fin k → ℕ) (x : ℕ) :
    x ∈ splitVertsU false prev (interleaveVerts va vb) (interleaveEdges ve vt) next ↔
      (vb (Fin.last k) = x ∧ 0 < ve (Fin.last k) ∧ 0 < next) ∨
      ∃ j : Fin k, vb j.castSucc = x ∧ 0 < ve j.castSucc ∧ 0 < vt j := by
  induction k generalizing prev with
  | zero =>
    simp only [interleaveVerts, interleaveEdges, splitVertsU, Bool.false_eq_true, false_and,
      ↓reduceIte, List.nil_append, Bool.not_false, Fin.last_zero]
    by_cases hc : 0 < ve 0 ∧ 0 < next
    · simp [hc, eq_comm]
    · simp [hc]
  | succ k ih =>
    obtain ⟨restV, hrestV⟩ := interleaveVerts_cons_head (va ∘ Fin.succ) (vb ∘ Fin.succ)
    simp only [interleaveVerts, interleaveEdges]
    rw [hrestV]
    simp only [splitVertsU, Bool.false_eq_true, false_and,
      ↓reduceIte, List.nil_append, Bool.not_false, Bool.not_true, List.mem_append]
    rw [← hrestV, ih (vt 0) (va ∘ Fin.succ) (vb ∘ Fin.succ) (ve ∘ Fin.succ) (vt ∘ Fin.succ)]
    constructor
    · rintro (h0 | h1 | ⟨j, hj⟩)
      · right
        split_ifs at h0 with hc
        · simp only [List.mem_singleton] at h0
          exact ⟨0, h0.symm, hc.2.1, hc.2.2⟩
        · simp at h0
      · left; simpa [Fin.succ_last] using h1
      · right; exact ⟨j.succ, hj⟩
    · rintro (hlast | ⟨j, hj⟩)
      · right; left; simpa [Fin.succ_last] using hlast
      · revert hj
        refine Fin.cases ?_ ?_ j
        · intro hj
          simp only [Fin.castSucc_zero] at hj
          left; simp [hj.1, hj.2.1, hj.2.2]
        · intro j' hj; right; right; exact ⟨j', hj⟩

lemma WeakSplitOk_interleave_iff {T : Finset ℕ} {k : ℕ} (prev next : ℕ)
    (va vb ve : Fin (k + 1) → ℕ) (vt : Fin k → ℕ) :
    WeakSplitOk T prev (interleaveVerts va vb) (interleaveEdges ve vt) next ↔
      ((0 < prev ∧ 0 < ve 0) → va 0 ∈ T ∧ (prev = 1 ∨ ve 0 = 1)) ∧
      (∀ j : Fin k, (0 < vt j ∧ 0 < ve j.succ) → va j.succ ∈ T ∧ (vt j = 1 ∨ ve j.succ = 1)) ∧
      (∀ j : Fin k, (0 < ve j.castSucc ∧ 0 < vt j) →
        vb j.castSucc ∈ T ∧ (ve j.castSucc = 1 ∨ vt j = 1)) ∧
      ((0 < ve (Fin.last k) ∧ 0 < next) →
        vb (Fin.last k) ∈ T ∧ (ve (Fin.last k) = 1 ∨ next = 1)) := by
  induction k generalizing prev with
  | zero =>
    simp only [interleaveVerts, interleaveEdges, WeakSplitOk, Fin.last_zero]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j => Fin.elim0 j, fun j => Fin.elim0 j, h2⟩
    · rintro ⟨h1, _, _, h2⟩
      exact ⟨h1, h2⟩
  | succ k ih =>
    obtain ⟨restV, hrestV⟩ := interleaveVerts_cons_head (va ∘ Fin.succ) (vb ∘ Fin.succ)
    simp only [interleaveVerts, interleaveEdges]
    rw [hrestV]
    simp only [WeakSplitOk]
    rw [← hrestV, ih (vt 0) (va ∘ Fin.succ) (vb ∘ Fin.succ) (ve ∘ Fin.succ) (vt ∘ Fin.succ)]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, ?_, ?_, ?_⟩
      · intro j; refine Fin.cases h3 (fun j' => h4 j') j
      · intro j; refine Fin.cases h2 (fun j' => h5 j') j
      · simpa [Fin.succ_last] using h6
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h3 0, h2 0, fun j => h2 j.succ, fun j => h3 j.succ, ?_⟩
      simpa [Fin.succ_last] using h4

def pathVerts {n : ℕ} (a b : Perm (Fin (n + 1))) : List ℕ :=
  interleaveVerts (fun i => (a i).val) (fun i => (b i).val)

def pathEdges {n : ℕ} (a b : Perm (Fin (n + 1))) : List ℕ :=
  interleaveEdges (fun i => (a i).val - pathH a b i) (fun j => pathH a b j.succ)

def splitBlocks {n : ℕ} (a b : Perm (Fin (n + 1))) : List Block :=
  cutAtZeros true (pathVerts a b) (pathEdges a b)

def blocksSign (bs : List Block) : ℤ :=
  listSign (bs.flatMap Block.uLabels) * listSign (bs.flatMap Block.vLabels) *
    (-1 : ℤ) ^ (bs.map Block.hSum).sum

def ValidBlocks (n : ℕ) (T : Finset ℕ) (bs : List Block) : Prop :=
  ∃ hne : bs ≠ [],
    (bs.head hne).startU = true ∧
    (bs.getLast hne).endU = false ∧
    Alternating bs ∧
    (∀ b ∈ bs, b.valid ∧ b.splitOk T) ∧
    (bs.flatMap Block.uLabels).Perm (List.range (n + 1)) ∧
    (bs.flatMap Block.vLabels).Perm (List.range (n + 1)) ∧
    (bs.flatMap Block.intU).toFinset = T ∧
    (bs.flatMap Block.intV).toFinset = T

noncomputable def dyadicPairs (n : ℕ) (T : Finset ℕ) :
    Finset (Perm (Fin (n + 1)) × Perm (Fin (n + 1))) :=
  univ.filter fun p =>
    pathOk p.1 p.2 ∧ (∃ e : ℕ, pathW p.1 p.2 = 2 ^ e) ∧ splitSetU p.1 p.2 = T

noncomputable def validBlocksFinset (n : ℕ) (T : Finset ℕ) : Finset (List Block) :=
  (dyadicPairs n T).image fun p => splitBlocks p.1 p.2

lemma pathOk_WeakChainRel {n : ℕ} (a b : Perm (Fin (n + 1))) (hok : pathOk a b) :
    WeakChainRel 0 (pathVerts a b) (pathEdges a b) 0 := by
  unfold pathVerts pathEdges
  rw [WeakChainRel_interleave_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pathH_zero]; omega
  · intro j
    have := (hok j.succ).2.1
    omega
  · intro j
    have h1 := hok j.castSucc
    have ht := pathT_castSucc a b hok j
    unfold pathT at ht
    omega
  · have h1 := hok (Fin.last n)
    have ht := pathT_last a b hok
    unfold pathT at ht
    omega

lemma WeakChainRel_implies_pathOk {n : ℕ} (a b : Perm (Fin (n + 1)))
    (ve : Fin (n + 1) → ℕ) (vt : Fin n → ℕ)
    (h : WeakChainRel 0 (interleaveVerts (fun i => (a i).val) (fun i => (b i).val))
      (interleaveEdges ve vt) 0) :
    pathOk a b ∧
    (∀ j : Fin n, vt j = pathH a b j.succ) ∧
    (∀ i : Fin (n + 1), ve i = (a i).val - pathH a b i) := by
  rw [WeakChainRel_interleave_iff] at h
  obtain ⟨h0, hU, hV, hlast⟩ := h
  let hfun : Fin (n + 1) → ℕ := Fin.cases 0 vt
  have hfun_eq : ∀ i : Fin (n + 1), hfun i + ve i = (a i).val := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa [hfun] using h0
    · intro j; simpa [hfun] using hU j
  have htail : ∀ d : ℕ, ∀ (hd : d ≤ n),
      let i : Fin (n + 1) := ⟨n - d, by omega⟩
      ∑ j ∈ Ici i, (a j).val = hfun i + ∑ j ∈ Ici i, (b j).val := by
    intro d
    induction d with
    | zero =>
      intro _
      dsimp only
      have hi : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [hi]
      have hIci : Ici (Fin.last n) = {Fin.last n} := by
        ext j; rw [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]; omega
      rw [hIci, sum_singleton, sum_singleton]
      have := hfun_eq (Fin.last n)
      omega
    | succ d ih =>
      intro hd
      dsimp only
      let j0 : Fin n := ⟨n - (d + 1), by omega⟩
      have hcast : (⟨n - (d + 1), by omega⟩ : Fin (n + 1)) = j0.castSucc := Fin.ext rfl
      have hsucc : (⟨n - d, by omega⟩ : Fin (n + 1)) = j0.succ := Fin.ext (by simp [j0]; omega)
      have hih := ih (by omega)
      dsimp only at hih
      rw [hsucc] at hih
      rw [hcast]
      have hIci : Ici j0.castSucc = insert j0.castSucc (Ici j0.succ) := by
        ext x
        rw [mem_Ici, mem_insert, mem_Ici, Fin.le_def, Fin.ext_iff, Fin.le_def,
          Fin.val_castSucc, Fin.val_succ]
        omega
      have hnm : j0.castSucc ∉ Ici j0.succ := by simp
      rw [hIci, sum_insert hnm, sum_insert hnm, hih]
      have hfe := hfun_eq j0.castSucc
      have hve := hV j0
      have hfs : hfun j0.succ = vt j0 := by simp [hfun]
      omega
  have hsum : ∀ i : Fin (n + 1), ∑ j ∈ Ici i, (a j).val = hfun i + ∑ j ∈ Ici i, (b j).val := by
    intro i
    have h1 := htail (n - i.val) (by omega)
    dsimp only at h1
    have heq : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp; omega)
    simpa [heq] using h1
  have hH : ∀ i : Fin (n + 1), pathH a b i = hfun i := by
    intro i
    unfold pathH
    have := hsum i
    omega
  have hok : pathOk a b := by
    intro i
    have hs := hsum i
    have hf := hfun_eq i
    have hve_le : ve i ≤ (b i).val := by
      refine Fin.lastCases ?_ ?_ i
      · omega
      · intro j; have := hV j; omega
    rw [hH i]
    omega
  refine ⟨hok, fun j => by rw [hH j.succ]; simp [hfun], fun i => ?_⟩
  have := hfun_eq i
  rw [hH i]
  omega

lemma splitBlocks_valid_and_sign {n : ℕ} (a b : Perm (Fin (n + 1))) (hok : pathOk a b) :
    let bs := splitBlocks a b
    ∃ hne : bs ≠ [],
      (bs.head hne).startU = true ∧
      (bs.getLast hne).endU = false ∧
      Alternating bs ∧
      (∀ blk ∈ bs, blk.valid) ∧
      bs.flatMap Block.uLabels = List.ofFn (fun i => (a i).val) ∧
      bs.flatMap Block.vLabels = List.ofFn (fun i => (b i).val) ∧
      (bs.map Block.hSum).sum = ∑ i, pathH a b i ∧
      blocksSign bs = pathS a b ∧
      (bs.flatMap Block.intU).toFinset = splitSetU a b ∧
      (bs.flatMap Block.intV).toFinset = splitSetV a b := by
  have hw := pathOk_WeakChainRel a b hok
  obtain ⟨hne, hhd, hlast, halt, hjv, hval⟩ := cutAtZeros_props true hw
  change splitBlocks a b ≠ [] at hne
  change ∀ hne' : splitBlocks a b ≠ [], ((splitBlocks a b).head hne').startU = true at hhd
  change ∀ hne' : splitBlocks a b ≠ [], ((splitBlocks a b).getLast hne').endU =
    if (pathVerts a b).length % 2 = 1 then true else !true at hlast
  change Alternating (splitBlocks a b) at halt
  change joinVerts (splitBlocks a b) = pathVerts a b at hjv
  obtain ⟨hbv, hje⟩ := hval rfl rfl
  change ∀ blk ∈ splitBlocks a b, blk.valid at hbv
  change joinEdges (splitBlocks a b) = pathEdges a b at hje
  have hlast_f : ((splitBlocks a b).getLast hne).endU = false := by
    have hlen : (pathVerts a b).length % 2 = 0 := by
      unfold pathVerts; rw [interleaveVerts_length]; omega
    have := hlast hne
    simpa [hlen] using this
  have huv := evenPos_oddPos_joinVerts hne halt
  simp only [hhd hne, ↓reduceIte] at huv
  have huL : (splitBlocks a b).flatMap Block.uLabels = List.ofFn (fun i => (a i).val) := by
    rw [← huv.1, hjv]; exact evenPos_interleaveVerts _ _
  have hvL : (splitBlocks a b).flatMap Block.vLabels = List.ofFn (fun i => (b i).val) := by
    rw [← huv.2, hjv]; exact oddPos_interleaveVerts _ _
  have hhS : ((splitBlocks a b).map Block.hSum).sum = ∑ i, pathH a b i := by
    have h1 := hSum_joinEdges hne halt hbv
    simp only [hhd hne, ↓reduceIte, hje] at h1
    rw [← h1]
    unfold pathEdges
    rw [oddPos_interleaveEdges, List.sum_ofFn, Fin.sum_univ_succ, pathH_zero, zero_add]
  have hsign : blocksSign (splitBlocks a b) = pathS a b := by
    unfold blocksSign pathS
    rw [huL, hvL, hhS, ← perm_sign_eq_listSign a, ← perm_sign_eq_listSign b]
  have hintU : ((splitBlocks a b).flatMap Block.intU).toFinset = splitSetU a b := by
    have hsp := splitVertsU_join_blocks hne halt hbv false
    simp only [Bool.false_eq_true, ↓reduceIte, hhd hne, hjv, hje] at hsp
    ext x
    rw [List.mem_toFinset, ← hsp]
    unfold pathVerts pathEdges splitSetU
    rw [mem_splitVertsU_interleave_true, mem_image]
    constructor
    · rintro (⟨_, hp, _⟩ | ⟨j, hval, hh, he⟩)
      · omega
      · refine ⟨j.succ, mem_filter.mpr ⟨mem_univ _, hh, ?_⟩, hval⟩
        omega
    · rintro ⟨i, hi, ha⟩
      obtain ⟨_, hh, hlt⟩ := mem_filter.mp hi
      revert ha hlt hh
      refine Fin.cases ?_ ?_ i
      · intro _ hh _; rw [pathH_zero] at hh; omega
      · intro j ha hh hlt; right; exact ⟨j, ha, hh, by omega⟩
  have hintV : ((splitBlocks a b).flatMap Block.intV).toFinset = splitSetV a b := by
    have hsp := splitVertsU_join_blocks hne halt hbv true
    simp only [↓reduceIte, hhd hne, Bool.not_true, hjv, hje] at hsp
    ext x
    rw [List.mem_toFinset, ← hsp]
    unfold pathVerts pathEdges splitSetV
    rw [mem_splitVertsU_interleave_false, mem_image]
    constructor
    · rintro (⟨_, _, hn⟩ | ⟨j, hval, he, hh⟩)
      · omega
      · refine ⟨j.castSucc, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hval⟩
        · rw [pathT_castSucc a b hok j]; exact hh
        · have ht := pathT_castSucc a b hok j
          have := hok j.castSucc
          rw [ht]; unfold pathT at ht; omega
    · rintro ⟨i, hi, hb⟩
      obtain ⟨_, htpos, htlt⟩ := mem_filter.mp hi
      revert hb htlt htpos
      refine Fin.lastCases ?_ ?_ i
      · intro _ htpos _; rw [pathT_last a b hok] at htpos; omega
      · intro j hb htpos htlt
        right
        have ht := pathT_castSucc a b hok j
        have := hok j.castSucc
        rw [ht] at htpos htlt
        unfold pathT at ht
        exact ⟨j, hb, by omega, by omega⟩
  exact ⟨hne, hhd hne, hlast_f, halt, hbv, huL, hvL, hhS, hsign, hintU, hintV⟩

lemma perm_of_list_perm_range {n : ℕ} {L : List ℕ} (h : L.Perm (List.range (n + 1))) :
    ∃ a : Perm (Fin (n + 1)), List.ofFn (fun i => (a i).val) = L := by
  have hlen : L.length = n + 1 := by simpa using h.length_eq
  have hnd : L.Nodup := h.nodup_iff.mpr List.nodup_range
  have hlt : ∀ i : Fin (n + 1), L[i.val]'(by omega) < n + 1 := by
    intro i
    have hmem : L[i.val]'(by omega) ∈ List.range (n + 1) :=
      h.subset (List.getElem_mem (by omega))
    exact List.mem_range.mp hmem
  let f : Fin (n + 1) → Fin (n + 1) := fun i => ⟨L[i.val]'(by omega), hlt i⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hval : L[i.val]'(by omega) = L[j.val]'(by omega) := congrArg Fin.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
  have hfbi : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  refine ⟨Equiv.ofBijective f hfbi, ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    simp [f, Equiv.ofBijective_apply]

lemma list_ofFn_perm_range {n : ℕ} (a : Perm (Fin (n + 1))) :
    (List.ofFn (fun i => (a i).val)).Perm (List.range (n + 1)) := by
  have h1 : (List.ofFn (fun i : Fin (n + 1) => i.val)) = List.range (n + 1) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rw [List.getElem_ofFn, List.getElem_range]
  rw [← h1]
  have hnd1 : (List.ofFn (fun i => (a i).val)).Nodup := by
    rw [List.nodup_ofFn]
    intro i j h
    exact a.injective (Fin.ext h)
  have hnd2 : (List.ofFn (fun i : Fin (n + 1) => i.val)).Nodup := by
    rw [h1]; exact List.nodup_range
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro x
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨a i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨a.symm i, by simp⟩

lemma list_eq_of_evenPos_oddPos {l1 l2 : List ℕ}
    (he : evenPos l1 = evenPos l2) (ho : oddPos l1 = oddPos l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp [evenPos, evenPos_cons] at he
  | cons x xs ih =>
    cases l2 with
    | nil => simp [evenPos, evenPos_cons] at he
    | cons y ys =>
      simp only [evenPos_cons, oddPos_cons, List.cons.injEq] at he ho
      exact congrArg₂ List.cons he.1 (ih ho he.2)

lemma mem_validBlocksFinset_iff {n : ℕ} {T : Finset ℕ} (hT : T ⊆ dyadicL n) {bs : List Block} :
    bs ∈ validBlocksFinset n T ↔ ValidBlocks n T bs := by
  constructor
  · intro hmem
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hmem
    obtain ⟨_, hok, hw, hTU⟩ := mem_filter.mp hp
    obtain ⟨_, hUV, _, hUsplit, hVsplit⟩ := splitSet_eq_and_W a b hok hw
    obtain ⟨hne, hhd, hlast, halt, hbv, huL, hvL, _, _, hintU, hintV⟩ :=
      splitBlocks_valid_and_sign a b hok
    have hsplit_all : WeakSplitOk T 0 (pathVerts a b) (pathEdges a b) 0 := by
      unfold pathVerts pathEdges
      rw [WeakSplitOk_interleave_iff]
      refine ⟨by omega, ?_, ?_, by omega⟩
      · intro j ⟨hh, he⟩
        have hlt : pathH a b j.succ < (a j.succ).val := by omega
        have ⟨h1, _⟩ := hUsplit j.succ ⟨hh, hlt⟩
        have hmemT : (a j.succ).val ∈ T := by
          rw [← hTU]
          exact mem_image.mpr ⟨j.succ, mem_filter.mpr ⟨mem_univ _, hh, hlt⟩, rfl⟩
        exact ⟨hmemT, by omega⟩
      · intro j ⟨he, hh⟩
        have ht := pathT_castSucc a b hok j
        have hokj := hok j.castSucc
        have htpos : 0 < pathT a b j.castSucc := by rw [ht]; exact hh
        have htlt : pathT a b j.castSucc < (b j.castSucc).val := by
          rw [ht]; unfold pathT at ht; omega
        have ⟨h1, _⟩ := hVsplit j.castSucc ⟨htpos, htlt⟩
        have hmemT : (b j.castSucc).val ∈ T := by
          rw [← hTU, hUV]
          exact mem_image.mpr ⟨j.castSucc, mem_filter.mpr ⟨mem_univ _, htpos, htlt⟩, rfl⟩
        exact ⟨hmemT, by rw [ht] at h1; unfold pathT at ht; omega⟩
    have hcut := cutAtZeros_props true (pathOk_WeakChainRel a b hok)
    have hje : joinEdges (splitBlocks a b) = pathEdges a b := (hcut.2.2.2.2.2 rfl rfl).2
    have hjv : joinVerts (splitBlocks a b) = pathVerts a b := hcut.2.2.2.2.1
    rw [← hjv, ← hje] at hsplit_all
    have hsp_blk := (WeakSplitOk_join_blocks hne hbv).mp hsplit_all
    refine ⟨hne, hhd, hlast, halt, fun blk hb => ⟨hbv blk hb, hsp_blk blk hb⟩,
      huL ▸ list_ofFn_perm_range a, hvL ▸ list_ofFn_perm_range b,
      hintU.trans hTU, hintV.trans (hUV.symm.trans hTU)⟩
  · rintro ⟨hne, hhd, hlast, halt, hbv, huP, hvP, hintU, hintV⟩
    have hvalid : ∀ b ∈ bs, b.valid := fun b hb => (hbv b hb).1
    have hsp : ∀ b ∈ bs, b.splitOk T := fun b hb => (hbv b hb).2
    obtain ⟨a, ha⟩ := perm_of_list_perm_range huP
    obtain ⟨b, hb⟩ := perm_of_list_perm_range hvP
    have huv := evenPos_oddPos_joinVerts hne halt
    simp only [hhd, ↓reduceIte] at huv
    have hvs_eq : joinVerts bs = pathVerts a b := by
      have hev : evenPos (joinVerts bs) = evenPos (pathVerts a b) := by
        rw [huv.1, ← ha]; exact (evenPos_interleaveVerts _ _).symm
      have hodd : oddPos (joinVerts bs) = oddPos (pathVerts a b) := by
        rw [huv.2, ← hb]; exact (oddPos_interleaveVerts _ _).symm
      exact list_eq_of_evenPos_oddPos hev hodd
    have hwc := join_valid_WeakChainRel hne hvalid
    have hes_len : (joinEdges bs).length = 2 * n + 1 := by
      have hw_len : ∀ prev next (vs es : List ℕ), WeakChainRel prev vs es next → vs.length = es.length + 1 := by
        intro prev next vs
        induction vs generalizing prev with
        | nil => intro _ h; simp [WeakChainRel] at h
        | cons v rest ih =>
          cases rest with
          | nil =>
            intro es h; cases es with
            | nil => simp
            | cons _ _ => simp [WeakChainRel] at h
          | cons v2 rest2 =>
            intro es h; cases es with
            | nil => simp [WeakChainRel] at h
            | cons e es => simp [ih e es h.2]
      have h1 := hw_len 0 0 _ _ hwc
      rw [hvs_eq] at h1
      unfold pathVerts at h1
      rw [interleaveVerts_length] at h1
      omega
    have hev_len : (evenPos (joinEdges bs)).length = n + 1 := by
      rw [evenPos_length, hes_len]; omega
    have hodd_len : (oddPos (joinEdges bs)).length = n := by
      rw [oddPos_length, hes_len]; omega
    let ve : Fin (n + 1) → ℕ := fun i => (evenPos (joinEdges bs))[i.val]'(by omega)
    let vt : Fin n → ℕ := fun j => (oddPos (joinEdges bs))[j.val]'(by omega)
    have hes_eq : joinEdges bs = interleaveEdges ve vt := by
      have hev : evenPos (joinEdges bs) = evenPos (interleaveEdges ve vt) := by
        have h1 : ∀ {k : ℕ} (f : Fin (k + 1) → ℕ) (g : Fin k → ℕ),
            evenPos (interleaveEdges f g) = List.ofFn f := by
          intro k
          induction k with
          | zero => intro f g; simp [interleaveEdges, evenPos, List.ofFn_succ]
          | succ k ih => intro f g; simp only [interleaveEdges, evenPos, ih, List.ofFn_succ]; rfl
        rw [h1]
        apply List.ext_getElem
        · simp [hev_len]
        · intro i hi1 hi2
          rw [List.getElem_ofFn]
      have hodd : oddPos (joinEdges bs) = oddPos (interleaveEdges ve vt) := by
        rw [oddPos_interleaveEdges]
        apply List.ext_getElem
        · simp [hodd_len]
        · intro i hi1 hi2
          rw [List.getElem_ofFn]
      exact list_eq_of_evenPos_oddPos hev hodd
    rw [hvs_eq, hes_eq] at hwc
    obtain ⟨hok, hvt, hve⟩ := WeakChainRel_implies_pathOk a b ve vt hwc
    have hpe_eq : joinEdges bs = pathEdges a b := by
      rw [hes_eq]
      unfold pathEdges
      congr 1
      · funext i; exact hve i
      · funext j; exact hvt j
    have hcut_eq : splitBlocks a b = bs := by
      unfold splitBlocks
      rw [← hvs_eq, ← hpe_eq]
      simpa [hhd] using cutAtZeros_join hne halt hvalid
    have hws := (WeakSplitOk_join_blocks hne hvalid).mpr hsp
    rw [hvs_eq, hpe_eq] at hws
    unfold pathVerts pathEdges at hws
    rw [WeakSplitOk_interleave_iff] at hws
    have hw_pow2 : ∃ e : ℕ, pathW a b = 2 ^ e := by
      have hterm : ∀ i : Fin (n + 1), ∃ e : ℕ, (a i).val.choose (pathH a b i) = 2 ^ e := by
        intro i
        by_cases h0 : pathH a b i = 0
        · exact ⟨0, by simp [h0]⟩
        · by_cases htop : pathH a b i = (a i).val
          · exact ⟨0, by simp [htop]⟩
          · have hle := (hok i).2.1
            have hhpos : 0 < pathH a b i := Nat.pos_of_ne_zero h0
            have hlt : pathH a b i < (a i).val := lt_of_le_of_ne hle htop
            revert hlt hhpos hle
            refine Fin.cases ?_ ?_ i
            · intro _ hhpos _; rw [pathH_zero] at hhpos; omega
            · intro j hle hhpos hlt
              have ⟨hmemT, h1⟩ := hws.2.1 j ⟨hhpos, by omega⟩
              have ⟨_, e, he⟩ := (mem_filter.mp (hT hmemT)).2
              refine ⟨e, ?_⟩
              rcases h1 with h1 | h1
              · rw [h1, Nat.choose_one_right, he]
              · have hsym : (a j.succ).val.choose (pathH a b j.succ) =
                    (a j.succ).val.choose 1 := by
                  rw [← Nat.choose_symm hle, h1]
                rw [hsym, Nat.choose_one_right, he]
      choose ef hef using hterm
      refine ⟨∑ i, ef i, ?_⟩
      unfold pathW
      simp_rw [hef, Finset.prod_pow_eq_pow_sum]
    have hsplit_eq : splitSetU a b = T := by
      have h1 := (splitBlocks_valid_and_sign a b hok).2.2.2.2.2.2.2.2.2.1
      rw [hcut_eq] at h1
      exact h1.symm.trans hintU
    exact mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hok, hw_pow2, hsplit_eq⟩, hcut_eq⟩

lemma splitBlocks_injOn (n : ℕ) (T : Finset ℕ) :
    Set.InjOn (fun p : Perm (Fin (n + 1)) × Perm (Fin (n + 1)) => splitBlocks p.1 p.2)
      (dyadicPairs n T : Set _) := by
  intro p1 hp1 p2 hp2 heq
  dsimp only at heq
  have hok1 := (mem_filter.mp hp1).2.1
  have hok2 := (mem_filter.mp hp2).2.1
  have hs1 := splitBlocks_valid_and_sign p1.1 p1.2 hok1
  have hs2 := splitBlocks_valid_and_sign p2.1 p2.2 hok2
  have hu : List.ofFn (fun i => (p1.1 i).val) = List.ofFn (fun i => (p2.1 i).val) := by
    rw [← hs1.2.2.2.2.2.1, heq, hs2.2.2.2.2.2.1]
  have hv : List.ofFn (fun i => (p1.2 i).val) = List.ofFn (fun i => (p2.2 i).val) := by
    rw [← hs1.2.2.2.2.2.2.1, heq, hs2.2.2.2.2.2.2.1]
  have ha : p1.1 = p2.1 := by
    ext i
    exact congrFun (List.ofFn_inj.mp hu) i
  have hb : p1.2 = p2.2 := by
    ext i
    exact congrFun (List.ofFn_inj.mp hv) i
  exact Prod.ext ha hb

lemma sum_dyadicPairs_eq_sum_validBlocks (n : ℕ) (T : Finset ℕ) :
    ∑ p ∈ dyadicPairs n T, pathS p.1 p.2 = ∑ bs ∈ validBlocksFinset n T, blocksSign bs := by
  unfold validBlocksFinset
  rw [Finset.sum_image (splitBlocks_injOn n T)]
  apply Finset.sum_congr rfl
  intro p hp
  have hok := (mem_filter.mp hp).2.1
  exact (splitBlocks_valid_and_sign p.1 p.2 hok).2.2.2.2.2.2.2.2.1.symm

end PathBlocks

/- Section 5B: Odd-block cancellation involution -/

section OddCancel

def Block.isUU (b : Block) : Bool := b.startU && b.endU
def Block.isVV (b : Block) : Bool := (!b.startU) && (!b.endU)
def Block.isUV (b : Block) : Bool := b.startU && (!b.endU)
def Block.isVU (b : Block) : Bool := (!b.startU) && b.endU

def blkU0 : Block := ⟨true, [0]⟩
def blkV0 : Block := ⟨false, [0]⟩

lemma Block.isUU_iff (b : Block) : b.isUU = true ↔ b.startU = true ∧ b.endU = true := by
  simp [Block.isUU]

lemma Block.isVV_iff (b : Block) : b.isVV = true ↔ b.startU = false ∧ b.endU = false := by
  simp [Block.isVV]

lemma Block.isUV_iff (b : Block) : b.isUV = true ↔ b.startU = true ∧ b.endU = false := by
  simp [Block.isUV]

lemma Block.isVU_iff (b : Block) : b.isVU = true ↔ b.startU = false ∧ b.endU = true := by
  simp [Block.isVU]

lemma Block.uLabels_length_of_isUU {b : Block} (h : b.isUU = true) :
    b.uLabels.length = b.vLabels.length + 1 := by
  obtain ⟨hs, he⟩ := (Block.isUU_iff b).mp h
  have hodd : b.vs.length % 2 = 1 := by
    unfold Block.endU at he
    by_contra hne
    simp [hs, hne] at he
  unfold Block.uLabels Block.vLabels
  simp only [hs, ↓reduceIte, evenPos_length, oddPos_length]
  omega

lemma Block.uLabels_length_of_isUV {b : Block} (h : b.isUV = true) :
    b.uLabels.length = b.vLabels.length ∧ b.vs.length % 2 = 0 := by
  obtain ⟨hs, he⟩ := (Block.isUV_iff b).mp h
  have heven : b.vs.length % 2 = 0 := by
    unfold Block.endU at he
    rcases Nat.mod_two_eq_zero_or_one b.vs.length with hp | hp
    · exact hp
    · simp [hs, hp] at he
  refine ⟨?_, heven⟩
  unfold Block.uLabels Block.vLabels
  simp only [hs, ↓reduceIte, evenPos_length, oddPos_length]
  omega

lemma Block.uLabels_length_of_isVU {b : Block} (h : b.isVU = true) :
    b.uLabels.length = b.vLabels.length ∧ b.vs.length % 2 = 0 := by
  obtain ⟨hs, he⟩ := (Block.isVU_iff b).mp h
  have heven : b.vs.length % 2 = 0 := by
    unfold Block.endU at he
    rcases Nat.mod_two_eq_zero_or_one b.vs.length with hp | hp
    · exact hp
    · simp [hs, hp] at he
  refine ⟨?_, heven⟩
  unfold Block.uLabels Block.vLabels
  simp only [hs, Bool.false_eq_true, ↓reduceIte, evenPos_length, oddPos_length]
  omega

lemma Block.rev_uLabels_even {b : Block} (heven : b.vs.length % 2 = 0) :
    b.rev.uLabels = b.uLabels.reverse := by
  unfold Block.uLabels Block.rev Block.endU
  have hne : b.vs.length % 2 ≠ 1 := by omega
  cases hs : b.startU <;>
    simp only [hne, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      evenPos_reverse_even heven, oddPos_reverse_even heven]

lemma Block.rev_vLabels_even {b : Block} (heven : b.vs.length % 2 = 0) :
    b.rev.vLabels = b.vLabels.reverse := by
  unfold Block.vLabels Block.rev Block.endU
  have hne : b.vs.length % 2 ≠ 1 := by omega
  cases hs : b.startU <;>
    simp only [hne, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      evenPos_reverse_even heven, oddPos_reverse_even heven]

lemma Block.isUV_rev (b : Block) : b.rev.isUV = b.isVU := by
  unfold Block.isUV Block.isVU Block.rev Block.endU
  simp only [List.length_reverse]
  cases b.startU <;> by_cases h : b.vs.length % 2 = 1 <;> simp [h]

lemma Block.isVU_rev (b : Block) : b.rev.isVU = b.isUV := by
  unfold Block.isUV Block.isVU Block.rev Block.endU
  simp only [List.length_reverse]
  cases b.startU <;> by_cases h : b.vs.length % 2 = 1 <;> simp [h]

lemma ChainRel_pos_of_prev_pos {prev next : ℕ} {vs es : List ℕ}
    (h : ChainRel prev vs es next) (hp : 0 < prev) : ∀ v ∈ vs, 0 < v := by
  induction vs generalizing prev es with
  | nil => simp [ChainRel] at h
  | cons v rest ih =>
    cases rest with
    | nil =>
      cases es with
      | nil =>
        simp only [ChainRel] at h
        intro x hx; rw [List.mem_singleton] at hx; omega
      | cons _ _ => simp [ChainRel] at h
    | cons v2 rest2 =>
      cases es with
      | nil => simp [ChainRel] at h
      | cons e es =>
        obtain ⟨he, hpe, hrest⟩ := h
        intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact ih hrest he x hx

lemma Block.valid_zero_mem {b : Block} (hv : b.valid) (h0 : 0 ∈ b.vs) : b.vs = [0] := by
  unfold Block.valid at hv
  cases hvs : b.vs with
  | nil => rw [hvs] at h0; simp at h0
  | cons v rest =>
    cases rest with
    | nil =>
      rw [hvs, List.mem_singleton] at h0
      subst h0; rfl
    | cons v2 rest2 =>
      rw [hvs] at hv h0
      cases hes : b.edges with
      | nil => rw [hes] at hv; simp [ChainRel] at hv
      | cons e es =>
        rw [hes] at hv
        obtain ⟨he, hpe, hrest⟩ := hv
        rw [List.mem_cons] at h0
        rcases h0 with rfl | h0
        · omega
        · have := ChainRel_pos_of_prev_pos hrest he 0 h0
          omega

lemma evenPos_sublist (L : List ℕ) : List.Sublist (evenPos L) L := by
  match L with
  | [] => simp [evenPos]
  | [x] => simp [evenPos]
  | x :: y :: xs =>
    simp only [evenPos]
    exact List.Sublist.cons_cons x (List.Sublist.cons y (evenPos_sublist xs))

lemma oddPos_sublist (L : List ℕ) : List.Sublist (oddPos L) L := by
  match L with
  | [] => simp [oddPos]
  | [x] => simp [oddPos]
  | x :: y :: xs =>
    simp only [oddPos]
    exact List.Sublist.cons x (List.Sublist.cons_cons y (oddPos_sublist xs))

lemma blkU0_mem_of_ValidBlocks {n : ℕ} {T : Finset ℕ} {bs : List Block}
    (hv : ValidBlocks n T bs) : blkU0 ∈ bs := by
  obtain ⟨_, _, _, _, hbv, huP, _, _, _⟩ := hv
  have h0 : 0 ∈ bs.flatMap Block.uLabels := huP.symm.subset (List.mem_range.mpr (Nat.zero_lt_succ n))
  obtain ⟨b, hb, h0u⟩ := List.mem_flatMap.mp h0
  have h0vs : 0 ∈ b.vs := by
    unfold Block.uLabels at h0u
    split_ifs at h0u
    · exact List.Sublist.subset (evenPos_sublist b.vs) h0u
    · exact List.Sublist.subset (oddPos_sublist b.vs) h0u
  have hvs := Block.valid_zero_mem (hbv b hb).1 h0vs
  have hsu : b.startU = true := by
    unfold Block.uLabels at h0u
    rw [hvs] at h0u
    cases hs : b.startU
    · simp [hs, oddPos] at h0u
    · rfl
  have hbeq : b = blkU0 := by
    cases b; simp only [blkU0, Block.mk.injEq] at hsu hvs ⊢; exact ⟨hsu, hvs⟩
  rwa [← hbeq]

lemma blkV0_mem_of_ValidBlocks {n : ℕ} {T : Finset ℕ} {bs : List Block}
    (hv : ValidBlocks n T bs) : blkV0 ∈ bs := by
  obtain ⟨_, _, _, _, hbv, _, hvP, _, _⟩ := hv
  have h0 : 0 ∈ bs.flatMap Block.vLabels := hvP.symm.subset (List.mem_range.mpr (Nat.zero_lt_succ n))
  obtain ⟨b, hb, h0v⟩ := List.mem_flatMap.mp h0
  have h0vs : 0 ∈ b.vs := by
    unfold Block.vLabels at h0v
    split_ifs at h0v
    · exact List.Sublist.subset (oddPos_sublist b.vs) h0v
    · exact List.Sublist.subset (evenPos_sublist b.vs) h0v
  have hvs := Block.valid_zero_mem (hbv b hb).1 h0vs
  have hsu : b.startU = false := by
    unfold Block.vLabels at h0v
    rw [hvs] at h0v
    cases hs : b.startU
    · rfl
    · simp [hs, oddPos] at h0v
  have hbeq : b = blkV0 := by
    cases b; simp only [blkV0, Block.mk.injEq] at hsu hvs ⊢; exact ⟨hsu, hvs⟩
  rwa [← hbeq]

lemma Alternating_append_iff {l1 l2 : List Block} :
    Alternating (l1 ++ l2) ↔
      Alternating l1 ∧ Alternating l2 ∧
      (∀ (h1 : l1 ≠ []) (h2 : l2 ≠ []), (l1.getLast h1).endU = !(l2.head h2).startU) := by
  induction l1 with
  | nil => simp [Alternating]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l2 with
      | nil => simp [Alternating]
      | cons b bs =>
        simp only [List.singleton_append, Alternating, List.getLast_singleton, List.head_cons,
          ne_eq, reduceCtorEq, not_false_eq_true, forall_const, true_and]
        tauto
    | cons a2 rest2 =>
      change Alternating (a :: a2 :: (rest2 ++ l2)) ↔ _
      simp only [Alternating]
      rw [show a2 :: (rest2 ++ l2) = (a2 :: rest2) ++ l2 from rfl, ih]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨⟨h1, h2⟩, h3, fun _ hne2 => ?_⟩
        simpa [List.getLast_cons (List.cons_ne_nil a2 rest2)] using
          h4 (List.cons_ne_nil a2 rest2) hne2
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨h1, h2, h3, fun _ hne2 => ?_⟩
        simpa [List.getLast_cons (List.cons_ne_nil a2 rest2)] using
          h4 (List.cons_ne_nil a (a2 :: rest2)) hne2

lemma Alternating_joinVerts_parity {bs : List Block} (hne : bs ≠ []) (halt : Alternating bs) :
    (bs.getLast hne).endU =
      if (joinVerts bs).length % 2 = 1 then (bs.head hne).startU else !(bs.head hne).startU := by
  induction bs with
  | nil => exact (hne rfl).elim
  | cons b bs' ih =>
    cases bs' with
    | nil =>
      simp only [List.getLast_singleton, List.head_cons, joinVerts, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Block.endU]
      rfl
    | cons b2 bs2 =>
      obtain ⟨hlink, halt2⟩ := halt
      have hih := ih (List.cons_ne_nil b2 bs2) halt2
      simp only [List.getLast_cons (List.cons_ne_nil b2 bs2), List.head_cons] at hih ⊢
      rw [hih, joinVerts_cons b (b2 :: bs2), List.length_append]
      have hb2 : b2.startU = !b.endU := by rw [hlink, Bool.not_not]
      rw [hb2, Block.endU, Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one b.vs.length with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one (joinVerts (b2 :: bs2)).length with h2 | h2 <;>
        (rw [h1, h2]; generalize b.startU = s; cases s <;> rfl)

def splitFirstUU : List Block → Option (List Block × Block × List Block)
  | [] => none
  | b :: bs =>
    if b.isUU then some ([], b, bs)
    else match splitFirstUU bs with
      | none => none
      | some (pre, a, post) => some (b :: pre, a, post)

lemma splitFirstUU_some_iff {bs pre post : List Block} {a : Block} :
    splitFirstUU bs = some (pre, a, post) ↔
      bs = pre ++ [a] ++ post ∧ a.isUU = true ∧ ∀ x ∈ pre, x.isUU = false := by
  induction bs generalizing pre a post with
  | nil =>
    simp [splitFirstUU]
  | cons b bs ih =>
    unfold splitFirstUU
    by_cases hb : b.isUU = true
    · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, hb, by simp⟩
      · rintro ⟨heq, _, hpre⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          exact ⟨rfl, heq.1, heq.2⟩
        | cons p ps =>
          simp only [List.cons_append, List.cons.injEq] at heq
          have := hpre p List.mem_cons_self
          rw [← heq.1, hb] at this
          simp at this
    · have hbf : b.isUU = false := Bool.eq_false_iff.mpr hb
      cases hrec : splitFirstUU bs with
      | none =>
        simp only [if_neg hb, reduceCtorEq, false_iff]
        rintro ⟨heq, ha, hpre⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          rw [← heq.1] at ha; exact hb ha
        | cons p ps =>
          simp only [List.cons_append, List.cons.injEq] at heq
          have h1 := (ih (pre := ps) (a := a) (post := post)).mpr
            ⟨heq.2, ha, fun x hx => hpre x (List.mem_cons_of_mem p hx)⟩
          rw [hrec] at h1
          simp at h1
      | some val =>
        rcases val with ⟨pre', a', post'⟩
        have h1 := (ih (pre := pre') (a := a') (post := post')).mp hrec
        simp only [if_neg hb, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          refine ⟨by simp [h1.1], h1.2.1, fun x hx => ?_⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hbf
          · exact h1.2.2 x hx
        · rintro ⟨heq, ha, hpre⟩
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            rw [← heq.1] at ha; exact (hb ha).elim
          | cons p ps =>
            simp only [List.cons_append, List.cons.injEq] at heq
            have h2 := (ih (pre := ps) (a := a) (post := post)).mpr
              ⟨heq.2, ha, fun x hx => hpre x (List.mem_cons_of_mem p hx)⟩
            rw [hrec] at h2
            simp only [Option.some.injEq, Prod.mk.injEq] at h2
            simp [heq.1, h2.1, h2.2.1, h2.2.2]

lemma splitFirstUU_none_iff {bs : List Block} :
    splitFirstUU bs = none ↔ bs.countP Block.isUU = 0 := by
  induction bs with
  | nil => simp [splitFirstUU]
  | cons b bs ih =>
    unfold splitFirstUU
    by_cases hb : b.isUU = true
    · simp [hb]
    · simp only [hb, List.countP_cons]
      cases hrec : splitFirstUU bs with
      | none => simpa [hrec] using ih
      | some val =>
        rcases val with ⟨pre, a, post⟩
        have := ih.not
        simp [hrec] at this ⊢
        exact this

def swapFirstTwoUU (bs : List Block) : List Block :=
  match splitFirstUU bs with
  | none => bs
  | some (pre, a1, rest) =>
    match splitFirstUU rest with
    | none => bs
    | some (mid, a2, post) => pre ++ [a2] ++ mid ++ [a1] ++ post

lemma exists_split_of_two_UU {bs : List Block} (h2 : 2 ≤ bs.countP Block.isUU) :
    ∃ pre a1 mid a2 post,
      splitFirstUU bs = some (pre, a1, mid ++ [a2] ++ post) ∧
      splitFirstUU (mid ++ [a2] ++ post) = some (mid, a2, post) ∧
      bs = pre ++ [a1] ++ mid ++ [a2] ++ post ∧
      swapFirstTwoUU bs = pre ++ [a2] ++ mid ++ [a1] ++ post ∧
      a1.isUU = true ∧ a2.isUU = true ∧
      (∀ x ∈ pre, x.isUU = false) ∧ (∀ x ∈ mid, x.isUU = false) := by
  cases h1 : splitFirstUU bs with
  | none =>
    have := splitFirstUU_none_iff.mp h1
    omega
  | some v1 =>
    rcases v1 with ⟨pre, a1, rest⟩
    obtain ⟨hbs, ha1, hpre⟩ := splitFirstUU_some_iff.mp h1
    have hrest_cnt : 1 ≤ rest.countP Block.isUU := by
      have hc : bs.countP Block.isUU =
          pre.countP Block.isUU + 1 + rest.countP Block.isUU := by
        rw [hbs]
        simp [List.countP_append, ha1]
        omega
      have hpre0 : pre.countP Block.isUU = 0 :=
        List.countP_eq_zero.mpr (fun x hx => by simp [hpre x hx])
      omega
    cases h2' : splitFirstUU rest with
    | none =>
      have := splitFirstUU_none_iff.mp h2'
      omega
    | some v2 =>
      rcases v2 with ⟨mid, a2, post⟩
      obtain ⟨hrest, ha2, hmid⟩ := splitFirstUU_some_iff.mp h2'
      refine ⟨pre, a1, mid, a2, post, ?_, ?_, ?_, ?_, ha1, ha2, hpre, hmid⟩
      · rw [hrest]
      · simpa [hrest] using h2'
      · rw [hrest] at hbs; simpa [List.append_assoc] using hbs
      · unfold swapFirstTwoUU; rw [h1]; dsimp only; rw [h2']

lemma swapFirstTwoUU_involutive {bs : List Block} (h2 : 2 ≤ bs.countP Block.isUU) :
    swapFirstTwoUU (swapFirstTwoUU bs) = bs := by
  obtain ⟨pre, a1, mid, a2, post, _, _, hbs, hsw, ha1, ha2, hpre, hmid⟩ :=
    exists_split_of_two_UU h2
  have hs1 : splitFirstUU (swapFirstTwoUU bs) = some (pre, a2, mid ++ [a1] ++ post) :=
    splitFirstUU_some_iff.mpr ⟨by simpa [List.append_assoc] using hsw, ha2, hpre⟩
  have hs2 : splitFirstUU (mid ++ [a1] ++ post) = some (mid, a1, post) :=
    splitFirstUU_some_iff.mpr ⟨rfl, ha1, hmid⟩
  let y := swapFirstTwoUU bs
  change swapFirstTwoUU y = bs
  unfold swapFirstTwoUU
  rw [show splitFirstUU y = some (pre, a2, mid ++ [a1] ++ post) from hs1]
  dsimp only
  rw [hs2, hbs]

lemma swapFirstTwoUU_ne_self {n : ℕ} {T : Finset ℕ} {bs : List Block}
    (hv : ValidBlocks n T bs) (h2 : 2 ≤ bs.countP Block.isUU) :
    swapFirstTwoUU bs ≠ bs := by
  obtain ⟨pre, a1, mid, a2, post, _, _, hbs, hsw, ha1, ha2, _, _⟩ :=
    exists_split_of_two_UU h2
  obtain ⟨_, _, _, _, _, huP, _, _, _⟩ := hv
  have hnd : (bs.flatMap Block.uLabels).Nodup := huP.nodup_iff.mpr List.nodup_range
  have hne_a : a1 ≠ a2 := by
    intro heq
    subst heq
    have h1 : a1.uLabels.length = a1.vLabels.length + 1 := Block.uLabels_length_of_isUU ha1
    have hne_u : a1.uLabels ≠ [] := by intro h; rw [h] at h1; simp at h1
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil a1.uLabels hne_u
    have hbs' : bs = pre ++ ([a1] ++ (mid ++ ([a1] ++ post))) := by
      simpa [List.append_assoc] using hbs
    rw [hbs'] at hnd
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hnd
    have hnd2 := (List.nodup_append.mp hnd).2.1
    have hnd3 := (List.nodup_append.mp hnd2).2.2
    have hmem_r : x ∈ (mid.flatMap Block.uLabels) ++ (a1.uLabels ++ post.flatMap Block.uLabels) :=
      List.mem_append_right _ (List.mem_append_left _ hx)
    exact hnd3 x hx x hmem_r rfl
  intro heq
  rw [hsw, hbs] at heq
  have heq' : pre ++ (a2 :: (mid ++ a1 :: post)) = pre ++ (a1 :: (mid ++ a2 :: post)) := by
    simpa [List.append_assoc] using heq
  have h1 := List.append_cancel_left heq'
  simp only [List.cons.injEq] at h1
  exact hne_a h1.1.symm

lemma swapFirstTwoUU_valid {n : ℕ} {T : Finset ℕ} {bs : List Block}
    (hv : ValidBlocks n T bs) (h2 : 2 ≤ bs.countP Block.isUU) :
    ValidBlocks n T (swapFirstTwoUU bs) ∧
    (swapFirstTwoUU bs).countP Block.isUU = bs.countP Block.isUU ∧
    blocksSign (swapFirstTwoUU bs) = -blocksSign bs := by
  obtain ⟨pre, a1, mid, a2, post, _, _, hbs, hsw, ha1, ha2, _, _⟩ :=
    exists_split_of_two_UU h2
  obtain ⟨hne, hhd, hlast, halt, hbv, huP, hvP, hintU, hintV⟩ := hv
  have hperm : (swapFirstTwoUU bs).Perm bs := by
    rw [hsw, hbs]
    have h1 : ([a2] ++ mid ++ [a1]).Perm ([a1] ++ mid ++ [a2]) := by
      have p1 : ([a2] ++ (mid ++ [a1])).Perm ((mid ++ [a1]) ++ [a2]) := List.perm_append_comm
      have p2 : ((mid ++ [a1]) ++ [a2]).Perm ([a1] ++ mid ++ [a2]) :=
        List.Perm.append_right [a2] (List.perm_append_comm (l₁ := mid) (l₂ := [a1]))
      simpa [List.append_assoc] using p1.trans p2
    have h2' : (pre ++ ([a2] ++ mid ++ [a1]) ++ post).Perm (pre ++ ([a1] ++ mid ++ [a2]) ++ post) :=
      (h1.append_left pre).append_right post
    simpa [List.append_assoc] using h2'
  have hne' : swapFirstTwoUU bs ≠ [] := by
    intro h; rw [h] at hperm; exact hne hperm.nil_eq.symm
  have ha1_st : a1.startU = true := ((Block.isUU_iff a1).mp ha1).1
  have ha1_en : a1.endU = true := ((Block.isUU_iff a1).mp ha1).2
  have ha2_st : a2.startU = true := ((Block.isUU_iff a2).mp ha2).1
  have ha2_en : a2.endU = true := ((Block.isUU_iff a2).mp ha2).2
  have hhd' : ((swapFirstTwoUU bs).head hne').startU = true := by
    cases pre with
    | nil => simp [hsw, ha2_st]
    | cons p ps =>
      have : (bs.head hne).startU = p.startU := by simp [hbs]
      simp [hsw, ← this, hhd]
  have hlast' : ((swapFirstTwoUU bs).getLast hne').endU = false := by
    cases hpost : post with
    | nil =>
      have : (bs.getLast hne).endU = a2.endU := by simp [hbs, hpost]
      rw [this, ha2_en] at hlast
      simp at hlast
    | cons q qs =>
      have hne_p : q :: qs ≠ [] := List.cons_ne_nil q qs
      have h1 : (bs.getLast hne).endU = ((q :: qs).getLast hne_p).endU := by
        have hbs' : bs = (pre ++ [a1] ++ mid ++ [a2]) ++ (q :: qs) := by
          simpa [hpost, List.append_assoc] using hbs
        simp [hbs']
      have h2' : ((swapFirstTwoUU bs).getLast hne').endU = ((q :: qs).getLast hne_p).endU := by
        have hsw' : swapFirstTwoUU bs = (pre ++ [a2] ++ mid ++ [a1]) ++ (q :: qs) := by
          simpa [hpost, List.append_assoc] using hsw
        simp [hsw']
      rw [h2', ← h1, hlast]
  -- Extract Alternating on parts of bs and transfer to swapFirstTwoUU bs
  have halt_bs : Alternating (pre ++ ([a1] ++ (mid ++ ([a2] ++ post)))) := by
    rw [hbs] at halt
    simpa [List.append_assoc] using halt
  obtain ⟨hA_pre, hA_r1, hL_pre⟩ := Alternating_append_iff.mp halt_bs
  obtain ⟨_, hA_r2, hL_a1⟩ := Alternating_append_iff.mp hA_r1
  obtain ⟨hA_mid, hA_r3, hL_mid⟩ := Alternating_append_iff.mp hA_r2
  obtain ⟨_, hA_post, hL_a2⟩ := Alternating_append_iff.mp hA_r3
  have hmid_ne : mid ≠ [] := by
    intro hm
    subst hm
    have h := hL_a1 (List.cons_ne_nil a1 []) (by simp)
    simp [ha1_en, ha2_st] at h
  have hmid_hd : (mid.head hmid_ne).startU = false := by
    have h := hL_a1 (List.cons_ne_nil a1 []) (by simp [hmid_ne])
    simp only [List.getLast_singleton, ha1_en, List.head_append_of_ne_nil hmid_ne] at h
    cases hs : (mid.head hmid_ne).startU <;> simp [hs] at h ⊢
  have hmid_last : (mid.getLast hmid_ne).endU = false := by
    have h := hL_mid hmid_ne (List.cons_ne_nil a2 post)
    simp [ha2_st] at h
    exact h
  have halt' : Alternating (swapFirstTwoUU bs) := by
    rw [hsw]
    have hgoal : Alternating (pre ++ ([a2] ++ (mid ++ ([a1] ++ post)))) := by
      rw [Alternating_append_iff]
      refine ⟨hA_pre, ?_, ?_⟩
      · rw [Alternating_append_iff]
        refine ⟨by simp [Alternating], ?_, ?_⟩
        · rw [Alternating_append_iff]
          refine ⟨hA_mid, ?_, ?_⟩
          · rw [Alternating_append_iff]
            refine ⟨by simp [Alternating], hA_post, fun _ hne_p => ?_⟩
            have h := hL_a2 (List.cons_ne_nil a2 []) hne_p
            simpa [ha1_en, ha2_en] using h
          · intro hm _; simpa [ha1_st, ha2_st] using hL_mid hm (List.cons_ne_nil a2 post)
        · intro _ hne_m
          have h := hL_a1 (List.cons_ne_nil a1 []) (by simp [hmid_ne])
          simpa [ha1_en, ha2_en, List.head_append_of_ne_nil hmid_ne] using h
      · intro hne_pr _
        have h := hL_pre hne_pr (List.cons_ne_nil a1 _)
        simpa [ha1_st, ha2_st] using h
    simpa [List.append_assoc] using hgoal
  have hbv' : ∀ b ∈ swapFirstTwoUU bs, b.valid ∧ b.splitOk T := fun b hb => hbv b (hperm.subset hb)
  have huP' : ((swapFirstTwoUU bs).flatMap Block.uLabels).Perm (List.range (n + 1)) :=
    (hperm.flatMap (fun x _ => List.Perm.refl (Block.uLabels x))).trans huP
  have hvP' : ((swapFirstTwoUU bs).flatMap Block.vLabels).Perm (List.range (n + 1)) :=
    (hperm.flatMap (fun x _ => List.Perm.refl (Block.vLabels x))).trans hvP
  have hintU' : ((swapFirstTwoUU bs).flatMap Block.intU).toFinset = T := by
    rw [← hintU]
    ext x
    simp only [List.mem_toFinset]
    exact (hperm.flatMap (fun b _ => List.Perm.refl (Block.intU b))).mem_iff
  have hintV' : ((swapFirstTwoUU bs).flatMap Block.intV).toFinset = T := by
    rw [← hintV]
    ext x
    simp only [List.mem_toFinset]
    exact (hperm.flatMap (fun b _ => List.Perm.refl (Block.intV b))).mem_iff
  have hvalid' : ValidBlocks n T (swapFirstTwoUU bs) :=
    ⟨hne', hhd', hlast', halt', hbv', huP', hvP', hintU', hintV'⟩
  have hcnt' : (swapFirstTwoUU bs).countP Block.isUU = bs.countP Block.isUU := hperm.countP_eq _
  -- Compute sign negation!
  have hmid_par : (joinVerts mid).length % 2 = 1 := by
    have hp := Alternating_joinVerts_parity hmid_ne hA_mid
    rw [hmid_hd, hmid_last] at hp
    by_contra hne1
    simp [hne1] at hp
  have hmid_uv_len : (mid.flatMap Block.vLabels).length = (mid.flatMap Block.uLabels).length + 1 := by
    have huv := evenPos_oddPos_joinVerts hmid_ne hA_mid
    simp only [hmid_hd, Bool.false_eq_true, ↓reduceIte] at huv
    have h1 := congrArg List.length huv.1
    have h2 := congrArg List.length huv.2
    rw [evenPos_length] at h1
    rw [oddPos_length] at h2
    omega
  have ha1_len := Block.uLabels_length_of_isUU ha1
  have ha2_len := Block.uLabels_length_of_isUU ha2
  have hndU : (bs.flatMap Block.uLabels).Nodup := huP.nodup_iff.mpr List.nodup_range
  have hndV : (bs.flatMap Block.vLabels).Nodup := hvP.nodup_iff.mpr List.nodup_range
  have hflatU_bs : bs.flatMap Block.uLabels =
      pre.flatMap Block.uLabels ++ a1.uLabels ++ mid.flatMap Block.uLabels ++
      a2.uLabels ++ post.flatMap Block.uLabels := by
    rw [hbs]; simp [List.flatMap_append, List.append_assoc]
  have hflatU_sw : (swapFirstTwoUU bs).flatMap Block.uLabels =
      pre.flatMap Block.uLabels ++ a2.uLabels ++ mid.flatMap Block.uLabels ++
      a1.uLabels ++ post.flatMap Block.uLabels := by
    rw [hsw]; simp [List.flatMap_append, List.append_assoc]
  have hflatV_bs : bs.flatMap Block.vLabels =
      pre.flatMap Block.vLabels ++ a1.vLabels ++ mid.flatMap Block.vLabels ++
      a2.vLabels ++ post.flatMap Block.vLabels := by
    rw [hbs]; simp [List.flatMap_append, List.append_assoc]
  have hflatV_sw : (swapFirstTwoUU bs).flatMap Block.vLabels =
      pre.flatMap Block.vLabels ++ a2.vLabels ++ mid.flatMap Block.vLabels ++
      a1.vLabels ++ post.flatMap Block.vLabels := by
    rw [hsw]; simp [List.flatMap_append, List.append_assoc]
  have hsU := listSign_swap_blocks (hflatU_bs ▸ hndU)
  have hsV := listSign_swap_blocks (hflatV_bs ▸ hndV)
  have hhS : ((swapFirstTwoUU bs).map Block.hSum).sum = (bs.map Block.hSum).sum :=
    (hperm.map Block.hSum).sum_eq
  have hsign : blocksSign (swapFirstTwoUU bs) = -blocksSign bs := by
    unfold blocksSign
    rw [hflatU_bs, hflatV_bs, hsU, hsV, hflatU_sw, hflatV_sw, hhS]
    have hexp :
        ((a1.uLabels.length * a2.uLabels.length +
            (a1.uLabels.length + a2.uLabels.length) * (mid.flatMap Block.uLabels).length) +
          (a1.vLabels.length * a2.vLabels.length +
            (a1.vLabels.length + a2.vLabels.length) * (mid.flatMap Block.vLabels).length)) % 2 = 1 := by
      rw [ha1_len, ha2_len, hmid_uv_len]
      have hring :
          ((a1.vLabels.length + 1) * (a2.vLabels.length + 1) +
            (a1.vLabels.length + 1 + (a2.vLabels.length + 1)) * (mid.flatMap Block.uLabels).length) +
          (a1.vLabels.length * a2.vLabels.length +
            (a1.vLabels.length + a2.vLabels.length) * ((mid.flatMap Block.uLabels).length + 1)) =
          2 * (a1.vLabels.length * a2.vLabels.length + a1.vLabels.length + a2.vLabels.length +
            (a1.vLabels.length + a2.vLabels.length + 1) * (mid.flatMap Block.uLabels).length) + 1 := by
        ring
      rw [hring]
      omega
    have hpow :
        (-1 : ℤ) ^ (a1.uLabels.length * a2.uLabels.length +
            (a1.uLabels.length + a2.uLabels.length) * (mid.flatMap Block.uLabels).length) *
        (-1 : ℤ) ^ (a1.vLabels.length * a2.vLabels.length +
            (a1.vLabels.length + a2.vLabels.length) * (mid.flatMap Block.vLabels).length) = -1 := by
      rw [← pow_add, neg_one_pow_add_mod _ 1 hexp]
      norm_num
    calc listSign (pre.flatMap Block.uLabels ++ a2.uLabels ++ mid.flatMap Block.uLabels ++
            a1.uLabels ++ post.flatMap Block.uLabels) *
          listSign (pre.flatMap Block.vLabels ++ a2.vLabels ++ mid.flatMap Block.vLabels ++
            a1.vLabels ++ post.flatMap Block.vLabels) * (-1 : ℤ) ^ (bs.map Block.hSum).sum
        = -((-1 : ℤ) *
          (listSign (pre.flatMap Block.uLabels ++ a2.uLabels ++ mid.flatMap Block.uLabels ++
            a1.uLabels ++ post.flatMap Block.uLabels) *
          listSign (pre.flatMap Block.vLabels ++ a2.vLabels ++ mid.flatMap Block.vLabels ++
            a1.vLabels ++ post.flatMap Block.vLabels) * (-1 : ℤ) ^ (bs.map Block.hSum).sum)) := by ring
      _ = -(((-1 : ℤ) ^ (a1.uLabels.length * a2.uLabels.length +
            (a1.uLabels.length + a2.uLabels.length) * (mid.flatMap Block.uLabels).length) *
          (-1 : ℤ) ^ (a1.vLabels.length * a2.vLabels.length +
            (a1.vLabels.length + a2.vLabels.length) * (mid.flatMap Block.vLabels).length)) *
          (listSign (pre.flatMap Block.uLabels ++ a2.uLabels ++ mid.flatMap Block.uLabels ++
            a1.uLabels ++ post.flatMap Block.uLabels) *
          listSign (pre.flatMap Block.vLabels ++ a2.vLabels ++ mid.flatMap Block.vLabels ++
            a1.vLabels ++ post.flatMap Block.vLabels) * (-1 : ℤ) ^ (bs.map Block.hSum).sum)) := by
          rw [hpow]
      _ = _ := by ring
  exact ⟨hvalid', hcnt', hsign⟩

lemma sum_validBlocks_eq_sum_singleUU {n : ℕ} {T : Finset ℕ} (hT : T ⊆ dyadicL n) :
    ∑ bs ∈ validBlocksFinset n T, blocksSign bs =
      ∑ bs ∈ (validBlocksFinset n T).filter (fun bs => bs.countP Block.isUU = 1), blocksSign bs := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (validBlocksFinset n T)
    (fun bs => bs.countP Block.isUU = 1) blocksSign
  rw [← hsplit]
  have hU0_UU : blkU0.isUU = true := by decide
  have hzero :
      ∑ bs ∈ (validBlocksFinset n T).filter (fun bs => ¬bs.countP Block.isUU = 1), blocksSign bs = 0 := by
    apply Finset.sum_involution (fun bs _ => swapFirstTwoUU bs)
    · intro bs hbs
      have hmem := (mem_filter.mp hbs).1
      have hne1 := (mem_filter.mp hbs).2
      have hv := (mem_validBlocksFinset_iff hT).mp hmem
      have h1 : 1 ≤ bs.countP Block.isUU := by
        have hU0 := blkU0_mem_of_ValidBlocks hv
        have := List.countP_pos_iff (p := Block.isUU).mpr ⟨blkU0, hU0, hU0_UU⟩
        omega
      have h2 : 2 ≤ bs.countP Block.isUU := by omega
      have hsign := (swapFirstTwoUU_valid hv h2).2.2
      omega
    · intro bs hbs _
      have hmem := (mem_filter.mp hbs).1
      have hne1 := (mem_filter.mp hbs).2
      have hv := (mem_validBlocksFinset_iff hT).mp hmem
      have h1 : 1 ≤ bs.countP Block.isUU := by
        have hU0 := blkU0_mem_of_ValidBlocks hv
        have := List.countP_pos_iff (p := Block.isUU).mpr ⟨blkU0, hU0, hU0_UU⟩
        omega
      exact swapFirstTwoUU_ne_self hv (by omega)
    · intro bs hbs
      have hmem := (mem_filter.mp hbs).1
      have hne1 := (mem_filter.mp hbs).2
      have hv := (mem_validBlocksFinset_iff hT).mp hmem
      have h1 : 1 ≤ bs.countP Block.isUU := by
        have hU0 := blkU0_mem_of_ValidBlocks hv
        have := List.countP_pos_iff (p := Block.isUU).mpr ⟨blkU0, hU0, hU0_UU⟩
        omega
      have hres := swapFirstTwoUU_valid hv (by omega)
      exact mem_filter.mpr ⟨(mem_validBlocksFinset_iff hT).mpr hres.1, by omega⟩
    · intro bs hbs
      have hmem := (mem_filter.mp hbs).1
      have hne1 := (mem_filter.mp hbs).2
      have hv := (mem_validBlocksFinset_iff hT).mp hmem
      have h1 : 1 ≤ bs.countP Block.isUU := by
        have hU0 := blkU0_mem_of_ValidBlocks hv
        have := List.countP_pos_iff (p := Block.isUU).mpr ⟨blkU0, hU0, hU0_UU⟩
        omega
      exact swapFirstTwoUU_involutive (by omega)
  rw [hzero, add_zero]

end OddCancel

/- Section 5C: Even-block canonical decomposition, placement multiplicity, and int01 reduction -/

section EvenReduce

lemma alternating_startU_noUU_all_isUV : ∀ (bs : List Block),
    Alternating bs → (∀ b ∈ bs, b.isUU = false) →
    (∀ hne : bs ≠ [], (bs.head hne).startU = true) →
    ∀ b ∈ bs, b.isUV = true
  | [], _, _, _, _, hb => by simp at hb
  | [b], _, hno, hhd, x, hx => by
    rw [List.mem_singleton] at hx
    rcases hx with rfl
    have hs : x.startU = true := hhd (List.cons_ne_nil x [])
    have huu : x.isUU = false := hno x List.mem_cons_self
    unfold Block.isUU at huu
    unfold Block.isUV
    cases he : x.endU <;> simp [hs, he] at huu ⊢
  | b :: b2 :: bs, halt, hno, hhd, x, hx => by
    obtain ⟨hlink, halt2⟩ := halt
    have hs : b.startU = true := hhd (List.cons_ne_nil b (b2 :: bs))
    have huu : b.isUU = false := hno b List.mem_cons_self
    have he : b.endU = false := by
      unfold Block.isUU at huu
      cases h : b.endU <;> simp [hs, h] at huu ⊢
    have huv : b.isUV = true := by simp [Block.isUV, hs, he]
    have hb2 : b2.startU = true := by
      rw [he] at hlink
      cases h : b2.startU <;> simp [h] at hlink ⊢
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact huv
    · exact alternating_startU_noUU_all_isUV (b2 :: bs) halt2
        (fun y hy => hno y (List.mem_cons_of_mem b hy))
        (fun _ => hb2) x hx

lemma alternating_startV_noUU_split : ∀ (bs : List Block) (hne : bs ≠ []),
    (bs.head hne).startU = false → (bs.getLast hne).endU = false →
    Alternating bs → (∀ b ∈ bs, b.isUU = false) →
    ∃ ls2 v ls3, bs = ls2 ++ [v] ++ ls3 ∧ v.isVV = true ∧
      (∀ b ∈ ls2, b.isVU = true) ∧ (∀ b ∈ ls3, b.isUV = true)
  | [], hne, _, _, _, _ => (hne rfl).elim
  | [b], _, hhd, hlast, _, _ => by
    simp only [List.head_cons, List.getLast_singleton] at hhd hlast
    refine ⟨[], b, [], rfl, by simp [Block.isVV, hhd, hlast], by simp, by simp⟩
  | b :: b2 :: bs, _, hhd, hlast, halt, hno => by
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b2 bs)] at hhd hlast
    obtain ⟨hlink, halt2⟩ := halt
    cases he : b.endU with
    | false =>
      have hvv : b.isVV = true := by simp [Block.isVV, hhd, he]
      have hb2 : b2.startU = true := by
        rw [he] at hlink
        cases h : b2.startU <;> simp [h] at hlink ⊢
      have hall := alternating_startU_noUU_all_isUV (b2 :: bs) halt2
        (fun y hy => hno y (List.mem_cons_of_mem b hy)) (fun _ => hb2)
      exact ⟨[], b, b2 :: bs, rfl, hvv, by simp, hall⟩
    | true =>
      have hvu : b.isVU = true := by simp [Block.isVU, hhd, he]
      have hb2 : b2.startU = false := by
        rw [he] at hlink
        cases h : b2.startU <;> simp [h] at hlink ⊢
      obtain ⟨ls2, v, ls3, heq, hvv, h2, h3⟩ :=
        alternating_startV_noUU_split (b2 :: bs) (List.cons_ne_nil b2 bs) hb2 hlast halt2
          (fun y hy => hno y (List.mem_cons_of_mem b hy))
      refine ⟨b :: ls2, v, ls3, by simp [heq], hvv, ?_, h3⟩
      intro y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hvu
      · exact h2 y hy

lemma singleUU_decomp {n : ℕ} {T : Finset ℕ} {bs : List Block}
    (hv : ValidBlocks n T bs) (hcnt : bs.countP Block.isUU = 1) :
    ∃ ls1 ls2 ls3,
      bs = ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3 ∧
      (∀ b ∈ ls1, b.isUV = true) ∧
      (∀ b ∈ ls2, b.isVU = true) ∧
      (∀ b ∈ ls3, b.isUV = true) := by
  have hU0 := blkU0_mem_of_ValidBlocks hv
  have hV0 := blkV0_mem_of_ValidBlocks hv
  obtain ⟨hne, hhd, hlast, halt, _, _, _, _, _⟩ := hv
  cases hsp : splitFirstUU bs with
  | none =>
    have := splitFirstUU_none_iff.mp hsp
    omega
  | some val =>
    rcases val with ⟨ls1, a1, rest⟩
    obtain ⟨hbs, ha1, hls1_no⟩ := splitFirstUU_some_iff.mp hsp
    have hrest_no : ∀ b ∈ rest, b.isUU = false := by
      have hc : bs.countP Block.isUU =
          ls1.countP Block.isUU + 1 + rest.countP Block.isUU := by
        rw [hbs]; simp [List.countP_append, ha1]; omega
      have h1 : ls1.countP Block.isUU = 0 :=
        List.countP_eq_zero.mpr (fun x hx => by simp [hls1_no x hx])
      have hr0 : rest.countP Block.isUU = 0 := by omega
      intro b hb
      have := List.countP_eq_zero.mp hr0 b hb
      exact Bool.eq_false_iff.mpr this
    have ha1_eq : a1 = blkU0 := by
      rw [hbs] at hU0
      simp only [List.mem_append, List.mem_singleton] at hU0
      have hU0_uu : blkU0.isUU = true := by decide
      rcases hU0 with (h | rfl) | h
      · rw [hls1_no blkU0 h] at hU0_uu; simp at hU0_uu
      · rfl
      · rw [hrest_no blkU0 h] at hU0_uu; simp at hU0_uu
    subst ha1_eq
    have halt_sp : Alternating (ls1 ++ ([blkU0] ++ rest)) := by
      rw [hbs] at halt; simpa [List.append_assoc] using halt
    obtain ⟨hA1, hAr, _⟩ := Alternating_append_iff.mp halt_sp
    obtain ⟨_, hArest, hLU0⟩ := Alternating_append_iff.mp hAr
    have hls1_uv : ∀ b ∈ ls1, b.isUV = true := by
      apply alternating_startU_noUU_all_isUV ls1 hA1 hls1_no
      intro hne1
      have : (bs.head hne).startU = (ls1.head hne1).startU := by
        have hbs' : bs = ls1 ++ ([blkU0] ++ rest) := by simpa [List.append_assoc] using hbs
        simp [hbs', List.head_append_of_ne_nil hne1]
      rw [← this, hhd]
    have hrest_ne : rest ≠ [] := by
      intro hr
      subst hr
      have : (bs.getLast hne).endU = blkU0.endU := by simp [hbs]
      rw [this] at hlast
      simp [blkU0, Block.endU] at hlast
    have hrest_hd : (rest.head hrest_ne).startU = false := by
      have h := hLU0 (List.cons_ne_nil blkU0 []) hrest_ne
      simp only [List.getLast_singleton, blkU0, Block.endU, List.length_singleton,
        Nat.one_mod, ↓reduceIte] at h
      cases hs : (rest.head hrest_ne).startU <;> simp [hs] at h ⊢
    have hrest_last : (rest.getLast hrest_ne).endU = false := by
      have : (bs.getLast hne).endU = (rest.getLast hrest_ne).endU := by
        simp [hbs, hrest_ne]
      rw [← this, hlast]
    obtain ⟨ls2, v, ls3, hrest_eq, hv_vv, hls2_vu, hls3_uv⟩ :=
      alternating_startV_noUU_split rest hrest_ne hrest_hd hrest_last hArest hrest_no
    have hv_eq : v = blkV0 := by
      rw [hbs, hrest_eq] at hV0
      simp only [List.mem_append, List.mem_singleton] at hV0
      have hV0_vv : blkV0.isVV = true := by decide
      rcases hV0 with ((h | h) | ((h | rfl) | h))
      · have := hls1_uv blkV0 h; simp [blkV0, Block.isUV, Block.endU] at this
      · simp [blkV0, blkU0] at h
      · have := hls2_vu blkV0 h; simp [blkV0, Block.isVU, Block.endU] at this
      · rfl
      · have := hls3_uv blkV0 h; simp [blkV0, Block.isUV, Block.endU] at this
    subst hv_eq
    refine ⟨ls1, ls2, ls3, ?_, hls1_uv, hls2_vu, hls3_uv⟩
    rw [hbs, hrest_eq]
    simp [List.append_assoc]

lemma split_at_blkV0_unique {ls2 ls3 ls2' ls3' : List Block}
    (h : ls2 ++ [blkV0] ++ ls3 = ls2' ++ [blkV0] ++ ls3')
    (h2 : ∀ b ∈ ls2, b.isVU = true) (h2' : ∀ b ∈ ls2', b.isVU = true) :
    ls2 = ls2' ∧ ls3 = ls3' := by
  have hV0_not_vu : blkV0.isVU = false := by decide
  induction ls2 generalizing ls2' with
  | nil =>
    cases ls2' with
    | nil => simpa using h
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := h2' b List.mem_cons_self
      rw [← h.1, hV0_not_vu] at this
      simp at this
  | cons a as ih =>
    cases ls2' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := h2 a List.mem_cons_self
      rw [h.1, hV0_not_vu] at this
      simp at this
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h_as, h_ls3⟩ := ih h.2
        (fun x hx => h2 x (List.mem_cons_of_mem a hx))
        (fun x hx => h2' x (List.mem_cons_of_mem b hx))
      exact ⟨congrArg₂ List.cons h.1 h_as, h_ls3⟩

lemma singleUU_decomp_unique {ls1 ls2 ls3 ls1' ls2' ls3' : List Block}
    (h : ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3 =
      ls1' ++ [blkU0] ++ ls2' ++ [blkV0] ++ ls3')
    (h1 : ∀ b ∈ ls1, b.isUV = true) (h2 : ∀ b ∈ ls2, b.isVU = true)
    (h1' : ∀ b ∈ ls1', b.isUV = true) (h2' : ∀ b ∈ ls2', b.isVU = true) :
    ls1 = ls1' ∧ ls2 = ls2' ∧ ls3 = ls3' := by
  have hU0_uu : blkU0.isUU = true := by decide
  have hno1 : ∀ b ∈ ls1, b.isUU = false := fun b hb => by
    have := h1 b hb; unfold Block.isUV at this; unfold Block.isUU
    cases hs : b.startU <;> cases he : b.endU <;> simp [hs, he] at this ⊢
  have hno1' : ∀ b ∈ ls1', b.isUU = false := fun b hb => by
    have := h1' b hb; unfold Block.isUV at this; unfold Block.isUU
    cases hs : b.startU <;> cases he : b.endU <;> simp [hs, he] at this ⊢
  have hs1 : splitFirstUU (ls1 ++ [blkU0] ++ (ls2 ++ [blkV0] ++ ls3)) =
      some (ls1, blkU0, ls2 ++ [blkV0] ++ ls3) :=
    splitFirstUU_some_iff.mpr ⟨rfl, hU0_uu, hno1⟩
  have hs2 : splitFirstUU (ls1' ++ [blkU0] ++ (ls2' ++ [blkV0] ++ ls3')) =
      some (ls1', blkU0, ls2' ++ [blkV0] ++ ls3') :=
    splitFirstUU_some_iff.mpr ⟨rfl, hU0_uu, hno1'⟩
  have heq_assoc : ls1 ++ [blkU0] ++ (ls2 ++ [blkV0] ++ ls3) =
      ls1' ++ [blkU0] ++ (ls2' ++ [blkV0] ++ ls3') := by
    simpa [List.append_assoc] using h
  rw [heq_assoc, hs2] at hs1
  simp only [Option.some.injEq, Prod.mk.injEq] at hs1
  obtain ⟨rfl, _, hrest⟩ := hs1
  obtain ⟨rfl, rfl⟩ := split_at_blkV0_unique hrest.symm h2 h2'
  exact ⟨rfl, rfl, rfl⟩

def evenSign (L : List Block) : ℤ :=
  listSign (L.flatMap Block.uLabels) * listSign (L.flatMap Block.vLabels) *
    (-1 : ℤ) ^ (L.map Block.hSum).sum

def revSign (b : Block) : ℤ :=
  (-1 : ℤ) ^ (b.uLabels.length + b.uLabels.sum)

lemma revSign_rev {b : Block} (heven : b.vs.length % 2 = 0) :
    revSign b.rev = revSign b := by
  unfold revSign
  rw [Block.rev_uLabels_even heven, List.length_reverse, List.sum_reverse]

lemma listSign_cons_zero (L : List ℕ) : listSign (0 :: L) = listSign L := by
  unfold listSign
  have hinv : listInv (0 :: L) = listInv L := by
    simp [listInv]
  rw [hinv]

lemma listSign_insert_zero (L1 L2 : List ℕ) (h0 : 0 ∉ L1) :
    listSign (L1 ++ 0 :: L2) = (-1 : ℤ) ^ L1.length * listSign (L1 ++ L2) := by
  have hcr : crossInv L1 (0 :: L2) = L1.length + crossInv L1 L2 := by
    induction L1 with
    | nil => simp [crossInv]
    | cons x xs ih =>
      have hx0 : 0 < x := Nat.pos_of_ne_zero fun h => h0 (h ▸ List.mem_cons_self)
      have hxs : 0 ∉ xs := fun h => h0 (List.mem_cons_of_mem x h)
      have hih := ih hxs
      simp only [crossInv, List.map_cons, List.sum_cons, List.filter_cons,
        decide_eq_true_eq.mpr hx0, ↓reduceIte, List.length_cons] at hih ⊢
      omega
  unfold listSign
  rw [← pow_add, listInv_append, listInv_append, show listInv (0 :: L2) = listInv L2 by simp [listInv],
    hcr]
  apply neg_one_pow_add_mod
  omega

lemma crossInv_perm_right (X : List ℕ) {Y Z : List ℕ} (h : Y.Perm Z) :
    crossInv X Y = crossInv X Z := by
  unfold crossInv
  congr 1
  exact List.map_congr_left fun x _ => (h.filter _).length_eq

lemma crossInv_perm_left {X Y : List ℕ} (h : X.Perm Y) (Z : List ℕ) :
    crossInv X Z = crossInv Y Z := by
  unfold crossInv
  exact (h.map _).sum_eq

lemma listSign_reverse_middle (A B C : List ℕ) (hnd : B.Nodup) :
    listSign (A ++ B.reverse ++ C) =
      (-1 : ℤ) ^ (B.length.choose 2) * listSign (A ++ B ++ C) := by
  have hp : B.reverse.Perm B := List.reverse_perm B
  have h1 : listInv (A ++ B.reverse ++ C) =
      listInv A + listInv B.reverse + listInv C + crossInv A B + crossInv A C + crossInv B C := by
    rw [List.append_assoc, listInv_append, listInv_append, crossInv_append_right,
      crossInv_perm_right A hp, crossInv_perm_left hp C]
    omega
  have h2 : listInv (A ++ B ++ C) =
      listInv A + listInv B + listInv C + crossInv A B + crossInv A C + crossInv B C := by
    rw [List.append_assoc, listInv_append, listInv_append, crossInv_append_right]
    omega
  have hrev := listInv_reverse hnd
  unfold listSign
  rw [← pow_add, h1, h2]
  apply neg_one_pow_add_mod
  omega

lemma listSign_swap_prefix {A B C : List ℕ} (hAB : List.Disjoint A B) :
    listSign (A ++ B ++ C) = (-1 : ℤ) ^ (A.length * B.length) * listSign (B ++ A ++ C) := by
  have h1 : listInv (A ++ B ++ C) = listInv (A ++ B) + listInv C + crossInv (A ++ B) C :=
    listInv_append (A ++ B) C
  have h2 : listInv (B ++ A ++ C) = listInv (B ++ A) + listInv C + crossInv (B ++ A) C :=
    listInv_append (B ++ A) C
  have hcr : crossInv (A ++ B) C = crossInv (B ++ A) C :=
    crossInv_perm_left List.perm_append_comm C
  have hsw := crossInv_add_swap hAB
  unfold listSign
  rw [← pow_add, h1, h2, listInv_append A B, listInv_append B A, hcr]
  apply neg_one_pow_add_mod
  omega

lemma evenSign_perm {L1 L2 : List Block} (hperm : L1.Perm L2)
    (heven : ∀ b ∈ L1, b.uLabels.length = b.vLabels.length)
    (hndU : (L1.flatMap Block.uLabels).Nodup) (hndV : (L1.flatMap Block.vLabels).Nodup) :
    evenSign L1 = evenSign L2 := by
  induction hperm with
  | nil => rfl
  | @cons b l1 l2 hp ih =>
    have hev' : ∀ x ∈ l1, x.uLabels.length = x.vLabels.length :=
      fun x hx => heven x (List.mem_cons_of_mem b hx)
    simp only [List.flatMap_cons, List.nodup_append] at hndU hndV
    have hih := ih hev' hndU.2.1 hndV.2.1
    have hpU : (l1.flatMap Block.uLabels).Perm (l2.flatMap Block.uLabels) :=
      hp.flatMap (fun x _ => List.Perm.refl (Block.uLabels x))
    have hpV : (l1.flatMap Block.vLabels).Perm (l2.flatMap Block.vLabels) :=
      hp.flatMap (fun x _ => List.Perm.refl (Block.vLabels x))
    have hcrU := crossInv_perm_right b.uLabels hpU
    have hcrV := crossInv_perm_right b.vLabels hpV
    unfold evenSign at hih ⊢
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, listSign,
      listInv_append, pow_add] at hih ⊢
    rw [hcrU, hcrV]
    linear_combination (-1 : ℤ) ^ (listInv b.uLabels + crossInv b.uLabels (l2.flatMap Block.uLabels)) *
      (-1 : ℤ) ^ (listInv b.vLabels + crossInv b.vLabels (l2.flatMap Block.vLabels)) *
      (-1 : ℤ) ^ b.hSum * hih
  | @swap b2 b1 l =>
    have h1 := heven b1 List.mem_cons_self
    have h2 := heven b2 (List.mem_cons_of_mem b1 List.mem_cons_self)
    simp only [List.flatMap_cons, List.nodup_append] at hndU hndV
    have hdisjU : List.Disjoint b1.uLabels b2.uLabels := fun x hx hy =>
      hndU.2.2 x hx x (List.mem_append_left _ hy) rfl
    have hdisjV : List.Disjoint b1.vLabels b2.vLabels := fun x hx hy =>
      hndV.2.2 x hx x (List.mem_append_left _ hy) rfl
    unfold evenSign
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    have hswU := listSign_swap_prefix (C := l.flatMap Block.uLabels) hdisjU
    have hswV := listSign_swap_prefix (C := l.flatMap Block.vLabels) hdisjV
    simp only [List.append_assoc] at hswU hswV
    rw [hswU, hswV, h1, h2]
    have hsq : (-1 : ℤ) ^ (b1.vLabels.length * b2.vLabels.length) *
        (-1 : ℤ) ^ (b1.vLabels.length * b2.vLabels.length) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hsum : b1.hSum + (b2.hSum + (l.map Block.hSum).sum) =
        b2.hSum + (b1.hSum + (l.map Block.hSum).sum) := by omega
    rw [hsum]
    calc ((-1 : ℤ) ^ (b1.vLabels.length * b2.vLabels.length) *
            listSign (b2.uLabels ++ (b1.uLabels ++ l.flatMap Block.uLabels))) *
          ((-1 : ℤ) ^ (b1.vLabels.length * b2.vLabels.length) *
            listSign (b2.vLabels ++ (b1.vLabels ++ l.flatMap Block.vLabels))) *
          (-1 : ℤ) ^ (b2.hSum + (b1.hSum + (l.map Block.hSum).sum))
        = ((-1 : ℤ) ^ (b1.vLabels.length * b2.vLabels.length) *
            (-1 : ℤ) ^ (b1.vLabels.length * b2.vLabels.length)) *
          (listSign (b2.uLabels ++ (b1.uLabels ++ l.flatMap Block.uLabels)) *
            listSign (b2.vLabels ++ (b1.vLabels ++ l.flatMap Block.vLabels)) *
            (-1 : ℤ) ^ (b2.hSum + (b1.hSum + (l.map Block.hSum).sum))) := by ring
      _ = _ := by rw [hsq, one_mul]
  | @trans l1 l2 l3 hp1 hp2 ih1 ih2 =>
    have hev2 : ∀ b ∈ l2, b.uLabels.length = b.vLabels.length :=
      fun b hb => heven b (hp1.symm.subset hb)
    have hndU2 : (l2.flatMap Block.uLabels).Nodup :=
      (hp1.flatMap (fun x _ => List.Perm.refl (Block.uLabels x))).nodup_iff.mp hndU
    have hndV2 : (l2.flatMap Block.vLabels).Nodup :=
      (hp1.flatMap (fun x _ => List.Perm.refl (Block.vLabels x))).nodup_iff.mp hndV
    exact (ih1 heven hndU hndV).trans (ih2 hev2 hndU2 hndV2)

lemma evenSign_rev_list (ls1 ls2 ls3 : List Block)
    (hv2 : ∀ b ∈ ls2, b.valid ∧ b.isVU = true)
    (hndU : ((ls1 ++ ls2 ++ ls3).flatMap Block.uLabels).Nodup)
    (hndV : ((ls1 ++ ls2 ++ ls3).flatMap Block.vLabels).Nodup) :
    evenSign (ls1 ++ ls2 ++ ls3) * (-1 : ℤ) ^ (ls2.flatMap Block.uLabels).length =
      evenSign (ls1 ++ ls2.map Block.rev ++ ls3) * (ls2.map (fun b => revSign b.rev)).prod := by
  induction ls2 generalizing ls1 with
  | nil => simp
  | cons b bs ih =>
    have hbv := (hv2 b List.mem_cons_self).1
    have hbvu := (hv2 b List.mem_cons_self).2
    obtain ⟨hblen, hbeven⟩ := Block.uLabels_length_of_isVU hbvu
    have hstep1 :
        evenSign (ls1 ++ (b :: bs) ++ ls3) * (-1 : ℤ) ^ b.uLabels.length =
          evenSign ((ls1 ++ [b.rev]) ++ bs ++ ls3) * revSign b.rev := by
      have hU_eq : (ls1 ++ (b :: bs) ++ ls3).flatMap Block.uLabels =
          ls1.flatMap Block.uLabels ++ b.uLabels ++ (bs ++ ls3).flatMap Block.uLabels := by
        simp [List.flatMap_append, List.append_assoc]
      have hV_eq : (ls1 ++ (b :: bs) ++ ls3).flatMap Block.vLabels =
          ls1.flatMap Block.vLabels ++ b.vLabels ++ (bs ++ ls3).flatMap Block.vLabels := by
        simp [List.flatMap_append, List.append_assoc]
      have hU_eq' : ((ls1 ++ [b.rev]) ++ bs ++ ls3).flatMap Block.uLabels =
          ls1.flatMap Block.uLabels ++ b.uLabels.reverse ++ (bs ++ ls3).flatMap Block.uLabels := by
        simp [List.flatMap_append, List.append_assoc, Block.rev_uLabels_even hbeven]
      have hV_eq' : ((ls1 ++ [b.rev]) ++ bs ++ ls3).flatMap Block.vLabels =
          ls1.flatMap Block.vLabels ++ b.vLabels.reverse ++ (bs ++ ls3).flatMap Block.vLabels := by
        simp [List.flatMap_append, List.append_assoc, Block.rev_vLabels_even hbeven]
      have hnd_bu : b.uLabels.Nodup := by
        rw [hU_eq] at hndU
        exact (List.nodup_append.mp (List.nodup_append.mp hndU).1).2.1
      have hnd_bv : b.vLabels.Nodup := by
        rw [hV_eq] at hndV
        exact (List.nodup_append.mp (List.nodup_append.mp hndV).1).2.1
      have hsU := listSign_reverse_middle (ls1.flatMap Block.uLabels) b.uLabels
        ((bs ++ ls3).flatMap Block.uLabels) hnd_bu
      have hsV := listSign_reverse_middle (ls1.flatMap Block.vLabels) b.vLabels
        ((bs ++ ls3).flatMap Block.vLabels) hnd_bv
      have hhsum := Block.hSum_add_rev hbv hbeven
      have hpow_h : (-1 : ℤ) ^ b.hSum = (-1 : ℤ) ^ b.rev.hSum * (-1 : ℤ) ^ b.uLabels.sum := by
        rw [← pow_add]
        apply neg_one_pow_add_mod
        omega
      have hsq : (-1 : ℤ) ^ (b.vLabels.length.choose 2) * (-1 : ℤ) ^ (b.vLabels.length.choose 2) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      unfold evenSign
      rw [hU_eq, hV_eq, hU_eq', hV_eq', hsU, hsV, hblen, revSign_rev hbeven]
      unfold revSign
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero, pow_add, hpow_h]
      calc listSign (ls1.flatMap Block.uLabels ++ b.uLabels ++ (bs ++ ls3).flatMap Block.uLabels) *
            listSign (ls1.flatMap Block.vLabels ++ b.vLabels ++ (bs ++ ls3).flatMap Block.vLabels) *
            ((-1 : ℤ) ^ (ls1.map Block.hSum).sum *
              ((-1 : ℤ) ^ b.rev.hSum * (-1 : ℤ) ^ b.uLabels.sum * (-1 : ℤ) ^ (bs.map Block.hSum).sum) *
              (-1 : ℤ) ^ (ls3.map Block.hSum).sum) *
            (-1 : ℤ) ^ b.vLabels.length
          = ((-1 : ℤ) ^ (b.vLabels.length.choose 2) * (-1 : ℤ) ^ (b.vLabels.length.choose 2)) *
            (listSign (ls1.flatMap Block.uLabels ++ b.uLabels ++ (bs ++ ls3).flatMap Block.uLabels) *
            listSign (ls1.flatMap Block.vLabels ++ b.vLabels ++ (bs ++ ls3).flatMap Block.vLabels) *
            ((-1 : ℤ) ^ (ls1.map Block.hSum).sum *
              ((-1 : ℤ) ^ b.rev.hSum * (-1 : ℤ) ^ b.uLabels.sum * (-1 : ℤ) ^ (bs.map Block.hSum).sum) *
              (-1 : ℤ) ^ (ls3.map Block.hSum).sum) *
            (-1 : ℤ) ^ b.vLabels.length) := by rw [hsq, one_mul]
        _ = _ := by rw [← hblen]; ring
    have hndU' : (((ls1 ++ [b.rev]) ++ bs ++ ls3).flatMap Block.uLabels).Nodup := by
      have hp : (((ls1 ++ [b.rev]) ++ bs ++ ls3).flatMap Block.uLabels).Perm
          ((ls1 ++ (b :: bs) ++ ls3).flatMap Block.uLabels) := by
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          Block.rev_uLabels_even hbeven, List.append_assoc]
        exact (List.Perm.append_left _ ((List.reverse_perm b.uLabels).append_right _))
      exact hp.nodup_iff.mpr hndU
    have hndV' : (((ls1 ++ [b.rev]) ++ bs ++ ls3).flatMap Block.vLabels).Nodup := by
      have hp : (((ls1 ++ [b.rev]) ++ bs ++ ls3).flatMap Block.vLabels).Perm
          ((ls1 ++ (b :: bs) ++ ls3).flatMap Block.vLabels) := by
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          Block.rev_vLabels_even hbeven, List.append_assoc]
        exact (List.Perm.append_left _ ((List.reverse_perm b.vLabels).append_right _))
      exact hp.nodup_iff.mpr hndV
    have hih := ih (ls1 ++ [b.rev]) (fun x hx => hv2 x (List.mem_cons_of_mem b hx)) hndU' hndV'
    simp only [List.flatMap_cons, List.length_append, pow_add, List.map_cons, List.prod_cons]
    calc evenSign (ls1 ++ (b :: bs) ++ ls3) *
          ((-1 : ℤ) ^ b.uLabels.length * (-1 : ℤ) ^ (bs.flatMap Block.uLabels).length)
        = (evenSign (ls1 ++ (b :: bs) ++ ls3) * (-1 : ℤ) ^ b.uLabels.length) *
            (-1 : ℤ) ^ (bs.flatMap Block.uLabels).length := by ring
      _ = (evenSign ((ls1 ++ [b.rev]) ++ bs ++ ls3) * revSign b.rev) *
            (-1 : ℤ) ^ (bs.flatMap Block.uLabels).length := by rw [hstep1]
      _ = (evenSign ((ls1 ++ [b.rev]) ++ bs ++ ls3) * (-1 : ℤ) ^ (bs.flatMap Block.uLabels).length) *
            revSign b.rev := by ring
      _ = (evenSign ((ls1 ++ [b.rev]) ++ bs.map Block.rev ++ ls3) *
            (bs.map (fun b => revSign b.rev)).prod) * revSign b.rev := by rw [hih]
      _ = evenSign (ls1 ++ (b.rev :: bs.map Block.rev) ++ ls3) *
            (revSign b.rev * (bs.map (fun b => revSign b.rev)).prod) := by
          simp only [List.append_assoc, List.singleton_append]; ring

lemma flatMap_uLabels_eq_vLabels_length (L : List Block)
    (h : ∀ b ∈ L, b.uLabels.length = b.vLabels.length) :
    (L.flatMap Block.uLabels).length = (L.flatMap Block.vLabels).length := by
  induction L with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append]
    rw [h b List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem b hx)]

lemma perm_rev_flatMap_uLabels (L : List Block) (h : ∀ b ∈ L, b.vs.length % 2 = 0) :
    (L.flatMap Block.uLabels).Perm ((L.map Block.rev).flatMap Block.uLabels) := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.flatMap_cons, Block.rev_uLabels_even (h b List.mem_cons_self)]
    exact (List.reverse_perm b.uLabels).symm.append (ih fun x hx => h x (List.mem_cons_of_mem b hx))

lemma perm_rev_flatMap_vLabels (L : List Block) (h : ∀ b ∈ L, b.vs.length % 2 = 0) :
    (L.flatMap Block.vLabels).Perm ((L.map Block.rev).flatMap Block.vLabels) := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.flatMap_cons, Block.rev_vLabels_even (h b List.mem_cons_self)]
    exact (List.reverse_perm b.vLabels).symm.append (ih fun x hx => h x (List.mem_cons_of_mem b hx))

lemma perm_rev_flatMap_intU (L : List Block) (h : ∀ b ∈ L, b.valid) :
    (L.flatMap Block.intU).Perm ((L.map Block.rev).flatMap Block.intU) := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.flatMap_cons, Block.rev_intU (h b List.mem_cons_self)]
    exact (List.reverse_perm b.intU).symm.append (ih fun x hx => h x (List.mem_cons_of_mem b hx))

lemma perm_rev_flatMap_intV (L : List Block) (h : ∀ b ∈ L, b.valid) :
    (L.flatMap Block.intV).Perm ((L.map Block.rev).flatMap Block.intV) := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.flatMap_cons, Block.rev_intV (h b List.mem_cons_self)]
    exact (List.reverse_perm b.intV).symm.append (ih fun x hx => h x (List.mem_cons_of_mem b hx))

lemma blocksSign_ls1_ls2_ls3 {ls1 ls2 ls3 : List Block}
    (h1 : ∀ b ∈ ls1, b.isUV = true)
    (h2 : ∀ b ∈ ls2, b.valid ∧ b.isVU = true)
    (_h3 : ∀ b ∈ ls3, b.isUV = true)
    (hndU : ((ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3).flatMap Block.uLabels).Nodup)
    (hndV : ((ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3).flatMap Block.vLabels).Nodup) :
    blocksSign (ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3) =
      evenSign (ls1 ++ ls2.map Block.rev ++ ls3) * (ls2.map (fun b => revSign b.rev)).prod := by
  have hlen1 : (ls1.flatMap Block.uLabels).length = (ls1.flatMap Block.vLabels).length :=
    flatMap_uLabels_eq_vLabels_length ls1 fun b hb => (Block.uLabels_length_of_isUV (h1 b hb)).1
  have hlen2 : (ls2.flatMap Block.uLabels).length = (ls2.flatMap Block.vLabels).length :=
    flatMap_uLabels_eq_vLabels_length ls2 fun b hb => (Block.uLabels_length_of_isVU (h2 b hb).2).1
  have hU_flat : (ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3).flatMap Block.uLabels =
      ls1.flatMap Block.uLabels ++ 0 :: (ls2 ++ ls3).flatMap Block.uLabels := by
    simp [blkU0, blkV0, Block.uLabels, evenPos, oddPos, List.flatMap_append, List.append_assoc]
  have hV_flat : (ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3).flatMap Block.vLabels =
      (ls1 ++ ls2).flatMap Block.vLabels ++ 0 :: ls3.flatMap Block.vLabels := by
    simp [blkU0, blkV0, Block.vLabels, evenPos, oddPos, List.flatMap_append, List.append_assoc]
  have h0U : 0 ∉ ls1.flatMap Block.uLabels := by
    rw [hU_flat] at hndU
    intro hm
    exact (List.nodup_append.mp hndU).2.2 0 hm 0 List.mem_cons_self rfl
  have h0V : 0 ∉ (ls1 ++ ls2).flatMap Block.vLabels := by
    rw [hV_flat] at hndV
    intro hm
    exact (List.nodup_append.mp hndV).2.2 0 hm 0 List.mem_cons_self rfl
  have hndU_no0 : ((ls1 ++ ls2 ++ ls3).flatMap Block.uLabels).Nodup := by
    rw [hU_flat] at hndU
    have h1' := List.nodup_append.mp hndU
    have h2' := List.nodup_cons.mp h1'.2.1
    have h3' : (ls1.flatMap Block.uLabels ++ (ls2 ++ ls3).flatMap Block.uLabels).Nodup :=
      List.nodup_append.mpr ⟨h1'.1, h2'.2, fun x hx y hy => h1'.2.2 x hx y (List.mem_cons_of_mem 0 hy)⟩
    simpa [List.flatMap_append, List.append_assoc] using h3'
  have hndV_no0 : ((ls1 ++ ls2 ++ ls3).flatMap Block.vLabels).Nodup := by
    rw [hV_flat] at hndV
    have h1' := List.nodup_append.mp hndV
    have h2' := List.nodup_cons.mp h1'.2.1
    have h3' : ((ls1 ++ ls2).flatMap Block.vLabels ++ ls3.flatMap Block.vLabels).Nodup :=
      List.nodup_append.mpr ⟨h1'.1, h2'.2, fun x hx y hy => h1'.2.2 x hx y (List.mem_cons_of_mem 0 hy)⟩
    simpa [List.flatMap_append, List.append_assoc] using h3'
  have hhS : ((ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3).map Block.hSum).sum =
      ((ls1 ++ ls2 ++ ls3).map Block.hSum).sum := by
    simp [blkU0, blkV0, Block.hSum, Block.edges, Block.edgesAux, evenPos, oddPos]
  have hstep : blocksSign (ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3) =
      evenSign (ls1 ++ ls2 ++ ls3) * (-1 : ℤ) ^ (ls2.flatMap Block.uLabels).length := by
    unfold blocksSign evenSign
    rw [hU_flat, hV_flat, hhS, listSign_insert_zero _ _ h0U, listSign_insert_zero _ _ h0V]
    have hU_join : ls1.flatMap Block.uLabels ++ (ls2 ++ ls3).flatMap Block.uLabels =
        (ls1 ++ ls2 ++ ls3).flatMap Block.uLabels := by
      simp [List.flatMap_append, List.append_assoc]
    have hV_join : (ls1 ++ ls2).flatMap Block.vLabels ++ ls3.flatMap Block.vLabels =
        (ls1 ++ ls2 ++ ls3).flatMap Block.vLabels := by
      simp [List.flatMap_append, List.append_assoc]
    have hlen12 : ((ls1 ++ ls2).flatMap Block.vLabels).length =
        (ls1.flatMap Block.uLabels).length + (ls2.flatMap Block.uLabels).length := by
      rw [List.flatMap_append, List.length_append, ← hlen1, ← hlen2]
    rw [hU_join, hV_join, hlen12, pow_add]
    have hsq : (-1 : ℤ) ^ (ls1.flatMap Block.uLabels).length *
        (-1 : ℤ) ^ (ls1.flatMap Block.uLabels).length = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc ((-1 : ℤ) ^ (ls1.flatMap Block.uLabels).length *
            listSign ((ls1 ++ ls2 ++ ls3).flatMap Block.uLabels)) *
          ((-1 : ℤ) ^ (ls1.flatMap Block.uLabels).length *
            (-1 : ℤ) ^ (ls2.flatMap Block.uLabels).length *
            listSign ((ls1 ++ ls2 ++ ls3).flatMap Block.vLabels)) *
          (-1 : ℤ) ^ ((ls1 ++ ls2 ++ ls3).map Block.hSum).sum
        = ((-1 : ℤ) ^ (ls1.flatMap Block.uLabels).length *
            (-1 : ℤ) ^ (ls1.flatMap Block.uLabels).length) *
          (listSign ((ls1 ++ ls2 ++ ls3).flatMap Block.uLabels) *
            listSign ((ls1 ++ ls2 ++ ls3).flatMap Block.vLabels) *
            (-1 : ℤ) ^ ((ls1 ++ ls2 ++ ls3).map Block.hSum).sum *
            (-1 : ℤ) ^ (ls2.flatMap Block.uLabels).length) := by ring
      _ = _ := by rw [hsq, one_mul]
  rw [hstep]
  exact evenSign_rev_list ls1 ls2 ls3 h2 hndU_no0 hndV_no0

def canonOf (bs : List Block) : Finset Block :=
  ((bs.filter fun b => b.isUV || b.isVU).map fun b => if b.isUV then b else b.rev).toFinset

def revSetOf (bs : List Block) : Finset Block :=
  ((bs.filter Block.isVU).map Block.rev).toFinset

def ValidCanon (n : ℕ) (T : Finset ℕ) (ℬ : Finset Block) : Prop :=
  (∀ b ∈ ℬ, b.valid ∧ b.splitOk T ∧ b.isUV = true) ∧
  (ℬ.toList.flatMap Block.uLabels).Perm ((List.range n).map (· + 1)) ∧
  (ℬ.toList.flatMap Block.vLabels).Perm ((List.range n).map (· + 1)) ∧
  (ℬ.toList.flatMap Block.intU).toFinset = T ∧
  (ℬ.toList.flatMap Block.intV).toFinset = T

noncomputable def singleUUFinset (n : ℕ) (T : Finset ℕ) : Finset (List Block) :=
  (validBlocksFinset n T).filter fun bs => bs.countP Block.isUU = 1

noncomputable def validCanonFinset (n : ℕ) (T : Finset ℕ) : Finset (Finset Block) :=
  (singleUUFinset n T).image canonOf

noncomputable def canonSign (ℬ : Finset Block) : ℤ :=
  evenSign ℬ.toList

noncomputable def canonJ (ℬ : Finset Block) : ℕ :=
  (ℬ.filter fun b => revSign b = -1).card

noncomputable def polyQ (n : ℕ) (T : Finset ℕ) : Polynomial ℤ :=
  ∑ ℬ ∈ validCanonFinset n T, Polynomial.C (canonSign ℬ) * Polynomial.X ^ canonJ ℬ

lemma canonOf_ls1_ls2_ls3 {ls1 ls2 ls3 : List Block}
    (h1 : ∀ b ∈ ls1, b.isUV = true) (h2 : ∀ b ∈ ls2, b.isVU = true)
    (h3 : ∀ b ∈ ls3, b.isUV = true) :
    canonOf (ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3) =
      (ls1 ++ ls2.map Block.rev ++ ls3).toFinset ∧
    revSetOf (ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3) =
      (ls2.map Block.rev).toFinset := by
  have hUV_not_VU : ∀ b : Block, b.isUV = true → b.isVU = false := fun b hb => by
    unfold Block.isUV at hb; unfold Block.isVU
    cases hs : b.startU <;> cases he : b.endU <;> simp [hs, he] at hb ⊢
  have hVU_not_UV : ∀ b : Block, b.isVU = true → b.isUV = false := fun b hb => by
    unfold Block.isVU at hb; unfold Block.isUV
    cases hs : b.startU <;> cases he : b.endU <;> simp [hs, he] at hb ⊢
  have hU0 : (blkU0.isUV || blkU0.isVU) = false := by decide
  have hV0 : (blkV0.isUV || blkV0.isVU) = false := by decide
  have hU0_vu : blkU0.isVU = false := by decide
  have hV0_vu : blkV0.isVU = false := by decide
  have hf1 : ls1.filter (fun b => b.isUV || b.isVU) = ls1 :=
    List.filter_eq_self.mpr fun b hb => by simp [h1 b hb]
  have hf2 : ls2.filter (fun b => b.isUV || b.isVU) = ls2 :=
    List.filter_eq_self.mpr fun b hb => by simp [h2 b hb]
  have hf3 : ls3.filter (fun b => b.isUV || b.isVU) = ls3 :=
    List.filter_eq_self.mpr fun b hb => by simp [h3 b hb]
  have hm1 : ls1.map (fun b => if b.isUV then b else b.rev) = ls1 := by
    conv_rhs => rw [← List.map_id ls1]
    exact List.map_congr_left fun b hb => by simp [h1 b hb]
  have hm2 : ls2.map (fun b => if b.isUV then b else b.rev) = ls2.map Block.rev :=
    List.map_congr_left fun b hb => by simp [hVU_not_UV b (h2 b hb)]
  have hm3 : ls3.map (fun b => if b.isUV then b else b.rev) = ls3 := by
    conv_rhs => rw [← List.map_id ls3]
    exact List.map_congr_left fun b hb => by simp [h3 b hb]
  have hv1 : ls1.filter Block.isVU = [] :=
    List.filter_eq_nil_iff.mpr fun b hb => by simp [hUV_not_VU b (h1 b hb)]
  have hv2 : ls2.filter Block.isVU = ls2 :=
    List.filter_eq_self.mpr fun b hb => h2 b hb
  have hv3 : ls3.filter Block.isVU = [] :=
    List.filter_eq_nil_iff.mpr fun b hb => by simp [hUV_not_VU b (h3 b hb)]
  constructor
  · unfold canonOf
    simp only [List.filter_append, List.filter_cons, List.filter_nil, hU0, hV0, hf1, hf2, hf3,
      Bool.false_eq_true, ↓reduceIte, List.append_nil, List.map_append,
      hm1, hm2, hm3]
  · unfold revSetOf
    simp only [List.filter_append, List.filter_cons, List.filter_nil, hU0_vu, hV0_vu, hv1, hv2, hv3,
      Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append]

lemma Block.uLabels_ne_nil_of_isUV {b : Block} (hv : b.valid) (huv : b.isUV = true) :
    b.uLabels ≠ [] := by
  have hne := Block.vs_ne_nil hv
  obtain ⟨_, heven⟩ := Block.uLabels_length_of_isUV huv
  have hs : b.startU = true := ((Block.isUV_iff b).mp huv).1
  have hlen : 2 ≤ b.vs.length := by
    cases h : b.vs with
    | nil => exact (hne h).elim
    | cons _ rest =>
      rw [h] at heven
      cases rest with
      | nil => simp at heven
      | cons _ _ => simp
  intro h
  have := congrArg List.length h
  unfold Block.uLabels at this
  simp only [hs, ↓reduceIte, evenPos_length, List.length_nil] at this
  omega

lemma Block.uLabels_eq_cons_intU_aux : ∀ (prev : ℕ) (vs es : List ℕ),
    ChainRel prev vs es 0 → vs.length % 2 = 0 →
    (prev = 0 → ∃ v0, evenPos vs = v0 :: splitVertsU true 0 vs es 0) ∧
    (0 < prev → evenPos vs = splitVertsU true prev vs es 0)
  | _, [], _, h, _ => by simp [ChainRel] at h
  | _, [_], _, _, hlen => by simp at hlen
  | prev, [v1, v2], es, h, _ => by
    cases es with
    | nil => simp [ChainRel] at h
    | cons e es =>
      cases es with
      | nil =>
        obtain ⟨he, _, _⟩ := h
        constructor
        · intro _; exact ⟨v1, by simp [evenPos, splitVertsU]⟩
        · intro hp; simp [evenPos, splitVertsU, hp, he]
      | cons _ _ => simp [ChainRel] at h
  | prev, v1 :: v2 :: v3 :: rest, es, h, hlen => by
    cases es with
    | nil => simp [ChainRel] at h
    | cons e1 es1 =>
      cases es1 with
      | nil => simp [ChainRel] at h
      | cons e2 es2 =>
        obtain ⟨he1, _, he2, _, hrest⟩ := h
        have hlen' : (v3 :: rest).length % 2 = 0 := by simp at hlen ⊢; omega
        have ih := (Block.uLabels_eq_cons_intU_aux e2 (v3 :: rest) es2 hrest hlen').2 he2
        constructor
        · intro _
          refine ⟨v1, ?_⟩
          simp only [evenPos, splitVertsU, Bool.not_true, Bool.false_eq_true, false_and,
            ↓reduceIte, lt_self_iff_false, List.nil_append, Bool.not_false]
          exact congrArg (v1 :: ·) ih
        · intro hp
          simp only [evenPos, splitVertsU, hp, he1, and_self, ↓reduceIte, Bool.not_true,
            Bool.false_eq_true, false_and, List.nil_append, Bool.not_false, List.singleton_append]
          exact congrArg (v1 :: ·) ih

lemma Block.uLabels_length_eq_intU_add_one {b : Block} (hv : b.valid) (huv : b.isUV = true) :
    b.uLabels.length = b.intU.length + 1 := by
  have hs : b.startU = true := ((Block.isUV_iff b).mp huv).1
  obtain ⟨_, heven⟩ := Block.uLabels_length_of_isUV huv
  obtain ⟨v0, hv0⟩ := (Block.uLabels_eq_cons_intU_aux 0 b.vs b.edges hv heven).1 rfl
  unfold Block.uLabels Block.intU
  simp only [hs, ↓reduceIte]
  rw [hv0]
  simp

lemma perm_range_succ_iff (n : ℕ) (L : List ℕ) :
    (0 :: L).Perm (List.range (n + 1)) ↔ L.Perm ((List.range n).map (· + 1)) := by
  rw [List.range_succ_eq_map]
  exact List.perm_cons 0

lemma ValidCanon_card {n : ℕ} {T : Finset ℕ} {ℬ : Finset Block} (hC : ValidCanon n T ℬ) :
    ℬ.card + T.card = n := by
  obtain ⟨hblk, huP, _, hintU, _⟩ := hC
  have hndU : (ℬ.toList.flatMap Block.uLabels).Nodup :=
    huP.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
  have hnd_intU : (ℬ.toList.flatMap Block.intU).Nodup := by
    have hsub : List.Sublist (ℬ.toList.flatMap Block.intU) (ℬ.toList.flatMap Block.uLabels) := by
      have hsub_b : ∀ b ∈ ℬ.toList, List.Sublist b.intU b.uLabels := by
        intro b hb
        have hb' := hblk b (Finset.mem_toList.mp hb)
        have hs : b.startU = true := ((Block.isUV_iff b).mp hb'.2.2).1
        obtain ⟨_, heven⟩ := Block.uLabels_length_of_isUV hb'.2.2
        obtain ⟨v0, hv0⟩ := (Block.uLabels_eq_cons_intU_aux 0 b.vs b.edges hb'.1 heven).1 rfl
        unfold Block.uLabels Block.intU
        simp only [hs, ↓reduceIte, hv0]
        exact List.Sublist.cons v0 (List.Sublist.refl _)
      have hgen : ∀ (L : List Block), (∀ b ∈ L, List.Sublist b.intU b.uLabels) →
          List.Sublist (L.flatMap Block.intU) (L.flatMap Block.uLabels) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons x xs ih =>
          intro h
          simp only [List.flatMap_cons]
          exact (h x List.mem_cons_self).append (ih fun y hy => h y (List.mem_cons_of_mem x hy))
      exact hgen ℬ.toList hsub_b
    exact hndU.sublist hsub
  have hT_len : (ℬ.toList.flatMap Block.intU).length = T.card := by
    rw [← hintU, List.toFinset_card_of_nodup hnd_intU]
  have hn_len : (ℬ.toList.flatMap Block.uLabels).length = n := by
    simpa using huP.length_eq
  have hsum : ∀ (L : List Block), (∀ b ∈ L, b.valid ∧ b.isUV = true) →
      (L.flatMap Block.uLabels).length = L.length + (L.flatMap Block.intU).length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h
      have hx := h x List.mem_cons_self
      have h1 := Block.uLabels_length_eq_intU_add_one hx.1 hx.2
      have h2 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have htot := hsum ℬ.toList fun b hb => ⟨(hblk b (Finset.mem_toList.mp hb)).1, (hblk b (Finset.mem_toList.mp hb)).2.2⟩
  rw [Finset.length_toList] at htot
  omega

lemma singleUU_build_valid {n : ℕ} {T : Finset ℕ}
    {ls1 ls2 ls3 : List Block}
    (h1 : ∀ b ∈ ls1, b.valid ∧ b.splitOk T ∧ b.isUV = true)
    (h2 : ∀ b ∈ ls2, b.valid ∧ b.splitOk T ∧ b.isVU = true)
    (h3 : ∀ b ∈ ls3, b.valid ∧ b.splitOk T ∧ b.isUV = true)
    (huP : ((ls1 ++ ls2.map Block.rev ++ ls3).flatMap Block.uLabels).Perm ((List.range n).map (· + 1)))
    (hvP : ((ls1 ++ ls2.map Block.rev ++ ls3).flatMap Block.vLabels).Perm ((List.range n).map (· + 1)))
    (hintU : ((ls1 ++ ls2.map Block.rev ++ ls3).flatMap Block.intU).toFinset = T)
    (hintV : ((ls1 ++ ls2.map Block.rev ++ ls3).flatMap Block.intV).toFinset = T) :
    let bs := ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3
    ValidBlocks n T bs ∧ bs.countP Block.isUU = 1 := by
  intro bs
  have hne : bs ≠ [] := by
    intro h; have := congrArg List.length h; simp [bs] at this
  have hhd : (bs.head hne).startU = true := by
    cases ls1 with
    | nil => simp [bs, blkU0]
    | cons b _ =>
      have := ((Block.isUV_iff b).mp (h1 b List.mem_cons_self).2.2).1
      simp [bs, this]
  have hlast : (bs.getLast hne).endU = false := by
    cases hls3 : ls3 with
    | nil =>
      simp [bs, hls3, blkV0, Block.endU]
    | cons c cs =>
      have hne3 : c :: cs ≠ [] := List.cons_ne_nil c cs
      have hmem : (c :: cs).getLast hne3 ∈ ls3 := by rw [hls3]; exact List.getLast_mem hne3
      have := ((Block.isUV_iff _).mp (h3 _ hmem).2.2).2
      have hbs' : bs = (ls1 ++ [blkU0] ++ ls2 ++ [blkV0]) ++ (c :: cs) := by
        simp [bs, hls3, List.append_assoc]
      simpa [hbs'] using this
  have halt_uv : ∀ (L : List Block), (∀ b ∈ L, b.isUV = true) → Alternating L := by
    intro L
    induction L with
    | nil => intro _; trivial
    | cons a rest ih =>
      intro hL
      cases rest with
      | nil => trivial
      | cons b bs' =>
        have ha := (Block.isUV_iff a).mp (hL a List.mem_cons_self)
        have hb := (Block.isUV_iff b).mp (hL b (List.mem_cons_of_mem a List.mem_cons_self))
        exact ⟨by simp [ha.2, hb.1], ih fun x hx => hL x (List.mem_cons_of_mem a hx)⟩
  have halt_vu : ∀ (L : List Block), (∀ b ∈ L, b.isVU = true) → Alternating L := by
    intro L
    induction L with
    | nil => intro _; trivial
    | cons a rest ih =>
      intro hL
      cases rest with
      | nil => trivial
      | cons b bs' =>
        have ha := (Block.isVU_iff a).mp (hL a List.mem_cons_self)
        have hb := (Block.isVU_iff b).mp (hL b (List.mem_cons_of_mem a List.mem_cons_self))
        exact ⟨by simp [ha.2, hb.1], ih fun x hx => hL x (List.mem_cons_of_mem a hx)⟩
  have halt : Alternating bs := by
    have hbs' : bs = ls1 ++ ([blkU0] ++ (ls2 ++ ([blkV0] ++ ls3))) := by
      simp [bs, List.append_assoc]
    rw [hbs', Alternating_append_iff]
    refine ⟨halt_uv ls1 (fun b hb => (h1 b hb).2.2), ?_, ?_⟩
    · rw [Alternating_append_iff]
      refine ⟨trivial, ?_, ?_⟩
      · rw [Alternating_append_iff]
        refine ⟨halt_vu ls2 (fun b hb => (h2 b hb).2.2), ?_, ?_⟩
        · rw [Alternating_append_iff]
          refine ⟨trivial, halt_uv ls3 (fun b hb => (h3 b hb).2.2), fun _ hne3 => ?_⟩
          have := ((Block.isUV_iff _).mp (h3 _ (List.head_mem hne3)).2.2).1
          simp [blkV0, Block.endU, this]
        · intro hne2 _
          have := ((Block.isVU_iff _).mp (h2 _ (List.getLast_mem hne2)).2.2).2
          simp [blkV0, this]
      · intro _ _
        cases ls2 with
        | nil => simp [blkU0, blkV0, Block.endU]
        | cons b _ =>
          have := ((Block.isVU_iff b).mp (h2 b List.mem_cons_self).2.2).1
          simp [blkU0, Block.endU, this]
    · intro hne1 _
      have := ((Block.isUV_iff _).mp (h1 _ (List.getLast_mem hne1)).2.2).2
      simp [blkU0, this]
  have hU0_val : blkU0.valid ∧ blkU0.splitOk T := by
    refine ⟨by simp [Block.valid, blkU0, Block.edges, Block.edgesAux, ChainRel],
      by simp [Block.splitOk, blkU0, Block.edges, Block.edgesAux, WeakSplitOk]⟩
  have hV0_val : blkV0.valid ∧ blkV0.splitOk T := by
    refine ⟨by simp [Block.valid, blkV0, Block.edges, Block.edgesAux, ChainRel],
      by simp [Block.splitOk, blkV0, Block.edges, Block.edgesAux, WeakSplitOk]⟩
  have hbv : ∀ b ∈ bs, b.valid ∧ b.splitOk T := by
    intro b hb
    simp only [bs, List.mem_append, List.mem_singleton] at hb
    rcases hb with (((h | rfl) | h) | rfl) | h
    · exact ⟨(h1 b h).1, (h1 b h).2.1⟩
    · exact hU0_val
    · exact ⟨(h2 b h).1, (h2 b h).2.1⟩
    · exact hV0_val
    · exact ⟨(h3 b h).1, (h3 b h).2.1⟩
  have hperm_revU : (ls2.flatMap Block.uLabels).Perm ((ls2.map Block.rev).flatMap Block.uLabels) :=
    perm_rev_flatMap_uLabels ls2 fun b hb => (Block.uLabels_length_of_isVU (h2 b hb).2.2).2
  have hperm_revV : (ls2.flatMap Block.vLabels).Perm ((ls2.map Block.rev).flatMap Block.vLabels) :=
    perm_rev_flatMap_vLabels ls2 fun b hb => (Block.uLabels_length_of_isVU (h2 b hb).2.2).2
  have hperm_revIU : (ls2.flatMap Block.intU).Perm ((ls2.map Block.rev).flatMap Block.intU) :=
    perm_rev_flatMap_intU ls2 fun b hb => (h2 b hb).1
  have hperm_revIV : (ls2.flatMap Block.intV).Perm ((ls2.map Block.rev).flatMap Block.intV) :=
    perm_rev_flatMap_intV ls2 fun b hb => (h2 b hb).1
  have huP' : (bs.flatMap Block.uLabels).Perm (List.range (n + 1)) := by
    have hflat : bs.flatMap Block.uLabels =
        ls1.flatMap Block.uLabels ++ 0 :: (ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels) := by
      simp [bs, blkU0, blkV0, Block.uLabels, evenPos, oddPos, List.flatMap_append, List.append_assoc]
    rw [hflat]
    have p1 : (ls1.flatMap Block.uLabels ++ 0 :: (ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels)).Perm
        (0 :: (ls1.flatMap Block.uLabels ++ ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels)) := by
      simp [List.append_assoc]
    have p2 : (ls1.flatMap Block.uLabels ++ ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels).Perm
        ((ls1 ++ ls2.map Block.rev ++ ls3).flatMap Block.uLabels) := by
      simp only [List.flatMap_append]
      exact ((List.Perm.refl _).append hperm_revU).append (List.Perm.refl _)
    exact p1.trans ((perm_range_succ_iff n _).mpr (p2.trans huP))
  have hvP' : (bs.flatMap Block.vLabels).Perm (List.range (n + 1)) := by
    have hflat : bs.flatMap Block.vLabels =
        (ls1.flatMap Block.vLabels ++ ls2.flatMap Block.vLabels) ++ 0 :: ls3.flatMap Block.vLabels := by
      simp [bs, blkU0, blkV0, Block.vLabels, evenPos, oddPos, List.flatMap_append, List.append_assoc]
    rw [hflat]
    have p1 : ((ls1.flatMap Block.vLabels ++ ls2.flatMap Block.vLabels) ++ 0 :: ls3.flatMap Block.vLabels).Perm
        (0 :: (ls1.flatMap Block.vLabels ++ ls2.flatMap Block.vLabels ++ ls3.flatMap Block.vLabels)) :=
      List.perm_middle
    have p2 : (ls1.flatMap Block.vLabels ++ ls2.flatMap Block.vLabels ++ ls3.flatMap Block.vLabels).Perm
        ((ls1 ++ ls2.map Block.rev ++ ls3).flatMap Block.vLabels) := by
      simp only [List.flatMap_append]
      exact ((List.Perm.refl _).append hperm_revV).append (List.Perm.refl _)
    exact p1.trans ((perm_range_succ_iff n _).mpr (p2.trans hvP))
  have hintU' : (bs.flatMap Block.intU).toFinset = T := by
    rw [← hintU]
    ext x
    simp only [List.mem_toFinset, bs, blkU0, blkV0, Block.intU, Block.edges, Block.edgesAux,
      splitVertsU, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append]
    have := hperm_revIU.mem_iff (a := x)
    tauto
  have hintV' : (bs.flatMap Block.intV).toFinset = T := by
    rw [← hintV]
    ext x
    simp only [List.mem_toFinset, bs, blkU0, blkV0, Block.intV, Block.edges, Block.edgesAux,
      splitVertsU, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append]
    have := hperm_revIV.mem_iff (a := x)
    tauto
  have hcnt : bs.countP Block.isUU = 1 := by
    have hc1 : ls1.countP Block.isUU = 0 := List.countP_eq_zero.mpr fun b hb => by
      have := (h1 b hb).2.2; unfold Block.isUV at this; unfold Block.isUU
      cases hs : b.startU <;> cases he : b.endU <;> simp [hs, he] at this ⊢
    have hc2 : ls2.countP Block.isUU = 0 := List.countP_eq_zero.mpr fun b hb => by
      have := (h2 b hb).2.2; unfold Block.isVU at this; unfold Block.isUU
      cases hs : b.startU <;> cases he : b.endU <;> simp [hs, he] at this ⊢
    have hc3 : ls3.countP Block.isUU = 0 := List.countP_eq_zero.mpr fun b hb => by
      have := (h3 b hb).2.2; unfold Block.isUV at this; unfold Block.isUU
      cases hs : b.startU <;> cases he : b.endU <;> simp [hs, he] at this ⊢
    have hU0_uu : blkU0.isUU = true := by decide
    have hV0_uu : blkV0.isUU = false := by decide
    simp [bs, List.countP_append, hc1, hc2, hc3, hU0_uu, hV0_uu]
  exact ⟨⟨hne, hhd, hlast, halt, hbv, huP', hvP', hintU', hintV'⟩, hcnt⟩

lemma mem_validCanonFinset_iff {n : ℕ} {T : Finset ℕ} (hT : T ⊆ dyadicL n) {ℬ : Finset Block} :
    ℬ ∈ validCanonFinset n T ↔ ValidCanon n T ℬ := by
  constructor
  · intro hmem
    obtain ⟨bs, hbs, rfl⟩ := mem_image.mp hmem
    obtain ⟨hbs_v, hcnt⟩ := mem_filter.mp hbs
    have hv := (mem_validBlocksFinset_iff hT).mp hbs_v
    obtain ⟨ls1, ls2, ls3, hbs_eq, h1, h2, h3⟩ := singleUU_decomp hv hcnt
    obtain ⟨_, _, _, _, hbv, huP, hvP, hintU, hintV⟩ := hv
    have hcanon := (canonOf_ls1_ls2_ls3 h1 h2 h3).1
    rw [hbs_eq, hcanon]
    let L := ls1 ++ ls2.map Block.rev ++ ls3
    have hL_blk : ∀ b ∈ L, b.valid ∧ b.splitOk T ∧ b.isUV = true := by
      intro b hb
      simp only [L, List.mem_append, List.mem_map] at hb
      rcases hb with (hb | ⟨b0, hb0, rfl⟩) | hb
      · have hmem_bs : b ∈ bs := by rw [hbs_eq]; simp [hb]
        exact ⟨(hbv b hmem_bs).1, (hbv b hmem_bs).2, h1 b hb⟩
      · have hmem_bs : b0 ∈ bs := by rw [hbs_eq]; simp [hb0]
        have hbv0 := hbv b0 hmem_bs
        exact ⟨Block.rev_valid hbv0.1, Block.rev_splitOk hbv0.1 hbv0.2,
          by rw [Block.isUV_rev]; exact h2 b0 hb0⟩
      · have hmem_bs : b ∈ bs := by rw [hbs_eq]; simp [hb]
        exact ⟨(hbv b hmem_bs).1, (hbv b hmem_bs).2, h3 b hb⟩
    have hperm_revU : (ls2.flatMap Block.uLabels).Perm ((ls2.map Block.rev).flatMap Block.uLabels) :=
      perm_rev_flatMap_uLabels ls2 fun b hb => (Block.uLabels_length_of_isVU (h2 b hb)).2
    have hperm_revV : (ls2.flatMap Block.vLabels).Perm ((ls2.map Block.rev).flatMap Block.vLabels) :=
      perm_rev_flatMap_vLabels ls2 fun b hb => (Block.uLabels_length_of_isVU (h2 b hb)).2
    have hperm_revIU : (ls2.flatMap Block.intU).Perm ((ls2.map Block.rev).flatMap Block.intU) :=
      perm_rev_flatMap_intU ls2 fun b hb => (hbv b (by rw [hbs_eq]; simp [hb])).1
    have hperm_revIV : (ls2.flatMap Block.intV).Perm ((ls2.map Block.rev).flatMap Block.intV) :=
      perm_rev_flatMap_intV ls2 fun b hb => (hbv b (by rw [hbs_eq]; simp [hb])).1
    have hLU_perm : (L.flatMap Block.uLabels).Perm ((List.range n).map (· + 1)) := by
      rw [← perm_range_succ_iff]
      have hflat : bs.flatMap Block.uLabels =
          ls1.flatMap Block.uLabels ++ 0 :: (ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels) := by
        rw [hbs_eq]
        simp [blkU0, blkV0, Block.uLabels, evenPos, oddPos, List.flatMap_append, List.append_assoc]
      rw [hflat] at huP
      have p1 : (0 :: (ls1.flatMap Block.uLabels ++ ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels)).Perm
          (ls1.flatMap Block.uLabels ++ 0 :: (ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels)) := by
        simpa [List.append_assoc] using List.perm_middle.symm
      have p2 : (L.flatMap Block.uLabels).Perm
          (ls1.flatMap Block.uLabels ++ ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels) := by
        simp only [L, List.flatMap_append]
        exact ((List.Perm.refl _).append hperm_revU.symm).append (List.Perm.refl _)
      exact ((p2.cons 0).trans p1).trans huP
    have hLV_perm : (L.flatMap Block.vLabels).Perm ((List.range n).map (· + 1)) := by
      rw [← perm_range_succ_iff]
      have hflat : bs.flatMap Block.vLabels =
          (ls1.flatMap Block.vLabels ++ ls2.flatMap Block.vLabels) ++ 0 :: ls3.flatMap Block.vLabels := by
        rw [hbs_eq]
        simp [blkU0, blkV0, Block.vLabels, evenPos, oddPos, List.flatMap_append, List.append_assoc]
      rw [hflat] at hvP
      have p1 : (0 :: (ls1.flatMap Block.vLabels ++ ls2.flatMap Block.vLabels ++ ls3.flatMap Block.vLabels)).Perm
          ((ls1.flatMap Block.vLabels ++ ls2.flatMap Block.vLabels) ++ 0 :: ls3.flatMap Block.vLabels) :=
        List.perm_middle.symm
      have p2 : (L.flatMap Block.vLabels).Perm
          (ls1.flatMap Block.vLabels ++ ls2.flatMap Block.vLabels ++ ls3.flatMap Block.vLabels) := by
        simp only [L, List.flatMap_append]
        exact ((List.Perm.refl _).append hperm_revV.symm).append (List.Perm.refl _)
      exact ((p2.cons 0).trans p1).trans hvP
    have hL_nd : L.Nodup := by
      have hndU : (L.flatMap Block.uLabels).Nodup :=
        hLU_perm.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
      have hgen : ∀ (M : List Block), (∀ b ∈ M, b.uLabels ≠ []) →
          (M.flatMap Block.uLabels).Nodup → M.Nodup := by
        intro M
        induction M with
        | nil => intro _ _; exact List.nodup_nil
        | cons x xs ih =>
          intro hneM hndM
          simp only [List.flatMap_cons, List.nodup_append] at hndM
          rw [List.nodup_cons]
          refine ⟨?_, ih (fun y hy => hneM y (List.mem_cons_of_mem x hy)) hndM.2.1⟩
          intro hmem
          obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil x.uLabels (hneM x List.mem_cons_self)
          exact hndM.2.2 u hu u (List.mem_flatMap.mpr ⟨x, hmem, hu⟩) rfl
      exact hgen L (fun b hb => Block.uLabels_ne_nil_of_isUV (hL_blk b hb).1 (hL_blk b hb).2.2) hndU
    have htoList_perm : L.toFinset.toList.Perm L := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hL_nd]
      intro b; simp
    refine ⟨fun b hb => hL_blk b (List.mem_toFinset.mp hb),
      (htoList_perm.flatMap fun x _ => List.Perm.refl x.uLabels).trans hLU_perm,
      (htoList_perm.flatMap fun x _ => List.Perm.refl x.vLabels).trans hLV_perm, ?_, ?_⟩
    · rw [← hintU, hbs_eq]
      ext x
      simp only [List.mem_toFinset]
      rw [(htoList_perm.flatMap fun b _ => List.Perm.refl b.intU).mem_iff]
      simp only [L, blkU0, blkV0, Block.intU, Block.edges, Block.edgesAux, splitVertsU,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append]
      have := hperm_revIU.mem_iff (a := x)
      tauto
    · rw [← hintV, hbs_eq]
      ext x
      simp only [List.mem_toFinset]
      rw [(htoList_perm.flatMap fun b _ => List.Perm.refl b.intV).mem_iff]
      simp only [L, blkU0, blkV0, Block.intV, Block.edges, Block.edgesAux, splitVertsU,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append]
      have := hperm_revIV.mem_iff (a := x)
      tauto
  · intro hC
    obtain ⟨hblk, huP, hvP, hintU, hintV⟩ := hC
    have hbuilt := singleUU_build_valid (n := n) (T := T)
      (ls1 := ℬ.toList) (ls2 := []) (ls3 := [])
      (fun b hb => hblk b (Finset.mem_toList.mp hb)) (by simp) (by simp)
      (by simpa using huP) (by simpa using hvP) (by simpa using hintU) (by simpa using hintV)
    have hmem_s : (ℬ.toList ++ [blkU0] ++ [] ++ [blkV0] ++ []) ∈ singleUUFinset n T :=
      mem_filter.mpr ⟨(mem_validBlocksFinset_iff hT).mpr hbuilt.1, hbuilt.2⟩
    have hcan : canonOf (ℬ.toList ++ [blkU0] ++ [] ++ [blkV0] ++ []) = ℬ := by
      rw [(canonOf_ls1_ls2_ls3 (fun b hb => (hblk b (Finset.mem_toList.mp hb)).2.2)
        (by simp) (by simp)).1]
      simp
    exact mem_image.mpr ⟨_, hmem_s, hcan⟩

lemma fiber_card_eq {n : ℕ} {T : Finset ℕ} (hT : T ⊆ dyadicL n)
    {ℬ : Finset Block} (hℬ : ℬ ∈ validCanonFinset n T) {R : Finset Block} (hR : R ⊆ ℬ) :
    ((singleUUFinset n T).filter fun bs => canonOf bs = ℬ ∧ revSetOf bs = R).card =
      R.card.factorial * (ℬ.card - R.card + 1).factorial := by
  have hC := (mem_validCanonFinset_iff hT).mp hℬ
  obtain ⟨hblk, huP, hvP, hintU, hintV⟩ := hC
  let S := ℬ \ R
  have hScard : S.card = ℬ.card - R.card := Finset.card_sdiff_of_subset hR
  let eR : Fin R.card ≃ R := R.equivFin.symm
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let build : Perm (Fin R.card) × Perm (Fin S.card) × Fin (S.card + 1) → List Block :=
    fun ⟨σ, τ, k⟩ =>
      let L13 := List.ofFn fun i : Fin S.card => (eS (τ i)).val
      let ls2 := List.ofFn fun i : Fin R.card => (eR (σ i)).val.rev
      L13.take k.val ++ [blkU0] ++ ls2 ++ [blkV0] ++ L13.drop k.val
  let fib := (singleUUFinset n T).filter fun bs => canonOf bs = ℬ ∧ revSetOf bs = R
  have hbuild_mem : ∀ x, build x ∈ fib := by
    rintro ⟨σ, τ, k⟩
    let L13 := List.ofFn fun i : Fin S.card => (eS (τ i)).val
    let ls2 := List.ofFn fun i : Fin R.card => (eR (σ i)).val.rev
    have hls2_rev : ls2.map Block.rev = List.ofFn fun i : Fin R.card => (eR (σ i)).val := by
      simp [ls2, List.map_ofFn, Function.comp_def, Block.rev_rev]
    have hL13_nd : L13.Nodup := by
      rw [List.nodup_ofFn]
      intro i j h
      exact τ.injective (eS.injective (Subtype.ext h))
    have hR_nd : (ls2.map Block.rev).Nodup := by
      rw [hls2_rev, List.nodup_ofFn]
      intro i j h
      exact σ.injective (eR.injective (Subtype.ext h))
    have hL13_mem : ∀ b, b ∈ L13 ↔ b ∈ S := by
      intro b
      simp only [L13, List.mem_ofFn]
      constructor
      · rintro ⟨i, rfl⟩; exact (eS (τ i)).property
      · intro hb; exact ⟨τ.symm (eS.symm ⟨b, hb⟩), by simp⟩
    have hR_mem : ∀ b, b ∈ ls2.map Block.rev ↔ b ∈ R := by
      intro b
      rw [hls2_rev, List.mem_ofFn]
      constructor
      · rintro ⟨i, rfl⟩; exact (eR (σ i)).property
      · intro hb; exact ⟨σ.symm (eR.symm ⟨b, hb⟩), by simp⟩
    have hL_perm : (L13.take k.val ++ ls2.map Block.rev ++ L13.drop k.val).Perm ℬ.toList := by
      have p1 : (L13.take k.val ++ ls2.map Block.rev ++ L13.drop k.val).Perm
          (L13 ++ ls2.map Block.rev) := by
        have pa : (L13.take k.val ++ ls2.map Block.rev ++ L13.drop k.val).Perm
            (L13.take k.val ++ L13.drop k.val ++ ls2.map Block.rev) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        simpa [List.take_append_drop] using pa
      have hnd_both : (L13 ++ ls2.map Block.rev).Nodup := by
        rw [List.nodup_append]
        refine ⟨hL13_nd, hR_nd, fun x hx y hy hxy => ?_⟩
        subst hxy
        have h1' := (hL13_mem x).mp hx
        have h2' := (hR_mem x).mp hy
        exact (Finset.mem_sdiff.mp h1').2 h2'
      have p2 : (L13 ++ ls2.map Block.rev).Perm ℬ.toList := by
        rw [List.perm_ext_iff_of_nodup hnd_both (Finset.nodup_toList ℬ)]
        intro b
        simp only [List.mem_append, hL13_mem, hR_mem, Finset.mem_toList, S, Finset.mem_sdiff]
        constructor
        · rintro (⟨h1', _⟩ | h2')
          · exact h1'
          · exact hR h2'
        · intro hb
          by_cases hr : b ∈ R
          · right; exact hr
          · left; exact ⟨hb, hr⟩
      exact p1.trans p2
    have h1 : ∀ b ∈ L13.take k.val, b.valid ∧ b.splitOk T ∧ b.isUV = true := fun b hb =>
      hblk b (Finset.mem_sdiff.mp ((hL13_mem b).mp (List.mem_of_mem_take hb))).1
    have h3 : ∀ b ∈ L13.drop k.val, b.valid ∧ b.splitOk T ∧ b.isUV = true := fun b hb =>
      hblk b (Finset.mem_sdiff.mp ((hL13_mem b).mp (List.mem_of_mem_drop hb))).1
    have h2 : ∀ b ∈ ls2, b.valid ∧ b.splitOk T ∧ b.isVU = true := by
      intro b hb
      simp only [ls2, List.mem_ofFn] at hb
      obtain ⟨i, rfl⟩ := hb
      have hbi := hblk (eR (σ i)).val (hR (eR (σ i)).property)
      exact ⟨Block.rev_valid hbi.1, Block.rev_splitOk hbi.1 hbi.2.1,
        by rw [Block.isVU_rev]; exact hbi.2.2⟩
    have hbuilt := singleUU_build_valid (n := n) (T := T) h1 h2 h3
      ((hL_perm.flatMap fun x _ => List.Perm.refl x.uLabels).trans huP)
      ((hL_perm.flatMap fun x _ => List.Perm.refl x.vLabels).trans hvP)
      (by rw [← hintU]; ext x; simp only [List.mem_toFinset]; exact (hL_perm.flatMap fun b _ => List.Perm.refl b.intU).mem_iff)
      (by rw [← hintV]; ext x; simp only [List.mem_toFinset]; exact (hL_perm.flatMap fun b _ => List.Perm.refl b.intV).mem_iff)
    have hcan_rev := canonOf_ls1_ls2_ls3 (fun b hb => (h1 b hb).2.2)
      (fun b hb => (h2 b hb).2.2) (fun b hb => (h3 b hb).2.2)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_validBlocksFinset_iff hT).mpr hbuilt.1, hbuilt.2⟩, ?_, ?_⟩
    · change canonOf (L13.take k.val ++ [blkU0] ++ ls2 ++ [blkV0] ++ L13.drop k.val) = ℬ
      rw [hcan_rev.1]
      ext b
      simp only [List.mem_toFinset]
      rw [hL_perm.mem_iff, Finset.mem_toList]
    · change revSetOf (L13.take k.val ++ [blkU0] ++ ls2 ++ [blkV0] ++ L13.drop k.val) = R
      rw [hcan_rev.2]
      ext b
      simp only [List.mem_toFinset, hR_mem]
  have hbuild_inj : Function.Injective build := by
    rintro ⟨σ1, τ1, k1⟩ ⟨σ2, τ2, k2⟩ heq
    let L13_1 := List.ofFn fun i : Fin S.card => (eS (τ1 i)).val
    let L13_2 := List.ofFn fun i : Fin S.card => (eS (τ2 i)).val
    let ls2_1 := List.ofFn fun i : Fin R.card => (eR (σ1 i)).val.rev
    let ls2_2 := List.ofFn fun i : Fin R.card => (eR (σ2 i)).val.rev
    have huv1 : ∀ b ∈ L13_1.take k1.val, b.isUV = true := fun b hb => by
      have hm := List.mem_of_mem_take hb
      simp only [L13_1, List.mem_ofFn] at hm
      obtain ⟨i, rfl⟩ := hm
      exact (hblk _ (Finset.mem_sdiff.mp (eS (τ1 i)).property).1).2.2
    have huv2 : ∀ b ∈ L13_2.take k2.val, b.isUV = true := fun b hb => by
      have hm := List.mem_of_mem_take hb
      simp only [L13_2, List.mem_ofFn] at hm
      obtain ⟨i, rfl⟩ := hm
      exact (hblk _ (Finset.mem_sdiff.mp (eS (τ2 i)).property).1).2.2
    have hvu1 : ∀ b ∈ ls2_1, b.isVU = true := fun b hb => by
      simp only [ls2_1, List.mem_ofFn] at hb
      obtain ⟨i, rfl⟩ := hb
      rw [Block.isVU_rev]; exact (hblk _ (hR (eR (σ1 i)).property)).2.2
    have hvu2 : ∀ b ∈ ls2_2, b.isVU = true := fun b hb => by
      simp only [ls2_2, List.mem_ofFn] at hb
      obtain ⟨i, rfl⟩ := hb
      rw [Block.isVU_rev]; exact (hblk _ (hR (eR (σ2 i)).property)).2.2
    obtain ⟨htake, hls2, hdrop⟩ := singleUU_decomp_unique heq huv1 hvu1 huv2 hvu2
    have hk : k1 = k2 := by
      have hlen := congrArg List.length htake
      simp only [List.length_take, List.length_ofFn] at hlen
      exact Fin.ext (by omega)
    have hL13_eq : L13_1 = L13_2 := by
      rw [← List.take_append_drop k1.val L13_1, ← List.take_append_drop k2.val L13_2, htake, hdrop]
    have hτ : τ1 = τ2 := by
      ext i
      have h := congrFun (List.ofFn_inj.mp hL13_eq) i
      exact congrArg Fin.val (eS.injective (Subtype.ext h))
    have hσ : σ1 = σ2 := by
      ext i
      have h := congrFun (List.ofFn_inj.mp hls2) i
      have hrev : (eR (σ1 i)).val = (eR (σ2 i)).val := by
        simpa [Block.rev_rev] using congrArg Block.rev h
      exact congrArg Fin.val (eR.injective (Subtype.ext hrev))
    subst hk; subst hτ; subst hσ; rfl
  have hbuild_surj : ∀ bs ∈ fib, ∃ x, build x = bs := by
    intro bs hbs
    obtain ⟨hbs_s, hcan, hrev⟩ := mem_filter.mp hbs
    obtain ⟨hbs_v, hcnt⟩ := mem_filter.mp hbs_s
    have hv := (mem_validBlocksFinset_iff hT).mp hbs_v
    obtain ⟨ls1, ls2, ls3, hbs_eq, h1, h2, h3⟩ := singleUU_decomp hv hcnt
    have hcr := canonOf_ls1_ls2_ls3 h1 h2 h3
    rw [hbs_eq] at hcan hrev
    rw [hcr.1] at hcan
    rw [hcr.2] at hrev
    -- Show ls1 ++ ls2.map Block.rev ++ ls3 is Nodup (since uLabels are Nodup)
    have hL_nd : (ls1 ++ ls2.map Block.rev ++ ls3).Nodup := by
      obtain ⟨_, _, _, _, hbv, huP_bs, _, _, _⟩ := hv
      have hU_nd : (bs.flatMap Block.uLabels).Nodup := huP_bs.nodup_iff.mpr List.nodup_range
      have hperm_revU : (ls2.flatMap Block.uLabels).Perm ((ls2.map Block.rev).flatMap Block.uLabels) :=
        perm_rev_flatMap_uLabels ls2 fun b hb => (Block.uLabels_length_of_isVU (h2 b hb)).2
      have hU_L_nd : ((ls1 ++ ls2.map Block.rev ++ ls3).flatMap Block.uLabels).Nodup := by
        rw [hbs_eq] at hU_nd
        have hflat : (ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3).flatMap Block.uLabels =
            ls1.flatMap Block.uLabels ++ 0 :: (ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels) := by
          simp [blkU0, blkV0, Block.uLabels, evenPos, oddPos, List.flatMap_append, List.append_assoc]
        rw [hflat] at hU_nd
        have h1' := List.nodup_append.mp hU_nd
        have h2' := List.nodup_cons.mp h1'.2.1
        have h3' : (ls1.flatMap Block.uLabels ++ ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels).Nodup := by
          have := List.nodup_append.mpr ⟨h1'.1, h2'.2, fun x hx y hy => h1'.2.2 x hx y (List.mem_cons_of_mem 0 hy)⟩
          simpa [List.append_assoc] using this
        have hp : (ls1.flatMap Block.uLabels ++ ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels).Perm
            ((ls1 ++ ls2.map Block.rev ++ ls3).flatMap Block.uLabels) := by
          simp only [List.flatMap_append]
          exact ((List.Perm.refl _).append hperm_revU).append (List.Perm.refl _)
        exact hp.nodup_iff.mp h3'
      have hgen : ∀ (M : List Block), (∀ b ∈ M, b.uLabels ≠ []) →
          (M.flatMap Block.uLabels).Nodup → M.Nodup := by
        intro M
        induction M with
        | nil => intro _ _; exact List.nodup_nil
        | cons x xs ih =>
          intro hneM hndM
          simp only [List.flatMap_cons, List.nodup_append] at hndM
          rw [List.nodup_cons]
          refine ⟨?_, ih (fun y hy => hneM y (List.mem_cons_of_mem x hy)) hndM.2.1⟩
          intro hmem
          obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil x.uLabels (hneM x List.mem_cons_self)
          exact hndM.2.2 u hu u (List.mem_flatMap.mpr ⟨x, hmem, hu⟩) rfl
      refine hgen _ (fun b hb => ?_) hU_L_nd
      have hbm : b ∈ ℬ := by rw [← hcan, List.mem_toFinset]; exact hb
      exact Block.uLabels_ne_nil_of_isUV (hblk b hbm).1 (hblk b hbm).2.2
    have hnd_R : (ls2.map Block.rev).Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp hL_nd).1).2.1
    have hnd_13 : (ls1 ++ ls3).Nodup := by
      have hp : (ls1 ++ ls2.map Block.rev ++ ls3).Perm ((ls1 ++ ls3) ++ ls2.map Block.rev) := by
        simpa [List.append_assoc] using List.Perm.append_left ls1 (List.perm_append_comm (l₁ := ls2.map Block.rev) (l₂ := ls3))
      exact (List.nodup_append.mp (hp.nodup_iff.mp hL_nd)).1
    have hdisj_13_R : ∀ b ∈ ls1 ++ ls3, b ∉ R := by
      intro b hb hbr
      rw [← hrev, List.mem_toFinset] at hbr
      have hp : (ls1 ++ ls2.map Block.rev ++ ls3).Perm ((ls1 ++ ls3) ++ ls2.map Block.rev) := by
        simpa [List.append_assoc] using List.Perm.append_left ls1 (List.perm_append_comm (l₁ := ls2.map Block.rev) (l₂ := ls3))
      exact (List.nodup_append.mp (hp.nodup_iff.mp hL_nd)).2.2 b hb b hbr rfl
    have h13_toFinset : (ls1 ++ ls3).toFinset = S := by
      ext b
      simp only [List.mem_toFinset, S, Finset.mem_sdiff]
      constructor
      · intro hb
        refine ⟨?_, hdisj_13_R b hb⟩
        rw [← hcan, List.mem_toFinset]
        simp only [List.mem_append] at hb ⊢
        tauto
      · rintro ⟨hbB, hbnR⟩
        rw [← hcan, List.mem_toFinset] at hbB
        rw [← hrev, List.mem_toFinset] at hbnR
        simp only [List.mem_append] at hbB ⊢
        tauto
    have hlen_R : (ls2.map Block.rev).length = R.card := by
      rw [← hrev, List.toFinset_card_of_nodup hnd_R]
    have hlen_13 : (ls1 ++ ls3).length = S.card := by
      rw [← h13_toFinset, List.toFinset_card_of_nodup hnd_13]
    -- Build σ : Perm (Fin R.card) from ls2.map Block.rev
    let fR : Fin R.card → Fin R.card := fun i =>
      eR.symm ⟨(ls2.map Block.rev)[i.val]'(by omega),
        hrev ▸ List.mem_toFinset.mpr (List.getElem_mem (by omega))⟩
    have hfR_inj : Function.Injective fR := fun i j hij => by
      have h1' := congrArg (fun x => (eR x).val) hij
      simp only [fR, Equiv.apply_symm_apply] at h1'
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_R).mp h1')
    let σ : Perm (Fin R.card) := Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR_inj)
    -- Build τ : Perm (Fin S.card) from ls1 ++ ls3
    let fS : Fin S.card → Fin S.card := fun i =>
      eS.symm ⟨(ls1 ++ ls3)[i.val]'(by omega),
        h13_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem (by omega))⟩
    have hfS_inj : Function.Injective fS := fun i j hij => by
      have h1' := congrArg (fun x => (eS x).val) hij
      simp only [fS, Equiv.apply_symm_apply] at h1'
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_13).mp h1')
    let τ : Perm (Fin S.card) := Equiv.ofBijective fS (Finite.injective_iff_bijective.mp hfS_inj)
    have hls1_le : ls1.length ≤ S.card := by
      rw [← hlen_13, List.length_append]; omega
    let k : Fin (S.card + 1) := ⟨ls1.length, by omega⟩
    refine ⟨(σ, τ, k), ?_⟩
    have hL13_eq : (List.ofFn fun i : Fin S.card => (eS (τ i)).val) = ls1 ++ ls3 := by
      apply List.ext_getElem
      · simp [hlen_13]
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        simp [τ, fS, Equiv.ofBijective_apply]
    have hls2_eq : (List.ofFn fun i : Fin R.card => (eR (σ i)).val.rev) = ls2 := by
      have h1' : (List.ofFn fun i : Fin R.card => (eR (σ i)).val) = ls2.map Block.rev := by
        apply List.ext_getElem
        · simp [hlen_R]
        · intro i hi1 hi2
          rw [List.getElem_ofFn]
          simp [σ, fR, Equiv.ofBijective_apply]
      have h2' := congrArg (List.map Block.rev) h1'
      simpa [List.map_ofFn, Function.comp_def, List.map_map, Block.rev_rev] using h2'
    simp only [build, hL13_eq, hls2_eq, k, List.take_left, List.drop_left, ← hbs_eq]
  have hfib_eq : fib = Finset.univ.image build := by
    ext bs
    simp only [mem_image, mem_univ, true_and]
    constructor
    · exact hbuild_surj bs
    · rintro ⟨x, rfl⟩; exact hbuild_mem x
  rw [show ((singleUUFinset n T).filter fun bs => canonOf bs = ℬ ∧ revSetOf bs = R) = fib from rfl,
    hfib_eq, Finset.card_image_of_injective _ hbuild_inj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hScard]
  rw [Nat.factorial_succ (ℬ.card - R.card)]
  ring

lemma sum_dyadicPairs_eq_int01 {n : ℕ} {T : Finset ℕ} (hT : T ⊆ dyadicL n) :
    ((∑ p ∈ dyadicPairs n T, pathS p.1 p.2 : ℤ) : ℚ) =
      ((n + 2 - T.card).factorial : ℚ) *
        int01 ((1 - Polynomial.X) *
          ((polyQ n T).map (Int.castRingHom ℚ)).comp (1 - 2 * Polynomial.X)) := by
  rw [sum_dyadicPairs_eq_sum_validBlocks, sum_validBlocks_eq_sum_singleUU hT]
  change ((∑ bs ∈ singleUUFinset n T, blocksSign bs : ℤ) : ℚ) = _
  -- Group singleUUFinset by canonOf into validCanonFinset
  have hgroup1 : ∑ bs ∈ singleUUFinset n T, blocksSign bs =
      ∑ ℬ ∈ validCanonFinset n T,
        ∑ bs ∈ (singleUUFinset n T).filter (fun bs => canonOf bs = ℬ), blocksSign bs := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun bs hbs => mem_image_of_mem canonOf hbs) _
  rw [hgroup1]
  -- Evaluate each canon fiber by grouping by revSetOf ∈ ℬ.powerset
  have hper_canon : ∀ ℬ ∈ validCanonFinset n T,
      ((∑ bs ∈ (singleUUFinset n T).filter (fun bs => canonOf bs = ℬ), blocksSign bs : ℤ) : ℚ) =
        ((n + 2 - T.card).factorial : ℚ) *
          ((canonSign ℬ : ℚ) * int01 ((1 - Polynomial.X) * (1 - 2 * Polynomial.X) ^ canonJ ℬ)) := by
    intro ℬ hℬ
    have hC := (mem_validCanonFinset_iff hT).mp hℬ
    have hcard := ValidCanon_card hC
    have hK_eq : ℬ.card = n - T.card := by omega
    have hT_le : T.card ≤ n := by omega
    have hrev_sub : ∀ bs ∈ (singleUUFinset n T).filter (fun bs => canonOf bs = ℬ),
        revSetOf bs ∈ ℬ.powerset := by
      intro bs hbs
      obtain ⟨hbs_s, hcan⟩ := mem_filter.mp hbs
      obtain ⟨hbs_v, hcnt⟩ := mem_filter.mp hbs_s
      have hv := (mem_validBlocksFinset_iff hT).mp hbs_v
      obtain ⟨ls1, ls2, ls3, hbs_eq, h1, h2, h3⟩ := singleUU_decomp hv hcnt
      have hcr := canonOf_ls1_ls2_ls3 h1 h2 h3
      rw [hbs_eq] at hcan ⊢
      rw [hcr.1] at hcan
      rw [hcr.2, mem_powerset, ← hcan]
      intro b hb
      simp only [List.mem_toFinset, List.mem_append] at hb ⊢
      left; right; exact hb
    have hgroup2 :
        ∑ bs ∈ (singleUUFinset n T).filter (fun bs => canonOf bs = ℬ), blocksSign bs =
        ∑ R ∈ ℬ.powerset,
          ∑ bs ∈ ((singleUUFinset n T).filter (fun bs => canonOf bs = ℬ)).filter
              (fun bs => revSetOf bs = R), blocksSign bs := by
      symm
      exact Finset.sum_fiberwise_of_maps_to hrev_sub _
    have hconst_fib : ∀ R ∈ ℬ.powerset,
        ∑ bs ∈ ((singleUUFinset n T).filter (fun bs => canonOf bs = ℬ)).filter
            (fun bs => revSetOf bs = R), blocksSign bs =
          ((R.card.factorial * (ℬ.card - R.card + 1).factorial : ℕ) : ℤ) *
            (canonSign ℬ * ∏ b ∈ R, revSign b) := by
      intro R hR
      have hRsub := mem_powerset.mp hR
      have hfeq : ((singleUUFinset n T).filter (fun bs => canonOf bs = ℬ)).filter
            (fun bs => revSetOf bs = R) =
          (singleUUFinset n T).filter (fun bs => canonOf bs = ℬ ∧ revSetOf bs = R) := by
        ext x; simp [and_assoc]
      rw [hfeq]
      have hterm : ∀ bs ∈ (singleUUFinset n T).filter (fun bs => canonOf bs = ℬ ∧ revSetOf bs = R),
          blocksSign bs = canonSign ℬ * ∏ b ∈ R, revSign b := by
        intro bs hbs
        obtain ⟨hbs_s, hcan, hrev⟩ := mem_filter.mp hbs
        obtain ⟨hbs_v, hcnt⟩ := mem_filter.mp hbs_s
        have hv := (mem_validBlocksFinset_iff hT).mp hbs_v
        obtain ⟨ls1, ls2, ls3, hbs_eq, h1, h2, h3⟩ := singleUU_decomp hv hcnt
        obtain ⟨_, _, _, _, hbv, huP_bs, hvP_bs, _, _⟩ := hv
        have hndU : (bs.flatMap Block.uLabels).Nodup := huP_bs.nodup_iff.mpr List.nodup_range
        have hndV : (bs.flatMap Block.vLabels).Nodup := hvP_bs.nodup_iff.mpr List.nodup_range
        have h2v : ∀ b ∈ ls2, b.valid ∧ b.isVU = true := fun b hb =>
          ⟨(hbv b (by rw [hbs_eq]; simp [hb])).1, h2 b hb⟩
        have hbsign := blocksSign_ls1_ls2_ls3 h1 h2v h3 (hbs_eq ▸ hndU) (hbs_eq ▸ hndV)
        rw [hbs_eq, hbsign]
        have hcr := canonOf_ls1_ls2_ls3 h1 h2 h3
        rw [hbs_eq] at hcan hrev
        rw [hcr.1] at hcan
        rw [hcr.2] at hrev
        let L := ls1 ++ ls2.map Block.rev ++ ls3
        have hL_blk : ∀ b ∈ L, b.valid ∧ b.splitOk T ∧ b.isUV = true := fun b hb =>
          hC.1 b (by rw [← hcan, List.mem_toFinset]; exact hb)
        have hL_nd : L.Nodup := by
          -- uLabels of L are Nodup because they are a permutation of {1..n}
          have hU_nd : (L.flatMap Block.uLabels).Nodup := by
            have hperm_revU : (ls2.flatMap Block.uLabels).Perm ((ls2.map Block.rev).flatMap Block.uLabels) :=
              perm_rev_flatMap_uLabels ls2 fun b hb => (Block.uLabels_length_of_isVU (h2 b hb)).2
            rw [hbs_eq] at hndU
            have hflat : (ls1 ++ [blkU0] ++ ls2 ++ [blkV0] ++ ls3).flatMap Block.uLabels =
                ls1.flatMap Block.uLabels ++ 0 :: (ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels) := by
              simp [blkU0, blkV0, Block.uLabels, evenPos, oddPos, List.flatMap_append, List.append_assoc]
            rw [hflat] at hndU
            have h1' := List.nodup_append.mp hndU
            have h2' := List.nodup_cons.mp h1'.2.1
            have h3' : (ls1.flatMap Block.uLabels ++ ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels).Nodup := by
              have := List.nodup_append.mpr ⟨h1'.1, h2'.2, fun x hx y hy => h1'.2.2 x hx y (List.mem_cons_of_mem 0 hy)⟩
              simpa [List.append_assoc] using this
            have hp : (ls1.flatMap Block.uLabels ++ ls2.flatMap Block.uLabels ++ ls3.flatMap Block.uLabels).Perm
                (L.flatMap Block.uLabels) := by
              simp only [L, List.flatMap_append]
              exact ((List.Perm.refl _).append hperm_revU).append (List.Perm.refl _)
            exact hp.nodup_iff.mp h3'
          have hgen : ∀ (M : List Block), (∀ b ∈ M, b.uLabels ≠ []) →
              (M.flatMap Block.uLabels).Nodup → M.Nodup := by
            intro M
            induction M with
            | nil => intro _ _; exact List.nodup_nil
            | cons x xs ih =>
              intro hneM hndM
              simp only [List.flatMap_cons, List.nodup_append] at hndM
              rw [List.nodup_cons]
              refine ⟨?_, ih (fun y hy => hneM y (List.mem_cons_of_mem x hy)) hndM.2.1⟩
              intro hmem
              obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil x.uLabels (hneM x List.mem_cons_self)
              exact hndM.2.2 u hu u (List.mem_flatMap.mpr ⟨x, hmem, hu⟩) rfl
          exact hgen L (fun b hb => Block.uLabels_ne_nil_of_isUV (hL_blk b hb).1 (hL_blk b hb).2.2) hU_nd
        have hL_perm : L.Perm ℬ.toList := by
          rw [List.perm_ext_iff_of_nodup hL_nd (Finset.nodup_toList ℬ)]
          intro b; rw [Finset.mem_toList, ← hcan, List.mem_toFinset]
        have hndU_B : (ℬ.toList.flatMap Block.uLabels).Nodup :=
          hC.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
        have hndV_B : (ℬ.toList.flatMap Block.vLabels).Nodup :=
          hC.2.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
        have heven_eq : evenSign L = canonSign ℬ := by
          unfold canonSign
          exact (evenSign_perm hL_perm.symm
            (fun b hb => (Block.uLabels_length_of_isUV (hC.1 b (Finset.mem_toList.mp hb)).2.2).1)
            hndU_B hndV_B).symm
        have hnd_R : (ls2.map Block.rev).Nodup :=
          (List.nodup_append.mp (List.nodup_append.mp hL_nd).1).2.1
        have hprod_eq : (ls2.map (fun b => revSign b.rev)).prod = ∏ b ∈ R, revSign b := by
          have h1' : (ls2.map (fun b => revSign b.rev)) = (ls2.map Block.rev).map revSign := by
            simp [List.map_map, Function.comp_def]
          rw [h1', ← hrev, List.prod_toFinset _ hnd_R]
        rw [heven_eq, hprod_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        fiber_card_eq hT hℬ hRsub]
    rw [hgroup2, Finset.sum_congr rfl hconst_fib]
    -- Cast to ℚ and rewrite via int01_beta!
    push_cast
    have hbeta_term : ∀ R ∈ ℬ.powerset,
        ((R.card.factorial : ℚ) * ((ℬ.card - R.card + 1).factorial : ℚ)) *
          ((canonSign ℬ : ℚ) * ∏ b ∈ R, (revSign b : ℚ)) =
        ((n + 2 - T.card).factorial : ℚ) * (canonSign ℬ : ℚ) *
          int01 ((1 - Polynomial.X : Polynomial ℚ) *
            ((∏ b ∈ R, (Polynomial.C (revSign b : ℚ) * Polynomial.X)) *
              (∏ _b ∈ ℬ \ R, (1 - Polynomial.X : Polynomial ℚ)))) := by
      intro R hR
      have hRsub := mem_powerset.mp hR
      have hRle : R.card ≤ ℬ.card := Finset.card_le_card hRsub
      have hsum_eq : R.card + (ℬ.card - R.card + 1) + 1 = n + 2 - T.card := by omega
      have hfac_ne : ((n + 2 - T.card).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hprodR : (∏ b ∈ R, (Polynomial.C (revSign b : ℚ) * Polynomial.X)) =
          Polynomial.C (∏ b ∈ R, (revSign b : ℚ)) * Polynomial.X ^ R.card := by
        rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const]
      have hprodS : (∏ _b ∈ ℬ \ R, (1 - Polynomial.X : Polynomial ℚ)) =
          (1 - Polynomial.X : Polynomial ℚ) ^ (ℬ.card - R.card) := by
        rw [Finset.prod_const, Finset.card_sdiff_of_subset hRsub]
      rw [hprodR, hprodS]
      have hpoly_eq : (1 - Polynomial.X : Polynomial ℚ) *
          (Polynomial.C (∏ b ∈ R, (revSign b : ℚ)) * Polynomial.X ^ R.card *
            (1 - Polynomial.X : Polynomial ℚ) ^ (ℬ.card - R.card)) =
          Polynomial.C (∏ b ∈ R, (revSign b : ℚ)) *
            (Polynomial.X ^ R.card * (1 - Polynomial.X : Polynomial ℚ) ^ (ℬ.card - R.card + 1)) := by
        rw [pow_succ]; ring
      rw [hpoly_eq, int01_C_mul, int01_beta, hsum_eq]
      push_cast
      field_simp [hfac_ne]
    rw [Finset.sum_congr rfl hbeta_term, ← Finset.mul_sum, ← int01_sum, ← Finset.mul_sum]
    have hbinom :
        ∑ R ∈ ℬ.powerset,
          (∏ b ∈ R, (Polynomial.C (revSign b : ℚ) * Polynomial.X)) *
          (∏ _b ∈ ℬ \ R, (1 - Polynomial.X : Polynomial ℚ)) =
        ∏ b ∈ ℬ, (Polynomial.C (revSign b : ℚ) * Polynomial.X + (1 - Polynomial.X : Polynomial ℚ)) := by
      rw [Finset.prod_add]
    rw [hbinom]
    have hprod_factor :
        ∏ b ∈ ℬ, (Polynomial.C (revSign b : ℚ) * Polynomial.X + (1 - Polynomial.X : Polynomial ℚ)) =
        (1 - 2 * Polynomial.X : Polynomial ℚ) ^ canonJ ℬ := by
      have hterm_f : ∀ b ∈ ℬ,
          (Polynomial.C (revSign b : ℚ) * Polynomial.X + (1 - Polynomial.X : Polynomial ℚ)) =
          if revSign b = -1 then (1 - 2 * Polynomial.X : Polynomial ℚ) else 1 := by
        intro b _
        unfold revSign
        rcases Nat.mod_two_eq_zero_or_one (b.uLabels.length + b.uLabels.sum) with hp | hp
        · have h1 : (-1 : ℤ) ^ (b.uLabels.length + b.uLabels.sum) = 1 := by
            rw [neg_one_pow_add_mod _ 0 hp]; norm_num
          simp [h1]
        · have h1 : (-1 : ℤ) ^ (b.uLabels.length + b.uLabels.sum) = -1 := by
            rw [neg_one_pow_add_mod _ 1 hp]; norm_num
          simp only [h1, ↓reduceIte, Int.cast_neg, Int.cast_one, map_neg, map_one]
          ring
      rw [Finset.prod_congr rfl hterm_f, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
      rfl
    rw [hprod_factor]
    ring
  rw [Int.cast_sum, Finset.sum_congr rfl hper_canon, ← Finset.mul_sum]
  congr 1
  unfold polyQ
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Finset.mul_sum, int01_sum]
  apply Finset.sum_congr rfl
  intro ℬ _
  have hcast : (Int.castRingHom ℚ) (canonSign ℬ) = (canonSign ℬ : ℚ) := rfl
  rw [hcast]
  have h1 : (1 - Polynomial.X : Polynomial ℚ) *
      (Polynomial.C (canonSign ℬ : ℚ) * (1 - 2 * Polynomial.X : Polynomial ℚ) ^ canonJ ℬ) =
      Polynomial.C (canonSign ℬ : ℚ) *
        ((1 - Polynomial.X : Polynomial ℚ) * (1 - 2 * Polynomial.X : Polynomial ℚ) ^ canonJ ℬ) := by
    ring
  rw [h1, int01_C_mul]

end EvenReduce

/- Section 6A: Exact classification of valid dyadic UV-blocks and permutation sign helper -/

section BlockClassify

def dupList : List ℕ → List ℕ
  | [] => []
  | x :: xs => x :: x :: dupList xs

def blkIso (x : ℕ) : Block := ⟨true, [x, x]⟩
def blkU1 (xs : List ℕ) : Block := ⟨true, [1] ++ dupList xs ++ [1]⟩
def blkB (u : ℕ) (xs : List ℕ) (v : ℕ) : Block := ⟨true, [u - 1, u] ++ dupList xs ++ [v, v - 1]⟩
def blkP1 (xs1 xs2 xs3 : List ℕ) : Block :=
  ⟨true, [1] ++ dupList xs1 ++ [2] ++ dupList xs2 ++ [2] ++ dupList xs3 ++ [1]⟩
def blkP2 (u : ℕ) (xs2 xs3 xs4 : List ℕ) (v : ℕ) : Block :=
  ⟨true, [u - 1, u] ++ dupList xs2 ++ [2] ++ dupList xs3 ++ [2] ++ dupList xs4 ++ [v, v - 1]⟩
def blkP3a (xs1 xs2 : List ℕ) (v : ℕ) : Block :=
  ⟨true, [1] ++ dupList xs1 ++ [2] ++ dupList xs2 ++ [v, v - 1]⟩
def blkP3b (u : ℕ) (xs3 xs4 : List ℕ) : Block :=
  ⟨true, [u - 1, u] ++ dupList xs3 ++ [2] ++ dupList xs4 ++ [1]⟩

lemma dupList_length (xs : List ℕ) : (dupList xs).length = 2 * xs.length := by
  induction xs with
  | nil => simp [dupList]
  | cons x xs ih => simp [dupList, ih]; omega

lemma evenPos_dupList (xs : List ℕ) : evenPos (dupList xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [dupList, evenPos, ih]

lemma oddPos_dupList (xs : List ℕ) : oddPos (dupList xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [dupList, oddPos, ih]

lemma dyadicL_even {n t : ℕ} (ht : t ∈ dyadicL n) : 2 ≤ t ∧ Even t ∧ t ≤ n := by
  obtain ⟨hr, h2, e, he⟩ := mem_filter.mp ht
  have hlt : t < n + 1 := mem_range.mp hr
  have he1 : 1 ≤ e := by
    cases e with
    | zero => simp at he; omega
    | succ _ => omega
  have hev : Even t := by
    rw [he]
    refine ⟨2 ^ (e - 1), ?_⟩
    cases e with
    | zero => omega
    | succ e' => simp [pow_succ]; ring
  exact ⟨h2, hev, by omega⟩

lemma list_strong_rec {α : Type*} (P : List α → Prop)
    (h : ∀ l, (∀ l', l'.length < l.length → P l') → P l) (l : List α) : P l := by
  have hN : ∀ n l, l.length = n → P l := fun n =>
    Nat.strongRecOn n fun k ih l hl => h l fun l' hlt => ih l'.length (hl ▸ hlt) l' rfl
  exact hN l.length l rfl

-- Suffix classification: U-mode with no 2 in evenPos (never switches out of U-mode)
lemma classify_U_noSwitch {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t) :
    ∀ (vs es : List ℕ),
      ChainRel 1 vs es 0 → WeakSplitOk T 1 vs es 0 →
      vs.length % 2 = 1 → 2 ∉ evenPos vs →
      ∃ xs, vs = dupList xs ++ [1] ∧ ∀ x ∈ xs, x ∈ T ∧ x ≠ 2 := by
  intro vs
  refine list_strong_rec (fun vs => ∀ es, ChainRel 1 vs es 0 → WeakSplitOk T 1 vs es 0 →
      vs.length % 2 = 1 → 2 ∉ evenPos vs →
      ∃ xs, vs = dupList xs ++ [1] ∧ ∀ x ∈ xs, x ∈ T ∧ x ≠ 2) (fun vs ih => ?_) vs
  intro es hch hsp hodd hno2
  cases vs with
    | nil => simp at hodd
    | cons v rest =>
      cases rest with
      | nil =>
        cases es with
        | nil =>
          simp only [ChainRel] at hch
          exact ⟨[], by simp [dupList]; omega, by simp⟩
        | cons _ _ => simp [ChainRel] at hch
      | cons u rest2 =>
        cases rest2 with
        | nil => simp at hodd
        | cons w rest3 =>
          cases es with
          | nil => simp [ChainRel] at hch
          | cons e1 es1 =>
            cases es1 with
            | nil => simp [ChainRel] at hch
            | cons e2 es2 =>
              obtain ⟨he1, hv1, he2, hu1, hch'⟩ := hch
              obtain ⟨hsp_v, hsp_u, hsp'⟩ := hsp
              obtain ⟨hvT, _⟩ := hsp_v ⟨by omega, he1⟩
              obtain ⟨huT, hu_e⟩ := hsp_u ⟨he1, he2⟩
              have hv2 : v ≠ 2 := fun h => hno2 (by simp [evenPos, h])
              have hv_ge4 : 4 ≤ v := by
                have ⟨hge2, ⟨k, hk⟩⟩ := hTev v hvT
                omega
              have he1_eq : e1 = v - 1 := by omega
              have he2_eq : e2 = 1 := by omega
              have hu_eq : u = v := by omega
              have hlen_lt : (w :: rest3).length < (v :: u :: w :: rest3).length := by simp
              have hodd' : (w :: rest3).length % 2 = 1 := by simp at hodd ⊢; omega
              have hno2' : 2 ∉ evenPos (w :: rest3) := fun hm =>
                hno2 (by simp [evenPos, hm])
              rw [he2_eq] at hch' hsp'
              obtain ⟨xs, hxs_eq, hxs_T⟩ := ih (w :: rest3) hlen_lt es2 hch' hsp' hodd' hno2'
              refine ⟨v :: xs, ?_, ?_⟩
              · simp [dupList, hu_eq, hxs_eq]
              · intro x hx
                rw [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact ⟨hvT, hv2⟩
                · exact hxs_T x hx

-- Suffix classification: V-mode with no 2 in evenPos (never switches out of V-mode)
lemma classify_V_noSwitch {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t) :
    ∀ (vs es : List ℕ),
      ChainRel 1 vs es 0 → WeakSplitOk T 1 vs es 0 →
      vs.length % 2 = 0 → 2 ∉ evenPos vs →
      ∃ xs v, vs = dupList xs ++ [v, v - 1] ∧ (∀ x ∈ xs, x ∈ T ∧ x ≠ 2) ∧ v ∈ T ∧ v ≠ 2 := by
  intro vs
  refine list_strong_rec (fun vs => ∀ es, ChainRel 1 vs es 0 → WeakSplitOk T 1 vs es 0 →
      vs.length % 2 = 0 → 2 ∉ evenPos vs →
      ∃ xs v, vs = dupList xs ++ [v, v - 1] ∧ (∀ x ∈ xs, x ∈ T ∧ x ≠ 2) ∧ v ∈ T ∧ v ≠ 2)
    (fun vs ih => ?_) vs
  intro es hch hsp heven hno2
  cases vs with
    | nil => simp [ChainRel] at hch
    | cons u rest =>
      cases rest with
      | nil => simp at heven
      | cons v rest2 =>
        cases es with
        | nil => simp [ChainRel] at hch
        | cons e1 es1 =>
          obtain ⟨he1, hu1, hch1⟩ := hch
          obtain ⟨hsp_u, hsp1⟩ := hsp
          obtain ⟨huT, _⟩ := hsp_u ⟨by omega, he1⟩
          have hu2 : u ≠ 2 := fun h => hno2 (by simp [evenPos, h])
          have hu_ge4 : 4 ≤ u := by
            have ⟨hge2, ⟨k, hk⟩⟩ := hTev u huT
            omega
          have he1_eq : e1 = u - 1 := by omega
          cases rest2 with
          | nil =>
            cases es1 with
            | nil =>
              simp only [ChainRel] at hch1
              exact ⟨[], u, by simp [dupList]; omega, by simp, huT, hu2⟩
            | cons _ _ => simp [ChainRel] at hch1
          | cons w rest3 =>
            cases es1 with
            | nil => simp [ChainRel] at hch1
            | cons e2 es2 =>
              obtain ⟨he2, hv1, hch2⟩ := hch1
              obtain ⟨hsp_v, hsp2⟩ := hsp1
              obtain ⟨_, hv_e⟩ := hsp_v ⟨he1, he2⟩
              have he2_eq : e2 = 1 := by omega
              have hv_eq : v = u := by omega
              have hlen_lt : (w :: rest3).length < (u :: v :: w :: rest3).length := by simp
              have heven' : (w :: rest3).length % 2 = 0 := by simp at heven ⊢; omega
              have hno2' : 2 ∉ evenPos (w :: rest3) := fun hm =>
                hno2 (by simp [evenPos, hm])
              rw [he2_eq] at hch2 hsp2
              obtain ⟨xs, vf, hxs_eq, hxs_T, hvf_T, hvf2⟩ :=
                ih (w :: rest3) hlen_lt es2 hch2 hsp2 heven' hno2'
              refine ⟨u :: xs, vf, ?_, ?_, hvf_T, hvf2⟩
              · simp [dupList, hv_eq, hxs_eq]
              · intro x hx
                rw [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact ⟨huT, hu2⟩
                · exact hxs_T x hx

-- Suffix classification: U-mode with no U(2) (at most one V(2) switch, then V_noSwitch)
lemma classify_U_noU2 {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t) :
    ∀ (vs es : List ℕ),
      ChainRel 1 vs es 0 → WeakSplitOk T 1 vs es 0 →
      vs.length % 2 = 1 → 2 ∉ oddPos vs →
      (∃ xs, vs = dupList xs ++ [1] ∧ ∀ x ∈ xs, x ∈ T ∧ x ≠ 2) ∨
      (∃ xs1 xs2 v, 2 ∈ T ∧ vs = dupList xs1 ++ [2] ++ dupList xs2 ++ [v, v - 1] ∧
        (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2) ∧ v ∈ T ∧ v ≠ 2) := by
  intro vs
  refine list_strong_rec (fun vs => ∀ es, ChainRel 1 vs es 0 → WeakSplitOk T 1 vs es 0 →
      vs.length % 2 = 1 → 2 ∉ oddPos vs →
      (∃ xs, vs = dupList xs ++ [1] ∧ ∀ x ∈ xs, x ∈ T ∧ x ≠ 2) ∨
      (∃ xs1 xs2 v, 2 ∈ T ∧ vs = dupList xs1 ++ [2] ++ dupList xs2 ++ [v, v - 1] ∧
        (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2) ∧ v ∈ T ∧ v ≠ 2))
    (fun vs ih => ?_) vs
  intro es hch hsp hodd hnoU2
  cases vs with
    | nil => simp at hodd
    | cons v rest =>
      cases rest with
      | nil =>
        cases es with
        | nil =>
          simp only [ChainRel] at hch
          left; exact ⟨[], by simp [dupList]; omega, by simp⟩
        | cons _ _ => simp [ChainRel] at hch
      | cons u rest2 =>
        cases rest2 with
        | nil => simp at hodd
        | cons w rest3 =>
          cases es with
          | nil => simp [ChainRel] at hch
          | cons e1 es1 =>
            cases es1 with
            | nil => simp [ChainRel] at hch
            | cons e2 es2 =>
              obtain ⟨he1, hv1, he2, hu1, hch'⟩ := hch
              obtain ⟨hsp_v, hsp_u, hsp'⟩ := hsp
              obtain ⟨hvT, _⟩ := hsp_v ⟨by omega, he1⟩
              by_cases hv2 : v = 2
              · subst hv2
                have he1_eq : e1 = 1 := by omega
                have hno_u : 2 ∉ evenPos (u :: w :: rest3) := by
                  simpa [oddPos_cons] using hnoU2
                have hch_v : ChainRel 1 (u :: w :: rest3) (e2 :: es2) 0 := by
                  rw [← he1_eq]; exact ⟨he2, hu1, hch'⟩
                have hsp_v' : WeakSplitOk T 1 (u :: w :: rest3) (e2 :: es2) 0 := by
                  rw [← he1_eq]; exact ⟨hsp_u, hsp'⟩
                have hev_v : (u :: w :: rest3).length % 2 = 0 := by simp at hodd ⊢; omega
                obtain ⟨xs2, vf, hvs_eq, hxs2, hvfT, hvf2⟩ :=
                  classify_V_noSwitch hTev (u :: w :: rest3) (e2 :: es2) hch_v hsp_v' hev_v hno_u
                right
                exact ⟨[], xs2, vf, hvT, by simp [dupList, hvs_eq], by simp, hxs2, hvfT, hvf2⟩
              · have hv_ge4 : 4 ≤ v := by
                  have ⟨hge2, ⟨k, hk⟩⟩ := hTev v hvT
                  omega
                obtain ⟨huT, hu_e⟩ := hsp_u ⟨he1, he2⟩
                have he1_eq : e1 = v - 1 := by omega
                have he2_eq : e2 = 1 := by omega
                have hu_eq : u = v := by omega
                have hlen_lt : (w :: rest3).length < (v :: u :: w :: rest3).length := by simp
                have hodd' : (w :: rest3).length % 2 = 1 := by simp at hodd ⊢; omega
                have hnoU2' : 2 ∉ oddPos (w :: rest3) := fun hm =>
                  hnoU2 (by simp [oddPos, hm])
                rw [he2_eq] at hch' hsp'
                rcases ih (w :: rest3) hlen_lt es2 hch' hsp' hodd' hnoU2' with
                  ⟨xs, hxs_eq, hxs_T⟩ | ⟨xs1, xs2, vf, h2T, hxs_eq, hxs1, hxs2, hvfT, hvf2⟩
                · left
                  refine ⟨v :: xs, by simp [dupList, hu_eq, hxs_eq], ?_⟩
                  intro x hx; rw [List.mem_cons] at hx
                  rcases hx with rfl | hx; exact ⟨hvT, hv2⟩; exact hxs_T x hx
                · right
                  refine ⟨v :: xs1, xs2, vf, h2T, by simp [dupList, hu_eq, hxs_eq], ?_, hxs2, hvfT, hvf2⟩
                  intro x hx; rw [List.mem_cons] at hx
                  rcases hx with rfl | hx; exact ⟨hvT, hv2⟩; exact hxs1 x hx

-- Suffix classification: V-mode with no V(2) (at most one U(2) switch, then U_noSwitch)
lemma classify_V_noV2 {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t) :
    ∀ (vs es : List ℕ),
      ChainRel 1 vs es 0 → WeakSplitOk T 1 vs es 0 →
      vs.length % 2 = 0 → 2 ∉ oddPos vs →
      (∃ xs v, vs = dupList xs ++ [v, v - 1] ∧ (∀ x ∈ xs, x ∈ T ∧ x ≠ 2) ∧ v ∈ T ∧ v ≠ 2) ∨
      (∃ xs1 xs2, 2 ∈ T ∧ vs = dupList xs1 ++ [2] ++ dupList xs2 ++ [1] ∧
        (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2)) := by
  intro vs
  refine list_strong_rec (fun vs => ∀ es, ChainRel 1 vs es 0 → WeakSplitOk T 1 vs es 0 →
      vs.length % 2 = 0 → 2 ∉ oddPos vs →
      (∃ xs v, vs = dupList xs ++ [v, v - 1] ∧ (∀ x ∈ xs, x ∈ T ∧ x ≠ 2) ∧ v ∈ T ∧ v ≠ 2) ∨
      (∃ xs1 xs2, 2 ∈ T ∧ vs = dupList xs1 ++ [2] ++ dupList xs2 ++ [1] ∧
        (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2)))
    (fun vs ih => ?_) vs
  intro es hch hsp heven hnoV2
  cases vs with
    | nil => simp [ChainRel] at hch
    | cons u rest =>
      cases rest with
      | nil => simp at heven
      | cons v rest2 =>
        cases es with
        | nil => simp [ChainRel] at hch
        | cons e1 es1 =>
          obtain ⟨he1, hu1, hch1⟩ := hch
          obtain ⟨hsp_u, hsp1⟩ := hsp
          obtain ⟨huT, _⟩ := hsp_u ⟨by omega, he1⟩
          by_cases hu2 : u = 2
          · subst hu2
            have he1_eq : e1 = 1 := by omega
            have hno_v : 2 ∉ evenPos (v :: rest2) := by
              simpa [oddPos_cons] using hnoV2
            have hodd_u : (v :: rest2).length % 2 = 1 := by simp at heven ⊢; omega
            rw [he1_eq] at hch1 hsp1
            obtain ⟨xs2, hvs_eq, hxs2⟩ :=
              classify_U_noSwitch hTev (v :: rest2) es1 hch1 hsp1 hodd_u hno_v
            right
            exact ⟨[], xs2, huT, by simp [dupList, hvs_eq], by simp, hxs2⟩
          · have hu_ge4 : 4 ≤ u := by
              have ⟨hge2, ⟨k, hk⟩⟩ := hTev u huT
              omega
            have he1_eq : e1 = u - 1 := by omega
            cases rest2 with
            | nil =>
              cases es1 with
              | nil =>
                simp only [ChainRel] at hch1
                left; exact ⟨[], u, by simp [dupList]; omega, by simp, huT, hu2⟩
              | cons _ _ => simp [ChainRel] at hch1
            | cons w rest3 =>
              cases es1 with
              | nil => simp [ChainRel] at hch1
              | cons e2 es2 =>
                obtain ⟨he2, hv1, hch2⟩ := hch1
                obtain ⟨hsp_v, hsp2⟩ := hsp1
                obtain ⟨_, hv_e⟩ := hsp_v ⟨he1, he2⟩
                have he2_eq : e2 = 1 := by omega
                have hv_eq : v = u := by omega
                have hlen_lt : (w :: rest3).length < (u :: v :: w :: rest3).length := by simp
                have heven' : (w :: rest3).length % 2 = 0 := by simp at heven ⊢; omega
                have hnoV2' : 2 ∉ oddPos (w :: rest3) := fun hm =>
                  hnoV2 (by simp [oddPos, hm])
                rw [he2_eq] at hch2 hsp2
                rcases ih (w :: rest3) hlen_lt es2 hch2 hsp2 heven' hnoV2' with
                  ⟨xs, vf, hxs_eq, hxs_T, hvfT, hvf2⟩ | ⟨xs1, xs2, h2T, hxs_eq, hxs1, hxs2⟩
                · left
                  refine ⟨u :: xs, vf, by simp [dupList, hv_eq, hxs_eq], ?_, hvfT, hvf2⟩
                  intro x hx; rw [List.mem_cons] at hx
                  rcases hx with rfl | hx; exact ⟨huT, hu2⟩; exact hxs_T x hx
                · right
                  refine ⟨u :: xs1, xs2, h2T, by simp [dupList, hv_eq, hxs_eq], ?_, hxs2⟩
                  intro x hx; rw [List.mem_cons] at hx
                  rcases hx with rfl | hx; exact ⟨huT, hu2⟩; exact hxs1 x hx

-- General U-mode suffix (allowing at most one V(2) and one U(2))
lemma classify_U_gen {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t) :
    ∀ (vs es : List ℕ),
      ChainRel 1 vs es 0 → WeakSplitOk T 1 vs es 0 →
      vs.length % 2 = 1 → (evenPos vs).Nodup → (oddPos vs).Nodup →
      (∃ xs, vs = dupList xs ++ [1] ∧ ∀ x ∈ xs, x ∈ T ∧ x ≠ 2) ∨
      (∃ xs1 xs2 v, 2 ∈ T ∧ vs = dupList xs1 ++ [2] ++ dupList xs2 ++ [v, v - 1] ∧
        (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2) ∧ v ∈ T ∧ v ≠ 2) ∨
      (∃ xs1 xs2 xs3, 2 ∈ T ∧ vs = dupList xs1 ++ [2] ++ dupList xs2 ++ [2] ++ dupList xs3 ++ [1] ∧
        (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2) ∧
        (∀ x ∈ xs3, x ∈ T ∧ x ≠ 2)) := by
  intro vs
  refine list_strong_rec (fun vs => ∀ es, ChainRel 1 vs es 0 → WeakSplitOk T 1 vs es 0 →
      vs.length % 2 = 1 → (evenPos vs).Nodup → (oddPos vs).Nodup →
      (∃ xs, vs = dupList xs ++ [1] ∧ ∀ x ∈ xs, x ∈ T ∧ x ≠ 2) ∨
      (∃ xs1 xs2 v, 2 ∈ T ∧ vs = dupList xs1 ++ [2] ++ dupList xs2 ++ [v, v - 1] ∧
        (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2) ∧ v ∈ T ∧ v ≠ 2) ∨
      (∃ xs1 xs2 xs3, 2 ∈ T ∧ vs = dupList xs1 ++ [2] ++ dupList xs2 ++ [2] ++ dupList xs3 ++ [1] ∧
        (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2) ∧
        (∀ x ∈ xs3, x ∈ T ∧ x ≠ 2)))
    (fun vs ih => ?_) vs
  intro es hch hsp hodd hndE hndO
  cases vs with
    | nil => simp at hodd
    | cons v rest =>
      cases rest with
      | nil =>
        cases es with
        | nil =>
          simp only [ChainRel] at hch
          left; exact ⟨[], by simp [dupList]; omega, by simp⟩
        | cons _ _ => simp [ChainRel] at hch
      | cons u rest2 =>
        cases rest2 with
        | nil => simp at hodd
        | cons w rest3 =>
          cases es with
          | nil => simp [ChainRel] at hch
          | cons e1 es1 =>
            cases es1 with
            | nil => simp [ChainRel] at hch
            | cons e2 es2 =>
              obtain ⟨he1, hv1, he2, hu1, hch'⟩ := hch
              obtain ⟨hsp_v, hsp_u, hsp'⟩ := hsp
              obtain ⟨hvT, _⟩ := hsp_v ⟨by omega, he1⟩
              by_cases hv2 : v = 2
              · subst hv2
                have he1_eq : e1 = 1 := by omega
                have hnoV2 : 2 ∉ oddPos (u :: w :: rest3) := by
                  simp only [evenPos_cons, List.nodup_cons] at hndE
                  exact hndE.1
                have hch_v : ChainRel 1 (u :: w :: rest3) (e2 :: es2) 0 := by
                  rw [← he1_eq]; exact ⟨he2, hu1, hch'⟩
                have hsp_v' : WeakSplitOk T 1 (u :: w :: rest3) (e2 :: es2) 0 := by
                  rw [← he1_eq]; exact ⟨hsp_u, hsp'⟩
                have hev_v : (u :: w :: rest3).length % 2 = 0 := by simp at hodd ⊢; omega
                rcases classify_V_noV2 hTev (u :: w :: rest3) (e2 :: es2) hch_v hsp_v' hev_v hnoV2 with
                  ⟨xs2, vf, hvs_eq, hxs2, hvfT, hvf2⟩ | ⟨xs2, xs3, _, hvs_eq, hxs2, hxs3⟩
                · right; left
                  exact ⟨[], xs2, vf, hvT, by simp [dupList, hvs_eq], by simp, hxs2, hvfT, hvf2⟩
                · right; right
                  exact ⟨[], xs2, xs3, hvT, by simp [dupList, hvs_eq], by simp, hxs2, hxs3⟩
              · have hv_ge4 : 4 ≤ v := by
                  have ⟨hge2, ⟨k, hk⟩⟩ := hTev v hvT
                  omega
                obtain ⟨huT, hu_e⟩ := hsp_u ⟨he1, he2⟩
                have he1_eq : e1 = v - 1 := by omega
                have he2_eq : e2 = 1 := by omega
                have hu_eq : u = v := by omega
                have hlen_lt : (w :: rest3).length < (v :: u :: w :: rest3).length := by simp
                have hodd' : (w :: rest3).length % 2 = 1 := by simp at hodd ⊢; omega
                have hndE' : (evenPos (w :: rest3)).Nodup := by
                  simp only [evenPos, List.nodup_cons] at hndE; exact hndE.2
                have hndO' : (oddPos (w :: rest3)).Nodup := by
                  simp only [oddPos, List.nodup_cons] at hndO; exact hndO.2
                rw [he2_eq] at hch' hsp'
                rcases ih (w :: rest3) hlen_lt es2 hch' hsp' hodd' hndE' hndO' with
                  ⟨xs, hxs_eq, hxs_T⟩ |
                  ⟨xs1, xs2, vf, h2T, hxs_eq, hxs1, hxs2, hvfT, hvf2⟩ |
                  ⟨xs1, xs2, xs3, h2T, hxs_eq, hxs1, hxs2, hxs3⟩
                · left
                  refine ⟨v :: xs, by simp [dupList, hu_eq, hxs_eq], ?_⟩
                  intro x hx; rw [List.mem_cons] at hx
                  rcases hx with rfl | hx; exact ⟨hvT, hv2⟩; exact hxs_T x hx
                · right; left
                  refine ⟨v :: xs1, xs2, vf, h2T, by simp [dupList, hu_eq, hxs_eq], ?_, hxs2, hvfT, hvf2⟩
                  intro x hx; rw [List.mem_cons] at hx
                  rcases hx with rfl | hx; exact ⟨hvT, hv2⟩; exact hxs1 x hx
                · right; right
                  refine ⟨v :: xs1, xs2, xs3, h2T, by simp [dupList, hu_eq, hxs_eq], ?_, hxs2, hxs3⟩
                  intro x hx; rw [List.mem_cons] at hx
                  rcases hx with rfl | hx; exact ⟨hvT, hv2⟩; exact hxs1 x hx

-- General V-mode suffix (allowing at most one U(2) and one V(2))
lemma classify_V_gen {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t) :
    ∀ (vs es : List ℕ),
      ChainRel 1 vs es 0 → WeakSplitOk T 1 vs es 0 →
      vs.length % 2 = 0 → (evenPos vs).Nodup → (oddPos vs).Nodup →
      (∃ xs v, vs = dupList xs ++ [v, v - 1] ∧ (∀ x ∈ xs, x ∈ T ∧ x ≠ 2) ∧ v ∈ T ∧ v ≠ 2) ∨
      (∃ xs1 xs2, 2 ∈ T ∧ vs = dupList xs1 ++ [2] ++ dupList xs2 ++ [1] ∧
        (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2)) ∨
      (∃ xs1 xs2 xs3 v, 2 ∈ T ∧ vs = dupList xs1 ++ [2] ++ dupList xs2 ++ [2] ++ dupList xs3 ++ [v, v - 1] ∧
        (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2) ∧
        (∀ x ∈ xs3, x ∈ T ∧ x ≠ 2) ∧ v ∈ T ∧ v ≠ 2) := by
  intro vs
  refine list_strong_rec (fun vs => ∀ es, ChainRel 1 vs es 0 → WeakSplitOk T 1 vs es 0 →
      vs.length % 2 = 0 → (evenPos vs).Nodup → (oddPos vs).Nodup →
      (∃ xs v, vs = dupList xs ++ [v, v - 1] ∧ (∀ x ∈ xs, x ∈ T ∧ x ≠ 2) ∧ v ∈ T ∧ v ≠ 2) ∨
      (∃ xs1 xs2, 2 ∈ T ∧ vs = dupList xs1 ++ [2] ++ dupList xs2 ++ [1] ∧
        (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2)) ∨
      (∃ xs1 xs2 xs3 v, 2 ∈ T ∧ vs = dupList xs1 ++ [2] ++ dupList xs2 ++ [2] ++ dupList xs3 ++ [v, v - 1] ∧
        (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2) ∧
        (∀ x ∈ xs3, x ∈ T ∧ x ≠ 2) ∧ v ∈ T ∧ v ≠ 2))
    (fun vs ih => ?_) vs
  intro es hch hsp heven hndE hndO
  cases vs with
    | nil => simp [ChainRel] at hch
    | cons u rest =>
      cases rest with
      | nil => simp at heven
      | cons v rest2 =>
        cases es with
        | nil => simp [ChainRel] at hch
        | cons e1 es1 =>
          obtain ⟨he1, hu1, hch1⟩ := hch
          obtain ⟨hsp_u, hsp1⟩ := hsp
          obtain ⟨huT, _⟩ := hsp_u ⟨by omega, he1⟩
          by_cases hu2 : u = 2
          · subst hu2
            have he1_eq : e1 = 1 := by omega
            have hnoU2 : 2 ∉ oddPos (v :: rest2) := by
              simp only [evenPos_cons, List.nodup_cons] at hndE
              exact hndE.1
            have hodd_u : (v :: rest2).length % 2 = 1 := by simp at heven ⊢; omega
            rw [he1_eq] at hch1 hsp1
            rcases classify_U_noU2 hTev (v :: rest2) es1 hch1 hsp1 hodd_u hnoU2 with
              ⟨xs2, hvs_eq, hxs2⟩ | ⟨xs2, xs3, vf, _, hvs_eq, hxs2, hxs3, hvfT, hvf2⟩
            · right; left
              exact ⟨[], xs2, huT, by simp [dupList, hvs_eq], by simp, hxs2⟩
            · right; right
              exact ⟨[], xs2, xs3, vf, huT, by simp [dupList, hvs_eq], by simp, hxs2, hxs3, hvfT, hvf2⟩
          · have hu_ge4 : 4 ≤ u := by
              have ⟨hge2, ⟨k, hk⟩⟩ := hTev u huT
              omega
            have he1_eq : e1 = u - 1 := by omega
            cases rest2 with
            | nil =>
              cases es1 with
              | nil =>
                simp only [ChainRel] at hch1
                left; exact ⟨[], u, by simp [dupList]; omega, by simp, huT, hu2⟩
              | cons _ _ => simp [ChainRel] at hch1
            | cons w rest3 =>
              cases es1 with
              | nil => simp [ChainRel] at hch1
              | cons e2 es2 =>
                obtain ⟨he2, hv1, hch2⟩ := hch1
                obtain ⟨hsp_v, hsp2⟩ := hsp1
                obtain ⟨_, hv_e⟩ := hsp_v ⟨he1, he2⟩
                have he2_eq : e2 = 1 := by omega
                have hv_eq : v = u := by omega
                have hlen_lt : (w :: rest3).length < (u :: v :: w :: rest3).length := by simp
                have heven' : (w :: rest3).length % 2 = 0 := by simp at heven ⊢; omega
                have hndE' : (evenPos (w :: rest3)).Nodup := by
                  simp only [evenPos, List.nodup_cons] at hndE; exact hndE.2
                have hndO' : (oddPos (w :: rest3)).Nodup := by
                  simp only [oddPos, List.nodup_cons] at hndO; exact hndO.2
                rw [he2_eq] at hch2 hsp2
                rcases ih (w :: rest3) hlen_lt es2 hch2 hsp2 heven' hndE' hndO' with
                  ⟨xs, vf, hxs_eq, hxs_T, hvfT, hvf2⟩ |
                  ⟨xs1, xs2, h2T, hxs_eq, hxs1, hxs2⟩ |
                  ⟨xs1, xs2, xs3, vf, h2T, hxs_eq, hxs1, hxs2, hxs3, hvfT, hvf2⟩
                · left
                  refine ⟨u :: xs, vf, by simp [dupList, hv_eq, hxs_eq], ?_, hvfT, hvf2⟩
                  intro x hx; rw [List.mem_cons] at hx
                  rcases hx with rfl | hx; exact ⟨huT, hu2⟩; exact hxs_T x hx
                · right; left
                  refine ⟨u :: xs1, xs2, h2T, by simp [dupList, hv_eq, hxs_eq], ?_, hxs2⟩
                  intro x hx; rw [List.mem_cons] at hx
                  rcases hx with rfl | hx; exact ⟨huT, hu2⟩; exact hxs1 x hx
                · right; right
                  refine ⟨u :: xs1, xs2, xs3, vf, h2T, by simp [dupList, hv_eq, hxs_eq], ?_, hxs2, hxs3, hvfT, hvf2⟩
                  intro x hx; rw [List.mem_cons] at hx
                  rcases hx with rfl | hx; exact ⟨huT, hu2⟩; exact hxs1 x hx

-- Master classification of ANY valid dyadic UV-block!
lemma classify_valid_UV_block {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t)
    {b : Block} (hv : b.valid) (hsp : b.splitOk T) (huv : b.isUV = true)
    (hndU : b.uLabels.Nodup) (hndV : b.vLabels.Nodup) :
    (∃ x, 0 < x ∧ b = blkIso x) ∨
    (∃ xs, (∀ x ∈ xs, x ∈ T ∧ x ≠ 2) ∧ b = blkU1 xs) ∨
    (∃ u xs v, u ∈ T ∧ u ≠ 2 ∧ v ∈ T ∧ v ≠ 2 ∧ (∀ x ∈ xs, x ∈ T ∧ x ≠ 2) ∧ b = blkB u xs v) ∨
    (∃ xs1 xs2 xs3, 2 ∈ T ∧ (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2) ∧
      (∀ x ∈ xs3, x ∈ T ∧ x ≠ 2) ∧ b = blkP1 xs1 xs2 xs3) ∨
    (∃ u xs2 xs3 xs4 v, 2 ∈ T ∧ u ∈ T ∧ u ≠ 2 ∧ v ∈ T ∧ v ≠ 2 ∧
      (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs3, x ∈ T ∧ x ≠ 2) ∧ (∀ x ∈ xs4, x ∈ T ∧ x ≠ 2) ∧
      b = blkP2 u xs2 xs3 xs4 v) ∨
    (∃ xs1 xs2 v, 2 ∈ T ∧ v ∈ T ∧ v ≠ 2 ∧ (∀ x ∈ xs1, x ∈ T ∧ x ≠ 2) ∧
      (∀ x ∈ xs2, x ∈ T ∧ x ≠ 2) ∧ b = blkP3a xs1 xs2 v) ∨
    (∃ u xs3 xs4, 2 ∈ T ∧ u ∈ T ∧ u ≠ 2 ∧ (∀ x ∈ xs3, x ∈ T ∧ x ≠ 2) ∧
      (∀ x ∈ xs4, x ∈ T ∧ x ≠ 2) ∧ b = blkP3b u xs3 xs4) := by
  have hsu : b.startU = true := ((Block.isUV_iff b).mp huv).1
  have heven : b.vs.length % 2 = 0 := (Block.uLabels_length_of_isUV huv).2
  cases b with
  | mk su vs =>
    simp only at hsu heven
    subst hsu
    unfold Block.uLabels at hndU
    unfold Block.vLabels at hndV
    simp only [↓reduceIte] at hndU hndV
    unfold Block.valid at hv
    unfold Block.splitOk at hsp
    cases vs with
    | nil => simp [ChainRel] at hv
    | cons u0 rest =>
      cases rest with
      | nil => simp at heven
      | cons v0 rest2 =>
        cases hes : Block.edges ⟨true, u0 :: v0 :: rest2⟩ with
        | nil => rw [hes] at hv; simp [ChainRel] at hv
        | cons e0 es0 =>
          rw [hes] at hv hsp
          obtain ⟨he0, hu0, hch1⟩ := hv
          obtain ⟨_, hsp1⟩ := hsp
          cases rest2 with
          | nil =>
            cases es0 with
            | nil =>
              simp only [ChainRel] at hch1
              left
              refine ⟨u0, by omega, ?_⟩
              simp only [blkIso, Block.mk.injEq, true_and]
              have : v0 = u0 := by omega
              rw [this]
            | cons _ _ => simp [ChainRel] at hch1
          | cons u1 rest3 =>
            cases es0 with
            | nil => simp [ChainRel] at hch1
            | cons e1 es1 =>
              obtain ⟨he1, hv0, hch2⟩ := hch1
              obtain ⟨hsp_v0, hsp2⟩ := hsp1
              obtain ⟨hv0T, hv0_e⟩ := hsp_v0 ⟨he0, he1⟩
              have hu0_eq : u0 = e0 := by omega
              by_cases he0_1 : e0 = 1
              · have hodd_v : (v0 :: u1 :: rest3).length % 2 = 1 := by simp at heven ⊢; omega
                have hndE_v : (evenPos (v0 :: u1 :: rest3)).Nodup := by
                  simpa [oddPos_cons] using hndV
                have hndO_v : (oddPos (v0 :: u1 :: rest3)).Nodup := by
                  simp only [evenPos_cons, List.nodup_cons] at hndU
                  exact hndU.2
                have hch_v : ChainRel 1 (v0 :: u1 :: rest3) (e1 :: es1) 0 := by
                  rw [← he0_1]; exact ⟨he1, hv0, hch2⟩
                have hsp_v' : WeakSplitOk T 1 (v0 :: u1 :: rest3) (e1 :: es1) 0 := by
                  rw [← he0_1]; exact ⟨hsp_v0, hsp2⟩
                rcases classify_U_gen hTev (v0 :: u1 :: rest3) (e1 :: es1) hch_v hsp_v'
                    hodd_v hndE_v hndO_v with
                  ⟨xs, hvs_eq, hxsT⟩ |
                  ⟨xs1, xs2, vf, h2T, hvs_eq, hxs1, hxs2, hvfT, hvf2⟩ |
                  ⟨xs1, xs2, xs3, h2T, hvs_eq, hxs1, hxs2, hxs3⟩
                · right; left
                  exact ⟨xs, hxsT, by simp [blkU1, hu0_eq, he0_1, hvs_eq]⟩
                · right; right; right; right; right; left
                  exact ⟨xs1, xs2, vf, h2T, hvfT, hvf2, hxs1, hxs2,
                    by simp [blkP3a, hu0_eq, he0_1, hvs_eq]⟩
                · right; right; right; left
                  exact ⟨xs1, xs2, xs3, h2T, hxs1, hxs2, hxs3,
                    by simp [blkP1, hu0_eq, he0_1, hvs_eq]⟩
              · have he1_1 : e1 = 1 := by omega
                have hv0_ne2 : v0 ≠ 2 := by omega
                have hu0_v0 : u0 = v0 - 1 := by omega
                have hev_u : (u1 :: rest3).length % 2 = 0 := by simp at heven ⊢; omega
                have hndE_u : (evenPos (u1 :: rest3)).Nodup := by
                  simp only [evenPos, List.nodup_cons] at hndU; exact hndU.2
                have hndO_u : (oddPos (u1 :: rest3)).Nodup := by
                  simp only [oddPos, List.nodup_cons] at hndV; exact hndV.2
                rw [he1_1] at hch2 hsp2
                rcases classify_V_gen hTev (u1 :: rest3) es1 hch2 hsp2 hev_u hndE_u hndO_u with
                  ⟨xs, vf, hvs_eq, hxsT, hvfT, hvf2⟩ |
                  ⟨xs3, xs4, h2T, hvs_eq, hxs3, hxs4⟩ |
                  ⟨xs2, xs3, xs4, vf, h2T, hvs_eq, hxs2, hxs3, hxs4, hvfT, hvf2⟩
                · right; right; left
                  exact ⟨v0, xs, vf, hv0T, hv0_ne2, hvfT, hvf2, hxsT,
                    by simp [blkB, hu0_v0, hvs_eq]⟩
                · right; right; right; right; right; right
                  exact ⟨v0, xs3, xs4, h2T, hv0T, hv0_ne2, hxs3, hxs4,
                    by simp [blkP3b, hu0_v0, hvs_eq]⟩
                · right; right; right; right; left
                  exact ⟨v0, xs2, xs3, xs4, vf, h2T, hv0T, hv0_ne2, hvfT, hvf2, hxs2, hxs3, hxs4,
                    by simp [blkP2, hu0_v0, hvs_eq]⟩

-- Permutation sign helper: listSign U * listSign V = π.sign
lemma listInv_map_succ (L : List ℕ) : listInv (L.map (· + 1)) = listInv L := by
  induction L with
  | nil => simp [listInv]
  | cons x xs ih =>
    simp only [List.map_cons, listInv, ih]
    congr 1
    rw [List.filter_map, List.length_map]
    congr 2
    funext y
    simp

lemma listSign_map_succ (L : List ℕ) : listSign (L.map (· + 1)) = listSign L := by
  unfold listSign; rw [listInv_map_succ]

lemma perm_of_list_perm_Icc {n : ℕ} {L : List ℕ} (h : L.Perm ((List.range n).map (· + 1))) :
    ∃ a : Perm (Fin n), List.ofFn (fun i => (a i).val + 1) = L := by
  have hlen : L.length = n := by simpa using h.length_eq
  have hnd : L.Nodup := h.nodup_iff.mpr (List.nodup_range.map fun _ _ h' => by omega)
  have hmem : ∀ i : Fin n, 1 ≤ L[i.val]'(by omega) ∧ L[i.val]'(by omega) ≤ n := by
    intro i
    have hm : L[i.val]'(by omega) ∈ (List.range n).map (· + 1) :=
      h.subset (List.getElem_mem (by omega))
    obtain ⟨k, hk, heq⟩ := List.mem_map.mp hm
    have := List.mem_range.mp hk
    omega
  let f : Fin n → Fin n := fun i => ⟨L[i.val]'(by omega) - 1, by have := hmem i; omega⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have h1 : L[i.val]'(by omega) - 1 = L[j.val]'(by omega) - 1 := congrArg Fin.val hij
    have h2 : L[i.val]'(by omega) = L[j.val]'(by omega) := by
      have hi := hmem i; have hj := hmem j; omega
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h2)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    have hi := hmem ⟨i, by omega⟩
    simp only [Equiv.ofBijective_apply, f] at hi ⊢
    omega

lemma listSign_mul_eq_perm_sign {n : ℕ} {U V : List ℕ}
    (hU : U.Perm ((List.range n).map (· + 1))) (hV : V.Perm ((List.range n).map (· + 1)))
    (π : Perm (Fin n))
    (hπ : ∀ i (_hi : i < n),
      ∃ (hu : i < U.length) (hv : i < V.length) (hlt : U[i]'hu - 1 < n),
        (π ⟨U[i]'hu - 1, hlt⟩).val + 1 = V[i]'hv) :
    listSign U * listSign V = (π.sign : ℤ) := by
  obtain ⟨a, ha⟩ := perm_of_list_perm_Icc hU
  obtain ⟨b, hb⟩ := perm_of_list_perm_Icc hV
  have hU_sign : listSign U = (a.sign : ℤ) := by
    have hmap : U = (List.ofFn fun i : Fin n => (a i).val).map (· + 1) := by
      rw [← ha, List.map_ofFn]; rfl
    rw [hmap, listSign_map_succ]
    cases n with
    | zero =>
      have : a = 1 := Subsingleton.elim a 1
      subst this; simp [listSign, listInv]
    | succ m => exact (perm_sign_eq_listSign a).symm
  have hV_sign : listSign V = (b.sign : ℤ) := by
    have hmap : V = (List.ofFn fun i : Fin n => (b i).val).map (· + 1) := by
      rw [← hb, List.map_ofFn]; rfl
    rw [hmap, listSign_map_succ]
    cases n with
    | zero =>
      have : b = 1 := Subsingleton.elim b 1
      subst this; simp [listSign, listInv]
    | succ m => exact (perm_sign_eq_listSign b).symm
  have hπ_eq : π = b * a⁻¹ := by
    ext x
    let i : Fin n := a.symm x
    obtain ⟨hu, hv, hlt, hval⟩ := hπ i.val i.isLt
    have hUi : U[i.val]'hu = (a i).val + 1 := by
      have := congrArg (fun l => l[i.val]?) ha
      rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem hu,
        List.getElem_ofFn, Option.some.injEq] at this
      exact this.symm
    have hVi : V[i.val]'hv = (b i).val + 1 := by
      have := congrArg (fun l => l[i.val]?) hb
      rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem hv,
        List.getElem_ofFn, Option.some.injEq] at this
      exact this.symm
    have hsub : (⟨U[i.val]'hu - 1, hlt⟩ : Fin n) = x := by
      apply Fin.ext
      simp only [hUi, Nat.add_sub_cancel, i, Equiv.apply_symm_apply]
    rw [hsub, hVi] at hval
    simp only [Perm.mul_apply, Perm.inv_def]
    change (π x).val = (b i).val
    omega
  rw [hU_sign, hV_sign, hπ_eq, map_mul, map_inv, Units.val_mul,
    show ((a.sign)⁻¹ : ℤˣ) = a.sign from Int.units_inv_eq_self a.sign, mul_comm]

-- Explicit cycle permutation: cyclePerm x [y1, ..., yr] maps x ↦ y1 ↦ ... ↦ yr ↦ x
def cyclePerm {α : Type*} [DecidableEq α] (x : α) : List α → Perm α
  | [] => 1
  | y :: ys => cyclePerm x ys * Equiv.swap x y

lemma cyclePerm_sign {α : Type*} [Fintype α] [DecidableEq α] (x : α) (ys : List α)
    (hnd : (x :: ys).Nodup) :
    ((cyclePerm x ys).sign : ℤ) = (-1 : ℤ) ^ ys.length := by
  induction ys with
  | nil => simp [cyclePerm]
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    have hne : x ≠ y := fun h => hnd.1 (h ▸ List.mem_cons_self)
    have hnd' : (x :: ys).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_cons_of_mem y hm), (List.nodup_cons.mp hnd.2).2⟩
    simp only [cyclePerm, map_mul, Units.val_mul, Equiv.Perm.sign_swap hne, ih hnd',
      List.length_cons, pow_succ]
    simp

lemma cyclePerm_apply_outside {α : Type*} [DecidableEq α] (x : α) (ys : List α) {z : α}
    (hx : z ≠ x) (hys : z ∉ ys) : cyclePerm x ys z = z := by
  induction ys with
  | nil => simp [cyclePerm]
  | cons y ys ih =>
    have hzy : z ≠ y := fun h => hys (h ▸ List.mem_cons_self)
    have hzys : z ∉ ys := fun h => hys (List.mem_cons_of_mem y h)
    simp only [cyclePerm, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hzy, ih hzys]

lemma cyclePerm_apply_head {α : Type*} [DecidableEq α] (x y : α) (ys : List α)
    (hnd : (x :: y :: ys).Nodup) :
    cyclePerm x (y :: ys) x = y := by
  rw [List.nodup_cons] at hnd
  have hyx : y ≠ x := fun h => hnd.1 (h ▸ List.mem_cons_self)
  have hyys : y ∉ ys := (List.nodup_cons.mp hnd.2).1
  simp only [cyclePerm, Perm.mul_apply, Equiv.swap_apply_left]
  exact cyclePerm_apply_outside x ys hyx hyys

lemma cyclePerm_apply_pairs {α : Type*} [DecidableEq α] (x : α) (ys : List α)
    (hnd : (x :: ys).Nodup) :
    ∀ i (hi : i < (x :: ys).length),
      cyclePerm x ys ((x :: ys)[i]'hi) = (ys ++ [x])[i]'(by simpa using hi) := by
  induction ys with
  | nil =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [cyclePerm]
  | cons y ys ih =>
    intro i hi
    have hnd_xy := List.nodup_cons.mp hnd
    have hnd_y := List.nodup_cons.mp hnd_xy.2
    have hnd' : (x :: ys).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => hnd_xy.1 (List.mem_cons_of_mem y hm), hnd_y.2⟩
    cases i with
    | zero =>
      simpa using cyclePerm_apply_head x y ys hnd
    | succ j =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, cyclePerm, Perm.mul_apply,
          Equiv.swap_apply_right]
        have h0 := ih hnd' 0 (by simp)
        simpa using h0
      | succ k =>
        have hk : k + 1 < (x :: ys).length := by simp at hi ⊢; omega
        have hmem_ys : ys[k]'(by simp at hk; omega) ∈ ys := List.getElem_mem _
        have hne_x : ys[k]'(by simp at hk; omega) ≠ x := fun h =>
          hnd_xy.1 (List.mem_cons_of_mem y (h ▸ hmem_ys))
        have hne_y : ys[k]'(by simp at hk; omega) ≠ y := fun h => hnd_y.1 (h ▸ hmem_ys)
        have hstep := ih hnd' (k + 1) hk
        simp only [List.getElem_cons_succ, cyclePerm, Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hne_x hne_y]
        simpa using hstep

end BlockClassify

/- Section 6B: Constructor properties, active-block sign/revSign, and power-series compositions -/

section BlockProps

def dupEdges : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x - 1) :: 1 :: dupEdges xs

lemma ChainRel_dupList_append {xs rest es_r : List ℕ}
    (hxs : ∀ x ∈ xs, 2 ≤ x) (hrest : ChainRel 1 rest es_r 0) :
    ChainRel 1 (dupList xs ++ rest) (dupEdges xs ++ es_r) 0 := by
  induction xs with
  | nil => simpa [dupList, dupEdges] using hrest
  | cons x xs ih =>
    have hx : 2 ≤ x := hxs x List.mem_cons_self
    have hih := ih fun y hy => hxs y (List.mem_cons_of_mem x hy)
    cases htail : dupList xs ++ rest with
    | nil => rw [htail] at hih; simp [ChainRel] at hih
    | cons w ws =>
      rw [htail] at hih
      simp only [dupList, dupEdges, List.cons_append]
      rw [htail]
      refine ⟨by omega, by omega, by omega, by omega, hih⟩

lemma WeakSplitOk_dupList_append {T : Finset ℕ} {xs rest es_r : List ℕ}
    (hxs : ∀ x ∈ xs, x ∈ T ∧ 2 ≤ x) (hrest : WeakSplitOk T 1 rest es_r 0)
    (hne : rest ≠ []) :
    WeakSplitOk T 1 (dupList xs ++ rest) (dupEdges xs ++ es_r) 0 := by
  induction xs with
  | nil => simpa [dupList, dupEdges] using hrest
  | cons x xs ih =>
    have hx := hxs x List.mem_cons_self
    have hih := ih fun y hy => hxs y (List.mem_cons_of_mem x hy)
    have hne_t : dupList xs ++ rest ≠ [] := fun h => hne (List.append_eq_nil_iff.mp h).2
    cases htail : dupList xs ++ rest with
    | nil => exact (hne_t htail).elim
    | cons w ws =>
      rw [htail] at hih
      simp only [dupList, dupEdges, List.cons_append]
      rw [htail]
      refine ⟨fun _ => ⟨hx.1, Or.inl rfl⟩, fun _ => ⟨hx.1, Or.inr rfl⟩, hih⟩

lemma splitVertsU_dupList_append (u : Bool) (xs rest es_r : List ℕ)
    (hxs : ∀ x ∈ xs, 2 ≤ x) (hne : rest ≠ []) :
    splitVertsU u 1 (dupList xs ++ rest) (dupEdges xs ++ es_r) 0 =
      xs ++ splitVertsU u 1 rest es_r 0 := by
  induction xs with
  | nil => simp [dupList, dupEdges]
  | cons x xs ih =>
    have hx : 2 ≤ x := hxs x List.mem_cons_self
    have hih := ih fun y hy => hxs y (List.mem_cons_of_mem x hy)
    have hne_t : dupList xs ++ rest ≠ [] := fun h => hne (List.append_eq_nil_iff.mp h).2
    cases htail : dupList xs ++ rest with
    | nil => exact (hne_t htail).elim
    | cons w ws =>
      rw [htail] at hih
      simp only [dupList, dupEdges, List.cons_append]
      rw [htail]
      simp only [splitVertsU, show 0 < x - 1 by omega, show (0 : ℕ) < 1 by omega, and_true,
        Bool.not_not]
      rw [hih]
      cases u <;> simp

lemma list_sum_odd_mod_two (L : List ℕ) (hodd : ∀ x ∈ L, x % 2 = 1) :
    L.sum % 2 = L.length % 2 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := hodd x List.mem_cons_self
    have hxs := ih fun y hy => hodd y (List.mem_cons_of_mem x hy)
    simp only [List.sum_cons, List.length_cons]
    omega

lemma list_sum_even_mod_two (L : List ℕ) (heven : ∀ x ∈ L, x % 2 = 0) :
    L.sum % 2 = 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := heven x List.mem_cons_self
    have hxs := ih fun y hy => heven y (List.mem_cons_of_mem x hy)
    simp only [List.sum_cons]
    omega

lemma ChainRel_edges_odd {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t) :
    ∀ {prev : ℕ} {vs es : List ℕ},
      ChainRel prev vs es 0 → WeakSplitOk T prev vs es 0 →
      (prev = 0 → ∀ v, vs.head? = some v → v % 2 = 1) →
      (0 < prev → prev % 2 = 1) →
      ∀ e ∈ es, e % 2 = 1 := by
  intro prev vs
  induction vs generalizing prev with
  | nil => intro _ h; simp [ChainRel] at h
  | cons v rest ih =>
    cases rest with
    | nil =>
      intro es h _ _ _
      cases es with
      | nil => simp
      | cons _ _ => simp [ChainRel] at h
    | cons v2 rest2 =>
      intro es h hsp h0 hpos
      cases es with
      | nil => simp [ChainRel] at h
      | cons e es =>
        obtain ⟨he, hpe, hrest⟩ := h
        obtain ⟨hsp_v, hsp_rest⟩ := hsp
        have he_odd : e % 2 = 1 := by
          by_cases hp0 : prev = 0
          · have hv_odd := h0 hp0 v rfl
            omega
          · have hp_pos : 0 < prev := Nat.pos_of_ne_zero hp0
            have hp_odd := hpos hp_pos
            have hvT := (hsp_v ⟨hp_pos, he⟩).1
            obtain ⟨_, ⟨k, hk⟩⟩ := hTev v hvT
            omega
        intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact he_odd
        · exact ih hrest hsp_rest (fun h => by omega) (fun _ => he_odd) x hx

lemma active_block_hSum_and_revSign {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t)
    {b : Block} (hv : b.valid) (hsp : b.splitOk T) (huv : b.isUV = true)
    (hhead_odd : ∀ v, b.vs.head? = some v → v % 2 = 1)
    (hintU_T : ∀ x ∈ b.intU, x ∈ T) :
    b.hSum % 2 = (b.uLabels.length - 1) % 2 ∧
    revSign b = (-1 : ℤ) ^ (b.uLabels.length + 1) ∧
    (revSign b = -1 ↔ Even b.uLabels.length) := by
  have hsu : b.startU = true := ((Block.isUV_iff b).mp huv).1
  have heven : b.vs.length % 2 = 0 := (Block.uLabels_length_of_isUV huv).2
  have hedges_odd : ∀ e ∈ b.edges, e % 2 = 1 :=
    ChainRel_edges_odd hTev hv hsp (fun _ => hhead_odd) (fun h => by omega)
  have hodd_len : (oddPos b.edges).length = b.uLabels.length - 1 := by
    have hcl := ChainRel_length hv
    have hu_len : b.uLabels.length = (b.vs.length + 1) / 2 := by
      unfold Block.uLabels; simp [hsu, evenPos_length]
    rw [oddPos_length]
    omega
  have hhsum : b.hSum % 2 = (b.uLabels.length - 1) % 2 := by
    unfold Block.hSum
    simp only [hsu, ↓reduceIte]
    rw [list_sum_odd_mod_two (oddPos b.edges)
      (fun e he => hedges_odd e (List.Sublist.subset (oddPos_sublist b.edges) he)), hodd_len]
  have hu_sum_odd : b.uLabels.sum % 2 = 1 := by
    obtain ⟨v0, hv0⟩ := (Block.uLabels_eq_cons_intU_aux 0 b.vs b.edges hv heven).1 rfl
    have hv0_eq : b.vs.head? = some v0 := by
      cases hvs : b.vs with
      | nil => exact (Block.vs_ne_nil hv hvs).elim
      | cons a as =>
        rw [hvs, evenPos_cons, List.cons.injEq] at hv0
        simp [hv0.1]
    have hv0_odd := hhead_odd v0 hv0_eq
    have hu_eq : b.uLabels = v0 :: b.intU := by
      unfold Block.uLabels Block.intU
      simp only [hsu, ↓reduceIte]
      exact hv0
    have hint_ev : ∀ x ∈ b.intU, x % 2 = 0 := fun x hx => by
      obtain ⟨_, ⟨k, hk⟩⟩ := hTev x (hintU_T x hx)
      omega
    rw [hu_eq, List.sum_cons]
    have := list_sum_even_mod_two b.intU hint_ev
    omega
  have hrev : revSign b = (-1 : ℤ) ^ (b.uLabels.length + 1) := by
    unfold revSign
    apply neg_one_pow_add_mod
    omega
  have hrev_iff : revSign b = -1 ↔ Even b.uLabels.length := by
    rw [hrev]
    constructor
    · intro h
      have h1 : (-1 : ℤ) ^ (b.uLabels.length + 1) = (-1 : ℤ) ^ 1 := by simpa using h
      have hm := (neg_one_pow_eq_iff _ _).mp h1
      exact ⟨b.uLabels.length / 2, by omega⟩
    · rintro ⟨k, hk⟩
      rw [neg_one_pow_add_mod (b.uLabels.length + 1) 1 (by omega)]
      norm_num
  exact ⟨hhsum, hrev, hrev_iff⟩

-- Concrete properties of blkIso, blkU1, blkB, blkP1, blkP2, blkP3a, blkP3b!
lemma blkIso_props {T : Finset ℕ} {x : ℕ} (hx : 0 < x) :
    (blkIso x).valid ∧ (blkIso x).splitOk T ∧ (blkIso x).isUV = true ∧
    (blkIso x).uLabels = [x] ∧ (blkIso x).vLabels = [x] ∧
    (blkIso x).intU = [] ∧ (blkIso x).intV = [] ∧
    (blkIso x).hSum = 0 ∧ (revSign (blkIso x) = -1 ↔ Even x) := by
  refine ⟨?_, ?_, by simp [blkIso, Block.isUV, Block.endU], by simp [blkIso, Block.uLabels, evenPos],
    by simp [blkIso, Block.vLabels, oddPos],
    by simp [blkIso, Block.intU, Block.edges, Block.edgesAux, splitVertsU],
    by simp [blkIso, Block.intV, Block.edges, Block.edgesAux, splitVertsU],
    by simp [blkIso, Block.hSum, Block.edges, Block.edgesAux, oddPos], ?_⟩
  · simp [blkIso, Block.valid, Block.edges, Block.edgesAux, ChainRel, hx]
  · simp [blkIso, Block.splitOk, Block.edges, Block.edgesAux, WeakSplitOk]
  · unfold revSign
    simp only [blkIso, Block.uLabels, evenPos, ↓reduceIte, List.length_singleton,
      List.sum_singleton]
    constructor
    · intro h
      have hm := (neg_one_pow_eq_iff (1 + x) 1).mp (by simpa using h)
      exact ⟨x / 2, by omega⟩
    · rintro ⟨k, hk⟩
      rw [neg_one_pow_add_mod (1 + x) 1 (by omega)]
      norm_num

lemma blkU1_props {T : Finset ℕ} {xs : List ℕ} (hxs : ∀ x ∈ xs, x ∈ T ∧ 2 ≤ x) :
    (blkU1 xs).valid ∧ (blkU1 xs).splitOk T ∧ (blkU1 xs).isUV = true ∧
    (blkU1 xs).uLabels = 1 :: xs ∧ (blkU1 xs).vLabels = xs ++ [1] ∧
    (blkU1 xs).intU = xs ∧ (blkU1 xs).intV = xs := by
  have hch_tail : ChainRel 1 (dupList xs ++ [1]) (dupEdges xs) 0 := by
    simpa using ChainRel_dupList_append (fun x hx => (hxs x hx).2)
      (show ChainRel 1 [1] [] 0 by simp [ChainRel])
  have hch : ChainRel 0 (blkU1 xs).vs (1 :: dupEdges xs) 0 := by
    change ChainRel 0 (1 :: (dupList xs ++ [1])) (1 :: dupEdges xs) 0
    cases ht : dupList xs ++ [1] with
    | nil => simp at ht
    | cons w ws =>
      rw [ht] at hch_tail
      exact ⟨by omega, by omega, hch_tail⟩
  have hed : (blkU1 xs).edges = 1 :: dupEdges xs := (ChainRel_edges_eq hch).symm
  have hval : (blkU1 xs).valid := by unfold Block.valid; rw [hed]; exact hch
  have hsp : (blkU1 xs).splitOk T := by
    unfold Block.splitOk
    rw [hed]
    have hsp_tail := WeakSplitOk_dupList_append hxs
      (show WeakSplitOk T 1 [1] [] 0 by simp [WeakSplitOk]) (List.cons_ne_nil 1 [])
    simp only [List.append_nil] at hsp_tail
    change WeakSplitOk T 0 (1 :: (dupList xs ++ [1])) (1 :: dupEdges xs) 0
    cases ht : dupList xs ++ [1] with
    | nil => simp at ht
    | cons w ws =>
      rw [ht] at hsp_tail
      exact ⟨fun ⟨h, _⟩ => by omega, hsp_tail⟩
  have huv : (blkU1 xs).isUV = true := by
    simp [blkU1, Block.isUV, Block.endU, dupList_length]
    omega
  have huL : (blkU1 xs).uLabels = 1 :: xs := by
    simp [blkU1, Block.uLabels, evenPos_cons, oddPos_append, dupList_length, oddPos_dupList, oddPos]
  have hvL : (blkU1 xs).vLabels = xs ++ [1] := by
    simp [blkU1, Block.vLabels, oddPos_cons, evenPos_append, dupList_length, evenPos_dupList, evenPos]
  have hiU : (blkU1 xs).intU = xs := by
    unfold Block.intU
    rw [hed]
    change splitVertsU true 0 (1 :: (dupList xs ++ [1])) (1 :: dupEdges xs) 0 = xs
    have h1 := splitVertsU_dupList_append false xs [1] [] (fun x hx => (hxs x hx).2) (List.cons_ne_nil 1 [])
    cases ht : dupList xs ++ [1] with
    | nil => simp at ht
    | cons w ws =>
      rw [ht] at h1
      simp only [splitVertsU, lt_self_iff_false, false_and, and_false, ↓reduceIte, List.nil_append,
        Bool.not_true]
      simpa [splitVertsU] using h1
  have hiV : (blkU1 xs).intV = xs := by
    unfold Block.intV
    rw [hed]
    change splitVertsU false 0 (1 :: (dupList xs ++ [1])) (1 :: dupEdges xs) 0 = xs
    have h1 := splitVertsU_dupList_append true xs [1] [] (fun x hx => (hxs x hx).2) (List.cons_ne_nil 1 [])
    cases ht : dupList xs ++ [1] with
    | nil => simp at ht
    | cons w ws =>
      rw [ht] at h1
      simp only [splitVertsU, Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append,
        Bool.not_false]
      simpa [splitVertsU] using h1
  exact ⟨hval, hsp, huv, huL, hvL, hiU, hiV⟩

lemma blkB_props {T : Finset ℕ} {u v : ℕ} {xs : List ℕ}
    (hu : u ∈ T ∧ 2 ≤ u) (hvT : v ∈ T ∧ 2 ≤ v) (hxs : ∀ x ∈ xs, x ∈ T ∧ 2 ≤ x) :
    (blkB u xs v).valid ∧ (blkB u xs v).splitOk T ∧ (blkB u xs v).isUV = true ∧
    (blkB u xs v).uLabels = (u - 1) :: xs ++ [v] ∧
    (blkB u xs v).vLabels = u :: xs ++ [v - 1] ∧
    (blkB u xs v).intU = xs ++ [v] ∧ (blkB u xs v).intV = u :: xs := by
  have hch_end : ChainRel 1 [v, v - 1] [v - 1] 0 := by
    simp only [ChainRel]; omega
  have hch_tail := ChainRel_dupList_append (fun x hx => (hxs x hx).2) hch_end
  have hch : ChainRel 0 (blkB u xs v).vs ((u - 1) :: 1 :: (dupEdges xs ++ [v - 1])) 0 := by
    change ChainRel 0 ((u - 1) :: u :: (dupList xs ++ [v, v - 1]))
      ((u - 1) :: 1 :: (dupEdges xs ++ [v - 1])) 0
    cases ht : dupList xs ++ [v, v - 1] with
    | nil => simp at ht
    | cons w ws =>
      rw [ht] at hch_tail
      exact ⟨by omega, by omega, by omega, by omega, hch_tail⟩
  have hed : (blkB u xs v).edges = (u - 1) :: 1 :: (dupEdges xs ++ [v - 1]) :=
    (ChainRel_edges_eq hch).symm
  have hval : (blkB u xs v).valid := by unfold Block.valid; rw [hed]; exact hch
  have hsp : (blkB u xs v).splitOk T := by
    unfold Block.splitOk
    rw [hed]
    have hsp_end : WeakSplitOk T 1 [v, v - 1] [v - 1] 0 := by
      simp only [WeakSplitOk]
      exact ⟨fun _ => ⟨hvT.1, Or.inl trivial⟩, by omega⟩
    have hsp_tail := WeakSplitOk_dupList_append hxs hsp_end (List.cons_ne_nil v [v - 1])
    change WeakSplitOk T 0 ((u - 1) :: u :: (dupList xs ++ [v, v - 1]))
      ((u - 1) :: 1 :: (dupEdges xs ++ [v - 1])) 0
    cases ht : dupList xs ++ [v, v - 1] with
    | nil => simp at ht
    | cons w ws =>
      rw [ht] at hsp_tail
      exact ⟨fun ⟨h, _⟩ => by omega, fun _ => ⟨hu.1, Or.inr rfl⟩, hsp_tail⟩
  have huv : (blkB u xs v).isUV = true := by
    simp [blkB, Block.isUV, Block.endU, dupList_length]
    omega
  have huL : (blkB u xs v).uLabels = (u - 1) :: xs ++ [v] := by
    simp [blkB, Block.uLabels, evenPos, evenPos_append, dupList_length, evenPos_dupList]
  have hvL : (blkB u xs v).vLabels = u :: xs ++ [v - 1] := by
    simp [blkB, Block.vLabels, oddPos, oddPos_append, dupList_length, oddPos_dupList]
  have hiU : (blkB u xs v).intU = xs ++ [v] := by
    unfold Block.intU
    rw [hed]
    change splitVertsU true 0 ((u - 1) :: u :: (dupList xs ++ [v, v - 1]))
      ((u - 1) :: 1 :: (dupEdges xs ++ [v - 1])) 0 = xs ++ [v]
    have h1 := splitVertsU_dupList_append true xs [v, v - 1] [v - 1]
      (fun x hx => (hxs x hx).2) (List.cons_ne_nil v [v - 1])
    cases ht : dupList xs ++ [v, v - 1] with
    | nil => simp at ht
    | cons w ws =>
      rw [ht] at h1
      simp only [splitVertsU, lt_self_iff_false, false_and, and_false, ↓reduceIte, List.nil_append,
        Bool.not_true, Bool.false_eq_true, Bool.not_false]
      rw [h1]
      simp [splitVertsU, show 0 < v - 1 by omega]
  have hiV : (blkB u xs v).intV = u :: xs := by
    unfold Block.intV
    rw [hed]
    change splitVertsU false 0 ((u - 1) :: u :: (dupList xs ++ [v, v - 1]))
      ((u - 1) :: 1 :: (dupEdges xs ++ [v - 1])) 0 = u :: xs
    have h1 := splitVertsU_dupList_append false xs [v, v - 1] [v - 1]
      (fun x hx => (hxs x hx).2) (List.cons_ne_nil v [v - 1])
    cases ht : dupList xs ++ [v, v - 1] with
    | nil => simp at ht
    | cons w ws =>
      rw [ht] at h1
      simp only [splitVertsU, Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append,
        Bool.not_false, Bool.not_true, show 0 < u - 1 by omega, show (0 : ℕ) < 1 by omega,
        and_self, List.singleton_append]
      rw [h1]
      simp [splitVertsU]
  exact ⟨hval, hsp, huv, huL, hvL, hiU, hiV⟩

lemma blkP1_props {T : Finset ℕ} {xs1 xs2 xs3 : List ℕ}
    (h2T : 2 ∈ T) (h1 : ∀ x ∈ xs1, x ∈ T ∧ 2 ≤ x)
    (h2 : ∀ x ∈ xs2, x ∈ T ∧ 2 ≤ x) (h3 : ∀ x ∈ xs3, x ∈ T ∧ 2 ≤ x) :
    (blkP1 xs1 xs2 xs3).valid ∧ (blkP1 xs1 xs2 xs3).splitOk T ∧ (blkP1 xs1 xs2 xs3).isUV = true ∧
    (blkP1 xs1 xs2 xs3).uLabels = 1 :: xs1 ++ xs2 ++ [2] ++ xs3 ∧
    (blkP1 xs1 xs2 xs3).vLabels = xs1 ++ [2] ++ xs2 ++ xs3 ++ [1] ∧
    (blkP1 xs1 xs2 xs3).intU = xs1 ++ xs2 ++ [2] ++ xs3 ∧
    (blkP1 xs1 xs2 xs3).intV = xs1 ++ [2] ++ xs2 ++ xs3 := by
  have hc3 : ChainRel 1 (dupList xs3 ++ [1]) (dupEdges xs3) 0 := by
    simpa using ChainRel_dupList_append (fun x hx => (h3 x hx).2)
      (show ChainRel 1 [1] [] 0 by simp [ChainRel])
  have hc2' : ChainRel 1 (2 :: (dupList xs3 ++ [1])) (1 :: dupEdges xs3) 0 := by
    cases ht : dupList xs3 ++ [1] with
    | nil => simp at ht
    | cons w ws => rw [ht] at hc3; exact ⟨by omega, by omega, hc3⟩
  have hc2 := ChainRel_dupList_append (fun x hx => (h2 x hx).2) hc2'
  have hc1' : ChainRel 1 (2 :: (dupList xs2 ++ (2 :: (dupList xs3 ++ [1]))))
      (1 :: (dupEdges xs2 ++ (1 :: dupEdges xs3))) 0 := by
    cases ht : dupList xs2 ++ (2 :: (dupList xs3 ++ [1])) with
    | nil => simp at ht
    | cons w ws => rw [ht] at hc2; exact ⟨by omega, by omega, hc2⟩
  have hc1 := ChainRel_dupList_append (fun x hx => (h1 x hx).2) hc1'
  let es := 1 :: (dupEdges xs1 ++ (1 :: (dupEdges xs2 ++ (1 :: dupEdges xs3))))
  have hvs_eq : (blkP1 xs1 xs2 xs3).vs =
      1 :: (dupList xs1 ++ (2 :: (dupList xs2 ++ (2 :: (dupList xs3 ++ [1]))))) := by
    simp [blkP1, List.append_assoc]
  have hch : ChainRel 0 (blkP1 xs1 xs2 xs3).vs es 0 := by
    rw [hvs_eq]
    cases ht : dupList xs1 ++ (2 :: (dupList xs2 ++ (2 :: (dupList xs3 ++ [1])))) with
    | nil => simp at ht
    | cons w ws => rw [ht] at hc1; exact ⟨by omega, by omega, hc1⟩
  have hed : (blkP1 xs1 xs2 xs3).edges = es := (ChainRel_edges_eq hch).symm
  have hval : (blkP1 xs1 xs2 xs3).valid := by unfold Block.valid; rw [hed]; exact hch
  have hsp : (blkP1 xs1 xs2 xs3).splitOk T := by
    unfold Block.splitOk
    rw [hed, hvs_eq]
    have hs3 := WeakSplitOk_dupList_append h3
      (show WeakSplitOk T 1 [1] [] 0 by simp [WeakSplitOk]) (List.cons_ne_nil 1 [])
    simp only [List.append_nil] at hs3
    have hs2' : WeakSplitOk T 1 (2 :: (dupList xs3 ++ [1])) (1 :: dupEdges xs3) 0 := by
      cases ht : dupList xs3 ++ [1] with
      | nil => simp at ht
      | cons w ws => rw [ht] at hs3; exact ⟨fun _ => ⟨h2T, Or.inl rfl⟩, hs3⟩
    have hs2 := WeakSplitOk_dupList_append h2 hs2' (List.cons_ne_nil 2 _)
    have hs1' : WeakSplitOk T 1 (2 :: (dupList xs2 ++ (2 :: (dupList xs3 ++ [1]))))
        (1 :: (dupEdges xs2 ++ (1 :: dupEdges xs3))) 0 := by
      cases ht : dupList xs2 ++ (2 :: (dupList xs3 ++ [1])) with
      | nil => simp at ht
      | cons w ws => rw [ht] at hs2; exact ⟨fun _ => ⟨h2T, Or.inl rfl⟩, hs2⟩
    have hs1 := WeakSplitOk_dupList_append h1 hs1' (List.cons_ne_nil 2 _)
    cases ht : dupList xs1 ++ (2 :: (dupList xs2 ++ (2 :: (dupList xs3 ++ [1])))) with
    | nil => simp at ht
    | cons w ws => rw [ht] at hs1; exact ⟨fun ⟨h, _⟩ => by omega, hs1⟩
  have huv : (blkP1 xs1 xs2 xs3).isUV = true := by
    simp [blkP1, Block.isUV, Block.endU, dupList_length]
    omega
  have huL : (blkP1 xs1 xs2 xs3).uLabels = 1 :: xs1 ++ xs2 ++ [2] ++ xs3 := by
    unfold Block.uLabels
    simp [blkP1, evenPos_cons, oddPos_append, evenPos_append, dupList_length,
      oddPos_dupList, evenPos_dupList, oddPos_cons, oddPos, List.append_assoc]
  have hvL : (blkP1 xs1 xs2 xs3).vLabels = xs1 ++ [2] ++ xs2 ++ xs3 ++ [1] := by
    unfold Block.vLabels
    simp [blkP1, oddPos_cons, evenPos_append, oddPos_append, dupList_length,
      evenPos_dupList, oddPos_dupList, evenPos_cons, evenPos, List.append_assoc]
  have hiU : (blkP1 xs1 xs2 xs3).intU = xs1 ++ xs2 ++ [2] ++ xs3 := by
    unfold Block.intU
    rw [hed, hvs_eq]
    dsimp only [es]
    have hsp3 := splitVertsU_dupList_append false xs3 [1] [] (fun x hx => (h3 x hx).2) (List.cons_ne_nil 1 [])
    simp only [List.append_nil] at hsp3
    have hsp2 := splitVertsU_dupList_append true xs2 (2 :: (dupList xs3 ++ [1])) (1 :: dupEdges xs3)
      (fun x hx => (h2 x hx).2) (List.cons_ne_nil 2 _)
    have hsp1 := splitVertsU_dupList_append false xs1
      (2 :: (dupList xs2 ++ (2 :: (dupList xs3 ++ [1]))))
      (1 :: (dupEdges xs2 ++ (1 :: dupEdges xs3)))
      (fun x hx => (h1 x hx).2) (List.cons_ne_nil 2 _)
    have he1 : splitVertsU false 1 (2 :: (dupList xs2 ++ (2 :: (dupList xs3 ++ [1]))))
        (1 :: (dupEdges xs2 ++ (1 :: dupEdges xs3))) 0 = xs2 ++ [2] ++ xs3 := by
      cases ht2 : dupList xs2 ++ (2 :: (dupList xs3 ++ [1])) with
      | nil => simp at ht2
      | cons w2 ws2 =>
        rw [ht2] at hsp2
        simp only [splitVertsU, Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append,
          Bool.not_false]
        rw [hsp2]
        cases ht3 : dupList xs3 ++ [1] with
        | nil => simp at ht3
        | cons w3 ws3 =>
          rw [ht3] at hsp3
          simp only [splitVertsU, show (0 : ℕ) < 1 by omega, and_self, ↓reduceIte, Bool.not_true,
            List.singleton_append]
          rw [hsp3]
          simp [splitVertsU]
    cases ht1 : dupList xs1 ++ (2 :: (dupList xs2 ++ (2 :: (dupList xs3 ++ [1])))) with
    | nil => simp at ht1
    | cons w1 ws1 =>
      rw [ht1] at hsp1
      simp only [blkP1, splitVertsU, lt_self_iff_false, false_and, and_false, ↓reduceIte,
        List.nil_append, Bool.not_true]
      rw [hsp1, he1]
      simp [List.append_assoc]
  have hiV : (blkP1 xs1 xs2 xs3).intV = xs1 ++ [2] ++ xs2 ++ xs3 := by
    unfold Block.intV
    rw [hed, hvs_eq]
    dsimp only [es]
    have hsp3 := splitVertsU_dupList_append true xs3 [1] [] (fun x hx => (h3 x hx).2) (List.cons_ne_nil 1 [])
    simp only [List.append_nil] at hsp3
    have hsp2 := splitVertsU_dupList_append false xs2 (2 :: (dupList xs3 ++ [1])) (1 :: dupEdges xs3)
      (fun x hx => (h2 x hx).2) (List.cons_ne_nil 2 _)
    have hsp1 := splitVertsU_dupList_append true xs1
      (2 :: (dupList xs2 ++ (2 :: (dupList xs3 ++ [1]))))
      (1 :: (dupEdges xs2 ++ (1 :: dupEdges xs3)))
      (fun x hx => (h1 x hx).2) (List.cons_ne_nil 2 _)
    have he1 : splitVertsU true 1 (2 :: (dupList xs2 ++ (2 :: (dupList xs3 ++ [1]))))
        (1 :: (dupEdges xs2 ++ (1 :: dupEdges xs3))) 0 = [2] ++ xs2 ++ xs3 := by
      cases ht2 : dupList xs2 ++ (2 :: (dupList xs3 ++ [1])) with
      | nil => simp at ht2
      | cons w2 ws2 =>
        rw [ht2] at hsp2
        simp only [splitVertsU, show (0 : ℕ) < 1 by omega, and_self, ↓reduceIte, Bool.not_true,
          List.singleton_append]
        rw [hsp2]
        cases ht3 : dupList xs3 ++ [1] with
        | nil => simp at ht3
        | cons w3 ws3 =>
          rw [ht3] at hsp3
          simp only [splitVertsU, Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append,
            Bool.not_false]
          rw [hsp3]
          simp [splitVertsU]
    cases ht1 : dupList xs1 ++ (2 :: (dupList xs2 ++ (2 :: (dupList xs3 ++ [1])))) with
    | nil => simp at ht1
    | cons w1 ws1 =>
      rw [ht1] at hsp1
      simp only [blkP1, Bool.not_true, splitVertsU, Bool.false_eq_true, false_and, ↓reduceIte,
        List.nil_append, Bool.not_false]
      rw [hsp1, he1]
      simp [List.append_assoc]
  exact ⟨hval, hsp, huv, huL, hvL, hiU, hiV⟩

lemma blkP2_props {T : Finset ℕ} {u v : ℕ} {xs2 xs3 xs4 : List ℕ}
    (h2T : 2 ∈ T) (hu : u ∈ T ∧ 2 ≤ u) (hvT : v ∈ T ∧ 2 ≤ v)
    (h2 : ∀ x ∈ xs2, x ∈ T ∧ 2 ≤ x) (h3 : ∀ x ∈ xs3, x ∈ T ∧ 2 ≤ x)
    (h4 : ∀ x ∈ xs4, x ∈ T ∧ 2 ≤ x) :
    (blkP2 u xs2 xs3 xs4 v).valid ∧ (blkP2 u xs2 xs3 xs4 v).splitOk T ∧
    (blkP2 u xs2 xs3 xs4 v).isUV = true ∧
    (blkP2 u xs2 xs3 xs4 v).uLabels = [u - 1] ++ xs2 ++ [2] ++ xs3 ++ xs4 ++ [v] ∧
    (blkP2 u xs2 xs3 xs4 v).vLabels = [u] ++ xs2 ++ xs3 ++ [2] ++ xs4 ++ [v - 1] ∧
    (blkP2 u xs2 xs3 xs4 v).intU = xs2 ++ [2] ++ xs3 ++ xs4 ++ [v] ∧
    (blkP2 u xs2 xs3 xs4 v).intV = [u] ++ xs2 ++ xs3 ++ [2] ++ xs4 := by
  have hc_end : ChainRel 1 [v, v - 1] [v - 1] 0 := by simp only [ChainRel]; omega
  have hc4 := ChainRel_dupList_append (fun x hx => (h4 x hx).2) hc_end
  have hc3' : ChainRel 1 (2 :: (dupList xs4 ++ [v, v - 1])) (1 :: (dupEdges xs4 ++ [v - 1])) 0 := by
    cases ht : dupList xs4 ++ [v, v - 1] with
    | nil => simp at ht
    | cons w ws => rw [ht] at hc4; exact ⟨by omega, by omega, hc4⟩
  have hc3 := ChainRel_dupList_append (fun x hx => (h3 x hx).2) hc3'
  have hc2' : ChainRel 1 (2 :: (dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1]))))
      (1 :: (dupEdges xs3 ++ (1 :: (dupEdges xs4 ++ [v - 1])))) 0 := by
    cases ht : dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1])) with
    | nil => simp at ht
    | cons w ws => rw [ht] at hc3; exact ⟨by omega, by omega, hc3⟩
  have hc2 := ChainRel_dupList_append (fun x hx => (h2 x hx).2) hc2'
  let es := (u - 1) :: 1 :: (dupEdges xs2 ++ (1 :: (dupEdges xs3 ++ (1 :: (dupEdges xs4 ++ [v - 1])))))
  have hvs_eq : (blkP2 u xs2 xs3 xs4 v).vs =
      (u - 1) :: u :: (dupList xs2 ++ (2 :: (dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1]))))) := by
    simp [blkP2, List.append_assoc]
  have hch : ChainRel 0 (blkP2 u xs2 xs3 xs4 v).vs es 0 := by
    rw [hvs_eq]
    cases ht : dupList xs2 ++ (2 :: (dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1])))) with
    | nil => simp at ht
    | cons w ws => rw [ht] at hc2; exact ⟨by omega, by omega, by omega, by omega, hc2⟩
  have hed : (blkP2 u xs2 xs3 xs4 v).edges = es := (ChainRel_edges_eq hch).symm
  have hval : (blkP2 u xs2 xs3 xs4 v).valid := by unfold Block.valid; rw [hed]; exact hch
  have hsp : (blkP2 u xs2 xs3 xs4 v).splitOk T := by
    unfold Block.splitOk
    rw [hed, hvs_eq]
    have hs_end : WeakSplitOk T 1 [v, v - 1] [v - 1] 0 := by
      simp only [WeakSplitOk]; exact ⟨fun _ => ⟨hvT.1, Or.inl trivial⟩, by omega⟩
    have hs4 := WeakSplitOk_dupList_append h4 hs_end (List.cons_ne_nil v [v - 1])
    have hs3' : WeakSplitOk T 1 (2 :: (dupList xs4 ++ [v, v - 1])) (1 :: (dupEdges xs4 ++ [v - 1])) 0 := by
      cases ht : dupList xs4 ++ [v, v - 1] with
      | nil => simp at ht
      | cons w ws => rw [ht] at hs4; exact ⟨fun _ => ⟨h2T, Or.inl rfl⟩, hs4⟩
    have hs3 := WeakSplitOk_dupList_append h3 hs3' (List.cons_ne_nil 2 _)
    have hs2' : WeakSplitOk T 1 (2 :: (dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1]))))
        (1 :: (dupEdges xs3 ++ (1 :: (dupEdges xs4 ++ [v - 1])))) 0 := by
      cases ht : dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1])) with
      | nil => simp at ht
      | cons w ws => rw [ht] at hs3; exact ⟨fun _ => ⟨h2T, Or.inl rfl⟩, hs3⟩
    have hs2 := WeakSplitOk_dupList_append h2 hs2' (List.cons_ne_nil 2 _)
    cases ht : dupList xs2 ++ (2 :: (dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1])))) with
    | nil => simp at ht
    | cons w ws => rw [ht] at hs2; exact ⟨fun ⟨h, _⟩ => by omega, fun _ => ⟨hu.1, Or.inr rfl⟩, hs2⟩
  have huv : (blkP2 u xs2 xs3 xs4 v).isUV = true := by
    simp [blkP2, Block.isUV, Block.endU, dupList_length]
    omega
  have huL : (blkP2 u xs2 xs3 xs4 v).uLabels = [u - 1] ++ xs2 ++ [2] ++ xs3 ++ xs4 ++ [v] := by
    unfold Block.uLabels
    simp [blkP2, evenPos, evenPos_append, oddPos_append, dupList_length,
      evenPos_dupList, oddPos_dupList, evenPos_cons, oddPos_cons, List.append_assoc]
  have hvL : (blkP2 u xs2 xs3 xs4 v).vLabels = [u] ++ xs2 ++ xs3 ++ [2] ++ xs4 ++ [v - 1] := by
    unfold Block.vLabels
    simp [blkP2, oddPos, evenPos_append, oddPos_append, dupList_length,
      evenPos_dupList, oddPos_dupList, evenPos_cons, oddPos_cons, List.append_assoc]
  have hiU : (blkP2 u xs2 xs3 xs4 v).intU = xs2 ++ [2] ++ xs3 ++ xs4 ++ [v] := by
    unfold Block.intU
    rw [hed, hvs_eq]
    dsimp only [es]
    have hsp4 := splitVertsU_dupList_append true xs4 [v, v - 1] [v - 1]
      (fun x hx => (h4 x hx).2) (List.cons_ne_nil v [v - 1])
    have hsp3 := splitVertsU_dupList_append false xs3 (2 :: (dupList xs4 ++ [v, v - 1]))
      (1 :: (dupEdges xs4 ++ [v - 1])) (fun x hx => (h3 x hx).2) (List.cons_ne_nil 2 _)
    have hsp2 := splitVertsU_dupList_append true xs2
      (2 :: (dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1]))))
      (1 :: (dupEdges xs3 ++ (1 :: (dupEdges xs4 ++ [v - 1]))))
      (fun x hx => (h2 x hx).2) (List.cons_ne_nil 2 _)
    have he1 : splitVertsU true 1 (2 :: (dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1]))))
        (1 :: (dupEdges xs3 ++ (1 :: (dupEdges xs4 ++ [v - 1])))) 0 = [2] ++ xs3 ++ xs4 ++ [v] := by
      cases ht3 : dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1])) with
      | nil => simp at ht3
      | cons w3 ws3 =>
        rw [ht3] at hsp3
        simp only [splitVertsU, show (0 : ℕ) < 1 by omega, and_self, ↓reduceIte, Bool.not_true,
          List.singleton_append]
        rw [hsp3]
        cases ht4 : dupList xs4 ++ [v, v - 1] with
        | nil => simp at ht4
        | cons w4 ws4 =>
          rw [ht4] at hsp4
          simp only [splitVertsU, Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append,
            Bool.not_false]
          rw [hsp4]
          simp [splitVertsU, show 0 < v - 1 by omega, List.append_assoc]
    cases ht2 : dupList xs2 ++ (2 :: (dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1])))) with
    | nil => simp at ht2
    | cons w2 ws2 =>
      rw [ht2] at hsp2
      simp only [blkP2, splitVertsU, lt_self_iff_false, false_and, and_false, ↓reduceIte,
        List.nil_append, Bool.not_true, Bool.false_eq_true, Bool.not_false]
      rw [hsp2, he1]
      simp [List.append_assoc]
  have hiV : (blkP2 u xs2 xs3 xs4 v).intV = [u] ++ xs2 ++ xs3 ++ [2] ++ xs4 := by
    unfold Block.intV
    rw [hed, hvs_eq]
    dsimp only [es]
    have hsp4 := splitVertsU_dupList_append false xs4 [v, v - 1] [v - 1]
      (fun x hx => (h4 x hx).2) (List.cons_ne_nil v [v - 1])
    have hsp3 := splitVertsU_dupList_append true xs3 (2 :: (dupList xs4 ++ [v, v - 1]))
      (1 :: (dupEdges xs4 ++ [v - 1])) (fun x hx => (h3 x hx).2) (List.cons_ne_nil 2 _)
    have hsp2 := splitVertsU_dupList_append false xs2
      (2 :: (dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1]))))
      (1 :: (dupEdges xs3 ++ (1 :: (dupEdges xs4 ++ [v - 1]))))
      (fun x hx => (h2 x hx).2) (List.cons_ne_nil 2 _)
    have he1 : splitVertsU false 1 (2 :: (dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1]))))
        (1 :: (dupEdges xs3 ++ (1 :: (dupEdges xs4 ++ [v - 1])))) 0 = xs3 ++ [2] ++ xs4 := by
      cases ht3 : dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1])) with
      | nil => simp at ht3
      | cons w3 ws3 =>
        rw [ht3] at hsp3
        simp only [splitVertsU, Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append,
          Bool.not_false]
        rw [hsp3]
        cases ht4 : dupList xs4 ++ [v, v - 1] with
        | nil => simp at ht4
        | cons w4 ws4 =>
          rw [ht4] at hsp4
          simp only [splitVertsU, show (0 : ℕ) < 1 by omega, and_self, ↓reduceIte, Bool.not_true,
            List.singleton_append]
          rw [hsp4]
          simp [splitVertsU]
    cases ht2 : dupList xs2 ++ (2 :: (dupList xs3 ++ (2 :: (dupList xs4 ++ [v, v - 1])))) with
    | nil => simp at ht2
    | cons w2 ws2 =>
      rw [ht2] at hsp2
      simp only [blkP2, Bool.not_true, splitVertsU, Bool.false_eq_true, false_and, ↓reduceIte,
        List.nil_append, Bool.not_false, show 0 < u - 1 by omega, show (0 : ℕ) < 1 by omega,
        and_self, List.singleton_append]
      rw [hsp2, he1]
      simp [List.append_assoc]
  exact ⟨hval, hsp, huv, huL, hvL, hiU, hiV⟩

lemma blkP3a_props {T : Finset ℕ} {v : ℕ} {xs1 xs2 : List ℕ}
    (h2T : 2 ∈ T) (hvT : v ∈ T ∧ 2 ≤ v)
    (h1 : ∀ x ∈ xs1, x ∈ T ∧ 2 ≤ x) (h2 : ∀ x ∈ xs2, x ∈ T ∧ 2 ≤ x) :
    (blkP3a xs1 xs2 v).valid ∧ (blkP3a xs1 xs2 v).splitOk T ∧ (blkP3a xs1 xs2 v).isUV = true ∧
    (blkP3a xs1 xs2 v).uLabels = [1] ++ xs1 ++ xs2 ++ [v] ∧
    (blkP3a xs1 xs2 v).vLabels = xs1 ++ [2] ++ xs2 ++ [v - 1] ∧
    (blkP3a xs1 xs2 v).intU = xs1 ++ xs2 ++ [v] ∧
    (blkP3a xs1 xs2 v).intV = xs1 ++ [2] ++ xs2 := by
  have hc_end : ChainRel 1 [v, v - 1] [v - 1] 0 := by simp only [ChainRel]; omega
  have hc2 := ChainRel_dupList_append (fun x hx => (h2 x hx).2) hc_end
  have hc1' : ChainRel 1 (2 :: (dupList xs2 ++ [v, v - 1])) (1 :: (dupEdges xs2 ++ [v - 1])) 0 := by
    cases ht : dupList xs2 ++ [v, v - 1] with
    | nil => simp at ht
    | cons w ws => rw [ht] at hc2; exact ⟨by omega, by omega, hc2⟩
  have hc1 := ChainRel_dupList_append (fun x hx => (h1 x hx).2) hc1'
  let es := 1 :: (dupEdges xs1 ++ (1 :: (dupEdges xs2 ++ [v - 1])))
  have hvs_eq : (blkP3a xs1 xs2 v).vs = 1 :: (dupList xs1 ++ (2 :: (dupList xs2 ++ [v, v - 1]))) := by
    simp [blkP3a, List.append_assoc]
  have hch : ChainRel 0 (blkP3a xs1 xs2 v).vs es 0 := by
    rw [hvs_eq]
    cases ht : dupList xs1 ++ (2 :: (dupList xs2 ++ [v, v - 1])) with
    | nil => simp at ht
    | cons w ws => rw [ht] at hc1; exact ⟨by omega, by omega, hc1⟩
  have hed : (blkP3a xs1 xs2 v).edges = es := (ChainRel_edges_eq hch).symm
  have hval : (blkP3a xs1 xs2 v).valid := by unfold Block.valid; rw [hed]; exact hch
  have hsp : (blkP3a xs1 xs2 v).splitOk T := by
    unfold Block.splitOk; rw [hed, hvs_eq]
    have hs_end : WeakSplitOk T 1 [v, v - 1] [v - 1] 0 := by
      simp only [WeakSplitOk]; exact ⟨fun _ => ⟨hvT.1, Or.inl trivial⟩, by omega⟩
    have hs2 := WeakSplitOk_dupList_append h2 hs_end (List.cons_ne_nil v [v - 1])
    have hs1' : WeakSplitOk T 1 (2 :: (dupList xs2 ++ [v, v - 1])) (1 :: (dupEdges xs2 ++ [v - 1])) 0 := by
      cases ht : dupList xs2 ++ [v, v - 1] with
      | nil => simp at ht
      | cons w ws => rw [ht] at hs2; exact ⟨fun _ => ⟨h2T, Or.inl rfl⟩, hs2⟩
    have hs1 := WeakSplitOk_dupList_append h1 hs1' (List.cons_ne_nil 2 _)
    cases ht : dupList xs1 ++ (2 :: (dupList xs2 ++ [v, v - 1])) with
    | nil => simp at ht
    | cons w ws => rw [ht] at hs1; exact ⟨fun ⟨h, _⟩ => by omega, hs1⟩
  have huv : (blkP3a xs1 xs2 v).isUV = true := by
    simp [blkP3a, Block.isUV, Block.endU, dupList_length]; omega
  have huL : (blkP3a xs1 xs2 v).uLabels = [1] ++ xs1 ++ xs2 ++ [v] := by
    unfold Block.uLabels
    simp [blkP3a, evenPos_cons, oddPos_append, evenPos_append, dupList_length,
      oddPos_dupList, evenPos_dupList, oddPos_cons, evenPos, List.append_assoc]
  have hvL : (blkP3a xs1 xs2 v).vLabels = xs1 ++ [2] ++ xs2 ++ [v - 1] := by
    unfold Block.vLabels
    simp [blkP3a, oddPos_cons, evenPos_append, oddPos_append, dupList_length,
      evenPos_dupList, oddPos_dupList, evenPos_cons, oddPos, List.append_assoc]
  have hiU : (blkP3a xs1 xs2 v).intU = xs1 ++ xs2 ++ [v] := by
    unfold Block.intU; rw [hed, hvs_eq]; dsimp only [es]
    have hsp2 := splitVertsU_dupList_append true xs2 [v, v - 1] [v - 1]
      (fun x hx => (h2 x hx).2) (List.cons_ne_nil v [v - 1])
    have hsp1 := splitVertsU_dupList_append false xs1 (2 :: (dupList xs2 ++ [v, v - 1]))
      (1 :: (dupEdges xs2 ++ [v - 1])) (fun x hx => (h1 x hx).2) (List.cons_ne_nil 2 _)
    cases ht1 : dupList xs1 ++ (2 :: (dupList xs2 ++ [v, v - 1])) with
    | nil => simp at ht1
    | cons w1 ws1 =>
      rw [ht1] at hsp1
      simp only [blkP3a, splitVertsU, lt_self_iff_false, false_and, and_false, ↓reduceIte,
        List.nil_append, Bool.not_true]
      rw [hsp1]
      cases ht2 : dupList xs2 ++ [v, v - 1] with
      | nil => simp at ht2
      | cons w2 ws2 =>
        rw [ht2] at hsp2
        simp only [splitVertsU, Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append,
          Bool.not_false]
        rw [hsp2]
        simp [splitVertsU, show 0 < v - 1 by omega, List.append_assoc]
  have hiV : (blkP3a xs1 xs2 v).intV = xs1 ++ [2] ++ xs2 := by
    unfold Block.intV; rw [hed, hvs_eq]; dsimp only [es]
    have hsp2 := splitVertsU_dupList_append false xs2 [v, v - 1] [v - 1]
      (fun x hx => (h2 x hx).2) (List.cons_ne_nil v [v - 1])
    have hsp1 := splitVertsU_dupList_append true xs1 (2 :: (dupList xs2 ++ [v, v - 1]))
      (1 :: (dupEdges xs2 ++ [v - 1])) (fun x hx => (h1 x hx).2) (List.cons_ne_nil 2 _)
    cases ht1 : dupList xs1 ++ (2 :: (dupList xs2 ++ [v, v - 1])) with
    | nil => simp at ht1
    | cons w1 ws1 =>
      rw [ht1] at hsp1
      simp only [blkP3a, Bool.not_true, splitVertsU, Bool.false_eq_true, false_and, ↓reduceIte,
        List.nil_append, Bool.not_false]
      rw [hsp1]
      cases ht2 : dupList xs2 ++ [v, v - 1] with
      | nil => simp at ht2
      | cons w2 ws2 =>
        rw [ht2] at hsp2
        simp only [splitVertsU, show (0 : ℕ) < 1 by omega, and_self, ↓reduceIte, Bool.not_true,
          List.singleton_append]
        rw [hsp2]
        simp [splitVertsU, List.append_assoc]
  exact ⟨hval, hsp, huv, huL, hvL, hiU, hiV⟩

lemma blkP3b_props {T : Finset ℕ} {u : ℕ} {xs3 xs4 : List ℕ}
    (h2T : 2 ∈ T) (hu : u ∈ T ∧ 2 ≤ u)
    (h3 : ∀ x ∈ xs3, x ∈ T ∧ 2 ≤ x) (h4 : ∀ x ∈ xs4, x ∈ T ∧ 2 ≤ x) :
    (blkP3b u xs3 xs4).valid ∧ (blkP3b u xs3 xs4).splitOk T ∧ (blkP3b u xs3 xs4).isUV = true ∧
    (blkP3b u xs3 xs4).uLabels = [u - 1] ++ xs3 ++ [2] ++ xs4 ∧
    (blkP3b u xs3 xs4).vLabels = [u] ++ xs3 ++ xs4 ++ [1] ∧
    (blkP3b u xs3 xs4).intU = xs3 ++ [2] ++ xs4 ∧
    (blkP3b u xs3 xs4).intV = [u] ++ xs3 ++ xs4 := by
  have hc4 : ChainRel 1 (dupList xs4 ++ [1]) (dupEdges xs4) 0 := by
    simpa using ChainRel_dupList_append (fun x hx => (h4 x hx).2)
      (show ChainRel 1 [1] [] 0 by simp [ChainRel])
  have hc3' : ChainRel 1 (2 :: (dupList xs4 ++ [1])) (1 :: dupEdges xs4) 0 := by
    cases ht : dupList xs4 ++ [1] with
    | nil => simp at ht
    | cons w ws => rw [ht] at hc4; exact ⟨by omega, by omega, hc4⟩
  have hc3 := ChainRel_dupList_append (fun x hx => (h3 x hx).2) hc3'
  let es := (u - 1) :: 1 :: (dupEdges xs3 ++ (1 :: dupEdges xs4))
  have hvs_eq : (blkP3b u xs3 xs4).vs =
      (u - 1) :: u :: (dupList xs3 ++ (2 :: (dupList xs4 ++ [1]))) := by
    simp [blkP3b, List.append_assoc]
  have hch : ChainRel 0 (blkP3b u xs3 xs4).vs es 0 := by
    rw [hvs_eq]
    cases ht : dupList xs3 ++ (2 :: (dupList xs4 ++ [1])) with
    | nil => simp at ht
    | cons w ws => rw [ht] at hc3; exact ⟨by omega, by omega, by omega, by omega, hc3⟩
  have hed : (blkP3b u xs3 xs4).edges = es := (ChainRel_edges_eq hch).symm
  have hval : (blkP3b u xs3 xs4).valid := by unfold Block.valid; rw [hed]; exact hch
  have hsp : (blkP3b u xs3 xs4).splitOk T := by
    unfold Block.splitOk; rw [hed, hvs_eq]
    have hs4 := WeakSplitOk_dupList_append h4
      (show WeakSplitOk T 1 [1] [] 0 by simp [WeakSplitOk]) (List.cons_ne_nil 1 [])
    simp only [List.append_nil] at hs4
    have hs3' : WeakSplitOk T 1 (2 :: (dupList xs4 ++ [1])) (1 :: dupEdges xs4) 0 := by
      cases ht : dupList xs4 ++ [1] with
      | nil => simp at ht
      | cons w ws => rw [ht] at hs4; exact ⟨fun _ => ⟨h2T, Or.inl rfl⟩, hs4⟩
    have hs3 := WeakSplitOk_dupList_append h3 hs3' (List.cons_ne_nil 2 _)
    cases ht : dupList xs3 ++ (2 :: (dupList xs4 ++ [1])) with
    | nil => simp at ht
    | cons w ws => rw [ht] at hs3; exact ⟨fun ⟨h, _⟩ => by omega, fun _ => ⟨hu.1, Or.inr rfl⟩, hs3⟩
  have huv : (blkP3b u xs3 xs4).isUV = true := by
    simp [blkP3b, Block.isUV, Block.endU, dupList_length]; omega
  have huL : (blkP3b u xs3 xs4).uLabels = [u - 1] ++ xs3 ++ [2] ++ xs4 := by
    unfold Block.uLabels
    simp [blkP3b, evenPos_append, oddPos_append, dupList_length,
      evenPos_dupList, oddPos_dupList, evenPos_cons, oddPos_cons, oddPos, List.append_assoc]
  have hvL : (blkP3b u xs3 xs4).vLabels = [u] ++ xs3 ++ xs4 ++ [1] := by
    unfold Block.vLabels
    simp [blkP3b, evenPos_append, oddPos_append, dupList_length,
      evenPos_dupList, oddPos_dupList, evenPos_cons, oddPos_cons, evenPos, List.append_assoc]
  have hiU : (blkP3b u xs3 xs4).intU = xs3 ++ [2] ++ xs4 := by
    unfold Block.intU; rw [hed, hvs_eq]; dsimp only [es]
    have hsp4 := splitVertsU_dupList_append false xs4 [1] [] (fun x hx => (h4 x hx).2) (List.cons_ne_nil 1 [])
    simp only [List.append_nil] at hsp4
    have hsp3 := splitVertsU_dupList_append true xs3 (2 :: (dupList xs4 ++ [1])) (1 :: dupEdges xs4)
      (fun x hx => (h3 x hx).2) (List.cons_ne_nil 2 _)
    cases ht3 : dupList xs3 ++ (2 :: (dupList xs4 ++ [1])) with
    | nil => simp at ht3
    | cons w3 ws3 =>
      rw [ht3] at hsp3
      simp only [blkP3b, splitVertsU, lt_self_iff_false, false_and, and_false, ↓reduceIte,
        List.nil_append, Bool.not_true, Bool.false_eq_true, Bool.not_false]
      rw [hsp3]
      cases ht4 : dupList xs4 ++ [1] with
      | nil => simp at ht4
      | cons w4 ws4 =>
        rw [ht4] at hsp4
        simp only [splitVertsU, show (0 : ℕ) < 1 by omega, and_self, ↓reduceIte, Bool.not_true,
          List.singleton_append]
        rw [hsp4]
        simp [splitVertsU, List.append_assoc]
  have hiV : (blkP3b u xs3 xs4).intV = [u] ++ xs3 ++ xs4 := by
    unfold Block.intV; rw [hed, hvs_eq]; dsimp only [es]
    have hsp4 := splitVertsU_dupList_append true xs4 [1] [] (fun x hx => (h4 x hx).2) (List.cons_ne_nil 1 [])
    simp only [List.append_nil] at hsp4
    have hsp3 := splitVertsU_dupList_append false xs3 (2 :: (dupList xs4 ++ [1])) (1 :: dupEdges xs4)
      (fun x hx => (h3 x hx).2) (List.cons_ne_nil 2 _)
    cases ht3 : dupList xs3 ++ (2 :: (dupList xs4 ++ [1])) with
    | nil => simp at ht3
    | cons w3 ws3 =>
      rw [ht3] at hsp3
      simp only [blkP3b, Bool.not_true, splitVertsU, Bool.false_eq_true, false_and, ↓reduceIte,
        List.nil_append, Bool.not_false, show 0 < u - 1 by omega, show (0 : ℕ) < 1 by omega,
        and_self, List.singleton_append]
      rw [hsp3]
      cases ht4 : dupList xs4 ++ [1] with
      | nil => simp at ht4
      | cons w4 ws4 =>
        rw [ht4] at hsp4
        simp only [splitVertsU, Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append,
          Bool.not_false]
        rw [hsp4]
        simp [splitVertsU]
  exact ⟨hval, hsp, huv, huL, hvL, hiU, hiV⟩

end BlockProps

/- Section 6C: Ordered compositions, list slicing, and power-series coefficient formulas -/

section PowerSeriesCompositions

def weakComp (b k : ℕ) : Finset (Fin b → ℕ) :=
  (Fintype.piFinset fun _ : Fin b => range (k + 1)).filter fun rs => (∑ i, rs i) = k

lemma mem_weakComp {b k : ℕ} {rs : Fin b → ℕ} :
    rs ∈ weakComp b k ↔ (∑ i, rs i) = k := by
  unfold weakComp
  simp only [mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h i
  have hle : rs i ≤ ∑ j, rs j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (rs j)) (mem_univ i)
  omega

def sliceFin : ∀ {b : ℕ}, (Fin b → ℕ) → List ℕ → (Fin b → List ℕ)
  | 0, _, _ => Fin.elim0
  | _ + 1, rs, L => Fin.cons (L.take (rs 0)) (sliceFin (rs ∘ Fin.succ) (L.drop (rs 0)))

lemma sliceFin_length {b : ℕ} (rs : Fin b → ℕ) (L : List ℕ) (h : (∑ i, rs i) = L.length) :
    ∀ i : Fin b, (sliceFin rs L i).length = rs i := by
  induction b generalizing L with
  | zero => intro i; exact Fin.elim0 i
  | succ b ih =>
    rw [Fin.sum_univ_succ] at h
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [sliceFin, Fin.cons_zero, List.length_take]
      omega
    · intro j
      simp only [sliceFin, Fin.cons_succ]
      exact ih (rs ∘ Fin.succ) (L.drop (rs 0)) (by simp [List.length_drop]; omega) j

lemma sliceFin_flatten {b : ℕ} (rs : Fin b → ℕ) (L : List ℕ) (h : (∑ i, rs i) = L.length) :
    (List.ofFn (sliceFin rs L)).flatten = L := by
  induction b generalizing L with
  | zero =>
    simp only [Finset.univ_eq_empty, sum_empty] at h
    have hL : L = [] := List.eq_nil_of_length_eq_zero h.symm
    subst hL; simp
  | succ b ih =>
    rw [Fin.sum_univ_succ] at h
    simp only [sliceFin, List.ofFn_succ, List.flatten_cons, Fin.cons_zero, Fin.cons_succ]
    rw [ih (rs ∘ Fin.succ) (L.drop (rs 0)) (by simp [List.length_drop]; omega),
      List.take_append_drop]

lemma sliceFin_of_flatten {b : ℕ} (f : Fin b → List ℕ) :
    sliceFin (fun i => (f i).length) (List.ofFn f).flatten = f := by
  induction b with
  | zero => funext i; exact Fin.elim0 i
  | succ b ih =>
    simp only [List.ofFn_succ, List.flatten_cons, sliceFin, List.take_left, List.drop_left]
    have hih := ih (f ∘ Fin.succ)
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simpa [Function.comp_def] using congrFun hih j

lemma sum_gPS_pow_coeff_zero {k b : ℕ} (hkb : k < b) :
    PowerSeries.coeff k (gPS ^ b) = 0 := by
  have h0 : PowerSeries.coeff 0 gPS = 0 := by simp [gPS, wg]
  induction b generalizing k with
  | zero => omega
  | succ b ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, h0, mul_zero]
    · rw [ih (by omega), zero_mul]

lemma coeff_gPS_pow_eq_sum_weakComp (b k : ℕ) (hbk : b ≤ k) :
    PowerSeries.coeff k (gPS ^ b) =
      ∑ rs ∈ weakComp b (k - b), ∏ i : Fin b, wg (rs i + 1) := by
  induction b generalizing k with
  | zero =>
    cases k with
    | zero =>
      have hwc : weakComp 0 0 = {Fin.elim0} := by
        ext rs; simp only [mem_weakComp, mem_singleton, Finset.univ_eq_empty, sum_empty, true_iff]
        funext i; exact Fin.elim0 i
      simp [hwc]
    | succ k =>
      have hwc : weakComp 0 (k + 1) = ∅ := by
        ext rs; simp [mem_weakComp]
      simp [hwc]
  | succ b ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hterm_eq :
        ∑ x ∈ HasAntidiagonal.antidiagonal k, PowerSeries.coeff x.1 (gPS ^ b) * PowerSeries.coeff x.2 gPS =
        ∑ r ∈ range (k - (b + 1) + 1),
          PowerSeries.coeff (k - 1 - r) (gPS ^ b) * wg (r + 1) := by
      have hsub : ∀ x ∈ HasAntidiagonal.antidiagonal k,
          PowerSeries.coeff x.1 (gPS ^ b) * PowerSeries.coeff x.2 gPS =
          if b ≤ x.1 ∧ 1 ≤ x.2 then PowerSeries.coeff x.1 (gPS ^ b) * wg x.2 else 0 := by
        intro x _
        by_cases h1 : b ≤ x.1
        · by_cases h2 : 1 ≤ x.2
          · simp [h1, h2, gPS]
          · have hx2 : x.2 = 0 := by omega
            simp [h1, hx2, gPS, wg]
        · rw [if_neg (by tauto), sum_gPS_pow_coeff_zero (by omega), zero_mul]
      rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ => x.2 - 1) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hanti, h1, h2⟩ := mem_filter.mp hx
        rw [HasAntidiagonal.mem_antidiagonal] at hanti
        rw [mem_range]; omega
      · intro x1 hx1 x2 hx2 heq
        obtain ⟨ha1, _, hb1⟩ := mem_filter.mp hx1
        obtain ⟨ha2, _, hb2⟩ := mem_filter.mp hx2
        rw [HasAntidiagonal.mem_antidiagonal] at ha1 ha2
        exact Prod.ext (by omega) (by omega)
      · intro r hr
        rw [mem_range] at hr
        refine ⟨(k - 1 - r, r + 1), mem_filter.mpr ⟨?_, by omega, by omega⟩, by omega⟩
        rw [HasAntidiagonal.mem_antidiagonal]; omega
      · intro x hx
        obtain ⟨hanti, _, h2⟩ := mem_filter.mp hx
        rw [HasAntidiagonal.mem_antidiagonal] at hanti
        have h1 : x.1 = k - 1 - (x.2 - 1) := by omega
        have h3 : x.2 - 1 + 1 = x.2 := by omega
        rw [h1, h3]
    rw [hterm_eq]
    have hstep : ∀ r ∈ range (k - (b + 1) + 1),
        PowerSeries.coeff (k - 1 - r) (gPS ^ b) * wg (r + 1) =
        ∑ rs ∈ weakComp b (k - (b + 1) - r), (∏ i : Fin b, wg (rs i + 1)) * wg (r + 1) := by
      intro r hr
      rw [mem_range] at hr
      rw [ih (k - 1 - r) (by omega), show k - 1 - r - b = k - (b + 1) - r by omega,
        Finset.sum_mul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_sigma']
    symm
    refine Finset.sum_bij
      (fun rs _ => (⟨rs (Fin.last b), fun i => rs i.castSucc⟩ : Σ _ : ℕ, Fin b → ℕ))
      ?_ ?_ ?_ ?_
    · intro rs hrs
      rw [mem_weakComp, Fin.sum_univ_castSucc] at hrs
      rw [mem_sigma, mem_range, mem_weakComp]
      dsimp only
      exact ⟨by omega, by omega⟩
    · intro rs1 _ rs2 _ heq
      have hlast : rs1 (Fin.last b) = rs2 (Fin.last b) := congrArg Sigma.fst heq
      have hinit : (fun i : Fin b => rs1 i.castSucc) = (fun i : Fin b => rs2 i.castSucc) :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      funext i
      refine Fin.lastCases hlast (fun j => congrFun hinit j) i
    · intro p hp
      rw [mem_sigma, mem_range, mem_weakComp] at hp
      let rs : Fin (b + 1) → ℕ := Fin.snoc p.2 p.1
      refine ⟨rs, mem_weakComp.mpr ?_, ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [rs, Fin.snoc_castSucc, Fin.snoc_last]
        omega
      · apply Sigma.ext
        · simp [rs]
        · apply heq_of_eq; funext j; simp [rs]
    · intro rs _
      rw [Fin.prod_univ_castSucc]

lemma coeff_hPS_sq_eq_sum (k : ℕ) :
    PowerSeries.coeff k (hPS ^ 2) =
      ∑ c ∈ range (k + 1), (((c + 1 : ℕ) : ℤ) : PY) * PowerSeries.coeff k (gPS ^ c) := by
  have hh_trunc : ∀ j ≤ k, PowerSeries.coeff j hPS =
      ∑ b ∈ range (k + 1), PowerSeries.coeff j (gPS ^ b) := by
    intro j hj
    rw [hPS_eq_geom_sum j]
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro b _ hbn
    rw [mem_range] at hbn
    exact sum_gPS_pow_coeff_zero (by omega)
  rw [sq, PowerSeries.coeff_mul]
  have hexp :
      ∑ x ∈ HasAntidiagonal.antidiagonal k, PowerSeries.coeff x.1 hPS * PowerSeries.coeff x.2 hPS =
      ∑ x ∈ HasAntidiagonal.antidiagonal k,
        (∑ a ∈ range (k + 1), PowerSeries.coeff x.1 (gPS ^ a)) *
        (∑ b ∈ range (k + 1), PowerSeries.coeff x.2 (gPS ^ b)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [hh_trunc x.1 (by omega), hh_trunc x.2 (by omega)]
  rw [hexp]
  have hswap :
      ∑ x ∈ HasAntidiagonal.antidiagonal k,
        (∑ a ∈ range (k + 1), PowerSeries.coeff x.1 (gPS ^ a)) *
        (∑ b ∈ range (k + 1), PowerSeries.coeff x.2 (gPS ^ b)) =
      ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), PowerSeries.coeff k (gPS ^ (a + b)) := by
    calc ∑ x ∈ HasAntidiagonal.antidiagonal k,
          (∑ a ∈ range (k + 1), PowerSeries.coeff x.1 (gPS ^ a)) *
          (∑ b ∈ range (k + 1), PowerSeries.coeff x.2 (gPS ^ b))
        = ∑ x ∈ HasAntidiagonal.antidiagonal k, ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
            PowerSeries.coeff x.1 (gPS ^ a) * PowerSeries.coeff x.2 (gPS ^ b) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul_sum]
      _ = ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
            ∑ x ∈ HasAntidiagonal.antidiagonal k,
              PowerSeries.coeff x.1 (gPS ^ a) * PowerSeries.coeff x.2 (gPS ^ b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), PowerSeries.coeff k (gPS ^ (a + b)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [pow_add, PowerSeries.coeff_mul]
  rw [hswap]
  have hzero :
      ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), PowerSeries.coeff k (gPS ^ (a + b)) =
      ∑ p ∈ (range (k + 1) ×ˢ range (k + 1)).filter (fun p => p.1 + p.2 ≤ k),
        PowerSeries.coeff k (gPS ^ (p.1 + p.2)) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hnot
    rw [mem_filter] at hnot
    have hgt : ¬(p.1 + p.2 ≤ k) := fun h => hnot ⟨hp, h⟩
    exact sum_gPS_pow_coeff_zero (by omega)
  rw [hzero]
  have hfib :
      ∑ p ∈ (range (k + 1) ×ˢ range (k + 1)).filter (fun p => p.1 + p.2 ≤ k),
        PowerSeries.coeff k (gPS ^ (p.1 + p.2)) =
      ∑ c ∈ range (k + 1),
        ∑ p ∈ ((range (k + 1) ×ˢ range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)).filter
            (fun p => p.1 + p.2 = c),
          PowerSeries.coeff k (gPS ^ (p.1 + p.2)) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
    rw [mem_range]; have := (mem_filter.mp hp).2; omega
  rw [hfib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [mem_range] at hc
  have hconst :
      ∑ p ∈ ((range (k + 1) ×ˢ range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)).filter
          (fun p => p.1 + p.2 = c),
        PowerSeries.coeff k (gPS ^ (p.1 + p.2)) =
      ∑ _p ∈ ((range (k + 1) ×ˢ range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)).filter
          (fun p => p.1 + p.2 = c),
        PowerSeries.coeff k (gPS ^ c) :=
    Finset.sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const]
  have hcard :
      (((range (k + 1) ×ˢ range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)).filter
          (fun p => p.1 + p.2 = c)).card = c + 1 := by
    have heq :
        (((range (k + 1) ×ˢ range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)).filter
            (fun p => p.1 + p.2 = c)) =
        (range (c + 1)).image (fun a => (a, c - a)) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _⟩, _⟩, hab⟩; exact ⟨a, by omega, rfl, by omega⟩
      · rintro ⟨a', ha', rfl, rfl⟩; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    rw [heq, Finset.card_image_of_injective _ (fun a1 a2 h => (Prod.mk.inj h).1), card_range]
  rw [hcard, nsmul_eq_mul]
  simp

-- Exact finite-sum formulas matching a1PS, a2PS, a3PS!
lemma sum_alt_three (k : ℕ) :
    (∑ rs ∈ weakComp 3 k, (-1 : ℤ) ^ (rs 1)) = ((k / 2 + 1 : ℕ) : ℤ) := by
  have hstep : (∑ rs ∈ weakComp 3 k, (-1 : ℤ) ^ (rs 1)) =
      ∑ r2 ∈ range (k + 1), (-1 : ℤ) ^ r2 * ((k - r2 + 1 : ℕ) : ℤ) := by
    have hfib : (∑ rs ∈ weakComp 3 k, (-1 : ℤ) ^ (rs 1)) =
        ∑ r2 ∈ range (k + 1), ∑ rs ∈ (weakComp 3 k).filter (fun rs => rs 1 = r2), (-1 : ℤ) ^ (rs 1) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun rs hrs => ?_) _
      rw [mem_weakComp, Fin.sum_univ_three] at hrs
      rw [mem_range]; omega
    rw [hfib]
    refine Finset.sum_congr rfl fun r2 hr2 => ?_
    rw [mem_range] at hr2
    have hconst : ∑ rs ∈ (weakComp 3 k).filter (fun rs => rs 1 = r2), (-1 : ℤ) ^ (rs 1) =
        ∑ _rs ∈ (weakComp 3 k).filter (fun rs => rs 1 = r2), (-1 : ℤ) ^ r2 :=
      Finset.sum_congr rfl fun rs hrs => by rw [(mem_filter.mp hrs).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : ((weakComp 3 k).filter (fun rs => rs 1 = r2)).card = k - r2 + 1 := by
      have heq : (weakComp 3 k).filter (fun rs => rs 1 = r2) =
          (range (k - r2 + 1)).image (fun r1 => ![r1, r2, k - r2 - r1]) := by
        ext rs
        simp only [mem_filter, mem_weakComp, Fin.sum_univ_three, mem_image, mem_range]
        constructor
        · rintro ⟨hsum, hr1⟩
          refine ⟨rs 0, by omega, ?_⟩
          funext i
          fin_cases i
          · simp
          · simp [hr1]
          · simp; omega
        · rintro ⟨r1, hr1, rfl⟩
          exact ⟨by simp; omega, by simp⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => by simpa using congrFun h 0),
        card_range]
    rw [hcard]
  rw [hstep]
  suffices h : ∀ m : ℕ,
      ∑ r2 ∈ range (m + 1), (-1 : ℤ) ^ r2 * ((m - r2 + 1 : ℕ) : ℤ) = ((m / 2 + 1 : ℕ) : ℤ) from
    h k
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | m
    · simp
    · simp [Finset.sum_range_succ]
    · have hih := ih m (by omega)
      have hsplit : ∑ r2 ∈ range (m + 2 + 1), (-1 : ℤ) ^ r2 * ((m + 2 - r2 + 1 : ℕ) : ℤ) =
          ((m + 3 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) +
          ∑ r2 ∈ range (m + 1), (-1 : ℤ) ^ (r2 + 2) * ((m - r2 + 1 : ℕ) : ℤ) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, show m + 2 - 1 = m + 1 by omega]
        have hcong : ∑ x ∈ range (m + 1), (-1 : ℤ) ^ (x + 1 + 1) * ↑(m + 2 - (x + 1 + 1) + 1) =
            ∑ x ∈ range (m + 1), (-1 : ℤ) ^ (x + 2) * ↑(m - x + 1) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 2; omega
        rw [hcong]; ring
      rw [hsplit]
      have hpow2 : ∀ r2 : ℕ, (-1 : ℤ) ^ (r2 + 2) = (-1 : ℤ) ^ r2 := fun r2 => by
        rw [pow_add]; norm_num
      simp_rw [hpow2]
      rw [hih]
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      rw [hdiv]; push_cast; ring

lemma sum_alt_two (k : ℕ) :
    (∑ rs ∈ weakComp 2 k, (-1 : ℤ) ^ (rs 1)) = if Even k then 1 else 0 := by
  have hbij : (∑ rs ∈ weakComp 2 k, (-1 : ℤ) ^ (rs 1)) = ∑ r ∈ range (k + 1), (-1 : ℤ) ^ r := by
    refine Finset.sum_bij (fun rs _ => rs 1) ?_ ?_ ?_ ?_
    · intro rs hrs
      rw [mem_weakComp, Fin.sum_univ_two] at hrs
      rw [mem_range]; omega
    · intro rs1 h1 rs2 h2 heq
      rw [mem_weakComp, Fin.sum_univ_two] at h1 h2
      funext i; fin_cases i <;> simp at heq ⊢ <;> omega
    · intro r hr
      rw [mem_range] at hr
      refine ⟨![k - r, r], mem_weakComp.mpr ?_, by simp⟩
      rw [Fin.sum_univ_two]; simp; omega
    · intro _ _; rfl
  rw [hbij]
  suffices h : ∀ m : ℕ, (∑ r ∈ range (m + 1), (-1 : ℤ) ^ r) = if Even m then 1 else 0 from h k
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hm : Even m
    · obtain ⟨t, rfl⟩ := hm
      have hodd : ¬Even (t + t + 1) := by rintro ⟨s, hs⟩; omega
      have hp : (-1 : ℤ) ^ (t + t + 1) = -1 := by
        rw [neg_one_pow_add_mod _ 1 (by omega)]; norm_num
      simp [hodd, hp]
    · have hev : Even (m + 1) := by
        rcases Nat.even_or_odd m with h | ⟨t, rfl⟩
        · exact (hm h).elim
        · exact ⟨t + 1, by omega⟩
      have hp : (-1 : ℤ) ^ (m + 1) = 1 := by
        obtain ⟨t, ht⟩ := hev
        rw [neg_one_pow_add_mod _ 0 (by omega)]; norm_num
      simp [hm, hev, hp]

lemma coeff_a1PS_eq_sum (k : ℕ) :
    PowerSeries.coeff k a1PS =
      ∑ rs ∈ weakComp 3 k,
        Polynomial.C ((-1 : ℤ) ^ (rs 1)) * (if Even k then Polynomial.X else 1) := by
  rw [← Finset.sum_mul, ← map_sum, sum_alt_three]
  simp [a1PS]

lemma coeff_a2PS_eq_sum (k : ℕ) :
    PowerSeries.coeff k a2PS =
      ∑ rs ∈ weakComp 3 k,
        Polynomial.C ((-1 : ℤ) ^ (rs 0 + rs 2)) * (if Odd k then Polynomial.X else 1) := by
  have h1 : ∀ rs ∈ weakComp 3 k, (-1 : ℤ) ^ (rs 0 + rs 2) = (-1 : ℤ) ^ k * (-1 : ℤ) ^ (rs 1) := by
    intro rs hrs
    rw [mem_weakComp, Fin.sum_univ_three] at hrs
    rw [← pow_add]
    apply neg_one_pow_add_mod
    omega
  rw [← Finset.sum_mul, ← map_sum, Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_alt_three]
  simp only [a2PS, PowerSeries.coeff_mk, map_mul, eq_intCast]
  rcases Nat.even_or_odd k with hk | hk
  · have hno : ¬Odd k := Nat.not_odd_iff_even.mpr hk
    obtain ⟨m, rfl⟩ := hk
    have hp : (-1 : ℤ) ^ (m + m) = 1 := by rw [neg_one_pow_add_mod _ 0 (by omega)]; norm_num
    simp [hno, hp]
  · have hne : ¬Even k := Nat.not_even_iff_odd.mpr hk
    obtain ⟨m, rfl⟩ := hk
    have hp : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [neg_one_pow_add_mod _ 1 (by omega)]; norm_num
    have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
    simp only [hne, ho, hp, ↓reduceIte, Int.cast_neg, Int.cast_one]
    ring

lemma coeff_a3PS_eq_sum (k : ℕ) :
    PowerSeries.coeff k a3PS =
      ∑ rs ∈ weakComp 4 k,
        (Polynomial.C ((-1 : ℤ) ^ (rs 1)) * (if Even (rs 0 + rs 1) then Polynomial.X else 1)) *
        (Polynomial.C ((-1 : ℤ) ^ (rs 2)) * (if Even (rs 2 + rs 3) then Polynomial.X else 1)) := by
  have hsplit :
      ∑ rs ∈ weakComp 4 k,
        (Polynomial.C ((-1 : ℤ) ^ (rs 1)) * (if Even (rs 0 + rs 1) then Polynomial.X else 1)) *
        (Polynomial.C ((-1 : ℤ) ^ (rs 2)) * (if Even (rs 2 + rs 3) then Polynomial.X else 1)) =
      ∑ k1 ∈ range (k + 1),
        (∑ p1 ∈ weakComp 2 k1,
          Polynomial.C ((-1 : ℤ) ^ (p1 1)) * (if Even k1 then Polynomial.X else 1)) *
        (∑ p2 ∈ weakComp 2 (k - k1),
          Polynomial.C ((-1 : ℤ) ^ (p2 0)) * (if Even (k - k1) then Polynomial.X else 1)) := by
    have hfib :
        ∑ rs ∈ weakComp 4 k,
          (Polynomial.C ((-1 : ℤ) ^ (rs 1)) * (if Even (rs 0 + rs 1) then Polynomial.X else 1)) *
          (Polynomial.C ((-1 : ℤ) ^ (rs 2)) * (if Even (rs 2 + rs 3) then Polynomial.X else 1)) =
        ∑ k1 ∈ range (k + 1),
          ∑ rs ∈ (weakComp 4 k).filter (fun rs => rs 0 + rs 1 = k1),
            (Polynomial.C ((-1 : ℤ) ^ (rs 1)) * (if Even (rs 0 + rs 1) then Polynomial.X else 1)) *
            (Polynomial.C ((-1 : ℤ) ^ (rs 2)) * (if Even (rs 2 + rs 3) then Polynomial.X else 1)) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun rs hrs => ?_) _
      rw [mem_weakComp, Fin.sum_univ_four] at hrs
      rw [mem_range]; omega
    rw [hfib]
    refine Finset.sum_congr rfl fun k1 hk1 => ?_
    rw [mem_range] at hk1
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun rs _ => (![rs 0, rs 1], ![rs 2, rs 3])) ?_ ?_ ?_ ?_
    · intro rs hrs
      obtain ⟨hw, hk1'⟩ := mem_filter.mp hrs
      rw [mem_weakComp, Fin.sum_univ_four] at hw
      rw [mem_product, mem_weakComp, mem_weakComp, Fin.sum_univ_two, Fin.sum_univ_two]
      exact ⟨by simp; omega, by simp; omega⟩
    · intro rs1 _ rs2 _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext i; fin_cases i
      · simpa using congrFun h1 0
      · simpa using congrFun h1 1
      · simpa using congrFun h2 0
      · simpa using congrFun h2 1
    · rintro ⟨p1, p2⟩ hp
      rw [mem_product, mem_weakComp, mem_weakComp, Fin.sum_univ_two, Fin.sum_univ_two] at hp
      dsimp only at hp
      refine ⟨![p1 0, p1 1, p2 0, p2 1], mem_filter.mpr ⟨mem_weakComp.mpr ?_, ?_⟩, ?_⟩
      · rw [Fin.sum_univ_four]; simp; omega
      · simp; omega
      · apply Prod.ext <;> (funext i; fin_cases i <;> simp)
    · intro rs hrs
      obtain ⟨hw, hk1'⟩ := mem_filter.mp hrs
      rw [mem_weakComp, Fin.sum_univ_four] at hw
      have h23 : rs 2 + rs 3 = k - k1 := by omega
      simp [hk1', h23]
  rw [hsplit]
  have hterm : ∀ k1 ∈ range (k + 1),
      (∑ p1 ∈ weakComp 2 k1,
        Polynomial.C ((-1 : ℤ) ^ (p1 1)) * (if Even k1 then Polynomial.X else 1)) *
      (∑ p2 ∈ weakComp 2 (k - k1),
        Polynomial.C ((-1 : ℤ) ^ (p2 0)) * (if Even (k - k1) then Polynomial.X else 1)) =
      if Even k1 ∧ Even (k - k1) then Polynomial.X ^ 2 else 0 := by
    intro k1 _
    have h1 : (∑ p1 ∈ weakComp 2 k1,
        Polynomial.C ((-1 : ℤ) ^ (p1 1)) * (if Even k1 then Polynomial.X else 1)) =
        if Even k1 then Polynomial.X else 0 := by
      rw [← Finset.sum_mul, ← map_sum, sum_alt_two]
      by_cases h : Even k1 <;> simp [h]
    have h2 : (∑ p2 ∈ weakComp 2 (k - k1),
        Polynomial.C ((-1 : ℤ) ^ (p2 0)) * (if Even (k - k1) then Polynomial.X else 1)) =
        if Even (k - k1) then Polynomial.X else 0 := by
      have hswap : (∑ p2 ∈ weakComp 2 (k - k1), (-1 : ℤ) ^ (p2 0)) =
          ∑ p2 ∈ weakComp 2 (k - k1), (-1 : ℤ) ^ (p2 1) := by
        refine Finset.sum_bij (fun p _ => ![p 1, p 0]) ?_ ?_ ?_ ?_
        · intro p hp; rw [mem_weakComp, Fin.sum_univ_two] at hp ⊢; simp; omega
        · intro p1 _ p2 _ heq; funext i; fin_cases i
          · simpa using congrFun heq 1
          · simpa using congrFun heq 0
        · intro p hp; rw [mem_weakComp, Fin.sum_univ_two] at hp
          refine ⟨![p 1, p 0], mem_weakComp.mpr (by rw [Fin.sum_univ_two]; simp; omega), ?_⟩
          funext i; fin_cases i <;> simp
        · intro _ _; simp
      rw [← Finset.sum_mul, ← map_sum, hswap, sum_alt_two]
      by_cases h : Even (k - k1) <;> simp [h]
    rw [h1, h2]
    by_cases he1 : Even k1 <;> by_cases he2 : Even (k - k1) <;> simp [he1, he2, sq]
  rw [Finset.sum_congr rfl hterm, a3PS, PowerSeries.coeff_mk]
  by_cases hk : Even k
  · rw [if_pos hk]
    have hfilt : (range (k + 1)).filter (fun k1 => Even k1 ∧ Even (k - k1)) =
        (range (k / 2 + 1)).image (fun j => 2 * j) := by
      ext k1
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hlt, ⟨j, rfl⟩, _⟩; exact ⟨j, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨m, rfl⟩ := hk
        exact ⟨by omega, ⟨j, by omega⟩, ⟨m - j, by omega⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_const,
      Finset.card_image_of_injective _ (fun a b h => by omega), card_range, nsmul_eq_mul]
    simp only [Int.cast_natCast]
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro k1 hk1
    rw [mem_range] at hk1
    have hno : ¬(Even k1 ∧ Even (k - k1)) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact hk ⟨a + b, by omega⟩
    simp [hno]

end PowerSeriesCompositions

/- Section 6D: Evaluation of polyQ n T (Cases A, B, C) and final assembly -/

section EvalPolyQ

def isoSet (n : ℕ) (T B : Finset ℕ) : Finset ℕ :=
  (Icc 1 n) \ (insert 1 (T ∪ B.image (· - 1)))

lemma Icc_filter_even_card (n : ℕ) : ((Icc 1 n).filter Even).card = n / 2 := by
  have heq : (Icc 1 n).filter Even = (Icc 1 (n / 2)).image (2 * ·) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, hn⟩, ⟨k, rfl⟩⟩
      exact ⟨k, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨k, ⟨h1, hk⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨k, by omega⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Nat.card_Icc]
  omega

lemma isoSet_even_card {n : ℕ} {T B : Finset ℕ} (hT : T ⊆ dyadicL n) (hB : B ⊆ T) :
    ((isoSet n T B).filter Even).card = n / 2 - T.card ∧ T.card ≤ n / 2 := by
  have hT_sub : T ⊆ (Icc 1 n).filter Even := by
    intro t ht
    obtain ⟨h2, hev, hle⟩ := dyadicL_even (hT ht)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hle⟩, hev⟩
  have hcard_le : T.card ≤ n / 2 := by
    rw [← Icc_filter_even_card n]
    exact Finset.card_le_card hT_sub
  have hfeq : (isoSet n T B).filter Even = ((Icc 1 n).filter Even) \ T := by
    ext x
    simp only [isoSet, mem_filter, mem_sdiff, mem_insert, mem_union, mem_image]
    constructor
    · rintro ⟨⟨hxIcc, hnot⟩, hev⟩
      refine ⟨⟨hxIcc, hev⟩, fun hxT => hnot (Or.inr (Or.inl hxT))⟩
    · rintro ⟨⟨hxIcc, hev⟩, hnotT⟩
      refine ⟨⟨hxIcc, ?_⟩, hev⟩
      rintro (rfl | hxT | ⟨t, htB, rfl⟩)
      · obtain ⟨k, hk⟩ := hev; omega
      · exact hnotT hxT
      · obtain ⟨h2, ⟨k, hk⟩, _⟩ := dyadicL_even (hT (hB htB))
        obtain ⟨m, hm⟩ := hev
        omega
  rw [hfeq, Finset.card_sdiff_of_subset hT_sub, Icc_filter_even_card]
  exact ⟨rfl, hcard_le⟩

-- Product of disjoint transpositions (u-2, u-1) on Fin n for even u ∈ L
def swapList {n : ℕ} : (L : List ℕ) → (∀ u ∈ L, 2 ≤ u ∧ u ≤ n) → Perm (Fin n)
  | [], _ => 1
  | u :: us, h =>
    have hu := h u List.mem_cons_self
    Equiv.swap ⟨u - 2, by omega⟩ ⟨u - 1, by omega⟩ *
      swapList us (fun x hx => h x (List.mem_cons_of_mem u hx))

lemma swapList_sign {n : ℕ} (L : List ℕ) (h : ∀ u ∈ L, 2 ≤ u ∧ u ≤ n) :
    ((swapList L h).sign : ℤ) = (-1 : ℤ) ^ L.length := by
  induction L with
  | nil => simp [swapList]
  | cons u us ih =>
    have hu := h u List.mem_cons_self
    have hne : (⟨u - 2, by omega⟩ : Fin n) ≠ ⟨u - 1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    simp only [swapList, map_mul, Units.val_mul, Equiv.Perm.sign_swap hne,
      ih (fun x hx => h x (List.mem_cons_of_mem u hx)), List.length_cons, pow_succ]
    simp

lemma swapList_apply_outside {n : ℕ} (L : List ℕ) (h : ∀ u ∈ L, 2 ≤ u ∧ u ≤ n)
    {x : Fin n} (h1 : x.val + 1 ∉ L) (h2 : x.val + 2 ∉ L) :
    swapList L h x = x := by
  induction L with
  | nil => simp [swapList]
  | cons u us ih =>
    have hu := h u List.mem_cons_self
    have h1' : x.val + 1 ∉ us := fun hm => h1 (List.mem_cons_of_mem u hm)
    have h2' : x.val + 2 ∉ us := fun hm => h2 (List.mem_cons_of_mem u hm)
    have hne1 : x ≠ ⟨u - 2, by omega⟩ := fun heq => by
      have := congrArg Fin.val heq; dsimp only at this
      exact h2 (by rw [show x.val + 2 = u by omega]; exact List.mem_cons_self)
    have hne2 : x ≠ ⟨u - 1, by omega⟩ := fun heq => by
      have := congrArg Fin.val heq; dsimp only at this
      exact h1 (by rw [show x.val + 1 = u by omega]; exact List.mem_cons_self)
    simp only [swapList, Perm.mul_apply, ih (fun y hy => h y (List.mem_cons_of_mem u hy)) h1' h2',
      Equiv.swap_apply_of_ne_of_ne hne1 hne2]

lemma swapList_apply_mem {n : ℕ} (L : List ℕ) (h : ∀ u ∈ L, 2 ≤ u ∧ u ≤ n)
    (hnd : L.Nodup) (hev : ∀ u ∈ L, Even u) {u : ℕ} (huL : u ∈ L) :
    let hu := h u huL
    swapList L h ⟨u - 2, by omega⟩ = ⟨u - 1, by omega⟩ ∧
    swapList L h ⟨u - 1, by omega⟩ = ⟨u - 2, by omega⟩ := by
  induction L with
  | nil => simp at huL
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha := h a List.mem_cons_self
    have ha_ev := hev a List.mem_cons_self
    have hmem_cases := List.mem_cons.mp huL
    rcases hmem_cases with rfl | hu_as
    · have h1 : (u - 2) + 1 ∉ as := fun hm => by
        obtain ⟨k1, hk1⟩ := ha_ev
        obtain ⟨k2, hk2⟩ := hev _ (List.mem_cons_of_mem u hm)
        omega
      have h2 : (u - 2) + 2 ∉ as := by simpa [show u - 2 + 2 = u by omega] using hnd.1
      have h3 : (u - 1) + 1 ∉ as := by simpa [show u - 1 + 1 = u by omega] using hnd.1
      have h4 : (u - 1) + 2 ∉ as := fun hm => by
        obtain ⟨k1, hk1⟩ := ha_ev
        obtain ⟨k2, hk2⟩ := hev _ (List.mem_cons_of_mem u hm)
        omega
      dsimp only
      simp only [swapList, Perm.mul_apply]
      rw [swapList_apply_outside as _ h1 h2, swapList_apply_outside as _ h3 h4,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨rfl, rfl⟩
    · have hu := h u huL
      have hu_ev := hev u huL
      have hau : u ≠ a := fun heq => hnd.1 (heq ▸ hu_as)
      have hih := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hnd.2
        (fun x hx => hev x (List.mem_cons_of_mem a hx)) hu_as
      have hne1 : (⟨u - 1, by omega⟩ : Fin n) ≠ ⟨a - 2, by omega⟩ := fun heq => by
        have := congrArg Fin.val heq; dsimp only at this
        obtain ⟨k1, _⟩ := ha_ev; obtain ⟨k2, _⟩ := hu_ev; omega
      have hne2 : (⟨u - 1, by omega⟩ : Fin n) ≠ ⟨a - 1, by omega⟩ := fun heq => by
        have := congrArg Fin.val heq; dsimp only at this; omega
      have hne3 : (⟨u - 2, by omega⟩ : Fin n) ≠ ⟨a - 2, by omega⟩ := fun heq => by
        have := congrArg Fin.val heq; dsimp only at this; omega
      have hne4 : (⟨u - 2, by omega⟩ : Fin n) ≠ ⟨a - 1, by omega⟩ := fun heq => by
        have := congrArg Fin.val heq; dsimp only at this
        obtain ⟨k1, _⟩ := ha_ev; obtain ⟨k2, _⟩ := hu_ev; omega
      dsimp only at hih ⊢
      simp only [swapList, Perm.mul_apply, hih.1, hih.2,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne3 hne4]
      exact ⟨trivial, trivial⟩

-- List-level ValidCanon, canonSign, canonJ bridge
lemma validCanon_of_list {n : ℕ} {T : Finset ℕ} {L : List Block} (hnd : L.Nodup)
    (hblk : ∀ b ∈ L, b.valid ∧ b.splitOk T ∧ b.isUV = true)
    (huP : (L.flatMap Block.uLabels).Perm ((List.range n).map (· + 1)))
    (hvP : (L.flatMap Block.vLabels).Perm ((List.range n).map (· + 1)))
    (hintU : (L.flatMap Block.intU).toFinset = T)
    (hintV : (L.flatMap Block.intV).toFinset = T) :
    ValidCanon n T L.toFinset ∧
    canonSign L.toFinset = evenSign L ∧
    canonJ L.toFinset = (L.filter fun b => decide (revSign b = -1)).length := by
  have hp : L.toFinset.toList.Perm L := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd]
    intro b; simp
  have hVC : ValidCanon n T L.toFinset := by
    refine ⟨fun b hb => hblk b (List.mem_toFinset.mp hb),
      (hp.flatMap fun x _ => List.Perm.refl x.uLabels).trans huP,
      (hp.flatMap fun x _ => List.Perm.refl x.vLabels).trans hvP, ?_, ?_⟩
    · rw [← hintU]; ext x; simp only [List.mem_toFinset]
      exact (hp.flatMap fun b _ => List.Perm.refl b.intU).mem_iff
    · rw [← hintV]; ext x; simp only [List.mem_toFinset]
      exact (hp.flatMap fun b _ => List.Perm.refl b.intV).mem_iff
  have hndU : (L.flatMap Block.uLabels).Nodup :=
    huP.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
  have hndV : (L.flatMap Block.vLabels).Nodup :=
    hvP.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
  have hsign : canonSign L.toFinset = evenSign L := by
    unfold canonSign
    exact (evenSign_perm hp.symm
      (fun b hb => (Block.uLabels_length_of_isUV (hblk b hb).2.2).1) hndU hndV).symm
  have hJ : canonJ L.toFinset = (L.filter fun b => decide (revSign b = -1)).length := by
    unfold canonJ
    have hfilt : (L.toFinset.filter fun b => revSign b = -1) =
        (L.filter fun b => decide (revSign b = -1)).toFinset := by
      ext b; simp
    rw [hfilt, List.toFinset_card_of_nodup (hnd.filter _)]
  exact ⟨hVC, hsign, hJ⟩

-- Helper: list of distinct-head? blocks is Nodup
lemma nodup_of_head_inj {L : List Block} (h : (L.map fun b => b.vs.head?).Nodup) : L.Nodup :=
  List.Nodup.of_map _ h

-- Helper: perm of Icc 1 n toList with (List.range n).map (· + 1)
lemma perm_Icc_toList_range_map (n : ℕ) :
    (Icc 1 n).toList.Perm ((List.range n).map (· + 1)) := by
  have hnd2 : ((List.range n).map (· + 1)).Nodup :=
    List.nodup_range.map fun _ _ h => by omega
  rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd2]
  intro x
  simp only [Finset.mem_toList, mem_Icc, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨h1, hn⟩; exact ⟨x - 1, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩; omega

-- Helper: verify π on concatenated blocks block-by-block
lemma perm_matches_flatMap {n : ℕ} {L : List Block} {π : Perm (Fin n)}
    (hlen : ∀ b ∈ L, b.uLabels.length = b.vLabels.length)
    (hmatch : ∀ b ∈ L, ∀ i (hi : i < b.uLabels.length),
      ∃ (hv : i < b.vLabels.length) (hlt : b.uLabels[i]'hi - 1 < n),
        (π ⟨b.uLabels[i]'hi - 1, hlt⟩).val + 1 = b.vLabels[i]'hv) :
    ∀ i (hi : i < (L.flatMap Block.uLabels).length),
      ∃ (hv : i < (L.flatMap Block.vLabels).length)
        (hlt : (L.flatMap Block.uLabels)[i]'hi - 1 < n),
        (π ⟨(L.flatMap Block.uLabels)[i]'hi - 1, hlt⟩).val + 1 =
          (L.flatMap Block.vLabels)[i]'hv := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons b bs ih =>
    intro i hi
    simp only [List.flatMap_cons, List.length_append] at hi ⊢
    have hblen := hlen b List.mem_cons_self
    by_cases hlt_b : i < b.uLabels.length
    · obtain ⟨hv, hlt, heq⟩ := hmatch b List.mem_cons_self i hlt_b
      refine ⟨by omega, ?_, ?_⟩
      · simpa [List.getElem_append_left hlt_b] using hlt
      · simpa [List.getElem_append_left hlt_b, List.getElem_append_left hv] using heq
    · have hi' : i - b.uLabels.length < (bs.flatMap Block.uLabels).length := by omega
      obtain ⟨hv', hlt', heq'⟩ := ih (fun x hx => hlen x (List.mem_cons_of_mem b hx))
        (fun x hx => hmatch x (List.mem_cons_of_mem b hx)) (i - b.uLabels.length) hi'
      have hge_v : b.vLabels.length ≤ i := by omega
      have hge_u : b.uLabels.length ≤ i := by omega
      refine ⟨by omega, ?_, ?_⟩
      · simpa [List.getElem_append_right hge_u] using hlt'
      · simpa [List.getElem_append_right hge_u, List.getElem_append_right hge_v, hblen] using heq'

/- Case A: T = ∅ -/
lemma polyQ_empty (n : ℕ) :
    polyQ n ∅ = Polynomial.C 1 * Polynomial.X ^ (n / 2) := by
  have hT : (∅ : Finset ℕ) ⊆ dyadicL n := Finset.empty_subset _
  let L0 : List Block := (Icc 1 n).toList.map blkIso
  have hL0_nd : L0.Nodup := by
    apply (Finset.nodup_toList (Icc 1 n)).map
    intro x y h
    have := congrArg Block.vs h
    simp [blkIso] at this
    exact this
  have hL0_u : L0.flatMap Block.uLabels = (Icc 1 n).toList := by
    have hgen : ∀ (xs : List ℕ), (xs.map blkIso).flatMap Block.uLabels = xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simp [blkIso, Block.uLabels, evenPos, ih]
    exact hgen _
  have hL0_v : L0.flatMap Block.vLabels = (Icc 1 n).toList := by
    have hgen : ∀ (xs : List ℕ), (xs.map blkIso).flatMap Block.vLabels = xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simp [blkIso, Block.vLabels, oddPos, ih]
    exact hgen _
  have hL0_iU : L0.flatMap Block.intU = [] := by
    have hgen : ∀ (xs : List ℕ), (xs.map blkIso).flatMap Block.intU = [] := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simp [blkIso, Block.intU, Block.edges, Block.edgesAux, splitVertsU, ih]
    exact hgen _
  have hL0_iV : L0.flatMap Block.intV = [] := by
    have hgen : ∀ (xs : List ℕ), (xs.map blkIso).flatMap Block.intV = [] := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simp [blkIso, Block.intV, Block.edges, Block.edgesAux, splitVertsU, ih]
    exact hgen _
  have hL0_blk : ∀ b ∈ L0, b.valid ∧ b.splitOk ∅ ∧ b.isUV = true := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    have hx1 : 0 < x := by have := (mem_Icc.mp (Finset.mem_toList.mp hx)).1; omega
    have hp := blkIso_props (T := ∅) hx1
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hvc0 := validCanon_of_list hL0_nd hL0_blk
    (hL0_u ▸ perm_Icc_toList_range_map n) (hL0_v ▸ perm_Icc_toList_range_map n)
    (by simp [hL0_iU]) (by simp [hL0_iV])
  have huniq : validCanonFinset n ∅ = {L0.toFinset} := by
    ext ℬ
    rw [mem_validCanonFinset_iff hT, mem_singleton]
    constructor
    · intro hVC
      have hndU : (ℬ.toList.flatMap Block.uLabels).Nodup :=
        hVC.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
      have hndV : (ℬ.toList.flatMap Block.vLabels).Nodup :=
        hVC.2.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
      have hall_iso : ∀ b ∈ ℬ, ∃ x ∈ Icc 1 n, b = blkIso x := by
        intro b hb
        have hbm := hVC.1 b hb
        have hndUb : b.uLabels.Nodup := by
          have := List.nodup_flatMap.mp hndU
          exact this.1 b (Finset.mem_toList.mpr hb)
        have hndVb : b.vLabels.Nodup := by
          have := List.nodup_flatMap.mp hndV
          exact this.1 b (Finset.mem_toList.mpr hb)
        rcases classify_valid_UV_block (T := ∅) (by simp) hbm.1 hbm.2.1 hbm.2.2 hndUb hndVb with
          ⟨x, _, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨u, _, _, hu, _⟩ | ⟨_, _, _, h2, _⟩ |
          ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩
        · have hx_mem : x ∈ (List.range n).map (· + 1) :=
            hVC.2.1.subset (List.mem_flatMap.mpr ⟨blkIso x, Finset.mem_toList.mpr hb, by simp [blkIso, Block.uLabels, evenPos]⟩)
          obtain ⟨k, hk, heq⟩ := List.mem_map.mp hx_mem
          have := List.mem_range.mp hk
          exact ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
        · cases xs with
          | nil =>
            have h1_mem : 1 ∈ (List.range n).map (· + 1) :=
              hVC.2.1.subset (List.mem_flatMap.mpr ⟨blkU1 [], Finset.mem_toList.mpr hb, by simp [blkU1, dupList, Block.uLabels, evenPos]⟩)
            obtain ⟨k, hk, heq⟩ := List.mem_map.mp h1_mem
            have := List.mem_range.mp hk
            exact ⟨1, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
          | cons a _ => exact (Finset.notMem_empty a (hxs a List.mem_cons_self).1).elim
        · exact (Finset.notMem_empty u hu).elim
        · exact (Finset.notMem_empty 2 h2).elim
        · exact (Finset.notMem_empty 2 h2).elim
        · exact (Finset.notMem_empty 2 h2).elim
        · exact (Finset.notMem_empty 2 h2).elim
      ext b
      constructor
      · intro hb
        obtain ⟨x, hx, rfl⟩ := hall_iso b hb
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩)
      · intro hb
        simp only [L0, List.mem_toFinset, List.mem_map, Finset.mem_toList] at hb
        obtain ⟨x, hx, rfl⟩ := hb
        have hx_mem : x ∈ ℬ.toList.flatMap Block.uLabels :=
          hVC.2.1.symm.subset ((perm_Icc_toList_range_map n).subset (Finset.mem_toList.mpr hx))
        obtain ⟨b', hb', hxu⟩ := List.mem_flatMap.mp hx_mem
        obtain ⟨y, _, rfl⟩ := hall_iso b' (Finset.mem_toList.mp hb')
        simp only [blkIso, Block.uLabels, evenPos, ↓reduceIte, List.mem_singleton] at hxu
        subst hxu
        exact Finset.mem_toList.mp hb'
    · rintro rfl; exact hvc0.1
  unfold polyQ
  rw [huniq, Finset.sum_singleton, hvc0.2.1, hvc0.2.2]
  have hsign : evenSign L0 = 1 := by
    unfold evenSign
    rw [hL0_u, hL0_v]
    have hh : (L0.map Block.hSum).sum = 0 := by
      have h0 : ∀ b ∈ L0, b.hSum = 0 := by
        intro b hb
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
        simp [blkIso, Block.hSum, Block.edges, Block.edgesAux, oddPos]
      exact List.sum_eq_zero fun y hy => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy; exact h0 b hb
    rw [hh, pow_zero, mul_one]
    have hsq : listSign (Icc 1 n).toList * listSign (Icc 1 n).toList = 1 := by
      unfold listSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num
    exact hsq
  have hJ : (L0.filter fun b => decide (revSign b = -1)).length = n / 2 := by
    have h1 : (L0.filter fun b => decide (revSign b = -1)).length =
        ((Icc 1 n).filter Even).card := by
      have heq : (L0.filter fun b => decide (revSign b = -1)) =
          ((Icc 1 n).toList.filter fun x => decide (Even x)).map blkIso := by
        simp only [L0, List.filter_map]
        congr 1
        refine List.filter_congr fun x hx => ?_
        have hx1 : 0 < x := by have := (mem_Icc.mp (Finset.mem_toList.mp hx)).1; omega
        simp [(blkIso_props (T := ∅) hx1).2.2.2.2.2.2.2.2]
      rw [heq, List.length_map]
      have hnd_f : ((Icc 1 n).toList.filter fun x => decide (Even x)).Nodup :=
        (Finset.nodup_toList _).filter _
      rw [← List.toFinset_card_of_nodup hnd_f]
      congr 1
      ext x; simp
    rw [h1, Icc_filter_even_card]
  rw [hsign, hJ]

-- Helper: injectivity of dupList and constructors!
lemma dupList_inj {xs ys : List ℕ} (h : dupList xs = dupList ys) : xs = ys := by
  have := congrArg evenPos h
  simpa [evenPos_dupList] using this

lemma blkU1_inj {xs ys : List ℕ} (h : blkU1 xs = blkU1 ys) : xs = ys := by
  have h1 := congrArg Block.uLabels h
  have h2 : (blkU1 xs).uLabels = 1 :: xs := by
    simp [blkU1, Block.uLabels, evenPos_cons, oddPos_append, dupList_length, oddPos_dupList, oddPos]
  have h3 : (blkU1 ys).uLabels = 1 :: ys := by
    simp [blkU1, Block.uLabels, evenPos_cons, oddPos_append, dupList_length, oddPos_dupList, oddPos]
  rw [h2, h3] at h1
  exact (List.cons.inj h1).2

lemma blkB_inj {u1 u2 v1 v2 : ℕ} {xs1 xs2 : List ℕ}
    (h : blkB u1 xs1 v1 = blkB u2 xs2 v2) : u1 = u2 ∧ xs1 = xs2 ∧ v1 = v2 := by
  have hv := congrArg Block.vLabels h
  have hu := congrArg Block.uLabels h
  have hv1 : (blkB u1 xs1 v1).vLabels = u1 :: xs1 ++ [v1 - 1] := by
    simp [blkB, Block.vLabels, oddPos, oddPos_append, dupList_length, oddPos_dupList]
  have hv2 : (blkB u2 xs2 v2).vLabels = u2 :: xs2 ++ [v2 - 1] := by
    simp [blkB, Block.vLabels, oddPos, oddPos_append, dupList_length, oddPos_dupList]
  have hu1 : (blkB u1 xs1 v1).uLabels = (u1 - 1) :: xs1 ++ [v1] := by
    simp [blkB, Block.uLabels, evenPos, evenPos_append, dupList_length, evenPos_dupList]
  have hu2 : (blkB u2 xs2 v2).uLabels = (u2 - 1) :: xs2 ++ [v2] := by
    simp [blkB, Block.uLabels, evenPos, evenPos_append, dupList_length, evenPos_dupList]
  rw [hv1, hv2] at hv
  rw [hu1, hu2] at hu
  have hu_eq : u1 = u2 := (List.cons.inj hv).1
  have htail := (List.cons.inj hu).2
  have hxs_v : xs1 = xs2 ∧ v1 = v2 := by
    have hl := List.append_inj_left' htail rfl
    have hr := List.append_inj_right' htail rfl
    exact ⟨hl, List.singleton_injective hr⟩
  exact ⟨hu_eq, hxs_v.1, hxs_v.2⟩

-- Helper: finset toList permutation when partitioned into 4 pairwise disjoint pieces
lemma perm_partition_four {S A1 A2 A3 A4 : Finset ℕ}
    (hU : A1 ∪ A2 ∪ A3 ∪ A4 = S)
    (h12 : Disjoint A1 A2) (h13 : Disjoint A1 A3) (h14 : Disjoint A1 A4)
    (h23 : Disjoint A2 A3) (h24 : Disjoint A2 A4) (h34 : Disjoint A3 A4) :
    (A1.toList ++ A2.toList ++ A3.toList ++ A4.toList).Perm S.toList := by
  have hnd : (A1.toList ++ A2.toList ++ A3.toList ++ A4.toList).Nodup := by
    simp only [List.nodup_append, Finset.nodup_toList, true_and, List.mem_append, Finset.mem_toList]
    refine ⟨⟨fun x hx y hy hxy => ?_, ?_⟩, ?_⟩
    · subst hxy; exact Finset.disjoint_left.mp h12 hx hy
    · intro x hx y hy hxy; subst hxy
      rcases hx with hx | hx
      · exact Finset.disjoint_left.mp h13 hx hy
      · exact Finset.disjoint_left.mp h23 hx hy
    · intro x hx y hy hxy; subst hxy
      rcases hx with (hx | hx) | hx
      · exact Finset.disjoint_left.mp h14 hx hy
      · exact Finset.disjoint_left.mp h24 hx hy
      · exact Finset.disjoint_left.mp h34 hx hy
  rw [List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList S)]
  intro x
  rw [← hU]
  simp

-- Helper: list of Fin n from a list of ℕ in [1, n]
def listToFin {n : ℕ} : (xs : List ℕ) → (∀ x ∈ xs, 1 ≤ x ∧ x ≤ n) → List (Fin n)
  | [], _ => []
  | x :: xs, h =>
    have hx := h x List.mem_cons_self
    ⟨x - 1, by omega⟩ :: listToFin xs (fun y hy => h y (List.mem_cons_of_mem x hy))

lemma listToFin_length {n : ℕ} (xs : List ℕ) (h : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n) :
    (listToFin xs h).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listToFin, ih]

lemma listToFin_getElem {n : ℕ} (xs : List ℕ) (h : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n)
    (i : ℕ) (hi : i < xs.length) :
    ((listToFin xs h)[i]'(by rw [listToFin_length]; exact hi)).val + 1 = xs[i]'hi := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      have hx := h x List.mem_cons_self
      simp only [listToFin, List.getElem_cons_zero]
      omega
    | succ j =>
      simp only [listToFin, List.getElem_cons_succ]
      exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) j (by simpa using hi)

lemma mem_listToFin_iff {n : ℕ} (xs : List ℕ) (h : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n) (y : Fin n) :
    y ∈ listToFin xs h ↔ y.val + 1 ∈ xs := by
  induction xs with
  | nil => simp [listToFin]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    simp only [listToFin, List.mem_cons, Fin.ext_iff, ih (fun z hz => h z (List.mem_cons_of_mem x hz))]
    constructor
    · rintro (heq | hm); left; omega; right; exact hm
    · rintro (heq | hm); left; omega; right; exact hm

lemma listToFin_nodup {n : ℕ} (xs : List ℕ) (h : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n) (hnd : xs.Nodup) :
    (listToFin xs h).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx := h x List.mem_cons_self
    simp only [listToFin, List.nodup_cons, mem_listToFin_iff]
    exact ⟨by simpa [show x - 1 + 1 = x by omega] using hnd.1,
      ih (fun z hz => h z (List.mem_cons_of_mem x hz)) hnd.2⟩

lemma list_ofFn_perm_finset_toList {α : Type*} [DecidableEq α] {S : Finset α} {k : ℕ}
    (e : Fin k ≃ S) (σ : Perm (Fin k)) :
    (List.ofFn fun i : Fin k => (e (σ i)).val).Perm S.toList := by
  have hnd : (List.ofFn fun i : Fin k => (e (σ i)).val).Nodup := by
    rw [List.nodup_ofFn]
    intro i j h
    exact σ.injective (e.injective (Subtype.ext h))
  rw [List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList S)]
  intro x
  simp only [List.mem_ofFn, Finset.mem_toList]
  constructor
  · rintro ⟨i, rfl⟩; exact (e (σ i)).property
  · intro hx; exact ⟨σ.symm (e.symm ⟨x, hx⟩), by simp⟩

lemma perm_of_nodup_toFinset_eq {α : Type*} [DecidableEq α] {S : Finset α} {k : ℕ}
    (e : Fin k ≃ S) {L : List α} (hnd : L.Nodup) (hfin : L.toFinset = S) :
    ∃ σ : Perm (Fin k), (List.ofFn fun i : Fin k => (e (σ i)).val) = L := by
  have hlen : L.length = k := by
    have hc : S.card = k := by
      have := Fintype.card_congr e; simp at this; exact this.symm
    rw [← hc, ← hfin, List.toFinset_card_of_nodup hnd]
  let f : Fin k → Fin k := fun i =>
    e.symm ⟨L[i.val]'(by omega), hfin ▸ List.mem_toFinset.mpr (List.getElem_mem (by omega))⟩
  have hinj : Function.Injective f := fun i j hij => by
    have h1 := congrArg (fun x => (e x).val) hij
    simp only [f, Equiv.apply_symm_apply] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    simp [f, Equiv.ofBijective_apply]

/- Shared helpers for Case B and Case C -/

lemma mem_dupList_iff {x : ℕ} {xs : List ℕ} : x ∈ dupList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dupList]
  | cons y ys ih => simp [dupList, ih]

lemma list_split_at_elem {α : Type*} {x : α} {a₁ a₂ b₁ b₂ : List α}
    (h1 : x ∉ a₁) (h2 : x ∉ a₂) (heq : a₁ ++ x :: b₁ = a₂ ++ x :: b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => exact ⟨rfl, (List.cons.inj heq).2⟩
    | cons y ys =>
      have hxy := (List.cons.inj heq).1
      exact (h2 (hxy ▸ List.mem_cons_self)).elim
  | cons y ys ih =>
    cases a₂ with
    | nil =>
      have hxy := (List.cons.inj heq).1
      exact (h1 (hxy.symm ▸ List.mem_cons_self)).elim
    | cons z zs =>
      obtain ⟨hyz, htail⟩ := List.cons.inj heq
      obtain ⟨h1', h2'⟩ := ih (fun hm => h1 (List.mem_cons_of_mem y hm))
        (fun hm => h2 (List.mem_cons_of_mem z hm)) htail
      exact ⟨by rw [hyz, h1'], h2'⟩

lemma blkP1_inj {a1 a2 a3 b1 b2 b3 : List ℕ}
    (ha1 : 2 ∉ a1) (ha2 : 2 ∉ a2) (hb1 : 2 ∉ b1) (hb2 : 2 ∉ b2)
    (h : blkP1 a1 a2 a3 = blkP1 b1 b2 b3) : a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have hv := congrArg Block.vs h
  simp only [blkP1, List.append_assoc, List.singleton_append] at hv
  have ht := (List.cons.inj hv).2
  obtain ⟨hd1, ht1⟩ := list_split_at_elem (mt mem_dupList_iff.mp ha1) (mt mem_dupList_iff.mp hb1) ht
  obtain ⟨hd2, ht2⟩ := list_split_at_elem (mt mem_dupList_iff.mp ha2) (mt mem_dupList_iff.mp hb2) ht1
  have hd3 := List.append_inj_left' ht2 rfl
  exact ⟨dupList_inj hd1, dupList_inj hd2, dupList_inj hd3⟩

lemma blkP2_inj {u1 u2 v1 v2 : ℕ} {a2 a3 a4 b2 b3 b4 : List ℕ}
    (ha2 : 2 ∉ a2) (ha3 : 2 ∉ a3) (hb2 : 2 ∉ b2) (hb3 : 2 ∉ b3)
    (h : blkP2 u1 a2 a3 a4 v1 = blkP2 u2 b2 b3 b4 v2) :
    u1 = u2 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ v1 = v2 := by
  have hv := congrArg Block.vs h
  simp only [blkP2, List.append_assoc, List.cons_append, List.nil_append] at hv
  obtain ⟨hu, ht⟩ := List.cons.inj (List.cons.inj hv).2
  obtain ⟨hd2, ht2⟩ := list_split_at_elem (mt mem_dupList_iff.mp ha2) (mt mem_dupList_iff.mp hb2) ht
  obtain ⟨hd3, ht3⟩ := list_split_at_elem (mt mem_dupList_iff.mp ha3) (mt mem_dupList_iff.mp hb3) ht2
  have hd4 := List.append_inj_left' ht3 (show [v1, v1 - 1].length = [v2, v2 - 1].length from rfl)
  have hvv := List.append_inj_right' ht3 (show [v1, v1 - 1].length = [v2, v2 - 1].length from rfl)
  exact ⟨hu, dupList_inj hd2, dupList_inj hd3, dupList_inj hd4, (List.cons.inj hvv).1⟩

lemma blkP3a_inj {v1 v2 : ℕ} {a1 a2 b1 b2 : List ℕ}
    (ha1 : 2 ∉ a1) (hb1 : 2 ∉ b1)
    (h : blkP3a a1 a2 v1 = blkP3a b1 b2 v2) : a1 = b1 ∧ a2 = b2 ∧ v1 = v2 := by
  have hv := congrArg Block.vs h
  simp only [blkP3a, List.append_assoc, List.singleton_append] at hv
  have ht := (List.cons.inj hv).2
  obtain ⟨hd1, ht1⟩ := list_split_at_elem (mt mem_dupList_iff.mp ha1) (mt mem_dupList_iff.mp hb1) ht
  have hd2 := List.append_inj_left' ht1 (show [v1, v1 - 1].length = [v2, v2 - 1].length from rfl)
  have hvv := List.append_inj_right' ht1 (show [v1, v1 - 1].length = [v2, v2 - 1].length from rfl)
  exact ⟨dupList_inj hd1, dupList_inj hd2, (List.cons.inj hvv).1⟩

lemma blkP3b_inj {u1 u2 : ℕ} {a3 a4 b3 b4 : List ℕ}
    (ha3 : 2 ∉ a3) (hb3 : 2 ∉ b3)
    (h : blkP3b u1 a3 a4 = blkP3b u2 b3 b4) : u1 = u2 ∧ a3 = b3 ∧ a4 = b4 := by
  have hv := congrArg Block.vs h
  simp only [blkP3b, List.append_assoc, List.cons_append, List.nil_append] at hv
  obtain ⟨hu, ht⟩ := List.cons.inj (List.cons.inj hv).2
  obtain ⟨hd3, ht3⟩ := list_split_at_elem (mt mem_dupList_iff.mp ha3) (mt mem_dupList_iff.mp hb3) ht
  have hd4 := List.append_inj_left' ht3 rfl
  exact ⟨hu, dupList_inj hd3, dupList_inj hd4⟩

lemma list_ofFn_add {α : Type*} {a b : ℕ} (f : Fin (a + b) → α) :
    List.ofFn f = (List.ofFn fun i : Fin a => f (Fin.castAdd b i)) ++
      (List.ofFn fun j : Fin b => f (Fin.natAdd a j)) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    by_cases hia : i < a
    · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]; rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      congr 1; ext; simp; omega

lemma weakComp_split_prefix (a b N : ℕ) (F : (Fin a → ℕ) → PY) (G : (Fin b → ℕ) → PY) :
    ∑ rs ∈ weakComp (a + b) N,
      F (fun i => rs (Fin.castAdd b i)) * G (fun j => rs (Fin.natAdd a j)) =
    ∑ r0 ∈ range (N + 1), (∑ p ∈ weakComp a r0, F p) * (∑ q ∈ weakComp b (N - r0), G q) := by
  have hfib :
      ∑ rs ∈ weakComp (a + b) N,
        F (fun i => rs (Fin.castAdd b i)) * G (fun j => rs (Fin.natAdd a j)) =
      ∑ r0 ∈ range (N + 1),
        ∑ rs ∈ (weakComp (a + b) N).filter (fun rs => (∑ i : Fin a, rs (Fin.castAdd b i)) = r0),
          F (fun i => rs (Fin.castAdd b i)) * G (fun j => rs (Fin.natAdd a j)) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun rs hrs => ?_) _
    rw [mem_weakComp, Fin.sum_univ_add] at hrs
    rw [mem_range]; omega
  rw [hfib]
  refine Finset.sum_congr rfl fun r0 hr0 => ?_
  rw [mem_range] at hr0
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun rs _ => (fun i => rs (Fin.castAdd b i), fun j => rs (Fin.natAdd a j)))
    ?_ ?_ ?_ ?_
  · intro rs hrs
    obtain ⟨hw, hr0'⟩ := mem_filter.mp hrs
    rw [mem_weakComp, Fin.sum_univ_add] at hw
    rw [mem_product, mem_weakComp, mem_weakComp]
    dsimp only
    exact ⟨hr0', by omega⟩
  · intro rs1 _ rs2 _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    funext k
    refine Fin.addCases (fun i => congrFun h1 i) (fun j => congrFun h2 j) k
  · rintro ⟨p, q⟩ hpq
    rw [mem_product, mem_weakComp, mem_weakComp] at hpq
    dsimp only at hpq
    refine ⟨Fin.addCases p q, mem_filter.mpr ⟨mem_weakComp.mpr ?_, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      omega
    · simp only [Fin.addCases_left]; exact hpq.1
    · apply Prod.ext <;> (funext i; simp)
  · intro _ _; rfl

lemma coeff_Z_mul (k : ℕ) (P : PS) :
    PowerSeries.coeff k (Z * P) = if k = 0 then 0 else PowerSeries.coeff (k - 1) P := by
  cases k with
  | zero => simp [Z]
  | succ k => simp [Z]

lemma coeff_fPS_eq_weakComp1 (k : ℕ) :
    PowerSeries.coeff k fPS = ∑ p ∈ weakComp 1 k, wf (p 0) := by
  have hw : weakComp 1 k = {fun _ => k} := by
    ext p; simp only [mem_weakComp, Fin.sum_univ_one, mem_singleton]
    exact ⟨fun h => funext fun i => by rw [Fin.eq_zero i]; exact h, fun h => by rw [h]⟩
  rw [hw, Finset.sum_singleton]; simp [fPS]

lemma coeff_fPS_mul_a2PS_eq_sum (k : ℕ) :
    PowerSeries.coeff k (fPS * a2PS) =
      ∑ rs ∈ weakComp 4 k,
        wf (rs 0) * (Polynomial.C ((-1 : ℤ) ^ (rs 1 + rs 3)) *
          (if Odd (rs 1 + rs 2 + rs 3) then Polynomial.X else 1)) := by
  rw [PowerSeries.coeff_mul]
  have hanti :
      ∑ x ∈ HasAntidiagonal.antidiagonal k, PowerSeries.coeff x.1 fPS * PowerSeries.coeff x.2 a2PS =
      ∑ r0 ∈ range (k + 1), PowerSeries.coeff r0 fPS * PowerSeries.coeff (k - r0) a2PS := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx; rw [HasAntidiagonal.mem_antidiagonal] at hx; rw [mem_range]; omega
    · intro x1 h1 x2 h2 heq
      rw [HasAntidiagonal.mem_antidiagonal] at h1 h2; exact Prod.ext heq (by omega)
    · intro r0 hr0; rw [mem_range] at hr0
      exact ⟨(r0, k - r0), HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl⟩
    · intro x hx; rw [HasAntidiagonal.mem_antidiagonal] at hx
      rw [show k - x.1 = x.2 by omega]
  rw [hanti]
  have hrew : ∀ r0 ∈ range (k + 1),
      PowerSeries.coeff r0 fPS * PowerSeries.coeff (k - r0) a2PS =
      (∑ p ∈ weakComp 1 r0, wf (p 0)) *
        (∑ q ∈ weakComp 3 (k - r0),
          Polynomial.C ((-1 : ℤ) ^ (q 0 + q 2)) * (if Odd (q 0 + q 1 + q 2) then Polynomial.X else 1)) := by
    intro r0 _
    rw [coeff_fPS_eq_weakComp1, coeff_a2PS_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mem_weakComp, Fin.sum_univ_three] at hq
    rw [hq]
  rw [Finset.sum_congr rfl hrew, ← weakComp_split_prefix 1 3 k]
  refine Finset.sum_congr rfl fun rs _ => rfl

lemma coeff_mul_hPS_eq_weakComp (A : PS) (a m : ℕ) (F : (Fin a → ℕ) → PY)
    (hA : ∀ k, PowerSeries.coeff k A = ∑ p ∈ weakComp a k, F p) :
    PowerSeries.coeff m (hPS * A) =
      ∑ b ∈ range (m + 1),
        ∑ rs ∈ weakComp (a + b) (m - b),
          F (fun i => rs (Fin.castAdd b i)) * ∏ j : Fin b, wg (rs (Fin.natAdd a j) + 1) := by
  rw [mul_comm, PowerSeries.coeff_mul]
  have hexp :
      ∑ x ∈ HasAntidiagonal.antidiagonal m, PowerSeries.coeff x.1 A * PowerSeries.coeff x.2 hPS =
      ∑ x ∈ HasAntidiagonal.antidiagonal m,
        PowerSeries.coeff x.1 A * ∑ b ∈ range (m + 1), PowerSeries.coeff x.2 (gPS ^ b) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    congr 1
    rw [hPS_eq_geom_sum x.2]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hbn => ?_
    rw [mem_range] at hbn; exact sum_gPS_pow_coeff_zero (by omega)
  rw [hexp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  have hfilt :
      ∑ x ∈ HasAntidiagonal.antidiagonal m, PowerSeries.coeff x.1 A * PowerSeries.coeff x.2 (gPS ^ b) =
      ∑ r0 ∈ range (m - b + 1), PowerSeries.coeff r0 A * PowerSeries.coeff (m - r0) (gPS ^ b) := by
    have hsub : ∀ x ∈ HasAntidiagonal.antidiagonal m,
        PowerSeries.coeff x.1 A * PowerSeries.coeff x.2 (gPS ^ b) =
        if b ≤ x.2 then PowerSeries.coeff x.1 A * PowerSeries.coeff x.2 (gPS ^ b) else 0 := by
      intro x _; by_cases h : b ≤ x.2
      · simp [h]
      · rw [if_neg h, sum_gPS_pow_coeff_zero (by omega), mul_zero]
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx; obtain ⟨ha, hb'⟩ := mem_filter.mp hx
      rw [HasAntidiagonal.mem_antidiagonal] at ha; rw [mem_range]; omega
    · intro x1 h1 x2 h2 heq
      obtain ⟨ha1, _⟩ := mem_filter.mp h1; obtain ⟨ha2, _⟩ := mem_filter.mp h2
      rw [HasAntidiagonal.mem_antidiagonal] at ha1 ha2; exact Prod.ext heq (by omega)
    · intro r0 hr0; rw [mem_range] at hr0
      exact ⟨(r0, m - r0), mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr (by omega), by omega⟩, rfl⟩
    · intro x hx; obtain ⟨ha, _⟩ := mem_filter.mp hx
      rw [HasAntidiagonal.mem_antidiagonal] at ha; rw [show m - x.1 = x.2 by omega]
  rw [hfilt, weakComp_split_prefix a b (m - b) F (fun q => ∏ j : Fin b, wg (q j + 1))]
  refine Finset.sum_congr rfl fun r0 hr0 => ?_
  rw [mem_range] at hr0
  rw [hA r0, coeff_gPS_pow_eq_sum_weakComp b (m - r0) (by omega),
    show m - r0 - b = m - b - r0 by omega]

lemma coeff_mul_Z_hPS_sq_eq_weakComp (A : PS) (a m : ℕ) (F : (Fin a → ℕ) → PY)
    (hA : ∀ k, PowerSeries.coeff k A = ∑ p ∈ weakComp a k, F p) :
    PowerSeries.coeff m (Z * hPS ^ 2 * A) =
      ∑ c ∈ range m, ((c + 1 : ℕ) : PY) *
        ∑ rs ∈ weakComp (a + c) (m - (c + 1)),
          F (fun i => rs (Fin.castAdd c i)) * ∏ j : Fin c, wg (rs (Fin.natAdd a j) + 1) := by
  cases m with
  | zero => simp [Z]
  | succ m' =>
    rw [mul_assoc, coeff_Z_mul, if_neg (Nat.succ_ne_zero m'), Nat.add_sub_cancel,
      mul_comm (hPS ^ 2) A, PowerSeries.coeff_mul]
    have hexp :
        ∑ x ∈ HasAntidiagonal.antidiagonal m', PowerSeries.coeff x.1 A * PowerSeries.coeff x.2 (hPS ^ 2) =
        ∑ x ∈ HasAntidiagonal.antidiagonal m',
          PowerSeries.coeff x.1 A *
            ∑ c ∈ range (m' + 1), ((c + 1 : ℕ) : PY) * PowerSeries.coeff x.2 (gPS ^ c) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      congr 1
      rw [coeff_hPS_sq_eq_sum x.2]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun c _ hcn => ?_
      rw [mem_range] at hcn; rw [sum_gPS_pow_coeff_zero (by omega), mul_zero]
    rw [hexp]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [mem_range] at hc
    have hpull :
        ∑ x ∈ HasAntidiagonal.antidiagonal m',
          PowerSeries.coeff x.1 A * (((c + 1 : ℕ) : PY) * PowerSeries.coeff x.2 (gPS ^ c)) =
        ((c + 1 : ℕ) : PY) *
          ∑ x ∈ HasAntidiagonal.antidiagonal m',
            PowerSeries.coeff x.1 A * PowerSeries.coeff x.2 (gPS ^ c) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull, ← Finset.mul_sum]
    congr 1
    have hfilt :
        ∑ x ∈ HasAntidiagonal.antidiagonal m', PowerSeries.coeff x.1 A * PowerSeries.coeff x.2 (gPS ^ c) =
        ∑ r0 ∈ range (m' - c + 1), PowerSeries.coeff r0 A * PowerSeries.coeff (m' - r0) (gPS ^ c) := by
      have hsub : ∀ x ∈ HasAntidiagonal.antidiagonal m',
          PowerSeries.coeff x.1 A * PowerSeries.coeff x.2 (gPS ^ c) =
          if c ≤ x.2 then PowerSeries.coeff x.1 A * PowerSeries.coeff x.2 (gPS ^ c) else 0 := by
        intro x _; by_cases h : c ≤ x.2
        · simp [h]
        · rw [if_neg h, sum_gPS_pow_coeff_zero (by omega), mul_zero]
      rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx; obtain ⟨ha, hc'⟩ := mem_filter.mp hx
        rw [HasAntidiagonal.mem_antidiagonal] at ha; rw [mem_range]; omega
      · intro x1 h1 x2 h2 heq
        obtain ⟨ha1, _⟩ := mem_filter.mp h1; obtain ⟨ha2, _⟩ := mem_filter.mp h2
        rw [HasAntidiagonal.mem_antidiagonal] at ha1 ha2; exact Prod.ext heq (by omega)
      · intro r0 hr0; rw [mem_range] at hr0
        exact ⟨(r0, m' - r0), mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr (by omega), by omega⟩, rfl⟩
      · intro x hx; obtain ⟨ha, _⟩ := mem_filter.mp hx
        rw [HasAntidiagonal.mem_antidiagonal] at ha; rw [show m' - x.1 = x.2 by omega]
    have hrhs :
        ∑ rs ∈ weakComp (a + c) (m'.succ - (c + 1)),
          F (fun i => rs (Fin.castAdd c i)) * ∏ j : Fin c, wg (rs (Fin.natAdd a j) + 1) =
        ∑ r0 ∈ range (m' - c + 1),
          (∑ p ∈ weakComp a r0, F p) * (∑ q ∈ weakComp c (m' - c - r0), ∏ j : Fin c, wg (q j + 1)) := by
      rw [show m'.succ - (c + 1) = m' - c by omega]
      exact weakComp_split_prefix a c (m' - c) F (fun q => ∏ j : Fin c, wg (q j + 1))
    rw [hfilt, hrhs]
    refine Finset.sum_congr rfl fun r0 hr0 => ?_
    rw [mem_range] at hr0
    rw [hA r0, coeff_gPS_pow_eq_sum_weakComp c (m' - r0) (by omega),
      show m' - r0 - c = m' - c - r0 by omega]

lemma wf_eq_X_pow (r : ℕ) : (Polynomial.X : PY) ^ (if Odd r then 1 else 0) = wf r := by
  unfold wf
  rcases Nat.even_or_odd r with he | ho
  · simp [he, Nat.not_odd_iff_even.mpr he]
  · simp [ho, Nat.not_even_iff_odd.mpr ho]

lemma wg_succ_eq_C_mul_X_pow (r : ℕ) :
    Polynomial.C ((-1 : ℤ) ^ r) * (Polynomial.X : PY) ^ (if Odd (r + 1) then 1 else 0) = wg (r + 1) := by
  unfold wg
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · have ho : Odd (r + 1) := ⟨k, by omega⟩
    have hp : (-1 : ℤ) ^ r = 1 := by rw [neg_one_pow_add_mod _ 0 (by omega)]; norm_num
    simp [ho, hp]
  · have hno : ¬Odd (r + 1) := by rintro ⟨t, ht⟩; omega
    have hp : (-1 : ℤ) ^ r = -1 := by rw [neg_one_pow_add_mod _ 1 (by omega)]; norm_num
    simp [hno, hp]

lemma blkB_list_uLabels_perm (k : ℕ) (f1 f3 : Fin k → ℕ) (f2 : Fin k → List ℕ) :
    ((List.ofFn fun i : Fin k => blkB (f1 i) (f2 i) (f3 i)).flatMap Block.uLabels).Perm
      ((List.ofFn fun i : Fin k => f1 i - 1) ++ (List.ofFn f2).flatten ++ List.ofFn f3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.flatMap_cons, List.flatten_cons]
    have hhead : (blkB (f1 0) (f2 0) (f3 0)).uLabels = (f1 0 - 1) :: f2 0 ++ [f3 0] := by
      simp [blkB, Block.uLabels, evenPos, evenPos_append, dupList_length, evenPos_dupList]
    rw [hhead]
    have hih := ih (f1 ∘ Fin.succ) (f3 ∘ Fin.succ) (f2 ∘ Fin.succ)
    refine ((List.Perm.refl _).append hih).trans ?_
    simp only [Function.comp_def, List.cons_append]
    apply List.Perm.cons
    have p1 : (f2 0 ++ [f3 0] ++ ((List.ofFn fun i : Fin k => f1 i.succ - 1) ++
        (List.ofFn fun i : Fin k => f2 i.succ).flatten ++ List.ofFn fun i : Fin k => f3 i.succ)).Perm
        (f2 0 ++ ((List.ofFn fun i : Fin k => f1 i.succ - 1) ++
        (List.ofFn fun i : Fin k => f2 i.succ).flatten ++ f3 0 :: List.ofFn fun i : Fin k => f3 i.succ)) := by
      simp only [List.append_assoc, List.singleton_append]
      apply List.Perm.append_left
      simpa [List.append_assoc] using (List.perm_middle (a := f3 0)
        (l₁ := (List.ofFn fun i : Fin k => f1 i.succ - 1) ++ (List.ofFn fun i : Fin k => f2 i.succ).flatten)
        (l₂ := List.ofFn fun i : Fin k => f3 i.succ)).symm
    refine p1.trans ?_
    have pa : (f2 0 ++ (List.ofFn fun i : Fin k => f1 i.succ - 1)).Perm
        ((List.ofFn fun i : Fin k => f1 i.succ - 1) ++ f2 0) := List.perm_append_comm
    simpa [List.append_assoc] using pa.append_right _

lemma blkB_list_vLabels_perm (k : ℕ) (f1 f3 : Fin k → ℕ) (f2 : Fin k → List ℕ) :
    ((List.ofFn fun i : Fin k => blkB (f1 i) (f2 i) (f3 i)).flatMap Block.vLabels).Perm
      ((List.ofFn f1) ++ (List.ofFn f2).flatten ++ List.ofFn fun i : Fin k => f3 i - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.flatMap_cons, List.flatten_cons]
    have hhead : (blkB (f1 0) (f2 0) (f3 0)).vLabels = f1 0 :: f2 0 ++ [f3 0 - 1] := by
      simp [blkB, Block.vLabels, oddPos, oddPos_append, dupList_length, oddPos_dupList]
    rw [hhead]
    have hih := ih (f1 ∘ Fin.succ) (f3 ∘ Fin.succ) (f2 ∘ Fin.succ)
    refine ((List.Perm.refl _).append hih).trans ?_
    simp only [Function.comp_def, List.cons_append]
    apply List.Perm.cons
    have p1 : (f2 0 ++ [f3 0 - 1] ++ ((List.ofFn fun i : Fin k => f1 i.succ) ++
        (List.ofFn fun i : Fin k => f2 i.succ).flatten ++ List.ofFn fun i : Fin k => f3 i.succ - 1)).Perm
        (f2 0 ++ ((List.ofFn fun i : Fin k => f1 i.succ) ++
        (List.ofFn fun i : Fin k => f2 i.succ).flatten ++ (f3 0 - 1) :: List.ofFn fun i : Fin k => f3 i.succ - 1)) := by
      simp only [List.append_assoc, List.singleton_append]
      apply List.Perm.append_left
      simpa [List.append_assoc] using (List.perm_middle (a := f3 0 - 1)
        (l₁ := (List.ofFn fun i : Fin k => f1 i.succ) ++ (List.ofFn fun i : Fin k => f2 i.succ).flatten)
        (l₂ := List.ofFn fun i : Fin k => f3 i.succ - 1)).symm
    refine p1.trans ?_
    have pa : (f2 0 ++ (List.ofFn fun i : Fin k => f1 i.succ)).Perm
        ((List.ofFn fun i : Fin k => f1 i.succ) ++ f2 0) := List.perm_append_comm
    simpa [List.append_assoc] using pa.append_right _

lemma blkB_list_intU_perm {T : Finset ℕ} (k : ℕ) (f1 f3 : Fin k → ℕ) (f2 : Fin k → List ℕ)
    (h1 : ∀ i, f1 i ∈ T ∧ 2 ≤ f1 i) (h3 : ∀ i, f3 i ∈ T ∧ 2 ≤ f3 i)
    (h2 : ∀ i, ∀ x ∈ f2 i, x ∈ T ∧ 2 ≤ x) :
    ((List.ofFn fun i : Fin k => blkB (f1 i) (f2 i) (f3 i)).flatMap Block.intU).Perm
      ((List.ofFn f2).flatten ++ List.ofFn f3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.flatMap_cons, List.flatten_cons,
      (blkB_props (h1 0) (h3 0) (h2 0)).2.2.2.2.2.1]
    have hih := ih (f1 ∘ Fin.succ) (f3 ∘ Fin.succ) (f2 ∘ Fin.succ)
      (fun j => h1 j.succ) (fun j => h3 j.succ) (fun j => h2 j.succ)
    refine ((List.Perm.refl _).append hih).trans ?_
    simp only [Function.comp_def, List.append_assoc, List.singleton_append]
    apply List.Perm.append_left
    exact List.perm_middle.symm

lemma blkB_list_intV_perm {T : Finset ℕ} (k : ℕ) (f1 f3 : Fin k → ℕ) (f2 : Fin k → List ℕ)
    (h1 : ∀ i, f1 i ∈ T ∧ 2 ≤ f1 i) (h3 : ∀ i, f3 i ∈ T ∧ 2 ≤ f3 i)
    (h2 : ∀ i, ∀ x ∈ f2 i, x ∈ T ∧ 2 ≤ x) :
    ((List.ofFn fun i : Fin k => blkB (f1 i) (f2 i) (f3 i)).flatMap Block.intV).Perm
      (List.ofFn f1 ++ (List.ofFn f2).flatten) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.flatMap_cons, List.flatten_cons,
      (blkB_props (h1 0) (h3 0) (h2 0)).2.2.2.2.2.2]
    have hih := ih (f1 ∘ Fin.succ) (f3 ∘ Fin.succ) (f2 ∘ Fin.succ)
      (fun j => h1 j.succ) (fun j => h3 j.succ) (fun j => h2 j.succ)
    refine ((List.Perm.refl _).append hih).trans ?_
    simp only [Function.comp_def, List.cons_append]
    apply List.Perm.cons
    have pa : (f2 0 ++ List.ofFn fun i : Fin k => f1 i.succ).Perm
        ((List.ofFn fun i : Fin k => f1 i.succ) ++ f2 0) := List.perm_append_comm
    simpa [List.append_assoc] using pa.append_right _

lemma isoList_uLabels (xs : List ℕ) : (xs.map blkIso).flatMap Block.uLabels = xs := by
  induction xs with | nil => rfl | cons x xs ih => simp [blkIso, Block.uLabels, evenPos, ih]

lemma isoList_vLabels (xs : List ℕ) : (xs.map blkIso).flatMap Block.vLabels = xs := by
  induction xs with | nil => rfl | cons x xs ih => simp [blkIso, Block.vLabels, oddPos, ih]

lemma isoList_intU (xs : List ℕ) : (xs.map blkIso).flatMap Block.intU = [] := by
  induction xs with | nil => rfl | cons x xs ih =>
    simp [blkIso, Block.intU, Block.edges, Block.edgesAux, splitVertsU, ih]

lemma isoList_intV (xs : List ℕ) : (xs.map blkIso).flatMap Block.intV = [] := by
  induction xs with | nil => rfl | cons x xs ih =>
    simp [blkIso, Block.intV, Block.edges, Block.edgesAux, splitVertsU, ih]

lemma isoList_hSum (xs : List ℕ) : ((xs.map blkIso).map Block.hSum).sum = 0 := by
  apply List.sum_eq_zero; intro y hy
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
  simp [blkIso, Block.hSum, Block.edges, Block.edgesAux, oddPos]

lemma isoList_revSign_card {n : ℕ} {T B : Finset ℕ} (hT : T ⊆ dyadicL n) (hBT : B ⊆ T) :
    (((isoSet n T B).toList.map blkIso).filter fun b => decide (revSign b = -1)).length =
      n / 2 - T.card := by
  have heq : (((isoSet n T B).toList.map blkIso).filter fun b => decide (revSign b = -1)) =
      ((isoSet n T B).toList.filter fun x => decide (Even x)).map blkIso := by
    rw [List.filter_map]; congr 1
    refine List.filter_congr fun x hx => ?_
    have hx1 : 0 < x := by
      have := (mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1).1; omega
    simp [(blkIso_props (T := T) hx1).2.2.2.2.2.2.2.2]
  rw [heq, List.length_map, ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
  have hset : ((isoSet n T B).toList.filter fun x => decide (Even x)).toFinset =
      (isoSet n T B).filter Even := by ext x; simp
  rw [hset]
  exact (isoSet_even_card hT hBT).1

lemma isoSet_partition_perm {n : ℕ} {T B : Finset ℕ} (hT : T ⊆ dyadicL n) (hBT : B ⊆ T)
    (hBge4 : ∀ u ∈ B, 4 ≤ u) (hn1 : 1 ≤ n) :
    (({1} : Finset ℕ).toList ++ T.toList ++ (B.image (· - 1)).toList ++ (isoSet n T B).toList).Perm
      ((List.range n).map (· + 1)) := by
  have hpart : ({1} ∪ T ∪ B.image (· - 1) ∪ isoSet n T B) = Icc 1 n := by
    ext x
    simp only [isoSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_image, mem_Icc]
    constructor
    · rintro (((rfl | hxT) | ⟨u, huB, rfl⟩) | ⟨hxIcc, _⟩)
      · omega
      · obtain ⟨h2, _, hle⟩ := dyadicL_even (hT hxT); omega
      · obtain ⟨_, _, hle⟩ := dyadicL_even (hT (hBT huB)); have := hBge4 u huB; omega
      · exact hxIcc
    · intro hxIcc
      by_cases h1 : x = 1
      · left; left; left; exact h1
      · by_cases h2 : x ∈ T
        · left; left; right; exact h2
        · by_cases h3 : ∃ u ∈ B, u - 1 = x
          · left; right; exact h3
          · right
            refine ⟨hxIcc, ?_⟩
            rintro (rfl | hxT | ⟨u, huB, rfl⟩)
            · exact h1 rfl
            · exact h2 hxT
            · exact h3 ⟨u, huB, rfl⟩
  have hd_1_T : Disjoint ({1} : Finset ℕ) T := Finset.disjoint_singleton_left.mpr fun h => by
    have := (dyadicL_even (hT h)).1; omega
  have hd_1_Bm1 : Disjoint ({1} : Finset ℕ) (B.image (· - 1)) :=
    Finset.disjoint_singleton_left.mpr fun h => by
      obtain ⟨u, huB, hu1⟩ := Finset.mem_image.mp h; have := hBge4 u huB; omega
  have hd_T_Bm1 : Disjoint T (B.image (· - 1)) := Finset.disjoint_left.mpr fun x hxT hxB => by
    obtain ⟨u, huB, rfl⟩ := Finset.mem_image.mp hxB
    obtain ⟨_, ⟨k1, hk1⟩, _⟩ := dyadicL_even (hT hxT)
    obtain ⟨h2, ⟨k2, hk2⟩, _⟩ := dyadicL_even (hT (hBT huB))
    omega
  have hd_iso1 : Disjoint ({1} : Finset ℕ) (isoSet n T B) :=
    Finset.disjoint_singleton_left.mpr fun h =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self 1 _)
  have hd_isoT : Disjoint T (isoSet n T B) := Finset.disjoint_left.mpr fun x hxT hxI =>
    (Finset.mem_sdiff.mp hxI).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ hxT))
  have hd_isoB : Disjoint (B.image (· - 1)) (isoSet n T B) :=
    Finset.disjoint_left.mpr fun x hxB hxI =>
      (Finset.mem_sdiff.mp hxI).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ hxB))
  exact (perm_partition_four hpart hd_1_T hd_1_Bm1 hd_iso1 hd_T_Bm1 hd_isoT hd_isoB).trans
    (perm_Icc_toList_range_map n)

lemma perm_sdiff_union {α : Type*} [DecidableEq α] {T B : Finset α} (hBT : B ⊆ T) :
    ((T \ B).toList ++ B.toList).Perm T.toList := by
  have hnd : ((T \ B).toList ++ B.toList).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun x hx y hy hxy => ?_⟩
    subst hxy; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2 (Finset.mem_toList.mp hy)
  rw [List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList T)]
  intro x; simp only [List.mem_append, Finset.mem_toList, Finset.mem_sdiff]
  constructor
  · rintro (⟨h1, _⟩ | h2); exact h1; exact hBT h2
  · intro hx; by_cases hB : x ∈ B; right; exact hB; left; exact ⟨hx, hB⟩

lemma perm_image_sub_one {B : Finset ℕ} {b : ℕ} (hBge4 : ∀ u ∈ B, 4 ≤ u)
    (eB : Fin b ≃ B) (τ : Perm (Fin b)) :
    (List.ofFn fun i : Fin b => (eB (τ i)).val - 1).Perm (B.image (· - 1)).toList := by
  have hnd : (List.ofFn fun i : Fin b => (eB (τ i)).val - 1).Nodup := by
    rw [List.nodup_ofFn]
    intro i j hij
    dsimp only at hij
    have hi := hBge4 _ (eB (τ i)).property
    have hj := hBge4 _ (eB (τ j)).property
    exact τ.injective (eB.injective (Subtype.ext (by omega)))
  rw [List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)]
  intro x; simp only [List.mem_ofFn, Finset.mem_toList, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨(eB (τ i)).val, (eB (τ i)).property, rfl⟩
  · rintro ⟨u, huB, rfl⟩; exact ⟨τ.symm (eB.symm ⟨u, huB⟩), by simp⟩

lemma pairwise_symm_of_ne {α : Type*} {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a)
    {l : List α} (hpw : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hne rfl).elim
    · exact hpw.1 b hb'
    · exact hsym _ _ (hpw.1 a ha')
    · exact ih hpw.2 ha' hb'

lemma validCanon_disjoint_uLabels {n : ℕ} {T : Finset ℕ} {ℬ : Finset Block}
    (hVC : ValidCanon n T ℬ) {b1 b2 : Block} (h1 : b1 ∈ ℬ) (h2 : b2 ∈ ℬ) (hne : b1 ≠ b2)
    (a : ℕ) (ha1 : a ∈ b1.uLabels) (ha2 : a ∈ b2.uLabels) : False := by
  have hndU : (ℬ.toList.flatMap Block.uLabels).Nodup :=
    hVC.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
  exact pairwise_symm_of_ne (fun _ _ h => h.symm) (List.nodup_flatMap.mp hndU).2
    (Finset.mem_toList.mpr h1) (Finset.mem_toList.mpr h2) hne ha1 ha2

lemma validCanon_disjoint_vLabels {n : ℕ} {T : Finset ℕ} {ℬ : Finset Block}
    (hVC : ValidCanon n T ℬ) {b1 b2 : Block} (h1 : b1 ∈ ℬ) (h2 : b2 ∈ ℬ) (hne : b1 ≠ b2)
    (a : ℕ) (ha1 : a ∈ b1.vLabels) (ha2 : a ∈ b2.vLabels) : False := by
  have hndV : (ℬ.toList.flatMap Block.vLabels).Nodup :=
    hVC.2.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
  exact pairwise_symm_of_ne (fun _ _ h => h.symm) (List.nodup_flatMap.mp hndV).2
    (Finset.mem_toList.mpr h1) (Finset.mem_toList.mpr h2) hne ha1 ha2

lemma act_sub_validCanon_intU_nodup {n : ℕ} {T : Finset ℕ} {ℬ : Finset Block} {M : List Block}
    (hVC : ValidCanon n T ℬ) (hsub : ∀ b ∈ M, b ∈ ℬ) (hnd : M.Nodup) :
    (M.flatMap Block.intU).Nodup := by
  have hndU : (ℬ.toList.flatMap Block.uLabels).Nodup :=
    hVC.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
  have hpr : (M ++ ℬ.toList.filter (fun blk => decide (blk ∉ M))).Perm ℬ.toList := by
    have hnd_both : (M ++ ℬ.toList.filter (fun blk => decide (blk ∉ M))).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd, (Finset.nodup_toList _).filter _, fun x hx y hy hxy => ?_⟩
      subst hxy; simp at hy; exact hy.2 hx
    rw [List.perm_ext_iff_of_nodup hnd_both (Finset.nodup_toList ℬ)]
    intro blk; simp only [List.mem_append, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
    exact ⟨fun h => h.elim (hsub blk) And.left,
      fun hb => if ha : blk ∈ M then Or.inl ha else Or.inr ⟨hb, ha⟩⟩
  have hndU_M : (M.flatMap Block.uLabels).Nodup := by
    have hnd_app : ((M ++ ℬ.toList.filter (fun blk => decide (blk ∉ M))).flatMap Block.uLabels).Nodup :=
      (hpr.flatMap fun x _ => List.Perm.refl x.uLabels).nodup_iff.mpr hndU
    rw [List.flatMap_append, List.nodup_append] at hnd_app
    exact hnd_app.1
  have hsublist : ∀ (L : List Block), (∀ b ∈ L, b.valid ∧ b.isUV = true) →
      List.Sublist (L.flatMap Block.intU) (L.flatMap Block.uLabels) := by
    intro L; induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hL
      have hx := hL x List.mem_cons_self
      have hsx : x.startU = true := ((Block.isUV_iff x).mp hx.2).1
      obtain ⟨_, hevx⟩ := Block.uLabels_length_of_isUV hx.2
      obtain ⟨v0, hv0⟩ := (Block.uLabels_eq_cons_intU_aux 0 x.vs x.edges hx.1 hevx).1 rfl
      have hsubx : List.Sublist x.intU x.uLabels := by
        unfold Block.uLabels Block.intU; simp only [hsx, ↓reduceIte, hv0]
        exact List.Sublist.cons v0 (List.Sublist.refl _)
      simp only [List.flatMap_cons]
      exact hsubx.append (ih fun y hy => hL y (List.mem_cons_of_mem x hy))
  exact hndU_M.sublist (hsublist M fun b hb => ⟨(hVC.1 b (hsub b hb)).1, (hVC.1 b (hsub b hb)).2.2⟩)

lemma filter_revSign_ofFn_length (k : ℕ) (f : Fin k → Block) (p : Fin k → Prop) [DecidablePred p]
    (hiff : ∀ i, revSign (f i) = -1 ↔ p i) :
    ((List.ofFn f).filter fun blk => decide (revSign blk = -1)).length =
      ∑ i : Fin k, if p i then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.sum_univ_succ]
    have h0 := hiff 0
    have htail := ih (f ∘ Fin.succ) (p ∘ Fin.succ) (fun j => hiff j.succ)
    simp only [Function.comp_def] at htail
    by_cases hp0 : p 0
    · simp only [hp0, ↓reduceIte, h0.mpr hp0, decide_true, List.length_cons, htail]; omega
    · simp only [hp0, ↓reduceIte, mt h0.mp hp0, decide_false, Bool.false_eq_true, htail, zero_add]

lemma active_block_hSum_revSign_of_odd_first {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t)
    {b : Block} (hval : b.valid) (hsp : b.splitOk T) (huv : b.isUV = true)
    (hfirst : ∀ v, b.vs.head? = some v → v % 2 = 1) (hint : ∀ x ∈ b.intU, x ∈ T)
    {L : ℕ} (hulen : b.uLabels.length = L + 1) :
    b.hSum % 2 = L % 2 ∧ (revSign b = -1 ↔ Odd L) := by
  have ha := active_block_hSum_and_revSign hTev hval hsp huv hfirst hint
  rw [hulen, Nat.add_sub_cancel] at ha
  exact ⟨ha.1, ha.2.2.trans ⟨fun ⟨k, hk⟩ => ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ => ⟨k + 1, by omega⟩⟩⟩

lemma blkU1_hSum_revSign {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t)
    {xs : List ℕ} (hxs : ∀ x ∈ xs, x ∈ T ∧ 2 ≤ x) :
    (blkU1 xs).hSum % 2 = xs.length % 2 ∧ (revSign (blkU1 xs) = -1 ↔ Odd xs.length) := by
  have hp := blkU1_props hxs
  exact active_block_hSum_revSign_of_odd_first hTev hp.1 hp.2.1 hp.2.2.1
    (fun v hv => by simp [blkU1] at hv; subst hv; rfl)
    (fun x hx => by rw [hp.2.2.2.2.2.1] at hx; exact (hxs x hx).1)
    (by rw [hp.2.2.2.1]; simp)

lemma blkB_hSum_revSign {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t)
    {u v : ℕ} {xs : List ℕ} (hu : u ∈ T ∧ 2 ≤ u) (hv : v ∈ T ∧ 2 ≤ v)
    (hxs : ∀ x ∈ xs, x ∈ T ∧ 2 ≤ x) :
    (blkB u xs v).hSum % 2 = (xs.length + 1) % 2 ∧
      (revSign (blkB u xs v) = -1 ↔ Odd (xs.length + 1)) := by
  have hp := blkB_props hu hv hxs
  exact active_block_hSum_revSign_of_odd_first hTev hp.1 hp.2.1 hp.2.2.1
    (fun w hw => by
      simp [blkB] at hw; subst hw
      obtain ⟨_, k, hk⟩ := hTev u hu.1; omega)
    (fun x hx => by
      rw [hp.2.2.2.2.2.1, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl; exact (hxs x hx).1; exact hv.1)
    (by rw [hp.2.2.2.1]; simp)

lemma perm_match_of_eq {n : ℕ} {b : Block} {us vs : List ℕ} {π : Perm (Fin n)}
    (hu : b.uLabels = us) (hv : b.vLabels = vs) (hlen : us.length = vs.length)
    (h : ∀ i (hi : i < us.length), ∃ hlt : us[i]'hi - 1 < n,
      (π ⟨us[i]'hi - 1, hlt⟩).val + 1 = vs[i]'(hlen ▸ hi)) :
    ∀ i (hi : i < b.uLabels.length),
      ∃ (hv' : i < b.vLabels.length) (hlt : b.uLabels[i]'hi - 1 < n),
        (π ⟨b.uLabels[i]'hi - 1, hlt⟩).val + 1 = b.vLabels[i]'hv' := by
  intro i hi
  have hi' : i < us.length := hu ▸ hi
  obtain ⟨hlt, heq⟩ := h i hi'
  have h1 : b.uLabels[i]'hi = us[i]'hi' := by simp [hu]
  have hv' : i < b.vLabels.length := by rw [hv, ← hlen]; exact hi'
  have h2 : b.vLabels[i]'hv' = vs[i]'(hlen ▸ hi') := by simp [hv]
  refine ⟨hv', by rw [h1]; exact hlt, ?_⟩
  rw [h2, ← heq]
  congr 2
  exact Fin.ext (by simp [h1])

lemma perm_match_blkIso {n x : ℕ} {π : Perm (Fin n)} (hx1 : 1 ≤ x) (hxn : x ≤ n)
    (hfix : π ⟨x - 1, by omega⟩ = ⟨x - 1, by omega⟩) :
    ∀ i (hi : i < (blkIso x).uLabels.length),
      ∃ (hv' : i < (blkIso x).vLabels.length) (hlt : (blkIso x).uLabels[i]'hi - 1 < n),
        (π ⟨(blkIso x).uLabels[i]'hi - 1, hlt⟩).val + 1 = (blkIso x).vLabels[i]'hv' := by
  have hp := blkIso_props (T := ∅) (by omega : 0 < x)
  apply perm_match_of_eq hp.2.2.2.1 hp.2.2.2.2.1 rfl
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  refine ⟨by simp; omega, ?_⟩
  simp [hfix]; omega

lemma perm_match_blkB {n u v : ℕ} {xs : List ℕ} {π : Perm (Fin n)}
    (hu : 2 ≤ u ∧ u ≤ n) (hv : 2 ≤ v ∧ v ≤ n) (hxs : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n)
    (hstart : π ⟨u - 2, by omega⟩ = ⟨u - 1, by omega⟩)
    (hend : π ⟨v - 1, by omega⟩ = ⟨v - 2, by omega⟩)
    (hmid : ∀ x (hx : x ∈ xs), π ⟨x - 1, by have := hxs x hx; omega⟩ = ⟨x - 1, by have := hxs x hx; omega⟩) :
    ∀ i (hi : i < (blkB u xs v).uLabels.length),
      ∃ (hv' : i < (blkB u xs v).vLabels.length) (hlt : (blkB u xs v).uLabels[i]'hi - 1 < n),
        (π ⟨(blkB u xs v).uLabels[i]'hi - 1, hlt⟩).val + 1 = (blkB u xs v).vLabels[i]'hv' := by
  have huB : (blkB u xs v).uLabels = (u - 1) :: xs ++ [v] := by
    simp [blkB, Block.uLabels, evenPos, evenPos_append, dupList_length, evenPos_dupList]
  have hvB : (blkB u xs v).vLabels = u :: xs ++ [v - 1] := by
    simp [blkB, Block.vLabels, oddPos, oddPos_append, dupList_length, oddPos_dupList]
  apply perm_match_of_eq huB hvB (by simp)
  intro i hi
  cases i with
  | zero =>
    refine ⟨by simp; omega, ?_⟩
    simp only [List.cons_append, List.getElem_cons_zero]
    have hfin : (⟨u - 1 - 1, by omega⟩ : Fin n) = ⟨u - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin, hstart]; dsimp; omega
  | succ k =>
    simp at hi
    by_cases hk : k < xs.length
    · have hxk := hxs _ (List.getElem_mem hk)
      refine ⟨by simp [List.getElem_append_left hk]; omega, ?_⟩
      simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append_left hk]
      rw [hmid _ (List.getElem_mem hk)]; dsimp; omega
    · have hkeq : k = xs.length := by omega
      subst hkeq
      refine ⟨by simp [List.getElem_append_right le_rfl]; omega, ?_⟩
      simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append_right le_rfl,
        Nat.sub_self, List.getElem_cons_zero]
      rw [hend]; dsimp; omega

lemma perm_match_cycle_list {n a : ℕ} {zs : List ℕ} {π : Perm (Fin n)}
    (ha : 1 ≤ a ∧ a ≤ n) (hzs : ∀ z ∈ zs, 1 ≤ z ∧ z ≤ n)
    (hnd : ((⟨a - 1, by omega⟩ : Fin n) :: listToFin zs hzs).Nodup)
    (hact : ∀ x (hx : x ∈ a :: zs),
      π ⟨x - 1, by rcases List.mem_cons.mp hx with rfl | h; omega; have := hzs x h; omega⟩ =
      cyclePerm ⟨a - 1, by omega⟩ (listToFin zs hzs)
        ⟨x - 1, by rcases List.mem_cons.mp hx with rfl | h; omega; have := hzs x h; omega⟩) :
    ∀ i (hi : i < (a :: zs).length),
      ∃ hlt : (a :: zs)[i]'hi - 1 < n,
        (π ⟨(a :: zs)[i]'hi - 1, hlt⟩).val + 1 = (zs ++ [a])[i]'(by simp at hi ⊢; omega) := by
  intro i hi
  have hmem : (a :: zs)[i]'hi ∈ a :: zs := List.getElem_mem hi
  have hxb : 1 ≤ (a :: zs)[i]'hi ∧ (a :: zs)[i]'hi ≤ n := by
    rcases List.mem_cons.mp hmem with h1 | h2
    · rw [h1]; exact ha
    · exact hzs _ h2
  refine ⟨by omega, ?_⟩
  rw [hact _ hmem]
  have hfin_eq : (⟨(a :: zs)[i]'hi - 1, by omega⟩ : Fin n) =
      (⟨a - 1, by omega⟩ :: listToFin zs hzs)[i]'(by simp [listToFin_length] at hi ⊢; exact hi) := by
    apply Fin.ext
    cases i with
    | zero => simp
    | succ k =>
      have hk : k < zs.length := by simp at hi; omega
      have h1 := listToFin_getElem zs hzs k hk
      simp only [List.getElem_cons_succ]; omega
  rw [hfin_eq, cyclePerm_apply_pairs _ _ hnd i (by simp [listToFin_length] at hi ⊢; exact hi)]
  by_cases hil : i < zs.length
  · rw [List.getElem_append_left (by rw [listToFin_length]; exact hil),
      List.getElem_append_left hil]
    exact listToFin_getElem zs hzs i hil
  · have hi_eq : i = zs.length := by simp at hi; omega
    subst hi_eq
    rw [List.getElem_append_right (by rw [listToFin_length]),
      List.getElem_append_right le_rfl]
    simp only [listToFin_length, Nat.sub_self, List.getElem_cons_zero]
    omega

/- Case B: T ⊆ dyadicL n, T ≠ ∅, 2 ∉ T -/
lemma my_sum_sigma {ι β : Type*} {α : ι → Type*} [AddCommMonoid β]
    (s : Finset ι) (t : ∀ i, Finset (α i)) (f : (Σ i, α i) → β) :
    ∑ p ∈ s.sigma t, f p = ∑ i ∈ s, ∑ a ∈ t i, f ⟨i, a⟩ :=
  Finset.sum_sigma s t f

lemma sum_sigma_prod3 {ι α₁ α₂ α₃ β : Type*} [AddCommMonoid β]
    (s : Finset ι) (t₁ : Finset α₁) (t₂ : Finset α₂) (t₃ : Finset α₃) (f : α₃ → β) :
    ∑ p ∈ s.sigma (fun _ => t₁ ×ˢ t₂ ×ˢ t₃), f p.2.2.2 =
      s.card • (t₁.card • (t₂.card • ∑ x ∈ t₃, f x)) := by
  rw [Finset.sum_sigma]; dsimp only; rw [Finset.sum_const]; congr 1
  rw [Finset.sum_product]; dsimp only; rw [Finset.sum_const]; congr 1
  rw [Finset.sum_product]; dsimp only; rw [Finset.sum_const]

lemma sum_sigma_prod4 {ι α₁ α₂ α₃ α₄ β : Type*} [AddCommMonoid β]
    (s : Finset ι) (t₁ : Finset α₁) (t₂ : Finset α₂) (t₃ : Finset α₃) (t₄ : Finset α₄) (f : α₄ → β) :
    ∑ p ∈ s.sigma (fun _ => t₁ ×ˢ t₂ ×ˢ t₃ ×ˢ t₄), f p.2.2.2.2 =
      s.card • (t₁.card • (t₂.card • (t₃.card • ∑ x ∈ t₄, f x))) := by
  rw [Finset.sum_sigma]; dsimp only; rw [Finset.sum_const]; congr 1
  rw [Finset.sum_product]; dsimp only; rw [Finset.sum_const]; congr 1
  rw [Finset.sum_product]; dsimp only; rw [Finset.sum_const]; congr 1
  rw [Finset.sum_product]; dsimp only; rw [Finset.sum_const]

lemma polyQ_caseB {n : ℕ} {T : Finset ℕ} (hT : T ⊆ dyadicL n)
    (hTne : T.Nonempty) (h2not : 2 ∉ T) :
    polyQ n T = Polynomial.C (2 * (T.card.factorial : ℤ)) * Polynomial.X ^ (n / 2) := by
  let m := T.card
  have hm_pos : 1 ≤ m := Finset.Nonempty.card_pos hTne
  have hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t := fun t ht =>
    ⟨(dyadicL_even (hT ht)).1, (dyadicL_even (hT ht)).2.1⟩
  have hTge4 : ∀ t ∈ T, 4 ≤ t ∧ Even t ∧ t ≤ n := fun t ht => by
    obtain ⟨h2, ⟨k, hk⟩, hle⟩ := dyadicL_even (hT ht)
    have hne2 : t ≠ 2 := fun h => h2not (h ▸ ht)
    exact ⟨by omega, ⟨k, hk⟩, hle⟩
  have hn_ge4 : 4 ≤ n := by obtain ⟨t, ht⟩ := hTne; have := hTge4 t ht; omega
  have hT_le_half : m ≤ n / 2 := (isoSet_even_card hT (Finset.empty_subset T)).2
  let eB_fn : ∀ (b : ℕ) (B : Finset ℕ) (_ : B.card = b), Fin b ≃ B :=
    fun _ B hB => (B.equivFin.trans (finCongr hB)).symm
  let eR_fn : ∀ (b : ℕ) (B : Finset ℕ) (_ : B ⊆ T) (_ : B.card = b), Fin (m - b) ≃ (T \ B : Finset ℕ) :=
    fun _ B hBT hB =>
      ((T \ B).equivFin.trans (finCongr (by rw [Finset.card_sdiff_of_subset hBT, hB]))).symm
  let buildL : ∀ (b : ℕ) (B : Finset ℕ) (hBT : B ⊆ T) (hB : B.card = b)
      (σ : Perm (Fin b)) (πR : Perm (Fin (m - b))) (rs : Fin (1 + b) → ℕ), List Block :=
    fun b B hBT hB σ πR rs =>
      let eB := eB_fn b B hB
      let eR := eR_fn b B hBT hB
      let L_rest := List.ofFn fun j : Fin (m - b) => (eR (πR j)).val
      let xs0 := sliceFin rs L_rest (Fin.castAdd b 0)
      let xsB : Fin b → List ℕ := fun i => sliceFin rs L_rest (Fin.natAdd 1 i)
      blkU1 xs0 ::
        (List.ofFn fun i : Fin b => blkB (eB i).val (xsB i) (eB (σ i)).val) ++
        (isoSet n T B).toList.map blkIso
  have hbuild_props : ∀ (b : ℕ) (B : Finset ℕ) (hBT : B ⊆ T) (hB : B.card = b)
      (σ : Perm (Fin b)) (πR : Perm (Fin (m - b))) (rs : Fin (1 + b) → ℕ)
      (hrs : rs ∈ weakComp (1 + b) (m - b)),
      let L := buildL b B hBT hB σ πR rs
      L.toFinset ∈ validCanonFinset n T ∧
      Polynomial.C (canonSign L.toFinset) * Polynomial.X ^ canonJ L.toFinset =
        Polynomial.X ^ (n / 2 - m) * wf (rs (Fin.castAdd b 0)) *
          ∏ i : Fin b, wg (rs (Fin.natAdd 1 i) + 1) := by
    intro b B hBT hB σ πR rs hrs L
    let eB := eB_fn b B hB
    let eR := eR_fn b B hBT hB
    let L_rest := List.ofFn fun j : Fin (m - b) => (eR (πR j)).val
    let xs0 := sliceFin rs L_rest (Fin.castAdd b 0)
    let xsB : Fin b → List ℕ := fun i => sliceFin rs L_rest (Fin.natAdd 1 i)
    have hLrest_len : L_rest.length = m - b := by simp [L_rest]
    have hrs_sum : (∑ i, rs i) = L_rest.length := by rw [hLrest_len]; exact mem_weakComp.mp hrs
    have hflat_rest : xs0 ++ (List.ofFn xsB).flatten = L_rest := by
      have h1 := sliceFin_flatten rs L_rest hrs_sum
      rw [list_ofFn_add, List.flatten_append] at h1
      simpa [xs0, xsB, List.ofFn_succ] using h1
    have hlen_xs0 : xs0.length = rs (Fin.castAdd b 0) := sliceFin_length rs L_rest hrs_sum _
    have hlen_xsB : ∀ i : Fin b, (xsB i).length = rs (Fin.natAdd 1 i) :=
      fun i => sliceFin_length rs L_rest hrs_sum _
    have hLrest_perm : L_rest.Perm (T \ B).toList := list_ofFn_perm_finset_toList eR πR
    have hLrest_nd : L_rest.Nodup := hLrest_perm.nodup_iff.mpr (Finset.nodup_toList _)
    have hxs0_sub : ∀ x ∈ xs0, x ∈ T \ B := fun x hx =>
      Finset.mem_toList.mp (hLrest_perm.subset (hflat_rest ▸ List.mem_append_left _ hx))
    have hxsB_sub : ∀ i : Fin b, ∀ x ∈ xsB i, x ∈ T \ B := fun i x hx =>
      Finset.mem_toList.mp (hLrest_perm.subset (hflat_rest ▸ List.mem_append_right _
        (List.mem_flatten.mpr ⟨xsB i, List.mem_ofFn.mpr ⟨i, rfl⟩, hx⟩)))
    have hxs0_T : ∀ x ∈ xs0, x ∈ T ∧ 2 ≤ x := fun x hx =>
      ⟨(Finset.mem_sdiff.mp (hxs0_sub x hx)).1, (hTev _ (Finset.mem_sdiff.mp (hxs0_sub x hx)).1).1⟩
    have hxsB_T : ∀ i : Fin b, ∀ x ∈ xsB i, x ∈ T ∧ 2 ≤ x := fun i x hx =>
      ⟨(Finset.mem_sdiff.mp (hxsB_sub i x hx)).1, (hTev _ (Finset.mem_sdiff.mp (hxsB_sub i x hx)).1).1⟩
    have heB_T : ∀ i : Fin b, (eB i).val ∈ T ∧ 2 ≤ (eB i).val := fun i =>
      ⟨hBT (eB i).property, (hTev _ (hBT (eB i).property)).1⟩
    have hL_eq_parts : L = blkU1 xs0 ::
        (List.ofFn fun i : Fin b => blkB (eB i).val (xsB i) (eB (σ i)).val) ++
        (isoSet n T B).toList.map blkIso := rfl
    have hL_nd : L.Nodup := by
      apply nodup_of_head_inj
      have hmap : L.map (fun blk => blk.vs.head?) =
          some 1 :: ((List.ofFn fun i : Fin b => some ((eB i).val - 1)) ++
            (isoSet n T B).toList.map some) := by
        rw [hL_eq_parts]
        simp [blkU1, blkB, blkIso, Function.comp_def, List.cons_append]
      rw [hmap, List.nodup_cons, List.nodup_append]
      refine ⟨?_, ?_, (Finset.nodup_toList _).map (fun _ _ h => Option.some.inj h), ?_⟩
      · intro hm; rw [List.mem_append, List.mem_ofFn, List.mem_map] at hm
        rcases hm with ⟨i, hi⟩ | ⟨x, hx, hxe⟩
        · simp only [Option.some.injEq] at hi; have := (hTge4 _ (hBT (eB i).property)).1; omega
        · simp only [Option.some.injEq] at hxe; subst hxe
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2 (Finset.mem_insert_self 1 _)
      · rw [List.nodup_ofFn]; intro i j hij; simp only [Option.some.injEq] at hij
        have hi := (hTge4 _ (hBT (eB i).property)).1; have hj := (hTge4 _ (hBT (eB j).property)).1
        exact eB.injective (Subtype.ext (by omega))
      · intro a ha c hc hac; subst hac
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hc
        simp only [Option.some.injEq] at hxe
        exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2
          (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(eB i).val, (eB i).property, hxe.symm⟩)))
    have hL_blk : ∀ blk ∈ L, blk.valid ∧ blk.splitOk T ∧ blk.isUV = true := by
      intro blk hblk
      simp only [L, buildL, List.cons_append, List.mem_cons, List.mem_append, List.mem_ofFn,
        List.mem_map] at hblk
      rcases hblk with rfl | ⟨i, rfl⟩ | ⟨x, hx, rfl⟩
      · have hp := blkU1_props hxs0_T; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      · have hp := blkB_props (heB_T i) (heB_T (σ i)) (hxsB_T i); exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      · have hx1 : 0 < x := by
          have := (mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1).1; omega
        have hp := blkIso_props (T := T) hx1; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have hBge4 : ∀ u ∈ B, 4 ≤ u := fun u hu => (hTge4 u (hBT hu)).1
    have hperm_Icc := isoSet_partition_perm hT hBT hBge4 (by omega)
    have hperm_TB : (L_rest ++ (List.ofFn fun i : Fin b => (eB (σ i)).val)).Perm T.toList :=
      (hLrest_perm.append (list_ofFn_perm_finset_toList eB σ)).trans (perm_sdiff_union hBT)
    have hperm_TB_id : (L_rest ++ (List.ofFn fun i : Fin b => (eB i).val)).Perm T.toList :=
      by simpa using (hLrest_perm.append (list_ofFn_perm_finset_toList eB 1)).trans (perm_sdiff_union hBT)
    have hflat_B_u := blkB_list_uLabels_perm b (fun i => (eB i).val) (fun i => (eB (σ i)).val) xsB
    have hflat_B_v := blkB_list_vLabels_perm b (fun i => (eB i).val) (fun i => (eB (σ i)).val) xsB
    have hL_uP : (L.flatMap Block.uLabels).Perm ((List.range n).map (· + 1)) := by
      have hflat : L.flatMap Block.uLabels =
          (1 :: xs0) ++ ((List.ofFn fun i : Fin b => blkB (eB i).val (xsB i) (eB (σ i)).val).flatMap Block.uLabels) ++
          (isoSet n T B).toList := by
        rw [hL_eq_parts]
        simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
          (blkU1_props hxs0_T).2.2.2.1, isoList_uLabels, List.append_assoc]
      rw [hflat]
      have p1 : ((1 :: xs0) ++ ((List.ofFn fun i : Fin b => blkB (eB i).val (xsB i) (eB (σ i)).val).flatMap Block.uLabels) ++
          (isoSet n T B).toList).Perm
          (([1] ++ (L_rest ++ List.ofFn fun i : Fin b => (eB (σ i)).val) ++
            (List.ofFn fun i : Fin b => (eB i).val - 1)) ++ (isoSet n T B).toList) := by
        apply List.Perm.append_right
        refine ((List.Perm.refl _).append hflat_B_u).trans ?_
        rw [← hflat_rest]; simp only [List.cons_append]; apply List.Perm.cons
        have q1 : ((List.ofFn fun i : Fin b => (eB i).val - 1) ++ ((List.ofFn xsB).flatten ++
            List.ofFn fun i : Fin b => (eB (σ i)).val)).Perm
            (((List.ofFn xsB).flatten ++ List.ofFn fun i : Fin b => (eB (σ i)).val) ++
              (List.ofFn fun i : Fin b => (eB i).val - 1)) := List.perm_append_comm
        simpa [List.append_assoc] using q1.append_left xs0
      have p2 : (([1] ++ (L_rest ++ List.ofFn fun i : Fin b => (eB (σ i)).val) ++
            (List.ofFn fun i : Fin b => (eB i).val - 1)) ++ (isoSet n T B).toList).Perm
          (({1} : Finset ℕ).toList ++ T.toList ++ (B.image (· - 1)).toList ++ (isoSet n T B).toList) := by
        rw [show ([1] : List ℕ) = ({1} : Finset ℕ).toList by simp]
        exact (((List.Perm.refl _).append hperm_TB).append
          (by simpa using perm_image_sub_one hBge4 eB 1)).append (List.Perm.refl _)
      exact (p1.trans p2).trans hperm_Icc
    have hL_vP : (L.flatMap Block.vLabels).Perm ((List.range n).map (· + 1)) := by
      have hflat : L.flatMap Block.vLabels =
          (xs0 ++ [1]) ++ ((List.ofFn fun i : Fin b => blkB (eB i).val (xsB i) (eB (σ i)).val).flatMap Block.vLabels) ++
          (isoSet n T B).toList := by
        rw [hL_eq_parts]
        simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
          (blkU1_props hxs0_T).2.2.2.2.1, isoList_vLabels, List.append_assoc]
      rw [hflat]
      have p1 : ((xs0 ++ [1]) ++ ((List.ofFn fun i : Fin b => blkB (eB i).val (xsB i) (eB (σ i)).val).flatMap Block.vLabels) ++
          (isoSet n T B).toList).Perm
          (([1] ++ (L_rest ++ List.ofFn fun i : Fin b => (eB i).val) ++
            (List.ofFn fun i : Fin b => (eB (σ i)).val - 1)) ++ (isoSet n T B).toList) := by
        apply List.Perm.append_right
        refine ((List.perm_append_comm (l₁ := xs0) (l₂ := [1])).append hflat_B_v).trans ?_
        rw [← hflat_rest]; simp only [List.cons_append]; apply List.Perm.cons
        have q1 : ((List.ofFn fun i : Fin b => (eB i).val) ++ (List.ofFn xsB).flatten).Perm
            ((List.ofFn xsB).flatten ++ (List.ofFn fun i : Fin b => (eB i).val)) := List.perm_append_comm
        simpa [List.append_assoc] using (q1.append_right _).append_left xs0
      have p2 : (([1] ++ (L_rest ++ List.ofFn fun i : Fin b => (eB i).val) ++
            (List.ofFn fun i : Fin b => (eB (σ i)).val - 1)) ++ (isoSet n T B).toList).Perm
          (({1} : Finset ℕ).toList ++ T.toList ++ (B.image (· - 1)).toList ++ (isoSet n T B).toList) := by
        rw [show ([1] : List ℕ) = ({1} : Finset ℕ).toList by simp]
        exact (((List.Perm.refl _).append hperm_TB_id).append
          (perm_image_sub_one hBge4 eB σ)).append (List.Perm.refl _)
      exact (p1.trans p2).trans hperm_Icc
    have hL_iU : (L.flatMap Block.intU).toFinset = T := by
      have hp : (L.flatMap Block.intU).Perm T.toList := by
        rw [hL_eq_parts]
        simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
          (blkU1_props hxs0_T).2.2.2.2.2.1, isoList_intU, List.append_nil]
        refine ((List.Perm.refl xs0).append
          (blkB_list_intU_perm b _ _ xsB heB_T (fun i => heB_T (σ i)) hxsB_T)).trans ?_
        rw [← List.append_assoc, hflat_rest]; exact hperm_TB
      ext x; simp only [List.mem_toFinset, hp.mem_iff, Finset.mem_toList]
    have hL_iV : (L.flatMap Block.intV).toFinset = T := by
      have hp : (L.flatMap Block.intV).Perm T.toList := by
        rw [hL_eq_parts]
        simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
          (blkU1_props hxs0_T).2.2.2.2.2.2, isoList_intV, List.append_nil]
        refine ((List.Perm.refl xs0).append
          (blkB_list_intV_perm b _ _ xsB heB_T (fun i => heB_T (σ i)) hxsB_T)).trans ?_
        have q1 : (xs0 ++ ((List.ofFn fun i : Fin b => (eB i).val) ++ (List.ofFn xsB).flatten)).Perm
            ((xs0 ++ (List.ofFn xsB).flatten) ++ List.ofFn fun i : Fin b => (eB i).val) := by
          simpa [List.append_assoc] using (List.perm_append_comm
            (l₁ := List.ofFn fun i : Fin b => (eB i).val) (l₂ := (List.ofFn xsB).flatten)).append_left xs0
        exact q1.trans (hflat_rest ▸ hperm_TB_id)
      ext x; simp only [List.mem_toFinset, hp.mem_iff, Finset.mem_toList]
    have hvc := validCanon_of_list hL_nd hL_blk hL_uP hL_vP hL_iU hL_iV
    refine ⟨(mem_validCanonFinset_iff hT).mpr hvc.1, ?_⟩
    rw [hvc.2.1, hvc.2.2]
    have hxs0_bnd : ∀ x ∈ xs0, 1 ≤ x ∧ x ≤ n := fun x hx => by have := hTge4 x (hxs0_T x hx).1; omega
    have hB_bnd : ∀ u ∈ B.toList, 2 ≤ u ∧ u ≤ n := fun u hu => by
      have := hTge4 u (hBT (Finset.mem_toList.mp hu)); omega
    have hB_ev : ∀ u ∈ B.toList, Even u := fun u hu => (hTge4 u (hBT (Finset.mem_toList.mp hu))).2.1
    let π : Perm (Fin n) := cyclePerm ⟨0, by omega⟩ (listToFin xs0 hxs0_bnd) * swapList B.toList hB_bnd
    have hxs0_nd : xs0.Nodup := (List.nodup_append.mp (hflat_rest ▸ hLrest_nd)).1
    have hcyc_nd : ((⟨0, by omega⟩ : Fin n) :: listToFin xs0 hxs0_bnd).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, listToFin_nodup xs0 hxs0_bnd hxs0_nd⟩
      rw [mem_listToFin_iff]; intro h1; have := (hTge4 1 (hxs0_T 1 h1).1).1; omega
    have hπ_sign : (π.sign : ℤ) = (-1 : ℤ) ^ (rs (Fin.castAdd b 0) + b) := by
      simp only [π, map_mul, Units.val_mul, cyclePerm_sign _ _ hcyc_nd, listToFin_length, hlen_xs0,
        swapList_sign, Finset.length_toList, hB, pow_add]
    have hsw_fix_out : ∀ x (hx : 1 ≤ x ∧ x ≤ n), x ∉ B → x + 1 ∉ B →
        swapList B.toList hB_bnd ⟨x - 1, by omega⟩ = ⟨x - 1, by omega⟩ := fun x hx h1 h2 =>
      swapList_apply_outside B.toList hB_bnd
        (by simpa [show x - 1 + 1 = x by omega] using h1)
        (by simpa [show x - 1 + 2 = x + 1 by omega] using h2)
    have hcyc_fix_out : ∀ y : Fin n, y.val ≠ 0 → y.val + 1 ∉ xs0 →
        cyclePerm ⟨0, by omega⟩ (listToFin xs0 hxs0_bnd) y = y := fun y h0 hxs =>
      cyclePerm_apply_outside _ _ (fun h => h0 (congrArg Fin.val h)) (by rwa [mem_listToFin_iff])
    have hπ_match : ∀ blk ∈ L, ∀ i (hi : i < blk.uLabels.length),
        ∃ (hv : i < blk.vLabels.length) (hlt : blk.uLabels[i]'hi - 1 < n),
          (π ⟨blk.uLabels[i]'hi - 1, hlt⟩).val + 1 = blk.vLabels[i]'hv := by
      intro blk hblk
      simp only [L, buildL, List.cons_append, List.mem_cons, List.mem_append, List.mem_ofFn,
        List.mem_map] at hblk
      rcases hblk with rfl | ⟨j, rfl⟩ | ⟨x, hx, rfl⟩
      · have hp := blkU1_props hxs0_T
        apply perm_match_of_eq hp.2.2.2.1 hp.2.2.2.2.1 (by simp)
        apply perm_match_cycle_list (a := 1) (by omega) hxs0_bnd hcyc_nd
        intro x hx
        have hxb : 1 ≤ x ∧ x ≤ n := by
          rcases List.mem_cons.mp hx with rfl | hm; omega; exact hxs0_bnd x hm
        have hnotB : x ∉ B := by
          rcases List.mem_cons.mp hx with rfl | hm
          · intro h; have := (hTge4 1 (hBT h)).1; omega
          · exact (Finset.mem_sdiff.mp (hxs0_sub x hm)).2
        have hnotBp : x + 1 ∉ B := by
          intro h; obtain ⟨_, ⟨k1, _⟩, _⟩ := hTge4 _ (hBT h)
          rcases List.mem_cons.mp hx with rfl | hm
          · have := (hTge4 2 (hBT h)).1; omega
          · obtain ⟨_, ⟨k2, _⟩, _⟩ := hTge4 x (hxs0_T x hm).1; omega
        simp only [π, Perm.mul_apply, hsw_fix_out x hxb hnotB hnotBp]
      · have hj1 := hTge4 _ (hBT (eB j).property)
        have hj2 := hTge4 _ (hBT (eB (σ j)).property)
        apply perm_match_blkB (u := (eB j).val) (v := (eB (σ j)).val) (xs := xsB j)
          ⟨by omega, hj1.2.2⟩ ⟨by omega, hj2.2.2⟩
          (fun x hx => by obtain ⟨h1, _, h2⟩ := hTge4 x (hxsB_T j x hx).1; exact ⟨by omega, h2⟩)
        · have hsw := (swapList_apply_mem B.toList hB_bnd (Finset.nodup_toList B) hB_ev
            (Finset.mem_toList.mpr (eB j).property)).1
          simp only [π, Perm.mul_apply]; rw [hsw]
          exact hcyc_fix_out _ (by have := (hTge4 _ (hBT (eB j).property)).1; dsimp; omega)
            (fun hm => (Finset.mem_sdiff.mp (hxs0_sub _ hm)).2
              (by simp [show (eB j).val - 1 + 1 = (eB j).val by have := (hTge4 _ (hBT (eB j).property)).1; omega]))
        · have hsw := (swapList_apply_mem B.toList hB_bnd (Finset.nodup_toList B) hB_ev
            (Finset.mem_toList.mpr (eB (σ j)).property)).2
          simp only [π, Perm.mul_apply]; rw [hsw]
          exact hcyc_fix_out _ (by have := (hTge4 _ (hBT (eB (σ j)).property)).1; dsimp; omega)
            (fun hm => by
              obtain ⟨_, ⟨k1, _⟩, _⟩ := hTge4 _ (hxs0_T _ hm).1
              obtain ⟨h4, ⟨k2, _⟩, _⟩ := hTge4 _ (hBT (eB (σ j)).property); dsimp at *; omega)
        · intro x hx
          have hxb : 1 ≤ x ∧ x ≤ n := by obtain ⟨h1, _, h2⟩ := hTge4 x (hxsB_T j x hx).1; omega
          have hnotB : x ∉ B := (Finset.mem_sdiff.mp (hxsB_sub j x hx)).2
          have hnotBp : x + 1 ∉ B := fun hm => by
            obtain ⟨_, ⟨k1, _⟩, _⟩ := hTge4 _ (hBT hm); obtain ⟨_, ⟨k2, _⟩, _⟩ := hTge4 x (hxsB_T j x hx).1; omega
          have hnot0 : x ∉ xs0 := fun hm0 =>
            (List.nodup_append.mp (hflat_rest ▸ hLrest_nd)).2.2 x hm0 x
              (List.mem_flatten.mpr ⟨xsB j, List.mem_ofFn.mpr ⟨j, rfl⟩, hx⟩) rfl
          simp only [π, Perm.mul_apply, hsw_fix_out x hxb hnotB hnotBp]
          exact hcyc_fix_out _ (by have := (hTge4 x (hxsB_T j x hx).1).1; dsimp; omega)
            (by simpa [show x - 1 + 1 = x by omega] using hnot0)
      · have hxiso := Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)
        have hxIcc := mem_Icc.mp hxiso.1
        apply perm_match_blkIso hxIcc.1 hxIcc.2
        have hnotB : x ∉ B := fun hm => hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hBT hm)))
        have hnotBp : x + 1 ∉ B := fun hm => hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x + 1, hm, by omega⟩)))
        simp only [π, Perm.mul_apply, hsw_fix_out x hxIcc hnotB hnotBp]
        exact hcyc_fix_out _
          (fun h0 => hxiso.2 (by dsimp at h0; rw [show x = 1 by omega]; exact Finset.mem_insert_self 1 _))
          (fun hm => hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (hxs0_T _ (by simpa [show x - 1 + 1 = x by omega] using hm)).1)))
    have hsign_uv : listSign (L.flatMap Block.uLabels) * listSign (L.flatMap Block.vLabels) =
        (-1 : ℤ) ^ (rs (Fin.castAdd b 0) + b) := by
      rw [← hπ_sign]
      apply listSign_mul_eq_perm_sign hL_uP hL_vP π
      intro i hi
      have hlen_u : (L.flatMap Block.uLabels).length = n := by simpa using hL_uP.length_eq
      obtain ⟨hv, hlt, heq⟩ := perm_matches_flatMap
        (fun blk hblk => (Block.uLabels_length_of_isUV (hL_blk blk hblk).2.2).1)
        hπ_match i (by omega)
      exact ⟨by omega, hv, hlt, heq⟩
    have hU1_act := hlen_xs0 ▸ blkU1_hSum_revSign hTev hxs0_T
    have hB_act : ∀ i : Fin b,
        (blkB (eB i).val (xsB i) (eB (σ i)).val).hSum % 2 = (rs (Fin.natAdd 1 i) + 1) % 2 ∧
        (revSign (blkB (eB i).val (xsB i) (eB (σ i)).val) = -1 ↔ Odd (rs (Fin.natAdd 1 i) + 1)) :=
      fun i => hlen_xsB i ▸ blkB_hSum_revSign hTev (heB_T i) (heB_T (σ i)) (hxsB_T i)
    have hpow_hSum : (-1 : ℤ) ^ (L.map Block.hSum).sum =
        (-1 : ℤ) ^ (rs (Fin.castAdd b 0)) * ∏ i : Fin b, (-1 : ℤ) ^ (rs (Fin.natAdd 1 i) + 1) := by
      rw [hL_eq_parts]
      simp only [List.cons_append, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, isoList_hSum, add_zero, List.map_ofFn, Function.comp_def, List.sum_ofFn]
      rw [pow_add, neg_one_pow_add_mod _ _ hU1_act.1, ← Finset.prod_pow_eq_pow_sum]
      congr 1
      refine Finset.prod_congr rfl fun i _ => neg_one_pow_add_mod _ _ (hB_act i).1
    have hevenSign_eq : evenSign L = ∏ i : Fin b, (-1 : ℤ) ^ (rs (Fin.natAdd 1 i)) := by
      unfold evenSign
      rw [hsign_uv, hpow_hSum, pow_add]
      have hsq : (-1 : ℤ) ^ (rs (Fin.castAdd b 0)) * (-1 : ℤ) ^ (rs (Fin.castAdd b 0)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hpb : (-1 : ℤ) ^ b * ∏ i : Fin b, (-1 : ℤ) ^ (rs (Fin.natAdd 1 i) + 1) =
          ∏ i : Fin b, (-1 : ℤ) ^ (rs (Fin.natAdd 1 i)) := by
        rw [show (-1 : ℤ) ^ b = ∏ _i : Fin b, (-1 : ℤ) by simp, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [pow_succ]; ring
      calc (-1 : ℤ) ^ rs (Fin.castAdd b 0) * (-1 : ℤ) ^ b *
            ((-1 : ℤ) ^ rs (Fin.castAdd b 0) * ∏ i : Fin b, (-1 : ℤ) ^ (rs (Fin.natAdd 1 i) + 1))
          = ((-1 : ℤ) ^ rs (Fin.castAdd b 0) * (-1 : ℤ) ^ rs (Fin.castAdd b 0)) *
            ((-1 : ℤ) ^ b * ∏ i : Fin b, (-1 : ℤ) ^ (rs (Fin.natAdd 1 i) + 1)) := by ring
        _ = _ := by rw [hsq, one_mul, hpb]
    have hJ_eq : (L.filter fun blk => decide (revSign blk = -1)).length =
        (n / 2 - m) + (if Odd (rs (Fin.castAdd b 0)) then 1 else 0) +
          ∑ i : Fin b, (if Odd (rs (Fin.natAdd 1 i) + 1) then 1 else 0) := by
      have hB_filt := filter_revSign_ofFn_length b
        (fun i => blkB (eB i).val (xsB i) (eB (σ i)).val)
        (fun i => Odd (rs (Fin.natAdd 1 i) + 1)) (fun i => (hB_act i).2)
      rw [hL_eq_parts, List.cons_append, List.filter_cons]
      by_cases h0 : Odd (rs (Fin.castAdd b 0))
      · simp only [h0, hU1_act.2.mpr h0, decide_true, ↓reduceIte, List.length_cons,
          List.filter_append, List.length_append, isoList_revSign_card hT hBT, hB_filt]; omega
      · simp only [h0, mt hU1_act.2.mp h0, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_append, List.length_append, isoList_revSign_card hT hBT, hB_filt]; omega
    rw [hevenSign_eq, hJ_eq, pow_add, pow_add, ← Finset.prod_pow_eq_pow_sum, map_prod,
      wf_eq_X_pow, ← Finset.prod_congr rfl fun i _ => wg_succ_eq_C_mul_X_pow (rs (Fin.natAdd 1 i)),
      Finset.prod_mul_distrib]
    ring
  -- Bijection onto validCanonFinset n T
  let fiberB (b : ℕ) : Finset (Σ B : Finset ℕ, Perm (Fin b) × Perm (Fin (m - b)) × (Fin (1 + b) → ℕ)) :=
    (T.powersetCard b).sigma fun _ =>
      (univ : Finset (Perm (Fin b))) ×ˢ (univ : Finset (Perm (Fin (m - b)))) ×ˢ weakComp (1 + b) (m - b)
  let paramB := (range (m + 1)).sigma fiberB
  let toCanon : (p : Σ b : ℕ, Σ B : Finset ℕ, Perm (Fin b) × Perm (Fin (m - b)) × (Fin (1 + b) → ℕ)) →
      Finset Block := fun p =>
    if h : p.2.1 ⊆ T ∧ p.2.1.card = p.1 then
      (buildL p.1 p.2.1 h.1 h.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2).toFinset
    else ∅
  have hsum_bij : polyQ n T =
      ∑ p ∈ paramB,
        Polynomial.X ^ (n / 2 - m) * wf (p.2.2.2.2 (Fin.castAdd p.1 0)) *
          ∏ i : Fin p.1, wg (p.2.2.2.2 (Fin.natAdd 1 i) + 1) := by
    unfold polyQ; symm
    refine Finset.sum_bij (fun p _ => toCanon p) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hfib⟩ := mem_sigma.mp hp; obtain ⟨hBpc, hrest⟩ := mem_sigma.mp hfib
      obtain ⟨hBT, hBcard⟩ := mem_powersetCard.mp hBpc
      have hrs := (mem_product.mp (mem_product.mp hrest).2).2
      simp only [toCanon, dif_pos (And.intro hBT hBcard)]
      exact (hbuild_props p.1 p.2.1 hBT hBcard p.2.2.1 p.2.2.2.1 p.2.2.2.2 hrs).1
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨_, hfib1⟩ := mem_sigma.mp hp1; obtain ⟨hBpc1, hrest1⟩ := mem_sigma.mp hfib1
      obtain ⟨hBT1, hBcard1⟩ := mem_powersetCard.mp hBpc1
      have hrs1 := (mem_product.mp (mem_product.mp hrest1).2).2
      obtain ⟨_, hfib2⟩ := mem_sigma.mp hp2; obtain ⟨hBpc2, hrest2⟩ := mem_sigma.mp hfib2
      obtain ⟨hBT2, hBcard2⟩ := mem_powersetCard.mp hBpc2
      have hrs2 := (mem_product.mp (mem_product.mp hrest2).2).2
      simp only [toCanon, dif_pos (And.intro hBT1 hBcard1), dif_pos (And.intro hBT2 hBcard2)] at heq
      have hB_char : ∀ (b : ℕ) (B : Finset ℕ) (hBT : B ⊆ T) (hB : B.card = b)
          (σ : Perm (Fin b)) (πR : Perm (Fin (m - b))) (rs : Fin (1 + b) → ℕ)
          (u : ℕ), u ∈ T →
          (u ∈ B ↔ blkIso (u - 1) ∉ (buildL b B hBT hB σ πR rs).toFinset) := by
        intro b B hBT hB σ πR rs u huT
        have hu4 := hTge4 u huT
        simp only [buildL, List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append,
          List.mem_ofFn, List.mem_map, Finset.mem_toList]
        constructor
        · intro huB hmem
          rcases hmem with h1 | ⟨i, hi⟩ | ⟨x, hx, hxe⟩
          · have := congrArg (fun k => k.vs.head?) h1; simp [blkIso, blkU1, List.cons_append] at this; omega
          · have := congrArg (fun k => k.vs.length) hi; simp [blkIso, blkB, dupList_length] at this
          · have := congrArg (fun k => k.vs.head?) hxe; simp [blkIso] at this; subst this
            exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨u, huB, rfl⟩)))
        · intro hnot; by_contra hu_notB; apply hnot; right; right
          refine ⟨u - 1, Finset.mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
          rintro (h1 | hT' | ⟨v, hvB, hv_eq⟩)
          · omega
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hTge4 (u - 1) hT'; obtain ⟨_, ⟨k2, _⟩, _⟩ := hu4; omega
          · have := (hTge4 v (hBT hvB)).1; exact hu_notB ((show u = v by omega) ▸ hvB)
      have hBeq : p1.2.1 = p2.2.1 := by
        ext u; by_cases huT : u ∈ T
        · rw [hB_char _ _ hBT1 hBcard1 _ _ _ u huT, hB_char _ _ hBT2 hBcard2 _ _ _ u huT, heq]
        · exact ⟨fun h => (huT (hBT1 h)).elim, fun h => (huT (hBT2 h)).elim⟩
      have hbeq : p1.1 = p2.1 := by rw [← hBcard1, ← hBcard2, hBeq]
      rcases p1 with ⟨b1, B1, σ1, πR1, rs1⟩; rcases p2 with ⟨b2, B2, σ2, πR2, rs2⟩
      dsimp only at hbeq hBeq hBT1 hBcard1 hBT2 hBcard2 hrs1 hrs2 heq
      subst hbeq; subst hBeq
      let eB := eB_fn b1 B1 hBcard1; let eR := eR_fn b1 B1 hBT1 hBcard1
      let L_rest1 := List.ofFn fun j : Fin (m - b1) => (eR (πR1 j)).val
      let L_rest2 := List.ofFn fun j : Fin (m - b1) => (eR (πR2 j)).val
      have hxs0_eq : sliceFin rs1 L_rest1 (Fin.castAdd b1 0) = sliceFin rs2 L_rest2 (Fin.castAdd b1 0) := by
        have hmem : blkU1 (sliceFin rs1 L_rest1 (Fin.castAdd b1 0)) ∈
            (buildL b1 B1 hBT1 hBcard1 σ2 πR2 rs2).toFinset := by
          rw [← heq]; exact List.mem_toFinset.mpr (List.mem_append_left _ List.mem_cons_self)
        simp only [buildL, List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append,
          List.mem_ofFn, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with h1 | ⟨i, hi⟩ | ⟨x, hx, hxe⟩
        · exact blkU1_inj h1
        · have hhd := congrArg (fun k => k.vs.head?) hi
          simp [blkU1, blkB, List.cons_append, List.nil_append] at hhd
          have h4 : 4 ≤ (eB_fn b1 B1 hBcard1 i).val := (hTge4 _ (hBT1 (eB i).property)).1; omega
        · have := congrArg (fun k => k.vs.head?) hxe; simp [blkU1, blkIso, List.cons_append] at this; subst this
          exact ((Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_self 1 _)).elim
      have hB_eq : ∀ i : Fin b1,
          sliceFin rs1 L_rest1 (Fin.natAdd 1 i) = sliceFin rs2 L_rest2 (Fin.natAdd 1 i) ∧ σ1 i = σ2 i := by
        intro i
        have hmem : blkB (eB i).val (sliceFin rs1 L_rest1 (Fin.natAdd 1 i)) (eB (σ1 i)).val ∈
            (buildL b1 B1 hBT1 hBcard1 σ2 πR2 rs2).toFinset := by
          rw [← heq]
          exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
        simp only [buildL, List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append,
          List.mem_ofFn, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with h1 | ⟨j, hj⟩ | ⟨x, hx, hxe⟩
        · have := congrArg (fun k => k.vs.head?) h1; simp [blkU1, blkB, List.cons_append] at this
          have := (hTge4 _ (hBT1 (eB i).property)).1; omega
        · obtain ⟨hu, hxs, hv⟩ := blkB_inj hj
          have hij : j = i := eB.injective (Subtype.ext hu); subst hij
          exact ⟨hxs.symm, eB.injective (Subtype.ext hv.symm)⟩
        · have := congrArg (fun k => k.vs.length) hxe; simp [blkIso, blkB, dupList_length] at this
      have hσ_eq : σ1 = σ2 := by ext i; exact congrArg Fin.val (hB_eq i).2
      have hslice_eq : sliceFin rs1 L_rest1 = sliceFin rs2 L_rest2 := by
        funext k; refine Fin.addCases (fun i => by rw [Fin.eq_zero i]; exact hxs0_eq)
          (fun j => (hB_eq j).1) k
      have hrs_eq : rs1 = rs2 := by
        funext k
        have h1 := sliceFin_length rs1 L_rest1 (by simp [L_rest1]; exact mem_weakComp.mp hrs1) k
        have h2 := sliceFin_length rs2 L_rest2 (by simp [L_rest2]; exact mem_weakComp.mp hrs2) k
        rw [← h1, ← h2, hslice_eq]
      have hLrest_eq : L_rest1 = L_rest2 := by
        have h1 := sliceFin_flatten rs1 L_rest1 (by simp [L_rest1]; exact mem_weakComp.mp hrs1)
        have h2 := sliceFin_flatten rs2 L_rest2 (by simp [L_rest2]; exact mem_weakComp.mp hrs2)
        rw [← h1, ← h2, hslice_eq]
      have hπR_eq : πR1 = πR2 := by
        ext j; exact congrArg Fin.val (eR.injective (Subtype.ext (congrFun (List.ofFn_inj.mp hLrest_eq) j)))
      subst hσ_eq; subst hrs_eq; subst hπR_eq; rfl
    · intro ℬ hℬ
      have hVC := (mem_validCanonFinset_iff hT).mp hℬ
      have hndU : (ℬ.toList.flatMap Block.uLabels).Nodup :=
        hVC.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
      have hndV : (ℬ.toList.flatMap Block.vLabels).Nodup :=
        hVC.2.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
      have hblk_class : ∀ blk ∈ ℬ,
          (∃ x, 0 < x ∧ blk = blkIso x) ∨
          (∃ xs, (∀ x ∈ xs, x ∈ T) ∧ blk = blkU1 xs) ∨
          (∃ u xs v, u ∈ T ∧ v ∈ T ∧ (∀ x ∈ xs, x ∈ T) ∧ blk = blkB u xs v) := by
        intro blk hblk
        have hbm := hVC.1 blk hblk
        rcases classify_valid_UV_block hTev hbm.1 hbm.2.1 hbm.2.2
          ((List.nodup_flatMap.mp hndU).1 blk (Finset.mem_toList.mpr hblk))
          ((List.nodup_flatMap.mp hndV).1 blk (Finset.mem_toList.mpr hblk)) with
          ⟨x, hx, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨u, xs, v, hu, _, hv, _, hxs, rfl⟩ |
          ⟨_, _, _, h2, _⟩ | ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩
        · left; exact ⟨x, hx, rfl⟩
        · right; left; exact ⟨xs, fun x hx => (hxs x hx).1, rfl⟩
        · right; right; exact ⟨u, xs, v, hu, hv, fun x hx => (hxs x hx).1, rfl⟩
        · exact (h2not h2).elim
        · exact (h2not h2).elim
        · exact (h2not h2).elim
        · exact (h2not h2).elim
      have h1_mem : 1 ∈ ℬ.toList.flatMap Block.uLabels :=
        hVC.2.1.symm.subset ((perm_Icc_toList_range_map n).subset
          (Finset.mem_toList.mpr (mem_Icc.mpr ⟨le_rfl, by omega⟩)))
      obtain ⟨blk1, hblk1_l, h1_in⟩ := List.mem_flatMap.mp h1_mem
      have hblk1 : blk1 ∈ ℬ := Finset.mem_toList.mp hblk1_l
      have hex_xs0 : ∃ xs0, (∀ x ∈ xs0, x ∈ T) ∧ blkU1 xs0 ∈ ℬ := by
        rcases hblk_class blk1 hblk1 with ⟨x, _, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨u, xs, v, hu, hv, hxs, rfl⟩
        · simp only [blkIso, Block.uLabels, evenPos, ↓reduceIte, List.mem_singleton] at h1_in
          subst h1_in; exact ⟨[], by simp, by simpa [blkU1, dupList, blkIso] using hblk1⟩
        · exact ⟨xs, hxs, hblk1⟩
        · exfalso
          rw [(blkB_props ⟨hu, (hTev u hu).1⟩ ⟨hv, (hTev v hv).1⟩
            (fun x hx => ⟨hxs x hx, (hTev x (hxs x hx)).1⟩)).2.2.2.1,
            List.mem_append, List.mem_cons, List.mem_singleton] at h1_in
          rcases h1_in with (h1 | h2) | rfl
          · have := (hTge4 u hu).1; omega
          · have := (hTge4 1 (hxs 1 h2)).1; omega
          · have := (hTge4 1 hv).1; omega
      obtain ⟨xs0, hxs0_T, hblkU1_mem⟩ := hex_xs0
      let B : Finset ℕ := T.filter fun u => ∃ xs v, blkB u xs v ∈ ℬ
      have hBT : B ⊆ T := Finset.filter_subset _ _
      let b := B.card
      have hb_le : b ≤ m := Finset.card_le_card hBT
      let eB := eB_fn b B rfl; let eR := eR_fn b B hBT rfl
      have hB_end_in_B : ∀ u xs v, blkB u xs v ∈ ℬ → u ∈ T → v ∈ T →
          (∀ x ∈ xs, x ∈ T) → u ∈ B ∧ v ∈ B := by
        intro u xs v hbm hu hv hxs
        refine ⟨mem_filter.mpr ⟨hu, xs, v, hbm⟩, ?_⟩
        have hv4 := hTge4 v hv
        have hvm1_mem : v - 1 ∈ ℬ.toList.flatMap Block.uLabels :=
          hVC.2.1.symm.subset ((perm_Icc_toList_range_map n).subset
            (Finset.mem_toList.mpr (mem_Icc.mpr ⟨by omega, by omega⟩)))
        obtain ⟨blk', hblk'_l, hvm1_u⟩ := List.mem_flatMap.mp hvm1_mem
        have hblk' := Finset.mem_toList.mp hblk'_l
        rcases hblk_class blk' hblk' with ⟨x, _, rfl⟩ | ⟨xs', hxs', rfl⟩ | ⟨u', xs', v', hu', hv', hxs', rfl⟩
        · exfalso
          simp only [blkIso, Block.uLabels, evenPos, ↓reduceIte, List.mem_singleton] at hvm1_u; subst hvm1_u
          have hne_b : blkIso (v - 1) ≠ blkB u xs v := fun h => by
            have := congrArg (fun k => k.vs.length) h; simp [blkIso, blkB, dupList_length] at this
          exact validCanon_disjoint_vLabels hVC hblk' hbm hne_b (v - 1)
            (by simp [blkIso, Block.vLabels, oddPos])
            (by rw [(blkB_props ⟨hu, (hTev u hu).1⟩ ⟨hv, (hTev v hv).1⟩
              (fun z hz => ⟨hxs z hz, (hTev z (hxs z hz)).1⟩)).2.2.2.2.1]; simp)
        · exfalso
          rw [(blkU1_props (fun z hz => ⟨hxs' z hz, (hTev z (hxs' z hz)).1⟩)).2.2.2.1, List.mem_cons] at hvm1_u
          rcases hvm1_u with h1 | hx'
          · omega
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hTge4 (v - 1) (hxs' _ hx'); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
        · rw [(blkB_props ⟨hu', (hTev u' hu').1⟩ ⟨hv', (hTev v' hv').1⟩
            (fun z hz => ⟨hxs' z hz, (hTev z (hxs' z hz)).1⟩)).2.2.2.1,
            List.mem_append, List.mem_cons, List.mem_singleton] at hvm1_u
          rcases hvm1_u with (heq_u | hx') | heq_v
          · have := (hTge4 u' hu').1; have : v = u' := by omega
            subst this; exact mem_filter.mpr ⟨hu', xs', v', hblk'⟩
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hTge4 (v - 1) (hxs' _ hx'); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hTge4 (v - 1) (heq_v ▸ hv'); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
      have hexB : ∀ i : Fin b, ∃ xs : List ℕ, ∃ j : Fin b,
          blkB (eB i).val xs (eB j).val ∈ ℬ ∧ (∀ x ∈ xs, x ∈ T) := by
        intro i
        obtain ⟨huT, xs, v, hbm⟩ := mem_filter.mp (eB i).property
        rcases hblk_class _ hbm with ⟨x, _, h1⟩ | ⟨xs', _, h1⟩ | ⟨u', xs', v', hu', hv', hxs', h1⟩
        · have := congrArg (fun k => k.vs.length) h1; simp [blkIso, blkB, dupList_length] at this
        · have := congrArg (fun k => k.vs.head?) h1; simp [blkU1, blkB, List.cons_append, List.nil_append] at this
          have := (hTge4 _ huT).1; omega
        · obtain ⟨rfl, rfl, rfl⟩ := blkB_inj h1
          exact ⟨xs, eB.symm ⟨v, (hB_end_in_B _ xs v hbm hu' hv' hxs').2⟩, by simpa using hbm, hxs'⟩
      choose xsB fB hfB_mem hfB_T using hexB
      have hfB_inj : Function.Injective fB := by
        intro i1 i2 heq; by_contra hne
        have hne_b : blkB (eB i1).val (xsB i1) (eB (fB i1)).val ≠
            blkB (eB i2).val (xsB i2) (eB (fB i2)).val := fun h => hne (eB.injective (Subtype.ext (blkB_inj h).1))
        exact validCanon_disjoint_uLabels hVC (hfB_mem i1) (hfB_mem i2) hne_b (eB (fB i1)).val
          (by rw [(blkB_props ⟨hBT (eB i1).property, (hTev _ (hBT (eB i1).property)).1⟩
            ⟨hBT (eB (fB i1)).property, (hTev _ (hBT (eB (fB i1)).property)).1⟩
            (fun z hz => ⟨hfB_T i1 z hz, (hTev z (hfB_T i1 z hz)).1⟩)).2.2.2.1]; simp)
          (by rw [(blkB_props ⟨hBT (eB i2).property, (hTev _ (hBT (eB i2).property)).1⟩
            ⟨hBT (eB (fB i2)).property, (hTev _ (hBT (eB (fB i2)).property)).1⟩
            (fun z hz => ⟨hfB_T i2 z hz, (hTev z (hfB_T i2 z hz)).1⟩)).2.2.2.1, heq]; simp)
      let σ : Perm (Fin b) := Equiv.ofBijective fB (Finite.injective_iff_bijective.mp hfB_inj)
      let L_rest := xs0 ++ (List.ofFn xsB).flatten
      let actBlocks : List Block := blkU1 xs0 :: List.ofFn fun i : Fin b => blkB (eB i).val (xsB i) (eB (σ i)).val
      have hact_sub : ∀ blk ∈ actBlocks, blk ∈ ℬ := fun blk hb => by
        simp only [actBlocks, List.mem_cons, List.mem_ofFn] at hb
        rcases hb with rfl | ⟨i, rfl⟩; exact hblkU1_mem; exact hfB_mem i
      have hact_nd : actBlocks.Nodup := by
        apply nodup_of_head_inj
        simp only [actBlocks, List.map_cons, List.map_ofFn, Function.comp_def, blkU1, blkB,
          List.cons_append, List.head?_cons, List.nodup_cons, List.mem_ofFn, List.nodup_ofFn]
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hi⟩; simp only [Option.some.injEq] at hi
          have := (hTge4 _ (hBT (eB i).property)).1; omega
        · intro i j hij; simp only [Option.some.injEq] at hij
          have := (hTge4 _ (hBT (eB i).property)).1; have := (hTge4 _ (hBT (eB j).property)).1
          exact eB.injective (Subtype.ext (by omega))
      have hrest_iso : ∀ blk ∈ ℬ, blk ∉ actBlocks → ∃ x ∈ isoSet n T B, blk = blkIso x := by
        intro blk hblk hnot
        rcases hblk_class blk hblk with ⟨x, hx, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨u, xs, v, hu, hv, hxs, rfl⟩
        · refine ⟨x, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
          · have hx_mem : x ∈ (List.range n).map (· + 1) :=
              hVC.2.1.subset (List.mem_flatMap.mpr ⟨blkIso x, Finset.mem_toList.mpr hblk,
                by simp [blkIso, Block.uLabels, evenPos]⟩)
            obtain ⟨k, hk, heq⟩ := List.mem_map.mp hx_mem
            have := List.mem_range.mp hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
            rintro (rfl | hxT | ⟨u, huB, rfl⟩)
            · exact validCanon_disjoint_uLabels hVC hblk hblkU1_mem (fun h => hnot (h ▸ List.mem_cons_self)) 1
                (by simp [blkIso, Block.uLabels, evenPos])
                (by rw [(blkU1_props (fun z hz => ⟨hxs0_T z hz, (hTev z (hxs0_T z hz)).1⟩)).2.2.2.1]; simp)
            · have hx_int : x ∈ ℬ.toList.flatMap Block.intU := by rw [← List.mem_toFinset, hVC.2.2.2.1]; exact hxT
              obtain ⟨blk', hblk'_l, hxi⟩ := List.mem_flatMap.mp hx_int
              have hblk' := Finset.mem_toList.mp hblk'_l
              have hne_b : blkIso x ≠ blk' := fun h => by
                rw [← h, (blkIso_props (T := T) hx).2.2.2.2.2.1] at hxi; simp at hxi
              have hb' := hVC.1 blk' hblk'
              have hs' : blk'.startU = true := ((Block.isUV_iff blk').mp hb'.2.2).1
              obtain ⟨_, hev'⟩ := Block.uLabels_length_of_isUV hb'.2.2
              obtain ⟨v0, hv0⟩ := (Block.uLabels_eq_cons_intU_aux 0 blk'.vs blk'.edges hb'.1 hev').1 rfl
              exact validCanon_disjoint_uLabels hVC hblk hblk' hne_b x (by simp [blkIso, Block.uLabels, evenPos])
                (by unfold Block.intU at hxi; unfold Block.uLabels; simp only [hs', ↓reduceIte] at hxi ⊢
                    rw [hv0]; exact List.mem_cons_of_mem v0 hxi)
            · let i := eB.symm ⟨u, huB⟩
              exact validCanon_disjoint_uLabels hVC hblk (hfB_mem i)
                (fun h => hnot (h ▸ List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))) (u - 1)
                (by simp [blkIso, Block.uLabels, evenPos])
                (by rw [(blkB_props ⟨hBT (eB i).property, (hTev _ (hBT (eB i).property)).1⟩
                  ⟨hBT (eB (fB i)).property, (hTev _ (hBT (eB (fB i)).property)).1⟩
                  (fun z hz => ⟨hfB_T i z hz, (hTev z (hfB_T i z hz)).1⟩)).2.2.2.1]; simp [i])
        · exact (validCanon_disjoint_uLabels hVC hblk hblkU1_mem (fun h => hnot (h ▸ List.mem_cons_self)) 1
            (by rw [(blkU1_props (fun z hz => ⟨hxs z hz, (hTev z (hxs z hz)).1⟩)).2.2.2.1]; simp)
            (by rw [(blkU1_props (fun z hz => ⟨hxs0_T z hz, (hTev z (hxs0_T z hz)).1⟩)).2.2.2.1]; simp)).elim
        · let i := eB.symm ⟨u, mem_filter.mpr ⟨hu, xs, v, hblk⟩⟩
          exact (validCanon_disjoint_uLabels hVC hblk (hfB_mem i)
            (fun h => hnot (h ▸ List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))) (u - 1)
            (by rw [(blkB_props ⟨hu, (hTev u hu).1⟩ ⟨hv, (hTev v hv).1⟩
              (fun z hz => ⟨hxs z hz, (hTev z (hxs z hz)).1⟩)).2.2.2.1]; simp)
            (by rw [(blkB_props ⟨hBT (eB i).property, (hTev _ (hBT (eB i).property)).1⟩
              ⟨hBT (eB (fB i)).property, (hTev _ (hBT (eB (fB i)).property)).1⟩
              (fun z hz => ⟨hfB_T i z hz, (hTev z (hfB_T i z hz)).1⟩)).2.2.2.1]; simp [i])).elim
      have hact_intU_perm : (actBlocks.flatMap Block.intU).Perm
          (L_rest ++ List.ofFn fun i : Fin b => (eB (σ i)).val) := by
        simp only [actBlocks, L_rest, List.flatMap_cons,
          (blkU1_props (fun z hz => ⟨hxs0_T z hz, (hTev z (hxs0_T z hz)).1⟩)).2.2.2.2.2.1, List.append_assoc]
        exact (List.Perm.refl _).append (blkB_list_intU_perm b (fun i => (eB i).val)
          (fun i => (eB (σ i)).val) xsB
          (fun i => ⟨hBT (eB i).property, (hTev _ (hBT (eB i).property)).1⟩)
          (fun i => ⟨hBT (eB (σ i)).property, (hTev _ (hBT (eB (σ i)).property)).1⟩)
          (fun i z hz => ⟨hfB_T i z hz, (hTev z (hfB_T i z hz)).1⟩))
      have hnd_sp : (L_rest ++ List.ofFn fun i : Fin b => (eB (σ i)).val).Nodup :=
        hact_intU_perm.nodup_iff.mp (act_sub_validCanon_intU_nodup hVC hact_sub hact_nd)
      have hLrest_nd : L_rest.Nodup := (List.nodup_append.mp hnd_sp).1
      have hLrest_toFinset : L_rest.toFinset = T \ B := by
        ext x; simp only [List.mem_toFinset, Finset.mem_sdiff]
        constructor
        · intro hxL
          have hxT : x ∈ T := by
            rw [List.mem_append] at hxL; rcases hxL with hx0 | hxf
            · exact hxs0_T x hx0
            · obtain ⟨xs, hxs_m, hxxs⟩ := List.mem_flatten.mp hxf
              obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxs_m; exact hfB_T i x hxxs
          refine ⟨hxT, fun hxB => (List.nodup_append.mp hnd_sp).2.2 x hxL x
            (List.mem_ofFn.mpr ⟨σ.symm (eB.symm ⟨x, hxB⟩), by simp⟩) rfl⟩
        · rintro ⟨hxT, hxnB⟩
          have hx_int : x ∈ ℬ.toList.flatMap Block.intU := by rw [← List.mem_toFinset, hVC.2.2.2.1]; exact hxT
          obtain ⟨blk, hblk_l, hxi⟩ := List.mem_flatMap.mp hx_int
          have hblk := Finset.mem_toList.mp hblk_l
          by_cases ha : blk ∈ actBlocks
          · have hmem := hact_intU_perm.subset (List.mem_flatMap.mpr ⟨blk, ha, hxi⟩)
            rcases List.mem_append.mp hmem with hL | hB
            · exact hL
            · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB; exact (hxnB (eB (σ i)).property).elim
          · obtain ⟨y, hy, rfl⟩ := hrest_iso blk hblk ha
            have hy1 : 0 < y := by have := (mem_Icc.mp (Finset.mem_sdiff.mp hy).1).1; omega
            rw [(blkIso_props (T := T) hy1).2.2.2.2.2.1] at hxi; simp at hxi
      obtain ⟨πR, hπR⟩ := perm_of_nodup_toFinset_eq eR hLrest_nd hLrest_toFinset
      let f_all : Fin (1 + b) → List ℕ := Fin.addCases (fun _ => xs0) xsB
      let rs : Fin (1 + b) → ℕ := fun k => (f_all k).length
      have hf_flat : (List.ofFn f_all).flatten = L_rest := by
        rw [list_ofFn_add, List.flatten_append]
        simp [f_all, List.ofFn_succ, L_rest]
      have hrs_mem : rs ∈ weakComp (1 + b) (m - b) := by
        rw [mem_weakComp]
        have hlen : L_rest.length = m - b := by rw [← hπR]; simp
        have hsum : (∑ k, rs k) = (List.ofFn f_all).flatten.length := by
          rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]; rfl
        rw [hsum, hf_flat, hlen]
      have hslice_eq : sliceFin rs L_rest = f_all := by
        rw [← hf_flat]; exact sliceFin_of_flatten f_all
      refine ⟨⟨b, B, σ, πR, rs⟩, mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb_le),
        mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hBT, rfl⟩,
          mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, hrs_mem⟩⟩⟩⟩, ?_⟩
      simp only [toCanon]
      rw [dif_pos ⟨hBT, rfl⟩]
      have hL_eq_build : buildL b B hBT rfl σ πR rs = actBlocks ++ (isoSet n T B).toList.map blkIso := by
        dsimp only [buildL, actBlocks]
        rw [hπR, hslice_eq]
        simp only [f_all, Fin.addCases_left, Fin.addCases_right]
        rfl
      rw [hL_eq_build]
      ext blk; simp only [List.mem_toFinset, List.mem_append, List.mem_map, Finset.mem_toList]
      constructor
      · rintro (ha | ⟨x, hx, rfl⟩)
        · exact hact_sub blk ha
        · have hx_mem : x ∈ ℬ.toList.flatMap Block.uLabels :=
            hVC.2.1.symm.subset ((perm_Icc_toList_range_map n).subset
              (Finset.mem_toList.mpr (Finset.mem_sdiff.mp hx).1))
          obtain ⟨blk', hblk'_l, hxu⟩ := List.mem_flatMap.mp hx_mem
          have hblk' := Finset.mem_toList.mp hblk'_l
          by_cases ha' : blk' ∈ actBlocks
          · exfalso
            simp only [actBlocks, List.mem_cons, List.mem_ofFn] at ha'
            rcases ha' with rfl | ⟨i, rfl⟩
            · rw [(blkU1_props (fun z hz => ⟨hxs0_T z hz, (hTev z (hxs0_T z hz)).1⟩)).2.2.2.1, List.mem_cons] at hxu
              rcases hxu with rfl | hx0
              · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_self 1 _)
              · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs0_T x hx0)))
            · rw [(blkB_props ⟨hBT (eB i).property, (hTev _ (hBT (eB i).property)).1⟩
                ⟨hBT (eB (σ i)).property, (hTev _ (hBT (eB (σ i)).property)).1⟩
                (fun z hz => ⟨hfB_T i z hz, (hTev z (hfB_T i z hz)).1⟩)).2.2.2.1,
                List.mem_append, List.mem_cons, List.mem_singleton] at hxu
              rcases hxu with (rfl | hxi) | rfl
              · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨(eB i).val, (eB i).property, rfl⟩)))
              · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hfB_T i x hxi)))
              · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hBT (eB (σ i)).property)))
          · obtain ⟨y, _, rfl⟩ := hrest_iso blk' hblk' ha'
            simp only [blkIso, Block.uLabels, evenPos, ↓reduceIte, List.mem_singleton] at hxu
            subst hxu; exact hblk'
      · intro hblk; by_cases ha : blk ∈ actBlocks
        · left; exact ha
        · right; obtain ⟨x, hx, rfl⟩ := hrest_iso blk hblk ha; exact ⟨x, hx, rfl⟩
    · intro p hp
      obtain ⟨_, hfib⟩ := mem_sigma.mp hp; obtain ⟨hBpc, hrest⟩ := mem_sigma.mp hfib
      obtain ⟨hBT, hBcard⟩ := mem_powersetCard.mp hBpc
      have hrs := (mem_product.mp (mem_product.mp hrest).2).2
      simp only [toCanon, dif_pos (And.intro hBT hBcard)]
      exact (hbuild_props p.1 p.2.1 hBT hBcard p.2.2.1 p.2.2.2.1 p.2.2.2.2 hrs).2.symm
  rw [hsum_bij]
  have hcollapse :
      ∑ p ∈ paramB,
        Polynomial.X ^ (n / 2 - m) * wf (p.2.2.2.2 (Fin.castAdd p.1 0)) *
          ∏ i : Fin p.1, wg (p.2.2.2.2 (Fin.natAdd 1 i) + 1) =
      Polynomial.C (m.factorial : ℤ) * Polynomial.X ^ (n / 2 - m) *
        PowerSeries.coeff m (hPS * fPS) := by
    rw [coeff_mul_hPS_eq_weakComp fPS 1 m (fun p => wf (p 0)) coeff_fPS_eq_weakComp1]
    dsimp only [paramB]; rw [my_sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    dsimp only [fiberB]
    have hcol := sum_sigma_prod3 (T.powersetCard b) (univ : Finset (Perm (Fin b)))
      (univ : Finset (Perm (Fin (m - b)))) (weakComp (1 + b) (m - b))
      (fun rs => Polynomial.X ^ (n / 2 - m) * wf (rs (Fin.castAdd b 0)) *
        ∏ i : Fin b, wg (rs (Fin.natAdd 1 i) + 1))
    rw [hcol]
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    have hfac : m.choose b * b.factorial * (m - b).factorial = m.factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hmul_out :
        ∑ rs ∈ weakComp (1 + b) (m - b),
          Polynomial.X ^ (n / 2 - m) * wf (rs (Fin.castAdd b 0)) *
            ∏ i : Fin b, wg (rs (Fin.natAdd 1 i) + 1) =
        Polynomial.X ^ (n / 2 - m) *
          ∑ rs ∈ weakComp (1 + b) (m - b),
            wf (rs (Fin.castAdd b 0)) * ∏ i : Fin b, wg (rs (Fin.natAdd 1 i) + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hmul_out]
    have hcast : (m.choose b : PY) * (b.factorial : PY) * ((m - b).factorial : PY) =
        Polynomial.C (m.factorial : ℤ) := by
      rw [← hfac, map_natCast]; push_cast; rfl
    rw [← hcast]; ring
  rw [hcollapse, mul_comm hPS fPS, caseB_genfun m hm_pos]
  have hpow : Polynomial.X ^ (n / 2 - m) * (2 * Polynomial.X ^ m : PY) =
      Polynomial.C (2 : ℤ) * Polynomial.X ^ (n / 2) := by
    rw [show (2 : PY) = Polynomial.C 2 from rfl]
    calc (Polynomial.X : PY) ^ (n / 2 - m) * (Polynomial.C 2 * Polynomial.X ^ m)
        = Polynomial.C 2 * ((Polynomial.X : PY) ^ (n / 2 - m) * Polynomial.X ^ m) := by ring
      _ = Polynomial.C 2 * (Polynomial.X : PY) ^ (n / 2 - m + m) := by rw [← pow_add]
      _ = Polynomial.C 2 * (Polynomial.X : PY) ^ (n / 2) := by rw [Nat.sub_add_cancel hT_le_half]
  calc Polynomial.C (m.factorial : ℤ) * Polynomial.X ^ (n / 2 - m) * (2 * Polynomial.X ^ m)
      = Polynomial.C (m.factorial : ℤ) * (Polynomial.X ^ (n / 2 - m) * (2 * Polynomial.X ^ m)) := by ring
    _ = Polynomial.C (m.factorial : ℤ) * (Polynomial.C 2 * Polynomial.X ^ (n / 2)) := by rw [hpow]
    _ = Polynomial.C (2 * (m.factorial : ℤ)) * Polynomial.X ^ (n / 2) := by rw [map_mul]; ring

/- Case C helpers: succAbove permutation, ListPermMatch, and block hSum/revSign -/

lemma cons_succAbove_perm {α : Type*} {c : ℕ} (f : Fin (c + 1) → α) (k : Fin (c + 1)) :
    (f k :: List.ofFn fun j : Fin c => f (k.succAbove j)).Perm (List.ofFn f) := by
  have hmap_ofFn : ∀ {m : ℕ} (g : Fin m → α), (List.finRange m).map g = List.ofFn g := by
    intro m g; apply List.ext_getElem; · simp
    · intro i hi1 hi2; rw [List.getElem_map, List.getElem_ofFn]; simp
  have hidx : (k :: List.ofFn fun j : Fin c => k.succAbove j).Perm (List.finRange (c + 1)) := by
    have hnd : (k :: List.ofFn fun j : Fin c => k.succAbove j).Nodup := by
      rw [List.nodup_cons, List.mem_ofFn, List.nodup_ofFn]
      exact ⟨fun ⟨j, hj⟩ => k.succAbove_ne j hj, fun _ _ h => k.succAbove_right_injective h⟩
    rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)]
    intro x; simp only [List.mem_cons, List.mem_ofFn, List.mem_finRange, iff_true]
    by_cases hx : x = k
    · left; exact hx
    · right; exact Fin.exists_succAbove_eq hx
  have hm := hidx.map f
  rw [hmap_ofFn, List.map_cons, List.map_ofFn] at hm
  exact hm

def ListPermMatch {n : ℕ} (π : Perm (Fin n)) (us vs : List ℕ) : Prop :=
  ∃ h : us.length = vs.length, ∀ i (hi : i < us.length),
    ∃ hlt : us[i]'hi - 1 < n, (π ⟨us[i]'hi - 1, hlt⟩).val + 1 = vs[i]'(h ▸ hi)

lemma listPermMatch_to_block {n : ℕ} {b : Block} {us vs : List ℕ} {π : Perm (Fin n)}
    (hu : b.uLabels = us) (hv : b.vLabels = vs) (h : ListPermMatch π us vs) :
    ∀ i (hi : i < b.uLabels.length),
      ∃ (hv' : i < b.vLabels.length) (hlt : b.uLabels[i]'hi - 1 < n),
        (π ⟨b.uLabels[i]'hi - 1, hlt⟩).val + 1 = b.vLabels[i]'hv' := by
  obtain ⟨hl, hm⟩ := h
  exact perm_match_of_eq hu hv hl fun i hi => by obtain ⟨hlt, heq⟩ := hm i hi; exact ⟨hlt, heq⟩

lemma listPermMatch_append {n : ℕ} {π : Perm (Fin n)} {u1 v1 u2 v2 : List ℕ}
    (h1 : ListPermMatch π u1 v1) (h2 : ListPermMatch π u2 v2) :
    ListPermMatch π (u1 ++ u2) (v1 ++ v2) := by
  obtain ⟨h1l, h1m⟩ := h1; obtain ⟨h2l, h2m⟩ := h2
  refine ⟨by simp [h1l, h2l], fun i hi => ?_⟩
  by_cases hlt1 : i < u1.length
  · obtain ⟨hlt, heq⟩ := h1m i hlt1
    refine ⟨by simpa [List.getElem_append_left hlt1] using hlt, ?_⟩
    simpa [List.getElem_append_left hlt1, List.getElem_append_left (h1l ▸ hlt1)] using heq
  · have hi2 : i - u1.length < u2.length := by simp at hi; omega
    obtain ⟨hlt, heq⟩ := h2m (i - u1.length) hi2
    have hge1 : u1.length ≤ i := by omega
    have hgev : v1.length ≤ i := by omega
    refine ⟨by simpa [List.getElem_append_right hge1] using hlt, ?_⟩
    simpa [List.getElem_append_right hge1, List.getElem_append_right hgev, h1l] using heq

lemma listPermMatch_singleton {n a b : ℕ} {π : Perm (Fin n)}
    (ha : 1 ≤ a ∧ a ≤ n) (_hb : 1 ≤ b)
    (hmap : (π ⟨a - 1, by omega⟩).val + 1 = b) : ListPermMatch π [a] [b] := by
  refine ⟨rfl, fun i hi => ?_⟩
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0; exact ⟨by simp; omega, by simpa using hmap⟩

lemma listPermMatch_fixed {n : ℕ} {xs : List ℕ} {π : Perm (Fin n)}
    (hxs : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n)
    (hfix : ∀ x (hx : x ∈ xs), π ⟨x - 1, by have := hxs x hx; omega⟩ = ⟨x - 1, by have := hxs x hx; omega⟩) :
    ListPermMatch π xs xs := by
  refine ⟨rfl, fun i hi => ?_⟩
  have hxi := hxs _ (List.getElem_mem hi)
  refine ⟨by omega, ?_⟩
  rw [hfix _ (List.getElem_mem hi)]; dsimp; omega

lemma listPermMatch_cycle_split {n : ℕ} {xs1 xs2 : List ℕ} {π : Perm (Fin n)}
    (hn2 : 2 ≤ n) (h1 : ∀ x ∈ xs1, 1 ≤ x ∧ x ≤ n) (h2 : ∀ x ∈ xs2, 1 ≤ x ∧ x ≤ n)
    (hzs : ∀ z ∈ xs1 ++ [2] ++ xs2, 1 ≤ z ∧ z ≤ n)
    (hnd : ((⟨0, by omega⟩ : Fin n) :: listToFin (xs1 ++ [2] ++ xs2) hzs).Nodup)
    (hact1 : ∀ x (hx : x ∈ 1 :: xs1),
      π ⟨x - 1, by rcases List.mem_cons.mp hx with rfl | hm; omega; have := h1 x hm; omega⟩ =
      cyclePerm ⟨0, by omega⟩ (listToFin (xs1 ++ [2] ++ xs2) hzs)
        ⟨x - 1, by rcases List.mem_cons.mp hx with rfl | hm; omega; have := h1 x hm; omega⟩)
    (hact2 : ∀ x (hx : x ∈ 2 :: xs2),
      π ⟨x - 1, by rcases List.mem_cons.mp hx with rfl | hm; omega; have := h2 x hm; omega⟩ =
      cyclePerm ⟨0, by omega⟩ (listToFin (xs1 ++ [2] ++ xs2) hzs)
        ⟨x - 1, by rcases List.mem_cons.mp hx with rfl | hm; omega; have := h2 x hm; omega⟩) :
    ListPermMatch π ([1] ++ xs1) (xs1 ++ [2]) ∧ ListPermMatch π ([2] ++ xs2) (xs2 ++ [1]) := by
  let zs := xs1 ++ [2] ++ xs2
  have hfull := perm_match_cycle_list (a := 1) (zs := zs) (π := π) (by omega) hzs hnd (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hact1 1 List.mem_cons_self
    · simp only [zs, List.mem_append, List.mem_singleton] at hx'
      rcases hx' with (hm | rfl) | hm
      · exact hact1 x (List.mem_cons_of_mem 1 hm)
      · exact hact2 2 List.mem_cons_self
      · exact hact2 x (List.mem_cons_of_mem 2 hm))
  constructor
  · refine ⟨by simp, fun i hi => ?_⟩
    have hi1 : i < xs1.length + 1 := by simp at hi; omega
    have hi' : i < (1 :: zs).length := by simp [zs]; omega
    obtain ⟨hlt, heq⟩ := hfull i hi'
    have hu_eq : ([1] ++ xs1)[i]'hi = (1 :: zs)[i]'hi' := by
      cases i with
      | zero => simp
      | succ k =>
        simp only [List.singleton_append, List.getElem_cons_succ, zs, List.append_assoc]
        rw [List.getElem_append_left (by omega)]
    have hv_eq : (xs1 ++ [2])[i]'(by simp; omega) = (zs ++ [1])[i]'(by simp [zs]; omega) := by
      simp only [zs, List.append_assoc]
      by_cases hk : i < xs1.length
      · rw [List.getElem_append_left hk, List.getElem_append_left hk]
      · have hie : i = xs1.length := by omega
        subst hie
        rw [List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]
        simp
    refine ⟨by rw [hu_eq]; exact hlt, ?_⟩
    rw [hv_eq, ← heq]
    exact congrArg (fun k => (π k).val + 1) (Fin.ext (congrArg (· - 1) hu_eq))
  · refine ⟨by simp, fun i hi => ?_⟩
    have hi2 : i < xs2.length + 1 := by simp at hi; omega
    let idx := xs1.length + 1 + i
    have hi' : idx < (1 :: zs).length := by simp [idx, zs]; omega
    obtain ⟨hlt, heq⟩ := hfull idx hi'
    have hu_eq : ([2] ++ xs2)[i]'hi = (1 :: zs)[idx]'hi' := by
      have hidx : idx = (xs1.length + i) + 1 := by dsimp [idx]; omega
      have h1' : (1 :: zs)[idx]'hi' = zs[xs1.length + i]'(by simp [zs]; omega) := by
        simp only [hidx, List.getElem_cons_succ]
      rw [h1']
      simp only [zs, List.append_assoc]
      rw [List.getElem_append_right (Nat.le_add_right xs1.length i)]
      simp only [show xs1.length + i - xs1.length = i by omega, List.singleton_append]
    have hv_eq : (xs2 ++ [1])[i]'(by simp; omega) = (zs ++ [1])[idx]'(by simp [idx, zs]; omega) := by
      have hle : xs1.length ≤ idx := by dsimp [idx]; omega
      simp only [zs, List.append_assoc]
      rw [List.getElem_append_right hle]
      simp only [idx, show xs1.length + 1 + i - xs1.length = i + 1 by omega, List.singleton_append,
        List.getElem_cons_succ]
    refine ⟨by rw [hu_eq]; exact hlt, ?_⟩
    rw [hv_eq, ← heq]
    exact congrArg (fun k => (π k).val + 1) (Fin.ext (congrArg (· - 1) hu_eq))

lemma blkP1_hSum_revSign {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t) (h2T : 2 ∈ T)
    {xs1 xs2 xs3 : List ℕ}
    (h1 : ∀ x ∈ xs1, x ∈ T ∧ 2 ≤ x) (h2 : ∀ x ∈ xs2, x ∈ T ∧ 2 ≤ x)
    (h3 : ∀ x ∈ xs3, x ∈ T ∧ 2 ≤ x) :
    (blkP1 xs1 xs2 xs3).hSum % 2 = (xs1.length + xs2.length + xs3.length + 1) % 2 ∧
      (revSign (blkP1 xs1 xs2 xs3) = -1 ↔ Even (xs1.length + xs2.length + xs3.length)) := by
  have hp := blkP1_props h2T h1 h2 h3
  have ha := active_block_hSum_revSign_of_odd_first hTev hp.1 hp.2.1 hp.2.2.1
    (fun w hw => by simp [blkP1, List.append_assoc] at hw; subst hw; rfl)
    (fun x hx => by
      rw [hp.2.2.2.2.2.1] at hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((hm | hm) | rfl) | hm
      · exact (h1 x hm).1
      · exact (h2 x hm).1
      · exact h2T
      · exact (h3 x hm).1)
    (L := xs1.length + xs2.length + xs3.length + 1)
    (by rw [hp.2.2.2.1]; simp; omega)
  exact ⟨ha.1, ha.2.trans ⟨fun ⟨k, hk⟩ => ⟨k, by omega⟩, fun ⟨k, hk⟩ => ⟨k, by omega⟩⟩⟩

lemma blkP2_hSum_revSign {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t) (h2T : 2 ∈ T)
    {u v : ℕ} {xs2 xs3 xs4 : List ℕ}
    (hu : u ∈ T ∧ 2 ≤ u) (hv : v ∈ T ∧ 2 ≤ v)
    (h2 : ∀ x ∈ xs2, x ∈ T ∧ 2 ≤ x) (h3 : ∀ x ∈ xs3, x ∈ T ∧ 2 ≤ x)
    (h4 : ∀ x ∈ xs4, x ∈ T ∧ 2 ≤ x) :
    (blkP2 u xs2 xs3 xs4 v).hSum % 2 = (xs2.length + xs3.length + xs4.length + 2) % 2 ∧
      (revSign (blkP2 u xs2 xs3 xs4 v) = -1 ↔ Odd (xs2.length + xs3.length + xs4.length)) := by
  have hp := blkP2_props h2T hu hv h2 h3 h4
  have ha := active_block_hSum_revSign_of_odd_first hTev hp.1 hp.2.1 hp.2.2.1
    (fun w hw => by
      simp [blkP2, List.append_assoc, List.cons_append, List.nil_append] at hw; subst hw
      obtain ⟨_, k, hk⟩ := hTev u hu.1; omega)
    (fun x hx => by
      rw [hp.2.2.2.2.2.1] at hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (((hm | rfl) | hm) | hm) | rfl
      · exact (h2 x hm).1
      · exact h2T
      · exact (h3 x hm).1
      · exact (h4 x hm).1
      · exact hv.1)
    (L := xs2.length + xs3.length + xs4.length + 2)
    (by rw [hp.2.2.2.1]; simp; omega)
  exact ⟨ha.1, ha.2.trans ⟨fun ⟨k, hk⟩ => ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ => ⟨k + 1, by omega⟩⟩⟩

lemma blkP3a_hSum_revSign {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t) (h2T : 2 ∈ T)
    {v : ℕ} {xs1 xs2 : List ℕ} (hv : v ∈ T ∧ 2 ≤ v)
    (h1 : ∀ x ∈ xs1, x ∈ T ∧ 2 ≤ x) (h2 : ∀ x ∈ xs2, x ∈ T ∧ 2 ≤ x) :
    (blkP3a xs1 xs2 v).hSum % 2 = (xs1.length + xs2.length + 1) % 2 ∧
      (revSign (blkP3a xs1 xs2 v) = -1 ↔ Even (xs1.length + xs2.length)) := by
  have hp := blkP3a_props h2T hv h1 h2
  have ha := active_block_hSum_revSign_of_odd_first hTev hp.1 hp.2.1 hp.2.2.1
    (fun w hw => by simp [blkP3a, List.append_assoc] at hw; subst hw; rfl)
    (fun x hx => by
      rw [hp.2.2.2.2.2.1] at hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hm | hm) | rfl
      · exact (h1 x hm).1
      · exact (h2 x hm).1
      · exact hv.1)
    (L := xs1.length + xs2.length + 1)
    (by rw [hp.2.2.2.1]; simp; omega)
  exact ⟨ha.1, ha.2.trans ⟨fun ⟨k, hk⟩ => ⟨k, by omega⟩, fun ⟨k, hk⟩ => ⟨k, by omega⟩⟩⟩

lemma blkP3b_hSum_revSign {T : Finset ℕ} (hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t) (h2T : 2 ∈ T)
    {u : ℕ} {xs3 xs4 : List ℕ} (hu : u ∈ T ∧ 2 ≤ u)
    (h3 : ∀ x ∈ xs3, x ∈ T ∧ 2 ≤ x) (h4 : ∀ x ∈ xs4, x ∈ T ∧ 2 ≤ x) :
    (blkP3b u xs3 xs4).hSum % 2 = (xs3.length + xs4.length + 1) % 2 ∧
      (revSign (blkP3b u xs3 xs4) = -1 ↔ Even (xs3.length + xs4.length)) := by
  have hp := blkP3b_props h2T hu h3 h4
  have ha := active_block_hSum_revSign_of_odd_first hTev hp.1 hp.2.1 hp.2.2.1
    (fun w hw => by
      simp [blkP3b, List.append_assoc, List.cons_append, List.nil_append] at hw; subst hw
      obtain ⟨_, k, hk⟩ := hTev u hu.1; omega)
    (fun x hx => by
      rw [hp.2.2.2.2.2.1] at hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hm | rfl) | hm
      · exact (h3 x hm).1
      · exact h2T
      · exact (h4 x hm).1)
    (L := xs3.length + xs4.length + 1)
    (by rw [hp.2.2.2.1]; simp; omega)
  exact ⟨ha.1, ha.2.trans ⟨fun ⟨k, hk⟩ => ⟨k, by omega⟩, fun ⟨k, hk⟩ => ⟨k, by omega⟩⟩⟩

lemma validCanon_eq_act_append_iso {n : ℕ} {T B : Finset ℕ} {ℬ : Finset Block} {actBlocks : List Block}
    (hVC : ValidCanon n T ℬ) (hsub : ∀ b ∈ actBlocks, b ∈ ℬ)
    (hrest : ∀ b ∈ ℬ, b ∉ actBlocks → ∃ x ∈ isoSet n T B, b = blkIso x)
    (hact_u : ∀ x ∈ actBlocks.flatMap Block.uLabels, x ∉ isoSet n T B) :
    (actBlocks ++ (isoSet n T B).toList.map blkIso).toFinset = ℬ := by
  ext blk
  simp only [List.mem_toFinset, List.mem_append, List.mem_map, Finset.mem_toList]
  constructor
  · rintro (ha | ⟨x, hx, rfl⟩)
    · exact hsub blk ha
    · have hx_mem : x ∈ ℬ.toList.flatMap Block.uLabels :=
        hVC.2.1.symm.subset ((perm_Icc_toList_range_map n).subset
          (Finset.mem_toList.mpr (Finset.mem_sdiff.mp hx).1))
      obtain ⟨blk', hblk'_l, hxu⟩ := List.mem_flatMap.mp hx_mem
      have hblk' := Finset.mem_toList.mp hblk'_l
      by_cases ha' : blk' ∈ actBlocks
      · exact (hact_u x (List.mem_flatMap.mpr ⟨blk', ha', hxu⟩) hx).elim
      · obtain ⟨y, _, rfl⟩ := hrest blk' hblk' ha'
        simp only [blkIso, Block.uLabels, evenPos, ↓reduceIte, List.mem_singleton] at hxu
        subst hxu; exact hblk'
  · intro hblk; by_cases ha : blk ∈ actBlocks
    · left; exact ha
    · right; obtain ⟨x, hx, rfl⟩ := hrest blk hblk ha; exact ⟨x, hx, rfl⟩

lemma mem_B_iff_not_mem_blkIso {n : ℕ} {T T' B : Finset ℕ} {act : List Block}
    (hT : T ⊆ dyadicL n) (hT' : T' ⊆ T) (hBT' : B ⊆ T')
    (hT'ge4 : ∀ u ∈ T', 4 ≤ u)
    (hact_noIso : ∀ b ∈ act, ∀ u ∈ T', b ≠ blkIso (u - 1)) :
    ∀ u ∈ T', u ∈ B ↔ blkIso (u - 1) ∉ (act ++ (isoSet n T B).toList.map blkIso).toFinset := by
  intro u huT'
  obtain ⟨_, ⟨k2, hk2⟩, hule⟩ := dyadicL_even (hT (hT' huT'))
  have hu4 := hT'ge4 u huT'
  simp only [List.mem_toFinset, List.mem_append, List.mem_map, Finset.mem_toList]
  constructor
  · intro huB hmem
    rcases hmem with ha | ⟨x, hx, hxe⟩
    · exact hact_noIso _ ha u huT' rfl
    · have hxu : x = u - 1 := by have := congrArg (fun k => k.vs.head?) hxe; simp [blkIso] at this; exact this
      subst hxu
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u, huB, rfl⟩)))
  · intro hnot; by_contra hu_notB; apply hnot; right
    refine ⟨u - 1, Finset.mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    rintro (h1 | hT_m | ⟨v, hvB, hv_eq⟩)
    · omega
    · obtain ⟨_, ⟨k1, hk1⟩, _⟩ := dyadicL_even (hT hT_m); omega
    · have hv4 := hT'ge4 v (hBT' hvB)
      exact hu_notB ((show u = v by omega) ▸ hvB)
/- Case C: 2 ∈ T — Pattern 1 (S1) -/

lemma polyQ_caseC_S1 {n : ℕ} {T : Finset ℕ} (hT : T ⊆ dyadicL n) (h2T : 2 ∈ T) :
    let T' := T.erase 2
    let m' := T'.card
    let S1 := (validCanonFinset n T).filter fun ℬ => ∃ b ∈ ℬ, 2 ∈ b.intU ∧ 2 ∈ b.intV ∧ 1 ∈ b.uLabels
    ∑ ℬ ∈ S1, Polynomial.C (canonSign ℬ) * Polynomial.X ^ canonJ ℬ =
      Polynomial.C (m'.factorial : ℤ) * Polynomial.X ^ (n / 2 - (m' + 1)) *
        PowerSeries.coeff m' (hPS * a1PS) := by
  intro T' m' S1
  have hT'sub : T' ⊆ T := Finset.erase_subset 2 T
  have h2notT' : 2 ∉ T' := Finset.notMem_erase 2 T
  have hTcard : T.card = m' + 1 := (Finset.card_erase_add_one h2T).symm
  have hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t := fun t ht =>
    ⟨(dyadicL_even (hT ht)).1, (dyadicL_even (hT ht)).2.1⟩
  have hT'ge4 : ∀ t ∈ T', 4 ≤ t ∧ Even t ∧ t ≤ n := fun t ht => by
    obtain ⟨hne2, htT⟩ := Finset.mem_erase.mp ht
    obtain ⟨h2, ⟨k, hk⟩, hle⟩ := dyadicL_even (hT htT)
    exact ⟨by omega, ⟨k, hk⟩, hle⟩
  have hn_ge2 : 2 ≤ n := (dyadicL_even (hT h2T)).2.2
  have hT_perm : (2 :: T'.toList).Perm T.toList := by
    have hnd : (2 :: T'.toList).Nodup :=
      List.nodup_cons.mpr ⟨by simpa using h2notT', Finset.nodup_toList T'⟩
    rw [List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList T)]
    intro x; simp only [List.mem_cons, Finset.mem_toList, T', Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hx => hx ▸ h2T) And.right,
      fun hx => if h : x = 2 then Or.inl h else Or.inr ⟨h, hx⟩⟩
  let eB_fn : ∀ (b : ℕ) (B : Finset ℕ) (_ : B.card = b), Fin b ≃ B :=
    fun _ B hB => (B.equivFin.trans (finCongr hB)).symm
  let eR_fn : ∀ (b : ℕ) (B : Finset ℕ) (_ : B ⊆ T') (_ : B.card = b), Fin (m' - b) ≃ (T' \ B : Finset ℕ) :=
    fun _ B hBT hB =>
      ((T' \ B).equivFin.trans (finCongr (by rw [Finset.card_sdiff_of_subset hBT, hB]))).symm
  let buildL : ∀ (b : ℕ) (B : Finset ℕ) (hBT : B ⊆ T') (hB : B.card = b)
      (σ : Perm (Fin b)) (πR : Perm (Fin (m' - b))) (rs : Fin (3 + b) → ℕ), List Block :=
    fun b B hBT hB σ πR rs =>
      let eB := eB_fn b B hB
      let eR := eR_fn b B hBT hB
      let L_rest := List.ofFn fun j : Fin (m' - b) => (eR (πR j)).val
      let xs1 := sliceFin rs L_rest (Fin.castAdd b 0)
      let xs2 := sliceFin rs L_rest (Fin.castAdd b 1)
      let xs3 := sliceFin rs L_rest (Fin.castAdd b 2)
      let xsB : Fin b → List ℕ := fun i => sliceFin rs L_rest (Fin.natAdd 3 i)
      blkP1 xs1 xs2 xs3 ::
        (List.ofFn fun i : Fin b => blkB (eB i).val (xsB i) (eB (σ i)).val) ++
        (isoSet n T B).toList.map blkIso
  have hbuild_props : ∀ (b : ℕ) (B : Finset ℕ) (hBT : B ⊆ T') (hB : B.card = b)
      (σ : Perm (Fin b)) (πR : Perm (Fin (m' - b))) (rs : Fin (3 + b) → ℕ)
      (hrs : rs ∈ weakComp (3 + b) (m' - b)),
      let L := buildL b B hBT hB σ πR rs
      L.toFinset ∈ S1 ∧
      Polynomial.C (canonSign L.toFinset) * Polynomial.X ^ canonJ L.toFinset =
        Polynomial.X ^ (n / 2 - (m' + 1)) *
          (Polynomial.C ((-1 : ℤ) ^ rs (Fin.castAdd b 1)) *
            (if Even (rs (Fin.castAdd b 0) + rs (Fin.castAdd b 1) + rs (Fin.castAdd b 2))
              then Polynomial.X else 1)) *
          ∏ i : Fin b, wg (rs (Fin.natAdd 3 i) + 1) := by
    intro b B hBT hB σ πR rs hrs L
    let eB := eB_fn b B hB; let eR := eR_fn b B hBT hB
    let L_rest := List.ofFn fun j : Fin (m' - b) => (eR (πR j)).val
    let xs1 := sliceFin rs L_rest (Fin.castAdd b 0)
    let xs2 := sliceFin rs L_rest (Fin.castAdd b 1)
    let xs3 := sliceFin rs L_rest (Fin.castAdd b 2)
    let xsB : Fin b → List ℕ := fun i => sliceFin rs L_rest (Fin.natAdd 3 i)
    have hL_eq : L = blkP1 xs1 xs2 xs3 ::
        (List.ofFn fun i : Fin b => blkB (eB i).val (xsB i) (eB (σ i)).val) ++
        (isoSet n T B).toList.map blkIso := rfl
    have hLrest_len : L_rest.length = m' - b := by simp [L_rest]
    have hrs_sum : (∑ i, rs i) = L_rest.length := by rw [hLrest_len]; exact mem_weakComp.mp hrs
    have hflat_rest : (xs1 ++ xs2 ++ xs3) ++ (List.ofFn xsB).flatten = L_rest := by
      have h1 := sliceFin_flatten rs L_rest hrs_sum
      rw [list_ofFn_add, List.flatten_append] at h1
      simpa [xs1, xs2, xs3, xsB, List.ofFn_succ, List.append_assoc] using h1
    have hr1 : xs1.length = rs (Fin.castAdd b 0) := sliceFin_length rs L_rest hrs_sum _
    have hr2 : xs2.length = rs (Fin.castAdd b 1) := sliceFin_length rs L_rest hrs_sum _
    have hr3 : xs3.length = rs (Fin.castAdd b 2) := sliceFin_length rs L_rest hrs_sum _
    have hrB : ∀ i : Fin b, (xsB i).length = rs (Fin.natAdd 3 i) := fun i => sliceFin_length rs L_rest hrs_sum _
    have hLrest_perm : L_rest.Perm (T' \ B).toList := list_ofFn_perm_finset_toList eR πR
    have hLrest_nd : L_rest.Nodup := hLrest_perm.nodup_iff.mpr (Finset.nodup_toList _)
    have hsub_R : ∀ x, x ∈ xs1 ∨ x ∈ xs2 ∨ x ∈ xs3 ∨ (∃ i, x ∈ xsB i) → x ∈ T' \ B := by
      intro x hx; apply Finset.mem_toList.mp; apply hLrest_perm.subset; rw [← hflat_rest]
      rcases hx with h | h | h | ⟨i, h⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
      · exact List.mem_append_left _ (List.mem_append_right _ h)
      · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨xsB i, List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩)
    have hxs1_T : ∀ x ∈ xs1, x ∈ T ∧ 2 ≤ x := fun x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inl hx))).1; ⟨ht, (hTev x ht).1⟩
    have hxs2_T : ∀ x ∈ xs2, x ∈ T ∧ 2 ≤ x := fun x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inl hx)))).1; ⟨ht, (hTev x ht).1⟩
    have hxs3_T : ∀ x ∈ xs3, x ∈ T ∧ 2 ≤ x := fun x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inl hx))))).1; ⟨ht, (hTev x ht).1⟩
    have hxsB_T : ∀ i : Fin b, ∀ x ∈ xsB i, x ∈ T ∧ 2 ≤ x := fun i x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inr ⟨i, hx⟩))))).1; ⟨ht, (hTev x ht).1⟩
    have heB_T : ∀ i : Fin b, (eB i).val ∈ T ∧ 2 ≤ (eB i).val := fun i =>
      have ht := hT'sub (hBT (eB i).property); ⟨ht, (hTev _ ht).1⟩
    have hBT_T : B ⊆ T := hBT.trans hT'sub
    have hBge4 : ∀ u ∈ B, 4 ≤ u := fun u hu => (hT'ge4 u (hBT hu)).1
    have hL_nd : L.Nodup := by
      apply nodup_of_head_inj
      have hmap : L.map (fun blk => blk.vs.head?) =
          some 1 :: ((List.ofFn fun i : Fin b => some ((eB i).val - 1)) ++
            (isoSet n T B).toList.map some) := by
        rw [hL_eq]; simp [blkP1, blkB, blkIso, Function.comp_def, List.cons_append]
      rw [hmap, List.nodup_cons, List.nodup_append]
      refine ⟨?_, ?_, (Finset.nodup_toList _).map (fun _ _ h => Option.some.inj h), ?_⟩
      · intro hm; rw [List.mem_append, List.mem_ofFn, List.mem_map] at hm
        rcases hm with ⟨i, hi⟩ | ⟨x, hx, hxe⟩
        · simp only [Option.some.injEq] at hi; have := hBge4 _ (eB i).property; omega
        · simp only [Option.some.injEq] at hxe; subst hxe
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2 (Finset.mem_insert_self 1 _)
      · rw [List.nodup_ofFn]; intro i j hij; simp only [Option.some.injEq] at hij
        have hi := hBge4 _ (eB i).property; have hj := hBge4 _ (eB j).property
        exact eB.injective (Subtype.ext (by omega))
      · intro a ha c hc hac; subst hac
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hc
        simp only [Option.some.injEq] at hxe
        exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2
          (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(eB i).val, (eB i).property, hxe.symm⟩)))
    have hL_blk : ∀ blk ∈ L, blk.valid ∧ blk.splitOk T ∧ blk.isUV = true := by
      intro blk hblk; rw [hL_eq] at hblk
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_map] at hblk
      rcases hblk with rfl | ⟨i, rfl⟩ | ⟨x, hx, rfl⟩
      · have hp := blkP1_props h2T hxs1_T hxs2_T hxs3_T; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      · have hp := blkB_props (heB_T i) (heB_T (σ i)) (hxsB_T i); exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      · have hx1 : 0 < x := by
          have := (mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1).1; omega
        have hp := blkIso_props (T := T) hx1; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have hperm_Icc := isoSet_partition_perm hT hBT_T hBge4 (by omega)
    have hperm_TB : (2 :: (L_rest ++ List.ofFn fun i : Fin b => (eB (σ i)).val)).Perm T.toList :=
      (List.Perm.cons 2 ((hLrest_perm.append (list_ofFn_perm_finset_toList eB σ)).trans
        (perm_sdiff_union hBT))).trans hT_perm
    have hperm_TB_id : (2 :: (L_rest ++ List.ofFn fun i : Fin b => (eB i).val)).Perm T.toList :=
      (List.Perm.cons 2 ((hLrest_perm.append (by simpa using list_ofFn_perm_finset_toList eB 1)).trans
        (perm_sdiff_union hBT))).trans hT_perm
    have hflat_B_u := blkB_list_uLabels_perm b (fun i => (eB i).val) (fun i => (eB (σ i)).val) xsB
    have hflat_B_v := blkB_list_vLabels_perm b (fun i => (eB i).val) (fun i => (eB (σ i)).val) xsB
    have hL_uP : (L.flatMap Block.uLabels).Perm ((List.range n).map (· + 1)) := by
      have hp1 := blkP1_props h2T hxs1_T hxs2_T hxs3_T
      rw [hL_eq]
      simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, hp1.2.2.2.1, isoList_uLabels]
      have p_pre : (1 :: xs1 ++ xs2 ++ [2] ++ xs3).Perm (1 :: 2 :: (xs1 ++ xs2 ++ xs3)) := by
        apply List.Perm.cons
        simpa [List.append_assoc] using (List.perm_middle (a := 2) (l₁ := xs1 ++ xs2) (l₂ := xs3))
      have p1 : ((1 :: xs1 ++ xs2 ++ [2] ++ xs3) ++
          ((List.ofFn fun i : Fin b => blkB (eB i).val (xsB i) (eB (σ i)).val).flatMap Block.uLabels ++
          (isoSet n T B).toList)).Perm
          (([1] ++ (2 :: (L_rest ++ List.ofFn fun i : Fin b => (eB (σ i)).val)) ++
            (List.ofFn fun i : Fin b => (eB i).val - 1)) ++ (isoSet n T B).toList) := by
        simp only [← List.append_assoc]; apply List.Perm.append_right
        refine (p_pre.append hflat_B_u).trans ?_
        rw [← hflat_rest]; simp only [List.cons_append]
        apply List.Perm.cons; apply List.Perm.cons
        have q1 : ((List.ofFn fun i : Fin b => (eB i).val - 1) ++ ((List.ofFn xsB).flatten ++
            List.ofFn fun i : Fin b => (eB (σ i)).val)).Perm
            (((List.ofFn xsB).flatten ++ List.ofFn fun i : Fin b => (eB (σ i)).val) ++
              (List.ofFn fun i : Fin b => (eB i).val - 1)) := List.perm_append_comm
        simpa [List.append_assoc] using q1.append_left (xs1 ++ xs2 ++ xs3)
      have p2 : (([1] ++ (2 :: (L_rest ++ List.ofFn fun i : Fin b => (eB (σ i)).val)) ++
            (List.ofFn fun i : Fin b => (eB i).val - 1)) ++ (isoSet n T B).toList).Perm
          (({1} : Finset ℕ).toList ++ T.toList ++ (B.image (· - 1)).toList ++ (isoSet n T B).toList) := by
        rw [show ([1] : List ℕ) = ({1} : Finset ℕ).toList by simp]
        exact (((List.Perm.refl _).append hperm_TB).append
          (by simpa using perm_image_sub_one hBge4 eB 1)).append (List.Perm.refl _)
      exact (p1.trans p2).trans hperm_Icc
    have hL_vP : (L.flatMap Block.vLabels).Perm ((List.range n).map (· + 1)) := by
      have hp1 := blkP1_props h2T hxs1_T hxs2_T hxs3_T
      rw [hL_eq]
      simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, hp1.2.2.2.2.1, isoList_vLabels]
      have p_pre : (xs1 ++ [2] ++ xs2 ++ xs3 ++ [1]).Perm (1 :: 2 :: (xs1 ++ xs2 ++ xs3)) := by
        have q1 : (xs1 ++ [2] ++ xs2 ++ xs3 ++ [1]).Perm (1 :: (xs1 ++ [2] ++ xs2 ++ xs3)) :=
          List.perm_append_comm (l₁ := xs1 ++ [2] ++ xs2 ++ xs3) (l₂ := [1])
        refine q1.trans (List.Perm.cons 1 ?_)
        simp [List.append_assoc]
      have p1 : ((xs1 ++ [2] ++ xs2 ++ xs3 ++ [1]) ++
          ((List.ofFn fun i : Fin b => blkB (eB i).val (xsB i) (eB (σ i)).val).flatMap Block.vLabels ++
          (isoSet n T B).toList)).Perm
          (([1] ++ (2 :: (L_rest ++ List.ofFn fun i : Fin b => (eB i).val)) ++
            (List.ofFn fun i : Fin b => (eB (σ i)).val - 1)) ++ (isoSet n T B).toList) := by
        simp only [← List.append_assoc]; apply List.Perm.append_right
        refine (p_pre.append hflat_B_v).trans ?_
        rw [← hflat_rest]; simp only [List.cons_append]
        apply List.Perm.cons; apply List.Perm.cons
        have q1 : ((List.ofFn fun i : Fin b => (eB i).val) ++ (List.ofFn xsB).flatten).Perm
            ((List.ofFn xsB).flatten ++ List.ofFn fun i : Fin b => (eB i).val) := List.perm_append_comm
        simpa [List.append_assoc] using (q1.append_right _).append_left (xs1 ++ xs2 ++ xs3)
      have p2 : (([1] ++ (2 :: (L_rest ++ List.ofFn fun i : Fin b => (eB i).val)) ++
            (List.ofFn fun i : Fin b => (eB (σ i)).val - 1)) ++ (isoSet n T B).toList).Perm
          (({1} : Finset ℕ).toList ++ T.toList ++ (B.image (· - 1)).toList ++ (isoSet n T B).toList) := by
        rw [show ([1] : List ℕ) = ({1} : Finset ℕ).toList by simp]
        exact (((List.Perm.refl _).append hperm_TB_id).append
          (perm_image_sub_one hBge4 eB σ)).append (List.Perm.refl _)
      exact (p1.trans p2).trans hperm_Icc
    have hL_iU : (L.flatMap Block.intU).toFinset = T := by
      have hp : (L.flatMap Block.intU).Perm T.toList := by
        rw [hL_eq]
        simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
          (blkP1_props h2T hxs1_T hxs2_T hxs3_T).2.2.2.2.2.1, isoList_intU, List.append_nil]
        have q0 : (xs1 ++ xs2 ++ [2] ++ xs3).Perm (2 :: (xs1 ++ xs2 ++ xs3)) := by
          simpa [List.append_assoc] using (List.perm_middle (a := 2) (l₁ := xs1 ++ xs2) (l₂ := xs3))
        refine (q0.append (blkB_list_intU_perm b _ _ xsB heB_T (fun i => heB_T (σ i)) hxsB_T)).trans ?_
        simp only [List.cons_append, ← List.append_assoc, hflat_rest]; exact hperm_TB
      ext x; simp only [List.mem_toFinset, hp.mem_iff, Finset.mem_toList]
    have hL_iV : (L.flatMap Block.intV).toFinset = T := by
      have hp : (L.flatMap Block.intV).Perm T.toList := by
        rw [hL_eq]
        simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
          (blkP1_props h2T hxs1_T hxs2_T hxs3_T).2.2.2.2.2.2, isoList_intV, List.append_nil]
        have q0 : (xs1 ++ [2] ++ xs2 ++ xs3).Perm (2 :: (xs1 ++ xs2 ++ xs3)) := by
          simp [List.append_assoc]
        refine (q0.append (blkB_list_intV_perm b _ _ xsB heB_T (fun i => heB_T (σ i)) hxsB_T)).trans ?_
        simp only [List.cons_append]
        apply List.Perm.trans (List.Perm.cons 2 ?_) hperm_TB_id
        rw [← hflat_rest]
        simpa [List.append_assoc] using (List.perm_append_comm
          (l₁ := List.ofFn fun i : Fin b => (eB i).val) (l₂ := (List.ofFn xsB).flatten)).append_left (xs1 ++ xs2 ++ xs3)
      ext x; simp only [List.mem_toFinset, hp.mem_iff, Finset.mem_toList]
    have hvc := validCanon_of_list hL_nd hL_blk hL_uP hL_vP hL_iU hL_iV
    have hS1_mem : L.toFinset ∈ S1 := by
      refine mem_filter.mpr ⟨(mem_validCanonFinset_iff hT).mpr hvc.1,
        blkP1 xs1 xs2 xs3, List.mem_toFinset.mpr (by rw [hL_eq]; simp), ?_, ?_, ?_⟩
      · rw [(blkP1_props h2T hxs1_T hxs2_T hxs3_T).2.2.2.2.2.1]; simp
      · rw [(blkP1_props h2T hxs1_T hxs2_T hxs3_T).2.2.2.2.2.2]; simp
      · rw [(blkP1_props h2T hxs1_T hxs2_T hxs3_T).2.2.2.1]; simp
    refine ⟨hS1_mem, ?_⟩
    rw [hvc.2.1, hvc.2.2]
    -- Permutation π = cyclePerm 0 (xs1 ++ [2] ++ xs3) * swapList B
    have hxs1_bnd : ∀ x ∈ xs1, 1 ≤ x ∧ x ≤ n := fun x hx => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inl hx))).1; omega
    have hxs2_bnd : ∀ x ∈ xs2, 1 ≤ x ∧ x ≤ n := fun x hx => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inl hx)))).1; omega
    have hxs3_bnd : ∀ x ∈ xs3, 1 ≤ x ∧ x ≤ n := fun x hx => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inl hx))))).1; omega
    have hcyc_list_bnd : ∀ x ∈ xs1 ++ [2] ++ xs3, 1 ≤ x ∧ x ≤ n := fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (h | rfl) | h; exact hxs1_bnd x h; omega; exact hxs3_bnd x h
    have hB_bnd : ∀ u ∈ B.toList, 2 ≤ u ∧ u ≤ n := fun u hu => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 u (hBT (Finset.mem_toList.mp hu)); omega
    have hB_ev : ∀ u ∈ B.toList, Even u := fun u hu => (hT'ge4 u (hBT (Finset.mem_toList.mp hu))).2.1
    have hnd_all : ((xs1 ++ xs2 ++ xs3) ++ (List.ofFn xsB).flatten).Nodup := hflat_rest ▸ hLrest_nd
    have hnd_123 : (xs1 ++ xs2 ++ xs3).Nodup := (List.nodup_append.mp hnd_all).1
    have hcyc_nd : ((⟨0, by omega⟩ : Fin n) :: listToFin (xs1 ++ [2] ++ xs3) hcyc_list_bnd).Nodup := by
      have h13_nd : (xs1 ++ [2] ++ xs3).Nodup := by
        have h13_sub : List.Sublist (xs1 ++ xs3) (xs1 ++ xs2 ++ xs3) := by
          rw [List.append_assoc]; exact (List.Sublist.refl xs1).append (List.sublist_append_right xs2 xs3)
        have h13 := hnd_123.sublist h13_sub
        rw [List.nodup_append] at h13 ⊢
        refine ⟨List.nodup_append.mpr ⟨h13.1, List.nodup_singleton 2, fun x hx y hy hxy => ?_⟩, h13.2.1, ?_⟩
        · rw [List.mem_singleton] at hy; subst hy; subst hxy
          exact h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inl hx))).1
        · intro x hx y hy hxy; subst hxy
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx1 | rfl
          · exact h13.2.2 x hx1 x hy rfl
          · exact h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inr (Or.inr (Or.inl hy))))).1
      rw [List.nodup_cons]; refine ⟨?_, listToFin_nodup _ _ h13_nd⟩
      rw [mem_listToFin_iff]; simp only [List.mem_append, List.mem_singleton]
      rintro ((h | h) | h)
      · have := (hT'ge4 1 (Finset.mem_sdiff.mp (hsub_R 1 (Or.inl h))).1).1; omega
      · omega
      · have := (hT'ge4 1 (Finset.mem_sdiff.mp (hsub_R 1 (Or.inr (Or.inr (Or.inl h))))).1).1; omega
    let π : Perm (Fin n) :=
      cyclePerm ⟨0, by omega⟩ (listToFin (xs1 ++ [2] ++ xs3) hcyc_list_bnd) * swapList B.toList hB_bnd
    have hπ_sign : (π.sign : ℤ) =
        (-1 : ℤ) ^ (rs (Fin.castAdd b 0) + 1 + rs (Fin.castAdd b 2) + b) := by
      simp only [π, map_mul, Units.val_mul, cyclePerm_sign _ _ hcyc_nd, listToFin_length,
        List.length_append, List.length_singleton, hr1, hr3, swapList_sign, Finset.length_toList, hB, pow_add]
    have hsw_fix : ∀ x (hx : 1 ≤ x ∧ x ≤ n), x ∉ B → x + 1 ∉ B →
        swapList B.toList hB_bnd ⟨x - 1, by omega⟩ = ⟨x - 1, by omega⟩ := fun x hx h1 h2 =>
      swapList_apply_outside B.toList hB_bnd
        (by simpa [show x - 1 + 1 = x by omega] using h1)
        (by simpa [show x - 1 + 2 = x + 1 by omega] using h2)
    have hcyc_fix : ∀ y : Fin n, y.val ≠ 0 → y.val + 1 ∉ xs1 ++ [2] ++ xs3 →
        cyclePerm ⟨0, by omega⟩ (listToFin (xs1 ++ [2] ++ xs3) hcyc_list_bnd) y = y := fun y h0 hm =>
      cyclePerm_apply_outside _ _ (fun h => h0 (congrArg Fin.val h)) (by rwa [mem_listToFin_iff])
    have hnotB_of_R : ∀ x, x ∈ T' \ B → x ∉ B ∧ x + 1 ∉ B := fun x hx =>
      ⟨(Finset.mem_sdiff.mp hx).2, fun hm => by
        obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 x (Finset.mem_sdiff.mp hx).1
        obtain ⟨_, ⟨k2, _⟩, _⟩ := hT'ge4 (x + 1) (hBT hm); omega⟩
    have hπ_match : ∀ blk ∈ L, ∀ i (hi : i < blk.uLabels.length),
        ∃ (hv : i < blk.vLabels.length) (hlt : blk.uLabels[i]'hi - 1 < n),
          (π ⟨blk.uLabels[i]'hi - 1, hlt⟩).val + 1 = blk.vLabels[i]'hv := by
      intro blk hblk; rw [hL_eq] at hblk
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_map] at hblk
      rcases hblk with rfl | ⟨j, rfl⟩ | ⟨x, hx, rfl⟩
      · have hp1 := blkP1_props h2T hxs1_T hxs2_T hxs3_T
        have hcs := listPermMatch_cycle_split (π := π) hn_ge2 hxs1_bnd hxs3_bnd hcyc_list_bnd hcyc_nd
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm
            · have hnb : (1 : ℕ) ∉ B := fun h => by have := hBge4 1 h; omega
              have hnbp : (2 : ℕ) ∉ B := fun h => by have := hBge4 2 h; omega
              simp only [π, Perm.mul_apply, hsw_fix 1 (by omega) hnb hnbp]
            · obtain ⟨hnb, hnbp⟩ := hnotB_of_R x (hsub_R x (Or.inl hm))
              simp only [π, Perm.mul_apply, hsw_fix x (hxs1_bnd x hm) hnb hnbp])
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm
            · have hnb : (2 : ℕ) ∉ B := fun h => by have := hBge4 2 h; omega
              have hnbp : (3 : ℕ) ∉ B := fun h => by have := hBge4 3 h; omega
              simp only [π, Perm.mul_apply, hsw_fix 2 (by omega) hnb hnbp]
            · obtain ⟨hnb, hnbp⟩ := hnotB_of_R x (hsub_R x (Or.inr (Or.inr (Or.inl hm))))
              simp only [π, Perm.mul_apply, hsw_fix x (hxs3_bnd x hm) hnb hnbp])
        have hfix2 : ListPermMatch π xs2 xs2 := listPermMatch_fixed hxs2_bnd fun x hx => by
          obtain ⟨hnb, hnbp⟩ := hnotB_of_R x (hsub_R x (Or.inr (Or.inl hx)))
          simp only [π, Perm.mul_apply, hsw_fix x (hxs2_bnd x hx) hnb hnbp]
          apply hcyc_fix _ (by have := (hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inl hx)))).1).1; dsimp; omega)
          dsimp; rw [show x - 1 + 1 = x by have := (hxs2_bnd x hx).1; omega]
          simp only [List.mem_append, List.mem_singleton]
          rintro ((h1 | rfl) | h3)
          · exact (List.nodup_append.mp (List.nodup_append.mp hnd_123).1).2.2 x h1 x hx rfl
          · exact h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inr (Or.inl hx)))).1
          · exact (List.nodup_append.mp hnd_123).2.2 x (List.mem_append_right _ hx) x h3 rfl
        have hu_eq : (blkP1 xs1 xs2 xs3).uLabels = (([1] ++ xs1) ++ xs2) ++ ([2] ++ xs3) := by
          rw [hp1.2.2.2.1]; simp [List.append_assoc]
        have hv_eq : (blkP1 xs1 xs2 xs3).vLabels = ((xs1 ++ [2]) ++ xs2) ++ (xs3 ++ [1]) := by
          rw [hp1.2.2.2.2.1]; simp [List.append_assoc]
        exact listPermMatch_to_block hu_eq hv_eq (listPermMatch_append (listPermMatch_append hcs.1 hfix2) hcs.2)
      · have hj1 := hT'ge4 _ (hBT (eB j).property); have hj2 := hT'ge4 _ (hBT (eB (σ j)).property)
        apply perm_match_blkB (u := (eB j).val) (v := (eB (σ j)).val) (xs := xsB j)
          ⟨by omega, hj1.2.2⟩ ⟨by omega, hj2.2.2⟩
          (fun x hx => by obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inr ⟨j, hx⟩))))).1; exact ⟨by omega, h2⟩)
        · have hsw := (swapList_apply_mem B.toList hB_bnd (Finset.nodup_toList B) hB_ev
            (Finset.mem_toList.mpr (eB j).property)).1
          simp only [π, Perm.mul_apply]; rw [hsw]
          apply hcyc_fix _ (by dsimp; omega)
          dsimp; rw [show (eB j).val - 1 + 1 = (eB j).val by omega]
          simp only [List.mem_append, List.mem_singleton]
          rintro ((h1 | h2) | h3)
          · exact (Finset.mem_sdiff.mp (hsub_R _ (Or.inl h1))).2 (eB j).property
          · omega
          · exact (Finset.mem_sdiff.mp (hsub_R _ (Or.inr (Or.inr (Or.inl h3))))).2 (eB j).property
        · have hsw := (swapList_apply_mem B.toList hB_bnd (Finset.nodup_toList B) hB_ev
            (Finset.mem_toList.mpr (eB (σ j)).property)).2
          simp only [π, Perm.mul_apply]; rw [hsw]
          apply hcyc_fix _ (by dsimp; omega)
          dsimp; simp only [List.mem_append, List.mem_singleton]
          rintro ((h1 | h2) | h3)
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (Finset.mem_sdiff.mp (hsub_R _ (Or.inl h1))).1
            obtain ⟨_, ⟨k2, _⟩, _⟩ := hj2; omega
          · omega
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (Finset.mem_sdiff.mp (hsub_R _ (Or.inr (Or.inr (Or.inl h3))))).1
            obtain ⟨_, ⟨k2, _⟩, _⟩ := hj2; omega
        · intro x hx
          have hxr := hsub_R x (Or.inr (Or.inr (Or.inr ⟨j, hx⟩)))
          obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp hxr).1
          obtain ⟨hnb, hnbp⟩ := hnotB_of_R x hxr
          simp only [π, Perm.mul_apply, hsw_fix x ⟨by omega, h2⟩ hnb hnbp]
          apply hcyc_fix _ (by dsimp; omega)
          dsimp; rw [show x - 1 + 1 = x by omega]
          have hmemB : x ∈ (List.ofFn xsB).flatten := List.mem_flatten.mpr ⟨xsB j, List.mem_ofFn.mpr ⟨j, rfl⟩, hx⟩
          simp only [List.mem_append, List.mem_singleton]
          rintro ((hm | rfl) | hm)
          · exact (List.nodup_append.mp hnd_all).2.2 x (List.mem_append_left _ (List.mem_append_left _ hm)) x hmemB rfl
          · omega
          · exact (List.nodup_append.mp hnd_all).2.2 x (List.mem_append_right _ hm) x hmemB rfl
      · have hxiso := Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)
        have hxIcc := mem_Icc.mp hxiso.1
        apply perm_match_blkIso hxIcc.1 hxIcc.2
        have hnb : x ∉ B := fun hm => hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hBT_T hm)))
        have hnbp : x + 1 ∉ B := fun hm => hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x + 1, hm, by omega⟩)))
        simp only [π, Perm.mul_apply, hsw_fix x hxIcc hnb hnbp]
        apply hcyc_fix _ (fun h0 => hxiso.2 (by dsimp at h0; rw [show x = 1 by omega]; exact Finset.mem_insert_self 1 _))
        dsimp; rw [show x - 1 + 1 = x by omega]
        simp only [List.mem_append, List.mem_singleton]
        rintro ((h1 | rfl) | h3)
        · exact hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs1_T x h1).1))
        · exact hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h2T))
        · exact hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs3_T x h3).1))
    have hsign_uv : listSign (L.flatMap Block.uLabels) * listSign (L.flatMap Block.vLabels) =
        (-1 : ℤ) ^ (rs (Fin.castAdd b 0) + 1 + rs (Fin.castAdd b 2) + b) := by
      rw [← hπ_sign]
      apply listSign_mul_eq_perm_sign hL_uP hL_vP π
      intro i hi
      have hlen_u : (L.flatMap Block.uLabels).length = n := by simpa using hL_uP.length_eq
      obtain ⟨hv, hlt, heq⟩ := perm_matches_flatMap
        (fun blk hblk => (Block.uLabels_length_of_isUV (hL_blk blk hblk).2.2).1)
        hπ_match i (by omega)
      exact ⟨by omega, hv, hlt, heq⟩
    have hP1_act := by
      have ha := blkP1_hSum_revSign hTev h2T hxs1_T hxs2_T hxs3_T
      rw [hr1, hr2, hr3] at ha; exact ha
    have hB_act : ∀ i : Fin b,
        (blkB (eB i).val (xsB i) (eB (σ i)).val).hSum % 2 = (rs (Fin.natAdd 3 i) + 1) % 2 ∧
        (revSign (blkB (eB i).val (xsB i) (eB (σ i)).val) = -1 ↔ Odd (rs (Fin.natAdd 3 i) + 1)) :=
      fun i => hrB i ▸ blkB_hSum_revSign hTev (heB_T i) (heB_T (σ i)) (hxsB_T i)
    have hpow_hSum : (-1 : ℤ) ^ (L.map Block.hSum).sum =
        (-1 : ℤ) ^ (rs (Fin.castAdd b 0) + rs (Fin.castAdd b 1) + rs (Fin.castAdd b 2) + 1) *
          ∏ i : Fin b, (-1 : ℤ) ^ (rs (Fin.natAdd 3 i) + 1) := by
      rw [hL_eq]
      simp only [List.cons_append, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, isoList_hSum, add_zero, List.map_ofFn, Function.comp_def, List.sum_ofFn]
      rw [pow_add, neg_one_pow_add_mod _ _ hP1_act.1, ← Finset.prod_pow_eq_pow_sum]
      congr 1; exact Finset.prod_congr rfl fun i _ => neg_one_pow_add_mod _ _ (hB_act i).1
    have hevenSign_eq : evenSign L =
        (-1 : ℤ) ^ rs (Fin.castAdd b 1) * ∏ i : Fin b, (-1 : ℤ) ^ (rs (Fin.natAdd 3 i)) := by
      unfold evenSign; rw [hsign_uv, hpow_hSum, pow_add]
      have hpb : (-1 : ℤ) ^ b * ∏ i : Fin b, (-1 : ℤ) ^ (rs (Fin.natAdd 3 i) + 1) =
          ∏ i : Fin b, (-1 : ℤ) ^ (rs (Fin.natAdd 3 i)) := by
        rw [show (-1 : ℤ) ^ b = ∏ _i : Fin b, (-1 : ℤ) by simp, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [pow_succ]; ring
      have hpar : (-1 : ℤ) ^ (rs (Fin.castAdd b 0) + 1 + rs (Fin.castAdd b 2)) *
          (-1 : ℤ) ^ (rs (Fin.castAdd b 0) + rs (Fin.castAdd b 1) + rs (Fin.castAdd b 2) + 1) =
          (-1 : ℤ) ^ rs (Fin.castAdd b 1) := by
        rw [← pow_add]; apply neg_one_pow_add_mod; omega
      calc (-1 : ℤ) ^ (rs (Fin.castAdd b 0) + 1 + rs (Fin.castAdd b 2)) * (-1 : ℤ) ^ b *
            ((-1 : ℤ) ^ (rs (Fin.castAdd b 0) + rs (Fin.castAdd b 1) + rs (Fin.castAdd b 2) + 1) *
              ∏ i : Fin b, (-1 : ℤ) ^ (rs (Fin.natAdd 3 i) + 1))
          = ((-1 : ℤ) ^ (rs (Fin.castAdd b 0) + 1 + rs (Fin.castAdd b 2)) *
              (-1 : ℤ) ^ (rs (Fin.castAdd b 0) + rs (Fin.castAdd b 1) + rs (Fin.castAdd b 2) + 1)) *
            ((-1 : ℤ) ^ b * ∏ i : Fin b, (-1 : ℤ) ^ (rs (Fin.natAdd 3 i) + 1)) := by ring
        _ = _ := by rw [hpar, hpb]
    have hJ_eq : (L.filter fun blk => decide (revSign blk = -1)).length =
        (n / 2 - (m' + 1)) +
          (if Even (rs (Fin.castAdd b 0) + rs (Fin.castAdd b 1) + rs (Fin.castAdd b 2)) then 1 else 0) +
          ∑ i : Fin b, (if Odd (rs (Fin.natAdd 3 i) + 1) then 1 else 0) := by
      have hB_filt := filter_revSign_ofFn_length b
        (fun i => blkB (eB i).val (xsB i) (eB (σ i)).val)
        (fun i => Odd (rs (Fin.natAdd 3 i) + 1)) (fun i => (hB_act i).2)
      have hiso_c : (((isoSet n T B).toList.map blkIso).filter fun blk => decide (revSign blk = -1)).length =
          n / 2 - (m' + 1) := by rw [isoList_revSign_card hT hBT_T, hTcard]
      rw [hL_eq, List.cons_append, List.filter_cons]
      by_cases he : Even (rs (Fin.castAdd b 0) + rs (Fin.castAdd b 1) + rs (Fin.castAdd b 2))
      · simp only [he, hP1_act.2.mpr he, decide_true, ↓reduceIte, List.length_cons,
          List.filter_append, List.length_append, hiso_c, hB_filt]; omega
      · simp only [he, mt hP1_act.2.mp he, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_append, List.length_append, hiso_c, hB_filt]; omega
    rw [hevenSign_eq, hJ_eq, pow_add, pow_add, ← Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
      ← Finset.prod_congr rfl fun i _ => wg_succ_eq_C_mul_X_pow (rs (Fin.natAdd 3 i)),
      Finset.prod_mul_distrib]
    split_ifs <;> simp <;> ring
  -- Bijection onto S1
  let fiberS1 (b : ℕ) : Finset (Σ B : Finset ℕ, Perm (Fin b) × Perm (Fin (m' - b)) × (Fin (3 + b) → ℕ)) :=
    (T'.powersetCard b).sigma fun _ =>
      (univ : Finset (Perm (Fin b))) ×ˢ (univ : Finset (Perm (Fin (m' - b)))) ×ˢ weakComp (3 + b) (m' - b)
  let paramS1 := (range (m' + 1)).sigma fiberS1
  let toCanon : (p : Σ b : ℕ, Σ B : Finset ℕ, Perm (Fin b) × Perm (Fin (m' - b)) × (Fin (3 + b) → ℕ)) →
      Finset Block := fun p =>
    if h : p.2.1 ⊆ T' ∧ p.2.1.card = p.1 then
      (buildL p.1 p.2.1 h.1 h.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2).toFinset
    else ∅
  have hsum_bij :
      ∑ ℬ ∈ S1, Polynomial.C (canonSign ℬ) * Polynomial.X ^ canonJ ℬ =
      ∑ p ∈ paramS1,
        Polynomial.X ^ (n / 2 - (m' + 1)) *
          (Polynomial.C ((-1 : ℤ) ^ p.2.2.2.2 (Fin.castAdd p.1 1)) *
            (if Even (p.2.2.2.2 (Fin.castAdd p.1 0) + p.2.2.2.2 (Fin.castAdd p.1 1) +
                p.2.2.2.2 (Fin.castAdd p.1 2)) then Polynomial.X else 1)) *
          ∏ i : Fin p.1, wg (p.2.2.2.2 (Fin.natAdd 3 i) + 1) := by
    symm
    refine Finset.sum_bij (fun p _ => toCanon p) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hfib⟩ := mem_sigma.mp hp; obtain ⟨hBpc, hrest⟩ := mem_sigma.mp hfib
      obtain ⟨hBT, hBcard⟩ := mem_powersetCard.mp hBpc
      have hrs := (mem_product.mp (mem_product.mp hrest).2).2
      simp only [toCanon, dif_pos (And.intro hBT hBcard)]
      exact (hbuild_props p.1 p.2.1 hBT hBcard p.2.2.1 p.2.2.2.1 p.2.2.2.2 hrs).1
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨_, hfib1⟩ := mem_sigma.mp hp1; obtain ⟨hBpc1, hrest1⟩ := mem_sigma.mp hfib1
      obtain ⟨hBT1, hBcard1⟩ := mem_powersetCard.mp hBpc1
      have hrs1 := (mem_product.mp (mem_product.mp hrest1).2).2
      obtain ⟨_, hfib2⟩ := mem_sigma.mp hp2; obtain ⟨hBpc2, hrest2⟩ := mem_sigma.mp hfib2
      obtain ⟨hBT2, hBcard2⟩ := mem_powersetCard.mp hBpc2
      have hrs2 := (mem_product.mp (mem_product.mp hrest2).2).2
      simp only [toCanon, dif_pos (And.intro hBT1 hBcard1), dif_pos (And.intro hBT2 hBcard2)] at heq
      have hB_char : ∀ (b : ℕ) (B : Finset ℕ) (hBT : B ⊆ T') (hB : B.card = b)
          (σ : Perm (Fin b)) (πR : Perm (Fin (m' - b))) (rs : Fin (3 + b) → ℕ)
          (u : ℕ), u ∈ T' →
          (u ∈ B ↔ blkIso (u - 1) ∉ (buildL b B hBT hB σ πR rs).toFinset) := by
        intro b B hBT hB σ πR rs u huT'
        exact mem_B_iff_not_mem_blkIso hT hT'sub hBT (fun v hv => (hT'ge4 v hv).1) (fun blk hblk v hv he => by
          simp only [List.mem_cons, List.mem_ofFn] at hblk
          rcases hblk with rfl | ⟨i, rfl⟩
          · have hlen := congrArg (fun k => k.vs.length) he
            simp [blkP1, blkIso, dupList_length] at hlen; omega
          · have hlen := congrArg (fun k => k.vs.length) he
            simp [blkB, blkIso, dupList_length] at hlen) u huT'
      have hBeq : p1.2.1 = p2.2.1 := by
        ext u; by_cases huT' : u ∈ T'
        · rw [hB_char _ _ hBT1 hBcard1 _ _ _ u huT', hB_char _ _ hBT2 hBcard2 _ _ _ u huT', heq]
        · exact ⟨fun h => (huT' (hBT1 h)).elim, fun h => (huT' (hBT2 h)).elim⟩
      have hbeq : p1.1 = p2.1 := by rw [← hBcard1, ← hBcard2, hBeq]
      rcases p1 with ⟨b1, B1, σ1, πR1, rs1⟩; rcases p2 with ⟨b2, B2, σ2, πR2, rs2⟩
      dsimp only at hbeq hBeq hBT1 hBcard1 hBT2 hBcard2 hrs1 hrs2 heq
      subst hbeq; subst hBeq
      let eB := eB_fn b1 B1 hBcard1; let eR := eR_fn b1 B1 hBT1 hBcard1
      let L1 := List.ofFn fun j : Fin (m' - b1) => (eR (πR1 j)).val
      let L2 := List.ofFn fun j : Fin (m' - b1) => (eR (πR2 j)).val
      have h2not_L : ∀ (πR : Perm (Fin (m' - b1))) (rs : Fin (3 + b1) → ℕ)
          (hrs : rs ∈ weakComp (3 + b1) (m' - b1)) (k : Fin (3 + b1)),
          2 ∉ sliceFin rs (List.ofFn fun j : Fin (m' - b1) => (eR (πR j)).val) k := by
        intro πR rs hrs k h2m
        have hfl := sliceFin_flatten rs (List.ofFn fun j : Fin (m' - b1) => (eR (πR j)).val)
          (by simp; exact mem_weakComp.mp hrs)
        have hm : 2 ∈ List.ofFn fun j : Fin (m' - b1) => (eR (πR j)).val := by
          rw [← hfl]; exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, h2m⟩
        obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
        exact h2notT' (hj ▸ (Finset.mem_sdiff.mp (eR (πR j)).property).1)
      have hP1_eq : sliceFin rs1 L1 (Fin.castAdd b1 0) = sliceFin rs2 L2 (Fin.castAdd b1 0) ∧
          sliceFin rs1 L1 (Fin.castAdd b1 1) = sliceFin rs2 L2 (Fin.castAdd b1 1) ∧
          sliceFin rs1 L1 (Fin.castAdd b1 2) = sliceFin rs2 L2 (Fin.castAdd b1 2) := by
        have hmem : blkP1 (sliceFin rs1 L1 (Fin.castAdd b1 0)) (sliceFin rs1 L1 (Fin.castAdd b1 1))
            (sliceFin rs1 L1 (Fin.castAdd b1 2)) ∈ (buildL b1 B1 hBT1 hBcard1 σ2 πR2 rs2).toFinset := by
          rw [← heq]; exact List.mem_toFinset.mpr (List.mem_append_left _ List.mem_cons_self)
        simp only [buildL, List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append,
          List.mem_ofFn, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with h1 | ⟨i, hi⟩ | ⟨x, _, hxe⟩
        · exact blkP1_inj (h2not_L πR1 rs1 hrs1 _) (h2not_L πR1 rs1 hrs1 _)
            (h2not_L πR2 rs2 hrs2 _) (h2not_L πR2 rs2 hrs2 _) h1
        · have hhd := congrArg (fun k => k.vs.head?) hi
          simp [blkP1, blkB, List.cons_append, List.nil_append] at hhd
          have h4 : 4 ≤ (eB_fn b1 B1 hBcard1 i).val := (hT'ge4 _ (hBT1 (eB i).property)).1; omega
        · have hlen := congrArg (fun k => k.vs.length) hxe
          simp [blkP1, blkIso, dupList_length] at hlen; omega
      have hB_eq : ∀ i : Fin b1,
          sliceFin rs1 L1 (Fin.natAdd 3 i) = sliceFin rs2 L2 (Fin.natAdd 3 i) ∧ σ1 i = σ2 i := by
        intro i
        have hmem : blkB (eB i).val (sliceFin rs1 L1 (Fin.natAdd 3 i)) (eB (σ1 i)).val ∈
            (buildL b1 B1 hBT1 hBcard1 σ2 πR2 rs2).toFinset := by
          rw [← heq]
          exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
        simp only [buildL, List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append,
          List.mem_ofFn, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with h1 | ⟨j, hj⟩ | ⟨x, _, hxe⟩
        · have hhd := congrArg (fun k => k.vs.head?) h1
          simp [blkP1, blkB, List.cons_append, List.nil_append] at hhd
          have := (hT'ge4 _ (hBT1 (eB i).property)).1; omega
        · obtain ⟨hu, hxs, hv⟩ := blkB_inj hj
          have hij : j = i := eB.injective (Subtype.ext hu); subst hij
          exact ⟨hxs.symm, eB.injective (Subtype.ext hv.symm)⟩
        · have := congrArg (fun k => k.vs.length) hxe; simp [blkIso, blkB, dupList_length] at this
      have hσ_eq : σ1 = σ2 := by ext i; exact congrArg Fin.val (hB_eq i).2
      have hslice_eq : sliceFin rs1 L1 = sliceFin rs2 L2 := by
        funext k; refine Fin.addCases (fun i => ?_) (fun j => (hB_eq j).1) k
        fin_cases i; exact hP1_eq.1; exact hP1_eq.2.1; exact hP1_eq.2.2
      have hrs_eq : rs1 = rs2 := by
        funext k
        have h1 := sliceFin_length rs1 L1 (by simp [L1]; exact mem_weakComp.mp hrs1) k
        have h2 := sliceFin_length rs2 L2 (by simp [L2]; exact mem_weakComp.mp hrs2) k
        rw [← h1, ← h2, hslice_eq]
      have hL_eq : L1 = L2 := by
        have h1 := sliceFin_flatten rs1 L1 (by simp [L1]; exact mem_weakComp.mp hrs1)
        have h2 := sliceFin_flatten rs2 L2 (by simp [L2]; exact mem_weakComp.mp hrs2)
        rw [← h1, ← h2, hslice_eq]
      have hπR_eq : πR1 = πR2 := by
        ext j; exact congrArg Fin.val (eR.injective (Subtype.ext (congrFun (List.ofFn_inj.mp hL_eq) j)))
      subst hσ_eq; subst hrs_eq; subst hπR_eq; rfl
    · -- Surjectivity onto S1
      intro ℬ hℬ
      obtain ⟨hℬ_vc, bP, hbP_mem, h2U_bP, h2V_bP, h1U_bP⟩ := mem_filter.mp hℬ
      have hVC := (mem_validCanonFinset_iff hT).mp hℬ_vc
      have hndU : (ℬ.toList.flatMap Block.uLabels).Nodup :=
        hVC.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
      have hndV : (ℬ.toList.flatMap Block.vLabels).Nodup :=
        hVC.2.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
      have hbP_is : ∃ xs1 xs2 xs3, (∀ x ∈ xs1, x ∈ T') ∧ (∀ x ∈ xs2, x ∈ T') ∧
          (∀ x ∈ xs3, x ∈ T') ∧ bP = blkP1 xs1 xs2 xs3 := by
        have hbm := hVC.1 bP hbP_mem
        rcases classify_valid_UV_block hTev hbm.1 hbm.2.1 hbm.2.2
          ((List.nodup_flatMap.mp hndU).1 bP (Finset.mem_toList.mpr hbP_mem))
          ((List.nodup_flatMap.mp hndV).1 bP (Finset.mem_toList.mpr hbP_mem)) with
          ⟨x, hx, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨u, xs, v, hu, hu2, hv, hv2, hxs, rfl⟩ |
          ⟨xs1, xs2, xs3, _, h1, h2, h3, rfl⟩ | ⟨u, xs2, xs3, xs4, v, _, hu, hu2, hv, hv2, h2, h3, h4, rfl⟩ |
          ⟨xs1, xs2, v, _, hv, hv2, h1, h2, rfl⟩ | ⟨u, xs3, xs4, _, hu, hu2, h3, h4, rfl⟩
        · rw [(blkIso_props (T := T) hx).2.2.2.2.2.1] at h2U_bP; simp at h2U_bP
        · rw [(blkU1_props (fun x hx => ⟨(hxs x hx).1, (hTev x (hxs x hx).1).1⟩)).2.2.2.2.2.1] at h2U_bP
          exact ((hxs 2 h2U_bP).2 rfl).elim
        · rw [(blkB_props ⟨hu, (hTev u hu).1⟩ ⟨hv, (hTev v hv).1⟩
            (fun x hx => ⟨(hxs x hx).1, (hTev x (hxs x hx).1).1⟩)).2.2.2.2.2.1,
            List.mem_append, List.mem_singleton] at h2U_bP
          rcases h2U_bP with hm | rfl; exact ((hxs 2 hm).2 rfl).elim; exact (hv2 rfl).elim
        · exact ⟨xs1, xs2, xs3, fun x hx => Finset.mem_erase.mpr ⟨(h1 x hx).2, (h1 x hx).1⟩,
            fun x hx => Finset.mem_erase.mpr ⟨(h2 x hx).2, (h2 x hx).1⟩,
            fun x hx => Finset.mem_erase.mpr ⟨(h3 x hx).2, (h3 x hx).1⟩, rfl⟩
        · rw [(blkP2_props h2T ⟨hu, (hTev u hu).1⟩ ⟨hv, (hTev v hv).1⟩
            (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)
            (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)
            (fun x hx => ⟨(h4 x hx).1, (hTev x (h4 x hx).1).1⟩)).2.2.2.1] at h1U_bP
          simp only [List.mem_append, List.mem_singleton] at h1U_bP
          rcases h1U_bP with ((((h | h) | h) | h) | h) | rfl
          · have := (hT'ge4 u (Finset.mem_erase.mpr ⟨hu2, hu⟩)).1; omega
          · have := (hT'ge4 1 (Finset.mem_erase.mpr ⟨(h2 1 h).2, (h2 1 h).1⟩)).1; omega
          · omega
          · have := (hT'ge4 1 (Finset.mem_erase.mpr ⟨(h3 1 h).2, (h3 1 h).1⟩)).1; omega
          · have := (hT'ge4 1 (Finset.mem_erase.mpr ⟨(h4 1 h).2, (h4 1 h).1⟩)).1; omega
          · have := (hT'ge4 1 (Finset.mem_erase.mpr ⟨hv2, hv⟩)).1; omega
        · rw [(blkP3a_props h2T ⟨hv, (hTev v hv).1⟩
            (fun x hx => ⟨(h1 x hx).1, (hTev x (h1 x hx).1).1⟩)
            (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)).2.2.2.2.2.1] at h2U_bP
          simp only [List.mem_append, List.mem_singleton] at h2U_bP
          rcases h2U_bP with (h | h) | rfl
          · exact ((h1 2 h).2 rfl).elim
          · exact ((h2 2 h).2 rfl).elim
          · exact (hv2 rfl).elim
        · rw [(blkP3b_props h2T ⟨hu, (hTev u hu).1⟩
            (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)
            (fun x hx => ⟨(h4 x hx).1, (hTev x (h4 x hx).1).1⟩)).2.2.2.2.2.2] at h2V_bP
          simp only [List.mem_append, List.mem_singleton] at h2V_bP
          rcases h2V_bP with (rfl | h) | h
          · exact (hu2 rfl).elim
          · exact ((h3 2 h).2 rfl).elim
          · exact ((h4 2 h).2 rfl).elim
      obtain ⟨xs1, xs2, xs3, hxs1_T', hxs2_T', hxs3_T', rfl⟩ := hbP_is
      have hxs1_T : ∀ x ∈ xs1, x ∈ T ∧ 2 ≤ x := fun x hx => ⟨hT'sub (hxs1_T' x hx), (hTev x (hT'sub (hxs1_T' x hx))).1⟩
      have hxs2_T : ∀ x ∈ xs2, x ∈ T ∧ 2 ≤ x := fun x hx => ⟨hT'sub (hxs2_T' x hx), (hTev x (hT'sub (hxs2_T' x hx))).1⟩
      have hxs3_T : ∀ x ∈ xs3, x ∈ T ∧ 2 ≤ x := fun x hx => ⟨hT'sub (hxs3_T' x hx), (hTev x (hT'sub (hxs3_T' x hx))).1⟩
      have hP1_1u : 1 ∈ (blkP1 xs1 xs2 xs3).uLabels := by rw [(blkP1_props h2T hxs1_T hxs2_T hxs3_T).2.2.2.1]; simp
      have hP1_2u : 2 ∈ (blkP1 xs1 xs2 xs3).uLabels := by rw [(blkP1_props h2T hxs1_T hxs2_T hxs3_T).2.2.2.1]; simp
      have hblk_class : ∀ blk ∈ ℬ, blk ≠ blkP1 xs1 xs2 xs3 →
          (∃ x, 0 < x ∧ blk = blkIso x) ∨
          (∃ u xs v, u ∈ T' ∧ v ∈ T' ∧ (∀ x ∈ xs, x ∈ T') ∧ blk = blkB u xs v) := by
        intro blk hblk hne
        have hbm := hVC.1 blk hblk
        rcases classify_valid_UV_block hTev hbm.1 hbm.2.1 hbm.2.2
          ((List.nodup_flatMap.mp hndU).1 blk (Finset.mem_toList.mpr hblk))
          ((List.nodup_flatMap.mp hndV).1 blk (Finset.mem_toList.mpr hblk)) with
          ⟨x, hx, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨u, xs, v, hu, hu2, hv, hv2, hxs, rfl⟩ |
          ⟨a1, a2, a3, _, h1, h2, h3, rfl⟩ | ⟨u, a2, a3, a4, v, _, hu, _, hv, _, h2, h3, h4, rfl⟩ |
          ⟨a1, a2, v, _, hv, _, h1, h2, rfl⟩ | ⟨u, a3, a4, _, hu, _, h3, h4, rfl⟩
        · left; exact ⟨x, hx, rfl⟩
        · exact (validCanon_disjoint_uLabels hVC hblk hbP_mem hne 1
            (by rw [(blkU1_props (fun x hx => ⟨(hxs x hx).1, (hTev x (hxs x hx).1).1⟩)).2.2.2.1]; simp)
            hP1_1u).elim
        · right; exact ⟨u, xs, v, Finset.mem_erase.mpr ⟨hu2, hu⟩, Finset.mem_erase.mpr ⟨hv2, hv⟩,
            fun x hx => Finset.mem_erase.mpr ⟨(hxs x hx).2, (hxs x hx).1⟩, rfl⟩
        · exact (validCanon_disjoint_uLabels hVC hblk hbP_mem hne 1
            (by rw [(blkP1_props h2T (fun x hx => ⟨(h1 x hx).1, (hTev x (h1 x hx).1).1⟩)
              (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)
              (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)).2.2.2.1]; simp) hP1_1u).elim
        · exact (validCanon_disjoint_uLabels hVC hblk hbP_mem hne 2
            (by rw [(blkP2_props h2T ⟨hu, (hTev u hu).1⟩ ⟨hv, (hTev v hv).1⟩
              (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)
              (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)
              (fun x hx => ⟨(h4 x hx).1, (hTev x (h4 x hx).1).1⟩)).2.2.2.1]; simp) hP1_2u).elim
        · exact (validCanon_disjoint_uLabels hVC hblk hbP_mem hne 1
            (by rw [(blkP3a_props h2T ⟨hv, (hTev v hv).1⟩
              (fun x hx => ⟨(h1 x hx).1, (hTev x (h1 x hx).1).1⟩)
              (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)).2.2.2.1]; simp) hP1_1u).elim
        · exact (validCanon_disjoint_uLabels hVC hblk hbP_mem hne 2
            (by rw [(blkP3b_props h2T ⟨hu, (hTev u hu).1⟩
              (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)
              (fun x hx => ⟨(h4 x hx).1, (hTev x (h4 x hx).1).1⟩)).2.2.2.1]; simp) hP1_2u).elim
      let B : Finset ℕ := T'.filter fun u => ∃ xs v, blkB u xs v ∈ ℬ
      have hBT : B ⊆ T' := Finset.filter_subset _ _
      let b := B.card
      have hb_le : b ≤ m' := Finset.card_le_card hBT
      let eB := eB_fn b B rfl; let eR := eR_fn b B hBT rfl
      have hB_end_in_B : ∀ u xs v, blkB u xs v ∈ ℬ → u ∈ T' → v ∈ T' →
          (∀ x ∈ xs, x ∈ T') → u ∈ B ∧ v ∈ B := by
        intro u xs v hbm hu hv hxs
        refine ⟨mem_filter.mpr ⟨hu, xs, v, hbm⟩, ?_⟩
        have hv4 := hT'ge4 v hv
        have hvm1_mem : v - 1 ∈ ℬ.toList.flatMap Block.uLabels :=
          hVC.2.1.symm.subset ((perm_Icc_toList_range_map n).subset
            (Finset.mem_toList.mpr (mem_Icc.mpr ⟨by omega, by omega⟩)))
        obtain ⟨blk', hblk'_l, hvm1_u⟩ := List.mem_flatMap.mp hvm1_mem
        have hblk' := Finset.mem_toList.mp hblk'_l
        by_cases heqP : blk' = blkP1 xs1 xs2 xs3
        · exfalso; subst heqP
          rw [(blkP1_props h2T hxs1_T hxs2_T hxs3_T).2.2.2.1] at hvm1_u
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hvm1_u
          rcases hvm1_u with (((h1 | h) | h) | h) | h
          · have := hv4.1; omega
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs1_T' _ h); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs2_T' _ h); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
          · have := hv4.1; omega
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs3_T' _ h); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
        · rcases hblk_class blk' hblk' heqP with ⟨x, _, rfl⟩ | ⟨u', xs', v', hu', hv', hxs', rfl⟩
          · exfalso
            simp only [blkIso, Block.uLabels, evenPos, ↓reduceIte, List.mem_singleton] at hvm1_u; subst hvm1_u
            have hne_b : blkIso (v - 1) ≠ blkB u xs v := fun h => by
              have := congrArg (fun k => k.vs.length) h; simp [blkIso, blkB, dupList_length] at this
            exact validCanon_disjoint_vLabels hVC hblk' hbm hne_b (v - 1)
              (by simp [blkIso, Block.vLabels, oddPos])
              (by rw [(blkB_props ⟨hT'sub hu, (hTev u (hT'sub hu)).1⟩ ⟨hT'sub hv, (hTev v (hT'sub hv)).1⟩
                (fun z hz => ⟨hT'sub (hxs z hz), (hTev z (hT'sub (hxs z hz))).1⟩)).2.2.2.2.1]; simp)
          · rw [(blkB_props ⟨hT'sub hu', (hTev u' (hT'sub hu')).1⟩ ⟨hT'sub hv', (hTev v' (hT'sub hv')).1⟩
              (fun z hz => ⟨hT'sub (hxs' z hz), (hTev z (hT'sub (hxs' z hz))).1⟩)).2.2.2.1,
              List.mem_append, List.mem_cons, List.mem_singleton] at hvm1_u
            rcases hvm1_u with (heq_u | hx') | heq_v
            · have := (hT'ge4 u' hu').1; have : v = u' := by omega
              subst this; exact mem_filter.mpr ⟨hu', xs', v', hblk'⟩
            · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs' _ hx'); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
            · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (heq_v ▸ hv'); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
      have hexB : ∀ i : Fin b, ∃ xs : List ℕ, ∃ j : Fin b,
          blkB (eB i).val xs (eB j).val ∈ ℬ ∧ (∀ x ∈ xs, x ∈ T') := by
        intro i
        obtain ⟨huT', xs, v, hbm⟩ := mem_filter.mp (eB i).property
        have hneP : blkB (eB i).val xs v ≠ blkP1 xs1 xs2 xs3 := fun h => by
          have hhd := congrArg (fun k => k.vs.head?) h
          simp [blkB, blkP1, List.cons_append, List.nil_append] at hhd
          have := (hT'ge4 _ huT').1; omega
        rcases hblk_class _ hbm hneP with ⟨x, _, h1⟩ | ⟨u', xs', v', hu', hv', hxs', h1⟩
        · have := congrArg (fun k => k.vs.length) h1; simp [blkIso, blkB, dupList_length] at this
        · obtain ⟨rfl, rfl, rfl⟩ := blkB_inj h1
          exact ⟨xs, eB.symm ⟨v, (hB_end_in_B _ xs v hbm hu' hv' hxs').2⟩, by simpa using hbm, hxs'⟩
      choose xsB fB hfB_mem hfB_T' using hexB
      have hfB_inj : Function.Injective fB := by
        intro i1 i2 heq; by_contra hne
        have hne_b : blkB (eB i1).val (xsB i1) (eB (fB i1)).val ≠
            blkB (eB i2).val (xsB i2) (eB (fB i2)).val := fun h => hne (eB.injective (Subtype.ext (blkB_inj h).1))
        exact validCanon_disjoint_uLabels hVC (hfB_mem i1) (hfB_mem i2) hne_b (eB (fB i1)).val
          (by rw [(blkB_props ⟨hT'sub (hBT (eB i1).property), (hTev _ (hT'sub (hBT (eB i1).property))).1⟩
            ⟨hT'sub (hBT (eB (fB i1)).property), (hTev _ (hT'sub (hBT (eB (fB i1)).property))).1⟩
            (fun z hz => ⟨hT'sub (hfB_T' i1 z hz), (hTev z (hT'sub (hfB_T' i1 z hz))).1⟩)).2.2.2.1]; simp)
          (by rw [(blkB_props ⟨hT'sub (hBT (eB i2).property), (hTev _ (hT'sub (hBT (eB i2).property))).1⟩
            ⟨hT'sub (hBT (eB (fB i2)).property), (hTev _ (hT'sub (hBT (eB (fB i2)).property))).1⟩
            (fun z hz => ⟨hT'sub (hfB_T' i2 z hz), (hTev z (hT'sub (hfB_T' i2 z hz))).1⟩)).2.2.2.1, heq]; simp)
      let σ : Perm (Fin b) := Equiv.ofBijective fB (Finite.injective_iff_bijective.mp hfB_inj)
      let L_rest := (xs1 ++ xs2 ++ xs3) ++ (List.ofFn xsB).flatten
      let actBlocks : List Block := blkP1 xs1 xs2 xs3 ::
        List.ofFn fun i : Fin b => blkB (eB i).val (xsB i) (eB (σ i)).val
      have hact_sub : ∀ blk ∈ actBlocks, blk ∈ ℬ := fun blk hb => by
        simp only [actBlocks, List.mem_cons, List.mem_ofFn] at hb
        rcases hb with rfl | ⟨i, rfl⟩; exact hbP_mem; exact hfB_mem i
      have hact_nd : actBlocks.Nodup := by
        apply nodup_of_head_inj
        simp only [actBlocks, List.map_cons, List.map_ofFn, Function.comp_def, blkP1, blkB,
          List.cons_append, List.nil_append, List.head?_cons, List.nodup_cons, List.mem_ofFn, List.nodup_ofFn]
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hi⟩; simp only [Option.some.injEq] at hi
          have := (hT'ge4 _ (hBT (eB i).property)).1; omega
        · intro i j hij; simp only [Option.some.injEq] at hij
          have := (hT'ge4 _ (hBT (eB i).property)).1; have := (hT'ge4 _ (hBT (eB j).property)).1
          exact eB.injective (Subtype.ext (by omega))
      have hrest_iso : ∀ blk ∈ ℬ, blk ∉ actBlocks → ∃ x ∈ isoSet n T B, blk = blkIso x := by
        intro blk hblk hnot
        have hneP : blk ≠ blkP1 xs1 xs2 xs3 := fun h => hnot (h ▸ List.mem_cons_self)
        rcases hblk_class blk hblk hneP with ⟨x, hx, rfl⟩ | ⟨u, xs, v, hu, hv, hxs, rfl⟩
        · refine ⟨x, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
          · have hx_mem : x ∈ (List.range n).map (· + 1) :=
              hVC.2.1.subset (List.mem_flatMap.mpr ⟨blkIso x, Finset.mem_toList.mpr hblk,
                by simp [blkIso, Block.uLabels, evenPos]⟩)
            obtain ⟨k, hk, heq⟩ := List.mem_map.mp hx_mem
            have := List.mem_range.mp hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
            rintro (rfl | hxT | ⟨u, huB, rfl⟩)
            · exact validCanon_disjoint_uLabels hVC hblk hbP_mem hneP 1
                (by simp [blkIso, Block.uLabels, evenPos]) hP1_1u
            · have hx_int : x ∈ ℬ.toList.flatMap Block.intU := by rw [← List.mem_toFinset, hVC.2.2.2.1]; exact hxT
              obtain ⟨blk', hblk'_l, hxi⟩ := List.mem_flatMap.mp hx_int
              have hblk' := Finset.mem_toList.mp hblk'_l
              have hne_b : blkIso x ≠ blk' := fun h => by
                rw [← h, (blkIso_props (T := T) hx).2.2.2.2.2.1] at hxi; simp at hxi
              have hb' := hVC.1 blk' hblk'
              have hs' : blk'.startU = true := ((Block.isUV_iff blk').mp hb'.2.2).1
              obtain ⟨_, hev'⟩ := Block.uLabels_length_of_isUV hb'.2.2
              obtain ⟨v0, hv0⟩ := (Block.uLabels_eq_cons_intU_aux 0 blk'.vs blk'.edges hb'.1 hev').1 rfl
              exact validCanon_disjoint_uLabels hVC hblk hblk' hne_b x (by simp [blkIso, Block.uLabels, evenPos])
                (by unfold Block.intU at hxi; unfold Block.uLabels; simp only [hs', ↓reduceIte] at hxi ⊢
                    rw [hv0]; exact List.mem_cons_of_mem v0 hxi)
            · let i := eB.symm ⟨u, huB⟩
              exact validCanon_disjoint_uLabels hVC hblk (hfB_mem i)
                (fun h => hnot (h ▸ List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))) (u - 1)
                (by simp [blkIso, Block.uLabels, evenPos])
                (by rw [(blkB_props ⟨hT'sub (hBT (eB i).property), (hTev _ (hT'sub (hBT (eB i).property))).1⟩
                  ⟨hT'sub (hBT (eB (fB i)).property), (hTev _ (hT'sub (hBT (eB (fB i)).property))).1⟩
                  (fun z hz => ⟨hT'sub (hfB_T' i z hz), (hTev z (hT'sub (hfB_T' i z hz))).1⟩)).2.2.2.1]; simp [i])
        · let i := eB.symm ⟨u, mem_filter.mpr ⟨hu, xs, v, hblk⟩⟩
          exact (validCanon_disjoint_uLabels hVC hblk (hfB_mem i)
            (fun h => hnot (h ▸ List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))) (u - 1)
            (by rw [(blkB_props ⟨hT'sub hu, (hTev u (hT'sub hu)).1⟩ ⟨hT'sub hv, (hTev v (hT'sub hv)).1⟩
              (fun z hz => ⟨hT'sub (hxs z hz), (hTev z (hT'sub (hxs z hz))).1⟩)).2.2.2.1]; simp)
            (by rw [(blkB_props ⟨hT'sub (hBT (eB i).property), (hTev _ (hT'sub (hBT (eB i).property))).1⟩
              ⟨hT'sub (hBT (eB (fB i)).property), (hTev _ (hT'sub (hBT (eB (fB i)).property))).1⟩
              (fun z hz => ⟨hT'sub (hfB_T' i z hz), (hTev z (hT'sub (hfB_T' i z hz))).1⟩)).2.2.2.1]; simp [i])).elim
      have hact_intU_perm : (actBlocks.flatMap Block.intU).Perm
          (2 :: (L_rest ++ List.ofFn fun i : Fin b => (eB (σ i)).val)) := by
        simp only [actBlocks, L_rest, List.flatMap_cons,
          (blkP1_props h2T hxs1_T hxs2_T hxs3_T).2.2.2.2.2.1]
        have q0 : (xs1 ++ xs2 ++ [2] ++ xs3).Perm (2 :: (xs1 ++ xs2 ++ xs3)) := by
          simpa [List.append_assoc] using (List.perm_middle (a := 2) (l₁ := xs1 ++ xs2) (l₂ := xs3))
        refine (q0.append (blkB_list_intU_perm b (fun i => (eB i).val) (fun i => (eB (σ i)).val) xsB
          (fun i => ⟨hT'sub (hBT (eB i).property), (hTev _ (hT'sub (hBT (eB i).property))).1⟩)
          (fun i => ⟨hT'sub (hBT (eB (σ i)).property), (hTev _ (hT'sub (hBT (eB (σ i)).property))).1⟩)
          (fun i z hz => ⟨hT'sub (hfB_T' i z hz), (hTev z (hT'sub (hfB_T' i z hz))).1⟩))).trans ?_
        simp [List.append_assoc]
      have hnd_sp : (L_rest ++ List.ofFn fun i : Fin b => (eB (σ i)).val).Nodup :=
        (List.nodup_cons.mp (hact_intU_perm.nodup_iff.mp (act_sub_validCanon_intU_nodup hVC hact_sub hact_nd))).2
      have hLrest_nd : L_rest.Nodup := (List.nodup_append.mp hnd_sp).1
      have hLrest_toFinset : L_rest.toFinset = T' \ B := by
        ext x; simp only [List.mem_toFinset, Finset.mem_sdiff]
        constructor
        · intro hxL
          have hxT' : x ∈ T' := by
            simp only [L_rest, List.mem_append] at hxL
            rcases hxL with ((h1 | h2) | h3) | hxf
            · exact hxs1_T' x h1
            · exact hxs2_T' x h2
            · exact hxs3_T' x h3
            · obtain ⟨xs, hxs_m, hxxs⟩ := List.mem_flatten.mp hxf
              obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxs_m; exact hfB_T' i x hxxs
          exact ⟨hxT', fun hxB => (List.nodup_append.mp hnd_sp).2.2 x hxL x
            (List.mem_ofFn.mpr ⟨σ.symm (eB.symm ⟨x, hxB⟩), by simp⟩) rfl⟩
        · rintro ⟨hxT', hxnB⟩
          have hx_int : x ∈ ℬ.toList.flatMap Block.intU := by
            rw [← List.mem_toFinset, hVC.2.2.2.1]; exact hT'sub hxT'
          obtain ⟨blk, hblk_l, hxi⟩ := List.mem_flatMap.mp hx_int
          have hblk := Finset.mem_toList.mp hblk_l
          by_cases ha : blk ∈ actBlocks
          · have hmem := hact_intU_perm.subset (List.mem_flatMap.mpr ⟨blk, ha, hxi⟩)
            rcases List.mem_cons.mp hmem with rfl | htail
            · exact (h2notT' hxT').elim
            · rcases List.mem_append.mp htail with hL | hB
              · exact hL
              · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB; exact (hxnB (eB (σ i)).property).elim
          · obtain ⟨y, hy, rfl⟩ := hrest_iso blk hblk ha
            have hy1 : 0 < y := by have := (mem_Icc.mp (Finset.mem_sdiff.mp hy).1).1; omega
            rw [(blkIso_props (T := T) hy1).2.2.2.2.2.1] at hxi; simp at hxi
      obtain ⟨πR, hπR⟩ := perm_of_nodup_toFinset_eq eR hLrest_nd hLrest_toFinset
      let f_all : Fin (3 + b) → List ℕ := Fin.addCases ![xs1, xs2, xs3] xsB
      let rs : Fin (3 + b) → ℕ := fun k => (f_all k).length
      have hf_flat : (List.ofFn f_all).flatten = L_rest := by
        rw [list_ofFn_add, List.flatten_append]
        simp [f_all, List.ofFn_succ, L_rest, List.append_assoc]
      have hrs_mem : rs ∈ weakComp (3 + b) (m' - b) := by
        rw [mem_weakComp]
        have hlen : L_rest.length = m' - b := by rw [← hπR]; simp
        have hsum : (∑ k, rs k) = (List.ofFn f_all).flatten.length := by
          rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]; rfl
        rw [hsum, hf_flat, hlen]
      have hslice_eq : sliceFin rs L_rest = f_all := by
        rw [← hf_flat]; exact sliceFin_of_flatten f_all
      refine ⟨⟨b, B, σ, πR, rs⟩, mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb_le),
        mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hBT, rfl⟩,
          mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, hrs_mem⟩⟩⟩⟩, ?_⟩
      simp only [toCanon]; rw [dif_pos ⟨hBT, rfl⟩]
      have hL_eq_build : buildL b B hBT rfl σ πR rs = actBlocks ++ (isoSet n T B).toList.map blkIso := by
        dsimp only [buildL, actBlocks]; rw [hπR, hslice_eq]
        simp only [f_all, Fin.addCases_left, Fin.addCases_right]; rfl
      rw [hL_eq_build]
      refine validCanon_eq_act_append_iso hVC hact_sub hrest_iso fun x hx hx_iso => ?_
      obtain ⟨blk', hblk', hxu⟩ := List.mem_flatMap.mp hx
      simp only [actBlocks, List.mem_cons, List.mem_ofFn] at hblk'
      rcases hblk' with rfl | ⟨i, rfl⟩
      · rw [(blkP1_props h2T hxs1_T hxs2_T hxs3_T).2.2.2.1] at hxu
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hxu
        rcases hxu with (((rfl | h) | h) | rfl) | h
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_self 1 _)
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs1_T x h).1))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs2_T x h).1))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h2T))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs3_T x h).1))
      · rw [(blkB_props ⟨hT'sub (hBT (eB i).property), (hTev _ (hT'sub (hBT (eB i).property))).1⟩
          ⟨hT'sub (hBT (eB (σ i)).property), (hTev _ (hT'sub (hBT (eB (σ i)).property))).1⟩
          (fun z hz => ⟨hT'sub (hfB_T' i z hz), (hTev z (hT'sub (hfB_T' i z hz))).1⟩)).2.2.2.1,
          List.mem_append, List.mem_cons, List.mem_singleton] at hxu
        rcases hxu with (rfl | hxi) | rfl
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(eB i).val, (eB i).property, rfl⟩)))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hT'sub (hfB_T' i x hxi))))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hT'sub (hBT (eB (σ i)).property))))
    · intro p hp
      obtain ⟨_, hfib⟩ := mem_sigma.mp hp; obtain ⟨hBpc, hrest⟩ := mem_sigma.mp hfib
      obtain ⟨hBT, hBcard⟩ := mem_powersetCard.mp hBpc
      have hrs := (mem_product.mp (mem_product.mp hrest).2).2
      simp only [toCanon, dif_pos (And.intro hBT hBcard)]
      exact (hbuild_props p.1 p.2.1 hBT hBcard p.2.2.1 p.2.2.2.1 p.2.2.2.2 hrs).2.symm
  rw [hsum_bij]
  have ha1 : ∀ k, PowerSeries.coeff k a1PS = ∑ p ∈ weakComp 3 k,
      Polynomial.C ((-1 : ℤ) ^ p 1) * (if Even (p 0 + p 1 + p 2) then Polynomial.X else 1) := fun k => by
    rw [coeff_a1PS_eq_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mem_weakComp, Fin.sum_univ_three] at hp; rw [hp]
  rw [coeff_mul_hPS_eq_weakComp a1PS 3 m' _ ha1]
  dsimp only [paramS1]; rw [my_sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  dsimp only [fiberS1]
  have hcol := sum_sigma_prod3 (T'.powersetCard b) (univ : Finset (Perm (Fin b)))
    (univ : Finset (Perm (Fin (m' - b)))) (weakComp (3 + b) (m' - b))
    (fun rs => Polynomial.X ^ (n / 2 - (m' + 1)) *
      (Polynomial.C ((-1 : ℤ) ^ rs (Fin.castAdd b 1)) *
        (if Even (rs (Fin.castAdd b 0) + rs (Fin.castAdd b 1) + rs (Fin.castAdd b 2))
          then Polynomial.X else 1)) *
      ∏ i : Fin b, wg (rs (Fin.natAdd 3 i) + 1))
  rw [hcol]
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have hfac : m'.choose b * b.factorial * (m' - b).factorial = m'.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hmul_out :
      ∑ rs ∈ weakComp (3 + b) (m' - b),
        Polynomial.X ^ (n / 2 - (m' + 1)) *
          (Polynomial.C ((-1 : ℤ) ^ rs (Fin.castAdd b 1)) *
            (if Even (rs (Fin.castAdd b 0) + rs (Fin.castAdd b 1) + rs (Fin.castAdd b 2))
              then Polynomial.X else 1)) *
          ∏ i : Fin b, wg (rs (Fin.natAdd 3 i) + 1) =
      Polynomial.X ^ (n / 2 - (m' + 1)) *
        ∑ rs ∈ weakComp (3 + b) (m' - b),
          (Polynomial.C ((-1 : ℤ) ^ rs (Fin.castAdd b 1)) *
            (if Even (rs (Fin.castAdd b 0) + rs (Fin.castAdd b 1) + rs (Fin.castAdd b 2))
              then Polynomial.X else 1)) *
          ∏ i : Fin b, wg (rs (Fin.natAdd 3 i) + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hmul_out]
  have hcast : (m'.choose b : PY) * (b.factorial : PY) * ((m' - b).factorial : PY) =
      Polynomial.C (m'.factorial : ℤ) := by
    rw [← hfac, map_natCast]; push_cast; rfl
  rw [← hcast]; ring
/- Case C: 2 ∈ T — Pattern 2 (S2) -/

lemma polyQ_caseC_S2 {n : ℕ} {T : Finset ℕ} (hT : T ⊆ dyadicL n) (h2T : 2 ∈ T) :
    let T' := T.erase 2
    let m' := T'.card
    let S2 := (validCanonFinset n T).filter fun ℬ => ∃ b ∈ ℬ, 2 ∈ b.intU ∧ 2 ∈ b.intV ∧ 1 ∉ b.uLabels
    ∑ ℬ ∈ S2, Polynomial.C (canonSign ℬ) * Polynomial.X ^ canonJ ℬ =
      Polynomial.C (m'.factorial : ℤ) * Polynomial.X ^ (n / 2 - (m' + 1)) *
        (- PowerSeries.coeff m' (Z * hPS ^ 2 * fPS * a2PS)) := by
  intro T' m' S2
  have hT'sub : T' ⊆ T := Finset.erase_subset 2 T
  have h2notT' : 2 ∉ T' := Finset.notMem_erase 2 T
  have hTcard : T.card = m' + 1 := (Finset.card_erase_add_one h2T).symm
  have hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t := fun t ht =>
    ⟨(dyadicL_even (hT ht)).1, (dyadicL_even (hT ht)).2.1⟩
  have hT'ge4 : ∀ t ∈ T', 4 ≤ t ∧ Even t ∧ t ≤ n := fun t ht => by
    obtain ⟨hne2, htT⟩ := Finset.mem_erase.mp ht
    obtain ⟨h2, ⟨k, hk⟩, hle⟩ := dyadicL_even (hT htT)
    exact ⟨by omega, ⟨k, hk⟩, hle⟩
  have hn_ge2 : 2 ≤ n := (dyadicL_even (hT h2T)).2.2
  have hT_perm : (2 :: T'.toList).Perm T.toList := by
    have hnd : (2 :: T'.toList).Nodup :=
      List.nodup_cons.mpr ⟨by simpa using h2notT', Finset.nodup_toList T'⟩
    rw [List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList T)]
    intro x; simp only [List.mem_cons, Finset.mem_toList, T', Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hx => hx ▸ h2T) And.right,
      fun hx => if h : x = 2 then Or.inl h else Or.inr ⟨h, hx⟩⟩
  let eB_fn : ∀ (c : ℕ) (B : Finset ℕ) (_ : B.card = c + 1), Fin (c + 1) ≃ B :=
    fun _ B hB => (B.equivFin.trans (finCongr hB)).symm
  let eR_fn : ∀ (c : ℕ) (B : Finset ℕ) (_ : B ⊆ T') (_ : B.card = c + 1), Fin (m' - (c + 1)) ≃ (T' \ B : Finset ℕ) :=
    fun _ B hBT hB =>
      ((T' \ B).equivFin.trans (finCongr (by rw [Finset.card_sdiff_of_subset hBT, hB]))).symm
  let buildL : ∀ (c : ℕ) (B : Finset ℕ) (hBT : B ⊆ T') (hB : B.card = c + 1)
      (u0_i : Fin (c + 1)) (σ : Perm (Fin (c + 1))) (πR : Perm (Fin (m' - (c + 1))))
      (rs : Fin (4 + c) → ℕ), List Block :=
    fun c B hBT hB u0_i σ πR rs =>
      let eB := eB_fn c B hB
      let eR := eR_fn c B hBT hB
      let L_rest := List.ofFn fun j : Fin (m' - (c + 1)) => (eR (πR j)).val
      let xs1 := sliceFin rs L_rest (Fin.castAdd c 0)
      let xs2 := sliceFin rs L_rest (Fin.castAdd c 1)
      let xs3 := sliceFin rs L_rest (Fin.castAdd c 2)
      let xs4 := sliceFin rs L_rest (Fin.castAdd c 3)
      let xsB : Fin c → List ℕ := fun j => sliceFin rs L_rest (Fin.natAdd 4 j)
      blkU1 xs1 :: blkP2 (eB u0_i).val xs2 xs3 xs4 (eB (σ u0_i)).val ::
        (List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (σ (u0_i.succAbove j))).val) ++
        (isoSet n T B).toList.map blkIso
  have hbuild_props : ∀ (c : ℕ) (B : Finset ℕ) (hBT : B ⊆ T') (hB : B.card = c + 1)
      (u0_i : Fin (c + 1)) (σ : Perm (Fin (c + 1))) (πR : Perm (Fin (m' - (c + 1))))
      (rs : Fin (4 + c) → ℕ) (hrs : rs ∈ weakComp (4 + c) (m' - (c + 1))),
      let L := buildL c B hBT hB u0_i σ πR rs
      L.toFinset ∈ S2 ∧
      Polynomial.C (canonSign L.toFinset) * Polynomial.X ^ canonJ L.toFinset =
        - (Polynomial.X ^ (n / 2 - (m' + 1)) *
          (wf (rs (Fin.castAdd c 0)) *
            (Polynomial.C ((-1 : ℤ) ^ (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 3))) *
              (if Odd (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3))
                then Polynomial.X else 1))) *
          ∏ j : Fin c, wg (rs (Fin.natAdd 4 j) + 1)) := by
    intro c B hBT hB u0_i σ πR rs hrs L
    let eB := eB_fn c B hB; let eR := eR_fn c B hBT hB
    let L_rest := List.ofFn fun j : Fin (m' - (c + 1)) => (eR (πR j)).val
    let xs1 := sliceFin rs L_rest (Fin.castAdd c 0)
    let xs2 := sliceFin rs L_rest (Fin.castAdd c 1)
    let xs3 := sliceFin rs L_rest (Fin.castAdd c 2)
    let xs4 := sliceFin rs L_rest (Fin.castAdd c 3)
    let xsB : Fin c → List ℕ := fun j => sliceFin rs L_rest (Fin.natAdd 4 j)
    let u0 := (eB u0_i).val; let v0 := (eB (σ u0_i)).val
    have hL_eq : L = blkU1 xs1 :: blkP2 u0 xs2 xs3 xs4 v0 ::
        (List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (σ (u0_i.succAbove j))).val) ++
        (isoSet n T B).toList.map blkIso := rfl
    have hLrest_len : L_rest.length = m' - (c + 1) := by simp [L_rest]
    have hrs_sum : (∑ i, rs i) = L_rest.length := by rw [hLrest_len]; exact mem_weakComp.mp hrs
    have hflat_rest : (xs1 ++ xs2 ++ xs3 ++ xs4) ++ (List.ofFn xsB).flatten = L_rest := by
      have h1 := sliceFin_flatten rs L_rest hrs_sum
      rw [list_ofFn_add, List.flatten_append] at h1
      simpa [xs1, xs2, xs3, xs4, xsB, List.ofFn_succ, List.append_assoc] using h1
    have hr1 : xs1.length = rs (Fin.castAdd c 0) := sliceFin_length rs L_rest hrs_sum _
    have hr2 : xs2.length = rs (Fin.castAdd c 1) := sliceFin_length rs L_rest hrs_sum _
    have hr3 : xs3.length = rs (Fin.castAdd c 2) := sliceFin_length rs L_rest hrs_sum _
    have hr4 : xs4.length = rs (Fin.castAdd c 3) := sliceFin_length rs L_rest hrs_sum _
    have hrB : ∀ j : Fin c, (xsB j).length = rs (Fin.natAdd 4 j) := fun j => sliceFin_length rs L_rest hrs_sum _
    have hLrest_perm : L_rest.Perm (T' \ B).toList := list_ofFn_perm_finset_toList eR πR
    have hLrest_nd : L_rest.Nodup := hLrest_perm.nodup_iff.mpr (Finset.nodup_toList _)
    have hsub_R : ∀ x, x ∈ xs1 ∨ x ∈ xs2 ∨ x ∈ xs3 ∨ x ∈ xs4 ∨ (∃ j, x ∈ xsB j) → x ∈ T' \ B := by
      intro x hx; apply Finset.mem_toList.mp; apply hLrest_perm.subset; rw [← hflat_rest]
      rcases hx with h | h | h | h | ⟨j, h⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
      · exact List.mem_append_left _ (List.mem_append_right _ h)
      · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨xsB j, List.mem_ofFn.mpr ⟨j, rfl⟩, h⟩)
    have hxs1_T : ∀ x ∈ xs1, x ∈ T ∧ 2 ≤ x := fun x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inl hx))).1; ⟨ht, (hTev x ht).1⟩
    have hxs2_T : ∀ x ∈ xs2, x ∈ T ∧ 2 ≤ x := fun x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inl hx)))).1; ⟨ht, (hTev x ht).1⟩
    have hxs3_T : ∀ x ∈ xs3, x ∈ T ∧ 2 ≤ x := fun x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inl hx))))).1; ⟨ht, (hTev x ht).1⟩
    have hxs4_T : ∀ x ∈ xs4, x ∈ T ∧ 2 ≤ x := fun x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inr (Or.inl hx)))))).1; ⟨ht, (hTev x ht).1⟩
    have hxsB_T : ∀ j : Fin c, ∀ x ∈ xsB j, x ∈ T ∧ 2 ≤ x := fun j x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hx⟩)))))).1; ⟨ht, (hTev x ht).1⟩
    have heB_T : ∀ i : Fin (c + 1), (eB i).val ∈ T ∧ 2 ≤ (eB i).val := fun i =>
      have ht := hT'sub (hBT (eB i).property); ⟨ht, (hTev _ ht).1⟩
    have hu0_T : u0 ∈ T ∧ 2 ≤ u0 := heB_T u0_i
    have hv0_T : v0 ∈ T ∧ 2 ≤ v0 := heB_T (σ u0_i)
    have hBT_T : B ⊆ T := hBT.trans hT'sub
    have hBge4 : ∀ u ∈ B, 4 ≤ u := fun u hu => (hT'ge4 u (hBT hu)).1
    have hL_nd : L.Nodup := by
      apply nodup_of_head_inj
      have hmap : L.map (fun blk => blk.vs.head?) =
          some 1 :: ((some (u0 - 1) :: List.ofFn fun j : Fin c => some ((eB (u0_i.succAbove j)).val - 1)) ++
            (isoSet n T B).toList.map some) := by
        rw [hL_eq]; simp [blkU1, blkP2, blkB, blkIso, Function.comp_def, List.cons_append]
      rw [hmap, List.nodup_cons, List.nodup_append]
      have hndB : (some (u0 - 1) :: List.ofFn fun j : Fin c => some ((eB (u0_i.succAbove j)).val - 1)).Nodup := by
        rw [List.nodup_cons, List.mem_ofFn, List.nodup_ofFn]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, hj⟩; simp only [Option.some.injEq] at hj
          have h1 := hBge4 _ (eB u0_i).property; have h2 := hBge4 _ (eB (u0_i.succAbove j)).property
          exact u0_i.succAbove_ne j (eB.injective (Subtype.ext (by omega)))
        · intro i j hij; simp only [Option.some.injEq] at hij
          have h1 := hBge4 _ (eB (u0_i.succAbove i)).property; have h2 := hBge4 _ (eB (u0_i.succAbove j)).property
          exact u0_i.succAbove_right_injective (eB.injective (Subtype.ext (by omega)))
      refine ⟨?_, hndB, (Finset.nodup_toList _).map (fun _ _ h => Option.some.inj h), ?_⟩
      · intro hm; rw [List.mem_append, List.mem_cons, List.mem_ofFn, List.mem_map] at hm
        rcases hm with (h0 | ⟨j, hj⟩) | ⟨x, hx, hxe⟩
        · simp only [Option.some.injEq] at h0; have := hBge4 _ (eB u0_i).property; omega
        · simp only [Option.some.injEq] at hj; have := hBge4 _ (eB (u0_i.succAbove j)).property; omega
        · simp only [Option.some.injEq] at hxe; subst hxe
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2 (Finset.mem_insert_self 1 _)
      · intro a ha d hd had; subst had
        obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hd
        rcases List.mem_cons.mp ha with rfl | hj
        · simp only [Option.some.injEq] at hxe
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2
            (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨u0, (eB u0_i).property, hxe.symm⟩)))
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hj; simp only [Option.some.injEq] at hxe
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2
            (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(eB (u0_i.succAbove j)).val, (eB (u0_i.succAbove j)).property, hxe.symm⟩)))
    have hL_blk : ∀ blk ∈ L, blk.valid ∧ blk.splitOk T ∧ blk.isUV = true := by
      intro blk hblk; rw [hL_eq] at hblk
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_map] at hblk
      rcases hblk with rfl | rfl | ⟨j, rfl⟩ | ⟨x, hx, rfl⟩
      · have hp := blkU1_props hxs1_T; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      · have hp := blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      · have hp := blkB_props (heB_T (u0_i.succAbove j)) (heB_T (σ (u0_i.succAbove j))) (hxsB_T j)
        exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      · have hx1 : 0 < x := by
          have := (mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1).1; omega
        have hp := blkIso_props (T := T) hx1; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have hperm_Icc := isoSet_partition_perm hT hBT_T hBge4 (by omega)
    have hB_u_perm : (u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val).Perm B.toList :=
      (cons_succAbove_perm (fun i => (eB i).val) u0_i).trans (by simpa using list_ofFn_perm_finset_toList eB 1)
    have hB_v_perm : (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val).Perm B.toList :=
      (cons_succAbove_perm (fun i => (eB (σ i)).val) u0_i).trans (list_ofFn_perm_finset_toList eB σ)
    have hBm1_u_perm : ((u0 - 1) :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val - 1).Perm
        (B.image (· - 1)).toList :=
      (cons_succAbove_perm (fun i => (eB i).val - 1) u0_i).trans (by simpa using perm_image_sub_one hBge4 eB 1)
    have hBm1_v_perm : ((v0 - 1) :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val - 1).Perm
        (B.image (· - 1)).toList :=
      (cons_succAbove_perm (fun i => (eB (σ i)).val - 1) u0_i).trans (perm_image_sub_one hBge4 eB σ)
    have hperm_TB_v : (2 :: (L_rest ++ (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val))).Perm T.toList :=
      (List.Perm.cons 2 ((hLrest_perm.append hB_v_perm).trans (perm_sdiff_union hBT))).trans hT_perm
    have hperm_TB_u : (2 :: (L_rest ++ (u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val))).Perm T.toList :=
      (List.Perm.cons 2 ((hLrest_perm.append hB_u_perm).trans (perm_sdiff_union hBT))).trans hT_perm
    have hflat_B_u := blkB_list_uLabels_perm c (fun j => (eB (u0_i.succAbove j)).val)
      (fun j => (eB (σ (u0_i.succAbove j))).val) xsB
    have hflat_B_v := blkB_list_vLabels_perm c (fun j => (eB (u0_i.succAbove j)).val)
      (fun j => (eB (σ (u0_i.succAbove j))).val) xsB
    have hL_uP : (L.flatMap Block.uLabels).Perm ((List.range n).map (· + 1)) := by
      have hp1 := blkU1_props hxs1_T
      have hp2 := blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T
      rw [hL_eq]
      simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, hp1.2.2.2.1, hp2.2.2.2.1, isoList_uLabels]
      have p_pre : ((1 :: xs1) ++ ([u0 - 1] ++ xs2 ++ [2] ++ xs3 ++ xs4 ++ [v0])).Perm
          (1 :: 2 :: (xs1 ++ xs2 ++ xs3 ++ xs4) ++ [v0, u0 - 1]) := by
        simp only [List.cons_append, List.append_assoc]; apply List.Perm.cons
        have q1 : (xs1 ++ ((u0 - 1) :: (xs2 ++ 2 :: (xs3 ++ (xs4 ++ [v0]))))).Perm
            ((u0 - 1) :: (xs1 ++ (xs2 ++ 2 :: (xs3 ++ (xs4 ++ [v0]))))) := List.perm_middle
        refine q1.trans ?_
        have q2 : ((u0 - 1) :: (xs1 ++ (xs2 ++ 2 :: (xs3 ++ (xs4 ++ [v0]))))).Perm
            ((xs1 ++ (xs2 ++ 2 :: (xs3 ++ (xs4 ++ [v0])))) ++ [u0 - 1]) := by
          simpa using List.perm_append_comm (l₁ := [u0 - 1]) (l₂ := xs1 ++ (xs2 ++ 2 :: (xs3 ++ (xs4 ++ [v0]))))
        refine q2.trans ?_
        have q3 : (xs1 ++ (xs2 ++ 2 :: (xs3 ++ (xs4 ++ [v0])))).Perm
            (2 :: (xs1 ++ xs2 ++ xs3 ++ xs4 ++ [v0])) := by
          simpa [List.append_assoc] using List.perm_middle (a := 2) (l₁ := xs1 ++ xs2) (l₂ := xs3 ++ xs4 ++ [v0])
        simpa [List.append_assoc] using q3.append_right [u0 - 1]
      have p1 : ((1 :: xs1) ++ (([u0 - 1] ++ xs2 ++ [2] ++ xs3 ++ xs4 ++ [v0]) ++
          ((List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j)
            (eB (σ (u0_i.succAbove j))).val).flatMap Block.uLabels ++ (isoSet n T B).toList))).Perm
          (([1] ++ (2 :: (L_rest ++ (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val))) ++
            ((u0 - 1) :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val - 1)) ++ (isoSet n T B).toList) := by
        have hassoc : ∀ (a b c d : List ℕ), a ++ (b ++ (c ++ d)) = ((a ++ b) ++ c) ++ d := by
          intros; simp [List.append_assoc]
        rw [hassoc]; apply List.Perm.append_right
        refine (p_pre.append hflat_B_u).trans ?_
        rw [← hflat_rest]; simp only [List.cons_append, List.append_assoc]
        apply List.Perm.cons; apply List.Perm.cons
        -- Reorder (xs1..4 ++ [v0, u0-1] ++ B_u_m1 ++ flatB ++ B_v) to (xs1..4 ++ flatB ++ v0 :: B_v ++ (u0-1) :: B_u_m1)
        apply List.Perm.append_left; apply List.Perm.append_left; apply List.Perm.append_left; apply List.Perm.append_left
        let B1 := List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val - 1
        let F := (List.ofFn xsB).flatten
        let B2 := List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val
        change (v0 :: (u0 - 1) :: (B1 ++ (F ++ B2))).Perm (F ++ v0 :: (B2 ++ (u0 - 1) :: B1))
        have r1 : (v0 :: (u0 - 1) :: (B1 ++ (F ++ B2))).Perm (v0 :: (F ++ B2 ++ (u0 - 1) :: B1)) := by
          apply List.Perm.cons
          have : (((u0 - 1) :: B1) ++ (F ++ B2)).Perm ((F ++ B2) ++ ((u0 - 1) :: B1)) := List.perm_append_comm
          simpa [List.append_assoc] using this
        refine r1.trans ?_
        simpa [List.append_assoc] using (List.perm_middle (a := v0) (l₁ := F) (l₂ := B2 ++ (u0 - 1) :: B1)).symm
      have p2 : (([1] ++ (2 :: (L_rest ++ (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val))) ++
            ((u0 - 1) :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val - 1)) ++ (isoSet n T B).toList).Perm
          (({1} : Finset ℕ).toList ++ T.toList ++ (B.image (· - 1)).toList ++ (isoSet n T B).toList) := by
        rw [show ([1] : List ℕ) = ({1} : Finset ℕ).toList by simp]
        exact (((List.Perm.refl _).append hperm_TB_v).append hBm1_u_perm).append (List.Perm.refl _)
      exact (p1.trans p2).trans hperm_Icc
    have hL_vP : (L.flatMap Block.vLabels).Perm ((List.range n).map (· + 1)) := by
      have hp1 := blkU1_props hxs1_T
      have hp2 := blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T
      rw [hL_eq]
      simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, hp1.2.2.2.2.1, hp2.2.2.2.2.1, isoList_vLabels]
      have p_pre : ((xs1 ++ [1]) ++ ([u0] ++ xs2 ++ xs3 ++ [2] ++ xs4 ++ [v0 - 1])).Perm
          (1 :: 2 :: (xs1 ++ xs2 ++ xs3 ++ xs4) ++ [u0, v0 - 1]) := by
        have q0 : ((xs1 ++ [1]) ++ ([u0] ++ xs2 ++ xs3 ++ [2] ++ xs4 ++ [v0 - 1])).Perm
            (1 :: (xs1 ++ (u0 :: (xs2 ++ xs3 ++ 2 :: (xs4 ++ [v0 - 1]))))) := by
          simp [List.append_assoc]
        refine q0.trans (List.Perm.cons 1 ?_)
        have q1 : (xs1 ++ (u0 :: (xs2 ++ xs3 ++ 2 :: (xs4 ++ [v0 - 1])))).Perm
            (u0 :: (xs1 ++ (xs2 ++ xs3 ++ 2 :: (xs4 ++ [v0 - 1])))) := List.perm_middle
        refine q1.trans ?_
        have q2 : (u0 :: (xs1 ++ (xs2 ++ xs3 ++ 2 :: (xs4 ++ [v0 - 1])))).Perm
            (2 :: (u0 :: (xs1 ++ xs2 ++ xs3 ++ xs4 ++ [v0 - 1]))) := by
          have h := List.perm_middle (a := 2) (l₁ := u0 :: (xs1 ++ xs2 ++ xs3)) (l₂ := xs4 ++ [v0 - 1])
          simp only [List.cons_append, List.append_assoc] at h ⊢
          exact h
        refine q2.trans (List.Perm.cons 2 ?_)
        have q3 : (u0 :: (xs1 ++ xs2 ++ xs3 ++ xs4 ++ [v0 - 1])).Perm
            ((xs1 ++ xs2 ++ xs3 ++ xs4) ++ [u0, v0 - 1]) := by
          simpa [List.append_assoc] using (List.perm_middle (a := u0) (l₁ := xs1 ++ xs2 ++ xs3 ++ xs4) (l₂ := [v0 - 1])).symm
        exact q3
      have p1 : ((xs1 ++ [1]) ++ (([u0] ++ xs2 ++ xs3 ++ [2] ++ xs4 ++ [v0 - 1]) ++
          ((List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j)
            (eB (σ (u0_i.succAbove j))).val).flatMap Block.vLabels ++ (isoSet n T B).toList))).Perm
          (([1] ++ (2 :: (L_rest ++ (u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val))) ++
            ((v0 - 1) :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val - 1)) ++ (isoSet n T B).toList) := by
        have hassoc : ∀ (a b c d : List ℕ), a ++ (b ++ (c ++ d)) = ((a ++ b) ++ c) ++ d := by
          intros; simp [List.append_assoc]
        rw [hassoc]; apply List.Perm.append_right
        refine (p_pre.append hflat_B_v).trans ?_
        rw [← hflat_rest]; simp only [List.cons_append, List.append_assoc]
        apply List.Perm.cons; apply List.Perm.cons
        apply List.Perm.append_left; apply List.Perm.append_left; apply List.Perm.append_left; apply List.Perm.append_left
        let B1 := List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val
        let F := (List.ofFn xsB).flatten
        let B2 := List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val - 1
        change (u0 :: (v0 - 1) :: (B1 ++ (F ++ B2))).Perm (F ++ u0 :: (B1 ++ (v0 - 1) :: B2))
        have r1 : (u0 :: (v0 - 1) :: (B1 ++ (F ++ B2))).Perm (u0 :: (B1 ++ F ++ (v0 - 1) :: B2)) := by
          apply List.Perm.cons
          simpa [List.append_assoc] using (List.perm_middle (a := v0 - 1) (l₁ := B1 ++ F) (l₂ := B2)).symm
        refine r1.trans ?_
        have r2 : (u0 :: (B1 ++ F ++ (v0 - 1) :: B2)).Perm ((u0 :: B1) ++ F ++ (v0 - 1) :: B2) := List.Perm.refl _
        have r3 : ((u0 :: B1) ++ F).Perm (F ++ (u0 :: B1)) := List.perm_append_comm
        simpa [List.append_assoc] using r3.append_right ((v0 - 1) :: B2)
      have p2 : (([1] ++ (2 :: (L_rest ++ (u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val))) ++
            ((v0 - 1) :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val - 1)) ++ (isoSet n T B).toList).Perm
          (({1} : Finset ℕ).toList ++ T.toList ++ (B.image (· - 1)).toList ++ (isoSet n T B).toList) := by
        rw [show ([1] : List ℕ) = ({1} : Finset ℕ).toList by simp]
        exact (((List.Perm.refl _).append hperm_TB_u).append hBm1_v_perm).append (List.Perm.refl _)
      exact (p1.trans p2).trans hperm_Icc
    have hL_iU : (L.flatMap Block.intU).toFinset = T := by
      have hp : (L.flatMap Block.intU).Perm T.toList := by
        rw [hL_eq]
        simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
          (blkU1_props hxs1_T).2.2.2.2.2.1,
          (blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.2.2.1,
          isoList_intU, List.append_nil]
        have q0 : (xs1 ++ (xs2 ++ [2] ++ xs3 ++ xs4 ++ [v0])).Perm (2 :: (xs1 ++ xs2 ++ xs3 ++ xs4 ++ [v0])) := by
          simpa [List.append_assoc] using List.perm_middle (a := 2) (l₁ := xs1 ++ xs2) (l₂ := xs3 ++ xs4 ++ [v0])
        have hbU := blkB_list_intU_perm c (fun j => (eB (u0_i.succAbove j)).val)
          (fun j => (eB (σ (u0_i.succAbove j))).val) xsB
          (fun j => heB_T (u0_i.succAbove j)) (fun j => heB_T (σ (u0_i.succAbove j))) hxsB_T
        have hstep : (xs1 ++ ((xs2 ++ [2] ++ xs3 ++ xs4 ++ [v0]) ++
            (List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j)
              (eB (σ (u0_i.succAbove j))).val).flatMap Block.intU)).Perm
            (2 :: (L_rest ++ (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val))) := by
          rw [← List.append_assoc]; refine (q0.append hbU).trans ?_
          rw [← hflat_rest]; simp only [List.cons_append, List.append_assoc]
          apply List.Perm.cons; apply List.Perm.append_left; apply List.Perm.append_left
          apply List.Perm.append_left; apply List.Perm.append_left
          simpa [List.append_assoc] using (List.perm_middle (a := v0) (l₁ := (List.ofFn xsB).flatten)
            (l₂ := List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val)).symm
        exact hstep.trans hperm_TB_v
      ext x; simp only [List.mem_toFinset, hp.mem_iff, Finset.mem_toList]
    have hL_iV : (L.flatMap Block.intV).toFinset = T := by
      have hp : (L.flatMap Block.intV).Perm T.toList := by
        rw [hL_eq]
        simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
          (blkU1_props hxs1_T).2.2.2.2.2.2,
          (blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.2.2.2,
          isoList_intV, List.append_nil]
        have q0 : (xs1 ++ ([u0] ++ xs2 ++ xs3 ++ [2] ++ xs4)).Perm (2 :: (xs1 ++ xs2 ++ xs3 ++ xs4 ++ [u0])) := by
          have s1 : (xs1 ++ ([u0] ++ xs2 ++ xs3 ++ [2] ++ xs4)).Perm (u0 :: (xs1 ++ xs2 ++ xs3 ++ [2] ++ xs4)) := by
            simp [List.append_assoc]
          refine s1.trans ?_
          have s2 : (u0 :: (xs1 ++ xs2 ++ xs3 ++ [2] ++ xs4)).Perm (2 :: (u0 :: (xs1 ++ xs2 ++ xs3 ++ xs4))) := by
            simpa [List.append_assoc] using List.perm_middle (a := 2) (l₁ := u0 :: (xs1 ++ xs2 ++ xs3)) (l₂ := xs4)
          refine s2.trans (List.Perm.cons 2 ?_)
          simpa [List.append_assoc] using List.perm_append_comm (l₁ := [u0]) (l₂ := xs1 ++ xs2 ++ xs3 ++ xs4)
        have hbV := blkB_list_intV_perm c (fun j => (eB (u0_i.succAbove j)).val)
          (fun j => (eB (σ (u0_i.succAbove j))).val) xsB
          (fun j => heB_T (u0_i.succAbove j)) (fun j => heB_T (σ (u0_i.succAbove j))) hxsB_T
        have hstep : (xs1 ++ (([u0] ++ xs2 ++ xs3 ++ [2] ++ xs4) ++
            (List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j)
              (eB (σ (u0_i.succAbove j))).val).flatMap Block.intV)).Perm
            (2 :: (L_rest ++ (u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val))) := by
          rw [← List.append_assoc]; refine (q0.append hbV).trans ?_
          rw [← hflat_rest]; simp only [List.cons_append, List.append_assoc]
          apply List.Perm.cons; apply List.Perm.append_left; apply List.Perm.append_left
          apply List.Perm.append_left; apply List.Perm.append_left
          have : ((u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val) ++ (List.ofFn xsB).flatten).Perm
              ((List.ofFn xsB).flatten ++ (u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val)) :=
            List.perm_append_comm
          simpa [List.append_assoc] using this
        exact hstep.trans hperm_TB_u
      ext x; simp only [List.mem_toFinset, hp.mem_iff, Finset.mem_toList]
    have hvc := validCanon_of_list hL_nd hL_blk hL_uP hL_vP hL_iU hL_iV
    have hS2_mem : L.toFinset ∈ S2 := by
      refine mem_filter.mpr ⟨(mem_validCanonFinset_iff hT).mpr hvc.1,
        blkP2 u0 xs2 xs3 xs4 v0, List.mem_toFinset.mpr (by rw [hL_eq]; simp), ?_, ?_, ?_⟩
      · rw [(blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.2.2.1]; simp
      · rw [(blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.2.2.2]; simp
      · rw [(blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.1]
        simp only [List.mem_append, List.mem_singleton]
        rintro (((((h | h) | h) | h) | h) | h)
        · have := hBge4 _ (eB u0_i).property; omega
        · have := (hT'ge4 1 (Finset.mem_sdiff.mp (hsub_R 1 (Or.inr (Or.inl h)))).1).1; omega
        · omega
        · have := (hT'ge4 1 (Finset.mem_sdiff.mp (hsub_R 1 (Or.inr (Or.inr (Or.inl h))))).1).1; omega
        · have := (hT'ge4 1 (Finset.mem_sdiff.mp (hsub_R 1 (Or.inr (Or.inr (Or.inr (Or.inl h)))))).1).1; omega
        · have := hBge4 _ (eB (σ u0_i)).property; omega
    refine ⟨hS2_mem, ?_⟩
    rw [hvc.2.1, hvc.2.2]
    -- Permutation π = cyclePerm 0 xs1 * cyclePerm 1 xs3 * swapList B
    have hxs1_bnd : ∀ x ∈ xs1, 1 ≤ x ∧ x ≤ n := fun x hx => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inl hx))).1; omega
    have hxs2_bnd : ∀ x ∈ xs2, 1 ≤ x ∧ x ≤ n := fun x hx => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inl hx)))).1; omega
    have hxs3_bnd : ∀ x ∈ xs3, 1 ≤ x ∧ x ≤ n := fun x hx => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inl hx))))).1; omega
    have hxs4_bnd : ∀ x ∈ xs4, 1 ≤ x ∧ x ≤ n := fun x hx => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inr (Or.inl hx)))))).1; omega
    have hB_bnd : ∀ u ∈ B.toList, 2 ≤ u ∧ u ≤ n := fun u hu => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 u (hBT (Finset.mem_toList.mp hu)); omega
    have hB_ev : ∀ u ∈ B.toList, Even u := fun u hu => (hT'ge4 u (hBT (Finset.mem_toList.mp hu))).2.1
    have hnd_all : ((xs1 ++ xs2 ++ xs3 ++ xs4) ++ (List.ofFn xsB).flatten).Nodup := hflat_rest ▸ hLrest_nd
    have hnd_1234 : (xs1 ++ xs2 ++ xs3 ++ xs4).Nodup := (List.nodup_append.mp hnd_all).1
    have hnd_123 : (xs1 ++ xs2 ++ xs3).Nodup := (List.nodup_append.mp hnd_1234).1
    have hnd_12 : (xs1 ++ xs2).Nodup := (List.nodup_append.mp hnd_123).1
    have hcyc1_nd : ((⟨0, by omega⟩ : Fin n) :: listToFin xs1 hxs1_bnd).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, listToFin_nodup _ _ (List.nodup_append.mp hnd_12).1⟩
      rw [mem_listToFin_iff]; intro h1; have := (hT'ge4 1 (Finset.mem_sdiff.mp (hsub_R 1 (Or.inl h1))).1).1; omega
    have hcyc3_nd : ((⟨1, by omega⟩ : Fin n) :: listToFin xs3 hxs3_bnd).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, listToFin_nodup _ _ (List.nodup_append.mp hnd_123).2.1⟩
      rw [mem_listToFin_iff]; intro h2; exact h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inr (Or.inr (Or.inl h2))))).1
    let c1 : Perm (Fin n) := cyclePerm ⟨0, by omega⟩ (listToFin xs1 hxs1_bnd)
    let c3 : Perm (Fin n) := cyclePerm ⟨1, by omega⟩ (listToFin xs3 hxs3_bnd)
    let π : Perm (Fin n) := c1 * c3 * swapList B.toList hB_bnd
    have hπ_sign : (π.sign : ℤ) =
        (-1 : ℤ) ^ (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 2) + (c + 1)) := by
      simp only [π, c1, c3, map_mul, Units.val_mul, cyclePerm_sign _ _ hcyc1_nd, cyclePerm_sign _ _ hcyc3_nd,
        listToFin_length, hr1, hr3, swapList_sign, Finset.length_toList, hB, pow_add]
    have hsw_fix : ∀ x (hx : 1 ≤ x ∧ x ≤ n), x ∉ B → x + 1 ∉ B →
        swapList B.toList hB_bnd ⟨x - 1, by omega⟩ = ⟨x - 1, by omega⟩ := fun x hx h1 h2 =>
      swapList_apply_outside B.toList hB_bnd
        (by simpa [show x - 1 + 1 = x by omega] using h1)
        (by simpa [show x - 1 + 2 = x + 1 by omega] using h2)
    have hc1_fix : ∀ y : Fin n, y.val ≠ 0 → y.val + 1 ∉ xs1 → c1 y = y := fun y h0 hm =>
      cyclePerm_apply_outside _ _ (fun h => h0 (congrArg Fin.val h)) (by rwa [mem_listToFin_iff])
    have hc3_fix : ∀ y : Fin n, y.val ≠ 1 → y.val + 1 ∉ xs3 → c3 y = y := fun y h1 hm =>
      cyclePerm_apply_outside _ _ (fun h => h1 (congrArg Fin.val h)) (by rwa [mem_listToFin_iff])
    have hnotB_of_R : ∀ x, x ∈ T' \ B → x ∉ B ∧ x + 1 ∉ B := fun x hx =>
      ⟨(Finset.mem_sdiff.mp hx).2, fun hm => by
        obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 x (Finset.mem_sdiff.mp hx).1
        obtain ⟨_, ⟨k2, _⟩, _⟩ := hT'ge4 (x + 1) (hBT hm); omega⟩
    have hπ_B_start : ∀ i : Fin (c + 1),
        π ⟨(eB i).val - 2, by obtain ⟨h1, _, h2⟩ := hT'ge4 _ (hBT (eB i).property); omega⟩ =
        ⟨(eB i).val - 1, by obtain ⟨h1, _, h2⟩ := hT'ge4 _ (hBT (eB i).property); omega⟩ := by
      intro i
      obtain ⟨h1, _, h2⟩ := hT'ge4 _ (hBT (eB i).property)
      have hsw := (swapList_apply_mem B.toList hB_bnd (Finset.nodup_toList B) hB_ev
        (Finset.mem_toList.mpr (eB i).property)).1
      simp only [π, Perm.mul_apply]; rw [hsw]
      rw [hc3_fix _ (by dsimp; omega) (fun hm => (Finset.mem_sdiff.mp (hsub_R _ (Or.inr (Or.inr (Or.inl hm))))).2
        (by simp [show (eB i).val - 1 + 1 = (eB i).val by omega]))]
      exact hc1_fix _ (by dsimp; omega) (fun hm => (Finset.mem_sdiff.mp (hsub_R _ (Or.inl hm))).2
        (by simp [show (eB i).val - 1 + 1 = (eB i).val by omega]))
    have hπ_B_end : ∀ i : Fin (c + 1),
        π ⟨(eB i).val - 1, by obtain ⟨h1, _, h2⟩ := hT'ge4 _ (hBT (eB i).property); omega⟩ =
        ⟨(eB i).val - 2, by obtain ⟨h1, _, h2⟩ := hT'ge4 _ (hBT (eB i).property); omega⟩ := by
      intro i
      obtain ⟨h1, ⟨k2, _⟩, h2⟩ := hT'ge4 _ (hBT (eB i).property)
      have hsw := (swapList_apply_mem B.toList hB_bnd (Finset.nodup_toList B) hB_ev
        (Finset.mem_toList.mpr (eB i).property)).2
      simp only [π, Perm.mul_apply]; rw [hsw]
      rw [hc3_fix _ (by dsimp; omega) (fun hm => by
        obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (Finset.mem_sdiff.mp (hsub_R _ (Or.inr (Or.inr (Or.inl hm))))).1; dsimp at *; omega)]
      exact hc1_fix _ (by dsimp; omega) (fun hm => by
        obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (Finset.mem_sdiff.mp (hsub_R _ (Or.inl hm))).1; dsimp at *; omega)
    have hπ_match : ∀ blk ∈ L, ∀ i (hi : i < blk.uLabels.length),
        ∃ (hv : i < blk.vLabels.length) (hlt : blk.uLabels[i]'hi - 1 < n),
          (π ⟨blk.uLabels[i]'hi - 1, hlt⟩).val + 1 = blk.vLabels[i]'hv := by
      intro blk hblk; rw [hL_eq] at hblk
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_map] at hblk
      rcases hblk with rfl | rfl | ⟨j, rfl⟩ | ⟨x, hx, rfl⟩
      · -- blkU1 xs1
        have hp := blkU1_props hxs1_T
        apply perm_match_of_eq hp.2.2.2.1 hp.2.2.2.2.1 (by simp)
        apply perm_match_cycle_list (a := 1) (by omega) hxs1_bnd hcyc1_nd
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · have hnb : (1 : ℕ) ∉ B := fun h => by have := hBge4 1 h; omega
          have hnbp : (2 : ℕ) ∉ B := fun h => by have := hBge4 2 h; omega
          simp only [π, Perm.mul_apply, hsw_fix 1 (by omega) hnb hnbp]
          rw [hc3_fix _ (by dsimp; omega) (fun h => by
            have := (hT'ge4 1 (Finset.mem_sdiff.mp (hsub_R 1 (Or.inr (Or.inr (Or.inl h))))).1).1; omega)]
        · obtain ⟨hnb, hnbp⟩ := hnotB_of_R x (hsub_R x (Or.inl hm))
          simp only [π, Perm.mul_apply, hsw_fix x (hxs1_bnd x hm) hnb hnbp]
          have hnx3 : x ∉ xs3 := fun h3 =>
            (List.nodup_append.mp hnd_123).2.2 x (List.mem_append_left _ hm) x h3 rfl
          rw [hc3_fix _ (by have := (hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inl hm))).1).1; dsimp; omega)
            (by dsimp; simpa [show x - 1 + 1 = x by have := (hxs1_bnd x hm).1; omega] using hnx3)]
      · -- blkP2 u0 xs2 xs3 xs4 v0
        have hp2 := blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T
        obtain ⟨hu4, _, hule⟩ := hT'ge4 _ (hBT (eB u0_i).property)
        obtain ⟨hv4, _, hvle⟩ := hT'ge4 _ (hBT (eB (σ u0_i)).property)
        have hm_u : ListPermMatch π [u0 - 1] [u0] := listPermMatch_singleton ⟨by omega, by omega⟩ (by omega) (by
          have h := hπ_B_start u0_i
          have hf : (⟨u0 - 1 - 1, by omega⟩ : Fin n) = ⟨u0 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hf, h]; dsimp; omega)
        have hm_v : ListPermMatch π [v0] [v0 - 1] := listPermMatch_singleton ⟨by omega, by omega⟩ (by omega) (by
          rw [hπ_B_end (σ u0_i)]; dsimp; omega)
        have hm_2 : ListPermMatch π xs2 xs2 := listPermMatch_fixed hxs2_bnd fun x hx => by
          obtain ⟨hnb, hnbp⟩ := hnotB_of_R x (hsub_R x (Or.inr (Or.inl hx)))
          have h4 := (hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inl hx)))).1).1
          simp only [π, Perm.mul_apply, hsw_fix x (hxs2_bnd x hx) hnb hnbp]
          rw [hc3_fix _ (by dsimp; omega) (fun h3 => (List.nodup_append.mp hnd_123).2.2 x (List.mem_append_right _ hx) x
            (by simpa [show x - 1 + 1 = x by omega] using h3) rfl)]
          exact hc1_fix _ (by dsimp; omega) (fun h1 => (List.nodup_append.mp hnd_12).2.2 x
            (by simpa [show x - 1 + 1 = x by omega] using h1) x hx rfl)
        have hm_4 : ListPermMatch π xs4 xs4 := listPermMatch_fixed hxs4_bnd fun x hx => by
          obtain ⟨hnb, hnbp⟩ := hnotB_of_R x (hsub_R x (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
          have h4 := (hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inr (Or.inl hx)))))).1).1
          simp only [π, Perm.mul_apply, hsw_fix x (hxs4_bnd x hx) hnb hnbp]
          rw [hc3_fix _ (by dsimp; omega) (fun h3 => (List.nodup_append.mp hnd_1234).2.2 x
            (List.mem_append_right _ (by simpa [show x - 1 + 1 = x by omega] using h3)) x hx rfl)]
          exact hc1_fix _ (by dsimp; omega) (fun h1 => (List.nodup_append.mp hnd_1234).2.2 x
            (List.mem_append_left _ (List.mem_append_left _ (by simpa [show x - 1 + 1 = x by omega] using h1))) x hx rfl)
        have hm_3 : ListPermMatch π (2 :: xs3) (xs3 ++ [2]) := by
          refine ⟨by simp, perm_match_cycle_list (a := 2) (by omega) hxs3_bnd hcyc3_nd fun x hx => ?_⟩
          have hx_bnd : 1 ≤ x ∧ x ≤ n := by
            rcases List.mem_cons.mp hx with rfl | hm; omega; exact hxs3_bnd x hm
          have hc3_not1 : ∀ y : Fin n, y = c3 ⟨x - 1, by omega⟩ → c1 y = y := fun y hy => by
            subst hy
            have hy_mem : c3 ⟨x - 1, by omega⟩ ∈ (⟨1, by omega⟩ : Fin n) :: listToFin xs3 hxs3_bnd := by
              have hx_m : (⟨x - 1, by omega⟩ : Fin n) ∈ (⟨1, by omega⟩ : Fin n) :: listToFin xs3 hxs3_bnd := by
                rcases List.mem_cons.mp hx with rfl | hm
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ ((mem_listToFin_iff _ _ _).mpr (by simpa [show x - 1 + 1 = x by omega] using hm))
              obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hx_m
              rw [← hkeq, cyclePerm_apply_pairs _ _ hcyc3_nd k hk]
              have hm' := List.getElem_mem (l := listToFin xs3 hxs3_bnd ++ [⟨1, by omega⟩])
                (n := k) (by simp at hk ⊢; exact hk)
              rcases List.mem_append.mp hm' with h | h
              · exact List.mem_cons_of_mem _ h
              · rw [List.mem_singleton] at h; rw [h]; exact List.mem_cons_self
            rcases List.mem_cons.mp hy_mem with heq | hm'
            · rw [heq]; exact hc1_fix _ (by dsimp; omega) (fun h1 => h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inl h1))).1)
            · have hm3 := (mem_listToFin_iff _ _ _).mp hm'
              have h4 := (hT'ge4 _ (Finset.mem_sdiff.mp (hsub_R _ (Or.inr (Or.inr (Or.inl hm3))))).1).1
              exact hc1_fix _ (by omega) (fun h1 => (List.nodup_append.mp hnd_123).2.2 _ (List.mem_append_left _ h1) _ hm3 rfl)
          rcases List.mem_cons.mp hx with rfl | hm
          · have hnb : (2 : ℕ) ∉ B := fun h => by have := hBge4 2 h; omega
            have hnbp : (3 : ℕ) ∉ B := fun h => by have := hBge4 3 h; omega
            simp only [π, Perm.mul_apply, hsw_fix 2 (by omega) hnb hnbp]
            exact hc3_not1 _ rfl
          · obtain ⟨hnb, hnbp⟩ := hnotB_of_R x (hsub_R x (Or.inr (Or.inr (Or.inl hm))))
            simp only [π, Perm.mul_apply, hsw_fix x (hxs3_bnd x hm) hnb hnbp]
            exact hc3_not1 _ rfl
        have hu_eq : (blkP2 u0 xs2 xs3 xs4 v0).uLabels = ((([u0 - 1] ++ xs2) ++ (2 :: xs3)) ++ xs4) ++ [v0] := by
          rw [hp2.2.2.2.1]; simp [List.append_assoc]
        have hv_eq : (blkP2 u0 xs2 xs3 xs4 v0).vLabels = ((([u0] ++ xs2) ++ (xs3 ++ [2])) ++ xs4) ++ [v0 - 1] := by
          rw [hp2.2.2.2.2.1]; simp [List.append_assoc]
        exact listPermMatch_to_block hu_eq hv_eq
          (listPermMatch_append (listPermMatch_append (listPermMatch_append (listPermMatch_append hm_u hm_2) hm_3) hm_4) hm_v)
      · -- blkB
        have hj1 := hT'ge4 _ (hBT (eB (u0_i.succAbove j)).property)
        have hj2 := hT'ge4 _ (hBT (eB (σ (u0_i.succAbove j))).property)
        apply perm_match_blkB (u := (eB (u0_i.succAbove j)).val) (v := (eB (σ (u0_i.succAbove j))).val) (xs := xsB j)
          ⟨by omega, hj1.2.2⟩ ⟨by omega, hj2.2.2⟩
          (fun x hx => by obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hx⟩)))))).1; exact ⟨by omega, h2⟩)
        · exact hπ_B_start (u0_i.succAbove j)
        · exact hπ_B_end (σ (u0_i.succAbove j))
        · intro x hx
          have hxr := hsub_R x (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hx⟩))))
          obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp hxr).1
          obtain ⟨hnb, hnbp⟩ := hnotB_of_R x hxr
          have hmemB : x ∈ (List.ofFn xsB).flatten := List.mem_flatten.mpr ⟨xsB j, List.mem_ofFn.mpr ⟨j, rfl⟩, hx⟩
          simp only [π, Perm.mul_apply, hsw_fix x ⟨by omega, h2⟩ hnb hnbp]
          rw [hc3_fix _ (by dsimp; omega) (fun h3 => (List.nodup_append.mp hnd_all).2.2 x
            (List.mem_append_left _ (List.mem_append_right _ (by simpa [show x - 1 + 1 = x by omega] using h3))) x hmemB rfl)]
          exact hc1_fix _ (by dsimp; omega) (fun h1' => (List.nodup_append.mp hnd_all).2.2 x
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simpa [show x - 1 + 1 = x by omega] using h1')))) x hmemB rfl)
      · -- blkIso x
        have hxiso := Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)
        have hxIcc := mem_Icc.mp hxiso.1
        apply perm_match_blkIso hxIcc.1 hxIcc.2
        have hnb : x ∉ B := fun hm => hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hBT_T hm)))
        have hnbp : x + 1 ∉ B := fun hm => hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x + 1, hm, by omega⟩)))
        simp only [π, Perm.mul_apply, hsw_fix x hxIcc hnb hnbp]
        rw [hc3_fix _ (fun h1 => hxiso.2 (by dsimp at h1; rw [show x = 2 by omega]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h2T)))
          (fun h3 => hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (hxs3_T _ (by simpa [show x - 1 + 1 = x by omega] using h3)).1)))]
        exact hc1_fix _ (fun h0 => hxiso.2 (by dsimp at h0; rw [show x = 1 by omega]; exact Finset.mem_insert_self 1 _))
          (fun h1 => hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (hxs1_T _ (by simpa [show x - 1 + 1 = x by omega] using h1)).1)))
    have hsign_uv : listSign (L.flatMap Block.uLabels) * listSign (L.flatMap Block.vLabels) =
        (-1 : ℤ) ^ (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 2) + (c + 1)) := by
      rw [← hπ_sign]
      apply listSign_mul_eq_perm_sign hL_uP hL_vP π
      intro i hi
      have hlen_u : (L.flatMap Block.uLabels).length = n := by simpa using hL_uP.length_eq
      obtain ⟨hv, hlt, heq⟩ := perm_matches_flatMap
        (fun blk hblk => (Block.uLabels_length_of_isUV (hL_blk blk hblk).2.2).1)
        hπ_match i (by omega)
      exact ⟨by omega, hv, hlt, heq⟩
    have hU1_act := hr1 ▸ blkU1_hSum_revSign hTev hxs1_T
    have hP2_act := by
      have ha := blkP2_hSum_revSign hTev h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T
      rw [hr2, hr3, hr4] at ha; exact ha
    have hB_act : ∀ j : Fin c,
        (blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (σ (u0_i.succAbove j))).val).hSum % 2 =
          (rs (Fin.natAdd 4 j) + 1) % 2 ∧
        (revSign (blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (σ (u0_i.succAbove j))).val) = -1 ↔
          Odd (rs (Fin.natAdd 4 j) + 1)) :=
      fun j => hrB j ▸ blkB_hSum_revSign hTev (heB_T (u0_i.succAbove j)) (heB_T (σ (u0_i.succAbove j))) (hxsB_T j)
    have hpow_hSum : (-1 : ℤ) ^ (L.map Block.hSum).sum =
        (-1 : ℤ) ^ rs (Fin.castAdd c 0) *
          (-1 : ℤ) ^ (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3) + 2) *
          ∏ j : Fin c, (-1 : ℤ) ^ (rs (Fin.natAdd 4 j) + 1) := by
      rw [hL_eq]
      simp only [List.cons_append, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, isoList_hSum, add_zero, List.map_ofFn, Function.comp_def, List.sum_ofFn]
      rw [pow_add, pow_add, neg_one_pow_add_mod _ _ hU1_act.1, neg_one_pow_add_mod _ _ hP2_act.1,
        ← Finset.prod_pow_eq_pow_sum, mul_assoc]
      congr 2; exact Finset.prod_congr rfl fun j _ => neg_one_pow_add_mod _ _ (hB_act j).1
    have hevenSign_eq : evenSign L =
        - ((-1 : ℤ) ^ (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 3)) *
          ∏ j : Fin c, (-1 : ℤ) ^ (rs (Fin.natAdd 4 j))) := by
      unfold evenSign; rw [hsign_uv, hpow_hSum, pow_add, pow_succ (-1 : ℤ) c]
      have hpb : (-1 : ℤ) ^ c * ∏ j : Fin c, (-1 : ℤ) ^ (rs (Fin.natAdd 4 j) + 1) =
          ∏ j : Fin c, (-1 : ℤ) ^ (rs (Fin.natAdd 4 j)) := by
        rw [show (-1 : ℤ) ^ c = ∏ _j : Fin c, (-1 : ℤ) by simp, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => by rw [pow_succ]; ring
      have hpar : (-1 : ℤ) ^ (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 2)) *
          ((-1 : ℤ) ^ rs (Fin.castAdd c 0) *
            (-1 : ℤ) ^ (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3) + 2)) =
          (-1 : ℤ) ^ (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 3)) := by
        rw [← pow_add, ← pow_add]; apply neg_one_pow_add_mod; omega
      calc (-1 : ℤ) ^ (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 2)) * ((-1 : ℤ) ^ c * -1) *
            ((-1 : ℤ) ^ rs (Fin.castAdd c 0) *
              (-1 : ℤ) ^ (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3) + 2) *
              ∏ j : Fin c, (-1 : ℤ) ^ (rs (Fin.natAdd 4 j) + 1))
          = - (((-1 : ℤ) ^ (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 2)) *
                ((-1 : ℤ) ^ rs (Fin.castAdd c 0) *
                  (-1 : ℤ) ^ (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3) + 2))) *
              ((-1 : ℤ) ^ c * ∏ j : Fin c, (-1 : ℤ) ^ (rs (Fin.natAdd 4 j) + 1))) := by ring
        _ = _ := by rw [hpar, hpb]
    have hJ_eq : (L.filter fun blk => decide (revSign blk = -1)).length =
        (n / 2 - (m' + 1)) + (if Odd (rs (Fin.castAdd c 0)) then 1 else 0) +
          (if Odd (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3)) then 1 else 0) +
          ∑ j : Fin c, (if Odd (rs (Fin.natAdd 4 j) + 1) then 1 else 0) := by
      have hB_filt := filter_revSign_ofFn_length c
        (fun j => blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (σ (u0_i.succAbove j))).val)
        (fun j => Odd (rs (Fin.natAdd 4 j) + 1)) (fun j => (hB_act j).2)
      have hiso_c : (((isoSet n T B).toList.map blkIso).filter fun blk => decide (revSign blk = -1)).length =
          n / 2 - (m' + 1) := by rw [isoList_revSign_card hT hBT_T, hTcard]
      rw [hL_eq, List.cons_append, List.cons_append, List.filter_cons, List.filter_cons]
      by_cases h1 : Odd (rs (Fin.castAdd c 0)) <;>
        by_cases h2 : Odd (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3))
      · simp only [h1, h2, hU1_act.2.mpr h1, hP2_act.2.mpr h2, decide_true, ↓reduceIte,
          List.length_cons, List.filter_append, List.length_append, hiso_c, hB_filt]; omega
      · simp only [h1, h2, hU1_act.2.mpr h1, mt hP2_act.2.mp h2, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.filter_append, List.length_append, hiso_c, hB_filt]; omega
      · simp only [h1, h2, mt hU1_act.2.mp h1, hP2_act.2.mpr h2, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.filter_append, List.length_append, hiso_c, hB_filt]; omega
      · simp only [h1, h2, mt hU1_act.2.mp h1, mt hP2_act.2.mp h2, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.filter_append, List.length_append, hiso_c, hB_filt]; omega
    rw [hJ_eq, pow_add, pow_add, pow_add, hevenSign_eq, ← Finset.prod_pow_eq_pow_sum, map_neg, map_mul,
      map_prod, wf_eq_X_pow (rs (Fin.castAdd c 0)),
      ← Finset.prod_congr rfl fun j _ => wg_succ_eq_C_mul_X_pow (rs (Fin.natAdd 4 j)),
      Finset.prod_mul_distrib]
    by_cases hodd : Odd (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3))
    · simp only [hodd, ↓reduceIte, pow_one]; ring
    · simp only [hodd, ↓reduceIte, pow_zero]; ring
  -- Bijection onto S2
  let fiberS2 (c : ℕ) : Finset (Σ B : Finset ℕ, Fin (c + 1) × Perm (Fin (c + 1)) ×
      Perm (Fin (m' - (c + 1))) × (Fin (4 + c) → ℕ)) :=
    (T'.powersetCard (c + 1)).sigma fun _ =>
      (univ : Finset (Fin (c + 1))) ×ˢ (univ : Finset (Perm (Fin (c + 1)))) ×ˢ
        (univ : Finset (Perm (Fin (m' - (c + 1))))) ×ˢ weakComp (4 + c) (m' - (c + 1))
  let paramS2 := (range m').sigma fiberS2
  let toCanon : (p : Σ c : ℕ, Σ B : Finset ℕ, Fin (c + 1) × Perm (Fin (c + 1)) ×
      Perm (Fin (m' - (c + 1))) × (Fin (4 + c) → ℕ)) → Finset Block := fun p =>
    if h : p.2.1 ⊆ T' ∧ p.2.1.card = p.1 + 1 then
      (buildL p.1 p.2.1 h.1 h.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).toFinset
    else ∅
  have hsum_bij :
      ∑ ℬ ∈ S2, Polynomial.C (canonSign ℬ) * Polynomial.X ^ canonJ ℬ =
      ∑ p ∈ paramS2,
        - (Polynomial.X ^ (n / 2 - (m' + 1)) *
          (wf (p.2.2.2.2.2 (Fin.castAdd p.1 0)) *
            (Polynomial.C ((-1 : ℤ) ^ (p.2.2.2.2.2 (Fin.castAdd p.1 1) + p.2.2.2.2.2 (Fin.castAdd p.1 3))) *
              (if Odd (p.2.2.2.2.2 (Fin.castAdd p.1 1) + p.2.2.2.2.2 (Fin.castAdd p.1 2) +
                  p.2.2.2.2.2 (Fin.castAdd p.1 3)) then Polynomial.X else 1))) *
          ∏ j : Fin p.1, wg (p.2.2.2.2.2 (Fin.natAdd 4 j) + 1)) := by
    symm
    refine Finset.sum_bij (fun p _ => toCanon p) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hfib⟩ := mem_sigma.mp hp; obtain ⟨hBpc, hrest⟩ := mem_sigma.mp hfib
      obtain ⟨hBT, hBcard⟩ := mem_powersetCard.mp hBpc
      have hrs := (mem_product.mp (mem_product.mp (mem_product.mp hrest).2).2).2
      simp only [toCanon, dif_pos (And.intro hBT hBcard)]
      exact (hbuild_props p.1 p.2.1 hBT hBcard p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 hrs).1
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨_, hfib1⟩ := mem_sigma.mp hp1; obtain ⟨hBpc1, hrest1⟩ := mem_sigma.mp hfib1
      obtain ⟨hBT1, hBcard1⟩ := mem_powersetCard.mp hBpc1
      have hrs1 := (mem_product.mp (mem_product.mp (mem_product.mp hrest1).2).2).2
      obtain ⟨_, hfib2⟩ := mem_sigma.mp hp2; obtain ⟨hBpc2, hrest2⟩ := mem_sigma.mp hfib2
      obtain ⟨hBT2, hBcard2⟩ := mem_powersetCard.mp hBpc2
      have hrs2 := (mem_product.mp (mem_product.mp (mem_product.mp hrest2).2).2).2
      simp only [toCanon, dif_pos (And.intro hBT1 hBcard1), dif_pos (And.intro hBT2 hBcard2)] at heq
      have hB_char : ∀ (c : ℕ) (B : Finset ℕ) (hBT : B ⊆ T') (hB : B.card = c + 1)
          (u0_i : Fin (c + 1)) (σ : Perm (Fin (c + 1))) (πR : Perm (Fin (m' - (c + 1))))
          (rs : Fin (4 + c) → ℕ) (u : ℕ), u ∈ T' →
          (u ∈ B ↔ blkIso (u - 1) ∉ (buildL c B hBT hB u0_i σ πR rs).toFinset) := by
        intro c B hBT hB u0_i σ πR rs u huT'
        exact mem_B_iff_not_mem_blkIso hT hT'sub hBT (fun v hv => (hT'ge4 v hv).1) (fun blk hblk v hv he => by
          simp only [List.mem_cons, List.mem_ofFn] at hblk
          rcases hblk with rfl | rfl | ⟨j, rfl⟩
          · have hhd := congrArg (fun k => k.vs.head?) he
            simp [blkU1, blkIso, List.cons_append] at hhd; have := (hT'ge4 v hv).1; omega
          · have hlen := congrArg (fun k => k.vs.length) he
            simp [blkP2, blkIso, dupList_length] at hlen
          · have hlen := congrArg (fun k => k.vs.length) he
            simp [blkB, blkIso, dupList_length] at hlen) u huT'
      have hBeq : p1.2.1 = p2.2.1 := by
        ext u; by_cases huT' : u ∈ T'
        · rw [hB_char _ _ hBT1 hBcard1 _ _ _ _ u huT', hB_char _ _ hBT2 hBcard2 _ _ _ _ u huT', heq]
        · exact ⟨fun h => (huT' (hBT1 h)).elim, fun h => (huT' (hBT2 h)).elim⟩
      have hceq : p1.1 = p2.1 := by
        have : p1.1 + 1 = p2.1 + 1 := by rw [← hBcard1, ← hBcard2, hBeq]
        omega
      rcases p1 with ⟨c1, B1, u1, σ1, πR1, rs1⟩; rcases p2 with ⟨c2, B2, u2, σ2, πR2, rs2⟩
      dsimp only at hceq hBeq hBT1 hBcard1 hBT2 hBcard2 hrs1 hrs2 heq
      subst hceq; subst hBeq
      let eB := eB_fn c1 B1 hBcard1; let eR := eR_fn c1 B1 hBT1 hBcard1
      let L1 := List.ofFn fun j : Fin (m' - (c1 + 1)) => (eR (πR1 j)).val
      let L2 := List.ofFn fun j : Fin (m' - (c1 + 1)) => (eR (πR2 j)).val
      have h2not_L : ∀ (πR : Perm (Fin (m' - (c1 + 1)))) (rs : Fin (4 + c1) → ℕ)
          (hrs : rs ∈ weakComp (4 + c1) (m' - (c1 + 1))) (k : Fin (4 + c1)),
          2 ∉ sliceFin rs (List.ofFn fun j : Fin (m' - (c1 + 1)) => (eR (πR j)).val) k := by
        intro πR rs hrs k h2m
        have hfl := sliceFin_flatten rs (List.ofFn fun j : Fin (m' - (c1 + 1)) => (eR (πR j)).val)
          (by simp; exact mem_weakComp.mp hrs)
        have hm : 2 ∈ List.ofFn fun j : Fin (m' - (c1 + 1)) => (eR (πR j)).val := by
          rw [← hfl]; exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, h2m⟩
        obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
        exact h2notT' (hj ▸ (Finset.mem_sdiff.mp (eR (πR j)).property).1)
      have hU1_eq : sliceFin rs1 L1 (Fin.castAdd c1 0) = sliceFin rs2 L2 (Fin.castAdd c1 0) := by
        have hmem : blkU1 (sliceFin rs1 L1 (Fin.castAdd c1 0)) ∈
            (buildL c1 B1 hBT1 hBcard1 u2 σ2 πR2 rs2).toFinset := by
          rw [← heq]; exact List.mem_toFinset.mpr (List.mem_append_left _ List.mem_cons_self)
        simp only [buildL, List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append,
          List.mem_ofFn, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with h1 | h2 | ⟨j, hj⟩ | ⟨x, hx, hxe⟩
        · exact blkU1_inj h1
        · have hhd := congrArg (fun k => k.vs.head?) h2
          simp [blkU1, blkP2, List.cons_append, List.nil_append] at hhd
          have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 u2).val := (hT'ge4 _ (hBT1 (eB u2).property)).1; omega
        · have hhd := congrArg (fun k => k.vs.head?) hj
          simp [blkU1, blkB, List.cons_append, List.nil_append] at hhd
          have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 (u2.succAbove j)).val := (hT'ge4 _ (hBT1 (eB (u2.succAbove j)).property)).1; omega
        · have hhd := congrArg (fun k => k.vs.head?) hxe
          simp [blkU1, blkIso, List.cons_append] at hhd; subst hhd
          exact ((Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_self 1 _)).elim
      have hP2_eq : u1 = u2 ∧
          sliceFin rs1 L1 (Fin.castAdd c1 1) = sliceFin rs2 L2 (Fin.castAdd c1 1) ∧
          sliceFin rs1 L1 (Fin.castAdd c1 2) = sliceFin rs2 L2 (Fin.castAdd c1 2) ∧
          sliceFin rs1 L1 (Fin.castAdd c1 3) = sliceFin rs2 L2 (Fin.castAdd c1 3) ∧
          σ1 u1 = σ2 u2 := by
        have hmem : blkP2 (eB u1).val (sliceFin rs1 L1 (Fin.castAdd c1 1))
            (sliceFin rs1 L1 (Fin.castAdd c1 2)) (sliceFin rs1 L1 (Fin.castAdd c1 3)) (eB (σ1 u1)).val ∈
            (buildL c1 B1 hBT1 hBcard1 u2 σ2 πR2 rs2).toFinset := by
          rw [← heq]
          exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
        simp only [buildL, List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append,
          List.mem_ofFn, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with h1 | h2 | ⟨j, hj⟩ | ⟨x, _, hxe⟩
        · have hhd := congrArg (fun k => k.vs.head?) h1
          simp [blkP2, blkU1, List.cons_append, List.nil_append] at hhd
          dsimp only [eB] at hhd
          have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 u1).val := (hT'ge4 _ (hBT1 (eB u1).property)).1; omega
        · obtain ⟨hu, h2', h3', h4', hv⟩ := blkP2_inj (h2not_L πR1 rs1 hrs1 _) (h2not_L πR1 rs1 hrs1 _)
            (h2not_L πR2 rs2 hrs2 _) (h2not_L πR2 rs2 hrs2 _) h2
          exact ⟨eB.injective (Subtype.ext hu), h2', h3', h4', eB.injective (Subtype.ext hv)⟩
        · exfalso
          have h2in : 2 ∈ (blkP2 (eB u1).val (sliceFin rs1 L1 (Fin.castAdd c1 1))
              (sliceFin rs1 L1 (Fin.castAdd c1 2)) (sliceFin rs1 L1 (Fin.castAdd c1 3)) (eB (σ1 u1)).val).vs := by
            simp [blkP2]
          rw [← hj] at h2in; simp [blkB, mem_dupList_iff] at h2in
          rcases h2in with h | h | h | h | h
          · have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 (u2.succAbove j)).val := (hT'ge4 _ (hBT1 (eB (u2.succAbove j)).property)).1; omega
          · have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 (u2.succAbove j)).val := (hT'ge4 _ (hBT1 (eB (u2.succAbove j)).property)).1; omega
          · exact h2not_L πR2 rs2 hrs2 _ h
          · have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 (σ2 (u2.succAbove j))).val := (hT'ge4 _ (hBT1 (eB (σ2 (u2.succAbove j))).property)).1; omega
          · have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 (σ2 (u2.succAbove j))).val := (hT'ge4 _ (hBT1 (eB (σ2 (u2.succAbove j))).property)).1; omega
        · have hlen := congrArg (fun k => k.vs.length) hxe; simp [blkP2, blkIso, dupList_length] at hlen
      obtain ⟨rfl, h2_eq, h3_eq, h4_eq, hσu_eq⟩ := hP2_eq
      have hB_eq : ∀ j : Fin c1,
          sliceFin rs1 L1 (Fin.natAdd 4 j) = sliceFin rs2 L2 (Fin.natAdd 4 j) ∧
          σ1 (u1.succAbove j) = σ2 (u1.succAbove j) := by
        intro j
        have hmem : blkB (eB (u1.succAbove j)).val (sliceFin rs1 L1 (Fin.natAdd 4 j)) (eB (σ1 (u1.succAbove j))).val ∈
            (buildL c1 B1 hBT1 hBcard1 u1 σ2 πR2 rs2).toFinset := by
          rw [← heq]
          exact List.mem_toFinset.mpr (List.mem_append_left _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩))))
        simp only [buildL, List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append,
          List.mem_ofFn, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with h1 | h2 | ⟨j', hj'⟩ | ⟨x, _, hxe⟩
        · have hhd := congrArg (fun k => k.vs.head?) h1
          simp [blkB, blkU1, List.cons_append, List.nil_append] at hhd
          dsimp only [eB] at hhd
          have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 (u1.succAbove j)).val := (hT'ge4 _ (hBT1 (eB (u1.succAbove j)).property)).1; omega
        · have hhd := congrArg (fun k => k.vs.head?) h2
          simp [blkB, blkP2, List.cons_append, List.nil_append] at hhd
          dsimp only [eB] at hhd
          have h1' : 4 ≤ (eB_fn c1 B1 hBcard1 (u1.succAbove j)).val := (hT'ge4 _ (hBT1 (eB (u1.succAbove j)).property)).1
          have h2' : 4 ≤ (eB_fn c1 B1 hBcard1 u1).val := (hT'ge4 _ (hBT1 (eB u1).property)).1
          exact (u1.succAbove_ne j (eB.injective (Subtype.ext (by change (eB_fn c1 B1 hBcard1 (u1.succAbove j)).val = (eB_fn c1 B1 hBcard1 u1).val; omega)))).elim
        · obtain ⟨hu, hxs, hv⟩ := blkB_inj hj'
          have hjj : j' = j := u1.succAbove_right_injective (eB.injective (Subtype.ext hu))
          subst hjj; exact ⟨hxs.symm, eB.injective (Subtype.ext hv.symm)⟩
        · have := congrArg (fun k => k.vs.length) hxe; simp [blkIso, blkB, dupList_length] at this
      have hσ_eq : σ1 = σ2 := by
        ext i; by_cases hi : i = u1
        · subst hi; exact congrArg Fin.val hσu_eq
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; exact congrArg Fin.val (hB_eq j).2
      have hslice_eq : sliceFin rs1 L1 = sliceFin rs2 L2 := by
        funext k; refine Fin.addCases (fun i => ?_) (fun j => (hB_eq j).1) k
        fin_cases i; exact hU1_eq; exact h2_eq; exact h3_eq; exact h4_eq
      have hrs_eq : rs1 = rs2 := by
        funext k
        have h1 := sliceFin_length rs1 L1 (by simp [L1]; exact mem_weakComp.mp hrs1) k
        have h2 := sliceFin_length rs2 L2 (by simp [L2]; exact mem_weakComp.mp hrs2) k
        rw [← h1, ← h2, hslice_eq]
      have hL_eq : L1 = L2 := by
        have h1 := sliceFin_flatten rs1 L1 (by simp [L1]; exact mem_weakComp.mp hrs1)
        have h2 := sliceFin_flatten rs2 L2 (by simp [L2]; exact mem_weakComp.mp hrs2)
        rw [← h1, ← h2, hslice_eq]
      have hπR_eq : πR1 = πR2 := by
        ext j; exact congrArg Fin.val (eR.injective (Subtype.ext (congrFun (List.ofFn_inj.mp hL_eq) j)))
      subst hσ_eq; subst hrs_eq; subst hπR_eq; rfl
    · -- Surjectivity onto S2
      intro ℬ hℬ
      obtain ⟨hℬ_vc, bP, hbP_mem, h2U_bP, h2V_bP, h1nU_bP⟩ := mem_filter.mp hℬ
      have hVC := (mem_validCanonFinset_iff hT).mp hℬ_vc
      have hndU : (ℬ.toList.flatMap Block.uLabels).Nodup :=
        hVC.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
      have hndV : (ℬ.toList.flatMap Block.vLabels).Nodup :=
        hVC.2.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
      have hbP_is : ∃ u0 xs2 xs3 xs4 v0, u0 ∈ T' ∧ v0 ∈ T' ∧
          (∀ x ∈ xs2, x ∈ T') ∧ (∀ x ∈ xs3, x ∈ T') ∧ (∀ x ∈ xs4, x ∈ T') ∧
          bP = blkP2 u0 xs2 xs3 xs4 v0 := by
        have hbm := hVC.1 bP hbP_mem
        rcases classify_valid_UV_block hTev hbm.1 hbm.2.1 hbm.2.2
          ((List.nodup_flatMap.mp hndU).1 bP (Finset.mem_toList.mpr hbP_mem))
          ((List.nodup_flatMap.mp hndV).1 bP (Finset.mem_toList.mpr hbP_mem)) with
          ⟨x, hx, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨u, xs, v, hu, hu2, hv, hv2, hxs, rfl⟩ |
          ⟨a1, a2, a3, _, h1, h2, h3, rfl⟩ | ⟨u, a2, a3, a4, v, _, hu, hu2, hv, hv2, h2, h3, h4, rfl⟩ |
          ⟨a1, a2, v, _, hv, hv2, h1, h2, rfl⟩ | ⟨u, a3, a4, _, hu, hu2, h3, h4, rfl⟩
        · rw [(blkIso_props (T := T) hx).2.2.2.2.2.1] at h2U_bP; simp at h2U_bP
        · rw [(blkU1_props (fun x hx => ⟨(hxs x hx).1, (hTev x (hxs x hx).1).1⟩)).2.2.2.2.2.1] at h2U_bP
          exact ((hxs 2 h2U_bP).2 rfl).elim
        · rw [(blkB_props ⟨hu, (hTev u hu).1⟩ ⟨hv, (hTev v hv).1⟩
            (fun x hx => ⟨(hxs x hx).1, (hTev x (hxs x hx).1).1⟩)).2.2.2.2.2.1,
            List.mem_append, List.mem_singleton] at h2U_bP
          rcases h2U_bP with hm | rfl; exact ((hxs 2 hm).2 rfl).elim; exact (hv2 rfl).elim
        · exact (h1nU_bP (by rw [(blkP1_props h2T (fun x hx => ⟨(h1 x hx).1, (hTev x (h1 x hx).1).1⟩)
            (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)
            (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)).2.2.2.1]; simp)).elim
        · exact ⟨u, a2, a3, a4, v, Finset.mem_erase.mpr ⟨hu2, hu⟩, Finset.mem_erase.mpr ⟨hv2, hv⟩,
            fun x hx => Finset.mem_erase.mpr ⟨(h2 x hx).2, (h2 x hx).1⟩,
            fun x hx => Finset.mem_erase.mpr ⟨(h3 x hx).2, (h3 x hx).1⟩,
            fun x hx => Finset.mem_erase.mpr ⟨(h4 x hx).2, (h4 x hx).1⟩, rfl⟩
        · rw [(blkP3a_props h2T ⟨hv, (hTev v hv).1⟩
            (fun x hx => ⟨(h1 x hx).1, (hTev x (h1 x hx).1).1⟩)
            (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)).2.2.2.2.2.1] at h2U_bP
          simp only [List.mem_append, List.mem_singleton] at h2U_bP
          rcases h2U_bP with (h | h) | rfl
          · exact ((h1 2 h).2 rfl).elim
          · exact ((h2 2 h).2 rfl).elim
          · exact (hv2 rfl).elim
        · rw [(blkP3b_props h2T ⟨hu, (hTev u hu).1⟩
            (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)
            (fun x hx => ⟨(h4 x hx).1, (hTev x (h4 x hx).1).1⟩)).2.2.2.2.2.2] at h2V_bP
          simp only [List.mem_append, List.mem_singleton] at h2V_bP
          rcases h2V_bP with (rfl | h) | h
          · exact (hu2 rfl).elim
          · exact ((h3 2 h).2 rfl).elim
          · exact ((h4 2 h).2 rfl).elim
      obtain ⟨u0, xs2, xs3, xs4, v0, hu0_T', hv0_T', hxs2_T', hxs3_T', hxs4_T', rfl⟩ := hbP_is
      have hu0_T : u0 ∈ T ∧ 2 ≤ u0 := ⟨hT'sub hu0_T', (hTev _ (hT'sub hu0_T')).1⟩
      have hv0_T : v0 ∈ T ∧ 2 ≤ v0 := ⟨hT'sub hv0_T', (hTev _ (hT'sub hv0_T')).1⟩
      have hxs2_T : ∀ x ∈ xs2, x ∈ T ∧ 2 ≤ x := fun x hx => ⟨hT'sub (hxs2_T' x hx), (hTev x (hT'sub (hxs2_T' x hx))).1⟩
      have hxs3_T : ∀ x ∈ xs3, x ∈ T ∧ 2 ≤ x := fun x hx => ⟨hT'sub (hxs3_T' x hx), (hTev x (hT'sub (hxs3_T' x hx))).1⟩
      have hxs4_T : ∀ x ∈ xs4, x ∈ T ∧ 2 ≤ x := fun x hx => ⟨hT'sub (hxs4_T' x hx), (hTev x (hT'sub (hxs4_T' x hx))).1⟩
      have hP2_2u : 2 ∈ (blkP2 u0 xs2 xs3 xs4 v0).uLabels := by
        rw [(blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.1]; simp
      have hP2_2v : 2 ∈ (blkP2 u0 xs2 xs3 xs4 v0).vLabels := by
        rw [(blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.2.1]; simp
      have hblk_class : ∀ blk ∈ ℬ, blk ≠ blkP2 u0 xs2 xs3 xs4 v0 →
          (∃ x, 0 < x ∧ blk = blkIso x) ∨
          (∃ xs, (∀ x ∈ xs, x ∈ T') ∧ blk = blkU1 xs) ∨
          (∃ u xs v, u ∈ T' ∧ v ∈ T' ∧ (∀ x ∈ xs, x ∈ T') ∧ blk = blkB u xs v) := by
        intro blk hblk hne
        have hbm := hVC.1 blk hblk
        rcases classify_valid_UV_block hTev hbm.1 hbm.2.1 hbm.2.2
          ((List.nodup_flatMap.mp hndU).1 blk (Finset.mem_toList.mpr hblk))
          ((List.nodup_flatMap.mp hndV).1 blk (Finset.mem_toList.mpr hblk)) with
          ⟨x, hx, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨u, xs, v, hu, hu2, hv, hv2, hxs, rfl⟩ |
          ⟨a1, a2, a3, _, h1, h2, h3, rfl⟩ | ⟨u, a2, a3, a4, v, _, hu, _, hv, _, h2, h3, h4, rfl⟩ |
          ⟨a1, a2, v, _, hv, _, h1, h2, rfl⟩ | ⟨u, a3, a4, _, hu, _, h3, h4, rfl⟩
        · left; exact ⟨x, hx, rfl⟩
        · right; left; exact ⟨xs, fun x hx => Finset.mem_erase.mpr ⟨(hxs x hx).2, (hxs x hx).1⟩, rfl⟩
        · right; right; exact ⟨u, xs, v, Finset.mem_erase.mpr ⟨hu2, hu⟩, Finset.mem_erase.mpr ⟨hv2, hv⟩,
            fun x hx => Finset.mem_erase.mpr ⟨(hxs x hx).2, (hxs x hx).1⟩, rfl⟩
        · exact (validCanon_disjoint_uLabels hVC hblk hbP_mem hne 2
            (by rw [(blkP1_props h2T (fun x hx => ⟨(h1 x hx).1, (hTev x (h1 x hx).1).1⟩)
              (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)
              (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)).2.2.2.1]; simp) hP2_2u).elim
        · exact (validCanon_disjoint_uLabels hVC hblk hbP_mem hne 2
            (by rw [(blkP2_props h2T ⟨hu, (hTev u hu).1⟩ ⟨hv, (hTev v hv).1⟩
              (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)
              (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)
              (fun x hx => ⟨(h4 x hx).1, (hTev x (h4 x hx).1).1⟩)).2.2.2.1]; simp) hP2_2u).elim
        · exact (validCanon_disjoint_vLabels hVC hblk hbP_mem hne 2
            (by rw [(blkP3a_props h2T ⟨hv, (hTev v hv).1⟩
              (fun x hx => ⟨(h1 x hx).1, (hTev x (h1 x hx).1).1⟩)
              (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)).2.2.2.2.1]; simp) hP2_2v).elim
        · exact (validCanon_disjoint_uLabels hVC hblk hbP_mem hne 2
            (by rw [(blkP3b_props h2T ⟨hu, (hTev u hu).1⟩
              (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)
              (fun x hx => ⟨(h4 x hx).1, (hTev x (h4 x hx).1).1⟩)).2.2.2.1]; simp) hP2_2u).elim
      -- Unique blkU1 xs1 containing 1 in uLabels
      have h1_mem : 1 ∈ ℬ.toList.flatMap Block.uLabels :=
        hVC.2.1.symm.subset ((perm_Icc_toList_range_map n).subset
          (Finset.mem_toList.mpr (mem_Icc.mpr ⟨le_rfl, by omega⟩)))
      obtain ⟨blk1, hblk1_l, h1_in⟩ := List.mem_flatMap.mp h1_mem
      have hblk1 : blk1 ∈ ℬ := Finset.mem_toList.mp hblk1_l
      have hblk1_neP : blk1 ≠ blkP2 u0 xs2 xs3 xs4 v0 := fun h => h1nU_bP (h ▸ h1_in)
      have hex_xs1 : ∃ xs1, (∀ x ∈ xs1, x ∈ T') ∧ blkU1 xs1 ∈ ℬ := by
        rcases hblk_class blk1 hblk1 hblk1_neP with ⟨x, _, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨u, xs, v, hu, hv, hxs, rfl⟩
        · simp only [blkIso, Block.uLabels, evenPos, ↓reduceIte, List.mem_singleton] at h1_in
          subst h1_in; exact ⟨[], by simp, by simpa [blkU1, dupList, blkIso] using hblk1⟩
        · exact ⟨xs, hxs, hblk1⟩
        · exfalso
          rw [(blkB_props ⟨hT'sub hu, (hTev u (hT'sub hu)).1⟩ ⟨hT'sub hv, (hTev v (hT'sub hv)).1⟩
            (fun x hx => ⟨hT'sub (hxs x hx), (hTev x (hT'sub (hxs x hx))).1⟩)).2.2.2.1,
            List.mem_append, List.mem_cons, List.mem_singleton] at h1_in
          rcases h1_in with (h1 | h2) | rfl
          · have := (hT'ge4 u hu).1; omega
          · have := (hT'ge4 1 (hxs 1 h2)).1; omega
          · have := (hT'ge4 1 hv).1; omega
      obtain ⟨xs1, hxs1_T', hblkU1_mem⟩ := hex_xs1
      have hxs1_T : ∀ x ∈ xs1, x ∈ T ∧ 2 ≤ x := fun x hx => ⟨hT'sub (hxs1_T' x hx), (hTev x (hT'sub (hxs1_T' x hx))).1⟩
      -- Define B := {u ∈ T' | u = u0 ∨ ∃ xs v, blkB u xs v ∈ ℬ}
      let B : Finset ℕ := T'.filter fun u => u = u0 ∨ ∃ xs v, blkB u xs v ∈ ℬ
      have hBT : B ⊆ T' := Finset.filter_subset _ _
      have hu0_B : u0 ∈ B := mem_filter.mpr ⟨hu0_T', Or.inl rfl⟩
      have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨u0, hu0_B⟩
      let c := B.card - 1
      have hBcard : B.card = c + 1 := by omega
      have hc_lt : c < m' := by have := Finset.card_le_card hBT; omega
      let eB := eB_fn c B hBcard; let eR := eR_fn c B hBT hBcard
      let u0_i : Fin (c + 1) := eB.symm ⟨u0, hu0_B⟩
      have hu0_eq : (eB u0_i).val = u0 := by simp [u0_i]
      -- Helper: any block with v - 1 ∈ vLabels (for v ∈ T') forces v ∈ B!
      have hv_in_B_of_vLabels : ∀ (v : ℕ) (blk : Block), v ∈ T' → blk ∈ ℬ → v - 1 ∈ blk.vLabels →
          blk ≠ blkIso (v - 1) → v ∈ B := by
        intro v blk hvT' hblk hvm1_v hne_iso
        have hv4 := hT'ge4 v hvT'
        have hvm1_mem : v - 1 ∈ ℬ.toList.flatMap Block.uLabels :=
          hVC.2.1.symm.subset ((perm_Icc_toList_range_map n).subset
            (Finset.mem_toList.mpr (mem_Icc.mpr ⟨by omega, by omega⟩)))
        obtain ⟨blk', hblk'_l, hvm1_u⟩ := List.mem_flatMap.mp hvm1_mem
        have hblk' := Finset.mem_toList.mp hblk'_l
        by_cases heqP : blk' = blkP2 u0 xs2 xs3 xs4 v0
        · subst heqP
          rw [(blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.1] at hvm1_u
          simp only [List.mem_append, List.mem_singleton] at hvm1_u
          rcases hvm1_u with (((((h | h) | h) | h) | h) | h)
          · have := (hT'ge4 u0 hu0_T').1; have : v = u0 := by omega
            subst this; exact hu0_B
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs2_T' _ h); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
          · obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs3_T' _ h); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs4_T' _ h); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (h ▸ hv0_T'); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
        · rcases hblk_class blk' hblk' heqP with ⟨x, _, rfl⟩ | ⟨xs', hxs', rfl⟩ | ⟨u', xs', v', hu', hv', hxs', rfl⟩
          · exfalso
            simp only [blkIso, Block.uLabels, evenPos, ↓reduceIte, List.mem_singleton] at hvm1_u; subst hvm1_u
            exact validCanon_disjoint_vLabels hVC hblk' hblk hne_iso.symm (v - 1)
              (by simp [blkIso, Block.vLabels, oddPos]) hvm1_v
          · exfalso
            rw [(blkU1_props (fun z hz => ⟨hT'sub (hxs' z hz), (hTev z (hT'sub (hxs' z hz))).1⟩)).2.2.2.1,
              List.mem_cons] at hvm1_u
            rcases hvm1_u with h1 | hx'
            · omega
            · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs' _ hx'); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
          · rw [(blkB_props ⟨hT'sub hu', (hTev u' (hT'sub hu')).1⟩ ⟨hT'sub hv', (hTev v' (hT'sub hv')).1⟩
              (fun z hz => ⟨hT'sub (hxs' z hz), (hTev z (hT'sub (hxs' z hz))).1⟩)).2.2.2.1,
              List.mem_append, List.mem_cons, List.mem_singleton] at hvm1_u
            rcases hvm1_u with (heq_u | hx') | heq_v
            · have := (hT'ge4 u' hu').1; have : v = u' := by omega
              subst this; exact mem_filter.mpr ⟨hu', Or.inr ⟨xs', v', hblk'⟩⟩
            · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs' _ hx'); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
            · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (heq_v ▸ hv'); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
      have hv0_B : v0 ∈ B := hv_in_B_of_vLabels v0 (blkP2 u0 xs2 xs3 xs4 v0) hv0_T' hbP_mem
        (by rw [(blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.2.1]; simp)
        (fun h => by have := congrArg (fun k => k.vs.length) h; simp [blkP2, blkIso, dupList_length] at this)
      have hexB : ∀ j : Fin c, ∃ xs : List ℕ, ∃ k : Fin (c + 1),
          blkB (eB (u0_i.succAbove j)).val xs (eB k).val ∈ ℬ ∧ (∀ x ∈ xs, x ∈ T') := by
        intro j
        obtain ⟨huT', hcases⟩ := mem_filter.mp (eB (u0_i.succAbove j)).property
        have hne_u0 : (eB (u0_i.succAbove j)).val ≠ u0 := fun h =>
          u0_i.succAbove_ne j (eB.injective (Subtype.ext (by rw [h, ← hu0_eq])))
        rcases hcases with h | ⟨xs, v, hbm⟩
        · exact (hne_u0 h).elim
        · have hneP : blkB (eB (u0_i.succAbove j)).val xs v ≠ blkP2 u0 xs2 xs3 xs4 v0 := fun h => by
            have hhd := congrArg (fun k => k.vs.head?) h
            simp [blkB, blkP2, List.cons_append, List.nil_append] at hhd
            have h1 := (hT'ge4 _ huT').1; have h2 := (hT'ge4 _ hu0_T').1; omega
          rcases hblk_class _ hbm hneP with ⟨x, _, h1⟩ | ⟨xs', _, h1⟩ | ⟨u', xs', v', hu', hv', hxs', h1⟩
          · have := congrArg (fun k => k.vs.length) h1; simp [blkIso, blkB, dupList_length] at this
          · have hhd := congrArg (fun k => k.vs.head?) h1
            simp [blkU1, blkB, List.cons_append, List.nil_append] at hhd
            have := (hT'ge4 _ huT').1; omega
          · obtain ⟨rfl, rfl, rfl⟩ := blkB_inj h1
            have hvB : v ∈ B := hv_in_B_of_vLabels v _ hv' hbm
              (by rw [(blkB_props ⟨hT'sub hu', (hTev _ (hT'sub hu')).1⟩ ⟨hT'sub hv', (hTev _ (hT'sub hv')).1⟩
                (fun z hz => ⟨hT'sub (hxs' z hz), (hTev z (hT'sub (hxs' z hz))).1⟩)).2.2.2.2.1]; simp)
              (fun h => by have := congrArg (fun k => k.vs.length) h; simp [blkB, blkIso, dupList_length] at this)
            exact ⟨xs, eB.symm ⟨v, hvB⟩, by simpa using hbm, hxs'⟩
      choose xsB fB_sub hfB_mem hfB_T' using hexB
      let fB : Fin (c + 1) → Fin (c + 1) := fun i =>
        if h : i = u0_i then eB.symm ⟨v0, hv0_B⟩
        else fB_sub (Classical.choose (Fin.exists_succAbove_eq h))
      have hfB_u0 : fB u0_i = eB.symm ⟨v0, hv0_B⟩ := by simp [fB]
      have hfB_succ : ∀ j : Fin c, fB (u0_i.succAbove j) = fB_sub j := by
        intro j
        have hne : u0_i.succAbove j ≠ u0_i := u0_i.succAbove_ne j
        simp only [fB, dif_neg hne]
        congr 1; exact u0_i.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
      have hfB_inj : Function.Injective fB := by
        intro i1 i2 heq; by_contra hne
        have hmem_u_end : ∀ i : Fin (c + 1), ∃ blk ∈ ℬ, (eB (fB i)).val ∈ blk.uLabels ∧ blk.vs.head? = some ((eB i).val - 1) := by
          intro i; by_cases hi : i = u0_i
          · subst hi; refine ⟨blkP2 u0 xs2 xs3 xs4 v0, hbP_mem, ?_, ?_⟩
            · rw [hfB_u0, (blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.1]; simp
            · simp [blkP2, List.cons_append, hu0_eq]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            refine ⟨blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (fB_sub j)).val, hfB_mem j, ?_, ?_⟩
            · rw [hfB_succ j, (blkB_props ⟨hT'sub (hBT (eB (u0_i.succAbove j)).property), (hTev _ (hT'sub (hBT (eB (u0_i.succAbove j)).property))).1⟩
                ⟨hT'sub (hBT (eB (fB_sub j)).property), (hTev _ (hT'sub (hBT (eB (fB_sub j)).property))).1⟩
                (fun z hz => ⟨hT'sub (hfB_T' j z hz), (hTev z (hT'sub (hfB_T' j z hz))).1⟩)).2.2.2.1]; simp
            · simp [blkB, List.cons_append]
        obtain ⟨b1, hb1, hm1, hhd1⟩ := hmem_u_end i1
        obtain ⟨b2, hb2, hm2, hhd2⟩ := hmem_u_end i2
        have hneb : b1 ≠ b2 := fun h => by
          rw [h, hhd2] at hhd1; simp only [Option.some.injEq] at hhd1
          have h1 := (hT'ge4 _ (hBT (eB i1).property)).1; have h2 := (hT'ge4 _ (hBT (eB i2).property)).1
          exact hne (eB.injective (Subtype.ext (by omega)))
        exact validCanon_disjoint_uLabels hVC hb1 hb2 hneb (eB (fB i1)).val hm1 (heq ▸ hm2)
      let σ : Perm (Fin (c + 1)) := Equiv.ofBijective fB (Finite.injective_iff_bijective.mp hfB_inj)
      have hσ_u0 : (eB (σ u0_i)).val = v0 := by change (eB (fB u0_i)).val = v0; simp [hfB_u0]
      have hσ_succ : ∀ j : Fin c, σ (u0_i.succAbove j) = fB_sub j := fun j => hfB_succ j
      let L_rest := (xs1 ++ xs2 ++ xs3 ++ xs4) ++ (List.ofFn xsB).flatten
      let actBlocks : List Block := blkU1 xs1 :: blkP2 u0 xs2 xs3 xs4 v0 ::
        List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (σ (u0_i.succAbove j))).val
      have hact_sub : ∀ blk ∈ actBlocks, blk ∈ ℬ := fun blk hb => by
        simp only [actBlocks, List.mem_cons, List.mem_ofFn] at hb
        rcases hb with rfl | rfl | ⟨j, rfl⟩
        · exact hblkU1_mem
        · exact hbP_mem
        · rw [hσ_succ j]; exact hfB_mem j
      have hact_nd : actBlocks.Nodup := by
        apply nodup_of_head_inj
        simp only [actBlocks, List.map_cons, List.map_ofFn, Function.comp_def, blkU1, blkP2, blkB,
          List.cons_append, List.nil_append, List.head?_cons, List.nodup_cons, List.mem_cons,
          List.mem_ofFn, List.nodup_ofFn]
        refine ⟨?_, ?_, ?_⟩
        · rintro (h | ⟨j, hj⟩)
          · simp only [Option.some.injEq] at h; have := (hT'ge4 u0 hu0_T').1; omega
          · simp only [Option.some.injEq] at hj; have := (hT'ge4 _ (hBT (eB (u0_i.succAbove j)).property)).1; omega
        · rintro ⟨j, hj⟩; simp only [Option.some.injEq] at hj
          have h1 := (hT'ge4 u0 hu0_T').1; have h2 := (hT'ge4 _ (hBT (eB (u0_i.succAbove j)).property)).1
          exact u0_i.succAbove_ne j (eB.injective (Subtype.ext (by rw [hu0_eq]; omega)))
        · intro i j hij; simp only [Option.some.injEq] at hij
          have h1 := (hT'ge4 _ (hBT (eB (u0_i.succAbove i)).property)).1
          have h2 := (hT'ge4 _ (hBT (eB (u0_i.succAbove j)).property)).1
          exact u0_i.succAbove_right_injective (eB.injective (Subtype.ext (by omega)))
      have hrest_iso : ∀ blk ∈ ℬ, blk ∉ actBlocks → ∃ x ∈ isoSet n T B, blk = blkIso x := by
        intro blk hblk hnot
        have hneP : blk ≠ blkP2 u0 xs2 xs3 xs4 v0 := fun h => hnot (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        rcases hblk_class blk hblk hneP with ⟨x, hx, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨u, xs, v, hu, hv, hxs, rfl⟩
        · refine ⟨x, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
          · have hx_mem : x ∈ (List.range n).map (· + 1) :=
              hVC.2.1.subset (List.mem_flatMap.mpr ⟨blkIso x, Finset.mem_toList.mpr hblk,
                by simp [blkIso, Block.uLabels, evenPos]⟩)
            obtain ⟨k, hk, heq⟩ := List.mem_map.mp hx_mem
            have := List.mem_range.mp hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
            rintro (rfl | hxT | ⟨u, huB, rfl⟩)
            · exact validCanon_disjoint_uLabels hVC hblk hblkU1_mem (fun h => hnot (h ▸ List.mem_cons_self)) 1
                (by simp [blkIso, Block.uLabels, evenPos])
                (by rw [(blkU1_props hxs1_T).2.2.2.1]; simp)
            · have hx_int : x ∈ ℬ.toList.flatMap Block.intU := by rw [← List.mem_toFinset, hVC.2.2.2.1]; exact hxT
              obtain ⟨blk', hblk'_l, hxi⟩ := List.mem_flatMap.mp hx_int
              have hblk' := Finset.mem_toList.mp hblk'_l
              have hne_b : blkIso x ≠ blk' := fun h => by
                rw [← h, (blkIso_props (T := T) hx).2.2.2.2.2.1] at hxi; simp at hxi
              have hb' := hVC.1 blk' hblk'
              have hs' : blk'.startU = true := ((Block.isUV_iff blk').mp hb'.2.2).1
              obtain ⟨_, hev'⟩ := Block.uLabels_length_of_isUV hb'.2.2
              obtain ⟨v', hv'⟩ := (Block.uLabels_eq_cons_intU_aux 0 blk'.vs blk'.edges hb'.1 hev').1 rfl
              exact validCanon_disjoint_uLabels hVC hblk hblk' hne_b x (by simp [blkIso, Block.uLabels, evenPos])
                (by unfold Block.intU at hxi; unfold Block.uLabels; simp only [hs', ↓reduceIte] at hxi ⊢
                    rw [hv']; exact List.mem_cons_of_mem v' hxi)
            · by_cases hu_eq : u = u0
              · subst hu_eq
                exact validCanon_disjoint_uLabels hVC hblk hbP_mem hneP (u - 1)
                  (by simp [blkIso, Block.uLabels, evenPos])
                  (by rw [(blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.1]; simp)
              · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (show eB.symm ⟨u, huB⟩ ≠ u0_i from fun h =>
                  hu_eq (by have := congrArg (fun k => (eB k).val) h; simpa [hu0_eq] using this))
                have hjeq : (eB (u0_i.succAbove j)).val = u := by rw [hj]; simp
                exact validCanon_disjoint_uLabels hVC hblk (hfB_mem j)
                  (fun h => hnot (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, by rw [hσ_succ j]⟩)))) (u - 1)
                  (by simp [blkIso, Block.uLabels, evenPos])
                  (by rw [(blkB_props ⟨hT'sub (hBT (eB (u0_i.succAbove j)).property), (hTev _ (hT'sub (hBT (eB (u0_i.succAbove j)).property))).1⟩
                    ⟨hT'sub (hBT (eB (fB_sub j)).property), (hTev _ (hT'sub (hBT (eB (fB_sub j)).property))).1⟩
                    (fun z hz => ⟨hT'sub (hfB_T' j z hz), (hTev z (hT'sub (hfB_T' j z hz))).1⟩)).2.2.2.1, hjeq]; simp)
        · exact (validCanon_disjoint_uLabels hVC hblk hblkU1_mem (fun h => hnot (h ▸ List.mem_cons_self)) 1
            (by rw [(blkU1_props (fun z hz => ⟨hT'sub (hxs z hz), (hTev z (hT'sub (hxs z hz))).1⟩)).2.2.2.1]; simp)
            (by rw [(blkU1_props hxs1_T).2.2.2.1]; simp)).elim
        · have huB : u ∈ B := mem_filter.mpr ⟨hu, Or.inr ⟨xs, v, hblk⟩⟩
          by_cases hu_eq : u = u0
          · subst hu_eq
            exact (validCanon_disjoint_uLabels hVC hblk hbP_mem hneP (u - 1)
              (by rw [(blkB_props ⟨hT'sub hu, (hTev u (hT'sub hu)).1⟩ ⟨hT'sub hv, (hTev v (hT'sub hv)).1⟩
                (fun z hz => ⟨hT'sub (hxs z hz), (hTev z (hT'sub (hxs z hz))).1⟩)).2.2.2.1]; simp)
              (by rw [(blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.1]; simp)).elim
          · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (show eB.symm ⟨u, huB⟩ ≠ u0_i from fun h =>
              hu_eq (by have := congrArg (fun k => (eB k).val) h; simpa [hu0_eq] using this))
            have hjeq : (eB (u0_i.succAbove j)).val = u := by rw [hj]; simp
            exact (validCanon_disjoint_uLabels hVC hblk (hfB_mem j)
              (fun h => hnot (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, by rw [hσ_succ j]⟩)))) (u - 1)
              (by rw [(blkB_props ⟨hT'sub hu, (hTev u (hT'sub hu)).1⟩ ⟨hT'sub hv, (hTev v (hT'sub hv)).1⟩
                (fun z hz => ⟨hT'sub (hxs z hz), (hTev z (hT'sub (hxs z hz))).1⟩)).2.2.2.1]; simp)
              (by rw [(blkB_props ⟨hT'sub (hBT (eB (u0_i.succAbove j)).property), (hTev _ (hT'sub (hBT (eB (u0_i.succAbove j)).property))).1⟩
                ⟨hT'sub (hBT (eB (fB_sub j)).property), (hTev _ (hT'sub (hBT (eB (fB_sub j)).property))).1⟩
                (fun z hz => ⟨hT'sub (hfB_T' j z hz), (hTev z (hT'sub (hfB_T' j z hz))).1⟩)).2.2.2.1, hjeq]; simp)).elim
      have hact_intU_perm : (actBlocks.flatMap Block.intU).Perm
          (2 :: (L_rest ++ (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val))) := by
        simp only [actBlocks, L_rest, List.flatMap_cons,
          (blkU1_props hxs1_T).2.2.2.2.2.1,
          (blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.2.2.1]
        have q0 : (xs1 ++ (xs2 ++ [2] ++ xs3 ++ xs4 ++ [v0])).Perm (2 :: (xs1 ++ xs2 ++ xs3 ++ xs4 ++ [v0])) := by
          simpa [List.append_assoc] using List.perm_middle (a := 2) (l₁ := xs1 ++ xs2) (l₂ := xs3 ++ xs4 ++ [v0])
        rw [← List.append_assoc]
        refine (q0.append (blkB_list_intU_perm c (fun j => (eB (u0_i.succAbove j)).val)
          (fun j => (eB (σ (u0_i.succAbove j))).val) xsB
          (fun j => ⟨hT'sub (hBT (eB (u0_i.succAbove j)).property), (hTev _ (hT'sub (hBT (eB (u0_i.succAbove j)).property))).1⟩)
          (fun j => ⟨hT'sub (hBT (eB (σ (u0_i.succAbove j))).property), (hTev _ (hT'sub (hBT (eB (σ (u0_i.succAbove j))).property))).1⟩)
          (fun j z hz => ⟨hT'sub (hfB_T' j z hz), (hTev z (hT'sub (hfB_T' j z hz))).1⟩))).trans ?_
        simp only [List.cons_append, List.append_assoc]
        apply List.Perm.cons; apply List.Perm.append_left; apply List.Perm.append_left
        apply List.Perm.append_left; apply List.Perm.append_left
        simpa [List.append_assoc] using (List.perm_middle (a := v0) (l₁ := (List.ofFn xsB).flatten)
          (l₂ := List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val)).symm
      have hB_v_perm : (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val).Perm B.toList := by
        rw [← hσ_u0]
        exact (cons_succAbove_perm (fun i => (eB (σ i)).val) u0_i).trans (list_ofFn_perm_finset_toList eB σ)
      have hnd_sp : (L_rest ++ B.toList).Nodup :=
        ((List.Perm.refl L_rest).append hB_v_perm).nodup_iff.mp
          (List.nodup_cons.mp (hact_intU_perm.nodup_iff.mp (act_sub_validCanon_intU_nodup hVC hact_sub hact_nd))).2
      have hLrest_nd : L_rest.Nodup := (List.nodup_append.mp hnd_sp).1
      have hLrest_toFinset : L_rest.toFinset = T' \ B := by
        ext x; simp only [List.mem_toFinset, Finset.mem_sdiff]
        constructor
        · intro hxL
          have hxT' : x ∈ T' := by
            simp only [L_rest, List.mem_append] at hxL
            rcases hxL with (((h1 | h2) | h3) | h4) | hxf
            · exact hxs1_T' x h1
            · exact hxs2_T' x h2
            · exact hxs3_T' x h3
            · exact hxs4_T' x h4
            · obtain ⟨xs, hxs_m, hxxs⟩ := List.mem_flatten.mp hxf
              obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hxs_m; exact hfB_T' j x hxxs
          exact ⟨hxT', fun hxB => (List.nodup_append.mp hnd_sp).2.2 x hxL x (Finset.mem_toList.mpr hxB) rfl⟩
        · rintro ⟨hxT', hxnB⟩
          have hx_int : x ∈ ℬ.toList.flatMap Block.intU := by
            rw [← List.mem_toFinset, hVC.2.2.2.1]; exact hT'sub hxT'
          obtain ⟨blk, hblk_l, hxi⟩ := List.mem_flatMap.mp hx_int
          have hblk := Finset.mem_toList.mp hblk_l
          by_cases ha : blk ∈ actBlocks
          · have hmem := hact_intU_perm.subset (List.mem_flatMap.mpr ⟨blk, ha, hxi⟩)
            rcases List.mem_cons.mp hmem with rfl | htail
            · exact (h2notT' hxT').elim
            · rcases List.mem_append.mp htail with hL | hB'
              · exact hL
              · exact (hxnB (Finset.mem_toList.mp (hB_v_perm.subset hB'))).elim
          · obtain ⟨y, hy, rfl⟩ := hrest_iso blk hblk ha
            have hy1 : 0 < y := by have := (mem_Icc.mp (Finset.mem_sdiff.mp hy).1).1; omega
            rw [(blkIso_props (T := T) hy1).2.2.2.2.2.1] at hxi; simp at hxi
      obtain ⟨πR, hπR⟩ := perm_of_nodup_toFinset_eq eR hLrest_nd hLrest_toFinset
      let f_all : Fin (4 + c) → List ℕ := Fin.addCases ![xs1, xs2, xs3, xs4] xsB
      let rs : Fin (4 + c) → ℕ := fun k => (f_all k).length
      have hf_flat : (List.ofFn f_all).flatten = L_rest := by
        rw [list_ofFn_add, List.flatten_append]
        simp [f_all, List.ofFn_succ, L_rest, List.append_assoc]
      have hrs_mem : rs ∈ weakComp (4 + c) (m' - (c + 1)) := by
        rw [mem_weakComp]
        have hlen : L_rest.length = m' - (c + 1) := by rw [← hπR]; simp
        have hsum : (∑ k, rs k) = (List.ofFn f_all).flatten.length := by
          rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]; rfl
        rw [hsum, hf_flat, hlen]
      have hslice_eq : sliceFin rs L_rest = f_all := by
        rw [← hf_flat]; exact sliceFin_of_flatten f_all
      refine ⟨⟨c, B, u0_i, σ, πR, rs⟩, mem_sigma.mpr ⟨mem_range.mpr hc_lt,
        mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hBT, hBcard⟩,
          mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, hrs_mem⟩⟩⟩⟩⟩, ?_⟩
      simp only [toCanon]; rw [dif_pos ⟨hBT, hBcard⟩]
      have hL_eq_build : buildL c B hBT hBcard u0_i σ πR rs = actBlocks ++ (isoSet n T B).toList.map blkIso := by
        dsimp only [buildL, actBlocks]; rw [hπR, hslice_eq]
        simp only [f_all, Fin.addCases_left, Fin.addCases_right]
        change (blkU1 xs1 :: blkP2 (eB u0_i).val xs2 xs3 xs4 (eB (σ u0_i)).val :: _) ++ _ = _
        rw [hu0_eq, hσ_u0]
      rw [hL_eq_build]
      refine validCanon_eq_act_append_iso hVC hact_sub hrest_iso fun x hx hx_iso => ?_
      obtain ⟨blk', hblk', hxu⟩ := List.mem_flatMap.mp hx
      simp only [actBlocks, List.mem_cons, List.mem_ofFn] at hblk'
      rcases hblk' with rfl | rfl | ⟨j, rfl⟩
      · rw [(blkU1_props hxs1_T).2.2.2.1, List.mem_cons] at hxu
        rcases hxu with rfl | h
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_self 1 _)
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs1_T x h).1))
      · rw [(blkP2_props h2T hu0_T hv0_T hxs2_T hxs3_T hxs4_T).2.2.2.1] at hxu
        simp only [List.mem_append, List.mem_singleton] at hxu
        rcases hxu with (((((rfl | h) | rfl) | h) | h) | rfl)
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨u0, hu0_B, rfl⟩)))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs2_T x h).1))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h2T))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs3_T x h).1))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs4_T x h).1))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ hv0_T.1))
      · rw [(blkB_props ⟨hT'sub (hBT (eB (u0_i.succAbove j)).property), (hTev _ (hT'sub (hBT (eB (u0_i.succAbove j)).property))).1⟩
          ⟨hT'sub (hBT (eB (σ (u0_i.succAbove j))).property), (hTev _ (hT'sub (hBT (eB (σ (u0_i.succAbove j))).property))).1⟩
          (fun z hz => ⟨hT'sub (hfB_T' j z hz), (hTev z (hT'sub (hfB_T' j z hz))).1⟩)).2.2.2.1,
          List.mem_append, List.mem_cons, List.mem_singleton] at hxu
        rcases hxu with (rfl | hxi) | rfl
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(eB (u0_i.succAbove j)).val, (eB (u0_i.succAbove j)).property, rfl⟩)))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hT'sub (hfB_T' j x hxi))))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hT'sub (hBT (eB (σ (u0_i.succAbove j))).property))))
    · intro p hp
      obtain ⟨_, hfib⟩ := mem_sigma.mp hp; obtain ⟨hBpc, hrest⟩ := mem_sigma.mp hfib
      obtain ⟨hBT, hBcard⟩ := mem_powersetCard.mp hBpc
      have hrs := (mem_product.mp (mem_product.mp (mem_product.mp hrest).2).2).2
      simp only [toCanon, dif_pos (And.intro hBT hBcard)]
      exact (hbuild_props p.1 p.2.1 hBT hBcard p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 hrs).2.symm
  rw [hsum_bij, mul_assoc (Z * hPS ^ 2) fPS a2PS,
    coeff_mul_Z_hPS_sq_eq_weakComp (fPS * a2PS) 4 m' _ coeff_fPS_mul_a2PS_eq_sum]
  rw [Finset.sum_neg_distrib, mul_neg]
  congr 1
  dsimp only [paramS2]; rw [my_sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [mem_range] at hc
  dsimp only [fiberS2]
  have hcol := sum_sigma_prod4 (T'.powersetCard (c + 1)) (univ : Finset (Fin (c + 1)))
    (univ : Finset (Perm (Fin (c + 1)))) (univ : Finset (Perm (Fin (m' - (c + 1)))))
    (weakComp (4 + c) (m' - (c + 1)))
    (fun rs => Polynomial.X ^ (n / 2 - (m' + 1)) *
      (wf (rs (Fin.castAdd c 0)) *
        (Polynomial.C ((-1 : ℤ) ^ (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 3))) *
          (if Odd (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3))
            then Polynomial.X else 1))) *
      ∏ j : Fin c, wg (rs (Fin.natAdd 4 j) + 1))
  rw [hcol]
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have hfac : m'.choose (c + 1) * (c + 1).factorial * (m' - (c + 1)).factorial = m'.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hmul_out :
      ∑ rs ∈ weakComp (4 + c) (m' - (c + 1)),
        Polynomial.X ^ (n / 2 - (m' + 1)) *
          (wf (rs (Fin.castAdd c 0)) *
            (Polynomial.C ((-1 : ℤ) ^ (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 3))) *
              (if Odd (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3))
                then Polynomial.X else 1))) *
          ∏ j : Fin c, wg (rs (Fin.natAdd 4 j) + 1) =
      Polynomial.X ^ (n / 2 - (m' + 1)) *
        ∑ rs ∈ weakComp (4 + c) (m' - (c + 1)),
          (wf (rs (Fin.castAdd c 0)) *
            (Polynomial.C ((-1 : ℤ) ^ (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 3))) *
              (if Odd (rs (Fin.castAdd c 1) + rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3))
                then Polynomial.X else 1))) *
          ∏ j : Fin c, wg (rs (Fin.natAdd 4 j) + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hmul_out]
  have hcast : (m'.choose (c + 1) : PY) * ((c + 1).factorial : PY) * ((m' - (c + 1)).factorial : PY) =
      Polynomial.C (m'.factorial : ℤ) := by
    rw [← hfac, map_natCast]; push_cast; rfl
  rw [← hcast]; ring
/- Case C: 2 ∈ T — Pattern 3 (S3), polyQ_caseC, polyQ_eq, and final assembly -/

lemma polyQ_caseC_S3 {n : ℕ} {T : Finset ℕ} (hT : T ⊆ dyadicL n) (h2T : 2 ∈ T) :
    let T' := T.erase 2
    let m' := T'.card
    let S3 := (validCanonFinset n T).filter fun ℬ => ¬∃ b ∈ ℬ, 2 ∈ b.intU ∧ 2 ∈ b.intV
    ∑ ℬ ∈ S3, Polynomial.C (canonSign ℬ) * Polynomial.X ^ canonJ ℬ =
      Polynomial.C (m'.factorial : ℤ) * Polynomial.X ^ (n / 2 - (m' + 1)) *
        PowerSeries.coeff m' (Z * hPS ^ 2 * a3PS) := by
  intro T' m' S3
  have hT'sub : T' ⊆ T := Finset.erase_subset 2 T
  have h2notT' : 2 ∉ T' := Finset.notMem_erase 2 T
  have hTcard : T.card = m' + 1 := (Finset.card_erase_add_one h2T).symm
  have hTev : ∀ t ∈ T, 2 ≤ t ∧ Even t := fun t ht =>
    ⟨(dyadicL_even (hT ht)).1, (dyadicL_even (hT ht)).2.1⟩
  have hT'ge4 : ∀ t ∈ T', 4 ≤ t ∧ Even t ∧ t ≤ n := fun t ht => by
    obtain ⟨hne2, htT⟩ := Finset.mem_erase.mp ht
    obtain ⟨h2, ⟨k, hk⟩, hle⟩ := dyadicL_even (hT htT)
    exact ⟨by omega, ⟨k, hk⟩, hle⟩
  have hn_ge2 : 2 ≤ n := (dyadicL_even (hT h2T)).2.2
  have hT_perm : (2 :: T'.toList).Perm T.toList := by
    have hnd : (2 :: T'.toList).Nodup :=
      List.nodup_cons.mpr ⟨by simpa using h2notT', Finset.nodup_toList T'⟩
    rw [List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList T)]
    intro x; simp only [List.mem_cons, Finset.mem_toList, T', Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hx => hx ▸ h2T) And.right,
      fun hx => if h : x = 2 then Or.inl h else Or.inr ⟨h, hx⟩⟩
  let eB_fn : ∀ (c : ℕ) (B : Finset ℕ) (_ : B.card = c + 1), Fin (c + 1) ≃ B :=
    fun _ B hB => (B.equivFin.trans (finCongr hB)).symm
  let eR_fn : ∀ (c : ℕ) (B : Finset ℕ) (_ : B ⊆ T') (_ : B.card = c + 1), Fin (m' - (c + 1)) ≃ (T' \ B : Finset ℕ) :=
    fun _ B hBT hB =>
      ((T' \ B).equivFin.trans (finCongr (by rw [Finset.card_sdiff_of_subset hBT, hB]))).symm
  let buildL : ∀ (c : ℕ) (B : Finset ℕ) (hBT : B ⊆ T') (hB : B.card = c + 1)
      (u0_i : Fin (c + 1)) (σ : Perm (Fin (c + 1))) (πR : Perm (Fin (m' - (c + 1))))
      (rs : Fin (4 + c) → ℕ), List Block :=
    fun c B hBT hB u0_i σ πR rs =>
      let eB := eB_fn c B hB
      let eR := eR_fn c B hBT hB
      let L_rest := List.ofFn fun j : Fin (m' - (c + 1)) => (eR (πR j)).val
      let xs1 := sliceFin rs L_rest (Fin.castAdd c 0)
      let xs2 := sliceFin rs L_rest (Fin.castAdd c 1)
      let xs3 := sliceFin rs L_rest (Fin.castAdd c 2)
      let xs4 := sliceFin rs L_rest (Fin.castAdd c 3)
      let xsB : Fin c → List ℕ := fun j => sliceFin rs L_rest (Fin.natAdd 4 j)
      blkP3a xs1 xs2 (eB (σ u0_i)).val :: blkP3b (eB u0_i).val xs3 xs4 ::
        (List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (σ (u0_i.succAbove j))).val) ++
        (isoSet n T B).toList.map blkIso
  have hbuild_props : ∀ (c : ℕ) (B : Finset ℕ) (hBT : B ⊆ T') (hB : B.card = c + 1)
      (u0_i : Fin (c + 1)) (σ : Perm (Fin (c + 1))) (πR : Perm (Fin (m' - (c + 1))))
      (rs : Fin (4 + c) → ℕ) (hrs : rs ∈ weakComp (4 + c) (m' - (c + 1))),
      let L := buildL c B hBT hB u0_i σ πR rs
      L.toFinset ∈ S3 ∧
      Polynomial.C (canonSign L.toFinset) * Polynomial.X ^ canonJ L.toFinset =
        Polynomial.X ^ (n / 2 - (m' + 1)) *
          ((Polynomial.C ((-1 : ℤ) ^ rs (Fin.castAdd c 1)) *
            (if Even (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 1)) then Polynomial.X else 1)) *
          (Polynomial.C ((-1 : ℤ) ^ rs (Fin.castAdd c 2)) *
            (if Even (rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3)) then Polynomial.X else 1))) *
          ∏ j : Fin c, wg (rs (Fin.natAdd 4 j) + 1) := by
    intro c B hBT hB u0_i σ πR rs hrs L
    let eB := eB_fn c B hB; let eR := eR_fn c B hBT hB
    let L_rest := List.ofFn fun j : Fin (m' - (c + 1)) => (eR (πR j)).val
    let xs1 := sliceFin rs L_rest (Fin.castAdd c 0)
    let xs2 := sliceFin rs L_rest (Fin.castAdd c 1)
    let xs3 := sliceFin rs L_rest (Fin.castAdd c 2)
    let xs4 := sliceFin rs L_rest (Fin.castAdd c 3)
    let xsB : Fin c → List ℕ := fun j => sliceFin rs L_rest (Fin.natAdd 4 j)
    let u0 := (eB u0_i).val; let v0 := (eB (σ u0_i)).val
    have hL_eq : L = blkP3a xs1 xs2 v0 :: blkP3b u0 xs3 xs4 ::
        (List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (σ (u0_i.succAbove j))).val) ++
        (isoSet n T B).toList.map blkIso := rfl
    have hLrest_len : L_rest.length = m' - (c + 1) := by simp [L_rest]
    have hrs_sum : (∑ i, rs i) = L_rest.length := by rw [hLrest_len]; exact mem_weakComp.mp hrs
    have hflat_rest : (xs1 ++ xs2 ++ xs3 ++ xs4) ++ (List.ofFn xsB).flatten = L_rest := by
      have h1 := sliceFin_flatten rs L_rest hrs_sum
      rw [list_ofFn_add, List.flatten_append] at h1
      simpa [xs1, xs2, xs3, xs4, xsB, List.ofFn_succ, List.append_assoc] using h1
    have hr1 : xs1.length = rs (Fin.castAdd c 0) := sliceFin_length rs L_rest hrs_sum _
    have hr2 : xs2.length = rs (Fin.castAdd c 1) := sliceFin_length rs L_rest hrs_sum _
    have hr3 : xs3.length = rs (Fin.castAdd c 2) := sliceFin_length rs L_rest hrs_sum _
    have hr4 : xs4.length = rs (Fin.castAdd c 3) := sliceFin_length rs L_rest hrs_sum _
    have hrB : ∀ j : Fin c, (xsB j).length = rs (Fin.natAdd 4 j) := fun j => sliceFin_length rs L_rest hrs_sum _
    have hLrest_perm : L_rest.Perm (T' \ B).toList := list_ofFn_perm_finset_toList eR πR
    have hLrest_nd : L_rest.Nodup := hLrest_perm.nodup_iff.mpr (Finset.nodup_toList _)
    have hsub_R : ∀ x, x ∈ xs1 ∨ x ∈ xs2 ∨ x ∈ xs3 ∨ x ∈ xs4 ∨ (∃ j, x ∈ xsB j) → x ∈ T' \ B := by
      intro x hx; apply Finset.mem_toList.mp; apply hLrest_perm.subset; rw [← hflat_rest]
      rcases hx with h | h | h | h | ⟨j, h⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
      · exact List.mem_append_left _ (List.mem_append_right _ h)
      · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨xsB j, List.mem_ofFn.mpr ⟨j, rfl⟩, h⟩)
    have hxs1_T : ∀ x ∈ xs1, x ∈ T ∧ 2 ≤ x := fun x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inl hx))).1; ⟨ht, (hTev x ht).1⟩
    have hxs2_T : ∀ x ∈ xs2, x ∈ T ∧ 2 ≤ x := fun x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inl hx)))).1; ⟨ht, (hTev x ht).1⟩
    have hxs3_T : ∀ x ∈ xs3, x ∈ T ∧ 2 ≤ x := fun x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inl hx))))).1; ⟨ht, (hTev x ht).1⟩
    have hxs4_T : ∀ x ∈ xs4, x ∈ T ∧ 2 ≤ x := fun x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inr (Or.inl hx)))))).1; ⟨ht, (hTev x ht).1⟩
    have hxsB_T : ∀ j : Fin c, ∀ x ∈ xsB j, x ∈ T ∧ 2 ≤ x := fun j x hx =>
      have ht := hT'sub (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hx⟩)))))).1; ⟨ht, (hTev x ht).1⟩
    have heB_T : ∀ i : Fin (c + 1), (eB i).val ∈ T ∧ 2 ≤ (eB i).val := fun i =>
      have ht := hT'sub (hBT (eB i).property); ⟨ht, (hTev _ ht).1⟩
    have hu0_T : u0 ∈ T ∧ 2 ≤ u0 := heB_T u0_i
    have hv0_T : v0 ∈ T ∧ 2 ≤ v0 := heB_T (σ u0_i)
    have hBT_T : B ⊆ T := hBT.trans hT'sub
    have hBge4 : ∀ u ∈ B, 4 ≤ u := fun u hu => (hT'ge4 u (hBT hu)).1
    have hL_nd : L.Nodup := by
      apply nodup_of_head_inj
      have hmap : L.map (fun blk => blk.vs.head?) =
          some 1 :: ((some (u0 - 1) :: List.ofFn fun j : Fin c => some ((eB (u0_i.succAbove j)).val - 1)) ++
            (isoSet n T B).toList.map some) := by
        rw [hL_eq]; simp [blkP3a, blkP3b, blkB, blkIso, Function.comp_def, List.cons_append]
      rw [hmap, List.nodup_cons, List.nodup_append]
      have hndB : (some (u0 - 1) :: List.ofFn fun j : Fin c => some ((eB (u0_i.succAbove j)).val - 1)).Nodup := by
        rw [List.nodup_cons, List.mem_ofFn, List.nodup_ofFn]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, hj⟩; simp only [Option.some.injEq] at hj
          have h1 := hBge4 _ (eB u0_i).property; have h2 := hBge4 _ (eB (u0_i.succAbove j)).property
          exact u0_i.succAbove_ne j (eB.injective (Subtype.ext (by omega)))
        · intro i j hij; simp only [Option.some.injEq] at hij
          have h1 := hBge4 _ (eB (u0_i.succAbove i)).property; have h2 := hBge4 _ (eB (u0_i.succAbove j)).property
          exact u0_i.succAbove_right_injective (eB.injective (Subtype.ext (by omega)))
      refine ⟨?_, hndB, (Finset.nodup_toList _).map (fun _ _ h => Option.some.inj h), ?_⟩
      · intro hm; rw [List.mem_append, List.mem_cons, List.mem_ofFn, List.mem_map] at hm
        rcases hm with (h0 | ⟨j, hj⟩) | ⟨x, hx, hxe⟩
        · simp only [Option.some.injEq] at h0; have := hBge4 _ (eB u0_i).property; omega
        · simp only [Option.some.injEq] at hj; have := hBge4 _ (eB (u0_i.succAbove j)).property; omega
        · simp only [Option.some.injEq] at hxe; subst hxe
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2 (Finset.mem_insert_self 1 _)
      · intro a ha d hd had; subst had
        obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hd
        rcases List.mem_cons.mp ha with rfl | hj
        · simp only [Option.some.injEq] at hxe
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2
            (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨u0, (eB u0_i).property, hxe.symm⟩)))
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hj; simp only [Option.some.injEq] at hxe
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2
            (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(eB (u0_i.succAbove j)).val, (eB (u0_i.succAbove j)).property, hxe.symm⟩)))
    have hL_blk : ∀ blk ∈ L, blk.valid ∧ blk.splitOk T ∧ blk.isUV = true := by
      intro blk hblk; rw [hL_eq] at hblk
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_map] at hblk
      rcases hblk with rfl | rfl | ⟨j, rfl⟩ | ⟨x, hx, rfl⟩
      · have hp := blkP3a_props h2T hv0_T hxs1_T hxs2_T; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      · have hp := blkP3b_props h2T hu0_T hxs3_T hxs4_T; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      · have hp := blkB_props (heB_T (u0_i.succAbove j)) (heB_T (σ (u0_i.succAbove j))) (hxsB_T j)
        exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      · have hx1 : 0 < x := by
          have := (mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1).1; omega
        have hp := blkIso_props (T := T) hx1; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have hperm_Icc := isoSet_partition_perm hT hBT_T hBge4 (by omega)
    have hB_u_perm : (u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val).Perm B.toList :=
      (cons_succAbove_perm (fun i => (eB i).val) u0_i).trans (by simpa using list_ofFn_perm_finset_toList eB 1)
    have hB_v_perm : (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val).Perm B.toList :=
      (cons_succAbove_perm (fun i => (eB (σ i)).val) u0_i).trans (list_ofFn_perm_finset_toList eB σ)
    have hBm1_u_perm : ((u0 - 1) :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val - 1).Perm
        (B.image (· - 1)).toList :=
      (cons_succAbove_perm (fun i => (eB i).val - 1) u0_i).trans (by simpa using perm_image_sub_one hBge4 eB 1)
    have hBm1_v_perm : ((v0 - 1) :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val - 1).Perm
        (B.image (· - 1)).toList :=
      (cons_succAbove_perm (fun i => (eB (σ i)).val - 1) u0_i).trans (perm_image_sub_one hBge4 eB σ)
    have hperm_TB_v : (2 :: (L_rest ++ (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val))).Perm T.toList :=
      (List.Perm.cons 2 ((hLrest_perm.append hB_v_perm).trans (perm_sdiff_union hBT))).trans hT_perm
    have hperm_TB_u : (2 :: (L_rest ++ (u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val))).Perm T.toList :=
      (List.Perm.cons 2 ((hLrest_perm.append hB_u_perm).trans (perm_sdiff_union hBT))).trans hT_perm
    have hflat_B_u := blkB_list_uLabels_perm c (fun j => (eB (u0_i.succAbove j)).val)
      (fun j => (eB (σ (u0_i.succAbove j))).val) xsB
    have hflat_B_v := blkB_list_vLabels_perm c (fun j => (eB (u0_i.succAbove j)).val)
      (fun j => (eB (σ (u0_i.succAbove j))).val) xsB
    have hL_uP : (L.flatMap Block.uLabels).Perm ((List.range n).map (· + 1)) := by
      have hp3a := blkP3a_props h2T hv0_T hxs1_T hxs2_T
      have hp3b := blkP3b_props h2T hu0_T hxs3_T hxs4_T
      rw [hL_eq]
      simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, hp3a.2.2.2.1, hp3b.2.2.2.1, isoList_uLabels]
      have p_pre : (([1] ++ xs1 ++ xs2 ++ [v0]) ++ ([u0 - 1] ++ xs3 ++ [2] ++ xs4)).Perm
          (1 :: 2 :: (xs1 ++ xs2 ++ xs3 ++ xs4) ++ [v0, u0 - 1]) := by
        simp only [List.cons_append, List.append_assoc]; apply List.Perm.cons
        have q1 : (xs1 ++ (xs2 ++ v0 :: (u0 - 1) :: (xs3 ++ 2 :: xs4))).Perm
            (v0 :: (u0 - 1) :: (xs1 ++ xs2 ++ xs3 ++ 2 :: xs4)) := by
          have s1 : ((xs1 ++ xs2) ++ (v0 :: (u0 - 1) :: (xs3 ++ 2 :: xs4))).Perm
              ((v0 :: (u0 - 1) :: []) ++ ((xs1 ++ xs2) ++ (xs3 ++ 2 :: xs4))) := by
            have := (List.perm_append_comm (l₁ := xs1 ++ xs2) (l₂ := [v0, u0 - 1])).append_right (xs3 ++ 2 :: xs4)
            simpa [List.append_assoc] using this
          simpa [List.append_assoc] using s1
        refine q1.trans ?_
        have q2 : (v0 :: (u0 - 1) :: (xs1 ++ xs2 ++ xs3 ++ 2 :: xs4)).Perm
            ((xs1 ++ xs2 ++ xs3 ++ 2 :: xs4) ++ [v0, u0 - 1]) := by
          simpa [List.append_assoc] using List.perm_append_comm (l₁ := [v0, u0 - 1]) (l₂ := xs1 ++ xs2 ++ xs3 ++ 2 :: xs4)
        refine q2.trans ?_
        have q3 : (xs1 ++ xs2 ++ xs3 ++ 2 :: xs4).Perm (2 :: (xs1 ++ xs2 ++ xs3 ++ xs4)) := by
          simpa [List.append_assoc] using List.perm_middle (a := 2) (l₁ := xs1 ++ xs2 ++ xs3) (l₂ := xs4)
        simpa [List.append_assoc] using q3.append_right [v0, u0 - 1]
      have p1 : (([1] ++ xs1 ++ xs2 ++ [v0]) ++ (([u0 - 1] ++ xs3 ++ [2] ++ xs4) ++
          ((List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j)
            (eB (σ (u0_i.succAbove j))).val).flatMap Block.uLabels ++ (isoSet n T B).toList))).Perm
          (([1] ++ (2 :: (L_rest ++ (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val))) ++
            ((u0 - 1) :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val - 1)) ++ (isoSet n T B).toList) := by
        have hassoc : ∀ (a b c d : List ℕ), a ++ (b ++ (c ++ d)) = ((a ++ b) ++ c) ++ d := by
          intros; simp [List.append_assoc]
        rw [hassoc]; apply List.Perm.append_right
        refine (p_pre.append hflat_B_u).trans ?_
        rw [← hflat_rest]; simp only [List.cons_append, List.append_assoc]
        apply List.Perm.cons; apply List.Perm.cons
        apply List.Perm.append_left; apply List.Perm.append_left; apply List.Perm.append_left; apply List.Perm.append_left
        let B1 := List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val - 1
        let F := (List.ofFn xsB).flatten
        let B2 := List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val
        change (v0 :: (u0 - 1) :: (B1 ++ (F ++ B2))).Perm (F ++ v0 :: (B2 ++ (u0 - 1) :: B1))
        have r1 : (v0 :: (u0 - 1) :: (B1 ++ (F ++ B2))).Perm (v0 :: (F ++ B2 ++ (u0 - 1) :: B1)) := by
          apply List.Perm.cons
          have : (((u0 - 1) :: B1) ++ (F ++ B2)).Perm ((F ++ B2) ++ ((u0 - 1) :: B1)) := List.perm_append_comm
          simpa [List.append_assoc] using this
        refine r1.trans ?_
        simpa [List.append_assoc] using (List.perm_middle (a := v0) (l₁ := F) (l₂ := B2 ++ (u0 - 1) :: B1)).symm
      have p2 : (([1] ++ (2 :: (L_rest ++ (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val))) ++
            ((u0 - 1) :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val - 1)) ++ (isoSet n T B).toList).Perm
          (({1} : Finset ℕ).toList ++ T.toList ++ (B.image (· - 1)).toList ++ (isoSet n T B).toList) := by
        rw [show ([1] : List ℕ) = ({1} : Finset ℕ).toList by simp]
        exact (((List.Perm.refl _).append hperm_TB_v).append hBm1_u_perm).append (List.Perm.refl _)
      exact (p1.trans p2).trans hperm_Icc
    have hL_vP : (L.flatMap Block.vLabels).Perm ((List.range n).map (· + 1)) := by
      have hp3a := blkP3a_props h2T hv0_T hxs1_T hxs2_T
      have hp3b := blkP3b_props h2T hu0_T hxs3_T hxs4_T
      rw [hL_eq]
      simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, hp3a.2.2.2.2.1, hp3b.2.2.2.2.1, isoList_vLabels]
      have p_pre : ((xs1 ++ [2] ++ xs2 ++ [v0 - 1]) ++ ([u0] ++ xs3 ++ xs4 ++ [1])).Perm
          (1 :: 2 :: (xs1 ++ xs2 ++ xs3 ++ xs4) ++ [u0, v0 - 1]) := by
        have q0 : ((xs1 ++ [2] ++ xs2 ++ [v0 - 1]) ++ ([u0] ++ xs3 ++ xs4 ++ [1])).Perm
            (1 :: ((xs1 ++ [2] ++ xs2 ++ [v0 - 1]) ++ ([u0] ++ xs3 ++ xs4))) := by
          have := List.perm_append_comm (l₁ := (xs1 ++ [2] ++ xs2 ++ [v0 - 1]) ++ ([u0] ++ xs3 ++ xs4)) (l₂ := [1])
          simpa [List.append_assoc] using this
        refine q0.trans (List.Perm.cons 1 ?_)
        have q1 : ((xs1 ++ [2] ++ xs2 ++ [v0 - 1]) ++ ([u0] ++ xs3 ++ xs4)).Perm
            (2 :: (xs1 ++ xs2 ++ [v0 - 1, u0] ++ xs3 ++ xs4)) := by
          simp [List.append_assoc]
        refine q1.trans (List.Perm.cons 2 ?_)
        have q2 : (xs1 ++ xs2 ++ [v0 - 1, u0] ++ xs3 ++ xs4).Perm
            ((xs1 ++ xs2 ++ xs3 ++ xs4) ++ [v0 - 1, u0]) := by
          have := (List.perm_append_comm (l₁ := [v0 - 1, u0]) (l₂ := xs3 ++ xs4)).append_left (xs1 ++ xs2)
          simpa [List.append_assoc] using this
        refine q2.trans (List.Perm.append_left _ ?_)
        exact List.Perm.swap u0 (v0 - 1) []
      have p1 : ((xs1 ++ [2] ++ xs2 ++ [v0 - 1]) ++ (([u0] ++ xs3 ++ xs4 ++ [1]) ++
          ((List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j)
            (eB (σ (u0_i.succAbove j))).val).flatMap Block.vLabels ++ (isoSet n T B).toList))).Perm
          (([1] ++ (2 :: (L_rest ++ (u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val))) ++
            ((v0 - 1) :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val - 1)) ++ (isoSet n T B).toList) := by
        have hassoc : ∀ (a b c d : List ℕ), a ++ (b ++ (c ++ d)) = ((a ++ b) ++ c) ++ d := by
          intros; simp [List.append_assoc]
        rw [hassoc]; apply List.Perm.append_right
        refine (p_pre.append hflat_B_v).trans ?_
        rw [← hflat_rest]; simp only [List.cons_append, List.append_assoc]
        apply List.Perm.cons; apply List.Perm.cons
        apply List.Perm.append_left; apply List.Perm.append_left; apply List.Perm.append_left; apply List.Perm.append_left
        let B1 := List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val
        let F := (List.ofFn xsB).flatten
        let B2 := List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val - 1
        change (u0 :: (v0 - 1) :: (B1 ++ (F ++ B2))).Perm (F ++ u0 :: (B1 ++ (v0 - 1) :: B2))
        have r1 : (u0 :: (v0 - 1) :: (B1 ++ (F ++ B2))).Perm (u0 :: (B1 ++ F ++ (v0 - 1) :: B2)) := by
          apply List.Perm.cons
          simpa [List.append_assoc] using (List.perm_middle (a := v0 - 1) (l₁ := B1 ++ F) (l₂ := B2)).symm
        refine r1.trans ?_
        have r3 : ((u0 :: B1) ++ F).Perm (F ++ (u0 :: B1)) := List.perm_append_comm
        simpa [List.append_assoc] using r3.append_right ((v0 - 1) :: B2)
      have p2 : (([1] ++ (2 :: (L_rest ++ (u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val))) ++
            ((v0 - 1) :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val - 1)) ++ (isoSet n T B).toList).Perm
          (({1} : Finset ℕ).toList ++ T.toList ++ (B.image (· - 1)).toList ++ (isoSet n T B).toList) := by
        rw [show ([1] : List ℕ) = ({1} : Finset ℕ).toList by simp]
        exact (((List.Perm.refl _).append hperm_TB_u).append hBm1_v_perm).append (List.Perm.refl _)
      exact (p1.trans p2).trans hperm_Icc
    have hL_iU : (L.flatMap Block.intU).toFinset = T := by
      have hp : (L.flatMap Block.intU).Perm T.toList := by
        rw [hL_eq]
        simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
          (blkP3a_props h2T hv0_T hxs1_T hxs2_T).2.2.2.2.2.1,
          (blkP3b_props h2T hu0_T hxs3_T hxs4_T).2.2.2.2.2.1, isoList_intU, List.append_nil]
        have q0 : ((xs1 ++ xs2 ++ [v0]) ++ (xs3 ++ [2] ++ xs4)).Perm
            (2 :: (xs1 ++ xs2 ++ xs3 ++ xs4 ++ [v0])) := by
          have s1 : ((xs1 ++ xs2 ++ [v0]) ++ (xs3 ++ [2] ++ xs4)).Perm
              (2 :: ((xs1 ++ xs2 ++ [v0]) ++ (xs3 ++ xs4))) := by
            simpa [List.append_assoc] using List.perm_middle (a := 2) (l₁ := xs1 ++ xs2 ++ [v0] ++ xs3) (l₂ := xs4)
          refine s1.trans (List.Perm.cons 2 ?_)
          have s2 : ([v0] ++ (xs3 ++ xs4)).Perm ((xs3 ++ xs4) ++ [v0]) := List.perm_append_comm
          simpa [List.append_assoc] using s2.append_left (xs1 ++ xs2)
        have hbU := blkB_list_intU_perm c (fun j => (eB (u0_i.succAbove j)).val)
          (fun j => (eB (σ (u0_i.succAbove j))).val) xsB
          (fun j => heB_T (u0_i.succAbove j)) (fun j => heB_T (σ (u0_i.succAbove j))) hxsB_T
        have hstep : ((xs1 ++ xs2 ++ [v0]) ++ ((xs3 ++ [2] ++ xs4) ++
            (List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j)
              (eB (σ (u0_i.succAbove j))).val).flatMap Block.intU)).Perm
            (2 :: (L_rest ++ (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val))) := by
          rw [← List.append_assoc]; refine (q0.append hbU).trans ?_
          rw [← hflat_rest]; simp only [List.cons_append, List.append_assoc]
          apply List.Perm.cons; apply List.Perm.append_left; apply List.Perm.append_left
          apply List.Perm.append_left; apply List.Perm.append_left
          simpa [List.append_assoc] using (List.perm_middle (a := v0) (l₁ := (List.ofFn xsB).flatten)
            (l₂ := List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val)).symm
        exact hstep.trans hperm_TB_v
      ext x; simp only [List.mem_toFinset, hp.mem_iff, Finset.mem_toList]
    have hL_iV : (L.flatMap Block.intV).toFinset = T := by
      have hp : (L.flatMap Block.intV).Perm T.toList := by
        rw [hL_eq]
        simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
          (blkP3a_props h2T hv0_T hxs1_T hxs2_T).2.2.2.2.2.2,
          (blkP3b_props h2T hu0_T hxs3_T hxs4_T).2.2.2.2.2.2, isoList_intV, List.append_nil]
        have q0 : ((xs1 ++ [2] ++ xs2) ++ ([u0] ++ xs3 ++ xs4)).Perm
            (2 :: (xs1 ++ xs2 ++ xs3 ++ xs4 ++ [u0])) := by
          have s1 : ((xs1 ++ [2] ++ xs2) ++ ([u0] ++ xs3 ++ xs4)).Perm
              (2 :: (xs1 ++ xs2 ++ [u0] ++ xs3 ++ xs4)) := by
            simp [List.append_assoc]
          refine s1.trans (List.Perm.cons 2 ?_)
          have s2 : ([u0] ++ (xs3 ++ xs4)).Perm ((xs3 ++ xs4) ++ [u0]) := List.perm_append_comm
          simpa [List.append_assoc] using s2.append_left (xs1 ++ xs2)
        have hbV := blkB_list_intV_perm c (fun j => (eB (u0_i.succAbove j)).val)
          (fun j => (eB (σ (u0_i.succAbove j))).val) xsB
          (fun j => heB_T (u0_i.succAbove j)) (fun j => heB_T (σ (u0_i.succAbove j))) hxsB_T
        have hstep : ((xs1 ++ [2] ++ xs2) ++ (([u0] ++ xs3 ++ xs4) ++
            (List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j)
              (eB (σ (u0_i.succAbove j))).val).flatMap Block.intV)).Perm
            (2 :: (L_rest ++ (u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val))) := by
          rw [← List.append_assoc]; refine (q0.append hbV).trans ?_
          rw [← hflat_rest]; simp only [List.cons_append, List.append_assoc]
          apply List.Perm.cons; apply List.Perm.append_left; apply List.Perm.append_left
          apply List.Perm.append_left; apply List.Perm.append_left
          have : ((u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val) ++ (List.ofFn xsB).flatten).Perm
              ((List.ofFn xsB).flatten ++ (u0 :: List.ofFn fun j : Fin c => (eB (u0_i.succAbove j)).val)) :=
            List.perm_append_comm
          simpa [List.append_assoc] using this
        exact hstep.trans hperm_TB_u
      ext x; simp only [List.mem_toFinset, hp.mem_iff, Finset.mem_toList]
    have hvc := validCanon_of_list hL_nd hL_blk hL_uP hL_vP hL_iU hL_iV
    have hS3_mem : L.toFinset ∈ S3 := by
      refine mem_filter.mpr ⟨(mem_validCanonFinset_iff hT).mpr hvc.1, ?_⟩
      rintro ⟨blk, hblk, h2u, h2v⟩
      rw [List.mem_toFinset, hL_eq] at hblk
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_map] at hblk
      rcases hblk with rfl | rfl | ⟨j, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [(blkP3a_props h2T hv0_T hxs1_T hxs2_T).2.2.2.2.2.1] at h2u
        simp only [List.mem_append, List.mem_singleton] at h2u
        rcases h2u with (h | h) | h
        · exact h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inl h))).1
        · exact h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inr (Or.inl h)))).1
        · have := hBge4 _ (eB (σ u0_i)).property; omega
      · rw [(blkP3b_props h2T hu0_T hxs3_T hxs4_T).2.2.2.2.2.2] at h2v
        simp only [List.mem_append, List.mem_singleton] at h2v
        rcases h2v with (h | h) | h
        · have := hBge4 _ (eB u0_i).property; omega
        · exact h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inr (Or.inr (Or.inl h))))).1
        · exact h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inr (Or.inr (Or.inr (Or.inl h)))))).1
      · rw [(blkB_props (heB_T (u0_i.succAbove j)) (heB_T (σ (u0_i.succAbove j))) (hxsB_T j)).2.2.2.2.2.1,
          List.mem_append, List.mem_singleton] at h2u
        rcases h2u with h | h
        · exact h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h⟩)))))).1
        · have := hBge4 _ (eB (σ (u0_i.succAbove j))).property; omega
      · have hx1 : 0 < x := by have := (mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1).1; omega
        rw [(blkIso_props (T := T) hx1).2.2.2.2.2.1] at h2u; simp at h2u
    refine ⟨hS3_mem, ?_⟩
    rw [hvc.2.1, hvc.2.2]
    -- Permutation π = cyclePerm 0 (xs1 ++ [2] ++ xs4) * swapList B
    have hxs1_bnd : ∀ x ∈ xs1, 1 ≤ x ∧ x ≤ n := fun x hx => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inl hx))).1; omega
    have hxs2_bnd : ∀ x ∈ xs2, 1 ≤ x ∧ x ≤ n := fun x hx => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inl hx)))).1; omega
    have hxs3_bnd : ∀ x ∈ xs3, 1 ≤ x ∧ x ≤ n := fun x hx => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inl hx))))).1; omega
    have hxs4_bnd : ∀ x ∈ xs4, 1 ≤ x ∧ x ≤ n := fun x hx => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inr (Or.inl hx)))))).1; omega
    have hcyc_list_bnd : ∀ x ∈ xs1 ++ [2] ++ xs4, 1 ≤ x ∧ x ≤ n := fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (h | rfl) | h; exact hxs1_bnd x h; omega; exact hxs4_bnd x h
    have hB_bnd : ∀ u ∈ B.toList, 2 ≤ u ∧ u ≤ n := fun u hu => by
      obtain ⟨h1, _, h2⟩ := hT'ge4 u (hBT (Finset.mem_toList.mp hu)); omega
    have hB_ev : ∀ u ∈ B.toList, Even u := fun u hu => (hT'ge4 u (hBT (Finset.mem_toList.mp hu))).2.1
    have hnd_all : ((xs1 ++ xs2 ++ xs3 ++ xs4) ++ (List.ofFn xsB).flatten).Nodup := hflat_rest ▸ hLrest_nd
    have hnd_1234 : (xs1 ++ xs2 ++ xs3 ++ xs4).Nodup := (List.nodup_append.mp hnd_all).1
    have hnd_123 : (xs1 ++ xs2 ++ xs3).Nodup := (List.nodup_append.mp hnd_1234).1
    have hnd_12 : (xs1 ++ xs2).Nodup := (List.nodup_append.mp hnd_123).1
    have hcyc_nd : ((⟨0, by omega⟩ : Fin n) :: listToFin (xs1 ++ [2] ++ xs4) hcyc_list_bnd).Nodup := by
      have h14_sub : List.Sublist (xs1 ++ xs4) (xs1 ++ xs2 ++ xs3 ++ xs4) := by
        have s1 : List.Sublist xs1 (xs1 ++ xs2 ++ xs3) := by
          rw [List.append_assoc]; exact List.sublist_append_left xs1 (xs2 ++ xs3)
        exact s1.append (List.Sublist.refl xs4)
      have h14 := hnd_1234.sublist h14_sub
      have h14_nd : (xs1 ++ [2] ++ xs4).Nodup := by
        rw [List.nodup_append] at h14 ⊢
        refine ⟨List.nodup_append.mpr ⟨h14.1, List.nodup_singleton 2, fun x hx y hy hxy => ?_⟩, h14.2.1, ?_⟩
        · rw [List.mem_singleton] at hy; subst hy; subst hxy
          exact h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inl hx))).1
        · intro x hx y hy hxy; subst hxy
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx1 | rfl
          · exact h14.2.2 x hx1 x hy rfl
          · exact h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inr (Or.inr (Or.inr (Or.inl hy)))))).1
      rw [List.nodup_cons]; refine ⟨?_, listToFin_nodup _ _ h14_nd⟩
      rw [mem_listToFin_iff]; simp only [List.mem_append, List.mem_singleton]
      rintro ((h | h) | h)
      · have := (hT'ge4 1 (Finset.mem_sdiff.mp (hsub_R 1 (Or.inl h))).1).1; omega
      · omega
      · have := (hT'ge4 1 (Finset.mem_sdiff.mp (hsub_R 1 (Or.inr (Or.inr (Or.inr (Or.inl h)))))).1).1; omega
    let π : Perm (Fin n) :=
      cyclePerm ⟨0, by omega⟩ (listToFin (xs1 ++ [2] ++ xs4) hcyc_list_bnd) * swapList B.toList hB_bnd
    have hπ_sign : (π.sign : ℤ) =
        (-1 : ℤ) ^ (rs (Fin.castAdd c 0) + 1 + rs (Fin.castAdd c 3) + (c + 1)) := by
      simp only [π, map_mul, Units.val_mul, cyclePerm_sign _ _ hcyc_nd, listToFin_length,
        List.length_append, List.length_singleton, hr1, hr4, swapList_sign, Finset.length_toList, hB, pow_add]
    have hsw_fix : ∀ x (hx : 1 ≤ x ∧ x ≤ n), x ∉ B → x + 1 ∉ B →
        swapList B.toList hB_bnd ⟨x - 1, by omega⟩ = ⟨x - 1, by omega⟩ := fun x hx h1 h2 =>
      swapList_apply_outside B.toList hB_bnd
        (by simpa [show x - 1 + 1 = x by omega] using h1)
        (by simpa [show x - 1 + 2 = x + 1 by omega] using h2)
    have hcyc_fix : ∀ y : Fin n, y.val ≠ 0 → y.val + 1 ∉ xs1 ++ [2] ++ xs4 →
        cyclePerm ⟨0, by omega⟩ (listToFin (xs1 ++ [2] ++ xs4) hcyc_list_bnd) y = y := fun y h0 hm =>
      cyclePerm_apply_outside _ _ (fun h => h0 (congrArg Fin.val h)) (by rwa [mem_listToFin_iff])
    have hnotB_of_R : ∀ x, x ∈ T' \ B → x ∉ B ∧ x + 1 ∉ B := fun x hx =>
      ⟨(Finset.mem_sdiff.mp hx).2, fun hm => by
        obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 x (Finset.mem_sdiff.mp hx).1
        obtain ⟨_, ⟨k2, _⟩, _⟩ := hT'ge4 (x + 1) (hBT hm); omega⟩
    have hπ_B_start : ∀ i : Fin (c + 1),
        π ⟨(eB i).val - 2, by obtain ⟨h1, _, h2⟩ := hT'ge4 _ (hBT (eB i).property); omega⟩ =
        ⟨(eB i).val - 1, by obtain ⟨h1, _, h2⟩ := hT'ge4 _ (hBT (eB i).property); omega⟩ := by
      intro i; obtain ⟨h1, _, h2⟩ := hT'ge4 _ (hBT (eB i).property)
      have hsw := (swapList_apply_mem B.toList hB_bnd (Finset.nodup_toList B) hB_ev
        (Finset.mem_toList.mpr (eB i).property)).1
      simp only [π, Perm.mul_apply]; rw [hsw]
      apply hcyc_fix _ (by dsimp; omega)
      dsimp; rw [show (eB i).val - 1 + 1 = (eB i).val by omega]
      simp only [List.mem_append, List.mem_singleton]
      rintro ((h | h) | h)
      · exact (Finset.mem_sdiff.mp (hsub_R _ (Or.inl h))).2 (eB i).property
      · omega
      · exact (Finset.mem_sdiff.mp (hsub_R _ (Or.inr (Or.inr (Or.inr (Or.inl h)))))).2 (eB i).property
    have hπ_B_end : ∀ i : Fin (c + 1),
        π ⟨(eB i).val - 1, by obtain ⟨h1, _, h2⟩ := hT'ge4 _ (hBT (eB i).property); omega⟩ =
        ⟨(eB i).val - 2, by obtain ⟨h1, _, h2⟩ := hT'ge4 _ (hBT (eB i).property); omega⟩ := by
      intro i; obtain ⟨h1, ⟨k2, _⟩, h2⟩ := hT'ge4 _ (hBT (eB i).property)
      have hsw := (swapList_apply_mem B.toList hB_bnd (Finset.nodup_toList B) hB_ev
        (Finset.mem_toList.mpr (eB i).property)).2
      simp only [π, Perm.mul_apply]; rw [hsw]
      apply hcyc_fix _ (by dsimp; omega)
      dsimp; simp only [List.mem_append, List.mem_singleton]
      rintro ((h | h) | h)
      · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (Finset.mem_sdiff.mp (hsub_R _ (Or.inl h))).1; omega
      · omega
      · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (Finset.mem_sdiff.mp (hsub_R _ (Or.inr (Or.inr (Or.inr (Or.inl h)))))).1; omega
    have hcs := listPermMatch_cycle_split (π := π) hn_ge2 hxs1_bnd hxs4_bnd hcyc_list_bnd hcyc_nd
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm
        · have hnb : (1 : ℕ) ∉ B := fun h => by have := hBge4 1 h; omega
          have hnbp : (2 : ℕ) ∉ B := fun h => by have := hBge4 2 h; omega
          simp only [π, Perm.mul_apply, hsw_fix 1 (by omega) hnb hnbp]
        · obtain ⟨hnb, hnbp⟩ := hnotB_of_R x (hsub_R x (Or.inl hm))
          simp only [π, Perm.mul_apply, hsw_fix x (hxs1_bnd x hm) hnb hnbp])
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm
        · have hnb : (2 : ℕ) ∉ B := fun h => by have := hBge4 2 h; omega
          have hnbp : (3 : ℕ) ∉ B := fun h => by have := hBge4 3 h; omega
          simp only [π, Perm.mul_apply, hsw_fix 2 (by omega) hnb hnbp]
        · obtain ⟨hnb, hnbp⟩ := hnotB_of_R x (hsub_R x (Or.inr (Or.inr (Or.inr (Or.inl hm)))))
          simp only [π, Perm.mul_apply, hsw_fix x (hxs4_bnd x hm) hnb hnbp])
    have hπ_match : ∀ blk ∈ L, ∀ i (hi : i < blk.uLabels.length),
        ∃ (hv : i < blk.vLabels.length) (hlt : blk.uLabels[i]'hi - 1 < n),
          (π ⟨blk.uLabels[i]'hi - 1, hlt⟩).val + 1 = blk.vLabels[i]'hv := by
      intro blk hblk; rw [hL_eq] at hblk
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_map] at hblk
      rcases hblk with rfl | rfl | ⟨j, rfl⟩ | ⟨x, hx, rfl⟩
      · -- blkP3a xs1 xs2 v0
        have hp3a := blkP3a_props h2T hv0_T hxs1_T hxs2_T
        obtain ⟨hv4, _, hvle⟩ := hT'ge4 _ (hBT (eB (σ u0_i)).property)
        have hm_2 : ListPermMatch π xs2 xs2 := listPermMatch_fixed hxs2_bnd fun x hx => by
          obtain ⟨hnb, hnbp⟩ := hnotB_of_R x (hsub_R x (Or.inr (Or.inl hx)))
          have h4 := (hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inl hx)))).1).1
          simp only [π, Perm.mul_apply, hsw_fix x (hxs2_bnd x hx) hnb hnbp]
          apply hcyc_fix _ (by dsimp; omega)
          dsimp; rw [show x - 1 + 1 = x by omega]; simp only [List.mem_append, List.mem_singleton]
          rintro ((h1 | rfl) | h4')
          · exact (List.nodup_append.mp hnd_12).2.2 x h1 x hx rfl
          · exact h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inr (Or.inl hx)))).1
          · exact (List.nodup_append.mp hnd_1234).2.2 x (List.mem_append_left _ (List.mem_append_right _ hx)) x h4' rfl
        have hm_v : ListPermMatch π [v0] [v0 - 1] := listPermMatch_singleton ⟨by omega, by omega⟩ (by omega) (by
          rw [hπ_B_end (σ u0_i)]; dsimp; omega)
        have hu_eq : (blkP3a xs1 xs2 v0).uLabels = (([1] ++ xs1) ++ xs2) ++ [v0] := hp3a.2.2.2.1
        have hv_eq : (blkP3a xs1 xs2 v0).vLabels = ((xs1 ++ [2]) ++ xs2) ++ [v0 - 1] := hp3a.2.2.2.2.1
        exact listPermMatch_to_block hu_eq hv_eq (listPermMatch_append (listPermMatch_append hcs.1 hm_2) hm_v)
      · -- blkP3b u0 xs3 xs4
        have hp3b := blkP3b_props h2T hu0_T hxs3_T hxs4_T
        obtain ⟨hu4, _, hule⟩ := hT'ge4 _ (hBT (eB u0_i).property)
        have hm_u : ListPermMatch π [u0 - 1] [u0] := listPermMatch_singleton ⟨by omega, by omega⟩ (by omega) (by
          have h := hπ_B_start u0_i
          have hf : (⟨u0 - 1 - 1, by omega⟩ : Fin n) = ⟨u0 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hf, h]; dsimp; omega)
        have hm_3 : ListPermMatch π xs3 xs3 := listPermMatch_fixed hxs3_bnd fun x hx => by
          obtain ⟨hnb, hnbp⟩ := hnotB_of_R x (hsub_R x (Or.inr (Or.inr (Or.inl hx))))
          have h4 := (hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inl hx))))).1).1
          simp only [π, Perm.mul_apply, hsw_fix x (hxs3_bnd x hx) hnb hnbp]
          apply hcyc_fix _ (by dsimp; omega)
          dsimp; rw [show x - 1 + 1 = x by omega]; simp only [List.mem_append, List.mem_singleton]
          rintro ((h1 | rfl) | h4')
          · exact (List.nodup_append.mp hnd_123).2.2 x (List.mem_append_left _ h1) x hx rfl
          · exact h2notT' (Finset.mem_sdiff.mp (hsub_R 2 (Or.inr (Or.inr (Or.inl hx))))).1
          · exact (List.nodup_append.mp hnd_1234).2.2 x (List.mem_append_right _ hx) x h4' rfl
        have hu_eq : (blkP3b u0 xs3 xs4).uLabels = ([u0 - 1] ++ xs3) ++ ([2] ++ xs4) := by
          rw [hp3b.2.2.2.1]; simp [List.append_assoc]
        have hv_eq : (blkP3b u0 xs3 xs4).vLabels = ([u0] ++ xs3) ++ (xs4 ++ [1]) := by
          rw [hp3b.2.2.2.2.1]; simp [List.append_assoc]
        exact listPermMatch_to_block hu_eq hv_eq (listPermMatch_append (listPermMatch_append hm_u hm_3) hcs.2)
      · -- blkB
        have hj1 := hT'ge4 _ (hBT (eB (u0_i.succAbove j)).property)
        have hj2 := hT'ge4 _ (hBT (eB (σ (u0_i.succAbove j))).property)
        apply perm_match_blkB (u := (eB (u0_i.succAbove j)).val) (v := (eB (σ (u0_i.succAbove j))).val) (xs := xsB j)
          ⟨by omega, hj1.2.2⟩ ⟨by omega, hj2.2.2⟩
          (fun x hx => by obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp (hsub_R x (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hx⟩)))))).1; exact ⟨by omega, h2⟩)
        · exact hπ_B_start (u0_i.succAbove j)
        · exact hπ_B_end (σ (u0_i.succAbove j))
        · intro x hx
          have hxr := hsub_R x (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hx⟩))))
          obtain ⟨h1, _, h2⟩ := hT'ge4 x (Finset.mem_sdiff.mp hxr).1
          obtain ⟨hnb, hnbp⟩ := hnotB_of_R x hxr
          have hmemB : x ∈ (List.ofFn xsB).flatten := List.mem_flatten.mpr ⟨xsB j, List.mem_ofFn.mpr ⟨j, rfl⟩, hx⟩
          simp only [π, Perm.mul_apply, hsw_fix x ⟨by omega, h2⟩ hnb hnbp]
          apply hcyc_fix _ (by dsimp; omega)
          dsimp; rw [show x - 1 + 1 = x by omega]; simp only [List.mem_append, List.mem_singleton]
          rintro ((hm | rfl) | hm)
          · exact (List.nodup_append.mp hnd_all).2.2 x
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm))) x hmemB rfl
          · omega
          · exact (List.nodup_append.mp hnd_all).2.2 x (List.mem_append_right _ hm) x hmemB rfl
      · -- blkIso x
        have hxiso := Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)
        have hxIcc := mem_Icc.mp hxiso.1
        apply perm_match_blkIso hxIcc.1 hxIcc.2
        have hnb : x ∉ B := fun hm => hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hBT_T hm)))
        have hnbp : x + 1 ∉ B := fun hm => hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x + 1, hm, by omega⟩)))
        simp only [π, Perm.mul_apply, hsw_fix x hxIcc hnb hnbp]
        apply hcyc_fix _ (fun h0 => hxiso.2 (by dsimp at h0; rw [show x = 1 by omega]; exact Finset.mem_insert_self 1 _))
        dsimp; rw [show x - 1 + 1 = x by omega]; simp only [List.mem_append, List.mem_singleton]
        rintro ((h1 | rfl) | h4)
        · exact hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs1_T x h1).1))
        · exact hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h2T))
        · exact hxiso.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs4_T x h4).1))
    have hsign_uv : listSign (L.flatMap Block.uLabels) * listSign (L.flatMap Block.vLabels) =
        (-1 : ℤ) ^ (rs (Fin.castAdd c 0) + 1 + rs (Fin.castAdd c 3) + (c + 1)) := by
      rw [← hπ_sign]
      apply listSign_mul_eq_perm_sign hL_uP hL_vP π
      intro i hi
      have hlen_u : (L.flatMap Block.uLabels).length = n := by simpa using hL_uP.length_eq
      obtain ⟨hv, hlt, heq⟩ := perm_matches_flatMap
        (fun blk hblk => (Block.uLabels_length_of_isUV (hL_blk blk hblk).2.2).1)
        hπ_match i (by omega)
      exact ⟨by omega, hv, hlt, heq⟩
    have hP3a_act := by
      have ha := blkP3a_hSum_revSign hTev h2T hv0_T hxs1_T hxs2_T
      rw [hr1, hr2] at ha; exact ha
    have hP3b_act := by
      have ha := blkP3b_hSum_revSign hTev h2T hu0_T hxs3_T hxs4_T
      rw [hr3, hr4] at ha; exact ha
    have hB_act : ∀ j : Fin c,
        (blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (σ (u0_i.succAbove j))).val).hSum % 2 =
          (rs (Fin.natAdd 4 j) + 1) % 2 ∧
        (revSign (blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (σ (u0_i.succAbove j))).val) = -1 ↔
          Odd (rs (Fin.natAdd 4 j) + 1)) :=
      fun j => hrB j ▸ blkB_hSum_revSign hTev (heB_T (u0_i.succAbove j)) (heB_T (σ (u0_i.succAbove j))) (hxsB_T j)
    have hpow_hSum : (-1 : ℤ) ^ (L.map Block.hSum).sum =
        (-1 : ℤ) ^ (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 1) + 1) *
          (-1 : ℤ) ^ (rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3) + 1) *
          ∏ j : Fin c, (-1 : ℤ) ^ (rs (Fin.natAdd 4 j) + 1) := by
      rw [hL_eq]
      simp only [List.cons_append, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, isoList_hSum, add_zero, List.map_ofFn, Function.comp_def, List.sum_ofFn]
      rw [pow_add, pow_add, neg_one_pow_add_mod _ _ hP3a_act.1, neg_one_pow_add_mod _ _ hP3b_act.1,
        ← Finset.prod_pow_eq_pow_sum, mul_assoc]
      congr 2; exact Finset.prod_congr rfl fun j _ => neg_one_pow_add_mod _ _ (hB_act j).1
    have hevenSign_eq : evenSign L =
        (-1 : ℤ) ^ rs (Fin.castAdd c 1) * (-1 : ℤ) ^ rs (Fin.castAdd c 2) *
          ∏ j : Fin c, (-1 : ℤ) ^ (rs (Fin.natAdd 4 j)) := by
      unfold evenSign; rw [hsign_uv, hpow_hSum, pow_add, pow_succ (-1 : ℤ) c]
      have hpb : (-1 : ℤ) ^ c * ∏ j : Fin c, (-1 : ℤ) ^ (rs (Fin.natAdd 4 j) + 1) =
          ∏ j : Fin c, (-1 : ℤ) ^ (rs (Fin.natAdd 4 j)) := by
        rw [show (-1 : ℤ) ^ c = ∏ _j : Fin c, (-1 : ℤ) by simp, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => by rw [pow_succ]; ring
      have hpar : (-1 : ℤ) ^ (rs (Fin.castAdd c 0) + 1 + rs (Fin.castAdd c 3)) * (-1 : ℤ) *
          ((-1 : ℤ) ^ (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 1) + 1) *
            (-1 : ℤ) ^ (rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3) + 1)) =
          (-1 : ℤ) ^ rs (Fin.castAdd c 1) * (-1 : ℤ) ^ rs (Fin.castAdd c 2) := by
        rw [← pow_succ, ← pow_add, ← pow_add, ← pow_add]; apply neg_one_pow_add_mod; omega
      calc (-1 : ℤ) ^ (rs (Fin.castAdd c 0) + 1 + rs (Fin.castAdd c 3)) * ((-1 : ℤ) ^ c * -1) *
            ((-1 : ℤ) ^ (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 1) + 1) *
              (-1 : ℤ) ^ (rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3) + 1) *
              ∏ j : Fin c, (-1 : ℤ) ^ (rs (Fin.natAdd 4 j) + 1))
          = ((-1 : ℤ) ^ (rs (Fin.castAdd c 0) + 1 + rs (Fin.castAdd c 3)) * (-1 : ℤ) *
              ((-1 : ℤ) ^ (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 1) + 1) *
                (-1 : ℤ) ^ (rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3) + 1))) *
            ((-1 : ℤ) ^ c * ∏ j : Fin c, (-1 : ℤ) ^ (rs (Fin.natAdd 4 j) + 1)) := by ring
        _ = _ := by rw [hpar, hpb]
    have hJ_eq : (L.filter fun blk => decide (revSign blk = -1)).length =
        (n / 2 - (m' + 1)) +
          (if Even (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 1)) then 1 else 0) +
          (if Even (rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3)) then 1 else 0) +
          ∑ j : Fin c, (if Odd (rs (Fin.natAdd 4 j) + 1) then 1 else 0) := by
      have hB_filt := filter_revSign_ofFn_length c
        (fun j => blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (σ (u0_i.succAbove j))).val)
        (fun j => Odd (rs (Fin.natAdd 4 j) + 1)) (fun j => (hB_act j).2)
      have hiso_c : (((isoSet n T B).toList.map blkIso).filter fun blk => decide (revSign blk = -1)).length =
          n / 2 - (m' + 1) := by rw [isoList_revSign_card hT hBT_T, hTcard]
      rw [hL_eq, List.cons_append, List.cons_append, List.filter_cons, List.filter_cons]
      by_cases h1 : Even (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 1)) <;>
        by_cases h2 : Even (rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3))
      · simp only [h1, h2, hP3a_act.2.mpr h1, hP3b_act.2.mpr h2, decide_true, ↓reduceIte,
          List.length_cons, List.filter_append, List.length_append, hiso_c, hB_filt]; omega
      · simp only [h1, h2, hP3a_act.2.mpr h1, mt hP3b_act.2.mp h2, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.filter_append, List.length_append, hiso_c, hB_filt]; omega
      · simp only [h1, h2, mt hP3a_act.2.mp h1, hP3b_act.2.mpr h2, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.filter_append, List.length_append, hiso_c, hB_filt]; omega
      · simp only [h1, h2, mt hP3a_act.2.mp h1, mt hP3b_act.2.mp h2, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.filter_append, List.length_append, hiso_c, hB_filt]; omega
    rw [hevenSign_eq, hJ_eq, pow_add, pow_add, pow_add, ← Finset.prod_pow_eq_pow_sum, map_mul, map_mul,
      map_prod, ← Finset.prod_congr rfl fun j _ => wg_succ_eq_C_mul_X_pow (rs (Fin.natAdd 4 j)),
      Finset.prod_mul_distrib]
    split_ifs <;> simp <;> ring
  -- Bijection onto S3
  let fiberS3 (c : ℕ) : Finset (Σ B : Finset ℕ, Fin (c + 1) × Perm (Fin (c + 1)) ×
      Perm (Fin (m' - (c + 1))) × (Fin (4 + c) → ℕ)) :=
    (T'.powersetCard (c + 1)).sigma fun _ =>
      (univ : Finset (Fin (c + 1))) ×ˢ (univ : Finset (Perm (Fin (c + 1)))) ×ˢ
        (univ : Finset (Perm (Fin (m' - (c + 1))))) ×ˢ weakComp (4 + c) (m' - (c + 1))
  let paramS3 := (range m').sigma fiberS3
  let toCanon : (p : Σ c : ℕ, Σ B : Finset ℕ, Fin (c + 1) × Perm (Fin (c + 1)) ×
      Perm (Fin (m' - (c + 1))) × (Fin (4 + c) → ℕ)) → Finset Block := fun p =>
    if h : p.2.1 ⊆ T' ∧ p.2.1.card = p.1 + 1 then
      (buildL p.1 p.2.1 h.1 h.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).toFinset
    else ∅
  have hsum_bij :
      ∑ ℬ ∈ S3, Polynomial.C (canonSign ℬ) * Polynomial.X ^ canonJ ℬ =
      ∑ p ∈ paramS3,
        Polynomial.X ^ (n / 2 - (m' + 1)) *
          ((Polynomial.C ((-1 : ℤ) ^ p.2.2.2.2.2 (Fin.castAdd p.1 1)) *
            (if Even (p.2.2.2.2.2 (Fin.castAdd p.1 0) + p.2.2.2.2.2 (Fin.castAdd p.1 1)) then Polynomial.X else 1)) *
          (Polynomial.C ((-1 : ℤ) ^ p.2.2.2.2.2 (Fin.castAdd p.1 2)) *
            (if Even (p.2.2.2.2.2 (Fin.castAdd p.1 2) + p.2.2.2.2.2 (Fin.castAdd p.1 3)) then Polynomial.X else 1))) *
          ∏ j : Fin p.1, wg (p.2.2.2.2.2 (Fin.natAdd 4 j) + 1) := by
    symm
    refine Finset.sum_bij (fun p _ => toCanon p) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hfib⟩ := mem_sigma.mp hp; obtain ⟨hBpc, hrest⟩ := mem_sigma.mp hfib
      obtain ⟨hBT, hBcard⟩ := mem_powersetCard.mp hBpc
      have hrs := (mem_product.mp (mem_product.mp (mem_product.mp hrest).2).2).2
      simp only [toCanon, dif_pos (And.intro hBT hBcard)]
      exact (hbuild_props p.1 p.2.1 hBT hBcard p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 hrs).1
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨_, hfib1⟩ := mem_sigma.mp hp1; obtain ⟨hBpc1, hrest1⟩ := mem_sigma.mp hfib1
      obtain ⟨hBT1, hBcard1⟩ := mem_powersetCard.mp hBpc1
      have hrs1 := (mem_product.mp (mem_product.mp (mem_product.mp hrest1).2).2).2
      obtain ⟨_, hfib2⟩ := mem_sigma.mp hp2; obtain ⟨hBpc2, hrest2⟩ := mem_sigma.mp hfib2
      obtain ⟨hBT2, hBcard2⟩ := mem_powersetCard.mp hBpc2
      have hrs2 := (mem_product.mp (mem_product.mp (mem_product.mp hrest2).2).2).2
      simp only [toCanon, dif_pos (And.intro hBT1 hBcard1), dif_pos (And.intro hBT2 hBcard2)] at heq
      have hB_char : ∀ (c : ℕ) (B : Finset ℕ) (hBT : B ⊆ T') (hB : B.card = c + 1)
          (u0_i : Fin (c + 1)) (σ : Perm (Fin (c + 1))) (πR : Perm (Fin (m' - (c + 1))))
          (rs : Fin (4 + c) → ℕ) (u : ℕ), u ∈ T' →
          (u ∈ B ↔ blkIso (u - 1) ∉ (buildL c B hBT hB u0_i σ πR rs).toFinset) := by
        intro c B hBT hB u0_i σ πR rs u huT'
        exact mem_B_iff_not_mem_blkIso hT hT'sub hBT (fun v hv => (hT'ge4 v hv).1) (fun blk hblk v hv he => by
          simp only [List.mem_cons, List.mem_ofFn] at hblk
          rcases hblk with rfl | rfl | ⟨j, rfl⟩
          · have hlen := congrArg (fun k => k.vs.length) he; simp [blkP3a, blkIso, dupList_length] at hlen; omega
          · have hlen := congrArg (fun k => k.vs.length) he; simp [blkP3b, blkIso, dupList_length] at hlen
          · have hlen := congrArg (fun k => k.vs.length) he; simp [blkB, blkIso, dupList_length] at hlen) u huT'
      have hBeq : p1.2.1 = p2.2.1 := by
        ext u; by_cases huT' : u ∈ T'
        · rw [hB_char _ _ hBT1 hBcard1 _ _ _ _ u huT', hB_char _ _ hBT2 hBcard2 _ _ _ _ u huT', heq]
        · exact ⟨fun h => (huT' (hBT1 h)).elim, fun h => (huT' (hBT2 h)).elim⟩
      have hceq : p1.1 = p2.1 := by
        have : p1.1 + 1 = p2.1 + 1 := by rw [← hBcard1, ← hBcard2, hBeq]
        omega
      rcases p1 with ⟨c1, B1, u1, σ1, πR1, rs1⟩; rcases p2 with ⟨c2, B2, u2, σ2, πR2, rs2⟩
      dsimp only at hceq hBeq hBT1 hBcard1 hBT2 hBcard2 hrs1 hrs2 heq
      subst hceq; subst hBeq
      let eB := eB_fn c1 B1 hBcard1; let eR := eR_fn c1 B1 hBT1 hBcard1
      let L1 := List.ofFn fun j : Fin (m' - (c1 + 1)) => (eR (πR1 j)).val
      let L2 := List.ofFn fun j : Fin (m' - (c1 + 1)) => (eR (πR2 j)).val
      have h2not_L : ∀ (πR : Perm (Fin (m' - (c1 + 1)))) (rs : Fin (4 + c1) → ℕ)
          (hrs : rs ∈ weakComp (4 + c1) (m' - (c1 + 1))) (k : Fin (4 + c1)),
          2 ∉ sliceFin rs (List.ofFn fun j : Fin (m' - (c1 + 1)) => (eR (πR j)).val) k := by
        intro πR rs hrs k h2m
        have hfl := sliceFin_flatten rs (List.ofFn fun j : Fin (m' - (c1 + 1)) => (eR (πR j)).val)
          (by simp; exact mem_weakComp.mp hrs)
        have hm : 2 ∈ List.ofFn fun j : Fin (m' - (c1 + 1)) => (eR (πR j)).val := by
          rw [← hfl]; exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, h2m⟩
        obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
        exact h2notT' (hj ▸ (Finset.mem_sdiff.mp (eR (πR j)).property).1)
      have hP3a_eq : sliceFin rs1 L1 (Fin.castAdd c1 0) = sliceFin rs2 L2 (Fin.castAdd c1 0) ∧
          sliceFin rs1 L1 (Fin.castAdd c1 1) = sliceFin rs2 L2 (Fin.castAdd c1 1) ∧
          σ1 u1 = σ2 u2 := by
        have hmem : blkP3a (sliceFin rs1 L1 (Fin.castAdd c1 0)) (sliceFin rs1 L1 (Fin.castAdd c1 1)) (eB (σ1 u1)).val ∈
            (buildL c1 B1 hBT1 hBcard1 u2 σ2 πR2 rs2).toFinset := by
          rw [← heq]; exact List.mem_toFinset.mpr (List.mem_append_left _ List.mem_cons_self)
        simp only [buildL, List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append,
          List.mem_ofFn, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with h1 | h2 | ⟨j, hj⟩ | ⟨x, _, hxe⟩
        · obtain ⟨h1', h2', hv⟩ := blkP3a_inj (h2not_L πR1 rs1 hrs1 _) (h2not_L πR2 rs2 hrs2 _) h1
          exact ⟨h1', h2', eB.injective (Subtype.ext hv)⟩
        · have hhd := congrArg (fun k => k.vs.head?) h2
          simp [blkP3a, blkP3b, List.cons_append, List.nil_append] at hhd
          have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 u2).val := (hT'ge4 _ (hBT1 (eB u2).property)).1; omega
        · have hhd := congrArg (fun k => k.vs.head?) hj
          simp [blkP3a, blkB, List.cons_append, List.nil_append] at hhd
          have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 (u2.succAbove j)).val := (hT'ge4 _ (hBT1 (eB (u2.succAbove j)).property)).1; omega
        · have hlen := congrArg (fun k => k.vs.length) hxe; simp [blkP3a, blkIso, dupList_length] at hlen; omega
      have hP3b_eq : u1 = u2 ∧
          sliceFin rs1 L1 (Fin.castAdd c1 2) = sliceFin rs2 L2 (Fin.castAdd c1 2) ∧
          sliceFin rs1 L1 (Fin.castAdd c1 3) = sliceFin rs2 L2 (Fin.castAdd c1 3) := by
        have hmem : blkP3b (eB u1).val (sliceFin rs1 L1 (Fin.castAdd c1 2)) (sliceFin rs1 L1 (Fin.castAdd c1 3)) ∈
            (buildL c1 B1 hBT1 hBcard1 u2 σ2 πR2 rs2).toFinset := by
          rw [← heq]
          exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
        simp only [buildL, List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append,
          List.mem_ofFn, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with h1 | h2 | ⟨j, hj⟩ | ⟨x, _, hxe⟩
        · have hhd := congrArg (fun k => k.vs.head?) h1
          simp [blkP3b, blkP3a, List.cons_append, List.nil_append] at hhd
          dsimp only [eB] at hhd
          have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 u1).val := (hT'ge4 _ (hBT1 (eB u1).property)).1; omega
        · obtain ⟨hu, h3', h4'⟩ := blkP3b_inj (h2not_L πR1 rs1 hrs1 _) (h2not_L πR2 rs2 hrs2 _) h2
          exact ⟨eB.injective (Subtype.ext hu), h3', h4'⟩
        · exfalso
          have h2in : 2 ∈ (blkP3b (eB u1).val (sliceFin rs1 L1 (Fin.castAdd c1 2))
              (sliceFin rs1 L1 (Fin.castAdd c1 3))).vs := by simp [blkP3b]
          rw [← hj] at h2in; simp [blkB, mem_dupList_iff] at h2in
          rcases h2in with h | h | h | h | h
          · have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 (u2.succAbove j)).val := (hT'ge4 _ (hBT1 (eB (u2.succAbove j)).property)).1; omega
          · have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 (u2.succAbove j)).val := (hT'ge4 _ (hBT1 (eB (u2.succAbove j)).property)).1; omega
          · exact h2not_L πR2 rs2 hrs2 _ h
          · have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 (σ2 (u2.succAbove j))).val := (hT'ge4 _ (hBT1 (eB (σ2 (u2.succAbove j))).property)).1; omega
          · have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 (σ2 (u2.succAbove j))).val := (hT'ge4 _ (hBT1 (eB (σ2 (u2.succAbove j))).property)).1; omega
        · have hlen := congrArg (fun k => k.vs.length) hxe; simp [blkP3b, blkIso, dupList_length] at hlen
      obtain ⟨rfl, h3_eq, h4_eq⟩ := hP3b_eq
      obtain ⟨h1_eq, h2_eq, hσu_eq⟩ := hP3a_eq
      have hB_eq : ∀ j : Fin c1,
          sliceFin rs1 L1 (Fin.natAdd 4 j) = sliceFin rs2 L2 (Fin.natAdd 4 j) ∧
          σ1 (u1.succAbove j) = σ2 (u1.succAbove j) := by
        intro j
        have hmem : blkB (eB (u1.succAbove j)).val (sliceFin rs1 L1 (Fin.natAdd 4 j)) (eB (σ1 (u1.succAbove j))).val ∈
            (buildL c1 B1 hBT1 hBcard1 u1 σ2 πR2 rs2).toFinset := by
          rw [← heq]
          exact List.mem_toFinset.mpr (List.mem_append_left _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩))))
        simp only [buildL, List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append,
          List.mem_ofFn, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with h1 | h2 | ⟨j', hj'⟩ | ⟨x, _, hxe⟩
        · have hhd := congrArg (fun k => k.vs.head?) h1
          simp [blkB, blkP3a, List.cons_append, List.nil_append] at hhd
          dsimp only [eB] at hhd
          have h4 : 4 ≤ (eB_fn c1 B1 hBcard1 (u1.succAbove j)).val := (hT'ge4 _ (hBT1 (eB (u1.succAbove j)).property)).1; omega
        · have hhd := congrArg (fun k => k.vs.head?) h2
          simp [blkB, blkP3b, List.cons_append, List.nil_append] at hhd
          dsimp only [eB] at hhd
          have h1' : 4 ≤ (eB_fn c1 B1 hBcard1 (u1.succAbove j)).val := (hT'ge4 _ (hBT1 (eB (u1.succAbove j)).property)).1
          have h2' : 4 ≤ (eB_fn c1 B1 hBcard1 u1).val := (hT'ge4 _ (hBT1 (eB u1).property)).1
          exact (u1.succAbove_ne j (eB.injective (Subtype.ext (by change (eB_fn c1 B1 hBcard1 (u1.succAbove j)).val = (eB_fn c1 B1 hBcard1 u1).val; omega)))).elim
        · obtain ⟨hu, hxs, hv⟩ := blkB_inj hj'
          have hjj : j' = j := u1.succAbove_right_injective (eB.injective (Subtype.ext hu))
          subst hjj; exact ⟨hxs.symm, eB.injective (Subtype.ext hv.symm)⟩
        · have := congrArg (fun k => k.vs.length) hxe; simp [blkIso, blkB, dupList_length] at this
      have hσ_eq : σ1 = σ2 := by
        ext i; by_cases hi : i = u1
        · subst hi; exact congrArg Fin.val hσu_eq
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; exact congrArg Fin.val (hB_eq j).2
      have hslice_eq : sliceFin rs1 L1 = sliceFin rs2 L2 := by
        funext k; refine Fin.addCases (fun i => ?_) (fun j => (hB_eq j).1) k
        fin_cases i; exact h1_eq; exact h2_eq; exact h3_eq; exact h4_eq
      have hrs_eq : rs1 = rs2 := by
        funext k
        have h1 := sliceFin_length rs1 L1 (by simp [L1]; exact mem_weakComp.mp hrs1) k
        have h2 := sliceFin_length rs2 L2 (by simp [L2]; exact mem_weakComp.mp hrs2) k
        rw [← h1, ← h2, hslice_eq]
      have hL_eq : L1 = L2 := by
        have h1 := sliceFin_flatten rs1 L1 (by simp [L1]; exact mem_weakComp.mp hrs1)
        have h2 := sliceFin_flatten rs2 L2 (by simp [L2]; exact mem_weakComp.mp hrs2)
        rw [← h1, ← h2, hslice_eq]
      have hπR_eq : πR1 = πR2 := by
        ext j; exact congrArg Fin.val (eR.injective (Subtype.ext (congrFun (List.ofFn_inj.mp hL_eq) j)))
      subst hσ_eq; subst hrs_eq; subst hπR_eq; rfl
    · -- Surjectivity onto S3
      intro ℬ hℬ
      obtain ⟨hℬ_vc, hnoBoth⟩ := mem_filter.mp hℬ
      have hVC := (mem_validCanonFinset_iff hT).mp hℬ_vc
      have hndU : (ℬ.toList.flatMap Block.uLabels).Nodup :=
        hVC.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
      have hndV : (ℬ.toList.flatMap Block.vLabels).Nodup :=
        hVC.2.2.1.nodup_iff.mpr (List.nodup_range.map fun _ _ h => by omega)
      have h2U_ex : ∃ bU ∈ ℬ, 2 ∈ bU.intU := by
        have h2m : 2 ∈ ℬ.toList.flatMap Block.intU := by rw [← List.mem_toFinset, hVC.2.2.2.1]; exact h2T
        obtain ⟨bU, hbU_l, h2in⟩ := List.mem_flatMap.mp h2m
        exact ⟨bU, Finset.mem_toList.mp hbU_l, h2in⟩
      have h2V_ex : ∃ bV ∈ ℬ, 2 ∈ bV.intV := by
        have h2m : 2 ∈ ℬ.toList.flatMap Block.intV := by rw [← List.mem_toFinset, hVC.2.2.2.2]; exact h2T
        obtain ⟨bV, hbV_l, h2in⟩ := List.mem_flatMap.mp h2m
        exact ⟨bV, Finset.mem_toList.mp hbV_l, h2in⟩
      obtain ⟨bU, hbU_mem, h2U_in⟩ := h2U_ex
      obtain ⟨bV, hbV_mem, h2V_in⟩ := h2V_ex
      have hbU_is : ∃ u0 xs3 xs4, u0 ∈ T' ∧ (∀ x ∈ xs3, x ∈ T') ∧ (∀ x ∈ xs4, x ∈ T') ∧ bU = blkP3b u0 xs3 xs4 := by
        have hbm := hVC.1 bU hbU_mem
        rcases classify_valid_UV_block hTev hbm.1 hbm.2.1 hbm.2.2
          ((List.nodup_flatMap.mp hndU).1 bU (Finset.mem_toList.mpr hbU_mem))
          ((List.nodup_flatMap.mp hndV).1 bU (Finset.mem_toList.mpr hbU_mem)) with
          ⟨x, hx, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨u, xs, v, hu, hu2, hv, hv2, hxs, rfl⟩ |
          ⟨a1, a2, a3, _, h1, h2, h3, rfl⟩ | ⟨u, a2, a3, a4, v, _, hu, _, hv, _, h2, h3, h4, rfl⟩ |
          ⟨a1, a2, v, _, hv, hv2, h1, h2, rfl⟩ | ⟨u, a3, a4, _, hu, hu2, h3, h4, rfl⟩
        · rw [(blkIso_props (T := T) hx).2.2.2.2.2.1] at h2U_in; simp at h2U_in
        · rw [(blkU1_props (fun x hx => ⟨(hxs x hx).1, (hTev x (hxs x hx).1).1⟩)).2.2.2.2.2.1] at h2U_in
          exact ((hxs 2 h2U_in).2 rfl).elim
        · rw [(blkB_props ⟨hu, (hTev u hu).1⟩ ⟨hv, (hTev v hv).1⟩
            (fun x hx => ⟨(hxs x hx).1, (hTev x (hxs x hx).1).1⟩)).2.2.2.2.2.1,
            List.mem_append, List.mem_singleton] at h2U_in
          rcases h2U_in with hm | rfl; exact ((hxs 2 hm).2 rfl).elim; exact (hv2 rfl).elim
        · exact (hnoBoth ⟨blkP1 a1 a2 a3, hbU_mem, h2U_in, by
            rw [(blkP1_props h2T (fun x hx => ⟨(h1 x hx).1, (hTev x (h1 x hx).1).1⟩)
              (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)
              (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)).2.2.2.2.2.2]; simp⟩).elim
        · exact (hnoBoth ⟨blkP2 u a2 a3 a4 v, hbU_mem, h2U_in, by
            rw [(blkP2_props h2T ⟨hu, (hTev u hu).1⟩ ⟨hv, (hTev v hv).1⟩
              (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)
              (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)
              (fun x hx => ⟨(h4 x hx).1, (hTev x (h4 x hx).1).1⟩)).2.2.2.2.2.2]; simp⟩).elim
        · rw [(blkP3a_props h2T ⟨hv, (hTev v hv).1⟩
            (fun x hx => ⟨(h1 x hx).1, (hTev x (h1 x hx).1).1⟩)
            (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)).2.2.2.2.2.1] at h2U_in
          simp only [List.mem_append, List.mem_singleton] at h2U_in
          rcases h2U_in with (h | h) | rfl
          · exact ((h1 2 h).2 rfl).elim
          · exact ((h2 2 h).2 rfl).elim
          · exact (hv2 rfl).elim
        · exact ⟨u, a3, a4, Finset.mem_erase.mpr ⟨hu2, hu⟩,
            fun x hx => Finset.mem_erase.mpr ⟨(h3 x hx).2, (h3 x hx).1⟩,
            fun x hx => Finset.mem_erase.mpr ⟨(h4 x hx).2, (h4 x hx).1⟩, rfl⟩
      have hbV_is : ∃ xs1 xs2 v0, v0 ∈ T' ∧ (∀ x ∈ xs1, x ∈ T') ∧ (∀ x ∈ xs2, x ∈ T') ∧ bV = blkP3a xs1 xs2 v0 := by
        have hbm := hVC.1 bV hbV_mem
        rcases classify_valid_UV_block hTev hbm.1 hbm.2.1 hbm.2.2
          ((List.nodup_flatMap.mp hndU).1 bV (Finset.mem_toList.mpr hbV_mem))
          ((List.nodup_flatMap.mp hndV).1 bV (Finset.mem_toList.mpr hbV_mem)) with
          ⟨x, hx, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨u, xs, v, hu, hu2, hv, hv2, hxs, rfl⟩ |
          ⟨a1, a2, a3, _, h1, h2, h3, rfl⟩ | ⟨u, a2, a3, a4, v, _, hu, _, hv, _, h2, h3, h4, rfl⟩ |
          ⟨a1, a2, v, _, hv, hv2, h1, h2, rfl⟩ | ⟨u, a3, a4, _, hu, hu2, h3, h4, rfl⟩
        · rw [(blkIso_props (T := T) hx).2.2.2.2.2.2.1] at h2V_in; simp at h2V_in
        · rw [(blkU1_props (fun x hx => ⟨(hxs x hx).1, (hTev x (hxs x hx).1).1⟩)).2.2.2.2.2.2] at h2V_in
          exact ((hxs 2 h2V_in).2 rfl).elim
        · rw [(blkB_props ⟨hu, (hTev u hu).1⟩ ⟨hv, (hTev v hv).1⟩
            (fun x hx => ⟨(hxs x hx).1, (hTev x (hxs x hx).1).1⟩)).2.2.2.2.2.2, List.mem_cons] at h2V_in
          rcases h2V_in with rfl | hm; exact (hu2 rfl).elim; exact ((hxs 2 hm).2 rfl).elim
        · exact (hnoBoth ⟨blkP1 a1 a2 a3, hbV_mem, by
            rw [(blkP1_props h2T (fun x hx => ⟨(h1 x hx).1, (hTev x (h1 x hx).1).1⟩)
              (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)
              (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)).2.2.2.2.2.1]; simp, h2V_in⟩).elim
        · exact (hnoBoth ⟨blkP2 u a2 a3 a4 v, hbV_mem, by
            rw [(blkP2_props h2T ⟨hu, (hTev u hu).1⟩ ⟨hv, (hTev v hv).1⟩
              (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)
              (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)
              (fun x hx => ⟨(h4 x hx).1, (hTev x (h4 x hx).1).1⟩)).2.2.2.2.2.1]; simp, h2V_in⟩).elim
        · exact ⟨a1, a2, v, Finset.mem_erase.mpr ⟨hv2, hv⟩,
            fun x hx => Finset.mem_erase.mpr ⟨(h1 x hx).2, (h1 x hx).1⟩,
            fun x hx => Finset.mem_erase.mpr ⟨(h2 x hx).2, (h2 x hx).1⟩, rfl⟩
        · rw [(blkP3b_props h2T ⟨hu, (hTev u hu).1⟩
            (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)
            (fun x hx => ⟨(h4 x hx).1, (hTev x (h4 x hx).1).1⟩)).2.2.2.2.2.2] at h2V_in
          simp only [List.mem_append, List.mem_singleton] at h2V_in
          rcases h2V_in with (rfl | h) | h
          · exact (hu2 rfl).elim
          · exact ((h3 2 h).2 rfl).elim
          · exact ((h4 2 h).2 rfl).elim
      obtain ⟨u0, xs3, xs4, hu0_T', hxs3_T', hxs4_T', rfl⟩ := hbU_is
      obtain ⟨xs1, xs2, v0, hv0_T', hxs1_T', hxs2_T', rfl⟩ := hbV_is
      have hu0_T : u0 ∈ T ∧ 2 ≤ u0 := ⟨hT'sub hu0_T', (hTev _ (hT'sub hu0_T')).1⟩
      have hv0_T : v0 ∈ T ∧ 2 ≤ v0 := ⟨hT'sub hv0_T', (hTev _ (hT'sub hv0_T')).1⟩
      have hxs1_T : ∀ x ∈ xs1, x ∈ T ∧ 2 ≤ x := fun x hx => ⟨hT'sub (hxs1_T' x hx), (hTev x (hT'sub (hxs1_T' x hx))).1⟩
      have hxs2_T : ∀ x ∈ xs2, x ∈ T ∧ 2 ≤ x := fun x hx => ⟨hT'sub (hxs2_T' x hx), (hTev x (hT'sub (hxs2_T' x hx))).1⟩
      have hxs3_T : ∀ x ∈ xs3, x ∈ T ∧ 2 ≤ x := fun x hx => ⟨hT'sub (hxs3_T' x hx), (hTev x (hT'sub (hxs3_T' x hx))).1⟩
      have hxs4_T : ∀ x ∈ xs4, x ∈ T ∧ 2 ≤ x := fun x hx => ⟨hT'sub (hxs4_T' x hx), (hTev x (hT'sub (hxs4_T' x hx))).1⟩
      have hP3a_1u : 1 ∈ (blkP3a xs1 xs2 v0).uLabels := by rw [(blkP3a_props h2T hv0_T hxs1_T hxs2_T).2.2.2.1]; simp
      have hP3a_2v : 2 ∈ (blkP3a xs1 xs2 v0).vLabels := by rw [(blkP3a_props h2T hv0_T hxs1_T hxs2_T).2.2.2.2.1]; simp
      have hP3b_2u : 2 ∈ (blkP3b u0 xs3 xs4).uLabels := by rw [(blkP3b_props h2T hu0_T hxs3_T hxs4_T).2.2.2.1]; simp
      have hblk_class : ∀ blk ∈ ℬ, blk ≠ blkP3a xs1 xs2 v0 → blk ≠ blkP3b u0 xs3 xs4 →
          (∃ x, 0 < x ∧ blk = blkIso x) ∨
          (∃ u xs v, u ∈ T' ∧ v ∈ T' ∧ (∀ x ∈ xs, x ∈ T') ∧ blk = blkB u xs v) := by
        intro blk hblk hneA hneB
        have hbm := hVC.1 blk hblk
        rcases classify_valid_UV_block hTev hbm.1 hbm.2.1 hbm.2.2
          ((List.nodup_flatMap.mp hndU).1 blk (Finset.mem_toList.mpr hblk))
          ((List.nodup_flatMap.mp hndV).1 blk (Finset.mem_toList.mpr hblk)) with
          ⟨x, hx, rfl⟩ | ⟨xs, hxs, rfl⟩ | ⟨u, xs, v, hu, hu2, hv, hv2, hxs, rfl⟩ |
          ⟨a1, a2, a3, _, h1, h2, h3, rfl⟩ | ⟨u, a2, a3, a4, v, _, hu, _, hv, _, h2, h3, h4, rfl⟩ |
          ⟨a1, a2, v, _, hv, _, h1, h2, rfl⟩ | ⟨u, a3, a4, _, hu, _, h3, h4, rfl⟩
        · left; exact ⟨x, hx, rfl⟩
        · exact (validCanon_disjoint_uLabels hVC hblk hbV_mem hneA 1
            (by rw [(blkU1_props (fun x hx => ⟨(hxs x hx).1, (hTev x (hxs x hx).1).1⟩)).2.2.2.1]; simp) hP3a_1u).elim
        · right; exact ⟨u, xs, v, Finset.mem_erase.mpr ⟨hu2, hu⟩, Finset.mem_erase.mpr ⟨hv2, hv⟩,
            fun x hx => Finset.mem_erase.mpr ⟨(hxs x hx).2, (hxs x hx).1⟩, rfl⟩
        · exact (validCanon_disjoint_uLabels hVC hblk hbV_mem hneA 1
            (by rw [(blkP1_props h2T (fun x hx => ⟨(h1 x hx).1, (hTev x (h1 x hx).1).1⟩)
              (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)
              (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)).2.2.2.1]; simp) hP3a_1u).elim
        · exact (validCanon_disjoint_uLabels hVC hblk hbU_mem hneB 2
            (by rw [(blkP2_props h2T ⟨hu, (hTev u hu).1⟩ ⟨hv, (hTev v hv).1⟩
              (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)
              (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)
              (fun x hx => ⟨(h4 x hx).1, (hTev x (h4 x hx).1).1⟩)).2.2.2.1]; simp) hP3b_2u).elim
        · exact (validCanon_disjoint_uLabels hVC hblk hbV_mem hneA 1
            (by rw [(blkP3a_props h2T ⟨hv, (hTev v hv).1⟩
              (fun x hx => ⟨(h1 x hx).1, (hTev x (h1 x hx).1).1⟩)
              (fun x hx => ⟨(h2 x hx).1, (hTev x (h2 x hx).1).1⟩)).2.2.2.1]; simp) hP3a_1u).elim
        · exact (validCanon_disjoint_uLabels hVC hblk hbU_mem hneB 2
            (by rw [(blkP3b_props h2T ⟨hu, (hTev u hu).1⟩
              (fun x hx => ⟨(h3 x hx).1, (hTev x (h3 x hx).1).1⟩)
              (fun x hx => ⟨(h4 x hx).1, (hTev x (h4 x hx).1).1⟩)).2.2.2.1]; simp) hP3b_2u).elim
      let B : Finset ℕ := T'.filter fun u => u = u0 ∨ ∃ xs v, blkB u xs v ∈ ℬ
      have hBT : B ⊆ T' := Finset.filter_subset _ _
      have hu0_B : u0 ∈ B := mem_filter.mpr ⟨hu0_T', Or.inl rfl⟩
      have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨u0, hu0_B⟩
      let c := B.card - 1
      have hBcard : B.card = c + 1 := by omega
      have hc_lt : c < m' := by have := Finset.card_le_card hBT; omega
      let eB := eB_fn c B hBcard; let eR := eR_fn c B hBT hBcard
      let u0_i : Fin (c + 1) := eB.symm ⟨u0, hu0_B⟩
      have hu0_eq : (eB u0_i).val = u0 := by simp [u0_i]
      have hv_in_B_of_vLabels : ∀ (v : ℕ) (blk : Block), v ∈ T' → blk ∈ ℬ → v - 1 ∈ blk.vLabels →
          blk ≠ blkIso (v - 1) → v ∈ B := by
        intro v blk hvT' hblk hvm1_v hne_iso
        have hv4 := hT'ge4 v hvT'
        have hvm1_mem : v - 1 ∈ ℬ.toList.flatMap Block.uLabels :=
          hVC.2.1.symm.subset ((perm_Icc_toList_range_map n).subset
            (Finset.mem_toList.mpr (mem_Icc.mpr ⟨by omega, by omega⟩)))
        obtain ⟨blk', hblk'_l, hvm1_u⟩ := List.mem_flatMap.mp hvm1_mem
        have hblk' := Finset.mem_toList.mp hblk'_l
        by_cases heqA : blk' = blkP3a xs1 xs2 v0
        · exfalso; subst heqA
          rw [(blkP3a_props h2T hv0_T hxs1_T hxs2_T).2.2.2.1] at hvm1_u
          simp only [List.mem_append, List.mem_singleton] at hvm1_u
          rcases hvm1_u with ((h1 | h) | h) | h
          · omega
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs1_T' _ h); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs2_T' _ h); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
          · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (h ▸ hv0_T'); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
        · by_cases heqB : blk' = blkP3b u0 xs3 xs4
          · subst heqB
            rw [(blkP3b_props h2T hu0_T hxs3_T hxs4_T).2.2.2.1] at hvm1_u
            simp only [List.mem_append, List.mem_singleton] at hvm1_u
            rcases hvm1_u with ((h | h) | h) | h
            · have := (hT'ge4 u0 hu0_T').1; have : v = u0 := by omega
              subst this; exact hu0_B
            · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs3_T' _ h); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
            · obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
            · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs4_T' _ h); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
          · rcases hblk_class blk' hblk' heqA heqB with ⟨x, _, rfl⟩ | ⟨u', xs', v', hu', hv', hxs', rfl⟩
            · exfalso
              simp only [blkIso, Block.uLabels, evenPos, ↓reduceIte, List.mem_singleton] at hvm1_u; subst hvm1_u
              exact validCanon_disjoint_vLabels hVC hblk' hblk hne_iso.symm (v - 1)
                (by simp [blkIso, Block.vLabels, oddPos]) hvm1_v
            · rw [(blkB_props ⟨hT'sub hu', (hTev u' (hT'sub hu')).1⟩ ⟨hT'sub hv', (hTev v' (hT'sub hv')).1⟩
                (fun z hz => ⟨hT'sub (hxs' z hz), (hTev z (hT'sub (hxs' z hz))).1⟩)).2.2.2.1,
                List.mem_append, List.mem_cons, List.mem_singleton] at hvm1_u
              rcases hvm1_u with (heq_u | hx') | heq_v
              · have := (hT'ge4 u' hu').1; have : v = u' := by omega
                subst this; exact mem_filter.mpr ⟨hu', Or.inr ⟨xs', v', hblk'⟩⟩
              · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (hxs' _ hx'); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
              · obtain ⟨_, ⟨k1, _⟩, _⟩ := hT'ge4 _ (heq_v ▸ hv'); obtain ⟨_, ⟨k2, _⟩, _⟩ := hv4; omega
      have hv0_B : v0 ∈ B := hv_in_B_of_vLabels v0 (blkP3a xs1 xs2 v0) hv0_T' hbV_mem
        (by rw [(blkP3a_props h2T hv0_T hxs1_T hxs2_T).2.2.2.2.1]; simp)
        (fun h => by have := congrArg (fun k => k.vs.length) h; simp [blkP3a, blkIso, dupList_length] at this; omega)
      have hexB : ∀ j : Fin c, ∃ xs : List ℕ, ∃ k : Fin (c + 1),
          blkB (eB (u0_i.succAbove j)).val xs (eB k).val ∈ ℬ ∧ (∀ x ∈ xs, x ∈ T') := by
        intro j
        obtain ⟨huT', hcases⟩ := mem_filter.mp (eB (u0_i.succAbove j)).property
        have hne_u0 : (eB (u0_i.succAbove j)).val ≠ u0 := fun h =>
          u0_i.succAbove_ne j (eB.injective (Subtype.ext (by rw [h, ← hu0_eq])))
        rcases hcases with h | ⟨xs, v, hbm⟩
        · exact (hne_u0 h).elim
        · have hneA : blkB (eB (u0_i.succAbove j)).val xs v ≠ blkP3a xs1 xs2 v0 := fun h => by
            have hhd := congrArg (fun k => k.vs.head?) h
            simp [blkB, blkP3a, List.cons_append, List.nil_append] at hhd
            have := (hT'ge4 _ huT').1; omega
          have hneB : blkB (eB (u0_i.succAbove j)).val xs v ≠ blkP3b u0 xs3 xs4 := fun h => by
            have hhd := congrArg (fun k => k.vs.head?) h
            simp [blkB, blkP3b, List.cons_append, List.nil_append] at hhd
            have h1 := (hT'ge4 _ huT').1; have h2 := (hT'ge4 _ hu0_T').1; omega
          rcases hblk_class _ hbm hneA hneB with ⟨x, _, h1⟩ | ⟨u', xs', v', hu', hv', hxs', h1⟩
          · have := congrArg (fun k => k.vs.length) h1; simp [blkIso, blkB, dupList_length] at this
          · obtain ⟨rfl, rfl, rfl⟩ := blkB_inj h1
            have hvB : v ∈ B := hv_in_B_of_vLabels v _ hv' hbm
              (by rw [(blkB_props ⟨hT'sub hu', (hTev _ (hT'sub hu')).1⟩ ⟨hT'sub hv', (hTev _ (hT'sub hv')).1⟩
                (fun z hz => ⟨hT'sub (hxs' z hz), (hTev z (hT'sub (hxs' z hz))).1⟩)).2.2.2.2.1]; simp)
              (fun h => by have := congrArg (fun k => k.vs.length) h; simp [blkB, blkIso, dupList_length] at this)
            exact ⟨xs, eB.symm ⟨v, hvB⟩, by simpa using hbm, hxs'⟩
      choose xsB fB_sub hfB_mem hfB_T' using hexB
      let fB : Fin (c + 1) → Fin (c + 1) := fun i =>
        if h : i = u0_i then eB.symm ⟨v0, hv0_B⟩
        else fB_sub (Classical.choose (Fin.exists_succAbove_eq h))
      have hfB_u0 : fB u0_i = eB.symm ⟨v0, hv0_B⟩ := by simp [fB]
      have hfB_succ : ∀ j : Fin c, fB (u0_i.succAbove j) = fB_sub j := by
        intro j
        have hne : u0_i.succAbove j ≠ u0_i := u0_i.succAbove_ne j
        simp only [fB, dif_neg hne]
        congr 1; exact u0_i.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
      have hfB_inj : Function.Injective fB := by
        intro i1 i2 heq; by_contra hne
        have hmem_u_end : ∀ i : Fin (c + 1), ∃ blk ∈ ℬ, (eB (fB i)).val ∈ blk.uLabels ∧
            blk.vs.head? = if i = u0_i then some 1 else some ((eB i).val - 1) := by
          intro i; by_cases hi : i = u0_i
          · subst hi; refine ⟨blkP3a xs1 xs2 v0, hbV_mem, ?_, ?_⟩
            · rw [hfB_u0, (blkP3a_props h2T hv0_T hxs1_T hxs2_T).2.2.2.1]; simp
            · simp [blkP3a, List.cons_append]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            refine ⟨blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (fB_sub j)).val, hfB_mem j, ?_, ?_⟩
            · rw [hfB_succ j, (blkB_props ⟨hT'sub (hBT (eB (u0_i.succAbove j)).property), (hTev _ (hT'sub (hBT (eB (u0_i.succAbove j)).property))).1⟩
                ⟨hT'sub (hBT (eB (fB_sub j)).property), (hTev _ (hT'sub (hBT (eB (fB_sub j)).property))).1⟩
                (fun z hz => ⟨hT'sub (hfB_T' j z hz), (hTev z (hT'sub (hfB_T' j z hz))).1⟩)).2.2.2.1]; simp
            · simp [blkB, List.cons_append, u0_i.succAbove_ne j]
        obtain ⟨b1, hb1, hm1, hhd1⟩ := hmem_u_end i1
        obtain ⟨b2, hb2, hm2, hhd2⟩ := hmem_u_end i2
        have hneb : b1 ≠ b2 := fun h => by
          rw [h, hhd2] at hhd1
          by_cases h1 : i1 = u0_i <;> by_cases h2 : i2 = u0_i
          · exact hne (h1.trans h2.symm)
          · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hhd1
            have := (hT'ge4 _ (hBT (eB i2).property)).1; omega
          · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hhd1
            have := (hT'ge4 _ (hBT (eB i1).property)).1; omega
          · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hhd1
            have := (hT'ge4 _ (hBT (eB i1).property)).1; have := (hT'ge4 _ (hBT (eB i2).property)).1
            exact hne (eB.injective (Subtype.ext (by omega)))
        exact validCanon_disjoint_uLabels hVC hb1 hb2 hneb (eB (fB i1)).val hm1 (heq ▸ hm2)
      let σ : Perm (Fin (c + 1)) := Equiv.ofBijective fB (Finite.injective_iff_bijective.mp hfB_inj)
      have hσ_u0 : (eB (σ u0_i)).val = v0 := by change (eB (fB u0_i)).val = v0; simp [hfB_u0]
      have hσ_succ : ∀ j : Fin c, σ (u0_i.succAbove j) = fB_sub j := fun j => hfB_succ j
      let L_rest := (xs1 ++ xs2 ++ xs3 ++ xs4) ++ (List.ofFn xsB).flatten
      let actBlocks : List Block := blkP3a xs1 xs2 v0 :: blkP3b u0 xs3 xs4 ::
        List.ofFn fun j : Fin c => blkB (eB (u0_i.succAbove j)).val (xsB j) (eB (σ (u0_i.succAbove j))).val
      have hact_sub : ∀ blk ∈ actBlocks, blk ∈ ℬ := fun blk hb => by
        simp only [actBlocks, List.mem_cons, List.mem_ofFn] at hb
        rcases hb with rfl | rfl | ⟨j, rfl⟩
        · exact hbV_mem
        · exact hbU_mem
        · rw [hσ_succ j]; exact hfB_mem j
      have hact_nd : actBlocks.Nodup := by
        apply nodup_of_head_inj
        simp only [actBlocks, List.map_cons, List.map_ofFn, Function.comp_def, blkP3a, blkP3b, blkB,
          List.cons_append, List.nil_append, List.head?_cons, List.nodup_cons, List.mem_cons,
          List.mem_ofFn, List.nodup_ofFn]
        refine ⟨?_, ?_, ?_⟩
        · rintro (h | ⟨j, hj⟩)
          · simp only [Option.some.injEq] at h; have := (hT'ge4 u0 hu0_T').1; omega
          · simp only [Option.some.injEq] at hj; have := (hT'ge4 _ (hBT (eB (u0_i.succAbove j)).property)).1; omega
        · rintro ⟨j, hj⟩; simp only [Option.some.injEq] at hj
          have h1 := (hT'ge4 u0 hu0_T').1; have h2 := (hT'ge4 _ (hBT (eB (u0_i.succAbove j)).property)).1
          exact u0_i.succAbove_ne j (eB.injective (Subtype.ext (by rw [hu0_eq]; omega)))
        · intro i j hij; simp only [Option.some.injEq] at hij
          have h1 := (hT'ge4 _ (hBT (eB (u0_i.succAbove i)).property)).1
          have h2 := (hT'ge4 _ (hBT (eB (u0_i.succAbove j)).property)).1
          exact u0_i.succAbove_right_injective (eB.injective (Subtype.ext (by omega)))
      have hrest_iso : ∀ blk ∈ ℬ, blk ∉ actBlocks → ∃ x ∈ isoSet n T B, blk = blkIso x := by
        intro blk hblk hnot
        have hneA : blk ≠ blkP3a xs1 xs2 v0 := fun h => hnot (h ▸ List.mem_cons_self)
        have hneB : blk ≠ blkP3b u0 xs3 xs4 := fun h => hnot (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        rcases hblk_class blk hblk hneA hneB with ⟨x, hx, rfl⟩ | ⟨u, xs, v, hu, hv, hxs, rfl⟩
        · refine ⟨x, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
          · have hx_mem : x ∈ (List.range n).map (· + 1) :=
              hVC.2.1.subset (List.mem_flatMap.mpr ⟨blkIso x, Finset.mem_toList.mpr hblk,
                by simp [blkIso, Block.uLabels, evenPos]⟩)
            obtain ⟨k, hk, heq⟩ := List.mem_map.mp hx_mem
            have := List.mem_range.mp hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
            rintro (rfl | hxT | ⟨u, huB, rfl⟩)
            · exact validCanon_disjoint_uLabels hVC hblk hbV_mem hneA 1
                (by simp [blkIso, Block.uLabels, evenPos]) hP3a_1u
            · have hx_int : x ∈ ℬ.toList.flatMap Block.intU := by rw [← List.mem_toFinset, hVC.2.2.2.1]; exact hxT
              obtain ⟨blk', hblk'_l, hxi⟩ := List.mem_flatMap.mp hx_int
              have hblk' := Finset.mem_toList.mp hblk'_l
              have hne_b : blkIso x ≠ blk' := fun h => by
                rw [← h, (blkIso_props (T := T) hx).2.2.2.2.2.1] at hxi; simp at hxi
              have hb' := hVC.1 blk' hblk'
              have hs' : blk'.startU = true := ((Block.isUV_iff blk').mp hb'.2.2).1
              obtain ⟨_, hev'⟩ := Block.uLabels_length_of_isUV hb'.2.2
              obtain ⟨v', hv'⟩ := (Block.uLabels_eq_cons_intU_aux 0 blk'.vs blk'.edges hb'.1 hev').1 rfl
              exact validCanon_disjoint_uLabels hVC hblk hblk' hne_b x (by simp [blkIso, Block.uLabels, evenPos])
                (by unfold Block.intU at hxi; unfold Block.uLabels; simp only [hs', ↓reduceIte] at hxi ⊢
                    rw [hv']; exact List.mem_cons_of_mem v' hxi)
            · by_cases hu_eq : u = u0
              · subst hu_eq
                exact validCanon_disjoint_uLabels hVC hblk hbU_mem hneB (u - 1)
                  (by simp [blkIso, Block.uLabels, evenPos])
                  (by rw [(blkP3b_props h2T hu0_T hxs3_T hxs4_T).2.2.2.1]; simp)
              · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (show eB.symm ⟨u, huB⟩ ≠ u0_i from fun h =>
                  hu_eq (by have := congrArg (fun k => (eB k).val) h; simpa [hu0_eq] using this))
                have hjeq : (eB (u0_i.succAbove j)).val = u := by rw [hj]; simp
                exact validCanon_disjoint_uLabels hVC hblk (hfB_mem j)
                  (fun h => hnot (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, by rw [hσ_succ j]⟩)))) (u - 1)
                  (by simp [blkIso, Block.uLabels, evenPos])
                  (by rw [(blkB_props ⟨hT'sub (hBT (eB (u0_i.succAbove j)).property), (hTev _ (hT'sub (hBT (eB (u0_i.succAbove j)).property))).1⟩
                    ⟨hT'sub (hBT (eB (fB_sub j)).property), (hTev _ (hT'sub (hBT (eB (fB_sub j)).property))).1⟩
                    (fun z hz => ⟨hT'sub (hfB_T' j z hz), (hTev z (hT'sub (hfB_T' j z hz))).1⟩)).2.2.2.1, hjeq]; simp)
        · have huB : u ∈ B := mem_filter.mpr ⟨hu, Or.inr ⟨xs, v, hblk⟩⟩
          by_cases hu_eq : u = u0
          · subst hu_eq
            exact (validCanon_disjoint_uLabels hVC hblk hbU_mem hneB (u - 1)
              (by rw [(blkB_props ⟨hT'sub hu, (hTev u (hT'sub hu)).1⟩ ⟨hT'sub hv, (hTev v (hT'sub hv)).1⟩
                (fun z hz => ⟨hT'sub (hxs z hz), (hTev z (hT'sub (hxs z hz))).1⟩)).2.2.2.1]; simp)
              (by rw [(blkP3b_props h2T hu0_T hxs3_T hxs4_T).2.2.2.1]; simp)).elim
          · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (show eB.symm ⟨u, huB⟩ ≠ u0_i from fun h =>
              hu_eq (by have := congrArg (fun k => (eB k).val) h; simpa [hu0_eq] using this))
            have hjeq : (eB (u0_i.succAbove j)).val = u := by rw [hj]; simp
            exact (validCanon_disjoint_uLabels hVC hblk (hfB_mem j)
              (fun h => hnot (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, by rw [hσ_succ j]⟩)))) (u - 1)
              (by rw [(blkB_props ⟨hT'sub hu, (hTev u (hT'sub hu)).1⟩ ⟨hT'sub hv, (hTev v (hT'sub hv)).1⟩
                (fun z hz => ⟨hT'sub (hxs z hz), (hTev z (hT'sub (hxs z hz))).1⟩)).2.2.2.1]; simp)
              (by rw [(blkB_props ⟨hT'sub (hBT (eB (u0_i.succAbove j)).property), (hTev _ (hT'sub (hBT (eB (u0_i.succAbove j)).property))).1⟩
                ⟨hT'sub (hBT (eB (fB_sub j)).property), (hTev _ (hT'sub (hBT (eB (fB_sub j)).property))).1⟩
                (fun z hz => ⟨hT'sub (hfB_T' j z hz), (hTev z (hT'sub (hfB_T' j z hz))).1⟩)).2.2.2.1, hjeq]; simp)).elim
      have hact_intU_perm : (actBlocks.flatMap Block.intU).Perm
          (2 :: (L_rest ++ (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val))) := by
        simp only [actBlocks, L_rest, List.flatMap_cons,
          (blkP3a_props h2T hv0_T hxs1_T hxs2_T).2.2.2.2.2.1,
          (blkP3b_props h2T hu0_T hxs3_T hxs4_T).2.2.2.2.2.1]
        have q0 : ((xs1 ++ xs2 ++ [v0]) ++ (xs3 ++ [2] ++ xs4)).Perm (2 :: (xs1 ++ xs2 ++ xs3 ++ xs4 ++ [v0])) := by
          have s1 : ((xs1 ++ xs2 ++ [v0]) ++ (xs3 ++ [2] ++ xs4)).Perm (2 :: ((xs1 ++ xs2 ++ [v0]) ++ (xs3 ++ xs4))) := by
            simpa [List.append_assoc] using List.perm_middle (a := 2) (l₁ := xs1 ++ xs2 ++ [v0] ++ xs3) (l₂ := xs4)
          refine s1.trans (List.Perm.cons 2 ?_)
          have s2 : ([v0] ++ (xs3 ++ xs4)).Perm ((xs3 ++ xs4) ++ [v0]) := List.perm_append_comm
          simpa [List.append_assoc] using s2.append_left (xs1 ++ xs2)
        rw [← List.append_assoc]
        refine (q0.append (blkB_list_intU_perm c (fun j => (eB (u0_i.succAbove j)).val)
          (fun j => (eB (σ (u0_i.succAbove j))).val) xsB
          (fun j => ⟨hT'sub (hBT (eB (u0_i.succAbove j)).property), (hTev _ (hT'sub (hBT (eB (u0_i.succAbove j)).property))).1⟩)
          (fun j => ⟨hT'sub (hBT (eB (σ (u0_i.succAbove j))).property), (hTev _ (hT'sub (hBT (eB (σ (u0_i.succAbove j))).property))).1⟩)
          (fun j z hz => ⟨hT'sub (hfB_T' j z hz), (hTev z (hT'sub (hfB_T' j z hz))).1⟩))).trans ?_
        simp only [List.cons_append, List.append_assoc]
        apply List.Perm.cons; apply List.Perm.append_left; apply List.Perm.append_left
        apply List.Perm.append_left; apply List.Perm.append_left
        simpa [List.append_assoc] using (List.perm_middle (a := v0) (l₁ := (List.ofFn xsB).flatten)
          (l₂ := List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val)).symm
      have hB_v_perm : (v0 :: List.ofFn fun j : Fin c => (eB (σ (u0_i.succAbove j))).val).Perm B.toList := by
        rw [← hσ_u0]
        exact (cons_succAbove_perm (fun i => (eB (σ i)).val) u0_i).trans (list_ofFn_perm_finset_toList eB σ)
      have hnd_sp : (L_rest ++ B.toList).Nodup :=
        ((List.Perm.refl L_rest).append hB_v_perm).nodup_iff.mp
          (List.nodup_cons.mp (hact_intU_perm.nodup_iff.mp (act_sub_validCanon_intU_nodup hVC hact_sub hact_nd))).2
      have hLrest_nd : L_rest.Nodup := (List.nodup_append.mp hnd_sp).1
      have hLrest_toFinset : L_rest.toFinset = T' \ B := by
        ext x; simp only [List.mem_toFinset, Finset.mem_sdiff]
        constructor
        · intro hxL
          have hxT' : x ∈ T' := by
            simp only [L_rest, List.mem_append] at hxL
            rcases hxL with (((h1 | h2) | h3) | h4) | hxf
            · exact hxs1_T' x h1
            · exact hxs2_T' x h2
            · exact hxs3_T' x h3
            · exact hxs4_T' x h4
            · obtain ⟨xs, hxs_m, hxxs⟩ := List.mem_flatten.mp hxf
              obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hxs_m; exact hfB_T' j x hxxs
          exact ⟨hxT', fun hxB => (List.nodup_append.mp hnd_sp).2.2 x hxL x (Finset.mem_toList.mpr hxB) rfl⟩
        · rintro ⟨hxT', hxnB⟩
          have hx_int : x ∈ ℬ.toList.flatMap Block.intU := by
            rw [← List.mem_toFinset, hVC.2.2.2.1]; exact hT'sub hxT'
          obtain ⟨blk, hblk_l, hxi⟩ := List.mem_flatMap.mp hx_int
          have hblk := Finset.mem_toList.mp hblk_l
          by_cases ha : blk ∈ actBlocks
          · have hmem := hact_intU_perm.subset (List.mem_flatMap.mpr ⟨blk, ha, hxi⟩)
            rcases List.mem_cons.mp hmem with rfl | htail
            · exact (h2notT' hxT').elim
            · rcases List.mem_append.mp htail with hL | hB'
              · exact hL
              · exact (hxnB (Finset.mem_toList.mp (hB_v_perm.subset hB'))).elim
          · obtain ⟨y, hy, rfl⟩ := hrest_iso blk hblk ha
            have hy1 : 0 < y := by have := (mem_Icc.mp (Finset.mem_sdiff.mp hy).1).1; omega
            rw [(blkIso_props (T := T) hy1).2.2.2.2.2.1] at hxi; simp at hxi
      obtain ⟨πR, hπR⟩ := perm_of_nodup_toFinset_eq eR hLrest_nd hLrest_toFinset
      let f_all : Fin (4 + c) → List ℕ := Fin.addCases ![xs1, xs2, xs3, xs4] xsB
      let rs : Fin (4 + c) → ℕ := fun k => (f_all k).length
      have hf_flat : (List.ofFn f_all).flatten = L_rest := by
        rw [list_ofFn_add, List.flatten_append]
        simp [f_all, List.ofFn_succ, L_rest, List.append_assoc]
      have hrs_mem : rs ∈ weakComp (4 + c) (m' - (c + 1)) := by
        rw [mem_weakComp]
        have hlen : L_rest.length = m' - (c + 1) := by rw [← hπR]; simp
        have hsum : (∑ k, rs k) = (List.ofFn f_all).flatten.length := by
          rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]; rfl
        rw [hsum, hf_flat, hlen]
      have hslice_eq : sliceFin rs L_rest = f_all := by
        rw [← hf_flat]; exact sliceFin_of_flatten f_all
      refine ⟨⟨c, B, u0_i, σ, πR, rs⟩, mem_sigma.mpr ⟨mem_range.mpr hc_lt,
        mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hBT, hBcard⟩,
          mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, hrs_mem⟩⟩⟩⟩⟩, ?_⟩
      simp only [toCanon]; rw [dif_pos ⟨hBT, hBcard⟩]
      have hL_eq_build : buildL c B hBT hBcard u0_i σ πR rs = actBlocks ++ (isoSet n T B).toList.map blkIso := by
        dsimp only [buildL, actBlocks]; rw [hπR, hslice_eq]
        simp only [f_all, Fin.addCases_left, Fin.addCases_right]
        change (blkP3a xs1 xs2 (eB (σ u0_i)).val :: blkP3b (eB u0_i).val xs3 xs4 :: _) ++ _ = _
        rw [hu0_eq, hσ_u0]
      rw [hL_eq_build]
      refine validCanon_eq_act_append_iso hVC hact_sub hrest_iso fun x hx hx_iso => ?_
      obtain ⟨blk', hblk', hxu⟩ := List.mem_flatMap.mp hx
      simp only [actBlocks, List.mem_cons, List.mem_ofFn] at hblk'
      rcases hblk' with rfl | rfl | ⟨j, rfl⟩
      · rw [(blkP3a_props h2T hv0_T hxs1_T hxs2_T).2.2.2.1] at hxu
        simp only [List.mem_append, List.mem_singleton] at hxu
        rcases hxu with ((rfl | h) | h) | rfl
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_self 1 _)
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs1_T x h).1))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs2_T x h).1))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ hv0_T.1))
      · rw [(blkP3b_props h2T hu0_T hxs3_T hxs4_T).2.2.2.1] at hxu
        simp only [List.mem_append, List.mem_singleton] at hxu
        rcases hxu with ((rfl | h) | rfl) | h
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨u0, hu0_B, rfl⟩)))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs3_T x h).1))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h2T))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hxs4_T x h).1))
      · rw [(blkB_props ⟨hT'sub (hBT (eB (u0_i.succAbove j)).property), (hTev _ (hT'sub (hBT (eB (u0_i.succAbove j)).property))).1⟩
          ⟨hT'sub (hBT (eB (σ (u0_i.succAbove j))).property), (hTev _ (hT'sub (hBT (eB (σ (u0_i.succAbove j))).property))).1⟩
          (fun z hz => ⟨hT'sub (hfB_T' j z hz), (hTev z (hT'sub (hfB_T' j z hz))).1⟩)).2.2.2.1,
          List.mem_append, List.mem_cons, List.mem_singleton] at hxu
        rcases hxu with (rfl | hxi) | rfl
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(eB (u0_i.succAbove j)).val, (eB (u0_i.succAbove j)).property, rfl⟩)))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hT'sub (hfB_T' j x hxi))))
        · exact (Finset.mem_sdiff.mp hx_iso).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hT'sub (hBT (eB (σ (u0_i.succAbove j))).property))))
    · intro p hp
      obtain ⟨_, hfib⟩ := mem_sigma.mp hp; obtain ⟨hBpc, hrest⟩ := mem_sigma.mp hfib
      obtain ⟨hBT, hBcard⟩ := mem_powersetCard.mp hBpc
      have hrs := (mem_product.mp (mem_product.mp (mem_product.mp hrest).2).2).2
      simp only [toCanon, dif_pos (And.intro hBT hBcard)]
      exact (hbuild_props p.1 p.2.1 hBT hBcard p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 hrs).2.symm
  rw [hsum_bij, coeff_mul_Z_hPS_sq_eq_weakComp a3PS 4 m' _ coeff_a3PS_eq_sum]
  dsimp only [paramS3]; rw [my_sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [mem_range] at hc
  dsimp only [fiberS3]
  have hcol := sum_sigma_prod4 (T'.powersetCard (c + 1)) (univ : Finset (Fin (c + 1)))
    (univ : Finset (Perm (Fin (c + 1)))) (univ : Finset (Perm (Fin (m' - (c + 1)))))
    (weakComp (4 + c) (m' - (c + 1)))
    (fun rs => Polynomial.X ^ (n / 2 - (m' + 1)) *
      ((Polynomial.C ((-1 : ℤ) ^ rs (Fin.castAdd c 1)) *
        (if Even (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 1)) then Polynomial.X else 1)) *
      (Polynomial.C ((-1 : ℤ) ^ rs (Fin.castAdd c 2)) *
        (if Even (rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3)) then Polynomial.X else 1))) *
      ∏ j : Fin c, wg (rs (Fin.natAdd 4 j) + 1))
  rw [hcol]
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have hfac : m'.choose (c + 1) * (c + 1).factorial * (m' - (c + 1)).factorial = m'.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hmul_out :
      ∑ rs ∈ weakComp (4 + c) (m' - (c + 1)),
        Polynomial.X ^ (n / 2 - (m' + 1)) *
          ((Polynomial.C ((-1 : ℤ) ^ rs (Fin.castAdd c 1)) *
            (if Even (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 1)) then Polynomial.X else 1)) *
          (Polynomial.C ((-1 : ℤ) ^ rs (Fin.castAdd c 2)) *
            (if Even (rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3)) then Polynomial.X else 1))) *
          ∏ j : Fin c, wg (rs (Fin.natAdd 4 j) + 1) =
      Polynomial.X ^ (n / 2 - (m' + 1)) *
        ∑ rs ∈ weakComp (4 + c) (m' - (c + 1)),
          ((Polynomial.C ((-1 : ℤ) ^ rs (Fin.castAdd c 1)) *
            (if Even (rs (Fin.castAdd c 0) + rs (Fin.castAdd c 1)) then Polynomial.X else 1)) *
          (Polynomial.C ((-1 : ℤ) ^ rs (Fin.castAdd c 2)) *
            (if Even (rs (Fin.castAdd c 2) + rs (Fin.castAdd c 3)) then Polynomial.X else 1))) *
          ∏ j : Fin c, wg (rs (Fin.natAdd 4 j) + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hmul_out]
  have hcast : (m'.choose (c + 1) : PY) * ((c + 1).factorial : PY) * ((m' - (c + 1)).factorial : PY) =
      Polynomial.C (m'.factorial : ℤ) := by
    rw [← hfac, map_natCast]; push_cast; rfl
  rw [← hcast]; ring

lemma polyQ_caseC {n : ℕ} {T : Finset ℕ} (hT : T ⊆ dyadicL n) (h2T : 2 ∈ T) :
    polyQ n T = Polynomial.C (T.card.factorial : ℤ) * Polynomial.X ^ (n / 2) := by
  let T' := T.erase 2
  let m' := T'.card
  have hTcard : T.card = m' + 1 := (Finset.card_erase_add_one h2T).symm
  have hT_le_half : m' + 1 ≤ n / 2 := by rw [← hTcard]; exact (isoSet_even_card hT (Finset.empty_subset T)).2
  let S1 := (validCanonFinset n T).filter fun ℬ => ∃ b ∈ ℬ, 2 ∈ b.intU ∧ 2 ∈ b.intV ∧ 1 ∈ b.uLabels
  let S2 := (validCanonFinset n T).filter fun ℬ => ∃ b ∈ ℬ, 2 ∈ b.intU ∧ 2 ∈ b.intV ∧ 1 ∉ b.uLabels
  let S3 := (validCanonFinset n T).filter fun ℬ => ¬∃ b ∈ ℬ, 2 ∈ b.intU ∧ 2 ∈ b.intV
  have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun ℬ h1 h2 => by
    obtain ⟨hℬ, b1, hb1, h2u1, _, h1u1⟩ := mem_filter.mp h1
    obtain ⟨_, b2, hb2, h2u2, _, h1nu2⟩ := mem_filter.mp h2
    have hVC := (mem_validCanonFinset_iff hT).mp hℬ
    have h2inU : ∀ b ∈ ℬ, 2 ∈ b.intU → 2 ∈ b.uLabels := fun b hb h2i => by
      have hbm := hVC.1 b hb
      have hs : b.startU = true := ((Block.isUV_iff b).mp hbm.2.2).1
      obtain ⟨_, hev⟩ := Block.uLabels_length_of_isUV hbm.2.2
      obtain ⟨v0, hv0⟩ := (Block.uLabels_eq_cons_intU_aux 0 b.vs b.edges hbm.1 hev).1 rfl
      unfold Block.intU at h2i; unfold Block.uLabels; simp only [hs, ↓reduceIte] at h2i ⊢
      rw [hv0]; exact List.mem_cons_of_mem v0 h2i
    by_cases heq : b1 = b2
    · subst heq; exact h1nu2 h1u1
    · exact validCanon_disjoint_uLabels hVC hb1 hb2 heq 2 (h2inU b1 hb1 h2u1) (h2inU b2 hb2 h2u2)
  have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun ℬ h12 h3 => by
    have hno := (mem_filter.mp h3).2
    rcases mem_union.mp h12 with h1 | h2
    · obtain ⟨_, b, hb, hu, hv, _⟩ := mem_filter.mp h1; exact hno ⟨b, hb, hu, hv⟩
    · obtain ⟨_, b, hb, hu, hv, _⟩ := mem_filter.mp h2; exact hno ⟨b, hb, hu, hv⟩
  have hunion : (S1 ∪ S2) ∪ S3 = validCanonFinset n T := by
    ext ℬ; simp only [S1, S2, S3, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hℬ
      by_cases hex : ∃ b ∈ ℬ, 2 ∈ b.intU ∧ 2 ∈ b.intV
      · obtain ⟨b, hb, hu, hv⟩ := hex
        by_cases h1 : 1 ∈ b.uLabels
        · left; left; exact ⟨hℬ, b, hb, hu, hv, h1⟩
        · left; right; exact ⟨hℬ, b, hb, hu, hv, h1⟩
      · right; exact ⟨hℬ, hex⟩
  have hsplit : polyQ n T =
      (∑ ℬ ∈ S1, Polynomial.C (canonSign ℬ) * Polynomial.X ^ canonJ ℬ) +
      (∑ ℬ ∈ S2, Polynomial.C (canonSign ℬ) * Polynomial.X ^ canonJ ℬ) +
      (∑ ℬ ∈ S3, Polynomial.C (canonSign ℬ) * Polynomial.X ^ canonJ ℬ) := by
    unfold polyQ; rw [← hunion, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
  rw [hsplit, polyQ_caseC_S1 hT h2T, polyQ_caseC_S2 hT h2T, polyQ_caseC_S3 hT h2T]
  have hcoeff_sum :
      PowerSeries.coeff m' (hPS * a1PS) + (- PowerSeries.coeff m' (Z * hPS ^ 2 * fPS * a2PS)) +
        PowerSeries.coeff m' (Z * hPS ^ 2 * a3PS) =
      (((m' + 1 : ℕ) : ℤ) : PY) * Polynomial.X ^ (m' + 1) := by
    rw [← caseC_genfun m', map_add, map_sub]; ring
  have hstep :
      Polynomial.C (m'.factorial : ℤ) * Polynomial.X ^ (n / 2 - (m' + 1)) * PowerSeries.coeff m' (hPS * a1PS) +
      Polynomial.C (m'.factorial : ℤ) * Polynomial.X ^ (n / 2 - (m' + 1)) * (- PowerSeries.coeff m' (Z * hPS ^ 2 * fPS * a2PS)) +
      Polynomial.C (m'.factorial : ℤ) * Polynomial.X ^ (n / 2 - (m' + 1)) * PowerSeries.coeff m' (Z * hPS ^ 2 * a3PS) =
      Polynomial.C (m'.factorial : ℤ) * Polynomial.X ^ (n / 2 - (m' + 1)) *
        (PowerSeries.coeff m' (hPS * a1PS) + (- PowerSeries.coeff m' (Z * hPS ^ 2 * fPS * a2PS)) +
          PowerSeries.coeff m' (Z * hPS ^ 2 * a3PS)) := by ring
  rw [hstep, hcoeff_sum, hTcard, Nat.factorial_succ m']
  have hpow : (Polynomial.X : PY) ^ (n / 2 - (m' + 1)) * (Polynomial.X : PY) ^ (m' + 1) =
      (Polynomial.X : PY) ^ (n / 2) := by rw [← pow_add, Nat.sub_add_cancel hT_le_half]
  have hcast : Polynomial.C ((m' + 1) * m'.factorial : ℤ) =
      Polynomial.C (m'.factorial : ℤ) * (((m' + 1 : ℕ) : ℤ) : PY) := by
    rw [← Polynomial.C_eq_intCast, ← map_mul]; congr 1; push_cast; ring
  calc Polynomial.C (m'.factorial : ℤ) * (Polynomial.X : PY) ^ (n / 2 - (m' + 1)) *
        ((((m' + 1 : ℕ) : ℤ) : PY) * (Polynomial.X : PY) ^ (m' + 1))
      = (Polynomial.C (m'.factorial : ℤ) * (((m' + 1 : ℕ) : ℤ) : PY)) *
          ((Polynomial.X : PY) ^ (n / 2 - (m' + 1)) * (Polynomial.X : PY) ^ (m' + 1)) := by ring
    _ = _ := by rw [← hcast, hpow]; push_cast; rfl

lemma polyQ_eq {n : ℕ} {T : Finset ℕ} (hT : T ⊆ dyadicL n) :
    polyQ n T =
      Polynomial.C ((if T = ∅ ∨ 2 ∈ T then 1 else 2 : ℤ) * (T.card.factorial : ℤ)) *
        Polynomial.X ^ (n / 2) := by
  by_cases hE : T = ∅
  · subst hE; simpa using polyQ_empty n
  · by_cases h2 : 2 ∈ T
    · simpa [h2] using polyQ_caseC hT h2
    · simpa [hE, h2] using polyQ_caseB hT (Finset.nonempty_iff_ne_empty.mpr hE) h2

end EvalPolyQ

end MO385398H2

theorem OMA.solution : OMA.R_mo_385398_R2_H2_R1.H2 := by
  open Finset Equiv Polynomial MO385398H2 in
  open scoped Classical in
  intro n
  dsimp only
  -- Rewrite double sum over Perm (Fin (n + 1)) as sum over T ∈ (dyadicL n).powerset
  have hsum_T :
      (∑ a : Perm (Fin (n + 1)), ∑ b : Perm (Fin (n + 1)),
        if pathOk a b ∧ (pathW a b = 1 ∨ (Even (pathW a b) ∧ IsPrimePow (pathW a b)))
        then pathS a b * (pathW a b : ℤ) else 0) =
      ∑ T ∈ (dyadicL n).powerset, (∑ p ∈ dyadicPairs n T, pathS p.1 p.2) * (∏ t ∈ T, (t : ℤ)) := by
    let P := Perm (Fin (n + 1))
    let good : Finset (P × P) := univ.filter fun p => pathOk p.1 p.2 ∧ ∃ e : ℕ, pathW p.1 p.2 = 2 ^ e
    have hlhs : (∑ a : P, ∑ b : P,
        if pathOk a b ∧ (pathW a b = 1 ∨ (Even (pathW a b) ∧ IsPrimePow (pathW a b)))
        then pathS a b * (pathW a b : ℤ) else 0) =
        ∑ p ∈ good, pathS p.1 p.2 * (pathW p.1 p.2 : ℤ) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ⟨a, b⟩
      simp only [good, mem_filter, mem_univ, true_and, pow2_iff_eq_one_or_even_isPrimePow]
    rw [hlhs]
    have hfib : ∑ p ∈ good, pathS p.1 p.2 * (pathW p.1 p.2 : ℤ) =
        ∑ T ∈ (dyadicL n).powerset,
          ∑ p ∈ good.filter (fun p => splitSetU p.1 p.2 = T), pathS p.1 p.2 * (pathW p.1 p.2 : ℤ) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
      obtain ⟨_, hok, hw⟩ := mem_filter.mp hp
      exact mem_powerset.mpr (splitSet_eq_and_W p.1 p.2 hok hw).1
    rw [hfib]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hfeq : good.filter (fun p => splitSetU p.1 p.2 = T) = dyadicPairs n T := by
      ext p; simp only [good, dyadicPairs, mem_filter, mem_univ, true_and, and_assoc]
    rw [hfeq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨_, hok, hw, hTU⟩ := mem_filter.mp hp
    have hW := (splitSet_eq_and_W p.1 p.2 hok hw).2.2.1
    rw [hW, hTU, Nat.cast_prod]
  have hmain :
      2 * (((n / 2 : ℕ) : ℤ) + 1 + ((n / 2 % 2 : ℕ) : ℤ)) *
        (∑ a : Perm (Fin (n + 1)), ∑ b : Perm (Fin (n + 1)),
          if pathOk a b ∧ (pathW a b = 1 ∨ (Even (pathW a b) ∧ IsPrimePow (pathW a b)))
          then pathS a b * (pathW a b : ℤ) else 0) =
      ∑ T ∈ (dyadicL n).powerset,
        (if T = ∅ ∨ 2 ∈ T then 1 else 2 : ℤ) * (T.card.factorial : ℤ) *
          ((n + 2 - T.card).factorial : ℤ) * (∏ t ∈ T, (t : ℤ)) := by
    apply Int.cast_injective (α := ℚ)
    rw [hsum_T, Int.cast_mul, Int.cast_sum, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTsub : T ⊆ dyadicL n := mem_powerset.mp hT
    rw [Int.cast_mul (∑ p ∈ dyadicPairs n T, pathS p.1 p.2), sum_dyadicPairs_eq_int01 hTsub, polyQ_eq hTsub]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    have hmul : (1 - Polynomial.X : Polynomial ℚ) *
        (Polynomial.C ((Int.castRingHom ℚ) ((if T = ∅ ∨ 2 ∈ T then 1 else 2 : ℤ) * (T.card.factorial : ℤ))) *
          (1 - 2 * Polynomial.X : Polynomial ℚ) ^ (n / 2)) =
        Polynomial.C (((if T = ∅ ∨ 2 ∈ T then 1 else 2 : ℤ) * (T.card.factorial : ℤ) : ℤ) : ℚ) *
          ((1 - Polynomial.X : Polynomial ℚ) * (1 - 2 * Polynomial.X : Polynomial ℚ) ^ (n / 2)) := by
      have : (Int.castRingHom ℚ) ((if T = ∅ ∨ 2 ∈ T then 1 else 2 : ℤ) * (T.card.factorial : ℤ)) =
          (((if T = ∅ ∨ 2 ∈ T then 1 else 2 : ℤ) * (T.card.factorial : ℤ) : ℤ) : ℚ) := rfl
      rw [this]; ring
    rw [hmul, int01_C_mul]
    have hD := int01_orientation_denom (n / 2)
    have hD_cast : (((2 * (((n / 2 : ℕ) : ℤ) + 1 + ((n / 2 % 2 : ℕ) : ℤ))) : ℤ) : ℚ) =
        2 * (((n / 2 : ℕ) : ℚ) + 1 + ((n / 2 % 2 : ℕ) : ℚ)) := by push_cast; rfl
    rw [hD_cast]
    have hcalc :
        (2 * (((n / 2 : ℕ) : ℚ) + 1 + ((n / 2 % 2 : ℕ) : ℚ))) *
          (((n + 2 - T.card).factorial : ℚ) *
            ((((if T = ∅ ∨ 2 ∈ T then 1 else 2 : ℤ) * (T.card.factorial : ℤ) : ℤ) : ℚ) *
              int01 ((1 - Polynomial.X : Polynomial ℚ) * (1 - 2 * Polynomial.X : Polynomial ℚ) ^ (n / 2))) *
            ((∏ t ∈ T, (t : ℤ) : ℤ) : ℚ)) =
        (((if T = ∅ ∨ 2 ∈ T then 1 else 2 : ℤ) * (T.card.factorial : ℤ) : ℤ) : ℚ) *
          ((n + 2 - T.card).factorial : ℚ) * ((∏ t ∈ T, (t : ℤ) : ℤ) : ℚ) *
          ((2 * (((n / 2 : ℕ) : ℚ) + 1 + ((n / 2 % 2 : ℕ) : ℚ))) *
            int01 ((1 - Polynomial.X : Polynomial ℚ) * (1 - 2 * Polynomial.X : Polynomial ℚ) ^ (n / 2))) := by ring
    rw [hcalc, hD, mul_one]
    push_cast; ring
  refine Eq.trans ?_ (hmain.trans ?_)
  · congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hp : pathOk a b ∧ (pathW a b = 1 ∨ (Even (pathW a b) ∧ IsPrimePow (pathW a b)))
    · rw [if_pos hp]; dsimp only [pathOk, pathW, pathH] at hp; rw [if_pos hp]; rfl
    · rw [if_neg hp]; dsimp only [pathOk, pathW, pathH] at hp; rw [if_neg hp]
  · refine Finset.sum_congr (congrArg Finset.powerset (by ext t; simp only [dyadicL, mem_filter, mem_range]))
      fun T _ => by split_ifs <;> rfl
