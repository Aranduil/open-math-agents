import OMAStatements.S_oeis_a027088_c2

namespace OMA.P_oeis_a027088_c2

open OMA.S_oeis_a027088_c2 PowerSeries

/-- Elementary formal derivative on `PowerSeries ℚ`. -/
private noncomputable def d (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f

private lemma coeff_d (n : ℕ) (f : PowerSeries ℚ) :
    coeff n (d f) = ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f := by
  simp [d]

private lemma d_add (f g : PowerSeries ℚ) : d (f + g) = d f + d g := by
  ext n; simp [coeff_d, map_add]; ring

private lemma d_sub (f g : PowerSeries ℚ) : d (f - g) = d f - d g := by
  ext n; simp [coeff_d, map_sub]; ring

private lemma d_C (c : ℚ) : d (C c) = 0 := by
  ext n; simp [coeff_d]

private lemma d_one : d 1 = 0 := by
  simpa using d_C 1

private lemma d_X : d (X : PowerSeries ℚ) = 1 := by
  ext n
  cases n with
  | zero => simp [coeff_d, coeff_X]
  | succ n => simp [coeff_d, coeff_X, coeff_one]

private lemma d_mul (f g : PowerSeries ℚ) : d (f * g) = d f * g + f * d g := by
  ext n
  rw [coeff_d, map_add, coeff_mul, coeff_mul, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (d f) * coeff j g),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j (d g))]
  have hL :
      ((n + 1 : ℕ) : ℚ) * ∑ i ∈ Finset.range (n + 2), coeff i f * coeff (n + 1 - i) g =
      (∑ i ∈ Finset.range (n + 2), (i : ℚ) * (coeff i f * coeff (n + 1 - i) g)) +
      (∑ i ∈ Finset.range (n + 2), ((n + 1 - i : ℕ) : ℚ) * (coeff i f * coeff (n + 1 - i) g)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n + 1 := by have := Finset.mem_range.mp hi; omega
    have hsum : (i : ℚ) + ((n + 1 - i : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_sub_cancel' hle
    linear_combination -hsum * (coeff i f * coeff (n + 1 - i) g)
  rw [hL]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_d, show n + 1 - (k + 1) = n - k by omega]; ring
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < n + 1 := Finset.mem_range.mp hk
    rw [coeff_d, show n + 1 - k = (n - k) + 1 by omega]; ring

private lemma d_pow (f : PowerSeries ℚ) (k : ℕ) : d (f ^ k) = (k : PowerSeries ℚ) * f ^ (k - 1) * d f := by
  induction k with
  | zero => simp [d_one]
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ, d_mul, ih]
      push_cast
      ring

private lemma d_X_pow (k : ℕ) : d ((X : PowerSeries ℚ) ^ k) = (k : PowerSeries ℚ) * X ^ (k - 1) := by
  rw [d_pow, d_X, mul_one]

private lemma d_numeral (c : ℚ) (f : PowerSeries ℚ) : d (C c * f) = C c * d f := by
  rw [d_mul, d_C, zero_mul, zero_add]

private lemma d_poly_helper (k : ℕ) (c : ℚ) :
    d (C c * (X : PowerSeries ℚ) ^ k) = C (c * k) * X ^ (k - 1) := by
  rw [d_numeral, d_X_pow, map_mul]
  have : ((k : ℕ) : PowerSeries ℚ) = C (k : ℚ) := by simp
  rw [this]; ring

private lemma coeff_X_mul_d (m : ℕ) (f : PowerSeries ℚ) :
    coeff m (X * d f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_d]

private lemma coeff_X_sq_mul_d_d (m : ℕ) (f : PowerSeries ℚ) :
    coeff m (X ^ 2 * d (d f)) = (m : ℚ) * ((m : ℚ) - 1) * coeff m f := by
  cases m with
  | zero =>
    rw [pow_two, mul_assoc, coeff_zero_X_mul]; ring
  | succ m =>
    cases m with
    | zero =>
      rw [pow_two, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul]
      push_cast; ring
    | succ m =>
      rw [pow_two, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_d, coeff_d]
      push_cast; ring

/-- Motzkin generating function coefficients `r(t) = t (1 + r + r^2)`. -/
private def rCoeff : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    (if n = 0 then 1 else 0) + rCoeff n +
      ∑ i : Fin (n + 1), rCoeff i.val * rCoeff (n - i.val)
termination_by n => n
decreasing_by
  · omega
  · omega
  · omega

private noncomputable def r : PowerSeries ℚ := PowerSeries.mk rCoeff

private lemma hr_eq : (X : PowerSeries ℚ) * (1 + r + r ^ 2) = r := by
  ext n
  cases n with
  | zero => simp [r, rCoeff]
  | succ n =>
    rw [coeff_succ_X_mul, map_add, map_add, coeff_one, pow_two, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i r * coeff j r)]
    simp only [r, coeff_mk]
    rw [rCoeff]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => rCoeff i * rCoeff (n - i)) (n + 1)]

private lemma T_low (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 2) : T n k = 1 := by
  cases n with
  | zero => omega
  | succ n => simp [T, hk]

private lemma T_mid (n k : ℕ) (hk3 : 3 ≤ k) (hku : k ≤ 2 * n + 1) :
    T (n + 1) k = T n (k - 3) + T n (k - 2) + T n (k - 1) := by
  have hnot : ¬ k ≤ 2 := by omega
  simp [T, hnot, hku]

private lemma T_top (n : ℕ) (hn : 1 ≤ n) : T (n + 1) (2 * n + 2) = T n (2 * n - 1) + T n (2 * n) := by
  have h1 : ¬ 2 * n + 2 ≤ 2 := by omega
  have h2 : ¬ 2 * n + 2 ≤ 2 * n + 1 := by omega
  simp [T, h1, h2]

/-- Row generating polynomial of row `n` reversed and evaluated at `r`. -/
private noncomputable def Q (n : ℕ) : PowerSeries ℚ :=
  ∑ j ∈ Finset.range (2 * n + 1), C (T n (2 * n - j) : ℚ) * r ^ j

private lemma Q_zero : Q 0 = 1 := by
  simp [Q, T]

private lemma Q_one : Q 1 = 1 + r + r ^ 2 := by
  simp only [Q, Nat.reduceMul, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.sub_zero, pow_zero, mul_one, pow_one, T]
  norm_num

private lemma Q_step (n : ℕ) (hn : 1 ≤ n) :
    r * Q (n + 1) = (1 + r + r ^ 2) * Q n - C (T n (2 * n) : ℚ) + r ^ (2 * n + 3) - r ^ (2 * n + 1) := by
  let lhsC : ℕ → ℚ := fun j =>
    if 1 ≤ j ∧ j ≤ 2 * n + 3 then (T (n + 1) (2 * n + 3 - j) : ℚ) else 0
  let rhsC : ℕ → ℚ := fun j =>
    (if j ≤ 2 * n then (T n (2 * n - j) : ℚ) else 0) +
    (if 1 ≤ j ∧ j ≤ 2 * n + 1 then (T n (2 * n + 1 - j) : ℚ) else 0) +
    (if 2 ≤ j ∧ j ≤ 2 * n + 2 then (T n (2 * n + 2 - j) : ℚ) else 0) -
    (if j = 0 then (T n (2 * n) : ℚ) else 0) +
    (if j = 2 * n + 3 then 1 else 0) -
    (if j = 2 * n + 1 then 1 else 0)
  have hL : r * Q (n + 1) = ∑ j ∈ Finset.range (2 * n + 4), C (lhsC j) * r ^ j := by
    have hm : r * Q (n + 1) =
        ∑ j ∈ Finset.range (2 * n + 3), C (T (n + 1) (2 * n + 2 - j) : ℚ) * r ^ (j + 1) := by
      simp only [Q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hm]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [lhsC, show ¬ (1 ≤ 0 ∧ 0 ≤ 2 * n + 3) by omega, ite_false, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < 2 * n + 3 := Finset.mem_range.mp hj
    rw [if_pos ⟨by omega, by omega⟩, show 2 * n + 3 - (j + 1) = 2 * n + 2 - j by omega]
  have hQ0 : Q n = ∑ j ∈ Finset.range (2 * n + 4),
      C (if j ≤ 2 * n then (T n (2 * n - j) : ℚ) else 0) * r ^ j := by
    rw [show 2 * n + 4 = (2 * n + 1) + 3 by omega, Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range 3,
        C (if 2 * n + 1 + x ≤ 2 * n then (T n (2 * n - (2 * n + 1 + x)) : ℚ) else 0) *
          r ^ (2 * n + 1 + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega), map_zero, zero_mul]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun j hj => by
      rw [if_pos (by have := Finset.mem_range.mp hj; omega)]
  have hQ1 : r * Q n = ∑ j ∈ Finset.range (2 * n + 4),
      C (if 1 ≤ j ∧ j ≤ 2 * n + 1 then (T n (2 * n + 1 - j) : ℚ) else 0) * r ^ j := by
    have hm : r * Q n = ∑ j ∈ Finset.range (2 * n + 1), C (T n (2 * n - j) : ℚ) * r ^ (j + 1) := by
      simp only [Q, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hm]
    conv_rhs => rw [show 2 * n + 4 = 1 + (2 * n + 1) + 2 by omega,
        Finset.sum_range_add, Finset.sum_range_add]
    have hz1 : ∑ x ∈ Finset.range 1,
        C (if 1 ≤ x ∧ x ≤ 2 * n + 1 then (T n (2 * n + 1 - x) : ℚ) else 0) * r ^ x = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [if_neg (by have := Finset.mem_range.mp hx; omega), map_zero, zero_mul]
    have hz2 : ∑ x ∈ Finset.range 2,
        C (if 1 ≤ 1 + (2 * n + 1) + x ∧ 1 + (2 * n + 1) + x ≤ 2 * n + 1
          then (T n (2 * n + 1 - (1 + (2 * n + 1) + x)) : ℚ) else 0) *
          r ^ (1 + (2 * n + 1) + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega), map_zero, zero_mul]
    rw [hz1, hz2, zero_add, add_zero]
    refine Finset.sum_congr rfl fun j hj => by
      have hjlt : j < 2 * n + 1 := Finset.mem_range.mp hj
      rw [if_pos ⟨by omega, by omega⟩,
          show 2 * n + 1 - (1 + j) = 2 * n - j by omega,
          show 1 + j = j + 1 by omega]
  have hQ2 : r ^ 2 * Q n = ∑ j ∈ Finset.range (2 * n + 4),
      C (if 2 ≤ j ∧ j ≤ 2 * n + 2 then (T n (2 * n + 2 - j) : ℚ) else 0) * r ^ j := by
    have hm : r ^ 2 * Q n = ∑ j ∈ Finset.range (2 * n + 1), C (T n (2 * n - j) : ℚ) * r ^ (j + 2) := by
      simp only [Q, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hm]
    conv_rhs => rw [show 2 * n + 4 = 2 + (2 * n + 1) + 1 by omega,
        Finset.sum_range_add, Finset.sum_range_add]
    have hz1 : ∑ x ∈ Finset.range 2,
        C (if 2 ≤ x ∧ x ≤ 2 * n + 2 then (T n (2 * n + 2 - x) : ℚ) else 0) * r ^ x = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [if_neg (by have := Finset.mem_range.mp hx; omega), map_zero, zero_mul]
    have hz2 : ∑ x ∈ Finset.range 1,
        C (if 2 ≤ 2 + (2 * n + 1) + x ∧ 2 + (2 * n + 1) + x ≤ 2 * n + 2
          then (T n (2 * n + 2 - (2 + (2 * n + 1) + x)) : ℚ) else 0) *
          r ^ (2 + (2 * n + 1) + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega), map_zero, zero_mul]
    rw [hz1, hz2, zero_add, add_zero]
    refine Finset.sum_congr rfl fun j hj => by
      have hjlt : j < 2 * n + 1 := Finset.mem_range.mp hj
      rw [if_pos ⟨by omega, by omega⟩,
          show 2 * n + 2 - (2 + j) = 2 * n - j by omega,
          show 2 + j = j + 2 by omega]
  have hB0 : C (T n (2 * n) : ℚ) = ∑ j ∈ Finset.range (2 * n + 4),
      C (if j = 0 then (T n (2 * n) : ℚ) else 0) * r ^ j := by
    rw [Finset.sum_eq_single 0] <;> simp +contextual
  have hP1 : r ^ (2 * n + 3) = ∑ j ∈ Finset.range (2 * n + 4),
      C (if j = 2 * n + 3 then (1 : ℚ) else 0) * r ^ j := by
    rw [Finset.sum_eq_single (2 * n + 3)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hP2 : r ^ (2 * n + 1) = ∑ j ∈ Finset.range (2 * n + 4),
      C (if j = 2 * n + 1 then (1 : ℚ) else 0) * r ^ j := by
    rw [Finset.sum_eq_single (2 * n + 1)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hR : (1 + r + r ^ 2) * Q n - C (T n (2 * n) : ℚ) + r ^ (2 * n + 3) - r ^ (2 * n + 1) =
      ∑ j ∈ Finset.range (2 * n + 4), C (rhsC j) * r ^ j := by
    calc (1 + r + r ^ 2) * Q n - C (T n (2 * n) : ℚ) + r ^ (2 * n + 3) - r ^ (2 * n + 1)
        = Q n + r * Q n + r ^ 2 * Q n - C (T n (2 * n) : ℚ) + r ^ (2 * n + 3) - r ^ (2 * n + 1) := by ring
      _ = ∑ j ∈ Finset.range (2 * n + 4), C (rhsC j) * r ^ j := by
          rw [hQ2, hQ1, hQ0, hB0, hP1, hP2]
          simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, rhsC]
          refine Finset.sum_congr rfl fun j _ => by simp only [map_add, map_sub]; ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j < 2 * n + 4 := Finset.mem_range.mp hj
  congr 2
  by_cases hj0 : j = 0
  · subst hj0; simp [lhsC, rhsC]
  · by_cases hj1 : j = 1
    · subst hj1
      have hm := T_top n hn
      simp only [lhsC, rhsC, show 1 ≤ 1 ∧ 1 ≤ 2 * n + 3 by omega,
        show 1 ≤ 2 * n by omega, show 1 ≤ 1 ∧ 1 ≤ 2 * n + 1 by omega,
        show ¬ (2 ≤ 1 ∧ 1 ≤ 2 * n + 2) by omega, show ¬ (1 : ℕ) = 0 by omega,
        show ¬ (1 : ℕ) = 2 * n + 3 by omega, show ¬ (1 : ℕ) = 2 * n + 1 by omega,
        and_self, ite_true, ite_false, add_zero, sub_zero]
      rw [show 2 * n + 3 - 1 = 2 * n + 2 by omega, show 2 * n + 1 - 1 = 2 * n by omega, hm]
      push_cast; ring
    · by_cases hjm : j ≤ 2 * n
      · have hm := T_mid n (2 * n + 3 - j) (by omega) (by omega)
        simp only [lhsC, rhsC, show 1 ≤ j ∧ j ≤ 2 * n + 3 by omega,
          hjm, show 1 ≤ j ∧ j ≤ 2 * n + 1 by omega,
          show 2 ≤ j ∧ j ≤ 2 * n + 2 by omega, show j ≠ 0 by omega,
          show j ≠ 2 * n + 3 by omega, show j ≠ 2 * n + 1 by omega,
          and_self, ite_true, ite_false, add_zero, sub_zero]
        rw [hm, show 2 * n + 3 - j - 3 = 2 * n - j by omega,
            show 2 * n + 3 - j - 2 = 2 * n + 1 - j by omega,
            show 2 * n + 3 - j - 1 = 2 * n + 2 - j by omega]
        push_cast; ring
      · by_cases hj21 : j = 2 * n + 1
        · subst hj21
          simp only [lhsC, rhsC, show 1 ≤ 2 * n + 1 ∧ 2 * n + 1 ≤ 2 * n + 3 by omega,
            show ¬ 2 * n + 1 ≤ 2 * n by omega,
            show 1 ≤ 2 * n + 1 ∧ 2 * n + 1 ≤ 2 * n + 1 by omega,
            show 2 ≤ 2 * n + 1 ∧ 2 * n + 1 ≤ 2 * n + 2 by omega,
            show 2 * n + 1 ≠ 0 by omega, show 2 * n + 1 ≠ 2 * n + 3 by omega,
            ite_true, ite_false, zero_add, sub_zero]
          rw [show 2 * n + 3 - (2 * n + 1) = 2 by omega,
              show 2 * n + 1 - (2 * n + 1) = 0 by omega,
              show 2 * n + 2 - (2 * n + 1) = 1 by omega,
              T_low (n + 1) 2 (by omega) (by omega),
              T_low n 0 hn (by omega), T_low n 1 hn (by omega)]
          norm_num
        · by_cases hj22 : j = 2 * n + 2
          · subst hj22
            simp only [lhsC, rhsC, show 1 ≤ 2 * n + 2 ∧ 2 * n + 2 ≤ 2 * n + 3 by omega,
              show ¬ 2 * n + 2 ≤ 2 * n by omega,
              show ¬ (2 * n + 2 ≤ 2 * n + 1) by omega, and_false,
              show 2 ≤ 2 * n + 2 ∧ 2 * n + 2 ≤ 2 * n + 2 by omega,
              show 2 * n + 2 ≠ 0 by omega, show 2 * n + 2 ≠ 2 * n + 3 by omega,
              show 2 * n + 2 ≠ 2 * n + 1 by omega,
              and_self, ite_false, zero_add, add_zero, sub_zero]
            rw [show 2 * n + 3 - (2 * n + 2) = 1 by omega,
                show 2 * n + 2 - (2 * n + 2) = 0 by omega,
                T_low (n + 1) 1 (by omega) (by omega), T_low n 0 hn (by omega)]
          · have hj23 : j = 2 * n + 3 := by omega
            subst hj23
            simp only [lhsC, rhsC, show 1 ≤ 2 * n + 3 ∧ 2 * n + 3 ≤ 2 * n + 3 by omega,
              show ¬ 2 * n + 3 ≤ 2 * n by omega,
              show ¬ (2 * n + 3 ≤ 2 * n + 1) by omega,
              show ¬ (2 * n + 3 ≤ 2 * n + 2) by omega, and_false, and_self,
              show 2 * n + 3 ≠ 0 by omega, show 2 * n + 3 ≠ 2 * n + 1 by omega,
              ite_true, ite_false, zero_add, add_zero, sub_zero]
            rw [show 2 * n + 3 - (2 * n + 3) = 0 by omega,
                T_low (n + 1) 0 (by omega) (by omega)]
            simp

private noncomputable def B : PowerSeries ℚ :=
  PowerSeries.mk fun n => (T n (2 * n) : ℚ)

private noncomputable def A : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ)

private lemma hAB_rel : (1 - X) * B = 1 + X * A := by
  ext n
  cases n with
  | zero => simp [B, A, T]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, map_add, coeff_one, coeff_succ_X_mul]
    cases n with
    | zero => simp [B, A, T]
    | succ n =>
      simp only [B, A, coeff_mk, show n + 1 + 1 ≠ 0 by omega, show n + 1 ≠ 0 by omega,
        ite_false, zero_add, a]
      rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 2 by omega, T_top (n + 1) (by omega)]
      push_cast; ring

private lemma hB_rel : X * (1 - X * r ^ 2) * B = r * (1 - X ^ 2 * r ^ 2) := by
  ext m
  let g : ℕ → PowerSeries ℚ := fun n => X ^ n * Q n
  have hg_zero : r * g 1 - r * g 0 = -X * C (T 0 0 : ℚ) + X * r ^ 3 := by
    simp only [g, pow_zero, pow_one, Q_zero, Q_one, mul_one]
    have hT0 : (T 0 0 : ℚ) = 1 := by simp [T]
    rw [hT0, map_one]
    linear_combination hr_eq
  have hg_step : ∀ n : ℕ, 1 ≤ n →
      r * g (n + 1) - r * g n =
        -X ^ (n + 1) * C (T n (2 * n) : ℚ) + X ^ (n + 1) * (r ^ (2 * n + 3) - r ^ (2 * n + 1)) := by
    intro n hn
    have hq := Q_step n hn
    calc r * g (n + 1) - r * g n
        = X ^ (n + 1) * (r * Q (n + 1)) - X ^ n * (r * Q n) := by simp only [g]; ring
      _ = X ^ (n + 1) * ((1 + r + r ^ 2) * Q n - C (T n (2 * n) : ℚ) +
            r ^ (2 * n + 3) - r ^ (2 * n + 1)) - X ^ n * (r * Q n) := by rw [hq]
      _ = X ^ n * (X * (1 + r + r ^ 2) - r) * Q n - X ^ (n + 1) * C (T n (2 * n) : ℚ) +
            X ^ (n + 1) * (r ^ (2 * n + 3) - r ^ (2 * n + 1)) := by ring
      _ = -X ^ (n + 1) * C (T n (2 * n) : ℚ) +
            X ^ (n + 1) * (r ^ (2 * n + 3) - r ^ (2 * n + 1)) := by
            rw [hr_eq, sub_self, mul_zero, zero_mul, zero_sub]; ring
  have htel :
      r * g (m + 1) - r * g 0 =
        -(X * ∑ n ∈ Finset.range (m + 1), C (T n (2 * n) : ℚ) * X ^ n) +
        X * r ^ 3 +
        ∑ n ∈ Finset.range m,
          X ^ (n + 2) * (r ^ (2 * (n + 1) + 3) - r ^ (2 * (n + 1) + 1)) := by
    have hsum : ∑ n ∈ Finset.range (m + 1), (r * g (n + 1) - r * g n) = r * g (m + 1) - r * g 0 :=
      Finset.sum_range_sub (fun n => r * g n) (m + 1)
    rw [← hsum, Finset.sum_range_succ', hg_zero]
    have hrest :
        ∑ k ∈ Finset.range m, (r * g (k + 1 + 1) - r * g (k + 1)) =
        -(∑ k ∈ Finset.range m, X ^ (k + 2) * C (T (k + 1) (2 * (k + 1)) : ℚ)) +
        ∑ k ∈ Finset.range m, X ^ (k + 2) * (r ^ (2 * (k + 1) + 3) - r ^ (2 * (k + 1) + 1)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [hg_step (k + 1) (by omega)]; ring
    rw [hrest]
    have hBm :
        X * ∑ n ∈ Finset.range (m + 1), C (T n (2 * n) : ℚ) * X ^ n =
        X * C (T 0 0 : ℚ) +
        ∑ k ∈ Finset.range m, X ^ (k + 2) * C (T (k + 1) (2 * (k + 1)) : ℚ) := by
      rw [Finset.sum_range_succ', mul_add]
      simp only [Nat.mul_zero, pow_zero, mul_one]
      rw [add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hBm]; ring
  have hgeom :
      (1 - X * r ^ 2) *
        ∑ n ∈ Finset.range m,
          X ^ (n + 2) * (r ^ (2 * (n + 1) + 3) - r ^ (2 * (n + 1) + 1)) =
      (r ^ 2 - 1) * X ^ 2 * r ^ 3 * (1 - (X * r ^ 2) ^ m) := by
    have hfac :
        ∑ n ∈ Finset.range m,
          X ^ (n + 2) * (r ^ (2 * (n + 1) + 3) - r ^ (2 * (n + 1) + 1)) =
        (r ^ 2 - 1) * X ^ 2 * r ^ 3 * ∑ n ∈ Finset.range m, (X * r ^ 2) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_pow, ← pow_mul, show 2 * (n + 1) + 3 = 2 * n + 5 by omega,
          show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
      ring
    rw [hfac]
    have hsg := mul_geom_sum (X * r ^ 2) m
    linear_combination -(r ^ 2 - 1) * X ^ 2 * r ^ 3 * hsg
  let Bm : PowerSeries ℚ := ∑ n ∈ Finset.range (m + 1), C (T n (2 * n) : ℚ) * X ^ n
  have hmain_m :
      X * (1 - X * r ^ 2) * Bm - r * (1 - X ^ 2 * r ^ 2) =
      -(1 - X * r ^ 2) * (r * g (m + 1)) -
        (r ^ 2 - 1) * X ^ 2 * r ^ 3 * (X * r ^ 2) ^ m := by
    have hmul : (1 - X * r ^ 2) * (r * g (m + 1) - r * g 0) =
        -(X * (1 - X * r ^ 2) * Bm) + (1 - X * r ^ 2) * (X * r ^ 3) +
        (r ^ 2 - 1) * X ^ 2 * r ^ 3 * (1 - (X * r ^ 2) ^ m) := by
      rw [htel, ← hgeom]; ring
    have hg0 : g 0 = 1 := by simp [g, Q_zero]
    rw [hg0, mul_one] at hmul
    linear_combination hmul
  have hBm_eq : ∀ k : ℕ, k ≤ m → coeff k Bm = coeff k B := by
    intro k hk
    simp only [Bm, B, map_sum, coeff_C_mul, coeff_X_pow, coeff_mk]
    rw [Finset.sum_eq_single k]
    · simp
    · intro n _ hn; simp [Ne.symm hn]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hcoeff_eq : coeff m (X * (1 - X * r ^ 2) * Bm) = coeff m (X * (1 - X * r ^ 2) * B) := by
    rw [coeff_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (X * (1 - X * r ^ 2)) * coeff j Bm),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (X * (1 - X * r ^ 2)) * coeff j B)]
    refine Finset.sum_congr rfl fun k _ => by rw [hBm_eq (m - k) (by omega)]
  have hrhs0 : coeff m (-(1 - X * r ^ 2) * (r * g (m + 1)) -
      (r ^ 2 - 1) * X ^ 2 * r ^ 3 * (X * r ^ 2) ^ m) = 0 := by
    rw [map_sub]
    have h1 : coeff m (-(1 - X * r ^ 2) * (r * g (m + 1))) = 0 := by
      have : -(1 - X * r ^ 2) * (r * g (m + 1)) = X ^ (m + 1) * (-(1 - X * r ^ 2) * r * Q (m + 1)) := by
        simp only [g]; ring
      rw [this, coeff_X_pow_mul']
      simp [show ¬ m + 1 ≤ m by omega]
    have h2 : coeff m ((r ^ 2 - 1) * X ^ 2 * r ^ 3 * (X * r ^ 2) ^ m) = 0 := by
      have : (r ^ 2 - 1) * X ^ 2 * r ^ 3 * (X * r ^ 2) ^ m =
          X ^ (m + 2) * ((r ^ 2 - 1) * r ^ 3 * (r ^ 2) ^ m) := by
        rw [mul_pow]; ring
      rw [this, coeff_X_pow_mul']
      simp [show ¬ m + 2 ≤ m by omega]
    rw [h1, h2, sub_self]
  have hdiff0 : coeff m (X * (1 - X * r ^ 2) * B - r * (1 - X ^ 2 * r ^ 2)) = 0 := by
    rw [map_sub, ← hcoeff_eq, ← map_sub, hmain_m, hrhs0]
  exact sub_eq_zero.mp (by simpa [map_sub] using hdiff0)

private noncomputable def s : PowerSeries ℚ := 1 - X - 2 * X * r
private noncomputable def W : PowerSeries ℚ := 1 - 2 * X - 3 * X ^ 2
private noncomputable def D : PowerSeries ℚ := 1 - 3 * X - X ^ 2 - X ^ 3
private noncomputable def M : PowerSeries ℚ := 2 * X * D

private lemma hs_sq : s ^ 2 = W := by
  simp only [s, W]
  linear_combination 4 * X * hr_eq

private lemma d_W : d W = -2 - 6 * X := by
  have : W = C 1 + C (-2) * X ^ 1 + C (-3) * X ^ 2 := by
    simp only [W, map_one, map_neg, map_ofNat]; ring
  rw [this, d_add, d_add, d_C, d_poly_helper, d_poly_helper]
  norm_num; simp only [map_ofNat]; ring

private lemma hds : W * d s = (-1 - 3 * X) * s := by
  have h1 : d (s ^ 2) = d W := congrArg d hs_sq
  rw [d_pow, show (2 - 1 : ℕ) = 1 by rfl, pow_one, d_W] at h1
  have h2 : 2 * s * (W * d s - (-1 - 3 * X) * s) = 0 := by
    linear_combination W * h1 + 2 * (1 + 3 * X) * hs_sq
  have h2_ne : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have : coeff 0 (2 : PowerSeries ℚ) = 0 := by simp [h0]
    rw [show (2 : PowerSeries ℚ) = C 2 by simp [map_ofNat], coeff_zero_C] at this
    norm_num at this
  have hs_ne : s ≠ 0 := by
    intro hs0; have : coeff 0 s = 0 := by simp [hs0]
    simp [s] at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero h2_ne hs_ne))

private lemma hDB : 2 * D * B = (-1 - X + X ^ 2 + X ^ 3) + (3 + X ^ 2) * s := by
  have h1 : 2 * D * r * (1 - X ^ 2 * r ^ 2) =
      X * (1 - X * r ^ 2) * ((-1 - X + X ^ 2 + X ^ 3) + (3 + X ^ 2) * s) := by
    simp only [D, s]
    linear_combination ((-2) + (4) * X + (-2) * X * r + (-2) * X ^ 2 + (2) * X ^ 3 * r) * hr_eq
  have h2 : X * (1 - X * r ^ 2) * (2 * D * B - ((-1 - X + X ^ 2 + X ^ 3) + (3 + X ^ 2) * s)) = 0 := by
    linear_combination 2 * D * hB_rel + h1
  have h1_ne : (1 - X * r ^ 2 : PowerSeries ℚ) ≠ 0 := by
    intro h0; have : coeff 0 (1 - X * r ^ 2 : PowerSeries ℚ) = 0 := by simp [h0]
    simp at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero X_ne_zero h1_ne))

private noncomputable def Ppoly : PowerSeries ℚ := -3 + 6 * X + 4 * X ^ 2 + 2 * X ^ 3 - X ^ 4
private noncomputable def Qpoly : PowerSeries ℚ := 3 - 3 * X + X ^ 2 - X ^ 3

private lemma hMA : M * A = Ppoly + Qpoly * s := by
  have h1 : 2 * D * (X * A) = 2 * D * ((1 - X) * B - 1) := by
    rw [hAB_rel]; ring
  calc M * A = 2 * D * (X * A) := by simp only [M]; ring
    _ = (1 - X) * (2 * D * B) - 2 * D := by rw [h1]; ring
    _ = Ppoly + Qpoly * s := by rw [hDB]; simp only [D, Ppoly, Qpoly]; ring

private lemma d_pair (fp fq : PowerSeries ℚ) :
    W * d (fp + fq * s) = W * d fp + (W * d fq + (-1 - 3 * X) * fq) * s := by
  rw [d_add, d_mul]
  linear_combination fq * hds

private noncomputable def A1p : PowerSeries ℚ :=
  6 - 48 * X + 80 * X ^ 2 + 64 * X ^ 3 - 68 * X ^ 4 - 48 * X ^ 5 - 128 * X ^ 6 - 96 * X ^ 7 - 18 * X ^ 8
private noncomputable def A1q : PowerSeries ℚ :=
  -6 + 42 * X - 46 * X ^ 2 - 46 * X ^ 3 - 66 * X ^ 4 + 14 * X ^ 5 - 10 * X ^ 6 - 10 * X ^ 7

private noncomputable def A2p : PowerSeries ℚ :=
  -48 * X + 768 * X ^ 2 - 4608 * X ^ 3 + 11072 * X ^ 4 - 1472 * X ^ 5 - 27264 * X ^ 6 +
  2048 * X ^ 7 + 34240 * X ^ 8 + 42592 * X ^ 9 - 26112 * X ^ 11 - 24896 * X ^ 12 -
  32448 * X ^ 13 - 22656 * X ^ 14 - 12288 * X ^ 15 - 4032 * X ^ 16 - 432 * X ^ 17
private noncomputable def A2q : PowerSeries ℚ :=
  48 * X - 720 * X ^ 2 + 3984 * X ^ 3 - 8336 * X ^ 4 - 1104 * X ^ 5 + 18032 * X ^ 6 +
  4368 * X ^ 7 - 2256 * X ^ 8 - 31984 * X ^ 9 - 39792 * X ^ 10 - 29136 * X ^ 11 -
  7600 * X ^ 12 - 2800 * X ^ 13 - 48 * X ^ 14 - 720 * X ^ 15 - 240 * X ^ 16

private lemma d_M : d M = 2 - 12 * X - 6 * X ^ 2 - 8 * X ^ 3 := by
  have : M = C 2 * X ^ 1 + C (-6) * X ^ 2 + C (-2) * X ^ 3 + C (-2) * X ^ 4 := by
    simp only [M, D, map_neg, map_ofNat]; ring
  rw [this, d_add, d_add, d_add, d_poly_helper, d_poly_helper, d_poly_helper, d_poly_helper]
  norm_num; simp only [map_ofNat]; ring

private lemma d_Ppoly : d Ppoly = 6 + 8 * X + 6 * X ^ 2 - 4 * X ^ 3 := by
  have : Ppoly = C (-3) + C 6 * X ^ 1 + C 4 * X ^ 2 + C 2 * X ^ 3 + C (-1) * X ^ 4 := by
    simp only [Ppoly, map_one, map_neg, map_ofNat]; ring
  rw [this, d_add, d_add, d_add, d_add, d_C, d_poly_helper, d_poly_helper, d_poly_helper, d_poly_helper]
  norm_num; simp only [map_ofNat]; ring

private lemma d_Qpoly : d Qpoly = -3 + 2 * X - 3 * X ^ 2 := by
  have : Qpoly = C 3 + C (-3) * X ^ 1 + C 1 * X ^ 2 + C (-1) * X ^ 3 := by
    simp only [Qpoly, map_one, map_neg, map_ofNat]; ring
  rw [this, d_add, d_add, d_add, d_C, d_poly_helper, d_poly_helper, d_poly_helper]
  norm_num; simp only [map_ofNat]; ring

private lemma hA1 : W * M ^ 2 * d A = A1p + A1q * s := by
  have hd : W * d (M * A) = W * d (Ppoly + Qpoly * s) := by rw [hMA]
  rw [d_mul, d_pair, d_M, d_Ppoly, d_Qpoly] at hd
  have h1 : W * M ^ 2 * d A =
      M * (W * (6 + 8 * X + 6 * X ^ 2 - 4 * X ^ 3) +
        (W * (-3 + 2 * X - 3 * X ^ 2) + (-1 - 3 * X) * Qpoly) * s) -
      W * (2 - 12 * X - 6 * X ^ 2 - 8 * X ^ 3) * (M * A) := by
    linear_combination M * hd
  rw [h1, hMA]
  simp only [M, D, W, Ppoly, Qpoly, A1p, A1q]
  ring

private lemma d_A1p : d A1p =
    -48 + 160 * X + 192 * X ^ 2 - 272 * X ^ 3 - 240 * X ^ 4 - 768 * X ^ 5 - 672 * X ^ 6 - 144 * X ^ 7 := by
  have : A1p = C 6 + C (-48) * X ^ 1 + C 80 * X ^ 2 + C 64 * X ^ 3 + C (-68) * X ^ 4 +
      C (-48) * X ^ 5 + C (-128) * X ^ 6 + C (-96) * X ^ 7 + C (-18) * X ^ 8 := by
    simp only [A1p, map_neg, map_ofNat]; ring
  rw [this]
  simp only [d_add, d_C, d_poly_helper]
  norm_num; simp only [map_ofNat]; ring

private lemma d_A1q : d A1q =
    42 - 92 * X - 138 * X ^ 2 - 264 * X ^ 3 + 70 * X ^ 4 - 60 * X ^ 5 - 70 * X ^ 6 := by
  have : A1q = C (-6) + C 42 * X ^ 1 + C (-46) * X ^ 2 + C (-46) * X ^ 3 + C (-66) * X ^ 4 +
      C 14 * X ^ 5 + C (-10) * X ^ 6 + C (-10) * X ^ 7 := by
    simp only [A1q, map_neg, map_ofNat]; ring
  rw [this]
  simp only [d_add, d_C, d_poly_helper]
  norm_num; simp only [map_ofNat]; ring

private lemma hA2 : W ^ 2 * M ^ 4 * d (d A) = A2p + A2q * s := by
  have hd : W * d (W * M ^ 2 * d A) = W * d (A1p + A1q * s) := by rw [hA1]
  rw [d_mul, d_mul, d_pow, show (2 - 1 : ℕ) = 1 by rfl, pow_one,
      d_pair, d_W, d_M, d_A1p, d_A1q] at hd
  have h1 : W ^ 2 * M ^ 4 * d (d A) =
      M ^ 2 * (W * (-48 + 160 * X + 192 * X ^ 2 - 272 * X ^ 3 - 240 * X ^ 4 - 768 * X ^ 5 - 672 * X ^ 6 - 144 * X ^ 7) +
        (W * (42 - 92 * X - 138 * X ^ 2 - 264 * X ^ 3 + 70 * X ^ 4 - 60 * X ^ 5 - 70 * X ^ 6) +
          (-1 - 3 * X) * A1q) * s) -
      ((-2 - 6 * X) * M ^ 2 + W * (2 * M * (2 - 12 * X - 6 * X ^ 2 - 8 * X ^ 3))) * (W * M ^ 2 * d A) := by
    linear_combination M ^ 2 * hd
  rw [h1, hA1]
  simp only [M, D, W, A1p, A1q, A2p, A2q]
  ring

private noncomputable def p0 : PowerSeries ℚ :=
  255 - 1279 * X + 498 * X ^ 2 + 1086 * X ^ 3 + 455 * X ^ 4 - 135 * X ^ 5
private noncomputable def p1 : PowerSeries ℚ :=
  147 - 440 * X + 123 * X ^ 2 - 140 * X ^ 3 - 947 * X ^ 4 - 492 * X ^ 5 + 213 * X ^ 6
private noncomputable def p2 : PowerSeries ℚ :=
  -54 + 292 * X - 218 * X ^ 2 - 496 * X ^ 3 - 50 * X ^ 4 - 52 * X ^ 5 + 66 * X ^ 6
private noncomputable def Epoly : PowerSeries ℚ :=
  402 * X - 396 * X ^ 2 - 1872 * X ^ 3 - 92 * X ^ 4 + 54 * X ^ 5

private lemma hODE : p2 * (X ^ 2 * d (d A)) + p1 * (X * d A) + p0 * A = Epoly := by
  have hmul : W ^ 2 * M ^ 4 * (p2 * (X ^ 2 * d (d A)) + p1 * (X * d A) + p0 * A - Epoly) = 0 := by
    calc W ^ 2 * M ^ 4 * (p2 * (X ^ 2 * d (d A)) + p1 * (X * d A) + p0 * A - Epoly)
        = p2 * X ^ 2 * (W ^ 2 * M ^ 4 * d (d A)) +
          p1 * X * W * M ^ 2 * (W * M ^ 2 * d A) +
          p0 * W ^ 2 * M ^ 3 * (M * A) - W ^ 2 * M ^ 4 * Epoly := by ring
      _ = p2 * X ^ 2 * (A2p + A2q * s) +
          p1 * X * W * M ^ 2 * (A1p + A1q * s) +
          p0 * W ^ 2 * M ^ 3 * (Ppoly + Qpoly * s) - W ^ 2 * M ^ 4 * Epoly := by
            rw [hA2, hA1, hMA]
      _ = 0 := by
            simp only [p0, p1, p2, Epoly, W, M, D, Ppoly, Qpoly, A1p, A1q, A2p, A2q]
            ring
  have hW_ne : W ≠ 0 := by
    intro h0; have : coeff 0 W = 0 := by simp [h0]
    simp [W] at this
  have hM_ne : M ≠ 0 := by
    intro h0
    have : coeff 1 M = 0 := by simp [h0]
    have hM1 : coeff 1 M = 2 := by
      have : M = X * (2 * D) := by simp only [M]; ring
      rw [this, coeff_succ_X_mul]
      simp [D, map_ofNat]
    rw [hM1] at this
    norm_num at this
  have hne : W ^ 2 * M ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hW_ne) (pow_ne_zero 4 hM_ne)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)

end OMA.P_oeis_a027088_c2

open OMA.S_oeis_a027088_c2 OMA.P_oeis_a027088_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a027088_c2.main := by
  intro n hn
  have hc := congrArg (coeff n) hODE
  have hE : coeff n Epoly = 0 := by
    simp only [Epoly, map_sub, map_add]
    have c1 : coeff n (402 * (X : PowerSeries ℚ)) = 0 := by
      rw [show (402 : PowerSeries ℚ) = C 402 by simp [map_ofNat], coeff_C_mul, coeff_X]
      simp [show n ≠ 1 by omega]
    have c2 : coeff n (396 * (X : PowerSeries ℚ) ^ 2) = 0 := by
      rw [show (396 : PowerSeries ℚ) = C 396 by simp [map_ofNat], coeff_C_mul, coeff_X_pow]
      simp [show n ≠ 2 by omega]
    have c3 : coeff n (1872 * (X : PowerSeries ℚ) ^ 3) = 0 := by
      rw [show (1872 : PowerSeries ℚ) = C 1872 by simp [map_ofNat], coeff_C_mul, coeff_X_pow]
      simp [show n ≠ 3 by omega]
    have c4 : coeff n (92 * (X : PowerSeries ℚ) ^ 4) = 0 := by
      rw [show (92 : PowerSeries ℚ) = C 92 by simp [map_ofNat], coeff_C_mul, coeff_X_pow]
      simp [show n ≠ 4 by omega]
    have c5 : coeff n (54 * (X : PowerSeries ℚ) ^ 5) = 0 := by
      rw [show (54 : PowerSeries ℚ) = C 54 by simp [map_ofNat], coeff_C_mul, coeff_X_pow]
      simp [show n ≠ 5 by omega]
    rw [c1, c2, c3, c4, c5]; ring
  rw [hE] at hc
  have hterm : ∀ (c : ℚ) (k : ℕ) (f : PowerSeries ℚ), k ≤ n →
      coeff n (C c * X ^ k * f) = c * coeff (n - k) f := by
    intro c k f hk
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos hk]
  have hp2 : p2 * (X ^ 2 * d (d A)) =
      C (-54) * X ^ 0 * (X ^ 2 * d (d A)) +
      C 292 * X ^ 1 * (X ^ 2 * d (d A)) +
      C (-218) * X ^ 2 * (X ^ 2 * d (d A)) +
      C (-496) * X ^ 3 * (X ^ 2 * d (d A)) +
      C (-50) * X ^ 4 * (X ^ 2 * d (d A)) +
      C (-52) * X ^ 5 * (X ^ 2 * d (d A)) +
      C 66 * X ^ 6 * (X ^ 2 * d (d A)) := by
    simp only [p2, map_neg, map_ofNat]; ring
  have hp1 : p1 * (X * d A) =
      C 147 * X ^ 0 * (X * d A) +
      C (-440) * X ^ 1 * (X * d A) +
      C 123 * X ^ 2 * (X * d A) +
      C (-140) * X ^ 3 * (X * d A) +
      C (-947) * X ^ 4 * (X * d A) +
      C (-492) * X ^ 5 * (X * d A) +
      C 213 * X ^ 6 * (X * d A) := by
    simp only [p1, map_neg, map_ofNat]; ring
  have hp0 : p0 * A =
      C 255 * X ^ 0 * A +
      C (-1279) * X ^ 1 * A +
      C 498 * X ^ 2 * A +
      C 1086 * X ^ 3 * A +
      C 455 * X ^ 4 * A +
      C (-135) * X ^ 5 * A := by
    simp only [p0, map_neg, map_ofNat]; ring
  rw [hp2, hp1, hp0] at hc
  simp only [map_add] at hc
  rw [hterm (-54) 0 _ (by omega), hterm 292 1 _ (by omega), hterm (-218) 2 _ (by omega),
      hterm (-496) 3 _ (by omega), hterm (-50) 4 _ (by omega), hterm (-52) 5 _ (by omega),
      hterm 66 6 _ (by omega),
      hterm 147 0 _ (by omega), hterm (-440) 1 _ (by omega), hterm 123 2 _ (by omega),
      hterm (-140) 3 _ (by omega), hterm (-947) 4 _ (by omega), hterm (-492) 5 _ (by omega),
      hterm 213 6 _ (by omega),
      hterm 255 0 _ (by omega), hterm (-1279) 1 _ (by omega), hterm 498 2 _ (by omega),
      hterm 1086 3 _ (by omega), hterm 455 4 _ (by omega), hterm (-135) 5 _ (by omega)] at hc
  simp only [coeff_X_sq_mul_d_d, coeff_X_mul_d, Nat.sub_zero, A, coeff_mk,
    show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega,
    show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 5 ≠ 0 by omega,
    show n - 6 ≠ 0 by omega, ite_false] at hc
  have hq :
      -3 * ((n : ℚ) + 1) * (18 * n - 85) * (a n : ℚ) +
      (292 * (n : ℚ) ^ 2 - 1316 * n - 255) * (a (n - 1) : ℚ) +
      (-218 * (n : ℚ) ^ 2 + 1213 * n - 1056) * (a (n - 2) : ℚ) +
      2 * (-248 * (n : ℚ) ^ 2 + 1666 * n - 2223) * (a (n - 3) : ℚ) +
      (-50 * (n : ℚ) ^ 2 - 497 * n + 3243) * (a (n - 4) : ℚ) +
      (-52 * (n : ℚ) ^ 2 + 80 * n + 765) * (a (n - 5) : ℚ) +
      3 * (22 * (n : ℚ) - 83) * ((n : ℚ) - 6) * (a (n - 6) : ℚ) = 0 := by
    have hn1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by exact Nat.cast_sub (by omega)
    have hn2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by exact Nat.cast_sub (by omega)
    have hn3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by exact Nat.cast_sub (by omega)
    have hn4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by exact Nat.cast_sub (by omega)
    have hn5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by exact Nat.cast_sub (by omega)
    have hn6 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by exact Nat.cast_sub (by omega)
    rw [hn1, hn2, hn3, hn4, hn5, hn6] at hc
    linear_combination hc
  exact_mod_cast hq
