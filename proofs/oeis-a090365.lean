import OMAStatements.S_oeis_a090365
import Mathlib
open Function (onFun)
open Nat (cast_sub choose_eq_zero_of_lt choose_self choose_succ_succ)
open Finset (mem_biUnion mem_product mem_range mul_sum prod_range_succ range range_mono sum_add_distrib sum_comm sum_congr sum_mul sum_range_succ' sum_sub_distrib sum_subset)
open PowerSeries

namespace OMA.P_oeis_a090365

open OMA.S_oeis_a090365

/-!
## Part 1: Reduction of Kurkov's recurrence `b` to a tridiagonal table `D m k`
-/

private lemma q4 (r q : ℕ) :
    A025480 (2 ^ r * (2 * q + 1) - 1) = q := by
  induction r with
  | zero =>
    have h1 : 2 ^ 0 * (2 * q + 1) - 1 = 2 * q := by omega
    rw [h1]
    unfold A025480
    rw [dif_pos (by omega)]
    omega
  | succ r ih =>
    have hpos : 0 < 2 ^ r * (2 * q + 1) := by positivity
    have h1 : 2 ^ (r + 1) * (2 * q + 1) - 1 = 2 * (2 ^ r * (2 * q + 1) - 1) + 1 := by
      have hmul : 2 ^ (r + 1) * (2 * q + 1) = 2 * (2 ^ r * (2 * q + 1)) := by rw [pow_succ]; ring
      omega
    rw [h1]
    unfold A025480
    rw [dif_neg (by omega)]
    have hdiv : (2 * (2 ^ r * (2 * q + 1) - 1) + 1) / 2 = 2 ^ r * (2 * q + 1) - 1 := by omega
    rw [hdiv, ih]

private lemma q5 (r q : ℕ) :
    padicValNat 2 (2 ^ r * (2 * q + 1)) = r := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

private lemma q30 {b : ℕ → ℕ} (hb : IsKurkovB b) (q : ℕ) :
    b (2 * q + 1) = b (2 * q) + 2 * b q := by
  have h := hb.2 (2 * q + 1) (by omega)
  have hv : padicValNat 2 (2 * q + 1) = 0 := by
    simpa using q5 0 q
  have hA : A025480 (2 * q + 1 - 1) = q := by
    simpa using q4 0 q
  rw [hv, hA] at h
  have h1 : (2 * q + 1 - 2 ^ 0) / 2 = q := by omega
  have h2 : (2 * (2 * q + 1) - 2 ^ 0) / 2 = 2 * q := by omega
  rw [h1, h2] at h
  omega

private lemma q18 {b : ℕ → ℕ} (hb : IsKurkovB b) (r q : ℕ) :
    b (2 ^ r * (2 * q + 1)) =
      b (2 ^ (r + 1) * q) + (r + 2) * b (2 ^ r * q) + ∑ j ∈ range r, b (2 ^ j * q) := by
  induction r generalizing q with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, pow_one, Finset.range_zero, Finset.sum_empty, add_zero]
    exact q30 hb q
  | succ r ih =>
    have hpos : 0 < 2 ^ (r + 1) * (2 * q + 1) := by positivity
    have h := hb.2 (2 ^ (r + 1) * (2 * q + 1)) hpos
    rw [q5 (r + 1) q, q4 (r + 1) q] at h
    have h1 : (2 ^ (r + 1) * (2 * q + 1) - 2 ^ (r + 1)) / 2 = 2 ^ (r + 1) * q := by
      have : 2 ^ (r + 1) * (2 * q + 1) - 2 ^ (r + 1) = 2 * (2 ^ (r + 1) * q) := by ring_nf; omega
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    have h2 : (2 * (2 ^ (r + 1) * (2 * q + 1)) - 2 ^ (r + 1)) / 2 = 2 ^ r * (2 * (2 * q) + 1) := by
      have : 2 * (2 ^ (r + 1) * (2 * q + 1)) - 2 ^ (r + 1) = 2 * (2 ^ r * (2 * (2 * q) + 1)) := by
        rw [pow_succ]; ring_nf; omega
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [h1, h2, ih (2 * q)] at h
    have hpow1 : 2 ^ (r + 1) * (2 * q) = 2 ^ (r + 1 + 1) * q := by rw [pow_succ]; ring
    have hpow2 : 2 ^ r * (2 * q) = 2 ^ (r + 1) * q := by rw [pow_succ]; ring
    have hsum : ∑ j ∈ range r, b (2 ^ j * (2 * q)) =
        (∑ j ∈ range (r + 1), b (2 ^ j * q)) - b q := by
      rw [sum_range_succ']
      simp only [pow_zero, one_mul, Nat.add_sub_cancel]
      refine sum_congr rfl fun j _ => ?_
      congr 1; rw [pow_succ]; ring
    have hsum2 : b q + ∑ j ∈ range r, b (2 ^ j * (2 * q)) =
        ∑ j ∈ range (r + 1), b (2 ^ j * q) := by
      rw [sum_range_succ', pow_zero, one_mul, add_comm]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      congr 1; rw [pow_succ]; ring
    rw [hpow1, hpow2] at h
    linarith

/-- Tridiagonal table `D m k` arising from expanding `b (2^r * (2^m - 1))` in the binomial basis `C(r, k)`. -/
private def D : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => 3 * D m 0 + D m 1
  | m + 1, k + 1 => (k + 2) * D m k + (k + 4) * D m (k + 1) + D m (k + 2)

private lemma q6 : ∀ m k, m < k → D m k = 0 := by
  intro m
  induction m with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ m ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [D, ih k (by omega), ih (k + 1) (by omega), ih (k + 2) (by omega), mul_zero, add_zero]

private lemma q3 (r k : ℕ) :
    ∑ j ∈ range r, j.choose k = r.choose (k + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, choose_succ_succ, add_comm]

private lemma q19 (r : ℕ) :
    (r + 1).choose 0 + (r + 2) * r.choose 0 + ∑ j ∈ range r, j.choose 0 =
      3 * r.choose 0 + 2 * r.choose 1 := by
  rw [q3]
  simp only [Nat.choose_zero_right, zero_add, Nat.choose_one_right]
  ring

private lemma q20 (r k : ℕ) :
    (r + 1).choose (k + 1) + (r + 2) * r.choose (k + 1) + ∑ j ∈ range r, j.choose (k + 1) =
      r.choose k + (k + 4) * r.choose (k + 1) + (k + 3) * r.choose (k + 2) := by
  rw [q3, choose_succ_succ]
  have hmul : (k + 2) * r.choose (k + 2) = (r - (k + 1)) * r.choose (k + 1) := by
    have := Nat.choose_succ_right_eq r (k + 1)
    ring_nf at this ⊢; linarith
  by_cases hle : k + 1 ≤ r
  · zify [hle] at hmul ⊢
    linarith
  · have h1 : r.choose (k + 1) = 0 := choose_eq_zero_of_lt (by omega)
    have h2 : r.choose (k + 2) = 0 := choose_eq_zero_of_lt (by omega)
    rw [h1, h2]; simp

private lemma q11 {b : ℕ → ℕ} (hb : IsKurkovB b) (m : ℕ) :
    ∀ r : ℕ, b (2 ^ r * (2 ^ m - 1)) = ∑ k ∈ range (m + 1), D m k * r.choose k := by
  induction m with
  | zero =>
    intro r
    simp [D, hb.1]
  | succ m ih =>
    intro r
    have hmer : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]; omega
    rw [hmer, q18 hb r (2 ^ m - 1)]
    rw [ih (r + 1), ih r]
    simp_rw [ih]
    rw [mul_sum, sum_comm]
    rw [← sum_add_distrib, ← sum_add_distrib]
    have hterm : ∀ k ∈ range (m + 1),
        D m k * (r + 1).choose k + (r + 2) * (D m k * r.choose k) +
          ∑ x ∈ range r, D m k * x.choose k =
        D m k * ((r + 1).choose k + (r + 2) * r.choose k + ∑ x ∈ range r, x.choose k) := by
      intro k _
      rw [← mul_sum]; ring
    rw [sum_congr rfl hterm]
    -- Re-index the RHS `∑ k ∈ range (m + 2), D (m + 1) k * r.choose k` by splitting `D (m + 1) k`:
    have hrhs : ∑ k ∈ range (m + 2), D (m + 1) k * r.choose k =
        (3 * D m 0 + D m 1) * r.choose 0 +
          ∑ k ∈ range (m + 1), ((k + 2) * D m k + (k + 4) * D m (k + 1) + D m (k + 2)) * r.choose (k + 1) := by
      rw [sum_range_succ']
      simp only [D]
      ring
    rw [hrhs]
    -- Split the LHS sum at `k = 0` vs `k + 1`:
    rw [sum_range_succ']
    rw [q19]
    have hsucc_sum :
        ∑ k ∈ range m, D m (k + 1) * ((r + 1).choose (k + 1) + (r + 2) * r.choose (k + 1) + ∑ x ∈ range r, x.choose (k + 1)) =
        ∑ k ∈ range m, D m (k + 1) * (r.choose k + (k + 4) * r.choose (k + 1) + (k + 3) * r.choose (k + 2)) :=
      sum_congr rfl fun k _ => by rw [q20]
    rw [hsucc_sum]
    -- Now compare coefficients of `D m k` on both sides by expanding into 3 sums!
    have hlhs_exp :
        D m 0 * (3 * r.choose 0 + 2 * r.choose 1) +
          ∑ k ∈ range m, D m (k + 1) * (r.choose k + (k + 4) * r.choose (k + 1) + (k + 3) * r.choose (k + 2)) =
        (3 * D m 0 * r.choose 0 + 2 * D m 0 * r.choose 1) +
          (∑ k ∈ range m, D m (k + 1) * r.choose k) +
          (∑ k ∈ range m, (k + 4) * D m (k + 1) * r.choose (k + 1)) +
          (∑ k ∈ range m, (k + 3) * D m (k + 1) * r.choose (k + 2)) := by
      simp_rw [mul_add, sum_add_distrib]
      have h1 : ∀ k, D m (k + 1) * ((k + 4) * r.choose (k + 1)) = (k + 4) * D m (k + 1) * r.choose (k + 1) := fun k => by ring
      have h2 : ∀ k, D m (k + 1) * ((k + 3) * r.choose (k + 2)) = (k + 3) * D m (k + 1) * r.choose (k + 2) := fun k => by ring
      simp_rw [h1, h2]; ring
    have hrhs_exp :
        (3 * D m 0 + D m 1) * r.choose 0 +
          ∑ k ∈ range (m + 1), ((k + 2) * D m k + (k + 4) * D m (k + 1) + D m (k + 2)) * r.choose (k + 1) =
        (3 * D m 0 * r.choose 0 + D m 1 * r.choose 0) +
          (∑ k ∈ range (m + 1), (k + 2) * D m k * r.choose (k + 1)) +
          (∑ k ∈ range (m + 1), (k + 4) * D m (k + 1) * r.choose (k + 1)) +
          (∑ k ∈ range (m + 1), D m (k + 2) * r.choose (k + 1)) := by
      simp_rw [add_mul, sum_add_distrib]; ring
    rw [add_comm, hlhs_exp, hrhs_exp]
    -- Shift each of the three sums using `D m (m + 1) = 0` and `D m (m + 2) = 0`:
    have hs1 : ∑ k ∈ range (m + 1), (k + 2) * D m k * r.choose (k + 1) =
        2 * D m 0 * r.choose 1 + ∑ k ∈ range m, (k + 3) * D m (k + 1) * r.choose (k + 2) := by
      rw [sum_range_succ', add_comm]
    have hs2 : ∑ k ∈ range (m + 1), (k + 4) * D m (k + 1) * r.choose (k + 1) =
        ∑ k ∈ range m, (k + 4) * D m (k + 1) * r.choose (k + 1) := by
      rw [Finset.sum_range_succ, q6 m (m + 1) (by omega)]; simp
    have hs3 : D m 1 * r.choose 0 + ∑ k ∈ range (m + 1), D m (k + 2) * r.choose (k + 1) =
        ∑ k ∈ range m, D m (k + 1) * r.choose k := by
      cases m with
      | zero => simp [D]
      | succ m =>
        have hz2 : D (m + 1) (m + 1 + 2) = 0 := q6 _ _ (by omega)
        have hz1 : D (m + 1) (m + 2) = 0 := q6 _ _ (by omega)
        rw [Finset.sum_range_succ, hz2, zero_mul, add_zero]
        rw [Finset.sum_range_succ, hz1, zero_mul, add_zero]
        rw [sum_range_succ', add_comm]
    linarith

private lemma q14 {b : ℕ → ℕ} (hb : IsKurkovB b) (m : ℕ) :
    b (2 ^ m - 1) = D m 0 := by
  have h := q11 hb m 0
  rw [pow_zero, one_mul, sum_range_succ'] at h
  have hz : ∑ k ∈ range m, D m (k + 1) * Nat.choose 0 (k + 1) = 0 :=
    Finset.sum_eq_zero fun k _ => by simp
  rw [hz, zero_add, Nat.choose_zero_right, mul_one] at h
  exact h

/-!
## Part 2: Formal power series J-fraction and binomial-transform identity
-/

private def q13 : ℕ → ℕ → ℚ
  | 0, _ => 1
  | 1, k => (k : ℚ) + 3
  | m + 2, k =>
      ((k : ℚ) + 3) * q13 (m + 1) k +
        ((k : ℚ) + 2) * ∑ i : Fin (m + 1), q13 i.val k * q13 (m - i.val) (k + 1)
termination_by m _ => m
decreasing_by all_goals omega

private noncomputable def J (k : ℕ) : PowerSeries ℚ :=
  mk fun m => q13 m k

private lemma q21 (k m : ℕ) : coeff m (J k) = q13 m k :=
  coeff_mk m _

private lemma q31 (k : ℕ) :
    J k = 1 + PowerSeries.C ((k : ℚ) + 3) * PowerSeries.X * J k +
      PowerSeries.C ((k : ℚ) + 2) * PowerSeries.X ^ 2 * J k * J (k + 1) := by
  ext m
  rw [map_add, map_add, q21]
  have hX1 : ∀ f : PowerSeries ℚ, coeff m (PowerSeries.C ((k : ℚ) + 3) * PowerSeries.X * f) =
      if m = 0 then 0 else ((k : ℚ) + 3) * coeff (m - 1) f := by
    intro f
    rw [mul_assoc, coeff_C_mul]
    cases m with
    | zero => simp
    | succ m => simp [coeff_succ_X_mul]
  have hX2 : ∀ f : PowerSeries ℚ, coeff m (PowerSeries.C ((k : ℚ) + 2) * PowerSeries.X ^ 2 * f) =
      if m < 2 then 0 else ((k : ℚ) + 2) * coeff (m - 2) f := by
    intro f
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · omega
  rw [mul_assoc (PowerSeries.C ((k : ℚ) + 2) * PowerSeries.X ^ 2), hX1, hX2]
  cases m with
  | zero => simp [q13]
  | succ m =>
    cases m with
    | zero => simp [q13, q21]
    | succ m =>
      rw [PowerSeries.coeff_one, if_neg (by omega), zero_add,
        if_neg (by omega), if_neg (by omega)]
      have hm1 : m + 2 - 1 = m + 1 := by omega
      have hm2 : m + 2 - 2 = m := by omega
      rw [hm1, hm2, q21, PowerSeries.coeff_mul]
      have hanti : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
            coeff x.1 (J k) * coeff x.2 (J (k + 1)) =
          ∑ i : Fin (m + 1), q13 i.val k * q13 (m - i.val) (k + 1) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (J k) * coeff j (J (k + 1))) m]
        rw [← Fin.sum_univ_eq_sum_range]
        simp_rw [q21]
      rw [hanti]
      rw [q13]

private noncomputable def F (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (((j + 1).factorial : ℚ)) * PowerSeries.X ^ j * ∏ i ∈ range (j + 1), J i

private lemma q16 : F 0 = J 0 := by
  simp [F]

private lemma q26 : F 0 = 1 + PowerSeries.X * (PowerSeries.C (3 : ℚ) * F 0 + F 1) := by
  have h0 := q31 0
  have hF0 : F 0 = J 0 := q16
  have hF1 : F 1 = PowerSeries.C (2 : ℚ) * PowerSeries.X * (J 0 * J 1) := by
    unfold F
    rw [prod_range_succ, Finset.prod_range_one]
    simp [Nat.factorial]
  rw [hF0, hF1]
  conv_lhs => rw [h0]
  simp only [Nat.cast_zero, zero_add]
  ring

private lemma q22 (j : ℕ) :
    F (j + 1) = PowerSeries.X * (PowerSeries.C ((j : ℚ) + 2) * F j +
      PowerSeries.C ((j : ℚ) + 4) * F (j + 1) + F (j + 2)) := by
  let P : PowerSeries ℚ := ∏ i ∈ range (j + 1), J i
  have hFj : F j = PowerSeries.C (((j + 1).factorial : ℚ)) * PowerSeries.X ^ j * P := rfl
  have hFj1 : F (j + 1) = PowerSeries.C (((j + 2).factorial : ℚ)) * PowerSeries.X ^ (j + 1) * (P * J (j + 1)) := by
    unfold F; rw [prod_range_succ]
  have hFj2 : F (j + 2) = PowerSeries.C (((j + 3).factorial : ℚ)) * PowerSeries.X ^ (j + 2) * (P * J (j + 1) * J (j + 2)) := by
    unfold F; rw [prod_range_succ, prod_range_succ]
  have hf1 : (((j + 2).factorial : ℚ)) = ((j : ℚ) + 2) * (((j + 1).factorial : ℚ)) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : (((j + 3).factorial : ℚ)) = ((j : ℚ) + 3) * (((j + 2).factorial : ℚ)) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hJ := q31 (j + 1)
  have hC1 : PowerSeries.C (((j + 2).factorial : ℚ)) = PowerSeries.C ((j : ℚ) + 2) * PowerSeries.C (((j + 1).factorial : ℚ)) := by
    rw [hf1, map_mul]
  have hC2 : PowerSeries.C (((j + 3).factorial : ℚ)) = PowerSeries.C ((j : ℚ) + 3) * PowerSeries.C (((j + 2).factorial : ℚ)) := by
    rw [hf2, map_mul]
  have hcast1 : ((j + 1 : ℕ) : ℚ) + 3 = (j : ℚ) + 4 := by push_cast; ring
  have hcast2 : ((j + 1 : ℕ) : ℚ) + 2 = (j : ℚ) + 3 := by push_cast; ring
  rw [hcast1, hcast2] at hJ
  rw [hFj, hFj1, hFj2, hC2]
  calc PowerSeries.C (((j + 2).factorial : ℚ)) * PowerSeries.X ^ (j + 1) * (P * J (j + 1))
      = PowerSeries.C (((j + 2).factorial : ℚ)) * PowerSeries.X ^ (j + 1) * P *
          (1 + PowerSeries.C ((j : ℚ) + 4) * PowerSeries.X * J (j + 1) +
            PowerSeries.C ((j : ℚ) + 3) * PowerSeries.X ^ 2 * J (j + 1) * J (j + 2)) := by
        conv_lhs => rw [hJ]
        ring
    _ = PowerSeries.X * (PowerSeries.C ((j : ℚ) + 2) * (PowerSeries.C (((j + 1).factorial : ℚ)) * PowerSeries.X ^ j * P) +
          PowerSeries.C ((j : ℚ) + 4) * (PowerSeries.C (((j + 2).factorial : ℚ)) * PowerSeries.X ^ (j + 1) * (P * J (j + 1))) +
          PowerSeries.C ((j : ℚ) + 3) * PowerSeries.C (((j + 2).factorial : ℚ)) * PowerSeries.X ^ (j + 2) * (P * J (j + 1) * J (j + 2))) := by
        rw [hC1]; ring

private lemma q23 (m : ℕ) : ∀ j : ℕ, coeff m (F j) = (D m j : ℚ) := by
  induction m with
  | zero =>
    intro j
    cases j with
    | zero =>
      rw [q16, q21]; simp [q13, D]
    | succ j =>
      rw [q22 j, coeff_zero_X_mul]; simp [D]
  | succ m ih =>
    intro j
    cases j with
    | zero =>
      rw [q26, map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), zero_add,
        coeff_succ_X_mul, map_add, coeff_C_mul, ih 0, ih 1]
      simp [D]
    | succ j =>
      rw [q22 j, coeff_succ_X_mul, map_add, map_add,
        coeff_C_mul, coeff_C_mul, ih j, ih (j + 1), ih (j + 2)]
      simp only [D]; push_cast; ring

/-!
## Part 3: Binomial transform on `PowerSeries ℚ` and Kurkov's identity
-/

private noncomputable def binomTr (f : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun m => ∑ i ∈ range (m + 1), (m.choose i : ℚ) * coeff i f

private lemma q2 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (binomTr f) = ∑ i ∈ range (m + 1), (m.choose i : ℚ) * coeff i f :=
  coeff_mk m _

private lemma q24 (f g : PowerSeries ℚ) :
    binomTr (f - g) = binomTr f - binomTr g := by
  ext m
  simp only [q2, map_sub, mul_sub, sum_sub_distrib]

private lemma q8 (c : ℚ) (f : PowerSeries ℚ) :
    binomTr (PowerSeries.C c * f) = PowerSeries.C c * binomTr f := by
  ext m
  simp only [q2, coeff_C_mul, mul_sum]
  refine sum_congr rfl fun i _ => by ring

private lemma q7 :
    (1 - PowerSeries.X) * binomTr 1 = 1 := by
  have h1 : ∀ k : ℕ, coeff k (binomTr 1) = 1 := fun k => by
    rw [q2, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [PowerSeries.coeff_one, hi]
    · intro h0; exfalso; exact h0 (mem_range.mpr (by omega))
  ext m
  rw [sub_mul, one_mul, map_sub]
  cases m with
  | zero => rw [coeff_zero_X_mul, sub_zero, h1 0]; simp
  | succ m =>
    rw [coeff_succ_X_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), h1, h1, sub_self]

private lemma q1 (f : PowerSeries ℚ) :
    (1 - PowerSeries.X) * binomTr (PowerSeries.X * f) = PowerSeries.X * binomTr f := by
  have hshift : ∀ k : ℕ, coeff k (binomTr (PowerSeries.X * f)) =
      ∑ i ∈ range k, (k.choose (i + 1) : ℚ) * coeff i f := fun k => by
    rw [q2, sum_range_succ', coeff_zero_X_mul, mul_zero, add_zero]
    simp_rw [coeff_succ_X_mul]
  ext m
  rw [sub_mul, one_mul, map_sub]
  cases m with
  | zero => simp [q2]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, hshift (m + 1), hshift m, q2]
    rw [Finset.sum_range_succ (fun i => ((m + 1).choose (i + 1) : ℚ) * coeff i f) m]
    rw [Finset.sum_range_succ (fun i => (m.choose i : ℚ) * coeff i f) m]
    rw [choose_self, choose_self, add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [choose_succ_succ m i]; push_cast; ring

private lemma q10 (m i j : ℕ) :
    ∑ p ∈ range (m + 1), p.choose i * (m - p).choose j = (m + 1).choose (i + j + 1) := by
  induction m generalizing i j with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, zero_add]
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [Nat.choose_zero_right, Nat.choose_zero_succ, mul_zero, zero_add]
        exact (choose_eq_zero_of_lt (by omega)).symm
    | succ i =>
      simp only [Nat.choose_zero_succ, zero_mul]
      exact (choose_eq_zero_of_lt (by omega)).symm
  | succ m ih =>
    cases j with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one, add_zero]
      exact q3 (m + 2) i
    | succ j =>
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have hstep : ∀ p ∈ range (m + 1),
          p.choose i * (m + 1 - p).choose (j + 1) =
            p.choose i * (m - p).choose j + p.choose i * (m - p).choose (j + 1) := by
        intro p hp
        rw [mem_range] at hp
        have hsub : m + 1 - p = (m - p) + 1 := by omega
        rw [hsub, choose_succ_succ, mul_add]
      rw [sum_congr rfl hstep, sum_add_distrib, ih i j, ih i (j + 1)]
      have hadd : i + (j + 1) + 1 = (i + j + 1) + 1 := by omega
      rw [hadd, choose_succ_succ (m + 1) (i + j + 1)]

private lemma q25 (f g : PowerSeries ℚ) :
    binomTr (f * g) = (1 - PowerSeries.X) * (binomTr f * binomTr g) := by
  have hprod : ∀ m : ℕ, coeff m (binomTr f * binomTr g) =
      ∑ k ∈ range (m + 1), ((m + 1).choose (k + 1) : ℚ) * coeff k (f * g) := by
    intro m
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q => coeff p (binomTr f) * coeff q (binomTr g)) m]
    simp_rw [q2]
    -- Expand `∑_{p≤m} (∑_{i≤p} C(p,i) f_i) (∑_{j≤m-p} C(m-p,j) g_j)` over `i ≤ m`, `j ≤ m`:
    have hexp : ∀ p ∈ range (m + 1),
        (∑ i ∈ range (p + 1), (p.choose i : ℚ) * coeff i f) *
          (∑ j ∈ range (m - p + 1), ((m - p).choose j : ℚ) * coeff j g) =
        ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
          ((p.choose i * (m - p).choose j : ℕ) : ℚ) * (coeff i f * coeff j g) := by
      intro p hp
      rw [mem_range] at hp
      have h1 : ∑ i ∈ range (p + 1), (p.choose i : ℚ) * coeff i f =
          ∑ i ∈ range (m + 1), (p.choose i : ℚ) * coeff i f :=
        sum_subset (range_mono (by omega)) fun i _ hi => by
          rw [mem_range] at hi; rw [choose_eq_zero_of_lt (by omega)]; simp
      have h2 : ∑ j ∈ range (m - p + 1), ((m - p).choose j : ℚ) * coeff j g =
          ∑ j ∈ range (m + 1), ((m - p).choose j : ℚ) * coeff j g :=
        sum_subset (range_mono (by omega)) fun j _ hj => by
          rw [mem_range] at hj; rw [choose_eq_zero_of_lt (by omega)]; simp
      rw [h1, h2, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [sum_congr rfl hexp, sum_comm]
    have hswap : ∀ i ∈ range (m + 1),
        ∑ p ∈ range (m + 1), ∑ j ∈ range (m + 1),
          ((p.choose i * (m - p).choose j : ℕ) : ℚ) * (coeff i f * coeff j g) =
        ∑ j ∈ range (m + 1),
          (((m + 1).choose (i + j + 1) : ℕ) : ℚ) * (coeff i f * coeff j g) := by
      intro i _
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul]
      congr 1
      have := q10 m i j
      exact_mod_cast this
    rw [sum_congr rfl hswap]
    -- Group by `k = i + j`:
    have hrhs_exp :
        ∑ k ∈ range (m + 1), ((m + 1).choose (k + 1) : ℚ) * coeff k (f * g) =
        ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
          (((m + 1).choose (i + j + 1) : ℕ) : ℚ) * (coeff i f * coeff j g) := by
      have hsub : ∀ k ∈ range (m + 1),
          ((m + 1).choose (k + 1) : ℚ) * coeff k (f * g) =
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
            (((m + 1).choose (x.1 + x.2 + 1) : ℕ) : ℚ) * (coeff x.1 f * coeff x.2 g) := by
        intro k _
        rw [PowerSeries.coeff_mul, mul_sum]
        refine sum_congr rfl fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [hx]
      rw [sum_congr rfl hsub]
      rw [← Finset.sum_product']
      have hdisj : Set.PairwiseDisjoint (↑(range (m + 1)) : Set ℕ) Finset.HasAntidiagonal.antidiagonal := by
        intro a _ b _ hab
        dsimp only [onFun]
        rw [Finset.disjoint_left]
        intro x hxa hxb
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxa hxb
        exact hab (hxa.symm.trans hxb)
      rw [← Finset.sum_biUnion hdisj]
      refine sum_subset ?_ ?_
      · intro x hx
        rw [mem_biUnion] at hx
        rcases hx with ⟨k, hk, hxk⟩
        rw [mem_range] at hk
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxk
        rw [mem_product, mem_range, mem_range]; omega
      · intro x hx hnot
        rw [mem_product, mem_range, mem_range] at hx
        have hgt : m < x.1 + x.2 := by
          by_contra hle
          exact hnot (mem_biUnion.mpr ⟨x.1 + x.2, mem_range.mpr (by omega),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩)
        rw [choose_eq_zero_of_lt (by omega)]; simp
    exact hrhs_exp.symm
  ext m
  rw [sub_mul, one_mul, map_sub, q2]
  cases m with
  | zero =>
    rw [coeff_zero_X_mul, sub_zero, hprod 0]; simp
  | succ m =>
    rw [coeff_succ_X_mul, hprod (m + 1), hprod m]
    rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1)]
    rw [choose_self, choose_self, add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [choose_succ_succ (m + 1) k]; push_cast; ring

private noncomputable def A_s (k : ℕ) : PowerSeries ℚ :=
  1 + PowerSeries.X * J (k - 1)

private noncomputable def B_s (k : ℕ) : PowerSeries ℚ :=
  binomTr (A_s k)

private lemma q27 (k : ℕ) (hk : 1 ≤ k) :
    A_s k - PowerSeries.X * A_s k - PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X * (A_s k * A_s (k + 1)) =
      1 - PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X * A_s (k + 1) := by
  have hJ := q31 (k - 1)
  have hsub : k - 1 + 1 = k := by omega
  have hc1 : ((k - 1 : ℕ) : ℚ) + 3 = (k : ℚ) + 2 := by
    rw [cast_sub hk]; push_cast; ring
  have hc2 : ((k - 1 : ℕ) : ℚ) + 2 = (k : ℚ) + 1 := by
    rw [cast_sub hk]; push_cast; ring
  rw [hsub, hc1, hc2] at hJ
  have hAk : A_s k = 1 + PowerSeries.X * J (k - 1) := rfl
  have hAk1 : A_s (k + 1) = 1 + PowerSeries.X * J k := by unfold A_s; simp
  rw [hAk, hAk1]
  have hJ0 : J (k - 1) * (1 - PowerSeries.C ((k : ℚ) + 2) * PowerSeries.X -
      PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X ^ 2 * J k) = 1 := by
    linear_combination hJ
  have hC : PowerSeries.C ((k : ℚ) + 2) = PowerSeries.C ((k : ℚ) + 1) + 1 := by
    rw [← map_one PowerSeries.C, ← map_add]; congr 1; ring
  rw [hC] at hJ0
  linear_combination PowerSeries.X * hJ0

private lemma q28 (k : ℕ) (hk : 1 ≤ k) :
    B_s k * (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X -
      PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X * (1 - PowerSeries.X) * B_s (k + 1)) =
      1 - PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X * B_s (k + 1) := by
  have hA := congrArg (fun p => (1 - PowerSeries.X) * binomTr p) (q27 k hk)
  simp only [q24, q8, mul_sub] at hA
  have h1 : (1 - PowerSeries.X) * (PowerSeries.C ((k : ℚ) + 1) * binomTr (PowerSeries.X * (A_s k * A_s (k + 1)))) =
      PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X * (1 - PowerSeries.X) * (B_s k * B_s (k + 1)) := by
    rw [mul_left_comm, q1, q25]
    unfold B_s; ring
  have h2 : (1 - PowerSeries.X) * (PowerSeries.C ((k : ℚ) + 1) * binomTr (PowerSeries.X * A_s (k + 1))) =
      PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X * B_s (k + 1) := by
    rw [mul_left_comm, q1]; unfold B_s; ring
  have h3 : (1 - PowerSeries.X) * binomTr (PowerSeries.X * A_s k) = PowerSeries.X * B_s k :=
    q1 (A_s k)
  rw [q7, h3] at hA
  have hA' : (1 - PowerSeries.X) * B_s k - PowerSeries.X * B_s k -
      PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X * (1 - PowerSeries.X) * (B_s k * B_s (k + 1)) =
      1 - PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X * B_s (k + 1) := by
    have hmul_assoc1 : PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X * (A_s k * A_s (k + 1)) =
        PowerSeries.C ((k : ℚ) + 1) * (PowerSeries.X * (A_s k * A_s (k + 1))) := by ring
    have hmul_assoc2 : PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X * A_s (k + 1) =
        PowerSeries.C ((k : ℚ) + 1) * (PowerSeries.X * A_s (k + 1)) := by ring
    rw [hmul_assoc1, hmul_assoc2, q8, q8, h1, h2] at hA
    exact hA
  have hC2 : PowerSeries.C (2 : ℚ) = 2 := map_ofNat PowerSeries.C 2
  rw [hC2]
  linear_combination hA'

private noncomputable def L_s (k : ℕ) : PowerSeries ℚ :=
  B_s k * (1 - PowerSeries.C (k : ℚ) * PowerSeries.X * B_s k)⁻¹

private lemma q9 (k : ℕ) :
    (1 - PowerSeries.C (k : ℚ) * PowerSeries.X * B_s k) *
      (1 - PowerSeries.C (k : ℚ) * PowerSeries.X * B_s k)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [constantCoeff_X]

private lemma q29 (k : ℕ) (hk : 1 ≤ k) :
    L_s k = 1 + PowerSeries.C ((k : ℚ) + 2) * PowerSeries.X * L_s k +
      PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X ^ 2 * L_s k * L_s (k + 1) := by
  let d1 := 1 - PowerSeries.C (k : ℚ) * PowerSeries.X * B_s k
  let d2 := 1 - PowerSeries.C ((k + 1 : ℕ) : ℚ) * PowerSeries.X * B_s (k + 1)
  have hd1 : d1 * d1⁻¹ = 1 := q9 k
  have hd2 : d2 * d2⁻¹ = 1 := q9 (k + 1)
  have hL1 : L_s k = B_s k * d1⁻¹ := rfl
  have hL2 : L_s (k + 1) = B_s (k + 1) * d2⁻¹ := rfl
  have hB := q28 k hk
  have hd2' : d2 = 1 - PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X * B_s (k + 1) := by
    simp [d2]
  have hC2 : PowerSeries.C (2 : ℚ) = 2 := map_ofNat PowerSeries.C 2
  have hCk2 : PowerSeries.C ((k : ℚ) + 2) = PowerSeries.C (k : ℚ) + 2 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_add]
  have halg : B_s k * d2 = d1 * d2 + PowerSeries.C ((k : ℚ) + 2) * PowerSeries.X * B_s k * d2 +
      PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X ^ 2 * B_s k * B_s (k + 1) := by
    rw [hC2] at hB
    rw [hCk2, hd2']
    dsimp only [d1]
    linear_combination hB
  rw [hL1, hL2]
  calc B_s k * d1⁻¹
      = B_s k * d1⁻¹ * (d2 * d2⁻¹) := by rw [hd2, mul_one]
    _ = (B_s k * d2) * d1⁻¹ * d2⁻¹ := by ring
    _ = (d1 * d2 + PowerSeries.C ((k : ℚ) + 2) * PowerSeries.X * B_s k * d2 +
          PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X ^ 2 * B_s k * B_s (k + 1)) * d1⁻¹ * d2⁻¹ := by rw [halg]
    _ = (d1 * d1⁻¹) * (d2 * d2⁻¹) +
          PowerSeries.C ((k : ℚ) + 2) * PowerSeries.X * (B_s k * d1⁻¹) * (d2 * d2⁻¹) +
          PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X ^ 2 * (B_s k * d1⁻¹) * (B_s (k + 1) * d2⁻¹) := by ring
    _ = 1 + PowerSeries.C ((k : ℚ) + 2) * PowerSeries.X * (B_s k * d1⁻¹) +
          PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X ^ 2 * (B_s k * d1⁻¹) * (B_s (k + 1) * d2⁻¹) := by
        rw [hd1, hd2]; ring

private lemma q17 (m : ℕ) : ∀ k : ℕ, 1 ≤ k →
    coeff m (L_s k) = coeff m (J (k - 1)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k hk
    have hL := q29 k hk
    have hJ := q31 (k - 1)
    have hsub : k - 1 + 1 = k := by omega
    have hc1 : ((k - 1 : ℕ) : ℚ) + 3 = (k : ℚ) + 2 := by rw [cast_sub hk]; push_cast; ring
    have hc2 : ((k - 1 : ℕ) : ℚ) + 2 = (k : ℚ) + 1 := by rw [cast_sub hk]; push_cast; ring
    rw [hsub, hc1, hc2] at hJ
    rw [hL, hJ]
    cases m with
    | zero =>
      simp [mul_assoc]
    | succ m =>
      cases m with
      | zero =>
        rw [map_add (coeff 1), map_add (coeff 1),
          map_add (coeff 1), map_add (coeff 1),
          PowerSeries.coeff_one, if_neg (by omega), zero_add, zero_add]
        have h1 : ∀ f : PowerSeries ℚ, coeff 1 (PowerSeries.C ((k : ℚ) + 2) * PowerSeries.X * f) =
            ((k : ℚ) + 2) * coeff 0 f := fun f => by
          rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
        have h2 : ∀ f : PowerSeries ℚ, coeff 1 (PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X ^ 2 * f) = 0 := fun f => by
          rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
          simp
        rw [mul_assoc (PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X ^ 2),
          mul_assoc (PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X ^ 2), h1, h1, h2, h2, ih 0 (by omega) k hk]
      | succ m =>
        rw [map_add (coeff (m + 2)), map_add (coeff (m + 2)),
          map_add (coeff (m + 2)), map_add (coeff (m + 2)),
          PowerSeries.coeff_one, if_neg (by omega), zero_add, zero_add]
        have h1 : ∀ f : PowerSeries ℚ, coeff (m + 2) (PowerSeries.C ((k : ℚ) + 2) * PowerSeries.X * f) =
            ((k : ℚ) + 2) * coeff (m + 1) f := fun f => by
          rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
        have h2 : ∀ f : PowerSeries ℚ, coeff (m + 2) (PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X ^ 2 * f) =
            ((k : ℚ) + 1) * coeff m f := fun f => by
          rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
          simp
        rw [mul_assoc (PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X ^ 2),
          mul_assoc (PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X ^ 2), h1, h1, h2, h2]
        rw [ih (m + 1) (by omega) k hk]
        congr 1; congr 1
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine sum_congr rfl fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [ih x.1 (by omega) k hk, ih x.2 (by omega) (k + 1) (by omega)]
        simp

private lemma q15 : A_s 1 = 1 + PowerSeries.X * (binomTr (A_s 1) * A_s 1) := by
  have hLJ : L_s 1 = J 0 := by
    ext m; simpa using q17 m 1 le_rfl
  have hd : (1 - PowerSeries.X * B_s 1) * (1 - PowerSeries.X * B_s 1)⁻¹ = 1 := by
    simpa using q9 1
  have hLdef : L_s 1 = B_s 1 * (1 - PowerSeries.X * B_s 1)⁻¹ := by
    unfold L_s; simp
  have hJB : J 0 * (1 - PowerSeries.X * B_s 1) = B_s 1 := by
    calc J 0 * (1 - PowerSeries.X * B_s 1)
        = B_s 1 * ((1 - PowerSeries.X * B_s 1) * (1 - PowerSeries.X * B_s 1)⁻¹) := by
          rw [← hLJ, hLdef]; ring
      _ = B_s 1 := by rw [hd, mul_one]
  have hA1 : A_s 1 = 1 + PowerSeries.X * J 0 := rfl
  have hB1 : B_s 1 = binomTr (A_s 1) := rfl
  rw [← hB1, hA1]
  linear_combination PowerSeries.X * hJB

private lemma q12 {a : ℕ → ℕ} (ha : IsA090365 a) (n : ℕ) :
    (a n : ℚ) = coeff n (A_s 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [ha.1, q15]; simp [coeff_zero_X_mul]
    | succ n =>
      rw [ha.2 n]
      conv_rhs => rw [q15]
      rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
        coeff_succ_X_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k r => coeff k (binomTr (A_s 1)) * coeff r (A_s 1)) n]
      push_cast
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [q2, ih (n - k) (by omega)]
      congr 1
      push_cast
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [ih j (by omega)]

private lemma proof_main : type_of% @OMA.S_oeis_a090365.main := by
  intro a b ha hb n hn
  have h1 : (a n : ℚ) = coeff n (A_s 1) := q12 ha n
  have h2 : coeff n (A_s 1) = coeff (n - 1) (J 0) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    unfold A_s
    simp [coeff_succ_X_mul]
  have h3 : coeff (n - 1) (J 0) = (D (n - 1) 0 : ℚ) := by
    rw [← q16, q23]
  have h4 : D (n - 1) 0 = b (2 ^ (n - 1) - 1) := (q14 hb (n - 1)).symm
  have hq : (a n : ℚ) = (b (2 ^ (n - 1) - 1) : ℚ) := by rw [h1, h2, h3, h4]
  exact_mod_cast hq

end OMA.P_oeis_a090365

theorem OMA.solution : type_of% @OMA.S_oeis_a090365.main :=
  OMA.P_oeis_a090365.proof_main
