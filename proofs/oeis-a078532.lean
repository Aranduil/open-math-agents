import OMAStatements.S_oeis_a078532
import Mathlib

namespace A078532Aux
open PowerSeries

lemma powPS_eq (a : ℕ → ℤ) : ∀ m k : ℕ, ((OMA.S_oeis_a078532.powPS a m k : ℤ) : ℚ)
    = coeff k ((PowerSeries.mk (fun k => (a k : ℚ))) ^ m) := by
  intro m
  induction m with
  | zero => intro k; cases k <;> simp [OMA.S_oeis_a078532.powPS, coeff_one]
  | succ m ih =>
    intro k
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [OMA.S_oeis_a078532.powPS, OMA.S_oeis_a078532.mulPS]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [ih, coeff_mk]

-- Uses the derivative cancellation in the earlier A078532 proof.
-- The diagonal coefficient of B k vanishes for k > 0. Multiplying by
-- one or two copies of A^n then gives two first-order recurrences.
private theorem diagonal (n : ℕ) (hn : 2 ≤ n) (A : ℚ⟦X⟧) (hA : constantCoeff A = 1)
    (hG : A ^ n = 1 + C ((n : ℚ)^2) * X * A * A ^ n) :
    coeff (n-1) A = (n : ℚ) ^ (2*n-3) ∧ coeff (2*n-1) A = (n : ℚ) ^ (4*n-2) := by
  let F := A + X * derivative ℚ A
  let B (k : ℕ) := F * A⁻¹ ^ (k+1)
  have inv : A⁻¹ * A = 1 := PowerSeries.inv_mul_cancel _ (by simp [hA])
  have shift (k : ℕ) : B (k+1) * A = B k := by
    unfold B
    rw [pow_succ, mul_assoc, mul_assoc, inv, mul_one]
  have zero (k : ℕ) : coeff (k+1) (B (k+1)) = 0 := by
    have e : B (k+1) = A⁻¹ ^ (k+1) + X * (derivative ℚ A * A⁻¹ ^ (k+2)) := by
      unfold B F
      rw [pow_succ]
      linear_combination A⁻¹ ^ (k+1) * inv
    have d : derivative ℚ (A⁻¹ ^ (k+1)) =
        -C ((k : ℚ)+1) * (derivative ℚ A * A⁻¹ ^ (k+2)) := by
      rw [derivative_pow, derivative_inv']
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
      ring
    have h := coeff_derivative (A⁻¹ ^ (k+1)) k
    rw [d, neg_mul, map_neg, coeff_C_mul] at h
    rw [e, map_add, coeff_succ_X_mul]
    apply mul_left_cancel₀ (show (k : ℚ) + 1 ≠ 0 by positivity)
    linear_combination -h
  have step (k : ℕ) (H : ℚ⟦X⟧) :
      coeff (k+1) (B (k+1) * A^n * H) =
      coeff (k+1) (B (k+1) * H) + (n : ℚ)^2 * coeff k (B k * A^n * H) := by
    rw [show B (k+1) * A^n * H = B (k+1) * H + C ((n : ℚ)^2) * (X * (B k * A^n * H)) by
      rw [← shift k]
      linear_combination B (k+1) * H * hG]
    rw [map_add, coeff_C_mul, coeff_succ_X_mul]
  have pair (k : ℕ) : coeff k (B k * A^n) = ((n : ℚ)^2)^k ∧
      coeff k (B k * A^n * A^n) = ((k : ℚ)+1) * ((n : ℚ)^2)^k := by
    induction k with
    | zero => simp [B, F, hA]
    | succ k ih =>
      have u := step k 1
      simp only [mul_one, zero, zero_add, ih.1] at u
      rw [step, u, ih.2]
      push_cast
      constructor <;> ring
  have diag (k : ℕ) : coeff k (B k * A^(k+1)) = ((k : ℚ)+1) * coeff k A := by
    unfold B
    rw [mul_assoc, ← mul_pow, inv, one_pow, mul_one]
    cases k <;> simp [F, coeff_derivative]
    ring
  constructor
  · have u := (pair (n-1)).1
    have e := diag (n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), u, ← pow_mul] at e
    apply mul_left_cancel₀ (show ((n-1 : ℕ) : ℚ)+1 ≠ 0 by positivity)
    rw [← e, ← Nat.cast_succ, show (n-1).succ = n by omega, ← pow_succ']
    congr 1
    omega
  · have v := (pair (2*n-1)).2
    rw [mul_assoc, ← pow_add, ← two_mul] at v
    have e := diag (2*n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*n), v, ← pow_mul] at e
    rw [show 4*n-2 = 2*(2*n-1) by omega]
    exact mul_left_cancel₀ (by positivity) e.symm

end A078532Aux

open A078532Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a078532.main := by
  intro n hn a ha0 hrec
  have hA : constantCoeff (PowerSeries.mk (fun k => (a k : ℚ))) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, ha0]; simp
  have hpow := powPS_eq a
  generalize hAdef : PowerSeries.mk (fun k => (a k : ℚ)) = A at hA hpow
  have hEq : A ^ n = 1 + (C ((n : ℚ) ^ 2) * X * A) * A ^ n := by
    ext k
    cases k with
    | zero => simp [hA]
    | succ k =>
      have h := hrec (k+1) (by omega)
      rw [Nat.add_sub_cancel] at h
      qify at h
      rw [hpow, hpow] at h
      rw [show (C ((n : ℚ)^2) * X * A) * A^n = C ((n : ℚ)^2) * (X * A^(n+1)) by ring,
        map_add, coeff_C_mul, coeff_succ_X_mul, coeff_one, if_neg (by omega)]
      linarith
  have result := diagonal n hn A hA hEq
  rw [← hAdef, coeff_mk, coeff_mk] at result
  exact_mod_cast result
