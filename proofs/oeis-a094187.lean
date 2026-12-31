import OMAStatements.S_oeis_a094187
import Mathlib

namespace OpenMath.A094187

open Finset

open OMA.S_oeis_a094187 (moment integral oddprod a)

lemma moment_mul (k : ℕ) :
    (1 - 2 * (k : ℚ)) * moment k = (9 / 8 : ℚ) * (64 / 81 : ℚ)^k - 1 := by
  have h : (1 - 2 * (k : ℚ)) ≠ 0 := by
    intro he
    have := sub_eq_zero.mp he
    norm_cast at this
    omega
  rw [moment, mul_div, mul_comm (1 - 2 * (k : ℚ)), mul_div_cancel_right₀ _ h]

lemma integral_step (n : ℕ) :
    (2 * ((n : ℚ) + 1) - 1) * integral (n + 1) - 2 * ((n : ℚ) + 1) * integral n =
      -(9 / 8 : ℚ) * (17 / 81 : ℚ) ^ (n + 1) := by
  have hpad : integral n =
      ∑ k ∈ range (n + 1 + 1), (n.choose k : ℚ) * (-1 : ℚ)^k * moment k := by
    rw [sum_range_succ]
    simp [integral]
  rw [hpad,integral]
  have f (q : ℚ) : (∑ k ∈ range (n+1+1), ((n+1).choose k : ℚ)*q^k) = (q+1)^(n+1) := by
    simpa [mul_comm] using (add_pow q 1 (n+1)).symm
  rw [show (17/81 : ℚ) = -1*(64/81)+1 by norm_num,← f]
  have h0 := f (-1)
  simp at h0
  rw [← zero_add (-(9/8 : ℚ) * _),← h0]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n k)
  have h : k ≤ n+1 := by simpa using hk
  push_cast [Nat.cast_sub h] at e
  rw [mul_pow]
  linear_combination -((n+1).choose k : ℚ)*(-1)^k * moment_mul k - 2*(-1)^k*moment k*e

private def boundary (n : ℕ) : ℚ := 17^(n + 1) * oddprod n

lemma oddprod_step (n : ℕ) : oddprod (n + 1) = oddprod n * (2 * (n : ℚ) + 1) := by
  rw [oddprod, prod_range_succ]
  rfl

lemma boundary_step (n : ℕ) :
    boundary (n + 1) = 17 * (2 * (n : ℚ) + 1) * boundary n := by
  unfold boundary
  rw [oddprod_step, pow_succ (17 : ℚ) (n + 1)]
  ring

lemma a_step (n : ℕ) :
    a (n + 1) = 162 * ((n : ℚ) + 1) * a n - boundary n := by
  have hpow : (81 : ℚ)^(n+1) * (17 / 81 : ℚ)^(n+1) = 17^(n+1) := by
    rw [← mul_pow]
    norm_num
  unfold a boundary
  rw [oddprod_step, pow_succ (81:ℚ) n]
  rw [pow_succ (81:ℚ) n] at hpow
  linear_combination (8/9 : ℚ) * (81^n*81) * oddprod n * integral_step n - oddprod n * hpow

end OpenMath.A094187

open OpenMath.A094187 OMA.S_oeis_a094187 in
theorem OMA.solution : type_of% @OMA.S_oeis_a094187.main := by
  rintro (_|_|j) hn <;> try omega
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
  push_cast
  have h := a_step (j+1)
  push_cast at h
  linear_combination h - 17 * (2 * (j : ℚ) + 1) * a_step j - boundary_step j
