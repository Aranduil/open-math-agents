import OMAStatements.S_oeis_a260056
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset Nat Polynomial OMA.S_oeis_a260056

private noncomputable def altD (P : ℕ → ℤ[X]) (n : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (P (n - k)).coeff k

theorem OMA.solution : type_of% @OMA.S_oeis_a260056.main := by
  refine ⟨fun n => ?_, fun n k => ?_⟩
  · have da : ∀ P Q m, altD (fun i => P i + Q i) m = altD P m + altD Q m := fun _ _ _ => by
      simp [altD, mul_add, sum_add_distrib]
    have dx : ∀ P m, altD (fun i => P i * X) (m + 1) = -altD P m := fun P m => by
      unfold altD; rw [sum_range_succ']
      simp only [coeff_mul_X_zero, mul_zero, add_zero, coeff_mul_X, succ_sub_succ_eq_sub,
        pow_succ, mul_neg_one, neg_mul, sum_neg_distrib]
    change altD row n = _
    induction n using Nat.strong_induction_on with
    | h n ih => match n with
      | 0 | 1 | 2 => norm_num [altD, row, sum_range_succ, pow_two, add_mul, mul_add,
          coeff_mul_X, coeff_X_mul, coeff_one, coeff_X]
      | n + 3 =>
        have hs : altD row (n + 3) = altD (fun i => row (i + 1)) (n + 2) := by
          unfold altD; rw [sum_range_succ]
          simp only [Nat.sub_self, show (row 0).coeff (n + 3) = 0 by simp [row, coeff_one], mul_zero, add_zero]
          exact sum_congr rfl fun k hk => by rw [show n + 3 - k = n + 2 - k + 1 by have := mem_range.mp hk; omega]
        have hr : ∀ i, row (i + 1) = (row i + row i * X + row i * X * X) + 1 := fun i => by
          unfold row; rw [sum_range_succ']; simp only [pow_succ, pow_zero]; rw [← sum_mul]; ring
        have h1 : altD (fun _ => 1) (n + 2) = 1 := by simp [altD, coeff_one]
        rw [hs]; simp_rw [hr]; rw [da, da, da, h1, dx, dx, dx,
          ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]
        omega
  · have cd : ∀ r m, ((fwdDiff (1 : ℕ))^[r + 1] row) m = (1 + X + X ^ 2 : ℤ[X]) ^ (m + 1) * (X * (1 + X)) ^ r := fun r => by
      induction r with
      | zero => intro m; simp [fwdDiff, row, sum_range_succ]
      | succ r ih => intro m; rw [Function.iterate_succ_apply', fwdDiff, ih, ih, pow_succ (1 + X + X ^ 2), pow_succ (X * (1 + X))]; ring
    have h := congrArg (lcoeff ℤ k) (cd (k + 1) n)
    rw [fwdDiff_iter_eq_sum_shift] at h
    simp only [map_sum, lcoeff_apply, coeff_smul, nsmul_one] at h
    simp only [zsmul_eq_mul, Int.cast_id] at h
    have hr : ((1 + X + X ^ 2 : ℤ[X]) ^ (n + 1) * (X * (1 + X)) ^ (k + 1)).coeff k = 0 := by
      rw [mul_pow, mul_left_comm, coeff_X_pow_mul']; simp
    rw [hr] at h
    simp only [cast_id, add_assoc, reduceAdd] at h
    trans (-1 : ℤ) ^ (k + 2) * ∑ m ∈ range (k + 3), ((-1 : ℤ) ^ (k + 2 - m) * ((k + 2).choose m : ℤ)) * (row (n + m)).coeff k
    · rw [mul_sum]; refine sum_congr rfl fun m hm => ?_
      have hs : (-1 : ℤ) ^ (k + 2) * (-1) ^ (k + 2 - m) = (-1) ^ m := by
        rw [← pow_add, show k + 2 + (k + 2 - m) = 2 * (k + 2 - m) + m by have := mem_range.mp hm; omega,
          pow_add, pow_mul]; norm_num
      unfold T; rw [← hs]; ring
    · rw [h, mul_zero]
