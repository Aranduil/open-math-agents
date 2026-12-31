import OMAStatements.S_oeis_a056243
import Mathlib

open Polynomial Finset
open OMA.S_oeis_a056243

theorem K (m : ℕ) : 8 * a (m + 3) = 2 ^ m * (9 * m ^ 2 + 19 * m + 8) := by
  have : a (m + 3) = ((X + 1) ^ (m + 2) * (X + C 2 : ℤ[X]) ^ m).coeff 2 := by
    rw [← coeff_mul_X_pow _ m, mul_assoc, ← mul_pow, show (X + C 2) * X = (X + 1 : ℤ[X]) ^ 2 + C (-1) by simp; ring, add_pow (_ ^ 2)]
    simp only [a, T, mul_sum, finset_sum_coeff, ← pow_mul, ← C_pow, ← C_eq_natCast, ← mul_assoc, coeff_mul_C, ← pow_add, coeff_X_add_one_pow]
    apply sum_congr rfl
    grind [Nat.choose_symm_of_eq_add]
  simp only [this, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X_add_one_pow, coeff_X_add_C_pow]
  rcases m with _ | _ | k <;> qify <;> simp [Nat.cast_choose_two] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a056243.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := K m
    qify at this
    simp [zpow_sub₀, zpow_add₀]
    linarith
  ext (_ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, PowerSeries.coeff_X, -eq_intCast, ← map_ofNat PowerSeries.C] <;> grind [K, a]
