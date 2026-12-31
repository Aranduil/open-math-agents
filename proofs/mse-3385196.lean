import OMAStatements.S_mse_3385196
import Mathlib

open OMA.S_mse_3385196 in
theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k h
  simp only [similarity, Nat.gcd_one_left, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  have h2 : (4 * (S : ℚ) ^ 2) = k * (1 + 2 * S) := by
    rw [← h]
    field_simp
    ring
  have h3 : (4 * (S : ℤ) ^ 2) = k * (1 + 2 * S) := by exact_mod_cast h2
  have hd : (2 * (S : ℤ) + 1) ∣ 1 := by
    have h4 : (2 * (S : ℤ) + 1) ∣ 4 * (S : ℤ) ^ 2 - (2 * S + 1) * (2 * S - 1) :=
      dvd_sub (by rw [h3]; exact ⟨k, by ring⟩) (dvd_mul_right _ _)
    have h5 : 4 * (S : ℤ) ^ 2 - (2 * S + 1) * (2 * S - 1) = 1 := by ring
    rwa [h5] at h4
  have := Int.eq_one_of_dvd_one (by positivity) hd
  omega
