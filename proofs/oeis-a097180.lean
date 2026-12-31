import OMAStatements.S_oeis_a097180
import Mathlib

/-! With `θ f = (1 - 8X) f'`, `T ^ 4 = 1 - 8X` gives `θ T = -2T`, so `θ (T ^ j) = -2j T ^ j`.
Clearing `T ^ 3 (1 + T)` turns the equation for `G` into `4 (1 - 8X) X G = T - T² + T³ - T⁴`,
and `(θ - 2)(θ - 4)(θ - 6) (X G) = 12` follows; its coefficients are the recurrence. -/

open PowerSeries

namespace OMA.A097180

theorem step {A B : ℚ⟦X⟧} (c : ℚ⟦X⟧) (h : 4 * (1 - 8 * X) * A = B) :
    4 * (1 - 8 * X) * ((1 - 8 * X) * (d⁄dX ℚ) A - c * A) = (1 - 8 * X) * (d⁄dX ℚ) B + (8 - c) * B := by
  have h' := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, ← map_ofNat C] at h'
  simp only [map_ofNat] at h'
  linear_combination (1 - 8 * X) * h' + (8 - c) * h

end OMA.A097180

open OMA.A097180 in
theorem OMA.solution : type_of% @OMA.S_oeis_a097180.main := by
  intro T G hT h0 hG _ n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hd := congrArg (d⁄dX ℚ) hT
  simp [Derivation.leibniz, ← map_ofNat C] at hd
  simp only [map_ofNat] at hd
  have hθ : (1 - 8 * X) * (d⁄dX ℚ) T = -2 * T := by
    apply mul_left_cancel₀ (show (4 : ℚ⟦X⟧) ≠ 0 by simp [← map_ofNat C])
    linear_combination (-(4 * (d⁄dX ℚ) T)) * hT + T * hd
  have hkey : 4 * (1 - 8 * X) * (X * G) = T - T ^ 2 + T ^ 3 - T ^ 4 := by
    apply mul_right_cancel₀ (b := T ^ 3 * (1 + T)) (fun hz => by
      rw [coeff_zero_eq_constantCoeff_apply] at h0
      simpa [h0] using congrArg constantCoeff hz)
    linear_combination (4 * (1 - 8 * X) * X) * hG +
      (4 * (1 - 8 * X) * X * G - (1 - T ^ 4 - (1 - 8 * X))) * hT
  have e1 : 4 * (1 - 8 * X) * ((1 - 8 * X) * (d⁄dX ℚ) (X * G) - 6 * (X * G)) =
      2 * T ^ 2 - 4 * T ^ 3 + 6 * T ^ 4 := by
    rw [step 6 hkey]
    simp [← map_ofNat C]
    simp only [map_ofNat]
    linear_combination (1 - 2 * T + 3 * T ^ 2 - 4 * T ^ 3) * hθ
  set P1 := (1 - 8 * X) * (d⁄dX ℚ) (X * G) - 6 * (X * G) with hP1
  have e2 : 4 * (1 - 8 * X) * ((1 - 8 * X) * (d⁄dX ℚ) P1 - 4 * P1) = 8 * T ^ 3 - 24 * T ^ 4 := by
    rw [step 4 e1]
    simp [Derivation.leibniz, ← map_ofNat C]
    simp only [map_ofNat]
    linear_combination (4 * T - 12 * T ^ 2 + 24 * T ^ 3) * hθ
  set P2 := (1 - 8 * X) * (d⁄dX ℚ) P1 - 4 * P1 with hP2
  have e3 : 4 * (1 - 8 * X) * ((1 - 8 * X) * (d⁄dX ℚ) P2 - 2 * P2) = 48 * T ^ 4 := by
    rw [step 2 e2]
    simp [Derivation.leibniz, ← map_ofNat C]
    simp only [map_ofNat]
    linear_combination (24 * T ^ 2 - 96 * T ^ 3) * hθ
  have hP : 4 * ((1 - 8 * X) * (d⁄dX ℚ) P2 - 2 * P2) = 48 := by
    apply mul_left_cancel₀ (show (1 - 8 * X : ℚ⟦X⟧) ≠ 0 from
      fun hz => by simpa using congrArg constantCoeff hz)
    linear_combination e3 + 48 * hT
  apply_fun coeff (k + 1) at hP
  simp [P2, P1, ← map_ofNat C, sub_mul, mul_assoc, coeff_derivative,
    -Derivation.leibniz] at hP ⊢
  linear_combination hP
