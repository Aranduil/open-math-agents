import OMAStatements.S_oeis_a078533
import Mathlib

namespace OMA.P_oeis_a078533

open PowerSeries

-- Extract coefficients in the coordinate X*A using the logarithmic residue.
lemma extract (A : ℚ⟦X⟧) (hA : constantCoeff A = 1) (c : ℚ) (n : ℕ)
    (e : A^n = 1 + C c * X * A * A^n) (m : ℕ) :
    let R := fun k (G : ℚ⟦X⟧) => coeff k ((A + X * derivative ℚ A) * A⁻¹ ^ (k+1) * G)
    R m (A^n) = c^m ∧ R m (A^(2*n)) = (m+1:ℚ)*c^m := by
  intro R
  have ha := PowerSeries.mul_inv_cancel A (by simp [hA])
  induction m with
  | zero => simp [R,hA]
  | succ d ih =>
    have step (G L : ℚ⟦X⟧) (h : G = L + C c * X * A * G) :
        R (d+1) G = R (d+1) L + c * R d G := by
      unfold R
      conv_lhs => rw [h,mul_add,map_add]
      rw [← coeff_C_mul,← coeff_succ_X_mul d]
      congr 2
      rw [pow_succ _ (d+1)]
      linear_combination (X * C c * (A + X * derivative ℚ A) * A⁻¹ ^ (d+1) * G) * ha
    have z : R (d+1) 1 = 0 := by
      unfold R
      rw [mul_one,add_mul,pow_succ' _ (d+1),← mul_assoc,ha,one_mul,mul_assoc X,
        ← pow_succ' _ (d+1),map_add,coeff_succ_X_mul]
      have h2 : derivative ℚ (A⁻¹ ^ (d+1)) =
          -C ((d:ℚ)+1) * (derivative ℚ A * A⁻¹ ^ (d+1+1)) := by
        rw [derivative_pow,derivative_inv']
        simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,map_add,map_one,map_natCast]
        ring
      have h3 := coeff_derivative (A⁻¹ ^ (d+1)) d
      rw [h2,neg_mul,map_neg,coeff_C_mul] at h3
      apply mul_left_cancel₀ (show (d:ℚ)+1 ≠ 0 by positivity)
      linarith
    have h := step (A^(2*n)) (A^n) (by rw [two_mul,pow_add]; linear_combination A^n * e)
    rw [h,step _ _ e,z,ih.1,ih.2]
    push_cast
    constructor <;> ring

lemma cancel (A : ℚ⟦X⟧) (hA : constantCoeff A = 1) (m : ℕ) :
    coeff m ((A + X * derivative ℚ A) * A⁻¹ ^ (m+1) * A^(m+1)) =
      (m+1:ℚ) * coeff m A := by
  rw [mul_assoc,← mul_pow,PowerSeries.inv_mul_cancel _ (by simp [hA]),one_pow,mul_one,map_add]
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul,coeff_derivative]; push_cast; ring

end OMA.P_oeis_a078533

open OMA.P_oeis_a078533 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a078533.main := by
  intro n hn A hA e
  rw [coeff_zero_eq_constantCoeff_apply] at hA
  have hEq : A^n = 1 + C ((n:ℚ)^2)*X*A*A^n := by
    rw [map_pow,map_natCast]
    linear_combination e
  have f := extract _ hA _ _ hEq
  constructor
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h := (f m).1
    simp only [Nat.succ_eq_add_one,cancel A hA] at h
    rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
    apply mul_left_cancel₀ (show (m:ℚ)+1 ≠ 0 by positivity)
    rw [h,← pow_mul,Nat.cast_succ,← pow_succ',show 2*(m+1)-3+1=2*m by omega]
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2*n ≠ 0)
    have h := (f m).2
    simp only [hm,Nat.succ_eq_add_one,cancel A hA] at h
    rw [hm,Nat.succ_eq_add_one,Nat.add_sub_cancel,show 4*n-2=2*m by omega,pow_mul]
    exact mul_left_cancel₀ (by positivity : (m:ℚ)+1 ≠ 0) h
