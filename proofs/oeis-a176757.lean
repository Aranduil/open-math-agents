import OMAStatements.S_oeis_a176757
import Mathlib

open PowerSeries

namespace OMA.QuadraticConvolution

open OMA.S_oeis_a176757

private theorem list_length (n : ℕ) : (aList n).length = n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih₀ ih₁ =>
    rw [aList, List.length_append, ih₁]
    rfl

private theorem list_coeff (n k : ℕ) (hk : k ≤ n) : (aList n).getD k 0 = a k := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | one => interval_cases k <;> rfl
  | more n ih₀ ih₁ =>
    by_cases he : k = n + 2
    · subst k
      rfl
    rw [aList, List.getD_append _ _ _ _ (by rw [list_length]; omega)]
    exact ih₁ (by omega)

private theorem convolution (n : ℕ) :
    a (n+2) = (∑ i ∈ Finset.range (n+2), a i * a (n+1-i)) - 2 := by
  unfold a
  rw [aList, List.getD_append_right _ _ _ _ (by rw [list_length])]
  rw [list_length, Nat.sub_self]
  simp only [List.getD_cons_zero]
  change (∑ i ∈ Finset.range (n+2), (aList (n+1)).getD i 0 *
      (aList (n+1)).getD (n+1-i) 0) - 2 = _
  apply congrArg (fun z : ℤ => z - 2)
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [list_coeff _ _ (by omega), list_coeff _ _ (by omega)]
  rfl


private def A : ℤ⟦X⟧ := PowerSeries.mk a
private def E : ℤ⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 1 else 0 * (n : ℤ) + (-2)
private theorem forcingSeries : (1-X)^1 * E = 1 - 3*X := by
  ring_nf
  ext (_|_|_|n) <;>
    simp [-eq_intCast,←map_ofNat C,coeff_X,coeff_X_pow,coeff_X_pow_mul',coeff_mul_X_pow',E] <;>
    ring

private theorem series_eq : A = (6 : ℤ⟦X⟧)*X + X*A^2 + E := by
  ext n
  rcases n with _ | (_ | n)
  · have ha : a 0 = 1 := by decide
    norm_num [A, E, ha, coeff_zero_eq_constantCoeff_apply]
  · have ha : a 1 = 5 := by decide
    have h0 : a 0 = 1 := by decide
    rw [show (6 : ℤ⟦X⟧) = C (6) by simp]
    simp only [map_add, coeff_C_mul, coeff_X, coeff_succ_X_mul, A, E, coeff_mk, ha]
    norm_num [coeff_zero_eq_constantCoeff_apply, h0]
  · have hno : n + 2 ≠ 1 := by omega
    simp only [map_add, A, E, coeff_mk]
    rw [show (6 : ℤ⟦X⟧) = C (6) by simp, coeff_C_mul, coeff_X, if_neg hno, mul_zero, zero_add,
      coeff_succ_X_mul, pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk, if_neg (by omega : n + 2 ≠ 0), Nat.cast_succ]
    convert convolution n using 1 <;> ring

private theorem differential :
    (1 - 6*X - 7*X^2 + 36*X^3 - 24*X^4) * (d⁄dX ℤ (X*A)) +
      (2*X + 12*X^2 - 42*X^3 + 24*X^4)*A = 1 + 6*X - 21*X^2 + 12*X^3 := by
  let P : ℤ⟦X⟧ := 1-X
  let B : ℤ⟦X⟧ := 1-2*X*A
  let D : ℤ⟦X⟧ := 1 - 5*X - 12*X^2 + 24*X^3
  have hAE : P*A = (1 - 3*X)+(6 : ℤ⟦X⟧)*X*P+X*P*A^2 := by
    dsimp [P]
    linear_combination (1-X)^1*series_eq + forcingSeries
  -- Complete the square, then differentiate just once.
  have hD : P^1*B^2 = D := by
    dsimp [B,D,P] at *
    linear_combination -4*X*hAE
  have hd := congrArg (fun s => d⁄dX ℤ s) hD
  have nz : (4 : ℤ⟦X⟧) ≠ 0 := by
    rw [← map_ofNat C,← map_zero C]; exact C_injective.ne (by norm_num)
  apply mul_left_cancel₀ nz
  dsimp [D,P,B] at hD hd
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,derivative_X,derivative_pow,
    derivative_one,←map_ofNat C,derivative_C] at hd ⊢
  simp only [map_ofNat] at hd ⊢
  linear_combination -(1-X)*(1-2*X*A)*hd -
    (1*(1-2*X*A)+4*(1-X)*(A+X*(d⁄dX ℤ A)))*hD

end OMA.QuadraticConvolution

open OMA.S_oeis_a176757 OMA.QuadraticConvolution in
theorem OMA.solution : type_of% @OMA.S_oeis_a176757.main := by
  rintro (_|_|_|_|m) h <;> try omega
  have ca (f : ℤ⟦X⟧) (m : ℕ) : coeff m (X * derivative ℤ f) = coeff m f * m := by
    cases m <;> simp [coeff_derivative]
  have e := congrArg (coeff (R:=ℤ) (m+4)) differential
  simp [-eq_intCast,←map_ofNat C,sub_mul,add_mul,mul_assoc,coeff_X_pow_mul',coeff_X_pow,
    coeff_X,coeff_derivative,A,ca,Nat.add_assoc] at e ⊢
  linear_combination e
