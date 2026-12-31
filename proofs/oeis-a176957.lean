import OMAStatements.S_oeis_a176957

namespace QuadraticA176957
open OMA.S_oeis_a176957 PowerSeries

private lemma prefixLength : ∀ n : ℕ, (aList n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [aList, prefixLength (n + 1)]

private lemma prefixCoeff (n i : ℕ) (hi : i ≤ n) : (aList n).getD i 0 = a i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases hi.lt_or_eq with hs | rfl
    · rcases n with _ | n
      · obtain rfl : i = 0 := by omega
        rfl
      · simp_all [aList, prefixLength]
    · rfl

private lemma convRec (n : ℕ) : a (n + 2) = ∑ p ∈ Finset.range (n + 2), a p * a (n + 1 - p) - ((n : ℤ) + 2) - 1 := by
  rw [a, aList]
  simp only [List.getD_append_right, prefixLength, le_refl, Nat.sub_self, List.getD_cons_zero, add_left_inj, sub_left_inj]
  exact Finset.sum_congr rfl fun p hp => by rw [prefixCoeff _ _ (by simp at hp; omega), prefixCoeff _ _ (by omega)]

private noncomputable def A : ℤ⟦X⟧ := mk a
private noncomputable def B : ℤ⟦X⟧ := (1 - X) - C 2 * X * (1 - X) * A
private noncomputable def G : ℤ⟦X⟧ := C 1 + C (-6) * X ^ 1 + C (-3) * X ^ 2 + C 32 * X ^ 3 + C (-20) * X ^ 4
private noncomputable def P : ℤ⟦X⟧ := C 1 * X ^ 1 + C (-7) * X ^ 2 + C 3 * X ^ 3 + C 35 * X ^ 4 + C (-52) * X ^ 5 + C 20 * X ^ 6
private noncomputable def Q : ℤ⟦X⟧ := C 1 * X ^ 0 + C (-5) * X ^ 1 + C 9 * X ^ 2 + C (-13) * X ^ 3 + C 4 * X ^ 4
private noncomputable def R : ℤ⟦X⟧ := C 1 * X ^ 0 + C 3 * X ^ 1 + C (-24) * X ^ 2 + C 28 * X ^ 3 + C (-10) * X ^ 4

private lemma dMul (f g : ℤ⟦X⟧) : d⁄dX ℤ (f * g) = f * d⁄dX ℤ g + g * d⁄dX ℤ f := by
  simpa only [smul_eq_mul] using (PowerSeries.derivative ℤ).leibniz f g

theorem sol : type_of% @OMA.S_oeis_a176957.main := fun n hn => by
  by_cases hsmall : n < 6
  · interval_cases n <;> decide +kernel
  have hAq : A = 1 + C 3 * X + X * A ^ 2 + X ^ 2 * (C (-1) * mk 1 ^ 2 + C (-2) * mk 1) := by
    ext k; rcases k with _ | _ | k
    · simp [A, a, aList]
    · simp [coeff_X_pow_mul', coeff_succ_X_mul, A, a, aList] <;> rfl
    · simp only [map_add, coeff_C_mul, coeff_X, coeff_one, coeff_succ_X_mul, coeff_X_pow_mul', A, coeff_mk]
      simp [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j)]
      linear_combination convRec k
  have hsq : B ^ 2 = G := by
    simp only [B, G, map_one, map_neg, map_ofNat] at hAq ⊢
    linear_combination (-4 * X * (1 - X) ^ 2) * hAq +
      (-4 * X ^ 3 * (-1 * (mk 1 * (1 - X) + 1) + -2 * (1 - X))) * mk_one_mul_one_sub_eq_one ℤ
  have hdB : d⁄dX ℤ B = -1 - 2 * (1 - 2 * X) * A - 2 * X * (1 - X) * d⁄dX ℤ A := by
    simp only [B, map_sub, Derivation.map_one_eq_zero, derivative_X, dMul, derivative_C]
    simp only [map_ofNat]; ring
  have hdG : d⁄dX ℤ G = (-6 : ℤ⟦X⟧) + (-6 : ℤ⟦X⟧) * X ^ 1 + (96 : ℤ⟦X⟧) * X ^ 2 + (-80 : ℤ⟦X⟧) * X ^ 3 := by
    simp only [G, map_add, derivative_X, dMul, derivative_C, derivative_pow]; norm_num; ring
  have hdiff : P * d⁄dX ℤ A + Q * A = R := by
    have h := congrArg (d⁄dX ℤ) hsq; rw [derivative_pow, hdB, hdG] at h
    apply mul_left_cancel₀ (show (4 : ℤ⟦X⟧) ≠ 0 from fun h => by simpa [map_ofNat] using congrArg constantCoeff h)
    simp only [P, Q, R, B, G, map_one, map_neg, map_ofNat, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h hsq ⊢
    linear_combination (-(1 - X - 2 * X * (1 - X) * A)) * h + 2 * (-1 - 2 * (1 - 2 * X) * A - 2 * X * (1 - X) * d⁄dX ℤ A) * hsq
  have h := congrArg (coeff n) hdiff
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  simp only [P, Q, R, add_mul, mul_assoc, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, A, coeff_mk] at h
  simp [coeff_X] at h ⊢; linear_combination h

end QuadraticA176957

theorem OMA.solution : type_of% @OMA.S_oeis_a176957.main := QuadraticA176957.sol
