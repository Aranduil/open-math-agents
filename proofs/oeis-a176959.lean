import OMAStatements.S_oeis_a176959

open OMA.S_oeis_a176959 PowerSeries

private lemma plen : ∀ n : ℕ, (aList n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [aList, plen (n + 1)]

private lemma pcoef (n i : ℕ) (hi : i ≤ n) : (aList n).getD i 0 = a i := by
  induction n with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ n ih =>
    rcases hi.lt_or_eq with hs | rfl
    · rcases n with _ | n
      · obtain rfl : i = 0 := by omega
        rfl
      · simp_all [aList, plen]
    · rfl

private noncomputable abbrev Xz : ℤ⟦X⟧ := X
private noncomputable def A : ℤ⟦X⟧ := mk a
private noncomputable def T : ℤ⟦X⟧ := mk fun n => -1 * n + -1
private noncomputable def P : ℤ⟦X⟧ := C 1 * Xz ^ 1 + C (-7) * Xz ^ 2 + C 19 * Xz ^ 3 + C (-21) * Xz ^ 4 + C 12 * Xz ^ 5 + C (-4) * Xz ^ 6
private noncomputable def Q : ℤ⟦X⟧ := C 1 * Xz ^ 0 + C (-5) * Xz ^ 1 + C 9 * Xz ^ 2 + C (-9) * Xz ^ 3
private noncomputable def R : ℤ⟦X⟧ := C 1 * Xz ^ 0 + C (-5) * Xz ^ 1 + C 6 * Xz ^ 2 + C (-6) * Xz ^ 3 + C 2 * Xz ^ 4

private lemma diff : P * d⁄dX ℤ A + Q * A = R := by
  have conv (n : ℕ) : a (n + 2) = ∑ p ∈ Finset.range (n + 2), a p * a (n + 1 - p) + (-1 * n + -1) := by
    rw [a, aList]
    simp only [List.getD_append_right, plen, le_refl, Nat.sub_self, List.getD_cons_zero]
    rw [Finset.sum_congr rfl fun p hp => by rw [pcoef _ _ (by simp at hp; omega), pcoef (n + 1) (n + 1 - p) (by omega)]]; ring
  have hA : A = 1 + C (-1) * Xz + Xz * A ^ 2 + Xz ^ 2 * T := by
    ext (_ | _ | n)
    · simp [A, Xz, a, aList]
    · simp [coeff_X_pow_mul', coeff_succ_X_mul, A, a, aList] <;> rfl
    · simp only [map_add, coeff_C_mul, coeff_X, coeff_one, coeff_succ_X_mul, coeff_X_pow_mul', A, T, coeff_mk, Xz]
      simp [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j)]
      linear_combination conv n
  have hT : (1 - Xz) ^ 2 * T = C (-1) + C 0 * Xz := by
    rw [show (1 - Xz) ^ 2 * T = T - C 2 * (Xz * T) + Xz ^ 2 * T by rw [map_ofNat]; ring]
    ext (_ | _ | n) <;> simp only [T, map_add, map_sub, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_zero_X_mul, coeff_mk] <;> norm_num <;> ring
  let B : ℤ⟦X⟧ := (1 - Xz) - C 2 * Xz * (1 - Xz) * A
  let G : ℤ⟦X⟧ := C 1 + C (-6) * Xz ^ 1 + C 13 * Xz ^ 2 + C (-8) * Xz ^ 3 + C 4 * Xz ^ 4
  have sqR : B ^ 2 = G := by
    simp only [B, G, map_zero, map_one, map_neg, map_ofNat] at hA hT ⊢
    linear_combination (-4 * Xz * (1 - Xz) ^ 2) * hA + (-4 * Xz ^ 3) * hT
  have dmul (f g : ℤ⟦X⟧) : d⁄dX ℤ (f * g) = f * d⁄dX ℤ g + g * d⁄dX ℤ f := by
    simpa only [smul_eq_mul] using (PowerSeries.derivative ℤ).leibniz f g
  have h := congrArg (d⁄dX ℤ) sqR
  rw [derivative_pow,
    show d⁄dX ℤ B = -1 - 2 * (1 - 2 * Xz) * A - 2 * Xz * (1 - Xz) * d⁄dX ℤ A by
      simp only [B, map_sub, Derivation.map_one_eq_zero, derivative_X, dmul, derivative_C]; simp only [map_ofNat]; ring,
    show d⁄dX ℤ G = -6 + 26 * Xz - 24 * Xz ^ 2 + 16 * Xz ^ 3 by
      simp only [G, map_add, derivative_X, dmul, derivative_C, derivative_pow]; norm_num; ring] at h
  apply mul_left_cancel₀ (show (4 : ℤ⟦X⟧) ≠ 0 from fun h => by simpa [map_ofNat] using congrArg constantCoeff h)
  simp only [P, Q, R, B, G, map_one, map_neg, map_ofNat, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h sqR ⊢
  linear_combination (-(1 - Xz - 2 * Xz * (1 - Xz) * A)) * h + 2 * (-1 - 2 * (1 - 2 * Xz) * A - 2 * Xz * (1 - Xz) * d⁄dX ℤ A) * sqR

theorem OMA.solution : type_of% @OMA.S_oeis_a176959.main := by
  intro n hn
  by_cases hs : n < 6
  · interval_cases n <;> decide +kernel
  have h := congrArg (coeff n) diff
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  simp only [P, Q, R, add_mul, mul_assoc, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, A, coeff_mk] at h
  simp [coeff_X] at h ⊢; linear_combination h
