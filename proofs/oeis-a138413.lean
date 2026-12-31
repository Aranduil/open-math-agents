import OMAStatements.S_oeis_a138413

open OMA.S_oeis_a138413 PowerSeries

private lemma recF (S F : ℚ⟦X⟧) (hF : F * (3 - S) = 1 - S) (hS : S ^ 2 = 1 - 4 * X) :
    ∀ n : ℕ, 2 ≤ n → (4 * (n : ℚ) - 2 * (n : ℚ) ^ 2) * coeff n F + (24 - 26 * (n : ℚ) + 7 * (n : ℚ) ^ 2) * coeff (n - 1) F +
      (12 - 14 * (n : ℚ) + 4 * (n : ℚ) ^ 2) * coeff (n - 2) F = 0 := by
  have nC (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℚ⟦X⟧) = C (OfNat.ofNat n : ℚ) := (map_ofNat C n).symm
  have cXd (G : ℚ⟦X⟧) (k : ℕ) : coeff k (X * d⁄dX ℚ G) = coeff k G * k := by
    rcases k with _ | k; simp; rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hn2 : (2 : ℚ⟦X⟧) ≠ 0 := fun h => by simpa only [nC, constantCoeff_C, map_zero, OfNat.ofNat_ne_zero] using congrArg constantCoeff h
  have h : (4 + 2 * X) * F = 1 + 2 * X - S := mul_left_cancel₀ hn2 (by linear_combination (3 + S) * hF + (F - 1) * hS)
  have eS := congrArg (d⁄dX ℚ) hS; have eF := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at eS eF
  have hDS : (1 - 4 * X) * d⁄dX ℚ S = -2 * S := mul_left_cancel₀ hn2 (by linear_combination S * eS - 2 * d⁄dX ℚ S * hS)
  have fst : (2 - 7 * X - 4 * X ^ 2) * d⁄dX ℚ F + (5 - 2 * X) * F = 2 - 2 * X :=
    mul_left_cancel₀ hn2 (by linear_combination (1 - 4 * X) * eF + 2 * h - hDS)
  have e := congrArg (d⁄dX ℚ) fst; simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e
  have ode : (5 * X) * F + (2 * X ^ 2 - 12 * X + 4) * (X * d⁄dX ℚ F) + (4 * X ^ 2 + 7 * X - 2) * (X * d⁄dX ℚ (X * d⁄dX ℚ F)) = 2 * X := by
    simp [Derivation.leibniz]; linear_combination X * fst - X ^ 2 * e
  intro n hn
  have h' := congrArg (coeff n) ode
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  simp only [nC, sub_mul, add_mul, pow_succ, pow_zero, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, cXd, coeff_succ_X_mul, coeff_derivative, coeff_X] at h'
  simp at h'; push_cast at h' ⊢; linear_combination h'

theorem OMA.solution : type_of% @OMA.S_oeis_a138413.main := by
  intro S F hS _ hF n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
    show 2 * (k + 3) = 2 * k + 6 by ring, show 2 * (k + 2) = 2 * k + 4 by ring, show 2 * (k + 1) = 2 * k + 2 by ring]
  have h0 := recF S F hF hS (2 * k + 6) (by omega)
  have h1 := recF S F hF hS (2 * k + 5) (by omega)
  have h2 := recF S F hF hS (2 * k + 4) (by omega)
  simp only [show 2 * k + 6 - 1 = 2 * k + 5 by omega, show 2 * k + 6 - 2 = 2 * k + 4 by omega,
    show 2 * k + 5 - 1 = 2 * k + 4 by omega, show 2 * k + 5 - 2 = 2 * k + 3 by omega,
    show 2 * k + 4 - 1 = 2 * k + 3 by omega, show 2 * k + 4 - 2 = 2 * k + 2 by omega] at h0 h1 h2
  push_cast at h0 h1 h2 ⊢
  let m : ℚ := k + 3
  have key : (-12 + 26 * m - 18 * m ^ 2 + 4 * m ^ 3) * (4 * m * (2 * m - 1) * (7 * m - 13) * coeff (2 * k + 6) F +
      (-910 * m ^ 3 + 3489 * m ^ 2 - 4277 * m + 1680) * coeff (2 * k + 4) F +
      2 * (4 * m - 7) * (7 * m - 6) * (4 * m - 5) * coeff (2 * k + 2) F) = 0 := by
    linear_combination (-78 + 289 * m - 341 * m ^ 2 + 164 * m ^ 3 - 28 * m ^ 4) * h0 +
      (-312 + 1000 * m - 1150 * m ^ 2 + 560 * m ^ 3 - 98 * m ^ 4) * h1 +
      (90 - 327 * m + 439 * m ^ 2 - 258 * m ^ 3 + 56 * m ^ 4) * h2
  have hc : -12 + 26 * m - 18 * m ^ 2 + 4 * m ^ 3 ≠ 0 := by
    rw [show -12 + 26 * m - 18 * m ^ 2 + 4 * m ^ 3 = 2 * ((k : ℚ) + 2) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 3) by dsimp [m]; ring]
    positivity
  linear_combination (mul_eq_zero.mp key).resolve_left hc
