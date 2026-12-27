import OMAStatements.S_oeis_a082758

/-! Proof. Both sides satisfy the same order-2 P-recurrence
`n(2n-1)(4n-5) x(n) = (4n-3)(20n²-30n+7) x(n-1) - 9(n-1)(2n-3)(4n-1) x(n-2)`
and agree at n = 0, 1. By reflection the left side is the central coefficient
of (1+X+X²)^(2n). For each side, we exhibit a series G for which the desired
relation is the coefficient of degree k in XG' - kG. -/

namespace OMA.S_oeis_a082758

private def A (n : ℤ) := (n+2)*(2*n+3)*(4*n+3)
private def B (n : ℤ) := (4*n+5)*(20*(n+2)^2-30*(n+2)+7)
private def D (n : ℤ) := 9*(n+1)*(2*n+1)*(4*n+7)

section U
open Polynomial Finset

noncomputable def P : ℤ[X] := 1 + X + X^2
noncomputable def T (m k : ℕ) : ℤ := (P^m).coeff k

lemma natDeg_pow (n : ℕ) : (P^n).natDegree ≤ 2*n := by
  have : P.natDegree ≤ 2 := by unfold P; compute_degree
  calc (P^n).natDegree ≤ n * P.natDegree := natDegree_pow_le
    _ ≤ n * 2 := Nat.mul_le_mul_left n this
    _ = 2 * n := by ring

lemma reflP (n : ℕ) : reflect (2*n) (P^n) = P^n := by
  have hr : reflect 2 P = P := by
    ext i
    rw [coeff_reflect]
    rcases i with _ | _ | _ | i
    · rw [revAt_le (by norm_num)]; simp [P, coeff_X, coeff_one, coeff_X_pow]
    · rw [revAt_le (by norm_num)]
    · rw [revAt_le (by norm_num)]; simp [P, coeff_X, coeff_one, coeff_X_pow]
    · rw [revAt_eq_self_of_lt (by omega)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show 2*(n+1) = 2*n + 2 by ring, reflect_mul _ _ (natDeg_pow n) (by unfold P; compute_degree),
      ih, hr]

lemma sym (n k : ℕ) (hk : k ≤ 2*n) : T n k = T n (2*n - k) := by
  unfold T
  conv_lhs => rw [← reflP n]
  rw [coeff_reflect, revAt_le hk]

lemma aU (n : ℕ) : a n = T (2*n) (2*n) := by
  unfold T
  rw [show 2*n = n + n by ring, pow_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (P^n).coeff i * (P^n).coeff j) (n+n)]
  unfold a
  rw [show 2*n = n + n by ring]
  refine sum_congr rfl (fun k hk => ?_)
  simp at hk
  have := sym n k (by omega)
  unfold T at this
  rw [show n + n = 2 * n by ring, ← this, sq]; rfl

private noncomputable def U (n : ℤ) : ℤ[X] :=
  C (8*n^2+18*n+9) * (X^6-1) + C (32*n^2+76*n+39) * (X^5-X) +
  C (8*n^2+10*n-3) * (X^4-X^2)

private lemma recU (n : ℕ) :
    A n * a (n+2) - B n * a (n+1) + D n * a n = 0 := by
  let G := U n * P^(2*n+1)
  have cert : X * derivative G - C (2*(n:ℤ)+4) * G =
      C 2 * (C (A n) * P^(2*n+4) - C (B n) * (X^2 * P^(2*n+2)) +
        C (D n) * (X^4 * P^(2*n))) := by
    unfold G
    rw [derivative_mul, derivative_pow_succ]
    unfold U P A B D
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      derivative_pow, derivative_one, Nat.cast_ofNat, Nat.cast_mul, pow_add]
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_natCast, map_pow]
    ring
  have e := congrArg (fun q : ℤ[X] => q.coeff (2*n+4)) cert
  rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul, coeff_C_mul, coeff_add, coeff_sub,
    coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul _ 2 (2*n+2), coeff_X_pow_mul] at e
  push_cast at e
  rw [aU,aU,aU,show 2*(n+2)=2*n+4 by omega, show 2*(n+1)=2*n+2 by omega]
  unfold T
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination -e

end U

section D
open PowerSeries

noncomputable def Cf (m k : ℕ) : ℤ := coeff k (F ^ m)

lemma hI : (1 - X : ℤ⟦X⟧) ^ 2 * invOfUnit ((1 - X) ^ 2) 1 = 1 :=
  mul_invOfUnit _ _ (by simp)

lemma hQ (m : ℕ) : (1 - X : ℤ⟦X⟧) ^ 2 * F ^ (m+1) = (1 + X + X ^ 3 + X ^ 4) * F ^ m := by
  rw [pow_succ]; unfold F
  linear_combination ((1 + X + X ^ 3 + X ^ 4) * ((1 + X + X ^ 3 + X ^ 4) * invOfUnit ((1 - X) ^ 2) 1) ^ m) * hI

lemma hdI : (1 - X : ℤ⟦X⟧) * d⁄dX ℤ (invOfUnit ((1 - X) ^ 2) 1) = 2 * invOfUnit ((1 - X) ^ 2) 1 := by
  have h := congrArg (d⁄dX ℤ) hI
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, derivative_X, Derivation.map_one_eq_zero,
    smul_eq_mul, nsmul_eq_mul] at h
  push_cast at h
  linear_combination (-(1 - X) * d⁄dX ℤ (invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1)
    + 2 * invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1) * hI + ((1 - X) * invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1) * h

lemma hF' : (1 - X : ℤ⟦X⟧) * (1 + X + X ^ 3 + X ^ 4) * d⁄dX ℤ F =
    ((1 + 3 * X ^ 2 + 4 * X ^ 3) * (1 - X) + 2 * (1 + X + X ^ 3 + X ^ 4)) * F := by
  unfold F
  set I := invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, derivative_X, Derivation.map_one_eq_zero,
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  linear_combination ((1 + X + X ^ 3 + X ^ 4) ^ 2) * hdI

lemma hD (m : ℕ) : (1 - X ^ 2 + X ^ 3 - X ^ 5 : ℤ⟦X⟧) * d⁄dX ℤ (F ^ m) =
    (m : ℤ⟦X⟧) * ((3 + X + 3 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4) * F ^ m) := by
  rcases m with _ | m
  · simp
  · rw [Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    linear_combination ((m + 1 : ℤ⟦X⟧) * F ^ m) * hF'

private noncomputable def V (n : ℤ) : ℤ⟦X⟧ :=
  C (-8*n^2-18*n-9) * (1+X^4) + C (32*n^2+88*n+54) * (X+X^3) +
  C (-16*n^2-52*n-42) * X^2

set_option maxHeartbeats 600000 in
private lemma recD (n : ℕ) :
    A n * Cf (n+2) (n+2) - B n * Cf (n+1) (n+1) + D n * Cf n n = 0 := by
  let S : ℤ⟦X⟧ := 1-X
  let L : ℤ⟦X⟧ := 1+X^3
  let H := V n * L * F^n
  let G := S * invOfUnit ((1-X)^2) 1 ^ 2 * H
  have clearG : S^3 * G = H := by
    have hi : S^2 * invOfUnit ((1-X)^2) 1 = 1 := hI
    rw [show S^3 * G = (S^2 * invOfUnit ((1-X)^2) 1)^2 * H by unfold G; ring, hi]
    simp
  have diff : S^4 * d⁄dX ℤ G = S * d⁄dX ℤ H + 3*H := by
    have d := congrArg (d⁄dX ℤ) clearG
    simp [S, Derivation.leibniz] at d
    linear_combination (norm := (unfold S; ring)) S*d + 3*clearG
  have slope : S * L * d⁄dX ℤ (F^n) =
      (n : ℤ⟦X⟧) * (3 - 2*X + 5*X^2 - 2*X^3) * F^n := by
    apply mul_left_cancel₀ (show (1+X : ℤ⟦X⟧) ≠ 0 from
      fun e => by simpa using congrArg constantCoeff e)
    unfold S L
    linear_combination hD n
  have cert : X * d⁄dX ℤ G - C ((n:ℤ)+2) * G =
      C (A n) * F^(n+2) - C (B n) * (X * F^(n+1)) + C (D n) * (X^2 * F^n) := by
    apply mul_left_cancel₀ (show S^4 ≠ 0 from pow_ne_zero _
      (fun e => by simpa [S] using congrArg constantCoeff e))
    linear_combination (norm := (unfold H S L V A B D
                                 simp only [Derivation.leibniz, Derivation.leibniz_pow,
                                   smul_eq_mul, nsmul_eq_mul, map_add, derivative_X, derivative_C,
                                   Derivation.map_one_eq_zero]
                                 simp only [map_add, map_mul, map_sub, map_neg, map_ofNat, map_natCast, map_pow, map_one, Nat.cast_ofNat]
                                 ring))
      X*diff - C ((n:ℤ)+2)*S*clearG + X*V n*slope -
      C (A n) * (S^2*hQ (n+1) + (1+X+X^3+X^4)*hQ n) +
      C (B n) * X*S^2*hQ n
  have e := congrArg (coeff (n+2)) cert
  rw [map_sub, coeff_succ_X_mul, coeff_derivative, coeff_C_mul, map_add, map_sub,
    coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul] at e
  push_cast at e
  unfold Cf
  linear_combination -e

theorem solution_main : ∀ n : ℕ, a n = coeff n (F^n) := by
  intro n
  change a n = Cf n n
  induction n using Nat.twoStepInduction with
  | zero => simp [a, Cf]
  | one =>
    have h := hQ 0
    simp only [pow_zero, mul_one, sub_sq, one_pow] at h
    have h0 := congrArg (coeff 0) h
    have h1 := congrArg (coeff 1) h
    simp [-eq_intCast, ← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_X, coeff_X_pow_mul'] at h0 h1
    norm_num [a, Cf, Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_one]
    linarith
  | more n u v =>
    have e := recU n
    rw [u,v] at e
    apply mul_left_cancel₀ (show A n ≠ 0 by unfold A; positivity)
    linear_combination e - recD n
end D
end OMA.S_oeis_a082758

theorem OMA.solution : type_of% @OMA.S_oeis_a082758.main := OMA.S_oeis_a082758.solution_main
