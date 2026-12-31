import OMAStatements.S_oeis_a177129

-- Use the prefix-list argument of A176967 with finite differences as in A176953.
open Finset PowerSeries OMA.S_oeis_a177129 in
theorem OMA.solution : type_of% @OMA.S_oeis_a177129.main := by

  have L : ∀ n, aList n = (List.range (n + 1)).map a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, ← ih]
      rcases n with _ | n
      · rfl
      simp [aList, ih]
      conv_rhs => unfold a; simp [aList, ih]
  have hrec (n : ℕ) : a (n + 2) = ∑ p ∈ Finset.range (n + 2), a p * a (n + 1 - p) + 1 := by
    show (aList (n + 2)).getD (n + 2) 0 = _
    simp [aList, L]
    exact Finset.sum_congr rfl fun p hp => by simp_all
  let A := mk a
  let F := 1 + 7*X + X*(A*A) - A
  let B := 1 - X - 2*X*(1-X)*A
  let G : ℤ⟦X⟧ := 1 - 6*X - 19*X^2 + 48*X^3 - 24*X^4
  have q : F-X*F = -X^2 := by
    ext (_|_|_|n) <;>
      simp [←map_ofNat C,-eq_intCast,F,A,hrec,show a 0 = 1 by rfl,
        show a 1 = 8 by rfl,coeff_mul _ (mk a),
        Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range] <;> ring
  have s : B*B = G := by
    unfold B G
    unfold F at q
    linear_combination 4*X*(1-X)*q
  have h : 2*G*d⁄dX ℤ B = d⁄dX ℤ G * B := by rw [←s];simp;ring
  have de : (X-6*X^2-19*X^3+48*X^4-24*X^5)*d⁄dX ℤ A+
      (1-4*X+5*X^2)*A = 1+12*X-24*X^2+12*X^3 := by
    apply mul_left_cancel₀ (show ((4 : ℤ⟦X⟧)*(1-X)) ≠ 0 from fun z => by simpa [map_ofNat] using congrArg constantCoeff z)
    simp only [B,G,map_sub,map_add,derivative_pow,Derivation.map_one_eq_zero,derivative_X,
      Derivation.leibniz,smul_eq_mul,←map_ofNat C,derivative_C] at h
    norm_num at h
    linear_combination -h
  intro n hn
  by_cases hsmall : n < 5
  · interval_cases n <;> decide +kernel
  have z := congrArg (coeff n) de
  obtain ⟨k,rfl⟩ : ∃ k, n=k+5 := ⟨n-5,by omega⟩
  simp [A,←map_ofNat C,add_mul,sub_mul,mul_assoc,coeff_X_pow_mul',coeff_derivative,
    coeff_X_pow,-eq_intCast] at z ⊢
  linear_combination z
