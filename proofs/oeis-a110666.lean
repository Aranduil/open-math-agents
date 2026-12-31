import OMAStatements.S_oeis_a110666

-- Credit: @vavo. Reuse the row-zero identity from A110667.

open OMA.S_oeis_a110666
open PowerSeries

open Finset hiding mk

private def S : ℤ⟦X⟧ := mk 1

private theorem coeffS (m n : ℕ) :
    coeff m (S^(n+1)) = ((m+n).choose n : ℤ) := by
  induction n generalizing m with
  | zero => simp [S]
  | succ n ih =>
    rw [pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (S^(n+1))*coeff j S)]
    have sc (j) : coeff j S = 1 := by simp [S]
    simp only [ih, sc, mul_one]
    rw [← Nat.cast_sum, Nat.sum_range_add_choose, Nat.add_assoc]

private theorem atZero : row0 0 = 0 := by rw [row0]; simp

-- The defining triangular recursion prescribes the diagonal of R*S^n.
private theorem diagonal (n : ℕ) : coeff n (mk row0 * S^n) = (n : ℤ) := by
  cases n with
  | zero => simp [atZero]
  | succ n =>
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (mk row0)*coeff j (S^(n+1))), sum_range_succ]
    simp only [coeff_mk, coeffS, Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, mul_one]
    rw [row0, Fin.sum_univ_eq_sum_range
      (fun k => ((2*(n+1)-k-1).choose (n+1-1) : ℤ) * row0 k)]
    rw [← add_sub_assoc, sub_eq_iff_eq_add, add_comm _ ((n+1 : ℕ) : ℤ), add_right_inj]
    apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    rw [show 2*(n+1)-k-1 = n+1-k+n by omega, Nat.add_sub_cancel, mul_comm]

private theorem rowSeries :
    (1-X+X^2)^2 * mk row0 = X*(1-2*X) := by
  let D : ℤ⟦X⟧ := 1-X+X^2
  let F := D^2 * mk row0 - X*(1-2*X)
  have ds : D*S = S-X := by
    unfold D S
    linear_combination -X*mk_one_mul_one_sub_eq_one ℤ
  have vanish (n : ℕ) : coeff n (F*S^n) = 0 := by
    rcases n with _|_|n
    · simp [F, D, atZero]
    · have h : row0 1=1 := by rw [row0]; simp [atZero]
      simp [F,D,S,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_range_succ,atZero,h,coeff_X]
    -- Multiplication by D² gives the second difference of the prescribed diagonal.
    have key : F*S^(n+2) = mk row0*S^(n+2) - 2*(X*(mk row0*S^(n+1))) +
        X*(X*(mk row0*S^n)) - (X*S^(n+2) - 2*(X*(X*S^(n+2)))) := by
      unfold F
      linear_combination (D*S+S-X)*mk row0*S^n*ds
    have mid : (2*n+2).choose (n+1) = 2*(2*n+1).choose (n+1) := by
      rw [Nat.choose_succ_succ' (2*n+1) n,
        show (2*n+1).choose n = (2*n+1).choose (n+1) by apply Nat.choose_symm_of_eq_add; omega,
        ← two_mul]
    rw [key]
    simp only [map_sub, map_add, ← map_ofNat (C (R := ℤ)) 2, coeff_C_mul, coeff_succ_X_mul,
      diagonal, coeffS, show n+1+(n+1) = 2*n+2 by ring, show n+(n+1) = 2*n+1 by ring, mid]
    push_cast
    ring
  -- The diagonal determines F since S has constant term one.
  apply sub_eq_zero.mp
  change F = 0
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := vanish n
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i F * coeff j (S^n)), sum_range_succ,
      sum_eq_zero (fun k hk => by rw [ih k (mem_range.mp hk), zero_mul])] at e
    simpa [S] using e

theorem OMA.solution : type_of% @OMA.S_oeis_a110666.main := by
  intro B Cseq hB hC
  let D : ℤ⟦X⟧ := 1 - X + X ^ 2
  let U : ℤ⟦X⟧ := 1 - X
  change D * B = 1 at hB
  change D ^ 2 * Cseq = 1 + X at hC
  have hrow1 : U * PowerSeries.mk a = PowerSeries.mk row0 := by
    ext n
    cases n with
    | zero => simp [U, sub_mul, a, atZero]
    | succ n =>
      simp only [U, sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_mk, a]
      abel
  dsimp [D,U] at hrow1 hB hC
  have hT := rowSeries
  constructor
  · linear_combination -(1-X+X^2)^2*hrow1 - hT
  · have hA : PowerSeries.mk a = -(X * B) + Cseq - S := by
      apply mul_left_cancel₀ (show D^2*U ≠ 0 from fun h => by
        simpa [D,U] using congrArg (coeff 0) h)
      have e : S*(1-X) = 1 := mk_one_mul_one_sub_eq_one ℤ
      dsimp [D,U]
      linear_combination (1-X+X^2)^2*hrow1 + hT + X*(1-X+X^2)*(1-X)*hB -
        (1-X)*hC + (1-X+X^2)^2*e
    intro n hn
    have hc := congrArg (coeff n) hA
    rw [map_sub, map_add, map_neg, coeff_mk, ← pow_one X, coeff_X_pow_mul', if_pos hn] at hc
    simpa [S] using hc
