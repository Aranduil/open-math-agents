import OMAStatements.S_oeis_a386830

open PowerSeries OMA.S_oeis_a386830

-- Extract both binomial factors at once, keeping the denominator fixed.
private theorem bin (t : ℚ) (m k : ℕ) :
    coeff k ((1 + C t * X)^m) = t^k * m.choose k := by
  have e := coeff_rescale ((1+X : ℚ⟦X⟧)^m) t k
  rw [map_pow, map_add, map_one, rescale_X] at e
  rw [e, ← Polynomial.coe_one, ← Polynomial.coe_X, ← Polynomial.coe_add,
    ← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private theorem row (n : ℕ) :
    (a n : ℚ) = coeff n ((1 + 5*X) ^ (3*n+1) * (1+2*X)⁻¹) := by
  let Q : ℚ⟦X⟧ := 1+2*X
  have u : Q*Q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [Q, map_ofNat])
  have sub (k : ℕ) :
      coeff n ((C (3:ℚ)*X)^k * Q^(3*n+1-k) * ((3*n+1).choose k : ℚ⟦X⟧) * Q⁻¹) =
      if k ≤ n then 3^k * 2^(n-k) * ((3*n+1).choose k : ℚ) *
        ((3*n+1-k-1).choose (n-k) : ℚ) else 0 := by
    rw [show (C (3:ℚ)*X)^k * Q^(3*n+1-k) * ((3*n+1).choose k : ℚ⟦X⟧) * Q⁻¹ =
      C ((3:ℚ)^k * (3*n+1).choose k) *
        (X^k * (Q^(3*n+1-k) * Q⁻¹)) by
        rw [map_mul, map_pow, map_natCast, mul_pow]; ring,
      coeff_C_mul, coeff_X_pow_mul']
    split_ifs with h
    · rw [show Q^(3*n+1-k) * Q⁻¹ = Q^(3*n+1-k-1) by
            conv_lhs => enter [1,2]; rw [show 3*n+1-k = 3*n+1-k-1+1 by omega]
            rw [pow_add, pow_one, mul_assoc, u, mul_one]]
      have hq := bin 2 (3*n+1-k-1) (n-k)
      norm_num [map_ofNat] at hq
      unfold Q
      rw [hq]
      ring
    · ring
  conv_rhs =>
    rw [show (1+5*X : ℚ⟦X⟧) = C (3:ℚ) * X + Q by unfold Q; norm_num [map_ofNat]; ring,
      add_pow, Finset.sum_mul, map_sum]
    change ∑ i ∈ Finset.range (3*n+1+1),
      coeff n ((C (3:ℚ)*X)^i * Q^(3*n+1-i) * ((3*n+1).choose i : ℚ⟦X⟧) * Q⁻¹)
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n+1 ≤ 3*n+1+1))
      (by intro i _ hi; rw [sub, if_neg (by simp only [Finset.mem_range] at hi; omega)])]
  unfold a
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [sub, if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), show 3*n+1-k-1 = 3*n-k by omega]

private theorem xd (F : ℚ⟦X⟧) (k : ℕ) :
    coeff k (X * derivative ℚ F) = k * coeff k F := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 5000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386830.main := by
  intro n hn
  let z : ℚ := n
  let N := 3*(n-2)+1
  let P : ℚ⟦X⟧ := 1+5*X
  let Q : ℚ⟦X⟧ := 1+2*X
  let G := P^N * Q⁻¹
  let v (j : ℕ) := X^j * (P^(3*(2-j))*G)
  have val (j : ℕ) (hj : j ≤ 2) : coeff n (v j) = a (n-j) := by
    rw [row (n-j)]
    dsimp only [v, G]
    rw [coeff_X_pow_mul', if_pos (by omega), ← mul_assoc, ← pow_add,
      show 3*(2-j)+N = 3*(n-j)+1 by unfold N; omega]
  have u : Q*Q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [Q, map_ofNat])
  have dp : derivative ℚ P = 5 := by simp [P, Derivation.leibniz, dnum]
  have diff : derivative ℚ (P*Q*G) =
      ((N:ℚ⟦X⟧)+1)*5*Q*G := by
    rw [show P*Q*G = P^(N+1) by
      unfold G
      rw [pow_succ]
      linear_combination P^(N+1) * u]
    simp [Derivation.leibniz_pow, dp, G]
    linear_combination -((N:ℚ⟦X⟧)+1)*5*P^N*u
  -- The coefficient of X^n vanishes on the image of X d/dX - n.
  let S : ℚ⟦X⟧ :=
    C (-8*(z - 1)*(2*z - 3))*X^0 +
    C (10*z*(4*z - 1))*X^1 +
    C (75*(z^2 - 19*z + 20))*X^2 +
    C (5000*(z - 1)*(2*z - 3))*X^3 +
    C (6250*(z - 1)*(2*z - 3))*X^4
  let D : ℚ := z - 1
  have cert : C D * (
      C (16*z^2 - 24*z)*v 0 +
      C (-648*z^2 + 1242*z - 480)*v 1 +
      C (3645*z^2 - 7290*z + 3240)*v 2) =
      X * derivative ℚ (P*Q*G*S) - C z * (P*Q*G*S) := by
    rw [Derivation.leibniz, diff]
    have idx : (N:ℚ⟦X⟧) = 3*C z - 5 := by
      dsimp [N,z]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, map_natCast]
      push_cast
      ring
    rw [idx]
    simp [v, S, D, map_ofNat, Derivation.leibniz, Derivation.leibniz_pow, dnum]
    dsimp only [P, Q]
    ring
  have e := congrArg (coeff n) cert
  simp (disch := decide) only [coeff_C_mul, map_add (coeff n), val, map_sub (coeff n), xd, Nat.sub_zero] at e
  have ne : D ≠ 0 := by
    dsimp [D,z]
    apply sub_ne_zero.mpr; exact_mod_cast (show n ≠ 1 by omega)
  dsimp [z] at e
  rw [sub_self] at e
  qify
  exact (mul_eq_zero.mp e).resolve_left ne
