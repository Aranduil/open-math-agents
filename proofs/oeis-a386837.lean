import OMAStatements.S_oeis_a386837

open PowerSeries OMA.S_oeis_a386837

-- Extract both binomial factors at once, keeping the denominator fixed.
private theorem bin (t : ℚ) (m k : ℕ) :
    coeff k ((1 + C t * X)^m) = t^k * m.choose k := by
  have e := coeff_rescale ((1+X : ℚ⟦X⟧)^m) t k
  rw [map_pow, map_add, map_one, rescale_X] at e
  rw [e, ← Polynomial.coe_one, ← Polynomial.coe_X, ← Polynomial.coe_add,
    ← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private theorem row (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = coeff n ((1 + 2*X) ^ (4*n+2) * ((1+X)⁻¹)^3) := by
  let Q : ℚ⟦X⟧ := 1+X
  have u : Q*Q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [Q])
  have sub (k : ℕ) :
      coeff n ((C (1:ℚ)*X)^k * Q^(4*n+2-k) * ((4*n+2).choose k : ℚ⟦X⟧) * (Q⁻¹)^3) =
      if k ≤ n then 1^k * 1^(n-k) * ((4*n+2).choose k : ℚ) *
        ((4*n+2-k-3).choose (n-k) : ℚ) else 0 := by
    rw [show (C (1:ℚ)*X)^k * Q^(4*n+2-k) * ((4*n+2).choose k : ℚ⟦X⟧) * (Q⁻¹)^3 =
      C ((1:ℚ)^k * (4*n+2).choose k) *
        (X^k * (Q^(4*n+2-k) * (Q⁻¹)^3)) by
        rw [map_mul, map_pow, map_natCast, mul_pow]; ring,
      coeff_C_mul, coeff_X_pow_mul']
    split_ifs with h
    · rw [show Q^(4*n+2-k) * (Q⁻¹)^3 = Q^(4*n+2-k-3) by
            conv_lhs => enter [1,2]; rw [show 4*n+2-k = 4*n+2-k-3+3 by omega]
            rw [pow_add, mul_assoc, ← mul_pow, u, one_pow, mul_one]]
      have hq := bin 1 (4*n+2-k-3) (n-k)
      norm_num [map_ofNat] at hq
      unfold Q
      rw [hq]
      ring
    · ring
  conv_rhs =>
    rw [show (1+2*X : ℚ⟦X⟧) = C (1:ℚ) * X + Q by unfold Q; norm_num [map_ofNat]; ring,
      add_pow, Finset.sum_mul, map_sum]
    change ∑ i ∈ Finset.range (4*n+2+1),
      coeff n ((C (1:ℚ)*X)^i * Q^(4*n+2-i) * ((4*n+2).choose i : ℚ⟦X⟧) * (Q⁻¹)^3)
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n+1 ≤ 4*n+2+1))
      (by intro i _ hi; rw [sub, if_neg (by simp only [Finset.mem_range] at hi; omega)])]
  unfold a
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [sub, if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), show 4*n+2-k-3 = 4*n-k-1 by omega]
  simp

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
theorem OMA.solution : type_of% @OMA.S_oeis_a386837.main := by
  intro n hn
  by_cases h3 : n = 3
  · subst n; decide +kernel
  let z : ℚ := n
  let N := 4*(n-3)+2
  let P : ℚ⟦X⟧ := 1+2*X
  let Q : ℚ⟦X⟧ := 1+X
  let G := P^N * (Q⁻¹)^3
  let v (j : ℕ) := X^j * (P^(4*(3-j))*G)
  have val (j : ℕ) (hj : j ≤ 3) : coeff n (v j) = a (n-j) := by
    rw [row (n-j) (by omega)]
    dsimp only [v, G]
    rw [coeff_X_pow_mul', if_pos (by omega), ← mul_assoc, ← pow_add,
      show 4*(3-j)+N = 4*(n-j)+2 by unfold N; omega]
  have u : Q*Q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [Q])
  have dp : derivative ℚ P = 2 := by simp [P, Derivation.leibniz, dnum]
  have dq : derivative ℚ Q = 1 := by simp [Q]
  have diff : derivative ℚ (P*Q*G) =
      (((N:ℚ⟦X⟧)+1)*2*Q - 2*P)*G := by
    rw [show P*Q*G = P^(N+1) * (Q⁻¹)^2 by
      unfold G
      rw [pow_succ]
      linear_combination P^(N+1) * (Q⁻¹)^2 * u]
    simp [Derivation.leibniz, Derivation.leibniz_pow, dp, dq, derivative_inv', G]
    linear_combination -((N:ℚ⟦X⟧)+1)*2*P^N*(Q⁻¹)^2*u
  -- The coefficient of X^n vanishes on the image of X d/dX - n.
  let S : ℚ⟦X⟧ :=
    C (-3*(z - 2)*(z - 1)*(3*z - 2)*(3*z - 1)*(21719*z - 23881))*X^0 +
    C (-4*(z - 2)*(8238155*z^4 - 58411966*z^3 + 161279671*z^2 - 188078072*z + 77024100))*X^1 +
    C (-8*(11431885*z^5 - 100750734*z^4 + 367413113*z^3 - 678867960*z^2 + 627064776*z - 226602408))*X^2 +
    C (16*(57708161*z^5 - 493207059*z^4 + 1710758773*z^3 - 2901041391*z^2 + 2325836796*z - 699263988))*X^3 +
    C (32*(123821719*z^5 - 1061335688*z^4 + 3735428290*z^3 - 6482003464*z^2 + 5372010793*z - 1686819030))*X^4 +
    C (32*(256447295*z^5 - 2030198211*z^4 + 6736304827*z^3 - 11281928901*z^2 + 9190359462*z - 2869168392))*X^5 +
    C (64*(z - 2)*(145928233*z^4 - 691808681*z^3 + 1451246249*z^2 - 1409878519*z + 503630622))*X^6 +
    C (384*(z - 2)*(20599809*z^4 - 72780503*z^3 + 109252921*z^2 - 82585949*z + 25435890))*X^7 +
    C (512*z*(z - 2)*(21719*z - 23881)*(445*z^2 - 765*z + 326))*X^8 +
    C (3072*z*(z - 2)*(z - 1)*(31*z - 22)*(21719*z - 23881))*X^9 +
    C (6144*z*(z - 2)*(z - 1)*(3*z - 2)*(21719*z - 23881))*X^10
  let D : ℚ := (z - 2)*(z - 1)
  have cert : C D * (
      C (586413*z^4 - 1231200*z^3 + 775101*z^2 - 143286*z)*v 0 +
      C (15946643*z^4 - 186214804*z^3 + 598016755*z^2 - 732654974*z + 305230680)*v 1 +
      C (-486785818*z^4 + 4173881918*z^3 - 13213813986*z^2 + 17666672178*z - 8311662708)*v 2 +
      C (-502146048*z^4 + 3325025792*z^3 - 8087800256*z^2 + 8562823968*z - 3326533056)*v 3) =
      X * derivative ℚ (P*Q*G*S) - C z * (P*Q*G*S) := by
    rw [Derivation.leibniz, diff]
    have idx : (N:ℚ⟦X⟧) = 4*C z - 10 := by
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
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> norm_cast <;> omega
  dsimp [z] at e
  rw [sub_self] at e
  qify
  exact (mul_eq_zero.mp e).resolve_left ne
