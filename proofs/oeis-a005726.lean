import OMAStatements.S_oeis_a005726

/-! Proof. `a n` is the coefficient of `y^(2n+1)` in `P^n`, `P = 1+y+y²+y³ = (1+y)(1+y²)`.
The coefficient of degree 2n+1 in XG' - (2n+1)G vanishes for every G.
Taking G = R(n) P^(n-2) with the degree-six polynomial below gives the
recurrence in one coefficient extraction, including the boundary case n=4. -/

namespace OMA.S_oeis_a005726
open Polynomial Finset

noncomputable def P : ℤ[X] := 1 + X + X^2 + X^3
noncomputable def T (m k : ℕ) : ℤ := (P^m).coeff k

lemma aT (n : ℕ) : a n = T n (2*n+1) := by
  have hP : P^n = (1+X)^n * ∑ k ∈ range (n+1), (n.choose k : ℤ[X]) * X^(2*k) := by
    rw [show P = (1+X : ℤ[X])*(X^2+1) by unfold P; ring, mul_pow, add_pow (X^2 : ℤ[X]) 1 n]
    congr 1; exact Finset.sum_congr rfl (fun k _ => by rw [one_pow, mul_one, ← pow_mul]; ring)
  unfold T a
  rw [hP, mul_sum]
  simp only [finsetSum_coeff]
  have : ∀ k ∈ range (n+1), ((1+X)^n * ((n.choose k : ℤ[X]) * X^(2*k))).coeff (2*n+1)
      = ((n.choose (n-k) * n.choose (2*(n-k)+1) : ℕ) : ℤ) := by
    intro k hk
    have hk : k ≤ n := by simp at hk; omega
    rw [← C_eq_natCast, show (1+X)^n * (C (n.choose k : ℤ) * X^(2*k)) = C (n.choose k : ℤ) * ((1+X)^n * X^(2*k)) by ring,
      coeff_C_mul, coeff_mul_X_pow', if_pos (by omega), coeff_one_add_X_pow, Nat.choose_symm hk,
      show 2*n+1-2*k = 2*(n-k)+1 by omega]
    push_cast; ring
  have hr := sum_range_reflect (fun j => ((n.choose j * n.choose (2*j+1) : ℕ) : ℤ)) (n+1)
  simp only [Nat.add_sub_cancel] at hr
  rw [sum_congr rfl this, hr]
  apply sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x _ hx
    simp at hx
    rw [Nat.choose_eq_zero_of_lt (n := n) (k := 2*x+1) (by omega)]; simp


private noncomputable def R (m : ℤ) : ℤ[X] :=
  C (-26*m^2 + 54*m - 28) +
  C (-65*m^2 + 135*m - 70) * X +
  C (-52*m^2 + 134*m - 100) * X^2 +
  C (-104*m^2 + 216*m - 136) * X^3 +
  C (-26*m^2 + 106*m - 104) * X^4 +
  C (13*m^2 + 25*m - 62) * X^5 +
  C (52*m^2 - 30*m - 28) * X^6

private lemma certificate (m : ℤ) :
    X * P * derivative (R m) + (C (m-2) * X * derivative P - C (2*m+1) * P) * R m =
      C (2*(m-1)*(2*m+1)*(13*m-14)) * (X^0 * P^3) +
      C (-143*m^3 + 297*m^2 - 148*m + 12) * (X^2 * P^2) -
      C (4*(m-1)*(26*m^2 - 41*m + 9)) * (X^4 * P^1) -
      C (16*(m-1)*(m-2)*(13*m-1)) * (X^6 * P^0) := by
  unfold R P
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_pow,
    derivative_one, zero_mul, zero_add, mul_one, Nat.cast_ofNat]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
  ring

end OMA.S_oeis_a005726

open Polynomial OMA.S_oeis_a005726 in
theorem OMA.solution : type_of% @OMA.S_oeis_a005726.main := by
  intro n hn
  let G := R n * P^(n-2)
  have zero : (X * derivative G - C (2*(n : ℤ)+1) * G).coeff (2*n+1) = 0 := by
    rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring
  have split : X * derivative G - C (2*(n : ℤ)+1) * G =
      P^(n-3) * (X * P * derivative (R n) +
        (C ((n : ℤ)-2) * X * derivative P - C (2*(n : ℤ)+1) * P) * R n) := by
    unfold G
    rw [derivative_mul, derivative_pow, show n-2-1 = n-3 by omega,
      show ((n-2 : ℕ) : ℤ) = n - (2 : ℤ) by omega,
      show P^(n-2) = P^(n-3)*P by rw [← pow_succ, show n-3+1=n-2 by omega]]
    ring
  have term (p : ℤ) (k j : ℕ) (hk : k+j = 3) :
      (P^(n-3) * (C p * (X^(2*k) * P^j))).coeff (2*n+1) = p * a (n-k) := by
    rw [mul_left_comm _ (C p), coeff_C_mul, mul_left_comm _ (X ^ (2*k)),
      mul_comm (X ^ (2*k)), coeff_mul_X_pow', if_pos (by omega), ← pow_add,
      show n-3+j = n-k by omega, show 2*n+1-2*k = 2*(n-k)+1 by omega, aT]
    rfl
  rw [split, certificate, mul_sub, mul_sub, mul_add, coeff_sub, coeff_sub, coeff_add,
    term _ 0 3 rfl, term _ 1 2 rfl, term _ 2 1 rfl, term _ 3 0 rfl] at zero
  exact zero
