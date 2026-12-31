import OMAStatements.S_oeis_a156894

/-! Proof. `a(n) = [xⁿ] Gⁿ` with `G = (1+x)/(1-x)²` (convolve `(1+x)ⁿ` with `(1-x)^(-2n)`).
The coefficients of `G^m` satisfy `(1-x)² G^(m+1) = (1+x) G^m` and `(1-x²)(G^m)' = m(3+x)G^m`;
the order-2 recurrence (third clause) is a fixed polynomial combination of these. The order-4 and
order-3 recurrences are polynomial combinations of shifts of the order-2 one, divided by
`17n²-52n+39` and `17n²-86n+108`, which never vanish on integers. -/

namespace OMA.S_oeis_a156894
open PowerSeries

noncomputable def G : ℤ⟦X⟧ := (1 + X) * invOfUnit ((1 - X) ^ 2) 1
noncomputable def Cg (m k : ℕ) : ℤ := coeff k (G ^ m)

lemma hI : (1 - X : ℤ⟦X⟧) ^ 2 * invOfUnit ((1 - X) ^ 2) 1 = 1 :=
  mul_invOfUnit _ _ (by simp)

lemma hQ (m : ℕ) : (1 - X : ℤ⟦X⟧) ^ 2 * G ^ (m+1) = (1 + X) * G ^ m := by
  rw [pow_succ]; unfold G
  linear_combination ((1 + X) * ((1 + X) * invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1) ^ m) * hI

lemma hdI : (1 - X : ℤ⟦X⟧) * d⁄dX ℤ (invOfUnit ((1 - X) ^ 2) 1) = 2 * invOfUnit ((1 - X) ^ 2) 1 := by
  have h := congrArg (d⁄dX ℤ) hI
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, derivative_X, Derivation.map_one_eq_zero,
    smul_eq_mul, nsmul_eq_mul] at h
  push_cast at h
  linear_combination (-(1 - X) * d⁄dX ℤ (invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1)
    + 2 * invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1) * hI + ((1 - X) * invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1) * h

lemma hG' : (1 - X : ℤ⟦X⟧) * (1 + X) * d⁄dX ℤ G = (3 + X) * G := by
  unfold G
  simp only [Derivation.leibniz, map_add, derivative_X, Derivation.map_one_eq_zero, smul_eq_mul]
  linear_combination ((1 + X : ℤ⟦X⟧) ^ 2) * hdI

lemma hD (m : ℕ) : (1 - X ^ 2 : ℤ⟦X⟧) * d⁄dX ℤ (G ^ m) = (m : ℤ⟦X⟧) * ((3 + X) * G ^ m) := by
  rcases m with _ | m
  · simp
  · rw [Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    linear_combination ((m + 1 : ℤ⟦X⟧) * G ^ m) * hG'

lemma cQ (m k : ℕ) : Cg (m+1) (k+2) - 2 * Cg (m+1) (k+1) + Cg (m+1) k = Cg m (k+2) + Cg m (k+1) := by
  have h := congrArg (coeff (k+2)) (hQ m)
  simp only [pow_two,sub_mul,add_mul,one_mul,mul_assoc,map_sub,map_add,coeff_succ_X_mul] at h
  unfold Cg
  linear_combination h

lemma cD (m k : ℕ) : ((k:ℤ)+3) * Cg m (k+3) - ((k:ℤ)+1) * Cg m (k+1) =
    (m:ℤ) * (3 * Cg m (k+2) + Cg m (k+1)) := by
  have h := congrArg (coeff (k+2)) (hD m)
  rw [show (m : ℤ⟦X⟧) = C (m : ℤ) by simp] at h
  simp only [pow_two (X : ℤ⟦X⟧),sub_mul,add_mul,one_mul,mul_assoc,map_add,map_sub,
    coeff_succ_X_mul,coeff_C_mul,←map_ofNat C,coeff_derivative] at h
  unfold Cg
  push_cast at h
  linear_combination h

lemma aG (N : ℕ) : (a (N+1) : ℤ) = Cg (N+1) (N+1) := by
  set I := invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1 with hIdef
  have hV : I ^ (N+1) = mk fun j => (((2*N+1+j).choose (2*N+1) : ℕ) : ℤ) := by
    have h1 := (invOneSubPow ℤ (2*N+1+1)).val_inv
    rw [invOneSubPow_inv_eq_one_sub_pow, invOneSubPow_val_succ_eq_mk_add_choose] at h1
    have h2 : I ^ (N+1) * (1 - X) ^ (2*N+1+1) = 1 := by
      rw [show 2*N+1+1 = 2*(N+1) by ring, pow_mul, ← mul_pow, mul_comm, hI, one_pow]
    linear_combination (mk fun j => (((2*N+1+j).choose (2*N+1) : ℕ) : ℤ)) * h2 - I ^ (N+1) * h1
  have hP : (1 + X : ℤ⟦X⟧) ^ (N+1) = (((1 + Polynomial.X) ^ (N+1) : Polynomial ℤ) : ℤ⟦X⟧) := by simp
  unfold Cg G
  rw [mul_pow, ← hIdef, hV, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk fun j => (((2*N+1+j).choose (2*N+1) : ℕ) : ℤ)) * coeff j ((1 + X : ℤ⟦X⟧) ^ (N+1)))]
  unfold a
  push_cast
  refine Finset.sum_congr rfl (fun k hk => ?_)
  simp only [Finset.mem_range] at hk
  rw [coeff_mk, hP, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, Nat.choose_symm (by omega),
    show 2 * (N + 1) + k - 1 = 2*N+1+k by omega, Nat.choose_symm_add]
  ring

lemma R2 (N : ℕ) : 4 * ((N:ℤ)+2) * (2 * ((N:ℤ)+2) - 1) * (17 * ((N:ℤ)+2) ^ 2 - 52 * ((N:ℤ)+2) + 39) * a (N+2) -
    (1207 * ((N:ℤ)+2) ^ 4 - 4899 * ((N:ℤ)+2) ^ 3 + 6692 * ((N:ℤ)+2) ^ 2 - 3504 * ((N:ℤ)+2) + 576) * a (N+1) +
    2 * (((N:ℤ)+2) - 2) * (2 * ((N:ℤ)+2) - 3) * (17 * ((N:ℤ)+2) ^ 2 - 18 * ((N:ℤ)+2) + 4) * a N = 0 := by
  rcases N with _ | N
  · norm_num [a, Finset.sum_range_succ, Nat.choose]
  rw [aG (N+1), aG N, aG (N+1+1)]
  refine (mul_eq_zero.mp (?_ : (2 * ((N:ℤ)+2)) * _ = 0)).resolve_left (by positivity)
  have h0 := cD (N+1) (N+0)
  have h1 := cD (N+1) (N+1)
  have h2 := cD (N+2) (N+0)
  have h3 := cD (N+2) (N+1)
  have h4 := cD (N+3) (N+0)
  have h5 := cD (N+3) (N+1)
  have h6 := cQ (N+1) (N+1)
  have h7 := cQ (N+1) (N+2)
  have h8 := cQ (N+2) (N+1)
  have h9 := cQ (N+2) (N+2)
  push_cast at *
  ring_nf at *
  let z : ℤ := N
  linear_combination (-2*(z + 2)*(2*z + 3)*(17*z^2 + 84*z + 103))*h0 +
    (-2*(2*z + 3)^2*(17*z^2 + 84*z + 103))*h1 +
    (2*(7*z^2 + 21*z + 15)*(17*z^2 + 84*z + 103))*h2 +
    (3*(85*z^4 + 692*z^3 + 2055*z^2 + 2634*z + 1230))*h3 +
    (3*(z + 3)^2*(17*z^2 + 50*z + 36))*h4 +
    (-(z + 3)*(7*z + 17)*(17*z^2 + 50*z + 36))*h5 +
    (2*(2*z + 3)*(7*z^2 + 21*z + 15)*(17*z^2 + 84*z + 103))*h6 +
    (-2*(z + 4)*(2*z + 3)^2*(17*z^2 + 84*z + 103))*h7 +
    (6*(z + 2)*(z + 3)^2*(17*z^2 + 50*z + 36))*h8 +
    ((z + 3)*(z + 4)*(7*z + 17)*(17*z^2 + 50*z + 36))*h9

end OMA.S_oeis_a156894

open OMA.S_oeis_a156894 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a156894.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.reduceSubDiff]
    push_cast
    let z : ℤ := N
    refine (mul_eq_zero.mp (?_ : (17*z^2+84*z+103)*_ = 0)).resolve_left (by unfold z; positivity)
    refine (mul_eq_zero.mp (?_ : (17*z^2+50*z+36)*_ = 0)).resolve_left (by unfold z; positivity)
    have r0 := R2 (N+2)
    have r1 := R2 (N+1)
    push_cast at r0 r1
    linear_combination 16*(17*z^2+50*z+36)*r0 - 12*(51*(z+4)^2-207*(z+4)+209)*r1 +
      3*(17*z^2+84*z+103)*(R2 N)
  · intro n hn
    obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.reduceSubDiff]
    push_cast
    let z : ℤ := N
    refine (mul_eq_zero.mp (?_ : (17*z^2+50*z+36)*_ = 0)).resolve_left (by unfold z; positivity)
    have r0 := R2 (N+1)
    push_cast at r0
    linear_combination 4*(782*(z+3)+5365)*r0 + 79*(391*(z+3)-764)*(R2 N)
  · intro n hn
    obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.reduceSubDiff]
    push_cast
    linear_combination R2 N
