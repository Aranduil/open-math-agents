import OMAStatements.S_mo_471521_c2
import Mathlib

/-!
Direct proof of both congruences for every prime p >= 5.

Plan. B c is the binomial series (1 - z)^(-c) with coefficients r c n = (c)_n / n!. The rule
B c * B d = B (c + d) comes from the differential equation (1 - z) S' = c S, and it gives the
Chu-Vandermonde sum vdm and Pfaff's transformation on coefficients (pfaff). Modulo z^p the series
2F1(1/12,5/12;1;z) is B (1/12) times the truncated series 2F1(1/12,7/12;1;z) evaluated at
W = -z / (1 - z) (coeff_Phi), so its 24th power is B 2 times a polynomial in W, and coeff_Y2 reads
off the coefficient of z^(p-1) as a sum of binomial coefficients binom(p, m+1) times coefficients
whose denominators are prime to p (congr_all).

For the second congruence, quad is the quadratic transformation, proved by uniqueness of the
solution of the hypergeometric differential equation (dform_unique) and the chain rule for
substitution of w = 4z(1-z). Substituting w into coeff_Phi gives 2F1(1/6,5/6;1;z)^18 modulo z^p
as V^3 times a polynomial in -(w V^2), V = 1/(1-2z), and deriv_E shows that the coefficients of
z^(p-1) that occur are p times numbers with denominator prime to p (congr_two).
-/

namespace L471521

open PowerSeries Finset

/-- The coefficient `(c)_n / n!` of `(1 - z)^(-c)`. -/
def r (c : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => r c n * ((c + n) / ((n : ℚ) + 1))

theorem r_zero (c : ℚ) : r c 0 = 1 := rfl

theorem r_succ (c : ℚ) (n : ℕ) : r c (n + 1) = r c n * ((c + n) / ((n : ℚ) + 1)) := rfl

/-- The binomial series `(1 - z)^(-c)`. -/
def B (c : ℚ) : ℚ⟦X⟧ := PowerSeries.mk (r c)

theorem coeff_B (c : ℚ) (n : ℕ) : coeff n (B c) = r c n := by
  simp [B]

theorem coeff_X_mul_deriv (S : ℚ⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX ℚ S) = coeff n S * n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem ode_coeff (c : ℚ) (S : ℚ⟦X⟧) (h : (1 - X) * d⁄dX ℚ S = C c * S) (n : ℕ) :
    coeff (n + 1) S * ((n : ℚ) + 1) = (c + n) * coeff n S := by
  have h1 := congrArg (coeff n) h
  rw [sub_mul, one_mul, map_sub, coeff_C_mul, coeff_derivative, coeff_X_mul_deriv] at h1
  linear_combination h1

theorem B_ode (c : ℚ) : (1 - X) * d⁄dX ℚ (B c) = C c * B c := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_C_mul, coeff_derivative, coeff_X_mul_deriv, coeff_B,
    coeff_B, r_succ]
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem ode_unique (c : ℚ) (S : ℚ⟦X⟧) (h : (1 - X) * d⁄dX ℚ S = C c * S) :
    S = C (coeff 0 S) * B c := by
  ext n
  rw [coeff_C_mul, coeff_B]
  induction n with
  | zero => rw [r_zero, mul_one]
  | succ n ih =>
    have h1 := ode_coeff c S h n
    have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [r_succ]
    rw [ih] at h1
    field_simp
    linear_combination h1

theorem B_mul (c d : ℚ) : B c * B d = B (c + d) := by
  have h : (1 - X) * d⁄dX ℚ (B c * B d) = C (c + d) * (B c * B d) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add]
    linear_combination (B c) * B_ode d + (B d) * B_ode c
  have h1 := ode_unique (c + d) _ h
  have h2 : coeff 0 (B c * B d) = 1 := by
    rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff,
      coeff_B, coeff_B, r_zero, r_zero, mul_one]
  rw [h2, map_one, one_mul] at h1
  exact h1

theorem r_zero_succ (n : ℕ) : r 0 (n + 1) = 0 := by
  induction n with
  | zero => simp [r]
  | succ n ih => rw [r_succ, ih, zero_mul]

theorem B_zero : B 0 = 1 := by
  ext n
  rw [coeff_B]
  cases n with
  | zero => simp [r]
  | succ n => rw [r_zero_succ, coeff_one, if_neg (Nat.succ_ne_zero n)]

theorem B_nat (k : ℕ) : B (k : ℚ) = B 1 ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, B_zero, pow_zero]
  | succ k ih => rw [pow_succ, ← ih, B_mul, Nat.cast_succ]

theorem B_pow (c : ℚ) (n : ℕ) : B c ^ n = B ((n : ℚ) * c) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, B_zero]
  | succ n ih =>
    rw [pow_succ, ih, B_mul]
    congr 1
    push_cast
    ring

/-- `(k+1)_j / j! = binom(j+k, k)`. -/
theorem r_nat (k j : ℕ) : r ((k : ℚ) + 1) j = ((j + k).choose k : ℚ) := by
  induction j with
  | zero => simp [r]
  | succ j ih =>
    have h := Nat.choose_mul_succ_eq (j + k) k
    have e : j + k + 1 - k = j + 1 := by omega
    rw [e] at h
    have hq : (((j + k).choose k : ℕ) : ℚ) * ((j : ℚ) + k + 1) =
        (((j + k + 1).choose k : ℕ) : ℚ) * ((j : ℚ) + 1) := by exact_mod_cast h
    have e2 : j + 1 + k = j + k + 1 := by omega
    have h2 : (j : ℚ) + 1 ≠ 0 := by positivity
    rw [r_succ, ih, e2]
    field_simp
    linear_combination hq

theorem r_split (a : ℚ) (k m : ℕ) :
    r a k * r (a + k) m = r a (k + m) * ((k + m).choose k : ℚ) := by
  induction m with
  | zero => simp [r]
  | succ m ih =>
    have h := Nat.choose_mul_succ_eq (k + m) k
    have e : k + m + 1 - k = m + 1 := by omega
    rw [e] at h
    have hq : (((k + m).choose k : ℕ) : ℚ) * ((k : ℚ) + m + 1) =
        (((k + m + 1).choose k : ℕ) : ℚ) * ((m : ℚ) + 1) := by exact_mod_cast h
    have h2 : (m : ℚ) + 1 ≠ 0 := by positivity
    have h3 : (k : ℚ) + m + 1 ≠ 0 := by positivity
    have e2 : k + (m + 1) = (k + m) + 1 := by omega
    rw [e2, r_succ, r_succ]
    push_cast
    have hc : (((k + m).choose k : ℕ) : ℚ) / ((m : ℚ) + 1) =
        (((k + m + 1).choose k : ℕ) : ℚ) / ((k : ℚ) + m + 1) := by
      rw [div_eq_div_iff h2 h3]
      exact hq
    linear_combination ((a + k + m) / ((m : ℚ) + 1)) * ih + (r a (k + m) * (a + k + m)) * hc

theorem r_front (c : ℚ) (n : ℕ) : r c (n + 1) = c / ((n : ℚ) + 1) * r (c + 1) n := by
  induction n with
  | zero => simp [r]
  | succ n ih =>
    have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h3 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
    rw [r_succ c (n + 1), ih, r_succ (c + 1) n]
    push_cast
    field_simp
    ring

theorem r_reflect (b : ℚ) (n : ℕ) : r (1 - b - n) n = (-1) ^ n * r b n := by
  induction n with
  | zero => simp [r]
  | succ n ih =>
    have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
    have e : (1 : ℚ) - b - ((n + 1 : ℕ) : ℚ) + 1 = 1 - b - n := by push_cast; ring
    rw [r_front, e, ih, r_succ, pow_succ]
    push_cast
    field_simp
    ring

theorem r_negnat (n j : ℕ) : r (-(n : ℚ)) j = (-1) ^ j * (n.choose j : ℚ) := by
  induction j with
  | zero => simp [r]
  | succ j ih =>
    have hq : ((n.choose (j + 1) : ℕ) : ℚ) * ((j : ℚ) + 1) = (n.choose j : ℚ) * ((n : ℚ) - j) := by
      rcases le_or_gt j n with h | h
      · have h1 := Nat.choose_succ_right_eq n j
        have h3 : ((n.choose (j + 1) * (j + 1) : ℕ) : ℚ) = ((n.choose j * (n - j) : ℕ) : ℚ) := by
          rw [h1]
        push_cast [Nat.cast_sub h] at h3
        exact h3
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < j + 1), Nat.choose_eq_zero_of_lt h]
        simp
    have h2 : (j : ℚ) + 1 ≠ 0 := by positivity
    rw [r_succ, ih, pow_succ]
    field_simp
    linear_combination hq

theorem neg_one_pow_sub (n k : ℕ) (hk : k ≤ n) :
    (-1 : ℚ) ^ n * (-1) ^ (n - k) = (-1) ^ k := by
  have h : (-1 : ℚ) ^ n = (-1) ^ (n - k) * (-1) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have h2 : ((-1 : ℚ) ^ (n - k)) * (-1) ^ (n - k) = 1 := by
    rw [← mul_pow]; simp
  rw [h]
  linear_combination ((-1 : ℚ) ^ k) * h2

/-- A case of the Chu-Vandermonde sum. -/
theorem vdm (b : ℚ) (n : ℕ) :
    ∑ k ∈ range (n + 1), r (1 - b) k * ((-1) ^ k * (n.choose k : ℚ)) = r b n := by
  have h := congrArg (coeff n) (B_mul (1 - b) (-(n : ℚ)))
  rw [coeff_mul, coeff_B, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (B (1 - b)) * coeff j (B (-(n : ℚ)))) n] at h
  have e : (1 : ℚ) - b + -(n : ℚ) = 1 - b - n := by ring
  rw [e, r_reflect] at h
  have h4 : ∀ k ∈ range (n + 1), r (1 - b) k * ((-1) ^ k * (n.choose k : ℚ)) =
      (-1) ^ n * (coeff k (B (1 - b)) * coeff (n - k) (B (-(n : ℚ)))) := by
    intro k hk
    have hk' : k ≤ n := by
      have := mem_range.1 hk
      omega
    rw [coeff_B, coeff_B, r_negnat, Nat.choose_symm hk', ← neg_one_pow_sub n k hk']
    ring
  rw [sum_congr rfl h4, ← mul_sum, h]
  have h5 : ((-1 : ℚ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]; simp
  linear_combination (r b n) * h5

/-- The coefficient form of Pfaff's transformation. -/
theorem pfaff (a b : ℚ) (n : ℕ) :
    r a n * r b n =
      ∑ k ∈ range (n + 1), (r a k * r (1 - b) k) * ((-1) ^ k * r (a + k) (n - k)) := by
  have h4 : ∀ k ∈ range (n + 1), (r a k * r (1 - b) k) * ((-1) ^ k * r (a + k) (n - k)) =
      r a n * (r (1 - b) k * ((-1) ^ k * (n.choose k : ℚ))) := by
    intro k hk
    have hk' : k ≤ n := by
      have := mem_range.1 hk
      omega
    have h := r_split a k (n - k)
    rw [Nat.add_sub_cancel' hk'] at h
    linear_combination (r (1 - b) k * (-1) ^ k) * h
  rw [sum_congr rfl h4, ← mul_sum, vdm]

/-- The rationals whose denominator is prime to `p`. -/
def Zp (p : ℕ) (hp : p.Prime) : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  mul_mem' := by
    intro x y hx hy h
    have h1 := dvd_trans h (Rat.mul_den_dvd x y)
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · exact hx h2
    · exact hy h2
  one_mem' := by
    intro h
    have : p ∣ 1 := by simpa using h
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  add_mem' := by
    intro x y hx hy h
    have h1 := dvd_trans h (Rat.add_den_dvd x y)
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · exact hx h2
    · exact hy h2
  zero_mem' := by
    intro h
    have : p ∣ 1 := by simpa using h
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  neg_mem' := by
    intro x hx h
    apply hx
    simpa using h

theorem mem_Zp (p : ℕ) (hp : p.Prime) (q : ℚ) : q ∈ Zp p hp ↔ ¬ p ∣ q.den := Iff.rfl

theorem inv_mem_Zp (p : ℕ) (hp : p.Prime) (m : ℕ) (hm : 0 < m) (h : ¬ p ∣ m) :
    ((m : ℚ))⁻¹ ∈ Zp p hp := by
  rw [mem_Zp, Rat.inv_natCast_den_of_pos hm]
  exact h

theorem r_mem_Zp (p : ℕ) (hp : p.Prime) (c : ℚ) (hc : c ∈ Zp p hp) :
    ∀ n, n < p → r c n ∈ Zp p hp := by
  intro n
  induction n with
  | zero => intro _; rw [r_zero]; exact (Zp p hp).one_mem
  | succ n ih =>
    intro hn
    rw [r_succ, div_eq_mul_inv]
    have h1 : ((n : ℚ) + 1)⁻¹ ∈ Zp p hp := by
      have := inv_mem_Zp p hp (n + 1) (by omega) (Nat.not_dvd_of_pos_of_lt (by omega) hn)
      push_cast at this
      exact this
    exact (Zp p hp).mul_mem (ih (by omega))
      ((Zp p hp).mul_mem ((Zp p hp).add_mem hc (natCast_mem _ n)) h1)

theorem coeff_mul_mem (Z : Subring ℚ) (P Q : Polynomial ℚ) (hP : ∀ m, P.coeff m ∈ Z)
    (hQ : ∀ m, Q.coeff m ∈ Z) : ∀ m, (P * Q).coeff m ∈ Z := by
  intro m
  rw [Polynomial.coeff_mul]
  exact Subring.sum_mem _ (fun x _ => Z.mul_mem (hP _) (hQ _))

theorem coeff_pow_mem (Z : Subring ℚ) (P : Polynomial ℚ) (hP : ∀ m, P.coeff m ∈ Z) (n : ℕ) :
    ∀ m, (P ^ n).coeff m ∈ Z := by
  induction n with
  | zero =>
    intro m
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact Z.one_mem
    · exact Z.zero_mem
  | succ n ih =>
    rw [pow_succ]
    exact coeff_mul_mem Z _ _ ih hP

theorem num_dvd (p : ℕ) (hp : p.Prime) (q s : ℚ) (hq : q = p * s) (hs : s ∈ Zp p hp) :
    (p : ℤ) ∣ q.num := by
  have h1 := Rat.num_div_den q
  have h2 := Rat.num_div_den s
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hsd : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 s.den_ne_zero
  have h3 : (q.num : ℚ) / q.den = p * ((s.num : ℚ) / s.den) := by
    rw [h1, h2]; exact hq
  have h4 : (q.num : ℚ) * s.den = p * s.num * q.den := by
    field_simp at h3
    linear_combination h3
  have h5 : q.num * (s.den : ℤ) = (p : ℤ) * s.num * (q.den : ℤ) := by exact_mod_cast h4
  have h6 : (p : ℤ) ∣ q.num * (s.den : ℤ) := ⟨s.num * (q.den : ℤ), by rw [h5]; ring⟩
  rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h6 with h7 | h7
  · exact h7
  · exact absurd (Int.natCast_dvd_natCast.1 h7) hs

theorem coeff_eq_of_dvd (p : ℕ) (s t : ℚ⟦X⟧) (h : X ^ p ∣ s - t) (n : ℕ) (hn : n < p) :
    coeff n s = coeff n t := by
  have h1 := PowerSeries.X_pow_dvd_iff.1 h n hn
  rw [map_sub] at h1
  exact sub_eq_zero.1 h1

end L471521

namespace L471521

open PowerSeries Finset

/-- The series with coefficients `(a)_n (b)_n / (n!)^2`. -/
def H (a b : ℚ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => r a n * r b n)

theorem coeff_H (a b : ℚ) (n : ℕ) : coeff n (H a b) = r a n * r b n := by
  simp [H]

theorem coeff_XX (S : ℚ⟦X⟧) (n : ℕ) :
    coeff n (X * (X * d⁄dX ℚ (d⁄dX ℚ S))) = n * (n - 1) * coeff n S := by
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_X_mul_deriv, coeff_derivative]
    push_cast
    ring

/-- The hypergeometric differential equation with lower parameter 1. -/
def Dform (a b : ℚ) (S : ℚ⟦X⟧) : Prop :=
  X * d⁄dX ℚ (d⁄dX ℚ S) - X * (X * d⁄dX ℚ (d⁄dX ℚ S)) + d⁄dX ℚ S
    - C (a + b + 1) * (X * d⁄dX ℚ S) - C (a * b) * S = 0

theorem dform_coeff (a b : ℚ) (S : ℚ⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX ℚ (d⁄dX ℚ S) - X * (X * d⁄dX ℚ (d⁄dX ℚ S)) + d⁄dX ℚ S
      - C (a + b + 1) * (X * d⁄dX ℚ S) - C (a * b) * S) =
    ((n : ℚ) + 1) ^ 2 * coeff (n + 1) S - (n + a) * (n + b) * coeff n S := by
  rw [map_sub, map_sub, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_XX,
    coeff_X_mul_deriv, coeff_X_mul_deriv, coeff_derivative]
  ring

theorem dform_H (a b : ℚ) : Dform a b (H a b) := by
  unfold Dform
  ext n
  rw [dform_coeff, coeff_H, coeff_H, r_succ, r_succ, map_zero]
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem dform_unique (a b : ℚ) (S : ℚ⟦X⟧) (h : Dform a b S) (h0 : coeff 0 S = 1) :
    S = H a b := by
  ext n
  rw [coeff_H]
  induction n with
  | zero => rw [h0, r_zero, r_zero, mul_one]
  | succ n ih =>
    have h1 := congrArg (coeff n) h
    rw [dform_coeff, map_zero, ih] at h1
    have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [r_succ, r_succ]
    field_simp
    linear_combination h1

/-- The series `4 z (1 - z)`. -/
noncomputable def w : ℚ⟦X⟧ := 4 * (X * (1 - X))

theorem hw : HasSubst w := by
  apply HasSubst.of_constantCoeff_zero'
  simp [w]

theorem S_one : (1 : ℚ⟦X⟧).subst w = 1 := by
  rw [← coe_substAlgHom hw]
  exact map_one _

theorem S_zero : (0 : ℚ⟦X⟧).subst w = 0 := by
  rw [← coe_substAlgHom hw]
  exact map_zero _

theorem S_C (c : ℚ) : (C c : ℚ⟦X⟧).subst w = C c := by
  rw [subst_C]
  rfl

theorem S_X : (X : ℚ⟦X⟧).subst w = w := subst_X hw

theorem S_neg (f : ℚ⟦X⟧) : (-f).subst w = -(f.subst w) := by
  rw [← coe_substAlgHom hw]
  exact map_neg _ _

theorem S_aeval (Wv : ℚ⟦X⟧) (Q : Polynomial ℚ) :
    (Polynomial.aeval Wv Q).subst w = Polynomial.aeval (Wv.subst w) Q := by
  rw [← coe_substAlgHom hw, Polynomial.aeval_algHom_apply]

theorem S_coeff_zero (f : ℚ⟦X⟧) (h0 : coeff 0 f = 1) : coeff 0 (f.subst w) = 1 := by
  have h1 : X ∣ f - 1 := by
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, map_sub, h0, coeff_zero_one, sub_self]
  obtain ⟨T, hT⟩ := h1
  have h2 : f = 1 + X * T := by rw [← hT]; ring
  have e : w * T.subst w = X * (4 * (1 - X) * T.subst w) := by rw [w]; ring
  rw [h2, subst_add hw, subst_mul hw, S_one, S_X, e, map_add, coeff_zero_X_mul, add_zero,
    coeff_zero_one]

theorem S_dvd (p : ℕ) (f : ℚ⟦X⟧) (h : X ^ p ∣ f) : X ^ p ∣ f.subst w := by
  obtain ⟨T, hT⟩ := h
  refine ⟨(4 * (1 - X)) ^ p * T.subst w, ?_⟩
  have e : w = X * (4 * (1 - X)) := by rw [w]; ring
  rw [hT, subst_mul hw, subst_pow hw, S_X]
  rw [e, mul_pow]
  ring

theorem deriv_w : d⁄dX ℚ w = 4 * (1 - 2 * X) := by
  have h4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
  rw [w, h4, Derivation.leibniz, Derivation.leibniz, map_sub, derivative_C, derivative_X]
  simp
  ring

theorem deriv_d : d⁄dX ℚ (4 * (1 - 2 * X) : ℚ⟦X⟧) = -8 := by
  have e : (4 * (1 - 2 * X) : ℚ⟦X⟧) = C 4 - C 8 * X := by
    rw [map_ofNat, map_ofNat]; ring
  rw [e, map_sub, Derivation.leibniz, derivative_C, derivative_C, derivative_X]
  simp <;> exact map_ofNat C _

theorem deriv_t : d⁄dX ℚ (1 - 2 * X : ℚ⟦X⟧) = -2 := by
  have e : (1 - 2 * X : ℚ⟦X⟧) = C 1 - C 2 * X := by
    rw [map_one, map_ofNat]
  rw [e, map_sub, Derivation.leibniz, derivative_C, derivative_C, derivative_X]
  simp <;> exact map_ofNat C _

theorem deriv_S (f : ℚ⟦X⟧) :
    d⁄dX ℚ (f.subst w) = (d⁄dX ℚ f).subst w * (4 * (1 - 2 * X)) := by
  rw [derivative_subst hw, deriv_w]

theorem C_nat (n : ℕ) : (C (n : ℚ) : ℚ⟦X⟧) = (n : ℚ⟦X⟧) := map_natCast C n

/-- The quadratic transformation `2F1(1/6,5/6;1;z) = 2F1(1/12,5/12;1;4z(1-z))`. -/
theorem quad : (H (1 / 12) (5 / 12)).subst w = H (1 / 6) (5 / 6) := by
  apply dform_unique
  · have h := dform_H (1 / 12) (5 / 12)
    unfold Dform at h
    have hs := congrArg (fun s : ℚ⟦X⟧ => s.subst w) h
    simp only [subst_sub hw, subst_add hw, subst_mul hw, S_C, S_X, S_zero] at hs
    have hc1 : (C (1 / 12 + 5 / 12 + 1 : ℚ) : ℚ⟦X⟧) * ((2 : ℕ) : ℚ⟦X⟧) = ((3 : ℕ) : ℚ⟦X⟧) := by
      rw [← C_nat, ← C_nat, ← map_mul]; norm_num
    have hc2 : (C (1 / 6 + 5 / 6 + 1 : ℚ) : ℚ⟦X⟧) = ((2 : ℕ) : ℚ⟦X⟧) := by
      rw [← C_nat]; norm_num
    have hc3 : (C (1 / 6 * (5 / 6) : ℚ) : ℚ⟦X⟧) =
        ((4 : ℕ) : ℚ⟦X⟧) * C (1 / 12 * (5 / 12) : ℚ) := by
      rw [← C_nat, ← map_mul]; norm_num
    unfold Dform
    rw [deriv_S, Derivation.leibniz, deriv_S, deriv_d, hc2, hc3, smul_eq_mul, smul_eq_mul]
    generalize (d⁄dX ℚ (d⁄dX ℚ (H (1 / 12) (5 / 12)))).subst w = F2w at hs ⊢
    generalize (d⁄dX ℚ (H (1 / 12) (5 / 12))).subst w = F1w at hs ⊢
    generalize (H (1 / 12) (5 / 12)).subst w = R at hs ⊢
    rw [w] at hs
    push_cast at hc1 ⊢
    linear_combination (4 : ℚ⟦X⟧) * hs + (2 * (4 * (X * (1 - X))) * F1w) * hc1
  · exact S_coeff_zero _ (by rw [coeff_H, r_zero, r_zero, mul_one])

theorem r_one (n : ℕ) : r 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [r_succ, ih]
    field_simp
    ring

theorem B1_inv : (1 - X) * B 1 = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_B, r_one]
  cases n with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_B, r_one, coeff_one, if_neg (Nat.succ_ne_zero m), sub_self]

/-- The series `1 / (1 - 2 z)`. -/
def V : ℚ⟦X⟧ := PowerSeries.mk (fun n => (2 : ℚ) ^ n)

theorem coeff_V (n : ℕ) : coeff n V = 2 ^ n := by
  simp [V]

theorem V_inv : (1 - 2 * X) * V = 1 := by
  have e : (1 - 2 * X) * V = V - (X * V + X * V) := by ring
  rw [e]
  ext n
  rw [map_sub, map_add, coeff_V]
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_V, coeff_one, if_neg (Nat.succ_ne_zero m)]
    ring

theorem S_B1 : (B 1).subst w = V ^ 2 := by
  have h1 := congrArg (fun s : ℚ⟦X⟧ => s.subst w) B1_inv
  simp only [subst_mul hw, subst_sub hw, S_one, S_X] at h1
  generalize (B 1).subst w = U at h1 ⊢
  rw [w] at h1
  linear_combination (V ^ 2) * h1 - (U * ((1 - 2 * X) * V + 1)) * V_inv

theorem S_B32 : (B (3 / 2)).subst w = V ^ 3 := by
  have hsq : (B (3 / 2)).subst w * (B (3 / 2)).subst w = V ^ 3 * V ^ 3 := by
    rw [← subst_mul hw, B_mul]
    have e : (3 / 2 : ℚ) + 3 / 2 = ((3 : ℕ) : ℚ) := by norm_num
    rw [e, B_nat, subst_pow hw, S_B1]
    ring
  rcases mul_self_eq_mul_self_iff.1 hsq with h | h
  · exact h
  · exfalso
    have h1 := S_coeff_zero (B (3 / 2)) (by rw [coeff_B, r_zero])
    rw [h, map_neg, coeff_zero_eq_constantCoeff_apply, map_pow,
      ← coeff_zero_eq_constantCoeff_apply, coeff_V] at h1
    norm_num at h1

theorem deriv_V : d⁄dX ℚ V = 2 * V ^ 2 := by
  have h := congrArg (d⁄dX ℚ) V_inv
  rw [Derivation.leibniz, deriv_t, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  linear_combination V * h - (d⁄dX ℚ V) * V_inv

/-- The identity that makes the coefficient of `z^(p-1)` visible as a derivative. -/
theorem deriv_E (m : ℕ) :
    d⁄dX ℚ ((X * (1 - X)) ^ (m + 1) * V ^ (2 * m + 2)) =
      ((m : ℚ⟦X⟧) + 1) * ((X * (1 - X)) ^ m * V ^ (2 * m + 3)) := by
  have hu : d⁄dX ℚ (X * (1 - X) : ℚ⟦X⟧) = 1 - 2 * X := by
    rw [Derivation.leibniz, map_sub, derivative_X, Derivation.map_one_eq_zero, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow, hu, deriv_V]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  have e : 2 * m + 2 - 1 = 2 * m + 1 := by omega
  rw [e]
  push_cast
  linear_combination (-((m : ℚ⟦X⟧) + 1) * (X * (1 - X)) ^ m * V ^ (2 * m + 2) * (1 - 2 * X)) *
    V_inv

/-- Power series all of whose coefficients lie in a subring. -/
def IntS (Z : Subring ℚ) (s : ℚ⟦X⟧) : Prop := ∀ n, coeff n s ∈ Z

theorem IntS_mul (Z : Subring ℚ) (s t : ℚ⟦X⟧) (hs : IntS Z s) (ht : IntS Z t) :
    IntS Z (s * t) := by
  intro n
  rw [coeff_mul]
  exact Subring.sum_mem _ (fun x _ => Z.mul_mem (hs _) (ht _))

theorem IntS_pow (Z : Subring ℚ) (s : ℚ⟦X⟧) (hs : IntS Z s) (n : ℕ) : IntS Z (s ^ n) := by
  induction n with
  | zero =>
    intro m
    rw [pow_zero, coeff_one]
    split_ifs
    · exact Z.one_mem
    · exact Z.zero_mem
  | succ n ih =>
    rw [pow_succ]
    exact IntS_mul Z _ _ ih hs

theorem IntS_u (Z : Subring ℚ) : IntS Z (X * (1 - X)) := by
  apply IntS_mul
  · intro n
    rw [coeff_X]
    split_ifs
    · exact Z.one_mem
    · exact Z.zero_mem
  · intro n
    rw [map_sub, coeff_one, coeff_X]
    apply Z.sub_mem <;> split_ifs <;> first | exact Z.one_mem | exact Z.zero_mem

theorem IntS_V (Z : Subring ℚ) : IntS Z V := by
  intro n
  rw [coeff_V]
  have h : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
  rw [h]
  exact Z.pow_mem (natCast_mem _ 2) n

end L471521

namespace L471521

open PowerSeries Finset

theorem hyp_eq (a b : ℚ) (n : ℕ) :
    OMA.S_mo_471521_c2.hypCoeff a b n = r a n * r b n := by
  induction n with
  | zero => simp [OMA.S_mo_471521_c2.hypCoeff, r]
  | succ n ih =>
    have h : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [OMA.S_mo_471521_c2.hypCoeff, ih, r_succ, r_succ]
    field_simp

theorem coeff_F (a b : ℚ) (n : ℕ) :
    coeff n (OMA.S_mo_471521_c2.F a b) = r a n * r b n := by
  rw [OMA.S_mo_471521_c2.F, coeff_mk, hyp_eq]

/-- The series `-z / (1 - z)`. -/
noncomputable def W : ℚ⟦X⟧ := -(X * B 1)

/-- The polynomial with coefficients `g 0, ..., g (p - 1)`. -/
noncomputable def P (p : ℕ) (g : ℕ → ℚ) : Polynomial ℚ :=
  ∑ k ∈ range p, Polynomial.monomial k (g k)

theorem coeff_P (p : ℕ) (g : ℕ → ℚ) (m : ℕ) :
    (P p g).coeff m = if m < p then g m else 0 := by
  rw [P, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [mem_range]

theorem aeval_P (p : ℕ) (g : ℕ → ℚ) :
    Polynomial.aeval W (P p g) = ∑ k ∈ range p, C (g k) * W ^ k := by
  rw [P, map_sum]
  apply sum_congr rfl
  intro k _
  rw [Polynomial.aeval_monomial]
  rfl

theorem term_eq (a c : ℚ) (k : ℕ) :
    B a * (C c * W ^ k) = C (c * (-1) ^ k) * (X ^ k * B (a + k)) := by
  rw [← B_mul a k, B_nat, W, neg_pow, mul_pow, map_mul, map_pow, map_neg, map_one]
  ring

theorem coeff_term (a c : ℚ) (k n : ℕ) :
    coeff n (B a * (C c * W ^ k)) =
      c * (-1) ^ k * (if k ≤ n then r (a + k) (n - k) else 0) := by
  rw [term_eq, coeff_C_mul, coeff_X_pow_mul']
  split_ifs
  · rw [coeff_B]
  · rfl

/-- Pfaff's transformation up to order `p`. -/
theorem coeff_Phi (a b : ℚ) (p n : ℕ) (hn : n < p) :
    coeff n (B a * Polynomial.aeval W (P p (fun k => r a k * r (1 - b) k))) =
      r a n * r b n := by
  rw [aeval_P, mul_sum, map_sum, pfaff a b n]
  have hsub : range (n + 1) ⊆ range p := range_subset_range.2 (by omega)
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by
      have := mem_range.1 hk
      omega
    rw [coeff_term, if_pos hk']
    ring
  · intro k _ hk
    have hk' : ¬ k ≤ n := by
      intro h
      exact hk (mem_range.2 (by omega))
    rw [coeff_term, if_neg hk', mul_zero]

theorem Phi_pow (Q : Polynomial ℚ) :
    (B (1 / 12) * Polynomial.aeval W Q) ^ 24 = B 1 ^ 2 * Polynomial.aeval W (Q ^ 24) := by
  rw [mul_pow, B_pow, map_pow]
  have h : ((24 : ℕ) : ℚ) * (1 / 12) = ((2 : ℕ) : ℚ) := by norm_num
  rw [h, B_nat]

theorem coeff_Y2 (Q : Polynomial ℚ) (N q : ℕ) (hN : Q.natDegree < N) :
    coeff q (B 1 ^ 2 * Polynomial.aeval W Q) =
      ∑ m ∈ range N, Q.coeff m * (-1) ^ m *
        (if m ≤ q then (((q - m) + (m + 1)).choose (m + 1) : ℚ) else 0) := by
  rw [Polynomial.aeval_eq_sum_range' hN, mul_sum, map_sum]
  apply sum_congr rfl
  intro m _
  have h1 : B 1 ^ 2 * (Q.coeff m • W ^ m) =
      C (Q.coeff m * (-1) ^ m) * (X ^ m * B (((m + 1 : ℕ) : ℚ) + 1)) := by
    have e : (((m + 1 : ℕ) : ℚ) + 1) = ((m + 2 : ℕ) : ℚ) := by push_cast; ring
    rw [e, B_nat, W, neg_pow, mul_pow, map_mul, map_pow, map_neg, map_one, smul_eq_C_mul]
    ring
  rw [h1, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_B, r_nat]
  · rfl

theorem congr_all (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (p : ℤ) ∣ (coeff (p - 1) (OMA.S_mo_471521_c2.F (1 / 12) (5 / 12) ^ 24 -
      OMA.S_mo_471521_c2.F (1 / 12) (7 / 12) ^ 24)).num := by
  have e712 : (1 : ℚ) - 5 / 12 = 7 / 12 := by norm_num
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℚ, Q = P p (fun k => r (1 / 12) k * r (7 / 12) k) :=
    ⟨_, rfl⟩
  have hF : X ^ p ∣ OMA.S_mo_471521_c2.F (1 / 12) (5 / 12) -
      B (1 / 12) * Polynomial.aeval W Q := by
    rw [X_pow_dvd_iff]
    intro m hm
    have h := coeff_Phi (1 / 12) (5 / 12) p m hm
    rw [e712] at h
    rw [map_sub, coeff_F, hQ, h, sub_self]
  have hG : X ^ p ∣ OMA.S_mo_471521_c2.F (1 / 12) (7 / 12) - (Q : ℚ⟦X⟧) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, coeff_F, Polynomial.coeff_coe, hQ, coeff_P, if_pos hm, sub_self]
  have hF' := dvd_trans hF (sub_dvd_pow_sub_pow _ _ 24)
  have hG' := dvd_trans hG (sub_dvd_pow_sub_pow _ _ 24)
  have hpos : p - 1 < p := by omega
  have e1 := coeff_eq_of_dvd p _ _ hF' (p - 1) hpos
  have e2 := coeff_eq_of_dvd p _ _ hG' (p - 1) hpos
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (Q ^ 24).natDegree + 1 + p := ⟨_, rfl⟩
  have e3 := coeff_Y2 (Q ^ 24) N (p - 1) (by omega)
  rw [← Phi_pow] at e3
  have e4 : coeff (p - 1) ((Q : ℚ⟦X⟧) ^ 24) = (Q ^ 24).coeff (p - 1) := by
    rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
  -- integrality of the coefficients
  have h12 : ¬ p ∣ 12 := by
    intro h
    have h' : p ∣ 2 * 2 * 3 := h
    rcases (Nat.Prime.dvd_mul hp).1 h' with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · have := Nat.le_of_dvd (by norm_num) h2
        omega
      · have := Nat.le_of_dvd (by norm_num) h2
        omega
    · have := Nat.le_of_dvd (by norm_num) h1
      omega
  have hi12 : (1 / 12 : ℚ) ∈ Zp p hp := by
    have h := inv_mem_Zp p hp 12 (by norm_num) h12
    have e : ((12 : ℕ) : ℚ)⁻¹ = 1 / 12 := by norm_num
    rw [e] at h
    exact h
  have hi7 : (7 / 12 : ℚ) ∈ Zp p hp := by
    have e : (7 / 12 : ℚ) = ((7 : ℕ) : ℚ) * (1 / 12) := by norm_num
    rw [e]
    exact (Zp p hp).mul_mem (natCast_mem _ 7) hi12
  have hQc : ∀ m, Q.coeff m ∈ Zp p hp := by
    intro m
    rw [hQ, coeff_P]
    split_ifs with h
    · exact (Zp p hp).mul_mem (r_mem_Zp p hp _ hi12 m h) (r_mem_Zp p hp _ hi7 m h)
    · exact (Zp p hp).zero_mem
  have hc := coeff_pow_mem (Zp p hp) Q hQc 24
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℚ, ∀ m, t m = (Q ^ 24).coeff m * (-1) ^ m *
      (if m < p - 1 then ((p.choose (m + 1) / p : ℕ) : ℚ) else 0) := ⟨_, fun _ => rfl⟩
  have heven : Even (p - 1) := by
    rcases Nat.even_or_odd (p - 1) with h | h
    · exact h
    · exfalso
      obtain ⟨k, hk⟩ := h
      have h2 : 2 ∣ p := ⟨k + 1, by omega⟩
      rcases (Nat.dvd_prime hp).1 h2 with h3 | h3 <;> omega
  have hval : coeff (p - 1) (OMA.S_mo_471521_c2.F (1 / 12) (5 / 12) ^ 24 -
      OMA.S_mo_471521_c2.F (1 / 12) (7 / 12) ^ 24) =
      (p : ℚ) * ∑ m ∈ (range N).erase (p - 1), t m := by
    rw [map_sub, e1, e2, e3, e4,
      ← add_sum_erase (range N) _ (mem_range.2 (by omega : p - 1 < N)), mul_sum]
    have hfirst : (Q ^ 24).coeff (p - 1) * (-1) ^ (p - 1) *
        (if p - 1 ≤ p - 1 then (((p - 1 - (p - 1)) + (p - 1 + 1)).choose (p - 1 + 1) : ℚ)
          else 0) = (Q ^ 24).coeff (p - 1) := by
      rw [if_pos le_rfl]
      have e : p - 1 - (p - 1) + (p - 1 + 1) = p - 1 + 1 := by omega
      rw [e, Nat.choose_self, Nat.cast_one, mul_one, heven.neg_one_pow, mul_one]
    rw [hfirst, add_sub_cancel_left]
    apply sum_congr rfl
    intro m hm
    have hm1 : m ≠ p - 1 := (mem_erase.1 hm).1
    rw [ht m]
    by_cases h : m < p - 1
    · rw [if_pos h.le, if_pos h]
      have e : p - 1 - m + (m + 1) = p := by omega
      rw [e]
      have hd : p ∣ p.choose (m + 1) := hp.dvd_choose_self (by omega) (by omega)
      have hq : ((p.choose (m + 1) : ℕ) : ℚ) = (p : ℚ) * ((p.choose (m + 1) / p : ℕ) : ℚ) := by
        have h3 := Nat.mul_div_cancel' hd
        exact_mod_cast h3.symm
      rw [hq]
      ring
    · rw [if_neg (by omega), if_neg h]
      ring
  have hs : ∑ m ∈ (range N).erase (p - 1), t m ∈ Zp p hp := by
    apply Subring.sum_mem
    intro m _
    rw [ht m]
    apply (Zp p hp).mul_mem ((Zp p hp).mul_mem (hc m)
      ((Zp p hp).pow_mem ((Zp p hp).neg_mem (Zp p hp).one_mem) m))
    split_ifs
    · exact natCast_mem _ _
    · exact (Zp p hp).zero_mem
  exact num_dvd p hp _ _ hval hs


theorem F_eq_H (a b : ℚ) : OMA.S_mo_471521_c2.F a b = H a b := by
  ext n
  rw [coeff_F, coeff_H]

theorem coeff_V3 (Q : Polynomial ℚ) (N q : ℕ) (hN : Q.natDegree < N) :
    coeff q (V ^ 3 * Polynomial.aeval (-(w * V ^ 2)) Q) =
      ∑ m ∈ range N, Q.coeff m * (-4) ^ m *
        coeff q ((X * (1 - X)) ^ m * V ^ (2 * m + 3)) := by
  rw [Polynomial.aeval_eq_sum_range' hN, mul_sum, map_sum]
  apply sum_congr rfl
  intro m _
  have h1 : V ^ 3 * (Q.coeff m • (-(w * V ^ 2)) ^ m) =
      C (Q.coeff m * (-4) ^ m) * ((X * (1 - X)) ^ m * V ^ (2 * m + 3)) := by
    have e : -(w * V ^ 2) = C (-4) * ((X * (1 - X)) * V ^ 2) := by
      rw [w, map_neg, map_ofNat]; ring
    rw [e, mul_pow, mul_pow, ← map_pow, smul_eq_C_mul, map_mul]
    ring
  rw [h1, coeff_C_mul]

theorem tau_small (p m : ℕ) (hp : 1 ≤ p) :
    ((m : ℚ) + 1) * coeff (p - 1) ((X * (1 - X)) ^ m * V ^ (2 * m + 3)) =
      coeff p ((X * (1 - X)) ^ (m + 1) * V ^ (2 * m + 2)) * p := by
  have h := congrArg (coeff (p - 1)) (deriv_E m)
  have e : ((m : ℚ⟦X⟧) + 1) = C ((m : ℚ) + 1) := by rw [map_add, C_nat, map_one]
  have e2 : p - 1 + 1 = p := by omega
  have e3 : (((p - 1 : ℕ) : ℚ) + 1) = (p : ℚ) := by
    have h3 := congrArg (Nat.cast : ℕ → ℚ) e2
    push_cast at h3
    exact h3
  rw [coeff_derivative, e, coeff_C_mul, e2, e3] at h
  exact h.symm

theorem tau_top (k j : ℕ) : coeff k ((X * (1 - X)) ^ k * V ^ j) = 1 := by
  rw [mul_pow, mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_pow, map_sub, map_one,
    constantCoeff_X, sub_zero, one_pow, one_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_V,
    pow_zero, one_pow]

theorem tau_big (q m j : ℕ) (h : q < m) : coeff q ((X * (1 - X)) ^ m * V ^ j) = 0 := by
  rw [mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]

theorem congr_two (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (p : ℤ) ∣ (coeff (p - 1) (OMA.S_mo_471521_c2.F (1 / 12) (7 / 12) ^ 18 -
      OMA.S_mo_471521_c2.F (1 / 6) (5 / 6) ^ 18)).num := by
  have e712 : (1 : ℚ) - 5 / 12 = 7 / 12 := by norm_num
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℚ, Q = P p (fun k => r (1 / 12) k * r (7 / 12) k) :=
    ⟨_, rfl⟩
  have hF : X ^ p ∣ OMA.S_mo_471521_c2.F (1 / 12) (5 / 12) -
      B (1 / 12) * Polynomial.aeval W Q := by
    rw [X_pow_dvd_iff]
    intro m hm
    have h := coeff_Phi (1 / 12) (5 / 12) p m hm
    rw [e712] at h
    rw [map_sub, coeff_F, hQ, h, sub_self]
  have hWw : W.subst w = -(w * V ^ 2) := by
    rw [W, S_neg, subst_mul hw, S_X, S_B1]
  have hK := S_dvd p _ hF
  rw [subst_sub hw, subst_mul hw, S_aeval, F_eq_H, quad, ← F_eq_H, hWw] at hK
  have hK' := dvd_trans hK (sub_dvd_pow_sub_pow _ _ 18)
  have hpow : ((B (1 / 12)).subst w * Polynomial.aeval (-(w * V ^ 2)) Q) ^ 18 =
      V ^ 3 * Polynomial.aeval (-(w * V ^ 2)) (Q ^ 18) := by
    have e : ((18 : ℕ) : ℚ) * (1 / 12) = 3 / 2 := by norm_num
    rw [mul_pow, ← subst_pow hw, B_pow, ← map_pow, e, S_B32]
  rw [hpow] at hK'
  have hG : X ^ p ∣ OMA.S_mo_471521_c2.F (1 / 12) (7 / 12) - (Q : ℚ⟦X⟧) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, coeff_F, Polynomial.coeff_coe, hQ, coeff_P, if_pos hm, sub_self]
  have hG' := dvd_trans hG (sub_dvd_pow_sub_pow _ _ 18)
  have hpos : p - 1 < p := by omega
  have e1 := coeff_eq_of_dvd p _ _ hK' (p - 1) hpos
  have e2 := coeff_eq_of_dvd p _ _ hG' (p - 1) hpos
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (Q ^ 18).natDegree + 1 + p := ⟨_, rfl⟩
  have e3 := coeff_V3 (Q ^ 18) N (p - 1) (by omega)
  have e4 : coeff (p - 1) ((Q : ℚ⟦X⟧) ^ 18) = (Q ^ 18).coeff (p - 1) := by
    rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
  have h12 : ¬ p ∣ 12 := by
    intro h
    have h' : p ∣ 2 * 2 * 3 := h
    rcases (Nat.Prime.dvd_mul hp).1 h' with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · have := Nat.le_of_dvd (by norm_num) h2
        omega
      · have := Nat.le_of_dvd (by norm_num) h2
        omega
    · have := Nat.le_of_dvd (by norm_num) h1
      omega
  have hi12 : (1 / 12 : ℚ) ∈ Zp p hp := by
    have h := inv_mem_Zp p hp 12 (by norm_num) h12
    have e : ((12 : ℕ) : ℚ)⁻¹ = 1 / 12 := by norm_num
    rw [e] at h
    exact h
  have hi7 : (7 / 12 : ℚ) ∈ Zp p hp := by
    have e : (7 / 12 : ℚ) = ((7 : ℕ) : ℚ) * (1 / 12) := by norm_num
    rw [e]
    exact (Zp p hp).mul_mem (natCast_mem _ 7) hi12
  have hQc : ∀ m, Q.coeff m ∈ Zp p hp := by
    intro m
    rw [hQ, coeff_P]
    split_ifs with h
    · exact (Zp p hp).mul_mem (r_mem_Zp p hp _ hi12 m h) (r_mem_Zp p hp _ hi7 m h)
    · exact (Zp p hp).zero_mem
  have hc := coeff_pow_mem (Zp p hp) Q hQc 18
  have heven : Even (p - 1) := by
    rcases Nat.even_or_odd (p - 1) with h | h
    · exact h
    · exfalso
      obtain ⟨k, hk⟩ := h
      have h2 : 2 ∣ p := ⟨k + 1, by omega⟩
      rcases (Nat.dvd_prime hp).1 h2 with h3 | h3 <;> omega
  -- Fermat's little theorem for 4
  obtain ⟨ef, hef⟩ : ∃ ef : ℕ, 4 ^ (p - 1) = 1 + p * ef := by
    have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
    have h4 : Nat.Coprime (2 * 2) p := Nat.Coprime.mul_left h2 h2
    have h := Nat.ModEq.pow_totient h4
    rw [Nat.totient_prime hp] at h
    have hle : 1 ≤ (2 * 2) ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨ef, hef⟩ := (Nat.modEq_iff_dvd' hle).1 h.symm
    have h6 := Nat.sub_add_cancel hle
    rw [hef] at h6
    exact ⟨ef, by
      have h7 : (4 : ℕ) = 2 * 2 := by norm_num
      rw [h7, ← h6]
      ring⟩
  have hefq : (-4 : ℚ) ^ (p - 1) = 1 + (p : ℚ) * ef := by
    rw [heven.neg_pow]
    exact_mod_cast hef
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℚ, ∀ m, t m = (Q ^ 18).coeff m * (-4) ^ m *
      (if m < p - 1 then coeff p ((X * (1 - X)) ^ (m + 1) * V ^ (2 * m + 2)) *
        (((m + 1 : ℕ) : ℚ))⁻¹ else 0) := ⟨_, fun _ => rfl⟩
  have hval : coeff (p - 1) (OMA.S_mo_471521_c2.F (1 / 12) (7 / 12) ^ 18 -
      OMA.S_mo_471521_c2.F (1 / 6) (5 / 6) ^ 18) =
      (p : ℚ) * (-((Q ^ 18).coeff (p - 1) * ef) - ∑ m ∈ (range N).erase (p - 1), t m) := by
    rw [map_sub, e1, e2, e3, e4,
      ← add_sum_erase (range N) _ (mem_range.2 (by omega : p - 1 < N))]
    have hrest : ∑ m ∈ (range N).erase (p - 1), (Q ^ 18).coeff m * (-4) ^ m *
        coeff (p - 1) ((X * (1 - X)) ^ m * V ^ (2 * m + 3)) =
        (p : ℚ) * ∑ m ∈ (range N).erase (p - 1), t m := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      have hm1 : m ≠ p - 1 := (mem_erase.1 hm).1
      rw [ht m]
      by_cases h : m < p - 1
      · rw [if_pos h]
        have h8 := tau_small p m (by omega)
        have h9 : ((m : ℚ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
        linear_combination ((Q ^ 18).coeff m) * h8
      · rw [if_neg h, tau_big (p - 1) m _ (by omega)]
        ring
    rw [hrest, tau_top, hefq]
    ring
  have hs : (-((Q ^ 18).coeff (p - 1) * ef) - ∑ m ∈ (range N).erase (p - 1), t m) ∈
      Zp p hp := by
    apply (Zp p hp).sub_mem
    · exact (Zp p hp).neg_mem ((Zp p hp).mul_mem (hc _) (natCast_mem _ ef))
    · apply Subring.sum_mem
      intro m _
      rw [ht m]
      have h4 : (-4 : ℚ) ∈ Zp p hp := by
        have e : (-4 : ℚ) = -((4 : ℕ) : ℚ) := by norm_num
        rw [e]
        exact (Zp p hp).neg_mem (natCast_mem _ 4)
      apply (Zp p hp).mul_mem ((Zp p hp).mul_mem (hc m) ((Zp p hp).pow_mem h4 m))
      split_ifs with h
      · apply (Zp p hp).mul_mem
        · exact IntS_mul _ _ _ (IntS_pow _ _ (IntS_u _) _) (IntS_pow _ _ (IntS_V _) _) p
        · exact inv_mem_Zp p hp (m + 1) (by omega)
            (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      · exact (Zp p hp).zero_mem
  exact num_dvd p hp _ _ hval hs

end L471521

theorem OMA.solution : type_of% @OMA.S_mo_471521_c2.main := by
  intro p hp h5
  exact ⟨L471521.congr_all p hp h5, L471521.congr_two p hp h5⟩
