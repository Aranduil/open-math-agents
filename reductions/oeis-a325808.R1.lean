import OMAStatements.S_oeis_a325808

-- Reduction oeis-a325808.R1
-- Credit: @sunidhiashtekar
namespace OMA.R_oeis_a325808_R1

open OMA.S_oeis_a325808 Polynomial

private theorem digit_coeff (n i : ℕ) :
    (tpoly n).coeff i = ((n / 3 ^ i : ℕ) : ZMod 3) := by
  have h : (tpoly n).coeff i = (((Nat.digits 3 n).getD i 0 : ℕ) : ZMod 3) := by
    unfold tpoly
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hi
    · rfl
    · simp only [List.getD_eq_default (Nat.digits 3 n) 0 (Nat.le_of_not_gt hi), Nat.cast_zero]
  rw [h, Nat.getD_digits _ _ (by decide : 2 ≤ 3), ZMod.natCast_mod]

private theorem shift (n : ℕ) : tpoly (3 * n) = X * tpoly n := by
  ext i
  cases i with
  | zero =>
    rw [coeff_X_mul_zero, digit_coeff, pow_zero, Nat.div_one, Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff 3 3).mpr (dvd_refl _), zero_mul]
  | succ i =>
    rw [coeff_X_mul, digit_coeff, digit_coeff, pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 3)]

private theorem shift_pow (e n : ℕ) : tpoly (3 ^ e * n) = X ^ e * tpoly n := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ', mul_assoc, shift, ih, pow_succ', mul_assoc]

private theorem shift_divides {n e : ℕ} (hd : (X : (ZMod 3)[X]) ^ e ∣ tpoly n) : 3 ^ e ∣ n := by
  induction e generalizing n with
  | zero => simp
  | succ e ih =>
    have hx : (X : (ZMod 3)[X]) ∣ tpoly n := dvd_trans (by rw [pow_succ']; exact dvd_mul_right _ _) hd
    have hz := X_dvd_iff.mp hx
    rw [digit_coeff] at hz
    simp only [pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at hz
    obtain ⟨z, rfl⟩ := hz
    rw [shift, pow_succ', mul_dvd_mul_iff_left (X_ne_zero (R := ZMod 3))] at hd
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ (ih hd)

private theorem geom_coprime (e : ℕ) : Nat.Coprime 3 (sigma (3 ^ e)) := by
  rw [sigma, ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow
    (by decide : Nat.Prime 3), Finset.sum_range_succ']
  simp only [pow_succ', ← Finset.mul_sum, pow_zero]
  exact (Nat.coprime_mul_left_add_right _ _ _).mpr (by decide)

def H1 : Prop := ∀ m : ℕ, 0 < m → ¬ 3 ∣ m → 2 * m ≤ sigma m →
  tpoly (2 * m) ∣ tpoly (sigma m) → Even m

/-- For each ternary core m, only the powers of three dividing its divisor
sum enter this test. Both polynomial inputs have their common shift removed. -/
def H2 : Prop := ∀ m e r : ℕ, 0 < m → ¬ 3 ∣ m → 0 < e → sigma m = 3 ^ e * r →
  2 * m ≤ sigma (3 ^ e) * r →
  tpoly (2 * m) ∣ tpoly (sigma (3 ^ e) * r) → Even m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a325808.main := by
  intro h1 h2 n hn hlarge
  obtain ⟨npos, hd⟩ := hn
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 3 (by decide)
  have mpos : 0 < m := by by_contra! h; simp [show m = 0 by omega] at npos
  cases e with
  | zero => simpa using h1 m mpos hm (by simpa using hlarge) (by simpa using hd)
  | succ a =>
    let e := a + 1
    change Even (3 ^ e * m)
    have cp := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hm
    have hs : sigma (3 ^ e * m) = sigma (3 ^ e) * sigma m :=
      (cp.pow_left e).sum_divisors_mul
    have hprod : 2 * (3 ^ e * m) = 3 ^ e * (2 * m) := by ring
    change tpoly (2 * (3 ^ e * m)) ∣ tpoly (sigma (3 ^ e * m)) at hd
    rw [hprod, shift_pow, hs] at hd
    have hx : (X : (ZMod 3)[X]) ^ e ∣ tpoly (sigma (3 ^ e) * sigma m) :=
      dvd_trans (dvd_mul_right _ _) hd
    have hcore := ((geom_coprime e).pow_left e).dvd_of_dvd_mul_left (shift_divides hx)
    obtain ⟨r, hr⟩ := hcore
    have heq : sigma (3 ^ e) * sigma m = 3 ^ e * (sigma (3 ^ e) * r) := by rw [hr]; ring
    rw [heq, shift_pow, mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero (R := ZMod 3)))] at hd
    change 2 * (3 ^ e * m) ≤ sigma (3 ^ e * m) at hlarge
    rw [hprod, hs, heq] at hlarge
    exact (h2 m e r mpos hm (Nat.succ_pos _) hr
      ((Nat.le_of_mul_le_mul_left hlarge (by positivity)) ) hd).mul_left _

end OMA.R_oeis_a325808_R1
