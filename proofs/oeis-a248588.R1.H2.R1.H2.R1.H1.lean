import OMAReductions.R_oeis_a248588_R1_H2_R1_H2_R1

namespace A248588PrimePowerWitnesses

open ArithmeticFunction

private theorem divides_iff_eq {m n s : ℕ} (hm : 0 < m) (hn : 0 < n) (hs : s ≤ m) :
    (m+n ∣ m+s) ↔ n = s := by
  constructor
  · rintro ⟨k,hk⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hk
      omega
    have hku : k < 2 := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left (m+n) h
      omega
    rw [show k=1 by omega, mul_one] at hk
    omega
  · rintro rfl
    exact dvd_refl _

private theorem sum_lt_pow {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (∑ j ∈ Finset.range e, p^j) < p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := Nat.mul_le_mul_left (p^e) hp
    omega

private theorem power_witness (n p e : ℕ) (hn : 0 < n) (hp : p.Prime) :
    (p^e+n ∣ sigma 1 (p^e)) ↔ n = ∑ j ∈ Finset.range e, p^j := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, add_comm _ (p^e)]
  exact divides_iff_eq (pow_pos hp.pos _) hn (sum_lt_pow hp.two_le e).le

private theorem sum_le_product {p q : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q) :
    p+q+1 ≤ p*q := by
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have hq' : (3 : ℤ) ≤ q := by exact_mod_cast hq
  have h := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')
  have hi : (p : ℤ)+q+1 ≤ (p : ℤ)*q := by nlinarith only [hp',hq',h]
  exact_mod_cast hi

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  rw [← pow_one p, sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

private theorem product_witness (n p q : ℕ) (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : (p*q+n ∣ sigma 1 (p*q)) ↔ n = p+q+1 := by
  have hcop : p.Coprime q := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact hne (((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one)
  have hσ : sigma 1 (p*q) = p*q+(p+q+1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prime hp, sigma_prime hq]
    ring
  have hs : p+q+1 ≤ p*q := by
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact sum_le_product hp2 (by omega)
    · simpa only [add_comm q p, mul_comm q p] using
        sum_le_product hq2 (show 3 ≤ p by omega)
  rw [hσ]
  exact divides_iff_eq (Nat.mul_pos hp.pos hq.pos) hn hs

theorem solution : OMA.R_oeis_a248588_R1_H2_R1_H2_R1.H1 :=
  ⟨power_witness, product_witness⟩

end A248588PrimePowerWitnesses

theorem OMA.solution : OMA.R_oeis_a248588_R1_H2_R1_H2_R1.H1 :=
  A248588PrimePowerWitnesses.solution
