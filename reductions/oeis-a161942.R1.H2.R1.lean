import OMAReductions.R_oeis_a161942_R1

-- Reduction oeis-a161942.R1.H2.R1 of step oeis-a161942.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a161942_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.S_oeis_a161942 (a)

private theorem a_lt_of_dvd {n m e : ℕ} (hn : 0 < n)
    (hd : 2 ^ e ∣ σ 1 n) (hb : σ 1 n < 2 ^ e * m) : a n < m := by
  have h0 := (sigma_pos 1 n hn.ne').ne'
  have hval := (Nat.prime_two.pow_dvd_iff_le_factorization h0).mp hd
  have hp : (2 : ℕ) ^ e ≤ 2 ^ (σ 1 n).factorization 2 :=
    Nat.pow_le_pow_right (by decide) hval
  unfold a
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (hb.trans_le (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right m hp))

private theorem a_eq_sigma {n : ℕ} (h : Odd (σ 1 n)) : a n = σ 1 n := by
  have hnd : ¬ 2 ∣ σ 1 n := fun hd => (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr hd)
  unfold a
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero, Nat.div_one]

private theorem sigma_ge_self {n : ℕ} (hn : n ≠ 0) : n ≤ σ 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private theorem geom_bound {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    2 * (∑ i ∈ Finset.range (e + 1), p ^ i) + 1 ≤ 3 * p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ', pow_zero, pow_succ]
    simp only [pow_succ', ← Finset.mul_sum]
    have h := Nat.mul_le_mul_left p ih
    nlinarith only [h, hp]

private theorem prime_sigma_small (n : ℕ) (hn : 1 < n) (ho : Odd n) (hp : (σ 1 n).Prime) :
    σ 1 n + 1 < 2 * n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e pp he =>
    have hP : 3 ≤ p := by
      rcases pp.eq_two_or_odd' with h | h
      · subst p
        have he' : e = (e - 1) + 1 := by omega
        rw [he', pow_succ] at ho
        exact False.elim ((Nat.not_even_iff_odd.mpr ho) (even_two.mul_left _))
      · rw [Nat.odd_iff] at h
        have := pp.two_le
        omega
    rw [sigma_one_apply_prime_pow pp]
    have h := geom_bound hP e
    omega
  | coprime x y hx hy hcop _ _ =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at hp
    have hsx := sigma_ge_self (n := x) (by omega)
    have hsy := sigma_ge_self (n := y) (by omega)
    have hxpos : 0 < σ 1 x := by omega
    rcases (Nat.dvd_prime hp).mp (dvd_mul_right (σ 1 x) (σ 1 y)) with h | h
    · omega
    · have hlt := Nat.mul_lt_mul_of_pos_left (show 1 < σ 1 y by omega) hxpos
      rw [Nat.mul_one] at hlt
      omega

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  nth_rw 1 [← pow_one p, sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, Nat.add_comm]

private theorem two_step_prime {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hp : (σ 1 m).Prime) : ∃ k, a^[k] m < m := by
  have hsize := prime_sigma_small m hm ho hp
  rcases Nat.even_or_odd (σ 1 m) with h | h
  · exact ⟨1, a_lt_of_dvd (by omega) (e := 1) (by simpa using even_iff_two_dvd.mp h)
      (by simpa using show σ 1 m < 2 * m by omega)⟩
  · refine ⟨2, ?_⟩
    change a (a m) < m
    rw [a_eq_sigma h]
    apply a_lt_of_dvd hp.pos (e := 1)
    · rw [sigma_prime hp, pow_one]
      exact even_iff_two_dvd.mp h.add_one
    · rwa [sigma_prime hp, pow_one]

private theorem two_step_semiprime {m p q : ℕ} (hm : σ 1 m = p * q) (hp : p.Prime)
    (hq : q.Prime) (hpOdd : Odd p) (hqOdd : Odd q) (hne : p ≠ q) (hsize : σ 1 m < 2 * m) :
    ∃ k, a^[k] m < m := by
  have hsOdd : Odd (σ 1 m) := hm ▸ hpOdd.mul hqOdd
  refine ⟨2, ?_⟩
  change a (a m) < m
  rw [a_eq_sigma hsOdd, hm]
  have hσ : σ 1 (p * q) = (p + 1) * (q + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr hne),
      sigma_prime hp, sigma_prime hq]
  apply a_lt_of_dvd (mul_pos hp.pos hq.pos) (e := 2)
  · rw [hσ, pow_two]
    exact mul_dvd_mul (even_iff_two_dvd.mp hpOdd.add_one) (even_iff_two_dvd.mp hqOdd.add_one)
  · rw [hσ]
    have hp3 : 3 ≤ p := by have := Nat.odd_iff.mp hpOdd; have := hp.two_le; omega
    have hq3 : 3 ≤ q := by have := Nat.odd_iff.mp hqOdd; have := hq.two_le; omega
    have h₁ := Nat.mul_le_mul_left p hq3
    have h₂ := Nat.mul_le_mul_right q hp3
    rw [hm] at hsize
    nlinarith only [h₁, h₂, hp3, hq3, hsize]

private def oddSemiprime (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ n = p * q

def H1 : Prop := ∀ m : ℕ, 1 < m → Odd m → IsSquare m → 2 * m ≤ σ 1 m →
  ¬ (σ 1 m).Prime → ∃ k, a^[k] m < m

def H2 : Prop := ∀ m : ℕ, 1 < m → Odd m → IsSquare m → σ 1 m < 2 * m →
  Odd (σ 1 m) → ¬ (σ 1 m).Prime → ¬ oddSemiprime (σ 1 m) → ∃ k, a^[k] m < m

theorem main : H1 → H2 → OMA.R_oeis_a161942_R1.H2 := by
  intro h₁ h₂ m hm ho hs
  by_cases hp : (σ 1 m).Prime
  · exact two_step_prime hm ho hp
  by_cases hsize : 2 * m ≤ σ 1 m
  · exact h₁ m hm ho hs hsize hp
  have hsmall : σ 1 m < 2 * m := by omega
  rcases Nat.even_or_odd (σ 1 m) with hEven | hOdd
  · exact ⟨1, a_lt_of_dvd (by omega) (e := 1) (by simpa using even_iff_two_dvd.mp hEven)
      (by simpa using hsmall)⟩
  by_cases h : oddSemiprime (σ 1 m)
  · obtain ⟨p, q, hP, hQ, hoP, hoQ, hne, he⟩ := h
    exact two_step_semiprime he hP hQ hoP hoQ hne hsmall
  · exact h₂ m hm ho hs hsmall hOdd hp h

end OMA.R_oeis_a161942_R1_H2_R1
