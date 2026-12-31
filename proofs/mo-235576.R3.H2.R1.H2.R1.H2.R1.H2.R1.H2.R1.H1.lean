import OMAReductions.R_mo_235576_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace Window235576_1200

open ArithmeticFunction

private lemma sigma_mul_primes {p1 p2 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (hne : p1 ≠ p2) :
    sigma 1 ((p1 * p2) ^ 2) = (p1 ^ 2 + p1 + 1) * (p2 ^ 2 + p2 + 1) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_primes hp1 hp2).mpr hne).pow 2 2),
    sigma_one_apply_prime_pow hp1, sigma_one_apply_prime_pow hp2]
  simp [Finset.sum_range_succ]
  ring

private def good (i j : ℕ) : Bool :=
  if 7 ≤ i ∧ i < j ∧ 600 < i * j ∧ i * j ≤ 1200 then
    ((i * j) ^ 2 - 1) % ((i ^ 2 + i + 1) * (j ^ 2 + j + 1) - (i * j) ^ 2) != 0
  else true

set_option maxRecDepth 8192 in
private theorem pairs :
    ((List.range 35).all fun i => (List.range 172).all (good i)) = true := by
  decide +kernel

private theorem exclude {i j : ℕ} (hi : i < 35) (hj : j < 172) (a : 7 ≤ i)
    (b : i < j) (c : 600 < i * j) (d : i * j ≤ 1200) :
    ¬ ((i ^ 2 + i + 1) * (j ^ 2 + j + 1) - (i * j) ^ 2) ∣ (i * j) ^ 2 - 1 := by
  have row := List.all_eq_true.mp pairs i (List.mem_range.mpr hi)
  have h := List.all_eq_true.mp row j (List.mem_range.mpr hj)
  rw [good, if_pos ⟨a, b, c, d⟩] at h
  exact fun hd => (bne_iff_ne.mp h) (Nat.mod_eq_zero_of_dvd hd)

private lemma sig4 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    sigma 1 (p ^ 4 * q ^ 2) = (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * (q ^ 2 + q + 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_primes hp hq).mpr h).pow 4 2),
    sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq]
  simp [Finset.sum_range_succ]
  ring

private lemma sig3 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r) :
    sigma 1 (p ^ 2 * q ^ 2 * r ^ 2) = (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * (r ^ 2 + r + 1) := by
  have hc12 : Nat.Coprime (p ^ 2) (q ^ 2) := ((Nat.coprime_primes hp hq).mpr h1).pow 2 2
  have hc13 : Nat.Coprime (p ^ 2) (r ^ 2) := ((Nat.coprime_primes hp hr).mpr h2).pow 2 2
  have hc23 : Nat.Coprime (q ^ 2) (r ^ 2) := ((Nat.coprime_primes hq hr).mpr h3).pow 2 2
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc13.mul_left hc23),
    isMultiplicative_sigma.map_mul_of_coprime hc12,
    sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hr]
  simp [Finset.sum_range_succ]
  ring

private theorem not_dvd_sig4 {b p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hb : b ^ 2 = p ^ 4 * q ^ 2)
    (hnd : ¬ ((p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * (q ^ 2 + q + 1) - b ^ 2) ∣ b ^ 2 - 1) :
    ¬ (sigma 1 (b ^ 2) - b ^ 2) ∣ b ^ 2 - 1 := by
  have h := (congrArg (fun n => sigma 1 n) hb).trans (sig4 hp hq hne)
  rw [h]
  exact hnd

private theorem not_dvd_1001 : ¬ (sigma 1 (1001 ^ 2) - 1001 ^ 2) ∣ 1001 ^ 2 - 1 := by
  have hb : (1001 : ℕ) ^ 2 = 7 ^ 2 * 11 ^ 2 * 13 ^ 2 := by decide
  have h := (congrArg (fun n => sigma 1 n) hb).trans
    (sig3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [h]
  decide +kernel

private theorem not_dvd_637 : ¬ (sigma 1 (637 ^ 2) - 637 ^ 2) ∣ 637 ^ 2 - 1 :=
  not_dvd_sig4 (p := 7) (q := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem not_dvd_833 : ¬ (sigma 1 (833 ^ 2) - 833 ^ 2) ∣ 833 ^ 2 - 1 :=
  not_dvd_sig4 (p := 7) (q := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem not_dvd_847 : ¬ (sigma 1 (847 ^ 2) - 847 ^ 2) ∣ 847 ^ 2 - 1 :=
  not_dvd_sig4 (p := 11) (q := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem not_dvd_931 : ¬ (sigma 1 (931 ^ 2) - 931 ^ 2) ∣ 931 ^ 2 - 1 :=
  not_dvd_sig4 (p := 7) (q := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem not_dvd_1127 : ¬ (sigma 1 (1127 ^ 2) - 1127 ^ 2) ∣ 1127 ^ 2 - 1 :=
  not_dvd_sig4 (p := 7) (q := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem not_dvd_1183 : ¬ (sigma 1 (1183 ^ 2) - 1183 ^ 2) ∣ 1183 ^ 2 - 1 :=
  not_dvd_sig4 (p := 13) (q := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end Window235576_1200

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro b q lo hb_le hodd hb_nt hq_pr hq5 hgt _hq5_7 _h8 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨u, hu, v, hv, huv⟩ := hb_nt
  rw [Finset.mem_coe, Nat.mem_primeFactors] at hu hv
  obtain ⟨p1, p2, hp1, hp2, h1d, h2d, h12⟩ :
      ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 ∣ b ∧ p2 ∣ b ∧ p1 < p2 := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, hu.1, hv.1, hu.2.1, hv.2.1, h⟩
    · exact ⟨v, u, hv.1, hu.1, hv.2.1, hu.2.1, h⟩
  have prime_ge7 : ∀ r : ℕ, r.Prime → r ∣ b → 7 ≤ r := by
    intro r hr hrb
    have hr5 : 5 < r := lt_of_le_of_lt hq5 (hgt r hr hrb)
    by_contra hlt; push Not at hlt
    have : r = 6 := by omega
    subst this; exact absurd hr (by decide)
  have hp1_ge7 : 7 ≤ p1 := prime_ge7 p1 hp1 h1d
  have hmul_dvd : p1 * p2 ∣ b :=
    ((Nat.coprime_primes hp1 hp2).mpr (ne_of_lt h12)).mul_dvd_of_dvd_of_dvd h1d h2d
  obtain ⟨k, rfl⟩ := hmul_dvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hb0)
  by_cases hne : k = 1
  · subst k
    simp only [mul_one] at hb_le lo heq
    have lim : p2 < 172 := by
      have := Nat.mul_le_mul_right p2 hp1_ge7
      omega
    have small : p1 < 35 := by
      by_contra! h
      have := Nat.mul_le_mul h (show 35 ≤ p2 by omega)
      omega
    have nd := Window235576_1200.exclude small lim hp1_ge7 h12 lo hb_le
    rw [Window235576_1200.sigma_mul_primes hp1 hp2 h12.ne] at heq
    exact nd ⟨q, by rw [← heq, mul_comm]⟩
  · have h11 : 11 ≤ p2 := by
      have h8 : 8 ≤ p2 := by omega
      by_contra hlt; push Not at hlt
      interval_cases p2 <;> exact absurd hp2 (by decide)
    have h77 : 77 ≤ p1 * p2 := Nat.mul_le_mul hp1_ge7 h11
    obtain ⟨r, hrp, hrk⟩ := Nat.exists_prime_and_dvd hne
    have hr7 : 7 ≤ r := prime_ge7 r hrp (dvd_mul_of_dvd_right hrk _)
    have hr_le_k : r ≤ k := Nat.le_of_dvd hk_pos hrk
    have hk_le15 : k ≤ 15 := by
      have := Nat.mul_le_mul_right k h77
      omega
    obtain ⟨m, rfl⟩ := hrk
    have hm1 : m = 1 := by
      by_contra hm
      have hm0 : m ≠ 0 := by intro h; subst h; simp at hk_pos
      obtain ⟨r2, hr2p, hr2m⟩ := Nat.exists_prime_and_dvd hm
      have hr2_7 : 7 ≤ r2 := prime_ge7 r2 hr2p (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr2m r) _)
      have hr2_le : r2 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hr2m
      have : 49 ≤ r * m := Nat.mul_le_mul hr7 (hr2_7.trans hr2_le)
      omega
    subst m
    rw [mul_one] at lo hb_le heq hk_le15
    have hdvd : (ArithmeticFunction.sigma 1 ((p1 * p2 * r) ^ 2) - (p1 * p2 * r) ^ 2) ∣
        (p1 * p2 * r) ^ 2 - 1 := ⟨q, by rw [← heq, mul_comm]⟩
    interval_cases r
    · have hp1_le12 : p1 ≤ 12 := by
        by_contra! h
        have := Nat.mul_le_mul h (show 14 ≤ p2 by omega)
        omega
      interval_cases p1
      · have hp2_lo : 13 ≤ p2 := by omega
        have hp2_hi : p2 ≤ 24 := by omega
        interval_cases p2
        · exact Window235576_1200.not_dvd_637 (by simpa only [show 7 * 13 * 7 = 637 by rfl] using hdvd)
        · exact absurd hp2 (by decide)
        · exact absurd hp2 (by decide)
        · exact absurd hp2 (by decide)
        · exact Window235576_1200.not_dvd_833 (by simpa only [show 7 * 17 * 7 = 833 by rfl] using hdvd)
        · exact absurd hp2 (by decide)
        · exact Window235576_1200.not_dvd_931 (by simpa only [show 7 * 19 * 7 = 931 by rfl] using hdvd)
        · exact absurd hp2 (by decide)
        · exact absurd hp2 (by decide)
        · exact absurd hp2 (by decide)
        · exact Window235576_1200.not_dvd_1127 (by simpa only [show 7 * 23 * 7 = 1127 by rfl] using hdvd)
        · exact absurd hp2 (by decide)
      · exact absurd hp1 (by decide)
      · exact absurd hp1 (by decide)
      · exact absurd hp1 (by decide)
      · have hp2_lo : 12 ≤ p2 := by omega
        have hp2_hi : p2 ≤ 15 := by omega
        interval_cases p2
        · exact absurd hp2 (by decide)
        · exact Window235576_1200.not_dvd_1001 (by simpa only [show 11 * 13 * 7 = 1001 by rfl] using hdvd)
        · exact absurd hp2 (by decide)
        · exact absurd hp2 (by decide)
      · exact absurd hp1 (by decide)
    · exact absurd hrp (by decide)
    · exact absurd hrp (by decide)
    · exact absurd hrp (by decide)
    · have hp1_le9 : p1 ≤ 9 := by
        by_contra! h
        have := Nat.mul_le_mul h (show 11 ≤ p2 by omega)
        omega
      interval_cases p1
      · have hp2_hi : p2 ≤ 15 := by omega
        interval_cases p2
        · exact Window235576_1200.not_dvd_847 (by simpa only [show 7 * 11 * 11 = 847 by rfl] using hdvd)
        · exact absurd hp2 (by decide)
        · exact Window235576_1200.not_dvd_1001 (by simpa only [show 7 * 13 * 11 = 1001 by rfl] using hdvd)
        · exact absurd hp2 (by decide)
        · exact absurd hp2 (by decide)
      · exact absurd hp1 (by decide)
      · exact absurd hp1 (by decide)
    · exact absurd hrp (by decide)
    · have hp1_le9 : p1 ≤ 9 := by
        by_contra! h
        have := Nat.mul_le_mul h (show 11 ≤ p2 by omega)
        omega
      interval_cases p1
      · have hp2_hi : p2 ≤ 13 := by omega
        interval_cases p2
        · exact Window235576_1200.not_dvd_1001 (by simpa only [show 7 * 11 * 13 = 1001 by rfl] using hdvd)
        · exact absurd hp2 (by decide)
        · exact Window235576_1200.not_dvd_1183 (by simpa only [show 7 * 13 * 13 = 1183 by rfl] using hdvd)
      · exact absurd hp1 (by decide)
      · exact absurd hp1 (by decide)
    · exact absurd hrp (by decide)
    · exact absurd hrp (by decide)
