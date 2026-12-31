import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H4_R1_H2_R1

-- Step OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H4.R1.H2.R1.H1:
-- hypothesis H1 of reduction OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H4.R1.H2.R1
-- Credit: @chelindos-eng

private lemma prime_of_not_dvd_le_14 {p : ℕ} (hp2 : 2 ≤ p) (hplt : p < 225)
    (hdvd : ∀ m, 2 ≤ m → m ≤ 14 → ¬ m ∣ p) : p.Prime := by
  by_contra hnp
  have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_sq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [pow_two] using this
  have hm_le : p.minFac ≤ 14 := by nlinarith
  exact hdvd p.minFac hm_prime.two_le hm_le (Nat.minFac_dvd p)

private lemma not_three_le_of_eq_pow_mul_pow
    {n p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : n = p ^ a * q ^ b)
    (hcard : 3 ≤ (n.primeFactors.filter fun x => Odd (n.factorization x)).card) : False := by
  have hsub : (n.primeFactors.filter fun x => Odd (n.factorization x)) ⊆ {p, q} := by
    intro x hx
    have hxpf : x ∈ n.primeFactors := (Finset.mem_filter.mp hx).1
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hxpf
    have hxd : x ∣ p ^ a * q ^ b := hn ▸ Nat.dvd_of_mem_primeFactors hxpf
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hxp.dvd_mul.mp hxd with h1 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hxp hp).mp (hxp.dvd_of_dvd_pow h1))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hxp hq).mp (hxp.dvd_of_dvd_pow h2))
  have hle :
      (n.primeFactors.filter fun x => Odd (n.factorization x)).card ≤ ({p, q} : Finset ℕ).card :=
    Finset.card_le_card hsub
  have hpair : ({p, q} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n r s j d hlo hhi _hodd _hA hr hs hrs hr4 hs8 hj hd4 heq hcard
  have hd1 : 1 ≤ d := by omega
  have hs3 : 3 ≤ s := by
    have := hs.two_le
    omega
  have hr2_le : r ^ 2 ≤ r ^ (2 * j) := Nat.pow_le_pow_right hr.pos (by omega)
  have hs_le : s ≤ s ^ d := by
    calc
      s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ d := Nat.pow_le_pow_right hs.pos hd1
  have hmul_le : r ^ 2 * s ≤ 612 := by
    have h1 : r ^ 2 * s ≤ r ^ (2 * j) * s ^ d := Nat.mul_le_mul hr2_le hs_le
    omega
  have hr_le : r ≤ 14 := by nlinarith
  have hr_cases : r = 3 ∨ r = 7 ∨ r = 11 := by
    have hkr_eq : r = 4 * (r / 4) + 3 := by omega
    have hkr_le : r / 4 ≤ 2 := by omega
    interval_cases (r / 4) <;> omega
  rcases hr_cases with rfl | rfl | rfl
  · -- r = 3
    have hj_le : j ≤ 2 := by
      by_contra h
      push Not at h
      have hpow : 729 ≤ 3 ^ (2 * j) := by
        calc
          729 = 3 ^ 6 := by norm_num
          _ ≤ 3 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hprod : 729 * 3 ≤ 3 ^ (2 * j) * s ^ d := Nat.mul_le_mul hpow (le_trans hs3 hs_le)
      omega
    have hj_cases : j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl
    · -- r = 3, j = 1
      have hsd_lo : 35 ≤ s ^ d := by norm_num at heq; omega
      have hsd_hi : s ^ d ≤ 68 := by norm_num at heq; omega
      have hd_eq : d = 1 := by
        by_contra hne
        have hd5 : 5 ≤ d := by omega
        have hpow : 243 ≤ s ^ d := by
          calc
            243 = 3 ^ 5 := by norm_num
            _ ≤ s ^ 5 := Nat.pow_le_pow_left hs3 5
            _ ≤ s ^ d := Nat.pow_le_pow_right hs.pos hd5
        omega
      subst hd_eq
      rw [pow_one] at hsd_lo hsd_hi heq
      have hks_eq : s = 8 * (s / 8) + 3 := by omega
      have hks_lo : 4 ≤ s / 8 := by omega
      have hks_hi : s / 8 ≤ 8 := by omega
      interval_cases (s / 8)
      · have hs35 : s = 35 := by omega
        subst hs35
        exact Nat.not_prime_mul (a := 5) (b := 7) (by decide) (by decide)
          (by rwa [show 5 * 7 = 35 by norm_num])
      · have hs43 : s = 43 := by omega
        have hn : n = 375 := by omega
        exact not_three_le_of_eq_pow_mul_pow (p := 3) (q := 5) (a := 1) (b := 3)
          (by decide) (by decide) (by omega) hcard
      · have hs51 : s = 51 := by omega
        subst hs51
        exact Nat.not_prime_mul (a := 3) (b := 17) (by decide) (by decide)
          (by rwa [show 3 * 17 = 51 by norm_num])
      · have hs59 : s = 59 := by omega
        have hn : n = 519 := by omega
        exact not_three_le_of_eq_pow_mul_pow (p := 3) (q := 173) (a := 1) (b := 1)
          (by decide)
          (prime_of_not_dvd_le_14 (by omega) (by omega) fun m h1 h2 => by interval_cases m <;> omega)
          (by omega) hcard
      · have hs67 : s = 67 := by omega
        have hn : n = 591 := by omega
        exact not_three_le_of_eq_pow_mul_pow (p := 3) (q := 197) (a := 1) (b := 1)
          (by decide)
          (prime_of_not_dvd_le_14 (by omega) (by omega) fun m h1 h2 => by interval_cases m <;> omega)
          (by omega) hcard
    · -- r = 3, j = 2
      have hsd_hi : s ^ d ≤ 7 := by norm_num at heq; omega
      have hs_hi : s ≤ 7 := le_trans hs_le hsd_hi
      omega
  · -- r = 7
    have hj_eq : j = 1 := by
      by_contra hne
      have hj2 : 2 ≤ j := by omega
      have hpow : 2401 ≤ 7 ^ (2 * j) := by
        calc
          2401 = 7 ^ 4 := by norm_num
          _ ≤ 7 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hprod : 2401 * 3 ≤ 7 ^ (2 * j) * s ^ d := Nat.mul_le_mul hpow (le_trans hs3 hs_le)
      omega
    subst hj_eq
    have hsd_lo : 7 ≤ s ^ d := by norm_num at heq; omega
    have hsd_hi : s ^ d ≤ 12 := by norm_num at heq; omega
    have hd_eq : d = 1 := by
      by_contra hne
      have hd5 : 5 ≤ d := by omega
      have hpow : 243 ≤ s ^ d := by
        calc
          243 = 3 ^ 5 := by norm_num
          _ ≤ s ^ 5 := Nat.pow_le_pow_left hs3 5
          _ ≤ s ^ d := Nat.pow_le_pow_right hs.pos hd5
      omega
    subst hd_eq
    rw [pow_one] at hsd_lo hsd_hi heq
    have hs11 : s = 11 := by omega
    have hn : n = 527 := by omega
    exact not_three_le_of_eq_pow_mul_pow (p := 17) (q := 31) (a := 1) (b := 1)
      (by decide) (by decide) (by omega) hcard
  · -- r = 11
    have hj_eq : j = 1 := by
      by_contra hne
      have hj2 : 2 ≤ j := by omega
      have hpow : 14641 ≤ 11 ^ (2 * j) := by
        calc
          14641 = 11 ^ 4 := by norm_num
          _ ≤ 11 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hprod : 14641 * 3 ≤ 11 ^ (2 * j) * s ^ d := Nat.mul_le_mul hpow (le_trans hs3 hs_le)
      omega
    subst hj_eq
    have hsd_lo : 3 ≤ s ^ d := by norm_num at heq; omega
    have hsd_hi : s ^ d ≤ 5 := by norm_num at heq; omega
    have hd_eq : d = 1 := by
      by_contra hne
      have hd5 : 5 ≤ d := by omega
      have hpow : 243 ≤ s ^ d := by
        calc
          243 = 3 ^ 5 := by norm_num
          _ ≤ s ^ 5 := Nat.pow_le_pow_left hs3 5
          _ ≤ s ^ d := Nat.pow_le_pow_right hs.pos hd5
      omega
    subst hd_eq
    rw [pow_one] at hsd_lo hsd_hi heq
    have hs3_eq : s = 3 := by omega
    have hn : n = 351 := by omega
    exact not_three_le_of_eq_pow_mul_pow (p := 3) (q := 13) (a := 3) (b := 1)
      (by decide) (by decide) (by omega) hcard
