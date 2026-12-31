import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1_H2_R1_H1_R1

private lemma no_odd_powerful_150_300 (c : ℕ) (hlo : 150 < c) (hhi : c ≤ 300) (hodd : Odd c)
    (hpow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (h3 : 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) : False := by
  obtain ⟨p, hp_mem, hp3⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h3
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpdvd : p ∣ c := Nat.dvd_of_mem_primeFactors hp_mem
  have hk2 : 2 ≤ c.factorization p := hpow p hp_mem
  have hpk : (p ^ c.factorization p) % 3 = 2 := by
    have := Nat.dvd_iff_mod_eq_zero.mp hp3
    omega
  have hmod : (p % 3) ^ c.factorization p % 3 = 2 := by
    rwa [← Nat.pow_mod]
  have hp3mod : p % 3 = 2 := by
    by_cases h0 : p % 3 = 0
    · rw [h0, zero_pow (by omega)] at hmod
      omega
    · by_cases h1 : p % 3 = 1
      · rw [h1, one_pow] at hmod
        omega
      · omega
  have hk3 : 3 ≤ c.factorization p := by
    by_contra hlt
    have hk_eq : c.factorization p = 2 := by omega
    rw [hp3mod, hk_eq] at hmod
    omega
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpdvd
    rcases hodd with ⟨m, hm⟩
    rcases hpdvd with ⟨k, hk⟩
    omega
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have hdiv : p ^ 3 ∣ c :=
    dvd_trans (Nat.pow_dvd_pow p hk3) (Nat.ordProj_dvd c p)
  have hp3_le : p ^ 3 ≤ 300 := le_trans (Nat.le_of_dvd (by omega) hdiv) hhi
  have hp_lt7 : p < 7 := by
    by_contra hge
    have h7 : 7 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hp_eq5 : p = 5 := by omega
  rw [hp_eq5] at hdiv
  rcases hodd with ⟨m, hm⟩
  rcases hdiv with ⟨q, hq⟩
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro c hlo hhi hodd hpow h3
  exact False.elim (no_odd_powerful_150_300 c hlo hhi hodd hpow h3)
