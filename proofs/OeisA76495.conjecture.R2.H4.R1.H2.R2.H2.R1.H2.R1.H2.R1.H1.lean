import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1

open ArithmeticFunction Finset

private lemma odd_prime_sq_dvd_of_odd_sigma {n p : ℕ} (hn0 : n ≠ 0)
    (hodd : Odd (sigma 1 n)) (hp_mem : p ∈ n.primeFactors) (hp2 : p ≠ 2) : p ^ 2 ∣ n := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_mod : p % 2 = 1 := by
    have hgt := hp.two_le
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exfalso
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h21 | h2p
      · omega
      · exact hp2 h2p.symm
    · exact h1
  set e := n.factorization p
  have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
  have hpe_dvd : p ^ e ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr le_rfl
  have hnot : ¬ p ∣ n / p ^ e := by
    intro hdiv
    have h1 : p ^ (e + 1) ∣ n := by
      rw [pow_succ, ← Nat.mul_div_cancel' hpe_dvd]
      exact mul_dvd_mul_left (p ^ e) hdiv
    have hle := (hp.pow_dvd_iff_le_factorization hn0).mp h1
    omega
  have hcop : Nat.Coprime (p ^ e) (n / p ^ e) := (hp.coprime_iff_not_dvd.mpr hnot).pow_left e
  have hmul : sigma 1 n = sigma 1 (p ^ e) * sigma 1 (n / p ^ e) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hpe_dvd]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have hodd_pe : Odd (sigma 1 (p ^ e)) := by
    rw [hmul] at hodd
    exact (Nat.odd_mul.mp hodd).1
  have hsum_mod : ∀ k, (∑ i ∈ Finset.range k, p ^ i) % 2 = k % 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp_mod, one_pow]
      omega
  have hsig_mod : sigma 1 (p ^ e) % 2 = (e + 1) % 2 := by
    rw [sigma_apply_prime_pow hp]
    simpa [pow_one] using hsum_mod (e + 1)
  have hodd_mod : sigma 1 (p ^ e) % 2 = 1 := Nat.odd_iff.mp hodd_pe
  have he2 : 2 ≤ e := by omega
  exact (hp.pow_dvd_iff_le_factorization hn0).mpr he2

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ hcard hodd_sig h4 _ _ hodd_v2
  have hn0 : n ≠ 0 := by omega
  have hv2_ge2 : 2 ≤ n.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp (by simpa using h4)
  have hv2_ge3 : 3 ≤ n.factorization 2 := by
    rcases hodd_v2 with ⟨k, hk⟩
    omega
  have h8 : 2 ^ 3 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr hv2_ge3
  have h2_mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans (by decide : 2 ∣ 4) h4, hn0⟩
  have hcard_erase : 1 < (n.primeFactors.erase 2).card := by
    rw [Finset.card_erase_of_mem h2_mem]
    omega
  obtain ⟨p, hpS, q, hqS, hpq⟩ := Finset.one_lt_card.mp hcard_erase
  have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hpS
  have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hqS
  have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpS).1
  have hq2 : q ≠ 2 := (Finset.mem_erase.mp hqS).1
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_sq : p ^ 2 ∣ n := odd_prime_sq_dvd_of_odd_sigma hn0 hodd_sig hp_mem hp2
  have hq_sq : q ^ 2 ∣ n := odd_prime_sq_dvd_of_odd_sigma hn0 hodd_sig hq_mem hq2
  have h2p : Nat.Coprime (2 ^ 3) (p ^ 2) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow 3 2
  have h2q : Nat.Coprime (2 ^ 3) (q ^ 2) :=
    ((Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm).pow 3 2
  have hpq_cop : Nat.Coprime (p ^ 2) (q ^ 2) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow 2 2
  have hdvd : 2 ^ 3 * p ^ 2 * q ^ 2 ∣ n :=
    (h2q.mul_left hpq_cop).mul_dvd_of_dvd_of_dvd (h2p.mul_dvd_of_dvd_of_dvd h8 hp_sq) hq_sq
  have hle_n : 2 ^ 3 * p ^ 2 * q ^ 2 ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hp_ne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
  have hq_ne4 : q ≠ 4 := fun h => by subst h; exact absurd hq (by decide)
  have hprod : 15 ≤ p * q := by
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have hq5 : 5 ≤ q := by omega
      nlinarith
    · have hp5 : 5 ≤ p := by omega
      nlinarith
  have hbig : 1800 ≤ 2 ^ 3 * p ^ 2 * q ^ 2 := by nlinarith
  omega
