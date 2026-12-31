import OMAReductions.R_oeis_a370789_R1_H1_R1_H1_R1

-- Proof oeis-a370789.R1.H1.R1.H1.R1.H1:
-- Vacuous: if n ≤ 300 is odd and d < n is a proper square divisor divisible by 3
-- that is not a prime power, then d = m^2 where m is odd, divisible by 3, and
-- has another odd prime factor ≥ 5, so m ≥ 15, d ≥ 225, and n ≥ 3 * d ≥ 675 > 300.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a370789_R1_H1_R1_H1_R1.H1 := by
  intro n hn hodd _ d hd _ hdlt h3d hnpp hsq _
  have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hd_ne : d ≠ 0 := by rintro rfl; simp at hdn; subst hdn; simp at hodd
  have hd_odd : Odd d := by
    by_contra hne
    have hev : Even d := Nat.not_odd_iff_even.mp hne
    exact (Nat.not_even_iff_odd.mpr hodd) (hev.trans_dvd hdn)
  obtain ⟨m, rfl⟩ := hsq
  have hm_odd : Odd m := by
    by_contra hne
    exact (Nat.not_even_iff_odd.mpr hd_odd) ((Nat.not_odd_iff_even.mp hne).mul_right m)
  have hm3 : 3 ∣ m := Nat.prime_three.dvd_of_dvd_pow (by rw [pow_two]; exact h3d)
  obtain ⟨t, ht⟩ := hm3
  have ht_odd : Odd t := by
    by_contra hne
    exact (Nat.not_even_iff_odd.mpr hm_odd) (ht ▸ (Nat.not_odd_iff_even.mp hne).mul_left 3)
  have hq : ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ q ≠ 3 := by
    by_contra hno
    push Not at hno
    -- Then every prime factor of m is 3, so m = 3^a and m*m = 3^(2*a) is a prime power!
    have hm_ne : m ≠ 0 := by rintro rfl; simp at hm_odd
    have hsub : m.primeFactors ⊆ {3} := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ 3 * t := ht ▸ Nat.dvd_of_mem_primeFactors hp
      rcases hpp.dvd_mul.mp hpdvd with h | h
      · exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp h)
      · exact Finset.mem_singleton.mpr (hno p hpp h)
    have hmeq : m = 3 ^ m.factorization 3 := by
      have hprod : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
        rw [← Nat.support_factorization]
        exact Nat.prod_factorization_pow_eq_self hm_ne
      have h3m : 3 ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ht ▸ dvd_mul_right 3 t, hm_ne⟩
      have heq : m.primeFactors = {3} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h3m)
      rw [heq, Finset.prod_singleton] at hprod
      exact hprod.symm
    have h3m : 3 ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ht ▸ dvd_mul_right 3 t, hm_ne⟩
    have hpos : 0 < m.factorization 3 :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    apply hnpp
    have hpow_eq : m * m = 3 ^ (2 * m.factorization 3) := by
      calc m * m = 3 ^ m.factorization 3 * 3 ^ m.factorization 3 := by rw [← hmeq]
        _ = 3 ^ (m.factorization 3 + m.factorization 3) := by rw [← pow_add]
        _ = 3 ^ (2 * m.factorization 3) := by rw [two_mul]
    rw [hpow_eq]
    exact Nat.prime_three.isPrimePow.pow (by omega)
  obtain ⟨q, hqp, hqt, hq3⟩ := hq
  have hq5 : 5 ≤ q := by
    have h2 := hqp.two_le
    have hqo := hqp.odd_of_ne_two fun h2e => by
      subst h2e; exact (Nat.not_even_iff_odd.mpr ht_odd) (even_iff_two_dvd.mpr hqt)
    have := Nat.odd_iff.mp hqo
    omega
  have ht5 : 5 ≤ t := hq5.trans (Nat.le_of_dvd (by rcases ht_odd with ⟨u, hu⟩; omega) hqt)
  have hm15 : 15 ≤ m := by omega
  have hd225 : 225 ≤ m * m := by nlinarith
  obtain ⟨c, hc⟩ := hdn
  have hc_odd : Odd c := by
    by_contra hne
    exact (Nat.not_even_iff_odd.mpr hodd) (hc ▸ (Nat.not_odd_iff_even.mp hne).mul_left (m * m))
  have hc3 : 3 ≤ c := by
    have := Nat.odd_iff.mp hc_odd
    have hc_ne1 : c ≠ 1 := by rintro rfl; omega
    omega
  nlinarith
