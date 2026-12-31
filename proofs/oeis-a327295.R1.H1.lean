import OMAReductions.R_oeis_a327295_R1

-- Even composite m: a prime p with p^c || m gives p^(c-1) | gcd(phi m, m) | e m, forcing e m <= 2;
-- e m = 1 fails mod 2, and e m = 2 (with 2 the maximal prime) fails mod 4.
namespace OMA.A327295Even
open OMA.S_oeis_a327295
theorem key : ∀ (m : ℕ), m % 2 = 0 → 4 < m → ¬ m.Prime → ¬ m ≡ e m [MOD Nat.totient m] := by
  intro m hev hm _ h
  have hm0 : m ≠ 0 := by omega
  have hd : ∀ d, d ∣ Nat.totient m → d ∣ m → d ∣ e m := by
    intro d h1 h2
    have h3 : m % d = e m % d := Nat.ModEq.of_dvd h1 h
    have h4 : m % d = 0 := Nat.mod_eq_zero_of_dvd h2
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hpow : ∀ p : ℕ, p.Prime → p ^ (m.factorization p - 1) ∣ e m := by
    intro p hp
    apply hd
    · rcases Nat.eq_zero_or_pos (m.factorization p) with hc | hc
      · rw [hc]; simp
      · have h1 : Nat.totient (p ^ m.factorization p) ∣ Nat.totient m :=
          Nat.totient_dvd_of_dvd (Nat.ordProj_dvd m p)
        rw [Nat.totient_prime_pow hp hc] at h1
        exact (dvd_mul_right _ _).trans h1
    · exact (pow_dvd_pow p (Nat.sub_le _ 1)).trans (Nat.ordProj_dvd m p)
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p0, hp0, hE⟩ := Finset.exists_mem_eq_sup _ hne m.factorization
  have hE' : e m = m.factorization p0 := hE
  have hp0p : p0.Prime := Nat.prime_of_mem_primeFactors hp0
  have hEpos : 1 ≤ e m := by
    rw [hE']
    exact (hp0p.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hp0)
  have hle : p0 ^ (e m - 1) ≤ e m := by
    have := hpow p0 hp0p
    rw [← hE'] at this
    exact Nat.le_of_dvd (by omega) this
  have h2le : 2 ^ (e m - 1) ≤ p0 ^ (e m - 1) := Nat.pow_le_pow_left hp0p.two_le _
  have hE2 : e m ≤ 2 := by
    by_contra hc
    obtain ⟨k, hk⟩ : ∃ k, e m = k + 3 := ⟨e m - 3, by omega⟩
    rw [hk] at hle h2le
    have : k < 2 ^ k := Nat.lt_two_pow_self
    have h5 : 2 ^ (k + 3 - 1) = 4 * 2 ^ k := by
      rw [show k + 3 - 1 = k + 2 by omega, pow_add]; ring
    omega
  have htev : 2 ∣ Nat.totient m := even_iff_two_dvd.mp (Nat.totient_even (by omega))
  rcases (show e m = 1 ∨ e m = 2 by omega) with h1 | h2
  · have := Nat.ModEq.of_dvd htev h
    unfold Nat.ModEq at this
    rw [h1] at this
    omega
  · have hp02 : p0 = 2 := by
      rw [h2] at hle
      have : p0 ≤ 2 := by simpa using hle
      have := hp0p.two_le
      omega
    have hf2 : m.factorization 2 = 2 := by rw [← hp02, ← hE', h2]; exact hp02.symm
    set k := m / 2 ^ m.factorization 2 with hk
    have hmk : m = 4 * k := by
      have := Nat.ordProj_mul_ordCompl_eq_self m 2
      rw [hf2] at this hk
      rw [hk]; omega
    have hcop : Nat.Coprime 2 k := by
      have := Nat.coprime_ordCompl Nat.prime_two hm0
      rwa [← hk] at this
    have hk1 : k ≠ 1 := by omega
    set q := k.minFac
    have hq : q.Prime := Nat.minFac_prime hk1
    have hqk : q ∣ k := Nat.minFac_dvd k
    have hq2 : q ≠ 2 := by
      intro hq2
      rw [hq2] at hqk
      exact absurd (Nat.Coprime.eq_one_of_dvd hcop hqk) (by norm_num)
    have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have h4q : 4 * q ∣ m := by rw [hmk]; exact Nat.mul_dvd_mul_left 4 hqk
    have hc4q : Nat.Coprime 4 q := by
      have := Nat.Coprime.pow_left 2 (Nat.coprime_comm.mp ((Nat.coprime_primes hq Nat.prime_two).mpr hq2))
      simpa using this
    have hphi : Nat.totient (4 * q) = 2 * (q - 1) := by
      rw [Nat.totient_mul hc4q, Nat.totient_prime hq]; rfl
    have h4 : 4 ∣ Nat.totient m := by
      have := Nat.totient_dvd_of_dvd h4q
      rw [hphi] at this
      refine Dvd.dvd.trans ?_ this
      obtain ⟨t, ht⟩ : ∃ t, q = 2 * t + 1 := ⟨q / 2, by omega⟩
      exact ⟨t, by rw [ht]; omega⟩
    have := Nat.ModEq.of_dvd h4 h
    unfold Nat.ModEq at this
    rw [h2] at this
    omega
end OMA.A327295Even

theorem OMA.solution : OMA.R_oeis_a327295_R1.H1 := OMA.A327295Even.key
