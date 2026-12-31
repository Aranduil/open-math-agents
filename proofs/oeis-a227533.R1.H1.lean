import OMAReductions.R_oeis_a227533_R1

-- Closed case: m = rad(2n) * ((2n)^(K+2) / K) with K = prod (p - 1) has totient (2n)^(K+2).
namespace OMA.A227533Closed
theorem key (n : ℕ) (hn : 0 < n) (hc : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 * n → q ∣ p - 1 → q ∣ 2 * n) :
    ∃ e : ℕ, 1 < e ∧ OMA.S_oeis_a227533.IsTotient ((2 * n) ^ e) := by
  set N := 2 * n with hNdef
  have hN : N ≠ 0 := by omega
  set P := N.primeFactors
  set R := ∏ p ∈ P, p with hR
  set K := ∏ p ∈ P, (p - 1) with hK
  have hK0 : K ≠ 0 := by
    rw [hK, Finset.prod_ne_zero_iff]
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hKdvd : K ∣ N ^ K := by
    rw [← Nat.factorization_le_iff_dvd hK0 (pow_ne_zero _ hN)]
    intro q
    by_cases hq : q.Prime
    · by_cases hqK : q ∣ K
      · have hqN : q ∣ N := by
          obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqK
          exact hc p q (Nat.prime_of_mem_primeFactors hp) hq (Nat.dvd_of_mem_primeFactors hp) hqp
        rw [Nat.factorization_pow]
        simp only [Finsupp.smul_apply, smul_eq_mul]
        have h1 : 1 ≤ N.factorization q := (hq.dvd_iff_one_le_factorization hN).mp hqN
        have h2 := Nat.factorization_lt q hK0
        nlinarith
      · rw [Nat.factorization_eq_zero_of_not_dvd hqK]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  have hRdvd : R ∣ N := Nat.prod_primeFactors_dvd N
  have hR0 : 0 < R := Nat.pos_of_ne_zero (fun h => hN (Nat.eq_zero_of_zero_dvd (h ▸ hRdvd)))
  refine ⟨K + 2, by omega, ?_⟩
  have hKe : K ∣ N ^ (K + 2) := hKdvd.trans (pow_dvd_pow _ (by omega))
  obtain ⟨Q, hQ⟩ := hKe
  have hQ0 : Q ≠ 0 := by
    rintro rfl; simp at hQ; exact hN hQ
  refine ⟨R * Q, ?_⟩
  have hm0 : R * Q ≠ 0 := Nat.mul_ne_zero hR0.ne' hQ0
  have hPF : (R * Q).primeFactors = P := by
    ext q
    constructor
    · intro hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have : R * Q ∣ N * N ^ (K + 2) := by
        apply Nat.mul_dvd_mul hRdvd
        exact ⟨K, by rw [hQ]; ring⟩
      have h3 : q ∣ N * N ^ (K + 2) := hqd.trans this
      have h4 : q ∣ N := by
        rcases (Nat.Prime.dvd_mul hqp).mp h3 with h | h
        · exact h
        · exact hqp.dvd_of_dvd_pow h
      exact Nat.mem_primeFactors.mpr ⟨hqp, h4, hN⟩
    · intro hq
      have : q ∣ R := Finset.dvd_prod_of_mem _ hq
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, this.trans (dvd_mul_right _ _), hm0⟩
  have ht := Nat.totient_mul_prod_primeFactors (R * Q)
  rw [hPF] at ht
  rw [← hR, ← hK] at ht
  have : Nat.totient (R * Q) * R = N ^ (K + 2) * R := by
    rw [ht, hQ]; ring
  exact Nat.eq_of_mul_eq_mul_right hR0 this

end OMA.A227533Closed

theorem OMA.solution : OMA.R_oeis_a227533_R1.H1 := fun n hn hc => OMA.A227533Closed.key n hn hc
