import OMAReductions.R_oeis_a400171_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Proof oeis-a400171.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1:
-- Vacuous: k is odd with at least 6 distinct prime factors, so
-- k ≥ ∏_{p ∈ k.primeFactors} p ≥ 3^6 = 729 > 602 ≥ k.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution :
    OMA.R_oeis_a400171_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi _ _ _ hcard _ hndvd2
  have hk0 : k ≠ 0 := by omega
  have hge3 : ∀ p ∈ k.primeFactors, 3 ≤ p := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    have h2 : 2 ≤ p := hprime.two_le
    by_contra hlt
    have : p = 2 := by omega
    subst this
    exact hndvd2 hdvd
  have hprod_le : ∏ p ∈ k.primeFactors, p ≤ k :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd k)
  have hpow_le : 3 ^ k.primeFactors.card ≤ ∏ p ∈ k.primeFactors, p := by
    calc 3 ^ k.primeFactors.card
        = ∏ _p ∈ k.primeFactors, 3 := by simp
      _ ≤ ∏ p ∈ k.primeFactors, p := Finset.prod_le_prod' hge3
  have h36 : 3 ^ 6 ≤ 3 ^ k.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
  norm_num at h36
  omega
