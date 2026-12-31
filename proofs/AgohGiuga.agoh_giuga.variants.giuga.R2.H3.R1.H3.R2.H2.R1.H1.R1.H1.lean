import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H2_R1_H1_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R2.H2.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, n ≤ 150 → n.Composite → Squarefree n → Odd n → n % 12 = 11 →     n.primeFactors.card % 4 = 1 → 5000000 ≤ n.primeFactors.card →     (∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 12 = 11) →     (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →     (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →     (∃ k : ℕ, 4 ≤ k ∧ 4 ∣ k ∧ (k + n.primeFactors.card) % 144 = 1 ∧       ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) → False

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H2_R1_H1_R1.H1 := by
  intro n hn _ hs _ _ _ hc
  have h := Finset.pow_card_le_prod n.primeFactors (fun p => p) 2
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  rw [Nat.prod_primeFactors_of_squarefree hs] at h
  have := Nat.lt_two_pow_self (n := n.primeFactors.card)
  omega
