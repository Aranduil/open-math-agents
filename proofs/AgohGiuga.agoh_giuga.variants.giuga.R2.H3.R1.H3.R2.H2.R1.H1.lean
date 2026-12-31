import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H2_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R2.H2.R1
-- Credit: @Genbox
-- H1 := ∀ n : ℕ, n ≤ 300 → n.Composite → Squarefree n → Odd n → n % 12 = 11 →     n.primeFactors.card % 4 = 1 → 5000000 ≤ n.primeFactors.card →     (∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 12 = 11) →     (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →     (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →     (∃ k : ℕ, 4 ≤ k ∧ 4 ∣ k ∧ (k + n.primeFactors.card) % 144 = 1 ∧       ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) → False

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H2_R1.H1 := by
  intro n hn _ hsq _ _ _ hcard
  have h₉ : 9 ≤ n.primeFactors.card := le_trans (by decide : 9 ≤ 5000000) hcard
  have hbad : 2 ^ 9 ≤ (300 : ℕ) := calc
    2 ^ 9 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) h₉
    _ = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = n := Nat.prod_primeFactors_of_squarefree hsq
    _ ≤ 300 := hn
  exact False.elim ((by decide : ¬ (2 ^ 9 ≤ (300 : ℕ))) hbad)

