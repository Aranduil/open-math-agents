import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R2_H4_R1_H1_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R2.H4.R1.H1.R1.H2: hypothesis H2 of reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R2.H4.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ n : ℕ, 150 < n → n ≤ 300 → n.Composite → Squarefree n → Odd n → 3 ∣ n →     Odd n.primeFactors.card → 37 ≤ n.primeFactors.card →     (∀ p ∈ n.primeFactors, p = 3 ∨ p % 3 = 2) →     (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →     (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →     (∃ k p q m D A L : ℕ,       1 ≤ k ∧ ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧       p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧       (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧       m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧       L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧       A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧       Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧       m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧       (A * p - m) * (A * q - m) = m ^ 2 - A ∧       q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧       2 * L ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ L.divisors.card ∧       (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧       2 ∣ L ∧ 4 ∣ n - 1 ∧ (∃ r ∈ m.primeFactors, r % 4 = 1) ∧       2 * m * L ≤ p * q ∧ A * L < q ∧ 2 * m * L < q ^ 2) →     False

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R2_H4_R1_H1_R1.H2 := by
  intro n _ hn _ hs _ _ _ hc
  have h := Finset.pow_card_le_prod n.primeFactors (fun p => p) 2
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  rw [Nat.prod_primeFactors_of_squarefree hs] at h
  exact absurd (Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) hc) (Nat.le_trans h hn)) (by decide)
