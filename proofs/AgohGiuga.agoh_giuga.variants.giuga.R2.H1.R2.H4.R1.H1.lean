import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R2_H4_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R2.H4.R1.H1: hypothesis H1 of reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R2.H4.R1
-- Credit: @Genbox
-- H1 := ∀ n : ℕ, n ≤ 300 → n.Composite → Squarefree n → Odd n → 3 ∣ n →     Odd n.primeFactors.card → 37 ≤ n.primeFactors.card →     (∀ p ∈ n.primeFactors, p = 3 ∨ p % 3 = 2) →     (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →     (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →     (∃ k p q m D A L : ℕ,       1 ≤ k ∧ ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧       p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧       (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧       m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧       L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧       A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧       Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧       m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧       (A * p - m) * (A * q - m) = m ^ 2 - A ∧       q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧       2 * L ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ L.divisors.card ∧       (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧       2 ∣ L ∧ 4 ∣ n - 1 ∧ (∃ r ∈ m.primeFactors, r % 4 = 1) ∧       2 * m * L ≤ p * q ∧ A * L < q ∧ 2 * m * L < q ^ 2) →     False

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R2_H4_R1.H1 := by
  intro n hn _ hsq _ _ _ hcard
  have h₉ : 9 ≤ n.primeFactors.card := le_trans (by decide : 9 ≤ 37) hcard
  have hbad : 2 ^ 9 ≤ (300 : ℕ) := calc
    2 ^ 9 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) h₉
    _ = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = n := Nat.prod_primeFactors_of_squarefree hsq
    _ ≤ 300 := hn
  exact False.elim ((by decide : ¬ (2 ^ 9 ≤ (300 : ℕ))) hbad)

