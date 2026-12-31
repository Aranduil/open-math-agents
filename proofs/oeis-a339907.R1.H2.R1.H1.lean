import OMAReductions.R_oeis_a339907_R1_H2_R1

-- Step oeis-a339907.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a339907.R1.H2.R1
-- Credit: @leonardofz
-- H1 := ∀ n k : ℕ, n ≤ 300 → Odd n → Squarefree n → 15 ≤ n.primeFactors.card →     2 ≤ k → (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) → k * Nat.totient n ≠ n - 1

theorem OMA.solution : OMA.R_oeis_a339907_R1_H2_R1.H1 := by
  intro n k hn hodd _ hcard _ _
  exfalso
  have hpos : 0 < n := by
    rcases hodd with ⟨m, rfl⟩
    omega
  have hprod_le : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n)
  have h2_le : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    calc 2 ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p := by
          apply Finset.prod_le_prod'
          intro p hp
          exact (Nat.prime_of_mem_primeFactors hp).two_le
  have hpow : 2 ^ 15 ≤ 2 ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by omega) hcard
  omega
