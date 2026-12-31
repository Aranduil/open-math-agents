import OMAReductions.R_BalancedPrimes_balanced_primes_R1_H1_R2_H2_R1_H1_R1

-- Reduction BalancedPrimes.balanced_primes.R1.H1.R2.H2.R1.H1.R1.H2.R1 of step BalancedPrimes.balanced_primes.R1.H1.R2.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_BalancedPrimes_balanced_primes_R1_H1_R2_H2_R1_H1_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (B K : ℕ), B % 2 = 0 → B % 2 ≠ 0 → B ≤ 300 → 1 ≤ B → K < B → ∃ k ≥ max K 3, B * 2 ^ k ≤ k ^ 4 *
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun p => (p % 5 = 1 ∨ p % 5 = 2) ∧ (p % 6 = 1 ∨ p % 6 = 5) ∧
        Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))).card

/-- Second half. -/
def H2 : Prop :=
  ∀ (B K : ℕ), B % 2 ≠ 0 → B % 2 ≠ 0 → B ≤ 300 → 1 ≤ B → K < B → ∃ k ≥ max K 3, B * 2 ^ k ≤ k ^ 4 *
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun p => (p % 5 = 1 ∨ p % 5 = 2) ∧ (p % 6 = 1 ∨ p % 6 = 5) ∧
        Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))).card

theorem main : H1 → H2 →
    OMA.R_BalancedPrimes_balanced_primes_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro B K
  by_cases hc : B % 2 = 0
  · exact @h1 B K hc
  · exact @h2 B K hc

end OMA.R_BalancedPrimes_balanced_primes_R1_H1_R2_H2_R1_H1_R1_H2_R1
