import OMAReductions.R_Mersenne_infinitely_many_mersenne_primes_R1

-- Reduction Mersenne.infinitely_many_mersenne_primes.R1.H2.R1 of step Mersenne.infinitely_many_mersenne_primes.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Mersenne_infinitely_many_mersenne_primes_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → ∃ p : ℕ, max N 3 ≤ p ∧
    ((2 : ℤ) ^ p - 1) ∣ ((fun x : ℤ => x ^ 2 - 2)^[p - 2] 4)

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → ∃ p : ℕ, max N 3 ≤ p ∧
    ((2 : ℤ) ^ p - 1) ∣ ((fun x : ℤ => x ^ 2 - 2)^[p - 2] 4)

theorem main : H1 → H2 →
    OMA.R_Mersenne_infinitely_many_mersenne_primes_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_Mersenne_infinitely_many_mersenne_primes_R1_H2_R1
