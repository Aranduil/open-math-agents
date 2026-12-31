import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1_H2_R1

-- Reduction PrimorialPrime.infinitely_many_primorial_primes.R1.H1.R1.H2.R1.H2.R1 of step PrimorialPrime.infinitely_many_primorial_primes.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → 300 < N → ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) - 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → 300 < N → ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) - 1).Prime

theorem main : H1 → H2 →
    OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1_H2_R1_H2_R1
