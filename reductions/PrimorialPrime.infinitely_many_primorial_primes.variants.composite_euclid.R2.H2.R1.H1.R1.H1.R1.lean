import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → (EuclidNumbers.Euclid n).Composite →
    ∃ m : ℕ, n < m ∧ (EuclidNumbers.Euclid m).Composite

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → (EuclidNumbers.Euclid n).Composite →
    ∃ m : ℕ, n < m ∧ (EuclidNumbers.Euclid m).Composite

theorem main : H1 → H2 → OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 75
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1_H1_R1_H1_R1
