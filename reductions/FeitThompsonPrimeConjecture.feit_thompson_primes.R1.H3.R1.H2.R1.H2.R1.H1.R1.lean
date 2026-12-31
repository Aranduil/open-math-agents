import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 150 → 3 ≤ p → p.Prime → q.Prime → p < q → q % p ≠ 1 →
    ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    (∀ r : ℕ, r.Prime → r ∣ ∑ i ∈ Finset.range p, q ^ i → q ∣ r - 1) →
    ¬ (∑ i ∈ Finset.range p, q ^ i) ∣ (∑ j ∈ Finset.range q, p ^ j)

def H2 : Prop :=
  ∀ p q : ℕ, 150 < p → p ≤ 300 → 3 ≤ p → p.Prime → q.Prime → p < q → q % p ≠ 1 →
    ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    (∀ r : ℕ, r.Prime → r ∣ ∑ i ∈ Finset.range p, q ^ i → q ∣ r - 1) →
    ¬ (∑ i ∈ Finset.range p, q ^ i) ∣ (∑ j ∈ Finset.range q, p ^ j)

theorem main : H1 → H2 → OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p q hhi
  by_cases h : p ≤ 150
  · exact h1 p q h
  · exact h2 p q (Nat.lt_of_not_ge h) hhi

end OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1_H2_R1_H1_R1
