import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R2_H1_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R2_H1_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 75 → p.Prime → q.Prime → p < q → q % p ≠ 1 → ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    Squarefree ((q^p-1)/(q-1)) →
    ∃ r : ℕ, r.Prime ∧ r ∣ (q^p-1)/(q-1) ∧ orderOf (p : ZMod r) ≠ q

def H2 : Prop :=
  ∀ p q : ℕ, 75 < p → p ≤ 150 → p.Prime → q.Prime → p < q → q % p ≠ 1 → ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    Squarefree ((q^p-1)/(q-1)) →
    ∃ r : ℕ, r.Prime ∧ r ∣ (q^p-1)/(q-1) ∧ orderOf (p : ZMod r) ≠ q

theorem main : H1 → H2 → OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 p q hhi
  by_cases h : p ≤ 75
  · exact h1 p q h
  · exact h2 p q (Nat.lt_of_not_ge h) hhi

end OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R2_H1_R1_H1_R1_H1_R1
