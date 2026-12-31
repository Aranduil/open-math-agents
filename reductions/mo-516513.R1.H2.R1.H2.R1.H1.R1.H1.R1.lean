import OMAReductions.R_mo_516513_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_mo_516513_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.R_mo_516513_R1

def H1 : Prop :=
  ∀ p m : ℕ, p ≤ 75 → p.Prime → 5 ≤ p → (∀ q, q.Prime → q ∣ m → p ≤ q) →
    Odd m → Squarefree m → ¬ p ∣ m → ¬ m.Abundant →
    p*(2*m-ArithmeticFunction.sigma 1 m) < ArithmeticFunction.sigma 1 m →
    (∀ d ∈ (m*p).properDivisors, ¬ d.Abundant) →
    ∃ t ≤ m, Odd t ∧ (∃ a ⊆ m.divisors, ∑ d ∈ a, d = (p*t+1)/2) ∧
      (∃ b ⊆ m.divisors, ∑ d ∈ b, d = (m-t)/2)

def H2 : Prop :=
  ∀ p m : ℕ, 75 < p → p ≤ 150 → p.Prime → 5 ≤ p → (∀ q, q.Prime → q ∣ m → p ≤ q) →
    Odd m → Squarefree m → ¬ p ∣ m → ¬ m.Abundant →
    p*(2*m-ArithmeticFunction.sigma 1 m) < ArithmeticFunction.sigma 1 m →
    (∀ d ∈ (m*p).properDivisors, ¬ d.Abundant) →
    ∃ t ≤ m, Odd t ∧ (∃ a ⊆ m.divisors, ∑ d ∈ a, d = (p*t+1)/2) ∧
      (∃ b ⊆ m.divisors, ∑ d ∈ b, d = (m-t)/2)

theorem main : H1 → H2 → OMA.R_mo_516513_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p m hhi
  by_cases h : p ≤ 75
  · exact h1 p m h
  · exact h2 p m (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_516513_R1_H2_R1_H2_R1_H1_R1_H1_R1
