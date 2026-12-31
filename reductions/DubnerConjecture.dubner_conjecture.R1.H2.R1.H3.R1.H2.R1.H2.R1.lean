import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 44000.
-/

namespace OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1

open DubnerConjecture

def H1 : Prop :=
  ∀ n : ℕ, 22000 < n → n ≤ 44000 → n % 6 = 4 →
    ¬ IsTwinPrime (n - 3) → ¬ IsTwinPrime (n - 5) → ¬ IsTwinPrime (n - 7) →
    ¬ IsTwinPrime (n - 11) → ¬ IsTwinPrime (n - 13) → ¬ IsTwinPrime (n - 17) →
    ¬ IsTwinPrime (n - 19) →
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧
      29 ≤ p ∧ 29 ≤ q ∧ p % 6 = 5 ∧ q % 6 = 5 ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 44000 < n → n % 6 = 4 →
    ¬ IsTwinPrime (n - 3) → ¬ IsTwinPrime (n - 5) → ¬ IsTwinPrime (n - 7) →
    ¬ IsTwinPrime (n - 11) → ¬ IsTwinPrime (n - 13) → ¬ IsTwinPrime (n - 17) →
    ¬ IsTwinPrime (n - 19) →
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧
      29 ≤ p ∧ 29 ≤ q ∧ p % 6 = 5 ∧ q % 6 = 5 ∧ p + q = n

theorem main : H1 → H2 → OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 44000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1
