import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 124000.
-/

namespace OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 62000 < n → n ≤ 124000 → Even n → n % 6 = 0 →
    ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 124000 < n → Even n → n % 6 = 0 →
    ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n

theorem main : H1 → H2 → OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 124000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1
