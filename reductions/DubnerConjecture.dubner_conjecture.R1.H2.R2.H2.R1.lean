import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R2

/-!
Split tail 30000 < n at n = 31000.
-/

namespace OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 30000 < n → n ≤ 31000 → Even n → n % 6 ≠ 0 →
    ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n

/- The finite range `10000 < n ≤ 30000`, block by block. -/

def H2 : Prop :=
  ∀ n : ℕ, 31000 < n → Even n → n % 6 ≠ 0 →
    ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n

/- The finite range `10000 < n ≤ 30000`, block by block. -/

theorem main : H1 → H2 → OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 31000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H2_R1
