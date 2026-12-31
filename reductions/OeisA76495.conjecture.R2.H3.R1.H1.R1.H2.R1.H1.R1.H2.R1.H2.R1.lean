import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction Finset
open OMA.R_OeisA76495_conjecture_R2_H3_R1 in

def H1 : Prop :=
  ∀ m : ℕ, 600 < m → m ≤ 1200 → Odd m → IsSquare m → m.minFac = 5 → 5 ≤ m.primeFactors.card →
    12 ≤ m.factorization 5 → (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5) d ≠ -1) →
    3*sigma 1 m ≠ 4*m+5

def H2 : Prop :=
  ∀ m : ℕ, 1200 < m → Odd m → IsSquare m → m.minFac = 5 → 5 ≤ m.primeFactors.card →
    12 ≤ m.factorization 5 → (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5) d ≠ -1) →
    3*sigma 1 m ≠ 4*m+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1200
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
