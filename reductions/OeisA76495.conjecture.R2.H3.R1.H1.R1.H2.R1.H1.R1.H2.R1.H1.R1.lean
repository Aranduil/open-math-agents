import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at m = 450.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open ArithmeticFunction Finset
open OMA.R_OeisA76495_conjecture_R2_H3_R1 in

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 450 → Odd m → IsSquare m → m.minFac = 5 → 5 ≤ m.primeFactors.card →
    12 ≤ m.factorization 5 → (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5) d ≠ -1) →
    3*sigma 1 m ≠ 4*m+5

def H2 : Prop :=
  ∀ m : ℕ, 450 < m → m ≤ 600 → Odd m → IsSquare m → m.minFac = 5 → 5 ≤ m.primeFactors.card →
    12 ≤ m.factorization 5 → (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5) d ≠ -1) →
    3*sigma 1 m ≠ 4*m+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 450
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
