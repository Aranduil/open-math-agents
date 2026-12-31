import OMAReductions.R_oeis_a351538_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_oeis_a351538_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction Finset
open scoped sigma

def H1 : Prop :=
  ∀ k : ℕ, 600 < k → k ≤ 1200 → OMA.S_oeis_a351538.InSeq k → (k / 2).primeFactors.card = 2 →
    ¬ IsSquare (k / 2) → ¬ Squarefree (k / 2) → OMA.S_oeis_a351538.A351555 k ≠ 0

def H2 : Prop :=
  ∀ k : ℕ, 1200 < k → OMA.S_oeis_a351538.InSeq k → (k / 2).primeFactors.card = 2 →
    ¬ IsSquare (k / 2) → ¬ Squarefree (k / 2) → OMA.S_oeis_a351538.A351555 k ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a351538_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1200
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a351538_R1_H1_R1_H2_R1_H2_R1
