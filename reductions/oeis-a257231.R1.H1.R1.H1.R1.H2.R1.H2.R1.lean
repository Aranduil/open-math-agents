import OMAReductions.R_oeis_a257231_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 4004012.
-/

namespace OMA.R_oeis_a257231_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a257231

def H1 : Prop :=
  ∀ p : ℕ, 2002006 < p → p ≤ 4004012 → p.Prime →
    (∃ k : ℕ, p < k ^ 2 ∧ k ^ 2 < nextPrime p) →
    (0 < a p ∧ IsSquare (a p))

def H2 : Prop :=
  ∀ p : ℕ, 4004012 < p → p.Prime →
    (∃ k : ℕ, p < k ^ 2 ∧ k ^ 2 < nextPrime p) →
    (0 < a p ∧ IsSquare (a p))

theorem main : H1 → H2 → OMA.R_oeis_a257231_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 4004012
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a257231_R1_H1_R1_H1_R1_H2_R1_H2_R1
