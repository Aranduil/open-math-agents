import OMAReductions.R_oeis_a143224_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a143224_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ p k : ℕ, 600 < p → p ≤ 1200 → p.Prime → Odd k → 3 ≤ k → 500 < (p ^ k).sqrt →
    ∃ q : ℕ, q.Prime ∧ (p ^ k).sqrt ^ 2 < q ∧ q < ((p ^ k).sqrt + 1) ^ 2

def H2 : Prop :=
  ∀ p k : ℕ, 1200 < p → p.Prime → Odd k → 3 ≤ k → 500 < (p ^ k).sqrt →
    ∃ q : ℕ, q.Prime ∧ (p ^ k).sqrt ^ 2 < q ∧ q < ((p ^ k).sqrt + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a143224_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p k hlo
  by_cases h : p ≤ 1200
  · exact h1 p k hlo h
  · exact h2 p k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a143224_R1_H2_R1_H2_R1_H2_R1_H2_R1
