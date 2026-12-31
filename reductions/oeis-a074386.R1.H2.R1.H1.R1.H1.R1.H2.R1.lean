import OMAReductions.R_oeis_a074386_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_oeis_a074386_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p q k : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → q.Prime → p < q → 3 ≤ k →
    (q ^ 4 + q ^ 3 + q ^ 2 + q + 1).Prime →
    (∑ i ∈ range (k + k + 1), p ^ i) ≠ q ^ 4 + q ^ 3 + q ^ 2 + q + 1

def H2 : Prop :=
  ∀ p q k : ℕ, 300 < p → p ≤ 300 → p.Prime → q.Prime → p < q → 3 ≤ k →
    (q ^ 4 + q ^ 3 + q ^ 2 + q + 1).Prime →
    (∑ i ∈ range (k + k + 1), p ^ i) ≠ q ^ 4 + q ^ 3 + q ^ 2 + q + 1

theorem main : H1 → H2 → OMA.R_oeis_a074386_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p q k hlo
  by_cases h : p ≤ 300
  · exact h1 p q k hlo h
  · exact h2 p q k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a074386_R1_H2_R1_H1_R1_H1_R1_H2_R1
