import OMAReductions.R_oeis_a364456_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_oeis_a364456_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a364456

def H1 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 300 → p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p

theorem main : H1 → H2 → OMA.R_oeis_a364456_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 300
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a364456_R1_H1_R1_H1_R1_H2_R1
