import OMAReductions.R_oeis_a307213_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_oeis_a307213_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a307213 (start)

def H1 : Prop :=
  ∀ a b : ℕ, 600 < a → a ≤ 1200 → a.Prime → b.Prime → a < b → a < 132000000000000000000 →
    (∀ p : ℕ, a < p → p < b → ¬ p.Prime) → b - a ≤ 1854

def H2 : Prop :=
  ∀ a b : ℕ, 1200 < a → a.Prime → b.Prime → a < b → a < 132000000000000000000 →
    (∀ p : ℕ, a < p → p < b → ¬ p.Prime) → b - a ≤ 1854

theorem main : H1 → H2 → OMA.R_oeis_a307213_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b hlo
  by_cases h : a ≤ 1200
  · exact h1 a b hlo h
  · exact h2 a b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a307213_R1_H2_R1_H1_R1_H2_R1_H2_R1
