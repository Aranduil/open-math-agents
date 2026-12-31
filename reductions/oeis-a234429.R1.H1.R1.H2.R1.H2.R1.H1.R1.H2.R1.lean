import OMAReductions.R_oeis_a234429_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_oeis_a234429_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a234429 (IsTerm)

def H1 : Prop :=
  ∀ a b : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 13 ≤ a → 13 ≤ b - a →
    IsTerm (9 * a + 1) → IsTerm (9 * b + 1) → IsTerm (9 * (b - a) + 1)

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → a ≤ 300 → 13 ≤ a → 13 ≤ b - a →
    IsTerm (9 * a + 1) → IsTerm (9 * b + 1) → IsTerm (9 * (b - a) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a234429_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 a b hlo
  by_cases h : a ≤ 300
  · exact h1 a b hlo h
  · exact h2 a b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a234429_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
