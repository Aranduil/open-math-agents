import OMAReductions.R_oeis_a234429_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 at a = 150.
-/

namespace OMA.R_oeis_a234429_R1_H1_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a234429 (IsTerm)

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 150 → 13 ≤ a → 13 ≤ b - a →
    IsTerm (9 * a + 1) → IsTerm (9 * b + 1) → IsTerm (9 * (b - a) + 1)

def H2 : Prop :=
  ∀ a b : ℕ, 150 < a → a ≤ 300 → 13 ≤ a → 13 ≤ b - a →
    IsTerm (9 * a + 1) → IsTerm (9 * b + 1) → IsTerm (9 * (b - a) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a234429_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b hhi
  by_cases h : a ≤ 150
  · exact h1 a b h
  · exact h2 a b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a234429_R1_H1_R1_H2_R1_H2_R1_H1_R1
