import OMAReductions.R_oeis_a256410_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 1216.
-/

namespace OMA.R_oeis_a256410_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a256410

def H1 : Prop :=
  ∀ m : ℕ, 608 < m → m ≤ 1216 → Odd (A166133 m) → 5 ≤ A166133 m →
    (A166133 m ^ 2 - 1) / 2 ∉ terms (m - 3)

def H2 : Prop :=
  ∀ m : ℕ, 1216 < m → Odd (A166133 m) → 5 ≤ A166133 m →
    (A166133 m ^ 2 - 1) / 2 ∉ terms (m - 3)

theorem main : H1 → H2 → OMA.R_oeis_a256410_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1216
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a256410_R1_H1_R1_H2_R1_H2_R1
