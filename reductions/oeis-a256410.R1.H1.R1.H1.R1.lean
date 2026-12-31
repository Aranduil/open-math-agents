import OMAReductions.R_oeis_a256410_R1_H1_R1

/-!
Bisect H1 band [4, 304] at m = 154.
-/

namespace OMA.R_oeis_a256410_R1_H1_R1_H1_R1

open OMA.S_oeis_a256410

def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → m ≤ 154 → Odd (A166133 m) → 5 ≤ A166133 m →
    (A166133 m ^ 2 - 1) / 2 ∉ terms (m - 3)

def H2 : Prop :=
  ∀ m : ℕ, 154 < m → m ≤ 304 → Odd (A166133 m) → 5 ≤ A166133 m →
    (A166133 m ^ 2 - 1) / 2 ∉ terms (m - 3)

theorem main : H1 → H2 → OMA.R_oeis_a256410_R1_H1_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 154
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a256410_R1_H1_R1_H1_R1
