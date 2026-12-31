import OMAReductions.R_oeis_a330005_R1_H2_R1_H1_R1

/-!
Bisect H1 at b = 75.
-/

namespace OMA.R_oeis_a330005_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a330005

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 75 → ∃ n : ℕ, ∃ S : Finset ℕ, b ≤ S.card ∧
    ∀ L ∈ S, EndsWithSquare (terms (n + 1)) L

def H2 : Prop :=
  ∀ b : ℕ, 75 < b → b ≤ 150 → ∃ n : ℕ, ∃ S : Finset ℕ, b ≤ S.card ∧
    ∀ L ∈ S, EndsWithSquare (terms (n + 1)) L

theorem main : H1 → H2 → OMA.R_oeis_a330005_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 b hhi
  by_cases h : b ≤ 75
  · exact h1 b h
  · exact h2 b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a330005_R1_H2_R1_H1_R1_H1_R1
