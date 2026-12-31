import OMAReductions.R_oeis_a330005_R1_H2_R1_H1_R1

/-!
Refine H2 at b = 300.
-/

namespace OMA.R_oeis_a330005_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a330005

def H1 : Prop :=
  ∀ b : ℕ, 150 < b → b ≤ 300 → b ≤ 300 → ∃ n : ℕ, ∃ S : Finset ℕ, b ≤ S.card ∧
    ∀ L ∈ S, EndsWithSquare (terms (n + 1)) L

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → b ≤ 300 → ∃ n : ℕ, ∃ S : Finset ℕ, b ≤ S.card ∧
    ∀ L ∈ S, EndsWithSquare (terms (n + 1)) L

theorem main : H1 → H2 → OMA.R_oeis_a330005_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 300
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a330005_R1_H2_R1_H1_R1_H2_R1
