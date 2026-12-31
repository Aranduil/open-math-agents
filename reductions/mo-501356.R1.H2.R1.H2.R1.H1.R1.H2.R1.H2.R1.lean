import OMAReductions.R_mo_501356_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 4004000.
-/

namespace OMA.R_mo_501356_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_mo_501356

def H1 : Prop :=
  ∀ n : ℕ, 2002000 < n → n ≤ 4004000 → ∃ i j k m : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
        + 2 * squareIndexPrime m

def H2 : Prop :=
  ∀ n : ℕ, 4004000 < n → ∃ i j k m : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
        + 2 * squareIndexPrime m

theorem main : H1 → H2 → OMA.R_mo_501356_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4004000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_501356_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
