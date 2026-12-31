import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (550, 1100] at n = 825.
-/

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a241100
open Finset

def H1 : Prop :=
  ∀ n : ℕ, 550 < n → n ≤ 825 → (∀ t : ℕ, IsCandidate n t → 2 * 10 ^ (n - 1) ≤ t) →
    ∀ q : ℕ, IsCandidate n q → ∃ a : ℕ, 2 ≤ a ∧ a < 10 ∧
      (a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j).Prime ∧
      a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j ≤ q

def H2 : Prop :=
  ∀ n : ℕ, 825 < n → n ≤ 1100 → (∀ t : ℕ, IsCandidate n t → 2 * 10 ^ (n - 1) ≤ t) →
    ∀ q : ℕ, IsCandidate n q → ∃ a : ℕ, 2 ≤ a ∧ a < 10 ∧
      (a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j).Prime ∧
      a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j ≤ q

theorem main : H1 → H2 → OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 825
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
