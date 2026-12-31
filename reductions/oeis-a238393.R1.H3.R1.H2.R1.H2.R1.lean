import OMAReductions.R_oeis_a238393_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a238393_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a238393

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → ∃ k, 0 < k ∧ k < n ∧ (2 * p k * p n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → ∃ k, 0 < k ∧ k < n ∧ (2 * p k * p n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a238393_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a238393_R1_H3_R1_H2_R1_H2_R1
