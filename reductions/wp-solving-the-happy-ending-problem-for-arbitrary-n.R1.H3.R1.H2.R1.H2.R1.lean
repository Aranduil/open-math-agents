import OMAReductions.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H3_R1_H2_R1

/-!
Refine H2 at N = 1228.
-/

namespace OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H3_R1_H2_R1_H2_R1

open OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n

def H1 : Prop :=
  ∀ N : ℕ, 614 < N → N ≤ 1228 → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    S.card = 1 + 2 ^ (N - 2) → GeneralPosition S → ∃ T ⊆ S, T.card = N ∧ ConvexPosition T

def H2 : Prop :=
  ∀ N : ℕ, 1228 < N → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    S.card = 1 + 2 ^ (N - 2) → GeneralPosition S → ∃ T ⊆ S, T.card = N ∧ ConvexPosition T

theorem main : H1 → H2 → OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 1228
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H3_R1_H2_R1_H2_R1
