import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2_H1_R1_H1_R1

/-!
Bisect H1 at d = 75.
-/

namespace OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2_H1_R1_H1_R1_H1_R1

open OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24
open scoped InnerProductSpace

def H1 : Prop :=
  ∀ d n : ℕ, d ≤ 75 → (d = 3 ∧ n = 39) ∨ (d = 4 ∧ n = 71) ∨ (d = 5 ∧ n = 125) →
  ¬ ∃ (t : Fin (n + 1) → ℝ) (z : Fin (n + 1) → EuclideanSpace ℝ (Fin (d + 1))),
    (∀ i, |t i| ≤ 1/2 ∧ t i ^ 2 + ‖z i‖ ^ 2 = 1) ∧
    ∀ i j, i ≠ j → t i * t j + ⟪z i, z j⟫_ℝ ≤ 1/2

def H2 : Prop :=
  ∀ d n : ℕ, 75 < d → d ≤ 150 → (d = 3 ∧ n = 39) ∨ (d = 4 ∧ n = 71) ∨ (d = 5 ∧ n = 125) →
  ¬ ∃ (t : Fin (n + 1) → ℝ) (z : Fin (n + 1) → EuclideanSpace ℝ (Fin (d + 1))),
    (∀ i, |t i| ≤ 1/2 ∧ t i ^ 2 + ‖z i‖ ^ 2 = 1) ∧
    ∀ i j, i ≠ j → t i * t j + ⟪z i, z j⟫_ℝ ≤ 1/2

theorem main : H1 → H2 → OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 d n hhi
  by_cases h : d ≤ 75
  · exact h1 d n h
  · exact h2 d n (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2_H1_R1_H1_R1_H1_R1
