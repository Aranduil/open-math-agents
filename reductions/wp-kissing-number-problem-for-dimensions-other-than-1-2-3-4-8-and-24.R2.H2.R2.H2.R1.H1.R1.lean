import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2_H2_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2_H2_R1_H1_R1

open OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24
open scoped InnerProductSpace

def H1 : Prop :=
  ∀ d n : ℕ, d ≤ 150 → (d = 3 ∧ n = 39) ∨ (d = 4 ∧ n = 71) ∨ (d = 5 ∧ n = 125) →
  ¬ ∃ (s : ℝ) (u v : Fin n → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d)),
    1/2 < s ∧ 4*s^2 ≤ 3 ∧
    (∀ i, -s ≤ u i ∧ u i ≤ 1/2 ∧ (1-s^2)*v i - s*u i ≤ 1/2 ∧
      u i ^ 2 + (1-s^2)*v i ^ 2 + ‖z i‖ ^ 2 = 1) ∧
    (∀ i j, i ≠ j → u i * u j + (1-s^2)*v i*v j + ⟪z i, z j⟫_ℝ ≤ 1/2) ∧
    ∃ k, 2*s^2 - 1 ≤ u k ∧ (1-s^2)*v k - s*u k ≤ -s ∧
      ∀ i, (1-s^2)*v k - s*u k ≤ (1-s^2)*v i - s*u i

def H2 : Prop :=
  ∀ d n : ℕ, 150 < d → d ≤ 300 → (d = 3 ∧ n = 39) ∨ (d = 4 ∧ n = 71) ∨ (d = 5 ∧ n = 125) →
  ¬ ∃ (s : ℝ) (u v : Fin n → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d)),
    1/2 < s ∧ 4*s^2 ≤ 3 ∧
    (∀ i, -s ≤ u i ∧ u i ≤ 1/2 ∧ (1-s^2)*v i - s*u i ≤ 1/2 ∧
      u i ^ 2 + (1-s^2)*v i ^ 2 + ‖z i‖ ^ 2 = 1) ∧
    (∀ i j, i ≠ j → u i * u j + (1-s^2)*v i*v j + ⟪z i, z j⟫_ℝ ≤ 1/2) ∧
    ∃ k, 2*s^2 - 1 ≤ u k ∧ (1-s^2)*v k - s*u k ≤ -s ∧
      ∀ i, (1-s^2)*v k - s*u k ≤ (1-s^2)*v i - s*u i

theorem main : H1 → H2 → OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 d n hhi
  by_cases h : d ≤ 150
  · exact h1 d n h
  · exact h2 d n (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2_H2_R1_H1_R1
