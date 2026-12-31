import OMAReductions.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1216.
-/

namespace OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

def H1 : Prop :=
  ∀ m : ℕ, 608 < m → m ≤ 1216 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n : ℝ) ^ (11 * m - 32) *
      Real.exp (sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }) ^
        (32 * m * n) ≤
      (walkCount n : ℝ) ^ (32 * m)

def H2 : Prop :=
  ∀ m : ℕ, 1216 < m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n : ℝ) ^ (11 * m - 32) *
      Real.exp (sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }) ^
        (32 * m * n) ≤
      (walkCount n : ℝ) ^ (32 * m)

theorem main : H1 → H2 → OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1216
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
