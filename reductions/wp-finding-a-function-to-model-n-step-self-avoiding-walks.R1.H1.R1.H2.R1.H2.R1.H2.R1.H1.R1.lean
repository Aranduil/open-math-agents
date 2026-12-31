import OMAReductions.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at m = 456.
-/

namespace OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

def H1 : Prop :=
  ∀ m : ℕ, 304 < m → m ≤ 456 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n : ℝ) ^ (11 * m - 32) *
      Real.exp (sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }) ^
        (32 * m * n) ≤
      (walkCount n : ℝ) ^ (32 * m)

def H2 : Prop :=
  ∀ m : ℕ, 456 < m → m ≤ 608 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n : ℝ) ^ (11 * m - 32) *
      Real.exp (sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }) ^
        (32 * m * n) ≤
      (walkCount n : ℝ) ^ (32 * m)

theorem main : H1 → H2 → OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 456
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
