import OMAReductions.R_Green46_green_46_improve_upper_conjectured_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Green46_green_46_improve_upper_conjectured_R1_H2_R1_H1_R1_H1_R1

open scoped Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → ∃ N : ℕ, ∀ x : ℕ, N ≤ x → Green46.maxY x ≤ (x : ℝ) ^ (1 + 1 / ((k : ℝ) + 1))

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → ∃ N : ℕ, ∀ x : ℕ, N ≤ x → Green46.maxY x ≤ (x : ℝ) ^ (1 + 1 / ((k : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_Green46_green_46_improve_upper_conjectured_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Green46_green_46_improve_upper_conjectured_R1_H2_R1_H1_R1_H1_R1
