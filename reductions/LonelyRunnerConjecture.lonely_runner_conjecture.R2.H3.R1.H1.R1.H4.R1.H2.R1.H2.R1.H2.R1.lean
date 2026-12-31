import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1

/-!
Refine H2 at M = 1200.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ M a b c d e : ℕ, 600 < M → M ≤ 1200 → 1024 ≤ M → 0 < a → 0 < b → 0 < c → 0 < d → 0 < e →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' (M-6) 13 ++ [a,b,c,d,e],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

def H2 : Prop :=
  ∀ M a b c d e : ℕ, 1200 < M → 1024 ≤ M → 0 < a → 0 < b → 0 < c → 0 < d → 0 < e →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' (M-6) 13 ++ [a,b,c,d,e],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 M a b c d e hlo
  by_cases h : M ≤ 1200
  · exact h1 M a b c d e hlo h
  · exact h2 M a b c d e (Nat.lt_of_not_ge h)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
