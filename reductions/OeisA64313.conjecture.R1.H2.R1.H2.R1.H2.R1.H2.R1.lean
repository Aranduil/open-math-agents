import OMAReductions.R_OeisA64313_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_OeisA64313_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, 600 < n → n ≤ 1200 → 5 ≤ n →
    12 * Real.pi * (k : ℝ) + Real.pi ^ 2 ≤ 3 * (n : ℝ) ^ 2 →
    1000 * (n : ℝ) ^ 2 * (12 * Real.pi * (k : ℝ) + Real.pi ^ 2) + 2172 * Real.pi ≤
      3000 * (n : ℝ) ^ 4

def H2 : Prop :=
  ∀ n k : ℕ, 1200 < n → 5 ≤ n →
    12 * Real.pi * (k : ℝ) + Real.pi ^ 2 ≤ 3 * (n : ℝ) ^ 2 →
    1000 * (n : ℝ) ^ 2 * (12 * Real.pi * (k : ℝ) + Real.pi ^ 2) + 2172 * Real.pi ≤
      3000 * (n : ℝ) ^ 4

theorem main : H1 → H2 → OMA.R_OeisA64313_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 1200
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_OeisA64313_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
