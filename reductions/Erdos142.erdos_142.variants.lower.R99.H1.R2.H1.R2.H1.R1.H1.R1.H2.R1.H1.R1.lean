import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1

open Real Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → k % 7 ≤ 3 → ∃ c η : ℝ, 0 < c ∧ 0 < η ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Finset ℕ, (B : Set ℕ).IsAPOfLengthFree k →
    ∀ j : ℕ, ((B.filter (fun n => n < 2 ^ (j + 1))).card : ℝ) ≤
      C * (2 ^ j * exp (-c * (log ((j : ℝ) + 1)) ^ (1 + η)))

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → k % 7 ≤ 3 → ∃ c η : ℝ, 0 < c ∧ 0 < η ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Finset ℕ, (B : Set ℕ).IsAPOfLengthFree k →
    ∀ j : ℕ, ((B.filter (fun n => n < 2 ^ (j + 1))).card : ℝ) ≤
      C * (2 ^ j * exp (-c * (log ((j : ℝ) + 1)) ^ (1 + η)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1
