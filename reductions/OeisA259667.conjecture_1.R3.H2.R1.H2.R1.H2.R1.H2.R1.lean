import OMAReductions.R_OeisA259667_conjecture_1_R3_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at w = 1200.
-/

namespace OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ w : ℕ, 600 < w → w ≤ 1200 → w % 3 = 2 →
    (∀ i : ℕ, i < 9 →
      ((2 * 4 ^ (3 * (w % 3 ^ 9)) - 1) / 3 ^ 2 % 3 ^ 9) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, 11 ≤ j ∧ (2 * 4 ^ (3 * w) - 1) / 3 ^ j % 3 = 2

def H2 : Prop :=
  ∀ w : ℕ, 1200 < w → w % 3 = 2 →
    (∀ i : ℕ, i < 9 →
      ((2 * 4 ^ (3 * (w % 3 ^ 9)) - 1) / 3 ^ 2 % 3 ^ 9) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, 11 ≤ j ∧ (2 * 4 ^ (3 * w) - 1) / 3 ^ j % 3 = 2

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 w hlo
  by_cases h : w ≤ 1200
  · exact h1 w hlo h
  · exact h2 w (Nat.lt_of_not_ge h)

end OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H2_R1_H2_R1_H2_R1
