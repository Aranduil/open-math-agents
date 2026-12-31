import OMAReductions.R_OeisA259667_conjecture_1_R3_H3_R1_H2_R1_H1_R1

/-!
Refine H2 at v = 300.
-/

namespace OMA.R_OeisA259667_conjecture_1_R3_H3_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ v w : ℕ, 150 < v → v ≤ 300 → v ≤ 300 → 8 ≤ v → w % 3 ≠ 0 →
    (∀ i : ℕ, i < 9 → (5702 * w % 19683) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, v + 10 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2

def H2 : Prop :=
  ∀ v w : ℕ, 300 < v → v ≤ 300 → 8 ≤ v → w % 3 ≠ 0 →
    (∀ i : ℕ, i < 9 → (5702 * w % 19683) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, v + 10 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R3_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 v w hlo
  by_cases h : v ≤ 300
  · exact h1 v w hlo h
  · exact h2 v w (Nat.lt_of_not_ge h)

end OMA.R_OeisA259667_conjecture_1_R3_H3_R1_H2_R1_H1_R1_H2_R1
