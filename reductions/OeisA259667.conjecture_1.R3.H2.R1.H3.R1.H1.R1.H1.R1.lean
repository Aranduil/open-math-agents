import OMAReductions.R_OeisA259667_conjecture_1_R3_H2_R1_H3_R1_H1_R1

/-!
Bisect H1 at v = 75.
-/

namespace OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ v w : ℕ, v ≤ 75 → 2 ≤ v → v < 4 → w % 3 = 2 →
    (∀ i : ℕ, i < 9 →
      ((2 * 4 ^ (3 ^ v * (w % 3 ^ 9)) - 1) / 3 ^ (v + 1) % 3 ^ 9) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, v + 10 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2

def H2 : Prop :=
  ∀ v w : ℕ, 75 < v → v ≤ 150 → 2 ≤ v → v < 4 → w % 3 = 2 →
    (∀ i : ℕ, i < 9 →
      ((2 * 4 ^ (3 ^ v * (w % 3 ^ 9)) - 1) / 3 ^ (v + 1) % 3 ^ 9) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, v + 10 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 v w hhi
  by_cases h : v ≤ 75
  · exact h1 v w h
  · exact h2 v w (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H3_R1_H1_R1_H1_R1
