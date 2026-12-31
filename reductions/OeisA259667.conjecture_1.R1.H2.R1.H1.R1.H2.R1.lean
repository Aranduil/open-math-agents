import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → (k % 18 = 5 ∨ k % 18 = 17) → OeisA259667.a (2 ^ k - 1) = 1 → k = 5

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → (k % 18 = 5 ∨ k % 18 = 17) → OeisA259667.a (2 ^ k - 1) = 1 → k = 5

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1
