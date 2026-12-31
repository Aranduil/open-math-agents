import OMAReductions.R_OeisA109845_conjecture_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at b = 75.
-/

namespace OMA.R_OeisA109845_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OeisA109845

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 75 → ∃ n > b, 1 < a n ∧ (2 : ZMod (a n)) ^ (a n - 1) = 1

def H2 : Prop :=
  ∀ b : ℕ, 75 < b → b ≤ 150 → ∃ n > b, 1 < a n ∧ (2 : ZMod (a n)) ^ (a n - 1) = 1

theorem main : H1 → H2 → OMA.R_OeisA109845_conjecture_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 b hhi
  by_cases h : b ≤ 75
  · exact h1 b h
  · exact h2 b (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA109845_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1
