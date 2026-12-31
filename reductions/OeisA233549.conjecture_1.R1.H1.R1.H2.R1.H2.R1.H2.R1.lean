import OMAReductions.R_OeisA233549_conjecture_1_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 44000.
-/

namespace OMA.R_OeisA233549_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 22000 < n → n ≤ 44000 → n ≤ 10000000 → 0 < OeisA233549.a n

def H2 : Prop :=
  ∀ n : ℕ, 44000 < n → n ≤ 10000000 → 0 < OeisA233549.a n

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 44000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA233549_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H2_R1
