import OMAReductions.R_OeisA219791_conjecture_1_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 10004000.
-/

namespace OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 5002000 < m → m ≤ 10004000 → ∃ d : ℕ, d < m ∧ Nat.Prime (16 * (m ^ 2 - d ^ 2) ^ 2 + 1)

def H2 : Prop :=
  ∀ m : ℕ, 10004000 < m → ∃ d : ℕ, d < m ∧ Nat.Prime (16 * (m ^ 2 - d ^ 2) ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 10004000
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H2_R1
