import OMAReductions.R_OeisA219791_conjecture_1_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (2501000, 5002000] at m = 3751500.
-/

namespace OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 2501000 < m → m ≤ 3751500 → ∃ d : ℕ, d < m ∧ Nat.Prime (16 * (m ^ 2 - d ^ 2) ^ 2 + 1)

def H2 : Prop :=
  ∀ m : ℕ, 3751500 < m → m ≤ 5002000 → ∃ d : ℕ, d < m ∧ Nat.Prime (16 * (m ^ 2 - d ^ 2) ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 3751500
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H1_R1
