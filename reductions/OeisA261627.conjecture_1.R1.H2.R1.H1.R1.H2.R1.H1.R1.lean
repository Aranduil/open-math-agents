import OMAReductions.R_OeisA261627_conjecture_1_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (500001000, 1000002000] at m = 750001500.
-/

namespace OMA.R_OeisA261627_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 500001000 < m → m ≤ 750001500 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      q + r = 4 * m ∧ q + 2 * p = 2 * m + 1

def H2 : Prop :=
  ∀ m : ℕ, 750001500 < m → m ≤ 1000002000 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      q + r = 4 * m ∧ q + 2 * p = 2 * m + 1

theorem main : H1 → H2 → OMA.R_OeisA261627_conjecture_1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 750001500
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA261627_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H1_R1
