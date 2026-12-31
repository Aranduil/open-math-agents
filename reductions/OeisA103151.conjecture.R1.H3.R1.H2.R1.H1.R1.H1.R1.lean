import OMAReductions.R_OeisA103151_conjecture_R1_H3_R1_H2_R1_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H3_R1_H2_R1_H1_R1_H1_R1

open OeisA103151

def H1 : Prop :=
  ∀ p t : ℕ, p ≤ 150 → p.Prime → p ^ 2 = 12 * t + 1 →
    ¬ (6 * t + 1).Prime → ¬ (12 * t - 7).Prime →
    ∃ i j : ℕ, i + j = t ∧ 2 ≤ i ∧ 1 ≤ j ∧ (6 * i + 1).Prime ∧ (12 * j + 5).Prime

def H2 : Prop :=
  ∀ p t : ℕ, 150 < p → p ≤ 300 → p.Prime → p ^ 2 = 12 * t + 1 →
    ¬ (6 * t + 1).Prime → ¬ (12 * t - 7).Prime →
    ∃ i j : ℕ, i + j = t ∧ 2 ≤ i ∧ 1 ≤ j ∧ (6 * i + 1).Prime ∧ (12 * j + 5).Prime

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p t hhi
  by_cases h : p ≤ 150
  · exact h1 p t h
  · exact h2 p t (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA103151_conjecture_R1_H3_R1_H2_R1_H1_R1_H1_R1
