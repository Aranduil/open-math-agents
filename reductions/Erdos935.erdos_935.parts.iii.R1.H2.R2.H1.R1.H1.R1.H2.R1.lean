import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1

/-!
Refine H2 at d = 300.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  ∀ d t y : ℕ, 150 < d → d ≤ 300 → d ≤ 300 → 1 < d → Squarefree d → 0 < y → t^2 = 1 + d*y^2 → IsSquare t →
    ∃ u v : ℕ, 0 < v ∧ u^2 = 1 + d*v^2 ∧
      (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → u ≤ a) ∧
      ((t = u ∧ y = v) ∨ (t+1 = 2*u^2 ∧ y = 2*u*v))

def H2 : Prop :=
  ∀ d t y : ℕ, 300 < d → d ≤ 300 → 1 < d → Squarefree d → 0 < y → t^2 = 1 + d*y^2 → IsSquare t →
    ∃ u v : ℕ, 0 < v ∧ u^2 = 1 + d*v^2 ∧
      (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → u ≤ a) ∧
      ((t = u ∧ y = v) ∨ (t+1 = 2*u^2 ∧ y = 2*u*v))

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 d t y hlo
  by_cases h : d ≤ 300
  · exact h1 d t y hlo h
  · exact h2 d t y (Nat.lt_of_not_ge h)

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1_H2_R1
