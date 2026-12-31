import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1

/-!
Bisect H1 at d = 75.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1_H1_R1

open Filter
open scoped Classical

def H1 : Prop :=
  ∀ d t y : ℕ, d ≤ 75 → 1 < d → Squarefree d → 0 < y → t^2 = 1 + d*y^2 → IsSquare t →
    ∃ u v : ℕ, 0 < v ∧ u^2 = 1 + d*v^2 ∧
      (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → u ≤ a) ∧
      ((t = u ∧ y = v) ∨ (t+1 = 2*u^2 ∧ y = 2*u*v))

def H2 : Prop :=
  ∀ d t y : ℕ, 75 < d → d ≤ 150 → 1 < d → Squarefree d → 0 < y → t^2 = 1 + d*y^2 → IsSquare t →
    ∃ u v : ℕ, 0 < v ∧ u^2 = 1 + d*v^2 ∧
      (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → u ≤ a) ∧
      ((t = u ∧ y = v) ∨ (t+1 = 2*u^2 ∧ y = 2*u*v))

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 d t y hhi
  by_cases h : d ≤ 75
  · exact h1 d t y h
  · exact h2 d t y (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1_H1_R1
