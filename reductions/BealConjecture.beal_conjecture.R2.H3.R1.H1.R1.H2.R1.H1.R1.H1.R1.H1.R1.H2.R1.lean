import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at u = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ u t c : ℕ, 150 < u → u ≤ 300 → u ≤ 300 → 0 < u → 0 < t → ¬ (u = 1 ∧ t = 1) →
    u.Coprime t → c.Coprime u → c.Coprime t →
    u % 8 = 1 → t % 2 = 1 → c % 2 = 1 →
    c ^ 2 + u ^ 5 ≠ 2 * t ^ 10

def H2 : Prop :=
  ∀ u t c : ℕ, 300 < u → u ≤ 300 → 0 < u → 0 < t → ¬ (u = 1 ∧ t = 1) →
    u.Coprime t → c.Coprime u → c.Coprime t →
    u % 8 = 1 → t % 2 = 1 → c % 2 = 1 →
    c ^ 2 + u ^ 5 ≠ 2 * t ^ 10

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 u t c hlo
  by_cases h : u ≤ 300
  · exact h1 u t c hlo h
  · exact h2 u t c (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
