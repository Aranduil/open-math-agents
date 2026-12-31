import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-!
Bisect H1 at u = 75.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ u t c : ℕ, u ≤ 75 → 7 ≤ u → 0 < t → t % 2 = 1 →
    u.Coprime t → c.Coprime u → c.Coprime t →
    u % 8 = 7 → c % 2 = 1 → 512 ∣ c ^ 2 + u ^ 5 →
    c ^ 2 + u ^ 5 ≠ 512 * t ^ 10

def H2 : Prop :=
  ∀ u t c : ℕ, 75 < u → u ≤ 150 → 7 ≤ u → 0 < t → t % 2 = 1 →
    u.Coprime t → c.Coprime u → c.Coprime t →
    u % 8 = 7 → c % 2 = 1 → 512 ∣ c ^ 2 + u ^ 5 →
    c ^ 2 + u ^ 5 ≠ 512 * t ^ 10

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 u t c hhi
  by_cases h : u ≤ 75
  · exact h1 u t c h
  · exact h2 u t c (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
