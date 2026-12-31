import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at r0 = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ r0 s v : ℕ, 150 < r0 → r0 ≤ 300 → r0 ≤ 300 → 0 < r0 → 0 < s → 0 < v → Odd s → Odd v →
    (2 * r0).Coprime s → s.Coprime v → r0.Coprime v →
    (s ^ 2) ^ 5 + 16 * (r0 ^ 2) ^ 5 ≠ v ^ 5

def H2 : Prop :=
  ∀ r0 s v : ℕ, 300 < r0 → r0 ≤ 300 → 0 < r0 → 0 < s → 0 < v → Odd s → Odd v →
    (2 * r0).Coprime s → s.Coprime v → r0.Coprime v →
    (s ^ 2) ^ 5 + 16 * (r0 ^ 2) ^ 5 ≠ v ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 r0 s v hlo
  by_cases h : r0 ≤ 300
  · exact h1 r0 s v hlo h
  · exact h2 r0 s v (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
