import OMAReductions.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ p u : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → p.Coprime u → 1 < u →
    ((p : ZMod 5) = 2 ∨ (p : ZMod 5) = 3) →
    sigma 1 ((sigma 1 (p ^ 3) / 5) * sigma 1 u) ≠ p ^ 3 * u

def H2 : Prop :=
  ∀ p u : ℕ, 300 < p → p ≤ 300 → p.Prime → p.Coprime u → 1 < u →
    ((p : ZMod 5) = 2 ∨ (p : ZMod 5) = 3) →
    sigma 1 ((sigma 1 (p ^ 3) / 5) * sigma 1 u) ≠ p ^ 3 * u

theorem main : H1 → H2 → OMA.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p u hlo
  by_cases h : p ≤ 300
  · exact h1 p u hlo h
  · exact h2 p u (Nat.lt_of_not_ge h)

end OMA.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
