import OMAReductions.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1_H1_R1_H2_R1_H2_R1

open DiophantineTuple

def H1 : Prop :=
  ∀ a b c d e r : ℕ, 600 < a → a ≤ 1200 → 0 < a → a < b → 3 ≤ b → 2 ≤ r →
    a * b + 1 = r ^ 2 →
    c = a + b + 2 * r →
    d = 4 * r * (a + r) * (b + r) →
    120 ≤ d →
    c + d + 2 * (c * r + (a + r) * (b + r)) ≤ e →
    4 ∣ d → 4 ∣ e →
    ¬ IsIntegralDiophantineTuple {a, b, c, d, e}

def H2 : Prop :=
  ∀ a b c d e r : ℕ, 1200 < a → 0 < a → a < b → 3 ≤ b → 2 ≤ r →
    a * b + 1 = r ^ 2 →
    c = a + b + 2 * r →
    d = 4 * r * (a + r) * (b + r) →
    120 ≤ d →
    c + d + 2 * (c * r + (a + r) * (b + r)) ≤ e →
    4 ∣ d → 4 ∣ e →
    ¬ IsIntegralDiophantineTuple {a, b, c, d, e}

theorem main : H1 → H2 → OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b c d e r hlo
  by_cases h : a ≤ 1200
  · exact h1 a b c d e r hlo h
  · exact h2 a b c d e r (Nat.lt_of_not_ge h)

end OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1_H1_R1_H2_R1_H2_R1
