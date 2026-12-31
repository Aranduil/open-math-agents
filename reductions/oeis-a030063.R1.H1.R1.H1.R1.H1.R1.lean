import OMAReductions.R_oeis_a030063_R1_H1_R1_H1_R1

/-!
Refine H1 at a = 10.
-/

namespace OMA.R_oeis_a030063_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a b c d e : ℕ, 0 < a → a ≤ 10 → a < b → b < c → c < d → d < e →
    IsSquare (a*b+1) → IsSquare (a*c+1) → IsSquare (a*d+1) → IsSquare (a*e+1) →
    IsSquare (b*c+1) → IsSquare (b*d+1) → IsSquare (b*e+1) →
    IsSquare (c*d+1) → IsSquare (c*e+1) → IsSquare (d*e+1) →
    (∃ r : ℕ, a*b+1 = r*r ∧ c = a+b+2*r) →
    d = a + b + c + 2*a*b*c +
      2 * Nat.sqrt (a*b+1) * Nat.sqrt (a*c+1) * Nat.sqrt (b*c+1)

def H2 : Prop :=
  ∀ a b c d e : ℕ, 10 < a → a < b → b < c → c < d → d < e →
    IsSquare (a*b+1) → IsSquare (a*c+1) → IsSquare (a*d+1) → IsSquare (a*e+1) →
    IsSquare (b*c+1) → IsSquare (b*d+1) → IsSquare (b*e+1) →
    IsSquare (c*d+1) → IsSquare (c*e+1) → IsSquare (d*e+1) →
    (∃ r : ℕ, a*b+1 = r*r ∧ c = a+b+2*r) →
    d = a + b + c + 2*a*b*c +
      2 * Nat.sqrt (a*b+1) * Nat.sqrt (a*c+1) * Nat.sqrt (b*c+1)

theorem main : H1 → H2 → OMA.R_oeis_a030063_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 a b c d e hlo
  by_cases h : a ≤ 10
  · exact h1 a b c d e hlo h
  · exact h2 a b c d e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a030063_R1_H1_R1_H1_R1_H1_R1
