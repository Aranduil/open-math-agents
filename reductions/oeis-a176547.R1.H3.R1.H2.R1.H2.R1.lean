import OMAReductions.R_oeis_a176547_R1_H3_R1_H2_R1

/-!
Refine H2 at p = 308935668.
-/

namespace OMA.R_oeis_a176547_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 154467834 < p → p ≤ 308935668 → p.Prime → p % 36 = 1 → IsSquare (2 * p + 7) →
    ¬ ((6 * p + 1).Prime ∧ ∃ a b : ℕ, 6 * p + 1 = a ^ 2 + 27 * b ^ 2) →
    ¬ LucasLehmerTest p

def H2 : Prop :=
  ∀ p : ℕ, 308935668 < p → p.Prime → p % 36 = 1 → IsSquare (2 * p + 7) →
    ¬ ((6 * p + 1).Prime ∧ ∃ a b : ℕ, 6 * p + 1 = a ^ 2 + 27 * b ^ 2) →
    ¬ LucasLehmerTest p

theorem main : H1 → H2 → OMA.R_oeis_a176547_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 308935668
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a176547_R1_H3_R1_H2_R1_H2_R1
