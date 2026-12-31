import OMAReductions.R_oeis_a176547_R1_H3_R1_H2_R1

/-!
Bisect H1 band (77233917, 154467834] at p = 115850875.
-/

namespace OMA.R_oeis_a176547_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, 77233917 < p → p ≤ 115850875 → p.Prime → p % 36 = 1 → IsSquare (2 * p + 7) →
    ¬ ((6 * p + 1).Prime ∧ ∃ a b : ℕ, 6 * p + 1 = a ^ 2 + 27 * b ^ 2) →
    ¬ LucasLehmerTest p

def H2 : Prop :=
  ∀ p : ℕ, 115850875 < p → p ≤ 154467834 → p.Prime → p % 36 = 1 → IsSquare (2 * p + 7) →
    ¬ ((6 * p + 1).Prime ∧ ∃ a b : ℕ, 6 * p + 1 = a ^ 2 + 27 * b ^ 2) →
    ¬ LucasLehmerTest p

theorem main : H1 → H2 → OMA.R_oeis_a176547_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 115850875
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a176547_R1_H3_R1_H2_R1_H1_R1
