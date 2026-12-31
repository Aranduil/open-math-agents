import OMAReductions.R_oeis_a399797_R2_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a399797_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a399797

def H1 : Prop :=
  ∀ p r : ℕ, 600 < p → p ≤ 1200 → 840 ≤ p → 9 ≤ r → r < p →
    (∀ j < r, (2 ^ j * (p + 1) - 1).Prime) →
    ¬ (2 ^ r * (p + 1) - 1).Prime →
    (∀ d : ℕ, 0 < d → d ∣ 2 ^ r * (p + 1) - 1 →
      24 * p ≤ 576 + d + (2 ^ r * (p + 1) - 1) / d) →
    ∃ t : ℕ, 2 ≤ (step 2)^[t] p ∧ (step 2)^[t] p < p

def H2 : Prop :=
  ∀ p r : ℕ, 1200 < p → 840 ≤ p → 9 ≤ r → r < p →
    (∀ j < r, (2 ^ j * (p + 1) - 1).Prime) →
    ¬ (2 ^ r * (p + 1) - 1).Prime →
    (∀ d : ℕ, 0 < d → d ∣ 2 ^ r * (p + 1) - 1 →
      24 * p ≤ 576 + d + (2 ^ r * (p + 1) - 1) / d) →
    ∃ t : ℕ, 2 ≤ (step 2)^[t] p ∧ (step 2)^[t] p < p

theorem main : H1 → H2 → OMA.R_oeis_a399797_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 p r hlo
  by_cases h : p ≤ 1200
  · exact h1 p r hlo h
  · exact h2 p r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a399797_R2_H1_R1_H2_R1_H2_R1
