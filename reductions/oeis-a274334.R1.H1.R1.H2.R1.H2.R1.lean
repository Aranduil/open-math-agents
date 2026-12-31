import OMAReductions.R_oeis_a274334_R1_H1_R1_H2_R1

/-!
Refine H2 at prime = 600.
-/

namespace OMA.R_oeis_a274334_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a274334

def H1 : Prop :=
  ∀ prime : ℕ, 300 < prime → prime ≤ 600 → prime.Prime → 73 ≤ prime → prime % 3 = 2 →
    (∀ left right : ℕ, 0 < left → prime ≠ 41 * left ^ 2 + 775 * left * right + 3710 * right ^ 2) →
    ∃ first second total quotient gap : ℕ, 0 < first ∧ 0 < second ∧ gap < total ∧
      total ^ 2 + 3 * gap ^ 2 = 4 * quotient ∧ prime ^ 3 = first ^ 3 + second ^ 3 + total * quotient

def H2 : Prop :=
  ∀ prime : ℕ, 600 < prime → prime.Prime → 73 ≤ prime → prime % 3 = 2 →
    (∀ left right : ℕ, 0 < left → prime ≠ 41 * left ^ 2 + 775 * left * right + 3710 * right ^ 2) →
    ∃ first second total quotient gap : ℕ, 0 < first ∧ 0 < second ∧ gap < total ∧
      total ^ 2 + 3 * gap ^ 2 = 4 * quotient ∧ prime ^ 3 = first ^ 3 + second ^ 3 + total * quotient

theorem main : H1 → H2 → OMA.R_oeis_a274334_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 prime hlo
  by_cases h : prime ≤ 600
  · exact h1 prime hlo h
  · exact h2 prime (Nat.lt_of_not_ge h)

end OMA.R_oeis_a274334_R1_H1_R1_H2_R1_H2_R1
