import OMAReductions.R_oeis_a109411_R1_H1_R1_H2_R1

/-!
Refine H2 at s = 1208.
-/

namespace OMA.R_oeis_a109411_R1_H1_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a109411

def H1 : Prop :=
  ∀ s : ℕ, 604 < s → s ≤ 1208 → Even s →
    ¬ IsSemiprime s → ¬ IsSemiprime (2 * s + 1) →
    ¬ (s + 1).Prime → ¬ (2 * s + 3).Prime →
    ∃ p : ℕ, p.Prime ∧ (2 * s + 2 * p - 1).Prime

def H2 : Prop :=
  ∀ s : ℕ, 1208 < s → Even s →
    ¬ IsSemiprime s → ¬ IsSemiprime (2 * s + 1) →
    ¬ (s + 1).Prime → ¬ (2 * s + 3).Prime →
    ∃ p : ℕ, p.Prime ∧ (2 * s + 2 * p - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a109411_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 s hlo
  by_cases h : s ≤ 1208
  · exact h1 s hlo h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a109411_R1_H1_R1_H2_R1_H2_R1
