import OMAReductions.R_oeis_a087717_R5_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a087717_R5_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a087717

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 1 →
    ∀ k : ℕ, ((∀ i, i < k → ((2 ^ i * (p - 1) + 1)).Prime) ∧ ¬ ((2 ^ k * (p - 1) + 1)).Prime ∧ ((2 ^ k * (p - 1) + 1)).minFac ≤ 2 ^ k) → ∃ j : ℕ, (step^[j]) p = 3 ∨ (step^[j]) p = 19

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 1 →
    ∀ k : ℕ, ((∀ i, i < k → ((2 ^ i * (p - 1) + 1)).Prime) ∧ ¬ ((2 ^ k * (p - 1) + 1)).Prime ∧ ((2 ^ k * (p - 1) + 1)).minFac ≤ 2 ^ k) → ∃ j : ℕ, (step^[j]) p = 3 ∨ (step^[j]) p = 19

theorem main : H1 → H2 → OMA.R_oeis_a087717_R5_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a087717_R5_H1_R1_H2_R1_H2_R1
