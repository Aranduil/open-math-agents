import OMAReductions.R_oeis_a027833_R2_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a027833_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a027833

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → (p + 2).Prime →
    ∃ r : ℕ, p < r ∧ r.Prime ∧ (r + 2).Prime ∧
      ((Nat.count Nat.Prime r - Nat.count Nat.Prime p : ℕ) : ℝ) < Real.log (p + 1 : ℕ) ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → (p + 2).Prime →
    ∃ r : ℕ, p < r ∧ r.Prime ∧ (r + 2).Prime ∧
      ((Nat.count Nat.Prime r - Nat.count Nat.Prime p : ℕ) : ℝ) < Real.log (p + 1 : ℕ) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a027833_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a027833_R2_H1_R1_H2_R1_H2_R1
