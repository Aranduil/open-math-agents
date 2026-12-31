import OMAReductions.R_Kurepa_kurepa_conjecture_R2_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R2_H2_R1_H1_R1

open BigOperators Finset Kurepa

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 150 → 2 < p → p.Prime →
    ¬ ((p : ℝ) * q - 1 / p < ((p - 1).factorial : ℝ) * Real.exp (-1) ∧
      ((p - 1).factorial : ℝ) * Real.exp (-1) < (p : ℝ) * q - 1 / ((p : ℝ) + 1))

def H2 : Prop :=
  ∀ p q : ℕ, 150 < p → p ≤ 300 → 2 < p → p.Prime →
    ¬ ((p : ℝ) * q - 1 / p < ((p - 1).factorial : ℝ) * Real.exp (-1) ∧
      ((p - 1).factorial : ℝ) * Real.exp (-1) < (p : ℝ) * q - 1 / ((p : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 p q hhi
  by_cases h : p ≤ 150
  · exact h1 p q h
  · exact h2 p q (Nat.lt_of_not_ge h) hhi

end OMA.R_Kurepa_kurepa_conjecture_R2_H2_R1_H1_R1
