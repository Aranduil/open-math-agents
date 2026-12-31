import OMAReductions.R_Erdos972_erdos_972_R1_H2_R2_H2_R1

-- Reduction Erdos972.erdos_972.R1.H2.R2.H2.R1.H2.R1 of step Erdos972.erdos_972.R1.H2.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos972_erdos_972_R1_H2_R2_H2_R1_H2_R1

open OMA.R_Erdos972_erdos_972_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → 1 ≤ k → ∀ β : ℝ, 0 < β → β < 1 →
    (∀ a : ℤ, ∀ b : ℕ, 1 ≤ b → β * (b : ℝ) ≠ (a : ℝ)) →
    ∀ N : ℕ, ∃ p : ℕ, max N 3 ≤ p ∧ p.Prime ∧
      let t := ⌊β * (p : ℝ) / 2⌋₊
      β * p ≤ 2 * (t : ℝ) + 1 ∧ (2 * (k*p) - (2*t + 1)).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → 1 ≤ k → ∀ β : ℝ, 0 < β → β < 1 →
    (∀ a : ℤ, ∀ b : ℕ, 1 ≤ b → β * (b : ℝ) ≠ (a : ℝ)) →
    ∀ N : ℕ, ∃ p : ℕ, max N 3 ≤ p ∧ p.Prime ∧
      let t := ⌊β * (p : ℝ) / 2⌋₊
      β * p ≤ 2 * (t : ℝ) + 1 ∧ (2 * (k*p) - (2*t + 1)).Prime

theorem main : H1 → H2 →
    OMA.R_Erdos972_erdos_972_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos972_erdos_972_R1_H2_R2_H2_R1_H2_R1
