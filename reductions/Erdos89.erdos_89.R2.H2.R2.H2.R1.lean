import OMAReductions.R_Erdos89_erdos_89_R2_H2_R2

-- Reduction Erdos89.erdos_89.R2.H2.R2.H2.R1 of step Erdos89.erdos_89.R2.H2.R2.H2
-- Credit: @adavidzh

open Finset EuclideanGeometry

namespace OMA.R_Erdos89_erdos_89_R2_H2_R2_H2_R1

open OMA.R_Erdos89_erdos_89_R2_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ ∀ (k : ℕ) (A B : Finset (ℝ × ℝ)), 0 < k →
    A.card = B.card → (A.card : ℝ) ≤ Real.exp ((k : ℝ)^2) →
    (∀ a ∈ A, 0 ≤ a.1 ∧ 0 ≤ a.2) → (∀ b ∈ B, 0 ≤ b.1 ∧ 0 ≤ b.2) →
    A.card ≤ C*k*(((A ×ˢ B).image fun p =>
      (p.1.1+p.2.1)^2 + (p.1.2+p.2.2)^2).card + 1)

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ ∀ (k : ℕ) (A B : Finset (ℝ × ℝ)), 0 < k →
    A.card = B.card → (A.card : ℝ) ≤ Real.exp ((k : ℝ)^2) →
    (∀ a ∈ A, 0 ≤ a.1 ∧ 0 ≤ a.2) → (∀ b ∈ B, 0 ≤ b.1 ∧ 0 ≤ b.2) →
    A.card ≤ C*k*(((A ×ˢ B).image fun p =>
      (p.1.1+p.2.1)^2 + (p.1.2+p.2.2)^2).card + 1)

theorem main : H1 → H2 →
    OMA.R_Erdos89_erdos_89_R2_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Erdos89_erdos_89_R2_H2_R2_H2_R1
