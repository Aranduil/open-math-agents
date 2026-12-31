import OMAReductions.R_Erdos89_erdos_89_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos89.erdos_89.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos89.erdos_89.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos89_erdos_89_R1_H2_R1_H2_R1_H1_R1_H2_R1

open EuclideanGeometry

/-- First half. -/
def H1 : Prop :=
  ∀ (C : ℝ), C < 0 → 0 < C → ∃ K : ℕ, 0 < K ∧ ∃ N₀ : ℕ,
    ∀ P : Finset {p : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (p i)}, N₀ ≤ P.card →
      (distinctDistances P : ℝ) < C * ((P.card : ℝ) / (Real.log P.card).sqrt) →
      ∃ a b c : ℝ, 0 < a ∧ b^2 < 4*a*c ∧ ∃ S : Finset (ℤ × ℤ),
        S.card ≤ P.card ∧ P.card ≤ K * S.card ∧
        let q := fun z : ℤ × ℤ => a*z.1^2 + b*z.1*z.2 + c*z.2^2
        (S.offDiag.image fun xy => q (xy.1 - xy.2)).card ≤ distinctDistances P

/-- Second half. -/
def H2 : Prop :=
  ∀ (C : ℝ), ¬ (C < 0) → 0 < C → ∃ K : ℕ, 0 < K ∧ ∃ N₀ : ℕ,
    ∀ P : Finset {p : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (p i)}, N₀ ≤ P.card →
      (distinctDistances P : ℝ) < C * ((P.card : ℝ) / (Real.log P.card).sqrt) →
      ∃ a b c : ℝ, 0 < a ∧ b^2 < 4*a*c ∧ ∃ S : Finset (ℤ × ℤ),
        S.card ≤ P.card ∧ P.card ≤ K * S.card ∧
        let q := fun z : ℤ × ℤ => a*z.1^2 + b*z.1*z.2 + c*z.2^2
        (S.offDiag.image fun xy => q (xy.1 - xy.2)).card ≤ distinctDistances P

theorem main : H1 → H2 →
    OMA.R_Erdos89_erdos_89_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro C
  by_cases hc : C < 0
  · exact @h1 C hc
  · exact @h2 C hc

end OMA.R_Erdos89_erdos_89_R1_H2_R1_H2_R1_H1_R1_H2_R1
