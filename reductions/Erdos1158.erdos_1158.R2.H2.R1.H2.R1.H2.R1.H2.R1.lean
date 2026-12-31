import OMAReductions.R_Erdos1158_erdos_1158_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1158.erdos_1158.R2.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos1158.erdos_1158.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1158_erdos_1158_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (t r : ℕ), t % 2 = 0 → t % 2 ≠ 0 → t % 2 ≠ 0 → 2 ≤ t → 2 ≤ r → ∀ j : ℕ, 0 < j →
    let d := j * r ^ (t - 1)
    ∀ᶠ q : ℕ in atTop, ∃ E : Finset (Finset (Fin (q ^ d))),
      E.IsUniform t ∧ ¬ E.ContainsCompletePartiteHypergraph t r ∧
      q ^ (t * d - (j + 1)) ≤ E.card

/-- Second half. -/
def H2 : Prop :=
  ∀ (t r : ℕ), t % 2 ≠ 0 → t % 2 ≠ 0 → t % 2 ≠ 0 → 2 ≤ t → 2 ≤ r → ∀ j : ℕ, 0 < j →
    let d := j * r ^ (t - 1)
    ∀ᶠ q : ℕ in atTop, ∃ E : Finset (Finset (Fin (q ^ d))),
      E.IsUniform t ∧ ¬ E.ContainsCompletePartiteHypergraph t r ∧
      q ^ (t * d - (j + 1)) ≤ E.card

theorem main : H1 → H2 →
    OMA.R_Erdos1158_erdos_1158_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro t r
  by_cases hc : t % 2 = 0
  · exact @h1 t r hc
  · exact @h2 t r hc

end OMA.R_Erdos1158_erdos_1158_R2_H2_R1_H2_R1_H2_R1_H2_R1
