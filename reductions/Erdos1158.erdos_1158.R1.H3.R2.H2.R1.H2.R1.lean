import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R2_H2_R1

-- Reduction Erdos1158.erdos_1158.R1.H3.R2.H2.R1.H2.R1 of step Erdos1158.erdos_1158.R1.H3.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1158_erdos_1158_R1_H3_R2_H2_R1_H2_R1

open Finset Filter
open OMA.R_Erdos1158_erdos_1158_R1_H3_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (t r : ℕ), t % 2 = 0 → t % 2 ≠ 0 → 3 ≤ t → 2 ≤ r → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∃ (q : ℕ) (A : Finset (Fin t → Fin q)), t * q ≤ n ∧
    (∀ b : Fin t → (Fin r ↪ Fin q), ¬ ∀ a : Fin t → Fin r, (fun k ↦ b k (a k)) ∈ A) ∧
    (n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤ (A.card : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (t r : ℕ), t % 2 ≠ 0 → t % 2 ≠ 0 → 3 ≤ t → 2 ≤ r → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∃ (q : ℕ) (A : Finset (Fin t → Fin q)), t * q ≤ n ∧
    (∀ b : Fin t → (Fin r ↪ Fin q), ¬ ∀ a : Fin t → Fin r, (fun k ↦ b k (a k)) ∈ A) ∧
    (n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤ (A.card : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos1158_erdos_1158_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro t r
  by_cases hc : t % 2 = 0
  · exact @h1 t r hc
  · exact @h2 t r hc

end OMA.R_Erdos1158_erdos_1158_R1_H3_R2_H2_R1_H2_R1
