import OMAReductions.R_Green36_green_36_R2_H2_R1

-- Reduction Green36.green_36.R2.H2.R1.H2.R1 of step Green36.green_36.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Green36_green_36_R2_H2_R1_H2_R1

open Filter
open scoped Pointwise

/-- First half. -/
def H1 : Prop :=
  ∀ (j : ℕ), j % 2 = 0 → j % 2 ≠ 0 → 0 < j → ∃ᶠ n in atTop,
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
      n ^ (2 * j) ≤ Nat.card H ^ j * n ∧ Nat.card H ^ j ≤ n ^ (2 * j + 1) ∧
      (∀ i, n ^ (2 * j) ≤ ((A i).card * (B i).card) ^ j * n) ∧
      Green36.Green36Property A B

/-- Second half. -/
def H2 : Prop :=
  ∀ (j : ℕ), j % 2 ≠ 0 → j % 2 ≠ 0 → 0 < j → ∃ᶠ n in atTop,
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
      n ^ (2 * j) ≤ Nat.card H ^ j * n ∧ Nat.card H ^ j ≤ n ^ (2 * j + 1) ∧
      (∀ i, n ^ (2 * j) ≤ ((A i).card * (B i).card) ^ j * n) ∧
      Green36.Green36Property A B

theorem main : H1 → H2 →
    OMA.R_Green36_green_36_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro j
  by_cases hc : j % 2 = 0
  · exact @h1 j hc
  · exact @h2 j hc

end OMA.R_Green36_green_36_R2_H2_R1_H2_R1
