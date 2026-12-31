import OMAStatements.S_wp_feit_thompson_conjecture

-- Reduction wp-feit-thompson-conjecture.R1 of Feit–Thompson conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_feit_thompson_conjecture_R1
open OMA.S_wp_feit_thompson_conjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (p q : ℕ), p % 2 = 0 → p.Prime → q.Prime → p ≠ q →
      ¬ ((p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (p q : ℕ), p % 2 ≠ 0 → p.Prime → q.Prime → p ≠ q →
      ¬ ((p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_feit_thompson_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p q
  by_cases hc : p % 2 = 0
  · exact @h1 p q hc
  · exact @h2 p q hc

end OMA.R_wp_feit_thompson_conjecture_R1
