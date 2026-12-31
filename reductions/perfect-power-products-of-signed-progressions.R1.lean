import OMAStatements.S_perfect_power_products_of_signed_progressions

-- Reduction perfect-power-products-of-signed-progressions.R1 of Perfect powers from products of consecutive terms of a coprime progression of integers of either sign
-- Credit: @adavidzh

namespace OMA.R_perfect_power_products_of_signed_progressions_R1
open OMA.S_perfect_power_products_of_signed_progressions
open BigOperators

/-- First half. -/
def H1 : Prop :=
  ∀ (k ℓ : ℕ) (n d y : ℤ), k % 2 = 0 → 4 ≤ k → 2 ≤ ℓ → n ≠ 0 → y ≠ 0 → 1 ≤ d → Int.gcd n d = 1 →
      (∏ i ∈ Finset.range k, (n + i * d)) = y ^ ℓ →
        (k = 4 ∧ ℓ = 3 ∧ n = -9 ∧ d = 5) ∨ (k = 4 ∧ ℓ = 3 ∧ n = -6 ∧ d = 5) ∨
        (4 ∣ k ∧ ℓ = 2 ∧ n = 1 - k ∧ d = 2) ∨
        (Odd k ∧ IsSquare k ∧ ℓ = 2 ∧ n = 2 - k ∧ d = 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k ℓ : ℕ) (n d y : ℤ), k % 2 ≠ 0 → 4 ≤ k → 2 ≤ ℓ → n ≠ 0 → y ≠ 0 → 1 ≤ d → Int.gcd n d = 1 →
      (∏ i ∈ Finset.range k, (n + i * d)) = y ^ ℓ →
        (k = 4 ∧ ℓ = 3 ∧ n = -9 ∧ d = 5) ∨ (k = 4 ∧ ℓ = 3 ∧ n = -6 ∧ d = 5) ∨
        (4 ∣ k ∧ ℓ = 2 ∧ n = 1 - k ∧ d = 2) ∨
        (Odd k ∧ IsSquare k ∧ ℓ = 2 ∧ n = 2 - k ∧ d = 2)

theorem main : H1 → H2 →
    type_of% @OMA.S_perfect_power_products_of_signed_progressions.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k ℓ n d y
  by_cases hc : k % 2 = 0
  · exact @h1 k ℓ n d y hc
  · exact @h2 k ℓ n d y hc

end OMA.R_perfect_power_products_of_signed_progressions_R1
