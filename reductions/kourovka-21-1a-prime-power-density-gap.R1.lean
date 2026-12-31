import OMAStatements.S_kourovka_21_1a_prime_power_density_gap

-- Reduction kourovka-21-1a-prime-power-density-gap.R1 of Do prime-power density gaps imply a gap for the composite exponent?
-- Credit: @adavidzh

namespace OMA.R_kourovka_21_1a_prime_power_density_gap_R1
open OMA.S_kourovka_21_1a_prime_power_density_gap

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 < n → (∀ d : ℕ, IsPrimePow d → d ∣ n → c d < 1) → c n < 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 < n → (∀ d : ℕ, IsPrimePow d → d ∣ n → c d < 1) → c n < 1

theorem main : H1 → H2 →
    type_of% @OMA.S_kourovka_21_1a_prime_power_density_gap.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_kourovka_21_1a_prime_power_density_gap_R1
