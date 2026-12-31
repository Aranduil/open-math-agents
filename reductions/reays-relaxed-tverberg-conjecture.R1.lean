import OMAStatements.S_reays_relaxed_tverberg_conjecture

-- Reduction reays-relaxed-tverberg-conjecture.R1 of Reay's relaxed Tverberg conjecture
-- Credit: @adavidzh

namespace OMA.R_reays_relaxed_tverberg_conjecture_R1
open OMA.S_reays_relaxed_tverberg_conjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (d r k : ℕ), d % 2 = 0 → 1 ≤ d → 2 ≤ r → 2 ≤ k → k ≤ r →
      IsLeast {n : ℕ | ReayProperty d r k n} ((r - 1) * (d + 1) + 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (d r k : ℕ), d % 2 ≠ 0 → 1 ≤ d → 2 ≤ r → 2 ≤ k → k ≤ r →
      IsLeast {n : ℕ | ReayProperty d r k n} ((r - 1) * (d + 1) + 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_reays_relaxed_tverberg_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d r k
  by_cases hc : d % 2 = 0
  · exact @h1 d r k hc
  · exact @h2 d r k hc

end OMA.R_reays_relaxed_tverberg_conjecture_R1
