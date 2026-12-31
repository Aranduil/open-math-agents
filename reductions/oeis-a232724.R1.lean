import OMAStatements.S_oeis_a232724

-- Reduction oeis-a232724.R1 of A232724: Numbers k satisfying g(k - g(k)) > g(k) = greatest prime divisor of k.
-- Credit: @adavidzh

namespace OMA.R_oeis_a232724_R1
open OMA.S_oeis_a232724

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 1 ≤ d → Set.Infinite {n : ℕ | 1 ≤ n ∧ a (n + 1) - a n = d}

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 1 ≤ d → Set.Infinite {n : ℕ | 1 ≤ n ∧ a (n + 1) - a n = d}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a232724.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_oeis_a232724_R1
