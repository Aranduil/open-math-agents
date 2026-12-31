import OMAStatements.S_oeis_a340115

-- Reduction oeis-a340115.R1 of A340115: Largest prime whose decimal expansion consists of the concatenation of a 1-digit cube, a 2-digit cube, a 3-digit cube, ..., and an
-- Credit: @adavidzh

namespace OMA.R_oeis_a340115_R1
open OMA.S_oeis_a340115

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 < n → ∃ c : ℕ → ℕ,
      (∀ k : ℕ, 1 ≤ k → k ≤ n → (∃ m : ℕ, c k = m ^ 3) ∧ (Nat.digits 10 (c k)).length = k) ∧
      (cat c n).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 < n → ∃ c : ℕ → ℕ,
      (∀ k : ℕ, 1 ≤ k → k ≤ n → (∃ m : ℕ, c k = m ^ 3) ∧ (Nat.digits 10 (c k)).length = k) ∧
      (cat c n).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a340115.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a340115_R1
