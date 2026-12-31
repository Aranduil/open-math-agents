import OMAStatements.S_oeis_a256750

-- Reduction oeis-a256750.R1 of A256750: Start with n, and repeatedly apply the arithmetic derivative A003415. |a(n)| = the number of iterations to reach 0 (then a(n) is t
-- Credit: @adavidzh

namespace OMA.R_oeis_a256750_R1
open OMA.S_oeis_a256750

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ k : ℕ, D^[k] n = 0 ∨ ∃ p : ℕ, p.Prime ∧ p ^ p ∣ D^[k] n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ k : ℕ, D^[k] n = 0 ∨ ∃ p : ℕ, p.Prime ∧ p ^ p ∣ D^[k] n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a256750.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a256750_R1
