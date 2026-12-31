import OMAStatements.S_oeis_a235358

-- Reduction oeis-a235358.R1 of A235358: a(n) = |{0 < k < n: g(n,k) - 1, g(n,k) + 1 and q(g(n,k)) - 1 are all prime with g(n,k) = phi(k) + phi(n-k)/8}|, where phi(.) is Eu
-- Credit: @adavidzh

namespace OMA.R_oeis_a235358_R1
open OMA.S_oeis_a235358

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1234 < n → ∃ k g : ℕ, 0 < k ∧ k < n ∧
    8 * g = 8 * Nat.totient k + Nat.totient (n - k) ∧
    (g - 1).Prime ∧ (g + 1).Prime ∧ (q g - 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1234 < n → ∃ k g : ℕ, 0 < k ∧ k < n ∧
    8 * g = 8 * Nat.totient k + Nat.totient (n - k) ∧
    (g - 1).Prime ∧ (g + 1).Prime ∧ (q g - 1).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a235358.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a235358_R1
