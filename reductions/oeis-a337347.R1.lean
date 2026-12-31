import OMAStatements.S_oeis_a337347

-- Reduction oeis-a337347.R1 of A337347: a(n) = a(n-2) + a(n-1) if that sum is prime. Otherwise, a(n) = a(n-2) + a(n-1) + prime(m-1) + prime(m-2) + ... + prime(s), where a
-- Credit: @adavidzh

namespace OMA.R_oeis_a337347_R1
open OMA.S_oeis_a337347

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ v : ℕ, a n = some v

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ v : ℕ, a n = some v

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a337347.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a337347_R1
