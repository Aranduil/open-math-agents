import OMAStatements.S_oeis_a182138

-- Reduction oeis-a182138.R1 of A182138: Irregular triangle T, read by rows, in which row n lists the distances between n and the two primes whose sum makes 2n in decreasi
-- Credit: @adavidzh

namespace OMA.R_oeis_a182138_R1
open OMA.S_oeis_a182138

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → (row n).Nonempty

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → (row n).Nonempty

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a182138.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a182138_R1
