import OMAStatements.S_oeis_a228956

-- Reduction oeis-a228956.R1 of A228956: Number of undirected circular permutations i0, i1, ..., in of 0, 1, ..., n such that all the 2*n+2 numbers |i0 +/- i1|, |i1 +/- i2
-- Credit: @adavidzh

namespace OMA.R_oeis_a228956_R1
open OMA.S_oeis_a228956

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ∃ s : Equiv.Perm (Fin (n + 1)), ∀ k : Fin (n + 1),
    (2 * Int.natAbs (((s k).val : ℤ) - ((s (k + 1)).val : ℤ)) + 1).Prime ∧
    (2 * ((s k).val + (s (k + 1)).val) + 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ∃ s : Equiv.Perm (Fin (n + 1)), ∀ k : Fin (n + 1),
    (2 * Int.natAbs (((s k).val : ℤ) - ((s (k + 1)).val : ℤ)) + 1).Prime ∧
    (2 * ((s k).val + (s (k + 1)).val) + 1).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a228956.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a228956_R1
