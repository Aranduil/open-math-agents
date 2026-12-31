import OMAStatements.S_oeis_a086667

-- Reduction oeis-a086667.R1 of A086667: Triangular array, read by rows: T(n,k) = greatest decimal number of length k contained as a string in the first n positions of the
-- Credit: @adavidzh

namespace OMA.R_oeis_a086667_R1
open OMA.S_oeis_a086667

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1 ≤ k →
    Filter.Tendsto (fun n => T n k) Filter.atTop (nhds (10 ^ k - 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1 ≤ k →
    Filter.Tendsto (fun n => T n k) Filter.atTop (nhds (10 ^ k - 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a086667.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a086667_R1
