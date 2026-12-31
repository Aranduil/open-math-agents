import OMAStatements.S_oeis_a349937

-- Reduction oeis-a349937.R1 of A349937: Odd numbers k > 1 such that A309906(k-1) < A309906(k) > A309906(k+1).
-- Credit: @adavidzh

namespace OMA.R_oeis_a349937_R1
open OMA.S_oeis_a349937

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1 < k → Odd k →
    ((predictedCount (k - 1) < predictedCount k ∧ predictedCount (k + 1) < predictedCount k) ↔
     (primeLiminf (k - 1) < primeLiminf k ∧ primeLiminf (k + 1) < primeLiminf k))

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1 < k → Odd k →
    ((predictedCount (k - 1) < predictedCount k ∧ predictedCount (k + 1) < predictedCount k) ↔
     (primeLiminf (k - 1) < primeLiminf k ∧ primeLiminf (k + 1) < primeLiminf k))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a349937.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a349937_R1
