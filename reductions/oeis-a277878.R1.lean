import OMAStatements.S_oeis_a277878

-- Reduction oeis-a277878.R1 of A277878: Smallest prime q with q > r such that p = (q + r + 1)/r, where p = prime(n) and r = A277879(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a277878_R1
open OMA.S_oeis_a277878

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → 3 ≤ p →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ r < q ∧ p * r = q + r + 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → 3 ≤ p →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ r < q ∧ p * r = q + r + 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a277878.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a277878_R1
