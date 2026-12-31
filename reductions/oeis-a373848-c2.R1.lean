import OMAStatements.S_oeis_a373848_c2

-- Reduction oeis-a373848-c2.R1 of A373848: Numbers k not divisible by p^p for any prime p, and for which 1 < A373842(k) <= k, where A373842 is the arithmetic derivative of t
-- Credit: @adavidzh

namespace OMA.R_oeis_a373848_c2_R1
open OMA.S_oeis_a373848_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1 ≤ k → (D (L k) = k ↔ k = 5)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1 ≤ k → (D (L k) = k ↔ k = 5)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a373848_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a373848_c2_R1
