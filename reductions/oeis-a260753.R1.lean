import OMAStatements.S_oeis_a260753

-- Reduction oeis-a260753.R1 of A260753: Least positive integer k such that both k and k*n belong to the set {m>0: prime(prime(m))-prime(m)+1 = prime(p) for some prime p}.
-- Credit: @adavidzh

namespace OMA.R_oeis_a260753_R1
open OMA.S_oeis_a260753

/-- First half. -/
def H1 : Prop :=
  ∀ (s t : ℤ), s < 0 → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
    ∀ r : ℚ, 0 < r → ∃ m ∈ S s t, ∃ n ∈ S s t, r = (m : ℚ) / n

/-- Second half. -/
def H2 : Prop :=
  ∀ (s t : ℤ), ¬ (s < 0) → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
    ∀ r : ℚ, 0 < r → ∃ m ∈ S s t, ∃ n ∈ S s t, r = (m : ℚ) / n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a260753.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro s t
  by_cases hc : s < 0
  · exact @h1 s t hc
  · exact @h2 s t hc

end OMA.R_oeis_a260753_R1
