import OMAStatements.S_oeis_a238194_c2

-- Reduction oeis-a238194-c2.R1 of A238194: Conjectured numbers n for which n^n + (-1)^n (n-1)^(n-1) is not squarefree.
-- Credit: @adavidzh

namespace OMA.R_oeis_a238194_c2_R1
open OMA.S_oeis_a238194_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → n ≤ 1000 → (¬ Squarefree (v n) ↔ n ∈ listed)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → n ≤ 1000 → (¬ Squarefree (v n) ↔ n ∈ listed)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a238194_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a238194_c2_R1
