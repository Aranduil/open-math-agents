import OMAStatements.S_oeis_a358312_c2

-- Reduction oeis-a358312-c2.R1 of A358312: Consider the graph of symmetric primes where p and q are connected if |p-q| = gcd(p-1,q-1). This sequence is an irregular table wh
-- Credit: @adavidzh

namespace OMA.R_oeis_a358312_c2_R1
open OMA.S_oeis_a358312_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → ∃ c : symmetryGraph.ConnectedComponent,
    c.supp.Finite ∧ N < c.supp.ncard

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → ∃ c : symmetryGraph.ConnectedComponent,
    c.supp.Finite ∧ N < c.supp.ncard

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a358312_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_oeis_a358312_c2_R1
