import OMAStatements.S_oeis_a072218

-- Reduction oeis-a072218.R1 of A072218: Consider the Reverse and Add! problem (cf. A001127); of all the n-digit numbers N which eventually reach a palindrome, pick that n
-- Credit: @adavidzh

namespace OMA.R_oeis_a072218_R1
open OMA.S_oeis_a072218

/-- First half. -/
def H1 : Prop :=
  ∀ (i : Fin endpoints.length), Nonempty (Fin endpoints.length) → recordEndpoint (i.val+1) endpoints[i]

/-- Second half. -/
def H2 : Prop :=
  ∀ (i : Fin endpoints.length), ¬ Nonempty (Fin endpoints.length) → recordEndpoint (i.val+1) endpoints[i]

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a072218.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro i
  by_cases hc : Nonempty (Fin endpoints.length)
  · exact @h1 i hc
  · exact @h2 i hc

end OMA.R_oeis_a072218_R1
