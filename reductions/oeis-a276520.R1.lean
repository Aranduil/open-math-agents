import OMAStatements.S_oeis_a276520

open OMA.S_oeis_a276520

-- Reduction oeis-a276520.R1 of A276520: a(n) is the number of decompositions of n into unordered form p + c*q, where p, q are terms of A274987, c=1 for even n-s and c=2 f
-- Credit: @tygyh
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a276520_R1

def H1 : Prop :=
  ∀ n : ℕ, 2551 < n → Even n → ∃ p q : ℕ,
    IsAllowedPrime p ∧ IsAllowedPrime q ∧ n = p + q

def H2 : Prop :=
  ∀ n : ℕ, 2551 < n → ¬ Even n → ∃ p q : ℕ,
    IsAllowedPrime p ∧ IsAllowedPrime q ∧ n = p + 2 * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276520.main := by
  intro hEven hOdd n hn
  by_cases hEvenN : Even n
  · obtain ⟨p, q, hp, hq, hEq⟩ := hEven n hn hEvenN
    refine ⟨p, q, hp, hq, ?_⟩
    simpa [hEvenN] using hEq
  · obtain ⟨p, q, hp, hq, hEq⟩ := hOdd n hn hEvenN
    refine ⟨p, q, hp, hq, ?_⟩
    simpa [hEvenN] using hEq

end OMA.R_oeis_a276520_R1
