import OMAStatements.S_oeis_a089743

-- Reduction oeis-a089743.R1 of A089743: Numbers that are the leading digits of a palindromic prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a089743_R1
open OMA.S_oeis_a089743

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 0 < m →
      (Nat.digits 10 m).getLastD 0 ∈ ({1, 3, 7, 9} : Finset ℕ) →
      Set.Infinite
        {p : ℕ |
          Nat.Prime p ∧
          (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
          ∃ rest : List ℕ, (Nat.digits 10 p).reverse = (Nat.digits 10 m).reverse ++ rest}

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 0 < m →
      (Nat.digits 10 m).getLastD 0 ∈ ({1, 3, 7, 9} : Finset ℕ) →
      Set.Infinite
        {p : ℕ |
          Nat.Prime p ∧
          (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
          ∃ rest : List ℕ, (Nat.digits 10 p).reverse = (Nat.digits 10 m).reverse ++ rest}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a089743.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a089743_R1
