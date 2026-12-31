import OMAStatements.S_mo_343742

-- Reduction mo-343742.R1 of Which irreducible representations of the symmetric group are eigenspaces of class sums?
-- Credit: @adavidzh

namespace OMA.R_mo_343742_R1
open OMA.S_mo_343742

/-- First half. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (ρ : MatRep n d) (hρ : IrreducibleRep ρ), n % 2 = 0 → ∃ g : Sym n, DistinguishingClass ρ g

/-- Second half. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (ρ : MatRep n d) (hρ : IrreducibleRep ρ), n % 2 ≠ 0 → ∃ g : Sym n, DistinguishingClass ρ g

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_343742.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n d ρ hρ
  by_cases hc : n % 2 = 0
  · exact @h1 n d ρ hρ hc
  · exact @h2 n d ρ hρ hc

end OMA.R_mo_343742_R1
