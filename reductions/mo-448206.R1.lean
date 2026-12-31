import OMAStatements.S_mo_448206

-- Reduction mo-448206.R1 of Does every (ordinary) elliptic curve over a quite large prime field $\mathbb{F}_{p}$ have a lift to the function field with huge Mordell-Weil rank?
-- Credit: @adavidzh

namespace OMA.R_mo_448206_R1
open OMA.S_mo_448206
open scoped BigOperators Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℕ), r % 2 = 0 → ∃ P : ℕ, ∀ (p : ℕ) (prime : p.Prime), P ≤ p →
      letI : Fact p.Prime := ⟨prime⟩
      ∀ j : ZMod p, IsOrdinaryJ p j → HasLift p r j

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℕ), r % 2 ≠ 0 → ∃ P : ℕ, ∀ (p : ℕ) (prime : p.Prime), P ≤ p →
      letI : Fact p.Prime := ⟨prime⟩
      ∀ j : ZMod p, IsOrdinaryJ p j → HasLift p r j

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_448206.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : r % 2 = 0
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_mo_448206_R1
