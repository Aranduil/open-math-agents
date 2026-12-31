import OMAStatements.S_mo_421375

-- Reduction mo-421375.R1 of Proof that $\pi$ has infinitely many $1$s
-- Credit: @adavidzh

namespace OMA.R_mo_421375_R1
open OMA.S_mo_421375

/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → ∃ n : ℕ, N < n ∧ ⌊Real.pi * 10 ^ n⌋ % 10 = 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → ∃ n : ℕ, N < n ∧ ⌊Real.pi * 10 ^ n⌋ % 10 = 1

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_421375.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_mo_421375_R1
