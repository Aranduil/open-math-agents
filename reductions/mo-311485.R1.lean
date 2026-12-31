import OMAStatements.S_mo_311485

-- Reduction mo-311485.R1 of Rationality of sum of reciprocals of irreducible polynomial
-- Credit: @adavidzh

namespace OMA.R_mo_311485_R1
open OMA.S_mo_311485
open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (f : ℤ[X]), Nonempty (ℤ[X]) → Irreducible f → 2 ≤ f.natDegree →
    Irrational (∑' n : ℕ, 1 / ((f.eval ((n : ℤ) + 1) : ℤ) : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (f : ℤ[X]), ¬ Nonempty (ℤ[X]) → Irreducible f → 2 ≤ f.natDegree →
    Irrational (∑' n : ℕ, 1 / ((f.eval ((n : ℤ) + 1) : ℤ) : ℝ))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_311485.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro f
  by_cases hc : Nonempty (ℤ[X])
  · exact @h1 f hc
  · exact @h2 f hc

end OMA.R_mo_311485_R1
