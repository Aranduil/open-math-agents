import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2

-- Reduction Bunyakovsky.bunyakovsky_conjecture.R1.H2.R2.H2.R1 of step Bunyakovsky.bunyakovsky_conjecture.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H2_R1

open Polynomial Filter
open OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (g : ℤ[X]), Nonempty (ℤ[X]) → 3 ≤ g.natDegree → Irreducible g → 0 < g.leadingCoeff →
    (∀ i < g.natDegree, g.coeff (i+1) < g.coeff i) →
    (∀ p : ℕ, p.Prime → p ≤ g.natDegree → ¬ (p : ℤ) ∣ g.coeff 0) →
    ∃ k : ℕ, (g.eval (k : ℤ)).natAbs.Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (g : ℤ[X]), ¬ Nonempty (ℤ[X]) → 3 ≤ g.natDegree → Irreducible g → 0 < g.leadingCoeff →
    (∀ i < g.natDegree, g.coeff (i+1) < g.coeff i) →
    (∀ p : ℕ, p.Prime → p ≤ g.natDegree → ¬ (p : ℤ) ∣ g.coeff 0) →
    ∃ k : ℕ, (g.eval (k : ℤ)).natAbs.Prime

theorem main : H1 → H2 →
    OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro g
  by_cases hc : Nonempty (ℤ[X])
  · exact @h1 g hc
  · exact @h2 g hc

end OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H2_R1
