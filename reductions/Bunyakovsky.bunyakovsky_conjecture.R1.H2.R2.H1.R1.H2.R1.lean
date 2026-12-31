import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R1

-- Reduction Bunyakovsky.bunyakovsky_conjecture.R1.H2.R2.H1.R1.H2.R1 of step Bunyakovsky.bunyakovsky_conjecture.R1.H2.R2.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R1_H2_R1

open Polynomial
open OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (g : ℤ[X]), Nonempty (ℤ[X]) → g.natDegree = 2 → Irreducible g → 0 < g.coeff 2 →
    g.coeff 2 < g.coeff 1 → g.coeff 1 < g.coeff 0 → ¬ (2 : ℤ) ∣ g.coeff 0 →
    let v := fun k : ℕ => (g.eval (k : ℤ)).natAbs
    ∃ B : ℕ, ∀ N ≥ B,
    ∑ k ∈ Finset.range N, (-1 : ℤ) ^ (v k).primeFactorsList.length ≤ (↑(N / (N.log2 + 1)^2 : ℕ) : ℤ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (g : ℤ[X]), ¬ Nonempty (ℤ[X]) → g.natDegree = 2 → Irreducible g → 0 < g.coeff 2 →
    g.coeff 2 < g.coeff 1 → g.coeff 1 < g.coeff 0 → ¬ (2 : ℤ) ∣ g.coeff 0 →
    let v := fun k : ℕ => (g.eval (k : ℤ)).natAbs
    ∃ B : ℕ, ∀ N ≥ B,
    ∑ k ∈ Finset.range N, (-1 : ℤ) ^ (v k).primeFactorsList.length ≤ (↑(N / (N.log2 + 1)^2 : ℕ) : ℤ)

theorem main : H1 → H2 →
    OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro g
  by_cases hc : Nonempty (ℤ[X])
  · exact @h1 g hc
  · exact @h2 g hc

end OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R1_H2_R1
