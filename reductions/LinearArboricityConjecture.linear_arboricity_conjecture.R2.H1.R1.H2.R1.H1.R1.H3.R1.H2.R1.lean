import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1_H3_R1

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R2.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1 of step LinearArboricityConjecture.linear_arboricity_conjecture.R2.H1.R1.H2.R1.H1.R1.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

open Finset SimpleGraph LinearArboricityConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), Nonempty V → 10 < Fintype.card V → 2 ≤ k → 4*k+6 ≤ Fintype.card V →
    G.Connected → G.IsBipartite → (∀ v, G.degree v = 2*k) →
      HasLinearForestDecomposition G (k+1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), ¬ Nonempty V → 10 < Fintype.card V → 2 ≤ k → 4*k+6 ≤ Fintype.card V →
    G.Connected → G.IsBipartite → (∀ v, G.degree v = 2*k) →
      HasLinearForestDecomposition G (k+1)

theorem main : H1 → H2 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G _inst3 k
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G _inst3 k hc
  · exact @h2 V _inst1 G _inst3 k hc

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
