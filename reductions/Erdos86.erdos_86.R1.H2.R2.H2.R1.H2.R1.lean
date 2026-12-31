import OMAReductions.R_Erdos86_erdos_86_R1_H2_R2_H2_R1

-- Reduction Erdos86.erdos_86.R1.H2.R2.H2.R1.H2.R1 of step Erdos86.erdos_86.R1.H2.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos86_erdos_86_R1_H2_R2_H2_R1_H2_R1

open Filter SimpleGraph Finset
open scoped Classical BigOperators

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → 0 < ε → ε < 49 / 500 → ∀ᶠ m : ℕ in atTop,
    ∀ G : SimpleGraph (Fin m → Bool), G ≤ hypercube m →
      ¬ cycleGraph 4 ⊑ G →
      (∀ J : SimpleGraph (Fin m → Bool), G ≤ J → J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J → J = G) →
      (G.edgeSet.ncard : ℝ) < (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ (m - 1 : ℕ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → 0 < ε → ε < 49 / 500 → ∀ᶠ m : ℕ in atTop,
    ∀ G : SimpleGraph (Fin m → Bool), G ≤ hypercube m →
      ¬ cycleGraph 4 ⊑ G →
      (∀ J : SimpleGraph (Fin m → Bool), G ≤ J → J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J → J = G) →
      (G.edgeSet.ncard : ℝ) < (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ (m - 1 : ℕ)

theorem main : H1 → H2 →
    OMA.R_Erdos86_erdos_86_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos86_erdos_86_R1_H2_R2_H2_R1_H2_R1
