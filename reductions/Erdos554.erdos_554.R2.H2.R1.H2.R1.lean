import OMAReductions.R_Erdos554_erdos_554_R2_H2_R1

-- Reduction Erdos554.erdos_554.R2.H2.R1.H2.R1 of step Erdos554.erdos_554.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos554_erdos_554_R2_H2_R1_H2_R1

open Filter SimpleGraph
open scoped Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → 2 ≤ n → ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K,
    0 < SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) ∧
    M * SimpleGraph.multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤
      SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → 2 ≤ n → ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K,
    0 < SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) ∧
    M * SimpleGraph.multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤
      SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3))

theorem main : H1 → H2 →
    OMA.R_Erdos554_erdos_554_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_Erdos554_erdos_554_R2_H2_R1_H2_R1
