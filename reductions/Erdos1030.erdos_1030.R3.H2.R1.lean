import OMAReductions.R_Erdos1030_erdos_1030_R3

-- Reduction Erdos1030.erdos_1030.R3.H2.R1 of step Erdos1030.erdos_1030.R3.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1030_erdos_1030_R3_H2_R1

open Filter Finset SimpleGraph
open scoped Topology Classical BigOperators
open OMA.R_Erdos1030_erdos_1030_R3

/-- First half. -/
def H1 : Prop :=
  ∃ (δ : ℝ), δ ≤ 1 ∧ 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
    let n : ℕ := ⌊(1 + δ) * (SimpleGraph.classicalRamsey k k : ℝ)⌋₊
    ∃ G : SimpleGraph (Fin (2 * n)),
      (((Finset.univ : Finset (Fin (2 * n))).powersetCard (k + 1)).filter
        (fun S : Finset (Fin (2 * n)) => G.IsClique (S : Set (Fin (2 * n))))).card +
      (((Finset.univ : Finset (Fin (2 * n))).powersetCard k).filter
        (fun S : Finset (Fin (2 * n)) => Gᶜ.IsClique (S : Set (Fin (2 * n))))).card ≤ n

/-- Second half. -/
def H2 : Prop :=
  ∃ (δ : ℝ), ¬ δ ≤ 1 ∧ 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
    let n : ℕ := ⌊(1 + δ) * (SimpleGraph.classicalRamsey k k : ℝ)⌋₊
    ∃ G : SimpleGraph (Fin (2 * n)),
      (((Finset.univ : Finset (Fin (2 * n))).powersetCard (k + 1)).filter
        (fun S : Finset (Fin (2 * n)) => G.IsClique (S : Set (Fin (2 * n))))).card +
      (((Finset.univ : Finset (Fin (2 * n))).powersetCard k).filter
        (fun S : Finset (Fin (2 * n)) => Gᶜ.IsClique (S : Set (Fin (2 * n))))).card ≤ n

theorem main : H1 → H2 →
    OMA.R_Erdos1030_erdos_1030_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨δ, _hc, hrest⟩
  exact ⟨δ, hrest⟩

end OMA.R_Erdos1030_erdos_1030_R3_H2_R1
