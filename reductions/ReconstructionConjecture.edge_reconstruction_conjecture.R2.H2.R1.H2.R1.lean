import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2_H2_R1

-- Reduction ReconstructionConjecture.edge_reconstruction_conjecture.R2.H2.R1.H2.R1 of step ReconstructionConjecture.edge_reconstruction_conjecture.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2_H2_R1_H2_R1

open SimpleGraph Finset ReconstructionConjecture
open scoped Classical
open OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V), Nonempty V → 4 ≤ G.edgeSet.ncard →
    2 * G.edgeSet.ncard ≤ (Fintype.card V).choose 2 →
    EdgeHypomorphic G H →
    G.edgeSet.ncard = H.edgeSet.ncard →
    (∀ d : ℕ,
      (Finset.univ.filter fun v : V => (G.neighborFinset v).card = d).card =
      (Finset.univ.filter fun v : V => (H.neighborFinset v).card = d).card) →
    (¬ ∃ d : ℕ, ∀ v : V, (G.neighborFinset v).card = d) →
    (∀ v : V, (G.neighborFinset v).card < G.edgeSet.ncard) →
    G.Connected →
    Nonempty (G ≃g H)

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V), ¬ Nonempty V → 4 ≤ G.edgeSet.ncard →
    2 * G.edgeSet.ncard ≤ (Fintype.card V).choose 2 →
    EdgeHypomorphic G H →
    G.edgeSet.ncard = H.edgeSet.ncard →
    (∀ d : ℕ,
      (Finset.univ.filter fun v : V => (G.neighborFinset v).card = d).card =
      (Finset.univ.filter fun v : V => (H.neighborFinset v).card = d).card) →
    (¬ ∃ d : ℕ, ∀ v : V, (G.neighborFinset v).card = d) →
    (∀ v : V, (G.neighborFinset v).card < G.edgeSet.ncard) →
    G.Connected →
    Nonempty (G ≃g H)

theorem main : H1 → H2 →
    OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G H
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G H hc
  · exact @h2 V _inst1 G H hc

end OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2_H2_R1_H2_R1
