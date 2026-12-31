import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R2

-- Reduction ReconstructionConjecture.edge_reconstruction_conjecture.R1.H4.R2.H2.R1 of step ReconstructionConjecture.edge_reconstruction_conjecture.R1.H4.R2.H2
-- Credit: @adavidzh


namespace OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R2_H2_R1

open Classical SimpleGraph ReconstructionConjecture
open OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R2

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V), Nonempty V → 5 ≤ Fintype.card V → 5 ≤ G.edgeSet.ncard →
    G.edgeSet.ncard < 1000 * Fintype.card V →
    2 ^ (G.edgeSet.ncard - 1) ≤ Nat.factorial (Fintype.card V) →
    G.Connected → (∀ v : V, ∃ w : V, G.Adj v w) →
    (∃ u v : V, (G.neighborSet u).ncard ≠ (G.neighborSet v).ncard) →
    (∀ v : V, (G.neighborSet v).ncard ≤ Fintype.card V - 2) →
    (∃ v : V, 3 ≤ (G.neighborSet v).ncard) →
    (∀ v : V, 2 ≤ (G.neighborSet v).ncard) →
    EdgeHypomorphic G H → Hypomorphic G H → Nonempty (G ≃g H)

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V), ¬ Nonempty V → 5 ≤ Fintype.card V → 5 ≤ G.edgeSet.ncard →
    G.edgeSet.ncard < 1000 * Fintype.card V →
    2 ^ (G.edgeSet.ncard - 1) ≤ Nat.factorial (Fintype.card V) →
    G.Connected → (∀ v : V, ∃ w : V, G.Adj v w) →
    (∃ u v : V, (G.neighborSet u).ncard ≠ (G.neighborSet v).ncard) →
    (∀ v : V, (G.neighborSet v).ncard ≤ Fintype.card V - 2) →
    (∃ v : V, 3 ≤ (G.neighborSet v).ncard) →
    (∀ v : V, 2 ≤ (G.neighborSet v).ncard) →
    EdgeHypomorphic G H → Hypomorphic G H → Nonempty (G ≃g H)

theorem main : H1 → H2 →
    OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G H
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G H hc
  · exact @h2 V _inst1 G H hc

end OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R2_H2_R1
