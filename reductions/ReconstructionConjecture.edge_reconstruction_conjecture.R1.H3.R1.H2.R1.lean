import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H3_R1

-- Reduction ReconstructionConjecture.edge_reconstruction_conjecture.R1.H3.R1.H2.R1 of step ReconstructionConjecture.edge_reconstruction_conjecture.R1.H3.R1.H2
-- Credit: @adavidzh

open SimpleGraph ReconstructionConjecture

namespace OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H3_R1_H2_R1

variable {V : Type} [Fintype V]
open OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∀ {U : Type} [Fintype U] (G H : SimpleGraph U), Nonempty U → 4 ≤ Fintype.card U → 4 ≤ G.edgeSet.ncard →
    1000 * Fintype.card U ≤ G.edgeSet.ncard →
    2 ^ (G.edgeSet.ncard - 1) ≤ Nat.factorial (Fintype.card U) →
    G.Connected → (∀ v : U, ∃ w : U, G.Adj v w) →
    (∃ u v : U, (G.neighborSet u).ncard ≠ (G.neighborSet v).ncard) →
    (∀ u v, G.Adj u v → ¬ ((∀ z, (G.neighborSet u).ncard ≠ (G.neighborSet z).ncard + 1) ∧
      (∀ z, (G.neighborSet v).ncard ≠ (G.neighborSet z).ncard + 1))) →
    EdgeHypomorphic G H → Hypomorphic G H → Nonempty (G ≃g H)

/-- Second half. -/
def H2 : Prop :=
  ∀ {U : Type} [Fintype U] (G H : SimpleGraph U), ¬ Nonempty U → 4 ≤ Fintype.card U → 4 ≤ G.edgeSet.ncard →
    1000 * Fintype.card U ≤ G.edgeSet.ncard →
    2 ^ (G.edgeSet.ncard - 1) ≤ Nat.factorial (Fintype.card U) →
    G.Connected → (∀ v : U, ∃ w : U, G.Adj v w) →
    (∃ u v : U, (G.neighborSet u).ncard ≠ (G.neighborSet v).ncard) →
    (∀ u v, G.Adj u v → ¬ ((∀ z, (G.neighborSet u).ncard ≠ (G.neighborSet z).ncard + 1) ∧
      (∀ z, (G.neighborSet v).ncard ≠ (G.neighborSet z).ncard + 1))) →
    EdgeHypomorphic G H → Hypomorphic G H → Nonempty (G ≃g H)

theorem main : H1 → H2 →
    OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro U _inst1 G H
  by_cases hc : Nonempty U
  · exact @h1 U _inst1 G H hc
  · exact @h2 U _inst1 G H hc

end OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H3_R1_H2_R1
