import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R1

-- Reduction ReconstructionConjecture.edge_reconstruction_conjecture.R1.H4.R1.H2.R1 of step ReconstructionConjecture.edge_reconstruction_conjecture.R1.H4.R1.H2
-- Credit: @adavidzh


namespace OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R1_H2_R1

open SimpleGraph ReconstructionConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V), Nonempty V → 4 ≤ Fintype.card V → 4 ≤ G.edgeSet.ncard →
  G.edgeSet.ncard < 1000 * Fintype.card V →
  2 ^ (G.edgeSet.ncard - 1) ≤ Nat.factorial (Fintype.card V) →
  G.Connected →
  (∀ v : V, ∃ u w : V, G.Adj v u ∧
    (G.neighborSet u).ncard = (G.neighborSet w).ncard + 1) →
  EdgeHypomorphic G H → Hypomorphic G H → Nonempty (G ≃g H)

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V), ¬ Nonempty V → 4 ≤ Fintype.card V → 4 ≤ G.edgeSet.ncard →
  G.edgeSet.ncard < 1000 * Fintype.card V →
  2 ^ (G.edgeSet.ncard - 1) ≤ Nat.factorial (Fintype.card V) →
  G.Connected →
  (∀ v : V, ∃ u w : V, G.Adj v u ∧
    (G.neighborSet u).ncard = (G.neighborSet w).ncard + 1) →
  EdgeHypomorphic G H → Hypomorphic G H → Nonempty (G ≃g H)

theorem main : H1 → H2 →
    OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G H
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G H hc
  · exact @h2 V _inst1 G H hc

end OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R1_H2_R1
