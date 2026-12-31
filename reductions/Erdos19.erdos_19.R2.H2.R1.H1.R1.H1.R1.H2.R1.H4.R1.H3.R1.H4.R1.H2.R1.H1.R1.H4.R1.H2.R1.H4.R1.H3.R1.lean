import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

/-! Reduction of P4.H4.R1.H3 (no C_4 in S_5 at k = 7, pd <= 9) via k = 12 absorption, 5-critical subgraph, VAL classification, and 54 overfull refutations. -/

open private Point Block Space pairs large pairDegree largeDegree quadDegree QuadFrame QuadCore
  QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi cblk csz balScore nb S5 e5 phi2 IsChordlessCycle cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace E19H3Root
open Finset E19QuadTight E19H4Absorb7Pd9
open scoped Classical

private def IsSimpleGraph (H : S) : Prop := ∀ e ∈ H, e.card = 2

private def FiveEdgeColorable (H : S) : Prop :=
  ∃ col : B → Fin 5, ∀ e1 ∈ H, ∀ e2 ∈ H, e1 ≠ e2 → (e1 ∩ e2).Nonempty → col e1 ≠ col e2

private def FiveCritical (H : S) : Prop :=
  IsSimpleGraph H ∧ (∀ v : V, PairDegree H v ≤ 5) ∧ ¬ FiveEdgeColorable H ∧
    ∀ e ∈ H, FiveEdgeColorable (H.erase e)

private def HasBipS5 (H : S) : Prop :=
  ∃ side : V → Bool, ∀ u v : V,
    PairDegree H u = 5 → PairDegree H v = 5 → ({u, v} : B) ∈ H → side u ≠ side v

private def edgeBlock (p : Nat × Nat) : B :=
  if h1 : p.1 < 12 then
    if h2 : p.2 < 12 then ({⟨p.1, h1⟩, ⟨p.2, h2⟩} : B) else ∅
  else ∅

private def graphOfEdges (es : List (Nat × Nat)) : S :=
  (es.map edgeBlock).toFinset

private def overfull54 : List (Nat × List (Nat × Nat)) := [
  (4, [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)]),
  (6, [(0, 3), (0, 4), (0, 5), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 8), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 8)]),
  (6, [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 3), (1, 4), (1, 5), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 8), (3, 6), (3, 7), (4, 7), (4, 8), (5, 6), (5, 8)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (2, 5), (2, 6), (2, 7), (2, 8), (2, 10), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (9, 10)]),
  (8, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (3, 8), (3, 10), (4, 5), (4, 6), (4, 7), (4, 9), (4, 10), (5, 8)]),
  (8, [(0, 4), (0, 5), (0, 6), (0, 7), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (5, 9), (6, 10), (7, 9), (8, 10), (9, 10)]),
  (8, [(0, 4), (0, 5), (0, 6), (0, 7), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (5, 10), (6, 9), (7, 9), (8, 10), (9, 10)]),
  (8, [(0, 4), (0, 5), (0, 6), (0, 7), (0, 9), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 10), (5, 10), (6, 9), (7, 8), (8, 10), (9, 10)]),
  (8, [(0, 4), (0, 5), (0, 6), (0, 7), (0, 9), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (5, 10), (6, 10), (7, 9), (8, 10), (9, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (5, 10), (6, 10), (7, 9), (9, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 8), (4, 9), (5, 8), (5, 10), (6, 9), (7, 9)]),
  (8, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 8), (4, 9), (5, 8), (5, 10), (6, 9), (7, 9)]),
  (8, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 10), (6, 9), (7, 8)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)]),
  (8, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 10), (6, 8), (7, 9)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (4, 10), (5, 8), (6, 8), (7, 9)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 10), (5, 8), (6, 8), (7, 9), (9, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 8), (4, 9), (5, 9), (5, 10), (6, 10), (7, 8)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 8), (4, 9), (4, 10), (5, 9), (6, 10), (7, 8)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 5), (1, 6), (1, 7), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 10), (5, 9), (6, 10), (7, 8), (9, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 10), (6, 10), (7, 8), (9, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (6, 9), (7, 8), (9, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 10), (5, 9), (6, 8), (7, 8), (9, 10)]),
  (8, [(0, 4), (0, 6), (0, 7), (0, 8), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 10), (6, 8), (7, 9)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 9), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 10), (5, 10), (6, 9), (7, 8), (9, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 10), (5, 9), (6, 9), (7, 10), (9, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 8), (4, 9), (5, 8), (6, 9), (7, 8), (9, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (4, 10), (5, 8), (6, 9), (7, 8), (9, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 10), (5, 8), (6, 8), (7, 8), (9, 10)]),
  (8, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 10), (5, 9), (5, 10), (6, 8), (7, 8)]),
  (8, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 10), (6, 8), (7, 8)]),
  (8, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)]),
  (8, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 10), (5, 8), (5, 9), (6, 10), (7, 10)]),
  (8, [(0, 4), (0, 6), (0, 7), (0, 8), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 10), (5, 8), (5, 9), (6, 10), (7, 10)]),
  (8, [(0, 4), (0, 6), (0, 7), (0, 8), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (4, 10), (5, 9), (5, 10), (6, 9), (7, 9)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 9), (5, 10), (6, 8), (7, 8)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 8), (6, 10), (7, 8), (9, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 9), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)]),
  (8, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 10), (6, 10), (7, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (4, 10), (5, 10), (6, 10), (7, 9)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 10), (6, 10), (7, 8), (9, 10)]),
  (8, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 10), (6, 8), (7, 8), (9, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (4, 10), (5, 10), (6, 9), (7, 8), (9, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (4, 10), (5, 9), (5, 10), (6, 8), (7, 8)]),
  (8, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (4, 10), (5, 9), (5, 10), (6, 9), (7, 10)]),
  (8, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 10), (5, 9), (6, 9), (7, 9), (9, 10)]),
  (9, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (2, 5), (2, 6), (2, 7), (2, 8), (2, 10), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (5, 9)]),
  (9, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 10), (3, 5), (3, 6), (3, 7), (3, 8), (3, 10), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (9, 10)]),
  (9, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (3, 8), (3, 10), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (5, 10)]),
  (10, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (5, 10)])
]

private lemma not_fiveEdgeColorable_remaining {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) :
    ¬ FiveEdgeColorable (remaining M A) := by
  rintro ⟨col, hcol⟩
  apply QuadCore.noAbsorption hM
  let cM : large M → Fin 12 := fun T => Fin.castLE (by omega) (c T)
  let N : Fin 12 → Space := fun i =>
    if hi : i.val < 7 then
      (A.filter fun p => p.2 = ⟨i.val, hi⟩).image Prod.fst
    else
      (remaining M A).filter fun e => col e = ⟨i.val - 7, by omega⟩
  have hbi : univ.biUnion N = pairs M := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, N]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hlt
      · rcases mem_image.mp hi with ⟨p, hp, rfl⟩
        exact (hA.1 p (mem_filter.mp hp).1).1
      · exact (mem_sdiff.mp (mem_filter.mp hi).1).1
    · intro he
      by_cases hrem : e ∈ remaining M A
      · refine ⟨⟨(col e).val + 7, by omega⟩, ?_⟩
        have hnot : ¬ ((col e).val + 7 < 7) := by omega
        simp only [hnot, dite_false, mem_filter]
        exact ⟨hrem, Fin.ext (by simp)⟩
      · have himg : e ∈ A.image Prod.fst := by
          by_contra hno
          exact hrem (mem_sdiff.mpr ⟨he, hno⟩)
        rcases mem_image.mp himg with ⟨p, hp, rfl⟩
        refine ⟨⟨p.2.val, by omega⟩, ?_⟩
        have hlt : p.2.val < 7 := p.2.isLt
        simp only [hlt, dite_true, mem_image, mem_filter]
        exact ⟨p, ⟨hp, Fin.ext rfl⟩, rfl⟩
  refine ⟨12, le_rfl, cM, N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T1 T2 hne hmeet hEq
    exact hc T1 T2 hne hmeet (Fin.ext (by simpa [cM] using congrArg Fin.val hEq))
  · intro i e he
    have : e ∈ univ.biUnion N := mem_biUnion.mpr ⟨i, mem_univ _, he⟩
    rwa [hbi] at this
  · intro i e1 he1 e2 he2 hne
    dsimp only [N] at he1 he2
    split_ifs at he1 he2 with hlt
    · rcases mem_image.mp he1 with ⟨p1, hp1, rfl⟩
      rcases mem_image.mp he2 with ⟨p2, hp2, rfl⟩
      have h1 := mem_filter.mp hp1
      have h2 := mem_filter.mp hp2
      have hpne : p1 ≠ p2 := fun h => hne (congrArg Prod.fst h)
      exact (hA.2 p1 h1.1 p2 h2.1 hpne).2 (h1.2.trans h2.2.symm)
    · have h1 := mem_filter.mp he1
      have h2 := mem_filter.mp he2
      by_contra hnd
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨v, hv1, hv2⟩ := hnd
      exact hcol e1 h1.1 e2 h2.1 hne ⟨v, mem_inter.mpr ⟨hv1, hv2⟩⟩ (h1.2.trans h2.2.symm)
  · intro T e he
    dsimp only [N, cM] at he
    have hlt : (c T).val < 7 := (c T).isLt
    simp only [Fin.val_castLE, hlt, dite_true, mem_image, mem_filter] at he
    rcases he with ⟨p, ⟨hp, hpc⟩, rfl⟩
    exact (hA.1 p hp).2 T (by simpa [Fin.ext_iff] using hpc.symm)
  · intro v
    have hemp : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N = ∅ := by
      rw [hbi, sdiff_eq_empty_iff_subset]
      intro e he
      have hm := mem_filter.mp he
      exact mem_filter.mpr ⟨hm.1, hm.2.1⟩
    rw [hemp, card_empty]
  · intro Bsub _ hne
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ?_⟩
    simp [hbi]

private lemma exists_five_critical_subgraph {E : S} (hsimp : IsSimpleGraph E)
    (hdeg : ∀ v : V, PairDegree E v ≤ 5) (hnot : ¬ FiveEdgeColorable E) :
    ∃ H : S, H ⊆ E ∧ FiveCritical H := by
  let P : ℕ → Prop := fun m =>
    ∃ H : S, H ⊆ E ∧ ¬ FiveEdgeColorable H ∧ H.card = m
  have hex : ∃ m, P m := ⟨E.card, E, Subset.rfl, hnot, rfl⟩
  let m0 := Nat.find hex
  obtain ⟨H, hHE, hHnot, hHcard⟩ := Nat.find_spec hex
  refine ⟨H, hHE, ?_, ?_, hHnot, ?_⟩
  · intro e he; exact hsimp e (hHE he)
  · intro v
    exact (card_le_card (filter_subset_filter _ hHE)).trans (hdeg v)
  · intro e he
    by_contra hnc
    have hlt : (H.erase e).card < m0 := by
      rw [card_erase_of_mem he, hHcard]
      have hpos : 0 < H.card := card_pos.mpr ⟨e, he⟩
      omega
    exact Nat.find_min hex hlt ⟨H.erase e, (erase_subset e H).trans hHE, hnc, rfl⟩

private lemma hasBipS5_of_subset {H E : S} (hsub : H ⊆ E)
    (hdeg : ∀ v : V, PairDegree E v ≤ 5) (hbip : HasBipS5 E) : HasBipS5 H := by
  obtain ⟨side, hside⟩ := hbip
  refine ⟨side, fun u v hu hv huv => ?_⟩
  have huE : PairDegree E u = 5 := by
    have hle := card_le_card (filter_subset_filter (fun e : B => u ∈ e) hsub)
    have h5 := hdeg u
    change PairDegree H u ≤ PairDegree E u at hle
    omega
  have hvE : PairDegree E v = 5 := by
    have hle := card_le_card (filter_subset_filter (fun e : B => v ∈ e) hsub)
    have h5 := hdeg v
    change PairDegree H v ≤ PairDegree E v at hle
    omega
  exact hside u v huE hvE (hsub huv)

private abbrev H1_prop : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi2 M A ≤ phi2 M D) →
    (∀ v, rdeg M A v ≤ 5) →
    HasBipS5 (remaining M A)

private abbrev H2_prop : Prop :=
  ∀ H : S, FiveCritical H → HasBipS5 H →
    ∃ g ∈ overfull54, ∃ σ : Equiv.Perm V,
      ∀ u v : V, ({u, v} : B) ∈ H ↔ ({σ u, σ v} : B) ∈ graphOfEdges g.2

private abbrev H3_prop : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi2 M A ≤ phi2 M D) →
    (∀ v, rdeg M A v ≤ 5) →
    HasBipS5 (remaining M A) →
    ∀ g ∈ overfull54, ∀ σ : Equiv.Perm V,
      (∀ u v : V, ({u, v} : B) ∈ graphOfEdges g.2 → ({σ u, σ v} : B) ∈ remaining M A) →
      False

end E19H3Root

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1

def H1 : Prop := E19H3Root.H1_prop
def H2 : Prop := E19H3Root.H2_prop
def H3 : Prop := E19H3Root.H3_prop

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 L M hL hM h9 hno6 c hc hbal hpos A hA hmin2 hr5 _ _
  have hbipE : E19H3Root.HasBipS5 (remaining M A) :=
    h1 L M hL hM h9 hno6 c hc hbal hpos A hA hmin2 hr5
  have hnot5 : ¬ E19H3Root.FiveEdgeColorable (remaining M A) :=
    E19H3Root.not_fiveEdgeColorable_remaining hM hc hA
  have hsimp : E19H3Root.IsSimpleGraph (remaining M A) := fun e he =>
    E19H4Absorb7Pd9.pair2 (Finset.mem_sdiff.mp he).1
  obtain ⟨H, hHE, hcrit⟩ := E19H3Root.exists_five_critical_subgraph hsimp hr5 hnot5
  have hbipH : E19H3Root.HasBipS5 H := E19H3Root.hasBipS5_of_subset hHE hr5 hbipE
  obtain ⟨g, hg, σ, hσ⟩ := h2 H hcrit hbipH
  exact h3 L M hL hM h9 hno6 c hc hbal hpos A hA hmin2 hr5 hbipE g hg σ.symm (fun u v huv => by
    have hmem : ({σ.symm u, σ.symm v} : B) ∈ H := (hσ (σ.symm u) (σ.symm v)).mpr (by simpa using huv)
    exact hHE hmem)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
