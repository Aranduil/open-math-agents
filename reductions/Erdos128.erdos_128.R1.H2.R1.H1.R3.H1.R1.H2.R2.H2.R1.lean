import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2

-- Reduction Erdos128.erdos_128.R1.H2.R1.H1.R3.H1.R1.H2.R2.H2.R1 of step Erdos128.erdos_128.R1.H2.R1.H1.R3.H1.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2_H2_R1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1.OddSeven (policies)
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.RadiusSparse (round_to)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    (¬ (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2)) →
    (¬∃H:SimpleGraph V,(∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length) ∧ 50*(G.edgeSet\H.edgeSet).ncard≤ Fintype.card V^2) →
    ¬ (∃A B:Finset V,Disjoint A B ∧ A.card+B.card=Fintype.card V ∧ 1058*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤25*(Fintype.card V)^2) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    (¬ (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2)) →
    (¬∃H:SimpleGraph V,(∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length) ∧ 50*(G.edgeSet\H.edgeSet).ncard≤ Fintype.card V^2) →
    ¬ (∃A B:Finset V,Disjoint A B ∧ A.card+B.card=Fintype.card V ∧ 1058*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤25*(Fintype.card V)^2) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2_H2_R1
