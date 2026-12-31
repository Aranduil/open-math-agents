import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2

-- Reduction Erdos128.erdos_128.R1.H2.R1.H1.R3.H1.R1.H2.R2.H1.R1 of step Erdos128.erdos_128.R1.H2.R1.H1.R3.H1.R1.H2.R2.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2_H1_R1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1.OddSeven (policies)
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.RadiusSparse (round_to)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (V:Type) [Fintype V] (G H:SimpleGraph V), Nonempty V → (∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length) →
    ¬ (∀v:V,∀w:H.Walk v v,Odd w.length→59≤ w.length) →
    Fintype.card V^2 < 71*(G.edgeSet\H.edgeSet).ncard →
    50*(G.edgeSet\H.edgeSet).ncard ≤ Fintype.card V^2 →
    ¬ (∃A B:Finset V,Disjoint A B ∧ A.card+B.card=Fintype.card V ∧ 1058*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤25*(Fintype.card V)^2) →
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G H:SimpleGraph V), ¬ Nonempty V → (∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length) →
    ¬ (∀v:V,∀w:H.Walk v v,Odd w.length→59≤ w.length) →
    Fintype.card V^2 < 71*(G.edgeSet\H.edgeSet).ncard →
    50*(G.edgeSet\H.edgeSet).ncard ≤ Fintype.card V^2 →
    ¬ (∃A B:Finset V,Disjoint A B ∧ A.card+B.card=Fintype.card V ∧ 1058*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤25*(Fintype.card V)^2) →
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G H
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G H hc
  · exact @h2 V _inst1 G H hc

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2_H1_R1
