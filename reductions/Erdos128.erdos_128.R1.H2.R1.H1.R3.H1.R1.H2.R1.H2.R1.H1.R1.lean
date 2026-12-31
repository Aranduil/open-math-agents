import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1

-- Reduction Erdos128.erdos_128.R1.H2.R1.H1.R3.H1.R1.H2.R1.H2.R1.H1.R1 of step Erdos128.erdos_128.R1.H2.R1.H1.R3.H1.R1.H2.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1_H1_R1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.RadiusSparse (round_to)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Nonempty V → G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    (¬ (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2)) →
    (¬∃(m:ℕ)(H:SimpleGraph V)(d:DecidableRel H.Adj),2≤ m ∧ H.CliqueFree 3 ∧ Nonempty (SimpleGraph.cycleGraph (2*m+1) ↪g H) ∧
 (∀v:V,∀w:H.Walk v v,Odd w.length → 2*m+1≤ w.length) ∧
 {i|(@SimpleGraph.isHermitian_adjMatrix V ℝ H d _ _).eigenvalues i<0}.ncard ≤ {i|((SimpleGraph.cycleGraph (2*m+1)).isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard ∧
 50*(2*(2*m+1)^2)*(G.edgeSet\H.edgeSet).ncard+50*(Fintype.card V)^2 ≤ (2*(2*m+1)^2)*(Fintype.card V)^2) →
    (∃(g:ℕ)(H:SimpleGraph V),(g=7 ∨ g=9 ∨ g=11 ∨ g=13) ∧ ∃t:H→g SimpleGraph.cycleGraph g,¬ (∀i:Fin g,g*(univ.filter (fun x:V=>t x=i)).card=Fintype.card V) ∧ 25*g*(2*g-1)*(G.edgeSet\H.edgeSet).ncard≤2*(g^2-25)*(Fintype.card V)^2) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), ¬ Nonempty V → G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    (¬ (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2)) →
    (¬∃(m:ℕ)(H:SimpleGraph V)(d:DecidableRel H.Adj),2≤ m ∧ H.CliqueFree 3 ∧ Nonempty (SimpleGraph.cycleGraph (2*m+1) ↪g H) ∧
 (∀v:V,∀w:H.Walk v v,Odd w.length → 2*m+1≤ w.length) ∧
 {i|(@SimpleGraph.isHermitian_adjMatrix V ℝ H d _ _).eigenvalues i<0}.ncard ≤ {i|((SimpleGraph.cycleGraph (2*m+1)).isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard ∧
 50*(2*(2*m+1)^2)*(G.edgeSet\H.edgeSet).ncard+50*(Fintype.card V)^2 ≤ (2*(2*m+1)^2)*(Fintype.card V)^2) →
    (∃(g:ℕ)(H:SimpleGraph V),(g=7 ∨ g=9 ∨ g=11 ∨ g=13) ∧ ∃t:H→g SimpleGraph.cycleGraph g,¬ (∀i:Fin g,g*(univ.filter (fun x:V=>t x=i)).card=Fintype.card V) ∧ 25*g*(2*g-1)*(G.edgeSet\H.edgeSet).ncard≤2*(g^2-25)*(Fintype.card V)^2) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G hc
  · exact @h2 V _inst1 _inst2 G hc

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1_H1_R1
