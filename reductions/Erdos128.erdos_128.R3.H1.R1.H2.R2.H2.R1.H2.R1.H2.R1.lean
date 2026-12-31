import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1

-- Reduction Erdos128.erdos_128.R3.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step Erdos128.erdos_128.R3.H1.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
open OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj], Nonempty V → G.CliqueFree 3 →
let wAdj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
 let wIn (x:Option (Fin 8)):Bool:=match x with | some _=>true | none=>false;
 let wGood (x y:Option (Fin 8)):Bool:=match x,y with | some i,some j=>wAdj i j | _,_=>false;
 let score (f:V→Option (Fin 8)):ℚ:=2000*(Fintype.card V:ℚ)*((Finset.univ.filter (fun v=>f v=none)).card:ℚ)+
   6000*∑u:V,∑v:V,if G.Adj u v ∧ wIn (f u) ∧ wIn (f v) ∧ !wGood (f u) (f v) then 1 else 0;
 (∀f:V→Option (Fin 8),2*(Fintype.card V:ℚ)^2<score f) → 4∣Fintype.card V → G.Colorable 3 →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in

/-- Second half. -/
def H2 : Prop :=
  ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj], ¬ Nonempty V → G.CliqueFree 3 →
let wAdj (i j:Fin 8):Bool:= 3≤(j.val+8-i.val)%8 && (j.val+8-i.val)%8≤5;
 let wIn (x:Option (Fin 8)):Bool:=match x with | some _=>true | none=>false;
 let wGood (x y:Option (Fin 8)):Bool:=match x,y with | some i,some j=>wAdj i j | _,_=>false;
 let score (f:V→Option (Fin 8)):ℚ:=2000*(Fintype.card V:ℚ)*((Finset.univ.filter (fun v=>f v=none)).card:ℚ)+
   6000*∑u:V,∑v:V,if G.Adj u v ∧ wIn (f u) ∧ wIn (f v) ∧ !wGood (f u) (f v) then 1 else 0;
 (∀f:V→Option (Fin 8),2*(Fintype.card V:ℚ)^2<score f) → 4∣Fintype.card V → G.Colorable 3 →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 hc
  · exact @h2 V _inst1 _inst2 G _inst4 hc

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1
