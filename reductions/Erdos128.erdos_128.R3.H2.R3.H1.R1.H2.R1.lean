import OMAReductions.R_Erdos128_erdos_128_R3_H2_R3_H1_R1

-- Reduction Erdos128.erdos_128.R3.H2.R3.H1.R1.H2.R1 of step Erdos128.erdos_128.R3.H2.R3.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Nonempty V → 10 < Fintype.card V → G.CliqueFree 3 → 4 ∣ Fintype.card V →
    Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G → ¬ G.Colorable 3 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∃ u w : V, ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset w).card) →
    (∀ (u w : V) (J : Finset V), J ⊆ G.neighborFinset w \ G.neighborFinset u →
      Fintype.card V ≤ 2 * ((G.neighborFinset u).card + J.card) + 1 →
      Fintype.card V ^ 2 < 50 * ∑ z ∈ J, ((G.neighborFinset u).filter (G.Adj z)).card) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], ¬ Nonempty V → 10 < Fintype.card V → G.CliqueFree 3 → 4 ∣ Fintype.card V →
    Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G → ¬ G.Colorable 3 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∃ u w : V, ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset w).card) →
    (∀ (u w : V) (J : Finset V), J ⊆ G.neighborFinset w \ G.neighborFinset u →
      Fintype.card V ≤ 2 * ((G.neighborFinset u).card + J.card) + 1 →
      Fintype.card V ^ 2 < 50 * ∑ z ∈ J, ((G.neighborFinset u).filter (G.Adj z)).card) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 hc
  · exact @h2 V _inst1 _inst2 G _inst4 hc

end OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1
