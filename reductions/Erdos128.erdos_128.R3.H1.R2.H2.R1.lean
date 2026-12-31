import OMAReductions.R_Erdos128_erdos_128_R3_H1_R2

-- Reduction Erdos128.erdos_128.R3.H1.R2.H2.R1 of step Erdos128.erdos_128.R3.H1.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R3_H1_R2_H2_R1

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R3_H1_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 3)), Nonempty V → G.CliqueFree 3 → 4 ∣ Fintype.card V →
    (∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborFinset u ∪ G.neighborFinset w).card < Fintype.card V) →
    (∃ z : V, 3 * (G.neighborFinset z).card < Fintype.card V) →
    ((0 : ℤ) < ∑ z : V,
      (3 * ((G.neighborFinset z).card : ℤ) - Fintype.card V) *
        (2 * ((G.neighborFinset z).card : ℤ) - Fintype.card V)) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 3)), ¬ Nonempty V → G.CliqueFree 3 → 4 ∣ Fintype.card V →
    (∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborFinset u ∪ G.neighborFinset w).card < Fintype.card V) →
    (∃ z : V, 3 * (G.neighborFinset z).card < Fintype.card V) →
    ((0 : ℤ) < ∑ z : V,
      (3 * ((G.neighborFinset z).card : ℤ) - Fintype.card V) *
        (2 * ((G.neighborFinset z).card : ℤ) - Fintype.card V)) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R3_H1_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4 c
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 c hc
  · exact @h2 V _inst1 _inst2 G _inst4 c hc

end OMA.R_Erdos128_erdos_128_R3_H1_R2_H2_R1
