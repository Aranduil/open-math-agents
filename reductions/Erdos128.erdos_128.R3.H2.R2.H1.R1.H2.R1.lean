import OMAReductions.R_Erdos128_erdos_128_R3_H2_R2_H1_R1

-- Reduction Erdos128.erdos_128.R3.H2.R2.H1.R1.H2.R1 of step Erdos128.erdos_128.R3.H2.R2.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R3_H2_R2_H1_R1_H2_R1

open Classical Finset
open OMA.R_Erdos128_erdos_128_R3_H2_R2_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → G.CliqueFree 3 →
    4 ∣ Fintype.card V → (¬ G.Colorable 3) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∀ A W : Finset V, Disjoint A W → G.IsIndepSet (A : Set V) →
      2 * A.card + W.card = Fintype.card V →
      ∃ U : Finset V, U ⊆ W ∧ G.IsIndepSet (U : Set V) ∧
        4 * Fintype.card V ^ 2 + 25 * W.card <
          25 * (4 * (∑ a ∈ A, (W.filter (G.Adj a)).card) +
            (∑ w ∈ W, (W.filter (G.Adj w)).card) + U.card)) →
    (∃ v, Fintype.card V ≤ 3 * (univ.filter (G.Adj v)).card) →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ u ∈ S, (S.filter (G.Adj u)).card) ≤ Fintype.card V ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → G.CliqueFree 3 →
    4 ∣ Fintype.card V → (¬ G.Colorable 3) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∀ A W : Finset V, Disjoint A W → G.IsIndepSet (A : Set V) →
      2 * A.card + W.card = Fintype.card V →
      ∃ U : Finset V, U ⊆ W ∧ G.IsIndepSet (U : Set V) ∧
        4 * Fintype.card V ^ 2 + 25 * W.card <
          25 * (4 * (∑ a ∈ A, (W.filter (G.Adj a)).card) +
            (∑ w ∈ W, (W.filter (G.Adj w)).card) + U.card)) →
    (∃ v, Fintype.card V ≤ 3 * (univ.filter (G.Adj v)).card) →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ u ∈ S, (S.filter (G.Adj u)).card) ≤ Fintype.card V ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R3_H2_R2_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_Erdos128_erdos_128_R3_H2_R2_H1_R1_H2_R1
