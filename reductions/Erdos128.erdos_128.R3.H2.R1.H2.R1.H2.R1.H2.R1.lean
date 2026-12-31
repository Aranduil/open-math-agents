import OMAReductions.R_Erdos128_erdos_128_R3_H2_R1_H2_R1_H2_R1

-- Reduction Erdos128.erdos_128.R3.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos128.erdos_128.R3.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → 10 < Fintype.card V → G.CliqueFree 3 →
    100 ∣ Fintype.card V → ¬G.Colorable 3 → 1000 ≤ Fintype.card V →
    (∃ a b : V, a ≠ b ∧ G.neighborSet a ⊆ G.neighborSet b ∧
      (G.neighborSet a).ncard = (2*Fintype.card V+23)/25+1 ∧
      ∀ u : V, u ≠ a → (G.neighborSet a).ncard < (G.neighborSet u).ncard) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (↑I : Set V) →
      23*#I+2*Fintype.card V < 25*({x | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v)=v) ∧ ∀ v, G.Adj v (τ v)) →
    (∀ D : Finset V, 24*#D ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard ≤ (Fintype.card V)^2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → 10 < Fintype.card V → G.CliqueFree 3 →
    100 ∣ Fintype.card V → ¬G.Colorable 3 → 1000 ≤ Fintype.card V →
    (∃ a b : V, a ≠ b ∧ G.neighborSet a ⊆ G.neighborSet b ∧
      (G.neighborSet a).ncard = (2*Fintype.card V+23)/25+1 ∧
      ∀ u : V, u ≠ a → (G.neighborSet a).ncard < (G.neighborSet u).ncard) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (↑I : Set V) →
      23*#I+2*Fintype.card V < 25*({x | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v)=v) ∧ ∀ v, G.Adj v (τ v)) →
    (∀ D : Finset V, 24*#D ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard ≤ (Fintype.card V)^2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_Erdos128_erdos_128_R3_H2_R1_H2_R1_H2_R1_H2_R1
