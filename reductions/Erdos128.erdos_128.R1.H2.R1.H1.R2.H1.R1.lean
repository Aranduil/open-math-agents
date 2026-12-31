import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R2

-- Reduction Erdos128.erdos_128.R1.H2.R1.H1.R2.H1.R1 of step Erdos128.erdos_128.R1.H2.R1.H1.R2.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R2_H1_R1

open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → G.CliqueFree 3 →
    10 ∣ Fintype.card V → 20 * G.edgeSet.ncard = 3 * Fintype.card V ^ 2 →
    (∀ I : Set V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → 2 * I.ncard < Fintype.card V) →
      ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2

-- Strictly below the endpoint, only diameter-two graphs remain.

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → G.CliqueFree 3 →
    10 ∣ Fintype.card V → 20 * G.edgeSet.ncard = 3 * Fintype.card V ^ 2 →
    (∀ I : Set V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → 2 * I.ncard < Fintype.card V) →
      ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2

-- Strictly below the endpoint, only diameter-two graphs remain.

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R2_H1_R1
