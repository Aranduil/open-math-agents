import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R1

-- Reduction Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R1.H2.R1 of step Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Finset OMA.R_Erdos128_erdos_128_R1 OMA.R_Erdos128_erdos_128_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → 10 < Fintype.card V → G.CliqueFree 3 →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ v, 14 * (G.neighborSet v).ncard < 5 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-! ## Common helpers -/

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → 10 < Fintype.card V → G.CliqueFree 3 →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ v, 14 * (G.neighborSet v).ncard < 5 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-! ## Common helpers -/

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R1_H2_R1
