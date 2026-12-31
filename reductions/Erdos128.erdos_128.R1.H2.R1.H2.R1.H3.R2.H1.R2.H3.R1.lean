import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R2

-- Reduction Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2.H1.R2.H3.R1 of step Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2.H1.R2.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R2_H3_R1

open Finset SimpleGraph Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → G.CliqueFree 3 →
    11 ≤ Fintype.card V →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ v, 14 * ((univ : Finset V).filter (G.Adj v)).card < 5 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (¬ ∃ c : V → Fin 5, ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u) →
    Fintype.card V ^ 2 < 6 * G.edgeSet.ncard →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → G.CliqueFree 3 →
    11 ≤ Fintype.card V →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ v, 14 * ((univ : Finset V).filter (G.Adj v)).card < 5 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (¬ ∃ c : V → Fin 5, ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u) →
    Fintype.card V ^ 2 < 6 * G.edgeSet.ncard →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R2.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R2_H3_R1
