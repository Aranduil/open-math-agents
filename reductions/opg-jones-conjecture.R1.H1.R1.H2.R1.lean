import OMAReductions.R_opg_jones_conjecture_R1_H1_R1

/-!
# Cycle-Packing Number Split (`ν(G) = 2` vs. `3 ≤ ν(G)`) for Jones's Conjecture (`R1.H1.R1.H2`)

Splits `opg-jones-conjecture.R1.H1.R1.H2` (`2 ≤ cyclePackingNumber G`) into the boundary case
`cyclePackingNumber G = 2` (`H1`, where `τ(G) ≤ 4`) and higher packing numbers `3 ≤ cyclePackingNumber G` (`H2`).
-/

open OMA.S_opg_jones_conjecture

namespace OMA.R_opg_jones_conjecture_R1_H1_R1_H2_R1

/-- Boundary packing number `cyclePackingNumber G = 2` (`feedbackVertexNumber G ≤ 4`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → G.Preconnected → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsAcyclic → (∀ v₀ : V, ¬ (G.induce (({v₀} : Set V)ᶜ)).IsAcyclic) →
    cyclePackingNumber G = 2 →
    feedbackVertexNumber G ≤ 4

/-- Higher packing number `3 ≤ cyclePackingNumber G`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → G.Preconnected → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsAcyclic → (∀ v₀ : V, ¬ (G.induce (({v₀} : Set V)ᶜ)).IsAcyclic) →
    3 ≤ cyclePackingNumber G →
    feedbackVertexNumber G ≤ 2 * cyclePackingNumber G

theorem main : H1 → H2 → OMA.R_opg_jones_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 V _ G hplanar hpre hbridgeless hacyc hall hcp
  by_cases hcp2 : cyclePackingNumber G = 2
  · have hres := h1 V G hplanar hpre hbridgeless hacyc hall hcp2
    rw [hcp2]
    exact hres
  · exact h2 V G hplanar hpre hbridgeless hacyc hall (by omega)

end OMA.R_opg_jones_conjecture_R1_H1_R1_H2_R1
