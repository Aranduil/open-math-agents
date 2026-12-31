import OMAReductions.R_opg_behzads_conjecture_R2_H2_R1_H2_R2_H2_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_opg_behzads_conjecture_R2_H2_R1_H2_R2_H2_R1_H1_R1

open OMA.S_opg_behzads_conjecture

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 150 → 6 ≤ d → ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ d → G.Connected → 3 ≤ G.minDegree → ¬ G.IsRegularOfDegree G.maxDegree →
      ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce

def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → 6 ≤ d → ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ d → G.Connected → 3 ≤ G.minDegree → ¬ G.IsRegularOfDegree G.maxDegree →
      ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 d hhi
  by_cases h : d ≤ 150
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_behzads_conjecture_R2_H2_R1_H2_R2_H2_R1_H1_R1
