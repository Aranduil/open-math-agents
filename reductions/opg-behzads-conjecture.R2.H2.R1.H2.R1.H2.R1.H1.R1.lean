import OMAReductions.R_opg_behzads_conjecture_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_opg_behzads_conjecture_R2_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n D : ℕ, n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → 6 ≤ D → G.maxDegree ≤ D → D + 2 ≤ n →
      ∃ (cv : Fin n → Fin (D + 2)) (ce : G.edgeSet → Fin (D + 2)),
        OMA.S_opg_behzads_conjecture.IsTotalColoring G cv ce

def H2 : Prop :=
  ∀ n D : ℕ, 150 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → 6 ≤ D → G.maxDegree ≤ D → D + 2 ≤ n →
      ∃ (cv : Fin n → Fin (D + 2)) (ce : G.edgeSet → Fin (D + 2)),
        OMA.S_opg_behzads_conjecture.IsTotalColoring G cv ce

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n D hhi
  by_cases h : n ≤ 150
  · exact h1 n D h
  · exact h2 n D (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_behzads_conjecture_R2_H2_R1_H2_R1_H2_R1_H1_R1
