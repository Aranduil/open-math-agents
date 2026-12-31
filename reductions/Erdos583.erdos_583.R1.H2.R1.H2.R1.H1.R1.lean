import OMAReductions.R_Erdos583_erdos_583_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Erdos583_erdos_583_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      ¬ G.IsAcyclic →
      (n + 1) / 2 < G.edgeFinset.card →
      (∀ w u₁ u₂ : Fin n, u₁ ≠ u₂ → G.degree u₁ = 1 → G.degree u₂ = 1 →
        ¬ (G.Adj w u₁ ∧ G.Adj w u₂)) →
      (∀ u w : Fin n, G.degree u = 1 → G.Adj w u → 3 ≤ G.degree w) →
      (∃ v : Fin n, Even (G.degree v)) →
      (Finset.univ.filter (fun v : Fin n =>
        Even (G.degree v) ∧
          4 ≤ (Finset.univ.filter (fun u : Fin n => Even (G.degree u) ∧ G.Adj v u)).card)).card ≤ 2 →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        G.IsDecomposition D ∧
        D.card ≤ (n + 1) / 2

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      ¬ G.IsAcyclic →
      (n + 1) / 2 < G.edgeFinset.card →
      (∀ w u₁ u₂ : Fin n, u₁ ≠ u₂ → G.degree u₁ = 1 → G.degree u₂ = 1 →
        ¬ (G.Adj w u₁ ∧ G.Adj w u₂)) →
      (∀ u w : Fin n, G.degree u = 1 → G.Adj w u → 3 ≤ G.degree w) →
      (∃ v : Fin n, Even (G.degree v)) →
      (Finset.univ.filter (fun v : Fin n =>
        Even (G.degree v) ∧
          4 ≤ (Finset.univ.filter (fun u : Fin n => Even (G.degree u) ∧ G.Adj v u)).card)).card ≤ 2 →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        G.IsDecomposition D ∧
        D.card ≤ (n + 1) / 2

theorem main : H1 → H2 → OMA.R_Erdos583_erdos_583_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos583_erdos_583_R1_H2_R1_H2_R1_H1_R1
