import OMAStatements.S_max_minimal_dominating_sets

/-!
This is a split by whether deleting at most ⌊n/183⌋ vertices can leave a chordal graph.
It proves nothing by itself. We express chordality by requiring every nonempty
induced subgraph to have a vertex whose neighbors form a clique.

For chordal graphs, Abu-Khzam and Heggernes (2016) and Golovach et al. (2019)
proved stronger bounds of 1.5214^n and 1.5048^n, respectively.
-/

namespace OMA.R_max_minimal_dominating_sets_R2

open OMA.S_max_minimal_dominating_sets

/-- The bound holds if deleting at most ⌊n/183⌋ vertices can leave a chordal graph. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∃ X : Finset (Fin n), X.card ≤ n / 183 ∧
      ∀ V ⊆ Xᶜ, V.Nonempty → ∃ s ∈ V,
        ∀ x ∈ V, G.Adj s x → ∀ y ∈ V, G.Adj s y → x ≠ y → G.Adj x y) →
    count G ^ 6 ≤ 15 ^ n

/-- The bound holds if no deletion of at most ⌊n/183⌋ vertices leaves a chordal graph. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ (∃ X : Finset (Fin n), X.card ≤ n / 183 ∧
      ∀ V ⊆ Xᶜ, V.Nonempty → ∃ s ∈ V,
        ∀ x ∈ V, G.Adj s x → ∀ y ∈ V, G.Adj s y → x ≠ y → G.Adj x y) →
    count G ^ 6 ≤ 15 ^ n

theorem main : H1 → H2 → type_of% @OMA.S_max_minimal_dominating_sets.main := by
  intro h1 h2 n G
  exact Classical.byCases (h1 n G) (h2 n G)

end OMA.R_max_minimal_dominating_sets_R2
