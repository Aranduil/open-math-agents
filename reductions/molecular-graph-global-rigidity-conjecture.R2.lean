import OMAStatements.S_molecular_graph_global_rigidity_conjecture

/-!
# A split of the molecular global rigidity conjecture

Split by whether the vertices can be ordered so that in the square of G the
initial four form a clique and each later vertex has at least three earlier
neighbours. This split proves nothing by itself.

Jordán and Tanigawa, Globally rigid powers of graphs (2022), proved necessity
in general and sufficiency when G is 3-edge-connected. The family in H1
overlaps with theirs, for example on complete graphs of order at least five.
-/

namespace OMA.R_molecular_graph_global_rigidity_conjecture_R2

open OMA.S_molecular_graph_global_rigidity_conjecture
open scoped Classical

/-- The conjecture when the square admits the ordering described above. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n → (∀ v, 2 ≤ G.degree v) →
    (∃ σ : Fin n ≃ Fin n,
      (∀ i j : Fin n, i.val < 4 → j.val < 4 → i ≠ j → (square G).Adj (σ i) (σ j)) ∧
      ∀ i : Fin n, 4 ≤ i.val →
        3 ≤ (Finset.univ.filter fun j => j < i ∧ (square G).Adj (σ i) (σ j)).card) →
    (IsGloballyRigid (square G) ↔ IsFourConnected (square G) ∧ IsHighlyTreeConnected G)

/-- The conjecture when the square admits no such ordering. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n → (∀ v, 2 ≤ G.degree v) →
    (¬ ∃ σ : Fin n ≃ Fin n,
      (∀ i j : Fin n, i.val < 4 → j.val < 4 → i ≠ j → (square G).Adj (σ i) (σ j)) ∧
      ∀ i : Fin n, 4 ≤ i.val →
        3 ≤ (Finset.univ.filter fun j => j < i ∧ (square G).Adj (σ i) (σ j)).card) →
    (IsGloballyRigid (square G) ↔ IsFourConnected (square G) ∧ IsHighlyTreeConnected G)

theorem main : H1 → H2 → type_of% @OMA.S_molecular_graph_global_rigidity_conjecture.main := by
  intro h₁ h₂ n G hn hδ
  exact Classical.byCases (h₁ n G hn hδ) (h₂ n G hn hδ)

end OMA.R_molecular_graph_global_rigidity_conjecture_R2
