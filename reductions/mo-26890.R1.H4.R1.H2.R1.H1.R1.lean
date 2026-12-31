import OMAReductions.R_mo_26890_R1_H4_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_mo_26890_R1_H4_R1_H2_R1_H1_R1

open SimpleGraph
open scoped BigOperators Sym2

def H1 : Prop :=
  ∀ k n : ℕ, k ≤ 150 → (hk : 7 ≤ k) → k % 2 = 1 → 2*k+2 ≤ n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k → ¬G.IsEdgeConnected (k+1) →
      ∀ t : Fin (k+1) ↪ Fin n,
        (∀ i : Fin 2,
          ¬ (G.Adj (t ⟨i.val, by omega⟩) (t ⟨i.val+1, by omega⟩) ∨
            ∃ c, G.Adj (t ⟨i.val, by omega⟩) c ∧ G.Adj c (t ⟨i.val+1, by omega⟩))) →
        (∀ i : Fin 2,
          ¬ (G.Adj (t (⟨i.val, by omega⟩ : Fin (k+1)).rev)
              (t (⟨i.val+1, by omega⟩ : Fin (k+1)).rev) ∨
            ∃ c, G.Adj (t (⟨i.val, by omega⟩ : Fin (k+1)).rev) c ∧
              G.Adj c (t (⟨i.val+1, by omega⟩ : Fin (k+1)).rev))) →
        ¬ (∃ A B : Finset (Fin n), Disjoint A B ∧
        (∀ x : Fin n, x ∈ A ∨ x ∈ B) ∧
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) ∧
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧ k < A.card ∧ k < B.card) →
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support

def H2 : Prop :=
  ∀ k n : ℕ, 150 < k → k ≤ 300 → (hk : 7 ≤ k) → k % 2 = 1 → 2*k+2 ≤ n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k → ¬G.IsEdgeConnected (k+1) →
      ∀ t : Fin (k+1) ↪ Fin n,
        (∀ i : Fin 2,
          ¬ (G.Adj (t ⟨i.val, by omega⟩) (t ⟨i.val+1, by omega⟩) ∨
            ∃ c, G.Adj (t ⟨i.val, by omega⟩) c ∧ G.Adj c (t ⟨i.val+1, by omega⟩))) →
        (∀ i : Fin 2,
          ¬ (G.Adj (t (⟨i.val, by omega⟩ : Fin (k+1)).rev)
              (t (⟨i.val+1, by omega⟩ : Fin (k+1)).rev) ∨
            ∃ c, G.Adj (t (⟨i.val, by omega⟩ : Fin (k+1)).rev) c ∧
              G.Adj c (t (⟨i.val+1, by omega⟩ : Fin (k+1)).rev))) →
        ¬ (∃ A B : Finset (Fin n), Disjoint A B ∧
        (∀ x : Fin n, x ∈ A ∨ x ∈ B) ∧
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) ∧
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧ k < A.card ∧ k < B.card) →
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support

theorem main : H1 → H2 → OMA.R_mo_26890_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 k n hhi
  by_cases h : k ≤ 150
  · exact h1 k n h
  · exact h2 k n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_26890_R1_H4_R1_H2_R1_H1_R1
