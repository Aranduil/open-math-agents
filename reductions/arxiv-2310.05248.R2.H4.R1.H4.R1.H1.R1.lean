import OMAReductions.R_arxiv_2310_05248_R2_H4_R1_H4_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_arxiv_2310_05248_R2_H4_R1_H4_R1_H1_R1

open Finset OMA.S_arxiv_2310_05248

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 150 → ∀ (G : SimpleGraph (Fin m ⊕ Fin n)),
    (∀ a b : Fin m, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
    (∀ a b : Fin n, ¬ G.Adj (Sum.inr a) (Sum.inr b)) →
    ∀ N : Fin n → Finset (Fin m),
    (∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y)) →
    (∃ y, 4 ≤ (N y).card) →
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support

def H2 : Prop :=
  ∀ m n : ℕ, 150 < m → m ≤ 300 → ∀ (G : SimpleGraph (Fin m ⊕ Fin n)),
    (∀ a b : Fin m, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
    (∀ a b : Fin n, ¬ G.Adj (Sum.inr a) (Sum.inr b)) →
    ∀ N : Fin n → Finset (Fin m),
    (∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y)) →
    (∃ y, 4 ≤ (N y).card) →
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support

theorem main : H1 → H2 → OMA.R_arxiv_2310_05248_R2_H4_R1_H4_R1.H1 := by
  intro h1 h2 m n hhi
  by_cases h : m ≤ 150
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2310_05248_R2_H4_R1_H4_R1_H1_R1
