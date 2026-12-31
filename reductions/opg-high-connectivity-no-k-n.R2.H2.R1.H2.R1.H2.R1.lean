import OMAReductions.R_opg_high_connectivity_no_k_n_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 1220.
-/

namespace OMA.R_opg_high_connectivity_no_k_n_R2_H2_R1_H2_R1_H2_R1

open OMA.S_opg_high_connectivity_no_k_n

def H1 : Prop :=
  ∀ n : ℕ, 610 < n → n ≤ 1220 → ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.edgeFinset.card < 2 ^ (n - 3) * Fintype.card V →
        IsKVertexConnected G n → ¬ IsMinor (⊤ : SimpleGraph (Fin n)) G →
          ∃ X : Finset V, X.card = n - 5 ∧ IsPlanar (G.induce ((X : Set V)ᶜ))

def H2 : Prop :=
  ∀ n : ℕ, 1220 < n → ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.edgeFinset.card < 2 ^ (n - 3) * Fintype.card V →
        IsKVertexConnected G n → ¬ IsMinor (⊤ : SimpleGraph (Fin n)) G →
          ∃ X : Finset V, X.card = n - 5 ∧ IsPlanar (G.induce ((X : Set V)ᶜ))

theorem main : H1 → H2 → OMA.R_opg_high_connectivity_no_k_n_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1220
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_opg_high_connectivity_no_k_n_R2_H2_R1_H2_R1_H2_R1
