import OMAReductions.R_opg_high_connectivity_no_k_n_R1_H3_R1_H1_R1

/-!
Bisect H1 band [7, 307] at n = 157.
-/

namespace OMA.R_opg_high_connectivity_no_k_n_R1_H3_R1_H1_R1_H1_R1

open OMA.S_opg_high_connectivity_no_k_n

def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 157 → ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), N ≤ Fintype.card V →
      IsKVertexConnected G n →
      (∀ v : V, n ≤ (G.neighborSet v).ncard) →
      (∀ X : Finset V, X.card = n - 5 → IsKVertexConnected (G.induce ((X : Set V)ᶜ)) 5) →
      ¬ IsMinor (⊤ : SimpleGraph (Fin n)) G →
      ∃ X : Finset V, X.card = n - 5 ∧
        ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G.induce ((X : Set V)ᶜ)) ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce ((X : Set V)ᶜ))

def H2 : Prop :=
  ∀ n : ℕ, 157 < n → n ≤ 307 → ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), N ≤ Fintype.card V →
      IsKVertexConnected G n →
      (∀ v : V, n ≤ (G.neighborSet v).ncard) →
      (∀ X : Finset V, X.card = n - 5 → IsKVertexConnected (G.induce ((X : Set V)ᶜ)) 5) →
      ¬ IsMinor (⊤ : SimpleGraph (Fin n)) G →
      ∃ X : Finset V, X.card = n - 5 ∧
        ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G.induce ((X : Set V)ᶜ)) ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce ((X : Set V)ᶜ))

theorem main : H1 → H2 → OMA.R_opg_high_connectivity_no_k_n_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 157
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_high_connectivity_no_k_n_R1_H3_R1_H1_R1_H1_R1
