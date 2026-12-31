import OMAReductions.R_opg_high_connectivity_no_k_n_R1_H2_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at w = 450.
-/

namespace OMA.R_opg_high_connectivity_no_k_n_R1_H2_R2_H1_R1_H2_R1_H1_R1

open OMA.S_opg_high_connectivity_no_k_n

def H1 : Prop :=
  ∀ w : ℕ, 300 < w → w ≤ 450 → ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → IsKVertexConnected G 6 →
    ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    (∃ (t : ℕ) (T : SimpleGraph (Fin t)) (bag : Fin t → Finset V),
      T.IsTree ∧ (∀ i, (bag i).card ≤ w+1) ∧
      (∀ v, (T.induce {i | v ∈ bag i}).Connected) ∧
      (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i)) →
    ∃ a : V, IsPlanar (G.induce ({a} : Set V)ᶜ)

def H2 : Prop :=
  ∀ w : ℕ, 450 < w → w ≤ 600 → ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → IsKVertexConnected G 6 →
    ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    (∃ (t : ℕ) (T : SimpleGraph (Fin t)) (bag : Fin t → Finset V),
      T.IsTree ∧ (∀ i, (bag i).card ≤ w+1) ∧
      (∀ v, (T.induce {i | v ∈ bag i}).Connected) ∧
      (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i)) →
    ∃ a : V, IsPlanar (G.induce ({a} : Set V)ᶜ)

theorem main : H1 → H2 → OMA.R_opg_high_connectivity_no_k_n_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 w hlo hhi
  by_cases h : w ≤ 450
  · exact h1 w hlo h
  · exact h2 w (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_high_connectivity_no_k_n_R1_H2_R2_H1_R1_H2_R1_H1_R1
