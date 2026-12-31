import OMAReductions.R_Erdos644_erdos_644_parts_i_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (301, 602] at m = 451.
-/

namespace OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 301 < m → m ≤ 451 → ∃ K : ℕ, ∀ k ≥ K, ∀ (V : Type) [DecidableEq V]
    (G : Finset (Finset V)), (∀ e ∈ G, e.card = k) →
    (∀ E : Finset (Finset V), E ⊆ G → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2) →
    (∃ a ∈ G, ¬ ({e : Finset V | e ∈ G ∧ k/4 < (a ∩ e).card} :
      Set (Finset V)).HasFiniteTransversal (k/(3*m))) →
    (∀ a ∈ G, ∀ b ∈ G, ¬ Disjoint a b) →
    (G : Set (Finset V)).HasFiniteTransversal ((3*m+4)*k/(4*m))

def H2 : Prop :=
  ∀ m : ℕ, 451 < m → m ≤ 602 → ∃ K : ℕ, ∀ k ≥ K, ∀ (V : Type) [DecidableEq V]
    (G : Finset (Finset V)), (∀ e ∈ G, e.card = k) →
    (∀ E : Finset (Finset V), E ⊆ G → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2) →
    (∃ a ∈ G, ¬ ({e : Finset V | e ∈ G ∧ k/4 < (a ∩ e).card} :
      Set (Finset V)).HasFiniteTransversal (k/(3*m))) →
    (∀ a ∈ G, ∀ b ∈ G, ¬ Disjoint a b) →
    (G : Set (Finset V)).HasFiniteTransversal ((3*m+4)*k/(4*m))

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 451
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
