import OMAReductions.R_Erdos151_erdos_151_R2_H3_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Erdos151_erdos_151_R2_H3_R1_H1_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (G : SimpleGraph (Fin (n + 1))),
    6 ≤ Erdos151.H (n + 1) → Erdos151.H n < Erdos151.H (n + 1) →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    (∃ K e : Finset (Fin (n + 1)), K.card = 4 ∧ e ⊆ K ∧ e.card = 2 ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → (G.Adj x y ↔ ({x, y} : Finset _) ≠ e)) ∧
      ∀ z, (∀ u ∈ e, G.Adj u z) → z ∈ K) →
    cliqueTransversalNumber G ≤ (n + 1) - Erdos151.H (n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin (n + 1))),
    6 ≤ Erdos151.H (n + 1) → Erdos151.H n < Erdos151.H (n + 1) →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    (∃ K e : Finset (Fin (n + 1)), K.card = 4 ∧ e ⊆ K ∧ e.card = 2 ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → (G.Adj x y ↔ ({x, y} : Finset _) ≠ e)) ∧
      ∀ z, (∀ u ∈ e, G.Adj u z) → z ∈ K) →
    cliqueTransversalNumber G ≤ (n + 1) - Erdos151.H (n + 1)

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos151_erdos_151_R2_H3_R1_H1_R1_H1_R1
