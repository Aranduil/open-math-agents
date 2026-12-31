import OMAReductions.R_Erdos151_erdos_151_R2_H3_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Erdos151_erdos_151_R2_H3_R1_H2_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (G : SimpleGraph (Fin (n + 1))),
    6 ≤ Erdos151.H (n + 1) → Erdos151.H n < Erdos151.H (n + 1) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    (∀ K A : Finset (Fin (n + 1)), G.IsClique (K : Set (Fin (n + 1))) → A ⊂ K →
      A.card + Erdos151.H (n + 1 -
        (K ∪ A.biUnion (fun x => univ.filter (G.Adj x))).card) <
        Erdos151.H (n + 1)) →
    (3 + Erdos151.H (n + 1 - (3 * Erdos151.H (n + 1) - 10)) < Erdos151.H (n + 1)) →
    (∃ K T : Finset (Fin (n + 1)), G.IsNClique 4 K ∧ T ⊆ K ∧ T.card = 3 ∧
      ∀ e ⊆ T, e.card = 2 → ∃ z ∉ K, ∀ u ∈ e, G.Adj u z) →
    cliqueTransversalNumber G ≤ (n + 1) - Erdos151.H (n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin (n + 1))),
    6 ≤ Erdos151.H (n + 1) → Erdos151.H n < Erdos151.H (n + 1) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    (∀ K A : Finset (Fin (n + 1)), G.IsClique (K : Set (Fin (n + 1))) → A ⊂ K →
      A.card + Erdos151.H (n + 1 -
        (K ∪ A.biUnion (fun x => univ.filter (G.Adj x))).card) <
        Erdos151.H (n + 1)) →
    (3 + Erdos151.H (n + 1 - (3 * Erdos151.H (n + 1) - 10)) < Erdos151.H (n + 1)) →
    (∃ K T : Finset (Fin (n + 1)), G.IsNClique 4 K ∧ T ⊆ K ∧ T.card = 3 ∧
      ∀ e ⊆ T, e.card = 2 → ∃ z ∉ K, ∀ u ∈ e, G.Adj u z) →
    cliqueTransversalNumber G ≤ (n + 1) - Erdos151.H (n + 1)

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos151_erdos_151_R2_H3_R1_H2_R1_H1_R1
