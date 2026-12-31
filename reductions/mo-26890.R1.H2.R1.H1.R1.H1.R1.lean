import OMAReductions.R_mo_26890_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_26890_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open Classical in
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open Classical in
open SimpleGraph
open SimpleGraph
open Classical in
open SimpleGraph
open Classical in
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph
open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 7 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected 5 → ¬ G.IsEdgeConnected 6 →
      ∀ t : Fin 6 ↪ Fin n,
        ¬ G.Adj (t 0) (t 1) → ¬ G.Adj (t 5) (t 4) →
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 7 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected 5 → ¬ G.IsEdgeConnected 6 →
      ∀ t : Fin 6 ↪ Fin n,
        ¬ G.Adj (t 0) (t 1) → ¬ G.Adj (t 5) (t 4) →
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support

theorem main : H1 → H2 → OMA.R_mo_26890_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_26890_R1_H2_R1_H1_R1_H1_R1
