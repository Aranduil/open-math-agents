import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H1_R2_H2_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1

open Finset
open scoped BigOperators Classical
open Finset
open OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.S_opg_caccetta_haggkvist_conjecture

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 150 → ∀ (G : Digraph (Fin (3 * r))) [DecidableRel G.Adj],
    7 ≤ r →
    (∀ v, ¬ G.Adj v v) → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ v, outdegree G v = r) →
    (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (∃ v, (Finset.univ.filter fun u => G.Adj u v).card < r) →
    (∃ w, r < (Finset.univ.filter fun u => G.Adj u w).card) →
    HasDirectedCycleOfLength G 3

def H2 : Prop :=
  ∀ r : ℕ, 150 < r → r ≤ 300 → ∀ (G : Digraph (Fin (3 * r))) [DecidableRel G.Adj],
    7 ≤ r →
    (∀ v, ¬ G.Adj v v) → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ v, outdegree G v = r) →
    (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (∃ v, (Finset.univ.filter fun u => G.Adj u v).card < r) →
    (∃ w, r < (Finset.univ.filter fun u => G.Adj u w).card) →
    HasDirectedCycleOfLength G 3

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 r hhi
  by_cases h : r ≤ 150
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1
