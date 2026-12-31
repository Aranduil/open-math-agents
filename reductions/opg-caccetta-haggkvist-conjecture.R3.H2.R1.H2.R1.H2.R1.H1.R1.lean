import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open OMA.S_opg_caccetta_haggkvist_conjecture

def H1 : Prop :=
  ∀ n r : ℕ, n ≤ 150 → ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj],
    2 ≤ r → 3*r < n →
    (∀ v, ¬ G.Adj v v) → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ v, outdegree G v = r) →
    (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    ¬ HasDirectedCycleOfLength G 3 →
    ∃ k, k ≤ ⌈(n : ℚ) / (r : ℚ)⌉₊ ∧ HasDirectedCycleOfLength G k

def H2 : Prop :=
  ∀ n r : ℕ, 150 < n → n ≤ 300 → ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj],
    2 ≤ r → 3*r < n →
    (∀ v, ¬ G.Adj v v) → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ v, outdegree G v = r) →
    (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    ¬ HasDirectedCycleOfLength G 3 →
    ∃ k, k ≤ ⌈(n : ℚ) / (r : ℚ)⌉₊ ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n r hhi
  by_cases h : n ≤ 150
  · exact h1 n r h
  · exact h2 n r (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H2_R1_H1_R1
