import OMAReductions.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R4_H2_R1

/-!
Bisect H1 band [3, 303] at d = 153.
-/

namespace OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R4_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → d ≤ 153 → ∃ f : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj],
    (∀ v, ¬ D.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => D.Adj v w)).card = f) →
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, d ≤ (A.filter (fun w => D.Adj v w)).card) ∧
      (∀ v ∈ Aᶜ, d ≤ (Aᶜ.filter (fun w => D.Adj v w)).card)

def H2 : Prop :=
  ∀ d : ℕ, 153 < d → d ≤ 303 → ∃ f : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj],
    (∀ v, ¬ D.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => D.Adj v w)).card = f) →
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, d ≤ (A.filter (fun w => D.Adj v w)).card) ∧
      (∀ v ∈ Aᶜ, d ≤ (Aᶜ.filter (fun w => D.Adj v w)).card)

theorem main : H1 → H2 → OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R4_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 153
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R4_H2_R1_H1_R1
