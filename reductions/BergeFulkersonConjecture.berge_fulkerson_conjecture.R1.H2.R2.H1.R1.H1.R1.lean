import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2_H1_R1_H1_R1

open Finset SimpleGraph BergeFulkersonConjecture
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (H : SimpleGraph (Fin n)), IsCubic H → H.IsBridgeless →
    ∃ Q : Fin 5 → H.Subgraph, (∀ j, (Q j).IsPerfectMatching) ∧
      ∀ a ∈ H.edgeSet, ∃ j, a ∈ (Q j).edgeSet

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (H : SimpleGraph (Fin n)), IsCubic H → H.IsBridgeless →
    ∃ Q : Fin 5 → H.Subgraph, (∀ j, (Q j).IsPerfectMatching) ∧
      ∀ a ∈ H.edgeSet, ∃ j, a ∈ (Q j).edgeSet

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2_H1_R1_H1_R1
