import OMAReductions.R_mo_241958_R1_H3_R1

/-!
Split H3 at m = 300.
-/

namespace OMA.R_mo_241958_R1_H3_R1_H3_R1

open OMA.S_mo_241958
open Computability Turing StateTransition BigOperators

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → ∀ A : Set Word, InNP A →
    polyManyOne A {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      m ≤ n ∧ admissible G ∧ G.Connected ∧ x = encodeGraph n G [] ∧
      CycleOn G n Finset.univ}

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∀ A : Set Word, InNP A →
    polyManyOne A {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      m ≤ n ∧ admissible G ∧ G.Connected ∧ x = encodeGraph n G [] ∧
      CycleOn G n Finset.univ}

theorem main : H1 → H2 → OMA.R_mo_241958_R1_H3_R1.H3 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_mo_241958_R1_H3_R1_H3_R1
