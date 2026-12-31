import OMAReductions.R_mo_241958_R1_H3_R1

/-!
Split H1 at B = 300.
-/

namespace OMA.R_mo_241958_R1_H3_R1_H1_R1

open OMA.S_mo_241958
open Computability Turing StateTransition BigOperators

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → InP {w | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (ls : List ℕ),
    w = encodeGraph n G ls ∧ normalized ls ∧ ls.sum = n ∧
    admissible G ∧ boundedExceptional B ls ∧
    ∃ bs, ChosenCycles G (ls.filter (fun k => k ≠ 3)) bs ∧
      LocalTest G (remaining bs)}

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → InP {w | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (ls : List ℕ),
    w = encodeGraph n G ls ∧ normalized ls ∧ ls.sum = n ∧
    admissible G ∧ boundedExceptional B ls ∧
    ∃ bs, ChosenCycles G (ls.filter (fun k => k ≠ 3)) bs ∧
      LocalTest G (remaining bs)}

theorem main : H1 → H2 → OMA.R_mo_241958_R1_H3_R1.H1 := by
  intro h1 h2 B
  by_cases h : B ≤ 300
  · exact h1 B h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_mo_241958_R1_H3_R1_H1_R1
