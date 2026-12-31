import OMAReductions.R_oeis_a088251_R1_H1_R1_H1_R1

/-!
Refine H2 at t = 300.
-/

namespace OMA.R_oeis_a088251_R1_H1_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ t : ℕ, 150 < t → t ≤ 300 → t ≤ 300 → ∃ N k : ℕ, 0 < k ∧ t ≤ N ∧
    t * ((Icc 1 N).filter fun r => ¬ (r*k+1).Prime).card < N

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → t ≤ 300 → ∃ N k : ℕ, 0 < k ∧ t ≤ N ∧
    t * ((Icc 1 N).filter fun r => ¬ (r*k+1).Prime).card < N

theorem main : H1 → H2 → OMA.R_oeis_a088251_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 300
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a088251_R1_H1_R1_H1_R1_H2_R1
