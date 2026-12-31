import OMAReductions.R_oeis_a088251_R1_H1_R1_H1_R1

/-!
Bisect H1 band (0, 150] at t = 75.
-/

namespace OMA.R_oeis_a088251_R1_H1_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ t : ℕ, 0 < t → t ≤ 75 → ∃ N k : ℕ, 0 < k ∧ t ≤ N ∧
    t * ((Icc 1 N).filter fun r => ¬ (r*k+1).Prime).card < N

def H2 : Prop :=
  ∀ t : ℕ, 75 < t → t ≤ 150 → ∃ N k : ℕ, 0 < k ∧ t ≤ N ∧
    t * ((Icc 1 N).filter fun r => ¬ (r*k+1).Prime).card < N

theorem main : H1 → H2 → OMA.R_oeis_a088251_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 t hlo hhi
  by_cases h : t ≤ 75
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a088251_R1_H1_R1_H1_R1_H1_R1
