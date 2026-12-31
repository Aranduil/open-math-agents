import OMAReductions.R_oeis_a344142_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1232.
-/

namespace OMA.R_oeis_a344142_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a344142
open Polynomial
open scoped Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 616 < n → n ≤ 1232 → Even n →
    ∃ p : (ZMod 2)[X], p.natDegree = n ∧ p.support.card = 5 ∧ Irreducible p

def H2 : Prop :=
  ∀ n : ℕ, 1232 < n → Even n →
    ∃ p : (ZMod 2)[X], p.natDegree = n ∧ p.support.card = 5 ∧ Irreducible p

theorem main : H1 → H2 → OMA.R_oeis_a344142_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1232
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a344142_R1_H1_R1_H2_R1_H2_R1
