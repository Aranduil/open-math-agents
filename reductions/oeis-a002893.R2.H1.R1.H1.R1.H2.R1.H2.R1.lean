import OMAReductions.R_oeis_a002893_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a002893_R2_H1_R1_H1_R1_H2_R1_H2_R1

open Polynomial Finset OMA.S_oeis_a002893
open Polynomial
open Polynomial
open Polynomial Finset
open Finset Polynomial
open Polynomial Finset
open Polynomial
open Polynomial Finset

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p = 1093 ∨ p = 3511 → ∀ r : ℕ, Irreducible (g (p^(r+1)))

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p = 1093 ∨ p = 3511 → ∀ r : ℕ, Irreducible (g (p^(r+1)))

theorem main : H1 → H2 → OMA.R_oeis_a002893_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002893_R2_H1_R1_H1_R1_H2_R1_H2_R1
