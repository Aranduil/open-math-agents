import OMAReductions.R_oeis_a307792_R1_H1_R2_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_oeis_a307792_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1

open Finset
open Finset
open Finset
open Finset
open Finset Filter

def H1 : Prop :=
  ∀ a : ℕ, 600 < a → a ≤ 1200 → 10^98 ≤ a →
    (Nat.digits 10 (3*(20*a+11)*(3*a+2))).prod ≠ 10*a+6 ∧
    (Nat.digits 10 (3*(4*a+3)*(15*a+13))).prod ≠ 10*a+8

def H2 : Prop :=
  ∀ a : ℕ, 1200 < a → 10^98 ≤ a →
    (Nat.digits 10 (3*(20*a+11)*(3*a+2))).prod ≠ 10*a+6 ∧
    (Nat.digits 10 (3*(4*a+3)*(15*a+13))).prod ≠ 10*a+8

theorem main : H1 → H2 → OMA.R_oeis_a307792_R1_H1_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a hlo
  by_cases h : a ≤ 1200
  · exact h1 a hlo h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a307792_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1
