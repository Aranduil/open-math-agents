import OMAReductions.R_oeis_a060649_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a060649_R1_H3_R1_H2_R1_H2_R1

open Polynomial
open Asymptotics Filter
open OMA.S_oeis_a060649

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → Even n → 0 < a n → 0 < b (n / 2) → a n < b (n / 2)

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → Even n → 0 < a n → 0 < b (n / 2) → a n < b (n / 2)

theorem main : H1 → H2 → OMA.R_oeis_a060649_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a060649_R1_H3_R1_H2_R1_H2_R1
