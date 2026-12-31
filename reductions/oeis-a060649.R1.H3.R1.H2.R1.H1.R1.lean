import OMAReductions.R_oeis_a060649_R1_H3_R1_H2_R1

/-!
Bisect H1 band (301, 602] at n = 451.
-/

namespace OMA.R_oeis_a060649_R1_H3_R1_H2_R1_H1_R1

open Polynomial
open Asymptotics Filter
open OMA.S_oeis_a060649

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 451 → Even n → 0 < a n → 0 < b (n / 2) → a n < b (n / 2)

def H2 : Prop :=
  ∀ n : ℕ, 451 < n → n ≤ 602 → Even n → 0 < a n → 0 < b (n / 2) → a n < b (n / 2)

theorem main : H1 → H2 → OMA.R_oeis_a060649_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 451
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a060649_R1_H3_R1_H2_R1_H1_R1
