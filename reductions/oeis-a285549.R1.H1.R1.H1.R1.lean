import OMAReductions.R_oeis_a285549_R1_H1_R1

/-!
Bisect H1 band [2, 302] at n = 152.
-/

namespace OMA.R_oeis_a285549_R1_H1_R1_H1_R1

open Finset
open OMA.S_oeis_a285549

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 152 → ∃ k : ℕ, isTerm k n

def H2 : Prop :=
  ∀ n : ℕ, 152 < n → n ≤ 302 → ∃ k : ℕ, isTerm k n

theorem main : H1 → H2 → OMA.R_oeis_a285549_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 152
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a285549_R1_H1_R1_H1_R1
