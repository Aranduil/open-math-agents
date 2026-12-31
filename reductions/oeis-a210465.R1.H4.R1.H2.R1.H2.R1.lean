import OMAReductions.R_oeis_a210465_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1208.
-/

namespace OMA.R_oeis_a210465_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a210465

def H1 : Prop :=
  ∀ n : ℕ, 604 < n → n ≤ 1208 → nextPrime (a n) = a n + 4 → (nextPrime (a n) + 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1208 < n → nextPrime (a n) = a n + 4 → (nextPrime (a n) + 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a210465_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1208
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a210465_R1_H4_R1_H2_R1_H2_R1
