import OMAReductions.R_oeis_a210465_R1_H4_R1_H2_R1

/-!
Bisect H1 band (302, 604] at n = 453.
-/

namespace OMA.R_oeis_a210465_R1_H4_R1_H2_R1_H1_R1

open OMA.S_oeis_a210465

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 453 → nextPrime (a n) = a n + 4 → (nextPrime (a n) + 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 453 < n → n ≤ 604 → nextPrime (a n) = a n + 4 → (nextPrime (a n) + 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a210465_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 453
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a210465_R1_H4_R1_H2_R1_H1_R1
