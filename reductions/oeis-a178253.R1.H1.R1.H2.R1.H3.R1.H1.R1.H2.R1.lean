import OMAReductions.R_oeis_a178253_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_oeis_a178253_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

open Finset OMA.R_oeis_a178253_R1_H1_R1

def H1 : Prop :=
  ∀ a b c : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 42 ≤ a → a < b → b < c →
    (∀ i j : ℕ, 0 < i → i ≤ 24 → 0 < j → j ≤ 24 → 42 ≤ Nat.dist (i*a) (j*b)) →
    (∃ i j u v k : ℕ, 0 < k ∧ i+j ≤ 24 ∧ u+v+k ≤ 24 ∧
       Nat.dist (i*a+j*b) (u*a+v*b+k*c) < 42) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

def H2 : Prop :=
  ∀ a b c : ℕ, 300 < a → a ≤ 300 → 42 ≤ a → a < b → b < c →
    (∀ i j : ℕ, 0 < i → i ≤ 24 → 0 < j → j ≤ 24 → 42 ≤ Nat.dist (i*a) (j*b)) →
    (∃ i j u v k : ℕ, 0 < k ∧ i+j ≤ 24 ∧ u+v+k ≤ 24 ∧
       Nat.dist (i*a+j*b) (u*a+v*b+k*c) < 42) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

theorem main : H1 → H2 → OMA.R_oeis_a178253_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 a b c hlo
  by_cases h : a ≤ 300
  · exact h1 a b c hlo h
  · exact h2 a b c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a178253_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
