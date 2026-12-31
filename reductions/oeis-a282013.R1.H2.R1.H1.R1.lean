import OMAReductions.R_oeis_a282013_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a282013_R1_H2_R1_H1_R1

open OMA.S_oeis_a282013

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → (a n = 1 →
     n = 0 ∨
     (∃ k m : ℕ, m ∈ ({5, 8, 14, 31, 47, 71, 79, 143, 248, 463, 1039} : Finset ℕ) ∧ n = 16 ^ k * m))

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → (a n = 1 →
     n = 0 ∨
     (∃ k m : ℕ, m ∈ ({5, 8, 14, 31, 47, 71, 79, 143, 248, 463, 1039} : Finset ℕ) ∧ n = 16 ^ k * m))

theorem main : H1 → H2 → OMA.R_oeis_a282013_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a282013_R1_H2_R1_H1_R1
