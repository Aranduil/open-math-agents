import OMAReductions.R_oeis_a047363_R1_H2_R3

/-!
Refine H1 at m = 10.
-/

namespace OMA.R_oeis_a047363_R1_H2_R3_H1_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 10 → (∀ k : ℕ, 6*m ≠ k^3) →
    (m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5) →
    ∀ B : ℕ, ∃ X : ℕ, B < X ∧ ∃ s : Finset ℕ, 5*X^5 < s.card ∧
      ∀ n ∈ s, 16*X^6 ≤ n ∧ n < 17*X^6 ∧
        IsPrimePow n ∧ IsPrimePow (n^3 - 6*m) ∧ IsPrimePow (n^3 + 6*m)

def H2 : Prop :=
  ∀ m : ℕ, 10 < m → (∀ k : ℕ, 6*m ≠ k^3) →
    (m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5) →
    ∀ B : ℕ, ∃ X : ℕ, B < X ∧ ∃ s : Finset ℕ, 5*X^5 < s.card ∧
      ∀ n ∈ s, 16*X^6 ≤ n ∧ n < 17*X^6 ∧
        IsPrimePow n ∧ IsPrimePow (n^3 - 6*m) ∧ IsPrimePow (n^3 + 6*m)

theorem main : H1 → H2 → OMA.R_oeis_a047363_R1_H2_R3.H1 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 10
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a047363_R1_H2_R3_H1_R1
