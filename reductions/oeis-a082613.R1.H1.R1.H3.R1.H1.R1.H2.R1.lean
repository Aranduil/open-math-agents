import OMAReductions.R_oeis_a082613_R1_H1_R1_H3_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_oeis_a082613_R1_H1_R1_H3_R1_H1_R1_H2_R1

open OMA.S_oeis_a082613

def H1 : Prop :=
  ∀ n P : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 60 < n → 0 < P → P < 21 ^ n → IsDecimalPalindrome P → 3 ^ n ∣ P →
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2 ^ n ∣ y ∧ y ≤ P

def H2 : Prop :=
  ∀ n P : ℕ, 300 < n → n ≤ 300 → 60 < n → 0 < P → P < 21 ^ n → IsDecimalPalindrome P → 3 ^ n ∣ P →
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2 ^ n ∣ y ∧ y ≤ P

theorem main : H1 → H2 → OMA.R_oeis_a082613_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 n P hlo
  by_cases h : n ≤ 300
  · exact h1 n P hlo h
  · exact h2 n P (Nat.lt_of_not_ge h)

end OMA.R_oeis_a082613_R1_H1_R1_H3_R1_H1_R1_H2_R1
