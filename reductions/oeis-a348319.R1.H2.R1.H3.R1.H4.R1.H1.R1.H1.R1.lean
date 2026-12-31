import OMAReductions.R_oeis_a348319_R1_H2_R1_H3_R1_H4_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a348319_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1

open OMA.S_oeis_a348319

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 75 → 1 < n → 5 ≤ k →
    ((60 < n) ∨ (n ≤ 10 ∧ 40 < k)) → ¬ IsDecimalPalindrome (n ^ k)

def H2 : Prop :=
  ∀ n k : ℕ, 75 < n → n ≤ 150 → 1 < n → 5 ≤ k →
    ((60 < n) ∨ (n ≤ 10 ∧ 40 < k)) → ¬ IsDecimalPalindrome (n ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a348319_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 75
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a348319_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
