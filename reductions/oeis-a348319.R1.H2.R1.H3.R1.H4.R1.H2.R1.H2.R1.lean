import OMAReductions.R_oeis_a348319_R1_H2_R1_H3_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a348319_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a348319

def H1 : Prop :=
  ∀ n k : ℕ, 600 < n → n ≤ 1200 → 1 < n → 5 ≤ k →
    ((60 < n) ∨ (n ≤ 10 ∧ 40 < k)) → ¬ IsDecimalPalindrome (n ^ k)

def H2 : Prop :=
  ∀ n k : ℕ, 1200 < n → 1 < n → 5 ≤ k →
    ((60 < n) ∨ (n ≤ 10 ∧ 40 < k)) → ¬ IsDecimalPalindrome (n ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a348319_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 1200
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a348319_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
