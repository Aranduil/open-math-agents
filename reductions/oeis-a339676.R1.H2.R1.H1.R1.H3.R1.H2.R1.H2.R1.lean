import OMAReductions.R_oeis_a339676_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a339676_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a339676

def H1 : Prop :=
  ∀ n k : ℕ, 600 < n → n ≤ 1200 → 100 < n → 5 ≤ k → ¬ IsPalindrome (n ^ k)

def H2 : Prop :=
  ∀ n k : ℕ, 1200 < n → 100 < n → 5 ≤ k → ¬ IsPalindrome (n ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a339676_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 1200
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a339676_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
