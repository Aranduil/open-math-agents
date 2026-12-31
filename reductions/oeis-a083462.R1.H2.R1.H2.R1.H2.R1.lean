import OMAReductions.R_oeis_a083462_R1_H2_R1_H2_R1

/-!
Refine H2 at e = 1200.
-/

namespace OMA.R_oeis_a083462_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a083462

def H1 : Prop :=
  ∀ e n : ℕ, 600 < e → e ≤ 1200 → 33 ≤ e → Odd e → n ≤ 1000 → n ∉ knownPositives →
    ¬ isPalindrome (n + 2 ^ e)

def H2 : Prop :=
  ∀ e n : ℕ, 1200 < e → 33 ≤ e → Odd e → n ≤ 1000 → n ∉ knownPositives →
    ¬ isPalindrome (n + 2 ^ e)

theorem main : H1 → H2 → OMA.R_oeis_a083462_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 e n hlo
  by_cases h : e ≤ 1200
  · exact h1 e n hlo h
  · exact h2 e n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a083462_R1_H2_R1_H2_R1_H2_R1
