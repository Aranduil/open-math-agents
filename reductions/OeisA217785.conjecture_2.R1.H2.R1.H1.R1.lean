import OMAReductions.R_OeisA217785_conjecture_2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_OeisA217785_conjecture_2_R1_H2_R1_H1_R1

open OeisA217785

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 2 ≤ n →
    ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ Nat.Prime (polyP n s)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 2 ≤ n →
    ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ Nat.Prime (polyP n s)

theorem main : H1 → H2 → OMA.R_OeisA217785_conjecture_2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA217785_conjecture_2_R1_H2_R1_H1_R1
