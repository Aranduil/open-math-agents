import OMAReductions.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H1_R1

/-!
Bisect H1 at x = 75.
-/

namespace OMA.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H1_R1_H1_R1

open OeisA83753

def H1 : Prop :=
  ∀ x p : ℕ, x ≤ 75 → 1 < x → p.Prime → 5 ≤ p → (15 < x ∨ 41 < p) →
    Odd (Nat.digits 10 (x ^ p)).length → ¬ IsDecimalPalindrome (x ^ p)

def H2 : Prop :=
  ∀ x p : ℕ, 75 < x → x ≤ 150 → 1 < x → p.Prime → 5 ≤ p → (15 < x ∨ 41 < p) →
    Odd (Nat.digits 10 (x ^ p)).length → ¬ IsDecimalPalindrome (x ^ p)

theorem main : H1 → H2 → OMA.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 x p hhi
  by_cases h : x ≤ 75
  · exact h1 x p h
  · exact h2 x p (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H1_R1_H1_R1
