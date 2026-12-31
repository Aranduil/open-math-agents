import OMAReductions.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at x = 450.
-/

namespace OMA.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H2_R1_H1_R1

open OeisA83753

def H1 : Prop :=
  ∀ x p : ℕ, 300 < x → x ≤ 450 → 1 < x → p.Prime → 5 ≤ p → (15 < x ∨ 41 < p) →
    Odd (Nat.digits 10 (x ^ p)).length → ¬ IsDecimalPalindrome (x ^ p)

def H2 : Prop :=
  ∀ x p : ℕ, 450 < x → x ≤ 600 → 1 < x → p.Prime → 5 ≤ p → (15 < x ∨ 41 < p) →
    Odd (Nat.digits 10 (x ^ p)).length → ¬ IsDecimalPalindrome (x ^ p)

theorem main : H1 → H2 → OMA.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 x p hlo hhi
  by_cases h : x ≤ 450
  · exact h1 x p hlo h
  · exact h2 x p (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H2_R1_H1_R1
