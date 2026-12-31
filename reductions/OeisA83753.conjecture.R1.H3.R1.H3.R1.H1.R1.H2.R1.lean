import OMAReductions.R_OeisA83753_conjecture_R1_H3_R1_H3_R1_H1_R1

/-!
Refine H2 at x = 300.
-/

namespace OMA.R_OeisA83753_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1

open OeisA83753

def H1 : Prop :=
  ∀ x e : ℕ, 150 < x → x ≤ 300 → x ≤ 300 → 1 < x → 11 ∣ x → (220 < x ∨ (e.Prime ∧ 41 < e)) →
    ((e.Prime ∧ 5 ≤ e) ∨ e = 6 ∨ e = 8 ∨ e = 9) →
    Even (Nat.digits 10 (x ^ e)).length → ¬ IsDecimalPalindrome (x ^ e)

def H2 : Prop :=
  ∀ x e : ℕ, 300 < x → x ≤ 300 → 1 < x → 11 ∣ x → (220 < x ∨ (e.Prime ∧ 41 < e)) →
    ((e.Prime ∧ 5 ≤ e) ∨ e = 6 ∨ e = 8 ∨ e = 9) →
    Even (Nat.digits 10 (x ^ e)).length → ¬ IsDecimalPalindrome (x ^ e)

theorem main : H1 → H2 → OMA.R_OeisA83753_conjecture_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 x e hlo
  by_cases h : x ≤ 300
  · exact h1 x e hlo h
  · exact h2 x e (Nat.lt_of_not_ge h)

end OMA.R_OeisA83753_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1
