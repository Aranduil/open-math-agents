import OMAReductions.R_OeisA232616_conjecture_2_R2_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at x = 300.
-/

namespace OMA.R_OeisA232616_conjecture_2_R2_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ x z n : ℕ, 150 < x → x ≤ 300 → x ≤ 300 → 1 < x → ¬ IsSquare x → 1 < z → 3 ≤ n → ¬ 2 ∣ n →
    x.Coprime n → z.Coprime n → (2 ∣ x → n % 8 = 7) →
    x ^ n = z ^ 2 + n → x = 2 ∧ n = 7 ∧ z = 11

def H2 : Prop :=
  ∀ x z n : ℕ, 300 < x → x ≤ 300 → 1 < x → ¬ IsSquare x → 1 < z → 3 ≤ n → ¬ 2 ∣ n →
    x.Coprime n → z.Coprime n → (2 ∣ x → n % 8 = 7) →
    x ^ n = z ^ 2 + n → x = 2 ∧ n = 7 ∧ z = 11

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 x z n hlo
  by_cases h : x ≤ 300
  · exact h1 x z n hlo h
  · exact h2 x z n (Nat.lt_of_not_ge h)

end OMA.R_OeisA232616_conjecture_2_R2_H1_R1_H1_R1_H1_R1_H2_R1
