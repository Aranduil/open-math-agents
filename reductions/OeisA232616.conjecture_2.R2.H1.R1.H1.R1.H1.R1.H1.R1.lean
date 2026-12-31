import OMAReductions.R_OeisA232616_conjecture_2_R2_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at x = 75.
-/

namespace OMA.R_OeisA232616_conjecture_2_R2_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ x z n : ℕ, x ≤ 75 → 1 < x → ¬ IsSquare x → 1 < z → 3 ≤ n → ¬ 2 ∣ n →
    x.Coprime n → z.Coprime n → (2 ∣ x → n % 8 = 7) →
    x ^ n = z ^ 2 + n → x = 2 ∧ n = 7 ∧ z = 11

def H2 : Prop :=
  ∀ x z n : ℕ, 75 < x → x ≤ 150 → 1 < x → ¬ IsSquare x → 1 < z → 3 ≤ n → ¬ 2 ∣ n →
    x.Coprime n → z.Coprime n → (2 ∣ x → n % 8 = 7) →
    x ^ n = z ^ 2 + n → x = 2 ∧ n = 7 ∧ z = 11

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 x z n hhi
  by_cases h : x ≤ 75
  · exact h1 x z n h
  · exact h2 x z n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA232616_conjecture_2_R2_H1_R1_H1_R1_H1_R1_H1_R1
