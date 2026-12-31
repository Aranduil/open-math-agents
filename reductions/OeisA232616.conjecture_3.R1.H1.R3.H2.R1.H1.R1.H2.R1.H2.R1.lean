import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R3_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p a k n u : ℕ, 600 < p → p ≤ 1200 → p.Prime → p ≠ 2 → 0 < a → 0 < k → 0 < u →
    ¬ p ∣ u → n = p ^ (k * 2) * (u * u) → ¬ 2 ∣ n → ¬ IsSquare (p * a) →
    ∀ c d : ℕ, c * d = a ^ n →
      ¬ (p ^ (n - k * 2) * c + 2 * u = d ∨ d + 2 * u = p ^ (n - k * 2) * c)

def H2 : Prop :=
  ∀ p a k n u : ℕ, 1200 < p → p.Prime → p ≠ 2 → 0 < a → 0 < k → 0 < u →
    ¬ p ∣ u → n = p ^ (k * 2) * (u * u) → ¬ 2 ∣ n → ¬ IsSquare (p * a) →
    ∀ c d : ℕ, c * d = a ^ n →
      ¬ (p ^ (n - k * 2) * c + 2 * u = d ∨ d + 2 * u = p ^ (n - k * 2) * c)

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p a k n u hlo
  by_cases h : p ≤ 1200
  · exact h1 p a k n u hlo h
  · exact h2 p a k n u (Nat.lt_of_not_ge h)

end OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1
