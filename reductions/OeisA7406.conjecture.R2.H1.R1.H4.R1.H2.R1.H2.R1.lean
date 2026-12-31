import OMAReductions.R_OeisA7406_conjecture_R2_H1_R1_H4_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_OeisA7406_conjecture_R2_H1_R1_H4_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p t : ℕ, 600 < p → p ≤ 1200 → p.Prime → 2047 < p → (p - 1) / 2 < t → t ≤ p - 8 →
    p < 2 * (p - 1 - t).factorial ^ 2 →
    p ∣ OeisA7406.a (p - 1 - t) →
    ¬ p ^ 3 ∣ OeisA7406.a t

def H2 : Prop :=
  ∀ p t : ℕ, 1200 < p → p.Prime → 2047 < p → (p - 1) / 2 < t → t ≤ p - 8 →
    p < 2 * (p - 1 - t).factorial ^ 2 →
    p ∣ OeisA7406.a (p - 1 - t) →
    ¬ p ^ 3 ∣ OeisA7406.a t

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R2_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 p t hlo
  by_cases h : p ≤ 1200
  · exact h1 p t hlo h
  · exact h2 p t (Nat.lt_of_not_ge h)

end OMA.R_OeisA7406_conjecture_R2_H1_R1_H4_R1_H2_R1_H2_R1
