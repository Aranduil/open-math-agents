import OMAReductions.R_OeisA197630_conjecture_R2_H3_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_OeisA197630_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

open OeisA197630

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 1000 ≤ p → p % 4 = 1 →
    ¬ ((p + 1) / 2).Prime → Squarefree ((p + 1) / 2) →
    (∀ q : ℕ, q.Prime → q ∣ (p + 1) / 2 → (q - 1) ∣ (p - 1)) →
    p % 9 ≠ 7 → p % 9 ≠ 8 → p % 25 < 21 →
    (∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ lerchQuotient p) →
    ¬ (lerchQuotient p).Prime

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → 1000 ≤ p → p % 4 = 1 →
    ¬ ((p + 1) / 2).Prime → Squarefree ((p + 1) / 2) →
    (∀ q : ℕ, q.Prime → q ∣ (p + 1) / 2 → (q - 1) ∣ (p - 1)) →
    p % 9 ≠ 7 → p % 9 ≠ 8 → p % 25 < 21 →
    (∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ lerchQuotient p) →
    ¬ (lerchQuotient p).Prime

theorem main : H1 → H2 → OMA.R_OeisA197630_conjecture_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_OeisA197630_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
