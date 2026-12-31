import OMAReductions.R_OeisA108866_conjecture_R2_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_OeisA108866_conjecture_R2_H1_R1_H2_R1_H2_R1

open Finset OeisA108866

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 3 < p →
    ∃ c : ℕ, 2 ≤ c ∧
      (∀ e : ℕ, 2 ≤ e → e < c →
        ¬ p ^ (3 * e) ∣ ((p : ℚ) ^ e * ratExpression (p ^ e)).num.natAbs) ∧
      ¬ p ^ (c + 1) ∣ ((p : ℚ) ^ c * ratExpression (p ^ c)).num.natAbs

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → 3 < p →
    ∃ c : ℕ, 2 ≤ c ∧
      (∀ e : ℕ, 2 ≤ e → e < c →
        ¬ p ^ (3 * e) ∣ ((p : ℚ) ^ e * ratExpression (p ^ e)).num.natAbs) ∧
      ¬ p ^ (c + 1) ∣ ((p : ℚ) ^ c * ratExpression (p ^ c)).num.natAbs

theorem main : H1 → H2 → OMA.R_OeisA108866_conjecture_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_OeisA108866_conjecture_R2_H1_R1_H2_R1_H2_R1
