import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → (p % 8 = 1 ∨ p % 8 = 7) → 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ¬ (p : ℤ) ^ 2 ∣ ((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ (p - 1)).im

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → (p % 8 = 1 ∨ p % 8 = 7) → 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ¬ (p : ℤ) ^ 2 ∣ ((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ (p - 1)).im

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
