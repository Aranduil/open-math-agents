import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → IsWallSunSunPrime p → ¬ 5 ^ (p - 1) ≡ 1 [MOD p ^ 2]

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → IsWallSunSunPrime p → ¬ 5 ^ (p - 1) ≡ 1 [MOD p ^ 2]

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1
