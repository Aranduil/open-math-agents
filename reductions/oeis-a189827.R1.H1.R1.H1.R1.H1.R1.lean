import OMAReductions.R_oeis_a189827_R1_H1_R1_H1_R1

/-!
Bisect H1 at e = 75.
-/

namespace OMA.R_oeis_a189827_R1_H1_R1_H1_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ e B : ℕ, e ≤ 75 → ∃ p : ℕ, B < p ∧ p.Prime ∧ (3 ^ e * p - 2).Prime

def H2 : Prop :=
  ∀ e B : ℕ, 75 < e → e ≤ 150 → ∃ p : ℕ, B < p ∧ p.Prime ∧ (3 ^ e * p - 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a189827_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 e B hhi
  by_cases h : e ≤ 75
  · exact h1 e B h
  · exact h2 e B (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a189827_R1_H1_R1_H1_R1_H1_R1
