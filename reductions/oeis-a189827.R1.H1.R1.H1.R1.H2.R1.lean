import OMAReductions.R_oeis_a189827_R1_H1_R1_H1_R1

/-!
Refine H2 at e = 300.
-/

namespace OMA.R_oeis_a189827_R1_H1_R1_H1_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ e B : ℕ, 150 < e → e ≤ 300 → e ≤ 300 → ∃ p : ℕ, B < p ∧ p.Prime ∧ (3 ^ e * p - 2).Prime

def H2 : Prop :=
  ∀ e B : ℕ, 300 < e → e ≤ 300 → ∃ p : ℕ, B < p ∧ p.Prime ∧ (3 ^ e * p - 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a189827_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 e B hlo
  by_cases h : e ≤ 300
  · exact h1 e B hlo h
  · exact h2 e B (Nat.lt_of_not_ge h)

end OMA.R_oeis_a189827_R1_H1_R1_H1_R1_H2_R1
