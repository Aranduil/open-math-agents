import OMAReductions.R_oeis_a242170_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 1208.
-/

namespace OMA.R_oeis_a242170_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a242170 Finset Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 604 < n → n ≤ 1208 → ∃ d : ℕ, d ∣ centralTrinomial n ∧ Squarefree d ∧
    d.Coprime (2*n).factorial ∧ 2^n < d^2

def H2 : Prop :=
  ∀ n : ℕ, 1208 < n → ∃ d : ℕ, d ∣ centralTrinomial n ∧ Squarefree d ∧
    d.Coprime (2*n).factorial ∧ 2^n < d^2

theorem main : H1 → H2 → OMA.R_oeis_a242170_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1208
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a242170_R2_H1_R1_H2_R1_H2_R1
