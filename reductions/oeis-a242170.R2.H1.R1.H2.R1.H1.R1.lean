import OMAReductions.R_oeis_a242170_R2_H1_R1_H2_R1

/-!
Bisect H1 band (302, 604] at n = 453.
-/

namespace OMA.R_oeis_a242170_R2_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a242170 Finset Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 453 → ∃ d : ℕ, d ∣ centralTrinomial n ∧ Squarefree d ∧
    d.Coprime (2*n).factorial ∧ 2^n < d^2

def H2 : Prop :=
  ∀ n : ℕ, 453 < n → n ≤ 604 → ∃ d : ℕ, d ∣ centralTrinomial n ∧ Squarefree d ∧
    d.Coprime (2*n).factorial ∧ 2^n < d^2

theorem main : H1 → H2 → OMA.R_oeis_a242170_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 453
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a242170_R2_H1_R1_H2_R1_H1_R1
