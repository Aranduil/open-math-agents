import OMAReductions.R_mo_490214_R2_H3_R1_H1_R1

/-!
Bisect H1 at m = 75.
-/

namespace OMA.R_mo_490214_R2_H3_R1_H1_R1_H1_R1

open Polynomial OMA.S_mo_490214

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 75 → 3 < m → 2 < n → m % 2 = 1 → n % 2 = 0 → (m,n) ≠ (9,10) → ¬ (n = 4 ∧ m % 4 = 3) → ∀ p q : ℚ[X],
    faulhaber m = (X*(X+1))^2*p.comp ((X+C (1/2))^2) →
    faulhaber n = X*(X+1)*(X+C (1/2))*q.comp ((X+C (1/2))^2) →
    ∀ z : ℂ, aeval z p ≠ 0 ∨ aeval z q ≠ 0

def H2 : Prop :=
  ∀ m n : ℕ, 75 < m → m ≤ 150 → 3 < m → 2 < n → m % 2 = 1 → n % 2 = 0 → (m,n) ≠ (9,10) → ¬ (n = 4 ∧ m % 4 = 3) → ∀ p q : ℚ[X],
    faulhaber m = (X*(X+1))^2*p.comp ((X+C (1/2))^2) →
    faulhaber n = X*(X+1)*(X+C (1/2))*q.comp ((X+C (1/2))^2) →
    ∀ z : ℂ, aeval z p ≠ 0 ∨ aeval z q ≠ 0

theorem main : H1 → H2 → OMA.R_mo_490214_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 m n hhi
  by_cases h : m ≤ 75
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_490214_R2_H3_R1_H1_R1_H1_R1
