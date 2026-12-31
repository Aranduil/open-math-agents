import OMAReductions.R_mo_490214_R3_H3_R1_H1_R1

/-!
Refine H2 at m = 300.
-/

namespace OMA.R_mo_490214_R3_H3_R1_H1_R1_H2_R1

open Polynomial
open OMA.S_mo_490214 (faulhaber expectedGcd)

def H1 : Prop :=
  ∀ m n : ℕ, 150 < m → m ≤ 300 → m ≤ 300 → 1 < m → 1 < n → m ≠ n → m % 2 = 1 → n % 2 = 1 →
    Associated (gcd (faulhaber m) (faulhaber n)) (faulhaber 3)

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → m ≤ 300 → 1 < m → 1 < n → m ≠ n → m % 2 = 1 → n % 2 = 1 →
    Associated (gcd (faulhaber m) (faulhaber n)) (faulhaber 3)

theorem main : H1 → H2 → OMA.R_mo_490214_R3_H3_R1_H1_R1.H2 := by
  intro h1 h2 m n hlo
  by_cases h : m ≤ 300
  · exact h1 m n hlo h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_mo_490214_R3_H3_R1_H1_R1_H2_R1
