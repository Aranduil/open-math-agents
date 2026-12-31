import OMAReductions.R_mo_490214_R3_H3_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_mo_490214_R3_H3_R1_H1_R1

open Polynomial
open OMA.S_mo_490214 (faulhaber expectedGcd)

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 150 → 1 < m → 1 < n → m ≠ n → m % 2 = 1 → n % 2 = 1 →
    Associated (gcd (faulhaber m) (faulhaber n)) (faulhaber 3)

def H2 : Prop :=
  ∀ m n : ℕ, 150 < m → m ≤ 300 → 1 < m → 1 < n → m ≠ n → m % 2 = 1 → n % 2 = 1 →
    Associated (gcd (faulhaber m) (faulhaber n)) (faulhaber 3)

theorem main : H1 → H2 → OMA.R_mo_490214_R3_H3_R1.H1 := by
  intro h1 h2 m n hhi
  by_cases h : m ≤ 150
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_490214_R3_H3_R1_H1_R1
