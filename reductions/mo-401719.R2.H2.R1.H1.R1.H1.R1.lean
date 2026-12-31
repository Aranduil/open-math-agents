import OMAReductions.R_mo_401719_R2_H2_R1_H1_R1

/-!
Bisect H1 at m = 75.
-/

namespace OMA.R_mo_401719_R2_H2_R1_H1_R1_H1_R1

open OMA.S_mo_401719 (L)

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 75 → 2 ≤ m → m < n →
    ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 n → L m ≠ L n

def H2 : Prop :=
  ∀ m n : ℕ, 75 < m → m ≤ 150 → 2 ≤ m → m < n →
    ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 n → L m ≠ L n

theorem main : H1 → H2 → OMA.R_mo_401719_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 m n hhi
  by_cases h : m ≤ 75
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_401719_R2_H2_R1_H1_R1_H1_R1
