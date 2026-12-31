import OMAReductions.R_mo_401719_R2_H2_R1_H1_R1

/-!
Refine H2 at m = 300.
-/

namespace OMA.R_mo_401719_R2_H2_R1_H1_R1_H2_R1

open OMA.S_mo_401719 (L)

def H1 : Prop :=
  ∀ m n : ℕ, 150 < m → m ≤ 300 → m ≤ 300 → 2 ≤ m → m < n →
    ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 n → L m ≠ L n

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → m ≤ 300 → 2 ≤ m → m < n →
    ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 n → L m ≠ L n

theorem main : H1 → H2 → OMA.R_mo_401719_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 m n hlo
  by_cases h : m ≤ 300
  · exact h1 m n hlo h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_mo_401719_R2_H2_R1_H1_R1_H2_R1
