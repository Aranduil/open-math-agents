import OMAReductions.R_mo_377545_R2_H2_R1_H4_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_mo_377545_R2_H2_R1_H4_R1_H1_R1_H2_R1

open OMA.S_mo_377545
open scoped unitInterval

def H1 : Prop :=
  ∀ n m : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 2 ≤ n → n < m → 2*n - 1 ≤ m → ∃ x : Sphere n,
    ∀ p : ℕ, p.Prime → 3 < p → Nat.card (HomotopyGroup.Pi m (Sphere n) x) ≠ p

def H2 : Prop :=
  ∀ n m : ℕ, 300 < n → n ≤ 300 → 2 ≤ n → n < m → 2*n - 1 ≤ m → ∃ x : Sphere n,
    ∀ p : ℕ, p.Prime → 3 < p → Nat.card (HomotopyGroup.Pi m (Sphere n) x) ≠ p

theorem main : H1 → H2 → OMA.R_mo_377545_R2_H2_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 n m hlo
  by_cases h : n ≤ 300
  · exact h1 n m hlo h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_mo_377545_R2_H2_R1_H4_R1_H1_R1_H2_R1
