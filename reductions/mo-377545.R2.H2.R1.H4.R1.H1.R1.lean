import OMAReductions.R_mo_377545_R2_H2_R1_H4_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_377545_R2_H2_R1_H4_R1_H1_R1

open OMA.S_mo_377545
open scoped unitInterval

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 150 → 2 ≤ n → n < m → 2*n - 1 ≤ m → ∃ x : Sphere n,
    ∀ p : ℕ, p.Prime → 3 < p → Nat.card (HomotopyGroup.Pi m (Sphere n) x) ≠ p

def H2 : Prop :=
  ∀ n m : ℕ, 150 < n → n ≤ 300 → 2 ≤ n → n < m → 2*n - 1 ≤ m → ∃ x : Sphere n,
    ∀ p : ℕ, p.Prime → 3 < p → Nat.card (HomotopyGroup.Pi m (Sphere n) x) ≠ p

theorem main : H1 → H2 → OMA.R_mo_377545_R2_H2_R1_H4_R1.H1 := by
  intro h1 h2 n m hhi
  by_cases h : n ≤ 150
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_377545_R2_H2_R1_H4_R1_H1_R1
