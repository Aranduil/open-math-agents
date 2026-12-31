import OMAReductions.R_mo_377545_R2_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1208.
-/

namespace OMA.R_mo_377545_R2_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_mo_377545
open scoped unitInterval

def H1 : Prop :=
  ∀ n : ℕ, 604 < n → n ≤ 1208 → ∃ x : Sphere n, Infinite (HomotopyGroup.Pi n (Sphere n) x)

def H2 : Prop :=
  ∀ n : ℕ, 1208 < n → ∃ x : Sphere n, Infinite (HomotopyGroup.Pi n (Sphere n) x)

theorem main : H1 → H2 → OMA.R_mo_377545_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1208
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_377545_R2_H2_R1_H1_R1_H2_R1_H2_R1
