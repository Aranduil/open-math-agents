import OMAReductions.R_mo_377545_R2_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (302, 604] at n = 453.
-/

namespace OMA.R_mo_377545_R2_H2_R1_H1_R1_H2_R1_H1_R1

open OMA.S_mo_377545
open scoped unitInterval

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 453 → ∃ x : Sphere n, Infinite (HomotopyGroup.Pi n (Sphere n) x)

def H2 : Prop :=
  ∀ n : ℕ, 453 < n → n ≤ 604 → ∃ x : Sphere n, Infinite (HomotopyGroup.Pi n (Sphere n) x)

theorem main : H1 → H2 → OMA.R_mo_377545_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 453
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_377545_R2_H2_R1_H1_R1_H2_R1_H1_R1
