import OMAReductions.R_mo_377545_R2_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_mo_377545_R2_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_377545
open scoped unitInterval

def H1 : Prop :=
  ∀ n s : ℕ, n ≤ 75 → 0 < s → s + 2 ≤ n →
    ∃ (x : Sphere n) (y : Sphere (n + 1)),
      Nat.card (HomotopyGroup.Pi (n + s) (Sphere n) x) =
        Nat.card (HomotopyGroup.Pi ((n + 1) + s) (Sphere (n + 1)) y)

def H2 : Prop :=
  ∀ n s : ℕ, 75 < n → n ≤ 150 → 0 < s → s + 2 ≤ n →
    ∃ (x : Sphere n) (y : Sphere (n + 1)),
      Nat.card (HomotopyGroup.Pi (n + s) (Sphere n) x) =
        Nat.card (HomotopyGroup.Pi ((n + 1) + s) (Sphere (n + 1)) y)

theorem main : H1 → H2 → OMA.R_mo_377545_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n s hhi
  by_cases h : n ≤ 75
  · exact h1 n s h
  · exact h2 n s (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_377545_R2_H2_R1_H2_R1_H1_R1_H1_R1
