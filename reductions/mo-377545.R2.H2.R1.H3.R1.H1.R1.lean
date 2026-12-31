import OMAReductions.R_mo_377545_R2_H2_R1_H3_R1

/-!
Bisect H1 band (0, 300] at s = 150.
-/

namespace OMA.R_mo_377545_R2_H2_R1_H3_R1_H1_R1

open OMA.S_mo_377545
open scoped unitInterval

def H1 : Prop :=
  ∀ s : ℕ, 0 < s → s ≤ 150 → ∃ x : Sphere (s + 2), ∀ p : ℕ, p.Prime → 3 < p →
    Nat.card (HomotopyGroup.Pi (2*s + 2) (Sphere (s + 2)) x) ≠ p

def H2 : Prop :=
  ∀ s : ℕ, 150 < s → s ≤ 300 → ∃ x : Sphere (s + 2), ∀ p : ℕ, p.Prime → 3 < p →
    Nat.card (HomotopyGroup.Pi (2*s + 2) (Sphere (s + 2)) x) ≠ p

theorem main : H1 → H2 → OMA.R_mo_377545_R2_H2_R1_H3_R1.H1 := by
  intro h1 h2 s hlo hhi
  by_cases h : s ≤ 150
  · exact h1 s hlo h
  · exact h2 s (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_377545_R2_H2_R1_H3_R1_H1_R1
