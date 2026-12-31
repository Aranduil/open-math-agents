import OMAReductions.R_mo_357848_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_mo_357848_R1_H1_R1_H2_R1_H1_R1

open OMA.S_mo_357848 (Rep)

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 450 → p.Prime → 5 ≤ p → p % 3 = 2 → Rep 1 1 (6 * p) → Rep 1 6 p ∨ Rep 2 3 p

def H2 : Prop :=
  ∀ p : ℕ, 450 < p → p ≤ 600 → p.Prime → 5 ≤ p → p % 3 = 2 → Rep 1 1 (6 * p) → Rep 1 6 p ∨ Rep 2 3 p

theorem main : H1 → H2 → OMA.R_mo_357848_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_357848_R1_H1_R1_H2_R1_H1_R1
