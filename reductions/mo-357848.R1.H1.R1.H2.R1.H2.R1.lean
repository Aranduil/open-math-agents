import OMAReductions.R_mo_357848_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_mo_357848_R1_H1_R1_H2_R1_H2_R1

open OMA.S_mo_357848 (Rep)

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 5 ≤ p → p % 3 = 2 → Rep 1 1 (6 * p) → Rep 1 6 p ∨ Rep 2 3 p

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → 5 ≤ p → p % 3 = 2 → Rep 1 1 (6 * p) → Rep 1 6 p ∨ Rep 2 3 p

theorem main : H1 → H2 → OMA.R_mo_357848_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mo_357848_R1_H1_R1_H2_R1_H2_R1
