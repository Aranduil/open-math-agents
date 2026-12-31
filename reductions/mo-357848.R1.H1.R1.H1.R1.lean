import OMAReductions.R_mo_357848_R1_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_mo_357848_R1_H1_R1_H1_R1

open OMA.S_mo_357848 (Rep)

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → 5 ≤ p → p % 3 = 2 → Rep 1 1 (6 * p) → Rep 1 6 p ∨ Rep 2 3 p

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → 5 ≤ p → p % 3 = 2 → Rep 1 1 (6 * p) → Rep 1 6 p ∨ Rep 2 3 p

theorem main : H1 → H2 → OMA.R_mo_357848_R1_H1_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_357848_R1_H1_R1_H1_R1
