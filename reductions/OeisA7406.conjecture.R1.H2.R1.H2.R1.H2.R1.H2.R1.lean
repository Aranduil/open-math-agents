import OMAReductions.R_OeisA7406_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_OeisA7406_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open Finset
open scoped Fin.CommRing

def H1 : Prop :=
  ∀ p q : ℕ, 600 < p → p ≤ 1200 → p.Prime → 31 < p → 0 < q → q < p → ¬ p^3 ∣ OeisA7406.a q

def H2 : Prop :=
  ∀ p q : ℕ, 1200 < p → p.Prime → 31 < p → 0 < q → q < p → ¬ p^3 ∣ OeisA7406.a q

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p q hlo
  by_cases h : p ≤ 1200
  · exact h1 p q hlo h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_OeisA7406_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
