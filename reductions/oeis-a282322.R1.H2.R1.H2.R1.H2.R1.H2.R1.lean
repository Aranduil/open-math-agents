import OMAReductions.R_oeis_a282322_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a282322_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a282322
open OMA.S_oeis_a282322

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 7 < p → p % 3 = 1 → p % 5 = 3 →
    ¬ (p-2).Prime → 97 < (p-2).minFac →
    ¬ ((p-2)/(p-2).minFac).Prime → p ∈ Set.range a135508

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → 7 < p → p % 3 = 1 → p % 5 = 3 →
    ¬ (p-2).Prime → 97 < (p-2).minFac →
    ¬ ((p-2)/(p-2).minFac).Prime → p ∈ Set.range a135508

theorem main : H1 → H2 → OMA.R_oeis_a282322_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a282322_R1_H2_R1_H2_R1_H2_R1_H2_R1
