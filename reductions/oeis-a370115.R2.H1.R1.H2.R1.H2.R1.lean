import OMAReductions.R_oeis_a370115_R2_H1_R1_H2_R1

/-!
Refine H2 at d = 1200.
-/

namespace OMA.R_oeis_a370115_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a370115
open Finset

def H1 : Prop :=
  ∀ d p : ℕ, 600 < d → d ≤ 1200 → 0 < d → p.Prime → p ∣ d →
    arithDeriv (Nat.lcm (p*p) (primExp d)) ≠ d

def H2 : Prop :=
  ∀ d p : ℕ, 1200 < d → 0 < d → p.Prime → p ∣ d →
    arithDeriv (Nat.lcm (p*p) (primExp d)) ≠ d

theorem main : H1 → H2 → OMA.R_oeis_a370115_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 d p hlo
  by_cases h : d ≤ 1200
  · exact h1 d p hlo h
  · exact h2 d p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a370115_R2_H1_R1_H2_R1_H2_R1
