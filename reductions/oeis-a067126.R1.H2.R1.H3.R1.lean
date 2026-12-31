import OMAReductions.R_oeis_a067126_R1_H2_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a067126_R1_H2_R1_H3_R1

open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126 OMA.R_oeis_a067126_R1
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126 A067126Gap A067126Deficit

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → (p+2).Prime → 70500000000000^2 < p*(p+2) →
    ∃ r : ℕ, r.Prime ∧ p^2 < r ∧ r < (p+1)^2

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → (p+2).Prime → 70500000000000^2 < p*(p+2) →
    ∃ r : ℕ, r.Prime ∧ p^2 < r ∧ r < (p+1)^2

theorem main : H1 → H2 → OMA.R_oeis_a067126_R1_H2_R1.H3 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a067126_R1_H2_R1_H3_R1
