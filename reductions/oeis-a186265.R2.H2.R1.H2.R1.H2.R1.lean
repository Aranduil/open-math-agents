import OMAReductions.R_oeis_a186265_R2_H2_R1_H2_R1

/-!
Refine H2 at x = 1200.
-/

namespace OMA.R_oeis_a186265_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a186265
open OMA.S_oeis_a186265 Cloitre

def H1 : Prop :=
  ∀ x y : ℕ, 600 < x → x ≤ 1200 → 3 ≤ x → 107 ≤ y → x < y → u x = 0 → u y = 0 →
    (∀ j, x < j → j < y → u j ≠ 0) →
    y-(x+1) < ((2*x+3-y)/2+1)*(2*(2*x+5).sqrt+1) →
    (∃ j, j < y ∧ y ≤ j + 2*(y+2).sqrt ∧ (u j).natAbs ≠ (u (j+1)).natAbs + 1) →
    (y+2).Prime

def H2 : Prop :=
  ∀ x y : ℕ, 1200 < x → 3 ≤ x → 107 ≤ y → x < y → u x = 0 → u y = 0 →
    (∀ j, x < j → j < y → u j ≠ 0) →
    y-(x+1) < ((2*x+3-y)/2+1)*(2*(2*x+5).sqrt+1) →
    (∃ j, j < y ∧ y ≤ j + 2*(y+2).sqrt ∧ (u j).natAbs ≠ (u (j+1)).natAbs + 1) →
    (y+2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a186265_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 x y hlo
  by_cases h : x ≤ 1200
  · exact h1 x y hlo h
  · exact h2 x y (Nat.lt_of_not_ge h)

end OMA.R_oeis_a186265_R2_H2_R1_H2_R1_H2_R1
