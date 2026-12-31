import OMAReductions.R_oeis_a265733_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 4080.
-/

namespace OMA.R_oeis_a265733_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open OMA.S_oeis_a265733 (a)
open private rep raw rep_formula rep_add ofDigits_almost_ones from OMAReductions.R_oeis_a265733_R1
open private period bound surviving covered from OMAReductions.R_oeis_a265733_R1

def H1 : Prop :=
  ∀ n : ℕ, 2040 < n → n ≤ 4080 → 6 ∣ n → 4 * n < bound n → a n ≤ 4 * n

def H2 : Prop :=
  ∀ n : ℕ, 4080 < n → 6 ∣ n → 4 * n < bound n → a n ≤ 4 * n

theorem main : H1 → H2 → OMA.R_oeis_a265733_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4080
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a265733_R1_H2_R1_H2_R1_H2_R1_H2_R1
