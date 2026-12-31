import OMAReductions.R_oeis_a000959_R5_H1_R1_H2_R1

/-!
Bisect H1 band [199, 499] at i = 349.
-/

namespace OMA.R_oeis_a000959_R5_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a000959

def H1 : Prop :=
  ∀ i : ℕ, 199 ≤ i → i ≤ 349 → gilbreath (b 2) 1 (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (1 + j) (i - j)

def H2 : Prop :=
  ∀ i : ℕ, 349 < i → i ≤ 499 → gilbreath (b 2) 1 (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (1 + j) (i - j)

theorem main : H1 → H2 → OMA.R_oeis_a000959_R5_H1_R1_H2_R1.H1 := by
  intro h1 h2 i hlo hhi
  by_cases h : i ≤ 349
  · exact h1 i hlo h
  · exact h2 i (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a000959_R5_H1_R1_H2_R1_H1_R1
