import OMAReductions.R_oeis_a000959_R1_H2_R1_H3_R1_H1_R1

/-!
Bisect H1 at m = 75.
-/

namespace OMA.R_oeis_a000959_R1_H2_R1_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a000959

def H1 : Prop :=
  ∀ m i : ℕ, m ≤ 75 → 9 ≤ m → 3 ≤ i → i ≤ 2 ^ (m + 1) →
    ∃ j ≤ 2 ^ (m + 1), lucky (i + j + 2 ^ (m + 1)) % 4 ≠ lucky (i + j) % 4

def H2 : Prop :=
  ∀ m i : ℕ, 75 < m → m ≤ 150 → 9 ≤ m → 3 ≤ i → i ≤ 2 ^ (m + 1) →
    ∃ j ≤ 2 ^ (m + 1), lucky (i + j + 2 ^ (m + 1)) % 4 ≠ lucky (i + j) % 4

theorem main : H1 → H2 → OMA.R_oeis_a000959_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 m i hhi
  by_cases h : m ≤ 75
  · exact h1 m i h
  · exact h2 m i (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a000959_R1_H2_R1_H3_R1_H1_R1_H1_R1
