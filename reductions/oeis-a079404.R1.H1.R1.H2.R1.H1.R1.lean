import OMAReductions.R_oeis_a079404_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at B = 450.
-/

namespace OMA.R_oeis_a079404_R1_H1_R1_H2_R1_H1_R1

open Finset Filter OMA.S_oeis_a079404

def H1 : Prop :=
  ∀ B : ℕ, 300 < B → B ≤ 450 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ m ∈ Finset.Icc (3 * 2 ^ (n - 2)) (7 * 2 ^ (n - 3) - 1), Even m →
      padicValNat 2 ((2 : ℚ) ^ (2 * n - 1) * S m).num.natAbs + B ≤ 2 * n - 1

def H2 : Prop :=
  ∀ B : ℕ, 450 < B → B ≤ 600 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ m ∈ Finset.Icc (3 * 2 ^ (n - 2)) (7 * 2 ^ (n - 3) - 1), Even m →
      padicValNat 2 ((2 : ℚ) ^ (2 * n - 1) * S m).num.natAbs + B ≤ 2 * n - 1

theorem main : H1 → H2 → OMA.R_oeis_a079404_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 B hlo hhi
  by_cases h : B ≤ 450
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a079404_R1_H1_R1_H2_R1_H1_R1
