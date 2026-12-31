import OMAReductions.R_oeis_a263267_R1_H2_R1_H4_R1_H2_R1

/-!
Refine H2 at z = 1200.
-/

namespace OMA.R_oeis_a263267_R1_H2_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a263267

def H1 : Prop :=
  ∀ z B : ℕ, 600 < z → z ≤ 1200 → (∀ m : ℕ, B < m → ∃ j ≤ m, A049820^[j] m = z) →
    ∃ z' B' : ℕ, z < z' ∧ ∀ m : ℕ, B' < m → ∃ j ≤ m, A049820^[j] m = z'

def H2 : Prop :=
  ∀ z B : ℕ, 1200 < z → (∀ m : ℕ, B < m → ∃ j ≤ m, A049820^[j] m = z) →
    ∃ z' B' : ℕ, z < z' ∧ ∀ m : ℕ, B' < m → ∃ j ≤ m, A049820^[j] m = z'

theorem main : H1 → H2 → OMA.R_oeis_a263267_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 z B hlo
  by_cases h : z ≤ 1200
  · exact h1 z B hlo h
  · exact h2 z B (Nat.lt_of_not_ge h)

end OMA.R_oeis_a263267_R1_H2_R1_H4_R1_H2_R1_H2_R1
