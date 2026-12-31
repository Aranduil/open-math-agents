import OMAReductions.R_oeis_a069482_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 180.
-/

namespace OMA.R_oeis_a069482_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a069482

def H1 : Prop :=
  ∀ m : ℕ, 90 < m → m ≤ 180 → ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = m

def H2 : Prop :=
  ∀ m : ℕ, 180 < m → ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = m

theorem main : H1 → H2 → OMA.R_oeis_a069482_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 180
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a069482_R1_H2_R1_H2_R1_H2_R1
