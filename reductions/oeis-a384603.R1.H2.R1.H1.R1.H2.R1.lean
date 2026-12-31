import OMAReductions.R_oeis_a384603_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_oeis_a384603_R1_H2_R1_H1_R1_H2_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |3 * (((n) : ℕ) : ℤ) - 1 * (((Nat.primeCounting (OMA.S_oeis_a384603.a n)) : ℕ) : ℤ)| < 3 * (((Nat.primeCounting (OMA.S_oeis_a384603.a n)) : ℕ) : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |3 * (((n) : ℕ) : ℤ) - 1 * (((Nat.primeCounting (OMA.S_oeis_a384603.a n)) : ℕ) : ℤ)| < 3 * (((Nat.primeCounting (OMA.S_oeis_a384603.a n)) : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a384603_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a384603_R1_H2_R1_H1_R1_H2_R1
