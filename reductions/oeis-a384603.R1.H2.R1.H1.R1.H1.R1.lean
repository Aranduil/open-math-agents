import OMAReductions.R_oeis_a384603_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_oeis_a384603_R1_H2_R1_H1_R1_H1_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |3 * (((n) : ℕ) : ℤ) - 1 * (((Nat.primeCounting (OMA.S_oeis_a384603.a n)) : ℕ) : ℤ)| < 3 * (((Nat.primeCounting (OMA.S_oeis_a384603.a n)) : ℕ) : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |3 * (((n) : ℕ) : ℤ) - 1 * (((Nat.primeCounting (OMA.S_oeis_a384603.a n)) : ℕ) : ℤ)| < 3 * (((Nat.primeCounting (OMA.S_oeis_a384603.a n)) : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a384603_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a384603_R1_H2_R1_H1_R1_H1_R1
