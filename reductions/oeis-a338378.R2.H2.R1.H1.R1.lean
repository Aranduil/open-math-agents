import OMAReductions.R_oeis_a338378_R2_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_oeis_a338378_R2_H2_R1_H1_R1

open OMA.S_oeis_a338378

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → IsSemiprime m → ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ IsBrilliant (a (k + 1) + m)

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → IsSemiprime m → ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ IsBrilliant (a (k + 1) + m)

theorem main : H1 → H2 → OMA.R_oeis_a338378_R2_H2_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 150
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a338378_R2_H2_R1_H1_R1
