import OMAReductions.R_oeis_a392548_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a392548_R1_H2_R1_H1_R1

open OMA.S_oeis_a392548

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 1 < n → ∀ (k : ℕ), 1000 < k →
    IsLeast {m : ℕ | 0 < m ∧ (solutions m).ncard = n} k → Even k

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 1 < n → ∀ (k : ℕ), 1000 < k →
    IsLeast {m : ℕ | 0 < m ∧ (solutions m).ncard = n} k → Even k

theorem main : H1 → H2 → OMA.R_oeis_a392548_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a392548_R1_H2_R1_H1_R1
