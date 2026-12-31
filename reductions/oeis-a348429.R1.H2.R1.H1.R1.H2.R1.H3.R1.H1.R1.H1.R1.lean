import OMAReductions.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-!
Bisect H1 at m = 75.
-/

namespace OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a348429

def H1 : Prop :=
  ∀ m k : ℕ, m ≤ 75 → 60 < m → m ≤ 100 → 40 < k → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

def H2 : Prop :=
  ∀ m k : ℕ, 75 < m → m ≤ 150 → 60 < m → m ≤ 100 → 40 < k → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 m k hhi
  by_cases h : m ≤ 75
  · exact h1 m k h
  · exact h2 m k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
