import OMAReductions.R_oeis_a072868_R1_H1_R1_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_oeis_a072868_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ k s : ℕ, k ≤ 150 → 1 ≤ k → Odd k → Odd s → sigma 1 k - k = s ^ 2 → sigma 1 (s ^ 2) ≠ k

def H2 : Prop :=
  ∀ k s : ℕ, 150 < k → k ≤ 300 → 1 ≤ k → Odd k → Odd s → sigma 1 k - k = s ^ 2 → sigma 1 (s ^ 2) ≠ k

theorem main : H1 → H2 → OMA.R_oeis_a072868_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k s hhi
  by_cases h : k ≤ 150
  · exact h1 k s h
  · exact h2 k s (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a072868_R1_H1_R1_H1_R1_H1_R1
