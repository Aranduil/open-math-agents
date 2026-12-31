import OMAReductions.R_oeis_a250209_R1_H2_R1_H1_R1

/-!
Bisect H1 at r = 75.
-/

namespace OMA.R_oeis_a250209_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ r u : ℕ, r ≤ 75 → 3 ≤ r → Odd u → 3 ≤ u → 25 ≤ 2 ^ r * u →
    ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * (2 ^ r * u))

def H2 : Prop :=
  ∀ r u : ℕ, 75 < r → r ≤ 150 → 3 ≤ r → Odd u → 3 ≤ u → 25 ≤ 2 ^ r * u →
    ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * (2 ^ r * u))

theorem main : H1 → H2 → OMA.R_oeis_a250209_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 r u hhi
  by_cases h : r ≤ 75
  · exact h1 r u h
  · exact h2 r u (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a250209_R1_H2_R1_H1_R1_H1_R1
