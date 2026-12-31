import OMAReductions.R_oeis_a250209_R1_H1_R1

/-!
Bisect H1 band [6, 306] at r = 156.
-/

namespace OMA.R_oeis_a250209_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ r : ℕ, 6 ≤ r → r ≤ 156 → ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * 2 ^ r)

def H2 : Prop :=
  ∀ r : ℕ, 156 < r → r ≤ 306 → ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * 2 ^ r)

theorem main : H1 → H2 → OMA.R_oeis_a250209_R1_H1_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 156
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a250209_R1_H1_R1_H1_R1
