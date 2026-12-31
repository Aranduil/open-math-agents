import OMAReductions.R_oeis_a250209_R1_H1_R1_H2_R1

/-!
Refine H2 at r = 1224.
-/

namespace OMA.R_oeis_a250209_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 612 < r → r ≤ 1224 → ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * 2 ^ r)

def H2 : Prop :=
  ∀ r : ℕ, 1224 < r → ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * 2 ^ r)

theorem main : H1 → H2 → OMA.R_oeis_a250209_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 1224
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a250209_R1_H1_R1_H2_R1_H2_R1
