import OMAReductions.R_oeis_a250209_R1_H1_R1_H2_R1

/-!
Bisect H1 band (306, 612] at r = 459.
-/

namespace OMA.R_oeis_a250209_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ r : ℕ, 306 < r → r ≤ 459 → ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * 2 ^ r)

def H2 : Prop :=
  ∀ r : ℕ, 459 < r → r ≤ 612 → ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * 2 ^ r)

theorem main : H1 → H2 → OMA.R_oeis_a250209_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 459
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a250209_R1_H1_R1_H2_R1_H1_R1
