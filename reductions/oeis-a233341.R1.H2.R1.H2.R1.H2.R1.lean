import OMAReductions.R_oeis_a233341_R1_H2_R1_H2_R1

/-!
Refine H2 at d = 1204.
-/

namespace OMA.R_oeis_a233341_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a233341

def H1 : Prop :=
  ∀ d : ℕ, 602 < d → d ≤ 1204 → Even d → d ≠ 2 →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d ∣ m}.Infinite

def H2 : Prop :=
  ∀ d : ℕ, 1204 < d → Even d → d ≠ 2 →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d ∣ m}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a233341_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 1204
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a233341_R1_H2_R1_H2_R1_H2_R1
