import OMAReductions.R_oeis_a233341_R1_H2_R1_H2_R1

/-!
Bisect H1 band (301, 602] at d = 451.
-/

namespace OMA.R_oeis_a233341_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a233341

def H1 : Prop :=
  ∀ d : ℕ, 301 < d → d ≤ 451 → Even d → d ≠ 2 →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d ∣ m}.Infinite

def H2 : Prop :=
  ∀ d : ℕ, 451 < d → d ≤ 602 → Even d → d ≠ 2 →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d ∣ m}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a233341_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 451
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a233341_R1_H2_R1_H2_R1_H1_R1
