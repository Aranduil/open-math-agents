import OMAReductions.R_Irrational_irrational_e_plus_pi_R1_H2_R1_H2_R1

/-!
Refine H2 at B = 600.
-/

namespace OMA.R_Irrational_irrational_e_plus_pi_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, 300 < B → B ≤ 600 → ∃ n : ℕ, B ≤ n ∧
    ⌊((n : ℝ) + 1) * Int.fract ((n.factorial : ℝ) * Real.pi)⌋ ≠ (n : ℤ) - 1

def H2 : Prop :=
  ∀ B : ℕ, 600 < B → ∃ n : ℕ, B ≤ n ∧
    ⌊((n : ℝ) + 1) * Int.fract ((n.factorial : ℝ) * Real.pi)⌋ ≠ (n : ℤ) - 1

theorem main : H1 → H2 → OMA.R_Irrational_irrational_e_plus_pi_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases h : B ≤ 600
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_Irrational_irrational_e_plus_pi_R1_H2_R1_H2_R1_H2_R1
