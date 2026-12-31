import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at x = 1060.
-/

namespace OMA.R_Brocard_brocard_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ x : ℕ, 530 < x → x ≤ 1060 → ((2 * Nat.log 2 (x + 1) : ℕ) : ℝ) * Real.log (x + 1) <
      ∑ m ∈ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2), Λ m

def H2 : Prop :=
  ∀ x : ℕ, 1060 < x → ((2 * Nat.log 2 (x + 1) : ℕ) : ℝ) * Real.log (x + 1) <
      ∑ m ∈ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2), Λ m

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 1060
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_Brocard_brocard_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
