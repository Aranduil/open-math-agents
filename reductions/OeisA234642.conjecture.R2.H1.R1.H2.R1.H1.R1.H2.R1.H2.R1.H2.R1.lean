import OMAReductions.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at x = 1200.
-/

namespace OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ x r : ℕ, 600 < x → x ≤ 1200 → 4000 ≤ x → (r = 1 ∨ r = 5) →
    (((range (x+1)).filter (fun n => n%6 = r ∧ n.Prime)).card : ℝ) <
      (x : ℝ) / (2 * Real.log x) * (1 + 5 / (2 * Real.log x))

def H2 : Prop :=
  ∀ x r : ℕ, 1200 < x → 4000 ≤ x → (r = 1 ∨ r = 5) →
    (((range (x+1)).filter (fun n => n%6 = r ∧ n.Prime)).card : ℝ) <
      (x : ℝ) / (2 * Real.log x) * (1 + 5 / (2 * Real.log x))

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x r hlo
  by_cases h : x ≤ 1200
  · exact h1 x r hlo h
  · exact h2 x r (Nat.lt_of_not_ge h)

end OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
