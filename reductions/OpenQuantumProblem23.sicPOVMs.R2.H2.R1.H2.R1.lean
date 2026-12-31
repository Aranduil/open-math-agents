import OMAReductions.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1

/-!
Refine H2 at d = 608.
-/

namespace OMA.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1_H2_R1

open OpenQuantumProblem23
open scoped BigOperators

def H1 : Prop :=
  ∀ d : ℕ, 304 < d → d ≤ 608 → d ≠ 8 → HasSICPOVM d

def H2 : Prop :=
  ∀ d : ℕ, 608 < d → d ≠ 8 → HasSICPOVM d

theorem main : H1 → H2 → OMA.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 608
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1_H2_R1
