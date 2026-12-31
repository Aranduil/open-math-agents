import OMAReductions.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at d = 456.
-/

namespace OMA.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1_H2_R1_H1_R1

open OpenQuantumProblem23
open scoped BigOperators

def H1 : Prop :=
  ∀ d : ℕ, 304 < d → d ≤ 456 → d ≠ 8 → HasSICPOVM d

def H2 : Prop :=
  ∀ d : ℕ, 456 < d → d ≤ 608 → d ≠ 8 → HasSICPOVM d

theorem main : H1 → H2 → OMA.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 456
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1_H2_R1_H1_R1
