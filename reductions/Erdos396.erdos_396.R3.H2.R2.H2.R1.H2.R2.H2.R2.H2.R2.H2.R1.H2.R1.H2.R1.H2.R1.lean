import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at R = 1200.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ R : ℕ, 600 < R → R ≤ 1200 → ∃ v : ℕ, ∀ j < R, v + j + 1 ∣ (v + j + 1).centralBinom

def H2 : Prop :=
  ∀ R : ℕ, 1200 < R → ∃ v : ℕ, ∀ j < R, v + j + 1 ∣ (v + j + 1).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 R hlo
  by_cases h : R ≤ 1200
  · exact h1 R hlo h
  · exact h2 R (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
