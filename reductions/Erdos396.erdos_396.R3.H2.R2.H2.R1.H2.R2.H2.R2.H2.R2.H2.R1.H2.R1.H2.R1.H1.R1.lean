import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at R = 450.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ R : ℕ, 300 < R → R ≤ 450 → ∃ v : ℕ, ∀ j < R, v + j + 1 ∣ (v + j + 1).centralBinom

def H2 : Prop :=
  ∀ R : ℕ, 450 < R → R ≤ 600 → ∃ v : ℕ, ∀ j < R, v + j + 1 ∣ (v + j + 1).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 R hlo hhi
  by_cases h : R ≤ 450
  · exact h1 R hlo h
  · exact h2 R (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
