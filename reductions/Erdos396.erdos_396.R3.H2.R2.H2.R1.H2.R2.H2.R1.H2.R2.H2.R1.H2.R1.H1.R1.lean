import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1

/-!
Bisect H1 at R = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ R : ℕ, R ≤ 150 → ∃ v : ℕ, ∀ j < R, v + j + 1 ∣ (v + j + 1).centralBinom

def H2 : Prop :=
  ∀ R : ℕ, 150 < R → R ≤ 300 → ∃ v : ℕ, ∀ j < R, v + j + 1 ∣ (v + j + 1).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 R hhi
  by_cases h : R ≤ 150
  · exact h1 R h
  · exact h2 R (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
