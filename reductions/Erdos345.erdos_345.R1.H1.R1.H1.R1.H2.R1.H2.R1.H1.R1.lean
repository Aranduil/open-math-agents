import OMAReductions.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at B = 450.
-/

namespace OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset Filter
open scoped Topology

def H1 : Prop :=
  ∀ B : ℕ, 300 < B → B ≤ 450 → ∃ k ≥ B,
    Real.exp ((23 / 50 : ℝ) * Real.log k / Real.log (Real.log k)) <
      (((Nat.primesLE (k + 1)).filter (fun p => p - 1 ∣ k)).card : ℝ)

set_option maxHeartbeats 1600000 in

def H2 : Prop :=
  ∀ B : ℕ, 450 < B → B ≤ 600 → ∃ k ≥ B,
    Real.exp ((23 / 50 : ℝ) * Real.log k / Real.log (Real.log k)) <
      (((Nat.primesLE (k + 1)).filter (fun p => p - 1 ∣ k)).card : ℝ)

set_option maxHeartbeats 1600000 in

theorem main : H1 → H2 → OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 B hlo hhi
  by_cases h : B ≤ 450
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
