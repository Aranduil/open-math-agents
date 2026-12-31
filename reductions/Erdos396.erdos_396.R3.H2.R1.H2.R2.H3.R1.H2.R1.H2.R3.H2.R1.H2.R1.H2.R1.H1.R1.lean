import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at r = 450.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ r : ℕ, 300 < r → r ≤ 450 → ∃ a d : ℕ, 0 < d ∧ ∀ j < r ^ (d.primeFactors.card + 1),
    a+j+1 ∣ d * (a+j+1).centralBinom

def H2 : Prop :=
  ∀ r : ℕ, 450 < r → r ≤ 600 → ∃ a d : ℕ, 0 < d ∧ ∀ j < r ^ (d.primeFactors.card + 1),
    a+j+1 ∣ d * (a+j+1).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 450
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1
