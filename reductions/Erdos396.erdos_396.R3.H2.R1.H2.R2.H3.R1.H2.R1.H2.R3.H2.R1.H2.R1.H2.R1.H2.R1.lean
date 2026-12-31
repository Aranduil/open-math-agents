import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at r = 1200.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ r : ℕ, 600 < r → r ≤ 1200 → ∃ a d : ℕ, 0 < d ∧ ∀ j < r ^ (d.primeFactors.card + 1),
    a+j+1 ∣ d * (a+j+1).centralBinom

def H2 : Prop :=
  ∀ r : ℕ, 1200 < r → ∃ a d : ℕ, 0 < d ∧ ∀ j < r ^ (d.primeFactors.card + 1),
    a+j+1 ∣ d * (a+j+1).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 1200
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
