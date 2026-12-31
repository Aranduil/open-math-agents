import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at r = 75.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 75 → ∃ a d : ℕ, 0 < d ∧ ∀ j < r ^ (d.primeFactors.card + 1),
    a+j+1 ∣ d * (a+j+1).centralBinom

def H2 : Prop :=
  ∀ r : ℕ, 75 < r → r ≤ 150 → ∃ a d : ℕ, 0 < d ∧ ∀ j < r ^ (d.primeFactors.card + 1),
    a+j+1 ∣ d * (a+j+1).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 r hhi
  by_cases h : r ≤ 75
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1
