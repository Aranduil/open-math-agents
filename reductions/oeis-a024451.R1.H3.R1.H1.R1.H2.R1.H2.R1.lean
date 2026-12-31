import OMAReductions.R_oeis_a024451_R1_H3_R1_H1_R1_H2_R1

/-!
Refine H2 at r = 1200.
-/

namespace OMA.R_oeis_a024451_R1_H3_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a024451 (a)

def H1 : Prop :=
  ∀ r n : ℕ, 600 < r → r ≤ 1200 → r.Prime → 1200 < r → r ≤ 1000000 → 1 ≤ n →
    n < Nat.count Nat.Prime r → ¬ r*r ∣ a n

def H2 : Prop :=
  ∀ r n : ℕ, 1200 < r → r.Prime → 1200 < r → r ≤ 1000000 → 1 ≤ n →
    n < Nat.count Nat.Prime r → ¬ r*r ∣ a n

theorem main : H1 → H2 → OMA.R_oeis_a024451_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 r n hlo
  by_cases h : r ≤ 1200
  · exact h1 r n hlo h
  · exact h2 r n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a024451_R1_H3_R1_H1_R1_H2_R1_H2_R1
