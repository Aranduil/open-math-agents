import OMAReductions.R_oeis_a258661_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 404000.
-/

namespace OMA.R_oeis_a258661_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a258661

def H1 : Prop :=
  ∀ n : ℕ, 202000 < n → n ≤ 404000 → n % 6 = 2 → Rep n

def H2 : Prop :=
  ∀ n : ℕ, 404000 < n → n % 6 = 2 → Rep n

theorem main : H1 → H2 → OMA.R_oeis_a258661_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 404000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a258661_R1_H2_R1_H2_R1_H2_R1_H2_R1
