import OMAReductions.R_oeis_a092950_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 4198304.
-/

namespace OMA.R_oeis_a092950_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a092950

def H1 : Prop :=
  ∀ n : ℕ, 2099152 < n → n ≤ 4198304 → Odd n →
    ∃ j : ℕ, j ≤ 2*(n-1) ∧ Nat.Prime (seqVal n j)

def H2 : Prop :=
  ∀ n : ℕ, 4198304 < n → Odd n →
    ∃ j : ℕ, j ≤ 2*(n-1) ∧ Nat.Prime (seqVal n j)

theorem main : H1 → H2 → OMA.R_oeis_a092950_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4198304
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a092950_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
