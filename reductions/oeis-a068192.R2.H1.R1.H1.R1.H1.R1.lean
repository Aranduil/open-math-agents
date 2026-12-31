import OMAReductions.R_oeis_a068192_R2_H1_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a068192_R2_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a068192

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → Even n → (aSeq n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → Even n → (aSeq n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a068192_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 75
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a068192_R2_H1_R1_H1_R1_H1_R1
