import OMAReductions.R_oeis_a124247_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 2580.
-/

namespace OMA.R_oeis_a124247_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1290 < n → n ≤ 2580 → n % 4 = 1 → ¬ OMA.S_oeis_a124247.InSeq n

def H2 : Prop :=
  ∀ n : ℕ, 2580 < n → n % 4 = 1 → ¬ OMA.S_oeis_a124247.InSeq n

theorem main : H1 → H2 → OMA.R_oeis_a124247_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2580
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a124247_R1_H1_R1_H2_R1_H2_R1
