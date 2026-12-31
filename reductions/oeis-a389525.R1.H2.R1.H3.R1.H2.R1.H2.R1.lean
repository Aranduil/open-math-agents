import OMAReductions.R_oeis_a389525_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 30804000.
-/

namespace OMA.R_oeis_a389525_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a389525

def H1 : Prop :=
  ∀ n : ℕ, 15402000 < n → n ≤ 30804000 → n % 4 = 2 →
    ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 30804000 < n → n % 4 = 2 →
    ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a389525_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 30804000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a389525_R1_H2_R1_H3_R1_H2_R1_H2_R1
