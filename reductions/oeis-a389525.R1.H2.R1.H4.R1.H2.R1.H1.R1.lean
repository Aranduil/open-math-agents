import OMAReductions.R_oeis_a389525_R1_H2_R1_H4_R1_H2_R1

/-!
Bisect H1 band (7701000, 15402000] at n = 11551500.
-/

namespace OMA.R_oeis_a389525_R1_H2_R1_H4_R1_H2_R1_H1_R1

open OMA.S_oeis_a389525

def H1 : Prop :=
  ∀ n : ℕ, 7701000 < n → n ≤ 11551500 → n % 4 = 3 →
    ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 11551500 < n → n ≤ 15402000 → n % 4 = 3 →
    ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a389525_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 11551500
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a389525_R1_H2_R1_H4_R1_H2_R1_H1_R1
