import OMAReductions.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 417200.
-/

namespace OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 208600 < n → n ≤ 417200 → 2 <= n → Odd n →
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

def H2 : Prop :=
  ∀ n : ℕ, 417200 < n → 2 <= n → Odd n →
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

theorem main : H1 → H2 → OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 417200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
