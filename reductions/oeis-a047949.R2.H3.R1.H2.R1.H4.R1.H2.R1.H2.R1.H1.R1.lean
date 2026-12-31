import OMAReductions.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
Bisect H1 band (104300, 208600] at n = 156450.
-/

namespace OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 104300 < n → n ≤ 156450 → 2 <= n → Odd n →
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

def H2 : Prop :=
  ∀ n : ℕ, 156450 < n → n ≤ 208600 → 2 <= n → Odd n →
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

theorem main : H1 → H2 → OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 156450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
