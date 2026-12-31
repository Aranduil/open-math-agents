import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 204000.
-/

namespace OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 102000 < n → n ≤ 204000 → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

def H2 : Prop :=
  ∀ n : ℕ, 204000 < n → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 204000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
