import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1_H3_R1_H2_R1

/-!
Bisect H1 band (51000, 102000] at n = 76500.
-/

namespace OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 51000 < n → n ≤ 76500 → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

def H2 : Prop :=
  ∀ n : ℕ, 76500 < n → n ≤ 102000 → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 76500
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
