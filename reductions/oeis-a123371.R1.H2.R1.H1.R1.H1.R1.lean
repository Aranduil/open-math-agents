import OMAReductions.R_oeis_a123371_R1_H2_R1_H1_R1

/-!
Bisect H1 band (4, 154] at n = 79.
-/

namespace OMA.R_oeis_a123371_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 79 → ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * n - 1)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 79 < n → n ≤ 154 → ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * n - 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a123371_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 79
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a123371_R1_H2_R1_H1_R1_H1_R1
