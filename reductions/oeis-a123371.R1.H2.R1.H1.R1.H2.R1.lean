import OMAReductions.R_oeis_a123371_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 308.
-/

namespace OMA.R_oeis_a123371_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 154 < n → n ≤ 308 → n ≤ 304 → ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * n - 1)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 308 < n → n ≤ 304 → ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * n - 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a123371_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 308
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a123371_R1_H2_R1_H1_R1_H2_R1
