import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ, Erdos542.IsLcmFree n A →
    ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + 1 / ((k : ℝ) + 1)

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ, Erdos542.IsLcmFree n A →
    ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + 1 / ((k : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1_H1_R1_H1_R1
