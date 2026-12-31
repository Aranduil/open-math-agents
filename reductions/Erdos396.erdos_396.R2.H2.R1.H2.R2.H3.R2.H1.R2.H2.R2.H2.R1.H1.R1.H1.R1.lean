import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → ∃ K : ℕ, 0 < K ∧
    ∀ M H : ℕ, k + 1 < M →
      ∃ m ≥ H, ∃ A : Finset ℕ,
        A ⊆ range (4 ^ m) ∧
        4 ^ m ≤ K * A.card ∧
        ∀ t ∈ A, ∀ i ≤ k, ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → 2 * K * p ^ 2 ≤ M * 4 ^ m

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → ∃ K : ℕ, 0 < K ∧
    ∀ M H : ℕ, k + 1 < M →
      ∃ m ≥ H, ∃ A : Finset ℕ,
        A ⊆ range (4 ^ m) ∧
        4 ^ m ≤ K * A.card ∧
        ∀ t ∈ A, ∀ i ≤ k, ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → 2 * K * p ^ 2 ≤ M * 4 ^ m

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2_H2_R1_H1_R1_H1_R1
