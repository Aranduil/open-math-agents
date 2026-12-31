import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∃ n : ℕ, k < n ∧ (2 * (k + 1)).factorial ^ (k + 1) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → 2 * (k + 1) < p → p ≤ n → ∀ i ≤ k,
      (n - i).factorization p ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → ∃ n : ℕ, k < n ∧ (2 * (k + 1)).factorial ^ (k + 1) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → 2 * (k + 1) < p → p ≤ n → ∀ i ≤ k,
      (n - i).factorization p ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
