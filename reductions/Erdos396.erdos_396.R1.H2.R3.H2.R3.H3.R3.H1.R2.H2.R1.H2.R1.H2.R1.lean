import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2_H2_R1_H2_R1

/-!
Refine H2 at k = 1224.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 612 < k → k ≤ 1224 → Even k → ∃ n : ℕ, k < n ∧ (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        (2 * i) / p +
          ∑ j ∈ Icc (padicValNat p (n - i) + 1) (Nat.log p (2 * n)),
            ((2 * n) / p ^ j - 2 * (n / p ^ j))

def H2 : Prop :=
  ∀ k : ℕ, 1224 < k → Even k → ∃ n : ℕ, k < n ∧ (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        (2 * i) / p +
          ∑ j ∈ Icc (padicValNat p (n - i) + 1) (Nat.log p (2 * n)),
            ((2 * n) / p ^ j - 2 * (n / p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1224
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2_H2_R1_H2_R1_H2_R1
