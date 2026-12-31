import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1_H3_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1220.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 610 < k → k ≤ 1220 → ∃ n : ℕ, k + 1 ≤ n ∧ (2 * (k + 1)).factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → 2 * (k + 1) < p → ∀ i ≤ k, ∀ a : ℕ,
      0 < a → a ≤ (n - i).factorization p → ∃ r : ℕ,
        p ≤ 2 * ((n / p ^ r) % p) ∧
        ∀ j, r < j → j < r + a → p ≤ 2 * ((n / p ^ j) % p) + 1

def H2 : Prop :=
  ∀ k : ℕ, 1220 < k → ∃ n : ℕ, k + 1 ≤ n ∧ (2 * (k + 1)).factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → 2 * (k + 1) < p → ∀ i ≤ k, ∀ a : ℕ,
      0 < a → a ≤ (n - i).factorization p → ∃ r : ℕ,
        p ≤ 2 * ((n / p ^ r) % p) ∧
        ∀ j, r < j → j < r + a → p ≤ 2 * ((n / p ^ j) % p) + 1

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1220
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
