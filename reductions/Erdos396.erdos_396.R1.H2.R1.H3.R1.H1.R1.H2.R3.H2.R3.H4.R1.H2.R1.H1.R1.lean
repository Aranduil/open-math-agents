import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R3_H4_R1_H2_R1

/-!
Bisect H1 band (317, 634] at k = 475.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R3_H4_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 317 < k → k ≤ 475 → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ a : ℕ, (k + 2).factorial ^ 2 ∣ a + (k + 2) + 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ k + 2 → ∀ p : ℕ, p.Prime → k + 2 < p → p ∣ a + j →
        padicValNat p (a + j) ≤ ((Finset.Icc 1 (Nat.log p (2 * (a + j)))).filter fun r =>
          p ≤ 2 * (((a + j) / p ^ (r - 1)) % p)).card

def H2 : Prop :=
  ∀ k : ℕ, 475 < k → k ≤ 634 → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ a : ℕ, (k + 2).factorial ^ 2 ∣ a + (k + 2) + 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ k + 2 → ∀ p : ℕ, p.Prime → k + 2 < p → p ∣ a + j →
        padicValNat p (a + j) ≤ ((Finset.Icc 1 (Nat.log p (2 * (a + j)))).filter fun r =>
          p ≤ 2 * (((a + j) / p ^ (r - 1)) % p)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R3_H4_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 475
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R3_H4_R1_H2_R1_H1_R1
