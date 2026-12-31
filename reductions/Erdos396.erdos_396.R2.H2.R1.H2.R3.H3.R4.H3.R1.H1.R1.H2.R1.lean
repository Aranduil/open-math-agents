import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R4_H3_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R4_H3_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (p ^ 2 ≤ M * (t + 1) - 1 →
          (Nat.digits p (2 * (M * (t + 1) - 1))).sum < 2 * (Nat.digits p (M * (t + 1) - 1)).sum) ∧
        (M * (t + 1) - 1 < p ^ 2 →
          ∃ j : ℕ, 1 ≤ j ∧ 2 * ((M * (t + 1) - 1) / p ^ j) < (2 * (M * (t + 1) - 1)) / p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (p ^ 2 ≤ M * (t + 1) - 1 →
          (Nat.digits p (2 * (M * (t + 1) - 1))).sum < 2 * (Nat.digits p (M * (t + 1) - 1)).sum) ∧
        (M * (t + 1) - 1 < p ^ 2 →
          ∃ j : ℕ, 1 ≤ j ∧ 2 * ((M * (t + 1) - 1) / p ^ j) < (2 * (M * (t + 1) - 1)) / p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R4_H3_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R4_H3_R1_H1_R1_H2_R1
