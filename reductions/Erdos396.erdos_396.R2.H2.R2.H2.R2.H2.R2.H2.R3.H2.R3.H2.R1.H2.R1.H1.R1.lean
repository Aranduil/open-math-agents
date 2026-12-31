import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 → ∃ B : ℕ, 2 ≤ B ∧ 2 * k ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ a D : ℕ, 1 ≤ a ∧ 0 < D ∧ ∀ L : ℕ, ∃ T ≥ L, ∃ G : Finset ℕ, G ⊆ range T ∧
      T / D + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → (Nat.log 2 (T + 2)) ^ a ≤ p →
        ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 600 → ∃ B : ℕ, 2 ≤ B ∧ 2 * k ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ a D : ℕ, 1 ≤ a ∧ 0 < D ∧ ∀ L : ℕ, ∃ T ≥ L, ∃ G : Finset ℕ, G ⊆ range T ∧
      T / D + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → (Nat.log 2 (T + 2)) ^ a ≤ p →
        ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1
