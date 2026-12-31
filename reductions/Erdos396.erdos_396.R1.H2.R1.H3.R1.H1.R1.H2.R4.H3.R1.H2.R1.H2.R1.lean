import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4_H3_R1_H2_R1

/-!
Refine H2 at k = 1268.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4_H3_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 634 < k → k ≤ 1268 → ∃ B : ℕ, k + 2 ≤ B ∧
    ∀ M : ℕ, k + 3 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T : ℕ, ∃ S : Finset ℕ, S ⊆ range T ∧
        (k + 2) * (T / B + Nat.sqrt (M * T) + 1) < S.card ∧
        ∀ t ∈ S, ∀ i : ℕ, i ≤ k + 1 → ∀ p : ℕ, p.Prime → B < p →
          p ∣ M * (t + 1) - 1 - i →
          ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p ^ r) % p)

def H2 : Prop :=
  ∀ k : ℕ, 1268 < k → ∃ B : ℕ, k + 2 ≤ B ∧
    ∀ M : ℕ, k + 3 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T : ℕ, ∃ S : Finset ℕ, S ⊆ range T ∧
        (k + 2) * (T / B + Nat.sqrt (M * T) + 1) < S.card ∧
        ∀ t ∈ S, ∀ i : ℕ, i ≤ k + 1 → ∀ p : ℕ, p.Prime → B < p →
          p ∣ M * (t + 1) - 1 - i →
          ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p ^ r) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1268
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4_H3_R1_H2_R1_H2_R1
