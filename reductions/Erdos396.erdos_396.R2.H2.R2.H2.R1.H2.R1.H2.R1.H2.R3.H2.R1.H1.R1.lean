import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B₁ : ℕ, ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
      ∃ E₁ : Finset ℕ, E₁ ⊆ range T ∧ 4 * E₁.card ≤ T ∧
        ∀ t < T, t ∉ E₁ → ∀ p : ℕ, p.Prime → B < p → p ≤ Nat.sqrt (M * T) →
          ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
            ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1 - i) / p % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B₁ : ℕ, ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
      ∃ E₁ : Finset ℕ, E₁ ⊆ range T ∧ 4 * E₁.card ≤ T ∧
        ∀ t < T, t ∉ E₁ → ∀ p : ℕ, p.Prime → B < p → p ≤ Nat.sqrt (M * T) →
          ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
            ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1 - i) / p % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1
