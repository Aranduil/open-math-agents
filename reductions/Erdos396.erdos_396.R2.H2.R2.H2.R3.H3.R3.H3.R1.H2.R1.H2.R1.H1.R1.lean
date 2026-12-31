import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R3_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 → ∃ B D : ℕ, 2 * k + 2 ≤ B ∧ 0 < D ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ Q : ℕ, B ≤ Q ∧ ∀ T₀ : ℕ,
    ∃ T : ℕ, T₀ ≤ T ∧ ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      D * (E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) + T < D * T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → Q < p → p ≤ M * (t + 1) - 1 → ∀ i : ℕ, i ≤ k →
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p)

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 600 → ∃ B D : ℕ, 2 * k + 2 ≤ B ∧ 0 < D ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ Q : ℕ, B ≤ Q ∧ ∀ T₀ : ℕ,
    ∃ T : ℕ, T₀ ≤ T ∧ ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      D * (E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) + T < D * T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → Q < p → p ≤ M * (t + 1) - 1 → ∀ i : ℕ, i ≤ k →
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1
