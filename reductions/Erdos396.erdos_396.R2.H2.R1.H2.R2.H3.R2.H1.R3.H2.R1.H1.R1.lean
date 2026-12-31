import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∃ K : ℕ, 0 < K ∧
    ∀ B M R H : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → 0 < R →
      ∃ m ≥ H, ∃ S : Finset ℕ,
        S ⊆ Finset.Ico (4 ^ m / 2) (4 ^ m) ∧
        4 ^ m ≤ K * S.card ∧
        ∀ t ∈ S, ∀ p : ℕ, p.Prime →
          Nat.sqrt (M * 4 ^ m) + Nat.sqrt (M * 4 ^ m) / R < p →
          p < M * 4 ^ m →
          ∀ i ≤ k, p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ K : ℕ, 0 < K ∧
    ∀ B M R H : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → 0 < R →
      ∃ m ≥ H, ∃ S : Finset ℕ,
        S ⊆ Finset.Ico (4 ^ m / 2) (4 ^ m) ∧
        4 ^ m ≤ K * S.card ∧
        ∀ t ∈ S, ∀ p : ℕ, p.Prime →
          Nat.sqrt (M * 4 ^ m) + Nat.sqrt (M * 4 ^ m) / R < p →
          p < M * 4 ^ m →
          ∀ i ≤ k, p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3_H2_R1_H1_R1
