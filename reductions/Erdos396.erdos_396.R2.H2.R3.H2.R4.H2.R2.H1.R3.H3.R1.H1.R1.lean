import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3_H3_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3_H3_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∃ K : ℕ, 0 < K ∧
    ∀ M : ℕ, k + 1 < M →
      ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        T ≤ K * ((range T).filter fun t =>
          ∀ i ≤ k, ∀ p : ℕ, p.Prime →
            p ∣ M * (t + 1) - 1 - i → 2 * K * p ^ 2 ≤ M * T).card

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ K : ℕ, 0 < K ∧
    ∀ M : ℕ, k + 1 < M →
      ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        T ≤ K * ((range T).filter fun t =>
          ∀ i ≤ k, ∀ p : ℕ, p.Prime →
            p ∣ M * (t + 1) - 1 - i → 2 * K * p ^ 2 ≤ M * T).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3_H3_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3_H3_R1_H1_R1
