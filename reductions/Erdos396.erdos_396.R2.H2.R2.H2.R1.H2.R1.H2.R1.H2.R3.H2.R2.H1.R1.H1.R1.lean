import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R2_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R2_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ G : Finset ℕ, G ⊆ range T ∧
      (2 * (k + 1) + 1) * T < B * G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        M * T < p ^ (Nat.log 2 (Nat.log 2 (M * T)) + 2) →
        ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
          p ≤ 2 * i ∨ ∃ j : ℕ, 1 ≤ j ∧
            p ^ j ≤ 2 * ((M * (t + 1) - 1 - i) / p % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ G : Finset ℕ, G ⊆ range T ∧
      (2 * (k + 1) + 1) * T < B * G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        M * T < p ^ (Nat.log 2 (Nat.log 2 (M * T)) + 2) →
        ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
          p ≤ 2 * i ∨ ∃ j : ℕ, 1 ≤ j ∧
            p ^ j ≤ 2 * ((M * (t + 1) - 1 - i) / p % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R2_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R2_H1_R1_H1_R1
