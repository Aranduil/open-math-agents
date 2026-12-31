import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R1_H2_R1_H1_R1_H2_R1

open Finset Filter

def H1 : Prop :=
  ∀ k L B₀ : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → 0 < L → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ B₀ ≤ B ∧
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ D : ℕ, 0 < D ∧ ∀ H : ℕ, ∃ m ≥ H, ∃ A : Finset ℕ,
      A ⊆ range (4^m) ∧
      4^m+D*(L*((k+1)*(4^m/B))) ≤ D*A.card ∧
      ∀ t ∈ A, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M*(t+1)-1) % p = i → p^2 ≤ 2*(M*(t+1)-1)

def H2 : Prop :=
  ∀ k L B₀ : ℕ, 300 < k → k ≤ 300 → 0 < L → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ B₀ ≤ B ∧
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ D : ℕ, 0 < D ∧ ∀ H : ℕ, ∃ m ≥ H, ∃ A : Finset ℕ,
      A ⊆ range (4^m) ∧
      4^m+D*(L*((k+1)*(4^m/B))) ≤ D*A.card ∧
      ∀ t ∈ A, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M*(t+1)-1) % p = i → p^2 ≤ 2*(M*(t+1)-1)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k L B₀ hlo
  by_cases h : k ≤ 300
  · exact h1 k L B₀ hlo h
  · exact h2 k L B₀ (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R1_H2_R1_H1_R1_H2_R1
