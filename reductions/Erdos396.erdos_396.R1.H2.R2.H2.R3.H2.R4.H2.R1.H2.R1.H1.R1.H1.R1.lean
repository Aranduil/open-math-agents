import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at K₁ = 75.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ K₁ : ℕ, K₁ ≤ 75 → ∃ D : ℕ,
      ∀ k : ℕ,
      5 ≤ k →
      k ≤ K₁ →
      0 < D ∧ ∀ N : ℕ, ∃ X ≥ N,
    X ≤ D * ((range X).filter (fun n => k < n ∧ ∀ i ∈ range (k + 1),
      (n - i).primeFactors ⊆ (Nat.centralBinom (n - i)).primeFactors)).card

def H2 : Prop :=
  ∀ K₁ : ℕ, 75 < K₁ → K₁ ≤ 150 → ∃ D : ℕ,
      ∀ k : ℕ,
      5 ≤ k →
      k ≤ K₁ →
      0 < D ∧ ∀ N : ℕ, ∃ X ≥ N,
    X ≤ D * ((range X).filter (fun n => k < n ∧ ∀ i ∈ range (k + 1),
      (n - i).primeFactors ⊆ (Nat.centralBinom (n - i)).primeFactors)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 K₁ hhi
  by_cases h : K₁ ≤ 75
  · exact h1 K₁ h
  · exact h2 K₁ (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1_H2_R1_H1_R1_H1_R1
