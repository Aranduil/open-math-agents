import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R2_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R2_H1_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∃ d X₀ : ℕ, 1 ≤ d ∧
    ∀ X : ℕ, X₀ ≤ X →
      X ≤ d * ((Finset.Ico (X / 2) X).filter fun n =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ X).card

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ d X₀ : ℕ, 1 ≤ d ∧
    ∀ X : ℕ, X₀ ≤ X →
      X ≤ d * ((Finset.Ico (X / 2) X).filter fun n =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ X).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R2_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R2_H1_R1_H1_R1
