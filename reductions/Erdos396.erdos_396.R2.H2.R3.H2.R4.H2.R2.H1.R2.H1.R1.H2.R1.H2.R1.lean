import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R2_H1_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R2_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 600 < k → k ≤ 1200 → ∃ d X₀ : ℕ, 1 ≤ d ∧
    ∀ X : ℕ, X₀ ≤ X →
      X ≤ d * ((Finset.Ico (X / 2) X).filter fun n =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ X).card

def H2 : Prop :=
  ∀ k : ℕ, 1200 < k → ∃ d X₀ : ℕ, 1 ≤ d ∧
    ∀ X : ℕ, X₀ ≤ X →
      X ≤ d * ((Finset.Ico (X / 2) X).filter fun n =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ X).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1200
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R2_H1_R1_H2_R1_H2_R1
