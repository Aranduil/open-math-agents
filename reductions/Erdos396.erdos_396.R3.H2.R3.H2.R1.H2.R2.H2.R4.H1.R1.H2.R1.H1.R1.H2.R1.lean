import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at w = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R1_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ w : ℕ, 150 < w → w ≤ 300 → w ≤ 300 → ∃ e D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ X < (D * (Nat.log 2 (X+2))^e) * s.card ∧
    ∀ a ∈ s, ∀ m : ℕ, a ≤ m → m < a+w → ∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (m % p ^ j)

def H2 : Prop :=
  ∀ w : ℕ, 300 < w → w ≤ 300 → ∃ e D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ X < (D * (Nat.log 2 (X+2))^e) * s.card ∧
    ∀ a ∈ s, ∀ m : ℕ, a ≤ m → m < a+w → ∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (m % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 w hlo
  by_cases h : w ≤ 300
  · exact h1 w hlo h
  · exact h2 w (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R1_H2_R1_H1_R1_H2_R1
