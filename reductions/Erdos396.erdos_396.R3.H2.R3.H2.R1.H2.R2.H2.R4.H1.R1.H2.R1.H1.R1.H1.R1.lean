import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at w = 75.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ w : ℕ, w ≤ 75 → ∃ e D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ X < (D * (Nat.log 2 (X+2))^e) * s.card ∧
    ∀ a ∈ s, ∀ m : ℕ, a ≤ m → m < a+w → ∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (m % p ^ j)

def H2 : Prop :=
  ∀ w : ℕ, 75 < w → w ≤ 150 → ∃ e D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ X < (D * (Nat.log 2 (X+2))^e) * s.card ∧
    ∀ a ∈ s, ∀ m : ℕ, a ≤ m → m < a+w → ∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (m % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 w hhi
  by_cases h : w ≤ 75
  · exact h1 w h
  · exact h2 w (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R1_H2_R1_H1_R1_H1_R1
