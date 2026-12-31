import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R2_H1_R1_H1_R1

/-!
Bisect H1 band (0, 150] at W = 75.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R2_H1_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ W : ℕ, 0 < W → W ≤ 75 → ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B,
    ∃ s : Finset ℕ, s ⊆ Icc W X ∧ X ≤ D*s.card ∧
      ∀ e ∈ s, ∀ j < W, ∀ p : ℕ, p.Prime → p ∣ e-j → ¬p^2 ∣ e-j →
        0 < ((Ico 1 (Nat.log p ((e-j)/p) + 2)).filter
          fun t => p ≤ 2*((((e-j)/p)/p^(t-1))%p)).card

def H2 : Prop :=
  ∀ W : ℕ, 75 < W → W ≤ 150 → ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B,
    ∃ s : Finset ℕ, s ⊆ Icc W X ∧ X ≤ D*s.card ∧
      ∀ e ∈ s, ∀ j < W, ∀ p : ℕ, p.Prime → p ∣ e-j → ¬p^2 ∣ e-j →
        0 < ((Ico 1 (Nat.log p ((e-j)/p) + 2)).filter
          fun t => p ≤ 2*((((e-j)/p)/p^(t-1))%p)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 W hlo hhi
  by_cases h : W ≤ 75
  · exact h1 W hlo h
  · exact h2 W (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R2_H1_R1_H1_R1_H1_R1
