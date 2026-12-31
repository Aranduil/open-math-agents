import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at w = 450.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ w : ℕ, 300 < w → w ≤ 450 → ∃ e D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B,
    X < (D * (Nat.log 2 (X + 2)) ^ e) *
      ((range X).filter (fun a => 0 < a ∧ ∀ i : ℕ, i < w →
        ∀ p : ℕ, p.Prime → 2 < p → p ∣ a + i →
          (a + i) / p < p → p ≤ 2 * ((a + i) / p))).card

def H2 : Prop :=
  ∀ w : ℕ, 450 < w → w ≤ 600 → ∃ e D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B,
    X < (D * (Nat.log 2 (X + 2)) ^ e) *
      ((range X).filter (fun a => 0 < a ∧ ∀ i : ℕ, i < w →
        ∀ p : ℕ, p.Prime → 2 < p → p ∣ a + i →
          (a + i) / p < p → p ≤ 2 * ((a + i) / p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 w hlo hhi
  by_cases h : w ≤ 450
  · exact h1 w hlo h
  · exact h2 w (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1
