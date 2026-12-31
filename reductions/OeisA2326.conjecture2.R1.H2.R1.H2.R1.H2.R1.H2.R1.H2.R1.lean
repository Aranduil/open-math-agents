import OMAReductions.R_OeisA2326_conjecture2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_OeisA2326_conjecture2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ p d : ℕ, 600 < p → p ≤ 1200 → p.Prime → 1000000 ≤ p → d ∣ p - 1 → d < p - 1 →
    IsPrimitiveRoot (2 : ZMod p) d → ¬ (p : ℤ) ^ 3 ∣ (cyclotomic d ℤ).eval 2

def H2 : Prop :=
  ∀ p d : ℕ, 1200 < p → p.Prime → 1000000 ≤ p → d ∣ p - 1 → d < p - 1 →
    IsPrimitiveRoot (2 : ZMod p) d → ¬ (p : ℤ) ^ 3 ∣ (cyclotomic d ℤ).eval 2

theorem main : H1 → H2 → OMA.R_OeisA2326_conjecture2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p d hlo
  by_cases h : p ≤ 1200
  · exact h1 p d hlo h
  · exact h2 p d (Nat.lt_of_not_ge h)

end OMA.R_OeisA2326_conjecture2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
