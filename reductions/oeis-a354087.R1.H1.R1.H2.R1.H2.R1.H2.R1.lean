import OMAReductions.R_oeis_a354087_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a354087_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a354087
open Filter in
open Filter

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → p ≠ 2 →
    (∀ B : ℕ, ∃ j ≥ B, p ∣ (terms j).headD 0) →
    ∀ B : ℕ, ∃ j ≥ B, 2 ∣ (terms j).headD 0

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → p ≠ 2 →
    (∀ B : ℕ, ∃ j ≥ B, p ∣ (terms j).headD 0) →
    ∀ B : ℕ, ∃ j ≥ B, 2 ∣ (terms j).headD 0

theorem main : H1 → H2 → OMA.R_oeis_a354087_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354087_R1_H1_R1_H2_R1_H2_R1_H2_R1
