import OMAReductions.R_oeis_a354087_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_oeis_a354087_R1_H1_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a354087
open Filter in
open Filter

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 450 → p.Prime → p ≠ 2 →
    (∀ B : ℕ, ∃ j ≥ B, p ∣ (terms j).headD 0) →
    ∀ B : ℕ, ∃ j ≥ B, 2 ∣ (terms j).headD 0

def H2 : Prop :=
  ∀ p : ℕ, 450 < p → p ≤ 600 → p.Prime → p ≠ 2 →
    (∀ B : ℕ, ∃ j ≥ B, p ∣ (terms j).headD 0) →
    ∀ B : ℕ, ∃ j ≥ B, 2 ∣ (terms j).headD 0

theorem main : H1 → H2 → OMA.R_oeis_a354087_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a354087_R1_H1_R1_H2_R1_H2_R1_H1_R1
