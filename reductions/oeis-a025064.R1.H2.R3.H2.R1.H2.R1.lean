import OMAReductions.R_oeis_a025064_R1_H2_R3_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a025064_R1_H2_R3_H2_R1_H2_R1

open OMA.S_oeis_a025064

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 47 ≤ p → p % 8 = 5 →
    ¬ (p % 9 = 1 ∨ p % 9 = 8) →
    ¬ (p % 7 = 2 ∨ p % 7 = 5) →
    ¬ (p % 11 = 5 ∨ p % 11 = 6) →
    ¬ (p % 13 = 6 ∨ p % 13 = 7) →
    ¬ (p % 19 = 2 ∨ p % 19 = 17) →
    ¬ (p % 19 = 4 ∨ p % 19 = 15) →
    Representable (p ^ 2 - 1)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 47 ≤ p → p % 8 = 5 →
    ¬ (p % 9 = 1 ∨ p % 9 = 8) →
    ¬ (p % 7 = 2 ∨ p % 7 = 5) →
    ¬ (p % 11 = 5 ∨ p % 11 = 6) →
    ¬ (p % 13 = 6 ∨ p % 13 = 7) →
    ¬ (p % 19 = 2 ∨ p % 19 = 17) →
    ¬ (p % 19 = 4 ∨ p % 19 = 15) →
    Representable (p ^ 2 - 1)

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a025064_R1_H2_R3_H2_R1_H2_R1
