import OMAReductions.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (310, 620] at m = 465.
-/

namespace OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset Polynomial OMA.S_oeis_a010048 OMA.R_oeis_a010048_R2_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, 310 < m → m ≤ 465 → (∀ r : ℕ, 2 * m ≠ 2 ^ r) → ∀ f g : ℤ[X],
    (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) * dickson 1 (1 : ℤ) (i + 1)) = f * g →
    2 ≤ f.natDegree → 2 ≤ g.natDegree → False

def H2 : Prop :=
  ∀ m : ℕ, 465 < m → m ≤ 620 → (∀ r : ℕ, 2 * m ≠ 2 ^ r) → ∀ f g : ℤ[X],
    (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) * dickson 1 (1 : ℤ) (i + 1)) = f * g →
    2 ≤ f.natDegree → 2 ≤ g.natDegree → False

theorem main : H1 → H2 → OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 465
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
