import OMAReductions.R_mo_484182_R1_H2_R1_H2_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_mo_484182_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mo_484182 (realZeroSet IsSmoothHomogSurface)

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 150 → ∀ (P : MvPolynomial (Fin 4) ℝ),
    4 ≤ d → IsSmoothHomogSurface d P →
      Finite (ConnectedComponents (realZeroSet P)) ∧
      12 * (Nat.card (ConnectedComponents (realZeroSet P)) : ℤ) ≤
        5 * (d : ℤ) ^ 3 - 18 * (d : ℤ) ^ 2 + 25 * (d : ℤ)

def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → ∀ (P : MvPolynomial (Fin 4) ℝ),
    4 ≤ d → IsSmoothHomogSurface d P →
      Finite (ConnectedComponents (realZeroSet P)) ∧
      12 * (Nat.card (ConnectedComponents (realZeroSet P)) : ℤ) ≤
        5 * (d : ℤ) ^ 3 - 18 * (d : ℤ) ^ 2 + 25 * (d : ℤ)

theorem main : H1 → H2 → OMA.R_mo_484182_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hhi
  by_cases h : d ≤ 150
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_484182_R1_H2_R1_H2_R1_H1_R1
