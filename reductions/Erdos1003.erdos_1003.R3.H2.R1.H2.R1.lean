import OMAReductions.R_Erdos1003_erdos_1003_R3_H2_R1

-- Reduction Erdos1003.erdos_1003.R3.H2.R1.H2.R1 of step Erdos1003.erdos_1003.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1003_erdos_1003_R3_H2_R1_H2_R1

open Finset
open scoped Nat
open OMA.R_Erdos1003_erdos_1003_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (M : ℕ), M % 2 = 0 → M % 2 ≠ 0 → ∃ X : ℕ, M ≤ X ∧
    let L := Nat.log 2 X + 1
    (X:ℤ)^3 * (L:ℤ)^2 <
      ∑ d ∈ Icc 1 (64*X^3*L^3), ∑ n ∈ Ico X (2*X),
        jacobiSym ((2:ℤ) * (φ (n*(n+1)):ℤ)) d *
          jacobiSym ((φ n:ℤ)^2+(φ (n+1):ℤ)^2) d

/-- Second half. -/
def H2 : Prop :=
  ∀ (M : ℕ), M % 2 ≠ 0 → M % 2 ≠ 0 → ∃ X : ℕ, M ≤ X ∧
    let L := Nat.log 2 X + 1
    (X:ℤ)^3 * (L:ℤ)^2 <
      ∑ d ∈ Icc 1 (64*X^3*L^3), ∑ n ∈ Ico X (2*X),
        jacobiSym ((2:ℤ) * (φ (n*(n+1)):ℤ)) d *
          jacobiSym ((φ n:ℤ)^2+(φ (n+1):ℤ)^2) d

theorem main : H1 → H2 →
    OMA.R_Erdos1003_erdos_1003_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M
  by_cases hc : M % 2 = 0
  · exact @h1 M hc
  · exact @h2 M hc

end OMA.R_Erdos1003_erdos_1003_R3_H2_R1_H2_R1
