import OMAReductions.R_Erdos1004_erdos_1004_R1_H2_R2_H2_R1

-- Reduction Erdos1004.erdos_1004.R1.H2.R2.H2.R1.H2.R1 of step Erdos1004.erdos_1004.R1.H2.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1004_erdos_1004_R1_H2_R2_H2_R1_H2_R1

open Filter Finset
open scoped Classical
open OMA.R_Erdos1004_erdos_1004_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → d % 2 ≠ 0 → 1 ≤ d → ∀ᶠ k : ℕ in atTop,
    ∀ h : ℕ, 1 ≤ h → h < k ^ d →
      (k ^ d) ^ 2 * ((Icc 1 (2 ^ k + k ^ d)).filter fun x => Nat.totient x = Nat.totient (x + h)).card ≤ 2 ^ k

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → d % 2 ≠ 0 → 1 ≤ d → ∀ᶠ k : ℕ in atTop,
    ∀ h : ℕ, 1 ≤ h → h < k ^ d →
      (k ^ d) ^ 2 * ((Icc 1 (2 ^ k + k ^ d)).filter fun x => Nat.totient x = Nat.totient (x + h)).card ≤ 2 ^ k

theorem main : H1 → H2 →
    OMA.R_Erdos1004_erdos_1004_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_Erdos1004_erdos_1004_R1_H2_R2_H2_R1_H2_R1
