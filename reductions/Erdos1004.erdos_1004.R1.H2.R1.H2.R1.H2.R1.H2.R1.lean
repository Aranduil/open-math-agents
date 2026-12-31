import OMAReductions.R_Erdos1004_erdos_1004_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1004.erdos_1004.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos1004.erdos_1004.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1004_erdos_1004_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1004_erdos_1004_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → d % 2 ≠ 0 → 2 ≤ d → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    k ^ d * (∑ h ∈ range (k ^ d),
      ((range (2 ^ k + k ^ d)).filter fun m =>
        Nat.totient m = Nat.totient (m + h + 1)).card) < 2 ^ k

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → d % 2 ≠ 0 → 2 ≤ d → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    k ^ d * (∑ h ∈ range (k ^ d),
      ((range (2 ^ k + k ^ d)).filter fun m =>
        Nat.totient m = Nat.totient (m + h + 1)).card) < 2 ^ k

theorem main : H1 → H2 →
    OMA.R_Erdos1004_erdos_1004_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_Erdos1004_erdos_1004_R1_H2_R1_H2_R1_H2_R1_H2_R1
