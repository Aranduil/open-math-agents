import OMAReductions.R_Erdos236_erdos_236_R5_H2_R1_H2_R1

-- Reduction Erdos236.erdos_236.R5.H2.R1.H2.R1.H2.R1 of step Erdos236.erdos_236.R5.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos236_erdos_236_R5_H2_R1_H2_R1_H2_R1

open Finset Filter
open OMA.R_Erdos236_erdos_236_R5_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (d K : ℕ), d % 2 = 0 → d % 2 ≠ 0 → ∀ᶠ n : ℕ in atTop,
    (((range (Nat.log 2 n + 1)).filter fun k => Nat.Prime (n - 2 ^ k)).filter fun k => k + (d + 1) ∈ ((range (Nat.log 2 n + 1)).filter fun k => Nat.Prime (n - 2 ^ k))).card * K ≤ Nat.log 2 n

/-- Second half. -/
def H2 : Prop :=
  ∀ (d K : ℕ), d % 2 ≠ 0 → d % 2 ≠ 0 → ∀ᶠ n : ℕ in atTop,
    (((range (Nat.log 2 n + 1)).filter fun k => Nat.Prime (n - 2 ^ k)).filter fun k => k + (d + 1) ∈ ((range (Nat.log 2 n + 1)).filter fun k => Nat.Prime (n - 2 ^ k))).card * K ≤ Nat.log 2 n

theorem main : H1 → H2 →
    OMA.R_Erdos236_erdos_236_R5_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d K
  by_cases hc : d % 2 = 0
  · exact @h1 d K hc
  · exact @h2 d K hc

end OMA.R_Erdos236_erdos_236_R5_H2_R1_H2_R1_H2_R1
