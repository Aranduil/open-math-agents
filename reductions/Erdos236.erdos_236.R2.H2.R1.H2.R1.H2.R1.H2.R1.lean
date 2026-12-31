import OMAReductions.R_Erdos236_erdos_236_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos236.erdos_236.R2.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos236.erdos_236.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos236_erdos_236_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Finset Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (i C : ℕ), i % 2 = 0 → i % 2 ≠ 0 → i % 2 ≠ 0 → ∀ᶠ n : ℕ in atTop,
    C * ((range (Nat.log 2 n + 1)).filter fun k =>
      Nat.Prime (n - 2 ^ k) ∧ Nat.Prime (n - 2 ^ (k + (i + 1)))).card ≤ Nat.log 2 n

/-- Second half. -/
def H2 : Prop :=
  ∀ (i C : ℕ), i % 2 ≠ 0 → i % 2 ≠ 0 → i % 2 ≠ 0 → ∀ᶠ n : ℕ in atTop,
    C * ((range (Nat.log 2 n + 1)).filter fun k =>
      Nat.Prime (n - 2 ^ k) ∧ Nat.Prime (n - 2 ^ (k + (i + 1)))).card ≤ Nat.log 2 n

theorem main : H1 → H2 →
    OMA.R_Erdos236_erdos_236_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro i C
  by_cases hc : i % 2 = 0
  · exact @h1 i C hc
  · exact @h2 i C hc

end OMA.R_Erdos236_erdos_236_R2_H2_R1_H2_R1_H2_R1_H2_R1
