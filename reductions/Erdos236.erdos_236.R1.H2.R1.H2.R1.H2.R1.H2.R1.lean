import OMAReductions.R_Erdos236_erdos_236_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos236.erdos_236.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos236.erdos_236.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos236_erdos_236_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Finset
open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → d % 2 ≠ 0 → d % 2 ≠ 0 → 1 ≤ d → ∀ B : ℕ, 1 ≤ B → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    B * ((range (Nat.log 2 n + 1)).filter (fun k =>
      ∃ p : ℕ, p.Prime ∧ (p + (2 ^ d - 1) * 2 ^ k).Prime ∧
        p + 2 ^ (k + d) = n)).card ≤ Nat.log 2 n

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → d % 2 ≠ 0 → d % 2 ≠ 0 → 1 ≤ d → ∀ B : ℕ, 1 ≤ B → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    B * ((range (Nat.log 2 n + 1)).filter (fun k =>
      ∃ p : ℕ, p.Prime ∧ (p + (2 ^ d - 1) * 2 ^ k).Prime ∧
        p + 2 ^ (k + d) = n)).card ≤ Nat.log 2 n

theorem main : H1 → H2 →
    OMA.R_Erdos236_erdos_236_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_Erdos236_erdos_236_R1_H2_R1_H2_R1_H2_R1_H2_R1
