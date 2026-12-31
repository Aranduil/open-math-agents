import OMAReductions.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open OMA.S_itp_shannon_capacity_c7 SimpleGraph

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → ⌊lovaszThetaOddCycle (2 * k + 1)⌋₊ ≤ k →
    ∃ m : ℕ, 0 < m ∧ ∀ J : ℕ, ∃ j ≥ J,
      (strongPow (cycleGraph (2 * k + 1)) (m * j.factorial)).indepNum ≤
        ⌊lovaszThetaOddCycle (2 * k + 1) ^ m⌋₊ ^ j.factorial

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → ⌊lovaszThetaOddCycle (2 * k + 1)⌋₊ ≤ k →
    ∃ m : ℕ, 0 < m ∧ ∀ J : ℕ, ∃ j ≥ J,
      (strongPow (cycleGraph (2 * k + 1)) (m * j.factorial)).indepNum ≤
        ⌊lovaszThetaOddCycle (2 * k + 1) ^ m⌋₊ ^ j.factorial

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
