import OMAReductions.R_Singmaster_singmaster_R1_H3_R3

/-!
Split H2 at d = 300.
-/

namespace OMA.R_Singmaster_singmaster_R1_H3_R3_H2_R1

open Finset

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → ∃ C : ℕ, ∀ t : ℕ,
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧ 2 * p.2 ≤ p.1 ∧
      (p.2 : ℝ) < Real.exp (Real.log (p.1 : ℝ) ^ ((3 : ℝ) / 4)) ∧
      p.1 ≤ p.2 ^ d}.ncard ≤ C

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → ∃ C : ℕ, ∀ t : ℕ,
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧ 2 * p.2 ≤ p.1 ∧
      (p.2 : ℝ) < Real.exp (Real.log (p.1 : ℝ) ^ ((3 : ℝ) / 4)) ∧
      p.1 ≤ p.2 ^ d}.ncard ≤ C

theorem main : H1 → H2 → OMA.R_Singmaster_singmaster_R1_H3_R3.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_Singmaster_singmaster_R1_H3_R3_H2_R1
