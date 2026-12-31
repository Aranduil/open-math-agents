import OMAReductions.R_HasseWeil_exists_hasMeromorphicContinuation_R2_H2_R1

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R2_H2_R1_H2_R1

open WeierstrassCurve HasseWeil NumberField

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → ∃ (c : ℝ) (w : ℂ) (Λ₀ : ℂ → ℂ),
      0 < c ∧ w ^ 2 = 1 ∧
      DifferentiableOn ℂ Λ₀ {s : ℂ | (1 / 2 : ℝ) < s.re} ∧
      (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < (3 / 2 : ℝ) → Λ₀ (2 - s) = w * Λ₀ s) ∧
      ∀ x : ℝ, 2 < x →
        Λ₀ x = (c : ℂ) ^ (-(x : ℂ)) * Complex.Gamma x ^ Module.finrank ℚ K * E.LSeries x

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], 2 < Module.finrank ℚ K → ∃ (c : ℝ) (w : ℂ) (Λ₀ : ℂ → ℂ),
      0 < c ∧ w ^ 2 = 1 ∧
      DifferentiableOn ℂ Λ₀ {s : ℂ | (1 / 2 : ℝ) < s.re} ∧
      (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < (3 / 2 : ℝ) → Λ₀ (2 - s) = w * Λ₀ s) ∧
      ∀ x : ℝ, 2 < x →
        Λ₀ x = (c : ℂ) ^ (-(x : ℂ)) * Complex.Gamma x ^ Module.finrank ℚ K * E.LSeries x

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R2_H2_R1.H2 := by
  intro h1 h2 K _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E h
  · exact h2 K E (Nat.lt_of_not_ge h)

end OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R2_H2_R1_H2_R1
