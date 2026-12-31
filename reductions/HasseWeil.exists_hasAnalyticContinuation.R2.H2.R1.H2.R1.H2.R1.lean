import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R2_H2_R1_H2_R1

-- Reduction HasseWeil.exists_hasAnalyticContinuation.R2.H2.R1.H2.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_R2_H2_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], Nonempty K → 2 < Module.finrank ℚ K → ∃ (c : ℝ) (w : ℂ) (Λ₀ : ℂ → ℂ),
      0 < c ∧ w ^ 2 = 1 ∧
      DifferentiableOn ℂ Λ₀ {z : ℂ | -(1 / 2 : ℝ) < z.re} ∧
      (∀ z : ℂ, -(1 / 2 : ℝ) < z.re → z.re < (1 / 2 : ℝ) → Λ₀ (-z) = w * Λ₀ z) ∧
      ∀ x : ℝ, 1 < x →
        Λ₀ x = (c : ℂ) ^ (-((x : ℂ) + 1)) *
          Complex.Gamma ((x : ℂ) + 1) ^ Module.finrank ℚ K * E.LSeries ((x : ℂ) + 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], ¬ Nonempty K → 2 < Module.finrank ℚ K → ∃ (c : ℝ) (w : ℂ) (Λ₀ : ℂ → ℂ),
      0 < c ∧ w ^ 2 = 1 ∧
      DifferentiableOn ℂ Λ₀ {z : ℂ | -(1 / 2 : ℝ) < z.re} ∧
      (∀ z : ℂ, -(1 / 2 : ℝ) < z.re → z.re < (1 / 2 : ℝ) → Λ₀ (-z) = w * Λ₀ z) ∧
      ∀ x : ℝ, 1 < x →
        Λ₀ x = (c : ℂ) ^ (-((x : ℂ) + 1)) *
          Complex.Gamma ((x : ℂ) + 1) ^ Module.finrank ℚ K * E.LSeries ((x : ℂ) + 1)

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 _inst2 E _inst4
  by_cases hc : Nonempty K
  · exact @h1 K _inst1 _inst2 E _inst4 hc
  · exact @h2 K _inst1 _inst2 E _inst4 hc

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_R2_H2_R1_H2_R1_H2_R1
