import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1_H2_R1_H2_R1

-- Reduction RiemannZetaMoments.moment_isEquiv.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step RiemannZetaMoments.moment_isEquiv.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Set Filter Topology
open OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → 3 ≤ k → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (1 : ℝ) 2, ∀ y ∈ Icc (1 : ℝ) 2,
      |x - y| < δ →
        RiemannZetaMoments.moment k (Real.exp (2^n * x)) ≤
          (1 + η) * RiemannZetaMoments.moment k (Real.exp (2^n * y))

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → 3 ≤ k → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (1 : ℝ) 2, ∀ y ∈ Icc (1 : ℝ) 2,
      |x - y| < δ →
        RiemannZetaMoments.moment k (Real.exp (2^n * x)) ≤
          (1 + η) * RiemannZetaMoments.moment k (Real.exp (2^n * y))

theorem main : H1 → H2 →
    OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1_H2_R1_H2_R1_H2_R1
