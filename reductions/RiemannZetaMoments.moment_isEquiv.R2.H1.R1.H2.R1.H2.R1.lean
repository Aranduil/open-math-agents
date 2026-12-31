import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R2_H1_R1_H2_R1

-- Reduction RiemannZetaMoments.moment_isEquiv.R2.H1.R1.H2.R1.H2.R1 of step RiemannZetaMoments.moment_isEquiv.R2.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R2_H1_R1_H2_R1_H2_R1

open Filter
open scoped Asymptotics Nat

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → 300 < k → RiemannZetaMoments.moment k ~[atTop]
    fun T ↦ (RiemannZetaMoments.arithmeticFactor k *
      ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) * T.log ^ (k ^ 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → 300 < k → RiemannZetaMoments.moment k ~[atTop]
    fun T ↦ (RiemannZetaMoments.arithmeticFactor k *
      ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) * T.log ^ (k ^ 2)

theorem main : H1 → H2 →
    OMA.R_RiemannZetaMoments_moment_isEquiv_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_RiemannZetaMoments_moment_isEquiv_R2_H1_R1_H2_R1_H2_R1
