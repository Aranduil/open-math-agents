import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2

-- Reduction HasseWeil.exists_hasAnalyticContinuation.R1.H2.R2.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2_H2_R1

open Metric Filter Topology
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] (z : ℂ), Nonempty K → ∃ C : ℝ, ∀ (N : ℕ) (s : ℂ), dist s z < 1 → s.re < 2 →
      ‖∑ n ∈ Finset.range N, (Real.exp (-((n : ℝ)^2) / N) : ℂ) *
        LSeries.term (fun m : ℕ => (E.LFunction m : ℂ)) s n‖ ≤ C

-- A single ultrafilter selects compatible pointwise limits. Schwarz estimates
-- upgrade this to local uniform convergence and hence holomorphy.

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] (z : ℂ), ¬ Nonempty K → ∃ C : ℝ, ∀ (N : ℕ) (s : ℂ), dist s z < 1 → s.re < 2 →
      ‖∑ n ∈ Finset.range N, (Real.exp (-((n : ℝ)^2) / N) : ℂ) *
        LSeries.term (fun m : ℕ => (E.LFunction m : ℂ)) s n‖ ≤ C

-- A single ultrafilter selects compatible pointwise limits. Schwarz estimates
-- upgrade this to local uniform convergence and hence holomorphy.

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 _inst2 E _inst4 z
  by_cases hc : Nonempty K
  · exact @h1 K _inst1 _inst2 E _inst4 z hc
  · exact @h2 K _inst1 _inst2 E _inst4 z hc

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2_H2_R1
