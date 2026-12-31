import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1_H2_R1

/-!
Bisect H1 at j = 150.
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1_H2_R1_H1_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open scoped Topology
open Filter (atTop)

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 150 → ∃ H₀ : ℕ, ∀ H ≥ H₀, {E ∈ heightLE H | 21 ≤ E.rank}.ncard ^ (j + 1) ≤ H

def H2 : Prop :=
  ∀ j : ℕ, 150 < j → j ≤ 300 → ∃ H₀ : ℕ, ∀ H ≥ H₀, {E ∈ heightLE H | 21 ≤ E.rank}.ncard ^ (j + 1) ≤ H

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1_H2_R1.H1 := by
  intro h1 h2 j hhi
  by_cases h : j ≤ 150
  · exact h1 j h
  · exact h2 j (Nat.lt_of_not_ge h) hhi

end OMA.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1_H2_R1_H1_R1
