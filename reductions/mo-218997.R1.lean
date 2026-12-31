import OMAStatements.S_mo_218997

-- Reduction mo-218997.R1 of Are hypersurfaces robustly simply connected?
-- Credit: @adavidzh

namespace OMA.R_mo_218997_R1
open OMA.S_mo_218997
open Set

/-- First half. -/
def H1 : Prop :=
  ∀ (n d : ℕ), n % 2 = 0 → 3 ≤ n → 0 < d → ∃ c : ℝ, 0 < c ∧
      ∀ F : Poly n, SmoothOfDegree F d →
        ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
          ∀ (m : ℕ) (Y : Set (Proj n × Proj m)), FiniteCover (Hypersurface F) Y k →
            BranchBound (Hypersurface F) Y k ((c - ε) * k)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n d : ℕ), n % 2 ≠ 0 → 3 ≤ n → 0 < d → ∃ c : ℝ, 0 < c ∧
      ∀ F : Poly n, SmoothOfDegree F d →
        ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
          ∀ (m : ℕ) (Y : Set (Proj n × Proj m)), FiniteCover (Hypersurface F) Y k →
            BranchBound (Hypersurface F) Y k ((c - ε) * k)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_218997.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n d
  by_cases hc : n % 2 = 0
  · exact @h1 n d hc
  · exact @h2 n d hc

end OMA.R_mo_218997_R1
