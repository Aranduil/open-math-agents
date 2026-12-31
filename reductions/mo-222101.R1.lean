import OMAStatements.S_mo_222101

-- Reduction mo-222101.R1 of Equidistribution of Brillouin zones
-- Credit: @adavidzh

namespace OMA.R_mo_222101_R1
open OMA.S_mo_222101
open MeasureTheory Filter Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (u w : ℂ), Nonempty (ℂ) → u.re * w.im - u.im * w.re ≠ 0 →
      ∀ α β : ℝ, -Real.pi ≤ α → α < β → β ≤ Real.pi →
        Tendsto (fun k : ℕ => volume (zone u w k ∩ sector α β)) atTop
          (𝓝 (ENNReal.ofReal ((β - α) / (2 * Real.pi) * |u.re * w.im - u.im * w.re|)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (u w : ℂ), ¬ Nonempty (ℂ) → u.re * w.im - u.im * w.re ≠ 0 →
      ∀ α β : ℝ, -Real.pi ≤ α → α < β → β ≤ Real.pi →
        Tendsto (fun k : ℕ => volume (zone u w k ∩ sector α β)) atTop
          (𝓝 (ENNReal.ofReal ((β - α) / (2 * Real.pi) * |u.re * w.im - u.im * w.re|)))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_222101.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro u w
  by_cases hc : Nonempty (ℂ)
  · exact @h1 u w hc
  · exact @h2 u w hc

end OMA.R_mo_222101_R1
