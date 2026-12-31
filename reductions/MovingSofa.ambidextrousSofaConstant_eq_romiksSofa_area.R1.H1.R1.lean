import OMAReductions.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R1

/-!
# Empty-Set Discharge and Convex vs. Non-Convex Split for Compact Ambidextrous Sofas (`R1.H1`)

Unconditionally proves `0 ≤ 1 + 4 * y ^ 2 + Real.arctan y` for every real `y`, discharges the
empty sofa `S = ∅` (where `volume.real ∅ = 0`), and splits nonempty compact ambidextrous sofas
into convex (`H1`) and non-convex (`H2`) shapes.
-/

open MovingSofa MeasureTheory Set
open scoped EuclideanGeometry

namespace OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R1_H1_R1

private lemma romik_bound_nonneg (y : ℝ) : 0 ≤ 1 + 4 * y ^ 2 + Real.arctan y := by
  by_cases hy : |y| ≤ 1 / 2
  · have hlo : -(1 : ℝ) ≤ y := by linarith [(abs_le.mp hy).1]
    have hatan : -(1 : ℝ) ≤ Real.arctan y := by
      have h1 : Real.arctan (-1) ≤ Real.arctan y := Real.arctan_mono hlo
      have h2 : -(1 : ℝ) ≤ Real.arctan (-1) := by
        rw [Real.arctan_neg, Real.arctan_one]
        linarith [Real.pi_lt_four]
      linarith
    nlinarith
  · have hgt : (1 / 2 : ℝ) < |y| := lt_of_not_ge hy
    have hsq : (1 / 4 : ℝ) < y ^ 2 := by
      have := sq_lt_sq.mpr (show |(1 / 2 : ℝ)| < |y| by simpa [abs_of_pos] using hgt)
      linarith
    have hpi : -(Real.pi / 2) < Real.arctan y := Real.neg_pi_div_two_lt_arctan y
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    linarith

/-- Area bound for nonempty compact convex ambidextrous sofas. -/
def H1 : Prop :=
  ∀ S : Set ℝ², S.Nonempty → IsCompact S → Convex ℝ S → IsAmbidextrousSofa S →
    volume.real S ≤ 1 + 4 * RomiksSofa.Y ^ 2 + Real.arctan RomiksSofa.Y

/-- Area bound for nonempty compact non-convex ambidextrous sofas. -/
def H2 : Prop :=
  ∀ S : Set ℝ², S.Nonempty → IsCompact S → ¬ Convex ℝ S → IsAmbidextrousSofa S →
    volume.real S ≤ 1 + 4 * RomiksSofa.Y ^ 2 + Real.arctan RomiksSofa.Y

theorem main : H1 → H2 →
    OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R1.H1 := by
  intro h1 h2 S hcomp hsofa
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Measure.real, measure_empty, ENNReal.toReal_zero]
    exact romik_bound_nonneg RomiksSofa.Y
  · by_cases hconv : Convex ℝ S
    · exact h1 S hne hcomp hconv hsofa
    · exact h2 S hne hcomp hconv hsofa

end OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R1_H1_R1
