import OMAReductions.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2_H3_R1
import Mathlib

/-! Threshold split of H2 of SkewesNumber.skewes_number.variants.no_crossover_below_known_region.R1.H1.R2.H3.R1 at p = 325; the finite range is checked by computation. -/

namespace OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2_H3_R1_H2_R1

open OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2_H3_R1
open Real Set MeasureTheory
open scoped Interval

def H1 : Prop := ∀ p : ℕ, 300 < p → p ≤ 325 → p.Prime → 10 ^ 10 < p → p ≤ 10 ^ 19 → Chebyshev.theta p ≤ p

def H2 : Prop := ∀ p : ℕ, 325 < p → p.Prime → 10 ^ 10 < p → p ≤ 10 ^ 19 → Chebyshev.theta p ≤ p

theorem H1_holds : H1 := by
  intro p hlo hhi
  interval_cases p <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2_H3_R1.H2 := by
  intro hA hB p hlo
  by_cases hle : p ≤ 325
  · exact hA p (by omega) hle
  · exact hB p (by omega)

end OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2_H3_R1_H2_R1
