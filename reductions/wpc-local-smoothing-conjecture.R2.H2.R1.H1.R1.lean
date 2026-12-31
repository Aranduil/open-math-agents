import OMAReductions.R_wpc_local_smoothing_conjecture_R2_H2_R1

/-!
Bisect H1 band [3, 303] at n = 153.
-/

namespace OMA.R_wpc_local_smoothing_conjecture_R2_H2_R1_H1_R1

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open OMA.S_wpc_local_smoothing_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 153 → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → 2 < p →
    ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → 0 < α →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ, f ≠ 0 →
      MemLp (besselPotential α f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ≤
      ENNReal.ofReal C *
        eLpNorm (besselPotential α f) (ENNReal.ofReal p) volume

def H2 : Prop :=
  ∀ n : ℕ, 153 < n → n ≤ 303 → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → 2 < p →
    ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → 0 < α →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ, f ≠ 0 →
      MemLp (besselPotential α f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ≤
      ENNReal.ofReal C *
        eLpNorm (besselPotential α f) (ENNReal.ofReal p) volume

theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 153
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_wpc_local_smoothing_conjecture_R2_H2_R1_H1_R1
