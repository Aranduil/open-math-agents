import OMAReductions.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R2

-- Reduction NowhereDenseSpectralSet.exists_nowhereDense_spectralSet.R2.H2.R1 of step NowhereDenseSpectralSet.exists_nowhereDense_spectralSet.R2.H2
-- Credit: @adavidzh


namespace OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R2_H2_R1

open NowhereDenseSpectralSet
open MeasureTheory

/-- First half. -/
def H1 : Prop :=
  ∃ (d : ℕ), d % 2 = 0 ∧ d % 2 ≠ 0 ∧ 2 ≤ d ∧
      ∃ Ω : Set (Fin d → ℝ), Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧
        IsNowhereDense Ω ∧ 0 < volume Ω ∧ isSpectral Ω

/-- Second half. -/
def H2 : Prop :=
  ∃ (d : ℕ), d % 2 ≠ 0 ∧ d % 2 ≠ 0 ∧ 2 ≤ d ∧
      ∃ Ω : Set (Fin d → ℝ), Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧
        IsNowhereDense Ω ∧ 0 < volume Ω ∧ isSpectral Ω

theorem main : H1 → H2 →
    OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨d, _hc, hrest⟩
  exact ⟨d, hrest⟩

end OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R2_H2_R1
