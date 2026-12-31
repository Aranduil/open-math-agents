import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H1
-- Credit: @vince-gonzalez

/-!
# Tempered continuations from locally bounded ones

The step asks for a hierarchy whose stored continuations obey a power law in the ordered tube. This
split asks only that they are bounded on bounded sets, as long as the gaps of the imaginary times stay
away from zero. No rate is asked for, neither at infinity nor near the boundary of the tube.

H1 (open): if there is a hierarchy with the required properties, then there is one whose stored
continuations are locally bounded in this sense. The bound may depend on the word and on the set in
any way.

H2: in every hierarchy such continuations obey the power law. A locally bounded continuation is
continuous in all its variables, and by a theorem of Baire it is determined by its boundary values, so
it is the tempered continuation of the Wightman functions.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set

/-- There is a hierarchy with locally bounded continuations. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧
        ∀ n (v : Fin n → T.Tag), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ R : ℝ, ∃ M : ℝ, ∀ z : Fin n → ℂ,
          (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ‖z‖ ≤ R → ∀ X, ‖X‖ ≤ R →
            ‖T.continuation v z X‖ ≤ M

/-- Locally bounded continuations are tempered. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order →
    (∀ n (v : Fin n → T.Tag), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ R : ℝ, ∃ M : ℝ, ∀ z : Fin n → ℂ,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ‖z‖ ≤ R → ∀ X, ‖X‖ ≤ R →
        ‖T.continuation v z X‖ ≤ M) →
    ∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2.H1 := by
  intro h1 h2 g hn hs hT
  obtain ⟨C, hr, o, ho, T, hp, hc, hw, hb⟩ := h1 g hn hs hT
  exact ⟨C, hr, o, ho, T, hp, hc, hw, h2 g C o T hp hb⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1
