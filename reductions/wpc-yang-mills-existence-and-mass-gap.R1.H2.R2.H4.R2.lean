import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4
-- Credit: @vince-gonzalez

/-!
# The mass gap for a hierarchy with tempered continuations

The step asks for a hierarchy with a mass gap, given that one exists without it. The definition of
`Reconstructed` puts no bound on the size of the stored continuations. They are tied to the Wightman
functions only through limits of integrals, so for an arbitrary hierarchy the stress tensor identity,
which is about the stored correlations, is hard to carry to the Wightman functions. This split
chooses the hierarchy first, and asks it to have tempered continuations. The later steps may use that.

H1 (open): there is a hierarchy whose stored continuations are tempered in the ordered tube: at most
a power of `(1 + ‖z‖ + ‖X‖) / δ` when all gaps of the imaginary times are at least `δ ≤ 1`.

H2 (open): in such a hierarchy the fields of dimension 4, where the stress tensor lives, make states
with one common gap above the vacuum.

H3: in such a hierarchy a gap for the fields of dimension 4 gives one gap for all fields. The stress
tensor generates the translations of every field, so its gap gives a common rate of spatial decay.

H4 (open): in such a hierarchy a common gap for the states made by one field gives a gap on the whole
Hilbert space, and there is some state of finite positive energy.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set

/-- There is a hierarchy with tempered continuations. -/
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
        ∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
          (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
            ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K

/-- The fields of dimension 4 have a common gap. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∃ k : ℕ, ∀ (v : T.Field 4) (f : YangMills.TestFunction),
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field (T.toLabel 4 v) f T.theory.fields.vacuum).1 = 0

/-- A gap for the fields of dimension 4 gives one gap for all fields. -/
def H3 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    (∃ k : ℕ, ∀ (v : T.Field 4) (f : YangMills.TestFunction),
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field (T.toLabel 4 v) f T.theory.fields.vacuum).1 = 0) →
    ∃ k : ℕ, ∀ (l : T.labels.carrier) (f : YangMills.TestFunction),
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field l f T.theory.fields.vacuum).1 = 0

/-- A common gap for all fields gives a gap on the Hilbert space, with a state of finite energy. -/
def H4 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    (∃ k : ℕ, ∀ (l : T.labels.carrier) (f : YangMills.TestFunction),
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field l f T.theory.fields.vacuum).1 = 0) →
    ∃ k m : ℕ,
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.H4 := by
  intro h1 h2 h3 h4 g hn hs hT
  obtain ⟨C, hr, o, ho, T, hp, hc, hw, hG⟩ := h1 g hn hs hT
  exact ⟨C, hr, o, ho, T, hp, hc, hw, h4 g C o T hn hs hr ho hp hc hw hG
    (h3 g C o T hn hs hr ho hp hc hw hG (h2 g C o T hn hs hr ho hp hc hw hG))⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2
