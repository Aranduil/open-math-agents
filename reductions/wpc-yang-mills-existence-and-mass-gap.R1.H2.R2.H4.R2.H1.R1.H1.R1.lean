import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H1.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H1.R1.H1
-- Credit: @vince-gonzalez

/-!
# Locally bounded continuations from locally integrable ones

The step asks for a hierarchy whose stored continuations are bounded on bounded sets, as long as the
gaps of the imaginary times stay away from zero. This split asks only that they are locally integrable
in the times and the positions together. The boundary values of the problem are limits of integrals
of the continuations, and local integrability makes these integrals converge for tests with compact
support.

H1 (open): if there is a hierarchy with the required properties, then there is one whose stored
continuations are locally integrable on the ordered tube times the space of positions.

H2: in every hierarchy such continuations are bounded on these sets. The mean value property over
balls turns the integral into a bound that is integrable in the positions. So the continuation,
smeared in the positions, is determined by its boundary values, and it is the tempered continuation
of the Wightman functions.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory

/-- There is a hierarchy with locally integrable continuations. -/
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
        ∀ n (v : Fin n → T.Tag),
          LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => T.continuation v p.1 p.2)
            (Hierarchy.orderedTube n ×ˢ univ)

/-- Locally integrable continuations are locally bounded. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order →
    (∀ n (v : Fin n → T.Tag),
      LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => T.continuation v p.1 p.2)
        (Hierarchy.orderedTube n ×ˢ univ)) →
    ∀ n (v : Fin n → T.Tag), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ R : ℝ, ∃ M : ℝ, ∀ z : Fin n → ℂ,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ‖z‖ ≤ R → ∀ X, ‖X‖ ≤ R →
        ‖T.continuation v z X‖ ≤ M

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1.H1 := by
  intro h1 h2 g hn hs hT
  obtain ⟨C, hr, o, ho, T, hp, hc, hw, hb⟩ := h1 g hn hs hT
  exact ⟨C, hr, o, ho, T, hp, hc, hw, h2 g C o T hp hb⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1_H1_R1
