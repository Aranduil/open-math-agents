import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1
-- Credit: @vince-gonzalez

/-!
# Spatial decay from a local momentum charge

The step asks for one rate of spatial decay for all fields, given a gap for the fields of
dimension 4, where the stress tensor lives. This split isolates what is needed from the stress
tensor as one operator identity on the vacuum.

H1 says that translations do not mix the field labels.
H2 says that some density `θ`, gapped together with its adjoint, is a local momentum charge:
smeared over a window equal to one on everything that can causally influence a field, its
commutator with the field generates translations along the first axis.
H3 is the clustering estimate: H1 and H2 give the common rate of spatial decay. The intended
argument applies the charge around one of two distant fields. The commutator is then constant
over a time proportional to the distance, and a Gaussian average in time, together with the gap
of `θ`, makes it exponentially small.

H1 and H2 are stated for the theories of the step, H3 for every Wightman theory. The proof below only combines them.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter SchwartzMap ContDiff
open scoped Topology InnerProductSpace

noncomputable section

/-- Translations act trivially on field labels. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∃ k : ℕ, ∀ (v : T.Field 4) (f : YangMills.TestFunction),
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field (T.toLabel 4 v) f T.theory.fields.vacuum).1 = 0) →
    ∀ (x : Spacetime) (l : T.labels.carrier),
      T.theory.poincare.onLabels (T.theory.poincare.pureTranslation x) l = l

/-- A gapped density is a local momentum charge along the first axis. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∃ k : ℕ, ∀ (v : T.Field 4) (f : YangMills.TestFunction),
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field (T.toLabel 4 v) f T.theory.fields.vacuum).1 = 0) →
    ∃ θ : T.labels.carrier,
      (∃ k : ℕ, ∀ f : YangMills.TestFunction,
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
          (T.theory.fields.field θ f T.theory.fields.vacuum).1 = 0 ∧
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
          (T.theory.fields.field (T.theory.adjointLabel θ) f T.theory.fields.vacuum).1 = 0) ∧
      ∀ (l : T.labels.carrier) (f h : YangMills.TestFunction) (g : ℝ → ℝ) (χ : Space → ℝ),
        HasCompactSupport (f : Spacetime → ℂ) →
        (∀ x, h x = ((g (time x) * χ (spatial x) : ℝ) : ℂ)) →
        ContDiff ℝ ∞ g → HasCompactSupport g → ContDiff ℝ ∞ χ → HasCompactSupport χ →
        ∫ s, g s = 1 →
        (∀ s ∈ tsupport g, ∀ z ∈ tsupport (f : Spacetime → ℂ), ∀ y : Space,
          ‖y - spatial z‖ < |s - time z| + 1 → χ y = 1) →
        HasDerivAt (fun r : ℝ => T.theory.translations.operator
            (EuclideanSpace.single (0 : Axis) r)
            (T.theory.fields.field l f T.theory.fields.vacuum).1)
          ((T.theory.fields.field θ h (T.theory.fields.field l f T.theory.fields.vacuum)).1 -
            (T.theory.fields.field l f (T.theory.fields.field θ h T.theory.fields.vacuum)).1) 0

/-- A gapped local momentum charge gives one rate of spatial decay for all fields. -/
def H3 : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms →
    (∀ (x : Spacetime) (l : L.carrier),
      T.poincare.onLabels (T.poincare.pureTranslation x) l = l) →
    (∃ θ : L.carrier,
      (∃ k : ℕ, ∀ f : YangMills.TestFunction,
        T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
          (T.fields.field θ f T.fields.vacuum).1 = 0 ∧
        T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
          (T.fields.field (T.adjointLabel θ) f T.fields.vacuum).1 = 0) ∧
      ∀ (l : L.carrier) (f h : YangMills.TestFunction) (g : ℝ → ℝ) (χ : Space → ℝ),
        HasCompactSupport (f : Spacetime → ℂ) →
        (∀ x, h x = ((g (time x) * χ (spatial x) : ℝ) : ℂ)) →
        ContDiff ℝ ∞ g → HasCompactSupport g → ContDiff ℝ ∞ χ → HasCompactSupport χ →
        ∫ s, g s = 1 →
        (∀ s ∈ tsupport g, ∀ z ∈ tsupport (f : Spacetime → ℂ), ∀ y : Space,
          ‖y - spatial z‖ < |s - time z| + 1 → χ y = 1) →
        HasDerivAt (fun r : ℝ => T.translations.operator
            (EuclideanSpace.single (0 : Axis) r)
            (T.fields.field l f T.fields.vacuum).1)
          ((T.fields.field θ h (T.fields.field l f T.fields.vacuum)).1 -
            (T.fields.field l f (T.fields.field θ h T.fields.vacuum)).1) 0) →
    ∃ c : ℝ, 0 < c ∧ ∀ (l : L.carrier) (f : YangMills.TestFunction),
      HasCompactSupport (f : Spacetime → ℂ) →
      let u := (T.fields.field l f T.fields.vacuum).1
      ∃ A : ℝ, ∀ R : ℝ,
        ‖inner ℂ u (T.translations.operator (EuclideanSpace.single (0 : Axis) R) u) -
          inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u‖ ≤
            A * Real.exp (-(c * |R|))

theorem main : H1 → H2 → H3 →
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 h3 g C order T hn hg hreg hord hp hcurv hstress hgap
  exact h3 T.H T.labels T.theory hp.reconstruction.wightman
    (h1 g C order T hn hg hreg hord hp hcurv hstress hgap)
    (h2 g C order T hn hg hreg hord hp hcurv hstress hgap)

end

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1
