import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2
-- Credit: @vince-gonzalez

/-!
# The gap in dimension 4 from the gap of the stress tensor

The step asks for one gap above the vacuum for the states made by all fields of dimension 4. This
split keeps only the stress tensor. Its components make the states of the energy and momentum
densities, and its charges generate the translations of every other field.

H1 (open): some stress tensor of the hierarchy, with the symmetry, the trace and the Ward identity of
the problem, makes states with one common gap above the vacuum. This is a special case of the step,
since the components of a stress tensor are fields of dimension 4.

H2: if a stress tensor has such a gap, then all fields of dimension 4 have a common gap. The charge
that comes from a stress tensor with a gap generates translations and gives one rate of spatial decay
for all products of fields.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory

/-- Some stress tensor has a gap. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∃ (stress : Axis → Axis → T.Field 4) (unit : T.Field 4) (traceMean : ℂ),
      ((∀ a b, stress a b = stress b a) ∧
       (∀ f : YangMills.TestFunction,
         T.theory.fields.field (T.toLabel 4 unit) f = (∫ x : Spacetime, f x) • LinearMap.id) ∧
       (∑ a : Axis, stress a a) = T.centeredTrace + traceMean • unit ∧
       ∀ (phase : Option T.Character) (n : ℕ) (fields : Fin (n + 1) → T.Tag)
         (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
         ∀ (χ : Spacetime → ℝ), TranslationWindow x χ → ∀ b : Axis,
           (∀ a : Axis, Integrable (fun y : Spacetime =>
             ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y)) ∧
           -(∑ a : Axis, ∫ y : Spacetime,
             ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y) =
           fderiv ℝ (T.correlation phase fields) x (PiLp.single 2 0 (EuclideanSpace.single b 1))) ∧
      ∃ k : ℕ, ∀ (a b : Axis) (f : YangMills.TestFunction),
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
          (T.theory.fields.field (T.toLabel 4 (stress a b)) f T.theory.fields.vacuum).1 = 0

/-- A gap for a stress tensor gives a common gap for the fields of dimension 4. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∀ (stress : Axis → Axis → T.Field 4) (unit : T.Field 4) (traceMean : ℂ),
      ((∀ a b, stress a b = stress b a) ∧
       (∀ f : YangMills.TestFunction,
         T.theory.fields.field (T.toLabel 4 unit) f = (∫ x : Spacetime, f x) • LinearMap.id) ∧
       (∑ a : Axis, stress a a) = T.centeredTrace + traceMean • unit ∧
       ∀ (phase : Option T.Character) (n : ℕ) (fields : Fin (n + 1) → T.Tag)
         (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
         ∀ (χ : Spacetime → ℝ), TranslationWindow x χ → ∀ b : Axis,
           (∀ a : Axis, Integrable (fun y : Spacetime =>
             ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y)) ∧
           -(∑ a : Axis, ∫ y : Spacetime,
             ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y) =
           fderiv ℝ (T.correlation phase fields) x (PiLp.single 2 0 (EuclideanSpace.single b 1))) →
      (∃ k : ℕ, ∀ (a b : Axis) (f : YangMills.TestFunction),
         T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
           (T.theory.fields.field (T.toLabel 4 (stress a b)) f T.theory.fields.vacuum).1 = 0) →
      ∃ k : ℕ, ∀ (v : T.Field 4) (f : YangMills.TestFunction),
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
          (T.theory.fields.field (T.toLabel 4 v) f T.theory.fields.vacuum).1 = 0

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2.H2 := by
  intro h1 h2 g C o T hn hs hr ho hp hc hw hG
  obtain ⟨s, e, m, hS, hk⟩ := h1 g C o T hn hs hr ho hp hc hw hG
  exact h2 g C o T hn hs hr ho hp hc hG s e m hS hk

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1
