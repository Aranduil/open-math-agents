import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R1.H1
-- Credit: @vince-gonzalez

/-!
# The gap of the stress tensor from the decay of its two-point functions

The step asks that some stress tensor makes states with no energy in a band above zero. This split
asks for an estimate of its Euclidean two-point functions instead.

H1 (open): some stress tensor of the hierarchy, with the symmetry, the trace and the Ward identity of
the problem, is not changed as a label by translations in time, and its two-point functions with its
adjoint converge to constants at one exponential rate in the Euclidean time. A power of the distance
is allowed in front of the exponential. The estimate is asked only for the selected character, with
the first point at time zero and the second at time at least one.

H2: such a decay gives one gap for the states made by the components of the stress tensor. The
continuation of the two-point function, smeared in the positions, is the Laplace transform of the
energy distribution of such a state.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory

/-- Some stress tensor has two-point functions which decay exponentially in Euclidean time. -/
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
      (∀ (t : ℝ) (a b : Axis),
        T.theory.poincare.onLabels
          (T.theory.poincare.pureTranslation (EuclideanSpace.single timeAxis t))
          (T.toLabel 4 (stress a b)) = T.toLabel 4 (stress a b)) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ a b : Axis, ∃ c : T.Tag,
        T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel 4 (stress a b)) ∧
        ∃ (m : ℂ) (A : ℝ) (K : ℕ), ∀ x : Points 2, time (x 0) = 0 → 1 ≤ time (x 1) →
          ‖T.correlation (some T.selected) ![c, ⟨4, stress a b⟩] x - m‖ ≤
            A * (1 + ‖x‖) ^ K * Real.exp (-(κ * time (x 1)))

/-- This decay gives a common gap for the components of the stress tensor. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∀ stress : Axis → Axis → T.Field 4,
      (∀ (t : ℝ) (a b : Axis),
        T.theory.poincare.onLabels
          (T.theory.poincare.pureTranslation (EuclideanSpace.single timeAxis t))
          (T.toLabel 4 (stress a b)) = T.toLabel 4 (stress a b)) →
      (∃ κ : ℝ, 0 < κ ∧ ∀ a b : Axis, ∃ c : T.Tag,
         T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel 4 (stress a b)) ∧
         ∃ (m : ℂ) (A : ℝ) (K : ℕ), ∀ x : Points 2, time (x 0) = 0 → 1 ≤ time (x 1) →
           ‖T.correlation (some T.selected) ![c, ⟨4, stress a b⟩] x - m‖ ≤
             A * (1 + ‖x‖) ^ K * Real.exp (-(κ * time (x 1)))) →
      ∃ k : ℕ, ∀ (a b : Axis) (f : YangMills.TestFunction),
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
          (T.theory.fields.field (T.toLabel 4 (stress a b)) f T.theory.fields.vacuum).1 = 0

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1.H1 := by
  intro h1 h2 g C o T hn hs hr ho hp hc hw hG
  obtain ⟨s, e, m, hS, hf, hd⟩ := h1 g C o T hn hs hr ho hp hc hw hG
  exact ⟨s, e, m, hS, h2 g C o T hn hs hr ho hp hc hG s hf hd⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1_H1_R1
