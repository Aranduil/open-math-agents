import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1
-- Credit: @vince-gonzalez

/-!
# Spatial decay from the Ward identity of one field in vacuum expectation values

The step asks for one rate of spatial decay for all fields, given a gap for the fields of
dimension 4, where the stress tensor lives. This split needs one input about one field.

H1 says that some field `θ` of dimension 4 is a momentum density along the first axis, in the
sense of vacuum expectation values. Smear `θ` over a window equal to one on everything that can
causally influence a product `w` of fields. Then, inside every vacuum expectation value, its
commutator with `w` moves the points of `w`. The adjoint of `θ` is asked to have a gap as well.
Nothing is assumed about how translations or adjoints act on the labels, of `θ` or of the others.

H2 is a statement about every Wightman theory whose labels are covered by countably many
finite-dimensional sectors: if `θ` and its adjoint have a gap and `θ` obeys the Ward identity of
H1, there is one rate of spatial decay for all fields. Its proof also shows that translations
along the axis do not mix labels on the vacuum.

The proof below takes the gap of `θ` from the hypothesis of the step, and the sectors from the
spaces of fields of each dimension.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter SchwartzMap ContDiff
open scoped Topology InnerProductSpace

noncomputable section

/-- Some field of dimension 4 is a local momentum density along the first axis. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∃ k : ℕ, ∀ (v : T.Field 4) (f : YangMills.TestFunction),
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field (T.toLabel 4 v) f T.theory.fields.vacuum).1 = 0) →
    ∃ v : T.Field 4,
      (∃ k : ℕ, ∀ f : YangMills.TestFunction,
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
          (T.theory.fields.field (T.theory.adjointLabel (T.toLabel 4 v)) f T.theory.fields.vacuum).1 = 0) ∧
      ∀ (u w : List (T.labels.carrier × YangMills.TestFunction)) (h : YangMills.TestFunction)
          (g : ℝ → ℝ) (χ : Space → ℝ),
        (∀ a ∈ u ++ w, HasCompactSupport (a.2 : Spacetime → ℂ)) →
        (∀ x, h x = ((g (time x) * χ (spatial x) : ℝ) : ℂ)) →
        ContDiff ℝ ∞ g → HasCompactSupport g → ContDiff ℝ ∞ χ → HasCompactSupport χ →
        ∫ s, g s = 1 →
        (∀ s ∈ tsupport g, ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ∀ y : Space,
          ‖y - spatial z‖ < |s - time z| + 1 → χ y = 1) →
        let Ω := T.theory.fields.vacuum
        let W := fun (v : List (T.labels.carrier × YangMills.TestFunction))
          (ψ : T.theory.fields.domain) => v.foldr (fun a φ => T.theory.fields.field a.1 a.2 φ) ψ
        HasDerivAt (fun r : ℝ => inner ℂ Ω.1 (W u (W (w.map fun a => (a.1,
            SchwartzMap.compSubConstCLM ℂ (EuclideanSpace.single (0 : Axis) r) a.2)) Ω)).1)
          (inner ℂ Ω.1 (W u (T.theory.fields.field (T.toLabel 4 v) h (W w Ω))).1 -
            inner ℂ Ω.1 (W u (W w (T.theory.fields.field (T.toLabel 4 v) h Ω))).1) 0

/-- A gapped local momentum density gives one rate of spatial decay for all fields. -/
def H2 : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms →
    (∃ V : ℕ → Submodule ℂ L.carrier, (∀ n, FiniteDimensional ℂ (V n)) ∧ ∀ l, ∃ n, l ∈ V n) →
    (∃ θ : L.carrier,
      (∃ k : ℕ, ∀ f : YangMills.TestFunction,
        T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
          (T.fields.field θ f T.fields.vacuum).1 = 0) ∧
      (∃ k : ℕ, ∀ f : YangMills.TestFunction,
        T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
          (T.fields.field (T.adjointLabel θ) f T.fields.vacuum).1 = 0) ∧
      ∀ (u w : List (L.carrier × YangMills.TestFunction)) (h : YangMills.TestFunction)
          (g : ℝ → ℝ) (χ : Space → ℝ),
        (∀ a ∈ u ++ w, HasCompactSupport (a.2 : Spacetime → ℂ)) →
        (∀ x, h x = ((g (time x) * χ (spatial x) : ℝ) : ℂ)) →
        ContDiff ℝ ∞ g → HasCompactSupport g → ContDiff ℝ ∞ χ → HasCompactSupport χ →
        ∫ s, g s = 1 →
        (∀ s ∈ tsupport g, ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ∀ y : Space,
          ‖y - spatial z‖ < |s - time z| + 1 → χ y = 1) →
        let Ω := T.fields.vacuum
        let W := fun (v : List (L.carrier × YangMills.TestFunction))
          (ψ : T.fields.domain) => v.foldr (fun a φ => T.fields.field a.1 a.2 φ) ψ
        HasDerivAt (fun r : ℝ => inner ℂ Ω.1 (W u (W (w.map fun a => (a.1,
            SchwartzMap.compSubConstCLM ℂ (EuclideanSpace.single (0 : Axis) r) a.2)) Ω)).1)
          (inner ℂ Ω.1 (W u (T.fields.field θ h (W w Ω))).1 -
            inner ℂ Ω.1 (W u (W w (T.fields.field θ h Ω))).1) 0) →
    ∃ c : ℝ, 0 < c ∧ ∀ (l : L.carrier) (f : YangMills.TestFunction),
      HasCompactSupport (f : Spacetime → ℂ) →
      let u := (T.fields.field l f T.fields.vacuum).1
      ∃ A : ℝ, ∀ R : ℝ,
        ‖inner ℂ u (T.translations.operator (EuclideanSpace.single (0 : Axis) R) u) -
          inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u‖ ≤
            A * Real.exp (-(c * |R|))

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 g C order T hn hg hreg hord hp hcurv hstress hgap
  obtain ⟨v, hv⟩ := h1 g C order T hn hg hreg hord hp hcurv hstress hgap
  obtain ⟨k, hk⟩ := hgap
  refine h2 T.H T.labels T.theory hp.reconstruction.wightman
    ⟨fun d => LinearMap.range (T.toLabel d), fun d => inferInstance, fun l => ?_⟩
    ⟨T.toLabel 4 v, ⟨k, hk v⟩, hv⟩
  obtain ⟨a, ha⟩ := hp.reconstruction.covers l
  exact ⟨a.1, a.2, ha⟩

end

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2
