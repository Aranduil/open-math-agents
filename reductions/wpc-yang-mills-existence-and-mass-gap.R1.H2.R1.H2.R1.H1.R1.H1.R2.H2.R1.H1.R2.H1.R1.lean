import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1
-- Credit: @vince-gonzalez

/-!
# The Ward identity from a conserved current and a limit of windows

The step asks for a field of dimension 4 whose charge moves the points of every product of
fields, for every admissible window. This split asks for less.

H1 (open): four fields of dimension 4 form a current that is conserved inside vacuum expectation
values, the adjoint of its time component has a gap, and for each product of fields the Ward
identity holds in the limit along some sequence of admissible windows with one time profile. The
sequence may depend on the product.

H2 (a statement about every Wightman theory): for a conserved current, the limit identity gives
the exact identity for all admissible windows. Two windows differ by a divergence
and by terms at spacelike distance from the product.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter SchwartzMap ContDiff
open scoped Topology InnerProductSpace

noncomputable section

/-- A conserved current of dimension 4 obeys the Ward identity in a limit of windows. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (o : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono o →
    T.Properties o → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∃ k : ℕ, ∀ (v : T.Field 4) f,
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
        (T.theory.fields.field (T.toLabel 4 v) f T.theory.fields.vacuum).1 = 0) →
    let F := T.theory.fields
    let W := fun (v : List (T.labels.carrier × YangMills.TestFunction))
      (ψ : F.domain) => v.foldr (fun a φ => F.field a.1 a.2 φ) ψ
    let I := fun ψ : F.domain => inner ℂ F.vacuum.1 ψ.1
    let K := fun v : List (T.labels.carrier × YangMills.TestFunction) =>
      ∀ a ∈ v, HasCompactSupport (a.2 : Spacetime → ℂ)
    ∃ J : Axis → T.Field 4,
      let l := fun a => T.toLabel 4 (J a)
      (∃ k : ℕ, ∀ f,
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
          (F.field (T.theory.adjointLabel (l 3)) f F.vacuum).1 = 0) ∧
      (∀ u w, K (u ++ w) → ∀ p : YangMills.TestFunction, HasCompactSupport (p : Spacetime → ℂ) →
        ∑ a : Axis, I (W u (F.field (l a) (LineDeriv.lineDerivOp
          (EuclideanSpace.single a 1 : Spacetime) p) (W w F.vacuum))) = 0) ∧
      ∀ u w, K (u ++ w) →
        ∃ (h : ℕ → YangMills.TestFunction) (g : ℝ → ℝ) (χ : ℕ → Space → ℝ) (d : ℂ),
          (∀ n, (∀ x, h n x = ((g (time x) * χ n (spatial x) : ℝ) : ℂ)) ∧
          ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
          ∫ s, g s = 1 ∧
          (∀ s ∈ tsupport g, ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ∀ y,
            ‖y - spatial z‖ < |s - time z| + 1 → χ n y = 1)) ∧
          Tendsto (fun n => I (W u (F.field (l 3) (h n) (W w F.vacuum))) - I (W u (W w (F.field (l 3) (h n) F.vacuum)))) atTop (𝓝 d) ∧
          HasDerivAt (fun r : ℝ => I (W u (W (w.map fun a => (a.1,
              compSubConstCLM ℂ (EuclideanSpace.single (0 : Axis) r) a.2)) F.vacuum))) d 0

/-- For a conserved current the limit identity holds exactly for every window. -/
def H2 : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms →
    ∀ l : Axis → L.carrier,
    let F := T.fields
    let W := fun (v : List (L.carrier × YangMills.TestFunction))
      (ψ : F.domain) => v.foldr (fun a φ => F.field a.1 a.2 φ) ψ
    let I := fun ψ : F.domain => inner ℂ F.vacuum.1 ψ.1
    let K := fun v : List (L.carrier × YangMills.TestFunction) =>
      ∀ a ∈ v, HasCompactSupport (a.2 : Spacetime → ℂ)
    let D := fun (u w : List (L.carrier × YangMills.TestFunction)) (h : YangMills.TestFunction) =>
      HasDerivAt (fun r : ℝ => I (W u (W (w.map fun a => (a.1,
          SchwartzMap.compSubConstCLM ℂ (EuclideanSpace.single (0 : Axis) r) a.2)) F.vacuum)))
        (I (W u (F.field (l 3) h (W w F.vacuum))) - I (W u (W w (F.field (l 3) h F.vacuum)))) 0
    let A := fun (w : List (L.carrier × YangMills.TestFunction)) (h : YangMills.TestFunction)
        (g : ℝ → ℝ) (χ : Space → ℝ) =>
      (∀ x, h x = ((g (time x) * χ (spatial x) : ℝ) : ℂ)) ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∫ s, g s = 1 ∧
      (∀ s ∈ tsupport g, ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ∀ y : Space,
        ‖y - spatial z‖ < |s - time z| + 1 → χ y = 1)
    (∀ u w, K (u ++ w) → ∀ p : YangMills.TestFunction, HasCompactSupport (p : Spacetime → ℂ) →
      ∑ a : Axis, I (W u (F.field (l a) (LineDeriv.lineDerivOp
        (EuclideanSpace.single a 1 : Spacetime) p) (W w F.vacuum))) = 0) →
    (∀ u w, K (u ++ w) → ∃ (h : ℕ → YangMills.TestFunction) (g : ℝ → ℝ) (χ : ℕ → Space → ℝ)
      (d : ℂ), (∀ n, A w (h n) g (χ n)) ∧
      Tendsto (fun n => I (W u (F.field (l 3) (h n) (W w F.vacuum))) - I (W u (W w (F.field (l 3) (h n) F.vacuum)))) atTop (𝓝 d) ∧
      HasDerivAt (fun r : ℝ => I (W u (W (w.map fun a => (a.1,
          SchwartzMap.compSubConstCLM ℂ (EuclideanSpace.single (0 : Axis) r) a.2)) F.vacuum))) d 0) →
    ∀ u w h g χ, K (u ++ w) → A w h g χ → D u w h

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2.H1 := by
  intro h1 h2 g C order T hn hg hreg hord hp hcurv hstress hgap
  obtain ⟨J, hJ, hcons, hone⟩ := h1 g C order T hn hg hreg hord hp hcurv hstress hgap
  have h3 := h2 T.H T.labels T.theory hp.reconstruction.wightman (fun a => T.toLabel 4 (J a))
    hcons hone
  exact ⟨J 3, hJ, fun u w h g χ huw a1 a2 a3 a4 a5 a6 a7 =>
    h3 u w h g χ huw ⟨a1, a2, a3, a4, a5, a6, a7⟩⟩

end

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1
