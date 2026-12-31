import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1
-- Credit: @vince-gonzalez

/-!
# Tempered continuation from the support of the momenta

The step asks for tempered continuations of the vacuum expectation values from a joint seminorm
bound. The field theory is separated from the analysis.

H1 (open, algebra): translations act on every label by polynomials. The labels are a union of
finite dimensional spaces, on which the Poincaré group acts, and there translations are unipotent.

H2 (open, analysis; no field theory): a multilinear form in the tests with a joint seminorm bound
extends to a tempered distribution. When the total momentum of the factors from `k` on lies in the
forward cone, and is zero for `k = 0`, its Fourier-Laplace transform is analytic and tempered in the
ordered tube, with the form as boundary value. The support is expressed by tests `h`, whose Fourier
transform vanishes near the allowed set, integrated against a common translation of these factors.

H3: the vacuum expectation values have this support, by positivity of the energy and covariance.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter SchwartzMap ContDiff Metric
open scoped Topology InnerProductSpace

noncomputable section

/-- Translations act on labels by polynomials. -/
def H1 : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms → T.fields.Faithful →
    (∃ V : ℕ → Submodule ℂ L.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d) →
    ∀ l : L.carrier, ∃ (m : ℕ) (c : Fin m → MvPolynomial Axis ℂ) (e : Fin m → L.carrier),
      ∀ a : Spacetime, T.poincare.onLabels (T.poincare.pureTranslation a) l =
        ∑ j, MvPolynomial.eval (fun i => (a i : ℂ)) (c j) • e j

/-- Fourier-Laplace transform of a multilinear form with support in the forward cone. -/
def H2 : Prop :=
  ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ),
    (∃ (A : ℝ) (j : ℕ), ∀ f : Fin n → YangMills.TestFunction,
      ‖B f‖ ≤ A * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i)) →
    (∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ f : Fin n → YangMills.TestFunction,
        ∫ a, h a * B (fun i => if k ≤ i then compSubConstCLM ℂ a (f i) else f i) = 0) →
    ∃ G : (Fin n → ℂ) → (Fin n → Space) → ℂ,
      (∀ X, DifferentiableOn ℂ (fun z => G z X) (Hierarchy.orderedTube n)) ∧
      (∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
        (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
          ‖G z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) ∧
      ∀ height : Fin n → ℝ, StrictMono height → ∀ tests : Fin n → YangMills.TestFunction,
        Tendsto (fun r => ∫ x : Points n, G (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (B tests))

/-- The momentum support of the vacuum expectation values. -/
def H3 : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms →
    (∀ l : L.carrier, ∃ (m : ℕ) (c : Fin m → MvPolynomial Axis ℂ) (e : Fin m → L.carrier),
      ∀ a : Spacetime, T.poincare.onLabels (T.poincare.pureTranslation a) l =
        ∑ j, MvPolynomial.eval (fun i => (a i : ℂ)) (c j) • e j) →
    ∀ (n : ℕ) (l : Fin n → L.carrier), ∃ B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ,
    (∀ f, B f = T.fields.vacuumExpectation l f) ∧
    (∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ f : Fin n → YangMills.TestFunction,
        ∫ a, h a * B (fun i => if k ≤ i then compSubConstCLM ℂ a (f i) else f i) = 0)

theorem main : H1 → H2 → H3 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 H L T hT hF hV hb
  choose B hB hs using h3 H L T hT (h1 H L T hT hF hV)
  choose G ha hg hc using fun (n : ℕ) (l : Fin n → L.carrier) => h2 n (B n l) (by
    obtain ⟨A, j, h⟩ := hb n l
    exact ⟨A, j, fun f => by rw [hB]; exact h f⟩) (hs n l)
  refine ⟨G, ha, hg, fun n l height h tests => ?_⟩
  rw [← hB]
  exact hc n l height h tests

end

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
