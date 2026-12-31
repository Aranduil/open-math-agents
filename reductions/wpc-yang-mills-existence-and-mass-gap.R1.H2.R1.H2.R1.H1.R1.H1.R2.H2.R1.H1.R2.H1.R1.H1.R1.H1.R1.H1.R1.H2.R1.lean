import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @vince-gonzalez

/-!
# The Fourier-Laplace transform of a multilinear form in the tests

The step is pure analysis: a multilinear form in the tests with a joint seminorm bound and with
momenta in the forward cone is the boundary value of a tempered analytic function.

H1 (open, classical): the products of tests in the single variables span a dense space of tests.

H2 (open, the kernel theorem): a form with a joint seminorm bound is given on products by a
tempered distribution in all variables.

H3 (open, classical): the Fourier-Laplace transform of a tempered distribution whose partial sums
of momenta lie in the forward cone, with total momentum zero.

H4: the support condition passes from products to all tests. A tempered distribution grows at most
like a power under translations, so both sides are continuous in the test.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter SchwartzMap ContDiff Metric
open scoped Topology InnerProductSpace

noncomputable section

/-- Products of tests in the single variables span a dense space. -/
def H1 : Prop :=
  ∀ n : ℕ, Dense (Submodule.span ℂ {F : 𝓢(Points n, ℂ) | ∃ f : Fin n → YangMills.TestFunction,
      ∀ x, F x = Hierarchy.tensorTest f x} : Set 𝓢(Points n, ℂ))

/-- The kernel theorem for tempered distributions. -/
def H2 : Prop :=
  ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ),
    (∃ (A : ℝ) (j : ℕ), ∀ f : Fin n → YangMills.TestFunction,
      ‖B f‖ ≤ A * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i)) →
    ∃ Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ,
    ∀ f : Fin n → YangMills.TestFunction, ∃ F : 𝓢(Points n, ℂ),
      (∀ x, F x = Hierarchy.tensorTest f x) ∧ Λ F = B f

/-- Fourier-Laplace transform of a tempered distribution supported in the cone. -/
def H3 : Prop :=
  ∀ (n : ℕ) (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ),
    (∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ F : 𝓢(Points n, ℂ),
        ∫ a, h a * Λ (compSubConstCLM ℂ (WithLp.toLp 2 fun i => if k ≤ i then a else 0) F) = 0) →
    ∃ G : (Fin n → ℂ) → (Fin n → Space) → ℂ,
      (∀ X, DifferentiableOn ℂ (fun z => G z X) (Hierarchy.orderedTube n)) ∧
      (∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
        (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
          ‖G z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) ∧
      ∀ height : Fin n → ℝ, StrictMono height → ∀ F : 𝓢(Points n, ℂ),
        Tendsto (fun r => ∫ x : Points n, G (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * F x) (𝓝[>] 0) (𝓝 (Λ F))

/-- The support condition passes from products to all tests. -/
def H4 : Prop :=
  ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ) (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ),
    Dense (Submodule.span ℂ {F : 𝓢(Points n, ℂ) | ∃ f : Fin n → YangMills.TestFunction,
      ∀ x, F x = Hierarchy.tensorTest f x} : Set 𝓢(Points n, ℂ)) →
    (∀ f : Fin n → YangMills.TestFunction, ∃ F : 𝓢(Points n, ℂ),
      (∀ x, F x = Hierarchy.tensorTest f x) ∧ Λ F = B f) →
    (∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ f : Fin n → YangMills.TestFunction,
        ∫ a, h a * B (fun i => if k ≤ i then compSubConstCLM ℂ a (f i) else f i) = 0) →
    ∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ F : 𝓢(Points n, ℂ),
        ∫ a, h a * Λ (compSubConstCLM ℂ (WithLp.toLp 2 fun i => if k ≤ i then a else 0) F) = 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n B hB hs
  obtain ⟨Λ, hΛ⟩ := h2 n B hB
  obtain ⟨G, ha, hg, hb⟩ := h3 n Λ (h4 n B Λ (h1 n) hΛ hs)
  refine ⟨G, ha, hg, fun height hh tests => ?_⟩
  obtain ⟨F, hF, hF1⟩ := hΛ tests
  rw [← hF1]
  refine (hb height hh F).congr fun r => ?_
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hF])

end

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
