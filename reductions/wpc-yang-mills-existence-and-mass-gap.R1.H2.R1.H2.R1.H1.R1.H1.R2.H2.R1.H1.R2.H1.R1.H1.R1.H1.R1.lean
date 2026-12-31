import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1
-- Credit: @vince-gonzalez

/-!
# The continuation of the Wightman functions in three steps

The step asks for tempered continuations of the vacuum expectation values with symmetric smooth
values at Euclidean points. Everything here is about one Wightman theory; the lattice and the
stored correlations play no role.

H1 (open, classical): from a joint seminorm bound and the spectrum condition, the vacuum
expectation values are boundary values of functions in the ordered tube with tempered growth.
The labels must be a union of countably many finite dimensional spaces: multiplying a field by
plane waves gives a theory with more labels, whose continuations grow exponentially.

H2 (open, the theorem of Bargmann, Hall and Wightman with locality): covariance and locality
extend the values of these functions at imaginary times to symmetric functions which are smooth
at separated points. By the same condition on the labels, and since the fields are faithful, the
Lorentz group acts on each label in a finite dimensional space.

H3: the joint seminorm bound. The fields are only assumed continuous in each test separately.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter SchwartzMap ContDiff Metric
open scoped Topology InnerProductSpace

noncomputable section

/-- Tempered continuation to the ordered tube. -/
def H1 : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms → T.fields.Faithful →
    (∃ V : ℕ → Submodule ℂ L.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d) →
    (∀ n (l : Fin n → L.carrier), ∃ (A : ℝ) (j : ℕ), ∀ f : Fin n → YangMills.TestFunction,
      ‖T.fields.vacuumExpectation l f‖ ≤
        A * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i)) →
    ∃ G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ,
    (∀ n (l : Fin n → L.carrier) (X : Fin n → Space),
      DifferentiableOn ℂ (fun z => G n l z X) (Hierarchy.orderedTube n)) ∧
    (∀ n (l : Fin n → L.carrier), ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
        ‖G n l z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) ∧
    (∀ n (l : Fin n → L.carrier) (height : Fin n → ℝ), StrictMono height →
      ∀ tests : Fin n → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points n, G n l (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.fields.vacuumExpectation l tests)))

/-- Symmetric smooth values at separated Euclidean points. -/
def H2 : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms → T.fields.Faithful →
    (∃ V : ℕ → Submodule ℂ L.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d) →
    ∀ G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ,
    (∀ n (l : Fin n → L.carrier) (X : Fin n → Space),
      DifferentiableOn ℂ (fun z => G n l z X) (Hierarchy.orderedTube n)) →
    (∀ n (l : Fin n → L.carrier), ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
        ‖G n l z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    (∀ n (l : Fin n → L.carrier) (height : Fin n → ℝ), StrictMono height →
      ∀ tests : Fin n → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points n, G n l (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.fields.vacuumExpectation l tests))) →
    ∃ S : ∀ n, (Fin n → L.carrier) → Points n → ℂ,
      (∀ n (l : Fin n → L.carrier) (x : Points n), StrictMono (fun i => time (x i)) →
        G n l (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x) = S n l x) ∧
      (∀ n (l : Fin n → L.carrier), ∀ x ∈ WilsonFamily.separated n, ∀ π : Equiv.Perm (Fin n),
        S n (l ∘ π) (WithLp.toLp 2 (x.ofLp ∘ π)) = S n l x) ∧
      ∀ n (l : Fin n → L.carrier), ContDiffOn ℝ ∞ (S n l) (WilsonFamily.separated n)

/-- A joint seminorm bound for the vacuum expectation values. -/
def H3 : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms →
    ∀ n (l : Fin n → L.carrier), ∃ (A : ℝ) (j : ℕ), ∀ f : Fin n → YangMills.TestFunction,
      ‖T.fields.vacuumExpectation l f‖ ≤
        A * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i)

theorem main : H1 → H2 → H3 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 g C T hR
  have hV : ∃ V : ℕ → Submodule ℂ T.labels.carrier,
      (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d :=
    ⟨fun d => LinearMap.range (T.toLabel d), fun d => inferInstance, fun l => by
      obtain ⟨a, rfl⟩ := hR.covers l
      exact ⟨a.1, a.2, rfl⟩⟩
  obtain ⟨G, ha, hg, hb⟩ := h1 T.H T.labels T.theory hR.wightman hR.faithful hV
    (h3 T.H T.labels T.theory hR.wightman)
  obtain ⟨S, hr, hs, hc⟩ := h2 T.H T.labels T.theory hR.wightman hR.faithful hV G ha hg hb
  let q : ∀ n, (Fin n → T.Tag) → Fin n → T.labels.carrier := fun n v i => T.toLabel (v i).1 (v i).2
  refine ⟨fun n v => S n (q n v), fun n v => G n (q n v), ?_, fun n v => hg n (q n v)⟩
  exact
    { wightman := hR.wightman
      faithful := hR.faithful
      injective := hR.injective
      acts := hR.acts
      covers := hR.covers
      represents := hR.represents
      normalized := hR.normalized
      fullSupport := hR.fullSupport
      permutation := fun _ {n} a x hx π => hs n (q n a) x hx π
      smooth := fun _ {n} a => hc n (q n a)
      characterContinuity := fun _ _ _ => continuous_const
      mixture := fun {n} a x _ => by
        haveI := hR.normalized
        change (∫ _, S n (q n a) x ∂T.phaseMeasure) = S n (q n a) x
        rw [integral_const, probReal_univ, one_smul]
      analytic := fun {n} v X => ha n (q n v) X
      root := fun {n} v x h => hr n (q n v) x h
      boundary := fun {n} v height h tests => hb n (q n v) height h tests }

end

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1
