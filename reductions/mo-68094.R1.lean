import OMAStatements.S_mo_68094

-- Reduction mo-68094.R1 of the existence of a Ricci-flat metric on a sphere
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_68094_R1

open OMA.S_mo_68094 Bundle Manifold Set
open scoped BigOperators ContDiff Manifold

/-- A sphere metric has local Euclidean realizations with vanishing Ricci trace. -/
def H1 : Prop :=
  ∃ (n : ℕ) (g : ContMDiffRiemannianMetric (𝓘(ℝ, Space n)) ∞ (Space n)
      (fun x : Sphere n => TangentSpace (𝓘(ℝ, Space n)) x)), 4 < n ∧
    ∀ x : Sphere n, let chart := chartAt (Space n) x
      ∃ (e : ℕ) (F : Space n → Space e) (U : Set (Space n)),
        IsOpen U ∧ chart x ∈ U ∧ U ⊆ chart.target ∧ ContDiffOn ℝ ∞ F U ∧
        (∀ z ∈ U, ∀ u v : Space n,
          let dChart := mfderiv (𝓘(ℝ, Space n)) (𝓘(ℝ, Space n))
            (fun w : Space n => chart.symm w) z
          inner ℝ (fderiv ℝ F z u) (fderiv ℝ F z v) =
            g.inner (chart.symm z) (dChart u) (dChart v)) ∧
        ∀ frame : Fin n → Space n,
          Orthonormal ℝ (fun i => fderiv ℝ F (chart x) (frame i)) →
          ∀ u : Space n, let B := secondFundamentalForm F (chart x)
            (∑ i : Fin n, (inner ℝ (B (frame i) (frame i)) (B u u) - ‖B (frame i) u‖ ^ 2)) = 0

/-- Smooth Nash embedding, expressed by the first fundamental forms in sphere charts. -/
def H2 : Prop :=
  ∀ (n : ℕ) (g : ContMDiffRiemannianMetric (𝓘(ℝ, Space n)) ∞ (Space n)
      (fun x : Sphere n => TangentSpace (𝓘(ℝ, Space n)) x)),
    ∃ (e : ℕ) (embed : Sphere n → Space e),
      IsSmoothEmbedding (𝓘(ℝ, Space n)) (𝓘(ℝ, Space e)) ∞ embed ∧
      ∀ x : Sphere n, let chart := chartAt (Space n) x
        let G := embed ∘ chart.symm
        ∃ U : Set (Space n),
          IsOpen U ∧ chart x ∈ U ∧ U ⊆ chart.target ∧
          ContDiffOn ℝ ∞ G U ∧
          ∀ z ∈ U, ∀ u v : Space n,
            let dChart := mfderiv (𝓘(ℝ, Space n)) (𝓘(ℝ, Space n))
              (fun w : Space n => chart.symm w) z
            inner ℝ (fderiv ℝ G z u) (fderiv ℝ G z v) =
              g.inner (chart.symm z) (dChart u) (dChart v)

/-- The traced Gauss expression of an immersion depends only on its local first form. -/
def H3 : Prop :=
  ∀ {n e₁ e₂ : ℕ} {F : Space n → Space e₁} {G : Space n → Space e₂}
    {W : Set (Space n)} {z : Space n},
    IsOpen W → z ∈ W → ContDiffOn ℝ ∞ F W → ContDiffOn ℝ ∞ G W →
    (∀ w ∈ W, ∀ u v : Space n,
      inner ℝ (fderiv ℝ F w u) (fderiv ℝ F w v) =
        inner ℝ (fderiv ℝ G w u) (fderiv ℝ G w v)) →
    ∀ frame : Fin n → Space n, Orthonormal ℝ (fun i => fderiv ℝ G z (frame i)) →
    ∀ u : Space n,
      let B₁ := secondFundamentalForm F z
      let B₂ := secondFundamentalForm G z
      (∑ i : Fin n, (inner ℝ (B₁ (frame i) (frame i)) (B₁ u u) - ‖B₁ (frame i) u‖ ^ 2)) =
        ∑ i : Fin n, (inner ℝ (B₂ (frame i) (frame i)) (B₂ u u) - ‖B₂ (frame i) u‖ ^ 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_68094.main := by
  intro hLocal hNash hGauss
  obtain ⟨n, g, hn, hLocal⟩ := hLocal
  obtain ⟨e, embed, hembed, hGlobal⟩ := hNash n g
  refine ⟨n, e, embed, hn, hembed, ?_⟩
  intro x
  dsimp only
  intro frame hframe u
  let chart := chartAt (Space n) x
  let G : Space n → Space e := embed ∘ chart.symm
  change Orthonormal ℝ (fun i => fderiv ℝ G (chart x) (frame i)) at hframe
  obtain ⟨_, F, U, hU, hxU, _, hF, hFmetric, hRic⟩ := hLocal x
  obtain ⟨V, hV, hxV, _, hG, hGmetric⟩ := hGlobal x
  have hEqual : ∀ w ∈ U ∩ V, ∀ a b : Space n,
      inner ℝ (fderiv ℝ F w a) (fderiv ℝ F w b) =
        inner ℝ (fderiv ℝ G w a) (fderiv ℝ G w b) := by
    intro w hw a b
    exact (hFmetric w hw.1 a b).trans (hGmetric w hw.2 a b).symm
  have hLocalFrame : Orthonormal ℝ (fun i => fderiv ℝ F (chart x) (frame i)) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    exact (hEqual (chart x) ⟨hxU, hxV⟩ (frame i) (frame j)).trans
      (orthonormal_iff_ite.mp hframe i j)
  have hTrace := hGauss (hU.inter hV) ⟨hxU, hxV⟩ (hF.mono inter_subset_left)
    (hG.mono inter_subset_right) hEqual frame hframe u
  exact hTrace.symm.trans (hRic frame hLocalFrame u)

end OMA.R_mo_68094_R1
