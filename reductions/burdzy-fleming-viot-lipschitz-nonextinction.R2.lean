import OMAStatements.S_burdzy_fleming_viot_lipschitz_nonextinction

/-!
Reduction R2 for `burdzy-fleming-viot-lipschitz-nonextinction`.

Splits the Fleming-Viot non-extinction conjecture by ambient dimension `d + 1`:
* `H1`: one-dimensional domains (`d = 0`);
* `H2`: higher-dimensional domains (`1 ≤ d`, dimension at least `2`).
-/

namespace OMA.R_burdzy_fleming_viot_lipschitz_nonextinction_R2

open MeasureTheory ProbabilityTheory Filter OMA.S_burdzy_fleming_viot_lipschitz_nonextinction
open scoped NNReal ENNReal BigOperators

/-- Non-extinction of the Fleming-Viot process in 1D bounded open intervals (`d = 0`). -/
def H1 : Prop :=
  ∀ (k : ℕ) (D : Set (Space 1)), IsOpen D → IsConnected D →
    Bornology.IsBounded D → HasLipschitzBoundary D →
    ∀ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
      ∀ (x : Fin (k + 2) → Space 1)
        (B : ℕ → Fin (k + 2) → ℝ≥0 → Ω → Space 1)
        (R : ℕ → Ω → Fin (k + 1))
        (X : ℕ → Ω → Fin (k + 2) → Space 1)
        (T : ℕ → Ω → ℝ≥0),
        (∀ j i c, IsBrownianReal (fun t ω => B j i t ω c) μ) →
        iIndepFun (fun (j : ℕ × Fin (k + 2) × Fin 1) ω t =>
          B j.1 j.2.1 t ω j.2.2) μ →
        (∀ j, Measurable (R j)) → iIndepFun R μ →
        (∀ j i, μ {ω | R j ω = i} = 1 / ((k : ℝ≥0∞) + 1)) →
        IndepFun (fun ω j i t => B j i t ω) (fun ω j => R j ω) μ →
        (∀ j, Measurable (T j)) →
        (∀ᵐ ω ∂μ, X 0 ω = x ∧ ∀ j,
          IsStage D (X j ω) (X (j + 1) ω) (fun i t => B j i t ω) (R j ω) (T j ω)) →
        ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, T j ω) atTop atTop

/-- Non-extinction of the Fleming-Viot process in Lipschitz domains of dimension `d + 1 ≥ 2`. -/
def H2 : Prop :=
  ∀ (d k : ℕ), 1 ≤ d → ∀ (D : Set (Space (d + 1))), IsOpen D → IsConnected D →
    Bornology.IsBounded D → HasLipschitzBoundary D →
    ∀ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
      ∀ (x : Fin (k + 2) → Space (d + 1))
        (B : ℕ → Fin (k + 2) → ℝ≥0 → Ω → Space (d + 1))
        (R : ℕ → Ω → Fin (k + 1))
        (X : ℕ → Ω → Fin (k + 2) → Space (d + 1))
        (T : ℕ → Ω → ℝ≥0),
        (∀ j i c, IsBrownianReal (fun t ω => B j i t ω c) μ) →
        iIndepFun (fun (j : ℕ × Fin (k + 2) × Fin (d + 1)) ω t =>
          B j.1 j.2.1 t ω j.2.2) μ →
        (∀ j, Measurable (R j)) → iIndepFun R μ →
        (∀ j i, μ {ω | R j ω = i} = 1 / ((k : ℝ≥0∞) + 1)) →
        IndepFun (fun ω j i t => B j i t ω) (fun ω j => R j ω) μ →
        (∀ j, Measurable (T j)) →
        (∀ᵐ ω ∂μ, X 0 ω = x ∧ ∀ j,
          IsStage D (X j ω) (X (j + 1) ω) (fun i t => B j i t ω) (R j ω) (T j ω)) →
        ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, T j ω) atTop atTop

theorem main : H1 → H2 → type_of% @OMA.S_burdzy_fleming_viot_lipschitz_nonextinction.main := by
  intro h1 h2 d k D hopen hconn hbdd hlip Ω _mΩ μ hprob x B R X T hB hBi hR hRi hRu hBR hT hstage
  by_cases hd : d = 0
  · subst hd
    exact h1 k D hopen hconn hbdd hlip Ω _mΩ μ hprob x B R X T hB hBi hR hRi hRu hBR hT hstage
  · exact h2 d k (by omega) D hopen hconn hbdd hlip Ω _mΩ μ hprob x B R X T hB hBi hR hRi hRu hBR hT hstage

end OMA.R_burdzy_fleming_viot_lipschitz_nonextinction_R2
