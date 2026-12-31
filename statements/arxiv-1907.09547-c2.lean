-- corrects: arxiv-1907.09547
import Mathlib

/-!
# Restarted stochastic model-based methods converge linearly on sharp weakly convex problems

Source: https://arxiv.org/abs/1907.09547
Credit: corrected version by @pankajarm (former edition by @unbowedgod).

Damek Davis, Dmitriy Drusvyatskiy and Vasileios Charisopoulos, Stochastic algorithms with geometric
step decay converge linearly on sharp functions (2019). The question of the paper, and of the site:
geometric step decay (halving the step size after every epoch) improves classical sublinear rates
exponentially on sharp convex problems; does it do the same for stochastic algorithms on sharp
nonconvex problems? The paper answers yes. This file states its Theorem 3.4, the linear
convergence of the restarted method RMBA (Algorithm 2 with the random output of Algorithm 1) under
Assumptions (A1) to (A5).

The setting, with the paper's symbols:
* (A1) samples are i.i.d. with law `P`; an epoch of the method draws `K + 1` samples and an output
  index uniform on `{0, ..., K}`, independently, and the epochs are independent; this is the product
  measure `epochMeasure` below, and `T` epochs carry `Measure.pi` of it;
* the problem is to minimize `f` over a closed convex set `X` in `ℝ^d`;
* (A2) a closed set `S ⊆ X` containing the minimizers of `f` on `X` with
  `f x - inf {f y | y a nearest point of S to x} ≥ μ dist(x, S)` on `X`; it is written with an
  arbitrary slack `ε' > 0`, which is the same as the infimum form;
* (A3) models `F x y z` (the paper's `f_x(y, z)`) on an open convex `U ⊇ X` with
  `E_z F x x z = f x` and `E_z [F x y z - f y] ≤ η/2 ‖y - x‖²`; the expectations are Bochner
  integrals, so the models are assumed integrable in `z`;
* (A4) `y ↦ F x y z` is convex on `U` for almost every `z`;
* (A5) on the tube `T_2`, where `T_γ = {x ∈ X | dist(x, S) ≤ γ μ / η}`, the model has a
  subgradient at `x` of norm at most `L x z` for almost every `z`, with `L x` measurable and
  `E_z L(x, z)² ≤ Lbar²`, `Lbar > 0`;
* the step of Algorithm 1 is `prox α x z`, the minimizer over `X` of
  `F x y z + ‖y - x‖² / (2α)`. The paper takes the measurability of its iterates for granted;
  here `prox α` is assumed jointly measurable, and it only has to minimize for almost every `z`
  (at the other `z` it is any point of `X`).

Theorem 3.4 prints `T := ⌊log₂(R₀/ε)⌋`, but its proof ends with `dist(x_T, S) ≤ 2^(-T) R₀ ≤ ε`,
which needs the ceiling (the sample count in the same theorem has the ceiling), so the ceiling is
stated. `K` is the printed floor. Stated: with probability at least
`1 - (8/3) R₀² (η/(γμ))² - δ₂` the output `x_T` of RMBA has `dist(x_T, S) ≤ ε`, and
`T K ≤ 16/((2-γ)² δ₂²) (Lbar/μ)² T³`.
The start `x₀` is assumed to lie in `X`: the paper's algorithm takes `x₀` in `ℝ^d`, but Lemma 3.3
starts in the tube, which is a subset of `X`. The bound says something only when
`(8/3) R₀² (η/(γμ))² + δ₂ < 1`. The high-probability version (Theorem 3.8, for `S` the set of
minimizers) and the convex case (Theorem 3.2) are not stated. `T K` is the paper's sample count;
an epoch as modelled here draws `K + 1` samples, and the last one is not used by any output.

What changed: the former edition states only Lemma B.1 (subgradients are bounded away from zero on
the tube), an auxiliary lemma, and was flagged because the paper's answer is not stated.

Earlier work: the theorem and its proof are the paper's; only the Lean proof is new here. The
upstream pull requests on this id (unbowedgod, faddat and batches) prove Lemma B.1 only. The proof
here follows the paper's Lemma 3.3 and Theorem 3.4 (a stopped potential and Markov's inequality),
with one bound per epoch from every starting point instead of conditional probabilities.
-/

namespace OMA.S_arxiv_1907_09547_c2

open MeasureTheory

/-- The points of `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The tube `T_γ = {x ∈ X | dist(x, S) ≤ γ μ / η}`. -/
def tube {d : ℕ} (X S : Set (E d)) (μ η γ : ℝ) : Set (E d) :=
  {x | x ∈ X ∧ Metric.infDist x S ≤ γ * μ / η}

/-- The iterates `y_0 = x`, `y_(k+1) = prox α y_k z_k` of Algorithm 1 driven by the samples
`zs`; after the last sample the path stays put. -/
noncomputable def path {d : ℕ} {Ω : Type*} (prox : ℝ → E d → Ω → E d) (α : ℝ) (x : E d)
    {n : ℕ} (zs : Fin n → Ω) : ℕ → E d
  | 0 => x
  | k + 1 => if h : k < n then prox α (path prox α x zs k) (zs ⟨k, h⟩) else path prox α x zs k

/-- One epoch of RMBA: `K + 1` steps of Algorithm 1 from `x` and the output `y_j`, where `j` is the
drawn index. -/
noncomputable def epochOut {d : ℕ} {Ω : Type*} (prox : ℝ → E d → Ω → E d) (α : ℝ) (K : ℕ)
    (x : E d) (w : (Fin (K + 1) → Ω) × Fin (K + 1)) : E d :=
  path prox α x w.1 w.2.val

/-- RMBA from epoch `s` on: epoch `s + t` uses the step `α₀ / 2^(s+t)`. -/
noncomputable def run {d : ℕ} {Ω : Type*} (prox : ℝ → E d → Ω → E d) (α₀ : ℝ) (K : ℕ) :
    ℕ → E d → {n : ℕ} → (Fin n → (Fin (K + 1) → Ω) × Fin (K + 1)) → E d
  | _, x, 0, _ => x
  | s, x, _ + 1, ω => run prox α₀ K (s + 1) (epochOut prox (α₀ / 2 ^ s) K x (ω 0)) (Fin.tail ω)

/-- The law of the draws of one epoch: `K + 1` independent samples of law `P` and an independent
index uniform on `{0, ..., K}`. -/
noncomputable def epochMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (K : ℕ) :
    Measure ((Fin (K + 1) → Ω) × Fin (K + 1)) :=
  (Measure.pi fun _ : Fin (K + 1) => P).prod
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (K + 1))))

theorem main :
    ∀ (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (f : E d → ℝ) (X U S : Set (E d)) (F : E d → E d → Ω → ℝ) (L : E d → Ω → ℝ)
      (μ η Lbar : ℝ) (prox : ℝ → E d → Ω → E d),
      -- the constraint set and the open convex set of the models
      Convex ℝ X → IsClosed X → IsOpen U → Convex ℝ U → X ⊆ U →
      -- (A2) sharpness
      0 < μ → IsClosed S → S ⊆ X → (∀ x ∈ X, (∀ y ∈ X, f x ≤ f y) → x ∈ S) →
      (∀ x ∈ X, ∀ ε' > 0, ∃ y ∈ S, dist x y = Metric.infDist x S ∧
        μ * Metric.infDist x S ≤ f x - f y + ε') →
      -- (A3) one-sided accuracy
      0 < η →
      (∀ x ∈ U, ∀ y ∈ U, Integrable (F x y) P) →
      (∀ x ∈ U, ∫ z, F x x z ∂P = f x) →
      (∀ x ∈ U, ∀ y ∈ U, ∫ z, (F x y z - f y) ∂P ≤ η / 2 * ‖y - x‖ ^ 2) →
      -- (A4) convex models
      (∀ x ∈ U, ∀ᵐ z ∂P, ConvexOn ℝ U fun y => F x y z) →
      -- (A5) Lipschitz property on the tube T_2
      0 < Lbar → (∀ x, Measurable (L x)) →
      (∀ x ∈ tube X S μ η 2, ∀ᵐ z ∂P, ∃ v : E d, ‖v‖ ≤ L x z ∧
        ∀ y ∈ U, F x x z + inner ℝ v (y - x) ≤ F x y z) →
      (∀ x ∈ tube X S μ η 2, ∫⁻ z, ENNReal.ofReal (L x z ^ 2) ∂P ≤ ENNReal.ofReal (Lbar ^ 2)) →
      -- the step of Algorithm 1
      (∀ α > 0, Measurable fun p : E d × Ω => prox α p.1 p.2) →
      (∀ α > 0, ∀ x ∈ X, (∀ z, prox α x z ∈ X) ∧ ∀ᵐ z ∂P, ∀ y ∈ X,
        F x (prox α x z) z + ‖prox α x z - x‖ ^ 2 / (2 * α) ≤ F x y z + ‖y - x‖ ^ 2 / (2 * α)) →
      -- Theorem 3.4
      ∀ (ε δ₂ γ R₀ : ℝ) (x₀ : E d), 0 < ε → 0 < δ₂ → δ₂ < 1 → 0 < γ → γ < 2 → x₀ ∈ X →
        Metric.infDist x₀ S ≤ R₀ → R₀ ≤ γ * μ / η →
        let T := ⌈Real.logb 2 (R₀ / ε)⌉₊
        let K := ⌊16 / (2 - γ) ^ 2 * (T : ℝ) ^ 2 * (Lbar / (δ₂ * μ)) ^ 2⌋₊
        let α₀ := Real.sqrt (R₀ ^ 2 / (Lbar ^ 2 * (K + 1)))
        ENNReal.ofReal (1 - 8 / 3 * R₀ ^ 2 * (η / (γ * μ)) ^ 2 - δ₂) ≤
          (Measure.pi fun _ : Fin T => epochMeasure P K)
            {ω | Metric.infDist (run prox α₀ K 0 x₀ ω) S ≤ ε} ∧
        (T : ℝ) * K ≤ 16 / ((2 - γ) ^ 2 * δ₂ ^ 2) * (Lbar / μ) ^ 2 * (T : ℝ) ^ 3 := by
  sorry

end OMA.S_arxiv_1907_09547_c2
