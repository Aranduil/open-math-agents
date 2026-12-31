-- corrects: arxiv-2609.10178
import Mathlib

/-!
# Quasi-stationary measures of many independent copies of a mixing Markov chain with a small hole

Source: https://arxiv.org/abs/2609.10178 (Matteo Tanzi and Giuseppe Tenaglia, Stability of quasi-stationary measures
in high-dimensional products of mixing Markov chains), Theorem 2.1, for the exponent p = 2.

The problem text on the site: "Consider N independent copies of a mixing Markov chain, conditioned to avoid a family of
holes whose stationary measure tends to 0 as the dimension N grows. Does the conditioned process admit a quasi-stationary
measure that is close to the stationary product measure?" A solution is "existence of quasi-stationary measures
(densities), and convergence of their density to the stationary density as the size of the hole vanishes, with
estimates uniform in the dimension".

What is stated here (`main`). Let κ be a Markov kernel on any measurable space X with stationary probability measure π
that is mixing in the sense of the paper's Hypothesis 1: ‖κ^k f‖₂ ≤ C γ^k ‖f‖₂ for all k and all f in L²(π) with mean
zero, for some C and γ < 1. Write π^N for the product measure on X^N.
* (Existence and rates, uniform in the dimension.) There are δ > 0, D and ρ < 1, which depend only on C and γ, such that
  for every N and every measurable hole H in X^N with π^N(H) ≤ δ there is a quasi-stationary probability measure ν of
  the N independent copies killed in H. Its survival rate s satisfies 1 - D π^N(H) ≤ s ≤ 1, and its density φ with
  respect to π^N satisfies ∫ (φ - 1)² dπ^N ≤ D π^N(H). It is the only quasi-stationary measure with a density in
  L²(π^N) and a survival rate at least ρ.
* (The paper's normalization.) The same holds for the density ψ of the paper, which is stationary for "remove the mass
  in the hole, then move" instead of "move, then remove the mass in the hole".
* (Families of holes.) If π^N(H_N) → 0, then for all large N there are such ν_N, with survival rates tending to 1 and
  with densities tending to 1 in L²(π^N).
* (Which chains are mixing.) If κ(x, ·) ≥ c π for all x and some c in (0,1] (a Doeblin condition), then κ is mixing with
  C = 1 and γ = 1 - c. The paper's additive-noise chains on the circle, with noise density bounded below, are of this
  kind (Section 6 and Corollary 2.3).

The paper's Theorem 2.1 is for chains on the circle and every exponent p in (1,∞); it gives ‖ψ - 1‖_p of order
π^N(H)^(1/p - ε) and |1 - s| of order π^N(H)^(1 - ε) for every ε > 0. For p = 2 the exponents here are 1/2 and 1, without
the loss ε, under the same hypothesis; the paper has these exponents in Theorem 2.2 under its stronger Hypothesis 2,
there in a Sobolev norm.

The mixing condition is written for the operator f ↦ ∫ f(y) κ(x, dy). The paper writes it for the adjoint (the transfer
operator on densities); on mean zero functions the two have the same norms in L²(π).

The parent statement arxiv-2609.10178 (proof by @faddat, pull request 208821) is the one-step L² contraction of a doubly
stochastic density bounded below, from Section 6 of the paper. Issue 197895 (@CydeWeys, 5 December 2026) points out that
this is a standard estimate and that the paper itself answers the question about quasi-stationary measures.

The theorem and the idea of working with contraction in L², uniformly in the dimension, are the authors'. The proof here
is different (no spectral perturbation theorem); only the Lean statement and the Lean proof are claimed.

Not stated: exponents p other than 2 in Theorem 2.1 (for p < 2 the bound here gives convergence with the exponent 1/2
only, the paper has 1/p - ε); the simplicity of the eigenvalue among all eigenfunctions, since the uniqueness here is
among nonnegative densities; the location of the rest of the spectrum (2.8); and the convergence in a Sobolev norm under
the smoothing assumption (Theorem 2.2).
-/

namespace OMA.S_arxiv_2609_10178_c2

open MeasureTheory ProbabilityTheory Filter Topology

/-- Hypothesis 1 of the paper: `‖κ^k f‖₂ ≤ C γ^k ‖f‖₂` for all `k` and all `f ∈ L²(π)` with mean zero. -/
def Mixing {X : Type*} [MeasurableSpace X] (κ : Kernel X X) (π : Measure X) (C γ : ℝ) : Prop :=
  ∀ (k : ℕ) (f : X → ℝ), MemLp f 2 π → ∫ x, f x ∂π = 0 →
    ∫ x, (∫ y, f y ∂((κ ^ k) x)) ^ 2 ∂π ≤ (C * γ ^ k) ^ 2 * ∫ x, f x ^ 2 ∂π

/-- One step of `N` independent copies of the chain, started from the law `ν`. -/
noncomputable def step {X : Type*} [MeasurableSpace X] (κ : Kernel X X) (N : ℕ) (ν : Measure (Fin N → X)) :
    Measure (Fin N → X) :=
  ν.bind (fun x => Measure.pi (fun i => κ (x i)))

/-- One step of the killed process: the copies move, then the mass that entered the hole `H` is removed. -/
noncomputable def killedStep {X : Type*} [MeasurableSpace X] (κ : Kernel X X) (N : ℕ) (H : Set (Fin N → X))
    (ν : Measure (Fin N → X)) : Measure (Fin N → X) :=
  (step κ N ν).restrict Hᶜ

/-- `ν` is a quasi-stationary measure with survival rate `s`: started from `ν`, the process survives `n` steps with
probability `s ^ n > 0`, and conditionally on survival its law at time `n` is again `ν`. -/
def IsQuasiStationary {X : Type*} [MeasurableSpace X] (κ : Kernel X X) (N : ℕ) (H : Set (Fin N → X))
    (ν : Measure (Fin N → X)) (s : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ 0 < s ∧ ∀ n : ℕ, (killedStep κ N H)^[n] ν = ENNReal.ofReal (s ^ n) • ν

theorem main :
    (∀ C γ : ℝ, 0 ≤ γ → γ < 1 → ∃ δ D ρ : ℝ, 0 < δ ∧ ρ < 1 ∧
      ∀ (X : Type) [MeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ] (π : Measure X) [IsProbabilityMeasure π],
        κ.Invariant π → Mixing κ π C γ →
        ∀ (N : ℕ) (H : Set (Fin N → X)), MeasurableSet H → (Measure.pi fun _ : Fin N => π).real H ≤ δ →
          ∃ (s : ℝ) (φ ψ : (Fin N → X) → ℝ),
            1 - D * (Measure.pi fun _ : Fin N => π).real H ≤ s ∧ s ≤ 1 ∧
            -- the quasi-stationary measure and its density
            (Measurable φ ∧ (∀ x, 0 ≤ φ x) ∧
              IsQuasiStationary κ N H ((Measure.pi fun _ => π).withDensity fun x => ENNReal.ofReal (φ x)) s ∧
              MemLp φ 2 (Measure.pi fun _ => π) ∧
              ∫ x, (φ x - 1) ^ 2 ∂(Measure.pi fun _ => π) ≤ D * (Measure.pi fun _ : Fin N => π).real H) ∧
            -- it is the only one with a square integrable density and a survival rate at least `ρ`
            (∀ (s' : ℝ) (φ' : (Fin N → X) → ℝ), Measurable φ' → (∀ x, 0 ≤ φ' x) → MemLp φ' 2 (Measure.pi fun _ => π) →
              IsQuasiStationary κ N H ((Measure.pi fun _ => π).withDensity fun x => ENNReal.ofReal (φ' x)) s' →
              ρ ≤ s' → s' = s ∧ φ' =ᵐ[Measure.pi fun _ => π] φ) ∧
            -- the density in the paper's normalization
            (Measurable ψ ∧ (∀ x, 0 ≤ ψ x) ∧ ∫ x, ψ x ∂(Measure.pi fun _ => π) = 1 ∧
              step κ N (((Measure.pi fun _ => π).withDensity fun x => ENNReal.ofReal (ψ x)).restrict Hᶜ) =
                ENNReal.ofReal s • ((Measure.pi fun _ => π).withDensity fun x => ENNReal.ofReal (ψ x)) ∧
              MemLp ψ 2 (Measure.pi fun _ => π) ∧
              ∫ x, (ψ x - 1) ^ 2 ∂(Measure.pi fun _ => π) ≤ D * (Measure.pi fun _ : Fin N => π).real H)) ∧
    (∀ (X : Type) [MeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ] (π : Measure X) [IsProbabilityMeasure π]
      (C γ : ℝ), 0 ≤ γ → γ < 1 → κ.Invariant π → Mixing κ π C γ →
      ∀ H : (N : ℕ) → Set (Fin N → X), (∀ N, MeasurableSet (H N)) →
        Tendsto (fun N => (Measure.pi fun _ : Fin N => π).real (H N)) atTop (𝓝 0) →
        ∃ (s : ℕ → ℝ) (φ : (N : ℕ) → (Fin N → X) → ℝ),
          (∀ᶠ N in atTop, Measurable (φ N) ∧ (∀ x, 0 ≤ φ N x) ∧
            IsQuasiStationary κ N (H N) ((Measure.pi fun _ => π).withDensity fun x => ENNReal.ofReal (φ N x)) (s N)) ∧
          Tendsto s atTop (𝓝 1) ∧
          Tendsto (fun N => ∫⁻ x, ENNReal.ofReal ((φ N x - 1) ^ 2) ∂(Measure.pi fun _ : Fin N => π)) atTop (𝓝 0)) ∧
    (∀ (X : Type) [MeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ] (π : Measure X) [IsProbabilityMeasure π]
      (c : NNReal), 0 < c → c ≤ 1 → κ.Invariant π → (∀ x, c • π ≤ κ x) → Mixing κ π 1 (1 - c)) := by
  sorry

end OMA.S_arxiv_2609_10178_c2
