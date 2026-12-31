-- corrects: arxiv-2407.11739
import Mathlib

/-!
# The minimax optimal constant stepsize of gradient descent (Drori and Teboulle)

Benjamin Grimmer, Kevin Shu and Alex L. Wang, *A Strengthened Conjecture on the Minimax
Optimal Constant Stepsize for Gradient Descent*, arXiv 2407.11739.
https://arxiv.org/abs/2407.11739
Credit: @pankajarm

The site's problem text: "Prove the Drori-Teboulle conjecture: the minimax optimal constant
stepsize for N steps of gradient descent is the stepsize that balances the worst-case
performance on Huber and on quadratic objective functions. Stronger target (arXiv
2407.11739): the convergence rate admits a certificate with a very specific low-rank
structure." And: "What counts as a solution: a proof for all N (e.g. by constructing the
low-rank certificate in general)." This edition proves the conjecture for all N; the
stronger target (the low-rank certificate) is not stated and not claimed.

Normalization L = 1 (gradient 1-Lipschitz), initial distance to a minimizer at most 1.
For N steps and a constant step h, the quadratic y ↦ ‖y‖²/2 gives the final gap
(1 - h)^(2N)/2 and a Huber function gives 1/(2(2Nh + 1)). For h at least 1 the first
increases and the second decreases, and they meet at the unique root α in [1, 2) of
(α - 1)^(2N)(2Nα + 1) = 1, with common value 1/(2(2Nα + 1)).

This edition states the conjecture in that form, for every N at least 1:
* the root α exists and is unique among reals at least 1;
* with the step α, every differentiable convex function on a Euclidean space of any
  positive dimension whose gradient is 1-Lipschitz and which has a minimizer x* satisfies
  f(x_N) - f(x*) ≤ ‖x_0 - x*‖² / (2(2Nα + 1)) (the upper bound);
* this bound is attained with ‖x_0 - x*‖ = 1;
* every other real step h does strictly worse: some such function with ‖x_0 - x*‖ ≤ 1
  has a final gap larger than 1/(2(2Nα + 1)).
So α is the unique minimax optimal constant stepsize and 1/(2(2Nα + 1)) the minimax value.

The parent statement on upstream main (statements/arxiv-2407.11739.lean) is
Lemma 1 of the paper only, the lower bound by the quadratic and Huber examples, which the
paper itself proves; the parent's proof is faddat's (pull request 208802).

Earlier work. The upper bound is a theorem on paper: Jungbin Kim, *A Proof of the Exact
Convergence Rate of Gradient Descent*, arXiv 2412.04427 (December 2024, v2 March 2025),
proves the exact worst-case rate of gradient descent for every constant step in (0, 2/L)
and every strong convexity parameter in [0, L), which contains the bound above; Kim's
proof goes through the gradient-norm rate of Rotaru, Glineur and Patrinos (arXiv
2406.17506) and an anti-transpose duality, with symbolic computations checked by MATLAB.
Lixing Zhang, arXiv 2605.11421 (May 2026), proves for N at least 3 the low-rank
certificate of the strengthened conjecture and also the Drori-Teboulle minimax value over
all real constant steps. The conjecture is from Y. Drori and M. Teboulle,
Math. Program. 145 (2014), Conjecture 1. Existing Lean work on performance estimation,
none of which proves this rate: google-deepmind/formal-papers-2026, arxiv/2609.07671
(PrimalPep.lean, DualPeps.lean) and arxiv/2606.26077 (SmoothConvexAndMinimax.lean,
gd_convergence, the Drori-Teboulle rate for the step 1/L only), PaperLib Optimization/FirstOrder
(SmoothConvexInterpolation.lean, SilverStepsize.lean), ivan-fr/banach-pep-lean4,
metavert-io/lean-certificates (PepGradientDescent.lean, step 1/L with N = 2 only).
Nearest Lean work: github.com/phierhager/OptimizationDynamics (Philip Hierhager, on main
since 21 December 2026), file OptimizationDynamics/Convergence/GradientDescent/SharpRates.lean,
proves sharp_gd_objective_gap_general_step_le, the sharp upper bound L R^2/(4nLγ + 2) only
for steps 0 < γ ≤ 1/L, and sharp_gd_unified_lower_bound, for every step γ > 0 a
one-dimensional example with final gap (L/2) max(1/(2nLγ + 1), (1 - Lγ)^(2n)) R^2; above
1/L its upper bound is sharp_gd_extended_step_rates, 2L R^2/(n h(2 - h) + 4) for
0 < h = Lγ < 2, which is weaker than the balanced rate, and it has no optimality statement. So
the lower half of this edition (attainment and strict loss for every other step) was
already in Lean there and in faddat's parent proof; what is new in Lean here, as far as
we know, is the sharp upper bound at the balanced step for every N.
This edition claims only the Lean proof.
-/

namespace OMA.S_arxiv_2407_11739_c2

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

/-- N steps of gradient descent with constant step `stepsize` from `x`. -/
noncomputable def iterate {d : ℕ} (f : Vec d → ℝ) (stepsize : ℝ) (x : Vec d) (n : ℕ) :
    Vec d :=
  (fun y => y - stepsize • gradient f y)^[n] x

/-- The function class: differentiable, convex, gradient 1-Lipschitz, minimized at `xs`. -/
def Admissible {d : ℕ} (f : Vec d → ℝ) (xs : Vec d) : Prop :=
  Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 (gradient f) ∧
    ∀ y, f xs ≤ f y

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃! α : ℝ, 1 ≤ α ∧ (α - 1) ^ (2 * n) * (2 * (n : ℝ) * α + 1) = 1) ∧
    ∀ α : ℝ, 1 ≤ α → (α - 1) ^ (2 * n) * (2 * (n : ℝ) * α + 1) = 1 →
      (∀ (d : ℕ) (f : Vec d → ℝ) (x xs : Vec d), Admissible f xs →
        f (iterate f α x n) - f xs ≤ ‖x - xs‖ ^ 2 / (2 * (2 * (n : ℝ) * α + 1))) ∧
      (∀ d : ℕ, ∃ (f : Vec d → ℝ) (x xs : Vec d), Admissible f xs ∧ ‖x - xs‖ = 1 ∧
        f (iterate f α x n) - f xs = 1 / (2 * (2 * (n : ℝ) * α + 1))) ∧
      (∀ (d : ℕ) (h : ℝ), h ≠ α → ∃ (f : Vec d → ℝ) (x xs : Vec d), Admissible f xs ∧
        ‖x - xs‖ ≤ 1 ∧ 1 / (2 * (2 * (n : ℝ) * α + 1)) < f (iterate f h x n) - f xs) := by
  sorry

end OMA.S_arxiv_2407_11739_c2
