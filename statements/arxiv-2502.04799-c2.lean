-- corrects: arxiv-2502.04799
import Mathlib

/-!
https://arxiv.org/abs/2502.04799
Credit: corrected version by @pankajarm (former edition by @claudevsmith-coder).

The source asks whether a parameter-free regularized Newton method (Newton steps
with a quadratic regularizer, (H + ρ I) d = -g, as opposed to cubic
regularization) can have the optimal global complexity O(ε^(-3/2)) and quadratic
local convergence at the same time; the paper answers yes. The former edition
states only the double-logarithm sum estimate of Lemma D.6 and leaves this
question out.

Stated here: yes, for an explicit method with exact linear algebra, a variant
written for this formalization (the paper answered the question first; no new
method or rate is claimed). Write g for the gradient, H for the Hessian,
G = ‖g(x)‖, e for the running minimum of the gradient norms seen so far, M for
the current estimate of the Hessian Lipschitz constant (M = 1 at the start;
the method never uses L or a target accuracy) and s = sqrt(M e). One step
from x:
* stop (stay) if g(x) = 0;
* trial step: if H + G I is positive definite, solve (H + G I) d = -g; accept
  x + d if it does not increase f and its gradient norm is at most e / 2;
* otherwise a fallback candidate y: if some unit v has ⟪H v, v⟫ ≤ -s (any
  such v, not necessarily an eigenvector; this is the question whether
  H + s I is positive definite), step along v (sign chosen so that
  ⟪g, v⟫ ≤ 0) with length -⟪H v, v⟫ / M; else solve (H + 2 s I) d = -g and
  step along d with length at most s / M; y is accepted with M halved if
    8 sqrt(M) (f(x) - f(y)) ≥ min(‖g(y)‖² / sqrt(e), e^(3/2)),
  and otherwise x is kept and M doubled.
Each step uses one Hessian at x and at most two gradient and function values
at trial points, so the step count below bounds the second-order oracle calls.
For every dimension, every f bounded below by f_low with gradient and Hessian
everywhere and Hessian Lipschitz with constant L > 0:
* runs exist from every starting point (any choice of the curvature
  direction gives a run);
* global rate: in every run the first k with ‖g(x_k)‖ ≤ ε exists and
    k ≤ 128 ((f(x_0) - f_low) sqrt(L) / (ε sqrt(ε)) + |log L| + log(U / ε) + 1)
  for all 0 < ε ≤ U with ‖g(x_0)‖ ≤ U (the form of the paper's bound (2.3));
  optimality of the order ε^(-3/2) is the lower bound of Y. Carmon, J. C.
  Duchi, O. Hinder and A. Sidford, Lower bounds for finding stationary points
  I, Math. Program. 184 (2020), the paper's reference [4], which is cited and
  not proved here;
* local rate: for every stationary z with positive definite Hessian there is
  r > 0 such that every run with ‖x_k - z‖ < r and e_k = ‖g(x_k)‖ at some k
  converges to z and eventually ‖g(x_(k+1))‖ ≤ C ‖g(x_k)‖²; and every run
  that converges to a point with positive definite Hessian converges to a
  stationary point with that bound.

Not stated here: the paper's own Algorithm 1 (ARNCG). Its capped conjugate
gradient solver, line searches, Hessian-vector product counts and regularizers
sqrt(M ε_k) (ε_k / ε_(k-1))^θ are replaced by exact solves, an exact
negative-curvature test (which the paper avoids, since it uses no eigenvalue
computations) and the trial regularizer G, the gradient norm. Hessian
Lipschitz continuity is assumed on the whole space instead of near a compact
sublevel set, and the paper's derivation of convergence from a limit point is
not stated.

Earlier work. Yuhao Zhou, Jintao Xu, Bingrui Li, Chenglong Bao, Chao Ding and
Jun Zhu, A Regularized Newton Method for Nonconvex Optimization with Global and
Local Complexity Guarantees, NeurIPS 2025, arXiv:2502.04799, Algorithm 1 and
Theorem 2.2 (second choice, θ > 1), answer the question; the running minimum
e, the trial and fallback steps and the fallback regularizer sqrt(M e) are
taken from there. Gradient-norm regularizers with quadratic local rate go back
to Levenberg-Marquardt methods (Yamashita and Fukushima, 2001; Ueda and
Yamashita, 2010); S. Gratton, S. Jerad and Ph. L. Toint (2024) use a
minimal-eigenvalue regularizer with rate O(ε^(-3/2) log(1/ε)); adaptive cubic
regularization (Nesterov and Polyak, 2006; Cartis, Gould and Toint, 2011) has
both properties but is not a quadratic regularization. Nearest Lean work, both
cubic: github.com/phierhager/OptimizationDynamics,
Convergence/Nonconvex/AdaptiveCubicNewton.lean (arc_first_order_complexity and
inexact_cubic_second_order_complexity: iteration bounds of order ε^(-3/2) for
adaptive cubic regularization with exact or inexact subproblem steps, assuming
a positive lower bound on the cubic parameter, no local rate) and
DampedNewtonTrajectory.lean (Armijo damped Newton with quadratic local rate,
for uniformly positive definite Hessians only); google-deepmind/formal-papers,
PaperLib/Optimization/SecondOrder/CubicRegularization/Convergence.lean
(Cartis-Gould-Toint ARC: liminf and limit of the gradient norms equal 0, no
rate). The parent statement and
its Lemma D.6 proofs are in upstream pull requests 140037, 140041, 181354,
185957, 186007, 186091, 186392, 187189, 198161, 199111, 203971, 248003, 258174;
@CydeWeys identified the mismatch in issue 197712. Only the Lean statement and
its Lean proof are claimed here.
-/

namespace OMA.S_arxiv_2502_04799_c2

open Filter Topology

noncomputable section

/-- The space ℝⁿ. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- `H + ρ I` is positive definite as a quadratic form. -/
def PosShift (A : Vec n →L[ℝ] Vec n) (ρ : ℝ) : Prop :=
  ∀ v : Vec n, v ≠ 0 → 0 < inner ℝ (A v) v + ρ * ‖v‖ ^ 2

/-- The trial step `(H + G I) d = -g` exists and is acceptable. -/
def TrialOK (f : Vec n → ℝ) (g : Vec n → Vec n) (H : Vec n → Vec n →L[ℝ] Vec n)
    (x : Vec n) (e : ℝ) (d : Vec n) : Prop :=
  PosShift (H x) ‖g x‖ ∧ H x d + ‖g x‖ • d = -g x ∧
    f (x + d) ≤ f x ∧ ‖g (x + d)‖ ≤ e / 2

/-- The fallback candidate `y`: a negative-curvature step or a shortened step
with regularizer `2 sqrt (M e)`. -/
def Fallback (g : Vec n → Vec n) (H : Vec n → Vec n →L[ℝ] Vec n)
    (x : Vec n) (M e : ℝ) (y : Vec n) : Prop :=
  (∃ v : Vec n, ‖v‖ = 1 ∧ inner ℝ (H x v) v ≤ -Real.sqrt (M * e) ∧
      inner ℝ (g x) v ≤ 0 ∧ y = x + (-inner ℝ (H x v) v / M) • v) ∨
  ((∀ v : Vec n, ‖v‖ = 1 → -Real.sqrt (M * e) < inner ℝ (H x v) v) ∧
    ∃ d : Vec n, H x d + (2 * Real.sqrt (M * e)) • d = -g x ∧
      y = x + min 1 (Real.sqrt (M * e) / (M * ‖d‖)) • d)

/-- The acceptance test of a fallback candidate. -/
def Passes (f : Vec n → ℝ) (g : Vec n → Vec n) (x y : Vec n) (M e : ℝ) : Prop :=
  min (‖g y‖ ^ 2 / Real.sqrt e) (e * Real.sqrt e) ≤ 8 * Real.sqrt M * (f x - f y)

/-- One step of the method from `(x, M)` with running minimum `e`. -/
def Step (f : Vec n → ℝ) (g : Vec n → Vec n) (H : Vec n → Vec n →L[ℝ] Vec n)
    (x : Vec n) (M e : ℝ) (x' : Vec n) (M' : ℝ) : Prop :=
  (g x = 0 ∧ x' = x ∧ M' = M) ∨
  (g x ≠ 0 ∧ ∃ d, TrialOK f g H x e d ∧ x' = x + d ∧ M' = M) ∨
  (g x ≠ 0 ∧ (∀ d, ¬TrialOK f g H x e d) ∧ ∃ y, Fallback g H x M e y ∧
    ((Passes f g x y M e ∧ x' = y ∧ M' = M / 2) ∨
      (¬Passes f g x y M e ∧ x' = x ∧ M' = 2 * M)))

/-- A run of the method: iterates `x`, estimates `M` (starting at 1) and
running minima `e` of the gradient norms. -/
def Run (f : Vec n → ℝ) (g : Vec n → Vec n) (H : Vec n → Vec n →L[ℝ] Vec n)
    (x : ℕ → Vec n) (M e : ℕ → ℝ) : Prop :=
  M 0 = 1 ∧ e 0 = ‖g (x 0)‖ ∧ ∀ k, e (k + 1) = min (e k) ‖g (x (k + 1))‖ ∧
    Step f g H (x k) (M k) (e k) (x (k + 1)) (M (k + 1))

theorem main : ∀ (n : ℕ) (f : Vec n → ℝ) (g : Vec n → Vec n)
    (H : Vec n → Vec n →L[ℝ] Vec n) (L flow : ℝ), 0 < L →
    (∀ x, HasGradientAt f (g x) x) → (∀ x, HasFDerivAt g (H x) x) →
    (∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) → (∀ x, flow ≤ f x) →
    (∀ x₀ : Vec n, ∃ x M e, x 0 = x₀ ∧ Run f g H x M e) ∧
    (∀ x M e, Run f g H x M e →
      (∀ ε U : ℝ, 0 < ε → ε ≤ U → ‖g (x 0)‖ ≤ U →
        ∃ k : ℕ, ‖g (x k)‖ ≤ ε ∧ (∀ i < k, ε < ‖g (x i)‖) ∧
          (k : ℝ) ≤ 128 * ((f (x 0) - flow) * Real.sqrt L / (ε * Real.sqrt ε) +
            |Real.log L| + Real.log (U / ε) + 1)) ∧
      (∀ z : Vec n, Tendsto x atTop (𝓝 z) →
        (∀ v : Vec n, v ≠ 0 → 0 < inner ℝ (H z v) v) →
        g z = 0 ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ‖g (x (k + 1))‖ ≤ C * ‖g (x k)‖ ^ 2)) ∧
    ∀ z : Vec n, g z = 0 → (∀ v : Vec n, v ≠ 0 → 0 < inner ℝ (H z v) v) →
      ∃ r : ℝ, 0 < r ∧ ∀ x M e, Run f g H x M e → ∀ k, ‖x k - z‖ < r →
        e k = ‖g (x k)‖ → Tendsto x atTop (𝓝 z) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ‖g (x (j + 1))‖ ≤ C * ‖g (x j)‖ ^ 2 := by
  sorry

end
end OMA.S_arxiv_2502_04799_c2
