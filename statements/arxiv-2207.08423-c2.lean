-- corrects: arxiv-2207.08423
import Mathlib

/-!
https://arxiv.org/abs/2207.08423
Credit: corrected version by @pankajarm (former edition by @DanielZagaynov).

The former edition proved the reflected Legendre kernel symmetry in Appendix A,
equation (50). It left out the convergence of the stability tests and the order estimate.

Stated here: Take any finite dimensional real Euclidean state and signal spaces
X and Z, a constant delay h > 0, and linear maps A, B, C with B injective, C
surjective and of operator norm one. Every continuous history on [-h,0] has
a global solution of x'(t) = A x(t) + B C x(t-h), expressed by its integral
equation. Histories are given by continuous extensions to the real line.
Global exponential stability means that every solution is bounded for t ≥ 0
by k exp(-μ t) times any upper bound for the history norm, with common k ≥ 1
and μ > 0. This is equivalent to feasibility of (9a,b) at some positive order
n. Feasibility persists at all larger orders. The matrices are written as
bilinear forms with independent test vectors x, the n unscaled shifted
Legendre moments z in degree order starting at zero, and the delayed signal y.
The two strict inequalities are tested on every nonzero vector of their
respective spaces.

For a stable system the Lyapunov matrix U exists on [0,h], with weight
I + (h+1) C* C and a common Lipschitz bound L for U and its derivative.
Here * denotes the Euclidean adjoint. For every such U and L the displayed
cutoff guarantees feasibility at every order at least that large. It is an
explicit estimate using the finite dimensional Lyapunov boundary problem.

Not stated here: The paper also discusses piecewise continuous histories,
numerical examples and the particular formula of Theorem 5. We use
continuous data and a different analytic estimate from Bernstein approximation.
This allows strict error margins without the sharp Legendre series bounds
and avoids the equality case of the ceiling in the paper's proof.

Earlier work. M. Bajodek, A. Seuret and F. Gouaisbaut, On the necessity of
sufficient LMI conditions for time-delay systems arising from Legendre
approximation, arXiv:2207.08423v1 (2022), Theorem 2, Lemma 2, Theorem 4
and Theorem 5 give sufficiency, hierarchy, necessity and an order estimate.
The paper credits Seuret and Gouaisbaut (2014, 2015) for sufficiency and
Kharitonov (2013), Theorem 2.11, for the complete functional derivative.
@unbowedgod posted the parent statement in #140021 (2026-11-30) and
a proof in #140027. @DanielZagaynov solved it in #203067 (2026-12-06)
and @markbentzjr shortened the proof in #307223 (2026-12-17).
Other parent proof attempts were @pankajarm #181354 (2026-12-02),
@Interne52105110 #185957, @mjkang-estrella #186007, @faddat #186586
and @DanielZagaynov #186901 (2026-12-03), @tnr00071 #193782 (2026-12-04),
@rongou #198193 and @AndrewG179 #199111 (2026-12-05), @unbowedgod #258174
(2026-12-11), and @adamwoodland-personal #334656 (2026-12-22).
@CydeWeys flagged the mismatch in #197463 (2026-12-05), confirmed by
@mradon1337 and @jswiergo. The mathematical result is already published.
Only the Lean statement and its Lean proof are claimed here.
-/

namespace OMA.S_arxiv_2207_08423_c2
open Set

variable {X Z : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]

def Solution (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X) (C : X →L[ℝ] Z)
    (φ x : ℝ → X) : Prop :=
  Continuous x ∧ EqOn x φ (Icc (-h) 0) ∧
    ∀ t ≥ 0, x t = x 0 + ∫ s in (0 : ℝ)..t, (A (x s) + B (C (x (s - h))))

def Stable (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X) (C : X →L[ℝ] Z) : Prop :=
  ∃ k μ : ℝ, 1 ≤ k ∧ 0 < μ ∧
    ∀ (φ x : ℝ → X), Continuous φ → Solution h A B C φ x →
      ∀ M : ℝ, (∀ s ∈ Icc (-h) 0, ‖φ s‖ ≤ M) →
        ∀ t ≥ 0, ‖x t‖ ≤ k * Real.exp (-μ * t) * M

def Positive {E : Type} [AddCommGroup E] [Module ℝ E] (P : LinearMap.BilinForm ℝ E) : Prop :=
  (∀ x y, P x y = P y x) ∧ ∀ x, x ≠ 0 → 0 < P x x

noncomputable def flow (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X)
    (C : X →L[ℝ] Z) {n : ℕ} (x : X) (z : Fin n → Z) (y : Z) : X × (Fin n → Z) :=
  (A x + B y, fun i => C x - (-1 : ℝ) ^ i.val • y -
    ∑ j : Fin n, (if j.val < i.val then
      (2 * (j.val : ℝ) + 1) * (1 - (-1 : ℝ) ^ (i.val + j.val)) / h else 0) • z j)

noncomputable def weight (h : ℝ) {n : ℕ} (S : LinearMap.BilinForm ℝ Z)
    (z : Fin n → Z) : ℝ :=
  ∑ j : Fin n, (2 * (j.val : ℝ) + 1) / h * S (z j) (z j)

def Feasible (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X) (C : X →L[ℝ] Z)
    (n : ℕ) : Prop :=
  0 < n ∧ ∃ (P : LinearMap.BilinForm ℝ (X × (Fin n → Z))) (R S : LinearMap.BilinForm ℝ Z),
    (∀ v w, P v w = P w v) ∧ Positive R ∧ Positive S ∧
    (∀ x z, (x, z) ≠ 0 → 0 < P (x, z) (x, z) + weight h S z) ∧
    ∀ x z y, ((x, z), y) ≠ 0 →
      2 * P (x, z) (flow h A B C x z y) + h * R (C x) (C x) +
        S (C x) (C x) - weight h R z - S y y < 0

def Kernel (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X) (C : X →L[ℝ] Z)
    (U : ℝ → X →L[ℝ] X) (L : ℝ) : Prop :=
  let D := B.comp C
  let V := fun s => A.adjoint.comp (U s) + D.adjoint.comp (U (h - s)).adjoint
  (U 0).adjoint = U 0 ∧
    A.adjoint.comp (U 0) + (U 0).comp A + D.adjoint.comp (U h).adjoint + (U h).comp D =
      -ContinuousLinearMap.id ℝ X - (h + 1) • C.adjoint.comp C ∧
    (∀ s ∈ Icc 0 h, HasDerivWithinAt U (V s) (Icc 0 h) s) ∧ 0 ≤ L ∧
    ∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h,
      ‖U s - U t‖ ≤ L * |s - t| ∧ ‖V s - V t‖ ≤ L * |s - t|

noncomputable def cutoff (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X) (C : X →L[ℝ] Z)
    (L : ℝ) : ℕ :=
  2 + ⌈(1000 * (1 + h + ‖A‖ + ‖B‖ + ‖C‖) ^ 10 * (1 + L)) ^ 2⌉₊

theorem main : ∀ (X Z : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X) (C : X →L[ℝ] Z),
    0 < h → Function.Injective B → Function.Surjective C → ‖C‖ = 1 →
    (∀ φ : ℝ → X, Continuous φ → ∃ x, Solution h A B C φ x) ∧
    (Stable h A B C ↔ ∃ n, Feasible h A B C n) ∧
    (∀ n m, n ≤ m → Feasible h A B C n → Feasible h A B C m) ∧
    (Stable h A B C → (∃ U L, Kernel h A B C U L) ∧
      ∀ U L, Kernel h A B C U L → ∀ n ≥ cutoff h A B C L, Feasible h A B C n) := by
  sorry

end OMA.S_arxiv_2207_08423_c2
