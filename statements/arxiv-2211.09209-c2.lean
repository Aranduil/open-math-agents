-- corrects: arxiv-2211.09209
import Mathlib

/-!
# arXiv 2211.09209: Gaussian Riemann derivatives are not the only MZ derivatives

Source: https://arxiv.org/abs/2211.09209 (J. Marshall Ash, Stefan Catoiu and Hajrudin Fejzić,
Gaussian Riemann Derivatives, 16 November 2022; Israel J. Math. 255 (2023), 177-199),
Conjecture A.
Credit: corrected version by @pankajarm (former edition and its disproof by @CydeWeys).

The setting (introduction of the paper). An n-th generalized Riemann derivative without excess
D_A f(x) is the limit as h tends to 0 of (sum over k of A_k f(x + a_k h)) / h^n, for n + 1
distinct nodes a_k and nonzero weights A_k with the Vandermonde relations
sum A_k a_k^j = n! [j = n], j = 0..n. It is symmetric when the node set is symmetric about 0.
The Gaussian derivatives have nodes 0, 1, q, ..., q^(n-1) or 1, q, ..., q^n, and the symmetric
Gaussian derivatives have nodes (0), ±1, ±q, ..., ±q^(m-1), m = floor((n+1)/2), with 0 only for
even n, for some real q other than 0, 1, -1. A scale by r of D_A has nodes r a_k and weights
r^(-n) A_k; it is differentiable for the same functions with the same value.

Conjecture A. (i) If D_A is not Gaussian, then f_(n-1)(x) and D_A f(x) existing does not imply
that f_(n)(x) exists, for all f and x. (ii) If n is at least 3 and D_A is symmetric but not
symmetric Gaussian, then f^s_(n-2)(x) and D_A f(x) existing does not imply that f^s_(n)(x)
exists, for all f and x. Here f_(k) is the k-th Peano derivative and f^s_(k) the k-th symmetric
Peano derivative. A derivative for which the implication holds is called an MZ derivative
(symmetric MZ derivative in (ii)), after Marcinkiewicz and Zygmund.

Readings of Gaussian. Read literally, the conjecture fails already for a scale of a Gaussian,
which is not Gaussian by name but is equivalent to one (Ash and Catoiu, Counterexamples to the
Gaussian vs. MZ derivatives conjecture, arXiv 2209.04095, Example 1.1). That paper therefore
updates the conjecture twice: every MZ derivative is a scale of a Gaussian (first update), and
every MZ derivative is equivalent to a Gaussian, that is, differentiable for exactly the same
functions at the same points (second update); it states the same two updates for symmetric MZ
derivatives in orders at least 3.

What is stated. Both parts of Conjecture A are false under each of these readings.
(i) The third-order derivative with nodes -1, 0, 1, 2 and weights -1, 3, -3, 1 is an MZ
derivative, is not a scale of a Gaussian, and is not equivalent to any third-order Gaussian.
(ii) The fifth-order symmetric derivative with nodes ±1, ±4, ±8 and weights ±4/63, ∓1/48,
±5/2016 (sign of the node) is a symmetric MZ derivative, is not a scale of a symmetric
Gaussian, and is not equivalent to any fifth-order symmetric Gaussian derivative. The
definitions of the former edition are kept; HasMZ, HasSymMZ, IsScaleOfGaussian,
IsScaleOfSymGaussian, EquivGRD, IsEquivToGaussian and IsEquivToSymGaussian are added.

What changed. The former edition (@CydeWeys, upstream pull requests 104540 and 170320) reads Gaussian literally (node
sets exactly as above, no scale), and its merged disproof uses the scale by 2 of a second-order
Gaussian (nodes 2, 4, 8), the formalization artifact flagged in the night audit. Such scales
refute the printed parts on paper already (Ash and Catoiu, Example 1.1 and their section 3.2).
This edition states the conjecture up to scale and up to equivalence and refutes both parts.

Earlier work. Part (i): the nodes -1, 0, 1, 2 were shown to give an MZ derivative by Catoiu and
Fejzić, Proc. Amer. Math. Soc. 151 (2023), 5205-5221; Fejzić, The Marcinkiewicz-Zygmund
property for Riemann differences with geometric nodes, arXiv 2507.11463 (Real Analysis
Exchange, 2025, doi 10.14321/realanalexch.1755759858), Theorem 23 and Examples 24 and 25,
gives a whole family; @Air-crypto recalled the example with its weights in
upstream issue 171512 (2026-12-01). In Lean, google-deepmind/formal-papers-2025, folder
arxiv/2507.11463 (2026-12-05), proves theorem_5_7, which with q = 2, l = 0, t = 1 says that
the nodes -1, 0, 1, 2 have the MZ property, and riemann_mz_iff turns this into the statement
about Peano derivatives; so the first claim of part (i) follows from public Lean.
Its symmGeoDiffOp_hasMZProperty_iff does not give part (ii). Part (ii): we found no counterexample in print; Ash and
Catoiu leave orders at least 5 open. The example is found by the method of Fejzić's criterion
for geometric nodes (arXiv 2507.11463, Corollary 13; also Fejzić and Freiling, arXiv
2611.01406, Theorem 10), applied to the odd part: with ratio 2 its symbol polynomial
z^3 - (42/5) z^2 + 128/5 has the roots 2, 8 and -8/5, none of them in 8 < |z| <= 32; neither
paper states a symmetric version. Claimed here: the Lean proof of the rest of part (i) (not a
scale of a Gaussian, not equivalent to one) and of the whole of part (ii).

Paper route to the non-equivalences. Both also follow from the classification of generalized
Riemann derivatives (Ash, Catoiu and Chin, Proc. Amer. Math. Soc. 146 (2018), 3847-3862,
Theorem 2, restated as Theorem 2.1 in arXiv 2209.04095) and, for symmetric derivatives, from
Theorem 3.3 of arXiv 2209.04095 (Ash and Catoiu, Int. Math. Res. Not. IMRN 2022, no. 10,
7893-7921, Theorem 1.3); by Propositions 2.3 and 3.2 there the two updates coincide in both
cases here. The Lean proof does not use the classification. It uses test functions: for (i)
f(h) = |h| (ratio q > 0) or f(h) = |h| cos(pi log|h| / log|q|) (ratio q < 0), so that
f(q h) = q f(h) and the Gaussian difference vanishes while ours grows like 1/h^2 along a
sequence; for (ii) the odd function equal to s (-8/5)^m at s 2^m (s = ±1, m an integer) and 0
elsewhere, killed by our difference, while the difference of any symmetric Gaussian grows like
20^k at 2^(-k), by interpolating it on the six nodes with an odd polynomial of degree 5.
-/

namespace OMA.S_arxiv_2211_09209_c2

def PeanoDiff (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ c : Fin (n + 1) → ℝ, c 0 = f x ∧
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      |f (x + h) - ∑ k : Fin (n + 1), c k * h ^ (k : ℕ) / (Nat.factorial k : ℝ)| ≤ ε * |h| ^ n

def SymPeanoDiff (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ c : Fin (n + 1) → ℝ, (Even n → c 0 = f x) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      |(f (x + h) + (-1 : ℝ) ^ n * f (x - h)) / 2 -
          ∑ k : Fin (n + 1), c k * h ^ (k : ℕ) / (Nat.factorial k : ℝ)| ≤ ε * |h| ^ n

structure GRData (n : ℕ) where
  weights : Fin (n + 1) → ℝ
  nodes : Fin (n + 1) → ℝ
  weights_ne_zero : ∀ k, weights k ≠ 0
  nodes_inj : Function.Injective nodes
  vandermonde : ∀ j : Fin (n + 1),
    (∑ k : Fin (n + 1), weights k * (nodes k) ^ (j : ℕ)) =
      if (j : ℕ) = n then (Nat.factorial n : ℝ) else 0

noncomputable def GenRiemannDiff {n : ℕ} (A : GRData n) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ L : ℝ, Filter.Tendsto
    (fun h : ℝ => (∑ k : Fin (n + 1), A.weights k * f (x + A.nodes k * h)) / h ^ n)
    (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds L)

def IsSymmetricGRD {n : ℕ} (A : GRData n) : Prop :=
  ∀ (f : ℝ → ℝ) (x h : ℝ),
    (∑ k : Fin (n + 1), A.weights k * f (x + A.nodes k * (-h))) =
      (-1 : ℝ) ^ n * (∑ k : Fin (n + 1), A.weights k * f (x + A.nodes k * h))

def IsGaussianNodes (n : ℕ) (S : Set ℝ) : Prop :=
  ∃ q : ℝ, q ≠ 0 ∧ q ≠ 1 ∧ q ≠ -1 ∧
    (S = ({0} : Set ℝ) ∪ ((fun k : Fin n => q ^ (k : ℕ)) '' Set.univ) ∨
      S = ((fun k : Fin (n + 1) => q ^ (k : ℕ)) '' Set.univ))

def IsGaussianSymNodes (n : ℕ) (S : Set ℝ) : Prop :=
  ∃ q : ℝ, q ≠ 0 ∧ q ≠ 1 ∧ q ≠ -1 ∧
    let m : ℕ := (n + 1) / 2
    S = (if Even n then ({0} : Set ℝ) else ∅) ∪
      ((fun k : Fin m => q ^ (k : ℕ)) '' Set.univ) ∪
      ((fun k : Fin m => -(q ^ (k : ℕ))) '' Set.univ)

/-- MZ property of `A`: `f_(n-1)(x)` and `D_A f(x)` exist imply that `f_(n)(x)` exists. -/
def HasMZ {n : ℕ} (A : GRData n) : Prop :=
  ∀ (f : ℝ → ℝ) (x : ℝ), PeanoDiff (n - 1) f x → GenRiemannDiff A f x → PeanoDiff n f x

/-- Symmetric MZ property: `f^s_(n-2)(x)` and `D_A f(x)` exist imply that `f^s_(n)(x)` exists. -/
def HasSymMZ {n : ℕ} (A : GRData n) : Prop :=
  ∀ (f : ℝ → ℝ) (x : ℝ), SymPeanoDiff (n - 2) f x → GenRiemannDiff A f x → SymPeanoDiff n f x

/-- `A` is a scale of a Gaussian derivative: `r` times its node set is Gaussian, `r ≠ 0`. -/
def IsScaleOfGaussian {n : ℕ} (A : GRData n) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ IsGaussianNodes n ((fun a => r * a) '' Set.range A.nodes)

/-- `A` is a scale of a symmetric Gaussian derivative. -/
def IsScaleOfSymGaussian {n : ℕ} (A : GRData n) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ IsGaussianSymNodes n ((fun a => r * a) '' Set.range A.nodes)

/-- Two generalized Riemann derivatives are equivalent: the same functions are differentiable
at the same points. -/
def EquivGRD {n : ℕ} (A B : GRData n) : Prop :=
  ∀ (f : ℝ → ℝ) (x : ℝ), GenRiemannDiff A f x ↔ GenRiemannDiff B f x

/-- `A` is equivalent to some Gaussian derivative of the same order. -/
def IsEquivToGaussian {n : ℕ} (A : GRData n) : Prop :=
  ∃ B : GRData n, IsGaussianNodes n (Set.range B.nodes) ∧ EquivGRD A B

/-- `A` is equivalent to some symmetric Gaussian derivative of the same order. -/
def IsEquivToSymGaussian {n : ℕ} (A : GRData n) : Prop :=
  ∃ B : GRData n, IsGaussianSymNodes n (Set.range B.nodes) ∧ EquivGRD A B

theorem main :
    (∃ A : GRData 3, Set.range A.nodes = {-1, 0, 1, 2} ∧
      HasMZ A ∧ ¬ IsScaleOfGaussian A ∧ ¬ IsEquivToGaussian A) ∧
    (∃ A : GRData 5, Set.range A.nodes = {-8, -4, -1, 1, 4, 8} ∧ IsSymmetricGRD A ∧
      HasSymMZ A ∧ ¬ IsScaleOfSymGaussian A ∧ ¬ IsEquivToSymGaussian A) := by
  sorry

end OMA.S_arxiv_2211_09209_c2
