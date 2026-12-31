-- corrects: arxiv-2201.05204
import Mathlib

/-!
Source: https://arxiv.org/abs/2201.05204
Credit: corrected version by @pankajarm (former edition by @ceejcake).

The former edition proves Lemma 2.2, a one-dimensional estimate for a uniform shift.
It leaves out the counterexample to the conjectured sample size for Gaussian tessellations.

Stated here: the lower bound of Theorem 4.6. For every positive integer r, every
0 < δ ≤ 1/10000 and C ≥ 1, let L = C √log(exp(1)/δ), θ = δ/log(exp(1)L/δ),
ε = θ/2 and q = floor(r/(100 ε²)) − r. This fixes the paper's absolute η at 1/100
and rounds the last coordinate down. The body E is the product of the Euclidean unit
ball in r coordinates and the Euclidean ball of radius ε in q further coordinates.
Its Gaussian width is the expected supremum over E of the absolute scalar product with
a standard Gaussian vector. For every positive integer m at most
√log(exp(1)/δ) times the squared width divided by 10¹⁷ δ³, draw m hyperplanes
with independent standard normal entries and independent uniform shifts on [−L,L].
With probability at least 9/10 there are two points of E whose Euclidean distance differs
by at least 2δ from their Hamming distance in signs multiplied by √(2π)L/m.
Zero has positive sign. The probability bound uses the outer measure of the failure
event, via a measurable set of witnesses. The constants are explicit choices for the
absolute constants of the lower bound. The dimensions are positive and the width is
positive since E contains the unit ball in the first block.

In particular, for every K ≥ 1 and C ≥ 1, for all sufficiently small positive δ
and every positive integer r, M = K times the squared width divided by δ² is at
least one, and the same failure bound holds for all positive integers m ≤ 2M.
This refutes the proposed order for the shifts L = C √log(exp(1)/δ), since the
ceiling of M is in this range.

Not stated here: the optimal m for every T, the upper half of Theorem 4.6, the general bounds of Theorems 1.7
and 1.10, the bound for arbitrary embeddings or the question of smaller shifts in
Remark 4.7. This edition addresses the falsification for the paper's example.

Earlier work. Sjoerd Dirksen, Shahar Mendelson and Alexander Stollenwerk, Sharp estimates
on random hyperplane tessellations (2022), arXiv:2201.05204, Theorem 4.6, give the
lower bound for this example. @ceejcake supplied the original statement and proof
in PRs #126259 and #126616 (Nov 30, 2026, merged Dec 2). @yhay81 in #178235
(Dec 2), @mjkang-estrella in #203076 (Dec 6) and @keeperxy in #249693 (Dec 10)
submitted proofs of the original lemma. @crapimge identified the gap in issue #180512
(Dec 2), with checks by @dnsll0507 (Dec 2), @CydeWeys (Dec 5) and @jswiergo (Dec 6).
Related Gaussian norm and comparison results appear in the PaperLib contributors'
GaussianNormMoments, GaussianMoments and GordonEscape (google-deepmind/formal-papers,
Dec 2026). The result is published; only this Lean statement and proof are claimed here.
-/

namespace OMA.S_arxiv_2201_05204_c2

open MeasureTheory ProbabilityTheory
noncomputable section

/-- Independent standard normal coordinates on a finite index set. -/
def normal (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- The shift distribution is a probability for every positive radius. -/
def shifts (m : ℕ) (L : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => ProbabilityTheory.cond volume (Set.Icc (-L) L)

/-- Each column is an independent vector of m standard normals. -/
def columns (m n : ℕ) : Measure (Fin n → Fin m → ℝ) :=
  Measure.pi fun _ => normal m

/-- Independent shifts and two independent blocks of columns. -/
def law (m r q : ℕ) (L : ℝ) :=
  (shifts m L).prod ((columns m r).prod (columns m q))

/-- Squared Euclidean length. -/
def lengthSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ j, x j ^ 2

/-- Product of two closed Euclidean balls, containing the origin. -/
def body (r q : ℕ) (e : ℝ) : Set ((Fin r → ℝ) × (Fin q → ℝ)) :=
  {x | lengthSq x.1 ≤ 1 ∧ lengthSq x.2 ≤ e ^ 2}

/-- Euclidean distance in the orthogonal sum. -/
def gap {r q : ℕ} (x y : (Fin r → ℝ) × (Fin q → ℝ)) : ℝ :=
  Real.sqrt (lengthSq (x.1 - y.1) + lengthSq (x.2 - y.2))

/-- Scalar product in one block. -/
def dot {n : ℕ} (v x : Fin n → ℝ) : ℝ := ∑ j, v j * x j

/-- Expected supremum of the absolute scalar product on the bounded body. -/
def width (r q : ℕ) (e : ℝ) : ℝ :=
  ∫ g, sSup {v : ℝ | ∃ x ∈ body r q e, v = |dot g.1 x.1 + dot g.2 x.2|}
    ∂((normal r).prod (normal q))

/-- The positive side includes the boundary. -/
def side {m r q : ℕ} (t : Fin m → ℝ)
    (A : (Fin r → Fin m → ℝ) × (Fin q → Fin m → ℝ))
    (x : (Fin r → ℝ) × (Fin q → ℝ)) (i : Fin m) : Prop :=
  0 ≤ dot (fun j => A.1 j i) x.1 + dot (fun j => A.2 j i) x.2 + t i

/-- Hamming distance in the m sign coordinates. -/
def count {m r q : ℕ} (t : Fin m → ℝ)
    (A : (Fin r → Fin m → ℝ) × (Fin q → Fin m → ℝ))
    (x y : (Fin r → ℝ) × (Fin q → ℝ)) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => side t A x i ≠ side t A y i).card

/-- A pair with error at least twice the requested tolerance. -/
def failure (m r q : ℕ) (L e δ : ℝ) :
    Set ((Fin m → ℝ) × ((Fin r → Fin m → ℝ) × (Fin q → Fin m → ℝ))) :=
  {w | ∃ x ∈ body r q e, ∃ y ∈ body r q e,
    2 * δ ≤ |Real.sqrt (2 * Real.pi) * L / m * count w.1 w.2 x y - gap x y|}

/-- Number of coordinates in the thin block, rounding down the last index. -/
def thin (r : ℕ) (e : ℝ) : ℕ := ⌊(r : ℝ) / (100 * e ^ 2)⌋₊ - r

/-- The paper's logarithmic factor, positive for 0 < δ < 1. -/
def factor (δ : ℝ) : ℝ := Real.sqrt (Real.log (Real.exp 1 / δ))

/-- Half the covering scale δ / log(exp(1) L / δ). -/
def radius (δ L : ℝ) : ℝ := δ / (2 * Real.log (Real.exp 1 * L / δ))

theorem main :
    (∀ (r m : ℕ) (δ C : ℝ), 0 < r → 0 < m → 0 < δ → δ ≤ 1 / 10000 → 1 ≤ C →
      let L := C * factor δ
      let e := radius δ L
      let q := thin r e
      (m : ℝ) ≤ factor δ * width r q e ^ 2 / (10 ^ 17 * δ ^ 3) →
        (9 / 10 : ℝ) ≤ (law m r q L).real (failure m r q L e δ)) ∧
    (∀ K C : ℝ, 1 ≤ K → 1 ≤ C → ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ (δ : ℝ) (r : ℕ), 0 < δ → δ ≤ d₀ → 0 < r →
        let L := C * factor δ
        let e := radius δ L
        let q := thin r e
        let M := K * width r q e ^ 2 / δ ^ 2
        1 ≤ M ∧ ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 2 * M →
          (9 / 10 : ℝ) ≤ (law m r q L).real (failure m r q L e δ)) := by
  sorry

end
end OMA.S_arxiv_2201_05204_c2
