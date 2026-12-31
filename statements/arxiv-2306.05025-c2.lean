-- corrects: arxiv-2306.05025
import Mathlib

/-!
# The Jacobi continued fraction from the multiples of a point on an elliptic curve

Source: https://arxiv.org/abs/2306.05025 (Paul Barry, Integer sequences from elliptic curves),
Section 3, the conjecture after "In the reverse direction". The site's text: "In reverse, given the
coordinates of the multiples of an integer point on such an elliptic curve, we conjecture the form
of a continued fraction generating function that expands to give a sequence with the above
properties."

Credit: @pankajarm

For `E = E(a,b,c,d) : y² + axy + by = x³ + cx² + dx` with `b ≠ 0` and nonzero discriminant, and
`(x_n, y_n)` the coordinates of the multiples of `(0,0)`, the conjecture says that
`g(x) = 2b⁴x / (√(Ax⁴+Bx³+Cx²+Dx+1) + Fx² + Gx - 1)` is the Jacobi continued fraction
`1/(1 - α₀x - β₁x²/(1 - α₁x - β₂x²/(1 - α₂x - ⋯)))` with `α₀ = 1`, `α₁ = -1`,
`α_n = b y_{n-1}/x_{n-1} - (d+1)` for `n ≥ 2`, `β₁ = 1` and `β_{n+1} = -b² x_n` for `n ≥ 1`,
and that `g` has the properties of the paper's first part (the "above properties" of the site's
text). With `s_k` the coefficients of `g`, `h_n = det (s_{i+j})_{0 ≤ i,j ≤ n}` and `h*_n` the same
determinant with the last column moved on by one (`s_{i+n+1}` in place of `s_{i+n}`):
1. every `s_k` is an integer;
2. `h_n h_{n-4} = b⁸ h_{n-1} h_{n-3} + b⁸ (abd - b²c + d²) h_{n-2}²` for `n ≥ 4` (Somos-4);
3. `x_n = -h_{n-1} h_{n+1} / (b² h_n²)` for `n ≥ 1`;
4. `y_n = -h_{n-1} h_{n+1} / (b³ h_n²) · (h*_{n+1}/h_{n+1} - h*_n/h_n + d + 1)` for `n ≥ 1`.
All five are stated in the theorem below.

What this edition changes: the parent read `(x_n, y_n)` as the coordinates of `n(0,0)` with
`(x_0, y_0) = (0, 0)` added by hand, so that `x_1 = x_0 = 0`, `β₂ = 0` and `α₂` divides by zero;
its merged disproof (pull request 245636, by bigdegenenergy) refutes that reading. In the source
the index starts at the point itself: `(x_0, y_0) = (0,0)` is `1·(0,0)` and `x_n` is the
x-coordinate of `(n+1)(0,0)`, as the source's formula `x_n = -h_{n-1}h_{n+1}/(b²h_n²)` and the
expansion of `g` show; the site's review of the parent (13 December 2026) says the same. Here
`(x n, y n)` are the coordinates of `(n+1) • (0,0)` for every `n`. All other definitions are those of
the parent statement (by marcusbuffett), unchanged.

Formalization notes:
* The statement assumes that every multiple `(n+1) • (0,0)` is an affine point, that is, that
  `(0,0)` has infinite order. This is needed: if `(0,0)` has finite order `m` (then `m ≥ 3`, since
  `b ≠ 0`), the point `(m-1)(0,0) = -(0,0)` has `x = 0`, so `β_{m-1} = 0` and the fraction stops.
  It is then a rational function, while `g` is not, because the quartic under the root has
  discriminant `2⁸ b¹² Δ ≠ 0` (an identity checked by computer algebra) and so is not the square
  of a polynomial. The formulas would also need coordinates of `m(0,0)`, which is the zero point.
* As in the parent, the continued fraction is encoded by its tails `tail n`, each a power series
  with `tail n * (1 - αₙ x - βₙ₊₁ x² tail (n+1)) = 1`, and the equality with `g` is
  cross-multiplied; the square root is the power series with constant coefficient `1`.

Earlier work: the Somos-4 property of the Hankel transform (clause 2, Barry's Conjecture 2 in the
same paper) is proved in arXiv:2608.08703 (Hankel Transform and `(α, β)` Somos-4 Sequences),
Section 5. The link between Hankel determinants and the coefficients of a Jacobi continued
fraction used for clauses 2 to 4 is Heilermann's classical formula (1846).
Google DeepMind's formal-papers library has had two general theorems behind clauses 1, 3 and 4
in Lean since 4 December 2026 (PaperLib/RingTheory/LaurentSeries/JacobiContinuedFraction.lean,
commit 73c76b4ba558, where the first is called van der Poorten's discrete Toda J-fraction
theorem): isJacobiFraction_discreteTodaTail, the Jacobi fraction of the square root of a quartic
without linear term, when the coefficients follow the discrete Toda recursion; and
jacobi_d_eq_det_hankel_ratio with jacobi_v_eq_borderedHankelDet_sub, the Hankel quotients of any
Jacobi fraction. Clauses 3 and 4 follow from clause 1 with the latter. Clause 1 follows from the
former after three more steps that the library does not contain: the addition law on the curve
is that recursion with U = -b⁴ from depth 2 on, a shift removes the linear term, and the first
two steps of the fraction are outside the recursion. Integrality and clause 2 are not there.
This proof was written independently and uses neither.
Earlier still, Vladimir Reshetnikov's report "Elliptic addition and Jacobi continued fractions"
(dated 19 September 2026; github.com/VladimirReshetnikov/ProveIt, commit dc54c3cb3ff8 of
24 September 2026, SetTheory/Cardinals/docs/reports/hankel-determinants/somos-and-elliptic/
elliptic-addition-and-jacobi-fractions) gives a complete written proof of Conjectures 3 and 4 with
(n+1)P and P of infinite order, including integer coefficients (clause 1) and the Somos-4
relation (clause 2), recovered from Liu, Wang and Zhang; it claims no formalization.
Later, a complete written proof of Barry's Conjectures 3 and 4 (the continued fraction and clauses 3
and 4 here), with the same reading of the index, was published by estirner
(github.com/estirner/barry-elliptic-jfraction, README.md, commit 1bc5803d96b0 of 7 December
2026), by quadratic equations for the successive tails and the chord through P; it has no Lean.
Its Remark 2 also proves that the coefficients are integers (clause 1), and its Remark 3 derives
Conjecture 2 again (clause 2).
Only the Lean statement and its Lean proof are claimed here.
-/

namespace OMA.S_arxiv_2306_05025_c2

open PowerSeries

def curve (a b c d : ℤ) : WeierstrassCurve.Affine ℚ :=
  ⟨a, c, b, d, 0⟩

def basePoint (a b c d : ℤ) (h : (curve a b c d).Δ ≠ 0) :
    (curve a b c d).Point :=
  .some 0 0 ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero h).mp
    (by rw [WeierstrassCurve.Affine.equation_iff]; simp [curve]))

/-- `(x n, y n)` are the affine coordinates of `(n+1)` times the point `P`, for every `n`. -/
def Coordinates {W : WeierstrassCurve.Affine ℚ} (P : W.Point)
    (x y : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, ∃ h : W.Nonsingular (x n) (y n), (n + 1) • P = .some (x n) (y n) h

def A (a b c d : ℚ) : ℚ :=
  a^2*b^2*(d+1)^2 - 2*a*b*(2*b^4+b^2*c*(d+1)-(d+1)^3) +
    b^4*(c^2-4*(2*d+1)) - 2*b^2*c*(d+1)^2 + (d+1)^4

def B (a b c d : ℚ) : ℚ :=
  2*(a^2*b^2*(d+1) + a*b*(3*(d+1)^2-b^2*c) -
    2*(b^4+b^2*c*(d+1)-(d+1)^3))

def D (a b _c d : ℚ) : ℚ := 2*(a*b+2*(d+1))

def quadratic (a b c d : ℚ) : ℚ :=
  a^2*b^2 + 6*a*b*(d+1) - 2*(b^2*c-3*(d+1)^2)

def F (a b c d : ℚ) : ℚ := -(a*b*(d+1)+2*b^4-b^2*c+(d+1)^2)

def G (a b _c d : ℚ) : ℚ := 2*(b^4-d-1)-a*b

noncomputable def radicand (a b c d : ℚ) : PowerSeries ℚ :=
  C (A a b c d) * X^4 + C (B a b c d) * X^3 + C (quadratic a b c d) * X^2 +
    C (D a b c d) * X + 1

/-- The displayed formula for `αₙ`, with rational division. A zero Jacobi
numerator makes the subsequent tail irrelevant. -/
def alpha (b d : ℚ) (x y : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => -1
  | n + 2 => b * y (n + 1) / x (n + 1) - (d + 1)

/-- The coefficient at depth `n` is the paper's `βₙ₊₁`. -/
def beta (b : ℚ) (x : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => -b^2 * x (n + 1)

/-- The reciprocal equations encode the successive tails of the formal Jacobi fraction. -/
def IsJacobiFraction (b d : ℚ) (x y : ℕ → ℚ)
    (tail : ℕ → PowerSeries ℚ) : Prop :=
  ∀ n, tail n * (1 - C (alpha b d x y n) * X -
    C (beta b x n) * X^2 * tail (n + 1)) = 1

/-- The Hankel determinant `det (coeff (i+j) g)_{0 ≤ i,j ≤ n}`. -/
noncomputable def hankel (g : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (Matrix.of fun i j : Fin (n + 1) => coeff ((i : ℕ) + j) g).det

/-- The same determinant with the last column moved on by one. -/
noncomputable def hankelStar (g : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (Matrix.of fun i j : Fin (n + 1) =>
    coeff ((i : ℕ) + if (j : ℕ) < n then (j : ℕ) else n + 1) g).det

/-- Barry's conjecture, with `(xₙ, yₙ)` the coordinates of `(n+1)(0,0)`. -/
theorem main :
    ∀ (a b c d : ℤ) (h : (curve a b c d).Δ ≠ 0), b ≠ 0 →
      ∀ x y : ℕ → ℚ, Coordinates (basePoint a b c d h) x y →
      ∃ (s : PowerSeries ℚ) (tail : ℕ → PowerSeries ℚ),
        constantCoeff s = 1 ∧ s^2 = radicand a b c d ∧
        IsJacobiFraction b d x y tail ∧
        tail 0 * (s + C (F a b c d) * X^2 + C (G a b c d) * X - 1) =
          C (2 * (b : ℚ)^4) * X ∧
        (∀ k : ℕ, ∃ z : ℤ, coeff k (tail 0) = z) ∧
        (∀ n : ℕ, 4 ≤ n → hankel (tail 0) n * hankel (tail 0) (n - 4) =
          (b : ℚ)^8 * hankel (tail 0) (n - 1) * hankel (tail 0) (n - 3) +
          (b : ℚ)^8 * (a * b * d - b^2 * c + d^2) * hankel (tail 0) (n - 2) ^ 2) ∧
        (∀ n : ℕ, 1 ≤ n → x n =
          -(hankel (tail 0) (n - 1) * hankel (tail 0) (n + 1)) /
            ((b : ℚ)^2 * hankel (tail 0) n ^ 2)) ∧
        (∀ n : ℕ, 1 ≤ n → y n =
          -(hankel (tail 0) (n - 1) * hankel (tail 0) (n + 1)) /
            ((b : ℚ)^3 * hankel (tail 0) n ^ 2) *
          (hankelStar (tail 0) (n + 1) / hankel (tail 0) (n + 1) -
            hankelStar (tail 0) n / hankel (tail 0) n + d + 1)) := by
  sorry

end OMA.S_arxiv_2306_05025_c2
