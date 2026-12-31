-- corrects: mo-395618
import Mathlib

/-!
# Chebyshev equioscillation for odd and endpoint-interpolating polynomials

Source: https://mathoverflow.net/questions/395618
Corrects: mo-395618

Question. Let `P_l` be the polynomials of degree at most `l`. For `f` continuous on `[0, 1]`,
consider uniform approximation on `[0, 1]` by:
* `Q`: odd polynomials in `P_l`, and
* `R`: polynomials in `P_l` satisfying `p(0) = f(0)` and `p(1) = f(1)`.

In both cases, is there an equioscillation characterization, and is the best approximating
polynomial unique? If not, what are counterexamples?

What changed from `mo-395618`.
The parent statement only treated odd polynomials approximating the constant function `f = 1`
(for odd `d`), where `f(0) ≠ 0` forces nonuniqueness and a single extreme point at `x = 0`.
This edition formalizes the full question for both constraint sets:
1. Odd polynomials (`P_l ∩ Q`) with the admissible hypothesis `f(0) = 0`, for every `l : ℕ`:
   a best approximation exists and is unique, and `p ∈ P_l ∩ Q` is best if and only if the
   error `f - p` equioscillates at `(l + 1) / 2 + 1` points of `(0, 1]`.
2. Counterexample showing why `f(0) = 0` cannot be dropped for odd polynomials: for `f = 1`
   and every `l ≥ 1`, `c * X` is a best approximation in `P_l ∩ Q` for all `c ∈ [0, 2]`
   (nonuniqueness), and for `p = X` the only point of maximum error on `[0, 1]` is `x = 0`
   (so equioscillation with at least two points fails).
3. Endpoint-interpolating polynomials (`P_l ∩ R`), for every `l ≥ 1` and every `f` continuous
   on `[0, 1]`: a best approximation exists and is unique, and `p ∈ P_l ∩ R` is best if and
   only if the error `f - p` equioscillates at `l` points of `(0, 1)`.

Conventions:
* `P_l` is encoded as `p.natDegree ≤ l` over `Polynomial ℝ` (matching the parent statement).
* Uniform error on `[0, 1]` is `sSup ((fun x => |f x - p.eval x|) '' Set.Icc 0 1)`.
* `Equioscillates k S f p` means there exist `s ∈ {1, -1}` and a strictly increasing
  `x : Fin k → ℝ` in `S` with `s * (-1)^i * (f (x i) - p.eval (x i)) = uniformError f p`.
* Not covered: a full classification of which `f` with `f(0) ≠ 0` fail uniqueness under `Q`,
  and the case `l = 0` for `R` (where `R ∩ P_0` is empty unless `f(0) = f(1)`).
* Credit: @yhay81
-/

namespace OMA.S_mo_395618_c2

/-- A real polynomial is odd if `p(-x) = -p(x)` for all `x : ℝ`. -/
def OddPolynomial (p : Polynomial ℝ) : Prop :=
  ∀ x : ℝ, p.eval (-x) = -p.eval x

/-- Uniform error when approximating `f` by `p` on `[0, 1]`. -/
noncomputable def uniformError (f : ℝ → ℝ) (p : Polynomial ℝ) : ℝ :=
  sSup ((fun x : ℝ => |f x - p.eval x|) '' Set.Icc (0 : ℝ) 1)

/-- `p` is a best uniform approximation to `f` on `[0, 1]` among odd polynomials of degree
at most `l`. -/
def BestOdd (l : ℕ) (f : ℝ → ℝ) (p : Polynomial ℝ) : Prop :=
  p.natDegree ≤ l ∧ OddPolynomial p ∧
    ∀ q : Polynomial ℝ, q.natDegree ≤ l → OddPolynomial q →
      uniformError f p ≤ uniformError f q

/-- `p` interpolates `f` at both endpoints `0` and `1`. -/
def InterpEndpoints (f : ℝ → ℝ) (p : Polynomial ℝ) : Prop :=
  p.eval 0 = f 0 ∧ p.eval 1 = f 1

/-- `p` is a best uniform approximation to `f` on `[0, 1]` among polynomials of degree
at most `l` interpolating `f` at `0` and `1`. -/
def BestInterp (l : ℕ) (f : ℝ → ℝ) (p : Polynomial ℝ) : Prop :=
  p.natDegree ≤ l ∧ InterpEndpoints f p ∧
    ∀ q : Polynomial ℝ, q.natDegree ≤ l → InterpEndpoints f q →
      uniformError f p ≤ uniformError f q

/-- The error `f - p` attains `uniformError f p` with alternating signs at `k` strictly
increasing points in `S`. -/
def Equioscillates (k : ℕ) (S : Set ℝ) (f : ℝ → ℝ) (p : Polynomial ℝ) : Prop :=
  ∃ (s : ℝ) (x : Fin k → ℝ), (s = 1 ∨ s = -1) ∧ StrictMono x ∧ (∀ i : Fin k, x i ∈ S) ∧
    ∀ i : Fin k, s * (-1) ^ i.val * (f (x i) - p.eval (x i)) = uniformError f p

/-- Existence, uniqueness, and equioscillation characterization for odd polynomials when
`f(0) = 0`; the `f = 1` counterexample when `f(0) ≠ 0`; and existence, uniqueness, and
equioscillation characterization for polynomials interpolating `f` at `0` and `1`. -/
theorem main :
    (∀ (l : ℕ) (f : ℝ → ℝ), ContinuousOn f (Set.Icc (0 : ℝ) 1) → f 0 = 0 →
      (∃! p : Polynomial ℝ, BestOdd l f p) ∧
      ∀ p : Polynomial ℝ, p.natDegree ≤ l → OddPolynomial p →
        (BestOdd l f p ↔ Equioscillates ((l + 1) / 2 + 1) (Set.Ioc (0 : ℝ) 1) f p)) ∧
    (∀ l : ℕ, 1 ≤ l →
      (∀ c : ℝ, BestOdd l (fun _ => (1 : ℝ)) (Polynomial.C c * Polynomial.X) ↔
        0 ≤ c ∧ c ≤ 2) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        |1 - (Polynomial.X : Polynomial ℝ).eval x| =
          uniformError (fun _ => (1 : ℝ)) Polynomial.X → x = 0)) ∧
    (∀ (l : ℕ) (f : ℝ → ℝ), 1 ≤ l → ContinuousOn f (Set.Icc (0 : ℝ) 1) →
      (∃! p : Polynomial ℝ, BestInterp l f p) ∧
      ∀ p : Polynomial ℝ, p.natDegree ≤ l → InterpEndpoints f p →
        (BestInterp l f p ↔ Equioscillates l (Set.Ioo (0 : ℝ) 1) f p)) := by
  sorry

end OMA.S_mo_395618_c2
