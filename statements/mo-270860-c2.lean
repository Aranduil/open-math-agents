-- corrects: mo-270860
import Mathlib

/-!
# Analytical eigenvalues and eigenvectors of the `2n × 2n` skew-coupled tridiagonal matrix

Source: https://mathoverflow.net/questions/270860
Formalization: original parent statement (`n = 1` case) AI-generated with Codex, submitted by @Genbox.
Credit: @yhay81

The question asks to find analytically all eigenvalues and eigenvectors of the `2n × 2n` complex
tridiagonal matrix `M = i · T` with `(2k, 2k+1) = a`, `(2k+1, 2k) = b`, `(2k+1, 2k+2) = c`, and
`(2k+2, 2k+1) = -c` (`a, b, c ∈ ℝ`). A comment notes that for `c = 0`, `M` is block diagonal with
eigenvalues `± i √(ab)` each of multiplicity `n`.

The parent statement formalized only the `2 × 2` case `n = 1`.
This corrected edition states:
1. The parent `n = 1` statement verbatim.
2. The exact characteristic polynomial for all `n ≥ 1` and all `a, b, c ∈ ℝ`, `μ ∈ ℂ`:
   `det(μ I - matM n a b c) = (-1)^n · pPoly a b c (-μ²) n`, where `pPoly` obeys the
   three-term recurrence `p₀ = 1`, `p₁ = q - ab`,
   `p_{k+2} = (q - ab + c²) p_{k+1} + ab c² p_k`.
3. The exact trigonometric (Chebyshev) closed form of `pPoly` for all `n ≥ 1`, `a, b, c ∈ ℝ`,
   and `μ, r, θ ∈ ℂ` with `r² = -ab c²` and `-μ² - ab + c² = 2 r cos θ`:
   `sin θ · pPoly a b c (-μ²) n = r^(n-1) (r sin((n+1) θ) - c² sin(n θ))`
   (giving the exact eigenvalue quantization condition `r sin((n+1) θ) = c² sin(n θ)` when
   `sin θ ≠ 0`).
4. Explicit division-free closed-form nonzero eigenvectors `eigVec n a b c μ` for every
   `n ≥ 1`, `a, b, c ∈ ℝ`, and `μ ∈ ℂ` with `a ≠ 0`, `c ≠ 0`, `μ ≠ 0`, and
   `pPoly a b c (-μ²) n = 0` (note that `pPoly a b c 0 n = (-ab)^n`, so `μ = 0` is never an
   eigenvalue when `a ≠ 0` and `b ≠ 0`).
5. The degenerate cases: for `c = 0`, `det(μ I - matM n a b 0) = (μ² + ab)^n` together with
   `n` linearly independent explicit eigenvectors for each root of `μ² = -ab` (when `a ≠ 0`);
   and for `a = 0` or `b = 0`, `det(μ I - matM n a b c) = μ² (μ² - c²)^(n-1)`.

Not covered: explicit closed-form algebraic radicals for the roots `θ` of the secular equation
`r sin((n+1) θ) = c² sin(n θ)` for general `n ≥ 3` (and explicit eigenvectors for the degenerate
cases `a = 0` or `b = 0`).
-/

namespace OMA.S_mo_270860_c2

/-- The parent `2 × 2` matrix (`n = 1`), preserved verbatim from `mo-270860`. -/
def M (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I * a; Complex.I * b, 0]

/-- The `2n × 2n` non-symmetric complex tridiagonal matrix from MO 270860. -/
def matM (n : ℕ) (a b c : ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  fun i j =>
    if i.val % 2 = 0 ∧ j.val = i.val + 1 then Complex.I * a
    else if i.val % 2 = 1 ∧ j.val + 1 = i.val then Complex.I * b
    else if i.val % 2 = 1 ∧ j.val = i.val + 1 then Complex.I * c
    else if i.val % 2 = 0 ∧ j.val + 1 = i.val then -Complex.I * c
    else 0

/-- Characteristic-polynomial recurrence `p₀ = 1`, `p₁ = q - ab`,
`p_{k+2} = (q - ab + c²) p_{k+1} + ab c² p_k`. -/
def pPoly (a b c : ℝ) (q : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => q - (a : ℂ) * b
  | k + 2 =>
    (q - (a : ℂ) * b + (c : ℂ) ^ 2) * pPoly a b c q (k + 1) +
      (a : ℂ) * b * (c : ℂ) ^ 2 * pPoly a b c q k

/-- Explicit division-free eigenvector corresponding to a root `μ` of `pPoly a b c (-μ²) n = 0`. -/
def eigVec (n : ℕ) (a b c : ℝ) (μ : ℂ) : Fin (2 * n) → ℂ :=
  fun i =>
    let k := i.val / 2
    let ac : ℂ := (a : ℂ) * c
    let q : ℂ := -μ ^ 2
    if i.val % 2 = 0 then
      μ * ac ^ (n - k) * pPoly a b c q k
    else
      Complex.I * ((b : ℂ) * ac ^ (n - k) * pPoly a b c q k +
        (c : ℂ) * ac ^ (n - 1 - k) * pPoly a b c q (k + 1))

/-- Block-supported eigenvector family for the `c = 0` case (`k ∈ Fin n`). -/
def blockVec (n : ℕ) (a : ℝ) (μ : ℂ) (k : Fin n) : Fin (2 * n) → ℂ :=
  fun i =>
    if i.val = 2 * k.val then Complex.I * a
    else if i.val = 2 * k.val + 1 then μ
    else 0

theorem main :
    (∀ a b : ℝ, a ≠ 0 → ∀ lam : ℂ, lam ^ 2 = -(a : ℂ) * b →
      let v : Fin 2 → ℂ := ![Complex.I * a, lam]
      v ≠ 0 ∧ (M a b).mulVec v = lam • v) ∧
    (∀ (n : ℕ) (a b c : ℝ) (μ : ℂ), 1 ≤ n →
      (Matrix.scalar (Fin (2 * n)) μ - matM n a b c).det =
        (-1 : ℂ) ^ n * pPoly a b c (-μ ^ 2) n) ∧
    (∀ (n : ℕ) (a b c : ℝ) (μ r θ : ℂ), 1 ≤ n →
      r ^ 2 = -(a : ℂ) * b * (c : ℂ) ^ 2 →
      -μ ^ 2 - (a : ℂ) * b + (c : ℂ) ^ 2 = 2 * r * Complex.cos θ →
      Complex.sin θ * pPoly a b c (-μ ^ 2) n =
        r ^ (n - 1) * (r * Complex.sin ((n + 1 : ℕ) * θ) - (c : ℂ) ^ 2 * Complex.sin (n * θ))) ∧
    (∀ (n : ℕ) (a b c : ℝ) (μ : ℂ), 1 ≤ n → a ≠ 0 → c ≠ 0 → μ ≠ 0 →
      pPoly a b c (-μ ^ 2) n = 0 →
      eigVec n a b c μ ≠ 0 ∧ (matM n a b c).mulVec (eigVec n a b c μ) = μ • eigVec n a b c μ) ∧
    (∀ (n : ℕ) (a b : ℝ) (μ : ℂ), 1 ≤ n →
      (Matrix.scalar (Fin (2 * n)) μ - matM n a b 0).det = (μ ^ 2 + (a : ℂ) * b) ^ n ∧
      (a ≠ 0 → μ ^ 2 = -(a : ℂ) * b →
        LinearIndependent ℂ (blockVec n a μ) ∧
        ∀ k : Fin n, (matM n a b 0).mulVec (blockVec n a μ k) = μ • blockVec n a μ k)) ∧
    (∀ (n : ℕ) (a b c : ℝ) (μ : ℂ), 1 ≤ n → (a = 0 ∨ b = 0) →
      (Matrix.scalar (Fin (2 * n)) μ - matM n a b c).det =
        μ ^ 2 * (μ ^ 2 - (c : ℂ) ^ 2) ^ (n - 1)) := by
  sorry

end OMA.S_mo_270860_c2
