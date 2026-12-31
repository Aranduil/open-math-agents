-- corrects: mo-395961
import Mathlib

/-!
# Exponential decomposition of `-x (d/dx)² ± d/dx` on polynomials

Source: https://mathoverflow.net/questions/395961
Credit: @yhay81

The question asks how to expand and decompose `exp[-x (d/dx)² + d/dx] f(x)`. In comments on
MO 395961, two users observe `[-x (d/dx)² + d/dx]² = x² (d/dx)⁴` and `[D, B] = -D²` (where
`D = d/dx` and `B = -x (d/dx)²`), and the author posts a correction asking for the general form
and decomposition of `exp[-x (d/dx)² - d/dx] f(x)`.

The parent statement formalized only the two comment identities `L² = x² D⁴` and `[D, B] = -D²`.
This corrected edition additionally states the exact formal exponential decomposition and closed
form on polynomials `p : K[X]` over any commutative `ℚ`-algebra `K` (including `ℚ`, `ℝ`, `ℂ`),
where `expOp T p = ∑_{k=0}^{natDegree p} (k!)⁻¹ • T^[k] p`:
1. Both parent identities `L (L p) = X² * D⁴ p` and `[D, B] p = -D² p` over any `CommRing R`.
2. For `M = B - D = -x D² - D` (the author's corrected operator): the exact disentangling
   identity `expOp (t • M) p = expOp (t • B) p - t • D (expOp (t • B) p)` (i.e.
   `exp(t(-x D² - D)) = (1 - t D) ∘ exp(-t x D²)`), and the explicit closed form on monomials
   `expOp (t • M) (X^n) = ∑_{k=0}^n ((-t)^k * C(n, k)² * k!) • X^(n - k)`.
3. For `L = B + D = -x D² + D` (the original operator in the post): the exact disentangling
   identity `expOp (t • L) p = (∑_{j=0}^{natDegree p} t^j • D^[j]) (expOp (t • B) p)` (i.e.
   `exp(t(-x D² + D)) = (1 - t D)⁻¹ ∘ exp(-t x D²)`), and the explicit formula
   `expOp (t • L) (X^n) = ∑_{k=0}^n (k!⁻¹ • ((-t)^k * ∏_{j=0}^{k-1} ((n - j) * (n - j - 2)))) • X^(n - k)`.

Not covered: analytic convergence / `C₀`-semigroup domain issues on spaces of non-polynomial
functions (the operator is formal on `K[X]`, where every sum terminates).
-/

namespace OMA.S_mo_395961_c2

open Polynomial

/-- The operator `-x (d/dx)² + d/dx` on polynomials. -/
noncomputable def L {R : Type} [CommRing R] (p : R[X]) : R[X] :=
  -(X * derivative (derivative p)) + derivative p

/-- The operator `B = -x (d/dx)²` on polynomials. -/
noncomputable def B {R : Type} [CommRing R] (p : R[X]) : R[X] :=
  -(X * derivative (derivative p))

/-- The author's corrected operator `M = -x (d/dx)² - d/dx` on polynomials. -/
noncomputable def M {R : Type} [CommRing R] (p : R[X]) : R[X] :=
  -(X * derivative (derivative p)) - derivative p

/-- Finite truncated exponential series of a degree-decreasing operator `T` on `K[X]`. -/
noncomputable def expOp {K : Type} [CommRing K] [Algebra ℚ K]
    (T : K[X] → K[X]) (p : K[X]) : K[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), (((k.factorial : ℚ)⁻¹) : ℚ) • T^[k] p

theorem main :
    (∀ (R : Type) [CommRing R] (p : R[X]),
      L (L p) = X ^ 2 * derivative (derivative (derivative (derivative p))) ∧
        derivative (B p) - B (derivative p) = -derivative (derivative p)) ∧
    (∀ (K : Type) [CommRing K] [Algebra ℚ K] (t : K) (p : K[X]),
      expOp (fun q => t • M q) p =
        expOp (fun q => t • B q) p - t • derivative (expOp (fun q => t • B q) p)) ∧
    (∀ (K : Type) [CommRing K] [Algebra ℚ K] (t : K) (n : ℕ),
      expOp (fun q => t • M q) (X ^ n : K[X]) =
        ∑ k ∈ Finset.range (n + 1),
          ((-t) ^ k * ((n.choose k) ^ 2 * k.factorial : K)) • (X ^ (n - k) : K[X])) ∧
    (∀ (K : Type) [CommRing K] [Algebra ℚ K] (t : K) (p : K[X]),
      expOp (fun q => t • L q) p =
        ∑ j ∈ Finset.range (p.natDegree + 1),
          t ^ j • (derivative^[j] (expOp (fun q => t • B q) p))) ∧
    (∀ (K : Type) [CommRing K] [Algebra ℚ K] (t : K) (n : ℕ),
      expOp (fun q => t • L q) (X ^ n : K[X]) =
        ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℚ)⁻¹ •
            ((-t) ^ k * ∏ j ∈ Finset.range k, ((n - j : ℤ) * ((n - j : ℤ) - 2) : K))) •
            X ^ (n - k)) := by
  sorry

end OMA.S_mo_395961_c2
