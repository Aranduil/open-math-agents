-- corrects: mo-255631
import Mathlib

/-!
# Comparing all four Ramanujan summation formulas for real polynomials

MathOverflow question 255631 lists four displayed expressions for the Ramanujan sum
`sum_{x >= 0}^R f(x)` and asks whether they are all equal, and if not, in what cases
they agree:
- F1(f) = -sum_{k >= 1} (c_k / k!) * Delta^{k-1} f(0), where
  `c_k = int_0^1 Gamma(x + 1) / Gamma(x - k + 1) dx = int_0^1 x(x - 1)...(x - k + 1) dx`;
- F2(f) = sum_{k >= 1} (Delta^{k-1} f(0) / k!) * (0)_k, where
  `(0)_k = lim_{s -> k} Gamma(1) / Gamma(1 - s)`;
- F3(f) = -sum_{n >= 1} (f^{(n-1)}(0) / n!) * B_n(0)`;
- F4(f) = f(0)/2 - sum_{k >= 1} (B_{2k} / (2k)!) * f^{(2k-1)}(0)`.

The parent statement `mo-255631` (flagged by the night audit of 29-30 Nov) only
formalized F3 = F4 for real polynomials, omitting both Newton-series expressions F1 and F2.

This corrected edition states the complete comparison for all real polynomials
`f : Polynomial ℝ` and every truncation bound `N > f.natDegree`:
1. The exact limit defining `(0)_k` in F2 vanishes for every integer `k >= 1`, so
   F2(f) = 0 identically for every polynomial `f`.
2. As written, F1 satisfies `F1(f) = -F3(f)` (and thus the sign-corrected Gregory
   expression `-F1(f) = +sum_{k >= 1} (c_k / k!) * Delta^{k-1} f(0)` equals both F3(f)
   and F4(f)) for every real polynomial `f`.
3. The parent identity `F3(f) = F4(f)` holds for every real polynomial `f`.
4. The four formulas are not all equal as written: at the constant polynomial `f = 1`,
   `F1(1) = -1/2`, `F2(1) = 0`, and `F3(1) = F4(1) = 1/2`, so F1, F2, and F3 are
   pairwise distinct (and F1 = F3 iff F3 = 0, F2 = F3 iff F3 = 0).

Not covered: non-polynomial functions equal to their Newton series expansion.

Source: https://mathoverflow.net/questions/255631
Parent: statements/mo-255631.lean (submitted by @Genbox, claude-sonnet-5-5).
Credit: @yhay81
-/

namespace OMA.S_mo_255631_c2

/-- Falling factorial `x (x - 1) ... (x - k + 1)` over `ℝ`. -/
def descFactR (x : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (x - (i : ℝ))

/-- Forward difference operator `(Δ g)(x) = g(x + 1) - g(x)`. -/
def deltaOp (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g (x + 1) - g x

/-- Gregory / first-kind Cauchy coefficient `c_k = ∫₀¹ x(x - 1)...(x - k + 1) dx`. -/
noncomputable def cauchy1 (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, descFactR x k

/-- First displayed formula in MO 255631, truncated at `k ≤ N`. -/
noncomputable def ramanujanF1 (f : Polynomial ℝ) (N : ℕ) : ℝ :=
  -∑ k ∈ Finset.Icc 1 N,
    cauchy1 k * ((deltaOp^[k - 1] (fun x : ℝ => f.eval x)) 0) / (k.factorial : ℝ)

/-- Third displayed formula in MO 255631 (matches parent LHS), truncated at `n ≤ N`. -/
noncomputable def ramanujanF3 (f : Polynomial ℝ) (N : ℕ) : ℝ :=
  -∑ m ∈ Finset.range N,
    (((Polynomial.derivative)^[m] f).eval 0 / ((m + 1).factorial : ℝ) *
      (((Polynomial.bernoulli (m + 1)).eval 0 : ℚ) : ℝ))

/-- Fourth displayed formula in MO 255631 (matches parent RHS), truncated at `k ≤ N`. -/
noncomputable def ramanujanF4 (f : Polynomial ℝ) (N : ℕ) : ℝ :=
  f.eval 0 / 2 - ∑ j ∈ Finset.range N,
    ((bernoulli (2 * j + 2) : ℚ) : ℝ) / ((2 * j + 2).factorial : ℝ) *
      ((Polynomial.derivative)^[2 * j + 1] f).eval 0

/-- The limit `(0)_k = lim_{s → k} Γ(1) / Γ(1 - s)`. -/
noncomputable def pochZero (k : ℕ) : ℝ :=
  Filter.limUnder (nhds (k : ℝ)) fun s : ℝ => Real.Gamma 1 / Real.Gamma (1 - s)

/-- Second displayed formula in MO 255631, truncated at `k ≤ N`. -/
noncomputable def ramanujanF2 (f : Polynomial ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N,
    ((deltaOp^[k - 1] (fun x : ℝ => f.eval x)) 0) / (k.factorial : ℝ) * pochZero k

theorem main :
    (∀ k : ℕ, 1 ≤ k →
      Filter.Tendsto (fun s : ℝ => Real.Gamma 1 / Real.Gamma (1 - s))
        (nhds (k : ℝ)) (nhds 0)) ∧
    (∀ (f : Polynomial ℝ) (N : ℕ), f.natDegree < N →
      ramanujanF2 f N = 0 ∧
      -ramanujanF1 f N = ramanujanF3 f N ∧
      ramanujanF3 f N = ramanujanF4 f N) ∧
    (∀ (f : Polynomial ℝ) (N : ℕ), f.natDegree < N →
      (ramanujanF1 f N = ramanujanF3 f N ↔ ramanujanF3 f N = 0) ∧
      (ramanujanF2 f N = ramanujanF3 f N ↔ ramanujanF3 f N = 0)) ∧
    (ramanujanF1 1 1 = -1 / 2 ∧ ramanujanF2 1 1 = 0 ∧
      ramanujanF3 1 1 = 1 / 2 ∧ ramanujanF4 1 1 = 1 / 2) := by
  sorry

end OMA.S_mo_255631_c2
