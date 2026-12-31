import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Bounding `h_3(D)` by number of points on an elliptic curve

Source: https://mathoverflow.net/questions/468422
Reference: H. A. Helfgott and A. Venkatesh, *Integral points on elliptic curves and
3-torsion in class groups*, J. Amer. Math. Soc. 19 (2006), 527–550 (arXiv:math/0405180),
Section 4, proof of Theorem 4.2, equations (4.3)–(4.4).

For an imaginary quadratic number field `K` of discriminant `-D < 0`, let
`h₃(K) = #(Cl(𝓞 K)[3])` denote the size of the 3-torsion subgroup of its ideal class group.
For each integer `δ ≥ 1`, let `E_{-D δ^2}` denote the Mordell elliptic curve
`y^2 = x^3 - D δ^2`.

Helfgott and Venkatesh show via Minkowski's bound that `h₃(K)` is bounded above by the
number of integral points `(x, y)` on the curves `E_{-D δ^2}` with `1 ≤ δ ≪ D^{1/4}`
and `|x| ≪ D^{1/2}`, `|y| ≪ D^{3/4}`. Here we state this bound with explicit absolute
constants (`δ ≤ 5 D^{1/4}`, `|x| ≤ 3 D^{1/2}`, `|y| ≤ 5 D^{3/4}`), accounting for the
trivial ideal class (`+ 1`, which corresponds to `δ = 0` on the singular curve `y^2 = x^3`).
-/

open scoped BigOperators

namespace OMA.S_mo_468422

/-- The size of the 3-torsion subgroup `Cl(𝓞 K)[3]` of the ideal class group of `K`,
denoted `h_3(K)` in Helfgott–Venkatesh (arXiv:math/0405180, §2.1). -/
noncomputable def h3 (K : Type) [Field K] [NumberField K] : ℕ :=
  Nat.card {c : ClassGroup (NumberField.RingOfIntegers K) // c ^ 3 = 1}

/-- The integral points `(x, y) ∈ ℤ × ℤ` on the Mordell curve `y^2 = x^3 + k`
satisfying the height box `|x| ≤ Bx` and `|y| ≤ By`. -/
def mordellBoxPoints (k : ℤ) (Bx By : ℝ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + k ∧ |(p.1 : ℝ)| ≤ Bx ∧ |(p.2 : ℝ)| ≤ By}

/-- Explicit Helfgott–Venkatesh bound: for any imaginary quadratic field `K` of
discriminant `-D < 0`, the 3-torsion class number `h₃(K)` is bounded by `1` (for the
trivial class) plus the number of integral points `(x, y)` in the box `|x| ≤ 3 D^{1/2}`,
`|y| ≤ 5 D^{3/4}` on the Mordell curves `E_{-D δ^2} : y^2 = x^3 - D δ^2` summed over
`1 ≤ δ ≤ 5 D^{1/4}`. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 →
      NumberField.discr K < 0 →
      let D : ℕ := (-NumberField.discr K).toNat
      h3 K ≤ 1 + ∑ δ ∈ Finset.Icc 1 ⌊5 * (D : ℝ) ^ (1 / 4 : ℝ)⌋₊,
        (mordellBoxPoints (-(D : ℤ) * (δ : ℤ) ^ 2)
          (3 * Real.sqrt D) (5 * (D : ℝ) ^ (3 / 4 : ℝ))).ncard := by
  sorry

end OMA.S_mo_468422
