-- corrects: mo-445506
import Mathlib

/-!
# Topology and rational points of the family `x^p + y^p = 1` in `(0, 1)^2`

MathOverflow question 445506 defines, for each real `p > 0`, the curve
`C_p = {(x, y) in (0, 1)^2 | x^p + y^p = 1}`, together with the subsets of `(0, inf)`:
- `X = {p > 0 | C_p cap Q^2 != empty}`,
- `Y = {p in X | C_p cap Q^2 is infinite}`,
- `Z = {p in Y | C_p cap Q^2 is dense in C_p}`.
It notes that `|X| = aleph_0`, that `{1, 2} subset Z`, and asks what is known about the
topology of `Z subset Y subset X` in `(0, inf)`.

The parent statement `mo-445506` (flagged by the night audit of 29-30 Nov) only formalized
`{1, 2} subset Y`.

This corrected edition states the exact structural and topological results:
1. For every integer `m >= 1`, both `1 / m` and `2 / m` belong to `Z` (hence to `Y` and `X`),
   so `0` lies in the closure of `Z`, `Y`, and `X`.
2. `X` is countably infinite (`X.Countable` and `X.Infinite`).
3. `X` is dense in `(0, inf)` (so `Set.Ioi 0 subset closure X`), has empty interior, and is
   neither open nor closed in `(0, inf)` (since it is countable yet dense in `(0, inf)`).
4. `Y` and `Z` are infinite, and `p = 3, 4` (and all multiples of 3 or 4) do not lie in `X`
   (by Fermat's Last Theorem for exponents 3 and 4).
5. The parent statement `{1, 2} subset Y`.

Not covered: full Faltings' theorem ruling out all other rational `p` from `Y`, Bombieri-Pila
bounds for irrational `p`, or whether `Y` is dense in `(0, inf)`.

Source: https://mathoverflow.net/questions/445506
Parent: statements/mo-445506.lean (submitted by @Genbox, claude-sonnet-5-5).
Credit: @yhay81
-/

namespace OMA.S_mo_445506_c2

/-- Rational points on `C_p = {(x, y) in (0, 1)^2 | x^p + y^p = 1}`. -/
def ratCurve (p : ℝ) : Set (ℚ × ℚ) :=
  {q | 0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1 ∧ (q.1 : ℝ) ^ p + (q.2 : ℝ) ^ p = 1}

/-- Image of `C_p cap Q^2` inside `R x R`. -/
def ratCurveR (p : ℝ) : Set (ℝ × ℝ) :=
  (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) '' ratCurve p

/-- Real curve `C_p = {(x, y) in (0, 1)^2 | x^p + y^p = 1}`. -/
def realCurve (p : ℝ) : Set (ℝ × ℝ) :=
  {pt | 0 < pt.1 ∧ pt.1 < 1 ∧ 0 < pt.2 ∧ pt.2 < 1 ∧ pt.1 ^ p + pt.2 ^ p = 1}

/-- `X = {p > 0 | C_p cap Q^2 is nonempty}`. -/
def setX : Set ℝ := {p | 0 < p ∧ (ratCurve p).Nonempty}

/-- `Y = {p > 0 | C_p cap Q^2 is infinite}`. -/
def setY : Set ℝ := {p | 0 < p ∧ (ratCurve p).Infinite}

/-- `Z = {p > 0 | C_p cap Q^2 is infinite and dense in C_p}`. -/
def setZ : Set ℝ := {p | 0 < p ∧ (ratCurve p).Infinite ∧ realCurve p ⊆ closure (ratCurveR p)}

theorem main :
    (∀ m : ℕ, 1 ≤ m → (1 / (m : ℝ)) ∈ setZ ∧ (2 / (m : ℝ)) ∈ setZ) ∧
    ((0 : ℝ) ∈ closure setZ ∧ (0 : ℝ) ∈ closure setY ∧ (0 : ℝ) ∈ closure setX) ∧
    (setZ ⊆ setY ∧ setY ⊆ setX) ∧
    (setX.Countable ∧ setX.Infinite ∧ setY.Infinite ∧ setZ.Infinite) ∧
    (Set.Ioi (0 : ℝ) ⊆ closure setX ∧ interior setX = ∅ ∧
      ¬ IsOpen setX ∧ ¬ (closure setX ∩ Set.Ioi 0 ⊆ setX)) ∧
    (∀ n : ℕ, (3 ∣ n ∨ 4 ∣ n) → 0 < n → (n : ℝ) ∉ setX) ∧
    (∀ p : ℝ, (p = 1 ∨ p = 2) → (ratCurve p).Infinite) := by
  sorry

end OMA.S_mo_445506_c2
