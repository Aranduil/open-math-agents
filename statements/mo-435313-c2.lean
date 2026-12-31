-- corrects: mo-435313
import Mathlib

/-!
# Explicit semialgebraic descriptions of the `l^{p/(p-1)}` unit sphere and ball for `n = 2`

MathOverflow question 435313 asks for a nice semialgebraic description of the polar dual
`{x in R^n | |x_1|^q + ... + |x_n|^q = 1}` where `p in N`, `p >= 3`, and `q = p / (p - 1)`,
stating that the asker is mostly interested in `n = 2`. In the comments, MattF describes an
algorithm giving `4 |x_1|^3 |x_2|^3 <= (|x_1|^3 + |x_2|^3 - 1)^2` for `n = 2, p = 3`.

The parent statement `mo-435313` (flagged by night review) only wrote the existential
substitution `|x|^(3/2) + |y|^(3/2) = 1 <-> exists u v >= 0, u^2 = |x| /\ v^2 = |y| /\ u^3 + v^3 = 1`
for `p = 3, n = 2`, without giving a quantifier-free polynomial description or treating higher `p`.

This corrected edition states:
1. The exact quantifier-free semialgebraic descriptions (in `a = |x|^p`, `b = |y|^p`) for BOTH the
   unit sphere `|x|^q + |y|^q = 1` and the unit ball `|x|^q + |y|^q <= 1` for `p = 3` (`q = 3/2`),
   `p = 4` (`q = 4/3`), and `p = 5` (`q = 5/4`):
   - `p = 3`: `a + b <= 1 /\ 4 a b = (a + b - 1)^2` (and `<=` for the ball);
   - `p = 4`: `a + b <= 1 /\ 27 a b = (1 - a - b)^3` (and `<=` for the ball);
   - `p = 5`: `a + b <= 1 /\ 16 c (1 + c)^2 = (1 + 6c + c^2 - ab)^2` with `c = (1 + a + b) / 2`
     (and `<=` for the ball).
2. A completely polynomial version in `(x, y)` (no absolute values) for `p = 3` obtained by
   eliminating `a = |x|^3`, `b = |y|^3` via the four quadrant conditions.
3. The observation that the unguarded inequality `4 |x|^3 |y|^3 <= (|x|^3 + |y|^3 - 1)^2` from
   the comment fails to cut out the ball at `(x, y) = (2, 0)`, showing `|x|^3 + |y|^3 <= 1` is needed.
4. The parent existential equivalence for `p = 3, n = 2`.

Not covered: explicit quantifier-free formulas for general `p >= 6` or `n >= 3`.

Source: https://mathoverflow.net/questions/435313
Parent: statements/mo-435313.lean (submitted by @Genbox, Codex).
Credit: @yhay81
-/

namespace OMA.S_mo_435313_c2

/-- The `p = 5` polynomial helper `c(a, b) = (1 + a + b) / 2`. -/
noncomputable def c5 (a b : ℝ) : ℝ := (1 + a + b) / 2

theorem main :
    (∀ x y : ℝ,
      (|x| ^ ((3 : ℝ) / 2) + |y| ^ ((3 : ℝ) / 2) = 1 ↔
        |x| ^ 3 + |y| ^ 3 ≤ 1 ∧ 4 * |x| ^ 3 * |y| ^ 3 = (|x| ^ 3 + |y| ^ 3 - 1) ^ 2) ∧
      (|x| ^ ((3 : ℝ) / 2) + |y| ^ ((3 : ℝ) / 2) ≤ 1 ↔
        |x| ^ 3 + |y| ^ 3 ≤ 1 ∧ 4 * |x| ^ 3 * |y| ^ 3 ≤ (|x| ^ 3 + |y| ^ 3 - 1) ^ 2)) ∧
    (∀ x y : ℝ,
      (|x| ^ ((4 : ℝ) / 3) + |y| ^ ((4 : ℝ) / 3) = 1 ↔
        |x| ^ 4 + |y| ^ 4 ≤ 1 ∧ 27 * |x| ^ 4 * |y| ^ 4 = (1 - |x| ^ 4 - |y| ^ 4) ^ 3) ∧
      (|x| ^ ((4 : ℝ) / 3) + |y| ^ ((4 : ℝ) / 3) ≤ 1 ↔
        |x| ^ 4 + |y| ^ 4 ≤ 1 ∧ 27 * |x| ^ 4 * |y| ^ 4 ≤ (1 - |x| ^ 4 - |y| ^ 4) ^ 3)) ∧
    (∀ x y : ℝ,
      let a := |x| ^ 5
      let b := |y| ^ 5
      let c := c5 a b
      (|x| ^ ((5 : ℝ) / 4) + |y| ^ ((5 : ℝ) / 4) = 1 ↔
        a + b ≤ 1 ∧ 16 * c * (1 + c) ^ 2 = (1 + 6 * c + c ^ 2 - a * b) ^ 2) ∧
      (|x| ^ ((5 : ℝ) / 4) + |y| ^ ((5 : ℝ) / 4) ≤ 1 ↔
        a + b ≤ 1 ∧ 16 * c * (1 + c) ^ 2 ≤ (1 + 6 * c + c ^ 2 - a * b) ^ 2)) ∧
    (∀ x y : ℝ,
      |x| ^ ((3 : ℝ) / 2) + |y| ^ ((3 : ℝ) / 2) = 1 ↔
        (0 ≤ x ∧ 0 ≤ y ∧ x ^ 3 + y ^ 3 ≤ 1 ∧ 4 * x ^ 3 * y ^ 3 = (x ^ 3 + y ^ 3 - 1) ^ 2) ∨
        (0 ≤ x ∧ y ≤ 0 ∧ x ^ 3 - y ^ 3 ≤ 1 ∧ -4 * x ^ 3 * y ^ 3 = (x ^ 3 - y ^ 3 - 1) ^ 2) ∨
        (x ≤ 0 ∧ 0 ≤ y ∧ -x ^ 3 + y ^ 3 ≤ 1 ∧ -4 * x ^ 3 * y ^ 3 = (-x ^ 3 + y ^ 3 - 1) ^ 2) ∨
        (x ≤ 0 ∧ y ≤ 0 ∧ -x ^ 3 - y ^ 3 ≤ 1 ∧ 4 * x ^ 3 * y ^ 3 = (-x ^ 3 - y ^ 3 - 1) ^ 2)) ∧
    (4 * |(2 : ℝ)| ^ 3 * |(0 : ℝ)| ^ 3 ≤ (|(2 : ℝ)| ^ 3 + |(0 : ℝ)| ^ 3 - 1) ^ 2 ∧
      ¬ (|(2 : ℝ)| ^ ((3 : ℝ) / 2) + |(0 : ℝ)| ^ ((3 : ℝ) / 2) ≤ 1)) ∧
    (∀ x y : ℝ,
      |x| ^ ((3 : ℝ) / 2) + |y| ^ ((3 : ℝ) / 2) = 1 ↔
        ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u ^ 2 = |x| ∧ v ^ 2 = |y| ∧ u ^ 3 + v ^ 3 = 1) := by
  sorry

end OMA.S_mo_435313_c2
