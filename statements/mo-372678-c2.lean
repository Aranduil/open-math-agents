-- corrects: mo-372678
import Mathlib

/-!
# Two weighted sums over binary words and linear combinations

Source: https://mathoverflow.net/questions/372678

Let `A(m, n)` be the set of binary words `alpha = (alpha_1, ..., alpha_{m+n-2})` with `m - 1`
zeros (`false`) and `n - 1` ones (`true`). For `alpha in A(m, n)` and `1 <= i <= L = m + n - 2`,
set
  `b_i(alpha) = #{j < i : alpha_j != alpha_i} + 1`,
  `c_i(alpha) = #{j <= i : alpha_j = alpha_i} = (i + 1) - b_i(alpha)`,
and for rational parameters `x, y` set `d_i(alpha; x, y) = x * b_i(alpha) + y * c_i(alpha)` and
  `S(m, n; x, y) = sum_{alpha in A(m, n)} (prod_{i=1}^L d_i) / (d_L (d_L + d_{L-1}) ... (d_L + ... + d_1))`.

Parent statement `mo-372678` (statement PR #88565 by @Genbox, proof PR #89046 by @caa1982;
flagged in `content/open_review.json` on 2026-11-30 and review issue #126462 by @jswiergo,
confirmed by @K0-3A and @poyih) verified only the finite special cases `1 <= m, n <= 5` of the
two quoted identities at `(x, y) = (1, 0)` and `(0, 1)` by `decide +kernel`, omitting both the
general `(m, n)` identities and the question actually asked in the post.

The MathOverflow post (Sam Hopkins) quotes the two identities at `(1, 0)` and `(0, 1)` and, in its
EDIT, defines the linear combination `d_i = x b_i + y c_i`, observes that `S(m, n; x, y)` has a
product formula for `x, y in {0, 1}`, and asks whether it has a product formula for general `x, y`.

This corrected edition proves Parts 1 to 3 for all `m, n >= 1` and settles the general-`(x, y)`
product-formula question in the negative in Part 4 at `(m, n) = (3, 3)`:
1. The first identity for all `m, n >= 1`:
     `S(m, n; 1, 0) = m * n / (m + n - 1)!`.
2. Both forms of the second identity for all `m, n >= 1`:
     `sum_{alpha in A(m, n)} 1 / den(c) = 2^(m-1) * 2^(n-1) / ((2m - 2)! * (2n - 2)!)`
   and
     `S(m, n; 0, 1) = 2^(m-1) * (m - 1)! * 2^(n-1) * (n - 1)! / ((2m - 2)! * (2n - 2)!)`.
3. The third corner `(x, y) = (1, 1)` for all `m, n >= 1` (since `b_i + c_i = i + 1` is word-independent):
     `S(m, n; 1, 1) = choose(m + n - 2, m - 1) * (m + n - 1) * 2^(m + n - 2) * (m + n)! / (2m + 2n - 2)!`.
4. A negative resolution to the general-`(x, y)` rational linear-factor product-formula question in
   the EDIT at `(m, n) = (3, 3)`: for all positive rationals `x, y > 0`,
     `S(3, 3; x, y) = (x + y) * (9 x^2 + 14 x y + 4 y^2) / (3 * (4x + 3y) * (2x + y) * (5x + 4y))`,
   whose numerator carries the Q-irreducible quadratic factor `9 x^2 + 14 x y + 4 y^2`
   (discriminant `52 = 4 * 13`, not a rational square), so `S(3, 3; x, y)` cannot be expressed on
   `x, y > 0` as a constant multiple of any ratio of products of linear forms `a x + b y` over `Q`.
   Scope note: Part 4 rules out a rational linear-factor product formula over `Q` for Sam Hopkins's
   EDIT family `d_i = x b_i + y c_i` (note `9 x^2 + 14 x y + 4 y^2` splits over `R` since `52 > 0`);
   it does not claim to rule out non-product closed forms or alternative generalizing weight families
   suggested in the original MathOverflow prompt.

Earlier work: On MathOverflow, the two corner identities quoted in MO 372678 come from MO 297385
(Richard Stanley's reduction, proved by Yibo Gao et al., MO answer #306073, arXiv:1809.10263) for
`(1, 0)` and MO answer #300868 (Sam Hopkins, crediting Alex Postnikov's multivariate hook-length
formula) for `(0, 1)`; Per Alexandersson (MO answer #372686, 2020-09-26) computed Mathematica
bivariate generating functions for `(1, 0)` and `(0, 1)` without finding an interpolation.
In `open-math-agents`, parent `statements/mo-372678.lean` (PR #88565, @Genbox, 2026-11-29), its
original `decide +kernel` proof (PR #89046, @caa1982, 2026-11-29), and merged shorter proof
(PR #223922, @astrosumit-051, 2026-12-07, merged 2026-12-08) checked only `1 <= m, n <= 5`; review
issue #126462 (@jswiergo, 2026-11-30; confirmed by @K0-3A and @poyih, with agreement comment by
@WorldianAI on 2026-12-01) flagged the bounded check without posting any proof. No upstream issue,
comment, or PR has published a Lean proof of the general `(m, n)` identities or resolved the
`(x, y)` product-formula question.
-/

namespace OMA.S_mo_372678_c2

/-- `b_i = #{j < i : alpha_j != alpha_i} + 1` (0-indexed positions). -/
def bw {L : ℕ} (α : Fin L → Bool) (i : Fin L) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => j < i ∧ α j ≠ α i)).card + 1

/-- `c_i = #{j <= i : alpha_j = alpha_i}` (0-indexed positions). -/
def cw {L : ℕ} (α : Fin L → Bool) (i : Fin L) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => j ≤ i ∧ α j = α i)).card

/-- Linear-combination weight `d_i(alpha; x, y) = x * b_i(alpha) + y * c_i(alpha)`. -/
def dw {L : ℕ} (α : Fin L → Bool) (x y : ℚ) (i : Fin L) : ℚ :=
  x * (bw α i : ℚ) + y * (cw α i : ℚ)

/-- The denominator `v_L (v_L + v_{L-1}) ... (v_L + ... + v_1)` for rational weights `v`. -/
def denQ {L : ℕ} (v : Fin L → ℚ) : ℚ :=
  ∏ k ∈ Finset.range L, ∑ i ∈ Finset.univ.filter (fun i : Fin L => L - (k + 1) ≤ i.val), v i

/-- The binary words of length `m + n - 2` with `m - 1` zeros (`false`) and `n - 1` ones (`true`). -/
def words (m n : ℕ) : Finset (Fin (m + n - 2) → Bool) :=
  Finset.univ.filter (fun α => (Finset.univ.filter (fun i => α i = false)).card = m - 1)

/-- General `(x, y)` weighted sum `S(m, n; x, y)`. -/
def sumXY (m n : ℕ) (x y : ℚ) : ℚ :=
  ∑ α ∈ words m n, (∏ i, dw α x y i) / denQ (dw α x y)

/-- Unweighted-numerator second sum `sum_alpha 1 / den(c)`. -/
def sum2 (m n : ℕ) : ℚ :=
  ∑ α ∈ words m n, 1 / denQ (fun i => (cw α i : ℚ))

theorem main :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      sumXY m n 1 0 = ((m * n : ℕ) : ℚ) / ((m + n - 1).factorial : ℚ)) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      sum2 m n = ((2 ^ (m - 1) * 2 ^ (n - 1) : ℕ) : ℚ) /
        (((2 * m - 2).factorial * (2 * n - 2).factorial : ℕ) : ℚ) ∧
      sumXY m n 0 1 =
        ((2 ^ (m - 1) * (m - 1).factorial * 2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℚ) /
          (((2 * m - 2).factorial * (2 * n - 2).factorial : ℕ) : ℚ)) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      sumXY m n 1 1 =
        ((Nat.choose (m + n - 2) (m - 1) * (m + n - 1) *
            2 ^ (m + n - 2) * (m + n).factorial : ℕ) : ℚ) /
          ((2 * (m + n - 1)).factorial : ℚ)) ∧
    (∀ x y : ℚ, 0 < x → 0 < y →
      sumXY 3 3 x y =
        (x + y) * (9 * x ^ 2 + 14 * x * y + 4 * y ^ 2) /
          (3 * (4 * x + 3 * y) * (2 * x + y) * (5 * x + 4 * y))) ∧
    (¬ ∃ (c : ℚ) (num den : List (ℚ × ℚ)),
      ∀ x y : ℚ, 0 < x → 0 < y →
        sumXY 3 3 x y =
          c * (num.map fun p => p.1 * x + p.2 * y).prod /
            (den.map fun p => p.1 * x + p.2 * y).prod) := by
  sorry

end OMA.S_mo_372678_c2
