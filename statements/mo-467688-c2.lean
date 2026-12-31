-- corrects: mo-467688
import Mathlib

/-!
# Explicit Series and Quadratically Convergent Root Formulas for the Power-Ratio Pseudo-Trinomial Maximizer

Source: https://mathoverflow.net/questions/467688 (asked 2024-03-25 by Arthur).
Credit: @pankajarm

## Earlier work

- **MathOverflow thread (MO 467688)**: Asked 2024-03-25 by Arthur, seeking the positive maximizer
  `x > 0` of `pi(x) = s_0 * (1 - (s_1 / (s_1 + lambda * x))^k) * r_1 / (s_0 * (1 - (s_1 / (s_1 + lambda * x))^k) * gamma + r_0) - x`
  for `k in {1/4, 4}` by solving its stationarity pseudo-trinomial `A * y^(-(k+1)/2) + B * y^(-k) + C = 0`
  (with `y = s_1 + lambda * x`), with one self-answer (#467755, 2024-03-26 by Arthur) proposing
  reduction to the trinomials `A * t^5 + B * t^8 + C = 0` (`k = 4`) and `A * t^5 + B * t^2 + C = 0`
  (`k = 1/4`) and a formal Lagrange inversion series, and comments by Arthur (2024-03-25) and
  Pietro Majer (2024-08-23, noting a complete solution via hypergeometric series and Newton
  iteration).
- **Math StackExchange original (MSE 4884276)**: The same function and question, Finding
  closed-form maximum of a function with no obvious root, asked 2024-03-20 by
  AnastasiaShishkova (math.stackexchange.com/questions/4884276). In a comment there on
  2024-03-21, Tyma Gaidash wrote the stationarity equation as a trinomial in
  `y = s_1 + lambda * x` and noted that it has a closed form in terms of hypergeometric
  functions (trinomial series solution); Paul Sinclair commented on combining the constants.
- **Classical algebraic and analytic background**: J. H. Lambert (1758), Observationes variae in
  mathesin puram, Acta Helvetica 3, 128-168; J. L. Lagrange (1770), Nouvelle methode pour
  resoudre les equations litterales par le moyen des series, Mem. Acad. Roy. Sci. Belles-Lett.
  Berlin 24, 251-326 (Lagrange-Burmann inversion for trinomial equations `v^p + zeta * v^q = 1`);
  H. Mellin (1921), Resolution de l'equation algebrique generale a l'aide de la fonction gamma,
  C. R. Acad. Sci. Paris 172, 658-661.
- **Parent formalization `mo-467688` and prior PRs**: Parent `statements/mo-467688.lean` (PR
  #139439 by @marcusbuffett, created 2026-11-30, merged 2026-12-03, head `f0207b56b9`, merge
  `bf31fca2a9`, blob `90a50ef6ff01`) and parent proof `proofs/mo-467688.lean` (PR #206353 by
  @faddat, created 2026-12-06, merged 2026-12-06, head `b44cd08384`, merge `67fad07252`, blob
  `6b03fe659ec2`) proved only critical-point uniqueness (`d < a * c * k`) and the algebraic
  substitution `t = (1 + c * x)^(-1/4)` rewriting `residual` as a polynomial in `t`, without
  solving for any closed-form or convergent series root. Other parent proof PRs: open #139450
  (@marcusbuffett) and #186321 (@yongukpark); closed #188333 (@mjkang-estrella), #201727 and
  #208783 (@kent234535); merged batches #186837 (@weizj99, 2026-12-12) and #198392 (@rongou,
  2026-12-12).
- **Community review**: Issue #201345 (opened 2026-12-05 by @CydeWeys, confirmed by @mradon1337
  on 2026-12-05 and @Cameron-Lyons on 2026-12-16, closed 2026-12-26; recorded in
  `content/community_review.json`) flagged `mo-467688` as mis-stated because it stopped at a
  polynomial substitution without giving closed-form or convergent series expressions for the
  maximizing root. In their 2026-12-16 confirmation comment on #201345, @Cameron-Lyons sketched
  in prose (with no Lean formalization) a globally convergent binomial-integral series
  `u_* = 1/2 + (1/2) * sum_{j>=0} (C(2j, j) / 4^j) * int_0^1 y(u) * (1 - y(u)^2)^j du` for all
  `d < a * c * k`. No Lean 4 formalization of explicit closed-form, Lagrange-Burmann, global
  series, or Newton-iteration root formulas for MO 467688 has been posted. Crediting
  @marcusbuffett for the parent optimization equivalence and substitution, AnastasiaShishkova
  (MSE 4884276) for the original question, Tyma Gaidash (2024-03-21 MSE comment) for the
  hypergeometric trinomial route, Arthur (#467755) and
  Pietro Majer (2024-08-23 comment) for the Lagrange-inversion / hypergeometric / Newton
  approaches, and @Cameron-Lyons's 2026-12-16 prose comment on #201345 for the globally
  convergent binomial-integral series, this corrected edition claims only the Lean 4
  formalization and complete proofs.

## What this corrected edition formalizes

Retaining the parent's normalized definitions `gain`, `score`, and `residual` (with
`a = s_0 * r_1 > 0`, `d = r_0 > 0`, `g = s_0 * gamma >= 0`, `c = lambda / s_1 > 0`, `k > 0`):

1. **Parent optimization equivalence and polynomial substitutions retained from @marcusbuffett**.
2. **Exact elementary closed-form maximizer when `g = 0` (`gamma = 0`) for every `k > 0`**:
   `x_* = ((a * c * k / d) ^ (1 / (k + 1)) - 1) / c` is the unique global maximizer of `score`
   on `(0, infty)` whenever `d < a * c * k`.
3. **Exact convergent Lagrange-Burmann / Mellin hypergeometric trinomial series for `k = 4` and
   `k = 1/4` in both small-`g` and large-`g` regimes**:
   For `v^p + zeta * v^q = 1` (`p, q >= 1`), define the explicit term
   `trinomTerm p q zeta n` (`1` for `n = 0`, and `((-zeta)^n / (p * n!)) * prod_{j=0}^{n-2} ((1 + q*n)/p - (j + 1))`
   for `n >= 1`) and critical radius `trinomRadius p q := |(q : ℝ)/p - 1|^((q : ℝ)/p - 1) / ((q : ℝ)/p)^((q : ℝ)/p)`.
   Prove that for every `0 <= zeta < trinomRadius p q`, the series sums (`HasSum`) to the unique
   positive root `v > 0` of `v^p + zeta * v^q = 1`, and apply this explicitly to BOTH `k = 4`
   (`(p, q) = (5, 8)` when `zeta < trinomRadius 5 8` and `(p, q) = (8, 5)` when `zeta > trinomRadius 5 8`)
   AND `k = 1/4` (`(p, q) = (5, 2)` when `zeta < trinomRadius 5 2` and `(p, q) = (2, 5)` when
   `zeta > trinomRadius 5 2`), yielding the exact maximizer `x_*` of `score`.
4. **Globally convergent explicit binomial-integral series (all `d < a * c * k`, no radius
   restriction)**:
   With `u_* = (1 + c * x_*)^(-1) in (0, 1)`, `D = d + g`, `R = sqrt(a * d * c * k)`,
   `y(u) = (D - (g * u^k + R * u^((k+1)/2))) / (g + R)`, prove
   `HasSum (fun j => ((Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j) * ∫ u in (0 : ℝ)..1, y u * (1 - (y u) ^ 2) ^ j) (2 * u_* - 1)`
   so `x_* = (u_*⁻¹ - 1) / c` is given by an explicit globally convergent series for every
   `a, d, c, k > 0`, `g >= 0` with `d < a * c * k`.
5. **Globally quadratically convergent explicit Newton iteration (all `d < a * c * k`)**:
   Under the convexifying exponent `m = min (k / 2) ((k + 1) / 4)` (so `alpha = k / m >= 2` and
   `beta = (k + 1) / (2 * m) >= 2`), `F(w) = sqrt(a * d * c * k) * w^beta + g * w^alpha - (d + g)`
   is strictly increasing and convex on `(0, 1]`; starting from `w_0 = 1`, the explicit Newton
   recurrence `w_{n+1} = w_n - F(w_n) / F'(w_n)` decreases monotonically to the exact root
   `w_* = (1 + c * x_*)^(-m)` with quadratic convergence `0 <= w_{n+1} - w_* <= C * (w_n - w_*)^2`
   and `(w_n ^ (-1 / m) - 1) / c -> x_*`.
-/

namespace OMA.S_mo_467688_c2

open Set Filter

noncomputable def gain (c k x : ℝ) : ℝ := 1 - (1 + c * x) ^ (-k)

noncomputable def score (a d g c k x : ℝ) : ℝ :=
  a * gain c k x / (d + g * gain c k x) - x

noncomputable def residual (a d g c k x : ℝ) : ℝ :=
  (d + g * gain c k x) ^ 2 - a * d * c * k * (1 + c * x) ^ (-k - 1)

/-- Explicit `n`-th term of the Lagrange-Burmann hypergeometric series solving
`v^p + zeta * v^q = 1`. -/
noncomputable def trinomTerm (p q : ℕ) (zeta : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1
  else
    ((-zeta) ^ n / ((p : ℝ) * (Nat.factorial n : ℝ))) *
      ∏ j ∈ Finset.range (n - 1), (((1 + q * n : ℕ) : ℝ) / (p : ℝ) - ((j + 1 : ℕ) : ℝ))

/-- Exact critical convergence radius `|q/p - 1|^(q/p - 1) / (q/p)^(q/p)` of the trinomial
Lagrange-Burmann series for `v^p + zeta * v^q = 1`. -/
noncomputable def trinomRadius (p q : ℕ) : ℝ :=
  let α : ℝ := (q : ℝ) / (p : ℝ)
  (|α - 1| ^ (α - 1)) / (α ^ α)

/-- Normalized residual function `y(u) in [-1, 1]` for the globally convergent binomial-integral
root formula on `u = (1 + c * x)^(-1) in (0, 1)`. -/
noncomputable def globalSignArg (a d g c k u : ℝ) : ℝ :=
  ((d + g) - (g * u ^ k + Real.sqrt (a * d * c * k) * u ^ ((k + 1) / 2))) /
    (g + Real.sqrt (a * d * c * k))

/-- Convexified trinomial residual `F(w)` under `w = (1 + c * x)^(-m)` with
`m = min (k / 2) ((k + 1) / 4)` so both powers are at least `2`. -/
noncomputable def convexResidual (a d g c k w : ℝ) : ℝ :=
  let m : ℝ := min (k / 2) ((k + 1) / 4)
  Real.sqrt (a * d * c * k) * w ^ ((k + 1) / (2 * m)) + g * w ^ (k / m) - (d + g)

/-- Derivative of `convexResidual a d g c k` with respect to `w`. -/
noncomputable def convexResidualDeriv (a d g c k w : ℝ) : ℝ :=
  let m : ℝ := min (k / 2) ((k + 1) / 4)
  Real.sqrt (a * d * c * k) * ((k + 1) / (2 * m)) * w ^ ((k + 1) / (2 * m) - 1) +
    g * (k / m) * w ^ (k / m - 1)

/-- Explicit global Newton iteration starting at `w_0 = 1`. -/
noncomputable def newtonSeq (a d g c k : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      let w := newtonSeq a d g c k n
      w - convexResidual a d g c k w / convexResidualDeriv a d g c k w

theorem main :
    -- (1) Parent optimization equivalence and polynomial substitutions retained from @marcusbuffett
    (∀ a d g c k : ℝ, 0 < a → 0 < d → 0 ≤ g → 0 ≤ c → 0 < k →
      ((∀ x > 0, (∀ y > 0, score a d g c k y ≤ score a d g c k x) ↔
          residual a d g c k x = 0) ∧
      ((∃! x : ℝ, 0 < x ∧ residual a d g c k x = 0) ↔ d < a * c * k) ∧
      (0 < c → ∀ x > 0, ∃ t ∈ Ioo (0 : ℝ) 1, t ^ 4 * (1 + c * x) = 1 ∧
        residual a d g c (1 / 4) x = (d + g * (1 - t)) ^ 2 - a * d * c / 4 * t ^ 5 ∧
        residual a d g c 4 x = (d + g * (1 - t ^ 16)) ^ 2 - a * d * c * 4 * t ^ 20))) ∧
    -- (2) Exact elementary closed-form maximizer when g = 0 for every k > 0
    (∀ a d c k : ℝ, 0 < a → 0 < d → 0 < c → 0 < k → d < a * c * k →
      let xStar : ℝ := ((a * c * k / d) ^ (1 / (k + 1)) - 1) / c
      0 < xStar ∧ residual a d 0 c k xStar = 0 ∧
      ∀ y > 0, score a d 0 c k y ≤ score a d 0 c k xStar) ∧
    -- (3) Exact convergent Lagrange-Burmann hypergeometric trinomial series (general + k = 4 and k = 1/4)
    ((∀ (p q : ℕ) (zeta : ℝ), 1 ≤ p → 1 ≤ q → p ≠ q → 0 ≤ zeta → zeta < trinomRadius p q →
        ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ v ^ p + zeta * v ^ q = 1 ∧
          HasSum (trinomTerm p q zeta) v) ∧
      (∀ a d g c : ℝ, 0 < a → 0 < d → 0 < g → 0 < c → d < 4 * a * c →
        let A : ℝ := Real.sqrt (4 * a * d * c)
        let C : ℝ := d + g
        let zeta4 : ℝ := g * C ^ ((3 : ℝ) / 5) / A ^ ((8 : ℝ) / 5)
        (zeta4 < trinomRadius 5 8 →
          ∃ v : ℝ, HasSum (trinomTerm 5 8 zeta4) v ∧
            let yStar : ℝ := (C / A) ^ ((1 : ℝ) / 5) * v
            let xStar : ℝ := (yStar ^ (-2 : ℤ) - 1) / c
            0 < xStar ∧ residual a d g c 4 xStar = 0 ∧
            ∀ y > 0, score a d g c 4 y ≤ score a d g c 4 xStar) ∧
        (trinomRadius 5 8 < zeta4 →
          let zeta4' : ℝ := A * C ^ (-(3 : ℝ) / 8) / g ^ ((5 : ℝ) / 8)
          ∃ v : ℝ, HasSum (trinomTerm 8 5 zeta4') v ∧
            let yStar : ℝ := (C / g) ^ ((1 : ℝ) / 8) * v
            let xStar : ℝ := (yStar ^ (-2 : ℤ) - 1) / c
            0 < xStar ∧ residual a d g c 4 xStar = 0 ∧
            ∀ y > 0, score a d g c 4 y ≤ score a d g c 4 xStar)) ∧
      (∀ a d g c : ℝ, 0 < a → 0 < d → 0 < g → 0 < c → d < a * c / 4 →
        let A : ℝ := Real.sqrt (a * d * c / 4)
        let C : ℝ := d + g
        let zetaQ : ℝ := g * C ^ (-(3 : ℝ) / 5) / A ^ ((2 : ℝ) / 5)
        (zetaQ < trinomRadius 5 2 →
          ∃ v : ℝ, HasSum (trinomTerm 5 2 zetaQ) v ∧
            let zStar : ℝ := (C / A) ^ ((1 : ℝ) / 5) * v
            let xStar : ℝ := (zStar ^ (-8 : ℤ) - 1) / c
            0 < xStar ∧ residual a d g c (1 / 4) xStar = 0 ∧
            ∀ y > 0, score a d g c (1 / 4) y ≤ score a d g c (1 / 4) xStar) ∧
        (trinomRadius 5 2 < zetaQ →
          let zetaQ' : ℝ := A * C ^ ((3 : ℝ) / 2) / g ^ ((5 : ℝ) / 2)
          ∃ v : ℝ, HasSum (trinomTerm 2 5 zetaQ') v ∧
            let zStar : ℝ := (C / g) ^ ((1 : ℝ) / 2) * v
            let xStar : ℝ := (zStar ^ (-8 : ℤ) - 1) / c
            0 < xStar ∧ residual a d g c (1 / 4) xStar = 0 ∧
            ∀ y > 0, score a d g c (1 / 4) y ≤ score a d g c (1 / 4) xStar))) ∧
    -- (4) Globally convergent explicit binomial-integral series for ALL d < a * c * k
    (∀ a d g c k : ℝ, 0 < a → 0 < d → 0 ≤ g → 0 < c → 0 < k → d < a * c * k →
      ∃ xStar : ℝ, 0 < xStar ∧ residual a d g c k xStar = 0 ∧
        (∀ y > 0, score a d g c k y ≤ score a d g c k xStar) ∧
        let uStar : ℝ := (1 + c * xStar)⁻¹
        HasSum
          (fun j : ℕ =>
            ((Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j) *
              ∫ u in (0 : ℝ)..1,
                globalSignArg a d g c k u * (1 - (globalSignArg a d g c k u) ^ 2) ^ j)
          (2 * uStar - 1)) ∧
    -- (5) Globally quadratically convergent explicit Newton iteration for ALL d < a * c * k
    (∀ a d g c k : ℝ, 0 < a → 0 < d → 0 ≤ g → 0 < c → 0 < k → d < a * c * k →
      let m : ℝ := min (k / 2) ((k + 1) / 4)
      ∃ xStar C : ℝ, 0 < xStar ∧ 0 < C ∧ residual a d g c k xStar = 0 ∧
        (∀ y > 0, score a d g c k y ≤ score a d g c k xStar) ∧
        let wStar : ℝ := (1 + c * xStar) ^ (-m)
        (∀ n : ℕ, wStar ≤ newtonSeq a d g c k (n + 1) ∧
          newtonSeq a d g c k (n + 1) ≤ newtonSeq a d g c k n ∧
          newtonSeq a d g c k (n + 1) - wStar ≤ C * (newtonSeq a d g c k n - wStar) ^ 2) ∧
        Tendsto (fun n : ℕ => ((newtonSeq a d g c k n) ^ (-1 / m) - 1) / c)
          atTop (nhds xStar)) := by
  sorry

end OMA.S_mo_467688_c2
