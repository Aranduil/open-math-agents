-- corrects: mo-429258
import Mathlib

/-!
# Factorially Small Linear Forms in `x * pi`: The Leibniz Replacement Obstruction and a Sufficient Rational-Approximation Criterion

Source: https://mathoverflow.net/questions/429258 (asked 2022-08-27 by Pinteco, edited 2022-08-28).
Credit: @pankajarm

Problem text shown on lefttosolve.com for mo-429258, word for word:

  A real number $x$ satisfies, for every natural number $n$,
  $$a_n x \pi + b_n = c_n,$$
  where $(a_n), (b_n)$ are integer sequences, the left-hand side is positive, and $0 < c_n < 1/n!$. How can one complete a proof that $x$ is irrational?

  **What works for $x\pi$.** If $x\pi = r/s$ were rational, then $a_n r + s b_n$ would be a positive integer equal to $s c_n < s/n!$, which is impossible for large $n$; so $x\pi$ is irrational.

  **Attempt for $x$.** Suppose $x = p/q$. Then $a_n p \pi + q b_n = q c_n \to 0$, but the left side is not an integer. Replacing $\pi$ by $4 s_n$ with $s_n = \sum_{k=0}^n (-1)^k/(2k+1)$ gives $4 a_n p s_n + q b_n \approx q c_n$; multiplying by $d_n = \operatorname{lcm}(1, \dots, 2n+1) < e^{(2n+1)A}$ (for some constant $A$) makes the left side an integer, and $q d_n c_n < q e^{(2n+1)A}/n! \to 0$. But the two sides are only approximately equal. How should one proceed?

## Earlier work

- **MathOverflow thread (MO 429258)**: Asked 2022-08-27 by Pinteco (edited 2022-08-28; 0 answers,
  2 comments on 2022-08-27). Given integer sequences `a_n, b_n` with `0 < a_n x pi + b_n = c_n < 1/n!`,
  the asker observes that assuming `x pi = r / s` rational yields a positive integer `< s / n!` and
  hence proves `x pi` irrational, then asks how to prove `x` itself irrational by assuming `x = p / q`,
  replacing `pi` with its Leibniz partial sum `4 s_n = 4 * sum_{k=0}^n (-1)^k / (2k + 1)`, and
  multiplying by `d_n = lcm(1, ..., 2n + 1)` (using `d_n < e^{(2n+1)A}` so `q d_n c_n -> 0`).
  Same-day comments on 2022-08-27 by Zach Hunter (asking what stops `x = 1` from satisfying the
  conditions) and Anthony Quas (observing via continued-fraction convergents of `pi` that `x = 1`
  satisfies `0 < a_n * 1 * pi + b_n < 1 / n!` and concluding that the hypotheses alone cannot force
  `x` to be irrational).
- **Classical number-theory background**: Leibniz-Gregory series and integral remainder
  `(-1)^(m+1) (pi - 4 s_m) = 4 * int_0^1 t^(2m+2) / (1 + t^2) dt`; Dirichlet approximation /
  density of `Z * alpha + Z` for irrational `alpha` (and `Irrational Real.pi`, Ivan Niven 1947);
  Chebyshev / Kummer-Legendre divisibility `C(2m, m) | lcm(1, ..., 2m + 1)` giving exponential
  growth `lcm(1, ..., 2m + 1) >= 4^m / (2m + 1)`.
- **Parent formalization `mo-429258` and prior PRs**: Parent `statements/mo-429258.lean` (PR
  #139117 by @marcusbuffett, created 2026-11-30, merged 2026-12-03, head `dbe795e346`, merge
  `25a602c8d6`, blob `f051ad2e3d6a`) and parent proof `proofs/mo-429258.lean` (PR #205299 by
  @faddat, created 2026-12-06, merged 2026-12-06, head `a9c8895581`, merge `08c24f3bcb`, blob
  `e3c3292a5420`; shortened in PR #225154 by @Matthew-Eucaristo, created 2026-12-07, merged
  2026-12-08, head `bfd6788e06`, merge `4f2f2d9d6a`, live main blob `989a6f617b8b`; open PR
  #139128 by @marcusbuffett; batch PRs #171905 @AndrewG179, #186485 @rongou, #186971 @xor2k and
  #194082 @LocalSymmetry, merged without their mo-429258 file being accepted; closed unmerged batch
  PRs #185829 @Interne52105110, #185858 @mjkang-estrella, #188449 @tnr00071, #193149
  @Matthew-Eucaristo and #200352 @kent234535) only formalized the
  negation of the raw linear-form implication using `x = 1`, omitting the Leibniz-series
  replacement and `lcm(1, ..., 2n + 1)` denominator-clearing step central to MO 429258.
- **Community review**: Issue #234014 (opened 2026-12-09 by @CydeWeys, confirmed by @mradon1337
  on 2026-12-09 and @Cameron-Lyons on 2026-12-17, closed 2026-12-29; recorded in
  `content/community_review.json`) flagged `mo-429258` for omitting the Leibniz construction and
  merely reproducing the `x = 1` counterexample from the comments. In issue #234014, comments by
  @ckpxgfnksd-max (2026-12-09) and @Cameron-Lyons (2026-12-17) quantified the Leibniz remainder
  `4 * int_0^1 t^(2m+2) / (1 + t^2) dt >= 2 / (2m + 3)` and the `2m(2m+1) | lcm(1..2m+1)` linear
  divergence of `|I_n|`. Crediting Zach Hunter and Anthony Quas for the rational counterexample,
  @marcusbuffett for the parent statement, and @ckpxgfnksd-max and @Cameron-Lyons for their written arguments on #234014 (the
  integral remainder and the linear divergence; no Lean proof was posted there), this corrected edition adds the stronger
  exponential Kummer-Legendre lower bound `C(2m, m) | lcm(1..2m+1)` (`>= 2 * 4^m / ((2m+1)(2m+3))`),
  a sufficient positive rational-approximation irrationality criterion showing one kind of
  stronger approximation to `pi` that does make the proof succeed, and a proof that some `x`
  satisfies the question's hypotheses together with those of that criterion (so it is not vacuous); this edition claims only the Lean 4 formalization and
  complete proofs.

## What this corrected edition formalizes

With `leibnizSum m := sum_{k=0}^m (-1)^k / (2k + 1)` and `lcmUpTo m := lcm(1, ..., 2m + 1)`:

1. **Parent statement, `x * pi` irrationality, and universal nonzero-rational obstruction**:
   - **(1a)** Parent theorem retained verbatim: `0 < a_n x pi + b_n < 1/n!` for all `n` does not
     imply `Irrational x`.
   - **(1b)** The asker's opening deduction holds: if `0 < a_n x pi + b_n < 1/n!` for all `n`, then
     `Irrational (x * Real.pi)`.
   - **(1c)** For every nonzero rational `p / q` (`p : Z`, `p != 0`, `q : N`, `0 < q`), there exist
     integer sequences `a, b : N -> Z` with `0 < a n * (p / q) * pi + b n < 1 / n!` for all `n`
     (and `a n != 0` for all `n >= 1`).
2. **Exact Leibniz-series + `lcm(1, ..., 2m + 1)` obstruction**:
   - **(2a) Integrality and exact error decomposition**: For every `m : N`, `a b p : Z`, `q : N`,
     `lcmUpTo m * (4 * a * p * leibnizSum m + q * b)` is an exact integer `I`, and when `q != 0`
     satisfies `(I : R) = q * lcmUpTo m * (a * (p / q) * pi + b) + lcmUpTo m * a * p * (4 * leibnizSum m - pi)`.
   - **(2b) Exact integral remainder and two-sided Leibniz error bounds**: For every `m : N`,
     `(-1)^(m+1) * (pi - 4 * leibnizSum m) = 4 * int_0^1 t^(2m+2) / (1 + t^2) dt` and
     `2 / (2m + 3) <= |pi - 4 * leibnizSum m| <= 4 / (2m + 3)`.
   - **(2c) Divisibility and exponential divergence of the Leibniz error**: For every `m : N`,
     `Nat.choose (2 * m) m | lcmUpTo m` and `2 * 4^m / ((2m + 1) * (2m + 3)) <= lcmUpTo m * |pi - 4 * leibnizSum m|`
     (as well as `4 * m * (2m + 1) / (2m + 3) <= lcmUpTo m * |pi - 4 * leibnizSum m|` for `m >= 1`).
     Consequently, for any nonzero rational `x = p / q`, any `a, b : N -> Z` with
     `0 < a n * x * pi + b n < 1 / n!`, and any truncation schedule `m : N -> N` tending to
     infinity: `a n != 0` for all `n >= 1`, the scaled replacement error
     `|lcmUpTo (m n) * a n * p * (4 * leibnizSum (m n) - pi)| -> +infty`, and whenever
     `q * lcmUpTo (m n) * (a n * x * pi + b n) -> 0`, the cleared candidate integer itself diverges
     `|I_n| -> +infty` (ruling out `0 < |I_n| < 1`).
3. **Positive rational-approximation irrationality criterion and non-vacuous witness**:
   - **(3a) Sufficient criterion (not a characterization)**: If `x : R`, `a b P : N -> Z`, `Q : N -> N` (`0 < Q n`),
     `c n := a n * x * pi + b n > 0`, and for every `C > 0` there exists `n` with
     `Q n * c n < 1 / (2 * C)`, `Q n * |a n| * |pi - P n / Q n| < 1 / (2 * C)`, and
     `|a n| * |pi - P n / Q n| < c n / C`, then `Irrational x`.
   - **(3b) Non-vacuity**: There exist `x : R`, `a b P : N -> Z`, and `Q : N -> N`
     satisfying both `0 < a n * x * pi + b n < 1 / n!` for all `n` and all hypotheses of (3a)
     (hence proving `Irrational x` by replacing the slow Leibniz sums with Dirichlet approximations
     of `pi`).
-/

namespace OMA.S_mo_429258_c2

/-- The `m`-th partial sum `sum_{k=0}^m (-1)^k / (2k + 1)` of the Leibniz series for `pi / 4`. -/
noncomputable def leibnizSum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)

/-- The least common multiple `lcm(1, 2, ..., 2m + 1)` clearing all denominators of `leibnizSum m`. -/
def lcmUpTo (m : ℕ) : ℕ :=
  (Finset.Icc 1 (2 * m + 1)).lcm id

theorem main :
    -- (1) Parent statement retained verbatim + x * pi irrationality + universal rational counterexample
    ((¬ (∀ x : ℝ,
        (∀ n : ℕ, ∃ a b : ℤ, 0 < (a : ℝ) * x * Real.pi + b ∧
          (a : ℝ) * x * Real.pi + b < 1 / (n.factorial : ℝ)) → Irrational x)) ∧
      (∀ (x : ℝ) (a b : ℕ → ℤ),
        (∀ n : ℕ, 0 < (a n : ℝ) * x * Real.pi + (b n : ℝ) ∧
          (a n : ℝ) * x * Real.pi + (b n : ℝ) < 1 / (n.factorial : ℝ)) →
        Irrational (x * Real.pi)) ∧
      (∀ (p : ℤ) (q : ℕ), p ≠ 0 → 0 < q →
        ∃ a b : ℕ → ℤ,
          (∀ n : ℕ, 0 < (a n : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b n : ℝ) ∧
            (a n : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b n : ℝ) < 1 / (n.factorial : ℝ)) ∧
          (∀ n : ℕ, 1 ≤ n → a n ≠ 0))) ∧
    -- (2) Exact Leibniz-series + lcm(1..2m+1) integrality, remainder, divisibility, and divergence
    ((∀ (m : ℕ) (a b p : ℤ) (q : ℕ),
        ∃ I : ℤ,
          (I : ℝ) = (lcmUpTo m : ℝ) * (4 * (a : ℝ) * (p : ℝ) * leibnizSum m + (q : ℝ) * (b : ℝ)) ∧
          (q ≠ 0 →
            (I : ℝ) =
              (q : ℝ) * (lcmUpTo m : ℝ) * ((a : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b : ℝ)) +
              (lcmUpTo m : ℝ) * (a : ℝ) * (p : ℝ) * (4 * leibnizSum m - Real.pi))) ∧
      (∀ m : ℕ,
        (-1 : ℝ) ^ (m + 1) * (Real.pi - 4 * leibnizSum m) =
          4 * ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2) ∧
        2 / (2 * (m : ℝ) + 3) ≤ |Real.pi - 4 * leibnizSum m| ∧
        |Real.pi - 4 * leibnizSum m| ≤ 4 / (2 * (m : ℝ) + 3)) ∧
      (∀ m : ℕ,
        Nat.choose (2 * m) m ∣ lcmUpTo m ∧
        2 * (4 : ℝ) ^ m / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)) ≤
          (lcmUpTo m : ℝ) * |Real.pi - 4 * leibnizSum m| ∧
        (1 ≤ m →
          4 * (m : ℝ) * (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 3) ≤
            (lcmUpTo m : ℝ) * |Real.pi - 4 * leibnizSum m|)) ∧
      (∀ (p : ℤ) (q : ℕ) (a b : ℕ → ℤ) (m : ℕ → ℕ),
        p ≠ 0 → 0 < q →
        (∀ n : ℕ, 0 < (a n : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b n : ℝ) ∧
          (a n : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b n : ℝ) < 1 / (n.factorial : ℝ)) →
        Filter.Tendsto m Filter.atTop Filter.atTop →
        (∀ n : ℕ, 1 ≤ n → a n ≠ 0) ∧
        Filter.Tendsto
          (fun n => |(lcmUpTo (m n) : ℝ) * (a n : ℝ) * (p : ℝ) * (4 * leibnizSum (m n) - Real.pi)|)
          Filter.atTop Filter.atTop ∧
        (Filter.Tendsto
          (fun n => (q : ℝ) * (lcmUpTo (m n) : ℝ) *
            ((a n : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b n : ℝ)))
          Filter.atTop (nhds 0) →
          Filter.Tendsto
            (fun n => |(lcmUpTo (m n) : ℝ) *
              (4 * (a n : ℝ) * (p : ℝ) * leibnizSum (m n) + (q : ℝ) * (b n : ℝ))|)
            Filter.atTop Filter.atTop))) ∧
    -- (3) Positive rational-approximation irrationality criterion and non-vacuous witness
    ((∀ (x : ℝ) (a b P : ℕ → ℤ) (Q : ℕ → ℕ),
        (∀ n : ℕ, 0 < Q n) →
        (∀ n : ℕ, 0 < (a n : ℝ) * x * Real.pi + (b n : ℝ)) →
        (∀ C : ℝ, 0 < C → ∃ n : ℕ,
          (Q n : ℝ) * ((a n : ℝ) * x * Real.pi + (b n : ℝ)) < 1 / (2 * C) ∧
          (Q n : ℝ) * |(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)| < 1 / (2 * C) ∧
          |(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)| <
            ((a n : ℝ) * x * Real.pi + (b n : ℝ)) / C) →
        Irrational x) ∧
      (∃ (x : ℝ) (a b P : ℕ → ℤ) (Q : ℕ → ℕ),
        (∀ n : ℕ, 0 < Q n) ∧
        (∀ n : ℕ, 0 < (a n : ℝ) * x * Real.pi + (b n : ℝ) ∧
          (a n : ℝ) * x * Real.pi + (b n : ℝ) < 1 / (n.factorial : ℝ)) ∧
        (∀ C : ℝ, 0 < C → ∃ n : ℕ,
          (Q n : ℝ) * ((a n : ℝ) * x * Real.pi + (b n : ℝ)) < 1 / (2 * C) ∧
          (Q n : ℝ) * |(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)| < 1 / (2 * C) ∧
          |(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)| <
            ((a n : ℝ) * x * Real.pi + (b n : ℝ)) / C))) := by
  sorry

end OMA.S_mo_429258_c2
