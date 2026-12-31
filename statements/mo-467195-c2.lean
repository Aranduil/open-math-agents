-- corrects: mo-467195
import Mathlib

/-!
# A sequence linked to irrationality

Source: https://mathoverflow.net/questions/467195
Credit: @pankajarm

For real `0 < c < 1` and real `x` the source defines `u₀ = x` and `u_{n+1} = u_n + (1 - c)` if `u_n ≤ c`,
`u_{n+1} = u_n - c` if `u_n > c`. It asks for `min {u_n : n ≤ N}` for a given `N`, and for the limit of
`#{n ≤ N : u_n ≥ c} / N` as `N → ∞`, and it expects the difficulty to come from irrational `c`.

The theorem below answers the first question, the minimum, for all real `x` and all `0 < c < 1`,
rational or not. The second question, the limit of the frequency, is answered in Lean already (see
Earlier work) and is not stated here. Write `red t = t - ⌈t⌉ + 1` for the representative of `t` modulo
`1` in the interval `(0, 1]`, and `T = entry c x` for the explicit number of steps after which the
sequence stays in `(0, 1]` and is the rotation of the circle by `-c`; for `0 < x ≤ 1` one has `T = 0`.

*The minimum for a given `N`.*
* If `x ≤ 0`, the minimum is `x`.
* If `x > 0` and `N ≤ T`, it is `x - N c`. If `x > 0` and `N ≥ T`, it is the minimum of the first `N - T + 1`
  terms of the sequence that starts at `u_T = x - T c`, which lies in `(0, 1]`.
* If `0 < x ≤ 1`, let `K = 1 - ⌈x - (N+1) c⌉`, which is the number of `n ≤ N` with `u_n ≤ c`. If `K = 0`, the
  minimum is `x - N c`. If `K = N + 1`, it is `x`. In all cases with `K ≥ 1`, it is `c` times the minimum of the
  first `K` terms of the sequence of the same kind with `c' = ⌈1/c⌉ - 1/c` in place of `c` and
  `x' = red (x / c)` in place of `x`. Unless `K = N + 1`, the number of terms has become smaller; so these rules
  compute the minimum exactly, by a continued fraction algorithm for `c`. (`c' = 0` can occur, if `1/c` is an
  integer; the sequence is then constant and the rules still hold.)

*The minimum for large `N`*, for `x > 0`. All minima are positive.
* If `c` is irrational, the minimum tends to `0`.
* If `|c - p/q| < 1/q²` with coprime `p, q`, then the minimum is at most `2/q` as soon as `N ≥ T + q - 1`.
  (Every irrational `c` has infinitely many such fractions.)
* If `c = p/q` in lowest terms, the minimum is exactly `red (q x) / q` as soon as `N ≥ T + q - 1`.

The former edition proved only the formula `u_n = red (x - n c)` for `0 < x ≤ 1`. It said nothing about
the minimum and nothing about the limit, which are the two things the source asks for, and it left out all other `x`.

Conventions. The index `n` starts at `0`, so `n ≤ N` means `N + 1` terms. `⌊·⌋₊` and `⌈·⌉₊` are floor and
ceiling as natural numbers, equal to `0` for negative arguments. The third question of the source (has this been
studied, and with which tools) has no formal counterpart: the sequence is a circle rotation, see
Kuipers and Niederreiter, *Uniform Distribution of Sequences*.

Earlier work. In comments under the question, Fedor Petrov remarked that for large `n` the sequence is given by
fractional parts and that the limit is `1 - c`, and Kurisuto Asutora pointed to the book of Kuipers and
Niederreiter. Marcus Buffett's upstream pull request 117665 (29 November 2026, a proof of the parent mo-467195)
already proves in Lean the closed form of the sequence by fractional parts for every real `x` and
`0 < c < 1`, and the limit of the frequency for every `c`, including the rational case. Those two
parts are therefore left out of this edition, which states only the minimum.
-/

namespace OMA.S_mo_467195_c2

open Filter Topology

/-- `u` is the sequence of the source with parameter `c` and starting value `x`. -/
def IsSeq (c x : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = x ∧ ∀ n, (u n ≤ c → u (n + 1) = u n + (1 - c)) ∧ (c < u n → u (n + 1) = u n - c)

/-- The representative of `t` modulo `1` in the half-open interval `(0, 1]`. -/
noncomputable def red (t : ℝ) : ℝ := t - ⌈t⌉ + 1

/-- The number of steps after which the sequence is in `(0, 1]` for ever. -/
noncomputable def entry (c x : ℝ) : ℕ :=
  if x ≤ 0 then ⌊-x / (1 - c)⌋₊ + 1 else ⌈(x - 1) / c⌉₊

/-- `min {u_n : n ≤ N}`. -/
noncomputable def minUpTo (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one u

theorem main : ∀ (c x : ℝ) (u : ℕ → ℝ), 0 < c → c < 1 → IsSeq c x u →
    /- the minimum for a given `N` -/
    ((x ≤ 0 → ∀ N, minUpTo u N = x) ∧
      (0 < x → ∀ N ≤ entry c x, minUpTo u N = x - N * c) ∧
      (0 < x → 0 < x - entry c x * c ∧ x - entry c x * c ≤ 1 ∧
        IsSeq c (x - entry c x * c) (fun n => u (entry c x + n)) ∧
        ∀ N, entry c x ≤ N → minUpTo u N = minUpTo (fun n => u (entry c x + n)) (N - entry c x)) ∧
      (0 < x → x ≤ 1 → ∀ N K : ℕ, (K : ℤ) = 1 - ⌈x - (N + 1) * c⌉ →
        K = ((Finset.range (N + 1)).filter (fun n => u n ≤ c)).card ∧
        (K = 0 → minUpTo u N = x - N * c) ∧
        (K = N + 1 → minUpTo u N = x) ∧
        (1 ≤ K → ∀ v : ℕ → ℝ, IsSeq (⌈1 / c⌉ - 1 / c) (red (x / c)) v →
          minUpTo u N = c * minUpTo v (K - 1)))) ∧
    /- the minimum for large `N` -/
    ((0 < x → ∀ N, 0 < minUpTo u N) ∧
      (0 < x → Irrational c → Tendsto (minUpTo u) atTop (𝓝 0)) ∧
      (0 < x → ∀ p q : ℕ, 0 < q → Nat.Coprime p q → |c - p / q| < 1 / (q : ℝ) ^ 2 →
        ∀ N, entry c x + q ≤ N + 1 → minUpTo u N ≤ 2 / q) ∧
      (0 < x → ∀ p q : ℕ, 0 < q → Nat.Coprime p q → c = p / q →
        ∀ N, entry c x + q ≤ N + 1 → minUpTo u N = red (q * x) / q)) := by
  sorry

end OMA.S_mo_467195_c2
