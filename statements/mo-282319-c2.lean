-- corrects: mo-282319
import Mathlib

/-!
# Analytic continuation of `α(s) = ∑_{n > a} 1 / (n² - a²)^s` and the Riemann zeta function

Source: https://mathoverflow.net/questions/282319
Credit: @pankajarm

The source fixes a positive integer `a` and considers `α(s) = ∑_{n = a+1}^∞ 1 / (n² - a²)^s`, which
converges for `Re s > 1/2`. It asks for the analytic continuation of `α` to the left, above all at the
points `s = 1/2 - m` with `m = 0, 1, 2, …`, in a form that is usable at least numerically, and for the
relation to the Riemann zeta function or to related functions.

The theorem below gives the full answer. For every `a ≥ 1` put

  `F(s) = ∑_{j ≥ 0} (s(s+1)⋯(s+j-1) / j!) a^(2j) (ζ(2s+2j) - ∑_{n=1}^{a} n^(-(2s+2j)))`.

The bracket is the Hurwitz zeta value `ζ(2s+2j, a+1)`, written with the Riemann zeta function and a finite
sum. The theorem states the following.

* For `Re s > 1/2` the series of the source converges absolutely and its sum is `F(s)`.
* At every complex `s` that is not one of the points `1/2 - m`, `m = 0, 1, 2, …`, the series for `F(s)`
  converges absolutely and `F` is analytic at `s`.
* `F` is the only such function: a function that is analytic at all these `s` and equals `α` on the
  half-plane `Re s > 1/2` is equal to `F` at all these `s`.
* At the points `s = 1/2 - m`, which the asker needs most, the continuation has no value. Each of them is
  a simple pole: `|F(s)| → ∞`, and `(s - (1/2 - m)) F(s)` tends to the nonzero number
  `r = (-1)^m binom(2m, m) a^(2m) / (2 · 4^m)`.
* What can be computed at `s = 1/2 - m` is the finite part, the limit of `F(s) - r / (s - (1/2 - m))`.
  It exists and is given in closed form (`finitePart` below) by the terms `j ≠ m` of the series
  for `F`, an absolutely convergent series, together with Euler's constant and two finite sums.

So `F` is meromorphic on the whole complex plane, with simple poles exactly at `1/2, -1/2, -3/2, …`.

The former edition stated only the telescoping partial sums `∑_{k < N} 1 / ((k+2)² - 1)`, that is, the
case `a = 1`, `s = 1`. It had no continuation, no other value of `s` or `a`, and no zeta function.

Conventions. `z ^ s` for `z = n² - a² > 0` and for `z = n ≥ 1` is Mathlib's complex power, which is
`exp(s log z)` with the real logarithm. `riemannZeta` is Mathlib's zeta function on the complex plane; its
only pole is at `1`, and the argument `2s + 2j` is equal to `1` only if `s = 1/2 - j`, so the arbitrary
value that Mathlib assigns there plays no role at the points where `F` is claimed to be analytic, and it
does not occur in limits at a punctured neighbourhood or in `finitePart`.

Earlier work. PythonProgrammer77 (comment of 2026-12-27 on review issue #189679 of the open-math-agents
repository) gave a written argument and a short Lean file `ZetaPoles.lean` with auxiliary lemmas (the recurrence
of the residues, that they are not zero, and a geometric tail bound), without the continuation itself.
The method behind the series `F` is from the MathOverflow page itself: the comment by reuns (2017-09-29),
"Expand n^{-2s}(1-a^2 n^{-2})^{-s} with the binomial series". This edition claims only its formulation and
the Lean proof.
-/

namespace OMA.S_mo_282319_c2

/-- The term `1 / (n² - a²)^s` of the series in the source. -/
noncomputable def alphaTerm (a : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  1 / ((n : ℂ) ^ 2 - (a : ℂ) ^ 2) ^ s

/-- The series of the source, `α(s) = ∑_{n > a} 1 / (n² - a²)^s`. -/
noncomputable def alpha (a : ℕ) (s : ℂ) : ℂ :=
  ∑' n : {n : ℕ // a < n}, alphaTerm a s n

/-- The zeta function without its first `a` terms, `ζ(w) - ∑_{n=1}^{a} 1 / n^w`. -/
noncomputable def zetaTail (a : ℕ) (w : ℂ) : ℂ :=
  riemannZeta w - ∑ n ∈ Finset.Icc 1 a, 1 / (n : ℂ) ^ w

/-- The coefficient `s(s+1)⋯(s+j-1) / j! · a^(2j)`. -/
noncomputable def coeff (a j : ℕ) (s : ℂ) : ℂ :=
  (∏ i ∈ Finset.range j, (s + i)) / (j.factorial : ℂ) * (a : ℂ) ^ (2 * j)

/-- The `j`-th term of the series for the continuation. -/
noncomputable def contTerm (a : ℕ) (s : ℂ) (j : ℕ) : ℂ :=
  coeff a j s * zetaTail a (2 * s + 2 * j)

/-- The continuation `F(s)`. -/
noncomputable def alphaCont (a : ℕ) (s : ℂ) : ℂ :=
  ∑' j : ℕ, contTerm a s j

/-- The point `1/2 - m`. -/
noncomputable def pole (m : ℕ) : ℂ := 1 / 2 - m

/-- The residue `(-1)^m binom(2m, m) a^(2m) / (2 · 4^m)` of the continuation at `1/2 - m`. -/
noncomputable def residue (a m : ℕ) : ℂ :=
  (-1) ^ m * ((2 * m).choose m : ℂ) * (a : ℂ) ^ (2 * m) / (2 * 4 ^ m)

/-- The finite part of the continuation at `s = 1/2 - m`: the terms `j ≠ m` of the series for `F(1/2 - m)`,
plus `2 r (γ - (1 + 1/2 + ⋯ + 1/a)) + r ∑_{i < m} 1 / (1/2 - m + i)`, where `r` is the residue and `γ`
is Euler's constant. -/
noncomputable def finitePart (a m : ℕ) : ℂ :=
  (∑' j : {j : ℕ // j ≠ m}, contTerm a (pole m) j)
    + 2 * residue a m * ((Real.eulerMascheroniConstant : ℂ) - ∑ n ∈ Finset.Icc 1 a, 1 / (n : ℂ))
    + residue a m * ∑ i ∈ Finset.range m, 1 / (pole m + i)

theorem main : ∀ a : ℕ, 1 ≤ a →
    (∀ s : ℂ, 1 / 2 < s.re →
      Summable (fun n : {n : ℕ // a < n} => ‖alphaTerm a s n‖) ∧ alphaCont a s = alpha a s) ∧
    (∀ s : ℂ, (∀ m : ℕ, s ≠ pole m) →
      Summable (fun j : ℕ => ‖contTerm a s j‖) ∧ AnalyticAt ℂ (alphaCont a) s) ∧
    (∀ G : ℂ → ℂ, (∀ s : ℂ, (∀ m : ℕ, s ≠ pole m) → AnalyticAt ℂ G s) →
      (∀ s : ℂ, 1 / 2 < s.re → G s = alpha a s) →
      ∀ s : ℂ, (∀ m : ℕ, s ≠ pole m) → G s = alphaCont a s) ∧
    (∀ m : ℕ,
      residue a m ≠ 0 ∧
      Filter.Tendsto (fun s => (s - pole m) * alphaCont a s) (nhdsWithin (pole m) {pole m}ᶜ)
        (nhds (residue a m)) ∧
      Filter.Tendsto (fun s => ‖alphaCont a s‖) (nhdsWithin (pole m) {pole m}ᶜ) Filter.atTop ∧
      Summable (fun j : {j : ℕ // j ≠ m} => ‖contTerm a (pole m) j‖) ∧
      Filter.Tendsto (fun s => alphaCont a s - residue a m / (s - pole m))
        (nhdsWithin (pole m) {pole m}ᶜ) (nhds (finitePart a m))) := by
  sorry

end OMA.S_mo_282319_c2
