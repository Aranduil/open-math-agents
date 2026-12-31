-- corrects: mo-446552
import Mathlib

/-!
# An explicit formula of type (A) for every Baire 1 function

Source: https://mathoverflow.net/questions/446552 (Sam Sanders, asked 2023-05-10).
Credit: @pankajarm

## The question

The site shows, word for word:

> Given a Baire 1 function $f$, is there an explicit formula, in the spirit of (A) below, that
> defines from $f$ a sequence $(f_n)_{n\in\mathbb{N}}$ of continuous functions with pointwise limit
> $f$? More generally, for which classes of functions larger than the upper semi-continuous ones do
> such explicit representations exist?
>
> The model is the formula for an upper semi-continuous function $f$ on $[0,1]$:
> $$f_n(x):=\sup_{y\in[0,1]}\big(f(y)-n|x-y|\big).\qquad (A)$$
> Each $f_n$ is continuous and $f_n\to f$ pointwise.
>
> **Definitions**
> - $f$ is Baire 1 if it is the pointwise limit of a sequence of continuous functions.
> - $f$ is upper semi-continuous if $\limsup_{y\to x}f(y)\le f(x)$ for every $x$.
> - The source speaks of functions on the reals, but (A) takes the supremum over $[0,1]$.
> - "Explicit" is not defined in the source. The formula may use constructs from equivalent
>   definitions of Baire 1, for example Baire's characterisation theorem.
>
> **What counts as a solution**: an explicit formula for $f_n$ in terms of $f$ (and data attached
> to $f$ by a stated equivalent definition of Baire 1), with proof that each $f_n$ is continuous
> and $f_n\to f$ pointwise; or a precise theorem that no formula of a stated type exists.

## What is stated

This file answers the first question only. The second question, for which classes of functions
larger than the upper semi-continuous ones such representations exist, is not answered here.

The equivalent definition used: `f : ℝ → ℝ` is Baire 1 if and only if for every precision
`k` there are closed sets `F k j` (`j : ℕ`) covering `ℝ` and reals `a k j` with
`|f x - a k j| ≤ 1/(k+1)` on `F k j` (a "cover" of `f`). For any such cover and any enumeration
`E : ℕ → ℕ × ℕ` of all pairs `(k, j)`, the formula

`f_n(x)` = start from 0 and, for `i = n, n-1, ..., 0` with `(k, j) = E i` and `F k j` nonempty,
clamp the current value to `[a k j - r, a k j + r]`, where `r = 1/(k+1) + n · dist(x, F k j)`,

defines `n`-Lipschitz (so continuous) functions `f_n` with `f_n(x) → f(x)` for every real `x`.
As in (A), each clamp is a supremum or infimum with a slope-`n` distance penalty. The theorem
states both the equivalence and the formula's properties; `f` need not be bounded.

## Credit and earlier work

* The MathOverflow page has no answer and no comment (read 2026-12-31).
* The parent statement `mo-446552` states only that (A) returns `x` for `f(y) = y` on `[0, 1]`.
  The site's review file flags it (open review, 30 November 2026): "Held for review (evening patrol,
  30 Nov): same submitter class review as the 217 others; main is a one-line sup identity on [0,1]."
* The closed-cover data are a direct form of the Lebesgue–Hausdorff theorem (`f` is Baire 1 iff
  `f⁻¹(U)` is `F_σ` for every open `U`), applied to balls; the theorem here proves the equivalence
  itself. The data are closed sets and constants only, not a sequence of continuous functions.
* Public Lean already has the general facts (google-deepmind/formal-papers, PaperLib, commit
  829bf655c5): `Descriptive.isBaireOne_iff_isBaireClassOne_real` (the Lebesgue–Hausdorff–Banach
  theorem) and `Descriptive.isBaireOne_iff_exists_isClosed_iUnion` in
  PaperLib/SetTheory/Descriptive/BaireOne.lean, which give the equivalence half in substance, and
  formula (A) itself as `baireSupApprox` (with slope `n + 1`) with `tendsto_baireSupApprox` in
  PaperLib/Topology/Semicontinuity/BaireApproximation.lean. The clamp fold below, with its
  Lipschitz bound and its limit, is the part not found in public Lean.
* The formula and its proof were found with Codex.

## How it is settled

From continuous `g_m → f`: let `F k j = ⋂_{m ≥ M} {x : |g_m x - q| ≤ 1/(k+1)}` and `a k j = q`, where
`j` lists the pairs `(q, M) ∈ ℚ × ℕ`. Conversely, each clamp keeps an `n`-Lipschitz value
`n`-Lipschitz. For fixed `x` and `k`, pick `j` with `x ∈ F k j` and `i` with `E i = (k, j)`. For
large `n` every step `i' < i` has an interval containing `f(x)` (the distance to a closed set
missing `x` is positive), so it moves nothing away from `f(x)`, and step `i` puts the value within
`2/(k+1)` of `f(x)`, whatever the steps above `i` did.
-/

namespace OMA.S_mo_446552_c2

open Filter Topology

/-- Baire 1: a pointwise limit of continuous functions. -/
def BaireOne (f : ℝ → ℝ) : Prop :=
  ∃ g : ℕ → ℝ → ℝ, (∀ n, Continuous (g n)) ∧ ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))

/-- The precision `1/(k+1)`. -/
noncomputable def δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- For each precision `k`, closed sets `F k j` cover `ℝ`, and `f` is within `δ k` of `a k j`
on `F k j`. -/
def Cover (f : ℝ → ℝ) (F : ℕ → ℕ → Set ℝ) (a : ℕ → ℕ → ℝ) : Prop :=
  (∀ k j, IsClosed (F k j)) ∧ (∀ k x, ∃ j, x ∈ F k j) ∧
    ∀ k j x, x ∈ F k j → |f x - a k j| ≤ δ k

open Classical in
/-- Clamp `z` to `[a - r, a + r]`, `r = δ k + n · dist(x, F k j)`; skip an empty set. -/
noncomputable def step (F : ℕ → ℕ → Set ℝ) (a : ℕ → ℕ → ℝ) (n k j : ℕ) (x z : ℝ) : ℝ :=
  if (F k j).Nonempty then
    min (a k j + (δ k + n * Metric.infDist x (F k j)))
      (max (a k j - (δ k + n * Metric.infDist x (F k j))) z)
  else z

/-- `f_n(x)`: the steps for `i = n, n-1, ..., 0` applied to 0, the step for `i = 0` last. -/
noncomputable def formula (F : ℕ → ℕ → Set ℝ) (a : ℕ → ℕ → ℝ) (E : ℕ → ℕ × ℕ) (n : ℕ)
    (x : ℝ) : ℝ :=
  (List.range (n + 1)).foldr (fun i z => step F a n (E i).1 (E i).2 x z) 0

theorem main : ∀ f : ℝ → ℝ,
    (BaireOne f ↔ ∃ F a, Cover f F a) ∧
    ∀ F a, Cover f F a → ∀ E : ℕ → ℕ × ℕ, Function.Surjective E →
      (∀ n, Continuous (formula F a E n) ∧
        ∀ x y, |formula F a E n x - formula F a E n y| ≤ (n : ℝ) * |x - y|) ∧
      ∀ x, Tendsto (fun n => formula F a E n x) atTop (𝓝 (f x)) := by
  sorry

end OMA.S_mo_446552_c2
