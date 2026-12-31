-- corrects: mo-271918
import Mathlib

/-!
# Single-max reduction, small classes and hierarchy separation for signed sums of maxima of linear functions

Source: https://mathoverflow.net/questions/271918 (asked by Student on 2017-06-11).

The parent statement `mo-271918` (`statements/mo-271918.lean` blob `490c62e0e49f`, added in merged
PR #111381 `@jaredwilder`, 2026-11-29 to 2026-12-01; proof `proofs/mo-271918.lean` blob
`bfc3e7932781`, added in merged batch PR #175601 `@mjkang-estrella`, 2026-12-01 to 2026-12-03,
holding 47 pts on the live API; closed unmerged PR #114257 `@timlantin`, 2026-11-29; merged batch
PRs #174064 `@AndrewG179` (2026-12-01 to 2026-12-03) and #177953 `@pankajarm` (2026-12-02 to
2026-12-05), in which `mo-271918` was rejected; open PRs #176459 `@max-otc` and #181453
`@MattGaiser`; flagged in `content/community_review.json` and review issue #199129) only deduced
routine consequences of assuming a `signedSum` representation (winner-cell cover, positive
homogeneity, vanishing at zero), without characterizing representability, single-max reduction,
or the `F_{k, n}` hierarchy.

This corrected edition reuses the parent's `maxLinear` and `signedSum` definitions on `Fin n -> R`
and formalizes the following results for every dimension `n >= 1`.

The site's displayed problem text, word for word:

> For positive integers $k,n$, let $\mathcal{F}_{k,n}$ be the set of functions $\mathbb{R}^n\to\mathbb{R}$ of the form
> $$f=\sum_{i}\sigma_i\max\{L_{i1},\dots,L_{ik}\}\quad(\text{finite sum}),$$
> with each $L_{ij}:\mathbb{R}^n\to\mathbb{R}$ linear and $\sigma_i\in\{\pm1\}$.
> 1. Is there a structure/classification theorem for the polyhedral structure (linearity regions) of functions in $\mathcal{F}_{k,n}$? Necessary properties? When is it a hyperplane arrangement?
> 2. How can one decide whether a given function $\mathbb{R}^n\to\mathbb{R}$ lies in $\mathcal{F}_{k,n}$ (fixed $k,n$)?
> 3. When can $f\in\mathcal{F}_{k,n}$ be rewritten as $\pm\max\{P_1,\dots,P_t\}$ with $P_j$ linear?

Part 1 below answers question 3 for both signs (a function in `F_{k, n}` is homogeneous CPWL, so
it is `+max` of linear forms exactly when it is convex, and `-max` exactly when it is concave).
Part 2 gives membership criteria for `k = 1` and `k = 2` (question 2 for those `k`; for `k = 2` and
`n = 1, 2` a criterion by homogeneous CPWL and the odd part), and Part 3 separates the first levels.
Question 1, and question 2 for `k >= 3`, are not stated (see Earlier work).
The description of `Union_{k >= 1} F_{k, n}` (a function lies in some `F_{k, n}` if and only if it
is a difference of two maxima of linear functionals, if and only if it is continuous, positively
homogeneous and piecewise linear) is known and already public in Lean 4 (PaperLib, see Earlier
work, which credits the papers); it is used in the proof only as an internal lemma and is not stated
or claimed here.
1. **Exact Single-Max Reduction Criterion, for both signs**:
   A function `f : (Fin n -> R) -> R` is representable as a **single** maximum `maxLinear n k L`
   (for some `k >= 1`) **if and only if** `IsHomCPWL n f` and `ConvexOn R Set.univ f`, and as
   `-maxLinear n k L` **if and only if** `IsHomCPWL n f` and `ConcaveOn R Set.univ f`.
2. **Exact Characterizations of `F_{1, n}`, `F_{2, n}`, `F_{2, 1}`, and `F_{2, 2}`**:
   - `InF n 1 f <-> exists L : (Fin n -> R) ->_R R, forall x, f x = L x`.
   - `InF n 2 f` holds **if and only if** `f` is a linear functional plus a finite real linear
     combination of absolute values of linear functionals (hyperplane / 1-hidden-layer ReLU form
     `L0 x + sum_i c_i |u_i x|`). That every `f` in `F_{2, n}` has a linear odd part
     `f x - f (-x)` is known (see Earlier work) and is not stated.
   - In dimension `n = 1`, `IsHomCPWL 1 f -> InF 1 2 f` (`F_{2, 1}` exhausts all homogeneous CPWL
     functions).
   - In dimension `n = 2`, `InF 2 2 f <-> IsHomCPWL 2 f /\ exists L, forall x, f x - f (-x) = L x`.
3. **Strict Separation of the Hierarchy `F_{1, n} < F_{2, n} < F_{3, n}` and Dimension Threshold `n >= 3`**:
   - For all `n >= 1`, `x |-> |x 0|` lies in `F_{2, n} \ F_{1, n}`.
   - For all `n >= 2`, `x |-> max 0 (max (x 0) (x 1))` lies in `F_{3, n} \ F_{2, n}`.
   - For all `n >= 3`, the even homogeneous CPWL function
     `h(x) = max(0, x 0, x 1, x 2) + max(0, -x 0, -x 1, -x 2)` has zero (hence linear) odd part
     and lies in `F_{4, n}`, yet `h` does NOT lie in `F_{2, n}` (showing the `n = 2` linear-odd-part
     criterion fails in dimension `>= 3`).

Earlier work:
- MathOverflow 271918 (Polyhedral structure of functions writable as a finite signed sum of max of
  linear functions, asked by Student on 2017-06-11; 1 answer by Wlod AA on 2017-06-12 covering
  the convex supporting-hyperplane case, after which Student clarified in comments that the
  signed-sum case breaks convexity; 5 comments by Student and Wlod AA).
- Published literature formalized here:
  * Not claimed (used as an internal lemma): the max-min lattice representation of continuous
    piecewise-linear functions is S. Ovchinnikov, Max-min representation of piecewise linear
    functions, Beitr. Algebra Geom. 43(1) (2002), 297-302 (`arXiv:math/0009026`); the
    difference-of-convex decomposition for positively homogeneous CPWL functions is D. Melzer (1986)
    and A. Kripfganz & R. Schulze (1987).
  * The max-min representation is public in Lean 4 in PaperLib (`google-deepmind/formal-papers`):
    `PaperLib/Topology/PL/MaxMin.lean`, `isPiecewiseAffineOn_univ_iff_exists_max_min_affine` (piecewise
    affine maps on a real topological vector space), and
    `PaperLib/Optimization/PiecewiseLinear/MaxMinLattice.lean`, `exists_min_max_linear_of_open_closure`
    (the lattice form with linear functionals; with `U = D` the whole space it gives the
    representation used here). From there the description of `Union_k F_{k, n}` takes only routine
    steps, so it is not stated in this edition.
  * Parts 1-3: convex piecewise-linear functions as single maxima / support functions of polytopes
    is classical convex analysis; hinging hyperplanes (`F_{2, n}`) are L. Breiman (1993).
  * S. Wang and X. Sun, IEEE Trans. Inform. Theory 51(12), 2005, 4425-4431, Theorem 1, write every
    continuous piecewise-linear function on `R^n` as a signed sum of maxima of `n + 1` affine
    functions. C. Koutschan, B. Moser, A. Ponomarchuk and J. Schicho, `arXiv:2305.16933` (2023),
    show (Theorem 2.4) that the arguments can be taken among the function's own pieces (so linear pieces for a
    homogeneous function, giving `F_{n + 1, n}` = all homogeneous CPWL functions) and that
    `max(0, x_1, ..., x_n)` is not in `F_{n, n}`; the second item of Part 3 is the case `n = 2` of
    their Theorem 5.4. These `k = n + 1` results are credited here and are not stated.
  * `@AndrewG179`'s batch PR #174064 (2026-12-01, merged, with its `mo-271918` files rejected)
    carried a different statement of the parent with a complete Lean proof (66 lines, no `sorry`,
    read, not compiled here): for signed sums with `k = 2` the odd part `f x - f (-x)` is linear,
    and `+-f` is a single maximum if and only if a linear form agrees with the selected piece on
    each winner cell and lies below the other pieces. The linear odd part on `F_{2, n}` is
    therefore not new; it is kept in the proof as an unclaimed lemma and is not stated. Their
    single-max criterion assumes a signed-sum representation and a supporting form on every cell;
    the convexity criterion of Part 1 does not follow from it by a short step (a convex function
    must first be given such a representation, and a supporting form found on cells with empty
    interior), so Part 1 stays.
  * Not stated in this edition: the question's polyhedral-structure and hyperplane-arrangement
    questions, and a membership test for `F_{k, n}` when `3 <= k <= n`.
  This edition claims only this Lean 4 formulation and proof.
- Upstream parent `mo-271918`: `statements/mo-271918.lean` (blob `490c62e0e49f`, merged PR #111381
  `@jaredwilder`, created 2026-11-29, merged 2026-12-01, head `42f09bb84f`, merge `64f28d1988`);
  `proofs/mo-271918.lean` (blob `bfc3e7932781`, merged batch PR #175601 `@mjkang-estrella`,
  created 2026-12-01, merged 2026-12-03, head `1158c83c6b`, merge `b526351f6d`, holding 47 pts on
  the live API); closed unmerged PR #114257 (`@timlantin`, 2026-11-29); merged batch PRs #174064
  (`@AndrewG179`, 2026-12-01 to 2026-12-03) and #177953 (`@pankajarm`, 2026-12-02 to 2026-12-05),
  in which `mo-271918` was rejected; open PRs #176459 (`@max-otc`) and #181453 (`@MattGaiser`).
- Review issue #199129 (opened by `@CydeWeys`, 2026-12-05; confirmed by `@mradon1337`, 2026-12-05,
  and `@jswiergo`, 2026-12-06; closed 2026-12-26 and recorded in `content/community_review.json`;
  prose review discussion only, no Lean proof of a corrected statement was posted).
-/

namespace OMA.S_mo_271918_c2

/-- Maximum of `k >= 1` linear functionals on `Fin n -> R` (reused from parent `mo-271918`). -/
noncomputable def maxLinear (n k : ℕ) [NeZero k]
    (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => L j x)

/-- Finite signed sum (`sigma_i in {+1, -1}`) of `m` maxima of `k >= 1` linear functionals
(reused from parent `mo-271918`). -/
noncomputable def signedSum (n k m : ℕ) [NeZero k]
    (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (σ : Fin m → Bool) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * maxLinear n k (L i) x

/-- Membership in `F_{k, n}`: `f` equals `signedSum n k m L sigma` for some `m, L, sigma`. -/
def InF (n k : ℕ) [NeZero k] (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (m : ℕ) (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (σ : Fin m → Bool),
    ∀ x, f x = signedSum n k m L σ x

/-- Continuous, positively homogeneous piecewise-linear function on `Fin n -> R` (finitely many
linear pieces covering the domain). -/
def IsHomCPWL (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  Continuous f ∧
  (∀ c : ℝ, 0 ≤ c → ∀ x, f (c • x) = c * f x) ∧
  ∃ S : Finset ((Fin n → ℝ) →ₗ[ℝ] ℝ), ∀ x, ∃ L ∈ S, f x = L x

/-- Single-max representability: `f = maxLinear n k L` for some `k >= 1`. -/
def IsSingleMax (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ),
    ∀ x, f x = maxLinear n k L x

/-- Exact single-max reduction, characterizations of `F_{1, n}`,
`F_{2, n}`, `F_{2, 1}`, and `F_{2, 2}`, and strict hierarchy / dimension separation
(MathOverflow 271918). -/
theorem main :
    (∀ (n : ℕ), 1 ≤ n → ∀ f : (Fin n → ℝ) → ℝ,
      (IsSingleMax n f ↔ IsHomCPWL n f ∧ ConvexOn ℝ Set.univ f) ∧
      ((∃ (k : ℕ) (_ : NeZero k) (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ),
          ∀ x, f x = -maxLinear n k L x) ↔
        IsHomCPWL n f ∧ ConcaveOn ℝ Set.univ f)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ f : (Fin n → ℝ) → ℝ,
      (InF n 1 f ↔ ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x, f x = L x) ∧
      (InF n 2 f ↔
        ∃ (L₀ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (m : ℕ) (c : Fin m → ℝ)
          (u : Fin m → (Fin n → ℝ) →ₗ[ℝ] ℝ),
          ∀ x, f x = L₀ x + ∑ i : Fin m, c i * |u i x|)) ∧
    (∀ f : (Fin 1 → ℝ) → ℝ, IsHomCPWL 1 f → InF 1 2 f) ∧
    (∀ f : (Fin 2 → ℝ) → ℝ,
      (InF 2 2 f ↔
        IsHomCPWL 2 f ∧ ∃ L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, ∀ x, f x - f (-x) = L x)) ∧
    (∀ (n : ℕ) (h1 : 1 ≤ n),
      let f₁ : (Fin n → ℝ) → ℝ := fun x => |x ⟨0, by omega⟩|
      InF n 2 f₁ ∧ ¬ InF n 1 f₁) ∧
    (∀ (n : ℕ) (h2 : 2 ≤ n),
      let g : (Fin n → ℝ) → ℝ := fun x => max 0 (max (x ⟨0, by omega⟩) (x ⟨1, by omega⟩))
      InF n 3 g ∧ ¬ InF n 2 g) ∧
    (∀ (n : ℕ) (h3 : 3 ≤ n),
      let h : (Fin n → ℝ) → ℝ := fun x =>
        max 0 (max (x ⟨0, by omega⟩) (max (x ⟨1, by omega⟩) (x ⟨2, by omega⟩))) +
        max 0 (max (-x ⟨0, by omega⟩) (max (-x ⟨1, by omega⟩) (-x ⟨2, by omega⟩)))
      IsHomCPWL n h ∧ (∀ x, h x - h (-x) = 0) ∧ InF n 4 h ∧ ¬ InF n 2 h) := by
  sorry

end OMA.S_mo_271918_c2
