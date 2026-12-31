-- corrects: mo-301738
import Mathlib

/-!
# Existence and uniqueness of a diagonal point for a monotone homogeneous map

Source: https://mathoverflow.net/questions/301738
Credit: @pankajarm

The question considers a function `f : ℝ₊ⁿ → ℝⁿ` on the positive orthant
`PosOrth n = {c : Fin n → ℝ | ∀ i, 0 < c i}` satisfying:

1. `∂fᵢ/∂cⱼ > 0 ↔ i = j`, and all partial derivatives are nonzero (so `∂fᵢ/∂cᵢ > 0`
   and `∂fᵢ/∂cⱼ < 0` for `i ≠ j`);
2. `lim_{cᵢ → ∞} fᵢ(c) = +∞` (holding the other coordinates fixed);
3. `lim_{cⱼ → ∞} fᵢ(c) = Aᵢ` for every `j ≠ i`, where `Aᵢ` does not depend on `j`
   (holding the other coordinates fixed);
4. `f(t • c) = f(c)` for all `t > 0`.

The asker wants a proof that there exists a (unique, up to positive scaling) `c ∈ ℝ₊ⁿ`
with `fᵢ(c) = fⱼ(c)` for all `i, j`, and the thread's answer (Neil Strickland) points out
that existence hinges on properness of the induced map to the quotient modulo the diagonal,
noting it is unclear whether the stated differential/limit conditions guarantee properness.

This edition states the complete four-part resolution:

1. **Uniqueness up to positive scaling (`n ≥ 2`)**: for any `f` satisfying the hypotheses,
   any two points `c, d ∈ PosOrth n` where all coordinates of `f` are equal satisfy
   `d = t • c` for some `t > 0`.
2. **Existence for `n = 2`**: under the stated hypotheses alone, a point `c ∈ PosOrth 2`
   with `f c 0 = f c 1` always exists.
3. **Failure of existence for every `n ≥ 3` without properness**: for every `n ≥ 3`, there
   exists a smooth (`C^∞`) map `f : PosOrth n → ℝⁿ` satisfying all four hypotheses of the
   question for which no `c ∈ PosOrth n` has all coordinates of `f c` equal (resolving Neil
   Strickland's question on whether the stated conditions force properness).
4. **Existence for all `n ≥ 2` under properness**: if in addition the coordinate spread
   `maxᵢ fᵢ(c) - minᵢ fᵢ(c)` diverges as `c` approaches the boundary of the open simplex
   `{c ∈ PosOrth n | ∑ i, c i = 1}`, then a point `c ∈ PosOrth n` with all coordinates
   of `f c` equal exists (and is unique up to positive scaling by part 1).

Conventions:
- `SatisfiesHypotheses` requires `DifferentiableOn ℝ f (PosOrth n)`, matching the problem's
  differentiability assumption, while part 3's counterexample is explicitly smooth
  (`ContDiffOn ℝ ⊤ f (PosOrth n)`, matching the asker's comment on `C^∞` regularity).
- `n = 1` is excluded from part 1 because positive homogeneity forces `f` to be constant on
  `ℝ₊¹`, making `SatisfiesHypotheses 1 f` vacuously unsatisfiable.
- Quantifying `∃ A : Fin n → ℝ` outside `∀ c ∈ PosOrth n` is equivalent under homogeneity
  to requiring the limit along `cⱼ → ∞` (`j ≠ i`) to be a finite constant independent of `j`.

Earlier work: `statements/mo-301738.lean` stated only the one-dimensional intermediate
value theorem on `[a, b]` and did not formalize the `n`-dimensional problem. Issue #195545
(@jswiergo and @vmancier, 2026-12-05 to 2026-12-25) flagged this omission. For the `n = 3`
refutation, @AndrewG179's PR #173576 (created 2026-12-01, merged 2026-12-03) came first,
followed by @PythonProgrammer77's comment on issue #195545 (2026-12-27), which published a
written analysis giving the `n >= 3` counterexample `f_i(c) = A_i + c_i / sum_{k != i} c_k`
with `A = (2, 0, ..., 0)`, refuting properness along `(s, 1, ..., 1)`, and establishing
existence under `min_i f_i > max_i A_i`, accompanied by a partial Lean file (`EqualLevels.lean`,
44 lines) formalizing only the three-variable algebraic obstruction (`noTriple`), scaling
invariance (`scaled`), and an abstract monotone comparison uniqueness lemma (`compare`), without
formalizing differentiability, smoothness, the `n >= 3` counterexample hypotheses, or existence.
This edition claims only the added parts and their Lean 4 formalization and proof: uniqueness
up to positive scaling for every `n >= 2`, existence for `n = 2`, existence under properness,
and the smooth counterexample for every `n >= 3`.
-/

namespace OMA.S_mo_301738_c2

open Filter Topology

/-- The positive orthant `ℝ₊ⁿ`. -/
def PosOrth (n : ℕ) : Set (Fin n → ℝ) :=
  {c | ∀ i, 0 < c i}

/-- The open standard `(n - 1)`-simplex inside `ℝ₊ⁿ`. -/
def OpenSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {c | (∀ i, 0 < c i) ∧ ∑ i, c i = 1}

/-- All coordinates of `v` are equal. -/
def AllEqual {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, v i = v j

/-- The four conditions from MathOverflow 301738 on `f : ℝ₊ⁿ → ℝⁿ`. -/
def SatisfiesHypotheses (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  DifferentiableOn ℝ f (PosOrth n) ∧
  (∀ c ∈ PosOrth n, ∀ i : Fin n,
    0 < deriv (fun s => f (Function.update c i s) i) (c i)) ∧
  (∀ c ∈ PosOrth n, ∀ i j : Fin n, i ≠ j →
    deriv (fun s => f (Function.update c j s) i) (c j) < 0) ∧
  (∀ c ∈ PosOrth n, ∀ i : Fin n,
    Tendsto (fun s => f (Function.update c i s) i) atTop atTop) ∧
  (∃ A : Fin n → ℝ, ∀ c ∈ PosOrth n, ∀ i j : Fin n, i ≠ j →
    Tendsto (fun s => f (Function.update c j s) i) atTop (𝓝 (A i))) ∧
  (∀ c ∈ PosOrth n, ∀ t : ℝ, 0 < t → f (t • c) = f c)

/-- Properness (boundary coercivity) on the open simplex: the coordinate spread
`maxᵢ fᵢ(c) - minᵢ fᵢ(c)` exceeds any bound `M` near the boundary of `OpenSimplex n`. -/
def SpreadProper (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ c ∈ OpenSimplex n, (∃ i : Fin n, c i < δ) → ∃ i j : Fin n, M < f c i - f c j

theorem main :
    (∀ (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ)),
      2 ≤ n → SatisfiesHypotheses n f →
      ∀ c ∈ PosOrth n, ∀ d ∈ PosOrth n,
        AllEqual (f c) → AllEqual (f d) → ∃ t : ℝ, 0 < t ∧ d = t • c) ∧
    (∀ f : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      SatisfiesHypotheses 2 f → ∃ c ∈ PosOrth 2, AllEqual (f c)) ∧
    (∀ n : ℕ, 3 ≤ n →
      ∃ f : (Fin n → ℝ) → (Fin n → ℝ),
        ContDiffOn ℝ ⊤ f (PosOrth n) ∧ SatisfiesHypotheses n f ∧
        ∀ c ∈ PosOrth n, ¬ AllEqual (f c)) ∧
    (∀ (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ)),
      2 ≤ n → SatisfiesHypotheses n f → SpreadProper n f →
      ∃ c ∈ PosOrth n, AllEqual (f c)) := by
  sorry

end OMA.S_mo_301738_c2
