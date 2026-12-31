-- corrects: mo-332991
import Mathlib

/-!
# Fewest dot-product queries that recover `n` unit vectors of `ℝ^d`

Source: https://mathoverflow.net/questions/332991 (asker Joseph O'Rourke). The problem text says:

"Let $V=\{v_1,\dots,v_n\}$ be $n$ distinct unknown unit vectors in $\mathbb R^d$. A query consists of an index $i$ and a query vector $v$, both of your choice, and returns the dot product $v\cdot v_i$. What is the fewest number of queries, as a function of $n$ and $d$, that determines $V$ uniquely almost surely, and which strategy achieves it?

**Conventions**
- Different queries may use different query vectors, and the same query vector may be used for several indices.
- "Almost surely" is meant to exclude coincidences, such as a query vector equal to one of the unknown vectors.

**What counts as an answer:** a strategy with its number of queries as a function of $n$ and $d$, and a proof that no strategy uses fewer.

**Example.** Take $n=3$, $d=2$, $v_1=(1,0)$, $v_2=(0,1)$, $v_3=\big(\tfrac1{\sqrt2},\tfrac1{\sqrt2}\big)$, and use the single query vector $v=\big(-\tfrac1{\sqrt5},\tfrac2{\sqrt5}\big)$ for all three indices. The answers are $-\tfrac1{\sqrt5}$, $\tfrac2{\sqrt5}$ and $\tfrac1{\sqrt{10}}$. Together with $|v_i|=1$ this gives $6$ equations in $6$ unknowns, but there are eight solutions, two for each $v_i$. Another one is
$$v_1=\big(-\tfrac35,-\tfrac45\big),\quad v_2=\big(-\tfrac45,\tfrac35\big),\quad v_3=\big(-\tfrac7{5\sqrt2},-\tfrac1{5\sqrt2}\big).$$
So three queries of this kind are not enough here, and the question is which and how many more are needed."

The choices made here. `ℝ^d` is `EuclideanSpace ℝ (Fin d)` and the dot product is the inner
product. A configuration is a map `v : Fin n → ℝ^d` of unit vectors that is injective (the
vectors are distinct and indexed, as queries name an index). A strategy is adaptive: the `t`-th
query (an index and a query vector) is any function of the answers to the earlier queries. A
strategy with `m` queries determines `v` when every configuration giving the same `m` answers
equals `v`. Almost surely refers to the `n` vectors drawn independently from the rotation
invariant surface measure on the unit sphere; for this the strategy's choices are assumed
measurable.

`main` states:
1. `n * d` queries always suffice (the coordinates of every vector, not adaptive);
2. for `d ≥ 2`, every measurable adaptive strategy with fewer than `n * d` queries determines
   almost no configuration, even when only the set `{v_1, ..., v_n}` is to be found;
3. for `d = 1`, where at most two distinct unit vectors exist (`1` and `-1`), one query
   determines every indexed configuration with `n = 1` or `n = 2`, and without a query no
   indexed configuration is determined. So for indexed vectors the answer is `n * d` for
   `d ≥ 2` and `1` for `d = 1`. For the unordered set the answer is the same, except when
   `d = 1` and `n = 2`: the set is then always `{1, -1}` and needs no query. This last remark
   is not part of the theorem.

A query names an index, so for `n = 0` there is no strategy in this model; parts 1 and 3
take `n ≥ 1` (for `n = 0` nothing is unknown). Not stated: randomized strategies (they reduce
to the deterministic case by fixing the random choices).

Earlier work. Gerhard Paseman's comment on the question (31 May 2019) notes that `n * d` queries
with a known orthonormal frame suffice and that almost surely `n * d` are needed, since any
nonzero unknown component can have either sign. The parent statement `mo-332991` treats only
query plans fixed in advance and replaces almost surely by an explicit exclusion; upstream
review issue 233778 (CydeWeys, 9 December 2026, confirmed by Cameron-Lyons and doncan-orozco)
flags both points and the case `d = 1`, `n = 2`. In a comment on that issue (9 December 2026)
ckpxgfnksd-max gave a written proof of the answer: `n * d` is optimal almost surely for adaptive
and randomized strategies and for the unordered set, and one query settles `d = 1`, `n = 2`.
That comment has no Lean. What is new here is only the Lean proof.
-/

namespace OMA.S_mo_332991_c2

open MeasureTheory

/-- `ℝ^d`. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An adaptive strategy: the `t`-th query, as a function of the first `t` answers. -/
abbrev Strategy (n d : ℕ) := (t : ℕ) → (Fin t → ℝ) → Fin n × Vec d

/-- The answers to the first `t` queries of strategy `s` on configuration `v`. -/
noncomputable def answers {n d : ℕ} (s : Strategy n d) (v : Fin n → Vec d) :
    (t : ℕ) → Fin t → ℝ
  | 0 => Fin.elim0
  | t + 1 => Fin.snoc (answers s v t)
      (inner ℝ (s t (answers s v t)).2 (v (s t (answers s v t)).1))

/-- A configuration: `n` distinct unit vectors. -/
def IsConfig {n d : ℕ} (v : Fin n → Vec d) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ Function.Injective v

/-- The first `m` answers of `s` single out `v` among all configurations. -/
def Determines {n d : ℕ} (s : Strategy n d) (m : ℕ) (v : Fin n → Vec d) : Prop :=
  ∀ v', IsConfig v' → answers s v' m = answers s v m → v' = v

/-- The first `m` answers of `s` single out the set `{v_1, ..., v_n}` among all
configurations. -/
def DeterminesSet {n d : ℕ} (s : Strategy n d) (m : ℕ) (v : Fin n → Vec d) : Prop :=
  ∀ v', IsConfig v' → answers s v' m = answers s v m → Set.range v' = Set.range v

/-- The surface measure on the unit sphere of `ℝ^d`, as a measure on `ℝ^d`. -/
noncomputable def sphereMeasure (d : ℕ) : Measure (Vec d) :=
  ((volume : Measure (Vec d)).toSphere).map Subtype.val

/-- `n` independent vectors, each drawn from `sphereMeasure d`. -/
noncomputable def configMeasure (n d : ℕ) : Measure (Fin n → Vec d) :=
  Measure.pi fun _ => sphereMeasure d

theorem main :
    (∀ n d : ℕ, 1 ≤ n → ∃ s : Strategy n d, ∀ v, IsConfig v → Determines s (n * d) v) ∧
    (∀ n d : ℕ, 2 ≤ d → ∀ m < n * d, ∀ s : Strategy n d, (∀ t, Measurable (s t)) →
      ∀ᵐ v ∂configMeasure n d, ¬ DeterminesSet s m v) ∧
    ((∀ n : ℕ, 1 ≤ n → n ≤ 2 → ∃ s : Strategy n 1, ∀ v, IsConfig v → Determines s 1 v) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ (s : Strategy n 1) (v : Fin n → Vec 1), IsConfig v →
        ¬ Determines s 0 v) ∧
      (∀ n : ℕ, 3 ≤ n → ∀ v : Fin n → Vec 1, ¬ IsConfig v)) := by
  sorry

end OMA.S_mo_332991_c2
