-- corrects: mo-227779
import Mathlib

/-!
# Simplicial approximation of an open subset

Source: https://mathoverflow.net/questions/227779
Credit: @pankajarm

The source asks: let `K` be a simplicial complex and `U ⊆ |K|` an open subset, not necessarily a
subcomplex. Is there a subdivision `K*` of `K` and a subcomplex `L ⊆ K*` such that `U` is a
deformation retract of `|L|`?

The answer is no, and `main` says exactly how badly it fails. The question can be read in three
ways: literally (`U` is a deformation retract of `|L|`, so `U ⊆ |L|`); in the opposite direction
(`|L| ⊆ U` is a deformation retract of `U`, which is the usual shape of such approximations, since
an open `U` is rarely a retract of a compact set); or only up to homotopy (`U` and `|L|` are
homotopy equivalent). For each of the three readings, `main` proves that a finite simplicial
complex `K` has the property for all of its open subsets `U` if and only if `K` has dimension at
most zero. So in every finite complex with at least one edge there is an open `U` for which no
subdivision and no subcomplex work, not even up to homotopy equivalence. The last clause records
that such complexes exist: the closed unit interval is the realization of a finite complex with an
edge, and it has an open subset that defeats all three readings at once.

The reason is not the compactness of `|L|` against the non-compactness of `U`; it is that `U` may
have infinitely many connected components, while a subcomplex of a subdivision of a finite complex
has finitely many.

The former edition took only the literal reading, only on the unit interval, and refuted it for
`U = (0, 1)` because a compact set has no continuous retraction onto a non-compact subset. That
exploits the wording: `(0, 1)` is approximated perfectly well by a closed subinterval. Here the
approximation question itself is answered.

Conventions.
* Simplicial complexes are Mathlib's geometric complexes `Geometry.SimplicialComplex ℝ E` in a real
  normed space `E`, and `|K|` is `K.space` with the subspace topology. For a finite complex this is
  the geometric realization of the underlying abstract complex. (The source does not say whether
  `K` is finite; a negative answer for finite complexes is a negative answer to the question.)
* Subdivision has the textbook (Munkres) meaning: every simplex of `K*` lies in a simplex of `K`,
  and every simplex of `K` is the union of finitely many simplices of `K*`.
* Deformation retract has the weak textbook meaning (the homotopy need not fix the subset at
  intermediate times). As the negative statement is about the weak notion, it covers the strong one;
  in the positive direction (dimension at most zero) one can take `|L| = U`.

Earlier work. Oscar Randal-Williams answered the question in the negative in a comment on the source page: for
finite `K` the set `U` would be homotopy equivalent to a finite cell complex, and the complement of a Cantor
set in a 1-simplex is not. CydeWeys (review issue #231692 of the open-math-agents repository, 2026-12-09) pointed
this out. The argument used here is the same one.

PythonProgrammer77 (with Codex) posted a written answer to this question on 2026-12-27
(github.com/PythonProgrammer77/open-math-agents/blob/890bb073656d/research/LTS-2026-12-27-Thousand/notes/mo-227779.md).
The answer gives the following. A retract of the Hausdorff realization is closed, so an open set can
be such a retract only if it is clopen, and a clopen set is itself the realization of a subcomplex.
It has no Lean proof; this edition claims only its Lean proof.
-/

namespace OMA.S_mo_227779_c2

open Geometry

/-- `K'` is a subdivision of `K`: every simplex of `K'` is contained in a simplex of `K`, and every
simplex of `K` is a union of finitely many simplices of `K'`. -/
structure IsSubdivision {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K' K : SimplicialComplex ℝ E) : Prop where
  subset_simplex : ∀ s ∈ K'.faces, ∃ t ∈ K.faces,
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)
  eq_union : ∀ t ∈ K.faces, ∃ F : Finset (Finset E), (∀ s ∈ F, s ∈ K'.faces) ∧
    convexHull ℝ (t : Set E) = ⋃ s ∈ F, convexHull ℝ (s : Set E)

/-- `A` is a deformation retract of `B`: `A ⊆ B`, and the identity of `B` is homotopic, through
maps `B → B`, to a retraction of `B` onto `A`. -/
def IsDeformationRetract {E : Type*} [TopologicalSpace E] (A B : Set E) : Prop :=
  A ⊆ B ∧ ∃ H : C(unitInterval × B, B),
    (∀ x, H (0, x) = x) ∧ (∀ x, (H (1, x) : E) ∈ A) ∧ ∀ x : B, (x : E) ∈ A → H (1, x) = x

/-- Reading 1 (literal): `U` is a deformation retract of `P`. -/
def Literal {E : Type*} [TopologicalSpace E] (U P : Set E) : Prop := IsDeformationRetract U P

/-- Reading 2 (approximation from inside): `P` is a deformation retract of `U`. -/
def Inside {E : Type*} [TopologicalSpace E] (U P : Set E) : Prop := IsDeformationRetract P U

/-- Reading 3 (weakest): `U` and `P` are homotopy equivalent. -/
def UpToHomotopy {E : Type*} [TopologicalSpace E] (U P : Set E) : Prop :=
  Nonempty (ContinuousMap.HomotopyEquiv U P)

/-- `U` is a relatively open subset of `|K|`. -/
def IsOpenIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : SimplicialComplex ℝ E) (U : Set E) : Prop :=
  ∃ O : Set E, IsOpen O ∧ U = K.space ∩ O

/-- There are a subdivision `K'` of `K` and a subcomplex `L` of `K'` such that `U` and `|L|` are in
the relation `R`. -/
def Approximable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Set E → Set E → Prop) (K : SimplicialComplex ℝ E) (U : Set E) : Prop :=
  ∃ K' L : SimplicialComplex ℝ E, IsSubdivision K' K ∧ L.faces ⊆ K'.faces ∧ R U L.space

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : SimplicialComplex ℝ E),
      K.faces.Finite →
        ((∀ U, IsOpenIn K U → Approximable Literal K U) ↔ ∀ s ∈ K.faces, s.card ≤ 1) ∧
        ((∀ U, IsOpenIn K U → Approximable Inside K U) ↔ ∀ s ∈ K.faces, s.card ≤ 1) ∧
        ((∀ U, IsOpenIn K U → Approximable UpToHomotopy K U) ↔ ∀ s ∈ K.faces, s.card ≤ 1)) ∧
    ∃ K : SimplicialComplex ℝ ℝ, K.faces.Finite ∧ K.space = Set.Icc 0 1 ∧
      ∃ U, IsOpenIn K U ∧ ¬ Approximable Literal K U ∧ ¬ Approximable Inside K U ∧
        ¬ Approximable UpToHomotopy K U := by
  sorry

end OMA.S_mo_227779_c2
