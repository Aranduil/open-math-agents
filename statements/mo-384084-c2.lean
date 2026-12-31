-- corrects: mo-384084
import Mathlib

/-!
# Horn and Klee's Helly-type theorem in infinite dimension: exactly the reflexive Banach spaces

Source: https://mathoverflow.net/questions/384084
Credit: @pankajarm

The question (Nik Bren, 15 February 2021) is about the following theorem from F. Valentine's book Convex Sets,
stated there for Euclidean spaces. Let (C_i) be a family of closed and bounded convex sets in V and let n be a
natural number. Then these two are equivalent:

(a) for every {i_1, ..., i_n} ⊆ I the intersection of C_{i_1}, ..., C_{i_n} is non-empty;
(b) every closed affine subspace of codimension n - 1 has a translate that meets every C_i.

"Is it possible that the theorem holds for any infinite dimensional spaces? If this is the case, what is the
best description of the class X?" The asker believes that it holds for semi-reflexive locally convex spaces.

Answer. Call the space semi-reflexive if every closed bounded convex set in it is weakly compact.

1. The theorem holds in every semi-reflexive locally convex Hausdorff space V, for every n ≥ 1 with
   n - 1 ≤ dim V. This is what the asker believed.
2. For Banach spaces this is the best possible. For a Banach space V and n ≥ 2, the theorem holds in V for this
   n if and only if V is reflexive and n - 1 ≤ dim V. So for infinite-dimensional Banach spaces the class X is
   the class of reflexive spaces, for each single n ≥ 2 already.

If n - 1 > dim V, then V has no affine subspace of codimension n - 1, so (b) is empty and cannot imply (a). For
n = 1 both (a) and (b) say that every C_i is non-empty. For locally convex spaces that are not Banach spaces no
converse of part 1 is claimed.

Formalization. The sets are indexed by any type, `C : ι → Set V`, and (a) is stated for all maps
`s : Fin n → ι`, so repetitions are allowed, as in the subsets {i_1, ..., i_n}. Bounded means von Neumann
bounded, which is norm bounded in a Banach space. A translate of the linear subspace A meets C_i when some
x ∈ C_i has x - v ∈ A. Reflexive means that the canonical map of V into its double dual is surjective.

Earlier edition. The merged statement mo-384084 is Helly's theorem in ℝ^d. CydeWeys pointed out in review issue
195739 (5 December 2026) that this removes the subject of the question, the infinite-dimensional spaces.

Earlier work. In finite dimension, for compact convex sets, the theorem is due to A. Horn (Some generalizations
of Helly's theorem on convex sets, Bull. Amer. Math. Soc. 55, 1949) and V. Klee (On certain intersection
properties of convex sets, Canad. J. Math. 3, 1951); see 4.3 in L. Danzer, B. Grünbaum and V. Klee, Helly's
theorem and its relatives (1963). That survey refers for infinite families in infinite-dimensional spaces to
Klee's report Infinite-dimensional intersection theorems (same volume, 349-360), which we have not seen. That a
Banach space is reflexive if every continuous linear functional attains its supremum on every closed bounded
convex set is known from Klee and James; the sequences used in the proof file are the standard ones of R. C.
James. We found no publication of the equivalence in part 2, but its ingredients are classical, and only the
Lean proof is claimed.
-/

namespace OMA.S_mo_384084_c2

universe u

/-- The equivalence of (a) and (b) for all families of closed bounded convex sets in `V`. -/
def HornKleeHolds (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] : Prop :=
  ∀ (ι : Type u) (C : ι → Set V),
    (∀ i, IsClosed (C i) ∧ Bornology.IsVonNBounded ℝ (C i) ∧ Convex ℝ (C i)) →
    ((∀ s : Fin n → ι, (⋂ j, C (s j)).Nonempty) ↔
      ∀ A : Submodule ℝ V, IsClosed (A : Set V) → Module.rank ℝ (V ⧸ A) = ((n - 1 : ℕ) : Cardinal) →
        ∃ v : V, ∀ i, ∃ x ∈ C i, x - v ∈ A)

/-- Every closed bounded convex set is weakly compact. -/
def SemiReflexive (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] : Prop :=
  ∀ C : Set V, IsClosed C → Bornology.IsVonNBounded ℝ C → Convex ℝ C →
    IsCompact (toWeakSpace ℝ V '' C)

theorem main :
    (∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
      [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V], SemiReflexive V →
      ∀ n : ℕ, 1 ≤ n → ((n - 1 : ℕ) : Cardinal) ≤ Module.rank ℝ V → HornKleeHolds n V) ∧
    (∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (n : ℕ), 2 ≤ n →
      (HornKleeHolds n V ↔
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) ∧
          ((n - 1 : ℕ) : Cardinal) ≤ Module.rank ℝ V)) := by
  sorry

end OMA.S_mo_384084_c2
