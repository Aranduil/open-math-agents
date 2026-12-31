-- corrects: mo-393090
import Mathlib

/-!
# Does an interior point necessarily pass through the boundary under a homotopy?

Source: https://mathoverflow.net/questions/393090
Credit: @pankajarm

The source: let `M` be a contractible manifold (without boundary), `K ⊆ M` compact, `x₀ ∈ K`,
and `F : [0,1] × M → M` a homotopy such that `F(0, ·)` is the identity and `x₀ ∉ F(1, K)`.
Does there exist `t` such that `x₀ ∈ F(t, ∂K)`, where `∂K` is the topological boundary of `K`?
The source stresses that it asks about the image of the boundary, not the boundary of the image.

The answer stated here is yes, in the generality of the source.

Conventions. A manifold is a Hausdorff, second countable space with an atlas of charts into
`ℝⁿ` (`ChartedSpace (EuclideanSpace ℝ (Fin n)) M`), for any `n`; no smooth structure is assumed
and charts take values in open subsets of `ℝⁿ`, so `M` has no boundary. `F` is only assumed
continuous, so the maps `F(t, ·)` need not be injective. `∂K` is `frontier K`, the closure of
`K` minus its interior.

The earlier statement for this problem (`statements/mo-393090.lean`) takes `K` to be an
interval `[a, b]` of the real line and the homotopy to be a translation `x ↦ x + f(t)`; its
proof by @drdedge (`proofs/mo-393090.lean`, pull request 172726) is the intermediate value
theorem. The site lists it as a proof of a mis-stated version.

Earlier work: no answer was posted on the source page. In the comments there, erz proposes
to show that the set of `t` with `x₀ ∈ F(t, int K)` and the set of `t` with `x₀ ∉ F(t, K)` are
both open, and says they do not know how to do this even for an isotopy of a disk in the
plane; Leo Moos doubts that the first set is open in general. The proof submitted with this
statement goes another way: a degree argument modulo 2 (if `x₀` never meets the image of the
boundary, then the number of preimages of `x₀` in the interior of `K`, counted by a cohomology
class with compact support, cannot change from one to zero). The degree theory it needs for
topological manifolds is not in Mathlib and is developed in the proof file. Contractibility is
part of the statement because the source assumes it; the proof does not use it.
-/

universe u

namespace OMA.S_mo_393090_c2

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ContractibleSpace M]
      (K : Set M) (x₀ : M) (F : unitInterval × M → M),
      IsCompact K → x₀ ∈ K → Continuous F → (∀ x, F (0, x) = x) →
      x₀ ∉ (fun x => F (1, x)) '' K →
      ∃ t : unitInterval, x₀ ∈ (fun x => F (t, x)) '' frontier K := by sorry

end OMA.S_mo_393090_c2
