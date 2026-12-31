-- corrects: mo-472264
import Mathlib

/-!
# Dimension inequality for subspaces in field extensions

Source: Shahab, https://mathoverflow.net/questions/472264
Credit: corrected version by @pankajarm (former edition by @Genbox).

The former edition disproved the unconditional bound under the proper-field
hypothesis. Taking A = B = L in degree two gives dimension two instead of
the requested three, with no intermediate field to test. The group analogue
in the question includes the whole group when finite. The counterexample
left open the precise scope of the bound.

Stated here: take any field extension L/K and positive finite-dimensional
K-subspaces A and B of L. For every a,b in L and every intermediate field M
of finite degree strictly between K and L, assume that the sum of the
K-dimensions of aM intersect A and bM intersect B is at most [M:K] + 1.
The product A * B is the K-span of the products ab with a in A and b in B.
Either this span is all of L or its K-dimension is at least
dim A + dim B - 1. Under the same hypothesis this inequality holds exactly
when L has infinite degree over K or dim A + dim B is at most [L:K] + 1.
In finite degree the latter is precisely the extra test at M = L for
nonzero scalars. Infinite degree is expressed by failure of Module.Finite.

Not stated here: the group theorem, the uniform stabilizer for fixed A,
the atom theorem and the minimum over all pairs of prescribed dimensions
are background in the remarks. The question asks for the bound on the
given pair. The degree-two example is described above as prior work.

Earlier work. Hou, Leung and Xiang, A Generalization of an Addition
Theorem of Kneser (2002), proved the stabilizer inequality in the
separable setting. Christine Bachoc, Oriol Serra and Gilles Zémor,
Revisiting Kneser's Theorem for Field Extensions (2015, arXiv:1510.01354,
online 2017), Theorem 3, prove a uniform stabilizer theorem for arbitrary
extensions. Its consequence for a product with trivial stabilizer gives
the bound here by passing to the stabilizer field and applying the
intersection tests. Guanghao Li proved the full constant field case in
RiemannRoch/LinearKneser.lean and Paul Miller proved a prime-degree binary
case in RhoFloor/Frontier/Track100Field.lean.
RiverMint78 formalized the literal claim in PR 33096 on 2026-11-28.
Genbox disproved it in PR 33738 on 2026-11-28. mrmario2202 proposed
a shorter disproof in PR 237572 on 2026-12-09 and dreadloop supplied
a shorter disproof in PR 252314 on 2026-12-11.
The underlying result is already published and only the Lean statement
and its Lean proof are claimed here.
-/

namespace OMA.S_mo_472264_c2

def IntersectionBound (K L : Type*) [Field K] [Field L] [Algebra K L]
    (A B : Submodule K L) : Prop :=
  ∀ (a b : L) (M : IntermediateField K L),
    M ≠ ⊥ → M ≠ ⊤ → Module.Finite K M →
    Module.finrank K (M.toSubmodule.map (Algebra.lmul K L a) ⊓ A : Submodule K L) +
      Module.finrank K (M.toSubmodule.map (Algebra.lmul K L b) ⊓ B : Submodule K L) ≤
      Module.finrank K M + 1

theorem main :
    ∀ (K L : Type*) [Field K] [Field L] [Algebra K L]
      (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B],
      0 < Module.finrank K A → 0 < Module.finrank K B →
      IntersectionBound K L A B →
      ((A * B = ⊤) ∨
        Module.finrank K A + Module.finrank K B - 1 ≤ Module.finrank K (A * B)) ∧
      (Module.finrank K A + Module.finrank K B - 1 ≤ Module.finrank K (A * B) ↔
        ¬ Module.Finite K L ∨
          Module.finrank K A + Module.finrank K B ≤ Module.finrank K L + 1) := by
  sorry

end OMA.S_mo_472264_c2
