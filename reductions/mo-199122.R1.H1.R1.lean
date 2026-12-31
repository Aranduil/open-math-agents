import OMAReductions.R_mo_199122_R1
import Mathlib

/-!
# Step `mo-199122.R1.H1`: the trivial-normal-subgroup split

`H1` of that reduction is the open quotient theorem for the approximation property:

    ∀ G N, N normal → AP G → Amenable N → AP (G ⧸ N)

The split is by whether the normal subgroup **is trivial**, and it is anchored on the sibling step `H2`
(invariance of the approximation property under group isomorphism), which R1 already carries:

* `H1` — `N = ⊥`. Then `G ⧸ ⊥ ≃* G`, so the conclusion follows from `AP G` by transporting along that
  isomorphism, using `H2`. Nothing about amenability is needed: this case is trivial *given the sibling
  transport lemma*, which is precisely why it is worth isolating.
* `H2` — `N ≠ ⊥`. Then the quotient is a genuine quotient, and the open content — that amenability of `N`
  is what makes the approximation property descend — is entirely here.

So the split concentrates the open problem in the nontrivial case and reduces the trivial case to an
existing step rather than to a new argument.
-/

-- Reduction mo-199122.R1.H1.R1 of step mo-199122.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_199122_R1_H1_R1

open OMA.S_mo_199122

/-- The trivial case: `N = ⊥`, handled by the isomorphism `G ⧸ ⊥ ≃* G` (R1's `H2`). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (N : Subgroup G) [N.Normal],
    N = ⊥ → HasApproximationProperty G → IsAmenable N →
      HasApproximationProperty (G ⧸ N)

/-- The substantive case: `N ≠ ⊥`, where amenability of `N` must be used. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (N : Subgroup G) [N.Normal],
    N ≠ ⊥ → HasApproximationProperty G → IsAmenable N →
      HasApproximationProperty (G ⧸ N)

theorem main : H1 → H2 → OMA.R_mo_199122_R1.H1 := by
  intro h1 h2 G _ _ N _ hAP hAm
  by_cases hbot : N = ⊥
  · exact h1 G N hbot hAP hAm
  · exact h2 G N hbot hAP hAm

end OMA.R_mo_199122_R1_H1_R1
