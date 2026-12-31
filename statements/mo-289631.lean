import Mathlib

/-!
# Second homotopy group of a topological group

Source: https://mathoverflow.net/questions/289631
Credit: @VictorLiwentao

The question asks whether the second homotopy group vanishes for compact
Hausdorff groups and, more generally, for locally compact Hausdorff groups.
The locally compact formulation includes every compact Hausdorff group.
-/

namespace OMA.S_mo_289631

open scoped Topology

/-- Is the second homotopy group at the identity of every locally compact
Hausdorff topological group trivial? -/
theorem main : ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G], Subsingleton (π_ 2 G (1 : G)) := by
  sorry

end OMA.S_mo_289631
