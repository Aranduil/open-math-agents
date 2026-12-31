import OMAReductions.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H3_R1

/-
Split resolution of singularities for integral separated finite-type surfaces (dim X = 2)
in characteristic zero over a perfect field k by properness of the structure morphism:
- H1: proper integral surfaces (Zariski / Jung / Hironaka);
- H2: non-proper separated finite-type integral surfaces (reduced to proper via Nagata compactification).
-/

namespace OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H3_R1_H1_R1

open AlgebraicGeometry

/-- Surface resolution in characteristic zero for proper integral surfaces over a perfect field. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] [CharZero k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX] [IsProper sX], topologicalKrullDim X = 2 → Scheme.HasResolution sX

/-- Surface resolution in characteristic zero for non-proper separated finite-type integral surfaces. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] [CharZero k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX], ¬ IsProper sX → topologicalKrullDim X = 2 → Scheme.HasResolution sX

theorem main : H1 → H2 →
    OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H3_R1.H1 := by
  intro h1 h2 k _ _ _ X sX _ _ _ _ hX
  by_cases hp : IsProper sX
  · exact h1 k sX hX
  · exact h2 k sX hp hX

end OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H3_R1_H1_R1
