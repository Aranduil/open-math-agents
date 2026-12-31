import OMAStatements.S_mo_84395

namespace OMA.P_mo_84395

open OMA.S_mo_84395

-- The ten facets of the six-vertex triangulation of the real projective plane.
private def facets : S_mo_84395.Complex :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 3, 5}, {0, 4, 5},
   {1, 2, 5}, {1, 3, 4}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5}}

private def attachingFacets (i : ℕ) : S_mo_84395.Complex := facets.filter (fun t => i ∈ t)

private def K : S_mo_84395.Complex := stage attachingFacets 5

-- The oriented edge cycle 0 → 5 → 1 → 0.
private def z (s : Face) : ℤ :=
  if s = {0, 5} then 1 else if s ∈ ({{0, 1}, {1, 5}} : S_mo_84395.Complex) then -1 else 0

private def c (s : Face) : ℤ :=
  if s ∈ ({{1, 2, 5}, {1, 3, 4}, {1, 4, 5}, {2, 3, 5}} : S_mo_84395.Complex) then 1
  else if s ∈ facets then -1 else 0

private theorem cycle : ∀ s ∈ K, s.card = 1 → boundary K z s = 0 := by
  decide

private theorem twice_boundary : ∀ s ∈ K, s.card = 2 → boundary K c s = 2 * z s := by
  decide

private theorem boundary_eq (b : Face → ℤ) (s : Face) (P N : S_mo_84395.Complex)
    (hp : K.filter (fun t => incidence s t = 1) = P)
    (hn : K.filter (fun t => incidence s t = -1) = N) :
    boundary K b s = (∑ t ∈ P, b t) - ∑ t ∈ N, b t := by
  rw [boundary, hp, hn]

-- The sum of the boundary coefficients on 01, 02, 13, 24 and 34 is even,
-- since each triangle meets this set of edges in zero or two edges.
private theorem not_boundary (b : Face → ℤ)
    (hb : ∀ s ∈ K, s.card = 2 → boundary K b s = z s) : False := by
  have h01 := hb {0, 1} (by decide) (by decide)
  have h02 := hb {0, 2} (by decide) (by decide)
  have h13 := hb {1, 3} (by decide) (by decide)
  have h24 := hb {2, 4} (by decide) (by decide)
  have h34 := hb {3, 4} (by decide) (by decide)
  rw [boundary_eq b {0, 1} {{0, 1, 2}, {0, 1, 3}} ∅ (by decide) (by decide),
    Finset.sum_pair (by decide), Finset.sum_empty, sub_zero, show z {0, 1} = -1 by decide] at h01
  rw [boundary_eq b {0, 2} {{0, 2, 4}} {{0, 1, 2}} (by decide) (by decide),
    Finset.sum_singleton, Finset.sum_singleton, show z {0, 2} = 0 by decide] at h02
  rw [boundary_eq b {1, 3} {{0, 1, 3}, {1, 3, 4}} ∅ (by decide) (by decide),
    Finset.sum_pair (by decide), Finset.sum_empty, sub_zero, show z {1, 3} = 0 by decide] at h13
  rw [boundary_eq b {2, 4} {{0, 2, 4}} {{2, 3, 4}} (by decide) (by decide),
    Finset.sum_singleton, Finset.sum_singleton, show z {2, 4} = 0 by decide] at h24
  rw [boundary_eq b {3, 4} {{1, 3, 4}, {2, 3, 4}} ∅ (by decide) (by decide),
    Finset.sum_pair (by decide), Finset.sum_empty, sub_zero, show z {3, 4} = 0 by decide] at h34
  omega

end OMA.P_mo_84395

open OMA.P_mo_84395 in
theorem OMA.solution : type_of% @OMA.S_mo_84395.main := by
  intro h
  have ht : OMA.S_mo_84395.TorsionFreeHomology K := h attachingFacets 5
  obtain ⟨b, hb⟩ := ht 1 z (Or.inr cycle) 2 (by decide) ⟨c, twice_boundary⟩
  exact not_boundary b hb
