import OMAStatements.S_mo_130120
import Mathlib

-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Alternative proof by @makai891124-prog, using the pigeonhole principle on pairs.
-- Source: https://mathoverflow.net/a/149327 (Ali Dehghan)
-- @hb6026-blip: use the two-element subsets themselves as left vertices.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130120.main) := by
  rintro ⟨f,h⟩
  let V := Fin (f 2 + 2)
  obtain ⟨c,hc⟩ := h 2 {s : Set V // s.ncard = 2} V (fun s w => w ∈ s.val)
    (fun s => ⟨s.property.ge, s.property.le⟩)
    (fun w => by
      obtain ⟨x,hx⟩ := exists_ne w
      exact ⟨⟨_, Set.ncard_pair hx⟩, Or.inr rfl⟩)
  obtain ⟨x,y,hxy,e⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp [V])
  obtain ⟨u,v,hu,hv,ne⟩ := hc ⟨_, Set.ncard_pair hxy⟩
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> exact ne (by simp [e])
