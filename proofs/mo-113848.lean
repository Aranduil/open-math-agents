import OMAStatements.S_mo_113848

-- Source: https://mathoverflow.net/questions/113848 (Leo), answer 113873 by Joseph Van Name.
-- Based on @JeremyDevs's #65075 and the shorter proofs by @LK46DPA and @dreadloop.
-- Credit: @hb6026-blip for the direct finite-member argument and the use of maximal elements.

open OMA.S_mo_113848 Set

theorem OMA.solution : type_of% @OMA.S_mo_113848.main := by
  intro X
  constructor
  · intro H
    obtain ⟨A, hA, U, L⟩ := H {C | ∃ r, r.Finite ∧ C = {r}}
      (by rintro _ ⟨r, _, rfl⟩; exact IsAntichain.singleton)
    obtain ⟨a, ha, -⟩ := U {∅} ⟨∅, by simp⟩ ∅ rfl
    -- If a is finite, any one-point extension is covered by a member comparable with a.
    by_cases h : a.Finite
    · refine Finite.of_finite_univ (h.subset ?_)
      intro x _
      obtain ⟨b, hb, hs⟩ := U {insert x a} ⟨_, h.insert x, rfl⟩ _ rfl
      rw [hA.eq ha hb (insert_subset_iff.mp hs).2]
      exact hs (mem_insert x a)
    -- Otherwise the complements of singletons from a cover every finite set but miss a.
    obtain ⟨_, ⟨x, hx, rfl⟩, hs⟩ := L ((fun x => {x}ᶜ) '' a) (by
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hne hle
      exact hle (fun e => hne (e ▸ rfl)) rfl) (by
      rintro _ ⟨r, hr, rfl⟩ _ rfl
      obtain ⟨x, hx, hxr⟩ := (Set.Infinite.sdiff h hr).nonempty
      exact ⟨_, ⟨x, hx, rfl⟩, fun y hy e => hxr (e ▸ hy)⟩) a ha
    exact (hs hx rfl).elim
  · intro h Q _
    -- In the finite case every element of the union extends to a maximal one.
    refine ⟨_, setOfPred_maximal_antichain (· ∈ ⋃₀ Q), ?_, ?_⟩
    · intro C hC c hc
      obtain ⟨b, hcb, hb⟩ := (toFinite _).exists_le_maximal (mem_sUnion.2 ⟨C, hC, hc⟩)
      exact ⟨b, hb, hcb⟩
    · intro _ _ U a ha
      obtain ⟨C, hC, h⟩ := mem_sUnion.1 ha.1
      exact U C hC a h
