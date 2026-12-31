import OMAReductions.R_opg_vertex_cover_integrality_gap_R1

theorem OMA.solution : OMA.R_opg_vertex_cover_integrality_gap_R1.H2 := by
  rintro a b hab k l hl G H ⟨W, h0, hp, hs⟩
  let c := Fin.castLEEmb hl
  generalize Fin.castLEEmb hab = e
  let R o z : Prop := ∀ x y, z = some (x, y) →
    (∃ u v, o = some (u, v) ∧ e u = x ∧ e v = y) ∨ x = y ∧ x ∉ Set.range e
  refine ⟨{p | ∃ q ∈ W, ∀ i, R (q (c i)) (p i)}, ⟨_, h0, by simp [R]⟩, ?_, ?_⟩
  · rintro p ⟨q, hq, hr⟩ i j x y x' y' hi hj
    rcases hr i x y hi with ⟨u, v, hu, rfl, rfl⟩ | ⟨rfl, hz⟩ <;>
      rcases hr j x' y' hj with ⟨u', v', hu', rfl, rfl⟩ | ⟨rfl, hz'⟩
    · simpa using hp q hq (c i) (c j) _ _ _ _ hu hu'
    all_goals simp_all [eq_comm]
  · rintro p ⟨q, hq, hr⟩ i
    obtain ⟨f : Equiv.Perm _, hf⟩ := hs q hq (c i)
    let g := f.extendDomain e.toEquivRange
    refine ⟨g, fun v => ?_⟩
    obtain ⟨o, hm, ho⟩ : ∃ o, Function.update q (c i) o ∈ W ∧ R o (some (v, g v)) := by
      by_cases hv : v ∈ Set.range e
      · obtain ⟨u, rfl⟩ := hv
        have : g (e u) = e (f u) := f.extendDomain_apply_image e.toEquivRange u
        exact ⟨_, hf u, by simp [R, this]⟩
      · have : g v = v := f.extendDomain_apply_not_subtype e.toEquivRange hv
        exact ⟨q (c i), by simpa, by simp_all [R]⟩
    refine ⟨_, hm, fun j => ?_⟩
    by_cases h : j = i <;> simp [h, c.injective.eq_iff, ho, hr j]
