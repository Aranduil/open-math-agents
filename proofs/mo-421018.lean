import OMAStatements.S_mo_421018

-- Lift the representing vector through the square. Symmetry then identifies
-- v with the first application of A to that lift, which belongs to H1.
theorem OMA.solution : type_of% @OMA.S_mo_421018.main := by
  intro 𝕜 E _ _ _ H1 H2 h21 A B A2 hB hA2 hsym hsurj v hv
  obtain ⟨vstar, hpair⟩ := hv
  obtain ⟨w, hw⟩ := hsurj vstar
  have heq : v = (B w : E) := by
    apply ext_inner_right 𝕜
    intro y
    obtain ⟨u, rfl⟩ := hsurj y
    calc
      inner 𝕜 v (A2 u) = inner 𝕜 vstar (A ⟨u, h21 u.property⟩) := hpair u
      _ = inner 𝕜 (A (B w)) (B u : E) := by rw [← hw, hA2 w, hB u]
      _ = inner 𝕜 (B w : E) (A2 u) := by rw [hA2 u, hsym]
  exact heq.symm ▸ (B w).property
