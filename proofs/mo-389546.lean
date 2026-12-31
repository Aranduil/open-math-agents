import OMAStatements.S_mo_389546

-- Problem: mo-389546 (statement written in this run, statements/mo-389546.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_mo_389546.main := by
  classical
  intro V G A B L S hA hB separated independent degree f g
  let base : V → Fin 3 := fun v => if v ∈ L then f v else g v
  have spare : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
  have available (v : V) (hv : v ∈ S) :
      ∃ c : Fin 3, ∀ w, G.Adj v w → c ≠ base w := by
    obtain ⟨a, b, hab⟩ := degree v hv
    obtain ⟨c, ha, hb⟩ := spare (base a) (base b)
    refine ⟨c, ?_⟩
    intro w hw
    rcases hab w hw with rfl | rfl
    · exact ha
    · exact hb
  let color : V → Fin 3 := fun v =>
    if hv : v ∈ S then Classical.choose (available v hv) else base v
  have incident {v w : V} (edge : G.Adj v w) (hv : v ∈ S) :
      color v ≠ color w := by
    simpa only [color, dif_pos hv, dif_neg (independent edge hv)] using
      Classical.choose_spec (available v hv) w edge
  have proper {v w : V} (edge : G.Adj v w) : color v ≠ color w := by
    by_cases hv : v ∈ S
    · exact incident edge hv
    by_cases hw : w ∈ S
    · exact (incident edge.symm hw).symm
    have sameSide := separated edge hv hw
    by_cases hl : v ∈ L
    · simpa only [color, dif_neg hv, dif_neg hw, base, if_pos hl,
        if_pos (sameSide.mp hl)] using f.valid edge
    · simpa only [color, dif_neg hv, dif_neg hw, base, if_neg hl,
        if_neg (fun hwl => hl (sameSide.mpr hwl))] using g.valid edge
  refine ⟨SimpleGraph.Coloring.mk color proper, ?_, ?_⟩
  · intro v hv
    change color v = f v
    simp only [color, dif_neg (hA hv).2, base, if_pos (hA hv).1]
  · intro v hv
    change color v = g v
    simp only [color, dif_neg (hB hv).2, base, if_neg (hB hv).1]
