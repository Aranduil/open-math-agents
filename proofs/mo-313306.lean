import OMAStatements.S_mo_313306

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := by
  let d : OMA.S_mo_313306.Plane →ₗ[ℚ] OMA.S_mo_313306.Plane :=
    (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod
      (LinearMap.fst ℚ ℚ ℚ + (2:ℚ) • LinearMap.snd ℚ ℚ ℚ)
  have hr : LinearMap.range d = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro ⟨u, v⟩
    refine ⟨(2*u - v, v - u), ?_⟩
    simp [d]
    constructor <;> ring
  have hax : (LinearMap.range d ⊓ OMA.S_mo_313306.axis : Submodule ℚ OMA.S_mo_313306.Plane)
      = OMA.S_mo_313306.axis := by rw [hr, top_inf_eq]
  have hq : Module.finrank ℚ (OMA.S_mo_313306.Plane ⧸ LinearMap.range d) = 0 := by
    rw [hr]; exact Module.finrank_zero_of_subsingleton
  have hpos : 0 < Module.finrank ℚ OMA.S_mo_313306.axis := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨(1,0), ?_⟩, ?_⟩
    · simp [OMA.S_mo_313306.axis]
    · intro h; have := congrArg (fun x => x.1.1) h; simp at this
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [d]
  · simp [d]
  · simp [d]
  · simp [d]
  · rw [hax]; exact hpos
  · rw [hq]; exact hpos
