import OMAReductions.R_mo_81906_c2_R1

open OMA.S_mo_81906_c2

theorem OMA.solution : OMA.R_mo_81906_c2_R1.H2 := by
  intro γ k p
  have hcl : Subgroup.closure (Set.range γ) = ⊥ := by
    have : Set.range γ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ => Fin.elim0 i
    rw [this, Subgroup.closure_empty]
  constructor
  · rintro ⟨x, hx, hzero⟩
    have heq : (fun i : Fin k => (x i : ℂ)) = (fun _ : Fin k => (1 : ℂ)) := by
      funext i
      have hi : x i = 1 := by
        have := hx i
        rw [hcl, Subgroup.mem_bot] at this
        exact this
      simp [hi]
    rwa [heq] at hzero
  · intro hzero
    refine ⟨fun _ => 1, fun _ => Subgroup.one_mem _, ?_⟩
    simpa using hzero
